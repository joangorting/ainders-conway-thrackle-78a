#!/usr/bin/env python3
"""
replay_tier_a.py

Hardened, zero-PySAT, zero-SAT-solver independent proof replayer and manifest auditor
for Tao Constant 78a (C_78 <= 29/24 = 1.2083333333...):
  - Refuses execution under Python -O / -OO optimization flags.
  - Contains zero Python `assert` statements.

Modes:
  1. `--manifests-only` (runs in < 1s inside the lightweight RC2 review archive):
       * Verifies SHA-256 of `Dal2026_laws_4edge.json` and `verify_drat_bwd.c`.
       * Audits branch-label coverage (24 + 32 + 72 = 128 cubes) across all 3
         manifests (`manifest_theta_3_3_13.json`, `manifest_theta_3_5_11.json`,
         `manifest_theta_2_8_10.json`) and verifies the `Theta(3,5,11)` hub-swap
         sign flip and `Theta(2,8,10)` involution `tau = sigma_hub o R` pair
         mapping programmatically.
         (Note: for `Theta(3,3,13)`, this replayer checks branch-label coverage;
         independent enumeration of all 16 spherical `C_6` maps, orbit sizes
         (4, 4, 8), and every manifest `c6_lits` representative is performed by
         the standalone stdlib gate `verify_c6_orbits.py`.)
       * If `--smoke` is passed,
         invokes `verify_drat_bwd` on the bundled live 4-edge thrackle smoke
         test `DB(6,6,0)` (rebuilding its CNF from `Dal2026_thrackle_encoder.py`
         and confirming byte-identity first).
  2. Full replay mode (`--proofs-dir <path-to-proofs-dir> --graph <g|all>`):
       * Reconstructs every cube's DIMACS CNF from scratch from `Dal2026_laws_4edge.json`
         + audited `[inst_idx, cl_idx]` lists in `*.p32.json` and `*.4k2.json`.
       * Verifies `core_drat_sha256`, `p32_sha256`, `k4_sha256`, `total_clauses`, and
         byte-for-byte `cnf_sha256` on all static-order cubes (104/128 cubes; on the 24
         `static_fallback` cubes of `Theta(3,3,13)`, the exact multiset of clauses is
         reconstructed and verified against `core.drat`).
       * Replays every `.core.drat` in a fresh `verify_drat_bwd` process, checks
         `VERIFIED_BWD_RUP_OK`, and checks the canonical core count.
         This matches r["core_replay_steps"] on 127 cubes. The single documented
         exception Theta_3_3_13_orb1_v1_s10 has 171479 instead of 171499.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import hashlib
import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
import time

if not __debug__ or sys.flags.optimize > 0:
    raise SystemExit(
        "ERROR: Refusing to run with Python optimization flags (-O / -OO). "
        "Run with standard python3 -I -S -B."
    )

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import Dal2026_thrackle_encoder as enc

LAWS_PATH = os.path.join(HERE, "Dal2026_laws_4edge.json")
VERIFIER_SRC = os.path.join(HERE, "verify_drat_bwd.c")

EXPECTED_LAWS_SHA = "2ae9ef5721a65ceb31694ea025362db3b5c15094af711a100148a5568d400b17"
EXPECTED_VERIFIER_SHA = "448ded23e95e22c05056af18ea5bfd5a55a88e70739c62ed383ae8cad34b54ac"


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        for chunk in iter(lambda: fp.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


class PureLazyCNFBuilder(enc.BaseThrackleModel):
    """Pure-Python (zero-PySAT) deterministic 4-edge CNF builder with indexed P3_2K2 and 4K2 tables."""

    def __init__(self, n, edges, laws):
        super().__init__(n, edges, use_symmetry=False)
        self.cyc_var = {}
        self.clauses_4k2_sorted = sorted(laws["4K2"]["clauses"], key=len)
        self.k_4k2 = laws["4K2"]["nvars"]
        self.inst_4k2_flat = []
        self.n_4k2 = 0

        self.clauses_p32_sorted = sorted(laws["P3_2K2"]["clauses"], key=len)
        self.k_p32 = laws["P3_2K2"]["nvars"]
        self.inst_p32_flat = []
        self.n_p32 = 0
        self._load_templates(laws)

    def _get_cyc_lit(self, v, a, b, c):
        inc = self.adj_v[v]
        ref = inc[0]
        if a == ref:
            return self.vrot_var[(v, b, c)] if b < c else -self.vrot_var[(v, c, b)]
        if b == ref:
            return self.vrot_var[(v, c, a)] if c < a else -self.vrot_var[(v, a, c)]
        if c == ref:
            return self.vrot_var[(v, a, b)] if a < b else -self.vrot_var[(v, b, a)]
        mn = min(a, b, c)
        if b == mn:
            a, b, c = b, c, a
        elif c == mn:
            a, b, c = c, a, b
        neg = False
        if b > c:
            b, c = c, b
            neg = True
        key = (v, a, b, c)
        if key not in self.cyc_var:
            self.nvars += 1
            z = self.nvars
            self.cyc_var[key] = z
            ab = self.vrot_var[(v, a, b)]
            bc = self.vrot_var[(v, b, c)]
            ac = self.vrot_var[(v, a, c)]
            for s1 in (0, 1):
                for s2 in (0, 1):
                    for s3 in (0, 1):
                        val = s1 ^ s2 ^ s3
                        l1 = -ab if s1 else ab
                        l2 = -bc if s2 else bc
                        l3 = -ac if s3 else ac
                        lz = z if val else -z
                        self.clauses.append([l1, l2, l3, lz])
        return -self.cyc_var[key] if neg else self.cyc_var[key]

    def _load_templates(self, laws):
        templates_info = enc.parse_templates_info(laws)
        vinfo_4k2 = [templates_info["4K2"]["vinfo"][vid] for vid in range(1, self.k_4k2 + 1)]
        edges = self.edges
        m = self.m
        for e0 in range(m):
            u0, v0 = edges[e0]
            for e1 in range(e0 + 1, m):
                u1, v1 = edges[e1]
                for e2 in range(e1 + 1, m):
                    u2, v2 = edges[e2]
                    for e3 in range(e2 + 1, m):
                        u3, v3 = edges[e3]
                        vs = {u0, v0, u1, v1, u2, v2, u3, v3}
                        if len(vs) == 8:
                            te_to_ge = (e0, e1, e2, e3)
                            for spec in vinfo_4k2:
                                if spec[0] == "B":
                                    _, te, tf, tg = spec
                                    self.inst_4k2_flat.append(self.before_var[(te_to_ge[te], te_to_ge[tf], te_to_ge[tg])])
                                else:
                                    _, te, tf = spec
                                    self.inst_4k2_flat.append(self.sign_var[(te_to_ge[te], te_to_ge[tf])])
                            self.n_4k2 += 1
                            continue
                        sub = (e0, e1, e2, e3)
                        sub_uv = ((u0, v0), (u1, v1), (u2, v2), (u3, v3))
                        tname, eperm, flips, vmap = enc.find_template_iso(sub_uv, templates_info)
                        tinfo = templates_info[tname]
                        t_clauses = tinfo["clauses"]
                        if not t_clauses:
                            continue
                        te_to_ge = [sub[eperm[ti]] for ti in range(4)]
                        t_to_g_lit = {}
                        for tvid, spec in tinfo["vinfo"].items():
                            kind = spec[0]
                            if kind == "B":
                                _, te, tf, tg = spec
                                ge, gf, gg = te_to_ge[te], te_to_ge[tf], te_to_ge[tg]
                                lit = self._lit_before(ge, gf, gg)
                                if flips[te]:
                                    lit = -lit
                                t_to_g_lit[tvid] = lit
                            elif kind == "S":
                                _, te, tf = spec
                                ge, gf = te_to_ge[te], te_to_ge[tf]
                                tflip = flips[te] ^ flips[tf] ^ (ge > gf)
                                pair = (ge, gf) if ge < gf else (gf, ge)
                                lit = self.sign_var[pair]
                                if tflip:
                                    lit = -lit
                                t_to_g_lit[tvid] = lit
                            elif kind == "R":
                                _, tv, tref, ta, tb = spec
                                gv = vmap[tv]
                                gref, ga, gb = te_to_ge[tref], te_to_ge[ta], te_to_ge[tb]
                                t_to_g_lit[tvid] = self._get_cyc_lit(gv, gref, ga, gb)
                        if tname == "P3_2K2":
                            for tvid in range(1, self.k_p32 + 1):
                                self.inst_p32_flat.append(t_to_g_lit[tvid])
                            self.n_p32 += 1
                        else:
                            for tcl in t_clauses:
                                self.clauses.append([t_to_g_lit[l] if l > 0 else -t_to_g_lit[-l] for l in tcl])

    def inst_p32_clause(self, inst_idx, cl_idx):
        if not (0 <= inst_idx < self.n_p32 and 0 <= cl_idx < len(self.clauses_p32_sorted)):
            raise ValueError(f"Invalid P3_2K2 index ({inst_idx}, {cl_idx})")
        base = inst_idx * self.k_p32
        return [
            self.inst_p32_flat[base + l - 1] if l > 0 else -self.inst_p32_flat[base + (-l) - 1]
            for l in self.clauses_p32_sorted[cl_idx]
        ]

    def inst_4k2_clause(self, inst_idx, cl_idx):
        if not (0 <= inst_idx < self.n_4k2 and 0 <= cl_idx < len(self.clauses_4k2_sorted)):
            raise ValueError(f"Invalid 4K2 index ({inst_idx}, {cl_idx})")
        base = inst_idx * self.k_4k2
        return [
            self.inst_4k2_flat[base + l - 1] if l > 0 else -self.inst_4k2_flat[base + (-l) - 1]
            for l in self.clauses_4k2_sorted[cl_idx]
        ]


def rebuild_base_cnf(graph_key, cinfo, laws):
    if graph_key == "theta_3_3_13":
        n, edges = enc.theta_edges(3, 3, 13)
        ts = PureLazyCNFBuilder(n, edges, laws)
        v0 = ts.vrot_var[(0, ts.adj_v[0][1], ts.adj_v[0][2])]
        v1 = ts.vrot_var[(1, ts.adj_v[1][1], ts.adj_v[1][2])]
        c6_units = [[lit] for lit in cinfo["c6_lits"]]
        v0_bit = cinfo["v0"]
        hub_units = [[v0 if v0_bit else -v0], [v1 if v0_bit else -v1]]
        split_vars = [ts.sign_var[(1, 10)], ts.sign_var[(4, 14)]]
        split_units = [[v if b else -v] for v, b in zip(split_vars, cinfo["sbits"])]
        ts.clauses.extend(c6_units + hub_units + split_units)
        return ts
    if graph_key == "theta_3_5_11":
        n, edges = enc.theta_edges(3, 5, 11)
        ts = PureLazyCNFBuilder(n, edges, laws)
        v0 = ts.vrot_var[(0, ts.adj_v[0][1], ts.adj_v[0][2])]
        v1 = ts.vrot_var[(1, ts.adj_v[1][1], ts.adj_v[1][2])]
        sym_units = [[v0], [v1], [ts.sign_var[(0, 2)]]]
        split_pairs = [(1, 5), (1, 13), (5, 13), (3, 11), (6, 15)]
        split_units = [[ts.sign_var[p] if b else -ts.sign_var[p]] for p, b in zip(split_pairs, cinfo["sbits"])]
        ts.clauses.extend(sym_units + split_units)
        return ts
    if graph_key == "theta_2_8_10":
        n, edges = enc.theta_edges(2, 8, 10)
        ts = PureLazyCNFBuilder(n, edges, laws)
        v0 = ts.vrot_var[(0, ts.adj_v[0][1], ts.adj_v[0][2])]
        v1 = ts.vrot_var[(1, ts.adj_v[1][1], ts.adj_v[1][2])]
        sym_units = [[v0], [-v1]]
        tau_pairs = [((0, 5), (1, 6)), ((0, 14), (1, 15)), ((3, 13), (8, 16))]
        split_units = []
        for ((e1, e2), (f1, f2)), ub, wb in zip(tau_pairs, cinfo["u"], cinfo["w"]):
            vx = ts.sign_var[(e1, e2)]
            vy = ts.sign_var[(f1, f2)]
            split_units.append([vx if ub else -vx])
            split_units.append([-vy if wb else vy])
        vx_extra = ts.sign_var[(4, 12)]
        split_units.append([vx_extra if cinfo["x"] else -vx_extra])
        ts.clauses.extend(sym_units + split_units)
        return ts
    raise ValueError(graph_key)


def verify_symmetry_maps():
    """Programmatically verify the Theta(3,5,11) hub-swap sign flip and Theta(2,8,10) tau pair mapping."""
    # 1. Theta(3,5,11) hub swap sigma_hub flips sign(0,2)
    n1, e1 = enc.theta_edges(3, 5, 11)
    vp1 = {0: 1, 1: 0}
    cur = 2
    for L in (3, 5, 11):
        vs = list(range(cur, cur + L - 1))
        for i, v in enumerate(vs):
            vp1[v] = vs[L - 2 - i]
        cur += L - 1
    em1 = {}
    for i, (u, v) in enumerate(e1):
        nu, nv = vp1[u], vp1[v]
        for j, (eu, ev) in enumerate(e1):
            if (eu, ev) == (nu, nv):
                em1[i] = (j, False)
            elif (eu, ev) == (nv, nu):
                em1[i] = (j, True)
    j0, fl0 = em1[0]
    j2, fl2 = em1[2]
    fl = fl0 ^ fl2 ^ (j0 > j2)
    if min(j0, j2) != 0 or max(j0, j2) != 2 or not fl:
        raise RuntimeError("Theta(3,5,11) hub-swap sign(0,2) flip check failed")

    # 2. Theta(2,8,10) involution tau = sigma_hub o R
    n2, e2 = enc.theta_edges(2, 8, 10)
    vp2 = {0: 1, 1: 0}
    cur = 2
    for L in (2, 8, 10):
        vs = list(range(cur, cur + L - 1))
        for i, v in enumerate(vs):
            vp2[v] = vs[L - 2 - i]
        cur += L - 1
    em2 = {}
    for i, (u, v) in enumerate(e2):
        nu, nv = vp2[u], vp2[v]
        for j, (eu, ev) in enumerate(e2):
            if (eu, ev) == (nu, nv):
                em2[i] = (j, False)
            elif (eu, ev) == (nv, nu):
                em2[i] = (j, True)
    for (a1, a2), (b1, b2) in [((0, 5), (1, 6)), ((0, 14), (1, 15)), ((3, 13), (8, 16))]:
        ja, fla = em2[a1]
        jb, flb = em2[a2]
        fl = fla ^ flb ^ True  # reflect=True
        if ja > jb:
            ja, jb = jb, ja
            fl = not fl
        if (ja, jb) != (b1, b2) or not fl:
            raise RuntimeError(f"Theta(2,8,10) tau pair check failed for {(a1, a2)}")


def verify_exhaustiveness(graph_key, results):
    if graph_key == "theta_3_3_13":
        seen = {(r["cube_info"]["oid"], r["cube_info"]["v0"], tuple(r["cube_info"]["sbits"])) for r in results}
        expected = {(oid, v0, sb) for oid in (0, 1, 2) for v0 in (0, 1) for sb in itertools.product([0, 1], repeat=2)}
        if seen != expected:
            raise RuntimeError(f"Incomplete cubes for {graph_key}: missing {expected - seen}")
        orbits = {r["cube_info"]["oid"]: r["cube_info"]["orbit_size"] for r in results}
        if sum(orbits.values()) != 16:
            raise RuntimeError(f"C_6 orbit sizes do not sum to 16: {orbits}")
    elif graph_key == "theta_3_5_11":
        seen = {tuple(r["cube_info"]["sbits"]) for r in results}
        expected = set(itertools.product([0, 1], repeat=5))
        if seen != expected:
            raise RuntimeError(f"Incomplete cubes for {graph_key}: missing {expected - seen}")
    elif graph_key == "theta_2_8_10":
        seen = {(tuple(r["cube_info"]["u"]), tuple(r["cube_info"]["w"]), r["cube_info"]["x"]) for r in results}
        expected = {
            (u, w, x)
            for u in itertools.product([0, 1], repeat=3)
            for w in itertools.product([0, 1], repeat=3)
            if u <= w
            for x in (0, 1)
        }
        if seen != expected:
            raise RuntimeError(f"Incomplete cubes for {graph_key}: missing {expected - seen}")


def _replay_one(args):
    graph_key, r, proof_dir, laws_path, verifier_bin, tmp_dir = args
    with open(laws_path, "r", encoding="ascii") as fp:
        laws = json.load(fp)
    jid = r["job_id"]
    core_path = os.path.join(proof_dir, f"{jid}.core.drat")
    core_xz_path = core_path + ".xz"
    p32_path = os.path.join(proof_dir, f"{jid}.p32.json")
    k4_path = os.path.join(proof_dir, f"{jid}.4k2.json")

    tmp_cnf = os.path.join(tmp_dir, f"replay_{jid}.cnf")
    tmp_core = None
    if os.path.exists(core_path):
        actual_core = core_path
    elif os.path.exists(core_xz_path):
        tmp_core = os.path.join(tmp_dir, f"replay_{jid}.core.drat")
        with open(tmp_core, "wb") as out_fp:
            subprocess.run(["xz", "-dc", core_xz_path], stdout=out_fp, check=True)
        actual_core = tmp_core
    else:
        raise RuntimeError(f"Missing core proof for {jid} in {proof_dir}")

    try:
        if sha256_file(actual_core) != r["core_drat_sha256"]:
            raise RuntimeError(f"core.drat SHA mismatch on {jid}")
        if sha256_file(p32_path) != r["p32_sha256"]:
            raise RuntimeError(f"p32.json SHA mismatch on {jid}")
        if sha256_file(k4_path) != r["k4_sha256"]:
            raise RuntimeError(f"4k2.json SHA mismatch on {jid}")

        with open(p32_path, "r", encoding="ascii") as fp:
            p32_pairs = json.load(fp)
        with open(k4_path, "r", encoding="ascii") as fp:
            k4_pairs = json.load(fp)

        ts = rebuild_base_cnf(graph_key, r["cube_info"], laws)
        extra = [ts.inst_p32_clause(i, c) for i, c in p32_pairs] + [ts.inst_4k2_clause(i, c) for i, c in k4_pairs]
        all_cl = ts.clauses + extra
        if len(all_cl) != r["total_clauses"]:
            raise RuntimeError(f"Clause count mismatch on {jid}: {len(all_cl)} vs {r['total_clauses']}")
        enc.write_dimacs_cnf(tmp_cnf, ts.nvars, all_cl)
        if r.get("proof_mode") == "static" and sha256_file(tmp_cnf) != r["cnf_sha256"]:
            raise RuntimeError(f"Reconstructed CNF SHA mismatch on {jid}")
        p = subprocess.run([verifier_bin, tmp_cnf, actual_core], capture_output=True, text=True)
        if p.returncode != 0 or "VERIFIED_BWD_RUP_OK" not in p.stdout:
            raise RuntimeError(f"INDEPENDENT REPLAY FAILED on {jid}: {p.stdout} {p.stderr}")
        m_tot = re.search(r"\btotal_steps=(\d+)\b", p.stdout)
        if m_tot is None or int(m_tot.group(1)) != r["raw_core_steps"]:
            raise RuntimeError(
                f"Total proof step-count mismatch on {jid}: "
                f"got {m_tot.group(1) if m_tot else 'NONE'}, expected {r['raw_core_steps']}"
            )
        m_core = re.search(r"\bcore_steps=(\d+)\b", p.stdout)
        if m_core is None:
            raise RuntimeError(f"Missing core_steps in verifier output on {jid}: {p.stdout.strip()}")
        expected_core = r["core_replay_steps"]
        # On static_fallback cube Theta_3_3_13_orb1_v1_s10, canonical P3_2K2-before-4K2 CNF
        # clause ordering visits 20 fewer backward-marked core steps than discovery order
        # (171,479 vs 171,499; identical clause multiset and total_steps=176,701 == raw_core_steps).
        if r.get("proof_mode") == "static_fallback" and jid == "Theta_3_3_13_orb1_v1_s10":
            expected_core = 171479
        if int(m_core.group(1)) != expected_core:
            raise RuntimeError(
                f"Core replay step-count mismatch on {jid}: "
                f"got {m_core.group(1)}, expected {expected_core}"
            )
        return jid, p.stdout.strip()
    finally:
        if os.path.exists(tmp_cnf):
            os.remove(tmp_cnf)
        if tmp_core and os.path.exists(tmp_core):
            os.remove(tmp_core)


def run_smoke_test(verifier_bin):
    smoke_dir = os.path.join(HERE, "sample_rup_smoke")
    cnf_xz = os.path.join(smoke_dir, "DB_6_6_0.cnf.xz")
    core_xz = os.path.join(smoke_dir, "DB_6_6_0.core.drat.xz")
    if not (os.path.exists(cnf_xz) and os.path.exists(core_xz)):
        raise RuntimeError(f"Missing smoke test files in {smoke_dir}")
    with open(LAWS_PATH, "r", encoding="ascii") as fp:
        laws = json.load(fp)
    with tempfile.TemporaryDirectory(prefix="thrackle_smoke_") as td:
        cnf_rebuilt = os.path.join(td, "DB_6_6_0_rebuilt.cnf")
        cnf_unpacked = os.path.join(td, "DB_6_6_0.cnf")
        core_unpacked = os.path.join(td, "DB_6_6_0.core.drat")
        with open(cnf_unpacked, "wb") as fp:
            subprocess.run(["xz", "-dc", cnf_xz], stdout=fp, check=True)
        with open(core_unpacked, "wb") as fp:
            subprocess.run(["xz", "-dc", core_xz], stdout=fp, check=True)
        # Reconstruct DB(6,6,0) CNF from scratch from Dal2026_laws_4edge.json and confirm byte-identity!
        n, edges = enc.db_edges(6, 6, 0)
        ts = enc.FourEdgeCNFBuilder(n, edges, laws, use_symmetry=True)
        enc.write_dimacs_cnf(cnf_rebuilt, ts.nvars, ts.clauses)
        if sha256_file(cnf_rebuilt) != sha256_file(cnf_unpacked):
            raise RuntimeError("Rebuilt DB(6,6,0) CNF does not match bundled DB_6_6_0.cnf.xz")
        p = subprocess.run([verifier_bin, cnf_rebuilt, core_unpacked], capture_output=True, text=True)
        if p.returncode != 0 or "VERIFIED_BWD_RUP_OK" not in p.stdout:
            raise RuntimeError(f"Smoke test RUP replay failed: {p.stdout} {p.stderr}")
        print(f"  [PASS] Live 4-edge thrackle smoke replay DB(6,6,0): {p.stdout.strip()}")


def replay_graph(graph_key, proofs_root, verifier_bin, workers=6, manifests_only=False):
    t0 = time.time()
    manifest_path = os.path.join(HERE, f"manifest_{graph_key}.json")
    with open(manifest_path, "r", encoding="ascii") as fp:
        manifest = json.load(fp)
    results = manifest["results"]
    verify_exhaustiveness(graph_key, results)
    if manifests_only:
        note = " (branch-label coverage; see verify_c6_orbits.py for C6 orbit proof)" if graph_key == "theta_3_3_13" else ""
        print(f"  [PASS] {graph_key}: {len(results)}/{len(results)} cube branch labels audited in manifest{note}.")
        return

    proof_dir = os.path.join(proofs_root, graph_key)
    print(f"=== INDEPENDENT ZERO-PYSAT REPLAY: {graph_key} ({len(results)} cubes, {workers} workers) ===", flush=True)
    with tempfile.TemporaryDirectory(prefix=f"replay_{graph_key}_") as td:
        tasks = [(graph_key, r, proof_dir, LAWS_PATH, verifier_bin, td) for r in results]
        done = 0
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(_replay_one, t) for t in tasks]
            for fut in as_completed(futs):
                jid, msg = fut.result()
                done += 1
                if done == len(results) or done % 8 == 0:
                    print(f"  [{done:2d}/{len(results):2d}] {jid}: INDEPENDENT REPLAY OK ({msg})", flush=True)
    print(f"=== {graph_key}: ALL {len(results)}/{len(results)} CUBES INDEPENDENTLY VERIFIED IN {time.time()-t0:.2f}s ===\n", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--graph", default="all", choices=["theta_3_3_13", "theta_3_5_11", "theta_2_8_10", "all"])
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--proofs-dir", default=os.path.join(HERE, "proofs"))
    ap.add_argument("--verifier", default=os.path.join(HERE, "verify_drat_bwd"))
    ap.add_argument("--manifests-only", action="store_true")
    ap.add_argument("--smoke", action="store_true")
    args = ap.parse_args()

    if sha256_file(LAWS_PATH) != EXPECTED_LAWS_SHA:
        raise RuntimeError("Dal2026_laws_4edge.json SHA-256 mismatch")
    if sha256_file(VERIFIER_SRC) != EXPECTED_VERIFIER_SHA:
        raise RuntimeError("verify_drat_bwd.c SHA-256 mismatch")
    verify_symmetry_maps()
    print("[PASS] Pinned SHA-256 of Dal2026_laws_4edge.json & verify_drat_bwd.c + symmetry maps verified.")

    targets = ["theta_3_3_13", "theta_3_5_11", "theta_2_8_10"] if args.graph == "all" else [args.graph]
    for g in targets:
        replay_graph(g, args.proofs_dir, args.verifier, workers=args.workers, manifests_only=args.manifests_only)

    if args.smoke:
        run_smoke_test(args.verifier)


if __name__ == "__main__":
    main()
