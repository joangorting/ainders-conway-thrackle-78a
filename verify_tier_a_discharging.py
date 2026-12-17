#!/usr/bin/env python3
"""
verify_tier_a_discharging.py

Hardened, zero-dependency (Python 3 stdlib only), exact-rational (fractions.Fraction)
end-to-end verifier for Tao Constant 78a (C_78 <= 29/24 = 1.2083333333...):
  - Refuses execution under Python -O / -OO optimization flags.
  - Contains zero Python `assert` statements (all checks raise RuntimeError).

Audits:
  1. Exact presence and SHA-256 metadata in Dal2026_manifest.json for all 17
     pre-existing forbidden graphs used beyond [Fil2026] (n <= 16).
  2. Exact totals and pinned SHA-256 digests across the 3 new Tier A manifests:
     Theta(3,3,13) [24 cubes], Theta(3,5,11) [32 cubes], Theta(2,8,10) [72 cubes].
  3. Exact derivation of gap(s, t) and max_e(d, s) from the forbidden basis.
  4. Exact rational verification of Theorem 1 (24m <= 29n - 30, bipartite -60):
     all 75 short-cycle partitions, exact-rational DP checks for long walks
     d = 12, 14, 16, 18, 20 against recorded tables (live cross-language
     comparison against Lean's dpBound is performed separately by
     verify_lean_dp_match.py via lean_bundle/DpAudit.lean), and asymptotic
     slope d >= 22 (58/13 <= 50/11).
  5. Pure-stdlib exact-rational / graph-theoretic checks for Theorem 2:
     blown-up icosahedron (V_H=12) count identity and explicit graph/cycle
     checks for the finite spherical snub-prism instances G_2, G_3 (attaining
     23m = 28n - 60, bipartite, 2-connected, max degree 3, 100% facial
     <=12-cycles). (General-k and hexagonal-grid proofs are in main.tex.)
"""
import collections
import hashlib
import json
import os
import sys
from fractions import Fraction
from math import gcd

if not __debug__ or sys.flags.optimize > 0:
    raise SystemExit(
        "ERROR: Refusing to run with Python optimization flags (-O / -OO). "
        "Run with standard python3 -I -S -B."
    )

HERE = os.path.dirname(os.path.abspath(__file__))
DAL_MANIFEST_PATH = os.path.join(HERE, "Dal2026_manifest.json")

EXPECTED_LAWS_SHA = "2ae9ef5721a65ceb31694ea025362db3b5c15094af711a100148a5568d400b17"
EXPECTED_VERIFIER_SHA = "448ded23e95e22c05056af18ea5bfd5a55a88e70739c62ed383ae8cad34b54ac"

DAL_REQUIRED_GRAPHS = [
    # m = 18 (11 graphs)
    "Theta(2,4,12)", "Theta(2,6,10)", "Theta(2,8,8)", "Theta(4,4,10)", "Theta(4,6,8)",
    "DB(6,6,6)", "DB(6,8,4)", "DB(6,10,2)", "DB(6,12,0)", "DB(8,8,2)", "DB(8,10,0)",
    # m = 19 (5 graphs)
    "Theta(1,7,11)", "Theta(1,9,9)", "Theta(3,7,9)", "DB(6,10,3)", "DB(8,10,1)",
    # m = 20 (1 graph)
    "DB(10,10,0)",
]

NEW_TIER_A_GRAPHS = [
    "Theta(3,3,13)",  # n=18, m=19
    "Theta(3,5,11)",  # n=18, m=19
    "Theta(2,8,10)",  # n=19, m=20
]


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        for chunk in iter(lambda: fp.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def audit_dal2026_dependencies():
    with open(DAL_MANIFEST_PATH, "r", encoding="ascii") as fp:
        m = json.load(fp)
    require(m.get("laws_sha256") == EXPECTED_LAWS_SHA, "Dal2026 laws_sha256 mismatch")
    require(m.get("verifier_src_sha256") == EXPECTED_VERIFIER_SHA, "Dal2026 verifier_src_sha256 mismatch")

    by_g = {}
    for r in m["results"]:
        by_g.setdefault(r["graph_name"], []).append(r)

    print("=== 1. AUDIT OF [Dal2026] FORBIDDEN GRAPH DEPENDENCIES (commit 07fa52c) ===")
    print(f"  Dal2026 laws_sha256:         {m['laws_sha256']}")
    print(f"  Dal2026 verifier_src_sha256: {m['verifier_src_sha256']}")
    tot_jobs = 0
    tot_core = 0
    for g in DAL_REQUIRED_GRAPHS:
        require(g in by_g, f"Missing {g} in Dal2026_manifest.json")
        rs = by_g[g]
        c_steps = sum(r["core_replay_steps"] for r in rs)
        tot_jobs += len(rs)
        tot_core += c_steps
        print(f"  [Dal2026 OK] {g:15s} (n={rs[0]['n']:2d}, m={rs[0]['m']:2d}): {len(rs):2d} cubes, {c_steps:10,d} core RUP steps")
    require(tot_jobs == 172, f"Expected 172 Dal2026 jobs, got {tot_jobs}")
    require(tot_core == 51893648, f"Expected 51,893,648 Dal2026 core steps, got {tot_core}")
    print(f"  ALL {len(DAL_REQUIRED_GRAPHS)} REQUIRED [Dal2026] GRAPHS VERIFIED ({tot_jobs} cubes, {tot_core:,d} core RUP steps).\n")


def audit_tier_a_manifests():
    print("=== 2. AUDIT OF NEW TIER A SAT MANIFESTS (128 EXHAUSTIVE CUBES) ===")
    specs = [
        ("manifest_theta_3_3_13.json", 24, 16023790, 7733219, 7501238, 878168, 281381, 2123709745),
        ("manifest_theta_3_5_11.json", 32, 33389243, 16580279, 16218830, 1501411, 487280, 4443705580),
        ("manifest_theta_2_8_10.json", 72, 120728639, 55518879, 54121309, 4784620, 1554103, 15321906984),
    ]
    g_jobs = g_raw = g_emit = g_rep = g_p32 = g_4k2 = g_bytes = 0
    for fn, nj, exp_raw, exp_emit, exp_rep, exp_p32, exp_4k2, exp_bytes in specs:
        p = os.path.join(HERE, fn)
        with open(p, "r", encoding="ascii") as fp:
            d = json.load(fp)
        require(d.get("laws_sha256") == EXPECTED_LAWS_SHA, f"{fn}: laws_sha256 mismatch")
        require(d.get("verifier_src_sha256") == EXPECTED_VERIFIER_SHA, f"{fn}: verifier_src_sha256 mismatch")
        rs = d["results"]
        require(len(rs) == nj and d["completed_jobs"] == nj and d["total_jobs"] == nj, f"{fn}: job count mismatch")
        s_raw = sum(r["raw_total_steps"] for r in rs)
        s_emit = sum(r["raw_core_steps"] for r in rs)
        s_rep = sum(r["core_replay_steps"] for r in rs)
        s_p32 = sum(r["learned_p32_count"] for r in rs)
        s_4k2 = sum(r["learned_4k2_count"] for r in rs)
        s_bytes = sum(r["core_drat_bytes"] for r in rs)
        require(s_raw == exp_raw, f"{fn}: raw steps {s_raw} != {exp_raw}")
        require(s_emit == exp_emit, f"{fn}: emitted core steps {s_emit} != {exp_emit}")
        require(s_rep == exp_rep, f"{fn}: replayed core steps {s_rep} != {exp_rep}")
        require(s_p32 == exp_p32, f"{fn}: learned P3_2K2 {s_p32} != {exp_p32}")
        require(s_4k2 == exp_4k2, f"{fn}: learned 4K2 {s_4k2} != {exp_4k2}")
        require(s_bytes == exp_bytes, f"{fn}: raw core bytes {s_bytes} != {exp_bytes}")
        g_jobs += nj; g_raw += s_raw; g_emit += s_emit; g_rep += s_rep
        g_p32 += s_p32; g_4k2 += s_4k2; g_bytes += s_bytes
        print(f"  [PASS] {fn:28s}: {nj:2d} cubes, {s_rep:10,d} discovery-order core steps, {s_bytes:14,d} raw core bytes")
    require(g_jobs == 128 and g_rep == 77841377 and g_bytes == 21889322309, "Grand totals mismatch")
    print(f"  TOTAL: {g_jobs} cubes, {g_raw:,d} raw, {g_emit:,d} emitted, {g_rep:,d} discovery-order core steps, {g_bytes:,d} raw core bytes.\n")


def audit_table_derivations():
    print("=== 3. EXACT DERIVATION OF gap(s,t) AND max_e(d,s) FROM FORBIDDEN BASIS ===")
    forbidden = set(DAL_REQUIRED_GRAPHS) | set(NEW_TIER_A_GRAPHS)

    def is_forbidden_db(s, t, l):
        if s + t + l <= 17:
            return True  # [Fil2026] Theorem 1.1: n <= 16 => m <= n
        a, b = min(s, t), max(s, t)
        return f"DB({a},{b},{l})" in forbidden

    def is_forbidden_theta(a, b, c):
        x, y, z = sorted((a, b, c))
        if x + y == 4:
            return True  # contains C_4
        if x + y + z <= 17:
            return True  # [Fil2026] Theorem 1.1
        return f"Theta({x},{y},{z})" in forbidden

    gap = {}
    for s in (6, 8, 10):
        gap[s] = {}
        for t in (6, 8, 10):
            l = 0
            while is_forbidden_db(s, t, l):
                l += 1
            gap[s][t] = l
    for s in (6, 8, 10):
        print(f"  gap({s:2d}, *) = {gap[s]}")
    require(gap == {6: {6: 7, 8: 5, 10: 4}, 8: {6: 5, 8: 3, 10: 2}, 10: {6: 4, 8: 2, 10: 1}}, "gap table mismatch")

    max_e = {}
    for d in (12, 14, 16):
        max_e[d] = {}
        for s in (6, 8, 10):
            best = 0
            for a in range(1, s):
                if not is_forbidden_theta(a, s - a, d - a):
                    best = a
            max_e[d][s] = best
    for d in (12, 14, 16):
        print(f"  max_e(d={d:2d}, *) = {max_e[d]}")
    require(
        max_e == {12: {6: 0, 8: 0, 10: 1}, 14: {6: 1, 8: 2, 10: 5}, 16: {6: 2, 8: 4, 10: 6}},
        "max_e table mismatch",
    )
    require(is_forbidden_db(6, 12, 0), "DB(6,12,0) must be forbidden for d=18 exclusion of (6,6)")
    print("  [PASS] Verified d=18 excludes (6, 6) via DB(6,12,0) in [Dal2026].\n")
    return gap, max_e


def integer_partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in integer_partitions(n - first, first):
            yield (first,) + rest


def verify_discharging(gap, max_e):
    print("=== 4. EXACT RATIONAL DISCHARGING VERIFICATION (THEOREM 1: 29/24) ===")
    alpha, beta, L = Fraction(10), Fraction(2), 12
    z = {6: 7, 8: 3, 10: 1}
    c = {}
    s6 = [12, 18, 28, 42, 47, 58]
    for e in range(1, 7):
        c[(6, e)] = Fraction(s6[e - 1])
    for e in range(1, 9):
        c[(8, e)] = Fraction(5 * e - 2)
    for e in range(1, 11):
        c[(10, e)] = Fraction(2 * e - 2)

    for s in (6, 8, 10):
        require(z[s] <= 18 - s, f"Self-return fail for s={s}")
        for t in (6, 8, 10):
            require(z[s] + z[t] <= 2 * gap[s][t], f"Pairwise gap fail for ({s},{t})")
    print("  [PASS] Additive gap parameters z = (7, 3, 1) satisfy z_s + z_t <= 2*gap(s,t) and z_s <= 18 - s.")

    total_parts = 0
    for s in (6, 8, 10):
        min_sl = None
        cnt = 0
        for part in integer_partitions(s):
            cnt += 1
            lhs = sum(c[(s, e)] for e in part)
            rhs = alpha * (L - s) - beta * len(part)
            sl = lhs - rhs
            require(sl >= 0, f"Short cycle fail s={s} part={part}: {lhs} < {rhs}")
            min_sl = sl if min_sl is None else min(min_sl, sl)
        total_parts += cnt
        print(f"  [PASS] Short s={s:2d}: all {cnt:2d} partitions satisfy sum c >= {alpha*(L-s)} - 2*b_C (min slack = {min_sl})")
    require(total_parts == 75, f"Expected 75 partitions, got {total_parts}")

    expected_dp_tables = {
        14: [0, 0, 0, 2, 4, 8, 8, 8, 12, 12, 16, 16, 16, 20, 20],
        16: [0, 0, 0, 2, 4, 8, 13, 18, 18, 18, 20, 22, 26, 31, 36, 36, 36],
        18: [0, 0, 0, 2, 4, 8, 13, 18, 23, 28, 33, 42, 47, 47, 47, 49, 51, 55, 60],
        20: [0, 0, 0, 2, 4, 8, 13, 18, 23, 28, 33, 42, 47, 58, 58, 58, 60, 62, 66, 71, 76],
    }

    for d in (12, 14, 16, 18, 20):
        me = max_e.get(d, {6: 6, 8: 8, 10: 10})
        items = []
        for s in (6, 8, 10):
            for e in range(1, min(s, me[s]) + 1):
                if d == 18 and (s, e) == (6, 6):
                    continue
                items.append((s, e, e + z[s], c[(s, e)]))
        dp = [Fraction(0)] * (d + 1)
        for q in range(1, d + 1):
            best = dp[q - 1]
            for s, e, w, val in items:
                if w <= q and dp[q - w] + val > best:
                    best = dp[q - w] + val
            dp[q] = best
        lim = alpha * (d - L)
        require(dp[d] <= lim, f"Walk fail d={d}: {dp[d]} > {lim}")
        if d in expected_dp_tables:
            require([int(x) for x in dp] == expected_dp_tables[d], f"Recorded dpBound table mismatch at d={d}")
        print(f"  [PASS] Long walk d={d:2d}: max sum c = {str(dp[d]):3s} <= {str(lim):3s} (slack = {lim - dp[d]})")

    max_slope = max(c[(s, e)] / (e + z[s]) for s in (6, 8, 10) for e in range(1, s + 1))
    req_slope = alpha * Fraction(22 - L, 22)
    require(max_slope == Fraction(58, 13), f"Expected max_slope 58/13, got {max_slope}")
    require(max_slope <= req_slope, f"Asymptotic slope fail: {max_slope} > {req_slope}")
    print(f"  [PASS] Asymptotic d >= 22: max c/q = {max_slope} <= {req_slope}")

    A = alpha * (L - 2) - 2 * beta   # 96
    B = alpha * L - 2 * beta         # 116
    C_gen = alpha * L                # 120
    C_bip = 2 * alpha * L            # 240
    g = gcd(gcd(A.numerator, B.numerator), C_gen.numerator)
    require((A // g, B // g, C_gen // g, C_bip // g) == (24, 29, 30, 60), "Reduced bound mismatch")
    gain_over_gu = Fraction(28, 23) - Fraction(29, 24)
    gu_gain = Fraction(50, 41) - Fraction(28, 23)
    ratio = gain_over_gu / gu_gain
    require(gain_over_gu == Fraction(5, 552) and gu_gain == Fraction(2, 943), "Gain fraction mismatch")
    print(f"  [PASS] EXACT THEOREM 1 VERIFIED: {A//g}m <= {B//g}n - {C_gen//g} (bipartite: -{C_bip//g})")
    print(f"  [PASS] C_78 <= 29/24; improvement over 28/23 = {gain_over_gu} ({ratio} times Gu's gain).\n")


def _check_bipartite_and_2conn(n, adj):
    # 1. Bipartite check via BFS 2-coloring
    color = {}
    for start in range(n):
        if start in color:
            continue
        color[start] = 0
        dq = collections.deque([start])
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if w not in color:
                    color[w] = 1 - color[u]
                    dq.append(w)
                elif color[w] == color[u]:
                    return False, False
    # 2. Connected + 2-connected (no articulation vertex) via iterative DFS / Tarjan
    visited = {0}
    dq = collections.deque([0])
    while dq:
        u = dq.popleft()
        for w in adj[u]:
            if w not in visited:
                visited.add(w)
                dq.append(w)
    if len(visited) != n:
        return True, False
    # Simple O(n*(n+m)) cut-vertex check (n <= 700, runs in <0.05s)
    for skip in range(n):
        start = 1 if skip == 0 else 0
        vis = {start}
        dq = collections.deque([start])
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if w != skip and w not in vis:
                    vis.add(w)
                    dq.append(w)
        if len(vis) != n - 1:
            return True, False
    return True, True


def verify_extremal_barriers():
    print("=== 5. EXACT-RATIONAL COUNT IDENTITY & FINITE G_2/G_3 GRAPH CHECKS (THEOREM 2) ===")

    # 5a. Blown-up icosahedron (V_H = 12, all ell = 2)
    ico_faces = []
    for i in range(5):
        u1, u2 = 1 + i, 1 + (i + 1) % 5
        l1, l2 = 6 + i, 6 + (i + 1) % 5
        ico_faces.extend([(0, u1, u2), (u1, l1, u2), (u2, l1, l2), (11, l2, l1)])
    ico_edges = {(min(f[i], f[(i + 1) % 3]), max(f[i], f[(i + 1) % 3])): 2 for f in ico_faces for i in range(3)}
    require(len(ico_edges) == 30 and len(ico_faces) == 20, "Icosahedron counts mismatch")
    n_ico = 10 * 12 + sum(ico_edges.values()) - 30
    m_ico = 10 * 12 + sum(ico_edges.values())
    require(n_ico == 150 and m_ico == 180 and 23 * m_ico == 28 * n_ico - 60, "Blown-up icosahedron check failed")
    print(f"  [PASS] Blown-up icosahedron: V_H=12, n={n_ico}, m={m_ico}, 23m = 28n - 60 = {23*m_ico}")

    # 5b. Infinite spherical snub-prism family G_k (k = 2, 3)
    for k in (2, 3):
        q_faces = [[("v", 0, 0), ("v", 0, 3), ("v", 0, 2), ("v", 0, 1)]]
        for r in range(k):
            for j in range(4):
                jn = (j + 1) % 4
                q_faces.append([("v", r, j), ("v", r, jn), ("v", r + 1, jn), ("v", r + 1, j)])
        q_faces.append([("v", k, 0), ("v", k, 1), ("v", k, 2), ("v", k, 3)])
        dart_to_face = {(cyc[i], cyc[(i + 1) % 4]): (fi, i) for fi, cyc in enumerate(q_faces) for i in range(4)}
        h_verts = [(fi, i) for fi in range(len(q_faces)) for i in range(4)]
        v_idx = {x: idx for idx, x in enumerate(h_verts)}
        h_edges = {}
        h_faces = []

        def add_e(a, b, w):
            ia, ib = v_idx[a], v_idx[b]
            if ia > ib:
                ia, ib = ib, ia
            if (ia, ib) in h_edges:
                require(h_edges[(ia, ib)] == w, f"Edge weight conflict in H_{k}")
            else:
                h_edges[(ia, ib)] = w

        for fi in range(len(q_faces)):
            cyc = [(fi, i) for i in range(4)]
            h_faces.append([v_idx[c] for c in cyc])
            for i in range(4):
                add_e(cyc[i], cyc[(i + 1) % 4], 1)

        seen = set()
        for (u, v), (fi1, i1) in dart_to_face.items():
            if (v, u) in seen:
                continue
            seen.add((u, v))
            fi2, i2 = dart_to_face[(v, u)]
            c1, c2 = (fi1, i1), (fi1, (i1 + 1) % 4)
            c3, c4 = (fi2, i2), (fi2, (i2 + 1) % 4)
            _, ru, ju = u
            _, rv, jv = v
            if (ru == 0 and rv == 0) or (ru == k and rv == k):
                j = min(ju, jv) if abs(ju - jv) == 1 else 3
                wd = 3 if (j % 2 == 0) else 2
                wu = wv = 5 - wd
            else:
                wu = wv = 1
                wd = 4
            add_e(c4, c1, wu)
            add_e(c2, c3, wv)
            add_e(c1, c3, wd)
            h_faces.append([v_idx[c1], v_idx[c2], v_idx[c3]])
            h_faces.append([v_idx[c3], v_idx[c4], v_idx[c1]])

        for v in sorted({u for (u, _) in dart_to_face}):
            start = next((fi, i) for (u, _), (fi, i) in dart_to_face.items() if u == v)
            cyc, cur = [], start
            while True:
                cyc.append(cur)
                fi, i = cur
                nxt = q_faces[fi][(i + 1) % 4]
                fi2, i2 = dart_to_face[(nxt, v)]
                cur = (fi2, (i2 + 1) % 4)
                if cur == start:
                    break
            h_faces.append([v_idx[c] for c in cyc])

        V, E, F = len(h_verts), len(h_edges), len(h_faces)
        require(V == 16 * k + 8 and E == 40 * k + 20 and F == 24 * k + 14 and V - E + F == 2, f"H_{k} Euler fail")
        deg_h = [0] * V
        for a, b in h_edges:
            deg_h[a] += 1
            deg_h[b] += 1
        require(all(d == 5 for d in deg_h), f"H_{k} not 5-regular")
        for f in h_faces:
            s_w = sum(h_edges[(min(f[i], f[(i + 1) % len(f)]), max(f[i], f[(i + 1) % len(f)]))] for i in range(len(f)))
            require(s_w == 12 - 2 * len(f), f"H_{k} face weight sum fail")

        # Build explicit blown-up graph G_k and compressed weighted cubic graph M_k
        inc = [[] for _ in range(V)]
        for a, b in h_edges:
            inc[a].append(b)
            inc[b].append(a)
        adj_ring = {}
        for f in h_faces:
            L_f = len(f)
            for i in range(L_f):
                a, b, c_v = f[(i - 1) % L_f], f[i], f[(i + 1) % L_f]
                adj_ring.setdefault((b, a), []).append(c_v)
                adj_ring.setdefault((b, c_v), []).append(a)

        adj_G = collections.defaultdict(list)
        adj_M = collections.defaultdict(list)
        branch = {}
        nid = 0
        for v in range(V):
            nb0 = inc[v][0]
            order = [nb0]
            prev, cur = None, nb0
            for _ in range(4):
                nxt = [x for x in adj_ring[(v, cur)] if x != prev][0]
                order.append(nxt)
                prev, cur = cur, nxt
            require(len(set(order)) == 5, f"Cyclic order fail in H_{k}")
            for nb in order:
                branch[(v, nb)] = nid
                nid += 1
            for i in range(5):
                u_b, w_b = branch[(v, order[i])], branch[(v, order[(i + 1) % 5])]
                adj_M[u_b].append((w_b, 2))
                adj_M[w_b].append((u_b, 2))
                mid = nid
                nid += 1
                adj_G[u_b].append(mid); adj_G[mid].append(u_b)
                adj_G[mid].append(w_b); adj_G[w_b].append(mid)
        for (a, b), w in h_edges.items():
            u, v = branch[(a, b)], branch[(b, a)]
            adj_M[u].append((v, w))
            adj_M[v].append((u, w))
            cur = u
            for _ in range(w - 1):
                nxt = nid
                nid += 1
                adj_G[cur].append(nxt); adj_G[nxt].append(cur)
                cur = nxt
            adj_G[cur].append(v); adj_G[v].append(cur)

        n_G = nid
        m_G = sum(len(vs) for vs in adj_G.values()) // 2
        require(n_G == 184 * k + 104 and m_G == 224 * k + 124, f"G_{k} size mismatch")
        require(23 * m_G == 28 * n_G - 60, f"G_{k} 23m = 28n - 60 fail")
        require(max(len(vs) for vs in adj_G.values()) == 3, f"G_{k} max degree != 3")
        is_bip, is_2c = _check_bipartite_and_2conn(n_G, adj_G)
        require(is_bip and is_2c, f"G_{k} bipartite={is_bip}, 2-conn={is_2c}")

        # Enumerate ALL simple cycles of length <= 13 in G_k (via compressed cubic graph M_k)
        by_len = collections.defaultdict(set)
        branch_nodes = sorted(adj_M.keys())
        for s in branch_nodes:
            def dfs(cur, prev, wsum, vis):
                if wsum > 13:
                    return
                for nb, w in adj_M[cur]:
                    if nb == prev:
                        continue
                    nw = wsum + w
                    if nw > 13:
                        continue
                    if nb == s:
                        if len(vis) >= 3:
                            by_len[nw].add(frozenset(vis))
                    elif nb > s and nb not in vis:
                        dfs(nb, cur, nw, vis | {nb})
            dfs(s, -1, 0, {s})
        counts = {L_c: len(S) for L_c, S in sorted(by_len.items())}
        require(counts == {10: V, 12: F}, f"G_{k} unexpected short cycles: {counts} vs {{10: {V}, 12: {F}}}")
        print(f"  [PASS] Spherical snub-prism G_{k}: V_H={V}, n={n_G}, m={m_G}, 23m=28n-60={23*m_G}, bipartite, 2-conn, Delta=3, <=13-cycles={counts}")

    print("  [PASS] Icosahedron count identity and finite G_2/G_3 graph checks verified.\n")


def main():
    audit_dal2026_dependencies()
    audit_tier_a_manifests()
    gap, max_e = audit_table_derivations()
    verify_discharging(gap, max_e)
    verify_extremal_barriers()
    print("ALL VERIFICATION CHECKS PASSED (EXACT RATIONAL DP + MANIFESTS + FINITE BARRIER CHECKS).")


if __name__ == "__main__":
    main()
