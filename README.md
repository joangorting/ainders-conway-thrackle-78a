# A 29/24 Upper Bound for the Conway Thrackle Constant and Extremal Discharging Barriers — `v1.0.0` Verification Package (Tao Constant `78a`)

- **Author:** Anders Houlberg (`ORCID: 0009-0001-5943-3957`, `anders@ainders.dk`, Ainders Math Lab, Copenhagen)
- **Release:** `v1.0.0` (17 December 2026)
- **Zenodo Version DOI:** https://doi.org/10.5281/zenodo.25348904
- **GitHub Repository:** https://github.com/joangorting/ainders-conway-thrackle-78a
- **Verification Archive:** `tao_78a_v1_0_0_verification.zip`
- **Licensing:** Code, manifests, and Lean 4.34.1 formalizations under MIT (`LICENSE`, preserving Brian Daley's complete unmodified upstream MIT license notice for the 5 verbatim reused `[Dal2026]` files); manuscript text and tables (`main.pdf`, `main.tex`, `references.bib`) under CC BY 4.0.
- **Release provenance (`RC3 -> v1.0.0`):** Relative to the frozen, independently audited RC3 verification archive (`tao_78a_rc3_verification.zip`, SHA-256 `5119368878d7017274870febb18e31e691123ec2086255fd75d7c4844c86805f`), `v1.0.0` applies only the optional Table~1 size qualifier (`$n \ge 6$` on the final two additive rows in `main.tex`) and a bounded identifier update inserting the Zenodo DOI, GitHub repository URL, and `v1.0.0` release metadata into `main.tex` and `README.md`, with `main.pdf` deterministically rebuilt and `SHA256SUMS.txt` regenerated. All 22 other files (all 5/5 `lean_bundle/*` files, all 4 JSON manifests, `EXTERNAL_PROOFS_SHA256SUMS.txt`, `PROOFS_TARBALLS_SHA256SUMS.txt`, `verify_drat_bwd.c`, `test_verifier_soundness.sh`, all 5 verbatim `[Dal2026]` files, `LICENSE`, `references.bib`, `sample_rup_smoke/*`, and all 4 authored Python scripts) and all 3 companion proof tarballs (`6,065,943,040` bytes) remain 100% SHA-256 byte-identical to RC3.
- **Cross-machine SAT replay boundary:** The full 128/128 live backward-core RUP replay (`77,841,357` canonical replay steps vs `77,841,377` discovery-order manifest steps across 384 files) was executed on macOS arm64 (Apple Silicon Mac Studio). An independent external Linux x86-64 review verified all 384/384 tarball SHA-256 digests, re-audited all Python/Lean/C checks, and spot-replayed 4 selected cubes (1 per graph plus the single `static_fallback` exception cube `Theta_3_3_13_orb1_v1_s10` yielding `171,479` canonical vs `171,499` discovery-order steps); no claim is made of a full 128-cube Linux re-run.

## Main Results

- **Theorem 1 ($C_{78} \le 29/24$):** Every finite simple planar thrackle on $n$ vertices and $m$ edges satisfies $24m \le 29n$ ($n \ge 1$), $24m \le 29n - 30$ ($n \ge 6$), and $24m \le 29n - 60$ (bipartite, $n \ge 12$), establishing $C_{78} \le 29/24 = 1.2083333333\dots$ ($-\frac{5}{552}$ below `[Gu2026]`'s $28/23$, $4.27\times$ Gu's gain over `[Dal2026]`'s $50/41$).
- **Theorem 2 (Extremal Discharging Barriers for the Relaxed Sector-Walk Classes):**
  Applies to finite connected bipartite subcubic planar graphs of minimum degree $2$ and girth at least $6$, equipped with the all-twisted sector system ($f \ge m - n + 2$, witnessed with $f = m - n + 2$ by reversing the cyclic rotation at every vertex of one bipartition of a spherical embedding). Makes no impossibility claim about arguments using additional necessary conditions of thrackle drawings.
  1. An infinite family $G_k$ ($k \ge 2$) of finite $2$-connected, bipartite, subcubic planar graphs on $S^2$ (blown-up snub of the $1 \times 1 \times k$ cube stack) with $n = 184k+104$, $m = 224k+124$, $23m = 28n - 60$, girth $10$, and every minimal bicycle having $n' \ge 19, m' \ge 20$ — showing that no inequality $m \le cn + A$ with fixed $c < 28/23$ and fixed $A$ follows from these relaxed hypotheses plus exclusion of $n \le 18$ bicycles and $\DB(10,10,0)$ alone.
  2. Once-subdivided $k \times k$ ($k \ge 2$) hexagonal grid patches ($m/n = 6/5 - O(1/k) \to 6/5$, girth $12$, smallest bicycle $\Theta(2,10,10)$ at $(21,22)$) — showing that no inequality $m \le cn + A$ with fixed $c < 6/5$ and fixed $A$ follows from these relaxed hypotheses plus $n \le 20$ bicycle exclusions alone.
- **Theorem 3 (3 New Certified Forbidden Graphs):** Non-thrackleability of $\Theta(3,3,13)$ ($24$ cubes), $\Theta(3,5,11)$ ($32$ cubes), and $\Theta(2,8,10)$ ($72$ cubes), certified across $128/128$ exhaustive cubes ($77{,}841{,}357$ canonical backward-core RUP steps; $77{,}841{,}377$ discovery-order manifest steps; $384$ files packaged in three companion tarballs totaling $6.07$\,GB, of which $5.97$\,GB are compressed `.xz` proofs).

## Contents of `tao_78a_v1_0_0_verification.zip`

- `main.pdf` (deterministic Tectonic 0.17.0 on macOS arm64, `SOURCE_DATE_EPOCH=1797379200`, `TZ=UTC`, 0 diagnostics, two-build byte-identical)
- `main.tex`, `references.bib` (17 cited references; 0 missing, 0 uncited)
- `lean_bundle/`: Standalone **pure-`Init` Lean 4.34.1** package (zero Mathlib, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`; formalizes the discharging arithmetic, parity hub law, abstract RUP/orbit soundness, and barrier Euler identities; graph/topology bridges remain paper proofs and external certificates):
  - `lean-toolchain` (`leanprover/lean4:v4.34.1`)
  - `lakefile.toml`
  - `ConwayThrackle29_24.lean` (44 theorems)
  - `AuditAxioms.lean` (`#print axioms` audit of all 44 theorem declarations; standard axioms only)
  - `DpAudit.lean` (direct kernel evaluation of `dpBound` for $d = 14, 16, 18, 20$)
- `verify_tier_a_discharging.py`: Float-free, exact-`Fraction` Python 3 stdlib verifier (0 `ast.Assert`, 0 `float(...)` calls, strictly refuses `-O`/`-OO`): audits all 17 `[Dal2026]` dependencies and all 3 Tier A manifests, derives `gap`/`max_e`, checks all 75 short-cycle partitions, runs exact-rational DP checks against recorded tables, verifies asymptotic slope `58/13 <= 50/11`, and checks the blown-up icosahedron count identity and finite $G_2, G_3$ graphs.
- `verify_c6_orbits.py`: Standalone float-free, zero-dependency Python 3 stdlib verifier (0 `ast.Assert`, refuses `-O`/`-OO`, no PySAT): independently enumerates all 16 spherical $C_6$ maps via pure-Python DPLL, verifies all 8 actions of $\mathrm{Aut}(\Theta(3,3,13)) \times \langle R \rangle \cong \mathbb{Z}_2^3$ and orbit sizes `(4, 4, 8)`, and checks every single one of the 24 `c6_lits` representatives in `manifest_theta_3_3_13.json`.
- `verify_lean_dp_match.py`: Standalone float-free Python 3 stdlib verifier (0 `ast.Assert`, refuses `-O`/`-OO`) that executes `lake env lean DpAudit.lean` and compares Lean's live evaluated `dpBound` tables directly against freshly computed Python DP tables.
- `verify_drat_bwd.c` & `test_verifier_soundness.sh`: Strict C11 zero-dependency backward-core RUP verifier (preserved verbatim from `[Dal2026]` commit `07fa52c`, SHA-256 `448ded23e95e22c05056af18ea5bfd5a55a88e70739c62ed383ae8cad34b54ac`) and its 12-check adversarial soundness suite.
- `replay_tier_a.py`, `Dal2026_thrackle_encoder.py`, `Dal2026_laws_4edge.json`: Hardened zero-PySAT, zero-SAT-solver replayer (checking `VERIFIED_BWD_RUP_OK`, exact `total_steps == raw_core_steps` on all 128 cubes, and exact `core_steps` on all 128 cubes — matching `core_replay_steps` on all 104 `static`-mode cubes and 23/24 `static_fallback` cubes, with the single `static_fallback` cube `Theta_3_3_13_orb1_v1_s10` visiting `171,479` vs discovery-order `171,499` backward-marked steps under canonical `P3_2K2`-before-`4K2` clause ordering; for $\Theta(3,3,13)$ the replayer checks branch-label coverage while `verify_c6_orbits.py` independently verifies the $C_6$ orbit proof) and 4-edge genus-0 law table (`SHA-256: 2ae9ef5721a65ceb31694ea025362db3b5c15094af711a100148a5568d400b17`).
- `Dal2026_manifest.json` & `manifest_theta_3_3_13.json`, `manifest_theta_3_5_11.json`, `manifest_theta_2_8_10.json`: Complete per-cube SHA-256 and step-count ledgers for all 17 upstream `[Dal2026]` graphs and all 128 new Tier A cubes.
- `sample_rup_smoke/DB_6_6_0.cnf.xz` & `DB_6_6_0.core.drat.xz`: Lightweight live 4-edge planar thrackle backward-core RUP smoke test (`DB(6,6,0)`, $n=11, m=12$, `962` core steps, replays in `< 0.2s`). *(Note: the smallest compressed Tier A proof, `Theta_3_3_13_orb0_v1_s10.core.drat.xz`, is `10.50 MB` compressed and therefore resides in the companion `theta_3_3_13_proofs.tar` tarball rather than this `< 2 MB` lightweight review ZIP.)*
- `PROOFS_TARBALLS_SHA256SUMS.txt` & `EXTERNAL_PROOFS_SHA256SUMS.txt`: Full 64-hex SHA-256 manifests for the 3 companion tarballs (`6.07 GB` = `6,065,943,040` bytes total) and all 384 individual files (`.core.drat.xz` totaling `5.97 GB` = `5,968,604,520` bytes, plus `.p32.json` and `.4k2.json` across 128 cubes) of the external proof archive.
- `LICENSE`, `SHA256SUMS.txt`: MIT (code/data, including Brian Daley's complete unmodified upstream MIT license notice for the 5 verbatim reused files) + CC BY 4.0 (manuscript) license and integrity manifest covering every shipped file in this archive.

## External 384-File Proof Archive Retrieval (`6.07 GB` tarballs / `5.97 GB` `.xz` proofs)

All 384 external proof files are packaged into three store-only tarballs (`6,065,943,040` bytes total; `.xz` proofs alone `5,968,604,520` bytes) preserving the exact directory layout (`theta_3_3_13/`, `theta_3_5_11/`, `theta_2_8_10/`):

- `theta_3_3_13_proofs.tar` (`583 MB` tar / `571 MB` `.xz`, 72 files / 24 cubes)
- `theta_3_5_11_proofs.tar` (`1.20 GB` tar / `1,179 MB` `.xz`, 96 files / 32 cubes)
- `theta_2_8_10_proofs.tar` (`4.28 GB` tar / `4,219 MB` `.xz`, 216 files / 72 cubes)

**Retrieval locations:**
- **Zenodo `v1.0.0` (canonical unsplit archive):** https://doi.org/10.5281/zenodo.25348904 — all three unsplit companion tarballs (`theta_3_3_13_proofs.tar`, `theta_3_5_11_proofs.tar`, `theta_2_8_10_proofs.tar`) alongside `tao_78a_v1_0_0_verification.zip` and `main.pdf`.
- **GitHub Release `v1.0.0`:** https://github.com/joangorting/ainders-conway-thrackle-78a/releases/tag/v1.0.0 — hosts `theta_3_3_13_proofs.tar`, `theta_3_5_11_proofs.tar`, and `theta_2_8_10_proofs.tar` split into three 1.5 GB parts (`theta_2_8_10_proofs.tar.partaa`, `partab`, `partac`) to fit GitHub's 2 GB per-asset limit. Reassemble via `cat theta_2_8_10_proofs.tar.parta* > theta_2_8_10_proofs.tar` and verify against `PROOFS_TARBALLS_SHA256SUMS.txt` (`3e2d25b6edc30ae6fe768733eba290c39723ca185377747507791daba4651736`) and `GITHUB_RELEASE_SHA256SUMS.txt`.

## Quick Verification (Linux or macOS; Requires Python 3, C11 Compiler, and `xz`; Zero External Python Packages)

1. Verify archive integrity:

       shasum -a 256 -c SHA256SUMS.txt

2. Run float-free exact-rational discharging/DP/manifest/barrier checks and standalone $C_6$ orbit verification:

       python3 -I -S -B verify_tier_a_discharging.py
       python3 -I -S -B verify_c6_orbits.py

3. Compile the strict C11 backward-core RUP verifier, run all 12 adversarial soundness tests, audit all 128 cube branch labels + symmetry maps, and run the live 4-edge thrackle `DB(6,6,0)` RUP replay (note: `replay_tier_a.py` invokes the `xz` CLI for streaming decompression of `.xz` files):

       cc -std=c11 -O3 -Wall -Wextra -Werror -Wconversion -Wshadow -DNDEBUG verify_drat_bwd.c -o verify_drat_bwd
       ./test_verifier_soundness.sh ./verify_drat_bwd
       python3 -I -S -B replay_tier_a.py --graph all --manifests-only --smoke --verifier ./verify_drat_bwd

4. **Full 128/128 live external RUP archive replay** (from the 3 companion tarballs):

       shasum -a 256 -c PROOFS_TARBALLS_SHA256SUMS.txt
       mkdir -p <PROOFS_DIR>
       for t in theta_3_3_13_proofs.tar theta_3_5_11_proofs.tar theta_2_8_10_proofs.tar; do
         tar -xf "$t" -C <PROOFS_DIR>
       done
       (cd <PROOFS_DIR> && shasum -a 256 -c /absolute/path/to/EXTERNAL_PROOFS_SHA256SUMS.txt)
       python3 -I -S -B replay_tier_a.py --graph all --proofs-dir <PROOFS_DIR> --verifier ./verify_drat_bwd --workers 8

5. **Pure-`Init` Lean 4.34.1 kernel replay & live Lean/Python DP cross-check** (inside `lean_bundle/`, zero Mathlib download required):

       (cd lean_bundle && lake --wfail build)
       (cd lean_bundle && lake env leanchecker -v --fresh ConwayThrackle29_24)
       (cd lean_bundle && lake env leanchecker -v --fresh AuditAxioms)
       python3 -I -S -B verify_lean_dp_match.py

6. **Local PDF rebuild** (Tectonic 0.17.0). Archive the TeX bundle as well as the binary for cross-platform comparison. Byte identity was tested within the reference macOS environment.

       SOURCE_DATE_EPOCH=1797379200 TZ=UTC tectonic --chatter default main.tex

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
