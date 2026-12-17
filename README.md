# Certified Multi-Spin $\mathrm{SE}(3)$ Upper Bound for Congruent Packings of Regular Dodecahedra (`Tao 102c` — `v1.0.0`)

- **Author:** Anders Houlberg (`ORCID: 0009-0001-5943-3957`, `anders@ainders.dk`, Ainders Math Lab, Copenhagen)
- **Release:** `v1.0.0` (17 December 2026)
- **Zenodo Version DOI:** https://doi.org/10.5281/zenodo.25345643
- **GitHub Repository:** https://github.com/joangorting/ainders-dodecahedron-packing-102c
- **Verification Archive:** `tao_102c_v1_0_0_verification.zip`
- **Licensing:** Code, certificates, and Lean 4.34.1 formalizations under MIT (`LICENSE`, preserving Chucheng Xiang's MIT License on adapted `proof_s28_s5` code from `xccElephant/dodecahedron-packing-bounds` `@8ee13e8`); manuscript text and tables under CC BY 4.0.

This release presents a computer-assisted upper bound for arbitrary congruent packings of regular dodecahedra $D \subset \mathbb{R}^3$ (allowing arbitrary translations and independent rotations in $\mathrm{SO}(3)$).

**Headline Certified Bound:**
$$\delta_{\max}(D) < 0.954935584 \qquad \bigl(\text{exact raw upper bound } R < 0.94075360563,\quad \varepsilon = \tfrac{1}{200}\bigr)$$

- **Exact volume:** $\operatorname{vol}(D) = \sqrt{13000 - 5800\sqrt{5}} = 5.550291028515510269\ldots$ (certificate uses conservative rational upper bound $V_+ = 5.550291401190665$).
- **Exact dilation arithmetic:** $R \cdot (201/200)^3 = 0.954935583823894544\ldots < 0.954935584$.
- **Comparison:** Improves the current merged `teorth/optimizationproblems` `102c` table entry `0.974381684617*` (Devin Wright / `d3lefts`, `[NW2026-102c]`, PR `#1028`, merged 17 Dec 2026, commit `8e319f4f`) by `0.019446100617` (`1.945` percentage points), Xiang's starred bound (`0.974382123*`, [aiXiv:2612.04086](https://aixiv.online/html/2612.04086v1)) by `0.019446539`, and the classical unstarred Torquato–Jiao spherical-envelope bound (`0.9811621059555... < 0.981162106`), bringing cumulative gap closure toward the Betke–Henk optimal lattice density $(5+\sqrt{5})/8 \approx 0.904508497$ to `> 34.2%` (`25.37` percentage points in this new step alone, `~2.87x` Xiang's `8.84%` step). Under the Tao registry policy, newly submitted bounds carry a provisional asterisk until confirmed by an independent human reviewer.

**Release provenance (`RC3 -> v1.0.0`):** Relative to the frozen, independently audited RC3 verification archive (`tao_102c_rc3_verification.zip`, SHA-256 `e70053160371e073bab05dc14b30999fbb9dc2c843f2b17059d5f36528ca8de8`), `v1.0.0` applies only a bounded identifier update inserting the Zenodo DOI, GitHub repository URL, and `v1.0.0` release metadata into `paper/main.tex` and `README.md`, with `paper/main.pdf` deterministically rebuilt and `SHA256SUMS.txt` regenerated. All 32 locked RC2/RC3 files (`cert_102c_record.json`, `cert_102c_turbo_sub955.h`, `certify_102c_tm3.cpp`, `verify_exact_102c_record.py`, `verify_shards_102c.py`, `paper/references.bib`, `LICENSE`, all 11 files in `lean_bundle/`, and all 14 files in `logs_sub955/`) plus `audit_fma.py` and `compare_slabs.py` (34/34 files) remain 100% SHA-256 byte-identical to RC3.

**Verification scope & cross-machine replay boundary:**
- **Lean 4.34.1 (`lean_bundle/`):** Certifies all-spin harmonicity and Bombieri reproducing identities over $\mathbb{Q}^3$, exact-$\mathbb{Q}$ Bareiss/$LDL^\top$ soundness and strict positivity of all 46/46 embedded witness pivots, exact binomial slab re-centering, exact $\mathbb{Q}(\sqrt{5})$ dot-product identities on unnormalized icosahedral axes, integer enclosures for $V_+$ and $P_-^2 < \pi_-^3$, and the conditional rational arithmetic wrapper (zero Mathlib, zero `sorry`, zero `native_decide`, standard core axioms only). Embedded literals are linked externally to JSON; the real-axis density extension, $\operatorname{vol}(D)^2$, Machin $\pi_- < \pi$, and the real packing inequality lie outside Lean.
- **Standalone Python 3 exact verification (`verify_exact_102c_record.py`, `verify_shards_102c.py`):** Independently recomputes all 558 exact Stein contractions into 62 angular groups, 46/46 exact $LDL^\top$ pivots, exact $\mathbb{Q}(\sqrt{5})$ domain-covering constants, all $744 + 12{,}834$ outward-rounded intervals, zero-ULP-gap IEEE-754 hex slab chaining, exact binary-tree identities, and live SHA-256 provenance binding.
- **C++17 zero-FMA `FE_UPWARD` interval arithmetic (`certify_102c_tm3.cpp`, `logs_sub955/`):** Certifies $P(x,R) \le 0$ across all 10/10 slabs covering $[2.0099,\infty) \times \mathcal{C}_{I_h} \times V_I$ (`624,151,110` visited nodes excluding domain rejections, `320,358,069` terminal boxes, `uncert = 0`, `FMA_CNT = 0`). The complete 10/10 production run (`624,151,110` nodes) was executed on Machine #1 (Apple Silicon ARM64 Mac Studio, Apple Clang 21.0.0); the 4 heaviest slabs (slabs 0, 4, 5, 6 = `577,290,522` nodes, 92.5% of total) were independently replayed with bit-exact counter agreement on Machine #2 (Primary Apple Silicon Mac Studio); and an independent external Linux x86-64 GCC 14.2.0 (`-mno-fma`, 0 FMA, 973 FP muls) audit spot-replayed slabs 2 and 8 (`5,988,700` nodes) with exact counter agreement. No claim is made of a full Linux re-run of all 624M nodes.
- **Pen-and-paper proofs (`paper/main.pdf`):** Prove the symmetrized $\mathrm{SE}(3)$ Cohn–Elkies inequality, the polynomial density extension of the harmonic kernel from $\mathbb{Q}^3$ to real axes and rotations, the closed fundamental-domain cover, and the floating-point rounding budget.

## Contents

- `paper/main.tex`, `paper/references.bib`, `paper/main.pdf`: Self-contained manuscript compiled via Tectonic 0.17.0 with 0 diagnostics and byte-identical repeat builds in the reference macOS environment (`TZ=UTC SOURCE_DATE_EPOCH=1797508800`).
- `lean_bundle/`: **Pure-`Init` Lean 4.34.1 formalization (`Tao102c`)** — zero Mathlib dependency, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`, `lake env leanchecker -v --fresh Tao102c` PASS, standard core axioms only:
  - `Tao102c/RatUtil.lean`: Exact rational arithmetic, finite sums, powers, factorials, binomial coefficients, rational 3D vectors/matrices.
  - `Tao102c/LegendreKernel.lean`: All-spin harmonicity and Bombieri reproducing kernel over rational coordinates (`ℚ^3`, covering rational unit families such as `O_h` `E_3`; extension to real unit axes such as `I_h` `M_6` and real rotations `SO(3)` is proved on paper by polynomial density in Section 3).
  - `Tao102c/ExactLDLT.lean`: General exact-`ℚ` `LDL^T` positive-definiteness theorems and soundness proof of the pure-kernel exact-integer Bareiss checker.
  - `Tao102c/SlabRecenter.lean`: Exact binomial re-centering identity `recenterEvenPolyQ_eval_eq` for all degrees $M$.
  - `Tao102c/SymmetryAndGeometry.lean`: Exact `ℚ(√5)` dot-product checks on unnormalized icosahedral axes (`(m_i · m_j)^2 = 1/5`), orthonormal octahedral axes, arithmetic products for group orders (`120 × 60 = 7200`, `2 × 48 × 24 = 2304`), and pure-integer squaring checks for `13000 - 5800√5 < V_+^2` and `pi32_lo^2 < pi_lo^3`.
  - `Tao102c/Cert102c.lean`: Embeds the exact integer witness blocks `W_int` (`DEN = 10^28`) and precomputed exact Stein Gram matrices (`D_G = 896,000`) and `v0_S0` (externally linked to `cert_102c_record.json`), certifies all `46/46` rational pivots strictly positive inside the Lean kernel, checks exact rational bounds and improvement inequalities, and provides the rational arithmetic wrapper `tao_102c_conditional_packing_bound`.
  - `check_axioms.lean`: Standalone `#print axioms` audit script for all 26 core theorems.
- `cert_102c_record.json`: Immutable exact rational witness (`DEN = 10^28`, `sa = 7/8`, `eps = 1/200`, bit-for-bit identical to RC1). Note: trailing `sealed_*` float fields (including `sealed_max_6d_val = 1.38e-5` from an early coarse unfiltered pre-pass) are unused exploratory metadata and do not enter any verification gate.
- `cert_102c_turbo_sub955.h`: Exact-`ℚ` outward-rounded + dyadic slab-midpoint re-centered C++ header (`744` raw + `12,834` slab-recentered intervals, bit-for-bit identical to RC1).
- `verify_exact_102c_record.py`: Standalone Python 3 stdlib-only verifier (rejects `-O`/`-OO`): 46/46 exact `LDL^T`, exact `ℚ(√5)` volume & bound, independent 558-pair Stein contraction, exact `ℚ(√5)` domain-covering constants (`A_MAX_HI`, `B_MAX_HI`, `T_I_HI`, all 18 `M6_IV`), `min_kt`/`max_kt` & group indices, and all `744 + 12,834` intervals.
- `verify_shards_102c.py`: Standalone Python 3 stdlib-only slab-coverage & provenance verifier (rejects `-O`/`-OO`): checks exact IEEE-754 hex slab chaining from `2.01` to `+inf`, exact binary-tree count identities (`nodes + dom == 2*(neg + ov + dom) - 2304`), non-triviality, and live SHA-256 binding of `cert_102c_record.json`, `cert_102c_turbo_sub955.h`, `certify_102c_tm3.cpp`, and `logs_sub955/RUN_PROVENANCE.json`.
- `certify_102c_tm3.cpp`: Hardened zero-FMA (`FMA_CNT = 0`), hardware-`FE_UPWARD` C++17 6D `TM3` branch-and-bound certifier with compile-time `FLT_EVAL_METHOD == 0` / no-fast-math guards, per-thread `start_tm()`/`finish_tm()` rounding and exception checks, inverse-hull guards, non-finite upper-bound abort, exit code `3` on partial/capped/empty runs, and cryptographic `PROVENANCE` log output.
- `audit_fma.py`: Standalone Python 3 stdlib-only disassembly verifier (rejects `-O`/`-OO`, unreadable binaries, missing FP multiplications, and any fused multiply-add instruction; verified on macOS ARM64 Apple LLVM 21.0.0 and Linux x86-64 GCC 14.2.0).
- `compare_slabs.py`: Standalone Python 3 stdlib-only slab-replay comparator verifying coverage endpoints, provenance hashes, and full binary-tree counters against the locked RC2 reference logs in `logs_sub955/`.
- `logs_sub955/`: Complete locked RC2 10-slab logs (`slab_0.log`..`slab_9.log`, `624,151,110` visited nodes excluding outside-domain rejections, `320,358,069` terminal boxes, `16,187,139` internal `skip` splits, `uncert = 0`), plus `RUN_PROVENANCE.json`, `FMA_AUDIT.log`, `EXACT_VERIFY.log`, and `SLAB_SUMMARY.log`. Note: the same deterministic `2,000`-point (`srand(20261212)`) diagnostic smoke test is repeated at the start of each slab run.
- `LICENSE`: Dual licensing notice preserving Chucheng Xiang's MIT copyright notice (for adapted `proof_s28_s5` code) and CC BY 4.0 (for manuscript text and tables).
- `SHA256SUMS.txt`: Cryptographic SHA-256 manifest of all files in this `v1.0.0` release. All 32 locked RC2/RC3 evidence files (`cert_102c_record.json`, `cert_102c_turbo_sub955.h`, `certify_102c_tm3.cpp`, `verify_exact_102c_record.py`, `verify_shards_102c.py`, `paper/references.bib`, `LICENSE`, all `logs_sub955/*`, and all `lean_bundle/*`) plus `audit_fma.py` and `compare_slabs.py` are 100% SHA-256 byte-identical to RC3.

## Independent Verification Commands

1. **Verify cryptographic manifest:**
   ```bash
   shasum -a 256 -c SHA256SUMS.txt
   ```
2. **Run standalone Python `Fraction` exact verifier (omit `-O`/`-OO`):**
   ```bash
   python3 -I -S -B verify_exact_102c_record.py cert_102c_record.json cert_102c_turbo_sub955.h
   ```
3. **Verify zero-ULP-gap 10-slab IEEE-754 hex chain, tree identities, and SHA-256 provenance:**
   ```bash
   python3 -I -S -B verify_shards_102c.py cert_102c_record.json logs_sub955
   ```
4. **Verify Lean 4.34.1 formalization (zero Mathlib download, fresh kernel replay + axiom audit):**
   ```bash
   (cd lean_bundle && lake --wfail build && lake env leanchecker -v --fresh Tao102c && lake env lean check_axioms.lean)
   ```
5. **Local manuscript PDF rebuild (Tectonic 0.17.0).** Archive the TeX bundle as well as the binary for cross-platform comparisons.
   ```bash
   (cd paper && TZ=UTC SOURCE_DATE_EPOCH=1797508800 tectonic main.tex)
   ```
6. **Compile & strict zero-FMA audit of the hardened C++17 `TM3` certifier:**
   ```bash
   HDR_SHA=$(shasum -a 256 cert_102c_turbo_sub955.h | awk '{print $1}')
   SRC_SHA=$(shasum -a 256 certify_102c_tm3.cpp | awk '{print $1}')
   # ARM64 / Apple Clang (add -mno-fma on x86-64 GCC):
   clang++ -O2 -std=c++17 -frounding-math -ffp-contract=off -pthread \
     -DCERT_HEADER=\"cert_102c_turbo_sub955.h\" \
     -DCERT_HDR_SHA256=\"$HDR_SHA\" -DCERT_SRC_SHA256=\"$SRC_SHA\" \
     certify_102c_tm3.cpp -o certify_102c_tm3
   # Reject unreadable output, absent FP multiplies and any detected FMA.
   python3 -I -S -B audit_fma.py --test
   python3 -I -S -B audit_fma.py ./certify_102c_tm3
   ```
   The optional second argument selects the objdump executable. This disassembly check is necessary but does not establish rounding semantics or binary equivalence.

7. **Replay the slabs from the verification root** (Bash, after step 6). Keep fresh logs separate from the reference set. The production commands and hashes are in `logs_sub955/RUN_PROVENANCE.json`.

   ```bash
   set -eu
   OUT=$(mktemp -d)
   sha256sum ./certify_102c_tm3 > "$OUT/binary.sha256" || shasum -a 256 ./certify_102c_tm3 > "$OUT/binary.sha256"
   edges=(2.0099 2.30 2.45 2.60 3.20 3.70 4.30 5.00 5.55 6.50)
   for i in {0..8}; do
       ./certify_102c_tm3 "${edges[i]}" "${edges[i+1]}" --depth 56 --threads 8 > "$OUT/slab_$i.log" 2>&1
   done
   ./certify_102c_tm3 --tail 6.50 --depth 56 --threads 8 > "$OUT/slab_9.log" 2>&1
   python3 -I -S -B compare_slabs.py . "$OUT"/slab_{0..9}.log
   ```
   The comparison expects identical coverage and counters. A mismatch warrants investigation. This diagnostic supplements the two mathematical and provenance checks in steps 2 and 3. A short test can restrict the loop to `2 8`, omit the tail and compare only `"$OUT"/slab_{2,8}.log`.

## Provenance and License

The C++ certifier (`certify_102c_tm3.cpp`) and both Python verification scripts (`verify_exact_102c_record.py`, `verify_shards_102c.py`) adapt Chucheng Xiang's MIT-licensed `proof_s28_s5` implementation from `xccElephant/dodecahedron-packing-bounds` v1.0.0 (commit `8ee13e8`). The core zero-FMA `TM3` engine is Xiang's; this release contributes the expanded `S0+S1+S3+S5` witness, exact-`ℚ` slab re-centering and runtime/provenance hardening, the Lean 4.34.1 arithmetic and rational Bombieri reproducing-kernel bridge, and complete 10-slab re-certification achieving `0.954935584`. Code and Lean formalizations are licensed under the MIT License (preserving Xiang's upstream MIT copyright notice verbatim); manuscript text and tables are licensed under CC BY 4.0. See `LICENSE`.
