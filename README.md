# Tao Constant 102c v2.0.0 — Regular Dodecahedra Congruent Packing Bound (`delta <= 0.936902555` at `eps = 0`)

- **Author:** Anders Houlberg (`ORCID: 0009-0001-5943-3957`, Ainders Math Lab, Copenhagen)
- **Release:** `v2.0.0` (20 December 2026)
- **Zenodo Version DOI:** https://doi.org/10.5281/zenodo.25448104 (Concept DOI: https://doi.org/10.5281/zenodo.25345642; supersedes `v1.0.0` at https://doi.org/10.5281/zenodo.25345643)
- **GitHub Repository & Tag:** https://github.com/joangorting/ainders-dodecahedron-packing-102c (`v2.0.0`)
- **Verification Archive:** `tao_102c_v2_0_0_verification.zip`

This package combines a paper proof, a Lean 4 verification of its algebraic core, and an external interval computation for the sign condition. The claimed upper bound is

$$\delta_{\mathrm{pack}}(D) \le 0.936902555 \qquad (\text{exact rational ceiling } 0.9369025543970106\ldots,\ \varepsilon = 0)$$

for congruent ($\mathrm{SE}(3)$) packings of regular dodecahedra $D \subset \mathbb{R}^3$.

## Headline Comparison

| Result | Upper / Lower Bound | Scope | Certified |
|---|---:|---|---|
| Torquato & Jiao (2009) | `<= 0.981162106` | Congruent ($\mathrm{SE}(3)$, asymptotic) | Yes |
| Xiang (2026) | `<= 0.974382123` | Congruent ($\mathrm{SE}(3)$, $\varepsilon > 0$) | Yes |
| Houlberg `v1.0.0` (2026) | `<= 0.954935584` | Congruent ($\mathrm{SE}(3)$, $\varepsilon > 0$) | Yes |
| Xiang (2026, effective SDP) | `~ 0.937249` | Congruent ($\mathrm{SE}(3)$, uncertified) | No |
| **This work (`102c v2.0.0`)** | **`<= 0.936902555`** | **Congruent ($\mathrm{SE}(3)$, $\varepsilon = 0$)** | **Yes** |
| Betke & Henk (2000) lattice | `>= 0.904508497` | Translative lattice lower bound | Exact |

## Quick Start (Cold Reproduction)

The archived 23-run interval certification ran on Apple Silicon (`arm64`). Independent Linux `x86_64` verification verified the Lean 4 algebraic core, audited all 23 archived transcripts via Gate 5 (`logs/`), and checked selected regions via a full Linux `slab0` replay and 9 GCC/Clang spot checks; a log audit checks transcript consistency and provenance and is distinct from recomputing all 23 interval trees on Linux. Local Tectonic PDF builds are reproducible on each platform, without claiming byte-identical PDFs across macOS and Linux.

**Release provenance (`RC3 -> v2.0.0`):** Relative to the frozen, externally audited RC3 archive (`tao_102c_v2_rc3_verification.zip`, SHA-256 `68aa6e1aea9f0bedbe0261c16c230bc49e4d8708c2a081f24cb01ae9c008d2f2`), `v2.0.0` updates only release metadata (`README.md`, `paper/tao_102c_v2_dodecahedra.tex`, and the `v2.0.0` status label in `verify_all.py`), rebuilds `paper/tao_102c_v2_dodecahedra.pdf`, and regenerates `SHA256SUMS.txt`. All 53 remaining files (every `lean/` source, all 29 `logs/` files, both C++ certifiers, both headers, both JSON witnesses, `Makefile`, `LICENSE`, and all verifier/audit/negative-control scripts) remain 100% SHA-256 byte-identical to RC3.

To audit the shipped evidence from a clean Linux extraction, run `sha256sum -c SHA256SUMS.txt`, `make clean` and `SYM_PY=python3 make verify-all`. This includes Gate 5 on `logs/`. The following commands show individual steps, including Lean, typesetting and an optional full replay.

```bash
# 1. Build zero-FMA binaries (compile-time mandatory SHA-256 provenance) + disassembly FMA audit
make all

# 2. Pure Python stdlib Exact-Q verifier (Gates 1-4c: 101/101 LDL^T, Machin pi^3, Vol(D),
#    105-group JSON check, strict full-file canonical header grammar, ALL header & collar constants)
python3 -I verify_102c_sub937_full.py \
  cert_102c_m12_60grp_sealed_v4.json \
  syzygy_60_m12_exact.json \
  cert_102c_m12_60grp_sealed_v4_d0.h \
  cert_102c_m12_60grp_sealed_v4_bulk02.h

# 3. Zero-sampling symbolic 105->60 syzygy proof (requires sympy)
SYM_PY=python3 make verify-syzygy

# 4. Pure stdlib 2-chart collar coverage & zero-overlap-leakage companion audit
make verify-coverage

# 5. Independent 45-digit 15^3 Gauss-Hermite quadrature cross-check (requires mpmath)
SYM_PY=python3 make verify-quadrature

# 6. Full adversarial negative-control & C++ mutation suite (48 fail-closed)
make test-neg

# 7. Lean 4 kernel verification (leanprover/lean4:v4.33.1, 0 sorry, standard axioms, leanchecker)
make lean

# 8. Build referee-grade manuscript PDF (requires tectonic)
make paper

# 9. Optional full 23-run zero-inflation certification replay (~120.1 core-hours across 23 runs)
# Leave LOGDIR unset to create a fresh replay directory, or specify a new path.
THREADS=8 bash run_full_cert_102c_v2.sh
```

The archived C++ introductory comments do not bound the full global quartic accumulation. For `A0_d4`, use Lemma 5.1, with 660 updates and at most 662 rounding stages before projection. Its combined multiplier is below 1.52 × 10⁻¹³, covered by the existing 3 × 10⁻¹³ allowance. The margin here is about 1.98×.

## Contents

- `cert_102c_m12_60grp_sealed_v4.json` — Exact-$\mathbb{Q}$ 6-block (`S0:14, S1:23, S5:22, S6:22, S10:13, S12:7` = 101 pivots) integer SDP witness (`DEN = 10^24`).
- `syzygy_60_m12_exact.json` — Exact $60 \times 105$ rational reduction matrix (max denominator `5625`), regenerated byte-identically by `prove_syzygy_60_m12_exact.py`.
- `cert_102c_m12_60grp_sealed_v4_d0.h`, `cert_102c_m12_60grp_sealed_v4_bulk02.h` — Exact outward-rounded C++ headers (`eps = 0` for collar, `eps = 1/50` for bulk, 19 recentered slabs).
- `certify_102c_collar_fast.cpp`, `certify_102c_bulk_cm3_fast.cpp` — Zero-FMA, hardware `FE_UPWARD`, Full-CM3 C++17 certifiers with mandatory `-DCERT_HDR_SHA256` / `-DCERT_SRC_SHA256`, FIPS-180-4 runtime `bin_sha256`, `xorshift64*`, pinned root counts (`1152` collar / `576` bulk), and startup TM mutation guards (`E1/M1/M2/M3/M5/M8/REF`). *(Frozen verbatim to preserve cryptographic `src_sha256`/`bin_sha256` binding with all 23/23 replay logs; two cosmetic comments at `collar:864` and `bulk:385` are historical labels only.)*
- `verify_102c_sub937_full.py` — Pure-stdlib exact-$\mathbb{Q}$ & strict log/provenance verifier (Gates 1–5; pins canonical `syzygy_60_m12_exact.json` SHA-256 and enforces strict ASCII decimal grammar with zero octal ambiguity).
- `prove_syzygy_60_m12_exact.py` — Zero-sampling symbolic $\mathbb{Q}(\sqrt{5})$ proof of $F_2 = F_4 = F_8 = 0$ and all `45/45` rational syzygies (`1125/1125` exact zeros).
- `verify_102c_2chart_collar_exact.py` — Pure-stdlib 2-chart collar inverse-mapping & zero-leakage companion audit.
- `verify_quadrature_crosscheck.py` — Independent 45-digit $15^3$ Gauss-Hermite quadrature cross-check across 12 poses.
- `audit_fma.py` — Hardened multi-architecture zero-FMA disassembly auditor.
- `test_negative_controls.py` — 48-attack adversarial negative-control & compiled C++ mutation test suite.
- `lean/` — Lean 4 (`v4.33.1`) formalization (`Tao102cV2`, 0 `sorry`, standard axioms only, verified by `leanchecker`: 6-block 101-pivot PD, Machin/volume/bound/seam/geometry enclosures, coefficient-wise $F_2=F_4=F_8=0$, and single-pose syzygy check).
- `paper/tao_102c_v2_dodecahedra.tex`, `paper/tao_102c_v2_dodecahedra.pdf` — Referee-grade manuscript with complete proofs of Theorem 1.1, Theorem 4.1 (2-chart collar covering), Proposition 3.1 (105->60 syzygies), and Lemma 5.1 (Higham-$\gamma_n^{\mathrm{dir}}$ round-off derivation).
- `SHA256SUMS.txt` — Immutable SHA-256 manifest of all 57 source, certificate, Lean, manuscript, and verified 23-run replay log files.

## License

Dual-licensed: **MIT** for software, C++ certifiers, verification scripts, certificate data, and Lean 4 formalization; **CC BY 4.0** for manuscript text and tables (`LICENSE`).

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
