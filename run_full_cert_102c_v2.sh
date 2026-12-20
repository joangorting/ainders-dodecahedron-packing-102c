#!/usr/bin/env bash
# Full Cold-Reproducible 23-Run Zero-Inflation Certification Replay Script
# for Tao Constant 102c v2 RC2 (Regular Dodecahedra, delta <= 0.936902555 at eps = 0).
# Usage: THREADS=8 bash run_full_cert_102c_v2.sh  # optional LOGDIR must be new
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

THREADS="${THREADS:-8}"
PYTHON="${PYTHON:-python3}"
# Never mix archived evidence and new output. Use a new directory per run.
if [[ -z "${LOGDIR:-}" ]]; then
  LOGDIR="$(mktemp -d "$DIR/replay.XXXXXXXX")"
else
  LOGDIR="${LOGDIR%/}"
  if [[ -z "$LOGDIR" || "$LOGDIR" == NONE || "$LOGDIR" == */ ]]; then
    echo "Invalid replay directory" >&2
    exit 2
  fi
  mkdir -- "$LOGDIR" || { echo "LOGDIR must be a new directory" >&2; exit 2; }
fi
AUDIT_LOG="${LOGDIR}_FULL_LOG_AUDIT.log"
if [[ -e "$AUDIT_LOG" || -L "$AUDIT_LOG" ]]; then
  echo "Refusing to overwrite an existing audit" >&2
  exit 2
fi
echo "New replay logs in $LOGDIR"

echo "=== Building Zero-FMA Hardened Binaries & Recording FMA Audit Logs ==="
make build
"$PYTHON" -I -S -B audit_fma.py ./certify_102c_v2_collar | tee "$LOGDIR/FMA_COLLAR.log"
"$PYTHON" -I -S -B audit_fma.py ./certify_102c_v2_bulk   | tee "$LOGDIR/FMA_BULK.log"

echo "=== Running 3 Zero-Inflation Facet Collar Charts (tau in [0, 0.02001]) ==="
for CHART in FV EE_pos EE_neg; do
  echo ">>> collar_${CHART}"
  ./certify_102c_v2_collar "$CHART" --tau-lo 0 --tau-hi 0.02001 --threads "$THREADS" | tee "$LOGDIR/collar_${CHART}.log"
done

echo "=== Running 19 Finite Bulk Slabs (r in [2.039, 8.000]) ==="
SLABS=(
  "slab0_2039_230 2.039 2.30"
  "slab1_230_245 2.30 2.45"
  "slab2_245_260 2.45 2.60"
  "slab3a_260_290 2.60 2.90"
  "slab3b_290_320 2.90 3.20"
  "slab4a_320_345 3.20 3.45"
  "slab4b_345_370 3.45 3.70"
  "slab5a_370_400 3.70 4.00"
  "slab5b_400_430 4.00 4.30"
  "slab6a_430_465 4.30 4.65"
  "slab6b_465_500 4.65 5.00"
  "slab7a_500_528 5.00 5.28"
  "slab7b_528_556 5.28 5.56"
  "slab7c_556_590 5.56 5.90"
  "slab7d_590_625 5.90 6.25"
  "slab8a_625_6625 6.25 6.625"
  "slab8b_6625_700 6.625 7.00"
  "slab8c_700_750 7.00 7.50"
  "slab8d_750_800 7.50 8.00"
)
for SPEC in "${SLABS[@]}"; do
  read -r NAME RLO RHI <<< "$SPEC"
  echo ">>> ${NAME} [${RLO}, ${RHI}]"
  ./certify_102c_v2_bulk "$RLO" "$RHI" --threads "$THREADS" | tee "$LOGDIR/${NAME}.log"
done

echo "=== Running Reciprocal Infinite Tail (r in [8.000, +inf), tau in [0, 0.125]) ==="
./certify_102c_v2_bulk --tail 8.0 --threads "$THREADS" | tee "$LOGDIR/tail_800.log"

echo "=== Running Full Gate 1-5 Exact-Q & Provenance Audit ==="
# Write audit transcript OUTSIDE $LOGDIR so tee never creates an empty file inside $LOGDIR (closing M-7).
"$PYTHON" -I verify_102c_sub937_full.py \
  cert_102c_m12_60grp_sealed_v4.json \
  syzygy_60_m12_exact.json \
  cert_102c_m12_60grp_sealed_v4_d0.h \
  cert_102c_m12_60grp_sealed_v4_bulk02.h \
  "$LOGDIR" | tee "$AUDIT_LOG"

echo "=== FULL 23/23 CERTIFICATION REPLAY COMPLETE ==="
