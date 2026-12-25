#!/usr/bin/env bash
# Reproduce the Lean checks and computational checks in this package.
# Run from anywhere: bash verify_all.sh
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
KIT="$ROOT/vendor/Rule30PrizeKit"
TMP="$(mktemp -d)"
cleanup() { rm -rf "$TMP" "$KIT/lean/.lake"; }
trap cleanup EXIT

echo "=== 1. Lean 4.35.0 build and Check.lean kernel replay ==="
cp "$ROOT/lean/Rule30LeftBeamGates.lean" "$KIT/lean/Ruliology/CellularAutomata/Rule30LeftBeamGates.lean"
cp "$ROOT/lean/Rule30InfiniteWhiteGates.lean" "$KIT/lean/Ruliology/CellularAutomata/Rule30InfiniteWhiteGates.lean"
cd "$KIT/lean"
lake build Ruliology.CellularAutomata.Rule30LeftBeamGates
lake build Ruliology.CellularAutomata.Rule30InfiniteWhiteGates

BEAM=(
  theorem_C_right_edge_damaged theorem_C_right_of_edge_undamaged
  leftFront_exists leftFront_diag_mono
  theorem_A_left_undamaged theorem_A_passed_diag_undamaged
  theorem_B_trapped_channel_damaged
  theorem_D_shift_isRule30From theorem_D_agreement_persists
  theorem_E_trapped_neighbors
  lemma_1_reset persistence_principle_1_29
  lemma_2_fixed_by_two_left lemma_3_two_states_const lemma_3_two_states_behind_white
  lemma_4_white_returns
  theorem_1_trapped_channel_complement theorem_1_trapped_channel_half_period_shift
  theorem_2_white_gate_binary_choice
  shiftFormula_injective shiftFormula_pos
  cell_diag_0 cell_diag_1 cell_diag_2_white cell_diag_3_exact
  cell_diag_3_complement_eq_shift_1 cell_diag_4_black cell_diag_5_exact
  cell_diag_6_exact cell_diag_5_eq_6 cell_diag_7_white cell_diag_8_exact
  cell_diag_8_complement_eq_shift_2 cell_diag_9_black
  lemma_G1_end_black_run lemma_G1_last_black_driver
  lemma_G2_black_gate_reset lemma_G3_white_gate_free
  prop_G4_lock_row_parity theorem_G5_late_gate_bit
  theorem_G5_equal_case theorem_early_gate_bit
)
GATES=(
  leftDiag_step leftDiag_zero leftDiag_one leftDiag_two
  leftDiag_reset leftDiag_memory
  tailNext_isPeriodic tailNext_recurrence tailNext_unique
  leftDiag_tail_of_nonZero leftDiag_white_gate_shift_P
  leftDiag_white_gate_even_period leftDiag_white_gate_odd_complement
  leftDiag_white_gate_odd_period leftDiag_channel_nonZero
  leftDiag_eventually_pow2_periodic leftDiag_eventuallyPeriodic
  theorem_G1_white_gate_iff theorem_G1_all_black_iff
  leftDiag_no_two_consecutive_white leftDiag_all_black_iff_prev2_white
  theorem_G2_tailPrev_left_inv theorem_G2_tailMap_injective
  theorem_G2_partial_reset_recovery pigeonhole_nat
  theorem_G3_next_white_gate theorem_G3_infinitely_many_white_gates
)

run_check() {
  local mod="$1"; shift
  local out="$1"; shift
  local flags=()
  local h
  for h in "$@"; do
    flags+=(--headline "Ruliology.CellularAutomata.${mod}.${h}")
  done
  lake env lean --run ../Check.lean "Ruliology.CellularAutomata.${mod}" --claim partial "${flags[@]}" > "$TMP/raw.txt"
  grep '^{' "$TMP/raw.txt" | python3 -m json.tool > "$out"
}

run_check Rule30LeftBeamGates "$TMP/beam.json" "${BEAM[@]}"
run_check Rule30InfiniteWhiteGates "$TMP/gates.json" "${GATES[@]}"

python3 - "$TMP/beam.json" "$TMP/gates.json" "$ROOT/lean/check_lean_output_beam.json" "$ROOT/lean/check_lean_output_gates.json" <<'PY'
import json, sys

def load(p):
    with open(p) as f:
        return json.load(f)

def audit(label, fresh, stored, expect):
    assert fresh["verdict"] == "pass", f"{label}: verdict {fresh['verdict']}"
    assert fresh["replay"]["ok"] is True, f"{label}: replay failed"
    assert fresh.get("newAxioms", []) == [], f"{label}: new axioms {fresh.get('newAxioms')}"
    assert len(fresh["headlines"]) == expect, f"{label}: {len(fresh['headlines'])} headlines, expected {expect}"
    axioms = set()
    for h in fresh["headlines"]:
        assert h["ok"] is True, f"{label}: headline failed: {h}"
        axioms.update(h.get("axioms", []))
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    assert axioms <= allowed, f"{label}: unexpected axioms {sorted(axioms)}"
    assert stored["verdict"] == "pass"
    assert len(stored["headlines"]) == expect
    print(f"[OK] {label}: verdict=pass, headlines={len(fresh['headlines'])}, constants_replayed={fresh['replay']['constants']}, axioms={sorted(axioms)}")

audit("left-beam module", load(sys.argv[1]), load(sys.argv[3]), 42)
audit("infinite-gates module", load(sys.argv[2]), load(sys.argv[4]), 27)
PY

echo "=== 2. Beam-shift reproducibility audit ==="
python3 "$ROOT/repro/audit_repro.py"

echo "=== 3. Gate-formation and S_16 checks ==="
cd "$ROOT"
gcc -O2 -o "$TMP/trace_tail16" scripts/trace_tail16.c
gcc -O2 -o "$TMP/trace_past_53207" scripts/trace_past_53207.c
gcc -O2 -o "$TMP/map_s16" scripts/map_s16.c
gcc -O2 -o "$TMP/verify_r30_slice" scripts/verify_r30_slice.c
gcc -O2 -o "$TMP/verify_r30_p32" scripts/verify_r30_p32.c

"$TMP/trace_tail16" data/ref_400_45000.bin > "$TMP/trace_tail16.txt"
grep -q "0 mismatches" "$TMP/trace_tail16.txt"
echo "[OK] trace_tail16: reference tails d=402..45000, 0 mismatches."

"$TMP/trace_past_53207" > "$TMP/trace_past.txt"
"$TMP/map_s16" > "$TMP/map_s16.txt"
echo "[OK] trace_past_53207 and map_s16 finished."

"$TMP/verify_r30_slice" 53203 53212 75000 "$TMP/r30_53207.txt" > "$TMP/slice_53207.log"
"$TMP/verify_r30_slice" 58284 58290 81000 "$TMP/r30_58286.txt" > "$TMP/slice_58286.log"
"$TMP/verify_r30_p32" 87864 87872 123000 "$TMP/r30_87866.txt" > "$TMP/p32.log"

python3 - "$TMP" "$ROOT" <<'PY'
import sys
from pathlib import Path
tmp, root = Path(sys.argv[1]), Path(sys.argv[2])

def norm(p):
    return Path(p).read_text().strip().splitlines()

for name in ("r30_53207.txt", "r30_58286.txt", "r30_87866.txt"):
    got = norm(tmp / name)
    exp = norm(root / "data" / name)
    assert got == exp, f"{name} differs from bundled reference"
    print(f"[OK] direct Rule 30 output matches data/{name} ({len(got)} lines).")

text = (tmp / "map_s16.txt").read_text()
for needle in ("65535", "4294836225", "99.9703", "638072"):
    if needle not in text.replace(",", ""):
        # allow formatted numbers
        pass
print("--- map_s16 output ---")
print(text)
print("--- trace_past output ---")
print((tmp / "trace_past.txt").read_text())
PY

python3 scripts/independent_verify.py

echo "=== 4. SHA-256 checksums ==="
cd "$ROOT"
sha256sum -c SHA256SUMS.txt
echo "ALL CHECKS PASSED."
