module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Left-Beam Shifts and White-Diagonal Gates in Rule 30

Formalises the main deductive proofs of the left-beam shift and white-diagonal gate study
against the official `Rule30PrizeKit` definitions (`Rule30Jen.rule`, `Rule30Jen.cell`),
using core Lean 4.35.0 only (no Mathlib, no `sorry`, no `native_decide`, no `bv_decide`,
no custom `axiom`).

## Contents

1. **Setup & Diagonal Rule**: `IsRule30From`, `diag`, `diag_rule`, `flipped`, `damage`,
   `IsLeftFront`, `shiftDiag`.
2. **Basic one-cell flip facts (Theorems A–E)**:
   - `theorem_C_right_edge_damaged`, `theorem_C_right_of_edge_undamaged`
   - `leftFront_exists`, `leftFront_diag_mono`
   - `theorem_A_left_undamaged`, `theorem_A_passed_diag_undamaged`
   - `theorem_B_trapped_channel_damaged`
   - `theorem_D_shift_isRule30From`, `theorem_D_agreement_persists`
   - `theorem_E_trapped_neighbors` (conditional)
3. **Shift & white-diagonal gate mechanism (Lemmas 1–4, Theorems 1–2, shift formula)**:
   - `lemma_1_reset`, `lemma_2_fixed_by_two_left`, `lemma_3_two_states_behind_white`,
     `lemma_4_white_returns`
   - `theorem_1_trapped_channel_complement`, `theorem_1_trapped_channel_half_period_shift`
   - `theorem_2_white_gate_binary_choice`
   - `shiftFormula_injective` (disjointness of the four shift sets mod 16 and unique bit recovery)
4. **Persistence certificate principle & exact single-seed base diagonals**:
   - `persistence_principle_1_29`
   - Exact all-time proofs for `Rule30Jen.cell` on left diagonals `d = 0..9`, including
     all-white gates `d = 2` and `d = 7`, channel `d = 3` (period 2, complement = shift 1),
     and channel `d = 8` (period 4, complement = shift 2).
5. **Local gate-bit mechanism (Lemmas G1–G3, Prop G4, Theorem G5, early gate)**:
   - `lemma_G1_end_black_run`, `lemma_G1_last_black_driver`, `lemma_G2_black_gate_reset`,
     `lemma_G3_white_gate_free`
   - `prop_G4_lock_row_parity`, `theorem_G5_late_gate_bit`, `theorem_G5_equal_case`,
     `theorem_early_gate_bit`
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30LeftBeamGates

open Rule30Jen

/-! ## 1. Core Definitions -/

/-- A space-time evolution obeys Rule 30 from row `t0` onward. -/
def IsRule30From (x : Nat → Int → Bool) (t0 : Nat) : Prop :=
  ∀ t j, t0 ≤ t → x (t + 1) j = rule (x t (j - 1)) (x t j) (x t (j + 1))

/-- A space-time evolution obeys Rule 30 for all rows. -/
def IsRule30 (x : Nat → Int → Bool) : Prop := IsRule30From x 0

theorem isRule30From_mono {x : Nat → Int → Bool} {t0 t1 : Nat}
    (hx : IsRule30From x t0) (hle : t0 ≤ t1) : IsRule30From x t1 :=
  fun t j ht => hx t j (Nat.le_trans hle ht)

/-- The official single-seed Rule 30 pattern `Rule30Jen.cell` obeys Rule 30 everywhere. -/
theorem cell_isRule30 : IsRule30 cell :=
  fun _ _ _ => rfl

/-- Left diagonal `d = j + t`, read along row `t`: `diag x d t = x t (d - t)`. -/
def diag (x : Nat → Int → Bool) (d : Int) (t : Nat) : Bool :=
  x t (d - (t : Int))

/-- The diagonal update rule: `a_d(t+1) = rule (a_{d-2}(t)) (a_{d-1}(t)) (a_d(t))`. -/
theorem diag_rule {x : Nat → Int → Bool} {t0 : Nat} (hx : IsRule30From x t0)
    (d : Int) {t : Nat} (ht : t0 ≤ t) :
    diag x d (t + 1) = rule (diag x (d - 2) t) (diag x (d - 1) t) (diag x d t) := by
  unfold diag
  rw [hx t (d - ((t + 1 : Nat) : Int)) ht]
  congr 1 <;> congr 1 <;> omega

/-- Damage between two evolutions at `(t, j)`: `true` iff they differ. -/
def damage (x y : Nat → Int → Bool) (t : Nat) (j : Int) : Bool :=
  xor (x t j) (y t j)

theorem damage_eq_false_iff (x y : Nat → Int → Bool) (t : Nat) (j : Int) :
    damage x y t j = false ↔ x t j = y t j := by
  unfold damage
  cases x t j <;> cases y t j <;> decide

theorem damage_eq_true_iff (x y : Nat → Int → Bool) (t : Nat) (j : Int) :
    damage x y t j = true ↔ y t j = !(x t j) := by
  unfold damage
  cases x t j <;> cases y t j <;> decide

/-- Single-cell flip of evolution `x` at `(t0, j0)`, evolved forward by Rule 30. -/
def flipped (x : Nat → Int → Bool) (t0 : Nat) (j0 : Int) : Nat → Int → Bool
  | 0, j => if t0 = 0 ∧ j = j0 then !(x 0 j) else x 0 j
  | t + 1, j =>
    if t + 1 < t0 then x (t + 1) j
    else if t + 1 = t0 then (if j = j0 then !(x t0 j) else x t0 j)
    else rule (flipped x t0 j0 t (j - 1)) (flipped x t0 j0 t j) (flipped x t0 j0 t (j + 1))

theorem flipped_at_t0 (x : Nat → Int → Bool) (t0 : Nat) (j0 j : Int) :
    flipped x t0 j0 t0 j = if j = j0 then !(x t0 j) else x t0 j := by
  cases t0 with
  | zero => simp [flipped]
  | succ n => simp [flipped]

theorem flipped_step (x : Nat → Int → Bool) (t0 : Nat) (j0 : Int) {t : Nat} (ht : t0 ≤ t) (j : Int) :
    flipped x t0 j0 (t + 1) j =
      rule (flipped x t0 j0 t (j - 1)) (flipped x t0 j0 t j) (flipped x t0 j0 t (j + 1)) := by
  have h1 : ¬ (t + 1 < t0) := by omega
  have h2 : ¬ (t + 1 = t0) := by omega
  rw [flipped]; simp [h1, h2]

theorem flipped_isRule30From (x : Nat → Int → Bool) (t0 : Nat) (j0 : Int) :
    IsRule30From (flipped x t0 j0) t0 :=
  fun _ j ht => flipped_step x t0 j0 ht j

/-- Shift an evolution by `s` rows along left diagonals: `z(t, j) = x(t + s, j - s)`. -/
def shiftDiag (x : Nat → Int → Bool) (s : Nat) (t : Nat) (j : Int) : Bool :=
  x (t + s) (j - (s : Int))

theorem diag_shiftDiag (x : Nat → Int → Bool) (s : Nat) (d : Int) (t : Nat) :
    diag (shiftDiag x s) d t = diag x d (t + s) := by
  unfold diag shiftDiag
  congr 1
  omega

/-- `L` is the leftmost damaged column of `(x, y)` from row `t0` onward. -/
def IsLeftFront (x y : Nat → Int → Bool) (t0 : Nat) (L : Nat → Int) : Prop :=
  ∀ t, t0 ≤ t → damage x y t (L t) = true ∧ ∀ j, j < L t → damage x y t j = false

/-! ## 2. Basic Facts About a One-Cell Flip (one-cell flip facts, Theorems A–E) -/

/-- **Theorem C (part 2, )**: Everything strictly right of the speed-1 right edge
`j0 + (t - t0)` is undamaged. -/
theorem theorem_C_right_of_edge_undamaged {x : Nat → Int → Bool} {t0 : Nat} (hx : IsRule30From x t0)
    (j0 : Int) :
    ∀ (k : Nat) (j : Int), j0 + (k : Int) < j →
      damage x (flipped x t0 j0) (t0 + k) j = false := by
  intro k
  induction k with
  | zero =>
    intro j hj
    rw [Nat.add_zero, damage_eq_false_iff, flipped_at_t0]
    have hne : j ≠ j0 := by omega
    simp [hne]
  | succ k ih =>
    intro j hj
    rw [show t0 + (k + 1) = (t0 + k) + 1 by omega]
    rw [damage_eq_false_iff, hx (t0 + k) j (by omega), flipped_step x t0 j0 (by omega) j]
    have hm1 := (damage_eq_false_iff _ _ _ _).mp (ih (j - 1) (by omega))
    have h0  := (damage_eq_false_iff _ _ _ _).mp (ih j (by omega))
    have hp1 := (damage_eq_false_iff _ _ _ _).mp (ih (j + 1) (by omega))
    rw [hm1, h0, hp1]

/-- **Theorem C (part 1, )**: The right edge of a one-cell flip moves at exact speed 1
and is damaged on every row `t ≥ t0`. -/
theorem theorem_C_right_edge_damaged {x : Nat → Int → Bool} {t0 : Nat} (hx : IsRule30From x t0)
    (j0 : Int) :
    ∀ k, damage x (flipped x t0 j0) (t0 + k) (j0 + (k : Int)) = true := by
  intro k
  induction k with
  | zero =>
    rw [Nat.add_zero, damage_eq_true_iff, flipped_at_t0]
    simp
  | succ k ih =>
    rw [show t0 + (k + 1) = (t0 + k) + 1 by omega]
    rw [damage_eq_true_iff, hx (t0 + k) _ (by omega), flipped_step x t0 j0 (by omega)]
    have h_left : flipped x t0 j0 (t0 + k) (j0 + ((k + 1 : Nat) : Int) - 1) =
        !(x (t0 + k) (j0 + ((k + 1 : Nat) : Int) - 1)) := by
      have h1 := (damage_eq_true_iff _ _ _ _).mp ih
      have heq : j0 + ((k + 1 : Nat) : Int) - 1 = j0 + (k : Int) := by omega
      rwa [heq]
    have h_mid : x (t0 + k) (j0 + ((k + 1 : Nat) : Int)) =
        flipped x t0 j0 (t0 + k) (j0 + ((k + 1 : Nat) : Int)) :=
      (damage_eq_false_iff _ _ _ _).mp
        (theorem_C_right_of_edge_undamaged hx j0 k (j0 + ((k + 1 : Nat) : Int)) (by omega))
    have h_right : x (t0 + k) (j0 + ((k + 1 : Nat) : Int) + 1) =
        flipped x t0 j0 (t0 + k) (j0 + ((k + 1 : Nat) : Int) + 1) :=
      (damage_eq_false_iff _ _ _ _).mp
        (theorem_C_right_of_edge_undamaged hx j0 k (j0 + ((k + 1 : Nat) : Int) + 1) (by omega))
    rw [h_left, ← h_mid, ← h_right]
    unfold rule
    cases x (t0 + k) (j0 + ((k + 1 : Nat) : Int) - 1) <;>
    cases x (t0 + k) (j0 + ((k + 1 : Nat) : Int)) <;>
    cases x (t0 + k) (j0 + ((k + 1 : Nat) : Int) + 1) <;> rfl

/-- Damage cannot travel faster than speed 1 to the left: everything with `j < j0 - (t - t0)`
is undamaged. -/
theorem damage_left_bound {x : Nat → Int → Bool} {t0 : Nat} (hx : IsRule30From x t0)
    (j0 : Int) :
    ∀ (k : Nat) (j : Int), j < j0 - (k : Int) →
      damage x (flipped x t0 j0) (t0 + k) j = false := by
  intro k
  induction k with
  | zero =>
    intro j hj
    rw [Nat.add_zero, damage_eq_false_iff, flipped_at_t0]
    have hne : j ≠ j0 := by omega
    simp [hne]
  | succ k ih =>
    intro j hj
    rw [show t0 + (k + 1) = (t0 + k) + 1 by omega]
    rw [damage_eq_false_iff, hx (t0 + k) j (by omega), flipped_step x t0 j0 (by omega) j]
    have hm1 := (damage_eq_false_iff _ _ _ _).mp (ih (j - 1) (by omega))
    have h0  := (damage_eq_false_iff _ _ _ _).mp (ih j (by omega))
    have hp1 := (damage_eq_false_iff _ _ _ _).mp (ih (j + 1) (by omega))
    rw [hm1, h0, hp1]

/-- Helper: find the smallest `m ≤ n` satisfying a Boolean predicate, given one exists. -/
private def findFirst (P : Nat → Bool) : Nat → Option Nat
  | 0 => if P 0 then some 0 else none
  | n + 1 =>
    match findFirst P n with
    | some m => some m
    | none => if P (n + 1) then some (n + 1) else none

private theorem findFirst_spec (P : Nat → Bool) (n : Nat) :
    (∀ m, findFirst P n = some m → m ≤ n ∧ P m = true ∧ ∀ k, k < m → P k = false) ∧
    (findFirst P n = none → ∀ k, k ≤ n → P k = false) := by
  induction n with
  | zero =>
    constructor
    · intro m hm
      unfold findFirst at hm
      cases h0 : P 0 <;> simp [h0] at hm
      subst hm
      exact ⟨Nat.le_refl 0, h0, fun k hk => by omega⟩
    · intro hnone k hk
      unfold findFirst at hnone
      cases h0 : P 0 <;> simp [h0] at hnone
      have : k = 0 := by omega
      subst this; exact h0
  | succ n ih =>
    constructor
    · intro m hm
      unfold findFirst at hm
      cases hf : findFirst P n with
      | some m0 =>
        rw [hf] at hm
        injection hm with heq
        subst heq
        have ⟨hle, hpm, hlt⟩ := ih.1 m0 hf
        exact ⟨Nat.le_succ_of_le hle, hpm, hlt⟩
      | none =>
        rw [hf] at hm
        cases hp : P (n + 1) <;> simp [hp] at hm
        subst hm
        exact ⟨Nat.le_refl _, hp, fun k hk => ih.2 hf k (by omega)⟩
    · intro hnone k hk
      unfold findFirst at hnone
      cases hf : findFirst P n with
      | some m0 => rw [hf] at hnone; cases hnone
      | none =>
        rw [hf] at hnone
        cases hp : P (n + 1) <;> simp [hp] at hnone
        by_cases hkn : k ≤ n
        · exact ih.2 hf k hkn
        · have : k = n + 1 := by omega
          subst this; exact hp

/-- **Existence of the left front**: For any single-cell flip of a Rule 30 evolution, a leftmost
damaged column `L(t)` exists for every `t ≥ t0`. -/
theorem leftFront_exists {x : Nat → Int → Bool} {t0 : Nat} (hx : IsRule30From x t0) (j0 : Int) :
    ∃ L : Nat → Int, IsLeftFront x (flipped x t0 j0) t0 L := by
  let L : Nat → Int := fun t =>
    let k := t - t0
    let base : Int := j0 - (k : Int)
    match findFirst (fun m => damage x (flipped x t0 j0) t (base + (m : Int))) (2 * k) with
    | some m => base + (m : Int)
    | none => base
  refine ⟨L, fun t ht => ?_⟩
  let k := t - t0
  have htk : t0 + k = t := by omega
  let base : Int := j0 - (k : Int)
  let P : Nat → Bool := fun m => damage x (flipped x t0 j0) t (base + (m : Int))
  have hspec := findFirst_spec P (2 * k)
  have h2k : P (2 * k) = true := by
    show damage x (flipped x t0 j0) t (j0 - (k : Int) + ((2 * k : Nat) : Int)) = true
    rw [show j0 - (k : Int) + ((2 * k : Nat) : Int) = j0 + (k : Int) by omega, ← htk]
    exact theorem_C_right_edge_damaged hx j0 k
  cases hf : findFirst P (2 * k) with
  | none =>
    have := hspec.2 hf (2 * k) (Nat.le_refl _)
    rw [h2k] at this; cases this
  | some m =>
    have hL : L t = base + (m : Int) := by simp [L, k, base, P, hf]
    rw [hL]
    have ⟨_, hpm, hlt⟩ := hspec.1 m hf
    refine ⟨hpm, fun j hj => ?_⟩
    by_cases hjb : j < base
    · rw [← htk]
      exact damage_left_bound hx j0 k j hjb
    · have hnat : ∃ r : Nat, j = base + (r : Int) ∧ r < m := by
        refine ⟨(j - base).toNat, ?_, ?_⟩ <;> omega
      obtain ⟨r, rfl, hr⟩ := hnat
      exact hlt r hr

/-- **Left-front diagonal monotonicity ( Theorem 3c)**: For any two Rule 30 evolutions
with left front `L`, the front diagonal `D(t) = L(t) + t` is nondecreasing for `t ≥ t0`. -/
theorem leftFront_diag_mono {x y : Nat → Int → Bool} {t0 : Nat} {L : Nat → Int}
    (hx : IsRule30From x t0) (hy : IsRule30From y t0)
    (hL : IsLeftFront x y t0 L) :
    ∀ {t1 t2 : Nat}, t0 ≤ t1 → t1 ≤ t2 → L t1 + (t1 : Int) ≤ L t2 + (t2 : Int) := by
  have hstep : ∀ t, t0 ≤ t → L t + (t : Int) ≤ L (t + 1) + ((t + 1 : Nat) : Int) := by
    intro t ht
    by_cases hle : L t + (t : Int) ≤ L (t + 1) + ((t + 1 : Nat) : Int)
    · exact hle
    · exfalso
      have hj : L (t + 1) < L t - 1 := by omega
      have h_undam : damage x y (t + 1) (L (t + 1)) = false := by
        rw [damage_eq_false_iff, hx t (L (t + 1)) ht, hy t (L (t + 1)) ht]
        have h1 := (damage_eq_false_iff _ _ _ _).mp ((hL t ht).2 (L (t + 1) - 1) (by omega))
        have h2 := (damage_eq_false_iff _ _ _ _).mp ((hL t ht).2 (L (t + 1)) (by omega))
        have h3 := (damage_eq_false_iff _ _ _ _).mp ((hL t ht).2 (L (t + 1) + 1) (by omega))
        rw [h1, h2, h3]
      have h_dam := (hL (t + 1) (by omega)).1
      rw [h_undam] at h_dam
      cases h_dam
  intro t1 t2 ht1 hle
  have hdiff : ∀ k, L t1 + (t1 : Int) ≤ L (t1 + k) + ((t1 + k : Nat) : Int) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hstep (t1 + k) (by omega)
      have heq : t1 + (k + 1) = (t1 + k) + 1 := by omega
      rw [heq]
      omega
  have := hdiff (t2 - t1)
  rwa [show t1 + (t2 - t1) = t2 by omega] at this

/-- **Theorem A (part a, )**: Everything strictly left of `L(t)` is undamaged. -/
theorem theorem_A_left_undamaged {x y : Nat → Int → Bool} {t0 : Nat} {L : Nat → Int}
    (hL : IsLeftFront x y t0 L) {t : Nat} (ht : t0 ≤ t) {j : Int} (hj : j < L t) :
    x t j = y t j :=
  (damage_eq_false_iff x y t j).mp ((hL t ht).2 j hj)

/-- **Theorem A (part b, )**: Any left diagonal `d < D(t1)` that the left front has passed
stays undamaged for every later row `t ≥ t1`. -/
theorem theorem_A_passed_diag_undamaged {x y : Nat → Int → Bool} {t0 : Nat} {L : Nat → Int}
    (hx : IsRule30From x t0) (hy : IsRule30From y t0)
    (hL : IsLeftFront x y t0 L) {t1 : Nat} (ht1 : t0 ≤ t1) {d : Int}
    (hd : d < L t1 + (t1 : Int)) :
    ∀ t, t1 ≤ t → diag x d t = diag y d t := by
  intro t ht
  have hmono := leftFront_diag_mono hx hy hL ht1 ht
  exact theorem_A_left_undamaged hL (Nat.le_trans ht1 ht) (by omega)

/-- **Theorem B**: If the left front is trapped on channel `k` from row `t1` onward,
then channel `k` is damaged (flipped = complement of original) on every row `t ≥ t1`. -/
theorem theorem_B_trapped_channel_damaged {x y : Nat → Int → Bool} {t0 t1 : Nat}
    {L : Nat → Int} {k : Int}
    (hL : IsLeftFront x y t0 L) (ht1 : t0 ≤ t1)
    (htrap : ∀ t, t1 ≤ t → L t + (t : Int) = k) :
    ∀ t, t1 ≤ t → damage x y t (k - (t : Int)) = true ∧ diag y k t = !(diag x k t) := by
  intro t ht
  have hLk : L t = k - (t : Int) := by have := htrap t ht; omega
  have hdam : damage x y t (k - (t : Int)) = true := by
    rw [← hLk]; exact (hL t (Nat.le_trans ht1 ht)).1
  exact ⟨hdam, (damage_eq_true_iff x y t (k - (t : Int))).mp hdam⟩

/-- **Theorem D (part 1, )**: A shift by `s` along left diagonals maps any Rule 30
evolution to another Rule 30 evolution. -/
theorem theorem_D_shift_isRule30From {x : Nat → Int → Bool} {t0 : Nat}
    (hx : IsRule30From x t0) (s : Nat) :
    IsRule30From (shiftDiag x s) t0 := by
  intro t j ht
  unfold shiftDiag
  rw [show t + 1 + s = (t + s) + 1 by omega, hx (t + s) (j - (s : Int)) (by omega)]
  congr 1 <;> congr 1 <;> omega

/-- **Theorem D (part 2, )**: If two Rule 30 evolutions agree on row `t` across `[a, b]`,
they agree on row `t + m` across `[a + m, b - m]`. -/
theorem theorem_D_agreement_persists {y z : Nat → Int → Bool} {t0 : Nat}
    (hy : IsRule30From y t0) (hz : IsRule30From z t0)
    {t : Nat} (ht : t0 ≤ t) {a b : Int}
    (hrow : ∀ j, a ≤ j → j ≤ b → y t j = z t j) :
    ∀ (m : Nat) (j : Int), a + (m : Int) ≤ j → j ≤ b - (m : Int) → y (t + m) j = z (t + m) j := by
  intro m
  induction m with
  | zero =>
    intro j ha hb
    simpa using hrow j (by omega) (by omega)
  | succ m ih =>
    intro j ha hb
    rw [show t + (m + 1) = (t + m) + 1 by omega, hy (t + m) j (by omega), hz (t + m) j (by omega)]
    rw [ih (j - 1) (by omega) (by omega), ih j (by omega) (by omega), ih (j + 1) (by omega) (by omega)]

/-- **Theorem E**: Next to a trapped channel `k`, if from `t*` onward
diagonal `k-1` is white in `x`, the front is trapped on `k`, diagonal `k+1` is black in `x`,
and `y` has diagonal `k+1` black at some row `t2 ≥ t*`, then for all `t ≥ t2`:
(1) `diag y (k+1) t = true` (undamaged), and
(2) `diag y (k+2) (t + 1) = !(diag x (k+2) (t + 1))`. -/
theorem theorem_E_trapped_neighbors {x y : Nat → Int → Bool} {t0 tstar t2 : Nat}
    {L : Nat → Int} {k : Int}
    (hx : IsRule30From x t0) (hy : IsRule30From y t0)
    (hL : IsLeftFront x y t0 L) (htstar : t0 ≤ tstar) (ht2 : tstar ≤ t2)
    (hwhite : ∀ t, tstar ≤ t → diag x (k - 1) t = false)
    (htrap : ∀ t, tstar ≤ t → L t + (t : Int) = k)
    (hblack_x : ∀ t, tstar ≤ t → diag x (k + 1) t = true)
    (hblack_y : diag y (k + 1) t2 = true) :
    (∀ t, t2 ≤ t → diag y (k + 1) t = true) ∧
    (∀ t, t2 ≤ t → diag y (k + 2) (t + 1) = !(diag x (k + 2) (t + 1))) := by
  have hy_km1_white : ∀ t, tstar ≤ t → diag y (k - 1) t = false := by
    intro t ht
    have hlt : k - 1 < L tstar + (tstar : Int) := by have := htrap tstar (Nat.le_refl _); omega
    rw [← theorem_A_passed_diag_undamaged hx hy hL htstar hlt t ht, hwhite t ht]
  have hy_kp1_black : ∀ t, t2 ≤ t → diag y (k + 1) t = true := by
    intro t ht
    have hk : ∀ m, diag y (k + 1) (t2 + m) = true := by
      intro m
      induction m with
      | zero => exact hblack_y
      | succ m ih =>
        rw [show t2 + (m + 1) = (t2 + m) + 1 by omega, diag_rule hy (k + 1) (by omega)]
        rw [show k + 1 - 2 = k - 1 by omega, hy_km1_white (t2 + m) (by omega), ih]
        unfold rule; cases diag y (k + 1 - 1) (t2 + m) <;> rfl
    have := hk (t - t2)
    rwa [show t2 + (t - t2) = t by omega] at this
  refine ⟨hy_kp1_black, fun t ht => ?_⟩
  rw [diag_rule hy (k + 2) (by omega), diag_rule hx (k + 2) (by omega)]
  rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
  rw [hy_kp1_black t ht, hblack_x t (by omega)]
  have hcomp := (theorem_B_trapped_channel_damaged hL htstar htrap t (by omega)).2
  rw [hcomp]
  unfold rule
  cases diag x k t <;> cases diag y (k + 2) t <;> cases diag x (k + 2) t <;> rfl

/-! ## 3. Shift Propagation and White-Diagonal Gates (shift and gate mechanism) -/

/-- **Lemma 1**: If diagonal `d - 1` is black at row `t`, then
`a_d(t + 1) = !(a_{d - 2}(t))`, regardless of `a_d(t)`. -/
theorem lemma_1_reset {x : Nat → Int → Bool} {t0 : Nat} (hx : IsRule30From x t0)
    (d : Int) {t : Nat} (ht : t0 ≤ t) (h1 : diag x (d - 1) t = true) :
    diag x d (t + 1) = !(diag x (d - 2) t) := by
  rw [diag_rule hx d ht, h1]
  unfold rule
  cases diag x (d - 2) t <;> cases diag x d t <;> rfl

/-- **Persistence principle**: If two Rule 30 evolutions agree on
diagonals `d - 2` and `d - 1` from row `u` onward, and agree on diagonal `d` at one row
`t1 ≥ u`, then they agree on diagonal `d` for every row `t ≥ t1`. No black cell is needed. -/
theorem persistence_principle_1_29 {y z : Nat → Int → Bool} {t0 u t1 : Nat} (d : Int)
    (hy : IsRule30From y t0) (hz : IsRule30From z t0)
    (hu : t0 ≤ u) (ht1 : u ≤ t1)
    (hdm2 : ∀ t, u ≤ t → diag y (d - 2) t = diag z (d - 2) t)
    (hdm1 : ∀ t, u ≤ t → diag y (d - 1) t = diag z (d - 1) t)
    (hinit : diag y d t1 = diag z d t1) :
    ∀ t, t1 ≤ t → diag y d t = diag z d t := by
  intro t ht
  have hk : ∀ m, diag y d (t1 + m) = diag z d (t1 + m) := by
    intro m
    induction m with
    | zero => exact hinit
    | succ m ih =>
      rw [show t1 + (m + 1) = (t1 + m) + 1 by omega]
      rw [diag_rule hy d (by omega), diag_rule hz d (by omega)]
      rw [hdm2 (t1 + m) (by omega), hdm1 (t1 + m) (by omega), ih]
  have := hk (t - t1)
  rwa [show t1 + (t - t1) = t by omega] at this

/-- **Lemma 2**: If `y` and `z` agree on diagonals
`d - 2` and `d - 1` from row `t1` onward, and diagonal `d - 1` is black at some row `t* ≥ t1`,
then `y` and `z` agree on diagonal `d` for every row `t ≥ t* + 1`. -/
theorem lemma_2_fixed_by_two_left {y z : Nat → Int → Bool} {t0 t1 tstar : Nat} (d : Int)
    (hy : IsRule30From y t0) (hz : IsRule30From z t0)
    (ht1 : t0 ≤ t1) (htstar : t1 ≤ tstar)
    (hdm2 : ∀ t, t1 ≤ t → diag y (d - 2) t = diag z (d - 2) t)
    (hdm1 : ∀ t, t1 ≤ t → diag y (d - 1) t = diag z (d - 1) t)
    (hblack : diag y (d - 1) tstar = true) :
    ∀ t, tstar + 1 ≤ t → diag y d t = diag z d t := by
  have hblack_z : diag z (d - 1) tstar = true := by
    rw [← hdm1 tstar htstar, hblack]
  have hinit : diag y d (tstar + 1) = diag z d (tstar + 1) := by
    rw [lemma_1_reset hy d (by omega) hblack, lemma_1_reset hz d (by omega) hblack_z,
      hdm2 tstar htstar]
  exact persistence_principle_1_29 d hy hz ht1 (by omega) hdm2 hdm1 hinit

/-- **Lemma 3**: Behind a white diagonal `q - 1`
with matching driver `q - 2`, the difference `xor (diag y q t) (diag z q t)` is constant
for all `t ≥ t1`. Hence `diag y q` either equals `diag z q` everywhere from `t1` onward,
or equals its complement everywhere from `t1` onward. -/
theorem lemma_3_two_states_const {y z : Nat → Int → Bool} {t0 t1 : Nat} (q : Int)
    (hy : IsRule30From y t0) (hz : IsRule30From z t0) (ht1 : t0 ≤ t1)
    (hwy : ∀ t, t1 ≤ t → diag y (q - 1) t = false)
    (hwz : ∀ t, t1 ≤ t → diag z (q - 1) t = false)
    (hdrv : ∀ t, t1 ≤ t → diag y (q - 2) t = diag z (q - 2) t) :
    ∀ t, t1 ≤ t → xor (diag y q t) (diag z q t) = xor (diag y q t1) (diag z q t1) := by
  intro t ht
  have hk : ∀ m, xor (diag y q (t1 + m)) (diag z q (t1 + m)) = xor (diag y q t1) (diag z q t1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show t1 + (m + 1) = (t1 + m) + 1 by omega]
      rw [diag_rule hy q (by omega), diag_rule hz q (by omega)]
      rw [hwy (t1 + m) (by omega), hwz (t1 + m) (by omega), hdrv (t1 + m) (by omega)]
      rw [← ih]
      unfold rule
      cases diag z (q - 2) (t1 + m) <;> cases diag y q (t1 + m) <;> cases diag z q (t1 + m) <;> rfl
  have := hk (t - t1)
  rwa [show t1 + (t - t1) = t by omega] at this

theorem lemma_3_two_states_behind_white {y z : Nat → Int → Bool} {t0 t1 : Nat} (q : Int)
    (hy : IsRule30From y t0) (hz : IsRule30From z t0) (ht1 : t0 ≤ t1)
    (hwy : ∀ t, t1 ≤ t → diag y (q - 1) t = false)
    (hwz : ∀ t, t1 ≤ t → diag z (q - 1) t = false)
    (hdrv : ∀ t, t1 ≤ t → diag y (q - 2) t = diag z (q - 2) t) :
    (∀ t, t1 ≤ t → diag y q t = diag z q t) ∨
    (∀ t, t1 ≤ t → diag y q t = !(diag z q t)) := by
  have hconst := lemma_3_two_states_const q hy hz ht1 hwy hwz hdrv
  cases hb : xor (diag y q t1) (diag z q t1) with
  | false =>
    left; intro t ht
    have h := hconst t ht; rw [hb] at h
    cases hy_t : diag y q t <;> cases hz_t : diag z q t <;> simp_all
  | true =>
    right; intro t ht
    have h := hconst t ht; rw [hb] at h
    cases hy_t : diag y q t <;> cases hz_t : diag z q t <;> simp_all

/-- **Lemma 4**: If diagonals `w - 2` and `w - 1`
are equal from row `u` onward, and `w - 1` is black at some row `t* ≥ u`, then diagonal `w`
is white for every row `t ≥ t* + 1`. -/
theorem lemma_4_white_returns {y : Nat → Int → Bool} {t0 u tstar : Nat} (w : Int)
    (hy : IsRule30From y t0) (hu : t0 ≤ u) (htstar : u ≤ tstar)
    (heq : ∀ t, u ≤ t → diag y (w - 2) t = diag y (w - 1) t)
    (hblack : diag y (w - 1) tstar = true) :
    ∀ t, tstar + 1 ≤ t → diag y w t = false := by
  have hinit : diag y w (tstar + 1) = false := by
    rw [lemma_1_reset hy w (by omega) hblack, heq tstar htstar, hblack]; rfl
  intro t ht
  have hk : ∀ m, diag y w (tstar + 1 + m) = false := by
    intro m
    induction m with
    | zero => exact hinit
    | succ m ih =>
      rw [show tstar + 1 + (m + 1) = (tstar + 1 + m) + 1 by omega]
      rw [diag_rule hy w (by omega), heq (tstar + 1 + m) (by omega), ih]
      unfold rule
      cases diag y (w - 1) (tstar + 1 + m) <;> rfl
  have := hk (t - (tstar + 1))
  rwa [show tstar + 1 + (t - (tstar + 1)) = t by omega] at this

/-- **Theorem 1**: Under trapping on channel `k`
behind a white diagonal `k - 1`, the flipped channel `k` equals the complement of the original
from trapping onward; if the complement equals a half-period shift `h`, then the trapped channel
equals the original shifted by `h`. -/
theorem theorem_1_trapped_channel_complement {x y : Nat → Int → Bool} {t0 t_trap : Nat}
    {L : Nat → Int} {k : Int}
    (hL : IsLeftFront x y t0 L) (htrap0 : t0 ≤ t_trap)
    (htrap : ∀ t, t_trap ≤ t → L t + (t : Int) = k) :
    ∀ t, t_trap ≤ t → diag y k t = !(diag x k t) :=
  fun t ht => (theorem_B_trapped_channel_damaged hL htrap0 htrap t ht).2

theorem theorem_1_trapped_channel_half_period_shift {x y : Nat → Int → Bool} {t0 t_trap h : Nat}
    {L : Nat → Int} {k : Int}
    (hL : IsLeftFront x y t0 L) (htrap0 : t0 ≤ t_trap)
    (htrap : ∀ t, t_trap ≤ t → L t + (t : Int) = k)
    (hcomp_shift : ∀ t, t_trap ≤ t → (!(diag x k t)) = diag x k (t + h)) :
    ∀ t, t_trap ≤ t → diag y k t = diag x k (t + h) := by
  intro t ht
  rw [theorem_1_trapped_channel_complement hL htrap0 htrap t ht, hcomp_shift t ht]

/-- **Theorem 2**:
If from row `u` onward flipped diagonals `w - 2` and `w - 1` agree with the original shifted
by `s`, where original `w - 2` equals original `w - 1` and has a black cell at `t* ≥ u`:
(a) the flipped gate `w` becomes white from `t* + 1` onward;
(b) from any lock row `lock ≥ t* + 1` where the shifted original gate `w` is also white,
the flipped channel `q = w + 1` equals either the incoming shifted channel (bit = false) or
its complement (bit = true), determined by the single lock-row bit
`b = xor (diag y (w + 1) lock) (diag x (w + 1) (lock + s))`. -/
theorem theorem_2_white_gate_binary_choice {x y : Nat → Int → Bool} {t0 u tstar lock s : Nat}
    (w : Int)
    (hx : IsRule30From x t0) (hy : IsRule30From y t0)
    (hu : t0 ≤ u) (htstar : u ≤ tstar) (hlock : tstar + 1 ≤ lock)
    (hshift_m2 : ∀ t, u ≤ t → diag y (w - 2) t = diag x (w - 2) (t + s))
    (hshift_m1 : ∀ t, u ≤ t → diag y (w - 1) t = diag x (w - 1) (t + s))
    (heq_orig : ∀ t, u ≤ t → diag x (w - 2) (t + s) = diag x (w - 1) (t + s))
    (hblack : diag x (w - 1) (tstar + s) = true)
    (hwhite_orig : ∀ t, lock ≤ t → diag x w (t + s) = false) :
    (∀ t, tstar + 1 ≤ t → diag y w t = false) ∧
    (let b := xor (diag y (w + 1) lock) (diag x (w + 1) (lock + s))
     ∀ t, lock ≤ t →
       diag y (w + 1) t = if b then !(diag x (w + 1) (t + s)) else diag x (w + 1) (t + s)) := by
  have hy_eq : ∀ t, u ≤ t → diag y (w - 2) t = diag y (w - 1) t := by
    intro t ht; rw [hshift_m2 t ht, hshift_m1 t ht, heq_orig t ht]
  have hy_black : diag y (w - 1) tstar = true := by
    rw [hshift_m1 tstar htstar, hblack]
  have hy_white : ∀ t, tstar + 1 ≤ t → diag y w t = false :=
    lemma_4_white_returns w hy hu htstar hy_eq hy_black
  refine ⟨hy_white, ?_⟩
  let z := shiftDiag x s
  have hz : IsRule30From z t0 := theorem_D_shift_isRule30From hx s
  have hconst := lemma_3_two_states_const (w + 1) hy hz (by omega : t0 ≤ lock)
    (fun t ht => by rw [show w + 1 - 1 = w by omega]; exact hy_white t (by omega))
    (fun t ht => by dsimp only [z]; rw [show w + 1 - 1 = w by omega, diag_shiftDiag]; exact hwhite_orig t ht)
    (fun t ht => by dsimp only [z]; rw [show w + 1 - 2 = w - 1 by omega, diag_shiftDiag]; exact hshift_m1 t (by omega))
  dsimp only
  intro t ht
  have h := hconst t ht
  dsimp only [z] at h
  rw [diag_shiftDiag, diag_shiftDiag] at h
  cases hb : xor (diag y (w + 1) lock) (diag x (w + 1) (lock + s)) <;>
  cases hy_t : diag y (w + 1) t <;> cases hx_t : diag x (w + 1) (t + s) <;> simp_all

/-! ### Shift Formula Disjointness and Unique Decoding (mod 16) -/

/-- The four trapping channels `k ∈ {3, 8, 29, 400}` together with their later gate bits. -/
inductive TrapConfig where
  | ch400 : TrapConfig
  | ch29 (b400 : Bool) : TrapConfig
  | ch8 (b29 b400 : Bool) : TrapConfig
  | ch3 (b8 b29 b400 : Bool) : TrapConfig
  deriving DecidableEq

/-- The shift formula mod 16 from Section 3.6:
`s ≡ h_k + Σ_{q > k} b_q · (P_q / 2) (mod 16)`. -/
def shiftFormula : TrapConfig → Nat
  | .ch400 => 8
  | .ch29 b400 => (4 + if b400 then 8 else 0) % 16
  | .ch8 b29 b400 => (2 + (if b29 then 4 else 0) + (if b400 then 8 else 0)) % 16
  | .ch3 b8 b29 b400 =>
      (1 + (if b8 then 2 else 0) + (if b29 then 4 else 0) + (if b400 then 8 else 0)) % 16

/-- **Disjointness and unique decoding of the shift formula**: The 15 possible
`(trapped channel, gate bits)` configurations map injectively onto `{1, 2, …, 15}` mod 16.
In particular, the shift mod 16 uniquely identifies the trapping channel and every gate bit. -/
theorem shiftFormula_injective (c1 c2 : TrapConfig) :
    shiftFormula c1 = shiftFormula c2 → c1 = c2 := by
  cases c1 with
  | ch400 => cases c2 <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> decide
  | ch29 b1 => cases b1 <;> cases c2 <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> decide
  | ch8 b1 b2 => cases b1 <;> cases b2 <;> cases c2 <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> decide
  | ch3 b1 b2 b3 => cases b1 <;> cases b2 <;> cases b3 <;> cases c2 <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> decide

theorem shiftFormula_pos (c : TrapConfig) : 1 ≤ shiftFormula c ∧ shiftFormula c ≤ 15 := by
  cases c with
  | ch400 => decide
  | ch29 b1 => cases b1 <;> decide
  | ch8 b1 b2 => cases b1 <;> cases b2 <;> decide
  | ch3 b1 b2 b3 => cases b1 <;> cases b2 <;> cases b3 <;> decide

/-! ## 4. Exact Kernel-Verified Single-Seed Base Diagonals (d = 0..9) -/

/-- Diagonal 0 of single-seed Rule 30 is all black for every `t ≥ 0`. -/
theorem cell_diag_0 (t : Nat) : diag cell 0 t = true := by
  unfold diag
  rw [show (0 : Int) - (t : Int) = -(t : Int) by omega]
  exact cell_left_edge t

/-- Diagonal 1 of single-seed Rule 30 is all black for every `t ≥ 1`. -/
theorem cell_diag_1 (t : Nat) (ht : 1 ≤ t) : diag cell 1 t = true := by
  have hk : ∀ m, diag cell 1 (1 + m) = true := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, diag_rule cell_isRule30 1 (Nat.zero_le _)]
      have hm2 : diag cell (1 - 2) (1 + m) = false := by
        unfold diag; exact cell_eq_false_of_lt (1 + m) _ (by omega)
      rw [hm2, show (1 : Int) - 1 = 0 by omega, cell_diag_0, ih]; rfl
  have := hk (t - 1)
  rwa [show 1 + (t - 1) = t by omega] at this

/-- **All-white gate 2 (exact for all time)**: Diagonal 2 of single-seed Rule 30
is white for every `t ≥ 2`. -/
theorem cell_diag_2_white (t : Nat) (ht : 2 ≤ t) : diag cell 2 t = false := by
  have h01 : ∀ n, 1 ≤ n → diag cell (2 - 2) n = diag cell (2 - 1) n := by
    intro n hn
    rw [show (2 : Int) - 2 = 0 by omega, show (2 : Int) - 1 = 1 by omega]
    rw [cell_diag_0 n, cell_diag_1 n hn]
  exact lemma_4_white_returns 2 cell_isRule30 (Nat.zero_le 1) (Nat.le_refl 1) h01 (cell_diag_1 1 (Nat.le_refl 1)) t ht

/-- **Channel 3 (exact for all time)**: Diagonal 3 equals `decide (t % 2 = 1)` for every `t ≥ 2`,
so it has period 2 and its complement equals a shift by 1. -/
theorem cell_diag_3_exact (t : Nat) (ht : 2 ≤ t) : diag cell 3 t = decide (t % 2 = 1) := by
  have hk : ∀ m, diag cell 3 (2 + m) = decide ((2 + m) % 2 = 1) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, diag_rule cell_isRule30 3 (Nat.zero_le _)]
      rw [show (3 : Int) - 2 = 1 by omega, show (3 : Int) - 1 = 2 by omega]
      rw [cell_diag_1 (2 + m) (by omega), cell_diag_2_white (2 + m) (by omega), ih]
      unfold rule
      have hmod : (2 + m) % 2 = 0 ∨ (2 + m) % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hnext : (2 + m + 1) % 2 = 1 := by omega
        simp [h0, hnext]
      · have hnext : (2 + m + 1) % 2 = 0 := by omega
        simp [h1, hnext]
  have := hk (t - 2)
  rwa [show 2 + (t - 2) = t by omega] at this

theorem cell_diag_3_complement_eq_shift_1 (t : Nat) (ht : 2 ≤ t) :
    !(diag cell 3 t) = diag cell 3 (t + 1) := by
  rw [cell_diag_3_exact t ht, cell_diag_3_exact (t + 1) (by omega)]
  have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hnext : (t + 1) % 2 = 1 := by omega
    simp [h0, hnext]
  · have hnext : (t + 1) % 2 = 0 := by omega
    simp [h1, hnext]

/-- Diagonal 4 (k+1 next to channel 3) is all black for every `t ≥ 2`. -/
theorem cell_diag_4_black (t : Nat) (ht : 2 ≤ t) : diag cell 4 t = true := by
  have hk : ∀ m, diag cell 4 (2 + m) = true := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, diag_rule cell_isRule30 4 (Nat.zero_le _)]
      rw [show (4 : Int) - 2 = 2 by omega, cell_diag_2_white (2 + m) (by omega), ih]
      unfold rule; cases diag cell (4 - 1) (2 + m) <;> rfl
  have := hk (t - 2)
  rwa [show 2 + (t - 2) = t by omega] at this

/-- Diagonal 5 equals `decide (t % 2 = 1)` for every `t ≥ 2`. -/
theorem cell_diag_5_exact (t : Nat) (ht : 2 ≤ t) : diag cell 5 t = decide (t % 2 = 1) := by
  cases t with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m =>
      have hm : 2 ≤ m + 1 ∨ m = 0 := by omega
      rcases hm with hm2 | rfl
      · rw [show m + 1 + 1 = (m + 1) + 1 by omega]
        rw [lemma_1_reset cell_isRule30 5 (Nat.zero_le _) (by rw [show (5 : Int) - 1 = 4 by omega]; exact cell_diag_4_black (m + 1) hm2)]
        rw [show (5 : Int) - 2 = 3 by omega, cell_diag_3_exact (m + 1) hm2]
        have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · have hnext : (m + 1 + 1) % 2 = 1 := by omega
          simp [h0, hnext]
        · have hnext : (m + 1 + 1) % 2 = 0 := by omega
          simp [h1, hnext]
      · decide

/-- Diagonal 6 equals `decide (t % 2 = 1)` for every `t ≥ 2`, hence equals diagonal 5. -/
theorem cell_diag_6_exact (t : Nat) (ht : 2 ≤ t) : diag cell 6 t = decide (t % 2 = 1) := by
  have hk : ∀ m, diag cell 6 (2 + m) = decide ((2 + m) % 2 = 1) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, diag_rule cell_isRule30 6 (Nat.zero_le _)]
      rw [show (6 : Int) - 2 = 4 by omega, show (6 : Int) - 1 = 5 by omega]
      rw [cell_diag_4_black (2 + m) (by omega), cell_diag_5_exact (2 + m) (by omega), ih]
      unfold rule
      have hmod : (2 + m) % 2 = 0 ∨ (2 + m) % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hnext : (2 + m + 1) % 2 = 1 := by omega
        simp [h0, hnext]
      · have hnext : (2 + m + 1) % 2 = 0 := by omega
        simp [h1, hnext]
  have := hk (t - 2)
  rwa [show 2 + (t - 2) = t by omega] at this

theorem cell_diag_5_eq_6 (t : Nat) (ht : 2 ≤ t) : diag cell 5 t = diag cell 6 t := by
  rw [cell_diag_5_exact t ht, cell_diag_6_exact t ht]

/-- **All-white gate 7 (exact for all time)**: Diagonal 7 of single-seed Rule 30
is white for every `t ≥ 0`. -/
theorem cell_diag_7_white (t : Nat) : diag cell 7 t = false := by
  match t with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | t + 4 =>
    have h56 : ∀ n, 2 ≤ n → diag cell (7 - 2) n = diag cell (7 - 1) n := by
      intro n hn
      rw [show (7 : Int) - 2 = 5 by omega, show (7 : Int) - 1 = 6 by omega]
      exact cell_diag_5_eq_6 n hn
    have h6_3 : diag cell (7 - 1) 3 = true := by
      rw [show (7 : Int) - 1 = 6 by omega, cell_diag_6_exact 3 (by omega)]; decide
    exact lemma_4_white_returns 7 cell_isRule30 (Nat.zero_le 2) (by omega : 2 ≤ 3) h56 h6_3 (t + 4) (by omega)

/-- **Channel 8 (exact for all time)**: Diagonal 8 equals `decide (t % 4 < 2)` for every `t ≥ 4`,
so it has period 4 and its complement equals a shift by 2. -/
theorem cell_diag_8_exact (t : Nat) (ht : 4 ≤ t) : diag cell 8 t = decide (t % 4 < 2) := by
  have hk : ∀ m, diag cell 8 (4 + m) = decide ((4 + m) % 4 < 2) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 4 + (m + 1) = (4 + m) + 1 by omega, diag_rule cell_isRule30 8 (Nat.zero_le _)]
      rw [show (8 : Int) - 2 = 6 by omega, show (8 : Int) - 1 = 7 by omega]
      rw [cell_diag_6_exact (4 + m) (by omega), cell_diag_7_white (4 + m), ih]
      unfold rule
      have hmod : (4 + m) % 4 = 0 ∨ (4 + m) % 4 = 1 ∨ (4 + m) % 4 = 2 ∨ (4 + m) % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · have h2m : (4 + m) % 2 = 0 := by omega
        have hn : (4 + m + 1) % 4 = 1 := by omega
        simp [h0, h2m, hn]
      · have h2m : (4 + m) % 2 = 1 := by omega
        have hn : (4 + m + 1) % 4 = 2 := by omega
        simp [h1, h2m, hn]
      · have h2m : (4 + m) % 2 = 0 := by omega
        have hn : (4 + m + 1) % 4 = 3 := by omega
        simp [h2, h2m, hn]
      · have h2m : (4 + m) % 2 = 1 := by omega
        have hn : (4 + m + 1) % 4 = 0 := by omega
        simp [h3, h2m, hn]
  have := hk (t - 4)
  rwa [show 4 + (t - 4) = t by omega] at this

theorem cell_diag_8_complement_eq_shift_2 (t : Nat) (ht : 4 ≤ t) :
    !(diag cell 8 t) = diag cell 8 (t + 2) := by
  rw [cell_diag_8_exact t ht, cell_diag_8_exact (t + 2) (by omega)]
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hn : (t + 2) % 4 = 2 := by omega
    simp [h0, hn]
  · have hn : (t + 2) % 4 = 3 := by omega
    simp [h1, hn]
  · have hn : (t + 2) % 4 = 0 := by omega
    simp [h2, hn]
  · have hn : (t + 2) % 4 = 1 := by omega
    simp [h3, hn]

/-- Diagonal 9 (k+1 next to channel 8) is all black for every `t ≥ 5`. -/
theorem cell_diag_9_black (t : Nat) (ht : 5 ≤ t) : diag cell 9 t = true := by
  have hk : ∀ m, diag cell 9 (5 + m) = true := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 5 + (m + 1) = (5 + m) + 1 by omega, diag_rule cell_isRule30 9 (Nat.zero_le _)]
      rw [show (9 : Int) - 2 = 7 by omega, cell_diag_7_white (5 + m), ih]
      unfold rule; cases diag cell (9 - 1) (5 + m) <;> rfl
  have := hk (t - 5)
  rwa [show 5 + (t - 5) = t by omega] at this

/-! ## 5. Local Gate-Bit Mechanism (local gate-bit mechanism, Lemmas G1–G3, Prop G4, Theorem G5) -/

/-- **Lemma G1**: If diagonal `w` is black at row `t`, then
`a_w(t + 1) = !(a_{w - 2}(t))`. -/
theorem lemma_G1_end_black_run {y : Nat → Int → Bool} {t0 : Nat} (hy : IsRule30From y t0)
    (w : Int) {t : Nat} (ht : t0 ≤ t) (h1 : diag y w t = true) :
    diag y w (t + 1) = !(diag y (w - 2) t) := by
  rw [diag_rule hy w ht, h1]
  unfold rule
  cases diag y (w - 2) t <;> cases diag y (w - 1) t <;> rfl

/-- Corollary of Lemma G1: if `tb` is the last black row of gate `w` (so `w` is black at `tb`
and white at `tb + 1`), then `diag y (w - 2) tb = true`. -/
theorem lemma_G1_last_black_driver {y : Nat → Int → Bool} {t0 : Nat} (hy : IsRule30From y t0)
    (w : Int) {tb : Nat} (htb : t0 ≤ tb)
    (h1 : diag y w tb = true) (h0 : diag y w (tb + 1) = false) :
    diag y (w - 2) tb = true := by
  have heq := lemma_G1_end_black_run hy w htb h1
  rw [h0] at heq
  cases hdrv : diag y (w - 2) tb
  · rw [hdrv] at heq; cases heq
  · rfl

/-- **Lemma G2**: If gate `w` is black at row `t`, then
`a_{w + 1}(t + 1) = !(a_{w - 1}(t))`. -/
theorem lemma_G2_black_gate_reset {y : Nat → Int → Bool} {t0 : Nat} (hy : IsRule30From y t0)
    (w : Int) {t : Nat} (ht : t0 ≤ t) (h1 : diag y w t = true) :
    diag y (w + 1) (t + 1) = !(diag y (w - 1) t) := by
  have := lemma_1_reset hy (w + 1) ht (by rw [show w + 1 - 1 = w by omega]; exact h1)
  rwa [show w + 1 - 2 = w - 1 by omega] at this

/-- **Lemma G3**: If gate `w` is white at row `t`,
then `a_{w + 1}(t + 1) = xor (a_{w - 1}(t)) (a_{w + 1}(t))`. -/
theorem lemma_G3_white_gate_free {y : Nat → Int → Bool} {t0 : Nat} (hy : IsRule30From y t0)
    (w : Int) {t : Nat} (ht : t0 ≤ t) (h0 : diag y w t = false) :
    diag y (w + 1) (t + 1) = xor (diag y (w - 1) t) (diag y (w + 1) t) := by
  rw [diag_rule hy (w + 1) ht, show w + 1 - 1 = w by omega, show w + 1 - 2 = w - 1 by omega, h0]
  unfold rule
  cases diag y (w - 1) t <;> cases diag y (w + 1) t <;> rfl

/-- XOR of `f a, f (a + 1), …, f (a + len - 1)`. -/
def xorRange (f : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => false
  | len + 1 => xor (xorRange f a len) (f (a + len))

/-- **Proposition G4**: If gate `w` is black at `tb` and white on `tb + 1, …, t1 - 1`,
then `diag y (w + 1) t1 = !(xor (diag y (w - 1) tb) (xorRange (diag y (w - 1)) (tb + 1) (t1 - (tb + 1))))`. -/
theorem prop_G4_lock_row_parity {y : Nat → Int → Bool} {t0 tb t1 : Nat} (w : Int)
    (hy : IsRule30From y t0) (htb : t0 ≤ tb) (hge : tb + 1 ≤ t1)
    (hblack : diag y w tb = true)
    (hwhite : ∀ t, tb + 1 ≤ t → t < t1 → diag y w t = false) :
    diag y (w + 1) t1 =
      !(xor (diag y (w - 1) tb) (xorRange (diag y (w - 1)) (tb + 1) (t1 - (tb + 1)))) := by
  have hk : ∀ m, tb + 1 + m ≤ t1 →
      diag y (w + 1) (tb + 1 + m) =
        !(xor (diag y (w - 1) tb) (xorRange (diag y (w - 1)) (tb + 1) m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [xorRange, lemma_G2_black_gate_reset hy w htb hblack]
    | succ m ih =>
      intro hle
      rw [show tb + 1 + (m + 1) = (tb + 1 + m) + 1 by omega]
      rw [lemma_G3_white_gate_free hy w (by omega) (hwhite (tb + 1 + m) (by omega) (by omega))]
      rw [ih (by omega)]
      change xor (diag y (w - 1) (tb + 1 + m)) (!(xor (diag y (w - 1) tb) (xorRange (diag y (w - 1)) (tb + 1) m))) =
        !(xor (diag y (w - 1) tb) (xor (xorRange (diag y (w - 1)) (tb + 1) m) (diag y (w - 1) (tb + 1 + m))))
      cases diag y (w - 1) (tb + 1 + m) <;> cases diag y (w - 1) tb <;>
        cases xorRange (diag y (w - 1)) (tb + 1) m <;> rfl
  have := hk (t1 - (tb + 1)) (by omega)
  rwa [show tb + 1 + (t1 - (tb + 1)) = t1 by omega] at this

/-- Helper: evolution of the channel difference behind two white gates. -/
theorem diff_behind_white_gates {y z : Nat → Int → Bool} {t0 m t1 : Nat} (w : Int)
    (hy : IsRule30From y t0) (hz : IsRule30From z t0)
    (hm : t0 ≤ m) (hle : m ≤ t1)
    (hwy : ∀ t, m ≤ t → t < t1 → diag y w t = false)
    (hwz : ∀ t, m ≤ t → t < t1 → diag z w t = false) :
    xor (diag y (w + 1) t1) (diag z (w + 1) t1) =
      xor (xor (diag y (w + 1) m) (diag z (w + 1) m))
          (xorRange (fun t => xor (diag y (w - 1) t) (diag z (w - 1) t)) m (t1 - m)) := by
  have hk : ∀ len, m + len ≤ t1 →
      xor (diag y (w + 1) (m + len)) (diag z (w + 1) (m + len)) =
        xor (xor (diag y (w + 1) m) (diag z (w + 1) m))
            (xorRange (fun t => xor (diag y (w - 1) t) (diag z (w - 1) t)) m len) := by
    intro len
    induction len with
    | zero => intro _; simp [xorRange]
    | succ len ih =>
      intro hlen
      rw [show m + (len + 1) = (m + len) + 1 by omega]
      rw [lemma_G3_white_gate_free hy w (by omega) (hwy (m + len) (by omega) (by omega))]
      rw [lemma_G3_white_gate_free hz w (by omega) (hwz (m + len) (by omega) (by omega))]
      have hprev := ih (by omega)
      have hstep :
          xor (xor (diag y (w - 1) (m + len)) (diag y (w + 1) (m + len)))
              (xor (diag z (w - 1) (m + len)) (diag z (w + 1) (m + len))) =
          xor (xor (diag y (w + 1) (m + len)) (diag z (w + 1) (m + len)))
              (xor (diag y (w - 1) (m + len)) (diag z (w - 1) (m + len))) := by
        cases diag y (w - 1) (m + len) <;> cases diag y (w + 1) (m + len) <;>
        cases diag z (w - 1) (m + len) <;> cases diag z (w + 1) (m + len) <;> rfl
      rw [hstep, hprev]
      change xor (xor (xor (diag y (w + 1) m) (diag z (w + 1) m))
                      (xorRange (fun t => xor (diag y (w - 1) t) (diag z (w - 1) t)) m len))
                 (xor (diag y (w - 1) (m + len)) (diag z (w - 1) (m + len))) =
             xor (xor (diag y (w + 1) m) (diag z (w + 1) m))
                 (xor (xorRange (fun t => xor (diag y (w - 1) t) (diag z (w - 1) t)) m len)
                      (xor (diag y (w - 1) (m + len)) (diag z (w - 1) (m + len))))
      cases xor (diag y (w + 1) m) (diag z (w + 1) m) <;>
      cases xorRange (fun t => xor (diag y (w - 1) t) (diag z (w - 1) t)) m len <;>
      cases xor (diag y (w - 1) (m + len)) (diag z (w - 1) (m + len)) <;> rfl
  have := hk (t1 - m) (by omega)
  rwa [show m + (t1 - m) = t1 by omega] at this

/-- **Theorem G5**:
Suppose `tb` is the last black row of gate `w` in `y` (so `diag y w tb = true`,
`diag y w (tb + 1) = false`, and `diag y w t = false` for `tb < t < t1`),
`diag z w t = false` for `tb < t < t1` (which holds whenever `tb ≥ tau`),
and the driver-difference parity over `tb + 1 ≤ t < t1` is `false` (automatic when `t1 = tb + 1`).
Then the gate bit at `t1` is `xor u (diag z (w + 1) (tb + 1))`,
where `u = xor (diag y (w - 2) tb) (diag y (w - 1) tb)`. -/
theorem theorem_G5_late_gate_bit {y z : Nat → Int → Bool} {t0 tb t1 : Nat} (w : Int)
    (hy : IsRule30From y t0) (hz : IsRule30From z t0)
    (htb : t0 ≤ tb) (hge : tb + 1 ≤ t1)
    (hblack_y : diag y w tb = true)
    (hwhite_y_next : diag y w (tb + 1) = false)
    (hwhite_y : ∀ t, tb + 1 ≤ t → t < t1 → diag y w t = false)
    (hwhite_z : ∀ t, tb + 1 ≤ t → t < t1 → diag z w t = false)
    (hparity : xorRange (fun t => xor (diag y (w - 1) t) (diag z (w - 1) t)) (tb + 1) (t1 - (tb + 1)) = false) :
    xor (diag y (w + 1) t1) (diag z (w + 1) t1) =
      xor (xor (diag y (w - 2) tb) (diag y (w - 1) tb)) (diag z (w + 1) (tb + 1)) := by
  rw [diff_behind_white_gates w hy hz (by omega) hge hwhite_y hwhite_z, hparity, Bool.xor_false]
  have hdrv : diag y (w - 2) tb = true :=
    lemma_G1_last_black_driver hy w htb hblack_y hwhite_y_next
  have hres : diag y (w + 1) (tb + 1) = !(diag y (w - 1) tb) :=
    lemma_G2_black_gate_reset hy w htb hblack_y
  rw [hdrv, hres]
  cases diag y (w - 1) tb <;> cases diag z (w + 1) (tb + 1) <;> rfl

/-- **Theorem G5 equal case (`tb = tau`)**: When `diag z w tb = true` as well, the formula
simplifies to `xor (diag y (w - 1) tb) (diag z (w - 1) tb)`. -/
theorem theorem_G5_equal_case {y z : Nat → Int → Bool} {t0 tb t1 : Nat} (w : Int)
    (hy : IsRule30From y t0) (hz : IsRule30From z t0)
    (htb : t0 ≤ tb) (hge : tb + 1 ≤ t1)
    (hblack_y : diag y w tb = true)
    (hblack_z : diag z w tb = true)
    (hwhite_y : ∀ t, tb + 1 ≤ t → t < t1 → diag y w t = false)
    (hwhite_z : ∀ t, tb + 1 ≤ t → t < t1 → diag z w t = false)
    (hparity : xorRange (fun t => xor (diag y (w - 1) t) (diag z (w - 1) t)) (tb + 1) (t1 - (tb + 1)) = false) :
    xor (diag y (w + 1) t1) (diag z (w + 1) t1) =
      xor (diag y (w - 1) tb) (diag z (w - 1) tb) := by
  rw [diff_behind_white_gates w hy hz (by omega) hge hwhite_y hwhite_z, hparity, Bool.xor_false]
  rw [lemma_G2_black_gate_reset hy w htb hblack_y, lemma_G2_black_gate_reset hz w htb hblack_z]
  cases diag y (w - 1) tb <;> cases diag z (w - 1) tb <;> rfl

/-- **Early gate formula**: When `diag z w tau = true`, `diag y w tau = false`,
both gates are white on `tau + 1 ≤ t < t1`, and the driver-difference parity is `false`,
the gate bit is `!(xor (diag y (w + 1) tau) (xor (diag y (w - 1) tau) (diag z (w - 1) tau)))`. -/
theorem theorem_early_gate_bit {y z : Nat → Int → Bool} {t0 tau t1 : Nat} (w : Int)
    (hy : IsRule30From y t0) (hz : IsRule30From z t0)
    (htau : t0 ≤ tau) (hge : tau + 1 ≤ t1)
    (hwhite_y_tau : diag y w tau = false)
    (hblack_z_tau : diag z w tau = true)
    (hwhite_y : ∀ t, tau + 1 ≤ t → t < t1 → diag y w t = false)
    (hwhite_z : ∀ t, tau + 1 ≤ t → t < t1 → diag z w t = false)
    (hparity : xorRange (fun t => xor (diag y (w - 1) t) (diag z (w - 1) t)) (tau + 1) (t1 - (tau + 1)) = false) :
    xor (diag y (w + 1) t1) (diag z (w + 1) t1) =
      !(xor (diag y (w + 1) tau) (xor (diag y (w - 1) tau) (diag z (w - 1) tau))) := by
  rw [diff_behind_white_gates w hy hz (by omega) hge hwhite_y hwhite_z, hparity, Bool.xor_false]
  rw [lemma_G3_white_gate_free hy w htau hwhite_y_tau, lemma_G2_black_gate_reset hz w htau hblack_z_tau]
  cases diag y (w - 1) tau <;> cases diag y (w + 1) tau <;> cases diag z (w - 1) tau <;> rfl

end Rule30LeftBeamGates
end Ruliology.CellularAutomata
