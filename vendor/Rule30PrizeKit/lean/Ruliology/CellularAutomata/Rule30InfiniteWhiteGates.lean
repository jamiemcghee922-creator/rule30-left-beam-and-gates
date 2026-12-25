module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Infinitely Many All-White Left-Diagonal Gates in Single-Seed Rule 30

Formalises the left-diagonal periodicity and white-gate theorems directly on the official
Rule30PrizeKit single-seed Rule 30 evolution Rule30Jen.cell, using core Lean 4.35.0
only (no Mathlib, no sorry, no native_decide, no bv_decide, no custom axiom).

## Contents

1. Left-diagonal recurrence bridge (leftDiag):
   - leftDiag_step: leftDiag d (t + 1) = xor (leftDiag (d - 2) t) (leftDiag (d - 1) t || leftDiag d t)
   - Exact base diagonals: leftDiag_zero, leftDiag_one, leftDiag_two (base white gate d = 2).
2. Doubling-versus-reset & eventual power-of-2 periodicity (periodicity analysis):
   - leftDiag_reset (black d - 1 wipes memory) and leftDiag_memory (white d - 1 XORs).
   - Constructive tail operator tailNext P u v (F(u, v)), its uniqueness (tailNext_unique),
     and leftDiag_tail_of_nonZero (non-zero d - 1 forces period P).
   - White-gate memory step: leftDiag_white_gate_even_period (even parity -> period P),
     leftDiag_white_gate_odd_complement / leftDiag_white_gate_odd_period (odd parity -> period 2 * P,
     not period P), and leftDiag_channel_nonZero.
   - leftDiag_eventually_pow2_periodic and leftDiag_eventuallyPeriodic:
     every left diagonal of single-seed Rule 30 is eventually periodic with a power-of-2 period.
3. Gate formation, injectivity & one-step partial-reset recovery (gate-formation analysis, Theorems G1-G2):
   - theorem_G1_white_gate_iff: IsZeroTail (tailNext P u v) <-> forall r, u r = v r.
   - theorem_G1_all_black_iff: IsOneTail (tailNext P u v) <-> IsZeroTail u.
   - leftDiag_no_two_consecutive_white and leftDiag_all_black_iff_prev2_white:
     for d >= 2, EventuallyAllBlack d <-> EventuallyAllWhite (d - 2).
   - theorem_G2_tailPrev_left_inv and theorem_G2_tailMap_injective:
     T(u, v) = (v, F(u, v)) is injective on non-zero period-P pairs.
   - theorem_G2_partial_reset_recovery: a period drop to Q cannot persist for two consecutive diagonals.
4. Infinitely many all-white gates in single-seed Rule 30 (gate-formation analysis, Theorem G3):
   - theorem_G3_next_white_gate: after any eventual all-white gate d_g >= 2 with period-P left neighbour,
     another eventual all-white gate d_{g+1} occurs with d_g < d_{g+1} <= d_g + (2 ^ P' - 1) ^ 2 + 2.
   - theorem_G3_infinitely_many_white_gates:
     forall N : Nat, exists d, N <= d and EventuallyAllWhite d.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30InfiniteWhiteGates

open Rule30Jen

/-! ## 1. Left-Diagonal Recurrence Bridge on Rule30Jen.cell -/

/-- Left diagonal d of single-seed Rule 30, read along row t:
leftDiag d t = Rule30Jen.cell t (d - t). -/
def leftDiag (d t : Nat) : Bool :=
  cell t ((d : Int) - (t : Int))

/-- Exact left-diagonal recurrence directly from Rule30Jen.cell. -/
theorem leftDiag_step (d : Nat) (hd : 2 ≤ d) (t : Nat) :
    leftDiag d (t + 1) = xor (leftDiag (d - 2) t) (leftDiag (d - 1) t || leftDiag d t) := by
  unfold leftDiag
  show rule
    (cell t (((d : Int) - ((t + 1 : Nat) : Int)) - 1))
    (cell t ((d : Int) - ((t + 1 : Nat) : Int)))
    (cell t (((d : Int) - ((t + 1 : Nat) : Int)) + 1)) =
    xor (cell t (((d - 2 : Nat) : Int) - (t : Int)))
        (cell t (((d - 1 : Nat) : Int) - (t : Int)) || cell t ((d : Int) - (t : Int)))
  unfold rule
  congr 1
  · congr 1; omega
  · congr 1 <;> congr 1 <;> omega

/-- Base case d = 0: left diagonal 0 is all black for every t >= 0. -/
theorem leftDiag_zero (t : Nat) : leftDiag 0 t = true := by
  unfold leftDiag
  rw [show ((0 : Nat) : Int) - (t : Int) = -(t : Int) by omega]
  exact cell_left_edge t

/-- Base case d = 1: left diagonal 1 is all black for every t >= 1. -/
theorem leftDiag_one (t : Nat) (ht : 1 ≤ t) : leftDiag 1 t = true := by
  have hk : ∀ m, leftDiag 1 (1 + m) = true := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      unfold leftDiag at ih ⊢
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega]
      show rule
        (cell (1 + m) ((((1 : Nat) : Int) - ((1 + m + 1 : Nat) : Int)) - 1))
        (cell (1 + m) (((1 : Nat) : Int) - ((1 + m + 1 : Nat) : Int)))
        (cell (1 + m) ((((1 : Nat) : Int) - ((1 + m + 1 : Nat) : Int)) + 1)) = true
      have hL : cell (1 + m) ((((1 : Nat) : Int) - ((1 + m + 1 : Nat) : Int)) - 1) = false :=
        cell_eq_false_of_lt (1 + m) _ (by omega)
      have hC : cell (1 + m) (((1 : Nat) : Int) - ((1 + m + 1 : Nat) : Int)) = true := by
        rw [show ((1 : Nat) : Int) - ((1 + m + 1 : Nat) : Int) = -((1 + m : Nat) : Int) by omega]
        exact cell_left_edge (1 + m)
      have hR : cell (1 + m) ((((1 : Nat) : Int) - ((1 + m + 1 : Nat) : Int)) + 1) = true := by
        rw [show (((1 : Nat) : Int) - ((1 + m + 1 : Nat) : Int)) + 1 = ((1 : Nat) : Int) - ((1 + m : Nat) : Int) by omega]
        exact ih
      rw [hL, hC, hR]; rfl
  have h := hk (t - 1)
  rwa [show 1 + (t - 1) = t by omega] at h

/-- Base case d = 2: left diagonal 2 is all white for every t >= 2 (first white gate). -/
theorem leftDiag_two (t : Nat) (ht : 2 ≤ t) : leftDiag 2 t = false := by
  have hk : ∀ m, leftDiag 2 (2 + m) = false := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, leftDiag_step 2 (by omega)]
      rw [leftDiag_zero (2 + m), leftDiag_one (2 + m) (by omega), ih]
      rfl
  have h := hk (t - 2)
  rwa [show 2 + (t - 2) = t by omega] at h

/-! ### Periodicity and Tail Predicates -/

/-- u is a P-periodic function (with P > 0). -/
def IsPeriodic (P : Nat) (u : Nat → Bool) : Prop :=
  0 < P ∧ ∀ r, u (r + P) = u r

/-- f settles to the P-periodic tail u from row T onward. -/
def IsTail (f : Nat → Bool) (P : Nat) (u : Nat → Bool) (T : Nat) : Prop :=
  IsPeriodic P u ∧ ∀ t, T ≤ t → f t = u t

/-- f eventually settles to the P-periodic tail u. -/
def HasPeriodicTail (f : Nat → Bool) (P : Nat) (u : Nat → Bool) : Prop :=
  ∃ T, IsTail f P u T

/-- f is eventually periodic with period P > 0. -/
def EventuallyPeriodicWith (f : Nat → Bool) (P : Nat) : Prop :=
  0 < P ∧ ∃ T, ∀ t, T ≤ t → f (t + P) = f t

/-- Left diagonal d is eventually all white (an all-white gate). -/
def EventuallyAllWhite (d : Nat) : Prop :=
  ∃ T, ∀ t, T ≤ t → leftDiag d t = false

/-- Left diagonal d is eventually all black. -/
def EventuallyAllBlack (d : Nat) : Prop :=
  ∃ T, ∀ t, T ≤ t → leftDiag d t = true

/-- A periodic tail is all white. -/
def IsZeroTail (u : Nat → Bool) : Prop := ∀ r, u r = false

/-- A periodic tail is all black. -/
def IsOneTail (u : Nat → Bool) : Prop := ∀ r, u r = true

/-- A periodic tail is not all white. -/
def IsNonZeroTail (u : Nat → Bool) : Prop := ∃ r, u r = true

theorem isPeriodic_add_mul {P : Nat} {u : Nat → Bool} (hu : IsPeriodic P u) :
    ∀ n r, u (r + n * P) = u r
  | 0, r => by simp
  | n + 1, r => by
    rw [show r + (n + 1) * P = (r + n * P) + P by rw [Nat.add_mul, Nat.one_mul]; omega]
    rw [hu.2, isPeriodic_add_mul hu n r]

theorem isPeriodic_mod {P : Nat} {u : Nat → Bool} (hu : IsPeriodic P u) (r : Nat) :
    u r = u (r % P) := by
  have hdiv : r = r % P + (r / P) * P := by
    have := Nat.div_add_mod r P
    rw [Nat.mul_comm] at this
    omega
  conv => lhs; rw [hdiv]
  exact isPeriodic_add_mul hu (r / P) (r % P)

theorem isPeriodic_mul_period {P : Nat} {u : Nat → Bool} (hu : IsPeriodic P u) (k : Nat) (hk : 0 < k) :
    IsPeriodic (k * P) u :=
  ⟨Nat.mul_pos hk hu.1, fun r => isPeriodic_add_mul hu k r⟩

theorem isNonZeroTail_exists_in_window {P : Nat} {v : Nat → Bool}
    (hv : IsPeriodic P v) (hnz : IsNonZeroTail v) (s : Nat) :
    ∃ k, k < P ∧ v (s + k) = true := by
  rcases hnz with ⟨r₀, hr₀⟩
  let r := r₀ % P
  have hr : v r = true := by rw [← isPeriodic_mod hv r₀]; exact hr₀
  let sm := s % P
  have hsm : sm < P := Nat.mod_lt s hv.1
  have hrlt : r < P := Nat.mod_lt r₀ hv.1
  by_cases hle : sm ≤ r
  · refine ⟨r - sm, by omega, ?_⟩
    rw [isPeriodic_mod hv (s + (r - sm))]
    have hmod : (s + (r - sm)) % P = r := by
      have : s + (r - sm) = (s / P) * P + r := by
        have := Nat.div_add_mod s P
        rw [Nat.mul_comm] at this
        omega
      rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
    rw [hmod]; exact hr
  · refine ⟨P + r - sm, by omega, ?_⟩
    rw [isPeriodic_mod hv (s + (P + r - sm))]
    have hmod : (s + (P + r - sm)) % P = r := by
      have : s + (P + r - sm) = (s / P + 1) * P + r := by
        have := Nat.div_add_mod s P
        rw [Nat.mul_comm] at this
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
    rw [hmod]; exact hr

theorem hasPeriodicTail_unique {f : Nat → Bool} {P : Nat} {u₁ u₂ : Nat → Bool}
    (h₁ : HasPeriodicTail f P u₁) (h₂ : HasPeriodicTail f P u₂) :
    ∀ r, u₁ r = u₂ r := by
  rcases h₁ with ⟨T₁, hp₁, ht₁⟩
  rcases h₂ with ⟨T₂, hp₂, ht₂⟩
  intro r
  let n := max T₁ T₂
  have hn : max T₁ T₂ ≤ r + n * P := by
    have : n ≤ n * P := Nat.le_mul_of_pos_right n hp₁.1
    omega
  rw [← isPeriodic_add_mul hp₁ n r, ← isPeriodic_add_mul hp₂ n r]
  rw [← ht₁ (r + n * P) (Nat.le_trans (Nat.le_max_left T₁ T₂) hn)]
  exact ht₂ (r + n * P) (Nat.le_trans (Nat.le_max_right T₁ T₂) hn)

/-- Extract the unique P-periodic tail from EventuallyPeriodicWith f P. -/
def extractTail (f : Nat → Bool) (P T : Nat) (r : Nat) : Bool :=
  f (T * P + r % P)

theorem extractTail_isTail {f : Nat → Bool} {P T : Nat} (hP : 0 < P)
    (hf : ∀ t, T ≤ t → f (t + P) = f t) :
    IsTail f P (extractTail f P T) T := by
  have hmul : ∀ n t, T ≤ t → f (t + n * P) = f t := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      rw [show t + (n + 1) * P = (t + n * P) + P by rw [Nat.add_mul, Nat.one_mul]; omega]
      rw [hf _ (by omega), ih t ht]
  refine ⟨⟨hP, fun r => ?_⟩, fun t ht => ?_⟩
  · unfold extractTail
    rw [Nat.add_mod_right]
  · unfold extractTail
    have hTle : T ≤ T * P := Nat.le_mul_of_pos_right T hP
    have hdiv : t = t % P + (t / P) * P := by
      have := Nat.div_add_mod t P
      rw [Nat.mul_comm] at this
      omega
    have h1 : f (t + T * P) = f t := hmul T t ht
    have h2 : f (T * P + t % P + (t / P) * P) = f (T * P + t % P) :=
      hmul (t / P) (T * P + t % P) (by omega)
    have heq : t + T * P = T * P + t % P + (t / P) * P := by omega
    rw [← h1, heq, h2]

theorem isTail_to_eventuallyPeriodicWith {f : Nat → Bool} {P : Nat} {u : Nat → Bool} {T : Nat}
    (h : IsTail f P u T) : EventuallyPeriodicWith f P :=
  ⟨h.1.1, T, fun t ht => by rw [h.2 (t + P) (by omega), h.2 t ht, h.1.2 t]⟩

theorem isTail_mono_T {f : Nat → Bool} {P : Nat} {u : Nat → Bool} {T₁ T₂ : Nat}
    (h : IsTail f P u T₁) (hle : T₁ ≤ T₂) : IsTail f P u T₂ :=
  ⟨h.1, fun t ht => h.2 t (Nat.le_trans hle ht)⟩

theorem isTail_mul_period {f : Nat → Bool} {P : Nat} {u : Nat → Bool} {T : Nat}
    (h : IsTail f P u T) (k : Nat) (hk : 0 < k) : IsTail f (k * P) u T :=
  ⟨isPeriodic_mul_period h.1 k hk, h.2⟩

theorem isZeroTail_or_isNonZeroTail (u : Nat → Bool) :
    IsZeroTail u ∨ IsNonZeroTail u := by
  by_cases h : ∃ r, u r = true
  · exact Or.inr h
  · refine Or.inl (fun r => ?_)
    cases hr : u r
    · rfl
    · exact absurd ⟨r, hr⟩ h

theorem isZeroTail_iff_eventuallyAllWhite {d P : Nat} {u : Nat → Bool}
    (h : HasPeriodicTail (leftDiag d) P u) :
    IsZeroTail u ↔ EventuallyAllWhite d := by
  rcases h with ⟨T, hp, ht⟩
  constructor
  · intro hz
    exact ⟨T, fun t hle => by rw [ht t hle, hz t]⟩
  · rintro ⟨T₂, hw⟩ r
    let n := max T T₂
    have hn : max T T₂ ≤ r + n * P := by
      have : n ≤ n * P := Nat.le_mul_of_pos_right n hp.1
      omega
    rw [← isPeriodic_add_mul hp n r, ← ht (r + n * P) (Nat.le_trans (Nat.le_max_left T T₂) hn)]
    exact hw (r + n * P) (Nat.le_trans (Nat.le_max_right T T₂) hn)

theorem isOneTail_iff_eventuallyAllBlack {d P : Nat} {u : Nat → Bool}
    (h : HasPeriodicTail (leftDiag d) P u) :
    IsOneTail u ↔ EventuallyAllBlack d := by
  rcases h with ⟨T, hp, ht⟩
  constructor
  · intro ho
    exact ⟨T, fun t hle => by rw [ht t hle, ho t]⟩
  · rintro ⟨T₂, hb⟩ r
    let n := max T T₂
    have hn : max T T₂ ≤ r + n * P := by
      have : n ≤ n * P := Nat.le_mul_of_pos_right n hp.1
      omega
    rw [← isPeriodic_add_mul hp n r, ← ht (r + n * P) (Nat.le_trans (Nat.le_max_left T T₂) hn)]
    exact hb (r + n * P) (Nat.le_trans (Nat.le_max_right T T₂) hn)

/-! ## 2. Doubling-versus-Reset & Eventual Power-of-2 Periodicity (periodicity analysis) -/

/-- Reset step: whenever diagonal d - 1 is black, diagonal d's next value
is !(leftDiag (d - 2) t), wiping its previous memory. -/
theorem leftDiag_reset (d : Nat) (hd : 2 ≤ d) (t : Nat) (hv : leftDiag (d - 1) t = true) :
    leftDiag d (t + 1) = !(leftDiag (d - 2) t) := by
  rw [leftDiag_step d hd t, hv]
  cases leftDiag (d - 2) t <;> rfl

/-- Memory step: whenever diagonal d - 1 is white, diagonal d XORs its previous
value with diagonal d - 2. -/
theorem leftDiag_memory (d : Nat) (hd : 2 ≤ d) (t : Nat) (hv : leftDiag (d - 1) t = false) :
    leftDiag d (t + 1) = xor (leftDiag (d - 2) t) (leftDiag d t) := by
  rw [leftDiag_step d hd t, hv]
  cases leftDiag (d - 2) t <;> cases leftDiag d t <;> rfl

/-- Iterate the diagonal recurrence k steps forward from index start, starting from bit b. -/
def stepRec (u v : Nat → Bool) (start : Nat) : Nat → Bool → Bool
  | 0, b => b
  | k + 1, b => xor (u (start + k)) (v (start + k) || stepRec u v start k b)

theorem stepRec_add (u v : Nat → Bool) (s m n : Nat) (b : Bool) :
    stepRec u v s (m + n) b = stepRec u v (s + m) n (stepRec u v s m b) := by
  induction n with
  | zero => simp [stepRec]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    simp only [stepRec, ih]
    rw [show s + (m + n) = s + m + n by omega]

theorem stepRec_indep (u v : Nat → Bool) (s : Nat) :
    ∀ m, (∃ k, k < m ∧ v (s + k) = true) → ∀ b₁ b₂, stepRec u v s m b₁ = stepRec u v s m b₂
  | 0, ⟨_, hk, _⟩, _, _ => by omega
  | m + 1, ⟨k, hk, hvk⟩, b₁, b₂ => by
    simp only [stepRec]
    by_cases heq : k = m
    · subst heq
      rw [hvk]
      simp
    · have hlt : k < m := by omega
      rw [stepRec_indep u v s m ⟨k, hlt, hvk⟩ b₁ b₂]

theorem stepRec_periodic {P : Nat} {u v : Nat → Bool}
    (hu : IsPeriodic P u) (hv : IsPeriodic P v) (s m : Nat) (b : Bool) :
    stepRec u v (s + P) m b = stepRec u v s m b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [stepRec, ih]
    rw [show s + P + m = (s + m) + P by omega, hu.2, hv.2]

/-- Constructive tail operator F(u, v) for a non-zero P-periodic tail v:
iterates the diagonal recurrence for one full period P from false. -/
def tailNext (P : Nat) (u v : Nat → Bool) (r : Nat) : Bool :=
  stepRec u v r P false

theorem tailNext_isPeriodic {P : Nat} {u v : Nat → Bool}
    (hu : IsPeriodic P u) (hv : IsPeriodic P v) :
    IsPeriodic P (tailNext P u v) :=
  ⟨hu.1, fun r => stepRec_periodic hu hv r P false⟩

theorem tailNext_recurrence {P : Nat} {u v : Nat → Bool}
    (hu : IsPeriodic P u) (hv : IsPeriodic P v) (hnz : IsNonZeroTail v) (r : Nat) :
    tailNext P u v (r + 1) = xor (u r) (v r || tailNext P u v r) := by
  unfold tailNext
  have hstep : xor (u r) (v r || stepRec u v r P false) = stepRec u v r (P + 1) false := by
    simp only [stepRec]
    rw [hu.2 r, hv.2 r]
  rw [hstep, show P + 1 = 1 + P by omega, stepRec_add]
  exact (stepRec_indep u v (r + 1) P (isNonZeroTail_exists_in_window hv hnz (r + 1)) _ false).symm

theorem tailNext_unique {P : Nat} {u v w : Nat → Bool}
    (hv : IsPeriodic P v) (hnz : IsNonZeroTail v) (hw : IsPeriodic P w)
    (hrec : ∀ r, w (r + 1) = xor (u r) (v r || w r)) :
    ∀ r, w r = tailNext P u v r := by
  have hiter : ∀ s k, w (s + k) = stepRec u v s k (w s) := by
    intro s k
    induction k with
    | zero => simp [stepRec]
    | succ k ih =>
      rw [show s + (k + 1) = (s + k) + 1 by omega, hrec, ih]; rfl
  intro r
  have h1 := hiter r P
  rw [hw.2 r] at h1
  rw [h1]
  exact stepRec_indep u v r P (isNonZeroTail_exists_in_window hv hnz r) (w r) false

/-- Reset-regime tail theorem (periodicity analysis): If d - 2 has P-periodic tail u and
d - 1 has non-zero P-periodic tail v from row T, then d settles to the unique
P-periodic tail tailNext P u v from row T + P. -/
theorem leftDiag_tail_of_nonZero {d P T : Nat} {u v : Nat → Bool}
    (hd : 2 ≤ d)
    (hu : IsTail (leftDiag (d - 2)) P u T)
    (hv : IsTail (leftDiag (d - 1)) P v T)
    (hnz : IsNonZeroTail v) :
    IsTail (leftDiag d) P (tailNext P u v) (T + P) := by
  have hiter : ∀ s, T ≤ s → ∀ k, leftDiag d (s + k) = stepRec u v s k (leftDiag d s) := by
    intro s hs k
    induction k with
    | zero => simp [stepRec]
    | succ k ih =>
      rw [show s + (k + 1) = (s + k) + 1 by omega, leftDiag_step d hd (s + k)]
      rw [hu.2 (s + k) (by omega), hv.2 (s + k) (by omega), ih]
      rfl
  refine ⟨tailNext_isPeriodic hu.1 hv.1, fun t ht => ?_⟩
  have h1 := hiter (t - P) (by omega) P
  rw [show t - P + P = t by omega] at h1
  rw [h1]
  have hind := stepRec_indep u v (t - P) P (isNonZeroTail_exists_in_window hv.1 hnz (t - P))
    (leftDiag d (t - P)) false
  rw [hind]
  have hper := (tailNext_isPeriodic hu.1 hv.1).2 (t - P)
  rw [show t - P + P = t by omega] at hper
  exact hper.symm

/-! ### White-Gate Memory Step & Parity-Controlled Period Doubling -/

/-- XOR sum of u over k consecutive steps starting at s. -/
def xorSum (u : Nat → Bool) (s : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => xor (u (s + k)) (xorSum u s k)

/-- Parity (Hamming weight mod 2) of a P-periodic pattern u. -/
def periodParity (P : Nat) (u : Nat → Bool) : Bool :=
  xorSum u 0 P

theorem xorSum_succ_start (u : Nat → Bool) (s : Nat) :
    ∀ k, xorSum u s (k + 1) = xor (u s) (xorSum u (s + 1) k)
  | 0 => by simp [xorSum]
  | k + 1 => by
    show xor (u (s + (k + 1))) (xorSum u s (k + 1)) = xor (u s) (xor (u (s + 1 + k)) (xorSum u (s + 1) k))
    rw [xorSum_succ_start u s k, show s + (k + 1) = s + 1 + k by omega]
    cases u (s + 1 + k) <;> cases u s <;> cases xorSum u (s + 1) k <;> rfl

theorem xorSum_periodic_shift {P : Nat} {u : Nat → Bool} (hu : IsPeriodic P u) (s : Nat) :
    xorSum u (s + 1) P = xorSum u s P := by
  have h1 : xorSum u s (P + 1) = xor (u (s + P)) (xorSum u s P) := rfl
  have h2 : xorSum u s (P + 1) = xor (u s) (xorSum u (s + 1) P) := xorSum_succ_start u s P
  rw [hu.2 s] at h1
  have h3 : xor (u s) (xorSum u (s + 1) P) = xor (u s) (xorSum u s P) := h2.symm.trans h1
  cases hu_s : u s <;> cases ha : xorSum u (s + 1) P <;> cases hb : xorSum u s P <;> simp_all

theorem xorSum_eq_periodParity {P : Nat} {u : Nat → Bool} (hu : IsPeriodic P u) (s : Nat) :
    xorSum u s P = periodParity P u := by
  induction s with
  | zero => rfl
  | succ s ih => rw [xorSum_periodic_shift hu s, ih]

theorem leftDiag_memory_iter {d P T : Nat} {u : Nat → Bool}
    (hd : 2 ≤ d)
    (hu : IsTail (leftDiag (d - 2)) P u T)
    (hw : ∀ t, T ≤ t → leftDiag (d - 1) t = false) :
    ∀ t, T ≤ t → ∀ k, leftDiag d (t + k) = xor (xorSum u t k) (leftDiag d t) := by
  intro t ht k
  induction k with
  | zero => simp [xorSum]
  | succ k ih =>
    rw [show t + (k + 1) = (t + k) + 1 by omega]
    rw [leftDiag_memory d hd (t + k) (hw (t + k) (by omega))]
    rw [hu.2 (t + k) (by omega), ih]
    simp only [xorSum]
    cases u (t + k) <;> cases xorSum u t k <;> cases leftDiag d t <;> rfl

/-- White-gate parity law (periodicity analysis): behind an all-white gate d - 1, advancing
channel d by one period P XORs it with periodParity P u. -/
theorem leftDiag_white_gate_shift_P {d P T : Nat} {u : Nat → Bool}
    (hd : 2 ≤ d)
    (hu : IsTail (leftDiag (d - 2)) P u T)
    (hw : ∀ t, T ≤ t → leftDiag (d - 1) t = false) :
    ∀ t, T ≤ t → leftDiag d (t + P) = xor (periodParity P u) (leftDiag d t) := by
  intro t ht
  rw [leftDiag_memory_iter hd hu hw t ht P, xorSum_eq_periodParity hu.1 t]

/-- Even-parity white gate: when periodParity P u = false, channel d keeps period P. -/
theorem leftDiag_white_gate_even_period {d P T : Nat} {u : Nat → Bool}
    (hd : 2 ≤ d)
    (hu : IsTail (leftDiag (d - 2)) P u T)
    (hw : ∀ t, T ≤ t → leftDiag (d - 1) t = false)
    (heven : periodParity P u = false) :
    EventuallyPeriodicWith (leftDiag d) P :=
  ⟨hu.1.1, T, fun t ht => by
    rw [leftDiag_white_gate_shift_P hd hu hw t ht, heven]
    cases leftDiag d t <;> rfl⟩

/-- Odd-parity white gate (half-period complement): when periodParity P u = true,
shifting channel d by P complements it. -/
theorem leftDiag_white_gate_odd_complement {d P T : Nat} {u : Nat → Bool}
    (hd : 2 ≤ d)
    (hu : IsTail (leftDiag (d - 2)) P u T)
    (hw : ∀ t, T ≤ t → leftDiag (d - 1) t = false)
    (hodd : periodParity P u = true) :
    ∀ t, T ≤ t → leftDiag d (t + P) = !(leftDiag d t) := by
  intro t ht
  rw [leftDiag_white_gate_shift_P hd hu hw t ht, hodd]
  cases leftDiag d t <;> rfl

/-- Odd-parity white gate (period doubling): when periodParity P u = true,
channel d has period 2 * P and is NOT eventually P-periodic. -/
theorem leftDiag_white_gate_odd_period {d P T : Nat} {u : Nat → Bool}
    (hd : 2 ≤ d)
    (hu : IsTail (leftDiag (d - 2)) P u T)
    (hw : ∀ t, T ≤ t → leftDiag (d - 1) t = false)
    (hodd : periodParity P u = true) :
    EventuallyPeriodicWith (leftDiag d) (2 * P) ∧ ¬ EventuallyPeriodicWith (leftDiag d) P := by
  refine ⟨⟨by have := hu.1.1; omega, T, fun t ht => ?_⟩, ?_⟩
  · rw [show t + 2 * P = (t + P) + P by omega]
    rw [leftDiag_white_gate_odd_complement hd hu hw hodd (t + P) (by omega)]
    rw [leftDiag_white_gate_odd_complement hd hu hw hodd t ht]
    cases leftDiag d t <;> rfl
  · rintro ⟨_, T₂, hper⟩
    let t := max T T₂
    have h1 := leftDiag_white_gate_odd_complement hd hu hw hodd t (Nat.le_max_left T T₂)
    have h2 := hper t (Nat.le_max_right T T₂)
    rw [h2] at h1
    cases hb : leftDiag d t <;> simp [hb] at h1

/-- Channel d immediately after an all-white gate d - 1 (with non-zero d - 2)
is never eventually all white. -/
theorem leftDiag_channel_nonZero {d P T : Nat} {u : Nat → Bool}
    (hd : 2 ≤ d)
    (hu : IsTail (leftDiag (d - 2)) P u T)
    (hnz : IsNonZeroTail u)
    (hw : ∀ t, T ≤ t → leftDiag (d - 1) t = false) :
    ¬ EventuallyAllWhite d := by
  rintro ⟨T₂, hdw⟩
  let s := max T T₂
  rcases isNonZeroTail_exists_in_window hu.1 hnz s with ⟨k, _, hvk⟩
  have hstep := leftDiag_memory d hd (s + k) (hw (s + k) (by omega))
  rw [hu.2 (s + k) (by omega), hvk] at hstep
  rw [hdw (s + k) (by omega), hdw (s + k + 1) (by omega)] at hstep
  exact absurd hstep (by decide)

/-- Power-of-2 eventual periodicity (periodicity analysis): Every left diagonal d of single-seed
Rule 30 is eventually periodic with period 2 ^ k for some k : Nat. -/
theorem leftDiag_eventually_pow2_periodic :
    ∀ d : Nat, ∃ k : Nat, EventuallyPeriodicWith (leftDiag d) (2 ^ k) := by
  intro d
  suffices h : ∀ n d, d ≤ n → ∃ k, EventuallyPeriodicWith (leftDiag d) (2 ^ k) from
    h d d (Nat.le_refl d)
  intro n
  induction n with
  | zero =>
    intro d hd
    have h0 : d = 0 := by omega
    subst h0
    exact ⟨0, by decide, 0, fun t _ => by rw [leftDiag_zero, leftDiag_zero]⟩
  | succ n ih =>
    intro d hd
    by_cases hle : d ≤ n
    · exact ih d hle
    · have hdeq : d = n + 1 := by omega
      subst hdeq
      cases n with
      | zero =>
        exact ⟨0, by decide, 1, fun t ht => by
          rw [leftDiag_one (t + 1) (by omega), leftDiag_one t ht]⟩
      | succ m =>
        have hm2 : m ≤ m + 1 := by omega
        rcases ih m hm2 with ⟨k₁, hP₁, T₁, hf₁⟩
        rcases ih (m + 1) (Nat.le_refl _) with ⟨k₂, hP₂, T₂, hf₂⟩
        let k := max k₁ k₂
        have hk₁ : k₁ ≤ k := Nat.le_max_left k₁ k₂
        have hk₂ : k₂ ≤ k := Nat.le_max_right k₁ k₂
        let u := extractTail (leftDiag m) (2 ^ k₁) T₁
        let v := extractTail (leftDiag (m + 1)) (2 ^ k₂) T₂
        have hu₁ : IsTail (leftDiag m) (2 ^ k₁) u T₁ := extractTail_isTail hP₁ hf₁
        have hv₁ : IsTail (leftDiag (m + 1)) (2 ^ k₂) v T₂ := extractTail_isTail hP₂ hf₂
        have hmul₁ : 2 ^ (k - k₁) * 2 ^ k₁ = 2 ^ k := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hk₁]
        have hmul₂ : 2 ^ (k - k₂) * 2 ^ k₂ = 2 ^ k := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hk₂]
        let T := max T₁ T₂
        have hu : IsTail (leftDiag ((m + 2) - 2)) (2 ^ k) u T := by
          have h := isTail_mono_T (isTail_mul_period hu₁ (2 ^ (k - k₁)) (Nat.two_pow_pos _)) (Nat.le_max_left T₁ T₂)
          rwa [hmul₁] at h
        have hv : IsTail (leftDiag ((m + 2) - 1)) (2 ^ k) v T := by
          have h := isTail_mono_T (isTail_mul_period hv₁ (2 ^ (k - k₂)) (Nat.two_pow_pos _)) (Nat.le_max_right T₁ T₂)
          rwa [hmul₂] at h
        rcases isZeroTail_or_isNonZeroTail v with hz | hnz
        · have hw : ∀ t, T ≤ t → leftDiag ((m + 2) - 1) t = false :=
            fun t ht => by rw [hv.2 t ht, hz t]
          cases hp : periodParity (2 ^ k) u
          · exact ⟨k, leftDiag_white_gate_even_period (by omega) hu hw hp⟩
          · refine ⟨k + 1, ?_⟩
            have h2 := (leftDiag_white_gate_odd_period (by omega) hu hw hp).1
            rwa [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]] at h2
        · exact ⟨k, isTail_to_eventuallyPeriodicWith (leftDiag_tail_of_nonZero (by omega) hu hv hnz)⟩

/-- Every left diagonal of single-seed Rule 30 is eventually periodic (Rule30Jen.EventuallyPeriodic). -/
theorem leftDiag_eventuallyPeriodic (d : Nat) :
    Rule30Jen.EventuallyPeriodic (leftDiag d) := by
  rcases leftDiag_eventually_pow2_periodic d with ⟨k, hP, T, hf⟩
  exact ⟨T, 2 ^ k, hP, hf⟩

/-! ## 3. Gate Formation, Injectivity & Partial-Reset Recovery (gate-formation analysis, Theorems G1-G2) -/

/-- Theorem G1 (part 1 — all-white gate iff u = v):
For P-periodic u, v with v non-zero, F(u, v) = 0^P if and only if u = v. -/
theorem theorem_G1_white_gate_iff {P : Nat} {u v : Nat → Bool}
    (hu : IsPeriodic P u) (hv : IsPeriodic P v) (hnz : IsNonZeroTail v) :
    IsZeroTail (tailNext P u v) ↔ (∀ r, u r = v r) := by
  constructor
  · intro hz r
    have hrec := tailNext_recurrence hu hv hnz r
    rw [hz (r + 1), hz r] at hrec
    cases hu_r : u r <;> cases hv_r : v r <;> simp_all
  · intro heq r
    have huniq := tailNext_unique (u := u) (w := fun _ => false) hv hnz ⟨hv.1, fun _ => rfl⟩ (fun s => by
      rw [heq s]; cases v s <;> rfl) r
    exact huniq.symm

/-- Theorem G1 (part 2 — all-black diagonal iff u = 0^P):
For P-periodic u, v with v non-zero, F(u, v) = 1^P if and only if u = 0^P. -/
theorem theorem_G1_all_black_iff {P : Nat} {u v : Nat → Bool}
    (hu : IsPeriodic P u) (hv : IsPeriodic P v) (hnz : IsNonZeroTail v) :
    IsOneTail (tailNext P u v) ↔ IsZeroTail u := by
  constructor
  · intro ho r
    have hrec := tailNext_recurrence hu hv hnz r
    rw [ho (r + 1), ho r] at hrec
    cases hu_r : u r <;> cases hv_r : v r <;> simp_all
  · intro hz r
    have huniq := tailNext_unique (u := u) (w := fun _ => true) hv hnz ⟨hv.1, fun _ => rfl⟩ (fun s => by
      rw [hz s]; cases v s <;> rfl) r
    exact huniq.symm

/-- Single-seed Rule 30 never has two consecutive eventually all-white left diagonals. -/
theorem leftDiag_no_two_consecutive_white :
    ∀ d : Nat, ¬ (EventuallyAllWhite d ∧ EventuallyAllWhite (d + 1)) := by
  intro d
  induction d with
  | zero =>
    rintro ⟨⟨T, hT⟩, _⟩
    have := hT T (Nat.le_refl T)
    rw [leftDiag_zero T] at this
    exact absurd this (by decide)
  | succ d ih =>
    rintro ⟨hw1, hw2⟩
    have hnot0 : ¬ EventuallyAllWhite d := fun hw0 => ih ⟨hw0, hw1⟩
    rcases leftDiag_eventually_pow2_periodic d with ⟨k, hP, T₁, hf₁⟩
    rcases hw1 with ⟨T₂, hT₂⟩
    let T := max T₁ T₂
    let u := extractTail (leftDiag d) (2 ^ k) T₁
    have hu : IsTail (leftDiag ((d + 2) - 2)) (2 ^ k) u T :=
      isTail_mono_T (extractTail_isTail hP hf₁) (Nat.le_max_left T₁ T₂)
    have hnz : IsNonZeroTail u := by
      rcases isZeroTail_or_isNonZeroTail u with hz | hnz
      · exact absurd ((isZeroTail_iff_eventuallyAllWhite ⟨T, hu⟩).mp hz) hnot0
      · exact hnz
    have hw : ∀ t, T ≤ t → leftDiag ((d + 2) - 1) t = false :=
      fun t ht => hT₂ t (Nat.le_trans (Nat.le_max_right T₁ T₂) ht)
    exact leftDiag_channel_nonZero (d := d + 2) (by omega) hu hnz hw hw2

/-- Corollary of Theorem G1: For every d >= 2, diagonal d is eventually all black
if and only if diagonal d - 2 is an eventual all-white gate. -/
theorem leftDiag_all_black_iff_prev2_white (d : Nat) (hd : 2 ≤ d) :
    EventuallyAllBlack d ↔ EventuallyAllWhite (d - 2) := by
  rcases leftDiag_eventually_pow2_periodic (d - 2) with ⟨k₁, hP₁, T₁, hf₁⟩
  rcases leftDiag_eventually_pow2_periodic (d - 1) with ⟨k₂, hP₂, T₂, hf₂⟩
  let k := max k₁ k₂
  let u := extractTail (leftDiag (d - 2)) (2 ^ k₁) T₁
  let v := extractTail (leftDiag (d - 1)) (2 ^ k₂) T₂
  have hmul₁ : 2 ^ (k - k₁) * 2 ^ k₁ = 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_max_left k₁ k₂)]
  have hmul₂ : 2 ^ (k - k₂) * 2 ^ k₂ = 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_max_right k₁ k₂)]
  let T := max T₁ T₂
  have hu : IsTail (leftDiag (d - 2)) (2 ^ k) u T := by
    have h := isTail_mono_T (isTail_mul_period (extractTail_isTail hP₁ hf₁) (2 ^ (k - k₁)) (Nat.two_pow_pos _)) (Nat.le_max_left T₁ T₂)
    rwa [hmul₁] at h
  have hv : IsTail (leftDiag (d - 1)) (2 ^ k) v T := by
    have h := isTail_mono_T (isTail_mul_period (extractTail_isTail hP₂ hf₂) (2 ^ (k - k₂)) (Nat.two_pow_pos _)) (Nat.le_max_right T₁ T₂)
    rwa [hmul₂] at h
  constructor
  · rintro ⟨Tb, hTb⟩
    rcases isZeroTail_or_isNonZeroTail v with hzv | hnzv
    · refine ⟨max T Tb, fun t ht => ?_⟩
      have hmem := leftDiag_memory d hd t (by rw [hv.2 t (Nat.le_trans (Nat.le_max_left T Tb) ht), hzv t])
      rw [hTb t (Nat.le_trans (Nat.le_max_right T Tb) ht), hTb (t + 1) (by omega)] at hmem
      cases hval : leftDiag (d - 2) t
      · rfl
      · simp [hval] at hmem
    · have hdt := leftDiag_tail_of_nonZero hd hu hv hnzv
      have ho : IsOneTail (tailNext (2 ^ k) u v) :=
        (isOneTail_iff_eventuallyAllBlack ⟨T + 2 ^ k, hdt⟩).mpr ⟨Tb, hTb⟩
      have hzu : IsZeroTail u := (theorem_G1_all_black_iff hu.1 hv.1 hnzv).mp ho
      exact (isZeroTail_iff_eventuallyAllWhite ⟨T, hu⟩).mp hzu
  · intro hw2
    have hnotw1 : ¬ EventuallyAllWhite (d - 1) := by
      intro hw1
      have hcon := leftDiag_no_two_consecutive_white (d - 2)
      rw [show (d - 2) + 1 = d - 1 by omega] at hcon
      exact hcon ⟨hw2, hw1⟩
    have hnzv : IsNonZeroTail v := by
      rcases isZeroTail_or_isNonZeroTail v with hzv | hnzv
      · exact absurd ((isZeroTail_iff_eventuallyAllWhite ⟨T, hv⟩).mp hzv) hnotw1
      · exact hnzv
    have hzu : IsZeroTail u := (isZeroTail_iff_eventuallyAllWhite ⟨T, hu⟩).mpr hw2
    have hdt := leftDiag_tail_of_nonZero hd hu hv hnzv
    have ho : IsOneTail (tailNext (2 ^ k) u v) :=
      (theorem_G1_all_black_iff hu.1 hv.1 hnzv).mpr hzu
    exact (isOneTail_iff_eventuallyAllBlack ⟨T + 2 ^ k, hdt⟩).mp ho

/-- Explicit inverse of the tail map: recovers u from (v, w). -/
def tailPrev (v w : Nat → Bool) (r : Nat) : Bool :=
  xor (w (r + 1)) (v r || w r)

/-- Theorem G2 (part 1 — exact left inverse): tailPrev v (F(u, v)) = u. -/
theorem theorem_G2_tailPrev_left_inv {P : Nat} {u v : Nat → Bool}
    (hu : IsPeriodic P u) (hv : IsPeriodic P v) (hnz : IsNonZeroTail v) (r : Nat) :
    tailPrev v (tailNext P u v) r = u r := by
  unfold tailPrev
  rw [tailNext_recurrence hu hv hnz r]
  cases u r <;> cases v r <;> cases tailNext P u v r <;> rfl

/-- Theorem G2 (part 1 — injectivity of T(u, v) = (v, F(u, v))):
If v1 = v2 and F(u1, v1) = F(u2, v2), then u1 = u2. -/
theorem theorem_G2_tailMap_injective {P : Nat} {u₁ u₂ v₁ v₂ : Nat → Bool}
    (hu₁ : IsPeriodic P u₁) (hu₂ : IsPeriodic P u₂)
    (hv₁ : IsPeriodic P v₁) (hv₂ : IsPeriodic P v₂)
    (hnz₁ : IsNonZeroTail v₁) (hnz₂ : IsNonZeroTail v₂)
    (hv_eq : ∀ r, v₁ r = v₂ r)
    (hw_eq : ∀ r, tailNext P u₁ v₁ r = tailNext P u₂ v₂ r) :
    ∀ r, u₁ r = u₂ r := by
  intro r
  rw [← theorem_G2_tailPrev_left_inv hu₁ hv₁ hnz₁ r, ← theorem_G2_tailPrev_left_inv hu₂ hv₂ hnz₂ r]
  unfold tailPrev
  rw [hv_eq r, hw_eq r, hw_eq (r + 1)]

/-- Theorem G2 (part 2 — one-step partial-reset recovery):
If diagonals d - 1 and d are both eventually Q-periodic, then d - 2 is also
eventually Q-periodic. Contrapositively, a period dip to Q on d - 1 cannot persist onto d. -/
theorem theorem_G2_partial_reset_recovery (d Q : Nat) (hd : 2 ≤ d)
    (h1 : EventuallyPeriodicWith (leftDiag (d - 1)) Q)
    (h2 : EventuallyPeriodicWith (leftDiag d) Q) :
    EventuallyPeriodicWith (leftDiag (d - 2)) Q := by
  rcases h1 with ⟨hQ, T₁, hf₁⟩
  rcases h2 with ⟨_, T₂, hf₂⟩
  refine ⟨hQ, max T₁ T₂, fun t ht => ?_⟩
  have hinv : ∀ s, leftDiag (d - 2) s = xor (leftDiag d (s + 1)) (leftDiag (d - 1) s || leftDiag d s) := by
    intro s
    rw [leftDiag_step d hd s]
    cases leftDiag (d - 2) s <;> cases leftDiag (d - 1) s <;> cases leftDiag d s <;> rfl
  rw [hinv (t + Q), hinv t]
  rw [show t + Q + 1 = (t + 1) + Q by omega]
  rw [hf₂ (t + 1) (by omega), hf₁ t (Nat.le_trans (Nat.le_max_left T₁ T₂) ht),
      hf₂ t (Nat.le_trans (Nat.le_max_right T₁ T₂) ht)]

/-! ## 4. Infinitely Many All-White Gates in Single-Seed Rule 30 (gate-formation analysis, Theorem G3) -/

/-- Binary encoding of the first k bits of u as a natural number < 2 ^ k. -/
def encodeTail (u : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => encodeTail u k + (if u k then 2 ^ k else 0)

theorem encodeTail_lt (u : Nat → Bool) : ∀ k, encodeTail u k < 2 ^ k
  | 0 => by simp [encodeTail]
  | k + 1 => by
    have ih := encodeTail_lt u k
    simp only [encodeTail]
    rw [Nat.pow_succ, Nat.mul_two]
    cases u k <;> simp <;> omega

theorem encodeTail_eq_zero_iff (u : Nat → Bool) :
    ∀ k, encodeTail u k = 0 ↔ ∀ r, r < k → u r = false
  | 0 => by simp [encodeTail]
  | k + 1 => by
    simp only [encodeTail]
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    constructor
    · intro h r hr
      have h1 : encodeTail u k = 0 ∧ (if u k then 2 ^ k else 0) = 0 := by omega
      by_cases heq : r = k
      · subst heq
        cases huk : u r
        · rfl
        · simp [huk] at h1
      · exact (encodeTail_eq_zero_iff u k).mp h1.1 r (by omega)
    · intro h
      have h1 := (encodeTail_eq_zero_iff u k).mpr (fun r hr => h r (by omega))
      have h2 := h k (by omega)
      simp [h1, h2]

theorem encodeTail_pos_of_nonZero {P : Nat} {u : Nat → Bool}
    (hu : IsPeriodic P u) (hnz : IsNonZeroTail u) :
    0 < encodeTail u P := by
  by_cases h0 : encodeTail u P = 0
  · have hall := (encodeTail_eq_zero_iff u P).mp h0
    rcases isNonZeroTail_exists_in_window hu hnz 0 with ⟨k, hk, hvk⟩
    rw [Nat.zero_add] at hvk
    have := hall k hk
    rw [hvk] at this
    exact absurd this (by decide)
  · omega

theorem encodeTail_injective (u₁ u₂ : Nat → Bool) :
    ∀ k, encodeTail u₁ k = encodeTail u₂ k → ∀ r, r < k → u₁ r = u₂ r
  | 0, _, _, hr => by omega
  | k + 1, heq, r, hr => by
    simp only [encodeTail] at heq
    have hlt₁ := encodeTail_lt u₁ k
    have hlt₂ := encodeTail_lt u₂ k
    have htop : u₁ k = u₂ k := by
      cases h1 : u₁ k <;> cases h2 : u₂ k <;> simp [h1, h2] at heq
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    have hlow : encodeTail u₁ k = encodeTail u₂ k := by
      rw [htop] at heq
      cases u₂ k <;> simp at heq <;> omega
    by_cases hreq : r = k
    · subst hreq; exact htop
    · exact encodeTail_injective u₁ u₂ k hlow r (by omega)

/-- Encode a non-zero P-periodic pair (u, v) into {0, ..., (2 ^ P - 1) ^ 2 - 1}. -/
def encodePair (P : Nat) (u v : Nat → Bool) : Nat :=
  (encodeTail u P - 1) * (2 ^ P - 1) + (encodeTail v P - 1)

theorem encodePair_lt {P : Nat} {u v : Nat → Bool}
    (hu : IsPeriodic P u) (hv : IsPeriodic P v)
    (hnzu : IsNonZeroTail u) (hnzv : IsNonZeroTail v) :
    encodePair P u v < (2 ^ P - 1) ^ 2 := by
  unfold encodePair
  have hu_pos := encodeTail_pos_of_nonZero hu hnzu
  have hv_pos := encodeTail_pos_of_nonZero hv hnzv
  have hu_lt := encodeTail_lt u P
  have hv_lt := encodeTail_lt v P
  change (encodeTail u P - 1) * (2 ^ P - 1) + (encodeTail v P - 1) < (2 ^ P - 1) ^ 2
  have h1 : (encodeTail u P - 1) * (2 ^ P - 1) + (encodeTail v P - 1) <
      (encodeTail u P - 1) * (2 ^ P - 1) + (2 ^ P - 1) := by omega
  have h2 : (encodeTail u P - 1) * (2 ^ P - 1) + (2 ^ P - 1) = encodeTail u P * (2 ^ P - 1) := by
    conv => rhs; rw [show encodeTail u P = (encodeTail u P - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  have h3 : encodeTail u P * (2 ^ P - 1) ≤ (2 ^ P - 1) * (2 ^ P - 1) :=
    Nat.mul_le_mul_right (2 ^ P - 1) (by omega)
  rw [Nat.pow_two]
  omega

theorem encodePair_injective {P : Nat} {u₁ u₂ v₁ v₂ : Nat → Bool}
    (hu₁ : IsPeriodic P u₁) (hu₂ : IsPeriodic P u₂)
    (hv₁ : IsPeriodic P v₁) (hv₂ : IsPeriodic P v₂)
    (hnzu₁ : IsNonZeroTail u₁) (hnzu₂ : IsNonZeroTail u₂)
    (hnzv₁ : IsNonZeroTail v₁) (hnzv₂ : IsNonZeroTail v₂)
    (heq : encodePair P u₁ v₁ = encodePair P u₂ v₂) :
    (∀ r, u₁ r = u₂ r) ∧ (∀ r, v₁ r = v₂ r) := by
  unfold encodePair at heq
  let B := 2 ^ P - 1
  have hu₁_pos := encodeTail_pos_of_nonZero hu₁ hnzu₁
  have hu₂_pos := encodeTail_pos_of_nonZero hu₂ hnzu₂
  have hv₁_pos := encodeTail_pos_of_nonZero hv₁ hnzv₁
  have hv₂_pos := encodeTail_pos_of_nonZero hv₂ hnzv₂
  have hv₁_lt := encodeTail_lt v₁ P
  have hv₂_lt := encodeTail_lt v₂ P
  have hb₁ : encodeTail v₁ P - 1 < B := by omega
  have hb₂ : encodeTail v₂ P - 1 < B := by omega
  have hB : 0 < B := by omega
  have hdiv : ∀ a₁ a₂ b₁ b₂, b₁ < B → b₂ < B → a₁ * B + b₁ = a₂ * B + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ a₂ b₁ b₂ h1 h2 h
    have hq₁ : (a₁ * B + b₁) / B = a₁ := by
      rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt h1, Nat.add_zero]
    have hq₂ : (a₂ * B + b₂) / B = a₂ := by
      rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt h2, Nat.add_zero]
    have ha : a₁ = a₂ := by rw [← hq₁, h, hq₂]
    exact ⟨ha, by rw [ha] at h; omega⟩
  have ⟨hau, hbv⟩ := hdiv _ _ _ _ hb₁ hb₂ heq
  have heu : encodeTail u₁ P = encodeTail u₂ P := by omega
  have hev : encodeTail v₁ P = encodeTail v₂ P := by omega
  refine ⟨fun r => ?_, fun r => ?_⟩
  · rw [isPeriodic_mod hu₁ r, isPeriodic_mod hu₂ r]
    exact encodeTail_injective u₁ u₂ P heu (r % P) (Nat.mod_lt r hu₁.1)
  · rw [isPeriodic_mod hv₁ r, isPeriodic_mod hv₂ r]
    exact encodeTail_injective v₁ v₂ P hev (r % P) (Nat.mod_lt r hv₁.1)

/-- Elementary Pigeonhole Principle on {0, ..., M} -> {0, ..., M - 1} (core Lean, no Mathlib). -/
theorem pigeonhole_nat : ∀ (M : Nat) (f : Nat → Nat), (∀ i, i ≤ M → f i < M) →
    ∃ i j, i < j ∧ j ≤ M ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (by omega)
  | M + 1, f, hf => by
    by_cases hhit : ∃ i, i ≤ M ∧ f i = f (M + 1)
    · rcases hhit with ⟨i, hi, heq⟩
      exact ⟨i, M + 1, by omega, Nat.le_refl _, heq⟩
    · have hne : ∀ i, i ≤ M → f i ≠ f (M + 1) := fun i hi heq => hhit ⟨i, hi, heq⟩
      let g : Nat → Nat := fun i => if f i < f (M + 1) then f i else f i - 1
      have hg : ∀ i, i ≤ M → g i < M := by
        intro i hi
        have hlt := hf i (by omega)
        have hne_i := hne i hi
        have hlast := hf (M + 1) (Nat.le_refl _)
        dsimp only [g]
        split <;> omega
      rcases pigeonhole_nat M g hg with ⟨i, j, hij, hj, hgeq⟩
      refine ⟨i, j, hij, by omega, ?_⟩
      have hne_i := hne i (by omega)
      have hne_j := hne j hj
      dsimp only [g] at hgeq
      split at hgeq <;> split at hgeq <;> omega

/-- Forward orbit of the tail map T(u, v) = (v, F(u, v)) starting from (u0, v0). -/
def tailOrbit (P : Nat) (u₀ v₀ : Nat → Bool) : Nat → (Nat → Bool) × (Nat → Bool)
  | 0 => (u₀, v₀)
  | j + 1 =>
    let p := tailOrbit P u₀ v₀ j
    (p.2, tailNext P p.1 p.2)

/-- Theorem G3 (explicit next-gate bound, gate-formation analysis):
Starting from any eventual all-white gate d_g >= 2 whose left neighbour d_g - 1 has
P-periodic tail v, let P' = 2 * P if periodParity P v = true and P' = P otherwise.
Then there is another eventual all-white gate d_next with
d_g < d_next <= d_g + (2 ^ P' - 1) ^ 2 + 2. -/
theorem theorem_G3_next_white_gate (d_g P : Nat) (v : Nat → Bool)
    (hd : 2 ≤ d_g)
    (hgate : EventuallyAllWhite d_g)
    (hv : HasPeriodicTail (leftDiag (d_g - 1)) P v) :
    let P' := if periodParity P v then 2 * P else P
    ∃ d_next, d_g < d_next ∧ d_next ≤ d_g + (2 ^ P' - 1) ^ 2 + 2 ∧ EventuallyAllWhite d_next := by
  intro P'
  have hnotw_prev : ¬ EventuallyAllWhite (d_g - 1) := by
    intro hw
    have hcon := leftDiag_no_two_consecutive_white (d_g - 1)
    rw [show (d_g - 1) + 1 = d_g by omega] at hcon
    exact hcon ⟨hw, hgate⟩
  have hnzv : IsNonZeroTail v := by
    rcases isZeroTail_or_isNonZeroTail v with hzv | hnzv
    · exact absurd ((isZeroTail_iff_eventuallyAllWhite hv).mp hzv) hnotw_prev
    · exact hnzv
  rcases hv with ⟨Tv, hv_tail⟩
  rcases hgate with ⟨Tw, hw_tail⟩
  let T₀ := max Tv Tw
  have hv_T₀ : IsTail (leftDiag ((d_g + 1) - 2)) P v T₀ := by
    rw [show (d_g + 1) - 2 = d_g - 1 by omega]
    exact isTail_mono_T hv_tail (Nat.le_max_left Tv Tw)
  have hw_T₀ : ∀ t, T₀ ≤ t → leftDiag ((d_g + 1) - 1) t = false := by
    rw [show (d_g + 1) - 1 = d_g by omega]
    exact fun t ht => hw_tail t (Nat.le_trans (Nat.le_max_right Tv Tw) ht)
  have hch_per : EventuallyPeriodicWith (leftDiag (d_g + 1)) P' := by
    dsimp only [P']
    cases hp : periodParity P v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact leftDiag_white_gate_even_period (by omega) hv_T₀ hw_T₀ hp
    · simp only [↓reduceIte]
      exact (leftDiag_white_gate_odd_period (by omega) hv_T₀ hw_T₀ hp).1
  rcases hch_per with ⟨hP', T₁, hf₁⟩
  let u₁ := extractTail (leftDiag (d_g + 1)) P' T₁
  have hu₁_tail : IsTail (leftDiag (d_g + 1)) P' u₁ T₁ := extractTail_isTail hP' hf₁
  have hch_notw : ¬ EventuallyAllWhite (d_g + 1) :=
    leftDiag_channel_nonZero (d := d_g + 1) (by omega) hv_T₀ hnzv hw_T₀
  have hnzu₁ : IsNonZeroTail u₁ := by
    rcases isZeroTail_or_isNonZeroTail u₁ with hzu | hnzu
    · exact absurd ((isZeroTail_iff_eventuallyAllWhite ⟨T₁, hu₁_tail⟩).mp hzu) hch_notw
    · exact hnzu
  have hblack2 : EventuallyAllBlack (d_g + 2) :=
    (leftDiag_all_black_iff_prev2_white (d_g + 2) (by omega)).mpr ⟨Tw, hw_tail⟩
  rcases hblack2 with ⟨T₂, hT₂⟩
  let oneTail : Nat → Bool := fun _ => true
  have hone_per : IsPeriodic P' oneTail := ⟨hP', fun _ => rfl⟩
  have hone_nz : IsNonZeroTail oneTail := ⟨0, rfl⟩
  have hone_tail : IsTail (leftDiag (d_g + 2)) P' oneTail T₂ := ⟨hone_per, hT₂⟩
  let M := (2 ^ P' - 1) ^ 2
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ d, d_g < d → d ≤ d_g + M + 2 → ¬ EventuallyAllWhite d :=
    fun d h1 h2 hw => hno ⟨d, h1, h2, hw⟩
  let orb := tailOrbit P' u₁ oneTail
  have horb : ∀ j, j ≤ M →
      HasPeriodicTail (leftDiag (d_g + 1 + j)) P' (orb j).1 ∧
      HasPeriodicTail (leftDiag (d_g + 2 + j)) P' (orb j).2 ∧
      IsPeriodic P' (orb j).1 ∧ IsPeriodic P' (orb j).2 ∧
      IsNonZeroTail (orb j).1 ∧ IsNonZeroTail (orb j).2 := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⟨T₁, hu₁_tail⟩, ⟨T₂, hone_tail⟩, hu₁_tail.1, hone_per, hnzu₁, hone_nz⟩
    | succ j ih =>
      intro hj
      rcases ih (by omega) with ⟨⟨Ta, ha⟩, ⟨Tb, hb⟩, hpa, hpb, hnza, hnzb⟩
      let Tab := max Ta Tb
      have ha' : IsTail (leftDiag ((d_g + 2 + (j + 1)) - 2)) P' (orb j).1 Tab := by
        rw [show (d_g + 2 + (j + 1)) - 2 = d_g + 1 + j by omega]
        exact isTail_mono_T ha (Nat.le_max_left Ta Tb)
      have hb' : IsTail (leftDiag ((d_g + 2 + (j + 1)) - 1)) P' (orb j).2 Tab := by
        rw [show (d_g + 2 + (j + 1)) - 1 = d_g + 2 + j by omega]
        exact isTail_mono_T hb (Nat.le_max_right Ta Tb)
      have hc : IsTail (leftDiag (d_g + 2 + (j + 1))) P' (tailNext P' (orb j).1 (orb j).2) (Tab + P') :=
        leftDiag_tail_of_nonZero (by omega) ha' hb' hnzb
      have hnotw_c : ¬ EventuallyAllWhite (d_g + 2 + (j + 1)) :=
        hno' (d_g + 2 + (j + 1)) (by omega) (by omega)
      have hnzc : IsNonZeroTail (tailNext P' (orb j).1 (orb j).2) := by
        rcases isZeroTail_or_isNonZeroTail (tailNext P' (orb j).1 (orb j).2) with hzc | hnzc
        · exact absurd ((isZeroTail_iff_eventuallyAllWhite ⟨Tab + P', hc⟩).mp hzc) hnotw_c
        · exact hnzc
      refine ⟨?_, ⟨Tab + P', hc⟩, hpb, hc.1, hnzb, hnzc⟩
      rw [show d_g + 1 + (j + 1) = d_g + 2 + j by omega]
      exact ⟨Tb, hb⟩
  let f : Nat → Nat := fun j => encodePair P' (orb j).1 (orb j).2
  have hf : ∀ j, j ≤ M → f j < M := by
    intro j hj
    rcases horb j hj with ⟨_, _, hpa, hpb, hnza, hnzb⟩
    exact encodePair_lt hpa hpb hnza hnzb
  rcases pigeonhole_nat M f hf with ⟨i, j, hij, hjM, hfij⟩
  rcases horb i (by omega) with ⟨_, _, hpai, hpbi, hnzai, hnzbi⟩
  rcases horb j hjM with ⟨_, _, hpaj, hpbj, hnzaj, hnzbj⟩
  have hpair_eq : (∀ r, (orb i).1 r = (orb j).1 r) ∧ (∀ r, (orb i).2 r = (orb j).2 r) :=
    encodePair_injective hpai hpaj hpbi hpbj hnzai hnzaj hnzbi hnzbj hfij
  have hpull : ∀ k, k ≤ i →
      (∀ r, (orb (i - k)).1 r = (orb (j - k)).1 r) ∧
      (∀ r, (orb (i - k)).2 r = (orb (j - k)).2 r) := by
    intro k
    induction k with
    | zero => intro _; simpa using hpair_eq
    | succ k ih =>
      intro hk
      have ⟨h1, h2⟩ := ih (by omega)
      have hi1 : i - k = (i - (k + 1)) + 1 := by omega
      have hj1 : j - k = (j - (k + 1)) + 1 := by omega
      rw [hi1, hj1] at h1 h2
      rcases horb (i - (k + 1)) (by omega) with ⟨_, _, hpa₁, hpb₁, _, hnzb₁⟩
      rcases horb (j - (k + 1)) (by omega) with ⟨_, _, hpa₂, hpb₂, _, hnzb₂⟩
      have hu_eq : ∀ r, (orb (i - (k + 1))).1 r = (orb (j - (k + 1))).1 r :=
        theorem_G2_tailMap_injective hpa₁ hpa₂ hpb₁ hpb₂ hnzb₁ hnzb₂ h1 h2
      exact ⟨hu_eq, h1⟩
  have h0 := hpull i (Nat.le_refl i)
  rw [Nat.sub_self] at h0
  let m := j - i - 1
  have hm_eq : j - i = m + 1 := by omega
  have hm_le : m ≤ M := by omega
  rcases horb m hm_le with ⟨_, _, hpam, hpbm, hnzam, hnzbm⟩
  have hone_m : IsOneTail (tailNext P' (orb m).1 (orb m).2) := by
    intro r
    have := (h0.2 r).symm
    rw [hm_eq] at this
    exact this
  have hzero_m : IsZeroTail (orb m).1 :=
    (theorem_G1_all_black_iff hpam hpbm hnzbm).mp hone_m
  rcases hnzam with ⟨r₀, hr₀⟩
  rw [hzero_m r₀] at hr₀
  exact absurd hr₀ (by decide)

/-- Headline Theorem (Theorem G3, gate-formation analysis):
Single-seed Rule 30 (Rule30Jen.cell) has infinitely many eventually all-white left diagonals. -/
theorem theorem_G3_infinitely_many_white_gates :
    ∀ N : Nat, ∃ d, N ≤ d ∧ EventuallyAllWhite d := by
  intro N
  induction N with
  | zero =>
    exact ⟨2, Nat.zero_le 2, ⟨2, leftDiag_two⟩⟩
  | succ N ih =>
    rcases ih with ⟨d, hdN, hdw⟩
    have hd2 : 2 ≤ d := by
      rcases hdw with ⟨T, hT⟩
      match d with
      | 0 =>
        have := hT T (Nat.le_refl T)
        rw [leftDiag_zero T] at this
        exact absurd this (by decide)
      | 1 =>
        have := hT (max T 1) (Nat.le_max_left T 1)
        rw [leftDiag_one (max T 1) (Nat.le_max_right T 1)] at this
        exact absurd this (by decide)
      | _ + 2 => omega
    rcases leftDiag_eventually_pow2_periodic (d - 1) with ⟨k, hP, T, hf⟩
    have hv : HasPeriodicTail (leftDiag (d - 1)) (2 ^ k) (extractTail (leftDiag (d - 1)) (2 ^ k) T) :=
      ⟨T, extractTail_isTail hP hf⟩
    rcases theorem_G3_next_white_gate d (2 ^ k) _ hd2 hdw hv with ⟨d_next, hgt, _, hnextw⟩
    exact ⟨d_next, by omega, hnextw⟩

end Rule30InfiniteWhiteGates
end Ruliology.CellularAutomata
