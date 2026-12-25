# Left-Beam Shifts, White-Diagonal Gates, and the $S_{16}$ Tail-Map Decomposition in Rule 30

**Author:** Jamie McGhee  
**Date:** 25 December 2026 (ACST, UTC+9:30)

**Scope.** This note collects partial structural results on the left side of single-seed Rule 30. It does **not** solve Wolfram Rule 30 Prize Problems 1, 2, or 3, and it is **not** a Prize submission. It has not been reviewed for Human Verification. No claim of novelty is made for facts already recorded in the literature or in `Rule30PrizeKit`.

---

## Abstract

The left side of single-seed Rule 30 is built from slanted lines, called left diagonals, that eventually repeat. Some of those diagonals become all white. This note joins three related studies.

First, it describes what happens when one cell is flipped. If the left edge of the change is caught on a channel just to the right of an all-white diagonal, the trapped channel becomes the opposite of its original pattern, and the repeating beams to its right settle into one shifted copy of themselves. Later all-white diagonals act as binary gates that either keep the shift or add half a period. The shift modulo 16 then identifies the trapping channel and the later gate choices. The general deductive steps of this picture are checked in Lean 4.35.0.

Second, it explains the white-gate trigger from the diagonal rule: a diagonal turns all white exactly when the two diagonals to its left share the same repeating pattern. The step from one pair of repeating patterns to the next is one-to-one, which forces another white gate after every white gate, with an explicit gap bound. An exhaustive map of the 4,294,836,225 states of the period-16 tail-map space $S_{16}$ is reported as an independent computational reproduction.

Third, the gate-formation theorems, including infinitely many eventually all-white left diagonals, are machine-checked in Lean 4.35.0 directly on the official single-seed definition `Rule30Jen.cell`.

A caveat is essential when the two pictures are read together. The shift-adding gate formula applies only at **odd-parity** white gates. At **even-parity** white gates, complementing the channel just to the right forks the left side onto a distinct Rowland strip, so the single shifted-copy picture does not continue unchanged past the first even-parity gate.

---

## 1. Introduction

Rule 30 updates a row of black and white cells. Starting from a single black cell, it makes a pattern that looks ordered on the left and irregular in the middle and on the right.

One question is whether a one-cell flip leaves a lasting record on the left side. The answer depends on where the left edge of the change ends up.

- If the left edge is **not** caught, it keeps drifting and passes through the repeating left region. The beams it passes return to the original pattern, so they keep no lasting trace.
- If the left edge **is** caught on a channel, the beams to its right end up as a shifted copy of themselves. They show the same repeating pattern as before, but moved along by a fixed number of rows.

A second question is why all-white left diagonals occur, and whether they keep occurring. The diagonal rule gives an exact trigger, and the reversibility of that rule forces infinitely many such gates.

These are structural results about left diagonals. They are not solutions of the centre-column problems in the Wolfram Rule 30 Prizes.

---

## 2. Setup and notation

**Rule.** Rule 30 updates a row of bits $x(t, j) \in \{0, 1\}$ by

$$x(t+1,\ j) = x(t,\ j-1) \oplus \bigl(x(t,\ j) \lor x(t,\ j+1)\bigr),$$

where $\oplus$ is exclusive OR and $\lor$ is inclusive OR. Black = 1 (`true`), white = 0 (`false`). Time goes downward and $j$ increases to the right. The starting pattern is the single seed $x(0, 0) = 1$ on a white background, which matches `Ruliology.CellularAutomata.Rule30Jen.cell` in Wolfram's official `Rule30PrizeKit`.

**Left diagonals.** A left diagonal is $d = j + t$. Read along a left diagonal, $a_d(t) = x(t, d - t)$. The rule along diagonals is

$$a_d(t+1) = a_{d-2}(t) \oplus \bigl(a_{d-1}(t) \lor a_d(t)\bigr).$$

**Damage and the left front.** One cell $(t_0, j_0)$ is flipped, and the pattern is evolved onward. Damage is the original pattern XOR the flipped pattern. $L(t)$ is the leftmost damaged column at row $t$, and $D(t) = L(t) + t$ is the diagonal number of the left edge of the damage.

**Channels and gates.** In the beam-shift study, the channels through diagonal 400 are the left diagonals $k = 3, 8, 29, 400$. Each lies just right of an all-white diagonal (2, 7, 28, 399). A flip is **trapped** if its left front lands on a channel and stays there; otherwise it is **untrapped**. A **gate** is a later all-white diagonal to the right of the trapped channel.

**Shift.** A shift $s$ means that the flipped pattern equals the original read $s$ rows later along each left diagonal: flipped $a_d(t)$ = original $a_d(t + s)$. Shifts in the beam-shift study are reported modulo 16, the period of channel 400.

**Bit order.** Binary strings for 16-bit tail words, such as `1100001100010100` for `0x28c3`, are written **LSB-first**: the leftmost character is phase $r = 0$, and the rightmost is phase $r = 15$.

**Verification labels.**

| Label | Exact meaning |
|---|---|
| **Lean-verified** | Proved in Lean 4.35.0 inside `Rule30PrizeKit` and accepted by Wolfram's `Check.lean` kernel replay using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). |
| **Written / certificate-assisted (not in Lean)** | Deductive argument combining Lean-verified principles with Python-checked finite certificates that have not been replayed inside the Lean kernel. |
| **Finite computation** | Checked by reproducible code on a stated sample, scan, or finite window. |
| **Open** | Not proved and not settled by the cited prior work. |

---

## Part I. Left-beam shifts and white-diagonal gates

### 3. Verification ledger

| Claim / Result | Status | Lean theorem name(s) or artifact |
|---|---|---|
| Right edge of a one-cell flip moves at speed 1 and stays damaged; right of it is undamaged | **Lean-verified** | `theorem_C_right_edge_damaged`, `theorem_C_right_of_edge_undamaged` |
| Left front $L(t)$ exists for every $t \ge t_0$; front diagonal $D(t) = L(t) + t$ never decreases | **Lean-verified** | `leftFront_exists`, `leftFront_diag_mono` |
| Left of front is undamaged; passed left diagonals stay undamaged forever | **Lean-verified** | `theorem_A_left_undamaged`, `theorem_A_passed_diag_undamaged` |
| Trapped channel is damaged (complement) on every later row | **Lean-verified** | `theorem_B_trapped_channel_damaged` |
| Left-diagonal shift preserves Rule 30; row-interval agreement persists downward | **Lean-verified** | `theorem_D_shift_isRule30From`, `theorem_D_agreement_persists` |
| Next to trapped channel: $k+1$ stays black and $k+2$ becomes complement (conditional) | **Lean-verified** (conditional) | `theorem_E_trapped_neighbors` |
| Reset lemma; fixed by two left neighbours; two states behind white; white returns | **Lean-verified** | `lemma_1_reset`, `lemma_2_fixed_by_two_left`, `lemma_3_two_states_behind_white`, `lemma_4_white_returns` |
| Trapped channel = complement, and = half-period shift when complement = half-shift | **Lean-verified** | `theorem_1_trapped_channel_complement`, `theorem_1_trapped_channel_half_period_shift` |
| White-diagonal gate returns to white and gives a binary choice fixed at lock row | **Lean-verified** (conditional) | `theorem_2_white_gate_binary_choice` |
| Shift formula mod 16 uniquely decodes trapping channel and all gate bits (disjoint sets) | **Lean-verified** | `shiftFormula_injective`, `shiftFormula_pos` |
| Persistence induction principle | **Lean-verified** | `persistence_principle_1_29` |
| Single-seed base diagonals $d = 0 \dots 9$: gates 2 and 7 all-white; channels 3 and 8 periods 2 and 4, complement = half-shift | **Lean-verified** (all $t$) | `cell_diag_0` through `cell_diag_9_black` |
| Gate-bit local lemmas, lock-row parity, late/equal cases, early-gate formula | **Lean-verified** (conditional) | `lemma_G1_*`, `lemma_G2_*`, `lemma_G3_*`, `prop_G4_*`, `theorem_G5_*`, `theorem_early_gate_bit` |
| Single-seed structure and 326-site persistence certificates on diagonals $d = 10 \dots 7600$ (including gates 28 and 399, channels 29 and 400) | **Written / certificate-assisted (not in Lean)** | `repro/data/persistence/` |
| Sample (1,044 sites: 326 trapped, 718 untrapped), broader scan (4,992 trapped), and gate counts (2,755 distinct gates) | **Finite computation** | `repro/audit_repro.py` and bundled JSON datasets |
| Persistence beyond $d = 7600$; all trapped flips outside the sample; untrapped fronts passing all beams; simpler gate-bit rule | **Open** | Section 12 |

All 42 headline theorems of `lean/Rule30LeftBeamGates.lean` passed `Check.lean` (`verdict: "pass"`, 332 constants replayed, standard axioms only, no `sorry`, `native_decide`, `bv_decide`, or custom `axiom`).

### 4. Findings on a one-cell flip

#### 4.1 Basic facts (Lean-verified)

- **Left front and recovery.** For any single-cell flip, a leftmost damaged column $L(t)$ exists on every row $t \ge t_0$, and its diagonal index $D(t) = L(t) + t$ never decreases. Everything left of $L(t)$ is unchanged, and any left diagonal that the front has passed stays unchanged on every later row.
- **Trapped channel stays damaged.** If the front stays on channel $k$ from row $t_1$ onward, then channel $k$ is damaged (equal to the opposite of the original) on every row $t \ge t_1$.
- **Right edge moves at speed 1.** The rightmost damaged cell moves right by exactly one column per row and stays damaged; every cell strictly to its right is unchanged.
- **Shifts preserve Rule 30.** Shifting a Rule 30 pattern by $s$ rows along the left diagonals produces another Rule 30 pattern. Once two Rule 30 patterns agree across an interval $[a, b]$ on one row, they agree across $[a+m, b-m]$ after $m$ rows.
- **Neighbours next to a trapped channel (conditional).** Under the stated conditions, the flipped diagonal $k+1$ stays black from some row onward, and flipped diagonal $k+2$ equals the opposite of original $k+2$. The hypothesis that flipped $k+1$ reaches black is checked finitely, not proved in general.

#### 4.2 The untrapped case (finite computation)

In the 1,044-site sample (rows $t_0 = 20, 30, \dots, 300$, 12 positions in each third of each row), 718 flips were untrapped. At row 4000, the left front of every one of them was past the repeating left region, so the repeating left beams were undamaged. In this sample, untrapped left beams keep no lasting trace. Whether every untrapped front eventually passes every repeating left beam is **open**.

![Damage after four one-cell flips.](figures/beam_damage_maps.png)

*Figure 1. Damage (red) after one flipped cell. Top: trapped flips; the beams right of the trapped channel become a shifted copy. Bottom left: an untrapped flip; the left front drifts and the beams left of it recover. Bottom right: a flip whose right edge lies in the periodic right strip.*

#### 4.3 The trapped channel becomes the opposite of the original

Behind an all-white diagonal $q - 1$, a channel's next value depends only on its own current value and on diagonal $q - 2$. Lean proves that two evolutions sharing diagonal $q - 2$ behind a white diagonal $q - 1$ either agree on channel $q$ at every later row or differ at every later row.

When a front is trapped on channel $k$, the channel is damaged on every later row, so the trapped channel equals the opposite of the original channel from trapping onward. Whenever the original channel's opposite equals a half-period shift $h_k$, the trapped channel equals the original shifted by $h_k$.

For single-seed Rule 30, this half-period-shift property is **Lean-verified for all time** on channels 3 and 8, and **certificate-assisted (Python, not in Lean)** on channels 29 and 400.

#### 4.4 The beams to the right settle into a shifted copy

Away from the white diagonals, once two neighbouring diagonals $d-2$ and $d-1$ match a shifted copy of the original and $d-1$ has a black cell at some row $t^*$, diagonal $d$ matches the same shifted copy from row $t^* + 1$ onward. The match therefore spreads rightward, one diagonal at a time.

That lemma needs a black cell on the middle diagonal. That every non-white diagonal up to $d = 7600$ has black cells was checked finitely and certified in Python, not replayed in Lean.

![How the shifted copy spreads to the right.](figures/beam_settling_maps.png)

*Figure 2. The shifted copy spreads to the right. White: the flipped cell already equals the final shifted copy. Blue: not yet shifted. The left edge of the blue band moves right. Dashed red lines: all-white diagonals.*

| Check | Result |
|---|---|
| 1,044-site sample, 326 trapped | 326 of 326 show one shift across the beam region |
| Broader scan, 14,541 cells with $10 \le t_0 \le 120$, 4,992 trapped | 4,992 of 4,992 show one shift across the beam region |
| Trapped channel = opposite of original | 326 of 326, and 4,992 of 4,992 |
| Speed of settling | 0.727 to 0.810 diagonals per row (median 0.756), measured on 322 of the 326 trapped sample sites |
| How far right the shift reaches | About $j/t \approx -0.26$ to $-0.29$ at row 5980, for seven trapped flips |

#### 4.5 Later all-white diagonals act as gates

To the right of a trapped front, a later white diagonal (7, 28 or 399) is disturbed for a while, then goes back to all white. Lean proves that whenever diagonals $w-2$ and $w-1$ are equal from row $u$ onward and $w-1$ is black at some later row, diagonal $w$ returns to white.

Once diagonals $w-2$ and $w-1$ match an incoming shift $s$, the flipped gate $w$ returns to all white, and channel $q = w + 1$ either keeps the incoming shift $s$ or flips to its opposite. The choice is fixed by one bit at the lock row.

For single-seed Rule 30, the equality of diagonals 5 and 6 and the all-white property of gate 7 are **Lean-verified for all time**. The corresponding structural facts for gates 28 and 399 are **certificate-assisted (Python, not in Lean)** up to diagonal 7600.

#### 4.6 The shift formula

With bit 0 = keep and bit 1 = flip, the final shift is

$$s \equiv h_k + \sum_{q > k} b_q \, \frac{P_q}{2} \pmod{16},$$

where $h_k$ is half the period of the trapped channel $k$, the sum runs over the later channels $q$ among 8, 29 and 400, $P_q$ is the period of channel $q$, and $b_q$ is the gate bit at the white diagonal just left of $q$.

| Trapped channel | Shift formula | Possible shifts mod 16 |
|---|---|---|
| 400 | $s = 8$ | 8 |
| 29 | $s = 4 + 8 b_{400}$ | 4 or 12 |
| 8 | $s = 2 + 4 b_{29} + 8 b_{400}$ | 2, 6, 10 or 14 |
| 3 | $s = 1 + 2 b_8 + 4 b_{29} + 8 b_{400}$ | any odd number from 1 to 15 |

**Lean-verified algebraic property.** The 15 possible (trapped channel, gate bits) configurations map injectively onto $\{1, 2, \dots, 15\} \pmod{16}$. The four shift sets are pairwise disjoint, and the final shift modulo 16 uniquely identifies both the trapping channel and every later gate choice. Many different flips give the same shift, so the shift does not identify the flipped cell.

**Finite computation.** The formula held for all 326 trapped sample sites and all 4,992 trapped cells of the broader scan, with all 8 odd shifts occurring for channel 3. Gate checks matched 145 of 145 sample gates and 2,719 of 2,719 broader-scan gates.

#### 4.7 Persistence of the shift

- **Lean-verified principle.** If two Rule 30 evolutions agree on diagonals $d-2$ and $d-1$ from row $u$ onward, and agree on diagonal $d$ at a single row $t_1 \ge u$, then they agree on diagonal $d$ for every row $t \ge t_1$.
- **Lean-verified base diagonals.** Single-seed diagonals $d = 0 \dots 9$ are proved directly in Lean for all $t$.
- **Written / certificate-assisted.** Python certificates checked that original diagonals 0 to 7600 are eventually periodic for all later rows, that the all-white diagonals there are exactly 2, 7, 28 and 399, and that for all 326 trapped sample sites, on every fixed diagonal from the trapped channel through $d = 7600$, the flipped pattern equals the shifted original from some finite row onward. These certificates have **not** been replayed inside the Lean kernel.
- **Finite computation.** Diagonals between 7600 and about 14500 settled and agreed to the end of the computed runs in the flips tested.

#### 4.8 What decides each gate bit?

Lean formalises the local gate-bit rules. When the flipped gate's last black row $t_b$ is at or after the last black row $\tau$ of the incoming-shifted gate, and the driver-difference parity is zero, the gate bit is determined by the flipped and original values at $t_b + 1$. The equal case and the early case $t_b < \tau$ have corresponding formulae, under the stated parity conditions.

The local prediction matched the recorded bit at all 2,719 broader-scan gates and all 145 sample gates (2,755 distinct gates). The zero driver-parity condition for delayed lock rows was checked finitely, not proved. No tested feature of the flipped cell alone determines the bit.

### 5. Caveat: odd-parity gates versus even-parity gates

The shift-adding formula in Section 4.6 describes one-cell flips whose left side settles into **one shifted copy** of the original, with a yes/no choice at each later white gate. That description is tied to **odd-parity** white gates.

The odd-parity white gates in the computed range are $d = 7$, $28$, $399$, and $87{,}866$ on the $A_0$ branch. At an odd-parity gate, the channel just to the right is complemented, and that complement is a time shift of the original channel. The later beams can then be read as the same shifted copy, with the shift either kept or increased by half a period.

The even-parity white gates $d = 53{,}207$ and $d = 58{,}286$ do **not** turn a complement into a time shift. Complementing channel $d_g + 1$ at an even-parity gate forks the left side onto a distinct Rowland strip ($B$ or $A_1$). Past $d = 53{,}207$, the single shifted-copy property used by the mod-16 shift formula therefore breaks. The formula should not be read as a description of flips that pass an even-parity gate.

This caveat does not change the Lean theorems in Part I. Those theorems are conditional or local, and the finite checks stop at diagonal 7600, well before the first even-parity gate.

---

## Part II. Why white gates form, and the period-16 tail map

### 6. Tail map

Each left diagonal $d$ records $a_d(t) = x(t, d - t)$. Once $a_{d-2}$ and $a_{d-1}$ have settled into repeating patterns $u$ and $v$ of length $P$, indexed by $r = t \bmod P$, and as long as $v$ contains at least one black cell ($v \ne 0^P$), diagonal $d$ forgets its early transient and locks into one unique repeating pattern $w = F(u, v)$ of period dividing $P$:

- When $v(r) = 1$ (black): $w(r + 1) = \mathrm{NOT}\ u(r)$ (memory wiped).
- When $v(r) = 0$ (white): $w(r + 1) = u(r) \oplus w(r)$ (carries forward).

The **tail map** is

$$T(u, v) = (v, F(u, v)).$$

### 7. Three exact theorems

These theorems are exact consequences of the diagonal rule. They are written out below, and they are also formalised in Lean 4 in Part III.

#### Theorem G1 — Exact condition for an all-white gate and an all-black diagonal

For any repeating patterns $u$ and $v$ of length $P$ with $v \ne 0^P$:

1. **All-white gate** ($F(u, v) = 0^P$) happens **if and only if** $u = v$.
2. **All-black diagonal** ($F(u, v) = 1^P$) happens **if and only if** $u = 0^P$.

**Proof.** Substitute $w(r) = 0$ for all $r$ into $w(r + 1) = u(r) \oplus (v(r) \lor w(r))$: this gives $0 = u(r) \oplus v(r)$, so $u = v$. Conversely, if $u = v \ne 0^P$, pick any $r_0$ where $v(r_0) = 1$; then $w(r_0 + 1) = 1 \oplus 1 = 0$, and stepping around the cycle keeps $w = 0$. For all-black, substituting $w(r) = 1$ gives $1 = u(r) \oplus 1$, so $u = 0^P$, and conversely $u = 0^P$ forces $w = 1^P$.

Every all-black diagonal past $d = 1$ therefore sits exactly two steps after an all-white gate. The gates at $2, 7, 28, 399, 53207, 58286, 87866$ produce all-black diagonals at $4, 9, 30, 401, 53209, 58288, 87868$.

#### Theorem G2 — Reversibility, and one-step recovery from partial resets

On all non-zero pattern pairs $S_P = (\{0, 1\}^P \setminus \{0^P\})^2$, the tail map $T(u, v) = (v, F(u, v))$ is strictly one-to-one. Given $(v, w)$, the earlier pattern $u$ is uniquely recovered by

$$u(r) = w(r + 1) \oplus \bigl(v(r) \lor w(r)\bigr).$$

If diagonal $d - 2$ has least period $P$, and diagonal $d - 1$ dips to a smaller period $Q$ dividing $P$, diagonal $d$ cannot also stay at period $Q$. Otherwise both $v$ and $w$ would repeat every $Q$ rows, so the recovered $u$ would repeat every $Q$ rows, contradicting that $u$ had least period $P$. A partial reset cannot last two diagonals in a row.

#### Theorem G3 — Infinitely many all-white gates

Let $d_g$ be any all-white left diagonal whose left neighbour has a non-zero periodic tail $v$ of period $P$.

1. On channel $d_g + 1$, the repeating tail $u_1$ has period $P' = P$ if $v$ has an even number of black cells per cycle, or $P' = 2P$ if that number is odd. Because $v \ne 0^P$, $u_1$ cannot be all white.
2. By Theorem G1, diagonal $d_g + 2$ settles to the all-black tail $1^{P'}$.
3. The starting pair $x_0 = (u_1, 1^{P'})$ lies in the finite non-zero space $S_{P'}$ of size $(2^{P'} - 1)^2$. Its unique preimage under $T$ is $(0^{P'}, u_1)$, which lies outside $S_{P'}$. So $x_0$ has no predecessor inside $S_{P'}$.
4. Because $T$ is one-to-one on the finite set $S_{P'}$, the forward orbit can never return to $x_0$ and can never merge into a closed loop inside $S_{P'}$.
5. The orbit must therefore exit $S_{P'}$ in at most $(2^{P'} - 1)^2$ steps. The only exit is $F(u_k, v_k) = 0^{P'}$, which is a matching pair $u_k = v_k$, forming the next all-white gate, with

$$d_{g+1} - d_g \le (2^{P'} - 1)^2 + 2.$$

Starting from the base gate $d_0 = 2$, induction proves that single-seed Rule 30 has infinitely many all-white left-diagonal gates.

This is a statement about white gates. It is weaker than unbounded growth of the least diagonal periods. Unbounded least left-diagonal periods were already proved by Nersissian (arXiv:2609.25077, 18 September 2026) and formalised in Lean 4 in `Rule30PrizeKit` module `Rule30LeftUnbounded` (@AIOvernight, 28 October 2026). The argument here reaches infinitely many white gates, with an explicit next-gate bound, by a different self-contained finite-orbit argument. It does not claim that the unbounded-period question is open.

### 8. Independent reproduction of Gates #5, #6, and #7

Gates #5, #6, and #7, and the period-32 channel at $d = 87{,}867$, are **previously known**. They are reproduced here as an independent computational check accompanying the exhaustive $S_{16}$ map. They are not presented as new discoveries or as a first verification.

Prior records include:

- S. Wolfram, *A New Kind of Science* (2002), p. 871, which records left-diagonal period doubling to 32 at depth 87,867.
- E. S. Rowland, "Local Nested Structure in Rule 30", *Complex Systems* 16 (2006), pp. 239–258, §5, which records the even-parity white-gate forks at $d = 53{,}207$ and $d = 58{,}286$.
- M. Brunnbauer (2019), *Diagonals in elementary cellular automaton 30*, and OEIS A363345 and A364239, which list left-diagonal periods and period-doubling indices including 87,867.
- mishmesh, "Rule 30's crystal front" (16 October 2026), which records the white gates through $2.1 \times 10^9$, including $53{,}207$, $58{,}286$, and $87{,}866$ with settling row $T = 117{,}324$.
- `Rule30PrizeKit` modules `Rule30SeedLeftSide` and `Rule30AperiodicBand` (Gareth Herbert; G.P.J.W. Quint and Gemini, `R30-20261112-346be8`, November 2026), which already Lean-kernel-verify the single-seed white diagonals $2, 7, 28, 399, 53207, 58286, 87866$ and the period-32 doubling at $d = 87{,}867$.

A branchless parallel-prefix C implementation of $F(u, v)$ on 16-bit words reproduced all 44,599 certified tails from $d = 402$ to $d = 45{,}000$ with 0 mismatches, then continued to the later gates. Direct single-seed Rule 30 evolution to rows 75,000, 81,000, and 123,000 checked the gates in the full triangle.

| Gate # | Diagonal $d_g$ | Gap from previous | Settling row $T(d_g)$ | $T(d_g) / d_g$ | Matching parent $u = v$ | Weight (parity) | Period after | All-black at |
|---|---:|---:|---:|---:|---|---:|---:|---:|
| 1 | 2 | — | 2 | 1.000 | `1` | 1 (odd) | 2 | 4 |
| 2 | 7 | 5 | 0 | 0.000 | `01` | 1 (odd) | 4 | 9 |
| 3 | 28 | 21 | 31 | 1.107 | `0111` | 3 (odd) | 8 | 30 |
| 4 | 399 | 371 | 501 | 1.256 | `00001011` | 3 (odd) | 16 | 401 |
| 5 | 53,207 | 52,808 | 71,116 | 1.337 | `1100001100010100` | 6 (even) | 16 | 53,209 |
| 6 | 58,286 | 5,079 | 77,910 | 1.337 | `0010111011110110` | 10 (even) | 16 | 58,288 |
| 7 | 87,866 | 29,580 | 117,324 | 1.335 | `0001010100010100` | 5 (odd) | 32 | 87,868 |

The parent strings are LSB-first, $r = 0..15$ from left to right. Gate #5 is even parity (weight 6), so the period stays 16. Gate #6 is even parity (weight 10), so the period stays 16. Gate #7 is odd parity (weight 5), so the period doubles to 32 on channel $d = 87{,}867$.

Between $d = 402$ and $d = 87{,}866$, there are 321 one-diagonal dips to period 8, 20 to period 4, 2 to period 2, and 0 stray all-black diagonals outside $d_g + 2$. Every dip recovered on the next diagonal, matching Theorem G2.

![Gate staircase.](figures/fig1_gate_staircase.png)

*Figure 3. Top: base period $P(d)$ and the 7 all-white gates from $d = 0$ to $87{,}872$. The first four gates and Gate #7 double the period; Gates #5 and #6 have even parity and leave the period at 16. Bottom: observed Rule 30 gate gaps compared with the mean gap across all paths in $S_P$.*

![Close-up of gates 5, 6, and 7.](figures/fig2_gate_closeup.png)

*Figure 4. Direct single-seed Rule 30 tail patterns around Gates #5, #6, and #7. At Gates #5 and #6 the channel $d_g + 1$ keeps period 16. At Gate #7 ($d = 87{,}866$), odd parity forces channel $d = 87{,}867$ to invert after 16 steps (`1111001100001100` followed by `0000110011110011`), giving a period-32 left diagonal. These locations were already known; the figure is a reproduction.*

### 9. Complete map of the period-16 pattern space $S_{16}$

$S_{16}$ has 65,535 entry points $(u_0, 1^{16})$. The tail map was traced exhaustively over all 4,294,836,225 states, and the same decomposition was checked for $S_1, S_2, S_4, S_8$.

| Period $P$ | Entry points $2^P - 1$ | Total states in $S_P$ | On gate paths (%) | On closed cycles (%) | Mean gap | Max gap | Odd-parity exits |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 100.00% | 0.00% | 3.00 | 3 | 1 (100.0%) |
| 2 | 3 | 9 | 77.78% | 22.22% | 4.33 | 5 | 2 (66.7%) |
| 4 | 15 | 225 | 93.78% | 6.22% | 16.07 | 29 | 8 (53.3%) |
| 8 | 255 | 65,025 | 91.53% | 8.47% | 235.39 | 668 | 128 (50.2%) |
| **16** | **65,535** | **4,294,836,225** | **99.9703%** | **0.0297%** | **65,517.57** | **638,072** | **32,768 (50.00%)** |

- **Almost entirely open paths.** In $S_{16}$, 99.9703% of all 4.29 billion states sit on gate-to-gate paths, and 0.0297% sit on unreachable closed loops. The average gap between consecutive gates at period $P$ is close to $2^P$ (65,518 for $P = 16$).
- **Parity split.** The path map from entry point to exit gate is a one-to-one pairing. Exactly $2^{P-1}$ entry points end at an odd-parity gate, and $2^{P-1} - 1$ end at an even-parity gate. For $P = 16$ that is 32,768 odd exits and 32,767 even exits.

This exhaustive $S_{16}$ decomposition, together with the one-step partial-reset recovery corollary, is one of the parts of this note that was not found in the opened prior literature or in `Rule30PrizeKit`. Not finding it is not a proof of novelty.

![Period-16 path landscape.](figures/fig3_s16_path_landscape.png)

*Figure 5. Left: exact log-bucket distribution of gate-to-gate gaps across all 65,535 entry points in $S_{16}$, with Rule 30's three period-16 gaps (5,079, 29,580, 52,808) and the exact mean (65,518). Right: share of $S_P$ lying on gate-to-gate paths versus unreachable cycles across $P = 1, 2, 4, 8, 16$.*

### 10. Computational checks

The computational claims in Part II were checked by independent implementations with zero mismatches:

1. Compiled C tail-map engines matched the bundled reference tails on all 44,599 diagonals $d = 402..45{,}000$ and mapped all 65,535 entry points of $S_{16}$.
2. Direct single-seed Rule 30 evolution to rows 75,000, 81,000, and 123,000 confirmed $d = 53{,}207$, $d = 58{,}286$, $d = 87{,}866$, and period-32 diagonals $d = 87{,}867$ and $87{,}869..87{,}872$.
3. An independent bit-by-bit Python verifier rechecked Theorems G1 and G2 exhaustively on $P = 1, 2, 4$, retraced the segments $399 \to 53{,}207 \to 58{,}286 \to 87{,}866$, and matched $d = 87{,}869..87{,}872$ at period 32.

---

## Part III. Lean verification of infinitely many white gates

### 11. What Lean checked

Every structural proof of the doubling-versus-reset switch, power-of-2 periodicity, the exact white-gate trigger, one-step partial-reset recovery, and infinitely many all-white gates is machine-verified in Lean 4.35.0 directly against `Rule30Jen.cell`.

- `Check.lean` verdict: **pass**.
- **27 headline theorems**, all `ok`.
- **229 constants** replayed through the Lean kernel.
- Standard axioms only (`Classical.choice`, `Quot.sound`, `propext`).
- Zero `sorry`, `native_decide`, `bv_decide`, or custom `axiom`.

The headline statement is:

```lean
def leftDiag (d t : Nat) : Bool :=
  Rule30Jen.cell t ((d : Int) - (t : Int))

def EventuallyAllWhite (d : Nat) : Prop :=
  ∃ T, ∀ t, T ≤ t → leftDiag d t = false

theorem theorem_G3_infinitely_many_white_gates :
    ∀ N : Nat, ∃ d, N ≤ d ∧ EventuallyAllWhite d
```

The explicit next-gate bound is:

```lean
theorem theorem_G3_next_white_gate (d_g P : Nat) (v : Nat → Bool)
    (hd : 2 ≤ d_g)
    (hgate : EventuallyAllWhite d_g)
    (hv : HasPeriodicTail (leftDiag (d_g - 1)) P v) :
    let P' := if periodParity P v then 2 * P else P
    ∃ d_next, d_g < d_next ∧ d_next ≤ d_g + (2 ^ P' - 1) ^ 2 + 2 ∧ EventuallyAllWhite d_next
```

| # | Lean theorem name | Plain-English meaning |
|---:|---|---|
| 1 | `leftDiag_step` | Exact left-diagonal recurrence on `Rule30Jen.cell` |
| 2 | `leftDiag_zero` | Diagonal 0 is all black for all $t \ge 0$ |
| 3 | `leftDiag_one` | Diagonal 1 is all black for all $t \ge 1$ |
| 4 | `leftDiag_two` | Diagonal 2 is all white for all $t \ge 2$ |
| 5 | `leftDiag_reset` | Black $d - 1$ wipes $d$'s memory |
| 6 | `leftDiag_memory` | White $d - 1$ lets $d$ keep and XOR its memory |
| 7 | `tailNext_isPeriodic` | The tail operator $F(u, v)$ is $P$-periodic |
| 8 | `tailNext_recurrence` | $F(u, v)$ satisfies the diagonal recurrence |
| 9 | `tailNext_unique` | $F(u, v)$ is the unique $P$-periodic solution for non-zero $v$ |
| 10 | `leftDiag_tail_of_nonZero` | Non-zero $d - 1$ forces $d$ to settle to $F(u, v)$ |
| 11 | `leftDiag_white_gate_shift_P` | Behind a white gate, advancing by $P$ records the period parity |
| 12 | `leftDiag_white_gate_even_period` | Even-parity white gate keeps period $P$ |
| 13 | `leftDiag_white_gate_odd_complement` | Odd-parity white gate complements the next channel after $P$ rows |
| 14 | `leftDiag_white_gate_odd_period` | Odd-parity white gate doubles the period to $2P$ |
| 15 | `leftDiag_channel_nonZero` | The channel immediately after a white gate is never eventually all white |
| 16 | `leftDiag_eventually_pow2_periodic` | Every left diagonal has an eventual period $2^k$ |
| 17 | `leftDiag_eventuallyPeriodic` | Every left diagonal is eventually periodic |
| 18 | `theorem_G1_white_gate_iff` | White gate if and only if $u = v$ |
| 19 | `theorem_G1_all_black_iff` | All-black tail if and only if $u = 0^P$ |
| 20 | `leftDiag_no_two_consecutive_white` | No two consecutive diagonals are both eventually all white |
| 21 | `leftDiag_all_black_iff_prev2_white` | For $d \ge 2$, all-black at $d$ if and only if $d - 2$ is all white |
| 22 | `theorem_G2_tailPrev_left_inv` | Exact left inverse of the tail operator |
| 23 | `theorem_G2_tailMap_injective` | The tail map is injective on non-zero period-$P$ pairs |
| 24 | `theorem_G2_partial_reset_recovery` | A period drop cannot persist for two consecutive diagonals |
| 25 | `pigeonhole_nat` | Elementary pigeonhole principle |
| 26 | `theorem_G3_next_white_gate` | Next white gate exists within $(2^{P'} - 1)^2 + 2$ |
| 27 | `theorem_G3_infinitely_many_white_gates` | Infinitely many eventually all-white left diagonals |

The module is `lean/Rule30InfiniteWhiteGates.lean`. It is a self-contained Lean 4 proof from `Rule30Jen.cell`, with the explicit constructive gap bound $(2^{P'} - 1)^2 + 2$. Related results already exist in `Rule30PrizeKit`; see Section 13. The distinct feature claimed here is this self-contained presentation and its explicit bound, not the bare existence of infinitely many white left diagonals.

---

## 12. What is proved, what is checked, and what remains open

| Status | Item |
|---|---|
| **Lean-verified** | The 42 headline theorems of the left-beam module, including the one-cell-flip facts, the trapped-channel complement, the conditional white-gate binary choice, the mod-16 shift decoding, and the all-time base diagonals $d = 0 \dots 9$. |
| **Lean-verified** | The 27 headline theorems of the infinite-gates module, including power-of-2 eventual periods, Theorems G1–G3, one-step partial-reset recovery, and infinitely many eventually all-white left diagonals, with the bound $d_{g+1} - d_g \le (2^{P'} - 1)^2 + 2$. |
| **Certificate-assisted, not in Lean** | Persistence certificates for the 326 trapped sample sites through diagonal 7600, and the structural facts for gates 28 and 399 up to that diagonal. `Rule30SeedLeftSide` already kernel-verifies the single-seed white diagonals through $d = 87{,}868$, so a separate certificate for $d = 10 \dots 400$ is not needed for those locations. |
| **Finite computation** | Beam-shift sample and scan counts; independent reproduction of the seven white gates through $d = 87{,}872$; exhaustive decomposition of $S_1, S_2, S_4, S_8, S_{16}$. |
| **Already proved elsewhere** | Unbounded least left-diagonal periods: Nersissian, arXiv:2609.25077 (18 September 2026), and `Rule30LeftUnbounded` in `Rule30PrizeKit` (@AIOvernight, 28 October 2026). Infinitely many white diagonals are also in `Rule30LeftUnbounded`. |
| **Still open in this note** | Whether the beam shift lasts beyond $d = 7600$; whether it persists for trapped flips outside the 326-site sample; a simpler rule for gate bits from the flipped cell alone; whether every untrapped left front eventually passes every repeating left beam; the location of the next white gate after $d = 87{,}866$, which is guaranteed within $(2^{32} - 1)^2 + 2$ diagonals; and whether the settling-front ratio $T(d)/d$ stays near 1.335 forever. |
| **Not solved** | Wolfram Rule 30 Prize Problems 1, 2, and 3. |

The earlier question of whether a white diagonal exists past diagonal 13,333 is settled: later white gates are known, and infinitely many eventually white left diagonals are proved.

---

## 13. Prior art and attribution

No claim of novelty is made. The following records are part of the background of this note.

**Published sources.**

- S. Wolfram, *A New Kind of Science* (2002), notes pp. 871 and 949. Left diagonals are eventually periodic with power-of-2 periods. Page 871 records period doubling to 32 at depth 87,867, and period 64 at 2,107,985,255 or more. The right edge of a change moves at speed 1 (p. 949).
- E. S. Rowland, "Local Nested Structure in Rule 30", *Complex Systems* 16 (2006), pp. 239–258, §5. Period doublings occur at eventually white diagonals. Rowland records the even-parity forks at $d = 53{,}207$ and $d = 58{,}286$, and proves the parity-doubling criterion. Left-edge pinning above a permanently white diagonal, two states behind a white diagonal, and complement as a half-period time shift also appear in this line of work.
- M. Brunnbauer (2019), *Diagonals in elementary cellular automaton 30*; OEIS A363345 and A364239.
- T. Nersissian, "Diagonal Periods and Newton Supports of Rules 30, 86 and 135", arXiv:2609.25077 (18 September 2026). Proves unbounded least diagonal periods on both sides of single-seed Rule 30.
- mishmesh, "Rule 30's crystal front" (16 October 2026), `https://mishmesh.net/notes/rule30-crystal-front/`. Records the white gates through about $2.1 \times 10^9$.

**Lean 4 modules already in `WolframInstitute/Rule30PrizeKit`.**

- `Rule30Diagonals`: power-of-2 eventual periodicity of every left diagonal.
- `Rule30LeftReset` (28 October 2026, @AIOvernight with Codex and Claude): reset-or-white recurrence; the period divides $2^{\mathrm{whiteCount}(j)}$.
- `Rule30LeftUnbounded` (28 October 2026, @AIOvernight with Codex and Claude): unbounded least eventual periods, and infinitely many eventually white and eventually black left diagonals.
- `Rule30LeftAntiPeriod` (1 November 2026): parity-based anti-periodicity and period doubling behind white diagonals.
- `Rule30LeftCoincidence` (3 November 2026, Gareth Herbert with Claude and GPT, `R30-20261103-3cf160`): backward recovery and the criterion that a diagonal is eventually white exactly when the two diagonals to its left eventually agree. These are counterparts of Theorems G1 and G2.
- `Rule30UniversalLeftSide` and `Rule30FourLeftSides` (4 and 12 November 2026, Gareth Herbert; G.P.J.W. Quint and Gemini, `R30-20261112-ca6d07`, `R30-20261112-6f501a`): universal left-side strip through $d = 53{,}207$, four-strip Rowland fork tree through $d = 87{,}866$, and canonical mod-16 shift classification.
- `Rule30SeedLeftSide` and `Rule30AperiodicBand` (12 November 2026, Gareth Herbert; G.P.J.W. Quint and Gemini, `R30-20261112-346be8`): Lean-kernel verification of the single-seed white diagonals $2, 7, 28, 399, 53207, 58286, 87866$, their black diagonals $d_g + 2$, and period-32 doubling at $d = 87{,}867$.

Related Prize submissions cited in the beam-shift literature comparison include `R30-20261105-0c74ef`, `R30-20261101-5da074`, and `R30-20261104-309041`.

**What is distinct in this note, stated narrowly.**

1. The single-cell-flip left-beam perturbation framework, and the Lean module `Rule30LeftBeamGates.lean`: trapped-channel complement, rightward settling into one shifted copy, and odd-parity white diagonals acting as binary shift-adding gates, with mod-16 decoding. This combination was not found in `Rule30PrizeKit` or in the opened literature.
2. The exhaustive decomposition of the 4,294,836,225-state period-16 tail-map space $S_{16}$, and the one-step partial-reset recovery corollary as a computational companion.
3. The self-contained Lean 4 proof in `Rule30InfiniteWhiteGates.lean`, written directly from `Rule30Jen.cell`, with the explicit constructive gap bound $(2^{P'} - 1)^2 + 2$.

"Not found" is not proof of novelty.

---

## 14. Reproduction

From the root of this package, with Lean 4.35.0 via `elan`, Python 3.8+, and `gcc`:

```bash
bash verify_all.sh
```

The script copies the two Lean modules into the bundled `Rule30PrizeKit`, rebuilds them, reruns `Check.lean` on the 42 beam-shift headlines and the 27 infinite-gate headlines, runs the beam-shift reproducibility audit, recompiles the gate-formation C programs, reruns the independent Python verifier, and checks `SHA256SUMS.txt`.

Files:

- `lean/Rule30LeftBeamGates.lean`
- `lean/Rule30InfiniteWhiteGates.lean`
- `lean/check_lean_output_beam.json`
- `lean/check_lean_output_gates.json`
- `vendor/Rule30PrizeKit/` — official kit, used only as the build environment
- `repro/audit_repro.py` and `repro/data/`
- `scripts/` and `data/` for the gate and $S_{16}$ computations
- `figures/`

---

## 15. References

- Wolfram Rule 30 Prizes: `https://rule30prize.org/`.
- Official kit: `https://github.com/WolframInstitute/Rule30PrizeKit`.
- S. Wolfram, *A New Kind of Science*, Wolfram Media, 2002, notes pp. 871, 949.
- E. S. Rowland, "Local Nested Structure in Rule 30", *Complex Systems* 16 (2006), 239–258.
- M. Brunnbauer, *Diagonals in elementary cellular automaton 30*, 2019.
- OEIS A363345 and A364239.
- T. Nersissian, "Diagonal Periods and Newton Supports of Rules 30, 86 and 135", arXiv:2609.25077, 18 September 2026.
- mishmesh, "Rule 30's crystal front", 16 October 2026, `https://mishmesh.net/notes/rule30-crystal-front/`.
- `Rule30PrizeKit` modules listed in Section 13, including `Rule30LeftCoincidence` (`R30-20261103-3cf160`), `Rule30LeftUnbounded`, `Rule30SeedLeftSide`, and `Rule30AperiodicBand` (`R30-20261112-346be8`).
