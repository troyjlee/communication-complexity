import CommunicationComplexity

/-!
# Sanity checks for the discrepancy bound for greater-than

These examples test `GreaterThan/Discrepancy.lean` (Stage 3 of `GREATER_THAN_PLAN.md`):

* the hard distribution `gtHardDist` vanishes on the diagonal, and its values at `n = 1` and
  `n = 2` are the weights `w_d = 2 ^ (d + 1) / (n · 4 ^ n)`: `1/2` at `n = 1`, and `1/16` at
  depth `0` and `1/8` at depth `1` for `n = 2`;
* the discrepancy bound at `n = 1` (bias at most `2`, the trivial bound) and at `n = 4` (bias at
  most `1`), and a rectangle where it is not vacuous: at `n = 1` the rectangle `{1} × {0}` has
  bias `1/2`;
* the edge cases of `gtPublicCoinLowerBound`: at `n = 0` it says `0 ≤ 4 ^ (c + 1)`, and at
  `ε = 1/2` it says nothing, as a fair coin has error `1/2` at cost `0`;
* at error `1/3` the bound reads `n ≤ 9 · 4 ^ (c + 1)`, so every public-coin protocol with error
  `1/3` costs at least `1` bit for `greaterThan 64` and at least `3` bits for `greaterThan 1000`;
* the hypotheses are satisfiable: the deterministic protocol of cost `n + 1` is a public-coin
  protocol with error `0`, and the bound applies to it.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.GreaterThan

/-! ### The hard distribution -/

example (n : ℕ) (hn : 0 < n) (x : Fin (2 ^ n)) : (gtHardDist n hn).prob (x, x) = 0 := by
  simp

example (n : ℕ) (hn : 0 < n) : ∑ p, (gtHardDist n hn).prob p = 1 :=
  (gtHardDist n hn).sum_eq_one

/-- At `n = 1` the distribution is uniform on the two pairs `(1, 0)` and `(0, 1)`. -/
example : (gtHardDist 1 one_pos).prob (1, 0) = 1 / 2 := by
  rw [gtHardDist_prob]
  norm_num [Disc.pre]

example : (gtHardDist 1 one_pos).prob (0, 1) = 1 / 2 := by
  rw [gtHardDist_prob]
  norm_num [Disc.pre]

/-- At `n = 2`, `(2, 1) = (10₂, 01₂)` first differs at depth `0`: weight `2 / (2 · 16)`. -/
example : (gtHardDist 2 two_pos).prob (2, 1) = 1 / 16 := by
  rw [gtHardDist_prob]
  norm_num [Disc.pre, Finset.sum_range_succ]

/-- At `n = 2`, `(3, 2) = (11₂, 10₂)` first differs at depth `1`: weight `4 / (2 · 16)`. -/
example : (gtHardDist 2 two_pos).prob (3, 2) = 1 / 8 := by
  rw [gtHardDist_prob]
  norm_num [Disc.pre, Finset.sum_range_succ]

/-! ### The discrepancy bound -/

example : DiscBound (greaterThan 1) (gtHardDist 1 one_pos) 2 := by
  simpa using gt_discBound 1 one_pos

example : DiscBound (greaterThan 4) (gtHardDist 4 (by norm_num)) 1 := by
  have h := gt_discBound 4 (by norm_num)
  have e : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e] at h
  simpa using h

/-- At `n = 1` the rectangle `{1} × {0}` has bias `1/2`, within the bound `2 / √1 = 2`. -/
example : rectBias (greaterThan 1) (gtHardDist 1 one_pos) {1} {0} = 1 / 2 := by
  rw [rectBias, Finset.sum_singleton, Finset.sum_singleton, gtHardDist_prob]
  norm_num [Disc.pre, sgn]

/-! ### The lower bound -/

/-- At `n = 0` the bound says nothing. -/
example (c : ℕ) (ε : ℝ) (hε : ε ≤ 1 / 2) (h : HasPublicCoinProtocol (greaterThan 0) ε c) :
    (1 - 2 * ε) ^ 2 * ((0 : ℕ) : ℝ) ≤ 4 ^ (c + 1) :=
  gtPublicCoinLowerBound 0 c ε hε h

/-- At `ε = 1/2` the bound says nothing: its left side is `0`. -/
example (n c : ℕ) (h : HasPublicCoinProtocol (greaterThan n) (1 / 2) c) :
    (1 - 2 * (1 / 2 : ℝ)) ^ 2 * n = 0 ∧ (1 - 2 * (1 / 2 : ℝ)) ^ 2 * n ≤ 4 ^ (c + 1) :=
  ⟨by norm_num, gtPublicCoinLowerBound n c (1 / 2) le_rfl h⟩

/-- At error `1/3` the bound reads `n ≤ 9 · 4 ^ (c + 1)`. -/
theorem gt_le_nine_mul (n c : ℕ) (h : HasPublicCoinProtocol (greaterThan n) (1 / 3) c) :
    (n : ℝ) ≤ 9 * 4 ^ (c + 1) := by
  have := gtPublicCoinLowerBound n c (1 / 3) (by norm_num) h
  norm_num at this
  linarith

/-- Every public-coin protocol with error `1/3` for `greaterThan 64` costs at least `1` bit:
`64 ≤ 9 · 4 ^ (c + 1)` fails at `c = 0`. -/
example (c : ℕ) (h : HasPublicCoinProtocol (greaterThan 64) (1 / 3) c) : 1 ≤ c := by
  have hb := gt_le_nine_mul 64 c h
  by_contra hc
  obtain rfl : c = 0 := by omega
  norm_num at hb

/-- Every public-coin protocol with error `1/3` for `greaterThan 1000` costs at least `3` bits:
`1000 ≤ 9 · 4 ^ (c + 1)` fails for `c ≤ 2`. -/
example (c : ℕ) (h : HasPublicCoinProtocol (greaterThan 1000) (1 / 3) c) : 3 ≤ c := by
  have hb := gt_le_nine_mul 1000 c h
  by_contra hc
  interval_cases c <;> norm_num at hb

/-- The hypotheses are satisfiable: Alice sends her number and Bob announces the answer, a
public-coin protocol of cost `n + 1` with error `0`, and the bound applies to it. -/
example (n : ℕ) : (n : ℝ) ≤ 4 ^ (n + 1 + 1) := by
  have h : HasPublicCoinProtocol (greaterThan n) 0 (n + 1) :=
    (hasProtocol_of_card_le _ (by simp)).hasPublicCoin le_rfl
  simpa using gtPublicCoinLowerBound n (n + 1) 0 (by norm_num) h

end CommunicationComplexityChecks
