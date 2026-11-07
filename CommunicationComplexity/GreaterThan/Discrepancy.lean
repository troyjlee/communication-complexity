import CommunicationComplexity.GreaterThan.DensityMartingale
import CommunicationComplexity.GreaterThan.Interfaces
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt

/-!
# The discrepancy lower bound for greater-than

This file proves `GtPublicCoinLowerBound`: a public-coin protocol for `greaterThan n` with cost
`c` and error `ε ≤ 1/2` satisfies `(1 - 2ε)² n ≤ 4 ^ (c + 1)`. The route is
`GREATER_THAN_PLAN.md` §2.2, the same as `innerProduct_publicCoin_lowerBound` with a bespoke
input distribution in place of the uniform one.

## The hard distribution (step 1)

Write `pre n d x = ⌊x / 2 ^ (n - d)⌋` for the top `d` bits of `x < 2 ^ n`. The distribution
`gtHardDist n` (`n ≥ 1`) picks the depth `d < n` of the first differing bit uniformly, then a
uniform pair whose first difference is at depth `d`: each pair `(x, y)` with
`pre n d x = pre n d y` and `pre n (d + 1) x ≠ pre n (d + 1) y` gets the weight
`w_d = 2 ^ (d + 1) / (n · 4 ^ n)`. There are `2 ^ (2n - d - 1)` such pairs, so every depth has
mass `1/n` (`sum_hardProb`). Pairs with `x = y` get `0`. The definition is a sum over depths of
indicators, with at most one nonzero term (`gtHardDist_prob`).

## The bias identity (steps 2 and 3)

Below, levels are counted from the leaves: level `k` is depth `d = n - 1 - k`, where blocks of
length `2 ^ (k + 1)` split into two halves according to bit `k` (`hardProb_eq`). On a pair whose
first difference is bit `k`, `y < x` iff bit `k` of `x` is `1`, so
`2 · sgn (y < x) = sgnBit k x - sgnBit k y` there (`two_mul_ite_sgn`). Regrouping block by block
(`sum_sum_ite_div_eq`) gives `two_mul_levelBias`:

`2 · levelBias k A B = ∑_q (Δ_A(q) |B_q| - |A_q| Δ_B(q))`,

where `|A_q|` counts `A` in the block `q` of length `2 ^ (k + 1)` and `Δ_A(q)` is the count in
its upper half minus the count in its lower half. In the plan's densities,
`|A_q| = 2 ^ (k + 1) α_d(q)` and `Δ_A(q) = 2 ^ (k + 1) a_d(q)`, and `rectBias_eq`,
`rectBias = ∑_{k<n} levelBias k A B / (n 2^n 2^k)`, is the identity
`rectBias = (1/n) ∑_{d<n} 2^{-d} ∑_p (a β - α b)` of step 3.

## The bound (steps 4 to 6)

For every `t > 0`, `2 |Δ| |S| ≤ t Δ² + S² / t` (AM–GM). Summing over blocks and levels, the
square function `sum_sqFun_le` controls the `Δ²` terms, and `∑_q |A_q|² ≤ 2 ^ n 2 ^ (k + 1)`
(`pairCount_le`) controls the `S²` terms. This gives `|rectBias| ≤ t / n + 1 / t`
(`abs_rectBias_le`). The choice `t = √n` gives `gt_discBound`: every rectangle has bias at most
`2 / √n`. This is the weighted Cauchy–Schwarz inequality of step 5 in the equivalent AM–GM form,
which avoids square roots until the last step.

Finally `HasPublicCoinProtocol.one_sub_two_mul_le` gives `1 - 2ε ≤ 2 ^ c · 2 / √n`, and squaring
gives `gtPublicCoinLowerBound`. For `n = 0` the left side of the target is `0`.
-/

namespace CommunicationComplexity.GreaterThan

open CommunicationComplexity Finset

variable {n : ℕ}

namespace Disc

/-- The top `d` bits of `x < 2 ^ n`, i.e. the ancestor of the leaf `x` at depth `d` of the
complete binary tree of depth `n`. -/
def pre (n d : ℕ) (x : Fin (2 ^ n)) : ℕ :=
  x.val / 2 ^ (n - d)

/-- The weight `w_d = 2 ^ (d + 1) / (n · 4 ^ n)` of each pair whose first difference is at depth
`d`. -/
noncomputable def weight (n d : ℕ) : ℝ :=
  2 ^ (d + 1) / (n * 4 ^ n)

/-- The probability of `(x, y)` under the hard distribution: `w_d` if the first difference of
`x` and `y` is at depth `d`, and `0` if `x = y`. -/
noncomputable def hardProb (n : ℕ) (p : Fin (2 ^ n) × Fin (2 ^ n)) : ℝ :=
  ∑ d ∈ range n,
    if pre n d p.1 = pre n d p.2 ∧ pre n (d + 1) p.1 ≠ pre n (d + 1) p.2 then weight n d else 0

/-- The hard probability, indexed by the level `k = n - 1 - d` of the first differing bit,
counted from the least significant bit. -/
theorem hardProb_eq (x y : Fin (2 ^ n)) :
    hardProb n (x, y) = ∑ k ∈ range n,
      if x.val / 2 ^ (k + 1) = y.val / 2 ^ (k + 1) ∧ x.val / 2 ^ k ≠ y.val / 2 ^ k then
        (1 : ℝ) / (n * 2 ^ n * 2 ^ k) else 0 := by
  rw [hardProb, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  have h1 : n - (n - 1 - k) = k + 1 := by omega
  have h2 : n - (n - 1 - k + 1) = k := by omega
  have h3 : n - 1 - k + 1 = n - k := by omega
  simp only [pre, h1, h2]
  congr 1
  rw [weight, h3]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h4 : (2 : ℝ) ^ (n - k) * 2 ^ k = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hk.le]
  have h5 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [h5, ← h4]
  field_simp

/-- A pair first differs at bit `k` iff it lies in a common block of length `2 ^ (k + 1)` but
not in a common half. -/
theorem ite_firstDiff_eq (k : ℕ) (x y : Fin (2 ^ n)) :
    (if x.val / 2 ^ (k + 1) = y.val / 2 ^ (k + 1) ∧ x.val / 2 ^ k ≠ y.val / 2 ^ k then
        (1 : ℝ) else 0) =
      (if x.val / 2 ^ (k + 1) = y.val / 2 ^ (k + 1) then 1 else 0) -
        (if x.val / 2 ^ k = y.val / 2 ^ k then 1 else 0) := by
  rw [div_two_pow_succ x.val, div_two_pow_succ y.val]
  generalize x.val / 2 ^ k = u
  generalize y.val / 2 ^ k = v
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- There are `2 ^ n · 2 ^ k` pairs whose first difference is bit `k`: each `x` has `2 ^ k`
partners, the other half of its block of length `2 ^ (k + 1)`. -/
theorem sum_sum_ite_firstDiff {k : ℕ} (hk : k < n) :
    ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
      (if x.val / 2 ^ (k + 1) = y.val / 2 ^ (k + 1) ∧ x.val / 2 ^ k ≠ y.val / 2 ^ k then
        (1 : ℝ) else 0) = 2 ^ n * 2 ^ k := by
  simp_rw [ite_firstDiff_eq, sum_sub_distrib, sum_ite_div_eq (show k + 1 ≤ n by omega),
    sum_ite_div_eq hk.le, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
  push_cast
  ring

/-- **Step 1.** The hard distribution has total mass `1`: each depth has mass `1/n`. -/
theorem sum_hardProb (hn : 0 < n) : ∑ p, hardProb n p = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Fintype.sum_prod_type]
  simp_rw [hardProb_eq]
  calc ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n), ∑ k ∈ range n,
        (if x.val / 2 ^ (k + 1) = y.val / 2 ^ (k + 1) ∧ x.val / 2 ^ k ≠ y.val / 2 ^ k then
          (1 : ℝ) / (n * 2 ^ n * 2 ^ k) else 0)
      = ∑ k ∈ range n, ∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
          (if x.val / 2 ^ (k + 1) = y.val / 2 ^ (k + 1) ∧ x.val / 2 ^ k ≠ y.val / 2 ^ k then
            (1 : ℝ) / (n * 2 ^ n * 2 ^ k) else 0) := by
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun _ _ => by rw [sum_comm]
    _ = ∑ _k ∈ range n, (1 / n : ℝ) := by
        refine sum_congr rfl fun k hk => ?_
        have h' : (1 / n : ℝ) = 1 / (n * 2 ^ n * 2 ^ k) * (2 ^ n * 2 ^ k) := by field_simp
        rw [h', ← sum_sum_ite_firstDiff (mem_range.1 hk)]
        simp only [mul_sum, mul_boole]
    _ = 1 := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp

end Disc

open Disc

/-- **The hard distribution for greater-than** (`n ≥ 1`, `GREATER_THAN_PLAN.md` §2.2, step 1).
Pick the depth `d < n` of the first differing bit uniformly. Each pair `(x, y)` whose top `d`
bits agree and whose bits at depth `d` differ gets the weight `w_d = 2 ^ (d + 1) / (n · 4 ^ n)`,
and the diagonal gets `0`. -/
noncomputable def gtHardDist (n : ℕ) (hn : 0 < n) : FinDist (Fin (2 ^ n) × Fin (2 ^ n)) where
  prob := hardProb n
  nonneg _ := sum_nonneg fun _ _ => by
    split_ifs
    · exact div_nonneg (by positivity) (by positivity)
    · exact le_rfl
  sum_eq_one := sum_hardProb hn

theorem gtHardDist_prob (hn : 0 < n) (x y : Fin (2 ^ n)) :
    (gtHardDist n hn).prob (x, y) = ∑ d ∈ range n,
      if pre n d x = pre n d y ∧ pre n (d + 1) x ≠ pre n (d + 1) y then
        (2 : ℝ) ^ (d + 1) / (n * 4 ^ n) else 0 :=
  rfl

/-- The hard distribution vanishes on the diagonal. -/
@[simp] theorem gtHardDist_prob_self (hn : 0 < n) (x : Fin (2 ^ n)) :
    (gtHardDist n hn).prob (x, x) = 0 := by
  simp [gtHardDist_prob]

namespace Disc

/-- The signed count of the pairs in `A × B` whose first difference is bit `k`: `+1` if Alice's
number is larger, `-1` otherwise. -/
noncomputable def levelBias (k : ℕ) (A B : Finset (Fin (2 ^ n))) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B,
    if x.val / 2 ^ (k + 1) = y.val / 2 ^ (k + 1) ∧ x.val / 2 ^ k ≠ y.val / 2 ^ k then
      sgn (decide (y < x)) else 0

/-- The bias of a rectangle is a weighted sum over levels: the pairs whose first difference is
bit `k` (depth `n - 1 - k`) have weight `1 / (n 2^n 2^k)`. -/
theorem rectBias_eq (hn : 0 < n) (A B : Finset (Fin (2 ^ n))) :
    rectBias (greaterThan n) (gtHardDist n hn) A B =
      ∑ k ∈ range n, levelBias k A B / (n * 2 ^ n * 2 ^ k) := by
  have hprob : ∀ x y, (gtHardDist n hn).prob (x, y) = hardProb n (x, y) := fun _ _ => rfl
  simp only [rectBias, greaterThan_value, hprob, hardProb_eq, sum_mul, levelBias, sum_div]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

/-- On a pair whose first difference is bit `k`, Alice's number is larger iff her bit `k` is
`1`, so `2 · sgn (y < x) = sgnBit k x - sgnBit k y`. Both sides vanish when `x` and `y` lie in
different blocks of length `2 ^ (k + 1)`, and the right side vanishes when they lie in a common
half. -/
theorem two_mul_ite_sgn (k : ℕ) (x y : Fin (2 ^ n)) :
    2 * (if x.val / 2 ^ (k + 1) = y.val / 2 ^ (k + 1) ∧ x.val / 2 ^ k ≠ y.val / 2 ^ k then
        sgn (decide (y < x)) else 0) =
      if x.val / 2 ^ (k + 1) = y.val / 2 ^ (k + 1) then sgnBit k x - sgnBit k y else 0 := by
  simp only [sgnBit, div_two_pow_succ]
  rcases lt_or_ge y x with h | h
  · have h' : y.val / 2 ^ k ≤ x.val / 2 ^ k := Nat.div_le_div_right (Fin.lt_def.1 h).le
    rw [decide_eq_true h]
    generalize x.val / 2 ^ k = u at h' ⊢
    generalize y.val / 2 ^ k = v at h' ⊢
    have hu := Nat.mod_two_eq_zero_or_one u
    have hv := Nat.mod_two_eq_zero_or_one v
    split_ifs <;> rcases hu with hu | hu <;> rcases hv with hv | hv <;>
      first | (norm_num [hu, hv, sgn]; done) | (exfalso; omega)
  · have h' : x.val / 2 ^ k ≤ y.val / 2 ^ k := Nat.div_le_div_right (Fin.le_def.1 h)
    rw [decide_eq_false (not_lt.2 h)]
    generalize x.val / 2 ^ k = u at h' ⊢
    generalize y.val / 2 ^ k = v at h' ⊢
    have hu := Nat.mod_two_eq_zero_or_one u
    have hv := Nat.mod_two_eq_zero_or_one v
    split_ifs <;> rcases hu with hu | hu <;> rcases hv with hv | hv <;>
      first | (norm_num [hu, hv, sgn]; done) | (exfalso; omega)

/-- **The bias identity at level `k`** (`GREATER_THAN_PLAN.md` §2.2, step 2). With `S = |A_q|`
the count of a block of length `2 ^ (k + 1)` and `Δ` the difference between the counts of its
upper and lower halves, `2 · levelBias k A B = ∑_q (Δ_A S_B - S_A Δ_B)`. -/
theorem two_mul_levelBias (k : ℕ) (A B : Finset (Fin (2 ^ n))) :
    2 * levelBias k A B = ∑ q ∈ range (2 ^ n),
      (blockSum (k + 1) A (sgnBit k) q * blockSum (k + 1) B 1 q -
        blockSum (k + 1) A 1 q * blockSum (k + 1) B (sgnBit k) q) := by
  rw [sum_sub_distrib, ← sum_sum_ite_div_eq, ← sum_sum_ite_div_eq, ← sum_sub_distrib,
    levelBias, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [two_mul_ite_sgn]
  split_ifs <;> simp

/-- AM–GM: `2 |a| |b| ≤ t a² + b² / t` for `t > 0`. -/
theorem two_mul_abs_mul_abs_le {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    2 * (|a| * |b|) ≤ t * a ^ 2 + b ^ 2 / t := by
  have key : t * a ^ 2 + b ^ 2 / t - 2 * (|a| * |b|) = (t * |a| - |b|) ^ 2 / t := by
    field_simp
    rw [← sq_abs a, ← sq_abs b]
    ring
  have : 0 ≤ (t * |a| - |b|) ^ 2 / t := by positivity
  linarith

/-- AM–GM summed over blocks. -/
theorem two_mul_abs_sum_le (s : Finset ℕ) (a b c e : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    2 * |∑ q ∈ s, (a q * b q - c q * e q)| ≤
      t * (∑ q ∈ s, a q ^ 2 + ∑ q ∈ s, e q ^ 2) + (∑ q ∈ s, c q ^ 2 + ∑ q ∈ s, b q ^ 2) / t := by
  calc 2 * |∑ q ∈ s, (a q * b q - c q * e q)| ≤ 2 * ∑ q ∈ s, |a q * b q - c q * e q| := by
        gcongr
        exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ s, (t * a q ^ 2 + b q ^ 2 / t + (t * e q ^ 2 + c q ^ 2 / t)) := by
        rw [mul_sum]
        refine sum_le_sum fun q _ => ?_
        have h1 := two_mul_abs_mul_abs_le ht (a q) (b q)
        have h2 := two_mul_abs_mul_abs_le ht (e q) (c q)
        have h3 : |a q * b q - c q * e q| ≤ |a q| * |b q| + |e q| * |c q| := by
          calc |a q * b q - c q * e q| ≤ |a q * b q| + |c q * e q| := abs_sub _ _
            _ = |a q| * |b q| + |e q| * |c q| := by rw [abs_mul, abs_mul, mul_comm |c q|]
        linarith
    _ = t * (∑ q ∈ s, a q ^ 2 + ∑ q ∈ s, e q ^ 2) + (∑ q ∈ s, c q ^ 2 + ∑ q ∈ s, b q ^ 2) / t := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_div]
        ring

/-- **The bias at level `k`.** For every `t > 0`, `4 |levelBias k A B|` is at most `t` times the
squared martingale increments of `A` and `B` at level `k`, plus `1/t` times their squared
block counts. -/
theorem four_mul_abs_levelBias_le (k : ℕ) (A B : Finset (Fin (2 ^ n))) {t : ℝ} (ht : 0 < t) :
    4 * |levelBias k A B| ≤
      t * (∑ q ∈ range (2 ^ n), blockSum (k + 1) A (sgnBit k) q ^ 2 +
          ∑ q ∈ range (2 ^ n), blockSum (k + 1) B (sgnBit k) q ^ 2) +
        (pairCount (k + 1) A + pairCount (k + 1) B) / t := by
  rw [← sum_blockSum_one_sq, ← sum_blockSum_one_sq]
  have h := two_mul_abs_sum_le (range (2 ^ n)) (blockSum (k + 1) A (sgnBit k))
    (blockSum (k + 1) B 1) (blockSum (k + 1) A 1) (blockSum (k + 1) B (sgnBit k)) ht
  rw [← two_mul_levelBias, abs_mul, abs_two] at h
  linarith

/-- **The bias bound with a free parameter.** For every `t > 0`, every rectangle has bias at
most `t / n + 1 / t` under the hard distribution. -/
theorem abs_rectBias_le (hn : 0 < n) (A B : Finset (Fin (2 ^ n))) {t : ℝ} (ht : 0 < t) :
    |rectBias (greaterThan n) (gtHardDist n hn) A B| ≤ t / n + 1 / t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set DA : ℕ → ℝ := fun k => ∑ q ∈ range (2 ^ n), blockSum (k + 1) A (sgnBit k) q ^ 2 with hDA
  set DB : ℕ → ℝ := fun k => ∑ q ∈ range (2 ^ n), blockSum (k + 1) B (sgnBit k) q ^ 2 with hDB
  have hA : ∑ k ∈ range n, DA k / 2 ^ (k + 1) ≤ 2 ^ n := sum_sqFun_le A
  have hB : ∑ k ∈ range n, DB k / 2 ^ (k + 1) ≤ 2 ^ n := sum_sqFun_le B
  have hlevel : ∀ k ∈ range n, |levelBias k A B / (n * 2 ^ n * 2 ^ k)| ≤
      t / (2 * n * 2 ^ n) * (DA k / 2 ^ (k + 1) + DB k / 2 ^ (k + 1)) + 1 / (n * t) := by
    intro k _
    have h4 := four_mul_abs_levelBias_le k A B ht
    have hQA := pairCount_le (k + 1) A
    have hQB := pairCount_le (k + 1) B
    have hpos : (0 : ℝ) < n * 2 ^ n * 2 ^ k := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have e : (t / (2 * n * 2 ^ n) * (DA k / 2 ^ (k + 1) + DB k / 2 ^ (k + 1)) + 1 / (n * t)) *
        (n * 2 ^ n * 2 ^ k) = t * (DA k + DB k) / 4 + 2 ^ n * 2 ^ k / t := by
      rw [pow_succ]
      field_simp
      ring
    rw [e]
    have hQ : (pairCount (k + 1) A + pairCount (k + 1) B) / t ≤ 4 * (2 ^ n * 2 ^ k) / t := by
      gcongr
      rw [pow_succ] at hQA hQB
      linarith
    have : 4 * (2 ^ n * 2 ^ k) / t = 4 * (2 ^ n * 2 ^ k / t) := by ring
    linarith
  calc |rectBias (greaterThan n) (gtHardDist n hn) A B|
      = |∑ k ∈ range n, levelBias k A B / (n * 2 ^ n * 2 ^ k)| := by rw [rectBias_eq]
    _ ≤ ∑ k ∈ range n, |levelBias k A B / (n * 2 ^ n * 2 ^ k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range n,
          (t / (2 * n * 2 ^ n) * (DA k / 2 ^ (k + 1) + DB k / 2 ^ (k + 1)) + 1 / (n * t)) :=
        sum_le_sum hlevel
    _ = t / (2 * n * 2 ^ n) * (∑ k ∈ range n, DA k / 2 ^ (k + 1) +
          ∑ k ∈ range n, DB k / 2 ^ (k + 1)) + n * (1 / (n * t)) := by
        rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    _ ≤ t / (2 * n * 2 ^ n) * (2 ^ n + 2 ^ n) + n * (1 / (n * t)) := by gcongr
    _ = t / n + 1 / t := by
        field_simp
        ring

end Disc

/-- **The discrepancy of greater-than** (`GREATER_THAN_PLAN.md` §2.2, step 5). Under the hard
distribution every rectangle has bias at most `2 / √n`. -/
theorem gt_discBound (n : ℕ) (hn : 0 < n) :
    DiscBound (greaterThan n) (gtHardDist n hn) (2 / Real.sqrt n) := by
  intro A B
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h := abs_rectBias_le hn A B hs
  have e : Real.sqrt n / n + 1 / Real.sqrt n = 2 / Real.sqrt n := by
    rw [div_add_div _ _ (by positivity) hs.ne', div_eq_div_iff (by positivity) hs.ne', hsq]
    ring
  linarith

/-- **Greater-than is hard for public coins** (`GREATER_THAN_PLAN.md` §2.2, step 6). A
public-coin protocol of cost `c` and error `ε ≤ 1/2` satisfies `(1 - 2ε)² n ≤ 4 ^ (c + 1)`. -/
theorem gtPublicCoinLowerBound : GtPublicCoinLowerBound := by
  intro n c ε hε h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero]
    positivity
  · have hb := h.one_sub_two_mul_le (ν := gtHardDist n hn) (fun p _ => Set.mem_univ p)
      (gt_discBound n hn)
    have h0 : 0 ≤ 1 - 2 * ε := by linarith
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hsq : (1 - 2 * ε) ^ 2 ≤ (2 ^ c * (2 / Real.sqrt n)) ^ 2 := pow_le_pow_left₀ h0 hb 2
    have e : (2 ^ c * (2 / Real.sqrt n)) ^ 2 * n = 4 ^ (c + 1) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← pow_mul, mul_comm c 2, pow_mul,
        pow_succ]
      field_simp
      norm_num
      ring
    calc (1 - 2 * ε) ^ 2 * n ≤ (2 ^ c * (2 / Real.sqrt n)) ^ 2 * n := by gcongr
      _ = 4 ^ (c + 1) := e

end CommunicationComplexity.GreaterThan
