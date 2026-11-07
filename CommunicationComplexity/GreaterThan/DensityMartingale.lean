import CommunicationComplexity.Bounds.Discrepancy

/-!
# Density martingales on `n`-bit numbers

This file is the square-function half of the discrepancy bound for greater-than
(`GREATER_THAN_PLAN.md` §2.2, steps 3 and 4). Numbers `x < 2 ^ n` are leaves of the complete
binary tree of depth `n`, and the block of length `2 ^ j` containing `x` is the subtree of the
node `⌊x / 2 ^ j⌋`, at depth `n - j`. For a set `A` of leaves, the density of `A` in that block
is `α(q) = |{x ∈ A : ⌊x / 2 ^ j⌋ = q}| / 2 ^ j`. Along a root-to-leaf path the densities form a
martingale (the Doob martingale of the indicator of `A`), and its increments are the halved
differences of the densities of the two children.

We clear the denominators and work with counts.

* `blockSum j A f q = ∑_{x ∈ A, ⌊x / 2^j⌋ = q} f x`. With `f = 1` this is the count
  `|A_{d,q}| = 2 ^ (n - d) α_d(q)` of `A` in the block of the node `q` at depth `d = n - j`.
  With `f = sgnBit k`, the sign of bit `k`, and `j = k + 1`, it is the difference between the
  counts in the two children, `2 ^ (k + 1) a_d(q)` for the martingale increment `a_d(q)` of the
  plan, at depth `d = n - 1 - k`.
* `pairCount j A`: the number of ordered pairs of elements of `A` in a common block of length
  `2 ^ j`, i.e. `∑_q |A_{n-j,q}|²`. It replaces the sums of squared densities of the plan:
  `pairCount j A = 4 ^ j ∑_q α_{n-j}(q)²`.
* `sum_sum_ite_div_eq`: the double sum of `f x g y` over the pairs in a common block regroups
  block by block into `∑_q (blockSum j A f q) (blockSum j B g q)`.
* `sum_blockSum_sgnBit_sq`: `∑_q (blockSum (k + 1) A (sgnBit k) q)² =
  2 pairCount k A - pairCount (k + 1) A`. This is the parallelogram identity
  `(u - v)² = 2 (u² + v²) - (u + v)²` of the plan, summed over the blocks and written with pair
  counts: two elements of a common block have equal bits `k` iff they lie in a common half.
* `sum_sqFun_le`: **the square function.** Telescoping over `k < n`,
  `∑_{k<n} 2^{-(k+1)} ∑_q (blockSum (k + 1) A (sgnBit k) q)² = pairCount 0 A - 2^{-n}
  pairCount n A ≤ 2 ^ n`. In the plan's normalization this is `∑_{d<n} 2^{-d} ∑_p a_d(p)² ≤ 1`.
* `pairCount_le`: a block of length `2 ^ j` has at most `2 ^ j` elements, so
  `pairCount j A ≤ 2 ^ n · 2 ^ j`; `sum_ite_div_eq` counts a block exactly.
-/

namespace CommunicationComplexity.GreaterThan.Disc

open CommunicationComplexity Finset

variable {n : ℕ}

theorem div_two_pow_succ (a k : ℕ) : a / 2 ^ (k + 1) = a / 2 ^ k / 2 := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

/-- The sign `±1` of bit `k` of `x`, counted from the least significant bit: `+1` if the bit is
`1`. -/
def sgnBit (k : ℕ) (x : Fin (2 ^ n)) : ℝ :=
  sgn (decide (x.val / 2 ^ k % 2 = 1))

/-- The sum of `f` over the elements of `A` in the `q`-th block of length `2 ^ j`, i.e. over
`{x ∈ A : ⌊x / 2 ^ j⌋ = q}`. -/
noncomputable def blockSum (j : ℕ) (A : Finset (Fin (2 ^ n))) (f : Fin (2 ^ n) → ℝ) (q : ℕ) :
    ℝ :=
  ∑ x ∈ A with x.val / 2 ^ j = q, f x

/-- The number of ordered pairs of elements of `A` in a common block of length `2 ^ j`. -/
noncomputable def pairCount (j : ℕ) (A : Finset (Fin (2 ^ n))) : ℝ :=
  ∑ x ∈ A, ∑ x' ∈ A, if x.val / 2 ^ j = x'.val / 2 ^ j then 1 else 0

theorem pairCount_nonneg (j : ℕ) (A : Finset (Fin (2 ^ n))) : 0 ≤ pairCount j A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- A block of length `2 ^ j` has at most `2 ^ j` elements: `x ↦ x mod 2 ^ j` is injective on
it. -/
theorem card_filter_div_le (j c : ℕ) (A : Finset (Fin (2 ^ n))) :
    #{x ∈ A | c = x.val / 2 ^ j} ≤ 2 ^ j := by
  calc #{x ∈ A | c = x.val / 2 ^ j} ≤ #(range (2 ^ j)) := by
        refine card_le_card_of_injOn (fun x => x.val % 2 ^ j) (fun x _ => ?_)
          (fun x hx x' hx' h => ?_)
        · simpa using Nat.mod_lt x.val (by positivity : 0 < 2 ^ j)
        · simp only [coe_filter, Set.mem_ofPred_eq] at hx hx' h
          apply Fin.ext
          rw [← Nat.div_add_mod x.val (2 ^ j), ← Nat.div_add_mod x'.val (2 ^ j), ← hx.2,
            ← hx'.2, h]
    _ = 2 ^ j := card_range _

/-- A block of length `2 ^ j ≤ 2 ^ n` has exactly `2 ^ j` elements. -/
theorem sum_ite_div_eq {j : ℕ} (hj : j ≤ n) (x : Fin (2 ^ n)) :
    ∑ y : Fin (2 ^ n), (if x.val / 2 ^ j = y.val / 2 ^ j then (1 : ℝ) else 0) = 2 ^ j := by
  have hpos : 0 < 2 ^ j := by positivity
  set m := x.val / 2 ^ j with hm
  have hlt : m < 2 ^ (n - j) := by
    rw [hm, Nat.div_lt_iff_lt_mul hpos, ← pow_add, Nat.sub_add_cancel hj]
    exact x.isLt
  have hle : m * 2 ^ j + 2 ^ j ≤ 2 ^ n := by
    calc m * 2 ^ j + 2 ^ j = (m + 1) * 2 ^ j := by ring
      _ ≤ 2 ^ (n - j) * 2 ^ j := Nat.mul_le_mul_right _ hlt
      _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hfilter : {v ∈ range (2 ^ n) | m = v / 2 ^ j} = Ico (m * 2 ^ j) (m * 2 ^ j + 2 ^ j) := by
    ext v
    simp only [mem_filter, mem_range, mem_Ico, eq_comm (a := m), Nat.div_eq_iff hpos]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun v => if m = v / 2 ^ j then (1 : ℝ) else 0), sum_boole,
    hfilter, Nat.card_Ico]
  norm_num

/-- `pairCount j A ≤ |A| · 2 ^ j ≤ 2 ^ n · 2 ^ j`. -/
theorem pairCount_le (j : ℕ) (A : Finset (Fin (2 ^ n))) : pairCount j A ≤ 2 ^ n * 2 ^ j := by
  calc pairCount j A = ∑ x ∈ A, (#{x' ∈ A | x.val / 2 ^ j = x'.val / 2 ^ j} : ℝ) := by
        simp only [pairCount, sum_boole]
    _ ≤ ∑ _x ∈ A, (2 ^ j : ℝ) := by
        refine sum_le_sum fun x _ => ?_
        exact_mod_cast card_filter_div_le j (x.val / 2 ^ j) A
    _ = #A * 2 ^ j := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ n * 2 ^ j := by
        gcongr
        have := card_le_univ A
        rw [Fintype.card_fin] at this
        exact_mod_cast this

/-- **Regrouping by blocks.** The sum of `f x g y` over the pairs `(x, y) ∈ A × B` in a common
block of length `2 ^ j` is `∑_q (blockSum j A f q) (blockSum j B g q)`. -/
theorem sum_sum_ite_div_eq (j : ℕ) (A B : Finset (Fin (2 ^ n))) (f g : Fin (2 ^ n) → ℝ) :
    ∑ x ∈ A, ∑ y ∈ B, (if x.val / 2 ^ j = y.val / 2 ^ j then f x * g y else 0) =
      ∑ q ∈ range (2 ^ n), blockSum j A f q * blockSum j B g q := by
  have hmaps : ∀ x ∈ A, x.val / 2 ^ j ∈ range (2 ^ n) := fun x _ =>
    mem_range.2 (lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)
  calc ∑ x ∈ A, ∑ y ∈ B, (if x.val / 2 ^ j = y.val / 2 ^ j then f x * g y else 0)
      = ∑ x ∈ A, f x * blockSum j B g (x.val / 2 ^ j) := by
        refine sum_congr rfl fun x _ => ?_
        rw [blockSum, sum_filter, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        by_cases h : x.val / 2 ^ j = y.val / 2 ^ j
        · simp [h]
        · simp [h, Ne.symm h]
    _ = ∑ q ∈ range (2 ^ n), ∑ x ∈ A with x.val / 2 ^ j = q,
          f x * blockSum j B g (x.val / 2 ^ j) :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ q ∈ range (2 ^ n), blockSum j A f q * blockSum j B g q := by
        refine sum_congr rfl fun q _ => ?_
        rw [blockSum, sum_mul]
        refine sum_congr rfl fun x hx => ?_
        rw [(mem_filter.1 hx).2]

/-- The block counts: `∑_q |A_q|² = pairCount j A`. -/
theorem sum_blockSum_one_sq (j : ℕ) (A : Finset (Fin (2 ^ n))) :
    ∑ q ∈ range (2 ^ n), blockSum j A 1 q ^ 2 = pairCount j A := by
  simp_rw [sq, ← sum_sum_ite_div_eq, pairCount, Pi.one_apply, mul_one]

/-- Two elements of a common block of length `2 ^ (k + 1)` have equal bits `k` iff they lie in
a common block of length `2 ^ k`. -/
theorem ite_sgnBit_mul (k : ℕ) (x x' : Fin (2 ^ n)) :
    (if x.val / 2 ^ (k + 1) = x'.val / 2 ^ (k + 1) then sgnBit k x * sgnBit k x' else 0) =
      2 * (if x.val / 2 ^ k = x'.val / 2 ^ k then 1 else 0) -
        (if x.val / 2 ^ (k + 1) = x'.val / 2 ^ (k + 1) then 1 else 0) := by
  simp only [sgnBit, div_two_pow_succ]
  generalize x.val / 2 ^ k = u
  generalize x'.val / 2 ^ k = v
  have hu := Nat.mod_two_eq_zero_or_one u
  have hv := Nat.mod_two_eq_zero_or_one v
  split_ifs with h1 h2 h2 <;> rcases hu with hu | hu <;> rcases hv with hv | hv <;>
    first | (norm_num [hu, hv, sgn]; done) | (exfalso; omega)

/-- **The parallelogram identity, summed over blocks.** The squared martingale increments at
level `k` are `2 pairCount k A - pairCount (k + 1) A`. -/
theorem sum_blockSum_sgnBit_sq (k : ℕ) (A : Finset (Fin (2 ^ n))) :
    ∑ q ∈ range (2 ^ n), blockSum (k + 1) A (sgnBit k) q ^ 2 =
      2 * pairCount k A - pairCount (k + 1) A := by
  simp_rw [sq, ← sum_sum_ite_div_eq, ite_sgnBit_mul, pairCount, mul_sum, ← sum_sub_distrib]

/-- **The square function.** The squared martingale increments of `A`, weighted by `2^{-(k+1)}`
at level `k` (depth `n - 1 - k`), sum to at most `2 ^ n`. Dividing by `2 ^ n`, this is
`∑_{d<n} 2^{-d} ∑_p a_d(p)² ≤ 1` (`GREATER_THAN_PLAN.md` §2.2, step 4). -/
theorem sum_sqFun_le (A : Finset (Fin (2 ^ n))) :
    ∑ k ∈ range n, (∑ q ∈ range (2 ^ n), blockSum (k + 1) A (sgnBit k) q ^ 2) / 2 ^ (k + 1) ≤
      2 ^ n := by
  have hterm : ∀ k, (∑ q ∈ range (2 ^ n), blockSum (k + 1) A (sgnBit k) q ^ 2) / 2 ^ (k + 1) =
      pairCount k A / 2 ^ k - pairCount (k + 1) A / 2 ^ (k + 1) := by
    intro k
    rw [sum_blockSum_sgnBit_sq, pow_succ]
    field_simp
  simp_rw [hterm]
  rw [sum_range_sub' (fun k => pairCount k A / 2 ^ k)]
  have h0 := pairCount_le 0 A
  have hn := pairCount_nonneg n A
  simp only [pow_zero, div_one, mul_one] at h0 ⊢
  have : 0 ≤ pairCount n A / 2 ^ n := by positivity
  linarith

end CommunicationComplexity.GreaterThan.Disc
