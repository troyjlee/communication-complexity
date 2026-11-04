import CommunicationComplexity.Bounds.Discrepancy
import CommunicationComplexity.Examples.RandomizedEquality
import CommunicationComplexity.Probability.Uniform
import Mathlib.Algebra.Order.Chebyshev

/-!
# Inner product mod 2

`innerProduct m` asks whether `⟨x, y⟩ = ∑ᵢ xᵢ yᵢ` is `1` mod 2, for `x, y ∈ {0,1}^m`.

* `sum_sgn_mul_sgn`: the sign rows `x ↦ sgn ⟨x, y⟩` are orthogonal. The inner product of rows
  `y` and `y'` is `2^m` if `y = y'` and `0` otherwise, by `two_mul_card_dot_eq`.
* `lindsey`: **Lindsey's lemma.** On every rectangle `A × B`,
  `(∑_{x ∈ A, y ∈ B} sgn ⟨x, y⟩)^2 ≤ |A| |B| 2^m`, by Cauchy–Schwarz over `x` and orthogonality.
* `innerProduct_discBound`: under the uniform distribution every rectangle has bias at most
  `√(2^{-m})`.
* `innerProduct_publicCoin_lowerBound`: a public-coin protocol of cost `c` and error `ε ≤ 1/2`
  satisfies `(1 - 2ε)^2 · 2^m ≤ 4^c`. For `ε < 1/2` this reads `c ≥ m/2 + log₂(1 - 2ε)`. At
  `ε = 1/2` it says nothing, as it should: a fair coin has error `1/2` at cost `0`. Randomness
  does not help much: the deterministic cost is at most `m + 1`.
-/

namespace CommunicationComplexity.Examples

open CommunicationComplexity

variable {m : ℕ}

theorem dot_comm (x r : Fin m → Bool) : dot x r = dot r x := by
  unfold dot dotTerm
  exact Finset.sum_congr rfl fun j _ => by rw [Bool.and_comm]

/-- Inner product mod 2. -/
def innerProduct (m : ℕ) : Problem (Fin m → Bool) (Fin m → Bool) :=
  Problem.total fun x y => decide (dot x y = 1)

theorem sgn_mul_sgn_zmod (a b : ZMod 2) :
    sgn (decide (a = 1)) * sgn (decide (b = 1)) = if a = b then 1 else -1 := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;> simp [sgn, h01, h01.symm]

theorem card_bitstrings : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
  simp

/-- **Orthogonality** of the sign rows of the inner-product matrix. -/
theorem sum_sgn_mul_sgn (y y' : Fin m → Bool) :
    ∑ x, sgn (decide (dot x y = 1)) * sgn (decide (dot x y' = 1)) =
      if y = y' then (2 : ℝ) ^ m else 0 := by
  classical
  simp only [sgn_mul_sgn_zmod]
  split_ifs with hyy
  · subst hyy
    simp
  · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      mul_neg, mul_one]
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x : Fin m → Bool => dot x y = dot x y')
    rw [card_bitstrings] at hsum
    have htwo := two_mul_card_dot_eq hyy
    have e : (Finset.univ.filter fun x : Fin m → Bool => dot x y = dot x y') =
        Finset.univ.filter fun r => dot y r = dot y' r := by
      ext r
      simp [dot_comm r y, dot_comm r y']
    rw [e] at hsum ⊢
    have hc : ((Finset.univ.filter fun x : Fin m → Bool => ¬ dot x y = dot x y').card : ℝ) =
        (Finset.univ.filter fun r : Fin m → Bool => dot y r = dot y' r).card := by
      have : (Finset.univ.filter fun x : Fin m → Bool => ¬ dot x y = dot x y').card =
          (Finset.univ.filter fun r : Fin m → Bool => dot y r = dot y' r).card := by omega
      rw [this]
    rw [hc]
    ring

/-- **Lindsey's lemma.** The inner-product sign matrix has small sums on every rectangle. -/
theorem lindsey (A B : Finset (Fin m → Bool)) :
    (∑ x ∈ A, ∑ y ∈ B, sgn (decide (dot x y = 1))) ^ 2 ≤ A.card * B.card * 2 ^ m := by
  classical
  set S : (Fin m → Bool) → ℝ := fun x => ∑ y ∈ B, sgn (decide (dot x y = 1)) with hS
  have hrow : ∑ x, S x ^ 2 = B.card * 2 ^ m := by
    calc ∑ x, S x ^ 2
        = ∑ x, ∑ y ∈ B, ∑ y' ∈ B, sgn (decide (dot x y = 1)) * sgn (decide (dot x y' = 1)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hS, sq, Finset.sum_mul_sum]
      _ = ∑ y ∈ B, ∑ y' ∈ B, ∑ x, sgn (decide (dot x y = 1)) * sgn (decide (dot x y' = 1)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ y ∈ B, ∑ y' ∈ B, if y = y' then (2 : ℝ) ^ m else 0 := by
          simp only [sum_sgn_mul_sgn]
      _ = B.card * 2 ^ m := by
          simp [Finset.sum_ite_eq]
  calc (∑ x ∈ A, S x) ^ 2 ≤ A.card * ∑ x ∈ A, S x ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ A.card * ∑ x, S x ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          fun x _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = A.card * B.card * 2 ^ m := by rw [hrow]; ring

/-- Under the uniform distribution, every rectangle has inner-product bias at most `√(2^{-m})`. -/
theorem innerProduct_discBound (m : ℕ) :
    DiscBound (innerProduct m) (FinDist.unif _) (Real.sqrt (1 / 2 ^ m)) := by
  intro A B
  apply Real.abs_le_sqrt
  have hN : (0 : ℝ) < 2 ^ m := by positivity
  have hcard : (Fintype.card ((Fin m → Bool) × (Fin m → Bool)) : ℝ) = 2 ^ m * 2 ^ m := by
    simp
  have hbias : rectBias (innerProduct m) (FinDist.unif _) A B =
      (2 ^ m * 2 ^ m)⁻¹ * ∑ x ∈ A, ∑ y ∈ B, sgn (decide (dot x y = 1)) := by
    simp only [rectBias, FinDist.unif_prob, hcard, Finset.mul_sum]
    rfl
  have hA : (A.card : ℝ) ≤ 2 ^ m := by
    have := Finset.card_le_univ A
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hB : (B.card : ℝ) ≤ 2 ^ m := by
    have := Finset.card_le_univ B
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hL := lindsey A B
  rw [hbias, mul_pow]
  have hAB : (A.card : ℝ) * B.card * 2 ^ m ≤ 2 ^ m * 2 ^ m * 2 ^ m := by
    have := mul_le_mul hA hB (Nat.cast_nonneg _) hN.le
    nlinarith
  calc ((2 ^ m * 2 ^ m)⁻¹) ^ 2 * (∑ x ∈ A, ∑ y ∈ B, sgn (decide (dot x y = 1))) ^ 2
      ≤ ((2 ^ m * 2 ^ m)⁻¹) ^ 2 * (2 ^ m * 2 ^ m * 2 ^ m) :=
        mul_le_mul_of_nonneg_left (hL.trans hAB) (sq_nonneg _)
    _ = 1 / 2 ^ m := by
        field_simp

/-- **Inner product is hard for public coins.** A public-coin protocol of cost `c` and error
`ε ≤ 1/2` satisfies `(1 - 2ε)^2 · 2^m ≤ 4^c`. -/
theorem innerProduct_publicCoin_lowerBound {ε : ℝ} {c : ℕ}
    (h : HasPublicCoinProtocol (innerProduct m) ε c) (hε : ε ≤ 1 / 2) :
    (1 - 2 * ε) ^ 2 * 2 ^ m ≤ 4 ^ c := by
  have hb := h.one_sub_two_mul_le (ν := FinDist.unif _) (fun p _ => Set.mem_univ p)
    (innerProduct_discBound m)
  have h0 : 0 ≤ 1 - 2 * ε := by linarith
  have hN : (0 : ℝ) < 2 ^ m := by positivity
  have hsq : (1 - 2 * ε) ^ 2 ≤ (2 ^ c * Real.sqrt (1 / 2 ^ m)) ^ 2 :=
    pow_le_pow_left₀ h0 hb 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm c 2, pow_mul] at hsq
  norm_num at hsq
  calc (1 - 2 * ε) ^ 2 * 2 ^ m ≤ 4 ^ c / 2 ^ m * 2 ^ m := by
        gcongr
        rwa [div_eq_mul_inv]
    _ = 4 ^ c := by field_simp

end CommunicationComplexity.Examples
