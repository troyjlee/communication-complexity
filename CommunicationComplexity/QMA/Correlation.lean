import CommunicationComplexity.QMA.Trace
import CommunicationComplexity.NOF.GIP

/-!
# Correlation against a kernel with small row overlaps

For K with nonnegative row correlations and average row correlation 1/t²,
a matrix of factorization norm at most R has correlation at most R/t.
Only the row averages matter, so repeated rows are allowed.
-/

namespace CommunicationComplexity.QMA

open Finset
open scoped BigOperators
noncomputable section

variable {X Y : Type} {A : X → Y → ℝ} {R : ℝ}

private theorem real_vectors (h : Factors (fun x y => (A x y : ℂ)) R) :
    ∃ (I : Type) (_ : Fintype I) (u : X → I → ℝ) (v : Y → I → ℝ),
      (∀ x, ∑ j, u x j ^ 2 ≤ R) ∧ (∀ y, ∑ j, v y j ^ 2 ≤ R) ∧
      ∀ x y, A x y = ∑ i, u x i * v y i := by
  obtain ⟨J, t, u, v, hu, hv, he⟩ := h
  refine ⟨J ⊕ J, inferInstance, fun x => Sum.elim (fun i => (u x i).re) (fun i => (u x i).im),
    fun y => Sum.elim (fun i => (v y i).re) (fun i => -(v y i).im),
    fun x => ?_, fun y => ?_, fun x y => ?_⟩
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, energy,
      Complex.sq_norm, Complex.normSq_apply, sum_add_distrib, ← sq] using hu x
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, energy, neg_sq,
      Complex.sq_norm, Complex.normSq_apply, sum_add_distrib, ← sq] using hv y
  · have hr := congrArg Complex.re (he x y)
    simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, mul_neg, sum_neg_distrib, sum_sub_distrib, sub_eq_add_neg,
      sum_add_distrib] using hr

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {I : Type} [Fintype I]

def overlap (K : X → Y → ℝ) (x x' : X) : ℝ := 𝔼 y, K x y * K x' y

omit [Nonempty X] [Nonempty Y] in
private theorem average_sq (K : X → Y → ℝ) (u : X → I → ℝ) :
    (𝔼 y, ∑ j, (𝔼 x, K x y * u x j) ^ 2) =
      𝔼 x, 𝔼 x', overlap K x x' * ∑ j, u x j * u x' j := by
  simp only [sq, Finset.expect_mul, Finset.mul_expect, Finset.mul_sum]
  simp only [expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun x' _ => ?_
  rw [overlap, expect_mul]
  exact expect_congr rfl fun y _ => by ring

theorem correlation_bound {t : ℝ} (ht : 0 < t)
    (h : Factors (fun x y => (A x y : ℂ)) R) (K : X → Y → ℝ)
    (hp : ∀ x x', 0 ≤ overlap K x x')
    (hm : ∀ x, (𝔼 x', overlap K x x') = 1 / t ^ 2) :
    |𝔼 y, 𝔼 x, K x y * A x y| ≤ R / t := by
  obtain ⟨J, tj, u, v, hu, hv, he⟩ := real_vectors h
  let w (y : Y) (i : J) := 𝔼 x, K x y * u x i
  have hdot (x x') : ∑ j, u x j * u x' j ≤ R := by
    have hl : ∑ j, 2 * (u x j * u x' j) ≤ ∑ j, (u x j ^ 2 + u x' j ^ 2) :=
      sum_le_sum fun j _ => by nlinarith [sq_nonneg (u x j - u x' j)]
    rw [← Finset.mul_sum, sum_add_distrib] at hl
    linarith [hu x, hu x']
  have hh : (𝔼 y, ∑ j, w y j ^ 2) ≤ 1 / t ^ 2 * R := by
    unfold w
    rw [average_sq]
    refine expect_le univ_nonempty fun x _ => ?_
    rw [← hm x, expect_mul]
    exact expect_le_expect fun x' _ => mul_le_mul_of_nonneg_left (hdot x x') (hp x x')
  have hcorr (y) : (𝔼 x, K x y * A x y) = ∑ j, w y j * v y j := by
    simp only [he, Finset.mul_sum, expect_sum_comm, w, expect_mul, mul_assoc]
  have point (y) (s : ℝ) (hs : s ^ 2 = 1) :
      2 * t * s * (𝔼 x, K x y * A x y) ≤ t ^ 2 * (∑ j, w y j ^ 2) + R := by
    rw [hcorr]
    refine le_trans ?_ (add_le_add le_rfl (hv y))
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have hsq := sq_nonneg (t * w y j - s * v y j)
    rw [sub_sq, mul_pow s, hs] at hsq
    linarith
  have bound (s : ℝ) (hs : s ^ 2 = 1) :
      s * (𝔼 y, 𝔼 x, K x y * A x y) ≤ R / t := by
    have h₁ := expect_le_expect (s := univ) fun y _ => point y s hs
    rw [← mul_expect, expect_add_distrib, ← mul_expect, Fintype.expect_const] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hh (sq_nonneg t)
    rw [← mul_assoc, mul_one_div, div_self (by positivity), one_mul] at h₂
    rw [le_div_iff₀ ht]
    linarith
  exact abs_le.mpr ⟨by linarith [bound (-1) (by norm_num)], by simpa using bound 1 (by norm_num)⟩

end
end CommunicationComplexity.QMA
