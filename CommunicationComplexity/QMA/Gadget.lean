import CommunicationComplexity.QMA.Correlation
import CommunicationComplexity.NOF.PatternTensor
import CommunicationComplexity.SBP.Basic

/-!
# Lifting with a balanced Walsh gadget

Alice has 4b bits per block. Bob has a subset of the same coordinates
and one extra bit. The output is the parity on that subset, XOR the
extra bit. Distinct Alice rows are orthogonal, and each row is balanced.
-/

namespace CommunicationComplexity.QMA
open Finset NOF NOF.Walsh SBP
open scoped BigOperators
noncomputable section

abbrev Left (b : ℕ) := Bits (Fin (4 * b))
abbrev Right (b : ℕ) := Finset (Fin (4 * b)) × Bool

variable {L b : ℕ}

/-- The sign is the Walsh character times Bob's independent sign. -/
def gadget (x : Left b) (y : Right b) : Bool := decide (chi y.1 x * sg y.2 = -1)

theorem gadget_sign (x : Left b) (y : Right b) :
    sg (gadget x y) = chi y.1 x * sg y.2 := by
  have h : |chi y.1 x * sg y.2| = 1 := by rw [abs_mul, abs_chi, abs_sg, one_mul]
  unfold gadget
  rcases eq_or_eq_neg_of_abs_eq (h.trans abs_one.symm) with he|he <;> rw [he] <;> norm_num [sg]

private theorem balanced (x : Left b) : (𝔼 y, sg (gadget x y)) = 0 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
  simp only [gadget_sign, Fintype.sum_bool]
  simp [sg]

private theorem orthogonal (x x' : Left b) :
    (𝔼 y, sg (gadget x y) * sg (gadget x' y)) = if x = x' then 1 else 0 := by
  have he (y : Right b) : sg (gadget x y) * sg (gadget x' y) = chi y.1 x * chi y.1 x' := by
    rw [gadget_sign, gadget_sign, mul_mul_mul_comm, sg_mul_self, mul_one]
  simp only [he]
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum,
    sum_chi_mul_chi, Right, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
  split <;> push_cast <;> field_simp
  simp

def input (x : Fin L → Left b) (y : Fin L → Right b) : Bits (Fin L) :=
  fun i => gadget (x i) (y i)

def lift (b : ℕ) (f : Bits (Fin L) → Bool) (x : Fin L → Left b) (y : Fin L → Right b) :=
  f (input x y)

def kernel (S : Finset (Fin L)) (x : Fin L → Left b) (y : Fin L → Right b) : ℝ :=
  chi S (input x y)

private theorem exp_prod {Z : Type} [Fintype Z] [Nonempty Z]
    (S : Finset (Fin L)) (f : Fin L → Z → ℝ) :
    (𝔼 y : Fin L → Z, ∏ i ∈ S, f i (y i)) = ∏ i ∈ S, 𝔼 t, f i t := by
  have h := GIP.expect_pi_prod (fun i t => if i ∈ S then f i t else 1)
  have h' (i) : (𝔼 t, if i ∈ S then f i t else 1) = if i ∈ S then (𝔼 t, f i t) else 1 := by
    by_cases hi : i ∈ S <;> simp [hi]
  simp only [h', prod_ite_mem, univ_inter] at h
  exact h

theorem kernel_overlap (S : Finset (Fin L)) (x x' : Fin L → Left b) :
    overlap (kernel S) x x' = ∏ i ∈ S, if x i = x' i then (1 : ℝ) else 0 := by
  simp only [overlap, kernel, chi_eq_prod_sg, input, ← prod_mul_distrib]
  rw [exp_prod S (fun i y => sg (gadget (x i) y) * sg (gadget (x' i) y))]
  simp only [orthogonal]

theorem kernel_decay {A : (Fin L → Left b) → (Fin L → Right b) → ℝ} {R : ℝ}
    (h : Factors (fun x y => (A x y : ℂ)) R) (S : Finset (Fin L)) :
    |𝔼 y, 𝔼 x, kernel S x y * A x y| ≤ R / ((2 : ℝ) ^ (2 * b)) ^ S.card := by
  refine correlation_bound (by positivity) h _ (fun x x' => ?_) (fun x => ?_)
  · rw [kernel_overlap]
    exact prod_nonneg fun i _ => by split <;> norm_num
  simp only [kernel_overlap]
  rw [exp_prod S (fun i u => if x i = u then (1 : ℝ) else 0)]
  have he (i) : (𝔼 u, if x i = u then (1 : ℝ) else 0) = 1 / (2 : ℝ) ^ (4 * b) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [Left, Bits]
  simp only [he, prod_const, div_pow, one_pow]
  rw [← pow_mul, ← pow_mul, ← pow_mul, show 4 * b * S.card = 2 * b * (S.card * 2) by ring]

/-- The full likelihood of a fixed gadget output, at a uniform pair of inputs. -/
def density (z : Bits (Fin L)) (x : Fin L → Left b) (y : Fin L → Right b) : ℝ :=
  if input x y = z then 2 ^ L else 0

theorem density_mean (z : Bits (Fin L)) (x : Fin L → Left b) : (𝔼 y, density z x y) = 1 := by
  have he (y : Fin L → Right b) : density z x y = ∏ i, (1 + sg (gadget (x i) (y i)) * sg (z i)) := by
    rw [prod_one_add, powerset_univ]
    simp only [prod_mul_distrib, ← chi_eq_prod_sg]
    exact (sum_chi_mul_chi (input x y) z).symm
  simp only [he]
  rw [GIP.expect_pi_prod (fun i u => 1 + sg (gadget (x i) u) * sg (z i))]
  simp only [expect_add_distrib, Fintype.expect_const, ← expect_mul, balanced, zero_mul,
    add_zero, prod_const_one]

def coeff (A : (Fin L → Left b) → (Fin L → Right b) → ℝ) (S : Finset (Fin L)) :=
  𝔼 y, 𝔼 x, kernel S x y * A x y

/-- Fiber averaging preserves all four bounds on the scaled trace. -/
theorem fiber_gap {a k : ℕ} {A : (Fin L → Left b) → (Fin L → Right b) → ℝ}
    {f : Bits (Fin L) → Bool} (h : ∀ x y, TraceGap a k (lift b f x y) (A x y)) (z : Bits (Fin L)) :
    TraceGap a k (f z) (∑ S, coeff A S * chi S z) := by
  have he : (∑ S, coeff A S * chi S z) = 𝔼 x, 𝔼 y, density z x y * A x y := by
    rw [expect_comm]
    have hr (x : Fin L → Left b) (y : Fin L → Right b) :
        density z x y * A x y = ∑ S, kernel S x y * A x y * chi S z := by
      rw [density, ← sum_chi_mul_chi, sum_mul]
      exact sum_congr rfl fun S _ => by unfold kernel; ring
    simp only [hr, expect_sum_comm, ← expect_mul, coeff]
  rw [he]
  have bound (x : Fin L → Left b) (l u : ℝ)
      (hb : ∀ y, input x y = z → l ≤ A x y ∧ A x y ≤ u) :
      l ≤ (𝔼 y, density z x y * A x y) ∧ (𝔼 y, density z x y * A x y) ≤ u := by
    have hp (y : Fin L → Right b) :
        density z x y * l ≤ density z x y * A x y ∧ density z x y * A x y ≤ density z x y * u := by
      unfold density
      split
      next hxy => exact ⟨mul_le_mul_of_nonneg_left (hb _ hxy).1 (by positivity),
        mul_le_mul_of_nonneg_left (hb _ hxy).2 (by positivity)⟩
      · simp
    have hl := expect_le_expect (s := univ) fun y _ => (hp y).1
    have hu := expect_le_expect (s := univ) fun y _ => (hp y).2
    rw [← expect_mul, density_mean, one_mul] at hl
    rw [← expect_mul _ (fun y => density z x y) u, density_mean, one_mul] at hu
    exact ⟨hl, hu⟩
  have hb (x) := bound x 0 (2 ^ a * 3 ^ k) (fun y _ => ⟨(h x y).1, (h x y).2.1⟩)
  refine ⟨expect_nonneg fun x _ => (hb x).1, expect_le univ_nonempty fun x _ => (hb x).2,
    fun hz => le_expect univ_nonempty fun x _ => ?_, fun hz => expect_le univ_nonempty fun x _ => ?_⟩
  · exact (bound x _ _ fun y hy => ⟨(h x y).2.2.1 (by rw [lift, hy, hz]), (h x y).2.1⟩).1
  · exact (bound x _ _ fun y hy => ⟨(h x y).1, (h x y).2.2.2 (by rw [lift, hy, hz])⟩).2

end
end CommunicationComplexity.QMA
