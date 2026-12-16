import CommunicationComplexity.ArthurMerlin.IndexLift

/-!
# From small low-degree correlations to discrepancy

Remove the low Walsh coefficients from the signed distribution before applying
the pattern-tensor bound. Each removed term costs at most its absolute unnormalized
correlation in ℓ¹. This allows the small tail lost by conditioning on the row promise.
-/

namespace CommunicationComplexity.ArthurMerlin.IndexLift

open NOF NOF.Walsh

variable {l D M d : ℕ}

private theorem sum_chi_mul_zero {S T : Finset (Fin l)} (h : ¬ S ⊆ T) :
    ∑ z, chi S z * chi T z = 0 := by
  obtain ⟨i, hi, hj⟩ := Finset.not_subset.mp h
  have same (U : Finset (Fin l)) (hu : i ∉ U) (z : Fin l → Bool) :
      chi U (flipAt i z) = chi U z := by
    simp only [chi_eq_prod_sg]
    refine Finset.prod_congr rfl fun j hju => ?_
    have hne : j ≠ i := fun hji => hu (hji ▸ hju)
    simp [flipAt, Function.update_of_ne hne]
  have neg (z : Fin l → Bool) : chi S (flipAt i z) = -chi S z := by
    have hrest := same (S.erase i) (Finset.notMem_erase _ _) z
    simp only [chi_eq_prod_sg] at hrest ⊢
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, hrest]
    simp [flipAt, sg_not]
  have he := Fintype.sum_equiv (flipAt_involutive i).toPerm
    (fun z => chi S (flipAt i z) * chi T (flipAt i z)) (fun z => chi S z * chi T z)
    (fun _ => rfl)
  simp only [neg, same T hj, neg_mul, Finset.sum_neg_distrib] at he
  linarith

/-- Orthogonality of Walsh characters, summing over Boolean strings. -/
theorem sum_chi_mul_chi_inputs (S T : Finset (Fin l)) :
    ∑ z, chi S z * chi T z = if S = T then (2 : ℝ) ^ l else 0 := by
  split_ifs with h
  · subst T
    have hs (z : Fin l → Bool) : chi S z * chi S z = 1 := by
      rw [← sq, ← sq_abs, abs_chi, one_pow]
    simp [hs]
  · by_cases hst : S ⊆ T
    · simp_rw [mul_comm (chi S _)]
      exact sum_chi_mul_zero (fun hts => h (Finset.Subset.antisymm hst hts))
    · exact sum_chi_mul_zero hst

/-- Supports of characters of degree at most `D` in `l` variables. -/
def supports (l D : ℕ) : Finset (Finset (Fin l)) :=
  Finset.univ.filter fun T => T.card ≤ D

/-- Sum of absolute low-degree correlations with the signed distribution.
These are sums against the probability masses, with no extra uniform factor. -/
noncomputable def lowMass (D : ℕ) (w : (Fin l → Bool) → ℝ) : ℝ :=
  ∑ T ∈ supports l D, |∑ z, w z * chi T z|

private noncomputable def low (D : ℕ) (w : (Fin l → Bool) → ℝ) (z : Fin l → Bool) : ℝ :=
  ∑ T ∈ supports l D, coeff w T * chi T z

private theorem low_norm_le (D : ℕ) (w : (Fin l → Bool) → ℝ) :
    ∑ z, |low D w z| ≤ lowMass D w := by
  calc
    _ ≤ ∑ z, ∑ T ∈ supports l D, |coeff w T * chi T z| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = lowMass D w := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [abs_mul, abs_chi, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        coeff, abs_inv, abs_pow, abs_two]
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private theorem low_projection (w : (Fin l → Bool) → ℝ) (T : Finset (Fin l)) (hT : T.card ≤ D) :
    ∑ z, low D w z * chi T z = ∑ z, w z * chi T z := by
  have hmem : T ∈ supports l D := by simp [supports, hT]
  simp only [low, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_chi_mul_chi_inputs, mul_ite, mul_zero,
    Finset.sum_ite_eq', hmem, ↓reduceIte, coeff]
  field_simp

/-- The finite lifting criterion. For target exponent `d` we reserve two extra
bits in the pattern-tensor bound for normalization and the discarded tail. -/
theorem discBound_of_lowMass (hM : 0 < M) (hsize : 12 * l ≤ (d + 2) * M)
    {f : (Fin l → Bool) → Bool} {μ : FinDist (Fin l → Bool)}
    (hlow : lowMass (2 * (d + 2)) (signed f μ) ≤ ((2 : ℝ) ^ (d + 1))⁻¹) :
    DiscBound (problem M f) (distribution hM μ) ((2 : ℝ) ^ d)⁻¹ := by
  let w := signed f μ
  let D := 2 * (d + 2)
  refine discBound_of_approximation (v := fun z => w z - low D w z) hM hsize ?_ ?_
  · simpa only [w, sub_sub_cancel] using (low_norm_le D w).trans hlow
  · intro T hT
    change T.card ≤ D at hT
    simp only [sub_mul, Finset.sum_sub_distrib, low_projection w T hT, sub_self]

end CommunicationComplexity.ArthurMerlin.IndexLift
