import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Determinants of `1 + t • A` and integrals of polynomial families

Three facts used in the volume argument of `NoRetraction.lean`:

* `exists_poly_det_one_add_smul`: for an endomorphism `A` of a finite-dimensional real vector
  space `E`, `t ↦ det (1 + t • A)` is a polynomial in `t` of degree at most `dim E`;
* `integral_eq_of_eq_on_Ioc`: if each member `φ x` of a family of real polynomials has degree at
  most `n`, and `t ↦ ∫ φ x t dμ(x)` is the constant `c` on an interval `(0, t₀]`, then it is `c`
  at every `t` (by Lagrange interpolation at `n + 1` points of the interval);
* `det_one_add_pos`: `det (1 + A) > 0` when `‖A‖ < 1`.
-/

namespace CommunicationComplexity.Brouwer

open Polynomial MeasureTheory

/-- `t ↦ det (1 + t • A)` is a polynomial of degree at most `dim E`. -/
theorem exists_poly_det_one_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) :
    ∃ P : ℝ[X], P.natDegree ≤ Module.finrank ℝ E ∧
      ∀ t : ℝ, P.eval t = LinearMap.det (1 + t • A) := by
  classical
  set b := Module.finBasis ℝ E
  set M := LinearMap.toMatrix b b A
  refine ⟨Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix _ _ ℝ).map C), ?_, fun t => ?_⟩
  · simpa using natDegree_det_X_add_C_le M 1
  · rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_one, ← coe_evalRingHom,
      RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, coe_evalRingHom, eval_add,
      eval_mul, eval_C, eval_X, smul_eq_mul]
    ring

/-- **Integrals of a polynomial family.** Let `φ x` be a polynomial of degree at most `n` for
every `x`, with `x ↦ φ x t` integrable for every `t`. If `∫ φ x t dμ(x) = c` for every
`t ∈ (0, t₀]`, then `∫ φ x t dμ(x) = c` for every `t`. -/
theorem integral_eq_of_eq_on_Ioc {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (φ : X → ℝ → ℝ) (n : ℕ)
    (hpoly : ∀ x, ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ t, φ x t = P.eval t)
    (hint : ∀ t, Integrable (fun x => φ x t) μ) {t₀ c : ℝ} (ht₀ : 0 < t₀)
    (hc : ∀ t ∈ Set.Ioc 0 t₀, ∫ x, φ x t ∂μ = c) (t : ℝ) :
    ∫ x, φ x t ∂μ = c := by
  classical
  set s := Finset.range (n + 1)
  set v : ℕ → ℝ := fun i => t₀ / (i + 1)
  have hv : Set.InjOn v s := by
    intro i _ j _ hij
    simp only [v] at hij
    rw [div_eq_div_iff (by positivity) (by positivity)] at hij
    have : (i : ℝ) = j := by
      have h := mul_left_cancel₀ ht₀.ne' hij
      linarith
    exact_mod_cast this
  have hvmem : ∀ i, v i ∈ Set.Ioc 0 t₀ := by
    intro i
    refine ⟨by positivity, ?_⟩
    exact div_le_self ht₀.le (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  have key : ∀ x, φ x t = ∑ i ∈ s, φ x (v i) * (Lagrange.basis s v i).eval t := by
    intro x
    obtain ⟨P, hP, hφ⟩ := hpoly x
    have hdeg : P.degree < s.card := by
      refine degree_le_natDegree.trans_lt ?_
      rw [Finset.card_range]
      exact_mod_cast Nat.lt_succ_of_le hP
    rw [hφ, Lagrange.eq_interpolate hv hdeg, Lagrange.interpolate_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, ← hφ]
  have hsum : ∑ i ∈ s, (Lagrange.basis s v i).eval t = 1 := by
    rw [← eval_finsetSum, Lagrange.sum_basis hv hs, eval_one]
  calc ∫ x, φ x t ∂μ = ∫ x, ∑ i ∈ s, φ x (v i) * (Lagrange.basis s v i).eval t ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall key)
    _ = ∑ i ∈ s, (∫ x, φ x (v i) ∂μ) * (Lagrange.basis s v i).eval t := by
        rw [integral_finsetSum _ fun i _ => (hint (v i)).mul_const _]
        exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
    _ = ∑ i ∈ s, c * (Lagrange.basis s v i).eval t :=
        Finset.sum_congr rfl fun i _ => by rw [hc _ (hvmem i)]
    _ = c := by rw [← Finset.mul_sum, hsum, mul_one]

/-- A perturbation of the identity by an operator of norm less than one is injective. -/
theorem injective_one_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E)
    (hA : ‖A‖ < 1) : Function.Injective ⇑(1 + A) := by
  refine (injective_iff_map_eq_zero (1 + A)).mpr fun v hv => ?_
  replace hv : v + A v = 0 := by simpa using hv
  have h : ‖v‖ ≤ ‖A‖ * ‖v‖ := by
    have : v = -A v := eq_neg_of_add_eq_zero_left hv
    calc ‖v‖ = ‖A v‖ := by rw [this, norm_neg, ← this]
      _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
  have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.mp this

/-- **`det (1 + A) > 0` when `‖A‖ < 1`.** Along `s ↦ 1 + s • A`, `s ∈ [0, 1]`, every map is
injective, so the determinant does not vanish; it is `1` at `s = 0`. -/
theorem det_one_add_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (hA : ‖A‖ < 1) : 0 < (1 + A).det := by
  have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 + s • A).det ≠ 0 := by
    intro s hs
    have hsA : ‖s • A‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖A‖ ≤ 1 * ‖A‖ := by gcongr; exact hs.2
        _ < 1 := by rw [one_mul]; exact hA
    have hinj := injective_one_add (s • A) hsA
    have hunit : IsUnit ((1 + s • A : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
      exact hinj
    exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hcont : Continuous fun s : ℝ => (1 + s • A).det :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  by_contra hle
  push Not at hle
  obtain ⟨s, hs, hs0⟩ : (0 : ℝ) ∈ (fun s : ℝ => (1 + s • A).det) '' Set.Icc 0 1 := by
    refine intermediate_value_Icc' zero_le_one hcont.continuousOn ⟨?_, ?_⟩
    · simpa using hle
    · show (0 : ℝ) ≤ LinearMap.det ((1 + (0 : ℝ) • A : E →L[ℝ] E) : E →ₗ[ℝ] E)
      rw [zero_smul, add_zero, ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id,
        LinearMap.det_id]
      exact zero_le_one
  exact hne s hs hs0

end CommunicationComplexity.Brouwer
