import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Gaussian sign rounding

Let `g` be a standard Gaussian vector in a finite-dimensional real inner product space `E`
(mathlib's `stdGaussian E`). For nonzero `u, v ∈ E` this file proves the sign-correlation
identity used in Goemans–Williamson rounding (`LOVETT_RANK_PLAN.md`, §5, identity (6)):

`E[sign⟪u, g⟫ · sign⟪v, g⟫] = 1 - 2 ∠(u, v) / π = (2/π) arcsin (⟪u, v⟫ / (‖u‖ ‖v‖))`.

Signs take values in `{-1, 1}`, with the convention `signPM 0 = 1`. A nonzero linear form
vanishes with probability zero, so the convention does not affect the identity.

## Proof

* `map_inner_pair_stdGaussian`: for orthonormal `e₁, e₂`, the pair `(⟪e₁, g⟫, ⟪e₂, g⟫)` is a
  standard Gaussian on the plane (`planeGaussian`, a product of two `gaussianReal 0 1`). This is
  a computation of characteristic functions.
* `planeGaussian_cone`: in polar coordinates the plane Gaussian has a radial density, so the
  measure of a cone (a set invariant under positive scalings) is proportional to the Lebesgue
  measure of its set of angles in `(-π, π)`. The constant is identified from the whole plane
  (`radialMass_mul_two_pi`), so no Gaussian integral is computed.
* `planeGaussian_agree`: the cone where the two linear forms `c b - d a` and `c b + d a` have
  the same strict sign has angle set `{φ | cos 2φ < cos α}`, which contains two intervals of
  length `π - α`.
* `stdGaussian_inner_mul_pos`: for nonzero `u, v` at angle `α`, the event
  `0 < ⟪u, g⟫ ⟪v, g⟫` has probability at least `1 - α/π`. Parallel vectors are handled by
  `stdGaussian_inner_eq_zero` (a hyperplane is a null set), antiparallel ones are trivial, and
  otherwise `u, v` are written in an orthonormal frame `e₁, e₂` symmetric about their bisector.
* `integral_signPM_mul_signPM`: applying the previous bound to `(u, v)` and to `(u, -v)`
  bounds the expectation from both sides, which gives the identity.

## Main results

* `integral_signPM_mul_signPM`, `integral_signPM_mul_signPM_eq_arcsin`: identity (6);
* `div_le_mul_integral_signPM`: the consequence used for discrepancy: if `⟪u, v⟫ = a ∈ {±1}`,
  then `(2/π) / (‖u‖ ‖v‖) ≤ a · E[sign⟪u, g⟫ sign⟪v, g⟫]` (from `arcsin t ≥ t` on `[0, 1]`).
-/

namespace CommunicationComplexity

open MeasureTheory ProbabilityTheory Real Set InnerProductGeometry
open scoped RealInnerProductSpace ENNReal

/-! ### Signs with values `±1` -/

/-- The sign of a real number with values in `{-1, 1}`; zero counts as positive. -/
noncomputable def signPM (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

theorem signPM_def (t : ℝ) : signPM t = if 0 ≤ t then 1 else -1 := rfl

theorem signPM_of_nonneg {t : ℝ} (h : 0 ≤ t) : signPM t = 1 :=
  ite_eq_left_iff.2 fun h' => absurd h h'

theorem signPM_of_neg {t : ℝ} (h : t < 0) : signPM t = -1 :=
  ite_eq_right_iff.2 fun h' => absurd h (not_lt.2 h')

theorem signPM_eq_one_or (t : ℝ) : signPM t = 1 ∨ signPM t = -1 := by
  rcases le_or_gt 0 t with h | h
  · exact Or.inl (signPM_of_nonneg h)
  · exact Or.inr (signPM_of_neg h)

@[simp] theorem abs_signPM (t : ℝ) : |signPM t| = 1 := by
  rcases signPM_eq_one_or t with h | h <;> simp [h]

theorem measurable_signPM : Measurable signPM :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Positive scalings do not change the sign. -/
theorem signPM_mul_of_pos {c : ℝ} (hc : 0 < c) (t : ℝ) : signPM (c * t) = signPM t := by
  rcases le_or_gt 0 t with h | h
  · rw [signPM_of_nonneg h, signPM_of_nonneg (mul_nonneg hc.le h)]
  · rw [signPM_of_neg h, signPM_of_neg (mul_neg_of_pos_of_neg hc h)]

/-- Two numbers of the same strict sign have equal signs. -/
theorem signPM_mul_signPM_of_pos {a b : ℝ} (h : 0 < a * b) : signPM a * signPM b = 1 := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [signPM_of_nonneg ha.le, signPM_of_nonneg hb.le, mul_one]
  · rw [signPM_of_neg ha, signPM_of_neg hb]
    norm_num

/-- Two numbers of opposite strict signs have opposite signs. -/
theorem signPM_mul_signPM_of_neg {a b : ℝ} (h : a * b < 0) : signPM a * signPM b = -1 := by
  rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [signPM_of_nonneg ha.le, signPM_of_neg hb, one_mul]
  · rw [signPM_of_neg ha, signPM_of_nonneg hb.le, mul_one]

/-! ### The standard Gaussian on the plane -/

/-- The standard Gaussian on the plane `ℝ × ℝ`: two independent standard normal coordinates. -/
noncomputable def planeGaussian : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

instance isProbabilityMeasure_planeGaussian : IsProbabilityMeasure planeGaussian := by
  unfold planeGaussian
  infer_instance

theorem planeGaussian_eq_withDensity :
    planeGaussian = volume.withDensity (fun z => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) := by
  rw [planeGaussian, gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod]

/-- The density of the plane Gaussian is radial. -/
theorem gaussianPDF_polar (r φ : ℝ) :
    gaussianPDF 0 1 (r * cos φ) * gaussianPDF 0 1 (r * sin φ) =
      gaussianPDF 0 1 r * gaussianPDF 0 1 0 := by
  simp only [gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  have e1 : rexp (-(r * cos φ - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) *
      rexp (-(r * sin φ - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) =
      rexp (-(r - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) *
      rexp (-(0 - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [sub_zero, NNReal.coe_one, mul_one]
    linarith
  calc _ = (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ * (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹ *
        (rexp (-(r * cos φ - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) *
          rexp (-(r * sin φ - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))) := by ring
    _ = _ := by rw [e1]; ring

/-- A cone in the plane: a set invariant under multiplication by positive scalars. -/
def IsPlaneCone (C : Set (ℝ × ℝ)) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ p : ℝ × ℝ, (r * p.1, r * p.2) ∈ C ↔ p ∈ C

/-- The radial factor of the plane Gaussian in polar coordinates. Its value is `1 / (2π)`
(`radialMass_mul_two_pi`). -/
noncomputable def radialMass : ℝ≥0∞ :=
  ∫⁻ r in Ioi 0, ENNReal.ofReal r * (gaussianPDF 0 1 r * gaussianPDF 0 1 0)

/-- **Cones in polar coordinates.** The plane Gaussian measure of a measurable cone is
`radialMass` times the Lebesgue measure of its set of angles in `(-π, π)`. -/
theorem planeGaussian_cone {C : Set (ℝ × ℝ)} (hC : MeasurableSet C) (hcone : IsPlaneCone C) :
    planeGaussian C = radialMass * volume ({φ | (cos φ, sin φ) ∈ C} ∩ Ioo (-π) π) := by
  have hA : MeasurableSet {φ : ℝ | (cos φ, sin φ) ∈ C} :=
    (measurable_cos.prodMk measurable_sin) hC
  rw [planeGaussian_eq_withDensity, withDensity_apply _ hC, ← lintegral_indicator hC,
    ← lintegral_comp_polarCoord_symm]
  have hcongr : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • C.indicator (fun z => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2)
        (polarCoord.symm p) =
      (ENNReal.ofReal p.1 * (gaussianPDF 0 1 p.1 * gaussianPDF 0 1 0)) *
        {φ : ℝ | (cos φ, sin φ) ∈ C}.indicator 1 p.2 := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    rw [polarCoord_symm_apply, smul_eq_mul]
    by_cases hmem : (cos p.2, sin p.2) ∈ C
    · have hmem' : (p.1 * cos p.2, p.1 * sin p.2) ∈ C :=
        (hcone p.1 hr (cos p.2, sin p.2)).2 hmem
      rw [indicator_of_mem hmem',
        indicator_of_mem (show p.2 ∈ {φ : ℝ | (cos φ, sin φ) ∈ C} from hmem)]
      simp only [Pi.one_apply, mul_one]
      rw [gaussianPDF_polar]
    · have hmem' : (p.1 * cos p.2, p.1 * sin p.2) ∉ C :=
        fun h => hmem ((hcone p.1 hr (cos p.2, sin p.2)).1 h)
      rw [indicator_of_notMem hmem',
        indicator_of_notMem (show p.2 ∉ {φ : ℝ | (cos φ, sin φ) ∈ C} from hmem)]
      simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun r => ENNReal.ofReal r * (gaussianPDF 0 1 r * gaussianPDF 0 1 0))
      (g := {φ : ℝ | (cos φ, sin φ) ∈ C}.indicator 1)
      (by fun_prop) ((measurable_one.indicator hA).aemeasurable),
    lintegral_indicator_one hA, Measure.restrict_apply hA]
  rfl

/-- The radial factor is `1 / (2π)`: apply `planeGaussian_cone` to the whole plane. -/
theorem radialMass_mul_two_pi : radialMass * ENNReal.ofReal (2 * π) = 1 := by
  have h := planeGaussian_cone (C := univ) MeasurableSet.univ (fun _ _ _ => by simp)
  rw [measure_univ] at h
  rw [h]
  congr 1
  simp only [mem_univ, ofPred_true, univ_inter, Real.volume_Ioo]
  congr 1
  ring

/-! ### The angle formula in the plane -/

/-- Two intervals of length `π - α` on which `cos 2φ < cos α`. -/
theorem ofReal_le_volume_cos_two_mul_lt {α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ π) :
    ENNReal.ofReal (2 * π - 2 * α) ≤ volume ({φ : ℝ | cos (2 * φ) < cos α} ∩ Ioo (-π) π) := by
  -- on `(α/2, π - α/2)` the angle `2φ` lies in `(α, 2π - α)`
  have hpos : ∀ φ ∈ Ioo (α / 2) (π - α / 2), cos (2 * φ) < cos α := by
    intro φ hφ
    rcases le_or_gt (2 * φ) π with h | h
    · exact cos_lt_cos_of_nonneg_of_le_pi h0 h (by linarith [hφ.1])
    · rw [← cos_two_pi_sub]
      exact cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith [hφ.2])
  have hsub : Ioo (α / 2) (π - α / 2) ∪ Ioo (-π + α / 2) (-(α / 2)) ⊆
      {φ : ℝ | cos (2 * φ) < cos α} ∩ Ioo (-π) π := by
    rintro φ (hφ | hφ)
    · exact ⟨hpos φ hφ, by linarith [hφ.1, hφ.2], by linarith [hφ.1, hφ.2]⟩
    · refine ⟨?_, by linarith [hφ.1, hφ.2], by linarith [hφ.1, hφ.2]⟩
      have := hpos (-φ) ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
      rwa [mul_neg, cos_neg] at this
  have hdisj : Disjoint (Ioo (α / 2) (π - α / 2)) (Ioo (-π + α / 2) (-(α / 2))) := by
    rw [Set.disjoint_left]
    intro φ h1 h2
    linarith [h1.1, h2.2]
  calc ENNReal.ofReal (2 * π - 2 * α)
      = volume (Ioo (α / 2) (π - α / 2) ∪ Ioo (-π + α / 2) (-(α / 2))) := by
        rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring
    _ ≤ _ := measure_mono hsub

/-- **Agreement cone in the plane.** Let `c² = (1 + cos α)/2` and `d² = (1 - cos α)/2`, so that
`(-d, c)` and `(d, c)` are unit vectors at angle `α`. The linear forms they define have the same
strict sign with probability at least `1 - α/π`. -/
theorem planeGaussian_agree {α c d : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ π)
    (hc : c ^ 2 = (1 + cos α) / 2) (hd : d ^ 2 = (1 - cos α) / 2) :
    ENNReal.ofReal (1 - α / π) ≤
      planeGaussian {z : ℝ × ℝ | 0 < (c * z.2 - d * z.1) * (c * z.2 + d * z.1)} := by
  have hmeas : MeasurableSet {z : ℝ × ℝ | 0 < (c * z.2 - d * z.1) * (c * z.2 + d * z.1)} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hcone : IsPlaneCone {z : ℝ × ℝ | 0 < (c * z.2 - d * z.1) * (c * z.2 + d * z.1)} := by
    intro r hr p
    simp only [mem_ofPred_eq]
    have : (c * (r * p.2) - d * (r * p.1)) * (c * (r * p.2) + d * (r * p.1)) =
        r ^ 2 * ((c * p.2 - d * p.1) * (c * p.2 + d * p.1)) := by ring
    rw [this]
    exact mul_pos_iff_of_pos_left (by positivity)
  have hang : {φ : ℝ | (cos φ, sin φ) ∈
      {z : ℝ × ℝ | 0 < (c * z.2 - d * z.1) * (c * z.2 + d * z.1)}} =
      {φ : ℝ | cos (2 * φ) < cos α} := by
    ext φ
    simp only [mem_ofPred_eq]
    have : (c * sin φ - d * cos φ) * (c * sin φ + d * cos φ) = (cos α - cos (2 * φ)) / 2 := by
      have h2 : (c * sin φ - d * cos φ) * (c * sin φ + d * cos φ) =
          c ^ 2 * sin φ ^ 2 - d ^ 2 * cos φ ^ 2 := by ring
      rw [h2, hc, hd, cos_two_mul, sin_sq]
      ring
    rw [this]
    constructor <;> intro h <;> linarith
  rw [planeGaussian_cone hmeas hcone, hang]
  have hπpos : 0 < π := pi_pos
  calc ENNReal.ofReal (1 - α / π)
      = radialMass * ENNReal.ofReal (2 * π) * ENNReal.ofReal (1 - α / π) := by
        rw [radialMass_mul_two_pi, one_mul]
    _ = radialMass * ENNReal.ofReal (2 * π - 2 * α) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
    _ ≤ _ := mul_le_mul_right (ofReal_le_volume_cos_two_mul_lt h0 hπ) _

/-! ### Reduction from a Euclidean space to the plane -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_sq_smul_add_smul {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0)
    (a b : ℝ) : ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [@norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, h₁₂, h₁, h₂]
  simp

/-- **Two orthonormal coordinates of a standard Gaussian** form a standard Gaussian on the
plane. Both laws have the characteristic function `t ↦ exp (-‖t‖²/2)`. -/
theorem map_inner_pair_stdGaussian {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) :
    (stdGaussian E).map (fun g => (⟪e₁, g⟫, ⟪e₂, g⟫)) = planeGaussian := by
  have hmeas : Measurable (fun g : E => (⟪e₁, g⟫, ⟪e₂, g⟫)) := by fun_prop
  rw [planeGaussian, ← charFun_eq_prod_iff]
  intro t
  rw [Measure.map_map (by fun_prop) hmeas, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  have key : ∀ g : E, ⟪(WithLp.toLp 2 ∘ fun g : E => (⟪e₁, g⟫, ⟪e₂, g⟫)) g, t⟫ =
      ⟪g, t.ofLp.1 • e₁ + t.ofLp.2 • e₂⟫ := by
    intro g
    simp only [Function.comp_apply, WithLp.prod_inner_apply, inner_add_right, inner_smul_right]
    simp [real_inner_comm, mul_comm]
  simp_rw [key]
  rw [← charFun_apply, charFun_stdGaussian, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  have := norm_sq_smul_add_smul h₁ h₂ h₁₂ t.ofLp.1 t.ofLp.2
  rw [← Complex.ofReal_pow, this]
  push_cast
  ring

/-- **A hyperplane is a null set.** For `u ≠ 0`, `⟪u, g⟫` is a nondegenerate Gaussian, which has
no atoms. -/
theorem stdGaussian_inner_eq_zero {u : E} (hu : u ≠ 0) :
    stdGaussian E {g | ⟪u, g⟫ = 0} = 0 := by
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ u)
  rw [variance_dual_stdGaussian, innerSL_apply_norm] at hmap
  have hv : (‖u‖ ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact pow_pos (norm_pos_iff.2 hu) 2
  have hset : {g : E | ⟪u, g⟫ = 0} = (innerSL ℝ u) ⁻¹' {0} := by
    ext g
    simp
  have := nullSingletonClass_gaussianReal (μ := ∫ x, (innerSL ℝ u) x ∂stdGaussian E) hv
  rw [hset, ← Measure.map_apply (innerSL ℝ u).continuous.measurable (measurableSet_singleton 0),
    hmap, measure_singleton]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Inner products of combinations of two vectors `a, b` with `⟪a, a⟫ = ⟪b, b⟫ = 1` and
`⟪a, b⟫ = ρ`. -/
theorem inner_comb_comb {a b : E} {ρ : ℝ} (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1) (hab : ⟪a, b⟫ = ρ)
    (x y z w : ℝ) : ⟪x • a + y • b, z • a + w • b⟫ = x * z + (x * w + y * z) * ρ + y * w := by
  have hba : ⟪b, a⟫ = ρ := by rw [real_inner_comm, hab]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ha, hb,
    hab, hba]
  ring

/-- **The agreement probability.** For nonzero `u, v` at angle `α`, the linear forms `⟪u, g⟫`
and `⟪v, g⟫` have the same strict sign with probability at least `1 - α/π`. -/
theorem stdGaussian_inner_mul_pos {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ENNReal.ofReal (1 - angle u v / π) ≤ stdGaussian E {g | 0 < ⟪u, g⟫ * ⟪v, g⟫} := by
  have hπ : 0 < π := pi_pos
  rcases (angle_nonneg u v).eq_or_lt with h0 | h0
  · -- parallel vectors: the event is the complement of a null hyperplane
    obtain ⟨-, r, hr, rfl⟩ := angle_eq_zero_iff.1 h0.symm
    have hsub : {g | 0 < ⟪u, g⟫ * ⟪r • u, g⟫}ᶜ ⊆ {g | ⟪u, g⟫ = 0} := by
      intro g hg
      simp only [mem_compl_iff, mem_ofPred_eq, real_inner_smul_left, not_lt] at hg ⊢
      by_contra hne
      have : 0 < ⟪u, g⟫ * (r * ⟪u, g⟫) := by
        have : ⟪u, g⟫ * (r * ⟪u, g⟫) = r * ⟪u, g⟫ ^ 2 := by ring
        rw [this]
        exact mul_pos hr (by positivity)
      linarith
    have hnull := measure_mono_null hsub (stdGaussian_inner_eq_zero hu)
    rw [prob_compl_eq_zero_iff (measurableSet_lt measurable_const (by fun_prop))] at hnull
    rw [hnull]
    exact ENNReal.ofReal_le_one.2 (by linarith [div_nonneg (angle_nonneg u (r • u)) hπ.le])
  rcases (angle_le_pi u v).eq_or_lt with hπ' | hπ'
  · -- antiparallel vectors: nothing to prove
    rw [hπ', div_self hπ.ne', sub_self, ENNReal.ofReal_zero]
    exact bot_le
  -- general position: an orthonormal frame symmetric about the bisector
  set α := angle u v with hα
  set ρ := cos α with hρ
  have hρ1 : ρ < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ'.le h0
    rwa [cos_zero] at this
  have hρ2 : -1 < ρ := by
    have := cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ'
    rwa [cos_pi] at this
  set c := √((1 + ρ) / 2) with hc
  set d := √((1 - ρ) / 2) with hd
  have hc2 : c ^ 2 = (1 + ρ) / 2 := sq_sqrt (by linarith)
  have hd2 : d ^ 2 = (1 - ρ) / 2 := sq_sqrt (by linarith)
  have hcpos : 0 < c := sqrt_pos.2 (by linarith)
  have hdpos : 0 < d := sqrt_pos.2 (by linarith)
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  set a := ‖u‖⁻¹ • u with ha
  set b := ‖v‖⁻¹ • v with hb
  have haa : ⟪a, a⟫ = 1 := by
    rw [ha, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hbb : ⟪b, b⟫ = 1 := by
    rw [hb, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hab : ⟪a, b⟫ = ρ := by
    rw [ha, hb, real_inner_smul_left, real_inner_smul_right, hρ, hα, cos_angle]
    field_simp
  -- `e₂ = (a + b)/(2c)`, `e₁ = (b - a)/(2d)`
  set e₁ := (-(2 * d)⁻¹) • a + (2 * d)⁻¹ • b with he₁
  set e₂ := (2 * c)⁻¹ • a + (2 * c)⁻¹ • b with he₂
  have h11 : ⟪e₁, e₁⟫ = 1 := by
    rw [he₁, inner_comb_comb haa hbb hab]
    field_simp
    nlinarith [hd2]
  have h22 : ⟪e₂, e₂⟫ = 1 := by
    rw [he₂, inner_comb_comb haa hbb hab]
    field_simp
    nlinarith [hc2]
  have h12 : ⟪e₁, e₂⟫ = 0 := by
    rw [he₁, he₂, inner_comb_comb haa hbb hab]
    field_simp
    ring
  have hn1 : ‖e₁‖ = 1 := by
    have := real_inner_self_eq_norm_sq e₁
    rw [h11] at this
    nlinarith [norm_nonneg e₁]
  have hn2 : ‖e₂‖ = 1 := by
    have := real_inner_self_eq_norm_sq e₂
    rw [h22] at this
    nlinarith [norm_nonneg e₂]
  -- `a = c e₂ - d e₁` and `b = c e₂ + d e₁`
  have hau : u = ‖u‖ • (c • e₂ - d • e₁) := by
    have : c • e₂ - d • e₁ = a := by
      rw [he₁, he₂]
      simp only [smul_add, smul_smul]
      have h1 : c * (2 * c)⁻¹ = 1 / 2 := by field_simp
      have h2 : d * -(2 * d)⁻¹ = -(1 / 2) := by field_simp
      have h3 : d * (2 * d)⁻¹ = 1 / 2 := by field_simp
      rw [h1, h2, h3]
      module
    rw [this, ha, smul_smul, mul_inv_cancel₀ hnu.ne', one_smul]
  have hbv : v = ‖v‖ • (c • e₂ + d • e₁) := by
    have : c • e₂ + d • e₁ = b := by
      rw [he₁, he₂]
      simp only [smul_add, smul_smul]
      have h1 : c * (2 * c)⁻¹ = 1 / 2 := by field_simp
      have h2 : d * -(2 * d)⁻¹ = -(1 / 2) := by field_simp
      have h3 : d * (2 * d)⁻¹ = 1 / 2 := by field_simp
      rw [h1, h2, h3]
      module
    rw [this, hb, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
  set C := {z : ℝ × ℝ | 0 < (c * z.2 - d * z.1) * (c * z.2 + d * z.1)} with hC
  have hCmeas : MeasurableSet C := measurableSet_lt measurable_const (by fun_prop)
  have hset : {g : E | 0 < ⟪u, g⟫ * ⟪v, g⟫} = (fun g => (⟪e₁, g⟫, ⟪e₂, g⟫)) ⁻¹' C := by
    ext g
    simp only [mem_ofPred_eq, mem_preimage, hC]
    have : ⟪u, g⟫ * ⟪v, g⟫ =
        (‖u‖ * ‖v‖) * ((c * ⟪e₂, g⟫ - d * ⟪e₁, g⟫) * (c * ⟪e₂, g⟫ + d * ⟪e₁, g⟫)) := by
      conv_lhs => rw [hau, hbv]
      simp only [real_inner_smul_left, inner_sub_left, inner_add_left]
      ring
    rw [this]
    exact mul_pos_iff_of_pos_left (mul_pos hnu hnv)
  rw [hset, ← Measure.map_apply (by fun_prop) hCmeas, map_inner_pair_stdGaussian hn1 hn2 h12]
  exact planeGaussian_agree h0.le hπ'.le hc2 hd2

/-! ### The sign-correlation identity -/

/-- A product of two Gaussian signs is a bounded measurable function, hence integrable. -/
theorem integrable_signPM_mul_signPM (u v : E) :
    Integrable (fun g : E => signPM ⟪u, g⟫ * signPM ⟪v, g⟫) (stdGaussian E) :=
  Integrable.of_bound
    ((measurable_signPM.comp (by fun_prop)).mul
      (measurable_signPM.comp (by fun_prop))).aestronglyMeasurable 1
    (ae_of_all _ fun g => by simp)

/-- **Identity (6), angle form.** For nonzero `u, v`,
`E[sign⟪u, g⟫ sign⟪v, g⟫] = 1 - 2 ∠(u, v) / π`. -/
theorem integral_signPM_mul_signPM {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∫ g, signPM ⟪u, g⟫ * signPM ⟪v, g⟫ ∂(stdGaussian E) = 1 - 2 * angle u v / π := by
  have hπ : 0 < π := pi_pos
  set P := {g : E | 0 < ⟪u, g⟫ * ⟪v, g⟫} with hP
  set N := {g : E | 0 < ⟪u, g⟫ * ⟪-v, g⟫} with hN
  have hPm : MeasurableSet P := measurableSet_lt measurable_const (by fun_prop)
  have hNm : MeasurableSet N := measurableSet_lt measurable_const (by fun_prop)
  have hint := integrable_signPM_mul_signPM u v
  have hiP : Integrable (P.indicator (1 : E → ℝ)) (stdGaussian E) :=
    (integrable_const 1).indicator hPm
  have hiN : Integrable (N.indicator (1 : E → ℝ)) (stdGaussian E) :=
    (integrable_const 1).indicator hNm
  -- lower bound: on `P` the signs agree
  have hlow : ∫ g, (2 * P.indicator 1 g - 1) ∂(stdGaussian E) ≤
      ∫ g, signPM ⟪u, g⟫ * signPM ⟪v, g⟫ ∂(stdGaussian E) := by
    refine integral_mono ((hiP.const_mul 2).sub (integrable_const 1)) hint fun g => ?_
    by_cases hg : g ∈ P
    · rw [indicator_of_mem hg, signPM_mul_signPM_of_pos hg]
      norm_num
    · rw [indicator_of_notMem hg]
      rcases signPM_eq_one_or ⟪u, g⟫ with h1 | h1 <;>
        rcases signPM_eq_one_or ⟪v, g⟫ with h2 | h2 <;> simp [h1, h2]
  -- upper bound: on `N` the signs disagree
  have hup : ∫ g, signPM ⟪u, g⟫ * signPM ⟪v, g⟫ ∂(stdGaussian E) ≤
      ∫ g, (1 - 2 * N.indicator 1 g) ∂(stdGaussian E) := by
    refine integral_mono hint ((integrable_const 1).sub (hiN.const_mul 2)) fun g => ?_
    by_cases hg : g ∈ N
    · have hneg : ⟪u, g⟫ * ⟪v, g⟫ < 0 := by
        have : 0 < ⟪u, g⟫ * ⟪-v, g⟫ := hg
        rw [inner_neg_left, mul_neg] at this
        linarith
      rw [indicator_of_mem hg, signPM_mul_signPM_of_neg hneg]
      norm_num
    · rw [indicator_of_notMem hg]
      rcases signPM_eq_one_or ⟪u, g⟫ with h1 | h1 <;>
        rcases signPM_eq_one_or ⟪v, g⟫ with h2 | h2 <;> simp [h1, h2]
  rw [integral_sub (hiP.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_one hPm, integral_const, probReal_univ, one_smul] at hlow
  rw [integral_sub (integrable_const 1) (hiN.const_mul 2), integral_const_mul,
    integral_indicator_one hNm, integral_const, probReal_univ, one_smul] at hup
  have hPr : 1 - angle u v / π ≤ (stdGaussian E).real P :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (stdGaussian_inner_mul_pos hu hv)
  have hNr : 1 - angle u (-v) / π ≤ (stdGaussian E).real N :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
      (stdGaussian_inner_mul_pos hu (neg_ne_zero.2 hv))
  rw [angle_neg_right] at hNr
  have e1 : 1 - (π - angle u v) / π = angle u v / π := by field_simp; ring
  rw [e1] at hNr
  have e2 : 1 - 2 * angle u v / π = 2 * (1 - angle u v / π) - 1 := by ring
  have e3 : 1 - 2 * angle u v / π = 1 - 2 * (angle u v / π) := by ring
  apply le_antisymm
  · rw [e3]
    linarith
  · rw [e2]
    linarith

/-- **Identity (6), arcsine form.** For nonzero `u, v`,
`E[sign⟪u, g⟫ sign⟪v, g⟫] = (2/π) arcsin (⟪u, v⟫ / (‖u‖ ‖v‖))`. -/
theorem integral_signPM_mul_signPM_eq_arcsin {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∫ g, signPM ⟪u, g⟫ * signPM ⟪v, g⟫ ∂(stdGaussian E) =
      2 / π * arcsin (⟪u, v⟫ / (‖u‖ * ‖v‖)) := by
  rw [integral_signPM_mul_signPM hu hv, angle, arccos_eq_pi_div_two_sub_arcsin]
  field_simp
  ring

/-- For `0 ≤ t ≤ 1`, `t ≤ arcsin t`. -/
theorem le_arcsin_self {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ arcsin t := by
  have hs := sin_le (arcsin_nonneg.2 h0)
  rwa [sin_arcsin (by linarith) h1] at hs

/-- **The rounding inequality used for discrepancy.** If `⟪u, v⟫ = a` with `a = ±1`, then
`(2/π) / (‖u‖ ‖v‖) ≤ a · E[sign⟪u, g⟫ sign⟪v, g⟫]`. -/
theorem div_le_mul_integral_signPM {u v : E} {a : ℝ} (ha : a = 1 ∨ a = -1) (huv : ⟪u, v⟫ = a) :
    2 / π / (‖u‖ * ‖v‖) ≤ a * ∫ g, signPM ⟪u, g⟫ * signPM ⟪v, g⟫ ∂(stdGaussian E) := by
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have hu : u ≠ 0 := by rintro rfl; rw [inner_zero_left] at huv; exact ha0 huv.symm
  have hv : v ≠ 0 := by rintro rfl; rw [inner_zero_right] at huv; exact ha0 huv.symm
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hh : 0 < ‖u‖ * ‖v‖ := mul_pos hnu hnv
  have hle : 1 ≤ ‖u‖ * ‖v‖ := by
    have := abs_real_inner_le_norm u v
    rw [huv] at this
    rcases ha with rfl | rfl <;> simpa using this
  have ht0 : 0 ≤ 1 / (‖u‖ * ‖v‖) := by positivity
  have ht1 : 1 / (‖u‖ * ‖v‖) ≤ 1 := by rw [div_le_one hh]; exact hle
  have key : a * arcsin (a / (‖u‖ * ‖v‖)) = arcsin (1 / (‖u‖ * ‖v‖)) := by
    rcases ha with rfl | rfl
    · rw [one_mul]
    · rw [neg_div, arcsin_neg]
      ring
  rw [integral_signPM_mul_signPM_eq_arcsin hu hv, huv, mul_left_comm, key]
  have := le_arcsin_self ht0 ht1
  rw [div_eq_mul_one_div (2 / π)]
  exact mul_le_mul_of_nonneg_left this (by positivity)

end CommunicationComplexity
