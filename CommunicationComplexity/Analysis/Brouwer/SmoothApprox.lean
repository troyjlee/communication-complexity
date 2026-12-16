import CommunicationComplexity.Analysis.Brouwer.Statements
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Smooth approximation on compact sets

Step 1 of the analytic proof of Brouwer's fixed-point theorem (`Statements.lean`).

* `exists_contDiff_near_real`: on a compact subset `K` of a real inner product space `E`, every
  real function continuous on `K` is uniformly within `ε` of a smooth function `E → ℝ`. This is
  the Stone–Weierstrass theorem for the subalgebra of `C(K, ℝ)` of restrictions of smooth
  functions (`smoothRestrict`), which contains the linear forms `⟪v, ·⟫` and so separates
  points.
* `exists_contDiff_near`: the same for maps into a finite-dimensional real inner product space,
  coordinate by coordinate in an orthonormal basis.
* `smoothApprox`: a continuous self-map `g` of the closed unit ball `B` without fixed points has a
  smooth replacement `h` mapping `B` into the open unit ball, without fixed points on `B`. With
  `δ = min_B ‖g x - x‖ > 0` and `p` smooth within `ε = δ / 2` of `g` on `B`, take
  `h = (1 + ε)⁻¹ • p`: then `‖h x‖ < 1` and `‖h x - g x‖ < 2 ε = δ` on `B`.
-/

namespace CommunicationComplexity.Brouwer

open Metric Set
open scoped InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subalgebra of `C(K, ℝ)` of restrictions to `K` of smooth functions `E → ℝ`. -/
def smoothRestrict (K : Set E) : Subalgebra ℝ C(K, ℝ) where
  carrier := {f | ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x : K, f x = φ x}
  mul_mem' := by
    rintro f g ⟨φ, hφ, hf⟩ ⟨ψ, hψ, hg⟩
    exact ⟨fun x => φ x * ψ x, hφ.mul hψ, fun x => by simp [hf, hg]⟩
  add_mem' := by
    rintro f g ⟨φ, hφ, hf⟩ ⟨ψ, hψ, hg⟩
    exact ⟨fun x => φ x + ψ x, hφ.add hψ, fun x => by simp [hf, hg]⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiff_const, fun x => by simp⟩

/-- The restrictions of smooth functions separate the points of `K`: the linear form
`⟪x - y, ·⟫` separates `x` and `y`. -/
theorem smoothRestrict_separatesPoints (K : Set E) : (smoothRestrict K).SeparatesPoints := by
  intro x y hxy
  set v : E := (x : E) - y
  let f : C(K, ℝ) := ⟨fun z => ⟪v, (z : E)⟫_ℝ, by fun_prop⟩
  refine ⟨f, ⟨f, ⟨fun z => ⟪v, z⟫_ℝ, contDiff_const.inner ℝ contDiff_id, fun z => rfl⟩, rfl⟩, ?_⟩
  have hv : v ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne hxy)
  intro hf
  have h : ⟪v, v⟫_ℝ = 0 := by
    simp only [f, ContinuousMap.coe_mk] at hf
    rw [show v = (x : E) - y from rfl, inner_sub_right, hf, sub_self]
  exact hv (inner_self_eq_zero.mp h)

/-- **Smooth approximation of a real function on a compact set** (Stone–Weierstrass): a function
continuous on a compact set `K` is within `ε` of a smooth function at every point of `K`. -/
theorem exists_contDiff_near_real {K : Set E} (hK : IsCompact K) (f : E → ℝ)
    (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x ∈ K, |φ x - f x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (smoothRestrict K) (smoothRestrict_separatesPoints K) (fun x : K => f x)
    (continuousOn_iff_continuous_domRestrict.mp hf) ε hε
  obtain ⟨φ, hφ, hgφ⟩ := g.2
  refine ⟨φ, hφ, fun x hx => ?_⟩
  have := hg ⟨x, hx⟩
  rwa [hgφ, Real.norm_eq_abs] at this

/-- **Smooth approximation of a map on a compact set**: a map into a finite-dimensional real
inner product space that is continuous on a compact set `K` is within `ε` of a smooth map at
every point of `K`. -/
theorem exists_contDiff_near {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {K : Set E} (hK : IsCompact K) (g : E → F) (hg : ContinuousOn g K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : E → F, ContDiff ℝ ∞ p ∧ ∀ x ∈ K, ‖p x - g x‖ < ε := by
  set b := stdOrthonormalBasis ℝ F
  set n := Module.finrank ℝ F
  set ε' : ℝ := ε / (n + 1)
  have hε' : 0 < ε' := by positivity
  have hcoord : ∀ i, ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x ∈ K, |φ x - ⟪b i, g x⟫_ℝ| < ε' :=
    fun i => exists_contDiff_near_real hK _ (continuousOn_const.inner hg) hε'
  choose φ hφ hφK using hcoord
  refine ⟨fun x => ∑ i, φ i x • b i, ContDiff.sum fun i _ => (hφ i).smul contDiff_const,
    fun x hx => ?_⟩
  have hdiff : (∑ i, φ i x • b i) - g x = ∑ i, (φ i x - ⟪b i, g x⟫_ℝ) • b i := by
    conv_lhs => rw [← b.sum_repr' (g x)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [hdiff]
  calc ‖∑ i, (φ i x - ⟪b i, g x⟫_ℝ) • b i‖ ≤ ∑ i, ‖(φ i x - ⟪b i, g x⟫_ℝ) • b i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ε' := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
        exact (hφK i x hx).le
    _ = n * ε' := by simp
    _ < ε := by
        simp only [ε']
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Step 1: smooth replacement of a fixed-point-free self-map of the ball**, in every
finite-dimensional real inner product space. -/
theorem smoothApprox [FiniteDimensional ℝ E] : SmoothApprox E := by
  intro g hg hmaps hfix
  set B : Set E := closedBall 0 1
  have hBc : IsCompact B := isCompact_closedBall 0 1
  -- `δ = min_B ‖g x - x‖ > 0`
  obtain ⟨x₀, hx₀, hmin⟩ := hBc.exists_isMinOn ⟨0, mem_closedBall_self zero_le_one⟩
    (f := fun x => ‖g x - x‖) ((hg.sub continuousOn_id).norm)
  set δ := ‖g x₀ - x₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (hfix x₀ hx₀))
  set ε := δ / 2
  have hε : 0 < ε := by positivity
  obtain ⟨p, hp, hpg⟩ := exists_contDiff_near hBc g hg hε
  refine ⟨fun x => (1 + ε)⁻¹ • p x, (contDiff_const.smul hp).of_le (by exact_mod_cast le_top),
    fun x hx => ?_⟩
  have hgx : ‖g x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps hx)
  have hpx : ‖p x‖ < 1 + ε := by
    calc ‖p x‖ = ‖(p x - g x) + g x‖ := by rw [sub_add_cancel]
      _ ≤ ‖p x - g x‖ + ‖g x‖ := norm_add_le _ _
      _ < ε + 1 := by linarith [hpg x hx]
      _ = 1 + ε := add_comm _ _
  have h1ε : 0 < 1 + ε := by positivity
  have hnorm : ‖(1 + ε)⁻¹ • p x‖ = ‖p x‖ / (1 + ε) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1ε.le), inv_mul_eq_div]
  refine ⟨?_, fun hx' => ?_⟩
  · rw [hnorm, div_lt_one h1ε]
    exact hpx
  · -- `‖h x - g x‖ < δ ≤ ‖g x - x‖`
    replace hx' : (1 + ε)⁻¹ • p x = x := hx'
    have hhp : ‖(1 + ε)⁻¹ • p x - p x‖ < ε := by
      have : (1 + ε)⁻¹ • p x - p x = (-(ε / (1 + ε))) • p x := by
        rw [← one_smul ℝ (p x)]
        simp only [smul_smul, ← sub_smul, mul_one]
        congr 1
        field_simp
        ring
      rw [this, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_lt_iff₀ h1ε]
      exact mul_lt_mul_of_pos_left hpx hε
    have hclose : ‖g x - x‖ < δ := by
      calc ‖g x - x‖ = ‖((1 + ε)⁻¹ • p x - p x) + (p x - g x)‖ := by
            have e : ((1 + ε)⁻¹ • p x - p x) + (p x - g x) = -(g x - x) := by rw [hx']; abel
            rw [e, norm_neg]
        _ ≤ ‖(1 + ε)⁻¹ • p x - p x‖ + ‖p x - g x‖ := norm_add_le _ _
        _ < ε + ε := add_lt_add hhp (hpg x hx)
        _ = δ := by simp only [ε]; ring
    exact absurd (hmin hx) (not_le.mpr hclose)

end CommunicationComplexity.Brouwer
