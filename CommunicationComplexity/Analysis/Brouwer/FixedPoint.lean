import CommunicationComplexity.Analysis.Brouwer.SmoothApprox
import CommunicationComplexity.Analysis.Brouwer.Retraction
import CommunicationComplexity.Analysis.Brouwer.NoRetraction

/-!
# Brouwer's fixed-point theorem for closed balls

In a finite-dimensional real inner product space `E` (for example `EuclideanSpace ℝ (Fin n)`),
every map that is continuous on a closed ball and maps it into itself has a fixed point in the
ball.

* `exists_fixedPoint_closedBall_one`: the closed unit ball, from the three parts of the analytic
  proof (`Statements.lean`): smooth approximation (`smoothApprox`), the retraction along rays
  (`c1RetractionOfFixedPointFree`) and the nonexistence of a `C¹` retraction of the ball onto the
  sphere (`noC1Retraction`).
* `exists_fixedPoint_closedBall`: any closed ball `closedBall c r`, `r ≥ 0`, by the affine change
  of variables `y ↦ c + r • y`.
* `exists_fixedPoint_closedBall_of_normedSpace`: any closed ball of a finite-dimensional real
  normed space `V` (for example a finite product of Euclidean spaces with the sup norm, whose
  closed balls are products of closed balls). A linear isomorphism `e : V ≃ ℝⁿ` carries the
  ball `K = closedBall c r` into the Euclidean ball `closedBall (e c) (‖e‖ r)`; composing with
  the radial retraction `ρ` of `V` onto `K` gives a continuous self-map `e ∘ g ∘ ρ ∘ e⁻¹` of that
  Euclidean ball, and a fixed point of it is `e x` for a fixed point `x ∈ K` of `g`.
-/

namespace CommunicationComplexity.Brouwer

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Brouwer's fixed-point theorem for the closed unit ball** of a finite-dimensional real
inner product space: a map that is continuous on the closed unit ball and maps it into itself
has a fixed point in it. -/
theorem exists_fixedPoint_closedBall_one (g : E → E) (hg : ContinuousOn g (closedBall 0 1))
    (hmaps : MapsTo g (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : E) 1, g x = x :=
  exists_fixedPoint_of_parts smoothApprox c1RetractionOfFixedPointFree noC1Retraction g hg hmaps

/-- **Brouwer's fixed-point theorem for closed balls** of a finite-dimensional real inner product
space: a map that is continuous on `closedBall c r` (`r ≥ 0`) and maps it into itself has a fixed
point in it. -/
theorem exists_fixedPoint_closedBall (c : E) {r : ℝ} (hr : 0 ≤ r) (g : E → E)
    (hg : ContinuousOn g (closedBall c r)) (hmaps : MapsTo g (closedBall c r) (closedBall c r)) :
    ∃ x ∈ closedBall c r, g x = x := by
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨c, mem_closedBall_self le_rfl, ?_⟩
    have := hmaps (mem_closedBall_self le_rfl)
    rwa [closedBall_zero, mem_singleton_iff] at this
  -- the affine bijection `y ↦ c + r • y` from the unit ball onto `closedBall c r`
  have hφ : MapsTo (fun y : E => c + r • y) (closedBall 0 1) (closedBall c r) := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hy
  set g' : E → E := fun y => r⁻¹ • (g (c + r • y) - c)
  have hg' : ContinuousOn g' (closedBall 0 1) :=
    ((hg.comp (continuous_const.add (continuous_const.smul continuous_id)).continuousOn hφ).sub
      continuousOn_const).const_smul _
  have hmaps' : MapsTo g' (closedBall 0 1) (closedBall 0 1) := by
    intro y hy
    have h := hmaps (hφ hy)
    rw [mem_closedBall, dist_eq_norm] at h
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr, mul_one]
    exact h
  obtain ⟨y, hy, hfix⟩ := exists_fixedPoint_closedBall_one g' hg' hmaps'
  refine ⟨c + r • y, hφ hy, ?_⟩
  have h : g (c + r • y) - c = r • y := by
    have := congrArg (fun z => r • z) hfix
    simpa only [g', smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using this
  exact sub_eq_iff_eq_add'.mp h

/-- **Brouwer's fixed-point theorem for closed balls of a finite-dimensional real normed space**:
a map that is continuous on `closedBall c r` (`r ≥ 0`) and maps it into itself has a fixed point
in it. -/
theorem exists_fixedPoint_closedBall_of_normedSpace {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (c : V) {r : ℝ} (hr : 0 ≤ r) (g : V → V)
    (hg : ContinuousOn g (closedBall c r)) (hmaps : MapsTo g (closedBall c r) (closedBall c r)) :
    ∃ x ∈ closedBall c r, g x = x := by
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨c, mem_closedBall_self le_rfl, ?_⟩
    have := hmaps (mem_closedBall_self le_rfl)
    rwa [closedBall_zero, mem_singleton_iff] at this
  set K : Set V := closedBall c r
  -- the radial retraction of `V` onto `K`
  have hmax : ∀ x : V, 0 < max r ‖x - c‖ := fun x => lt_max_of_lt_left hr
  set ρ : V → V := fun x => c + (r / max r ‖x - c‖) • (x - c)
  have hρc : Continuous ρ :=
    continuous_const.add (((continuous_const.div (continuous_const.max
      (continuous_id.sub continuous_const).norm) fun x => (hmax x).ne')).smul
      (continuous_id.sub continuous_const))
  have hρK : ∀ x, ρ x ∈ K := by
    intro x
    rw [mem_closedBall, dist_eq_norm]
    simp only [ρ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le
      (hmax x).le)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (hmax x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have hρid : ∀ x ∈ K, ρ x = x := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    simp only [ρ, max_eq_left hx, div_self hr.ne', one_smul, add_sub_cancel]
  -- a linear isomorphism onto a Euclidean space
  set n := Module.finrank ℝ V
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  have he : ∀ x ∈ K, e x ∈ closedBall (e c) (‖(e : V →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * r) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    rw [← map_sub]
    exact ((e : V →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm (x - c)).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  set G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => e (g (ρ (e.symm z)))
  have hGc : Continuous G :=
    e.continuous.comp ((hg.comp_continuous hρc hρK).comp e.symm.continuous)
  obtain ⟨z, -, hz⟩ := exists_fixedPoint_closedBall (e c)
    (mul_nonneg (norm_nonneg _) hr.le) G hGc.continuousOn
    (fun z _ => he _ (hmaps (hρK (e.symm z))))
  have hx : e.symm z = g (ρ (e.symm z)) := by
    rw [← e.symm_apply_apply (g (ρ (e.symm z)))]
    exact congrArg e.symm hz.symm
  have hxK : e.symm z ∈ K := hx ▸ hmaps (hρK _)
  refine ⟨e.symm z, hxK, ?_⟩
  calc g (e.symm z) = g (ρ (e.symm z)) := by rw [hρid _ hxK]
    _ = e.symm z := hx.symm

end CommunicationComplexity.Brouwer
