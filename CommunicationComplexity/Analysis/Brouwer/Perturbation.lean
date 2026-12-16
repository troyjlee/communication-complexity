import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Lipschitz perturbations of the identity that vanish off the unit ball

Two facts used in the volume argument of `NoRetraction.lean`, for a real normed space `E`:

* `lipschitzWith_indicator_closedBall`: a map that is `K`-Lipschitz on the closed unit ball and
  zero on the unit sphere, extended by zero outside the ball, is `K`-Lipschitz on `E`. (The
  segment from a point of the ball to a point outside crosses the sphere.)
* `injective_add_smul` and `image_closedBall_add_smul`: if `W` is `K`-Lipschitz and zero
  outside the closed unit ball, and `0 ≤ t` with `t K < 1`, then `x ↦ x + t • W x` is injective
  and maps the closed unit ball onto itself (`E` complete). Surjectivity is Banach's fixed-point
  theorem for `z ↦ y - t • W z`.
-/

namespace CommunicationComplexity.Brouwer

open Metric Set

section Extension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

/-- The segment from a point of the closed unit ball to a point outside it meets the sphere at
a point no farther from the first point than the second. -/
theorem exists_mem_sphere_dist_le {x y : E} (hx : x ∈ closedBall (0 : E) 1)
    (hy : y ∉ closedBall (0 : E) 1) : ∃ z ∈ sphere (0 : E) 1, dist x z ≤ dist x y := by
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_closedBall_zero_iff, not_le] at hy
  set φ : ℝ → ℝ := fun s => ‖x + s • (y - x)‖
  have hφ : Continuous φ := by fun_prop
  obtain ⟨s, hs, hs1⟩ : (1 : ℝ) ∈ φ '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one hφ.continuousOn ⟨by simpa [φ] using hx, by simp [φ, hy.le]⟩
  refine ⟨x + s • (y - x), by simpa [φ] using hs1, ?_⟩
  rw [dist_eq_norm, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hs.1, ← norm_neg (x - y), neg_sub]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

/-- **Extension by zero.** A map that is `K`-Lipschitz on the closed unit ball and vanishes on
the unit sphere, extended by zero outside the ball, is `K`-Lipschitz. -/
theorem lipschitzWith_indicator_closedBall {w : E → F} {K : NNReal}
    (hw : LipschitzOnWith K w (closedBall 0 1)) (h0 : ∀ x ∈ sphere (0 : E) 1, w x = 0) :
    LipschitzWith K ((closedBall (0 : E) 1).indicator w) := by
  -- one point in the ball, one outside
  have key : ∀ x y, x ∈ closedBall (0 : E) 1 → y ∉ closedBall (0 : E) 1 →
      dist ((closedBall (0 : E) 1).indicator w x) ((closedBall (0 : E) 1).indicator w y) ≤
        K * dist x y := by
    intro x y hx hy
    obtain ⟨z, hz, hzd⟩ := exists_mem_sphere_dist_le hx hy
    rw [indicator_of_mem hx, indicator_of_notMem hy, ← h0 z hz]
    exact (hw.dist_le_mul x hx z (sphere_subset_closedBall hz)).trans
      (mul_le_mul_of_nonneg_left hzd K.coe_nonneg)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  by_cases hx : x ∈ closedBall (0 : E) 1 <;> by_cases hy : y ∈ closedBall (0 : E) 1
  · rw [indicator_of_mem hx, indicator_of_mem hy]
    exact hw.dist_le_mul x hx y hy
  · exact key x y hx hy
  · rw [dist_comm, dist_comm x]
    exact key y x hy hx
  · rw [indicator_of_notMem hx, indicator_of_notMem hy, dist_self]
    exact mul_nonneg K.coe_nonneg dist_nonneg

end Extension

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x ↦ x + t • W x` is injective when `W` is `K`-Lipschitz and `0 ≤ t`, `t K < 1`. -/
theorem injective_add_smul {W : E → E} {K : NNReal} (hW : LipschitzWith K W) {t : ℝ}
    (ht : 0 ≤ t) (htK : t * K < 1) : Function.Injective fun x => x + t • W x := by
  intro x y hxy
  simp only at hxy
  have h : x - y = t • (W y - W x) := by
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, hxy, add_comm]
  have hle : ‖x - y‖ ≤ t * K * ‖x - y‖ := by
    calc ‖x - y‖ = t * ‖W y - W x‖ := by rw [h, norm_smul, Real.norm_of_nonneg ht]
      _ ≤ t * (K * ‖y - x‖) := by
          gcongr
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact hW.dist_le_mul y x
      _ = t * K * ‖x - y‖ := by rw [norm_sub_rev]; ring
  have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- `x ↦ x + t • W x` is surjective when `W` is `K`-Lipschitz and `0 ≤ t`, `t K < 1`, on a
complete space: `x = y - t • W x` has a solution by Banach's fixed-point theorem. -/
theorem surjective_add_smul [CompleteSpace E] {W : E → E} {K : NNReal} (hW : LipschitzWith K W)
    {t : ℝ} (ht : 0 ≤ t) (htK : t * K < 1) : Function.Surjective fun x => x + t • W x := by
  intro y
  set T : E → E := fun z => y - t • W z
  set k : NNReal := Real.toNNReal t * K with hk
  have hk' : (k : ℝ) = t * K := by rw [hk, NNReal.coe_mul, Real.coe_toNNReal t ht]
  have hT : ContractingWith k T := by
    refine ⟨by rw [← NNReal.coe_lt_coe, hk']; simpa using htK, LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖T a - T b‖ = t * ‖W a - W b‖ := by
          simp only [T]
          rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg ht, norm_sub_rev]
      _ ≤ t * (K * ‖a - b‖) := by
          gcongr
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact hW.dist_le_mul a b
      _ = (k : ℝ) * ‖a - b‖ := by rw [hk', mul_assoc]
  have hE : Nonempty E := ⟨0⟩
  refine ⟨ContractingWith.fixedPoint T hT, ?_⟩
  have hfix := ContractingWith.fixedPoint_isFixedPt (f := T) hT
  simp only [Function.IsFixedPt, T] at hfix
  simp only
  conv_rhs => rw [← sub_add_cancel y (t • W (ContractingWith.fixedPoint T hT))]
  rw [hfix]

/-- **The perturbed map is a bijection of the closed unit ball.** If `W` is `K`-Lipschitz and
zero outside the closed unit ball, and `0 ≤ t` with `t K < 1`, then `x ↦ x + t • W x` is
injective and maps the closed unit ball onto itself. -/
theorem image_closedBall_add_smul [CompleteSpace E] {W : E → E} {K : NNReal}
    (hW : LipschitzWith K W) (hW0 : ∀ x ∉ closedBall (0 : E) 1, W x = 0) {t : ℝ} (ht : 0 ≤ t)
    (htK : t * K < 1) :
    (fun x => x + t • W x) '' closedBall 0 1 = closedBall 0 1 := by
  have hinj := injective_add_smul hW ht htK
  have hsurj := surjective_add_smul hW ht htK
  have hid : ∀ x ∉ closedBall (0 : E) 1, x + t • W x = x := fun x hx => by simp [hW0 x hx]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    by_contra hy
    have : x + t • W x = x + t • W x + t • W (x + t • W x) := by rw [hid _ hy]
    have hxy := hinj (a₁ := x) (a₂ := x + t • W x) (by simpa using this)
    exact hy (by simp only; rw [← hxy]; exact hx)
  · intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨x, ?_, rfl⟩
    by_contra hx
    exact hx (by simpa [hid x hx] using hy)

end Perturbation

end CommunicationComplexity.Brouwer
