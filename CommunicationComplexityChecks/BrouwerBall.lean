import CommunicationComplexity

/-!
# Checks for Brouwer's fixed-point theorem

These test `CommunicationComplexity/Analysis/Brouwer/` and
`CommunicationComplexity/Bounds/SubpolyRank/BrouwerBall.lean`:

* the pinned `BrouwerBall` is proved (`brouwerBall`), and the general theorem applies to any
  closed ball, here one of radius `2` about an arbitrary center of `ℝ³`, and to finite products
  of closed unit balls of `ℝⁿ` (the closed unit ball of `Fin k → ℝⁿ` with the sup norm);
* the hypotheses matter: the conclusion fails for the open unit ball (the map
  `x ↦ (x + e₀) / 2` of `ℝ¹` has its only fixed point `e₀` on the sphere) and for the unit sphere
  (the antipodal map).
-/

namespace CommunicationComplexityChecks.BrouwerBall

open Metric Set CommunicationComplexity

example : SubpolyRank.BrouwerBall := SubpolyRank.brouwerBall

/-- Brouwer's theorem for a ball of radius `2` about any center of `ℝ³`. -/
example (c : EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hg : ContinuousOn g (closedBall c 2)) (hm : MapsTo g (closedBall c 2) (closedBall c 2)) :
    ∃ x ∈ closedBall c 2, g x = x :=
  Brouwer.exists_fixedPoint_closedBall c (by norm_num) g hg hm

/-- The normed-space form covers finite products of closed unit balls of `ℝⁿ`: the closed unit
ball of `Fin k → ℝⁿ` (sup norm) is their product. -/
example (k n : ℕ) (g : (Fin k → EuclideanSpace ℝ (Fin n)) → Fin k → EuclideanSpace ℝ (Fin n))
    (hg : ContinuousOn g (univ.pi fun _ => closedBall 0 1))
    (hm : MapsTo g (univ.pi fun _ => closedBall 0 1) (univ.pi fun _ => closedBall 0 1)) :
    ∃ x ∈ univ.pi (fun _ : Fin k => closedBall (0 : EuclideanSpace ℝ (Fin n)) 1), g x = x := by
  have hB : closedBall (0 : Fin k → EuclideanSpace ℝ (Fin n)) 1 =
      univ.pi fun _ => closedBall 0 1 := closedBall_pi _ zero_le_one
  rw [← hB] at hg hm ⊢
  exact Brouwer.exists_fixedPoint_closedBall_of_normedSpace 0 zero_le_one g hg hm

/-- The closed ball cannot be replaced by the open ball: `x ↦ (x + e₀) / 2` is a continuous map
of the open unit ball of `ℝ¹` into itself without a fixed point in it. -/
theorem not_fixedPoint_ball :
    ∃ g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1), Continuous g ∧
      MapsTo g (ball 0 1) (ball 0 1) ∧ ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1, g x ≠ x := by
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨fun x => (1 / 2 : ℝ) • (x + e), by fun_prop, fun x hx => ?_, fun x hx hfix => ?_⟩
  · rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := norm_add_le x e
    linarith
  · have hxe : x = e := by
      have h2 := congrArg (fun y => (2 : ℝ) • y) hfix
      simp only [smul_smul] at h2
      norm_num at h2
      rw [two_smul] at h2
      exact (add_left_cancel h2).symm
    rw [mem_ball_zero_iff, hxe, he] at hx
    exact lt_irrefl 1 hx

/-- The ball cannot be replaced by the sphere: the antipodal map has no fixed point on it. -/
theorem not_fixedPoint_sphere (n : ℕ) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), Continuous g ∧
      MapsTo g (sphere 0 1) (sphere 0 1) ∧
      ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g x ≠ x := by
  refine ⟨fun x => -x, continuous_neg, fun x hx => by simpa using hx, fun x hx hfix => ?_⟩
  have hx0 : x = 0 := by
    have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rw 1 [← hfix]; exact neg_add_cancel x
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  rw [mem_sphere_zero_iff_norm, hx0, norm_zero] at hx
  exact zero_ne_one hx

end CommunicationComplexityChecks.BrouwerBall
