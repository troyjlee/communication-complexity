import CommunicationComplexity

/-!
# Sanity checks for the second variation in the preparation lemma

These examples test `CommunicationComplexity.Bounds.CubeRootRank.SecondVariation`:

* the second-order bounds for the logarithm are equalities at `x = 0`;
* the spectral sums of the zero matrix and of a `1 × 1` matrix: `det(1 + t s) = 1 + t s`;
* the hypothesis `E_λ[f] = 0` is met by every centered function `g - E_λ[g]`, so the second
  variation bounds `tr[M⁻¹ H M⁻¹ H]` by `V` times the variance of `g`;
* with all vectors zero both sides of the second variation are `0 ≤ V E_λ[f²]`.
-/

namespace CommunicationComplexityChecks.CubeRootRankSecondVariation

open Matrix CommunicationComplexity.CubeRootRank

example : (0 : ℝ) ^ 2 / 2 - 2 * |(0 : ℝ)| ^ 3 = 0 - Real.log (1 + 0) := by simp

example : (1 + (0 : ℝ)) * Real.log (1 + 0) = 0 + (0 : ℝ) ^ 2 / 2 + 4 * |(0 : ℝ)| ^ 3 := by simp

example (s t : ℝ) : (1 + t • (Matrix.of fun _ _ : Unit => s)).det = 1 + t * s := by
  simp [det_unique]

example : ∃ μ : Fin 2 → ℝ, (0 : Matrix (Fin 2) (Fin 2) ℝ).trace = ∑ j, μ j ∧
    ((0 : Matrix (Fin 2) (Fin 2) ℝ) * 0).trace = ∑ j, μ j ^ 2 ∧
    ∀ t : ℝ, (1 + t • (0 : Matrix (Fin 2) (Fin 2) ℝ)).det = ∏ j, (1 + t * μ j) :=
  exists_spectral_sums (by simp [Matrix.IsHermitian])

/-- The second variation for a centered function. -/
example {π lam : Fin 3 → ℝ} {V ε : ℝ} {z : Fin 3 → Fin 2 → ℝ} (h : IsObjMin π V ε z lam)
    (hπ : ∀ i, 0 < π i) (hV : 0 < V) (hε : 0 < ε) (g : Fin 3 → ℝ) :
    ((regMoment ε lam z)⁻¹ * moment (fun i => lam i * (g i - ∑ j, lam j * g j)) z *
        ((regMoment ε lam z)⁻¹ * moment (fun i => lam i * (g i - ∑ j, lam j * g j)) z)).trace ≤
      V * ∑ i, lam i * (g i - ∑ j, lam j * g j) ^ 2 := by
  refine h.trace_inv_mul_moment_sq_le hπ hV hε _ ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.1.2, one_mul, sub_self]

/-- With zero vectors the left-hand side vanishes. -/
example (ε : ℝ) (lam f : Fin 3 → ℝ) :
    ((regMoment ε lam fun _ => (0 : Fin 2 → ℝ))⁻¹ *
      moment (fun i => lam i * f i) (fun _ => (0 : Fin 2 → ℝ)) *
      ((regMoment ε lam fun _ => (0 : Fin 2 → ℝ))⁻¹ *
        moment (fun i => lam i * f i) (fun _ => (0 : Fin 2 → ℝ)))).trace = 0 := by
  simp [moment_def]

end CommunicationComplexityChecks.CubeRootRankSecondVariation
