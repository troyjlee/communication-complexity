import CommunicationComplexity

/-!
# Sanity checks for the variational core of the preparation lemma

These examples test `CommunicationComplexity.Bounds.CubeRootRank.MarginalVariation`:

* the log-determinant inequality at `N = M`;
* the relative entropy of a law with respect to itself is zero, and the regularized potential
  of the zero vectors is zero;
* with all vectors zero the objective is `KL(λ ‖ π)`, so for a probability law `π` the
  minimizer is `π` itself: the first variation then reads `log(λ_i / π_i) = KL(λ ‖ π)` at
  every atom, which forces `λ = π`;
* the likelihood bound in dimension two reads `log(λ_i / π_i) ≤ KL(λ ‖ π) + 2 / V`.
-/

namespace CommunicationComplexityChecks.CubeRootRankMarginalVariation

open Matrix CommunicationComplexity.CubeRootRank

example {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    Real.log M.det - Real.log M.det ≤ (M⁻¹ * (M - M)).trace := by
  exact log_det_sub_log_det_le hM hM

example (rho : Fin 3 → ℝ) : klSum rho rho = 0 := by
  simp only [klSum_def]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : rho i = 0
  · simp [h]
  · simp [div_self h]

example (ε : ℝ) (lam : Fin 3 → ℝ) : regPot ε (fun _ => (0 : Fin 2 → ℝ)) lam = 0 := by
  simp [regPot_def, moment_def]

/-- With zero vectors the minimizer of the objective is `π`. -/
example {π lam : Fin 3 → ℝ} (hπ : ∀ i, 0 < π i) (hsum : ∑ i, π i = 1) {V ε : ℝ} (hV : 0 < V)
    (hε : 0 < ε) (h : IsObjMin π V ε (fun _ => (0 : Fin 2 → ℝ)) lam) : lam = π := by
  have hlev : ∀ i, lev ε (fun _ => (0 : Fin 2 → ℝ)) lam i = 0 := fun i => by simp [lev_def]
  have h1 := fun i => h.log_div_add_lev_eq hπ hV hε i
  simp only [hlev, zero_div, add_zero, mul_zero, Finset.sum_const_zero] at h1
  have hpos := fun i => h.pos hπ hV hε i
  -- `lam i = π i * exp c` for all `i`, and both sum to one
  have h2 : ∀ i, lam i = π i * Real.exp (klSum lam π) := fun i => by
    have hne := (hπ i).ne'
    rw [← h1 i, Real.exp_log (div_pos (hpos i) (hπ i))]
    field_simp
  have h3 : Real.exp (klSum lam π) = 1 := by
    have := h.1.2
    simp only [h2] at this
    rw [← Finset.sum_mul, hsum, one_mul] at this
    convert this using 2
  funext i
  have := h2 i
  rw [h3, mul_one] at this
  exact this

/-- A minimizer exists on a nonempty support. -/
example {π : Fin 3 → ℝ} (hπ : ∀ i, 0 < π i) (z : Fin 3 → Fin 2 → ℝ) :
    ∃ lam, IsObjMin π 1 1 z lam :=
  exists_isObjMin hπ one_pos one_pos z

/-- The likelihood bound at a minimizer. -/
example {π lam : Fin 3 → ℝ} (hπ : ∀ i, 0 < π i) {V ε : ℝ} (hV : 0 < V) (hε : 0 < ε)
    (z : Fin 3 → Fin 2 → ℝ) (h : IsObjMin π V ε z lam) (i : Fin 3) :
    Real.log (lam i / π i) ≤ klSum lam π + 2 / V := by
  simpa using h.log_div_le hπ hV hε i

end CommunicationComplexityChecks.CubeRootRankMarginalVariation
