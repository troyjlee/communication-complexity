import CommunicationComplexity.Bounds.SubpolyRank.Construct.Maps
import CommunicationComplexity.Bounds.SubpolyRank.Heat.ErrorNorm

/-!
# Common matrix facts for the maps of §4.3

The maps of `Construct/Maps.lean` are given by matrices (`matCLM`). These facts about their
entries, adjoints and norms are shared by the files of the construction; each was proved more
than once before the consolidation pass of milestone 6.

* `matCLM_apply`, `ent_matCLM`: a matrix map and its entries;
* `adjoint_apply_ent`: the entries of the adjoint, `(F^* y)_a = ∑_b F_{b a} y_b`;
* `norm_kron_le`: `‖(F ⊗ G) y‖ ≤ ‖F‖ ‖G‖ ‖y‖`;
* `adjoint_anaM_one`: the synthesis `𝒜_u^*(m ⊗ 1^{⊗u})` at `κ` (Luo §4.3, line 631), the sum of
  the entries `synthEntry` with the unit in every external slot.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open Heat Finset
open scoped InnerProductSpace

/-! ### Matrices and adjoints -/

section Mat

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]

theorem matCLM_apply (M : Matrix β α ℝ) (x : EuclideanSpace ℝ α) (b : β) :
    matCLM M x b = ∑ a, M b a * x a := by
  change (M.mulVec x.ofLp) b = _
  simp [Matrix.mulVec, dotProduct]

theorem ent_matCLM (M : Matrix β α ℝ) (b : β) (a : α) : ent (matCLM M) b a = M b a := by
  rw [ent, matCLM_apply]
  simp

/-- The entries of the adjoint: `(F^* y)_a = ∑_b F_{b a} y_b`. -/
theorem adjoint_apply_ent (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (y : EuclideanSpace ℝ β) (a : α) :
    ContinuousLinearMap.adjoint F y a = ∑ b, ent F b a * y b := by
  have h := ContinuousLinearMap.adjoint_inner_right F (EuclideanSpace.single a 1) y
  rw [EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [h]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ent]
  exact sum_congr rfl fun b _ => by ring

end Mat

/-! ### `F ⊗ G` -/

section Kron

variable {α β γ δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] [DecidableEq γ]
  [Fintype δ]

/-- `‖(F ⊗ G) y‖ ≤ ‖F‖ ‖G‖ ‖y‖`. -/
theorem norm_kron_le (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) (y : EuclideanSpace ℝ (α × γ)) :
    ‖kron F G y‖ ≤ ‖F‖ * ‖G‖ * ‖y‖ := by
  have h := ErrorEst.norm_kron_sq_le_left F G y
  have h2 : ∑ c, ‖F (ErrorEst.col c y)‖ ^ 2 ≤ ‖F‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [ErrorEst.norm_sq_prod' y, mul_sum]
    exact sum_le_sum fun c _ => by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm _) 2
  have h3 : ‖kron F G y‖ ^ 2 ≤ (‖F‖ * ‖G‖ * ‖y‖) ^ 2 := by
    calc ‖kron F G y‖ ^ 2 ≤ ‖G‖ ^ 2 * (‖F‖ ^ 2 * ‖y‖ ^ 2) :=
          h.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      _ = (‖F‖ * ‖G‖ * ‖y‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) two_ne_zero).1 h3

end Kron

/-! ### The synthesis at the unit external factors -/

variable {τ : Type} [Fintype τ] [DecidableEq τ] {gr : τ → ℕ} {base : Finset τ} {g : ℕ}

/-- `𝒜_u^*(m ⊗ 1^{⊗u})` at `κ`. -/
theorem adjoint_anaM_one (S : Finset τ) (b : ℕ) (β : ℝ) {u : ℕ}
    (m : EuclideanSpace ℝ (Mon gr S b)) (κ : Fin u → Fin (nB gr base g)) :
    ContinuousLinearMap.adjoint (anaM gr base g S b β u) (tensM m (oneT _ u)) κ =
      ∑ ν : Mon gr S b, synthEntry gr base g β ν.1 (fun _ => none) κ * m ν := by
  rw [adjoint_apply_ent]
  have hone : ∀ q : Fin u → Option (Fin (nB gr base g)),
      oneT (nB gr base g) u q = if q = (fun _ => none) then 1 else 0 := fun q => by simp [oneT]
  simp only [anaM, ent_matCLM, Matrix.of_apply, tensM, hone]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ν _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  simp

end CommunicationComplexity.SubpolyRank.Construct
