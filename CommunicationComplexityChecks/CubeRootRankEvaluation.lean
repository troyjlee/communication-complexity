import CommunicationComplexity

/-!
# Sanity checks for the evaluation vectors

These examples test `CommunicationComplexity.Bounds.CubeRootRank.Evaluation`:

* for `C = 1` the evaluation vector is the sign vector itself, and for a single column `C` it
  is one linear combination of the coordinates;
* `‖G^T x‖² ≤ ‖x‖² / η` at `B = 1`, `G = 1`, `η = 1` reads `‖x‖² ≤ ‖x‖²`, so the constant
  cannot be improved;
* the span representation on a two-element subset;
* **a concrete instance** of Part (b): one index, the sign vector `(1)`, the prior `π = 1`,
  `N = 1000`, `V = 1`, and `C = (1)`. The minimizing law is the point mass, so
  `E_lam[e e^T] = (1)` is proved, and the bound reads `1 ≤ N^{20}`. Every hypothesis of
  `IsSupportMin.spanEval_dotProduct_le` is proved.
-/

namespace CommunicationComplexityChecks.CubeRootRankEvaluation

open Matrix CommunicationComplexity.CubeRootRank

example (u : Fin 3 → Fin 2 → ℤ) (i : Fin 3) :
    spanEval u (1 : Matrix (Fin 2) (Fin 2) ℝ) i = castVec (u i) := by
  simp [spanEval_def]

example (u : Fin 3 → Fin 2 → ℤ) (C : Matrix (Fin 2) Unit ℝ) (i : Fin 3) :
    spanEval u C i () = C 0 () * (u i 0 : ℝ) + C 1 () * (u i 1 : ℝ) := by
  simp [spanEval_apply, Fin.sum_univ_two]

example (x : Fin 3 → ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ x) ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ x) ≤
      (1 : ℝ)⁻¹ * (x ⬝ᵥ x) :=
  dotProduct_transpose_mulVec_le_of_floor (B := (1 : Matrix (Fin 3) (Fin 3) ℝ)) one_pos
    (by simpa using PosSemidef.zero) (by simp) x

example (u : Fin 3 → Fin 2 → ℤ) (F : SupportFrame u {0, 1}) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    (F.evalMat C)ᵀ *ᵥ F.vec 1 = spanEval u C 1 :=
  F.evalMat_transpose_mulVec_vec C (by decide)

/-! ### A concrete instance of Part (b) -/

/-- One index, the sign vector `(1)`, the prior `π = 1`, `N = 1000`, `V = 1`, `C = (1)`. -/
example :
    ∃ (Fr : ∀ E : Finset Unit, E.Nonempty → SupportFrame (fun _ _ : Unit => (1 : ℤ)) E)
      (E : Finset Unit) (hE : E.Nonempty) (lam : Unit → ℝ),
      IsSupportMin Fr (fun _ => 1) 1 (((1000 : ℕ) : ℝ)⁻¹ ^ 100)
        (Real.log (2 * (1000 : ℕ) + 2)) E hE lam ∧
      moment (fun i : E => lam i) (fun i : E =>
        spanEval (fun _ _ : Unit => (1 : ℤ)) (1 : Matrix Unit Unit ℝ) i) = 1 ∧
      ∀ i ∈ E, spanEval (fun _ _ : Unit => (1 : ℤ)) (1 : Matrix Unit Unit ℝ) i ⬝ᵥ
        spanEval (fun _ _ : Unit => (1 : ℤ)) (1 : Matrix Unit Unit ℝ) i ≤
          ((1000 : ℕ) : ℝ) ^ 20 := by
  let Fr : ∀ E : Finset Unit, E.Nonempty → SupportFrame (fun _ _ : Unit => (1 : ℤ)) E :=
    fun E hE => (exists_supportFrame _ hE).some
  obtain ⟨E, hE, lam, g⟩ := exists_isSupportMin Fr (π := fun _ => (1 : ℝ)) (fun _ => one_pos)
    (V := 1) one_pos (ε := ((1000 : ℕ) : ℝ)⁻¹ ^ 100) (by positivity)
    (Real.log (2 * (1000 : ℕ) + 2))
  have hl : lam () = 1 := by simpa using g.1.2
  have hC : moment (fun i : E => lam i) (fun i : E =>
      spanEval (fun _ _ : Unit => (1 : ℤ)) (1 : Matrix Unit Unit ℝ) i) = 1 := by
    rw [← moment_restrict g.2.1 fun i =>
      spanEval (fun _ _ : Unit => (1 : ℤ)) (1 : Matrix Unit Unit ℝ) i]
    ext a b
    simp [moment_def, hl, spanEval_def, vecMulVec_apply, castVec]
  exact ⟨Fr, E, hE, lam, g, hC, fun i hi =>
    g.spanEval_dotProduct_le (N := 1000) le_rfl (by simp) rfl rfl (fun _ => one_pos) (by simp)
      le_rfl (by norm_num) (fun _ _ => by simp) 1 hC hi⟩

end CommunicationComplexityChecks.CubeRootRankEvaluation
