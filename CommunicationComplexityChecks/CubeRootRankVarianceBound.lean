import CommunicationComplexity

/-!
# Sanity checks for the variance bound and Part (d) of the preparation lemma

These examples test `CommunicationComplexity.Bounds.CubeRootRank.VarianceBound`:

* the scalar inequality `c - 1 ≤ 1/4 + 5 (c - 1 - log c)` at `c = 1` reads `0 ≤ 1/4`;
* the Hilbert–Schmidt Cauchy–Schwarz inequality is an equality for `Y = X^T`;
* `A^T A ≤ c I ⇒ A A^T ≤ c I` for a row vector, where `A A^T` is `1 × 1`;
* the quadratic form of the evaluation vector for `A = 1` is `‖F^T z_i‖²`;
* Part (d) with `Π = 0` reads `0 ≤ 10 V KL(ρ ‖ λ)`, and with `ρ = λ`, `Π = 1` it reads
  `tr(I - 2I) = -m ≤ 0`;
* the variance bound for a diagonal `A` reads `Var ≤ 4 V ∑ d_k²`.

In the examples for Parts (c) and (d) the dimension is `d = 3` and `m = 2`, so that
`F^T B F = I_m` is possible (`m ≤ d` is necessary).
-/

namespace CommunicationComplexityChecks.CubeRootRankVarianceBound

open Matrix CommunicationComplexity.CubeRootRank

example : (1 : ℝ) - 1 ≤ 1 / 4 + 5 * (1 - 1 - Real.log 1) := sub_one_le_quarter_add one_pos

example (X : Matrix (Fin 2) (Fin 3) ℝ) :
    (X * Xᵀ).trace ^ 2 = (X * Xᵀ).trace * (Xᵀᵀ * Xᵀ).trace := by
  rw [transpose_transpose, sq]

example (A : Matrix Unit (Fin 3) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : (c • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Aᵀ * A).PosSemidef) :
    (c • (1 : Matrix Unit Unit ℝ) - A * Aᵀ).PosSemidef :=
  posSemidef_smul_one_sub_mul_transpose hc h

example (F : Matrix (Fin 3) (Fin 2) ℝ) (z : Fin 4 → Fin 3 → ℝ) (i : Fin 4) :
    evalQuad F 1 z i = (Fᵀ *ᵥ z i) ⬝ᵥ (Fᵀ *ᵥ z i) := by
  simp [evalQuad_def]

/-- Part (d) at `ρ = λ` and `Π = 1`: the left-hand side is `tr(1 - 2 • 1) = -m`. Here
`d = 3` and `m = 2`, so the normalization `F^T B F = I_2` can hold. -/
example {π lam : Fin 4 → ℝ} {V ε : ℝ} {z : Fin 4 → Fin 3 → ℝ} (h : IsObjMin π V ε z lam)
    (hπ : ∀ i, 0 < π i) (hV : 0 < V) (hε : 0 < ε)
    (hfloor : (moment lam z - ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef)
    (F : Matrix (Fin 3) (Fin 2) ℝ) (hF : Fᵀ * moment lam z * F = 1) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) *
      (Fᵀ * moment lam z * F - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace ≤
      10 * V * klSum lam lam :=
  h.trace_mul_sub_two_le hπ hV hε hfloor F hF h.1 1 PosSemidef.one (by simpa using PosSemidef.zero)

/-- Part (d) at `Π = 0` reads `0 ≤ 10 V KL(ρ ‖ λ)`. -/
example {π lam rho : Fin 4 → ℝ} {V ε : ℝ} {z : Fin 4 → Fin 3 → ℝ} (h : IsObjMin π V ε z lam)
    (hπ : ∀ i, 0 < π i) (hV : 0 < V) (hε : 0 < ε)
    (hfloor : (moment lam z - ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef)
    (F : Matrix (Fin 3) (Fin 2) ℝ) (hF : Fᵀ * moment lam z * F = 1) (hrho : IsLaw rho) :
    0 ≤ 10 * V * klSum rho lam := by
  have := h.trace_mul_sub_two_le hπ hV hε hfloor F hF hrho 0 PosSemidef.zero
    (by simpa using PosSemidef.one)
  simpa using this

/-- The variance bound for a diagonal `A`. -/
example {π lam : Fin 4 → ℝ} {V ε : ℝ} {z : Fin 4 → Fin 3 → ℝ} (h : IsObjMin π V ε z lam)
    (hπ : ∀ i, 0 < π i) (hV : 0 < V) (hε : 0 < ε)
    (hfloor : (moment lam z - ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef)
    (F : Matrix (Fin 3) (Fin 2) ℝ) (hF : Fᵀ * moment lam z * F = 1) (d : Fin 2 → ℝ) :
    ∑ i, lam i * (evalQuad F (diagonal d) z i - ∑ j, lam j * evalQuad F (diagonal d) z j) ^ 2 ≤
      4 * V * ∑ k, d k ^ 2 := by
  have := h.variance_le hπ hV hε hfloor F hF (diagonal d) (diagonal_transpose d)
  simpa [diagonal_mul_diagonal, trace_diagonal, sq] using this

end CommunicationComplexityChecks.CubeRootRankVarianceBound
