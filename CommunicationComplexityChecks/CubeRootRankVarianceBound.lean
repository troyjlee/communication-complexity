import CommunicationComplexity
import Mathlib.LinearAlgebra.Matrix.Notation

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
`F^T B F = I_m` is possible (`m ≤ d` is necessary). `joint_instance` at the end exhibits, in
these dimensions, a minimizer together with the floor and a matrix `F` with `F^T B F = I_2`,
so the hypotheses of those examples can hold together.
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

/-! ### A joint instance of the hypotheses of Parts (c) and (d) -/

/-- The uniform prior on four atoms. -/
noncomputable def prior (_ : Fin 4) : ℝ := 1 / 4

/-- The three coordinate vectors of `ℝ³` and the zero vector. -/
def zw (i : Fin 4) (j : Fin 3) : ℝ := if i.val = j.val then 1 else 0

/-- The first two coordinate vectors, as columns. -/
def J : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]

theorem diagonal_moment (w : Fin 4 → ℝ) : moment w zw = diagonal fun j => w j.castSucc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [moment, zw, diagonal_apply, Fin.sum_univ_succ, vecMulVec_apply]

theorem normalized_columns : Jᵀ * J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J, Matrix.mul_apply, one_apply, Fin.sum_univ_succ]

/-- With `V = 100` and `ε = 1/100` a minimizer `w` exists; the first variation bounds each of
its weights below by `1/100`, which is the floor because the second moment is diagonal; and
`F = B^{-1/2} J` satisfies `F^T B F = I_2`. -/
theorem joint_instance :
    ∃ w : Fin 4 → ℝ, ∃ F : Matrix (Fin 3) (Fin 2) ℝ,
      IsObjMin prior 100 (1 / 100) zw w ∧
      (moment w zw - (1 / 100 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef ∧
      Fᵀ * moment w zw * F = 1 := by
  have hpi (i : Fin 4) : 0 < prior i := by norm_num [prior]
  have hprior : IsLaw prior := ⟨fun i => (hpi i).le, by norm_num [prior]⟩
  obtain ⟨w, hw⟩ := exists_isObjMin hpi (V := 100) (by norm_num) (ε := 1 / 100) (by norm_num) zw
  have hM := posDef_regMoment (by norm_num : (0 : ℝ) < 1 / 100) hw.1.1 zw
  have hB := posSemidef_moment hw.1.1 zw
  have hshift : (regMoment (1 / 100) w zw - (1 / 100 : ℝ) • 1).PosSemidef := by
    simpa [regMoment] using hB
  have hL (i : Fin 4) : lev (1 / 100) zw w i ≤ 100 := by
    have hn : zw i ⬝ᵥ zw i ≤ 1 := by
      fin_cases i <;> norm_num [zw, dotProduct, Fin.sum_univ_succ]
    have h := dotProduct_inv_mulVec_le_of_floor hM (by norm_num) hshift (zw i)
    rw [← lev_def] at h
    norm_num at h
    linarith only [hn, h]
  have hlev := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    mul_nonneg (hw.1.1 i) (lev_nonneg (by norm_num : (0 : ℝ) < 1 / 100) zw hw.1.1 i)
  have hkl : 0 ≤ klSum w prior := by
    have h := mul_log_le_sum_mul_log_div hpi hprior.2.le hw.1.1 Finset.univ
    simpa [hw.1.2, klSum] using h
  have mass (i : Fin 4) : 1 / 100 ≤ w i := by
    have h := hw.log_div_add_lev_eq hpi (by norm_num) (by norm_num) i
    have hl : -1 ≤ Real.log (w i / prior i) := by linarith only [hkl, hlev, h, hL i]
    have he := (Real.le_log_iff_exp_le
      (div_pos (hw.pos hpi (by norm_num) (by norm_num) i) (hpi i))).1 hl
    have he1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
    change Real.exp (-1) ≤ w i / (1 / 4) at he
    linarith only [he1, he]
  have hfloor : (moment w zw - (1 / 100 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
    have he : moment w zw - (1 / 100 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        diagonal fun i : Fin 3 => w i.castSucc - 1 / 100 := by
      rw [diagonal_moment]
      ext i j
      by_cases hij : i = j <;> simp [one_apply, hij]
    rw [he]
    exact posSemidef_diagonal_iff.2 fun i => sub_nonneg.2 (mass _)
  have hBd : (moment w zw).PosDef := by
    rw [diagonal_moment]
    exact posDef_diagonal_iff.2 fun i => hw.pos hpi (by norm_num) (by norm_num) _
  obtain ⟨P, hPt, hPP, hPu⟩ := exists_sqrt_of_posDef hBd
  have hF : (P⁻¹ * J)ᵀ * moment w zw * (P⁻¹ * J) = 1 := by
    rw [← hPP, transpose_mul, transpose_nonsing_inv, hPt]
    calc Jᵀ * P⁻¹ * (P * P) * (P⁻¹ * J) = Jᵀ * (P⁻¹ * P) * (P * P⁻¹) * J := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hPu, Matrix.mul_nonsing_inv _ hPu]
          simpa using normalized_columns
  exact ⟨w, P⁻¹ * J, hw, hfloor, hF⟩

end CommunicationComplexityChecks.CubeRootRankVarianceBound
