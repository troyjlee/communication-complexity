import CommunicationComplexity.Bounds.CubeRootRank.TransportPotential

/-!
# One step of the transport potential

Song–Zhang, Lemma "From local predictions to a rectangle", the first estimate of the proof. At a
state `(μ_X, D)` with `r_0 > 1/2` choose a maximizing index `j < L` of `2^{-j} r_j` (so
`R = 2^{-j} r_j`), `c = a_j a_{j+1}/(a_j - a_{j+1})` and the coupling `π = coupling μ_X c z` of
`OverlapScale.lean`. Each anchor `x` with `μ_X(x) > 0` proposes the state
`μ'_x(i) = π_{ix}/μ_X(x)`, `D'_x = D + λ_L^{-2} J_{x,t}^* J_{x,t}`, and
`E_{x∼μ_X}[F(μ'_x, D'_x)] ≤ F(μ_X, D) - R/20`.

## Setting

As in `TransportPotential.lean`. `D` enters through a factor `U` with `U U^T = D⁻¹` (the paper's
`U = D^{-1/2}`), and the new state through any `U'_x` with `U'_x U'_x^T = D'_x⁻¹`.

## Results

* `pot_log_det_drop`: for `B : m × ι`, `λ > 0`, an orthogonal projection `Q` and `Y ⪰ 1 + Q`,
  `log det(1 + λ^{-2} B Y⁻¹ B^T) ≤ log det(1 + λ^{-2} B B^T) - tr(Q P)/4`, where `P` is the
  spectral projection of `B^T B` for the eigenvalues at least `λ²`. The proof is the tangent
  bound for the concave `log det` (`log_det_sub_log_det_le` in `MarginalVariation.lean`) at
  `M = 1 + λ^{-2} B B^T`, with `Θ = 1 - Y⁻¹ ⪰ Q/2` (`pot_inv_le_inv`, `pot_inv_one_add_proj`)
  and `λ^{-2} B^T M⁻¹ B ⪰ P/2` (`pot_half_specProj_le`, through the push-through identity).
  For `Q = 0` it says that the term does not increase.
* `transportLogDet_eq`: the determinant identity on the output space,
  `log det(1 + λ^{-2} (J U)^T (J U)) = log det(1 + λ^{-2} J U U^T J^T)`
  (Mathlib's `Matrix.det_one_add_mul_comm`); `transportPot_congr`: among factors with the same
  number of columns, `F` depends on `U` only through `U U^T` (the number of columns fixes `L`,
  the `a_j` and the `λ_j`; padding `U` with zero columns can change `F`).
* `pot_mul_inv_mul_transpose_eq`: `U (1 + c U^T G U)⁻¹ U^T = (D + c G)⁻¹` when `U U^T = D⁻¹`;
  this is the paper's `D'^{-1} = U (I + λ_L^{-2} A_x)^{-1} U`.
* `transportLogDet_le_of_mul_transpose`: the drop of one term.
* `transportPot_step_of_factor`: `∑_x F(π_{·x}, U'_x) ≤ F(μ, U) - 2^{-j} r_j / 20`.
* `transportPot_step`: the statement of the paper: `j < L`, each `μ'_x` is a probability law,
  and `∑_{x : μ_x > 0} μ_x F(μ'_x, D'_x) ≤ F(μ, D) - R/20`. `exists_transportPot_step`: a
  maximizing index exists, with the decrease at it.
* `exists_transportStep_factor`: the factors `U'_x` exist (for instance `D'^{-1/2}_x`).

## Differences from the paper

* `D` is any positive definite matrix (the paper has `D ⪰ I`, which the step does not use), and
  `U`, `U'_x` are any square (`d × d`) factors with `U U^T = D⁻¹`, `U'_x U'_x^T = D'_x⁻¹`; the
  paper has `U = D^{-1/2}`. The ranks `r_j` are those of the given `U`.
* The hypothesis `μ_X{i : P_{i0} ≠ 0} > 1/2` is replaced by its consequence `r_0 > 1/2`
  (`half_lt_scaleRank_zero`), and the maximizing index `j ≤ L` is a hypothesis, as in
  `scaleProj_overlap_ge`; `j < L` is a conclusion. `d ≥ 1` is not assumed: it follows from
  `r_0 > 1/2`, so `λ_L > 0` and the inverse `(λ_L²)⁻¹` in the update is a true inverse.
* The expectation `E_{x∼μ_X}` is the sum over the anchors with `μ_X(x) > 0`; the division
  `π_{ix}/μ_X(x)` appears only there. `transportPot_step_of_factor` states the bound with the
  unnormalized weights `π_{·x}`: `F` is linear in the row law (`transportPot_eq_sum`), and the
  column `π_{·x}` vanishes when `μ_X(x) = 0`.
* The points `z` are any distinct points of a real inner product space, `S` is any matrix and
  `t > 0`. No operator bound, no bound on `‖W s_h‖` and no relation between `d` and `n` is used.
* The paper's two steps "`Θ_x ⪰ Q_x/2`" and "the decrease at level `j` is at least
  `tr[Θ_x B^*(λ_j² + B B^*)⁻¹ B] ≥ tr[Q_x P_i]/4`" are proved in the output space `ℝ^X` of `B`:
  the tangent bound is applied to `log det(1 + λ^{-2} B B^T)`, and the paper's `Θ_x` is
  `1 - Y_x⁻¹` with `Y_x = 1 + λ_L^{-2} A_x`.

## Not proved

The rest of the proof of the lemma "From local predictions to a rectangle" is not in this file:
the truncation of the conditional laws, the choice of one anchor with likelihood ratio at most
`8 N n^{40}` and decrease at least `R/40`, the bound on the number of updates (in
`TransportTruncation.lean` and `TransportIteration.lean`), the terminal rectangle (in
`TerminalRectangle.lean`) and their assembly (`TransportRectangle.lean`).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

/-! ### Matrix tools -/

section Tools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(1 + Q)⁻¹ = 1 - Q/2` for an idempotent `Q`. -/
theorem pot_inv_one_add_proj {Q : Matrix ι ι ℝ} (hQQ : Q * Q = Q) :
    (1 + Q)⁻¹ = 1 - (1 / 2 : ℝ) • Q := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_smul, hQQ]
  module

/-- **The weight of the large singular values.** For `B : m × ι` and `λ > 0`,
`P/2 ≤ λ^{-2} B^T (1 + λ^{-2} B B^T)⁻¹ B`, where `P` is the spectral projection of `B^T B` for
the eigenvalues at least `λ²`. (The right side is `f(B^T B)` with `f(g) = g/(λ² + g)`.) -/
theorem pot_half_specProj_le {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m ι ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (1 / 2 : ℝ) • specProj (Bᵀ * B) (lam ^ 2) ≤
      (lam ^ 2)⁻¹ • (Bᵀ * (1 + (lam ^ 2)⁻¹ • (B * Bᵀ))⁻¹ * B) := by
  set c : ℝ := (lam ^ 2)⁻¹ with hc_def
  have hc : 0 < c := by positivity
  have hBB : (Bᵀ * B).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self B
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hBB' : (B * Bᵀ).PosSemidef := by
    have := posSemidef_self_mul_conjTranspose B
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hMm : (1 + c • (B * Bᵀ)).PosDef := PosDef.one.add_posSemidef (hBB'.smul hc.le)
  have hMk : (1 + c • (Bᵀ * B)).PosDef := PosDef.one.add_posSemidef (hBB.smul hc.le)
  have hMmu : IsUnit (1 + c • (B * Bᵀ)).det := hMm.det_pos.ne'.isUnit
  have hMku : IsUnit (1 + c • (Bᵀ * B)).det := hMk.det_pos.ne'.isUnit
  -- the push-through identity
  have hpush : Bᵀ * (1 + c • (B * Bᵀ))⁻¹ = (1 + c • (Bᵀ * B))⁻¹ * Bᵀ := by
    have e : (1 + c • (Bᵀ * B)) * Bᵀ = Bᵀ * (1 + c • (B * Bᵀ)) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc]
    calc Bᵀ * (1 + c • (B * Bᵀ))⁻¹
        = (1 + c • (Bᵀ * B))⁻¹ * ((1 + c • (Bᵀ * B)) * Bᵀ) * (1 + c • (B * Bᵀ))⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMku, Matrix.one_mul]
      _ = (1 + c • (Bᵀ * B))⁻¹ * Bᵀ := by
          rw [e, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMmu,
            Matrix.mul_one]
  obtain ⟨O, g, hO1, hO2, hg, hMg, hP⟩ := exists_specProj_frame hBB
  have hinv : (1 + c • (Bᵀ * B))⁻¹ = O * diagonal (fun k => (1 + c * g k)⁻¹) * Oᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hMg, pot_one_add_smul_conjDiag hO2, conjDiag_mul hO1, ← conjDiag_one hO2]
    congr 3
    funext k
    have : 0 < 1 + c * g k := by have := mul_nonneg hc.le (hg k); linarith
    exact inv_mul_cancel₀ this.ne'
  rw [hpush, Matrix.mul_assoc, hinv, hP, hMg, conjDiag_mul hO1, smul_conjDiag, smul_conjDiag,
    Matrix.le_iff, conjDiag_sub]
  refine conjDiag_posSemidef O fun k => ?_
  have h1 : 0 ≤ c * g k := mul_nonneg hc.le (hg k)
  have h2 : 0 < 1 + c * g k := by linarith
  split_ifs with h
  · have h3 : 1 ≤ c * g k := by
      rw [hc_def, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    rw [← mul_assoc, mul_comm c, mul_assoc, ← div_eq_inv_mul, le_sub_iff_add_le, zero_add,
      le_div_iff₀ h2]
    linarith
  · rw [mul_zero, sub_zero]
    exact mul_nonneg hc.le (mul_nonneg (inv_nonneg.2 h2.le) (hg k))

/-- **The log-determinant drop.** Let `B : m × ι`, `λ > 0`, `Q` an orthogonal projection and
`Y ≥ 1 + Q`. With `P` the spectral projection of `B^T B` for the eigenvalues at least `λ²`:
`log det(1 + λ^{-2} B Y⁻¹ B^T) ≤ log det(1 + λ^{-2} B B^T) - tr(Q P)/4`.
The proof is the tangent bound for the concave `log det` at `1 + λ^{-2} B B^T`, with
`Θ = 1 - Y⁻¹ ≥ Q/2` and `λ^{-2} B^T (1 + λ^{-2} B B^T)⁻¹ B ≥ P/2`. For `Q = 0` this says that
`Y ≥ 1` does not increase the log determinant. -/
theorem pot_log_det_drop {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m ι ℝ)
    {lam : ℝ} (hlam : 0 < lam) {Y Q : Matrix ι ι ℝ} (hQt : Qᵀ = Q) (hQQ : Q * Q = Q)
    (hY : 1 + Q ≤ Y) :
    Real.log (1 + (lam ^ 2)⁻¹ • (B * Y⁻¹ * Bᵀ)).det ≤
      Real.log (1 + (lam ^ 2)⁻¹ • (B * Bᵀ)).det -
        (Q * specProj (Bᵀ * B) (lam ^ 2)).trace / 4 := by
  set c : ℝ := (lam ^ 2)⁻¹ with hc_def
  have hc : 0 < c := by positivity
  have hQ : Q.PosSemidef := proj_posSemidef hQt hQQ
  have h1Q : (1 + Q).PosDef := PosDef.one.add_posSemidef hQ
  have hYpd : Y.PosDef := by
    have := h1Q.add_posSemidef (Matrix.le_iff.1 hY)
    rwa [add_sub_cancel] at this
  have hYinv : Y⁻¹ ≤ 1 - (1 / 2 : ℝ) • Q := by
    rw [← pot_inv_one_add_proj hQQ]
    exact pot_inv_le_inv h1Q hY
  set Θ : Matrix ι ι ℝ := 1 - Y⁻¹ with hΘ_def
  have hΘQ : ((1 / 2 : ℝ) • Q) ≤ Θ := by
    rw [Matrix.le_iff] at hYinv ⊢
    have e : Θ - (1 / 2 : ℝ) • Q = 1 - (1 / 2 : ℝ) • Q - Y⁻¹ := by rw [hΘ_def]; abel
    rwa [e]
  have hΘ : Θ.PosSemidef := by
    have := (hQ.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add (Matrix.le_iff.1 hΘQ)
    rwa [add_sub_cancel] at this
  have hBB' : (B * Bᵀ).PosSemidef := by
    have := posSemidef_self_mul_conjTranspose B
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hBYB : (B * Y⁻¹ * Bᵀ).PosSemidef := by
    have := hYpd.inv.posSemidef.mul_mul_conjTranspose_same B
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  set M : Matrix m m ℝ := 1 + c • (B * Bᵀ) with hM_def
  have hM : M.PosDef := PosDef.one.add_posSemidef (hBB'.smul hc.le)
  have hM' : (1 + c • (B * Y⁻¹ * Bᵀ)).PosDef := PosDef.one.add_posSemidef (hBYB.smul hc.le)
  have htan := log_det_sub_log_det_le hM hM'
  have hdiff : 1 + c • (B * Y⁻¹ * Bᵀ) - M = -(c • (B * Θ * Bᵀ)) := by
    rw [hM_def, hΘ_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_sub]
    abel
  have htr : (M⁻¹ * (1 + c • (B * Y⁻¹ * Bᵀ) - M)).trace =
      -(Θ * (c • (Bᵀ * M⁻¹ * B))).trace := by
    rw [hdiff, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [htr] at htan
  set P := specProj (Bᵀ * B) (lam ^ 2) with hP_def
  have hBB : (Bᵀ * B).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self B
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hPpsd : P.PosSemidef :=
    proj_posSemidef (specProj_transpose hBB _) (specProj_mul_self hBB _)
  have hN := pot_half_specProj_le B hlam
  rw [← hc_def, ← hM_def, ← hP_def] at hN
  have t1 : 0 ≤ (Θ * (c • (Bᵀ * M⁻¹ * B) - (1 / 2 : ℝ) • P)).trace :=
    trace_mul_nonneg_of_posSemidef hΘ (Matrix.le_iff.1 hN)
  have t2 : 0 ≤ ((Θ - (1 / 2 : ℝ) • Q) * P).trace :=
    trace_mul_nonneg_of_posSemidef (Matrix.le_iff.1 hΘQ) hPpsd
  rw [Matrix.mul_sub, Matrix.trace_sub] at t1
  rw [Matrix.sub_mul, Matrix.trace_sub] at t2
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at htan t1 t2
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Multiplying a Loewner inequality by `c ≥ 0`. -/
theorem pot_smul_le_smul {A B : Matrix ι ι ℝ} (h : A ≤ B) {c : ℝ} (hc : 0 ≤ c) :
    c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.1 h).smul hc

/-- **The change of coordinates for an update of `D`.** If `U U^T = D⁻¹` for a positive definite
`D`, `G ⪰ 0` and `c ≥ 0`, then `U (1 + c U^T G U)⁻¹ U^T = (D + c G)⁻¹`. -/
theorem pot_mul_inv_mul_transpose_eq {D U G : Matrix ι ι ℝ} (hD : D.PosDef)
    (hU : U * Uᵀ = D⁻¹) (hG : G.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    U * (1 + c • (Uᵀ * G * U))⁻¹ * Uᵀ = (D + c • G)⁻¹ := by
  have hDu : IsUnit D.det := hD.det_pos.ne'.isUnit
  have hUu : IsUnit U.det := by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    have h1 := hD.inv.det_pos
    rw [← hU, det_mul, det_transpose, h, zero_mul] at h1
    exact lt_irrefl 0 h1
  have hUDU : Uᵀ * D * U = 1 := by
    have h1 : D * U * Uᵀ = 1 := by rw [Matrix.mul_assoc, hU, Matrix.mul_nonsing_inv _ hDu]
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.1 h1
  set K := 1 + c • (Uᵀ * G * U) with hK_def
  have hK : K.PosDef := by
    have := (hG.conjTranspose_mul_mul_same U).smul hc
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact PosDef.one.add_posSemidef this
  have hKu : IsUnit K.det := hK.det_pos.ne'.isUnit
  have hKe : Uᵀ * (D + c • G) * U = K := by
    rw [Matrix.mul_add, Matrix.add_mul, hUDU, Matrix.mul_smul, Matrix.smul_mul]
  have h1 : U * K⁻¹ * Uᵀ * (D + c • G) * U = U := by
    calc U * K⁻¹ * Uᵀ * (D + c • G) * U = U * K⁻¹ * (Uᵀ * (D + c • G) * U) := by
          simp only [Matrix.mul_assoc]
      _ = U := by rw [hKe, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hKu, Matrix.mul_one]
  have h2 : U * K⁻¹ * Uᵀ * (D + c • G) = 1 :=
    calc U * K⁻¹ * Uᵀ * (D + c • G)
        = U * K⁻¹ * Uᵀ * (D + c • G) * U * U⁻¹ := by
          rw [Matrix.mul_assoc _ U, Matrix.mul_nonsing_inv _ hUu, Matrix.mul_one]
      _ = 1 := by rw [h1, Matrix.mul_nonsing_inv _ hUu]
  exact (Matrix.inv_eq_left_inv h2).symm

/-- A factor `V` with `V V^T = D⁻¹` exists for every positive definite `D` (the paper's
`V = D^{-1/2}`). -/
theorem pot_exists_mul_transpose_eq_inv {D : Matrix ι ι ℝ} (hD : D.PosDef) :
    ∃ V : Matrix ι ι ℝ, V * Vᵀ = D⁻¹ := by
  have h0 : (0 : Matrix ι ι ℝ) ≤ D⁻¹ := Matrix.nonneg_iff_posSemidef.2 hD.inv.posSemidef
  have hRt : (CFC.sqrt D⁻¹)ᵀ = CFC.sqrt D⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg D⁻¹)).1
  exact ⟨CFC.sqrt D⁻¹, by rw [hRt]; exact CFC.sqrt_mul_sqrt_self _ h0⟩

end Tools

/-! ### The potential at the updated state -/

section Step

variable {X ι κ E : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E]

/-- **The determinant identity on the output space.**
`log det(1 + λ^{-2} (J U)^T (J U)) = log det(1 + λ^{-2} J (U U^T) J^T)`, by the
Weinstein–Aronszajn identity `det(1 + A B) = det(1 + B A)`. -/
theorem transportLogDet_eq (a : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ)
    (lam : ℝ) (i : X) :
    transportLogDet a z S U lam i =
      Real.log (1 + (lam ^ 2)⁻¹ • (interp a z S i * (U * Uᵀ) * (interp a z S i)ᵀ)).det := by
  rw [transportLogDet, levelGram, ← Matrix.smul_mul, det_one_add_mul_comm, Matrix.mul_smul,
    transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **The potential depends on `U` only through `U U^T`** among factors with the same number
of columns (in the paper `U U^T = D⁻¹`), so `F(μ, D)` is well defined once the number of columns
is fixed (e.g. square `U`). -/
theorem transportPot_congr (μ : X → ℝ) (t : ℝ) (z : X → E) (S : Matrix X ι ℝ)
    {U V : Matrix ι κ ℝ} (h : U * Uᵀ = V * Vᵀ) :
    transportPot μ t z S U = transportPot μ t z S V := by
  simp only [transportPot, transportLogDet_eq, h]

/-- **The drop of one term.** If `V V^T = U Y⁻¹ U^T` with `Y ⪰ 1 + Q` for an orthogonal
projection `Q`, and `λ > 0`, then
`log det(1 + λ^{-2} (J V)^T (J V)) ≤ log det(1 + λ^{-2} (J U)^T (J U)) - tr(Q P)/4`, where `P`
is the right singular projection of `J U` for the values at least `λ`. -/
theorem transportLogDet_le_of_mul_transpose {a lam : ℝ} (hlam : 0 < lam) (z : X → E)
    (S : Matrix X ι ℝ) {U V : Matrix ι κ ℝ} {Y Q : Matrix κ κ ℝ} (hQt : Qᵀ = Q)
    (hQQ : Q * Q = Q) (hY : 1 + Q ≤ Y) (hV : V * Vᵀ = U * Y⁻¹ * Uᵀ) (i : X) :
    transportLogDet a z S V lam i ≤
      transportLogDet a z S U lam i - (Q * levelProj a z S U lam i).trace / 4 := by
  have h := pot_log_det_drop (interp a z S i * U) hlam hQt hQQ hY
  rw [transportLogDet_eq, transportLogDet_eq a z S U, hV]
  have e1 : interp a z S i * (U * Y⁻¹ * Uᵀ) * (interp a z S i)ᵀ =
      interp a z S i * U * Y⁻¹ * (interp a z S i * U)ᵀ := by
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  have e2 : interp a z S i * (U * Uᵀ) * (interp a z S i)ᵀ =
      interp a z S i * U * (interp a z S i * U)ᵀ := by
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [e1, e2]
  exact h

end Step

/-! ### One update -/

section Update

variable {X ι κ E : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One update of the potential, for a factor of the new `D`.** Let `μ` be a probability law
with `r_0 > 1/2`, let `j ≤ L` maximize `2^{-j} r_j`, and let `π = coupling μ c z` with
`c = a_j a_{j+1}/(a_j - a_{j+1})`. For each anchor `x` let `U'_x` satisfy
`U'_x U'_x^T = U (1 + λ_L^{-2} A_x)⁻¹ U^T` with `A_x = (J_{x,t} U)^T (J_{x,t} U)` (this is
`D'^{-1}` for `D' = D + λ_L^{-2} J_{x,t}^T J_{x,t}` when `U U^T = D⁻¹`, see
`transportPot_step`). Then `∑_x F(π_{·x}, U'_x) ≤ F(μ, U) - 2^{-j} r_j / 20`, where
`F(π_{·x}, ·)` is the potential with the (unnormalized) row weights `π_{ix}`. -/
theorem transportPot_step_of_factor {z : X → E} (hz : Function.Injective z) (S : Matrix X ι ℝ)
    (U : Matrix ι κ ℝ) {t : ℝ} (ht : 0 < t) {μ : X → ℝ} (hμ : IsLaw μ)
    (h0 : 1 / 2 < scaleRank μ t z S U 0) {j : ℕ} (hj : j ≤ scaleL (Fintype.card κ))
    (hmax : ∀ l ≤ scaleL (Fintype.card κ),
      scaleRank μ t z S U l / 2 ^ l ≤ scaleRank μ t z S U j / 2 ^ j)
    (U' : X → Matrix ι κ ℝ)
    (hU' : ∀ x, U' x * (U' x)ᵀ = U * (1 + (scaleLam (Fintype.card κ)
      (scaleL (Fintype.card κ)) ^ 2)⁻¹ • levelGram t z S U x)⁻¹ * Uᵀ) :
    ∑ x, transportPot (fun i => coupling μ (scaleA t (Fintype.card κ) j *
        scaleA t (Fintype.card κ) (j + 1) / (scaleA t (Fintype.card κ) j -
          scaleA t (Fintype.card κ) (j + 1))) z i x) t z S (U' x) ≤
      transportPot μ t z S U - scaleRank μ t z S U j / 2 ^ j / 20 := by
  obtain ⟨hjL, hov⟩ := scaleProj_overlap_ge hz S U ht hμ h0 hj hmax
  set d := Fintype.card κ with hd_def
  set L := scaleL d with hL_def
  set c := scaleA t d j * scaleA t d (j + 1) / (scaleA t d j - scaleA t d (j + 1)) with hc_def
  set π := coupling μ c z with hπ_def
  have hLpos : 0 < L := by omega
  have hd : 1 ≤ d := by
    by_contra h
    have h0' : d = 0 := by omega
    have : L = 0 := by rw [hL_def, h0']; rfl
    omega
  have hb : 0 < scaleA t d (j + 1) := ht.trans_le (le_scaleA ht.le hLpos hjL)
  have hab : scaleA t d (j + 1) < scaleA t d j := scaleA_lt ht hLpos (Nat.lt_succ_self j)
  have hc : 0 ≤ c := (div_pos (mul_pos (hb.trans hab) hb) (sub_pos.2 hab)).le
  have hπ0 : ∀ i x, 0 ≤ π i x := fun i x => coupling_nonneg μ c z i x
  have hπr : ∀ i, ∑ x, π i x = μ i := sum_coupling_right hμ.1 hc z
  set lamL := scaleLam d L with hlamL_def
  have hlamL : 0 < lamL := scaleLam_pos hd L
  set Q : X → Matrix κ κ ℝ := fun x => scaleProj t z S U (j + 1) x with hQ_def
  set P : X → Matrix κ κ ℝ := fun i => scaleProj t z S U j i with hP_def
  have hQt : ∀ x, (Q x)ᵀ = Q x := fun x => specProj_transpose (levelGram_posSemidef _ z S U x) _
  have hQQ : ∀ x, Q x * Q x = Q x := fun x => specProj_mul_self (levelGram_posSemidef _ z S U x) _
  have hQpsd : ∀ x, (Q x).PosSemidef := fun x => proj_posSemidef (hQt x) (hQQ x)
  -- `λ_L^{-2} (J_{x,t} U)^T (J_{x,t} U) ⪰ Q_x`
  have hY : ∀ x, 1 + Q x ≤ 1 + (lamL ^ 2)⁻¹ • levelGram t z S U x := by
    intro x
    have h1 : levelGram (scaleA t d (j + 1)) z S U x ≤ levelGram t z S U x := by
      rcases (le_scaleA ht.le hLpos hjL).eq_or_lt with h | h
      · rw [← h]
      · exact interp_mul_gram_antitone ht h hz S U x
    have h2 : scaleLam d (j + 1) ^ 2 • Q x ≤ levelGram (scaleA t d (j + 1)) z S U x :=
      smul_specProj_le (levelGram_posSemidef _ z S U x) _
    have hlj : lamL ≤ scaleLam d (j + 1) := by
      have hlam := scaleLam_pos hd (j + 1)
      have := scaleLam_add d (j + 1) (L - (j + 1))
      rw [Nat.add_sub_cancel' hjL] at this
      rw [hlamL_def, this]
      exact mul_le_of_le_one_right hlam.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hk : 1 ≤ (lamL ^ 2)⁻¹ * scaleLam d (j + 1) ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hlamL.le hlj 2
    have hinv : 0 ≤ (lamL ^ 2)⁻¹ := by positivity
    have h3 : Q x ≤ (lamL ^ 2)⁻¹ • levelGram t z S U x := by
      calc Q x ≤ ((lamL ^ 2)⁻¹ * scaleLam d (j + 1) ^ 2) • Q x := by
            rw [Matrix.le_iff]
            have e : ((lamL ^ 2)⁻¹ * scaleLam d (j + 1) ^ 2) • Q x - Q x =
                ((lamL ^ 2)⁻¹ * scaleLam d (j + 1) ^ 2 - 1) • Q x := by rw [sub_smul, one_smul]
            rw [e]
            exact (hQpsd x).smul (by linarith)
        _ = (lamL ^ 2)⁻¹ • (scaleLam d (j + 1) ^ 2 • Q x) := by rw [smul_smul]
        _ ≤ (lamL ^ 2)⁻¹ • levelGram (scaleA t d (j + 1)) z S U x := pot_smul_le_smul h2 hinv
        _ ≤ (lamL ^ 2)⁻¹ • levelGram t z S U x := pot_smul_le_smul h1 hinv
    rw [Matrix.le_iff, add_sub_add_left_eq_sub]
    exact Matrix.le_iff.1 h3
  -- each term: no increase, and the drop at level `j`
  have hdrop : ∀ l, ∀ i x, transportLogDet (scaleA t d l) z S (U' x) (scaleLam d l) i ≤
      transportLogDet (scaleA t d l) z S U (scaleLam d l) i -
        (if l = j then (Q x * P i).trace / 4 else 0) := by
    intro l i x
    split_ifs with hl
    · rw [hl]
      exact transportLogDet_le_of_mul_transpose (scaleLam_pos hd _) z S (hQt x) (hQQ x) (hY x)
        (hU' x) i
    · have hY0 : 1 + (0 : Matrix κ κ ℝ) ≤ 1 + (lamL ^ 2)⁻¹ • levelGram t z S U x := by
        refine le_trans ?_ (hY x)
        rw [Matrix.le_iff, add_sub_add_left_eq_sub, sub_zero]
        exact hQpsd x
      have := transportLogDet_le_of_mul_transpose (a := scaleA t d l) (scaleLam_pos hd l) z S
        (Q := 0) transpose_zero (by rw [Matrix.zero_mul]) hY0 (hU' x) i
      simpa using this
  -- one level, summed over the anchors
  set V := (∑ x, ∑ i, π i x * (Q x * P i).trace) / 4 with hV_def
  have hlevel : ∀ l, ∑ x, ∑ i, π i x * transportLogDet (scaleA t d l) z S (U' x) (scaleLam d l) i ≤
      ∑ i, μ i * transportLogDet (scaleA t d l) z S U (scaleLam d l) i -
        (if l = j then V else 0) := by
    intro l
    calc _ ≤ ∑ x, ∑ i, π i x * (transportLogDet (scaleA t d l) z S U (scaleLam d l) i -
            (if l = j then (Q x * P i).trace / 4 else 0)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hdrop l i x) (hπ0 i x)
      _ = _ := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hπr]
          · split_ifs
            · rw [hV_def, Finset.sum_div]
              exact Finset.sum_congr rfl fun x _ => by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun i _ => by ring
            · simp
  -- the overlap
  have hVr : scaleRank μ t z S U j / 20 ≤ V := by
    have e : ∑ x, ∑ i, π i x * (Q x * P i).trace =
        ∑ i, ∑ x, π i x * (scaleProj t z S U j i * scaleProj t z S U (j + 1) x).trace := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by
        rw [Matrix.trace_mul_comm]
    rw [hV_def, e]
    linarith
  have hj1 : j ∈ Finset.range (L + 1) := Finset.mem_range.2 (by omega)
  calc ∑ x, transportPot (fun i => π i x) t z S (U' x)
      = ∑ l ∈ Finset.range (L + 1),
          (∑ x, ∑ i, π i x * transportLogDet (scaleA t d l) z S (U' x) (scaleLam d l) i) /
            2 ^ l := by
        simp only [transportPot]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_div]
    _ ≤ ∑ l ∈ Finset.range (L + 1),
          (∑ i, μ i * transportLogDet (scaleA t d l) z S U (scaleLam d l) i -
            (if l = j then V else 0)) / 2 ^ l :=
        Finset.sum_le_sum fun l _ => div_le_div_of_nonneg_right (hlevel l) (by positivity)
    _ = transportPot μ t z S U - V / 2 ^ j := by
        simp only [sub_div, Finset.sum_sub_distrib, ite_div, zero_div]
        rw [Finset.sum_ite_eq' (Finset.range (L + 1)) j]
        simp only [hj1, ↓reduceIte]
        rfl
    _ ≤ transportPot μ t z S U - scaleRank μ t z S U j / 2 ^ j / 20 := by
        have : scaleRank μ t z S U j / 2 ^ j / 20 ≤ V / 2 ^ j := by
          rw [div_div, mul_comm, ← div_div]
          exact div_le_div_of_nonneg_right hVr (by positivity)
        linarith

/-- **One update of the potential** (Song–Zhang, Lemma "From local predictions to a rectangle",
the first estimate of the proof). Let `μ` be a probability law on the rows with `r_0 > 1/2`, let
`j ≤ L` maximize `2^{-j} r_j` (so `R = 2^{-j} r_j`), `c = a_j a_{j+1}/(a_j - a_{j+1})` and
`π = coupling μ c z`. Let `D` be positive definite with `U U^T = D⁻¹`. For each anchor `x` put
`D'_x = D + λ_L^{-2} J_{x,t}^T J_{x,t}`, take any `U'_x` with `U'_x U'_x^T = D'_x⁻¹`, and for
`μ_x > 0` put `μ'_x(i) = π_{ix}/μ_x`. Then `j < L`, each `μ'_x` is a probability law, and
`E_{x∼μ}[F(μ'_x, D'_x)] ≤ F(μ, D) - R/20`. -/
theorem transportPot_step {z : X → E} (hz : Function.Injective z) (S : Matrix X ι ℝ)
    [DecidableEq ι] {D U : Matrix ι ι ℝ} (hD : D.PosDef) (hU : U * Uᵀ = D⁻¹) {t : ℝ}
    (ht : 0 < t) {μ : X → ℝ} (hμ : IsLaw μ) (h0 : 1 / 2 < scaleRank μ t z S U 0) {j : ℕ}
    (hj : j ≤ scaleL (Fintype.card ι))
    (hmax : ∀ l ≤ scaleL (Fintype.card ι),
      scaleRank μ t z S U l / 2 ^ l ≤ scaleRank μ t z S U j / 2 ^ j)
    (U' : X → Matrix ι ι ℝ)
    (hU' : ∀ x, U' x * (U' x)ᵀ = (D + (scaleLam (Fintype.card ι) (scaleL (Fintype.card ι)) ^ 2)⁻¹ •
      ((interp t z S x)ᵀ * interp t z S x))⁻¹) :
    j < scaleL (Fintype.card ι) ∧
      (∀ x, 0 < μ x → IsLaw fun i => coupling μ (scaleA t (Fintype.card ι) j *
        scaleA t (Fintype.card ι) (j + 1) / (scaleA t (Fintype.card ι) j -
          scaleA t (Fintype.card ι) (j + 1))) z i x / μ x) ∧
      ∑ x ∈ Finset.univ.filter (fun x => 0 < μ x), μ x *
          transportPot (fun i => coupling μ (scaleA t (Fintype.card ι) j *
            scaleA t (Fintype.card ι) (j + 1) / (scaleA t (Fintype.card ι) j -
              scaleA t (Fintype.card ι) (j + 1))) z i x / μ x) t z S (U' x) ≤
        transportPot μ t z S U - scaleRank μ t z S U j / 2 ^ j / 20 := by
  obtain ⟨hjL, -⟩ := scaleProj_overlap_ge hz S U ht hμ h0 hj hmax
  -- the new factors in the coordinates of `U`
  have hU'' : ∀ x, U' x * (U' x)ᵀ = U * (1 + (scaleLam (Fintype.card ι)
      (scaleL (Fintype.card ι)) ^ 2)⁻¹ • levelGram t z S U x)⁻¹ * Uᵀ := by
    intro x
    have hG : ((interp t z S x)ᵀ * interp t z S x).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self (interp t z S x)
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    have e : levelGram t z S U x = Uᵀ * ((interp t z S x)ᵀ * interp t z S x) * U := by
      rw [levelGram, transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hU' x, e, pot_mul_inv_mul_transpose_eq hD hU hG (by positivity)]
  have hmain := transportPot_step_of_factor hz S U ht hμ h0 hj hmax U' hU''
  set d := Fintype.card ι with hd_def
  set L := scaleL d with hL_def
  set c := scaleA t d j * scaleA t d (j + 1) / (scaleA t d j - scaleA t d (j + 1)) with hc_def
  set π := coupling μ c z with hπ_def
  have hLpos : 0 < L := by omega
  have hb : 0 < scaleA t d (j + 1) := ht.trans_le (le_scaleA ht.le hLpos hjL)
  have hab : scaleA t d (j + 1) < scaleA t d j := scaleA_lt ht hLpos (Nat.lt_succ_self j)
  have hc : 0 ≤ c := (div_pos (mul_pos (hb.trans hab) hb) (sub_pos.2 hab)).le
  have hπ0 : ∀ i x, 0 ≤ π i x := fun i x => coupling_nonneg μ c z i x
  have hπl : ∀ x, ∑ i, π i x = μ x := sum_coupling_left hμ.1 hc z
  refine ⟨hjL, fun x hx => ⟨fun i => div_nonneg (hπ0 i x) hx.le, ?_⟩, le_of_eq_of_le ?_ hmain⟩
  · rw [← Finset.sum_div, hπl x, div_self hx.ne']
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [transportPot_eq_sum, transportPot_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    · have hx0 : μ x = 0 := le_antisymm (not_lt.1 hx) (hμ.1 x)
      have hπx : ∀ i, π i x = 0 := by
        have h := hπl x
        rw [hx0] at h
        exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hπ0 i x).1 h i
          (Finset.mem_univ i)
      rw [transportPot_eq_sum]
      simp [hπx]

/-- A maximizing index exists, and the decrease of `transportPot_step` holds at it: for a
probability law `μ` with `r_0 > 1/2` there is `j < L` maximizing `2^{-j} r_j` over `j ≤ L` such
that every choice of factors `U'_x` of the new states gives
`∑_{x : μ_x > 0} μ_x F(μ'_x, D'_x) ≤ F(μ, D) - 2^{-j} r_j / 20`. -/
theorem exists_transportPot_step {z : X → E} (hz : Function.Injective z) (S : Matrix X ι ℝ)
    [DecidableEq ι] {D U : Matrix ι ι ℝ} (hD : D.PosDef) (hU : U * Uᵀ = D⁻¹) {t : ℝ}
    (ht : 0 < t) {μ : X → ℝ} (hμ : IsLaw μ) (h0 : 1 / 2 < scaleRank μ t z S U 0) :
    ∃ j < scaleL (Fintype.card ι),
      (∀ l ≤ scaleL (Fintype.card ι),
        scaleRank μ t z S U l / 2 ^ l ≤ scaleRank μ t z S U j / 2 ^ j) ∧
      ∀ U' : X → Matrix ι ι ℝ,
        (∀ x, U' x * (U' x)ᵀ = (D + (scaleLam (Fintype.card ι) (scaleL (Fintype.card ι)) ^ 2)⁻¹ •
          ((interp t z S x)ᵀ * interp t z S x))⁻¹) →
        ∑ x ∈ Finset.univ.filter (fun x => 0 < μ x), μ x *
            transportPot (fun i => coupling μ (scaleA t (Fintype.card ι) j *
              scaleA t (Fintype.card ι) (j + 1) / (scaleA t (Fintype.card ι) j -
                scaleA t (Fintype.card ι) (j + 1))) z i x / μ x) t z S (U' x) ≤
          transportPot μ t z S U - scaleRank μ t z S U j / 2 ^ j / 20 := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (scaleL (Fintype.card ι) + 1))
    (fun l => scaleRank μ t z S U l / 2 ^ l) ⟨0, by simp⟩
  have hj' : j ≤ scaleL (Fintype.card ι) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hmax' : ∀ l ≤ scaleL (Fintype.card ι),
      scaleRank μ t z S U l / 2 ^ l ≤ scaleRank μ t z S U j / 2 ^ j := fun l hl =>
    hmax l (Finset.mem_range.2 (Nat.lt_succ_iff.2 hl))
  have hjL := (scaleProj_overlap_ge hz S U ht hμ h0 hj' hmax').1
  exact ⟨j, hjL, hmax', fun U' hU' =>
    (transportPot_step hz S hD hU ht hμ h0 hj' hmax' U' hU').2.2⟩

omit [InnerProductSpace ℝ E] in
/-- **The new state exists**: for a positive definite `D` and `c ≥ 0` there are factors `U'_x`
with `U'_x U'_x^T = (D + c J_{x,t}^T J_{x,t})⁻¹`, as `transportPot_step` requires. -/
theorem exists_transportStep_factor [DecidableEq ι] {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (t : ℝ) (z : X → E) (S : Matrix X ι ℝ) :
    ∃ U' : X → Matrix ι ι ℝ, ∀ x,
      U' x * (U' x)ᵀ = (D + c • ((interp t z S x)ᵀ * interp t z S x))⁻¹ := by
  have h : ∀ x, ∃ V : Matrix ι ι ℝ,
      V * Vᵀ = (D + c • ((interp t z S x)ᵀ * interp t z S x))⁻¹ := fun x => by
    have hG : ((interp t z S x)ᵀ * interp t z S x).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self (interp t z S x)
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    exact pot_exists_mul_transpose_eq_inv (hD.add_posSemidef (hG.smul hc))
  choose U' hU' using h
  exact ⟨U', hU'⟩

end Update

end CommunicationComplexity.CubeRootRank
