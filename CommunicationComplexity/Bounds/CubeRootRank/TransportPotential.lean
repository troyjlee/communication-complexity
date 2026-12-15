import CommunicationComplexity.Bounds.CubeRootRank.OverlapScale
import CommunicationComplexity.Bounds.CubeRootRank.RecursivePrediction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The transport potential

Song–Zhang, Lemma "A scale with overlapping row projections", the potential
`F(μ_X, D) = ∑_{j=0}^{L} B_0^{-j} ∑_i μ_X(i) log det(I + λ_j^{-2} B_{ij}^* B_{ij})` with
`B_0 = 2`, and its bounds `(log 2) R ≤ F(μ_X, D) ≲ R log²(2n) + 1`. The other statements of the
lemma are in `OverlapScale.lean`. The one-step decrease of the potential in the lemma "From local
predictions to a rectangle" is in `TransportStep.lean`.

## Setting

As in `OverlapScale.lean`: `d` is the number of columns of `U` (`Fintype.card κ`),
`L = scaleL d`, `a_j = scaleA t d j`, `λ_j = scaleLam d j`, `B_{ij} = J_{i,a_j} U`
(`interp (a_j) z S i * U`), `levelGram a z S U i = B^T B`, `P_{ij} = scaleProj t z S U j i` and
`r_j = scaleRank μ t z S U j`. The paper's `R = max_{j ≤ L} 2^{-j} r_j` is not defined: the lower
bound is stated at every `j ≤ L`, the upper bound for every `R` with `2^{-l} r_l ≤ R` for all
`l ≤ L`.

* `transportLogDet a z S U lam i = log det(1 + lam^{-2} B^T B)` for `B = J_{i,a} U`.
* `transportPot μ t z S U = ∑_{j ≤ L} 2^{-j} ∑_i μ_i transportLogDet (a_j) z S U (λ_j) i` is
  `F(μ, D)` for `U = D^{-1/2}`; `transportRowPot t z S U i` is the contribution of the row `i`.

## Results

* `transportPot_eq_sum`: `F(μ, ·) = ∑_i μ_i F_i`, so `F` is affine (here linear) in the row law.
* `log_two_mul_le_transportPot`: `(log 2) 2^{-j} r_j ≤ F(μ, D)` for every `j ≤ L` and `μ ≥ 0`;
  this is `(log 2) R ≤ F`. One term: `log_two_mul_trace_le_transportLogDet`.
* `transportPot_le_scale`: for a probability law `μ`, distinct points, `t > 0`, `d ≥ 1` and the
  operator bound `(J_{i,t} U)^T (J_{i,t} U) ⪯ 4` (that is `‖B_{i,t}‖_op ≤ 2`):
  `F ≤ (L + 1) (log(1 + 4/λ_L²) + 64/31) R + 1`. One term: `transportLogDet_le_sum`.
* `transportPot_le`: with `1 ≤ d ≤ n + 1` and `n ≥ 1`, `F ≤ 320 log²(2n) R + 1`.
* `pot_levelGram_anchor_le`, `pot_levelGram_anchor_le_four`: the operator bound from part (b)
  of the comparison lemma, `(J_{i,a} U)^T (J_{i,a} U) ⪯ (1 + 2/a) ⪯ 4`, for the points
  `z_h = W s_h / 2` with `W ⪰ 1`, distinct `s_h` with `‖s_h‖ ≤ 1`, `U U^T = D⁻¹`, `D ⪰ 1`,
  `a ≥ 1`.
* `transportPot_anchor_bounds`: both bounds under the paper's hypotheses.
* Matrix tools: `pot_log_det_one_add_smul` (`log det(1 + cM)` by eigenvalues),
  `pot_le_of_conjDiag_le`, `pot_inv_le_inv` (the inverse is antitone on positive definite
  matrices), `pot_inv_mulVec_dot_le` (`‖W⁻¹ v‖ ≤ ‖v‖` for `W ⪰ 1`).

## Differences from the paper

* The potential is defined for any `U` with `d` columns, as the other statements of the lemma
  are; the paper has `U = D^{-1/2}`. Among factors with the same number `d` of columns it
  depends on `U` only through `U U^T` (`transportPot_congr` in `TransportStep.lean`), so
  `F(μ, D)` is its value at any `U` with `d` columns and `U U^T = D⁻¹` (in particular any
  square `U`). The number of columns matters: it fixes `L`, the `a_j` and the `λ_j`, so padding
  `U` with zero columns keeps `U U^T` but changes the potential.
* `≲` is made explicit: `F ≤ 320 log²(2n) R + 1` for every `n ≥ 1` with `1 ≤ d ≤ n + 1`, not
  only for large `n`. The intermediate bound `transportPot_le_scale` keeps the scales.
* The operator bound `‖B_{ij}‖_op ≤ 2` is a hypothesis of `transportPot_le_scale` and
  `transportPot_le`, in the form `(J_{i,t} U)^T (J_{i,t} U) ⪯ 4` at the scale `t` only; it
  follows at every `a_j ≥ t` from part (d) of the comparison lemma. It is derived from the
  paper's hypotheses in `pot_levelGram_anchor_le_four`, where `‖s_h‖ ≤ 1` replaces `‖s_h‖ = 1`
  and `U U^T = D⁻¹` replaces `U = D^{-1/2}`; the bound obtained is `1 + 2/a ≤ 3`.
* In `log_two_mul_le_transportPot`, `transportPot_le_scale` and `transportPot_le` the points `z`
  are any distinct points of a real inner product space (only the upper bounds use
  distinctness), `S` is any matrix and `t > 0` replaces `t ∈ [1, n]`; `t ≥ 1` is used only to
  derive the operator bound. The lower bound needs only `μ ≥ 0`. No bound on `‖W s_h‖` is
  used.
* In the upper bound the eigenvalues of `B_{ij}^T B_{ij}` at least `λ_l²`, `l > j`, are counted
  by `tr P_{il}` through `trace_specProj_mono` (as in `OverlapScale.lean`); an eigenvalue at least
  `λ_j²` contributes at most `log(1 + 4/λ_j²) ≤ log(1 + 4/λ_L²) ≤ 37 log(2n)`, and
  `L + 1 ≤ 8 log(2n)`.
* `transportLogDet` uses `(lam²)⁻¹`. In `transportPot` the threshold is `λ_j > 0` when `d ≥ 1`;
  when `d = 0` every matrix is empty and every term is `0`. The convention `0⁻¹ = 0` carries no
  content.

## Not proved

Nothing of the potential's part of the lemma is left open; with `OverlapScale.lean` the lemma
"A scale with overlapping row projections" is proved in the finite realization.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

/-! ### Matrix tools -/

section Tools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pot_conjDiag_add (O : Matrix ι ι ℝ) (w w' : ι → ℝ) :
    O * diagonal w * Oᵀ + O * diagonal w' * Oᵀ = O * diagonal (fun k => w k + w' k) * Oᵀ := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

theorem pot_det_conjDiag {O : Matrix ι ι ℝ} (hO2 : O * Oᵀ = 1) (w : ι → ℝ) :
    (O * diagonal w * Oᵀ).det = ∏ k, w k := by
  rw [det_mul, det_mul, det_diagonal, mul_right_comm, ← det_mul, hO2, det_one, one_mul]

/-- `1 + c M = O diag(1 + c g) O^T` for `M = O diag(g) O^T`. -/
theorem pot_one_add_smul_conjDiag {O : Matrix ι ι ℝ} (hO2 : O * Oᵀ = 1) (g : ι → ℝ) (c : ℝ) :
    1 + c • (O * diagonal g * Oᵀ) = O * diagonal (fun k => 1 + c * g k) * Oᵀ := by
  rw [smul_conjDiag, ← conjDiag_one hO2, pot_conjDiag_add]

/-- `log det(1 + c M) = ∑_k log(1 + c g_k)` for `M = O diag(g) O^T`, `g ≥ 0`, `c ≥ 0`. -/
theorem pot_log_det_one_add_smul {M O : Matrix ι ι ℝ} {g : ι → ℝ} (hO2 : O * Oᵀ = 1)
    (hg : ∀ k, 0 ≤ g k) (hM : M = O * diagonal g * Oᵀ) {c : ℝ} (hc : 0 ≤ c) :
    Real.log (1 + c • M).det = ∑ k, Real.log (1 + c * g k) := by
  rw [hM, pot_one_add_smul_conjDiag hO2, pot_det_conjDiag hO2,
    Real.log_prod fun k _ => by have := mul_nonneg hc (hg k); positivity]

/-- The eigenvalues of `M = O diag(g) O^T` are at most `b` when `M ≤ b`. -/
theorem pot_le_of_conjDiag_le {M O : Matrix ι ι ℝ} {g : ι → ℝ} (hO1 : Oᵀ * O = 1)
    (hM : M = O * diagonal g * Oᵀ) {b : ℝ} (hb : M ≤ b • (1 : Matrix ι ι ℝ)) (k : ι) :
    g k ≤ b := by
  have h := (Matrix.le_iff.1 hb).conjTranspose_mul_mul_same O
  have e : Oᴴ * (b • (1 : Matrix ι ι ℝ) - M) * O = diagonal (fun k => b - g k) := by
    rw [conjTranspose_eq_transpose_of_trivial, hM, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hO1]
    have : Oᵀ * (O * diagonal g * Oᵀ) * O = diagonal g := by
      simp only [← Matrix.mul_assoc, hO1, Matrix.one_mul]
      rw [Matrix.mul_assoc, hO1, Matrix.mul_one]
    rw [this, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    congr 1
    funext k
    simp
  rw [e] at h
  have := h.diag_nonneg (i := k)
  simp only [diagonal_apply_eq] at this
  linarith

/-- `log 2 · [λ² ≤ g] ≤ log(1 + g/λ²)` for `λ > 0`, `g ≥ 0`. -/
theorem pot_log_two_mul_le {lam g : ℝ} (hlam : 0 < lam) (hg : 0 ≤ g) :
    Real.log 2 * (if lam ^ 2 ≤ g then (1 : ℝ) else 0) ≤ Real.log (1 + (lam ^ 2)⁻¹ * g) := by
  split_ifs with h
  · rw [mul_one]
    have h1 : 1 ≤ (lam ^ 2)⁻¹ * g := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    exact Real.log_le_log (by norm_num) (by linarith)
  · rw [mul_zero]
    have : 0 ≤ (lam ^ 2)⁻¹ * g := by positivity
    exact Real.log_nonneg (by linarith)

/-- For `0 ≤ g ≤ b` and `λ > 0`: `log(1 + g/λ²) ≤ log(1 + b/λ²) [λ² ≤ g] + [g < λ²] g/λ²`. -/
theorem pot_log_one_add_le {lam g b : ℝ} (hlam : 0 < lam) (hg : 0 ≤ g) (hgb : g ≤ b) :
    Real.log (1 + (lam ^ 2)⁻¹ * g) ≤
      Real.log (1 + (lam ^ 2)⁻¹ * b) * (if lam ^ 2 ≤ g then (1 : ℝ) else 0) +
        (lam ^ 2)⁻¹ * (if lam ^ 2 ≤ g then 0 else g) := by
  have hc : 0 < (lam ^ 2)⁻¹ := by positivity
  split_ifs with h
  · rw [mul_one, mul_zero, add_zero]
    have := mul_nonneg hc.le hg
    exact Real.log_le_log (by linarith) (by nlinarith)
  · rw [mul_zero, zero_add]
    have := mul_nonneg hc.le hg
    have h1 := Real.log_le_sub_one_of_pos (x := 1 + (lam ^ 2)⁻¹ * g) (by linarith)
    linarith

/-- **The inverse is antitone.** For positive definite `A ≤ B`: `B⁻¹ ≤ A⁻¹`. -/
theorem pot_inv_le_inv {A B : Matrix ι ι ℝ} (hA : A.PosDef) (h : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have hB : B.PosDef := by
    have := hA.add_posSemidef (Matrix.le_iff.1 h)
    rwa [add_sub_cancel] at this
  exact le_of_forall_dotProduct_mulVec_le hB.inv.1 hA.inv.1
    (dotProduct_inv_mulVec_anti hA hB h)

end Tools

/-! ### The potential -/

section Potential

variable {X ι κ E : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E]

/-- One term of the potential: `log det(1 + λ^{-2} B^* B)` for `B = J_{i,a} U`. The threshold
`lam` is used only through `(lam²)⁻¹`; in `transportPot` it is `λ_j > 0` (for `d ≥ 1`; for
`d = 0` the matrix is empty and the term is `0`). -/
noncomputable def transportLogDet (a : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ)
    (lam : ℝ) (i : X) : ℝ :=
  Real.log (1 + (lam ^ 2)⁻¹ • levelGram a z S U i).det

/-- **The potential** `F(μ, D) = ∑_{j=0}^{L} 2^{-j} ∑_i μ_i log det(1 + λ_j^{-2} B_{ij}^* B_{ij})`
with `B_{ij} = J_{i,a_j} U`, `d` the number of columns of `U`, `L = scaleL d`,
`a_j = scaleA t d j`, `λ_j = scaleLam d j`. The paper has `U = D^{-1/2}`; the potential depends
on `U` only through `U U^T` among factors with `d` columns (`transportPot_congr`). -/
noncomputable def transportPot (μ : X → ℝ) (t : ℝ) (z : X → E) (S : Matrix X ι ℝ)
    (U : Matrix ι κ ℝ) : ℝ :=
  ∑ j ∈ Finset.range (scaleL (Fintype.card κ) + 1),
    (∑ i, μ i * transportLogDet (scaleA t (Fintype.card κ) j) z S U
      (scaleLam (Fintype.card κ) j) i) / 2 ^ j

/-- The contribution of one row: `∑_{j=0}^{L} 2^{-j} log det(1 + λ_j^{-2} B_{ij}^* B_{ij})`. -/
noncomputable def transportRowPot (t : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ)
    (i : X) : ℝ :=
  ∑ j ∈ Finset.range (scaleL (Fintype.card κ) + 1),
    transportLogDet (scaleA t (Fintype.card κ) j) z S U (scaleLam (Fintype.card κ) j) i / 2 ^ j

/-- **The potential is linear in the row law.** -/
theorem transportPot_eq_sum (μ : X → ℝ) (t : ℝ) (z : X → E) (S : Matrix X ι ℝ)
    (U : Matrix ι κ ℝ) : transportPot μ t z S U = ∑ i, μ i * transportRowPot t z S U i := by
  simp only [transportPot, transportRowPot, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Each term is nonnegative at a nonzero threshold. -/
theorem transportLogDet_nonneg (a : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) (i : X) : 0 ≤ transportLogDet a z S U lam i := by
  obtain ⟨O, g, -, hO2, hg, hMg, -⟩ := exists_specProj_frame (levelGram_posSemidef a z S U i)
  have hc : 0 ≤ (lam ^ 2)⁻¹ := (inv_pos.2 (pow_pos (abs_pos.2 hlam) 2 |>.trans_eq
    (sq_abs lam))).le
  rw [transportLogDet, pot_log_det_one_add_smul hO2 hg hMg hc]
  exact Finset.sum_nonneg fun k _ => Real.log_nonneg (by nlinarith [mul_nonneg hc (hg k)])

/-- The terms of the potential are nonnegative: at the thresholds `λ_j > 0` when `d ≥ 1`, and
because the matrix is empty (its determinant is `1`) when `d = 0`. -/
theorem transportLogDet_scaleLam_nonneg (a : ℝ) (z : X → E) (S : Matrix X ι ℝ)
    (U : Matrix ι κ ℝ) (j : ℕ) (i : X) :
    0 ≤ transportLogDet a z S U (scaleLam (Fintype.card κ) j) i := by
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
    simp [transportLogDet, Matrix.det_isEmpty]
  · exact transportLogDet_nonneg a z S U (scaleLam_pos hpos j).ne' i

theorem transportRowPot_nonneg (t : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ)
    (i : X) : 0 ≤ transportRowPot t z S U i :=
  Finset.sum_nonneg fun _ _ => div_nonneg (transportLogDet_scaleLam_nonneg _ _ _ _ _ _)
    (by positivity)

theorem transportPot_nonneg {μ : X → ℝ} (hμ : ∀ i, 0 ≤ μ i) (t : ℝ) (z : X → E)
    (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) : 0 ≤ transportPot μ t z S U := by
  rw [transportPot_eq_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (transportRowPot_nonneg t z S U i)

/-- Each selected singular value contributes at least `log 2`:
`log 2 · tr P ≤ log det(1 + λ^{-2} B^* B)` for the right singular projection `P` of `B` for the
values at least `λ > 0`. -/
theorem log_two_mul_trace_le_transportLogDet (a : ℝ) (z : X → E) (S : Matrix X ι ℝ)
    (U : Matrix ι κ ℝ) {lam : ℝ} (hlam : 0 < lam) (i : X) :
    Real.log 2 * (levelProj a z S U lam i).trace ≤ transportLogDet a z S U lam i := by
  obtain ⟨O, g, hO1, hO2, hg, hMg, hP⟩ := exists_specProj_frame (levelGram_posSemidef a z S U i)
  rw [transportLogDet, pot_log_det_one_add_smul hO2 hg hMg (inv_nonneg.2 (sq_nonneg lam)),
    levelProj, hP, trace_conjDiag hO1, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => pot_log_two_mul_le hlam (hg k)

/-- **The lower bound `(log 2) R ≤ F`**, at every level `j ≤ L`:
`log 2 · 2^{-j} r_j ≤ F(μ, D)` for `μ ≥ 0`. -/
theorem log_two_mul_le_transportPot {μ : X → ℝ} (hμ : ∀ i, 0 ≤ μ i) (t : ℝ) (z : X → E)
    (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) {j : ℕ} (hj : j ≤ scaleL (Fintype.card κ)) :
    Real.log 2 * (scaleRank μ t z S U j / 2 ^ j) ≤ transportPot μ t z S U := by
  have hterm : ∀ l ∈ Finset.range (scaleL (Fintype.card κ) + 1),
      0 ≤ (∑ i, μ i * transportLogDet (scaleA t (Fintype.card κ) l) z S U
        (scaleLam (Fintype.card κ) l) i) / 2 ^ l := fun l _ =>
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hμ i)
      (transportLogDet_scaleLam_nonneg _ _ _ _ _ _))
      (by positivity)
  refine le_trans ?_ (Finset.single_le_sum hterm (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [scaleRank, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hμ i)
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hpos
  · have : (scaleProj t z S U j i).trace = 0 := by
      have := Fintype.card_eq_zero_iff.1 h0
      simp [Matrix.trace]
    rw [this, mul_zero]
    exact transportLogDet_scaleLam_nonneg _ _ _ _ _ _
  · exact log_two_mul_trace_le_transportLogDet _ z S U (scaleLam_pos hpos j) i

/-- **Upper bound for one term, by levels.** If `B^* B ≤ b` for `B = J_{i,a} U`, and `c` is a
ladder of thresholds with `c 0 = λ²`, `λ > 0`, then
`log det(1 + λ^{-2} B^* B) ≤ log(1 + b/λ²) tr P + λ^{-2} (∑_{h<n} c_h tr E_{h+1} + d c_n)`,
where `P` is the projection for the eigenvalues at least `λ²` and `E_h` the one for the
eigenvalues at least `c h`. -/
theorem transportLogDet_le_sum (a : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ)
    {lam b : ℝ} (hlam : 0 < lam) (i : X) (hb : levelGram a z S U i ≤ b • (1 : Matrix κ κ ℝ))
    (c : ℕ → ℝ) (hc0 : c 0 = lam ^ 2) (hc : ∀ h, 0 ≤ c h) (n : ℕ) :
    transportLogDet a z S U lam i ≤
      Real.log (1 + (lam ^ 2)⁻¹ * b) * (levelProj a z S U lam i).trace +
        (lam ^ 2)⁻¹ * (∑ h ∈ Finset.range n,
          c h * (specProj (levelGram a z S U i) (c (h + 1))).trace + Fintype.card κ * c n) := by
  obtain ⟨O, g, hO1, hO2, hg, hMg, hP⟩ := exists_specProj_frame (levelGram_posSemidef a z S U i)
  have hgb : ∀ k, g k ≤ b := pot_le_of_conjDiag_le hO1 hMg hb
  rw [transportLogDet, pot_log_det_one_add_smul hO2 hg hMg (inv_nonneg.2 (sq_nonneg lam)),
    levelProj]
  simp only [hP, trace_conjDiag hO1]
  have hcl : 0 ≤ (lam ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg lam)
  calc ∑ k, Real.log (1 + (lam ^ 2)⁻¹ * g k)
      ≤ ∑ k, (Real.log (1 + (lam ^ 2)⁻¹ * b) * (if lam ^ 2 ≤ g k then (1 : ℝ) else 0) +
          (lam ^ 2)⁻¹ * (∑ h ∈ Finset.range n,
            c h * (if c (h + 1) ≤ g k then (1 : ℝ) else 0) + c n)) := by
        refine Finset.sum_le_sum fun k _ => (pot_log_one_add_le hlam (hg k) (hgb k)).trans ?_
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hcl)
        have := threshold_le_sum c hc (g k) n
        rwa [hc0] at this
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Finset.mul_sum]

end Potential

/-! ### The upper bound -/

section Upper

variable {X ι κ E : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pot_geom_le (n : ℕ) : ∑ h ∈ Finset.range n, (1 / 32 : ℝ) ^ h ≤ 32 / 31 := by
  rw [geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (1 / 32) ^ n := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

/-- **The upper bound, in terms of the scales.** Let `μ` be a probability law, `t > 0`, `d ≥ 1`,
distinct points, and assume `‖J_{i,t} U‖_op ≤ 2` for every row (`B^* B ≤ 4` at the scale `t`,
hence at every scale `a_j ≥ t`). If `2^{-l} r_l ≤ R` for every `l ≤ L` (so `R` is any upper
bound for the paper's `R = max_l 2^{-l} r_l`), then
`F(μ, D) ≤ (L + 1) (log(1 + 4/λ_L²) + 64/31) R + 1`. -/
theorem transportPot_le_scale {z : X → E} (hz : Function.Injective z) (S : Matrix X ι ℝ)
    (U : Matrix ι κ ℝ) {t : ℝ} (ht : 0 < t) (hd : 1 ≤ Fintype.card κ) {μ : X → ℝ}
    (hμ : IsLaw μ) (hop : ∀ i, levelGram t z S U i ≤ (4 : ℝ) • (1 : Matrix κ κ ℝ)) {R : ℝ}
    (hR : ∀ l ≤ scaleL (Fintype.card κ), scaleRank μ t z S U l / 2 ^ l ≤ R) :
    transportPot μ t z S U ≤
      ((scaleL (Fintype.card κ) : ℝ) + 1) * (Real.log (1 + 4 / scaleLam (Fintype.card κ)
        (scaleL (Fintype.card κ)) ^ 2) + 64 / 31) * R + 1 := by
  set d := Fintype.card κ with hd_def
  set L := scaleL d with hL_def
  set r := scaleRank μ t z S U with hr_def
  set A := Real.log (1 + 4 / scaleLam d L ^ 2) with hA_def
  have hLpos : 0 < L := scaleL_pos hd
  have h4 : (4 : ℝ) * d ≤ 2 ^ L := by exact_mod_cast four_mul_le_two_pow_scaleL d
  have hr0 : ∀ l, 0 ≤ r l := fun l => scaleRank_nonneg hμ.1 t z S U l
  have hR0 : 0 ≤ R := by
    have := hR 0 (Nat.zero_le _)
    rw [pow_zero, div_one] at this
    exact (hr0 0).trans this
  have hrl : ∀ l ≤ L, r l ≤ 2 ^ l * R := fun l hl => by
    have := hR l hl
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hlamL : 0 < scaleLam d L := scaleLam_pos hd L
  have hA0 : 0 ≤ A := by
    have : 0 ≤ 4 / scaleLam d L ^ 2 := by positivity
    exact Real.log_nonneg (by linarith)
  -- the Gram matrices are below `4`
  have hG : ∀ l ≤ L, ∀ i, levelGram (scaleA t d l) z S U i ≤ (4 : ℝ) • 1 := by
    intro l hl i
    rcases (le_scaleA ht.le hLpos hl).eq_or_lt with h | h
    · rw [← h]; exact hop i
    · exact (interp_mul_gram_antitone ht h hz S U i).trans (hop i)
  -- one row at one level
  have hrow : ∀ j ≤ L, ∀ i, transportLogDet (scaleA t d j) z S U (scaleLam d j) i ≤
      A * (scaleProj t z S U j i).trace +
        ∑ h ∈ Finset.range (L - j),
          (1 / 64 : ℝ) ^ h * (scaleProj t z S U (j + (h + 1)) i).trace +
          d * (1 / 64 : ℝ) ^ (L - j) := by
    intro j hj i
    have hlam := scaleLam_pos hd j
    have key := transportLogDet_le_sum (scaleA t d j) z S U hlam i (hG j hj i)
      (fun h => scaleLam d (j + h) ^ 2) (by simp) (fun h => sq_nonneg _) (L - j)
    beta_reduce at key
    have hsq : ∀ h, scaleLam d (j + h) ^ 2 = scaleLam d j ^ 2 * (1 / 64) ^ h := fun h => by
      rw [scaleLam_add, mul_pow, ← pow_mul, mul_comm h 2, pow_mul]
      norm_num
    have hlj : scaleLam d L ≤ scaleLam d j := by
      have := scaleLam_add d j (L - j)
      rw [Nat.add_sub_cancel' hj] at this
      rw [this]
      exact mul_le_of_le_one_right hlam.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hAj : Real.log (1 + (scaleLam d j ^ 2)⁻¹ * 4) ≤ A := by
      apply Real.log_le_log (by positivity)
      rw [inv_mul_eq_div]
      have : 4 / scaleLam d j ^ 2 ≤ 4 / scaleLam d L ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hlamL.le hlj 2)
      linarith
    refine key.trans ?_
    have htr0 : 0 ≤ (levelProj (scaleA t d j) z S U (scaleLam d j) i).trace :=
      trace_specProj_nonneg (levelGram_posSemidef _ z S U i) _
    have hmono : ∀ h ∈ Finset.range (L - j),
        (specProj (levelGram (scaleA t d j) z S U i) (scaleLam d (j + (h + 1)) ^ 2)).trace ≤
          (scaleProj t z S U (j + (h + 1)) i).trace := fun h hh => by
      have hl : j + (h + 1) ≤ L := by
        have := Finset.mem_range.1 hh
        omega
      have hpos := scaleLam_pos hd (j + (h + 1))
      exact trace_specProj_mono (levelGram_posSemidef _ z S U i) (levelGram_posSemidef _ z S U i)
        (interp_mul_gram_antitone (ht.trans_le (le_scaleA ht.le hLpos hl))
          (scaleA_lt ht hLpos (by omega)) hz S U i) (by positivity)
    have hne : scaleLam d j ^ 2 ≠ 0 := by positivity
    have e1 : (scaleLam d j ^ 2)⁻¹ * (∑ h ∈ Finset.range (L - j), scaleLam d (j + h) ^ 2 *
        (specProj (levelGram (scaleA t d j) z S U i) (scaleLam d (j + (h + 1)) ^ 2)).trace +
        d * scaleLam d (j + (L - j)) ^ 2) =
        ∑ h ∈ Finset.range (L - j), (1 / 64 : ℝ) ^ h *
          (specProj (levelGram (scaleA t d j) z S U i) (scaleLam d (j + (h + 1)) ^ 2)).trace +
        d * (1 / 64 : ℝ) ^ (L - j) := by
      simp only [hsq, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun h _ => by field_simp
      · field_simp
    rw [e1, ← add_assoc]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right hAj htr0) ?_) le_rfl
    exact Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hmono h hh) (by positivity)
  -- one level, averaged over the rows
  have hlev : ∀ j ≤ L, (∑ i, μ i * transportLogDet (scaleA t d j) z S U (scaleLam d j) i) ≤
      A * r j + ∑ h ∈ Finset.range (L - j), (1 / 64 : ℝ) ^ h * r (j + (h + 1)) +
        d * (1 / 64 : ℝ) ^ (L - j) := by
    intro j hj
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow j hj i) (hμ.1 i)).trans
      (le_of_eq ?_)
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, hr_def, scaleRank]
    rw [← Finset.sum_mul, hμ.2, one_mul, Finset.sum_comm]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => by ring
  -- one level, after the weight `2^{-j}`
  have hterm : ∀ j ∈ Finset.range (L + 1),
      (∑ i, μ i * transportLogDet (scaleA t d j) z S U (scaleLam d j) i) / 2 ^ j ≤
        A * R + 64 / 31 * R + 1 / 4 * (1 / 32 : ℝ) ^ (L - j) := by
    intro j hj
    have hj' : j ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [div_le_iff₀ (by positivity)]
    refine (hlev j hj').trans ?_
    have t1 : A * r j ≤ A * R * 2 ^ j := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [hrl j hj']) hA0
    have t2 : ∑ h ∈ Finset.range (L - j), (1 / 64 : ℝ) ^ h * r (j + (h + 1)) ≤
        64 / 31 * R * 2 ^ j := by
      calc ∑ h ∈ Finset.range (L - j), (1 / 64 : ℝ) ^ h * r (j + (h + 1))
          ≤ ∑ h ∈ Finset.range (L - j), 2 ^ j * 2 * R * (1 / 32 : ℝ) ^ h :=
            Finset.sum_le_sum fun h hh => by
              have hl : j + (h + 1) ≤ L := by
                have := Finset.mem_range.1 hh
                omega
              have e : (1 / 64 : ℝ) ^ h * 2 ^ h = (1 / 32) ^ h := by
                rw [← mul_pow]
                norm_num
              calc (1 / 64 : ℝ) ^ h * r (j + (h + 1))
                  ≤ (1 / 64) ^ h * (2 ^ (j + (h + 1)) * R) :=
                    mul_le_mul_of_nonneg_left (hrl _ hl) (by positivity)
                _ = 2 ^ j * 2 * R * ((1 / 64 : ℝ) ^ h * 2 ^ h) := by
                    rw [pow_add, pow_succ]
                    ring
                _ = 2 ^ j * 2 * R * (1 / 32) ^ h := by rw [e]
        _ = 2 ^ j * 2 * R * ∑ h ∈ Finset.range (L - j), (1 / 32 : ℝ) ^ h := by
            rw [Finset.mul_sum]
        _ ≤ 2 ^ j * 2 * R * (32 / 31) :=
            mul_le_mul_of_nonneg_left (pot_geom_le _) (by positivity)
        _ = 64 / 31 * R * 2 ^ j := by ring
    have t3 : d * (1 / 64 : ℝ) ^ (L - j) ≤ 1 / 4 * (1 / 32 : ℝ) ^ (L - j) * 2 ^ j := by
      have e : (2 : ℝ) ^ L = 2 ^ j * 2 ^ (L - j) := by rw [← pow_add, Nat.add_sub_cancel' hj']
      have hm : (1 / 64 : ℝ) ^ (L - j) * 2 ^ (L - j) = (1 / 32) ^ (L - j) := by
        rw [← mul_pow]
        norm_num
      calc (d : ℝ) * (1 / 64 : ℝ) ^ (L - j) = 1 / 4 * (1 / 64 : ℝ) ^ (L - j) * (4 * d) := by
            ring
        _ ≤ 1 / 4 * (1 / 64 : ℝ) ^ (L - j) * 2 ^ L :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 1 / 4 * ((1 / 64 : ℝ) ^ (L - j) * 2 ^ (L - j)) * 2 ^ j := by rw [e]; ring
        _ = 1 / 4 * (1 / 32 : ℝ) ^ (L - j) * 2 ^ j := by rw [hm]
    linarith
  have hrefl : ∑ j ∈ Finset.range (L + 1), (1 / 32 : ℝ) ^ (L - j) ≤ 32 / 31 := by
    have := Finset.sum_range_reflect (fun k => (1 / 32 : ℝ) ^ k) (L + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this]
    exact pot_geom_le _
  calc transportPot μ t z S U
      ≤ ∑ j ∈ Finset.range (L + 1), (A * R + 64 / 31 * R + 1 / 4 * (1 / 32 : ℝ) ^ (L - j)) :=
        Finset.sum_le_sum hterm
    _ = ((L : ℝ) + 1) * (A + 64 / 31) * R +
          1 / 4 * ∑ j ∈ Finset.range (L + 1), (1 / 32 : ℝ) ^ (L - j) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
        push_cast
        ring
    _ ≤ ((L : ℝ) + 1) * (A + 64 / 31) * R + 1 := by linarith

/-- **The upper bound `F ≲ R log²(2n) + 1`, with an explicit constant.** Under the hypotheses
of `transportPot_le_scale` and `1 ≤ d ≤ n + 1`:
`F(μ, D) ≤ 320 log²(2n) R + 1`. -/
theorem transportPot_le {z : X → E} (hz : Function.Injective z) (S : Matrix X ι ℝ)
    (U : Matrix ι κ ℝ) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ Fintype.card κ)
    (hdn : Fintype.card κ ≤ n + 1) {μ : X → ℝ} (hμ : IsLaw μ)
    (hop : ∀ i, levelGram t z S U i ≤ (4 : ℝ) • (1 : Matrix κ κ ℝ)) {R : ℝ}
    (hR : ∀ l ≤ scaleL (Fintype.card κ), scaleRank μ t z S U l / 2 ^ l ≤ R) :
    transportPot μ t z S U ≤ 320 * Real.log (2 * n) ^ 2 * R + 1 := by
  refine (transportPot_le_scale hz S U ht hd hμ hop hR).trans ?_
  set d := Fintype.card κ with hd_def
  set L := scaleL d with hL_def
  have hR0 : 0 ≤ R := by
    have := hR 0 (Nat.zero_le _)
    rw [pow_zero, div_one] at this
    exact (scaleRank_nonneg hμ.1 t z S U 0).trans this
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  set ℓ := Real.log (2 * n) with hℓ_def
  have hL : ((L : ℝ) + 1) ≤ 8 * ℓ := by
    have hLpos : 0 < L := scaleL_pos hd
    have h1 : 2 ^ (L - 1) < 4 * d := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have h2 : 2 ^ (L + 1) ≤ 32 * n := by
      have : 2 ^ (L + 1) = 4 * 2 ^ (L - 1) := by
        rw [show L + 1 = (L - 1) + 2 by omega, pow_add]
        ring
      omega
    have h5 : (32 : ℝ) * n ≤ (2 * n) ^ 5 := by
      have : (n : ℝ) ≤ n ^ 5 := le_self_pow₀ hn' (by norm_num)
      nlinarith
    have h3 : (2 : ℝ) ^ (L + 1) ≤ (2 * n) ^ 5 :=
      (by exact_mod_cast h2 : (2 : ℝ) ^ (L + 1) ≤ 32 * n).trans h5
    have h4 : ((L : ℝ) + 1) * Real.log 2 ≤ 5 * ℓ := by
      have := Real.log_le_log (by positivity) h3
      rw [Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith
    nlinarith
  have hA : Real.log (1 + 4 / scaleLam d L ^ 2) ≤ 37 * ℓ := by
    have hinv := inv_scaleLam_le hd
    have hlam := scaleLam_pos hd L
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdn' : (d : ℝ) ≤ 2 * n := by
      have : (d : ℝ) ≤ n + 1 := by exact_mod_cast hdn
      linarith
    have e : 4 / scaleLam d L ^ 2 = 4 * (scaleLam d L)⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    have h1 : (scaleLam d L)⁻¹ ^ 2 ≤ (2 ^ 13 * (d : ℝ) ^ 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    have hd8 : (d : ℝ) ^ 8 ≤ (2 * n) ^ 8 := pow_le_pow_left₀ (by positivity) hdn' 8
    have h29 : (2 : ℝ) ^ 29 ≤ (2 * n) ^ 29 := pow_le_pow_left₀ (by norm_num) (by linarith) 29
    have hd8' : (1 : ℝ) ≤ (d : ℝ) ^ 8 := one_le_pow₀ hd'
    have h2 : 1 + 4 / scaleLam d L ^ 2 ≤ (2 * n) ^ 37 := by
      rw [e]
      calc 1 + 4 * (scaleLam d L)⁻¹ ^ 2 ≤ 1 + 4 * (2 ^ 13 * (d : ℝ) ^ 4) ^ 2 := by linarith
        _ ≤ 2 ^ 29 * (d : ℝ) ^ 8 := by nlinarith
        _ ≤ (2 * n) ^ 29 * (2 * n) ^ 8 := mul_le_mul h29 hd8 (by positivity) (by positivity)
        _ = (2 * n) ^ 37 := by rw [← pow_add]
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have h0 : 0 ≤ Real.log (1 + 4 / scaleLam d L ^ 2) + 64 / 31 := by
    have : 0 ≤ 4 / scaleLam d L ^ 2 := by positivity
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + 4 / scaleLam d L ^ 2)
    linarith
  have hprod : ((L : ℝ) + 1) * (Real.log (1 + 4 / scaleLam d L ^ 2) + 64 / 31) ≤
      320 * ℓ ^ 2 := by
    calc _ ≤ (8 * ℓ) * (40 * ℓ) := mul_le_mul hL (by linarith) h0 (by linarith)
      _ = 320 * ℓ ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_right hprod hR0]

end Upper

/-! ### The operator bound from the paper's hypotheses -/

section Anchor

variable {X ι κ : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

omit [Fintype X] [DecidableEq X] [Fintype κ] [DecidableEq κ] in
/-- `‖W⁻¹ v‖ ≤ ‖v‖` for `W ⪰ 1`. -/
theorem pot_inv_mulVec_dot_le {W : Matrix ι ι ℝ} (hW : 1 ≤ W) (v : ι → ℝ) :
    (W⁻¹ *ᵥ v) ⬝ᵥ (W⁻¹ *ᵥ v) ≤ v ⬝ᵥ v := by
  have hWpd : W.PosDef := by
    have := PosDef.one.add_posSemidef (Matrix.le_iff.1 hW)
    rwa [add_sub_cancel] at this
  have hWu : IsUnit W.det := hWpd.det_pos.ne'.isUnit
  set u := W⁻¹ *ᵥ v with hu
  have hWuv : W *ᵥ u = v := by rw [hu, mulVec_mulVec, Matrix.mul_nonsing_inv _ hWu, one_mulVec]
  have h1 : u ⬝ᵥ u ≤ u ⬝ᵥ v := by
    have := dotProduct_mulVec_le_of_le hW u
    rwa [one_mulVec, hWuv] at this
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    simpa [dotProduct, sq] using this
  have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases huu.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  · have h2 : (u ⬝ᵥ u) * (u ⬝ᵥ u) ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
      have := (pow_le_pow_left₀ huu h1 2).trans hcs
      rwa [sq] at this
    exact le_of_mul_le_mul_left h2 hpos

/-- **The operator bound from part (b) of the comparison lemma.** For the points
`z_h = W s_h / 2` with `W ⪰ 1`, distinct rows `s_h` with `‖s_h‖ ≤ 1`, a matrix `U` with
`U U^T ⪯ 1` and `a > 0`: `(J_{i,a} U)^* (J_{i,a} U) ⪯ (1 + 2/a) · 1`. -/
theorem pot_levelGram_anchor_le {a : ℝ} (ha : 0 < a) {W : Matrix ι ι ℝ} (hW : 1 ≤ W)
    {S : Matrix X ι ℝ} (hS : Function.Injective S) (hs : ∀ i, S i ⬝ᵥ S i ≤ 1)
    {U : Matrix ι κ ℝ} (hU : U * Uᵀ ≤ 1) (i : X) :
    levelGram a (anchorPts W S) S U i ≤ (1 + 2 / a) • (1 : Matrix κ κ ℝ) := by
  have hWt : Wᵀ = W := by
    have h := (Matrix.le_iff.1 hW).1
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one] at h
    exact sub_left_inj.1 h
  have hWpd : W.PosDef := by
    have := PosDef.one.add_posSemidef (Matrix.le_iff.1 hW)
    rwa [add_sub_cancel] at this
  have hWu : IsUnit W.det := hWpd.det_pos.ne'.isUnit
  have hUU : Uᵀ * U ≤ 1 := by
    have h := posSemidef_smul_one_sub_mul_transpose (A := Uᵀ) (c := 1) zero_le_one
      (by rw [transpose_transpose, one_smul]; exact Matrix.le_iff.1 hU)
    rw [transpose_transpose, one_smul] at h
    exact Matrix.le_iff.2 h
  have hc : 0 ≤ 1 + 2 / a := by positivity
  refine le_of_forall_dotProduct_mulVec_le (levelGram_posSemidef _ _ S U i).1
    (PosSemidef.one.smul hc).1 fun w => ?_
  set v := U *ᵥ w with hv
  have e1 : w ⬝ᵥ levelGram a (anchorPts W S) S U i *ᵥ w =
      (interp a (anchorPts W S) S i *ᵥ v) ⬝ᵥ (interp a (anchorPts W S) S i *ᵥ v) := by
    rw [levelGram, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hv, mulVec_mulVec]
  have e2 : w ⬝ᵥ ((1 + 2 / a) • (1 : Matrix κ κ ℝ)) *ᵥ w = (1 + 2 / a) * (w ⬝ᵥ w) := by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [e1, e2]
  obtain ⟨-, hup⟩ := interp_anchor_bounds ha hWt hWu hS i v
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsv : (S *ᵥ v) i ^ 2 ≤ v ⬝ᵥ v := by
    have e : (S *ᵥ v) i = S i ⬝ᵥ v := rfl
    have hcs : (S i ⬝ᵥ v) ^ 2 ≤ (S i ⬝ᵥ S i) * (v ⬝ᵥ v) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (S i) v
      simpa [dotProduct, sq] using this
    rw [e]
    nlinarith [hs i]
  have hWv := pot_inv_mulVec_dot_le hW v
  have hvw : v ⬝ᵥ v ≤ w ⬝ᵥ w := by
    have := dotProduct_mulVec_le_of_le hUU w
    rwa [one_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
  calc _ ≤ (S *ᵥ v) i ^ 2 + 2 * ((W⁻¹ *ᵥ v) ⬝ᵥ (W⁻¹ *ᵥ v)) / a := hup
    _ ≤ v ⬝ᵥ v + 2 * (v ⬝ᵥ v) / a := by gcongr
    _ = (1 + 2 / a) * (v ⬝ᵥ v) := by ring
    _ ≤ (1 + 2 / a) * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_left hvw hc

omit [Fintype X] [DecidableEq X] in
/-- `U U^T = D⁻¹` with `D ⪰ 1` gives `U U^T ⪯ 1`. -/
theorem pot_mul_transpose_le_one {D U : Matrix ι ι ℝ} (hD : 1 ≤ D) (hU : U * Uᵀ = D⁻¹) :
    U * Uᵀ ≤ 1 := by
  rw [hU]
  have := pot_inv_le_inv PosDef.one hD
  rwa [inv_one] at this

/-- **`‖B_{ij}‖_op ≤ 2` under the paper's hypotheses**: unit (or shorter) distinct rows `s_h`,
`W ⪰ 1`, `D ⪰ 1`, `U U^T = D⁻¹` (for instance `U = D^{-1/2}`) and `a ≥ 1`:
`(J_{i,a} U)^* (J_{i,a} U) ⪯ 4`. -/
theorem pot_levelGram_anchor_le_four {a : ℝ} (ha : 1 ≤ a) {W : Matrix ι ι ℝ} (hW : 1 ≤ W)
    {S : Matrix X ι ℝ} (hS : Function.Injective S) (hs : ∀ i, S i ⬝ᵥ S i ≤ 1)
    {D U : Matrix ι ι ℝ} (hD : 1 ≤ D) (hU : U * Uᵀ = D⁻¹) (i : X) :
    levelGram a (anchorPts W S) S U i ≤ (4 : ℝ) • (1 : Matrix ι ι ℝ) := by
  refine (pot_levelGram_anchor_le (by linarith) hW hS hs (pot_mul_transpose_le_one hD hU)
    i).trans ?_
  rw [Matrix.le_iff, ← sub_smul]
  refine PosSemidef.one.smul ?_
  have : 2 / a ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- **The bounds of the potential under the paper's hypotheses.** For the points
`z_h = W s_h / 2` with `W ⪰ 1`, distinct rows with `‖s_h‖ ≤ 1`, `D ⪰ 1`, `U U^T = D⁻¹`, `t ≥ 1`,
`1 ≤ d ≤ n + 1` and a probability law `μ`: `log 2 · 2^{-j} r_j ≤ F(μ, D)` for every `j ≤ L`, and
`F(μ, D) ≤ 320 log²(2n) R + 1` for every `R ≥ max_l 2^{-l} r_l`. -/
theorem transportPot_anchor_bounds {W : Matrix ι ι ℝ} (hW : 1 ≤ W) {S : Matrix X ι ℝ}
    (hS : Function.Injective S) (hs : ∀ i, S i ⬝ᵥ S i ≤ 1) {D U : Matrix ι ι ℝ} (hD : 1 ≤ D)
    (hU : U * Uᵀ = D⁻¹) {t : ℝ} (ht : 1 ≤ t) {n : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ Fintype.card ι)
    (hdn : Fintype.card ι ≤ n + 1) {μ : X → ℝ} (hμ : IsLaw μ) {R : ℝ}
    (hR : ∀ l ≤ scaleL (Fintype.card ι), scaleRank μ t (anchorPts W S) S U l / 2 ^ l ≤ R) :
    (∀ j ≤ scaleL (Fintype.card ι),
      Real.log 2 * (scaleRank μ t (anchorPts W S) S U j / 2 ^ j) ≤
        transportPot μ t (anchorPts W S) S U) ∧
      transportPot μ t (anchorPts W S) S U ≤ 320 * Real.log (2 * n) ^ 2 * R + 1 := by
  have hWpd : W.PosDef := by
    have := PosDef.one.add_posSemidef (Matrix.le_iff.1 hW)
    rwa [add_sub_cancel] at this
  have hz := anchorPts_injective hWpd.det_pos.ne'.isUnit hS
  exact ⟨fun j hj => log_two_mul_le_transportPot hμ.1 t _ S U hj,
    transportPot_le hz S U (by linarith) hn hd hdn hμ
      (fun i => pot_levelGram_anchor_le_four ht hW hS hs hD hU i) hR⟩

end Anchor

end CommunicationComplexity.CubeRootRank
