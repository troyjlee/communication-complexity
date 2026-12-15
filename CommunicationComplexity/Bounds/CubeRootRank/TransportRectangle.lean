import CommunicationComplexity.Bounds.CubeRootRank.TransportStep
import CommunicationComplexity.Bounds.CubeRootRank.TransportIteration
import CommunicationComplexity.Bounds.CubeRootRank.TerminalRectangle

/-!
# From local predictions to a rectangle

Song–Zhang, Lemma "From local predictions to a rectangle" (Lemma 3.11, analytic milestone 6 of
`docs/plans/CUBE_ROOT_RANK_PLAN.md`) as one statement. The proof runs the iteration of the paper
on concrete states: start with the given row law and `D = I`; while the rows
`G = {i : P_{i0} = 0}` have mass less than `1/2`, choose an anchor `x` and a new row law
(`exists_transport_update`, from the one-step decrease of `TransportStep.lean` and the truncation
of `TransportTruncation.lean` and `TransportIteration.lean`) and replace `D` by
`D + λ_L^{-2} J_{x,t}^T J_{x,t}`; the iteration
stops after `O(log³(2n))` updates (`exists_transport_stop`). At the stopped state the terminal
stage (`exists_terminal_rectangle_of_scaleProj`) gives a monochromatic rectangle for the final
row law, and the accumulated likelihood ratio transfers its row mass back to the original law.

## Setting

As in `TransportPotential.lean` and `TerminalRectangle.lean`: the rows `s_i` are the rows of
`S : Matrix X ι ℝ`, the points are `z_h = W s_h / 2` (`anchorPts W S`),
`J_x = J_{x,t} = interp t z S x`, `d = |ι|`, `L = scaleL d`, `λ_L = scaleLam d L`, and
`ℓ = log(2n)`. A state of the iteration is a row law `μ`, the list `x_1, …, x_k` of the anchors
chosen so far (repetitions allowed) and a square matrix `U` with `U U^T = D⁻¹` for
`D = I + λ_L^{-2} ∑_j J_{x_j}^T J_{x_j}` (the paper's `U = D^{-1/2}`). Its potential is
`transportPot μ t z S U` and `transportRad μ t z S U` is the paper's
`R = max_{j ≤ L} 2^{-j} r_j`.

## Results

* `transport_posDef_of_one_le`, `transport_factor_iff`: `D ⪰ I` is positive definite, and for a
  positive definite `D` and a square `U`, `U U^T = D⁻¹ ↔ U^T D U = I` (the convention of the
  potential and that of the terminal stage).
* `transportRad` (`R`), with `le_transportRad`, `exists_eq_transportRad` and `transportRad_eq`
  (at a maximizing index `j`, `R = 2^{-j} r_j`).
* `half_lt_scaleRank_of_running`: `μ(G) < 1/2` gives `r_0 > 1/2`.
* `abs_transportRowPot_le`: each row contributes at most `320 ℓ² d + 1` to the potential (the
  paper's `O(n log² n)`), for `W ⪰ I`, `D ⪰ I`, `U U^T = D⁻¹`, distinct rows with `‖s_i‖ ≤ 1`,
  `t ≥ 1` and `1 ≤ d ≤ n + 1`.
* `transport_running_bounds`: at a state with `r_0 > 1/2`: `R > 1/2` and
  `(log 2) R ≤ F ≤ 320 ℓ² R + 1`.
* `transport_deletion_budget`: `80 (320 ℓ² d + 1) (12 n^{-90} + n^{-40}) ≤ 1/2` for `n ≥ 2` and
  `d ≤ n + 1` (the truncation loses at most `R/40` when `R > 1/2`).
* `exists_transport_update` (**one update**): from a state with `D ⪰ I`, `U U^T = D⁻¹` and
  `r_0 > 1/2` there are a maximizing index `j < L`, an anchor `x` with `μ_x > 0`, a probability
  law `ν` with `ν ≤ exp(4800 (1 + C²) t ℓ²) μ` and a square `U'` with
  `U' U'^T = (D + λ_L^{-2} J_x^T J_x)⁻¹` such that `F(ν, U') ≤ F(μ, U) - 2^{-j} r_j / 40`.
* `transport_count_le`: `1 + 40 (Λ + 2) log(2B / log 2) ≤ 105000 ℓ³` for `Λ = 320 ℓ²`,
  `B = 320 ℓ² d + 1`, `n ≥ 2`, `d ≤ n + 1` (the number of updates is `O(log³(2n))`).
* `transport_size_of_le`: the size condition `2^30 (105000 ℓ³) d^9 ≤ n^10` holds for every
  `n ≥ 2^130` with `d ≤ n + 1`.
* `transport_original_mass`: if `μ_f ≤ ρ^m μ_0`, `μ_f(G) ≥ 1/2`, `μ_f(A) ≥ (7/16) μ_f(G)`,
  `μ_Y(Y') > 0` and `-log μ_Y(Y') ≤ (16/3)(m b + 1)`, then `μ_0(A) μ_Y(Y') > 0` and
  `-log(μ_0(A) μ_Y(Y')) ≤ m log ρ + log(32/7) + (16/3)(m b + 1)`.
* `exists_transport_terminal_state` (**the iteration**): from every probability law `μ` there
  are `m ≤ 105000 ℓ³` anchors `x_1, …, x_m`, a probability law `ν` with
  `ν ≤ exp(4800 (1 + C²) t ℓ²)^m μ` and a square `U` with
  `U^T (I + λ_L^{-2} ∑_j J_{x_j}^T J_{x_j}) U = I` such that `ν(G) ≥ 1/2` for
  `G = {i : P_{i0} = 0}` (computed with this `U`).
* **`exists_transport_rectangle`** (**Lemma 3.11**): under the hypotheses of the lemma, every
  probability law `μ_X` on the rows admits a rectangle `A × Y'` on which `S` is constant, with
  `μ_X(A) μ_Y(Y') > 0` and
  `-log(μ_X(A) μ_Y(Y')) ≤ 504000000 (1 + C²) t ℓ⁵ + 560000 b ℓ³ + 8`.
  `exists_transport_rectangle_of_le`: the same with the size condition replaced by
  `n ≥ 2^130`.

## Differences from the paper

* The constants are explicit: at most `105000 log³(2n)` updates, each with likelihood ratio at
  most `exp(4800 (1 + C²) t log²(2n))` (an upper bound for the paper's `8 N n^{40}`), and
  `-log μ(R) ≤ 504000000 (1 + C²) t log⁵(2n) + 560000 b log³(2n) + 8` for the paper's
  `O(1 + (1 + C²) t log⁵(2n) + b log³(2n))`.
* "`n` sufficiently large" is `n ≥ 2` together with
  `2^30 (105000 log³(2n)) d^9 ≤ n^10`, the terminal stage's `2^30 m d^9 ≤ n^10` for the bound on
  the number `m` of updates, in `exists_transport_rectangle`; it holds for every `n ≥ 2^130`
  (`transport_size_of_le`), and `exists_transport_rectangle_of_le` assumes only `n ≥ 2^130`.
* The paper's `‖W s_i‖ ≤ C` is stated as `‖z_i‖ ≤ C/2` for `z_i = W s_i / 2` (the same
  condition); `C ≤ C_0 log^{K_0}(2n)` is not needed, the bound being explicit in `C`. Unit rows
  are weakened to `‖s_i‖ ≤ 1`, and `t ∈ [1, n]` to `t ≥ 1`.
* `d ≥ 1` and `b ≥ 0` are not assumed: they follow from `S_iy = ±1` (with `X` and `Y`
  nonempty, as `μ_X` and `μ_Y` are probability laws) and from `I(Y; Z_x) ≥ 0`.
* The bound `‖J_{x,t} C_x^{1/2}‖_HS ≤ 4 √d n^{-5}` is stated in the squared form
  `tr[J_{x,t} C_x J_{x,t}^T] ≤ 16 d n^{-10}`.
* `U = D^{-1/2}` is replaced by any square `U` with `U U^T = D⁻¹` (equivalently `U^T D U = I`,
  `transport_factor_iff`); the potential depends on `U` only through `U U^T`
  (`transportPot_congr`), and `G` is computed with the `U` of the stopped state.
* The update is the paper's (the anchor and the conditional law of the remaining pairs of
  `exists_anchor_bounded_ratio_paper`), but the iteration uses only the properties exported by
  `exists_transport_update`: `μ_x > 0`, `ν` a probability law, the likelihood ratio and the
  decrease `R/40`. The likelihood ratio is bounded by `exp(4800 (1 + C²) t ℓ²)` at every update,
  through `log(8 N n^{40}) ≤ 4800 (1 + C²) t ℓ²`.
* The bound `F_0 = O(n log²(2n))` on the initial potential is `F(μ_X, I) ≤ 320 ℓ² d + 1`, from
  the per-row bound; the number of updates is bounded through `transport_iterations_le` with
  `Λ = 320 ℓ²` and `B = 320 ℓ² d + 1`.
* The rectangle's mass is for the product of the original row law `μ_X` and `μ_Y`, as in the
  paper; the restrictions to `G`, `G'` and `A` cost the factor `7/32` (`log(32/7)` in the bound).

## Not proved

Nothing of the lemma is left open; the threshold `2^130` for "`n` sufficiently large" is proved
(`transport_size_of_le`), not optimized. Its hypotheses on the observations (`I(Y; Z_x) ≤ b` and the
trace bound at every anchor `x`) are inputs; the application in `ProductRectangle.lean`
(`exists_rect_of_rowAnchors`) discharges them from the prediction lemmas (`SignRefinement.lean`,
`AnchorInterpolation.lean`).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

/-! ### The two conventions for `U` -/

section Factor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `D ⪰ I` is positive definite. -/
theorem transport_posDef_of_one_le {D : Matrix ι ι ℝ} (hD : 1 ≤ D) : D.PosDef := by
  have h := PosDef.one.add_posSemidef (Matrix.le_iff.mp hD)
  rwa [add_sub_cancel] at h

/-- **The two conventions agree.** For a positive definite `D` and a square `U`,
`U U^T = D⁻¹` (the convention of the potential) if and only if `U^T D U = I` (the convention of
the terminal stage). -/
theorem transport_factor_iff {D U : Matrix ι ι ℝ} (hD : D.PosDef) :
    U * Uᵀ = D⁻¹ ↔ Uᵀ * D * U = 1 := by
  constructor
  · intro h
    have e : (D * U) * Uᵀ = 1 := by
      rw [Matrix.mul_assoc, h, Matrix.mul_nonsing_inv _ hD.det_pos.ne'.isUnit]
    rw [Matrix.mul_assoc]
    exact mul_eq_one_comm.1 e
  · intro h
    rw [Matrix.mul_assoc] at h
    have e := mul_eq_one_comm.1 h
    rw [Matrix.mul_assoc] at e
    exact (Matrix.inv_eq_right_inv e).symm

end Factor

/-! ### The paper's `R` and the running condition -/

section Running

variable {X ι κ E : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E]

/-- The paper's `R = max_{j ≤ L} 2^{-j} r_j`, with `L = scaleL d`, `d` the number of columns of
`U`, and `r_j = scaleRank μ t z S U j`. -/
noncomputable def transportRad (μ : X → ℝ) (t : ℝ) (z : X → E) (S : Matrix X ι ℝ)
    (U : Matrix ι κ ℝ) : ℝ :=
  (Finset.range (scaleL (Fintype.card κ) + 1)).sup' Finset.nonempty_range_add_one
    fun l => scaleRank μ t z S U l / 2 ^ l

theorem le_transportRad (μ : X → ℝ) (t : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ)
    {l : ℕ} (hl : l ≤ scaleL (Fintype.card κ)) :
    scaleRank μ t z S U l / 2 ^ l ≤ transportRad μ t z S U :=
  Finset.le_sup' (fun l => scaleRank μ t z S U l / 2 ^ l)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hl))

theorem exists_eq_transportRad (μ : X → ℝ) (t : ℝ) (z : X → E) (S : Matrix X ι ℝ)
    (U : Matrix ι κ ℝ) :
    ∃ j ≤ scaleL (Fintype.card κ), transportRad μ t z S U = scaleRank μ t z S U j / 2 ^ j := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun l => scaleRank μ t z S U l / 2 ^ l)
  exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), h⟩

/-- At a maximizing index `j ≤ L`, `R = 2^{-j} r_j`. -/
theorem transportRad_eq (μ : X → ℝ) (t : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ)
    {j : ℕ} (hj : j ≤ scaleL (Fintype.card κ))
    (hmax : ∀ l ≤ scaleL (Fintype.card κ),
      scaleRank μ t z S U l / 2 ^ l ≤ scaleRank μ t z S U j / 2 ^ j) :
    transportRad μ t z S U = scaleRank μ t z S U j / 2 ^ j :=
  le_antisymm (Finset.sup'_le _ _ fun l hl => hmax l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))
    (le_transportRad μ t z S U hj)

/-- **The running condition.** If the rows with `P_{i0} = 0` have mass less than `1/2` under a
probability law `μ`, then `r_0 > 1/2`. -/
theorem half_lt_scaleRank_of_running {μ : X → ℝ} (hμ : IsLaw μ) (t : ℝ) (z : X → E)
    (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ)
    (h : ∑ i ∈ Finset.univ.filter (fun i => scaleProj t z S U 0 i = 0), μ i < 1 / 2) :
    1 / 2 < scaleRank μ t z S U 0 := by
  classical
  apply half_lt_scaleRank_zero hμ.1
  have e : ∑ i ∈ Finset.univ.filter (fun i => scaleProj t z S U 0 i = 0), μ i +
      (∑ i, if scaleProj t z S U 0 i ≠ 0 then μ i else 0) = 1 := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← hμ.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : scaleProj t z S U 0 i = 0 <;> simp [hi]
  linarith

end Running

/-! ### The concrete potential -/

section Concrete

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- **The per-row bound** (the paper's "each row contribution is `O(n log² n)`"): for the points
`z_h = W s_h / 2` with `W ⪰ I`, distinct rows with `‖s_h‖ ≤ 1`, `D ⪰ I`, `U U^T = D⁻¹`, `t ≥ 1`
and `1 ≤ d ≤ n + 1`, every row contributes at most `320 log²(2n) d + 1` to the potential. (The
upper bound of `transportPot_anchor_bounds` at the point mass at the row, with `R = d`.) -/
theorem abs_transportRowPot_le {W D U : Matrix ι ι ℝ} (hW : 1 ≤ W) (hD : 1 ≤ D)
    (hU : U * Uᵀ = D⁻¹) {S : Matrix X ι ℝ} (hinj : Function.Injective S)
    (hrow : ∀ i, S i ⬝ᵥ S i ≤ 1) {t : ℝ} (ht : 1 ≤ t) {n : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ Fintype.card ι) (hdn : Fintype.card ι ≤ n + 1) (i : X) :
    |transportRowPot t (anchorPts W S) S U i| ≤
      320 * Real.log (2 * n) ^ 2 * Fintype.card ι + 1 := by
  classical
  let δ : X → ℝ := fun k => if i = k then 1 else 0
  have hδ : IsLaw δ := ⟨fun k => by dsimp [δ]; split <;> norm_num, by simp [δ]⟩
  have hr : ∀ l ≤ scaleL (Fintype.card ι),
      scaleRank δ t (anchorPts W S) S U l / 2 ^ l ≤ Fintype.card ι := by
    intro l _
    exact (div_le_self (scaleRank_nonneg hδ.1 _ _ _ _ l)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (scaleRank_le_card hδ _ _ _ _ l)
  have hu := (transportPot_anchor_bounds hW hinj hrow hD hU ht hn hd hdn hδ hr).2
  rw [transportPot_eq_sum] at hu
  rw [abs_of_nonneg (transportRowPot_nonneg _ _ _ _ _)]
  simpa [δ] using hu

/-- **The bounds at a running state.** For the points `z_h = W s_h / 2` with `W ⪰ I`, distinct
rows with `‖s_h‖ ≤ 1`, `D ⪰ I`, `U U^T = D⁻¹`, `t ≥ 1`, `d ≤ n + 1`, `n ≥ 1` and a probability
law `μ` with `r_0 > 1/2`: `R > 1/2` and `(log 2) R ≤ F(μ, D) ≤ 320 log²(2n) R + 1`. -/
theorem transport_running_bounds {W D U : Matrix ι ι ℝ} (hW : 1 ≤ W) (hD : 1 ≤ D)
    (hU : U * Uᵀ = D⁻¹) {S : Matrix X ι ℝ} (hinj : Function.Injective S)
    (hrow : ∀ i, S i ⬝ᵥ S i ≤ 1) {t : ℝ} (ht : 1 ≤ t) {n : ℕ} (hn : 1 ≤ n)
    (hdn : Fintype.card ι ≤ n + 1) {μ : X → ℝ} (hμ : IsLaw μ)
    (hrun : 1 / 2 < scaleRank μ t (anchorPts W S) S U 0) :
    1 / 2 < transportRad μ t (anchorPts W S) S U ∧
      Real.log 2 * transportRad μ t (anchorPts W S) S U ≤
        transportPot μ t (anchorPts W S) S U ∧
      transportPot μ t (anchorPts W S) S U ≤
        320 * Real.log (2 * n) ^ 2 * transportRad μ t (anchorPts W S) S U + 1 := by
  have hd : 1 ≤ Fintype.card ι := by
    have h := scaleRank_le_card hμ t (anchorPts W S) S U 0
    have h0 : (0 : ℝ) < Fintype.card ι := by linarith
    have : 0 < Fintype.card ι := by exact_mod_cast h0
    omega
  obtain ⟨j, hj, hR⟩ := exists_eq_transportRad μ t (anchorPts W S) S U
  have hb := transportPot_anchor_bounds hW hinj hrow hD hU ht hn hd hdn hμ
    (R := transportRad μ t (anchorPts W S) S U) fun l hl => le_transportRad _ _ _ _ _ hl
  refine ⟨hrun.trans_le ?_, ?_, hb.2⟩
  · have := le_transportRad μ t (anchorPts W S) S U (Nat.zero_le _)
    simpa using this
  · rw [hR]
    exact hb.1 j hj

/-- **The deletion budget** of the truncation: for `n ≥ 2` and `d ≤ n + 1`,
`80 (320 log²(2n) d + 1) (12 n^{-90} + n^{-40}) ≤ 1/2`. -/
theorem transport_deletion_budget {d n : ℕ} (hn : 2 ≤ n) (hdn : d ≤ n + 1) :
    80 * (320 * Real.log (2 * n) ^ 2 * d + 1) *
      (12 / (n : ℝ) ^ 90 + 1 / (n : ℝ) ^ 40) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by linarith
  have hd : (d : ℝ) ≤ n + 1 := by exact_mod_cast hdn
  have hlog0 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 * n) ≤ 2 * n := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (2 : ℝ) * n)]
  have hsq := pow_le_pow_left₀ hlog0 hlog 2
  have hprod := mul_le_mul hsq (show (d : ℝ) ≤ 2 * n by linarith)
    (Nat.cast_nonneg d) (sq_nonneg _)
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ h1
  have hM : 320 * Real.log (2 * n) ^ 2 * d + 1 ≤ 2561 * (n : ℝ) ^ 3 := by nlinarith
  have hden : (n : ℝ) ^ 40 ≤ (n : ℝ) ^ 90 := pow_le_pow_right₀ h1 (by decide)
  have h12 : (12 : ℝ) / (n : ℝ) ^ 90 ≤ 12 / (n : ℝ) ^ 40 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  have htail : (12 : ℝ) / (n : ℝ) ^ 90 + 1 / (n : ℝ) ^ 40 ≤ 13 / (n : ℝ) ^ 40 := by
    calc _ ≤ 12 / (n : ℝ) ^ 40 + 1 / (n : ℝ) ^ 40 := add_le_add h12 le_rfl
      _ = _ := by ring
  have hlarge : (80 * 2561 * 13 * 2 : ℝ) ≤ (n : ℝ) ^ 37 :=
    (show (80 * 2561 * 13 * 2 : ℝ) ≤ (2 : ℝ) ^ 37 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) h2 _)
  calc _ ≤ 80 * (2561 * (n : ℝ) ^ 3) * (13 / (n : ℝ) ^ 40) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) htail (by positivity)
        (by positivity)
    _ ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      rw [show (n : ℝ) ^ 40 = (n : ℝ) ^ 3 * (n : ℝ) ^ 37 by ring]
      nlinarith only [mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ (n : ℝ) ^ 3)]

/-- **One update** (the paper's choice of the next state). Let the points be `z_h = W s_h / 2`
with `W ⪰ I`, distinct rows with `‖s_h‖ ≤ 1` and `‖z_h‖ ≤ C/2`; let `D ⪰ I`, `U U^T = D⁻¹`,
`t ≥ 1`, `n ≥ 2`, `d ≤ n + 1`, and let `μ` be a probability law with `r_0 > 1/2`. Then there is
an index `j < L` maximizing `2^{-j} r_j` over `j ≤ L`, an anchor `x` with `μ_x > 0`, a
probability law `ν` on the rows with `ν ≤ exp(4800 (1 + C²) t log²(2n)) μ`, and a square `U'`
with `U' U'^T = (D + λ_L^{-2} J_{x,t}^T J_{x,t})⁻¹`, such that
`F(ν, U') ≤ F(μ, U) - 2^{-j} r_j / 40`. (In the proof `ν` is the conditional law of the
remaining pairs of `exists_anchor_bounded_ratio_paper`; the statement exports only the
properties listed.) -/
theorem exists_transport_update {W D U : Matrix ι ι ℝ} (hW : 1 ≤ W) (hD : 1 ≤ D)
    (hU : U * Uᵀ = D⁻¹) {S : Matrix X ι ℝ} (hinj : Function.Injective S)
    (hrow : ∀ i, S i ⬝ᵥ S i ≤ 1) {t C : ℝ} (ht : 1 ≤ t)
    (hzC : ∀ i, ‖anchorPts W S i‖ ≤ C / 2) {n : ℕ} (hn : 2 ≤ n)
    (hdn : Fintype.card ι ≤ n + 1) {μ : X → ℝ} (hμ : IsLaw μ)
    (hrun : 1 / 2 < scaleRank μ t (anchorPts W S) S U 0) :
    ∃ j < scaleL (Fintype.card ι),
      (∀ l ≤ scaleL (Fintype.card ι), scaleRank μ t (anchorPts W S) S U l / 2 ^ l ≤
        scaleRank μ t (anchorPts W S) S U j / 2 ^ j) ∧
      ∃ (x : X) (ν : X → ℝ) (U' : Matrix ι ι ℝ), 0 < μ x ∧ IsLaw ν ∧
        U' * U'ᵀ = (D + (scaleLam (Fintype.card ι) (scaleL (Fintype.card ι)) ^ 2)⁻¹ •
          ((interp t (anchorPts W S) S x)ᵀ * interp t (anchorPts W S) S x))⁻¹ ∧
        (∀ i, ν i ≤ Real.exp (4800 * (1 + C ^ 2) * t * Real.log (2 * n) ^ 2) * μ i) ∧
        transportPot ν t (anchorPts W S) S U' ≤
          transportPot μ t (anchorPts W S) S U -
            scaleRank μ t (anchorPts W S) S U j / 2 ^ j / 40 := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hd : 1 ≤ Fintype.card ι := by
    have h := scaleRank_le_card hμ t (anchorPts W S) S U 0
    have h0 : (0 : ℝ) < Fintype.card ι := by linarith
    have : 0 < Fintype.card ι := by exact_mod_cast h0
    omega
  have hsmall := transport_deletion_budget hn hdn
  let d := Fintype.card ι
  let z := anchorPts W S
  let w := (scaleLam d (scaleL d) ^ 2)⁻¹
  let M := 320 * Real.log (2 * n) ^ 2 * Fintype.card ι + 1
  have hw : 0 ≤ w := inv_nonneg.mpr (sq_nonneg _)
  have hz := anchorPts_injective (transport_posDef_of_one_le hW).det_pos.ne'.isUnit hinj
  have htpos : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨j, hj, hmax, hdrop⟩ :=
    exists_transportPot_step hz S (transport_posDef_of_one_le hD) hU htpos hμ hrun
  let c := scaleA t d j * scaleA t d (j + 1) / (scaleA t d j - scaleA t d (j + 1))
  let R := scaleRank μ t z S U j / 2 ^ j
  have hR : 1 / 2 < R := by
    have h := hmax 0 (Nat.zero_le _)
    simp only [pow_zero, div_one] at h
    exact hrun.trans_le h
  have hL : 0 < scaleL d := scaleL_pos hd
  have hb := htpos.trans_le (le_scaleA htpos.le hL hj)
  have hab := scaleA_lt htpos hL (Nat.lt_succ_self j)
  have hc : 0 < c := div_pos (mul_pos (hb.trans hab) hb) (sub_pos.2 hab)
  obtain ⟨V, hV⟩ := exists_transportStep_factor (transport_posDef_of_one_le hD) hw t z S
  let φ := fun x => transportRowPot t z S (V x)
  have hφ (x i : X) : |φ x i| ≤ M := by
    have hJ := Matrix.posSemidef_conjTranspose_mul_self (interp t z S x)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hJ
    have hnew : 1 ≤ D + w • ((interp t z S x)ᵀ * interp t z S x) :=
      hD.trans (le_add_of_nonneg_right (Matrix.nonneg_iff_posSemidef.mpr (hJ.smul hw)))
    exact abs_transportRowPot_le hW hnew (hV x) hinj hrow ht hn1 hd hdn i
  have hF : transportPot μ t z S U ≤ M := by
    rw [transportPot_eq_sum]
    calc
      _ ≤ ∑ i, μ i * M := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans
          (abs_transportRowPot_le hW hD hU hinj hrow ht hn1 hd hdn i)) (hμ.1 i)
      _ = M := by rw [← Finset.sum_mul, hμ.2, one_mul]
  have hdec : ∑ i, ∑ x, coupling μ c z i x * φ x i ≤ transportPot μ t z S U - R / 20 := by
    have h := hdrop V hV
    change ∑ x ∈ Finset.univ.filter (fun x => 0 < μ x), μ x *
      transportPot (fun i => coupling μ c z i x / μ x) t z S (V x) ≤ _ at h
    rw [← transport_expect_eq (fun i x => coupling_nonneg μ c z i x)
      (sum_coupling_left hμ.1 hc.le z) φ]
    refine le_trans (le_of_eq ?_) h
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : 0 < μ x
    · simp only [hx, ite_true, transportPot_eq_sum, φ]
    · have h0 : μ x = 0 := le_antisymm (not_lt.1 hx) (hμ.1 x)
      simp [h0]
  obtain ⟨E, _, _, _, _, hlog, x, hx, hν, hratio, hp⟩ :=
    exists_anchor_bounded_ratio_paper hμ hn1 hdn ht hc.le (transport_coupling_scale_le htpos hj)
      z hzC φ hφ hF (lt_trans (by norm_num) hR) hdec (hsmall.trans hR.le)
  refine ⟨j, hj, hmax, x, _, V x, hx, hν, hV x, fun i => (hratio i).trans ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (hμ.1 i)
    exact (Real.log_le_iff_le_exp (by positivity)).mp hlog
  · rw [transportPot_eq_sum]
    exact hp

end Concrete

/-! ### The number of updates and the transfer of the row mass -/

/-- **The number of updates is `O(log³(2n))`.** With `ℓ = log(2n)`, `Λ = 320 ℓ²` and
`B = 320 ℓ² d + 1` (the bounds of `transport_running_bounds` and of the initial potential), for
`n ≥ 2` and `d ≤ n + 1`: `1 + 40 (Λ + 2) log(2B / log 2) ≤ 105000 ℓ³`. -/
theorem transport_count_le {n d : ℕ} (hn : 2 ≤ n) (hdn : d ≤ n + 1) :
    1 + 40 * (320 * Real.log (2 * n) ^ 2 + 2) *
        Real.log (2 * (320 * Real.log (2 * n) ^ 2 * d + 1) / Real.log 2) ≤
      105000 * Real.log (2 * n) ^ 3 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (d : ℝ) ≤ n + 1 := by exact_mod_cast hdn
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hl2 := iter_two_thirds_lt_log_two
  set ℓ := Real.log (2 * n) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    have h4 : Real.log 4 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
    have e4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hℓn : ℓ ≤ 2 * n := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * n)]
  set B := 320 * ℓ ^ 2 * d + 1 with hB
  have hBn : B ≤ 2561 * (n : ℝ) ^ 3 := by
    have hsq : ℓ ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ (by linarith) hℓn 2
    have hprod : ℓ ^ 2 * d ≤ (2 * n) ^ 2 * (2 * n) :=
      mul_le_mul hsq (by linarith) hd0 (by positivity)
    have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hBpos : 0 < B := by positivity
  have hq : 2 * B / Real.log 2 ≤ 2 ^ 13 * (n : ℝ) ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    nlinarith
  have hlogq : Real.log (2 * B / Real.log 2) ≤ 8 * ℓ := by
    have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) h2
    have hsplit : ℓ = Real.log 2 + Real.log n := by
      rw [hℓ, Real.log_mul (by norm_num) (by positivity)]
    calc Real.log (2 * B / Real.log 2) ≤ Real.log (2 ^ 13 * (n : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) hq
      _ = 13 * Real.log 2 + 3 * Real.log n := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast
          ring
      _ ≤ 8 * ℓ := by linarith
  have hΛ : 0 ≤ 40 * (320 * ℓ ^ 2 + 2) := by positivity
  have hℓ3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ hℓ1
  have hℓℓ3 : ℓ ≤ ℓ ^ 3 := by nlinarith
  calc 1 + 40 * (320 * ℓ ^ 2 + 2) * Real.log (2 * B / Real.log 2)
      ≤ 1 + 40 * (320 * ℓ ^ 2 + 2) * (8 * ℓ) := by
        have := mul_le_mul_of_nonneg_left hlogq hΛ
        linarith
    _ ≤ 105000 * ℓ ^ 3 := by nlinarith

/-- **The size condition holds for all large `n`.** For `n ≥ 2^130` and `d ≤ n + 1`:
`2^30 (105000 log³(2n)) d^9 ≤ n^10`. (Through `log(2n) ≤ 6 (2n)^{1/6}`, so
`log³(2n) ≤ 216 √(2n)`, `d^9 ≤ (2n)^9` and `√(2n) ≥ 2^65`.) -/
theorem transport_size_of_le {n d : ℕ} (hn : 2 ^ 130 ≤ n) (hdn : d ≤ n + 1) :
    2 ^ 30 * (105000 * Real.log (2 * n) ^ 3) * (d : ℝ) ^ 9 ≤ (n : ℝ) ^ 10 := by
  have hn' : (2 : ℝ) ^ 130 ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := le_trans (one_le_pow₀ (by norm_num)) hn'
  have hd : (d : ℝ) ≤ 2 * n := by
    have : (d : ℝ) ≤ n + 1 := by exact_mod_cast hdn
    linarith
  set x : ℝ := 2 * n with hx
  have hx0 : 0 < x := by positivity
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  -- `log x ≤ 6 x^{1/6}`, so `log³ x ≤ 216 √x`
  have hlog : Real.log x ≤ x ^ ((1 : ℝ) / 6) / (1 / 6) :=
    Real.log_le_rpow_div hx0.le (by norm_num)
  have hcube : (x ^ ((1 : ℝ) / 6)) ^ 3 = Real.sqrt x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
    norm_num
  have hlog3 : Real.log x ^ 3 ≤ 216 * Real.sqrt x := by
    calc Real.log x ^ 3 ≤ (x ^ ((1 : ℝ) / 6) / (1 / 6)) ^ 3 := pow_le_pow_left₀ hlog0 hlog 3
      _ = 216 * (x ^ ((1 : ℝ) / 6)) ^ 3 := by ring
      _ = 216 * Real.sqrt x := by rw [hcube]
  -- `√x ≥ 2^65`, so `√x = x / √x ≤ n / 2^64`
  have hsq : (2 : ℝ) ^ 65 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) hx0.le]
    rw [hx]
    calc ((2 : ℝ) ^ 65) ^ 2 = (2 : ℝ) ^ 130 := by norm_num
      _ ≤ (n : ℝ) := hn'
      _ ≤ 2 * (n : ℝ) := by linarith
  have hs : Real.sqrt x ≤ n / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have h2 : Real.sqrt x * 2 ^ 65 ≤ Real.sqrt x * Real.sqrt x :=
      mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg x)
    rw [h1, hx] at h2
    nlinarith
  have hL : Real.log x ^ 3 ≤ 216 * (n / 2 ^ 64) :=
    hlog3.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hd9 : (d : ℝ) ^ 9 ≤ (2 * n) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg d) hd 9
  calc 2 ^ 30 * (105000 * Real.log x ^ 3) * (d : ℝ) ^ 9 ≤
        2 ^ 30 * (105000 * (216 * (n / 2 ^ 64))) * (2 * n) ^ 9 := by
        apply mul_le_mul _ hd9 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by norm_num))
          (by norm_num)
    _ = (2 ^ 39 * 105000 * 216 / 2 ^ 64) * (n : ℝ) ^ 10 := by ring
    _ ≤ (n : ℝ) ^ 10 := mul_le_of_le_one_left (by positivity) (by norm_num)

/-- **The row mass at the original law.** If the final row law satisfies `μ_f ≤ ρ^m μ_0`
(`ρ > 0`), `μ_f(G) ≥ 1/2`, `μ_f(A) ≥ (7/16) μ_f(G)`, and the column set `Y'` has `μ_Y(Y') > 0`
and `-log μ_Y(Y') ≤ (16/3)(m b + 1)` (the conclusion of the terminal stage), then
`μ_0(A) μ_Y(Y') > 0` and `-log(μ_0(A) μ_Y(Y')) ≤ m log ρ + log(32/7) + (16/3)(m b + 1)`. -/
theorem transport_original_mass {X Y : Type*} {μ₀ μf : X → ℝ} {μY : Y → ℝ}
    {ρ b : ℝ} {m : ℕ} (hρ : 0 < ρ) (hchange : ∀ i, μf i ≤ ρ ^ m * μ₀ i)
    (G A : Finset X) (Y' : Finset Y) (hG : 1 / 2 ≤ ∑ i ∈ G, μf i)
    (hA : 7 / 16 * ∑ i ∈ G, μf i ≤ ∑ i ∈ A, μf i)
    (hY' : 0 < ∑ y ∈ Y', μY y)
    (hc : -Real.log (∑ y ∈ Y', μY y) ≤ 16 / 3 * ((m : ℝ) * b + 1)) :
    0 < (∑ i ∈ A, μ₀ i) * (∑ y ∈ Y', μY y) ∧
    -Real.log ((∑ i ∈ A, μ₀ i) * (∑ y ∈ Y', μY y)) ≤
      m * Real.log ρ + Real.log (32 / 7) + 16 / 3 * (m * b + 1) := by
  have hlow : (7 / 32 : ℝ) ≤ ∑ i ∈ A, μf i := by linarith
  have hf : 0 < ∑ i ∈ A, μf i := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 32) hlow
  obtain ⟨h₀, hlog⟩ := transport_logRatio_le hρ hchange A hf
  have hfrac : -Real.log (7 / 32) = Real.log (32 / 7) := by
    rw [← Real.log_inv]
    norm_num
  have hflog := Real.log_le_log (by norm_num) hlow
  refine ⟨mul_pos h₀ hY', ?_⟩
  rw [Real.log_mul h₀.ne' hY'.ne']
  linarith

/-! ### The iteration and the lemma -/

section Lemma

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- **The iteration of the lemma "From local predictions to a rectangle".** Let the points be
`z_h = W s_h / 2` with `W ⪰ I`, distinct rows with `‖s_h‖ ≤ 1` and `‖z_h‖ ≤ C/2`, `t ≥ 1`,
`n ≥ 2` and `1 ≤ d ≤ n + 1`, and let `μ` be a probability law on the rows. Then there are
`m ≤ 105000 log³(2n)` anchors `x_1, …, x_m` (repetitions allowed), a probability law `ν` with
`ν ≤ exp(4800 (1 + C²) t log²(2n))^m μ` and a square `U` with
`U^T (I + λ_L^{-2} ∑_j J_{x_j,t}^T J_{x_j,t}) U = I` such that the rows with
`P_{i0} = scaleProj t z S U 0 i = 0` have `ν`-mass at least `1/2`. In the proof they are the
anchors, the row law and the factor of the stopped state of the iteration started at `μ` and
`D = I`, which updates by `exists_transport_update` while these rows have mass less than `1/2`
(`exists_transport_stop`; `m` is the number of updates). -/
theorem exists_transport_terminal_state {W : Matrix ι ι ℝ} (hW : 1 ≤ W) {S : Matrix X ι ℝ}
    (hinj : Function.Injective S) (hrow : ∀ i, S i ⬝ᵥ S i ≤ 1) {t C : ℝ} (ht : 1 ≤ t)
    (hzC : ∀ i, ‖anchorPts W S i‖ ≤ C / 2) {n : ℕ} (hn : 2 ≤ n)
    (hd : 1 ≤ Fintype.card ι) (hdn : Fintype.card ι ≤ n + 1) {μ : X → ℝ} (hμ : IsLaw μ) :
    ∃ (m : ℕ) (x : Fin m → X) (ν : X → ℝ) (U : Matrix ι ι ℝ), IsLaw ν ∧
      Uᵀ * (1 + (scaleLam (Fintype.card ι) (scaleL (Fintype.card ι)) ^ 2)⁻¹ •
        ∑ j, (interp t (anchorPts W S) S (x j))ᵀ * interp t (anchorPts W S) S (x j)) * U = 1 ∧
      1 / 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => scaleProj t (anchorPts W S) S U 0 i = 0), ν i ∧
      (m : ℝ) ≤ 105000 * Real.log (2 * n) ^ 3 ∧
      ∀ i, ν i ≤ Real.exp (4800 * (1 + C ^ 2) * t * Real.log (2 * n) ^ 2) ^ m * μ i := by
  have hn1 : 1 ≤ n := by omega
  set z := anchorPts W S with hz
  set w := (scaleLam (Fintype.card ι) (scaleL (Fintype.card ι)) ^ 2)⁻¹ with hw
  set ℓ := Real.log (2 * n) with hℓ
  set ρ := Real.exp (4800 * (1 + C ^ 2) * t * ℓ ^ 2) with hρ
  set Gm : X → Matrix ι ι ℝ := fun x => (interp t z S x)ᵀ * interp t z S x with hGm
  have hw0 : 0 ≤ w := inv_nonneg.2 (sq_nonneg _)
  have hDm : ∀ l : List X, 1 ≤ 1 + w • (l.map Gm).sum := fun l => by
    have h0 : 0 ≤ (l.map Gm).sum := List.sum_nonneg fun A hA => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hA
      have := posSemidef_conjTranspose_mul_self (interp t z S x)
      rw [conjTranspose_eq_transpose_of_trivial] at this
      exact nonneg_iff_posSemidef.2 this
    exact le_add_of_nonneg_right
      (nonneg_iff_posSemidef.2 ((nonneg_iff_posSemidef.1 h0).smul hw0))
  have happ : ∀ (l : List X) (x : X),
      1 + w • ((l ++ [x]).map Gm).sum = (1 + w • (l.map Gm).sum) + w • Gm x := by
    intro l x
    simp [List.map_append, List.sum_append, smul_add, add_assoc]
  -- the states: a row law, the anchors chosen so far, and a factor `U` of `D⁻¹`
  let P : (X → ℝ) × List X × Matrix ι ι ℝ → Prop := fun p =>
    IsLaw p.1 ∧ p.2.2 * p.2.2ᵀ = (1 + w • (p.2.1.map Gm).sum)⁻¹
  let run : Subtype P → Prop := fun s =>
    ∑ i ∈ Finset.univ.filter (fun i => scaleProj t z S s.1.2.2 0 i = 0), s.1.1 i < 1 / 2
  let step : Subtype P → Subtype P → Prop := fun s s' => ∃ x, s'.1.2.1 = s.1.2.1 ++ [x]
  let pot : Subtype P → ℝ := fun s => transportPot s.1.1 t z S s.1.2.2
  let rad : Subtype P → ℝ := fun s => transportRad s.1.1 t z S s.1.2.2
  let law : Subtype P → X → ℝ := fun s => s.1.1
  have hbd : ∀ s, run s →
      1 / 2 < rad s ∧ Real.log 2 * rad s ≤ pot s ∧ pot s ≤ 320 * ℓ ^ 2 * rad s + 1 := by
    rintro ⟨⟨ν, l, U⟩, hν, hU⟩ hs
    exact transport_running_bounds hW (hDm l) hU hinj hrow ht hn1 hdn hν
      (half_lt_scaleRank_of_running hν _ _ _ _ hs)
  have hstep : ∀ s, run s → ∃ s', step s s' ∧ pot s' ≤ pot s - rad s / 40 ∧
      ∀ i, law s' i ≤ ρ * law s i := by
    rintro ⟨⟨ν, l, U⟩, hν, hU⟩ hs
    obtain ⟨j, hj, hmax, x, ν', U', -, hν', hU', hratio, hp⟩ :=
      exists_transport_update hW (hDm l) hU hinj hrow ht hzC hn hdn hν
        (half_lt_scaleRank_of_running hν _ _ _ _ hs)
    refine ⟨⟨(ν', l ++ [x], U'), hν', ?_⟩, ⟨x, rfl⟩, ?_, hratio⟩
    · rw [happ]
      exact hU'
    · change transportPot ν' t z S U' ≤ transportPot ν t z S U - transportRad ν t z S U / 40
      rw [transportRad_eq _ _ _ _ _ hj.le hmax]
      exact hp
  have hB : Real.log 2 ≤ 2 * (320 * ℓ ^ 2 * Fintype.card ι + 1) := by
    have h := Real.log_two_lt_d9
    norm_num at h
    have : 0 ≤ 320 * ℓ ^ 2 * (Fintype.card ι : ℝ) := by positivity
    linarith
  let s₀ : Subtype P := ⟨(μ, [], 1), hμ, by simp⟩
  have h₀ : pot s₀ ≤ 320 * ℓ ^ 2 * Fintype.card ι + 1 := by
    change transportPot μ t z S 1 ≤ _
    rw [transportPot_eq_sum]
    calc ∑ i, μ i * transportRowPot t z S 1 i ≤ ∑ i, μ i * (320 * ℓ ^ 2 * Fintype.card ι + 1) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((le_abs_self _).trans
            (abs_transportRowPot_le hW le_rfl (by simp) hinj hrow ht hn1 hd hdn i)) (hμ.1 i)
      _ = _ := by rw [← Finset.sum_mul, hμ.2, one_mul]
  obtain ⟨m, s, hs0, hchain, hstop, hm, hlaw⟩ :=
    exists_transport_stop run step pot rad law (Λ := 320 * ℓ ^ 2) (by positivity) hB
      (Real.exp_pos _).le hbd hstep s₀ h₀
  -- the number of anchors is the number of updates
  have hlen : ∀ k ≤ m, (s k).1.2.1.length = k := by
    intro k hk
    induction k with
    | zero => rw [hs0]; rfl
    | succ k ih =>
      obtain ⟨-, ⟨x, hx⟩, -⟩ := hchain k (by omega)
      rw [hx, List.length_append, ih (by omega)]
      rfl
  have hlm := hlen m le_rfl
  have hlaw' : ∀ i, (s m).1.1 i ≤ ρ ^ m * μ i := hlaw
  have hstop' : ¬ ∑ i ∈ Finset.univ.filter (fun i => scaleProj t z S (s m).1.2.2 0 i = 0),
      (s m).1.1 i < 1 / 2 := hstop
  have hm' := hm.trans (transport_count_le hn hdn)
  generalize s m = sm at hlm hlaw' hstop'
  obtain ⟨⟨ν, l, U⟩, hν, hU⟩ := sm
  dsimp only at hlm hlaw' hstop'
  subst hlm
  refine ⟨l.length, fun j => l[j.1], ν, U, hν, ?_, not_lt.1 hstop', hm', hlaw'⟩
  have e : ∑ j : Fin l.length, (interp t z S l[j.1])ᵀ * interp t z S l[j.1] = (l.map Gm).sum :=
    Fin.sum_univ_fun_getElem l Gm
  rw [e]
  exact (transport_factor_iff (transport_posDef_of_one_le (hDm l))).1 hU

/-- **From local predictions to a rectangle** (Song–Zhang, Lemma 3.11). Let `X` (rows) be
finite, `d = |ι|`, `n ≥ 2` with `d ≤ n + 1`, and let the rows `s_i` of `S` be distinct with
`‖s_i‖ ≤ 1`; let `W ⪰ I`, `z_i = W s_i / 2` (`anchorPts W S`) with `‖z_i‖ ≤ C/2` (the paper's
`‖W s_i‖ ≤ C`), and `t ≥ 1`. Let `μ_Y` be a positive probability law on the finite set `Y` and
`v_y ∈ ℝ^d` with `S_iy = s_i ⬝ v_y ∈ {±1}` and `E[v v^T] = I`. Suppose that every `x ∈ X` has
an observation `Z_x` of `Y` (joint weights `π x` with first marginal `μ_Y`) with
`I(Y; Z_x) ≤ b` and `tr[J_{x,t} C_x J_{x,t}^T] ≤ 16 d n^{-10}` (the paper's
`‖J_{x,t} C_x^{1/2}‖_HS ≤ 4 √d n^{-5}`), where `C_x = E[Cov(v_Y ∣ Z_x)]`, and that
`2^30 (105000 log³(2n)) d^9 ≤ n^10` ("`n` sufficiently large"). Then for every probability law
`μ_X` on the rows there are `A ⊆ X` and `Y' ⊆ Y` with `S` constant (`= σ ∈ {±1}`) on
`A × Y'`, `μ_X(A) μ_Y(Y') > 0` and
`-log(μ_X(A) μ_Y(Y')) ≤ 504000000 (1 + C²) t log⁵(2n) + 560000 b log³(2n) + 8`. -/
theorem exists_transport_rectangle {Y : Type*} [Fintype Y] {Zt : X → Type*}
    [∀ x, Fintype (Zt x)] {n : ℕ} (hn : 2 ≤ n) (hdn : Fintype.card ι ≤ n + 1)
    {S : Matrix X ι ℝ} (hinj : Function.Injective S) (hrow : ∀ i, S i ⬝ᵥ S i ≤ 1)
    {W : Matrix ι ι ℝ} (hW : 1 ≤ W) {C : ℝ} (hzC : ∀ i, ‖anchorPts W S i‖ ≤ C / 2)
    {t : ℝ} (ht : 1 ≤ t) {μY : Y → ℝ} (hμY : IsLaw μY) (hμYpos : ∀ y, 0 < μY y)
    (V : Y → ι → ℝ) (hS : ∀ i y, S i ⬝ᵥ V y = 1 ∨ S i ⬝ᵥ V y = -1) (hV : moment μY V = 1)
    (π : (x : X) → Y → Zt x → ℝ) (hπ0 : ∀ x y u, 0 ≤ π x y u)
    (hπ : ∀ x y, ∑ u, π x y u = μY y) {b : ℝ} (hb : ∀ x, mutualInfo (π x) ≤ b)
    (hJ : ∀ x, (interp t (anchorPts W S) S x * posteriorCov (π x) V *
      (interp t (anchorPts W S) S x)ᵀ).trace ≤ 16 * Fintype.card ι / (n : ℝ) ^ 10)
    (hsize : 2 ^ 30 * (105000 * Real.log (2 * n) ^ 3) * (Fintype.card ι : ℝ) ^ 9 ≤
      (n : ℝ) ^ 10)
    {μX : X → ℝ} (hμX : IsLaw μX) :
    ∃ A : Finset X, ∃ Y' : Finset Y,
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i ∈ A, ∀ y ∈ Y', S i ⬝ᵥ V y = σ) ∧
      0 < (∑ i ∈ A, μX i) * (∑ y ∈ Y', μY y) ∧
      -Real.log ((∑ i ∈ A, μX i) * (∑ y ∈ Y', μY y)) ≤
        504000000 * (1 + C ^ 2) * t * Real.log (2 * n) ^ 5 +
          560000 * b * Real.log (2 * n) ^ 3 + 8 := by
  classical
  -- `X` and `Y` are nonempty, so `d ≥ 1` and `b ≥ 0`
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hμX.2]; exact one_ne_zero : ∑ i, μX i ≠ 0)
  obtain ⟨y₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hμY.2]; exact one_ne_zero : ∑ y, μY y ≠ 0)
  have hd : 1 ≤ Fintype.card ι := by
    by_contra h
    have hι : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by omega)
    have h0 : S i₀ ⬝ᵥ V y₀ = 0 := by simp [dotProduct, Finset.univ_eq_empty]
    rcases hS i₀ y₀ with h1 | h1 <;> rw [h0] at h1 <;> norm_num at h1
  have hb0 : 0 ≤ b := (mutualInfo_nonneg_of (hπ0 i₀) hμY hμYpos (hπ i₀)).trans (hb i₀)
  -- the iteration
  obtain ⟨m, x, ν, U, hν, hU, hG, hm, hratio⟩ :=
    exists_transport_terminal_state hW hinj hrow ht hzC hn hd hdn hμX
  set ℓ := Real.log (2 * n) with hℓ
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hsz : 2 ^ 30 * (m : ℝ) * (Fintype.card ι : ℝ) ^ 9 ≤ (n : ℝ) ^ 10 := by
    refine le_trans ?_ hsize
    have := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2 ^ 30)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  -- the terminal stage, for the final row law
  obtain ⟨A, -, Y', hmono, hA, hY', hlogY⟩ :=
    exists_terminal_rectangle_of_scaleProj ν hν.1 hμY hμYpos S hinj V hS hV
      (transport_posDef_of_one_le hW).det_pos.ne'.isUnit (by linarith) π x
      (fun j y u => hπ0 (x j) y u) (fun j y => hπ (x j) y) (fun j => hb (x j))
      (n := (n : ℝ)) (by positivity) (fun j => hJ (x j)) hsz U hU _
      (fun i hi => (Finset.mem_filter.1 hi).2)
  -- back to the original row law
  obtain ⟨hpos, hlog⟩ := transport_original_mass (Real.exp_pos _) hratio _ A Y' hG hA hY' hlogY
  refine ⟨A, Y', hmono, hpos, hlog.trans ?_⟩
  rw [Real.log_exp]
  have hL : 0 ≤ 4800 * (1 + C ^ 2) * t * ℓ ^ 2 := by
    have : 0 ≤ t := by linarith
    positivity
  have h1 := mul_le_mul_of_nonneg_right hm hL
  have h2 := mul_le_mul_of_nonneg_right hm hb0
  have h3 : Real.log (32 / 7) ≤ 8 / 3 := by
    have h8 : Real.log (32 / 7) ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
    have e8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have e1 : 105000 * ℓ ^ 3 * (4800 * (1 + C ^ 2) * t * ℓ ^ 2) =
      504000000 * (1 + C ^ 2) * t * ℓ ^ 5 := by ring
  have e2 : 16 / 3 * (105000 * ℓ ^ 3 * b) = 560000 * b * ℓ ^ 3 := by ring
  nlinarith

/-- **Lemma 3.11 for `n ≥ 2^130`.** `exists_transport_rectangle` with the size hypothesis
`2^30 (105000 log³(2n)) d^9 ≤ n^10` replaced by `n ≥ 2^130`, which implies it
(`transport_size_of_le`, with `d ≤ n + 1`). -/
theorem exists_transport_rectangle_of_le {Y : Type*} [Fintype Y] {Zt : X → Type*}
    [∀ x, Fintype (Zt x)] {n : ℕ} (hn : 2 ^ 130 ≤ n) (hdn : Fintype.card ι ≤ n + 1)
    {S : Matrix X ι ℝ} (hinj : Function.Injective S) (hrow : ∀ i, S i ⬝ᵥ S i ≤ 1)
    {W : Matrix ι ι ℝ} (hW : 1 ≤ W) {C : ℝ} (hzC : ∀ i, ‖anchorPts W S i‖ ≤ C / 2)
    {t : ℝ} (ht : 1 ≤ t) {μY : Y → ℝ} (hμY : IsLaw μY) (hμYpos : ∀ y, 0 < μY y)
    (V : Y → ι → ℝ) (hS : ∀ i y, S i ⬝ᵥ V y = 1 ∨ S i ⬝ᵥ V y = -1) (hV : moment μY V = 1)
    (π : (x : X) → Y → Zt x → ℝ) (hπ0 : ∀ x y u, 0 ≤ π x y u)
    (hπ : ∀ x y, ∑ u, π x y u = μY y) {b : ℝ} (hb : ∀ x, mutualInfo (π x) ≤ b)
    (hJ : ∀ x, (interp t (anchorPts W S) S x * posteriorCov (π x) V *
      (interp t (anchorPts W S) S x)ᵀ).trace ≤ 16 * Fintype.card ι / (n : ℝ) ^ 10)
    {μX : X → ℝ} (hμX : IsLaw μX) :
    ∃ A : Finset X, ∃ Y' : Finset Y,
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i ∈ A, ∀ y ∈ Y', S i ⬝ᵥ V y = σ) ∧
      0 < (∑ i ∈ A, μX i) * (∑ y ∈ Y', μY y) ∧
      -Real.log ((∑ i ∈ A, μX i) * (∑ y ∈ Y', μY y)) ≤
        504000000 * (1 + C ^ 2) * t * Real.log (2 * n) ^ 5 +
          560000 * b * Real.log (2 * n) ^ 3 + 8 :=
  exists_transport_rectangle (le_trans (by norm_num) hn) hdn hinj hrow hW hzC ht hμY hμYpos V hS
    hV π hπ0 hπ hb hJ (transport_size_of_le hn hdn) hμX

end Lemma

end CommunicationComplexity.CubeRootRank
