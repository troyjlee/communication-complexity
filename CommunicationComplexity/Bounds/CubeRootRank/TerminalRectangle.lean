import CommunicationComplexity.Bounds.CubeRootRank.PosteriorSelection
import CommunicationComplexity.LinearAlgebra.LowRankAlgebra
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The terminal stage of "From local predictions to a rectangle"

The end of the proof of Song–Zhang's lemma "From local predictions to a rectangle"
(Lemma 3.11, analytic milestone 6 of `docs/plans/CUBE_ROOT_RANK_PLAN.md`), from "At termination,
`G` has at least half the current row mass" to the end: the rows `G` with `P_{i0} = 0` satisfy
`‖U^T s_i‖ ≤ 1/(16d)` (the paper's `‖U s_i‖` for its symmetric `U`); the observations of the
selected anchors, combined, give one posterior `ρ` with small relative entropy and small sign errors on `G`; at most `d` basis rows of the good rows
`G'` fix a column set `Y'` of posterior mass `≥ 3/4` on which every row of `G'` is constant; a
sign class `A ⊆ G'` and `Y'` form a monochromatic rectangle, and the relative entropy bounds
`-log μ_Y(Y')`.

## Setting

`X` (rows) and `Y` (columns) are finite, `μ_X ≥ 0` are row weights, `μ_Y` is a **positive**
probability law, `S : Matrix X ι ℝ` has the vectors `s_i` as rows and `V : Y → ι → ℝ` the
vectors `v_y`, with `S_iy = s_i ⬝ v_y ∈ {±1}` and `E[v v^T] = I` (`moment μ_Y V = 1`);
`d = |ι|`. The observations are joint weights `π x : Y → Z x → ℝ` with first marginal `μ_Y`,
and `C_x = posteriorCov (π x) V` is `E[Cov(v_Y ∣ Z_x)]`. `J x : Matrix R ι ℝ` are the paper's
`J_{x,t}` (any matrices; `exists_terminal_rectangle_of_scaleProj` takes the interpolation
matrices `interp t (anchorPts W S) S x`). `λ_L = scaleLam d (scaleL d)`,
`D = I + λ_L^{-2} ∑_j J_{x_j}^T J_{x_j}`, and `U` is any square matrix with `U^T D U = I`
(the paper's `U = D^{-1/2}`).

## Results

* `Terminal.mul_neg_log_sub_log_two_le_klSum`: for an event `E` with `α = ρ(E) > 0`,
  `β = μ(E)`: `α log(1/β) - log 2 ≤ KL(ρ ‖ μ)`; `Terminal.neg_log_le_of_three_quarters_le`:
  if `ρ(E) ≥ 3/4` then `μ(E) > 0` and `-log μ(E) ≤ (4/3) (KL(ρ ‖ μ) + log 2)`.
* `exists_rect_of_termSignErr_le`: from a law `ρ` with
  `∑_{i ∈ G} μ_X(i) e_i(ρ) ≤ 4 (d+1)/(16d)² μ_X(G)` there are `A ⊆ G` and `Y'` with
  `ρ(Y') ≥ 3/4`, `μ_X(A) ≥ (7/16) μ_X(G)` and `A × Y'` monochromatic. (In the proof,
  `G' = {i ∈ G : e_i(ρ) ≤ 1/(4d)}` has `μ_X(G') ≥ (7/8) μ_X(G)`, at most `d` basis rows of `G'`
  define `Y'`, and `A` is a sign class of `G'` on `Y'`.)
* `dotProduct_le_of_levelProj_eq_zero`, `dotProduct_le_of_scaleProj_zero_eq_zero`: the paper's
  Eqs. (terminal operator norm) and (terminal row norm): `P_{i0} = 0` gives
  `‖U^T s_i‖ ≤ λ_0 = 1/(16d)`. `Terminal.specProj_eq_zero_of_dotProduct_le` is a converse
  criterion (used in the checks): the spectral projection vanishes below the threshold.
* `exists_terminal_rectangle_of_channels`, **`exists_terminal_rectangle`** (the headline, with
  anchors `x : Fin m → X`) and `exists_terminal_rectangle_of_scaleProj` (with `G ⊆ {P_{i0} = 0}`
  and `J_x = J_{x,t}`): there are `A ⊆ G` and `Y' ⊆ Y` with `S` constant (`= σ ∈ {±1}`) on
  `A × Y'`, `μ_X(A) ≥ (7/16) μ_X(G)`, `μ_Y(Y') > 0` and
  `-log μ_Y(Y') ≤ (16/3) (m b + 1)`.

## Differences from the paper

* "`n` sufficiently large" is the explicit hypothesis `2^30 m d^9 ≤ n^10`, with `n > 0` real
  (see `Terminal.inv_sq_scaleLam_mul_le`); the paper uses `m = O(log³ n)` and `d ≤ n + 1`.
* The information and trace hypotheses are required only at the selected anchors `x_j`
  (the paper assumes them at every `x ∈ X`), and in the form
  `tr[J_x C_x J_x^T] = ‖J_x C_x^{1/2}‖_HS² ≤ 16 d n^{-10}`.
* `G` is any finite set of rows with `‖U^T s_i‖² ≤ (1/(16d))²` (or, in
  `exists_terminal_rectangle_of_scaleProj`, with `P_{i0} = 0`); `μ_X(G) ≥ 1/2` is not assumed:
  the conclusion is `μ_X(A) ≥ (7/16) μ_X(G)`, so `μ_X(A) ≥ 7/32` when `μ_X(G) ≥ 1/2`. The row
  weights `μ_X` need not be normalized; `μ_X^G = μ_X(· ∣ G)` is never formed. If
  `μ_X(G) = 0` the rectangle is `∅ × Y`.
* `U` is any square matrix with `U^T D U = I`, and `‖U s_i‖` is `‖U^T s_i‖` (equal for the
  paper's symmetric `U = D^{-1/2}`).
* The constants are the paper's: `KL(ρ ‖ μ_Y) ≤ 4 I(Y; Z) + 1`, `μ_X^G(G ∖ G') ≤ 1/8`,
  `ρ(Y') ≥ 3/4`, `A` at least half of `G'`; the explicit final constants are
  `μ_X(A) ≥ (7/16) μ_X(G)` and `-log μ_Y(Y') ≤ (4/3)(4 m b + 1 + log 2) ≤ (16/3)(m b + 1)`.
* The relative entropy bound uses `KL ≥ α log(α/β) + (1-α) log(1-α)` (the paper's data
  processing step, with the term `-(1-α) log(1-β) ≥ 0` dropped), proved directly from
  `log x ≥ 1 - 1/x` on `E` and on its complement; the case `α = 1` is treated separately and
  `β > 0` follows from the positivity of `μ_Y`.
* The basis rows come from `exists_finset_subset_card_le_finrank_span` (at most
  `dim span{s_i : i ∈ G'} ≤ d` rows of `G'` spanning all of them); "constant on `Y'`" is proved
  by showing that `s ↦ s ⬝ (v_y - v_{y'})` vanishes on that span.
* In `exists_terminal_rectangle_of_scaleProj` the points are `z_h = W s_h / 2` with `W`
  invertible, distinct rows `s_h` and `t > 0`; `W ⪰ I` (even symmetry of `W`), unit rows,
  `t ∈ [1, n]` and `‖W s_i‖ ≤ C` are not needed here.

## Not proved

The earlier stages of the lemma (the potential `F(μ_X, D)`, its decrease, the truncation, the
count of updates and the accumulated row log-likelihood) are not part of this file. The final
combination with the row log-likelihood, `-log μ(A × Y') = O(1 + (1+C²) t log⁵(2n) + b log³(2n))`,
is not stated here; this file provides the terminal rectangle with explicit constants, and the
lemma as one statement is `exists_transport_rectangle` in `TransportRectangle.lean`.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix

/-! ### From relative entropy to mass -/

namespace Terminal

variable {Y : Type*} [Fintype Y]

omit [Fintype Y] in
/-- For nonnegative `ρ`, positive `μ`, a finite set `T` and `c > 0`:
`ρ(T) log c + ρ(T) - c μ(T) ≤ ∑_{y ∈ T} ρ log(ρ/μ)` (from `log x ≥ 1 - 1/x`). -/
theorem sum_mul_log_div_ge {ρ μ : Y → ℝ} (hρ : ∀ y, 0 ≤ ρ y) (hμ : ∀ y, 0 < μ y)
    (T : Finset Y) {c : ℝ} (hc : 0 < c) :
    (∑ y ∈ T, ρ y) * Real.log c + ∑ y ∈ T, ρ y - c * ∑ y ∈ T, μ y ≤
      ∑ y ∈ T, ρ y * Real.log (ρ y / μ y) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hμy := hμ y
  rcases (hρ y).eq_or_lt with h0 | hp
  · rw [← h0]
    have : 0 ≤ c * μ y := by positivity
    simp only [zero_mul, zero_add, zero_sub]
    linarith
  · have h1 : 1 - c * μ y / ρ y ≤ Real.log (ρ y / (c * μ y)) := by
      have := Real.one_sub_inv_le_log_of_pos (show 0 < ρ y / (c * μ y) by positivity)
      rwa [inv_div] at this
    have h2 : Real.log (ρ y / μ y) = Real.log c + Real.log (ρ y / (c * μ y)) := by
      rw [← Real.log_mul hc.ne' (by positivity)]
      congr 1
      field_simp
    have h3 : ρ y * (1 - c * μ y / ρ y) = ρ y - c * μ y := by field_simp
    rw [h2, mul_add]
    nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]

/-- **From relative entropy to mass.** For probability laws `ρ, μ` with `μ` positive and an
event `E` with `α = ρ(E) > 0` and `β = μ(E)`: `α log(1/β) - log 2 ≤ KL(ρ ‖ μ)`. (`β > 0`
follows from the positivity of `μ`.) -/
theorem mul_neg_log_sub_log_two_le_klSum [DecidableEq Y] {ρ μ : Y → ℝ} (hρ : IsLaw ρ)
    (hμ : IsLaw μ) (hμpos : ∀ y, 0 < μ y) (E : Finset Y) (hα : 0 < ∑ y ∈ E, ρ y) :
    (∑ y ∈ E, ρ y) * -Real.log (∑ y ∈ E, μ y) - Real.log 2 ≤ klSum ρ μ := by
  set α := ∑ y ∈ E, ρ y with hαdef
  set β := ∑ y ∈ E, μ y with hβdef
  have hE : E.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hαdef, h, Finset.sum_empty] at hα
    exact lt_irrefl _ hα
  have hβ : 0 < β := Finset.sum_pos (fun y _ => hμpos y) hE
  have hcompl : ∑ y ∈ Eᶜ, ρ y = 1 - α := by
    rw [← hρ.2, ← Finset.sum_add_sum_compl E ρ]
    ring
  have hcomplμ : ∑ y ∈ Eᶜ, μ y = 1 - β := by
    rw [← hμ.2, ← Finset.sum_add_sum_compl E μ]
    ring
  have hα1 : α ≤ 1 := by
    have : 0 ≤ ∑ y ∈ Eᶜ, ρ y := Finset.sum_nonneg fun y _ => hρ.1 y
    linarith
  have hβ1 : β ≤ 1 := by
    have : 0 ≤ ∑ y ∈ Eᶜ, μ y := Finset.sum_nonneg fun y _ => (hμpos y).le
    linarith
  have hKL : klSum ρ μ = ∑ y ∈ E, ρ y * Real.log (ρ y / μ y) +
      ∑ y ∈ Eᶜ, ρ y * Real.log (ρ y / μ y) :=
    (Finset.sum_add_sum_compl E _).symm
  have h1 : α * Real.log (α / β) ≤ ∑ y ∈ E, ρ y * Real.log (ρ y / μ y) := by
    have := sum_mul_log_div_ge hρ.1 hμpos E (div_pos hα hβ)
    have h' : α / β * β = α := div_mul_cancel₀ α hβ.ne'
    linarith
  have h2 : (1 - α) * Real.log (1 - α) ≤ ∑ y ∈ Eᶜ, ρ y * Real.log (ρ y / μ y) := by
    rcases (sub_nonneg.2 hα1).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      have hz : ∀ y ∈ Eᶜ, ρ y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hρ.1 y).1 (by rw [hcompl, ← h0])
      rw [Finset.sum_eq_zero fun y hy => by rw [hz y hy, zero_mul]]
    · have := sum_mul_log_div_ge hρ.1 hμpos Eᶜ hpos
      rw [hcompl, hcomplμ] at this
      nlinarith [mul_nonneg hpos.le hβ.le]
  have h3 : -Real.log 2 ≤ α * Real.log α + (1 - α) * Real.log (1 - α) := by
    have := Real.binEntropy_le_log_two (p := α)
    rw [Real.binEntropy, Real.log_inv, Real.log_inv, mul_neg, mul_neg] at this
    linarith
  have h4 : α * Real.log (α / β) = α * Real.log α - α * Real.log β := by
    rw [Real.log_div hα.ne' hβ.ne']
    ring
  rw [hKL]
  linarith

/-- If `ρ(E) ≥ 3/4` then `μ(E) > 0` and `-log μ(E) ≤ (4/3) (KL(ρ ‖ μ) + log 2)`. -/
theorem neg_log_le_of_three_quarters_le [DecidableEq Y] {ρ μ : Y → ℝ} (hρ : IsLaw ρ)
    (hμ : IsLaw μ) (hμpos : ∀ y, 0 < μ y) (E : Finset Y) (hα : 3 / 4 ≤ ∑ y ∈ E, ρ y) :
    0 < ∑ y ∈ E, μ y ∧ -Real.log (∑ y ∈ E, μ y) ≤ 4 / 3 * (klSum ρ μ + Real.log 2) := by
  have hα0 : 0 < ∑ y ∈ E, ρ y := by linarith
  have hE : E.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hα0
    exact lt_irrefl _ hα0
  have hβ : 0 < ∑ y ∈ E, μ y := Finset.sum_pos (fun y _ => hμpos y) hE
  have hβ1 : ∑ y ∈ E, μ y ≤ 1 := by
    rw [← hμ.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      fun y _ _ => (hμpos y).le
  have hlog : 0 ≤ -Real.log (∑ y ∈ E, μ y) := neg_nonneg.2 (Real.log_nonpos hβ.le hβ1)
  have key := mul_neg_log_sub_log_two_le_klSum hρ hμ hμpos E hα0
  refine ⟨hβ, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hα hlog]

end Terminal

/-! ### Basis rows and the monochromatic rectangle -/

section Rectangle

variable {X Y ι : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype ι]

/-- **Basis rows and the monochromatic rectangle.** Let `ρ` be a probability law on the
columns, `μ_X ≥ 0` row weights and `G` a finite set of rows with
`∑_{i ∈ G} μ_X(i) e_i(ρ) ≤ 4 (d+1)/(16d)² μ_X(G)`, `d = |ι| ≥ 1`. Then there are `A ⊆ G` and a
column set `Y'` with `ρ(Y') ≥ 3/4` such that `S` is constant (`= σ ∈ {±1}`) on `A × Y'` and
`μ_X(A) ≥ (7/16) μ_X(G)`. -/
theorem exists_rect_of_termSignErr_le (S : Matrix X ι ℝ) (V : Y → ι → ℝ)
    (hS : ∀ i y, S i ⬝ᵥ V y = 1 ∨ S i ⬝ᵥ V y = -1) {ρ : Y → ℝ} (hρ : IsLaw ρ) (μX : X → ℝ)
    (hμX : ∀ i, 0 ≤ μX i) (G : Finset X) (hd : 1 ≤ Fintype.card ι)
    (herr : ∑ i ∈ G, μX i * termSignErr ρ (fun y => S i ⬝ᵥ V y) ≤
      4 * ((Fintype.card ι + 1) / (16 * Fintype.card ι) ^ 2) * ∑ i ∈ G, μX i) :
    ∃ A ⊆ G, ∃ Y' : Finset Y, 3 / 4 ≤ ∑ y ∈ Y', ρ y ∧
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i ∈ A, ∀ y ∈ Y', S i ⬝ᵥ V y = σ) ∧
      7 / 16 * ∑ i ∈ G, μX i ≤ ∑ i ∈ A, μX i := by
  classical
  set d : ℕ := Fintype.card ι with hdd
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  set f : X → Y → ℝ := fun i y => S i ⬝ᵥ V y with hf
  set T := ∑ i ∈ G, μX i with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => hμX i
  set G' := G.filter fun i => termSignErr ρ (f i) ≤ 1 / (4 * d) with hG'
  -- the bad rows carry at most `1/8` of the mass of `G`
  have hbad : ∑ i ∈ G.filter (fun i => ¬ termSignErr ρ (f i) ≤ 1 / (4 * d)), μX i ≤ T / 8 := by
    set N := ∑ i ∈ G.filter (fun i => ¬ termSignErr ρ (f i) ≤ 1 / (4 * d)), μX i with hN
    have h1 : N * (1 / (4 * d)) ≤ ∑ i ∈ G, μX i * termSignErr ρ (f i) := by
      calc N * (1 / (4 * d)) =
            ∑ i ∈ G.filter (fun i => ¬ termSignErr ρ (f i) ≤ 1 / (4 * d)),
              μX i * (1 / (4 * d)) := by rw [hN, Finset.sum_mul]
        _ ≤ ∑ i ∈ G.filter (fun i => ¬ termSignErr ρ (f i) ≤ 1 / (4 * d)),
              μX i * termSignErr ρ (f i) :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (not_le.1 (Finset.mem_filter.1 hi).2).le (hμX i)
        _ ≤ ∑ i ∈ G, μX i * termSignErr ρ (f i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i _ _ => mul_nonneg (hμX i) (termSignErr_nonneg hρ.1 _)
    have h2 := h1.trans herr
    have h3 : N ≤ (d + 1) / (16 * d) * T := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * d)
      calc N = 4 * d * (N * (1 / (4 * d))) := by field_simp
        _ ≤ 4 * d * (4 * ((d + 1) / (16 * d) ^ 2) * T) := this
        _ = (d + 1) / (16 * d) * T := by field_simp; ring
    have h4 : ((d : ℝ) + 1) / (16 * d) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc N ≤ (d + 1) / (16 * d) * T := h3
      _ ≤ 1 / 8 * T := mul_le_mul_of_nonneg_right h4 hT0
      _ = T / 8 := by ring
  have hgood : 7 / 8 * T ≤ ∑ i ∈ G', μX i := by
    have := Finset.sum_filter_add_sum_filter_not G
      (fun i => termSignErr ρ (f i) ≤ 1 / (4 * d)) μX
    rw [← hG', ← hT] at this
    linarith
  -- at most `d` basis rows of `G'`
  obtain ⟨B, hBG', hBcard, hspan⟩ :=
    exists_finset_subset_card_le_finrank_span (K := ℝ) (fun i => S i) G'
  have hBd : (B.card : ℝ) ≤ d := by
    have h1 := Submodule.finrank_le (Submodule.span ℝ ((fun i => S i) '' ↑G'))
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact_mod_cast hBcard.trans h1
  -- the majority predictions of the basis rows
  set σ : X → ℝ := fun b =>
    if termMisMass ρ (f b) 1 ≤ termMisMass ρ (f b) (-1) then 1 else -1 with hσdef
  have hσ : ∀ b, termMisMass ρ (f b) (σ b) = termSignErr ρ (f b) := by
    intro b
    simp only [hσdef, termSignErr]
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (not_le.1 h).le).symm
  have hσB : ∀ b ∈ B, termMisMass ρ (f b) (σ b) ≤ 1 / (4 * d) := fun b hb => by
    rw [hσ]
    exact (Finset.mem_filter.1 (hBG' hb)).2
  set Y' := Finset.univ.filter fun y => ∀ b ∈ B, f b y = σ b with hY'def
  -- the union bound
  have hbadY : ∑ y ∈ Finset.univ.filter (fun y => ¬ ∀ b ∈ B, f b y = σ b), ρ y ≤ 1 / 4 := by
    have hterm : ∀ y b, 0 ≤ (if f b y = σ b then 0 else ρ y) := fun y b => by
      split_ifs
      · exact le_rfl
      · exact hρ.1 y
    calc ∑ y ∈ Finset.univ.filter (fun y => ¬ ∀ b ∈ B, f b y = σ b), ρ y
        ≤ ∑ y, ∑ b ∈ B, (if f b y = σ b then 0 else ρ y) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases h : ∀ b ∈ B, f b y = σ b
          · rw [ite_eq_right (not_not.2 h)]
            exact Finset.sum_nonneg fun b _ => hterm y b
          · rw [ite_eq_left h]
            push Not at h
            obtain ⟨b, hb, hne⟩ := h
            calc ρ y = (if f b y = σ b then 0 else ρ y) := by rw [ite_eq_right hne]
              _ ≤ ∑ b' ∈ B, (if f b' y = σ b' then 0 else ρ y) :=
                Finset.single_le_sum (f := fun b' => if f b' y = σ b' then 0 else ρ y)
                  (fun b' _ => hterm y b') hb
      _ = ∑ b ∈ B, termMisMass ρ (f b) (σ b) := by
          rw [Finset.sum_comm]
          rfl
      _ ≤ ∑ _b ∈ B, 1 / (4 * (d : ℝ)) := Finset.sum_le_sum hσB
      _ = B.card * (1 / (4 * d)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * (1 / (4 * d)) := mul_le_mul_of_nonneg_right hBd (by positivity)
      _ = 1 / 4 := by field_simp
  have hY' : 3 / 4 ≤ ∑ y ∈ Y', ρ y := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y => ∀ b ∈ B, f b y = σ b) ρ
    rw [hρ.2, ← hY'def] at this
    linarith
  -- every row of `G'` is constant on `Y'`
  have hconst : ∀ i ∈ G', ∀ y ∈ Y', ∀ y' ∈ Y', f i y = f i y' := by
    intro i hi y hy y' hy'
    have hy1 := (Finset.mem_filter.1 hy).2
    have hy2 := (Finset.mem_filter.1 hy').2
    have key : ∀ s ∈ Submodule.span ℝ ((fun i => S i) '' ↑B), s ⬝ᵥ (V y - V y') = 0 := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b, hb, rfl⟩ := hx
        have e1 := hy1 b hb
        have e2 := hy2 b hb
        simp only [hf] at e1 e2
        rw [dotProduct_sub, e1, e2, sub_self]
      | zero => exact zero_dotProduct _
      | add x x' _ _ hx hx' => rw [add_dotProduct, hx, hx', add_zero]
      | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
    have h := key _ (hspan i hi)
    rw [dotProduct_sub, sub_eq_zero] at h
    exact h
  -- the sign class
  obtain ⟨y0, hy0⟩ : Y'.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hY'
    norm_num at hY'
  have hsplit := Finset.sum_filter_add_sum_filter_not G' (fun i => f i y0 = 1) μX
  have hG'G : G' ⊆ G := Finset.filter_subset _ _
  by_cases hhalf : ∑ i ∈ G', μX i ≤ 2 * ∑ i ∈ G'.filter (fun i => f i y0 = 1), μX i
  · refine ⟨G'.filter (fun i => f i y0 = 1), (Finset.filter_subset _ _).trans hG'G, Y', hY',
      ⟨1, Or.inl rfl, fun i hi y hy => ?_⟩, by linarith⟩
    have hi' := Finset.mem_filter.1 hi
    have := hconst i hi'.1 y hy y0 hy0
    simp only [hf] at this hi'
    rw [this, hi'.2]
  · refine ⟨G'.filter (fun i => ¬ f i y0 = 1), (Finset.filter_subset _ _).trans hG'G, Y', hY',
      ⟨-1, Or.inr rfl, fun i hi y hy => ?_⟩, by linarith⟩
    have hi' := Finset.mem_filter.1 hi
    have := hconst i hi'.1 y hy y0 hy0
    simp only [hf] at this hi'
    rw [this]
    exact (hS i y0).resolve_left hi'.2

end Rectangle

/-! ### Rows with zero initial-scale projection -/

section RowNorm

variable {X ι κ E : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Eqs. (terminal operator norm) and (terminal row norm).** If the right singular projection
of `B = J_{i,a} U` for the singular values at least `λ` vanishes, then `‖U^T s_i‖ ≤ |λ|`:
`|s_i^T U w| ≤ ‖J_{i,a} U w‖ ≤ |λ| ‖w‖` (part (b) of the lemma "Comparison of two
interpolation maps"), applied to `w = U^T s_i`. -/
theorem dotProduct_le_of_levelProj_eq_zero {a : ℝ} (ha : 0 < a) {z : X → E}
    (hz : Function.Injective z) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) (lam : ℝ) {i : X}
    (h : levelProj a z S U lam i = 0) : (Uᵀ *ᵥ S i) ⬝ᵥ (Uᵀ *ᵥ S i) ≤ lam ^ 2 := by
  set M := levelGram a z S U i with hMdef
  have hM : M.PosSemidef := levelGram_posSemidef a z S U i
  have hle := compress_one_sub_specProj_le hM (sq_nonneg lam)
  rw [show specProj M (lam ^ 2) = 0 from h, sub_zero, Matrix.one_mul, Matrix.mul_one] at hle
  set w := Uᵀ *ᵥ S i with hw
  set Bm := interp a z S i * U with hBm
  have hq : (Bm *ᵥ w) ⬝ᵥ (Bm *ᵥ w) ≤ lam ^ 2 * (w ⬝ᵥ w) := by
    have h1 := dotProduct_mulVec_le_of_le hle w
    have h2 : w ⬝ᵥ M *ᵥ w = (Bm *ᵥ w) ⬝ᵥ (Bm *ᵥ w) := by
      rw [hMdef, levelGram, ← hBm, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [h2, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1
    exact h1
  have hlow := sq_le_interp ha hz S i (U *ᵥ w)
  have h3 : (S *ᵥ (U *ᵥ w)) i = w ⬝ᵥ w := by
    change S i ⬝ᵥ (U *ᵥ w) = w ⬝ᵥ w
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have h4 : interp a z S i *ᵥ (U *ᵥ w) = Bm *ᵥ w := by rw [hBm, mulVec_mulVec]
  rw [h3, h4] at hlow
  have hw0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  by_contra hcon
  push Not at hcon
  nlinarith [mul_lt_mul_of_pos_left hcon (lt_of_le_of_lt (sq_nonneg lam) hcon)]

/-- **`P_{i0} = 0` gives `‖U^T s_i‖ ≤ λ_0 = 1/(16d)`**, `d = |κ|`, at the initial scale
`a_0 = 2t`, `t > 0`. -/
theorem dotProduct_le_of_scaleProj_zero_eq_zero {t : ℝ} (ht : 0 < t) {z : X → E}
    (hz : Function.Injective z) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) {i : X}
    (h : scaleProj t z S U 0 i = 0) :
    (Uᵀ *ᵥ S i) ⬝ᵥ (Uᵀ *ᵥ S i) ≤ (1 / (16 * Fintype.card κ)) ^ 2 := by
  have ha : 0 < scaleA t (Fintype.card κ) 0 := by
    simp only [scaleA, CharP.cast_eq_zero, zero_div, sub_zero]
    linarith
  have := dotProduct_le_of_levelProj_eq_zero ha hz S U _ h
  simpa [scaleLam] using this

end RowNorm

namespace Terminal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The spectral projection vanishes below the threshold**: if `M ⪰ 0`,
`v^T M v ≤ c' ‖v‖²` for all `v`, and `c' < c`, then `specProj M c = 0`. -/
theorem specProj_eq_zero_of_dotProduct_le {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {c c' : ℝ}
    (hle : ∀ v : ι → ℝ, v ⬝ᵥ M *ᵥ v ≤ c' * (v ⬝ᵥ v)) (hc : c' < c) : specProj M c = 0 := by
  obtain ⟨O, d, hO1, -, -, hMd, hP⟩ := exists_specProj_frame hM
  have hd : ∀ k, d k ≤ c' := by
    intro k
    obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = O *ᵥ Pi.single k 1 := ⟨_, rfl⟩
    have hOv : Oᵀ *ᵥ v = Pi.single k 1 := by rw [hv, mulVec_mulVec, hO1, one_mulVec]
    have hvv : v ⬝ᵥ v = 1 := by
      calc v ⬝ᵥ v = v ⬝ᵥ (O *ᵥ Pi.single k 1) := by rw [← hv]
        _ = (Oᵀ *ᵥ v) ⬝ᵥ Pi.single k 1 := by rw [dotProduct_mulVec, mulVec_transpose]
        _ = 1 := by rw [hOv]; simp
    have hdiag : diagonal d *ᵥ Pi.single k 1 = d k • Pi.single k 1 := by
      funext l
      by_cases hl : l = k
      · subst hl
        simp [mulVec_diagonal]
      · simp [mulVec_diagonal, hl]
    have hMv : M *ᵥ v = d k • v := by
      rw [hMd, ← mulVec_mulVec, ← mulVec_mulVec, hOv, hdiag, mulVec_smul, ← hv]
    have := hle v
    rw [hMv, dotProduct_smul, smul_eq_mul, hvv, mul_one, mul_one] at this
    exact this
  rw [hP]
  have h0 : (fun k => if c ≤ d k then (1 : ℝ) else 0) = 0 := by
    funext k
    rw [ite_eq_right_iff.2 fun h => absurd h (not_le.2 ((hd k).trans_lt hc)), Pi.zero_apply]
  rw [h0]
  simp

end Terminal

/-! ### The terminal rectangle -/

section Headline

variable {X Y ι R : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype ι] [DecidableEq ι]
  [Fintype R]

/-- **The terminal rectangle, for any finite family of channels.** The channels `π k` (joint
weights with first marginal the positive law `μ_Y`) are taken conditionally independent given
`Y`. If `I(Y; Z_k) ≤ b`, `tr[J_k C_k J_k^T] ≤ 16 d n^{-10}` with `C_k = E[Cov(v_Y ∣ Z_k)]`,
`2^30 m d^9 ≤ n^10` (`m = |K|`, `n > 0`), `U^T D U = I` for
`D = I + λ_L^{-2} ∑_k J_k^T J_k`, and every row of `G` has `‖U^T s_i‖ ≤ 1/(16d)`, then there are
`A ⊆ G` and `Y'` with `S` constant (`= σ = ±1`) on `A × Y'`, `μ_X(A) ≥ (7/16) μ_X(G)`,
`μ_Y(Y') > 0` and `-log μ_Y(Y') ≤ (16/3)(m b + 1)`. -/
theorem exists_terminal_rectangle_of_channels {K : Type*} [Fintype K] [DecidableEq K]
    {Z : K → Type*} [∀ k, Fintype (Z k)] (μX : X → ℝ) (hμX : ∀ i, 0 ≤ μX i) {μY : Y → ℝ}
    (hμY : IsLaw μY) (hμYpos : ∀ y, 0 < μY y) (S : Matrix X ι ℝ) (V : Y → ι → ℝ)
    (hS : ∀ i y, S i ⬝ᵥ V y = 1 ∨ S i ⬝ᵥ V y = -1) (hV : moment μY V = 1)
    (π : (k : K) → Y → Z k → ℝ) (hπ0 : ∀ k y u, 0 ≤ π k y u)
    (hπ : ∀ k y, ∑ u, π k y u = μY y) {b : ℝ} (hb : ∀ k, mutualInfo (π k) ≤ b)
    (J : K → Matrix R ι ℝ) {n : ℝ} (hn : 0 < n)
    (hJ : ∀ k, (J k * posteriorCov (π k) V * (J k)ᵀ).trace ≤ 16 * Fintype.card ι / n ^ 10)
    (hm : 2 ^ 30 * (Fintype.card K : ℝ) * (Fintype.card ι : ℝ) ^ 9 ≤ n ^ 10)
    (U : Matrix ι ι ℝ)
    (hU : Uᵀ * (1 + (scaleLam (Fintype.card ι) (scaleL (Fintype.card ι)) ^ 2)⁻¹ •
      ∑ k, (J k)ᵀ * J k) * U = 1)
    (G : Finset X)
    (hG : ∀ i ∈ G, (Uᵀ *ᵥ S i) ⬝ᵥ (Uᵀ *ᵥ S i) ≤ (1 / (16 * Fintype.card ι)) ^ 2) :
    ∃ A ⊆ G, ∃ Y' : Finset Y,
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i ∈ A, ∀ y ∈ Y', S i ⬝ᵥ V y = σ) ∧
      7 / 16 * ∑ i ∈ G, μX i ≤ ∑ i ∈ A, μX i ∧ 0 < ∑ y ∈ Y', μY y ∧
      -Real.log (∑ y ∈ Y', μY y) ≤ 16 / 3 * (Fintype.card K * b + 1) := by
  classical
  set d : ℕ := Fintype.card ι with hdd
  set p := jointObs μY π with hpdef
  have hp0 : ∀ y z, 0 ≤ p y z := jointObs_nonneg (fun y => (hμYpos y).le) hπ0
  have hpμ : ∀ y, ∑ z, p y z = μY y := fun y => sum_jointObs (hμYpos y).ne' (fun k => hπ k y)
  -- the information of the joint observation
  have hI : mutualInfo p ≤ Fintype.card K * b := by
    refine (mutualInfo_jointObs_le hμY hμYpos hπ0 hπ).trans ?_
    calc ∑ k, mutualInfo (π k) ≤ ∑ _k : K, b := Finset.sum_le_sum fun k _ => hb k
      _ = Fintype.card K * b := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hI0 : 0 ≤ mutualInfo p := mutualInfo_nonneg_of hp0 hμY hμYpos hpμ
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  by_cases hG0 : ∑ i ∈ G, μX i = 0
  · -- the trivial case: the rectangle `∅ × Y`
    refine ⟨∅, Finset.empty_subset _, Finset.univ, ⟨1, Or.inl rfl, by simp⟩, by simp [hG0], ?_,
      ?_⟩
    · rw [hμY.2]
      norm_num
    · rw [hμY.2, Real.log_one, neg_zero]
      linarith
  have hGpos : 0 < ∑ i ∈ G, μX i :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hμX i) (Ne.symm hG0)
  -- `d ≥ 1`: a row of `G` and a column have `S_iy = ±1`
  have hd : 1 ≤ d := by
    obtain ⟨i, -⟩ : G.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hGpos
      exact lt_irrefl _ hGpos
    obtain ⟨y⟩ : Nonempty Y := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hμY.2
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact zero_ne_one this
    by_contra h
    have hι : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by omega)
    have h0 : S i ⬝ᵥ V y = 0 := by simp [dotProduct, Finset.univ_eq_empty]
    rcases hS i y with h1 | h1 <;> rw [h0] at h1 <;> norm_num at h1
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- the trace bound
  set c := (scaleLam d (scaleL d) ^ 2)⁻¹ with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    unfold scaleLam
    positivity
  have hsumJ : ∑ k, (J k * posteriorCov (π k) V * (J k)ᵀ).trace ≤
      Fintype.card K * (16 * d / n ^ 10) := by
    calc ∑ k, (J k * posteriorCov (π k) V * (J k)ᵀ).trace ≤ ∑ _k : K, 16 * (d : ℝ) / n ^ 10 :=
          Finset.sum_le_sum fun k _ => hJ k
      _ = Fintype.card K * (16 * d / n ^ 10) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnum : c * ∑ k, (J k * posteriorCov (π k) V * (J k)ᵀ).trace ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsumJ hc0).trans (Terminal.inv_sq_scaleLam_mul_le hd hn hm)
  -- the row bound `s_i^T C_* s_i ≤ (d + 1)/(16d)²`
  have hrow : ∀ i ∈ G, condVar p (fun y => S i ⬝ᵥ V y) ≤ (1 / (16 * d)) ^ 2 * (d + 1) := by
    intro i hi
    rw [condVar_dotProduct_eq]
    exact dotProduct_posteriorCov_jointObs_le hμYpos hπ0 hπ hV hc0 J hnum hU (hG i hi)
  -- one good posterior
  set Bnd := (1 / (16 * (d : ℝ))) ^ 2 * (d + 1) * ∑ i ∈ G, μX i with hBnd
  have hvar : ∑ i ∈ G, μX i * condVar p (fun y => S i ⬝ᵥ V y) ≤ Bnd := by
    rw [hBnd, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_comm ((1 / (16 * (d : ℝ))) ^ 2 * (d + 1)) (μX i)]
    exact mul_le_mul_of_nonneg_left (hrow i hi) (hμX i)
  obtain ⟨z, hz, hKL, herr⟩ := exists_posterior_good hμY hμYpos hp0 hpμ μX hμX G
    (fun i y => S i ⬝ᵥ V y) hS hvar
  have hρ : IsLaw (posteriorLaw p z) := isLaw_posteriorLaw hp0 hz
  have herr' : ∑ i ∈ G, μX i * termSignErr (posteriorLaw p z) (fun y => S i ⬝ᵥ V y) ≤
      4 * (((d : ℝ) + 1) / (16 * d) ^ 2) * ∑ i ∈ G, μX i := by
    refine herr.trans (le_of_eq ?_)
    rw [hBnd]
    field_simp
  -- basis rows and the rectangle
  obtain ⟨A, hAG, Y', hY', hmono, hA⟩ :=
    exists_rect_of_termSignErr_le S V hS hρ μX hμX G hd herr'
  obtain ⟨hβ, hlog⟩ := Terminal.neg_log_le_of_three_quarters_le hρ hμY hμYpos Y' hY'
  refine ⟨A, hAG, Y', hmono, hA, hβ, ?_⟩
  calc -Real.log (∑ y ∈ Y', μY y) ≤ 4 / 3 * (klSum (posteriorLaw p z) μY + Real.log 2) := hlog
    _ ≤ 4 / 3 * (4 * (Fintype.card K * b) + 1 + Real.log 2) := by nlinarith
    _ ≤ 16 / 3 * (Fintype.card K * b + 1) := by nlinarith

/-- **The terminal rectangle** (the end of the proof of the lemma "From local predictions to a
rectangle"). Let `μ_X ≥ 0` be row weights, `μ_Y` a positive probability law on the columns,
`S_iy = s_i ⬝ v_y ∈ {±1}` with `E[v v^T] = I`, and let the selected anchors `x_1, …, x_m`
(repetitions allowed) carry observations `Z_{x_j}` (joint weights `π (x j)` with first marginal
`μ_Y`), taken conditionally independent given `Y`, with `I(Y; Z_{x_j}) ≤ b` and
`tr[J_{x_j} C_{x_j} J_{x_j}^T] ≤ 16 d n^{-10}`, where `C_x = E[Cov(v_Y ∣ Z_x)]`. Suppose
`2^30 m d^9 ≤ n^10` (`n > 0`), `D = I + λ_L^{-2} ∑_j J_{x_j}^T J_{x_j}` and `U^T D U = I`. Then
for every finite set `G` of rows with `‖U^T s_i‖ ≤ 1/(16d)` there are `A ⊆ G` and `Y' ⊆ Y` with
`S` constant on `A × Y'`, `μ_X(A) ≥ (7/16) μ_X(G)`, `μ_Y(Y') > 0` and
`-log μ_Y(Y') ≤ (16/3) (m b + 1)`. -/
theorem exists_terminal_rectangle {Zt : X → Type*} [∀ x, Fintype (Zt x)] (μX : X → ℝ)
    (hμX : ∀ i, 0 ≤ μX i) {μY : Y → ℝ} (hμY : IsLaw μY) (hμYpos : ∀ y, 0 < μY y)
    (S : Matrix X ι ℝ) (V : Y → ι → ℝ) (hS : ∀ i y, S i ⬝ᵥ V y = 1 ∨ S i ⬝ᵥ V y = -1)
    (hV : moment μY V = 1) (π : (x : X) → Y → Zt x → ℝ) (J : X → Matrix R ι ℝ) {m : ℕ}
    (x : Fin m → X) (hπ0 : ∀ j y u, 0 ≤ π (x j) y u)
    (hπ : ∀ j y, ∑ u, π (x j) y u = μY y) {b : ℝ} (hb : ∀ j, mutualInfo (π (x j)) ≤ b)
    {n : ℝ} (hn : 0 < n)
    (hJ : ∀ j, (J (x j) * posteriorCov (π (x j)) V * (J (x j))ᵀ).trace ≤
      16 * Fintype.card ι / n ^ 10)
    (hm : 2 ^ 30 * (m : ℝ) * (Fintype.card ι : ℝ) ^ 9 ≤ n ^ 10) (U : Matrix ι ι ℝ)
    (hU : Uᵀ * (1 + (scaleLam (Fintype.card ι) (scaleL (Fintype.card ι)) ^ 2)⁻¹ •
      ∑ j, (J (x j))ᵀ * J (x j)) * U = 1)
    (G : Finset X)
    (hG : ∀ i ∈ G, (Uᵀ *ᵥ S i) ⬝ᵥ (Uᵀ *ᵥ S i) ≤ (1 / (16 * Fintype.card ι)) ^ 2) :
    ∃ A ⊆ G, ∃ Y' : Finset Y,
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i ∈ A, ∀ y ∈ Y', S i ⬝ᵥ V y = σ) ∧
      7 / 16 * ∑ i ∈ G, μX i ≤ ∑ i ∈ A, μX i ∧ 0 < ∑ y ∈ Y', μY y ∧
      -Real.log (∑ y ∈ Y', μY y) ≤ 16 / 3 * (m * b + 1) := by
  have h := exists_terminal_rectangle_of_channels (K := Fin m) (Z := fun j => Zt (x j)) μX hμX
    hμY hμYpos S V hS hV (fun j => π (x j)) hπ0 hπ hb (fun j => J (x j)) hn hJ
    (by rwa [Fintype.card_fin]) U hU G hG
  rwa [Fintype.card_fin] at h

/-- **The terminal rectangle in the paper's terms.** As `exists_terminal_rectangle`, with the
interpolation maps `J_{x,t} = interp t (anchorPts W S) S x` of the definition "Gaussian
interpolation maps" (points `z_h = W s_h / 2`, `W` invertible, distinct rows `s_h`, `t > 0`)
and with `G` any finite set of rows whose initial-scale projection
`P_{i0} = scaleProj t z S U 0 i` vanishes (the paper's `G = {i : P_{i0} = 0}`). -/
theorem exists_terminal_rectangle_of_scaleProj {Zt : X → Type*} [∀ x, Fintype (Zt x)]
    (μX : X → ℝ) (hμX : ∀ i, 0 ≤ μX i) {μY : Y → ℝ} (hμY : IsLaw μY) (hμYpos : ∀ y, 0 < μY y)
    (S : Matrix X ι ℝ) (hSinj : Function.Injective S) (V : Y → ι → ℝ)
    (hS : ∀ i y, S i ⬝ᵥ V y = 1 ∨ S i ⬝ᵥ V y = -1) (hV : moment μY V = 1)
    {W : Matrix ι ι ℝ} (hW : IsUnit W.det) {t : ℝ} (ht : 0 < t)
    (π : (x : X) → Y → Zt x → ℝ) {m : ℕ} (x : Fin m → X) (hπ0 : ∀ j y u, 0 ≤ π (x j) y u)
    (hπ : ∀ j y, ∑ u, π (x j) y u = μY y) {b : ℝ} (hb : ∀ j, mutualInfo (π (x j)) ≤ b)
    {n : ℝ} (hn : 0 < n)
    (hJ : ∀ j, (interp t (anchorPts W S) S (x j) * posteriorCov (π (x j)) V *
      (interp t (anchorPts W S) S (x j))ᵀ).trace ≤ 16 * Fintype.card ι / n ^ 10)
    (hm : 2 ^ 30 * (m : ℝ) * (Fintype.card ι : ℝ) ^ 9 ≤ n ^ 10) (U : Matrix ι ι ℝ)
    (hU : Uᵀ * (1 + (scaleLam (Fintype.card ι) (scaleL (Fintype.card ι)) ^ 2)⁻¹ •
      ∑ j, (interp t (anchorPts W S) S (x j))ᵀ * interp t (anchorPts W S) S (x j)) * U = 1)
    (G : Finset X) (hG : ∀ i ∈ G, scaleProj t (anchorPts W S) S U 0 i = 0) :
    ∃ A ⊆ G, ∃ Y' : Finset Y,
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i ∈ A, ∀ y ∈ Y', S i ⬝ᵥ V y = σ) ∧
      7 / 16 * ∑ i ∈ G, μX i ≤ ∑ i ∈ A, μX i ∧ 0 < ∑ y ∈ Y', μY y ∧
      -Real.log (∑ y ∈ Y', μY y) ≤ 16 / 3 * (m * b + 1) :=
  exists_terminal_rectangle μX hμX hμY hμYpos S V hS hV π
    (fun x => interp t (anchorPts W S) S x) x hπ0 hπ hb hn hJ hm U hU G
    fun i hi => dotProduct_le_of_scaleProj_zero_eq_zero ht (anchorPts_injective hW hSinj) S U
      (hG i hi)

end Headline

end CommunicationComplexity.CubeRootRank
