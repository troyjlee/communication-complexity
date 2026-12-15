import CommunicationComplexity.Bounds.CubeRootRank.CouplingBridge
import CommunicationComplexity.Bounds.CubeRootRank.PredictionInformation

/-!
# Truncating the coupling and choosing the next anchor

Song–Zhang, Lemma "From local predictions to a rectangle", the paragraph from "We next truncate
the proposed conditional laws" to "We choose this anchor and conditional law for the next
state": the deletions that bound the likelihood ratios of the proposed conditional row laws,
and the choice of one anchor that keeps a fixed fraction of the expected decrease of an affine
potential.

## Setting

`X` is the finite set of rows, `μ : X → ℝ` the current row law, `S` a real `X × X` matrix whose
rows and columns have squared norms `μ` (`hrow : ∀ i, ∑ x, S i x ^ 2 = μ i`,
`hcol : ∀ x, ∑ i, S i x ^ 2 = μ x`), and `π_ix = S_ix²` the joint law of a row `i` and an
anchor `x`. In the paper `S = K^{1/2}` for `K_ix = √(μ_i μ_x) g_c(z_i, z_x)`, so that
`π = coupling μ c z` (`ProjectionOverlap.lean`); the generic statements are specialized to this
case at the end. `E` is an orthogonal projection (`Eᵀ = E`, `E * E = E`) and `T > 0` a
threshold (the paper's `N n^{40}`). The paper's deletions are:

* the pairs with `π_ix > 4 μ_i E_xx`; `truncLoss μ S E x` is the mass they remove from the
  anchor `x`, and `truncExcMass μ S E` their total mass;
* the anchors with `E_xx > T μ_x`;
* the anchors losing more than half of their mass, `μ_x < 2 · truncLoss μ S E x`.

`truncKept μ S E T i x` is `π_ix` on the remaining pairs at remaining anchors and `0` otherwise,
`truncMass μ S E T x = ∑_i truncKept μ S E T i x` the remaining mass at `x`, and
`truncCond μ S E T x i = truncKept μ S E T i x / truncMass μ S E T x` the conditional row law
of the remaining pairs given the anchor `x`. It is only used, and only claimed to be a law, at
anchors with `truncMass μ S E T x > 0`.

The potential is affine in the row law: the state proposed by the anchor `x` has potential
`∑_i ν_i φ x i` for a row law `ν` and fixed per-row contributions `φ x i` (in the paper
`φ x i = ∑_j B_0^{-j} log det(I + λ_j^{-2} B_{ij}^* B_{ij})` at the matrix `D'` proposed by the
anchor `x`).

## Results

* `trunc_sq_mul_proj_le`: `|(S E)_ix|² ≤ μ_i E_xx` (Cauchy–Schwarz).
* `truncExcMass_le`: the deleted pairs have mass at most `4 ‖S (I - E)‖_HS²` (the paper's
  `4 n^{-90}`).
* `sum_trunc_threshold_le`: the anchors with `E_xx > T μ_x` have mass at most `tr E / T` (the
  paper's `n^{-40}` for `tr E ≤ N`, `T = N n^{40}`).
* `sum_trunc_lossy_le`: the anchors losing more than half of their mass have mass at most
  `2 · truncExcMass` (the paper's `8 n^{-90}`).
* `sum_sub_truncMass_le`: all deletions together remove mass at most
  `3 · truncExcMass + tr E / T`.
* `isLaw_truncCond`, `truncCond_le`: at an anchor with positive remaining mass the conditional
  law is a probability law with likelihood ratio at most `8 T` relative to `μ`.
* `transport_expect_eq`: for `π ≥ 0` with anchor marginal `μ`, the paper's expected new
  potential `E_{x∼μ}[F(μ'_x)] = ∑_x μ_x ∑_i (π_ix/μ_x) φ x i` equals `∑_i ∑_x π_ix φ x i` (the
  anchors with `μ_x = 0` contribute `0` to both sides, whatever `π_ix / 0` is).
* `exists_anchor_bounded_ratio` (**the choice of the next state**): if
  `∑_i ∑_x π_ix φ x i ≤ F₀ - R/20`, `|φ| ≤ M`, `F₀ ≤ M`, `R > 0` and
  `80 M (12 ε + tr E / T) ≤ R` with `‖S (I - E)‖_HS² ≤ ε`, then some anchor `x` with
  `μ_x > 0` and positive remaining mass has a conditional law `ν` with
  `∑_i ν_i φ x i ≤ F₀ - R/40` and `ν_i ≤ 8 T μ_i` for every row `i`.
* `trunc_proj_exists`: for a probability law `μ`, the Gaussian kernel at scale `c ≥ 0` and
  points `z_i ∈ ℝ^d` with `2c ‖z_i‖² ≤ A`, there is an orthogonal projection `E` containing the
  range of the truncated Gram matrix of degree at most `s` with `tr E ≤ (d+1)^s` and
  `‖K^{1/2} (I - E)‖_HS² ≤ exp((e-1) A - s)`.
* `exists_anchor_bounded_ratio_coupling`: `exists_anchor_bounded_ratio` for the paper's coupling
  `π = coupling μ c z` with this projection.

## Differences from the paper

* The potential is abstract: an affine function `ν ↦ ∑_i ν_i φ x i` of the row law, one for
  each anchor `x`, with `|φ x i| ≤ M`, and a real number `F₀ ≤ M` for the current potential.
  `R` is any positive real number. The paper's expected decrease
  `E_x[F(μ'_x, D'_x)] ≤ F(μ, D) - R/20` is the hypothesis `∑_i ∑_x π_ix φ x i ≤ F₀ - R/20`
  (equal to the paper's left-hand side by `transport_expect_eq`).
* The paper's "the deleted mass is small enough" is the explicit hypothesis
  `80 M (12 ε + tr E / T) ≤ R`; with `ε = n^{-90}`, `tr E ≤ N`, `T = N n^{40}` it reads
  `80 M (12 n^{-90} + n^{-40}) ≤ R`, which the paper's `M = O(n log² n)` and `R > 1/2` give for
  large `n`. This bound on `M` is not proved here.
* The paper conditions `π` on all remaining pairs and anchors and then picks an anchor; here the
  conditional law at the chosen anchor is written directly as `truncCond`. The two agree.
* The truncation degree `s` and the threshold `T` are free parameters; the paper takes
  `s = ⌈100(1 + c C² + log n)⌉` and `T = N n^{40}`. The rank bound is `tr E ≤ (d+1)^s`, where
  the paper has `N = (d+1)^{s+1}`. `TransportIteration.lean` evaluates the paper's choice.
* `trunc_proj_exists` assumes `2c ‖z_i‖² ≤ A` at every row (the paper's `‖z_i‖ ≤ C/2` with
  `A = c C²/2`) and allows `c ≥ 0` (the paper has `c > 0`).

## Not proved

The potential `F(μ_X, D)` itself, the bound `M = O(n log² n)` on its per-row contributions and
the expected decrease `E_x[F(μ'_x, D'_x)] ≤ F(μ_X, D) - R/20` are not proved here; they are the
inputs of the abstract statements, proved for `transportPot` in `TransportPotential.lean`,
`TransportStep.lean` and `TransportRectangle.lean` (`abs_transportRowPot_le`).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder InnerProductSpace

/-! ### The deletions -/

section Deletion

variable {X : Type*} [Fintype X]

/-- The mass that the deletion of the pairs `π_ix > 4 μ_i E_xx` removes from the anchor `x`,
for `π_ix = S_ix²`. -/
noncomputable def truncLoss (μ : X → ℝ) (S E : Matrix X X ℝ) (x : X) : ℝ :=
  ∑ i, if 4 * (μ i * E x x) < S i x ^ 2 then S i x ^ 2 else 0

/-- The total mass `δ` of the deleted pairs `{(i, x) : π_ix > 4 μ_i E_xx}`. -/
noncomputable def truncExcMass (μ : X → ℝ) (S E : Matrix X X ℝ) : ℝ :=
  ∑ x, truncLoss μ S E x

/-- The joint weight `π_ix = S_ix²` if the anchor `x` is kept (`E_xx ≤ T μ_x` and `x` loses at
most half of its mass) and the pair is kept (`π_ix ≤ 4 μ_i E_xx`); `0` otherwise. -/
noncomputable def truncKept (μ : X → ℝ) (S E : Matrix X X ℝ) (T : ℝ) (i x : X) : ℝ :=
  if E x x ≤ T * μ x ∧ 2 * truncLoss μ S E x ≤ μ x ∧ S i x ^ 2 ≤ 4 * (μ i * E x x) then
    S i x ^ 2 else 0

/-- The remaining mass at the anchor `x`. -/
noncomputable def truncMass (μ : X → ℝ) (S E : Matrix X X ℝ) (T : ℝ) (x : X) : ℝ :=
  ∑ i, truncKept μ S E T i x

/-- The conditional row law of the remaining pairs given the anchor `x`. Only used at anchors
with `truncMass μ S E T x > 0`. -/
noncomputable def truncCond (μ : X → ℝ) (S E : Matrix X X ℝ) (T : ℝ) (x i : X) : ℝ :=
  truncKept μ S E T i x / truncMass μ S E T x

theorem truncLoss_nonneg (μ : X → ℝ) (S E : Matrix X X ℝ) (x : X) : 0 ≤ truncLoss μ S E x :=
  Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl

theorem truncExcMass_nonneg (μ : X → ℝ) (S E : Matrix X X ℝ) : 0 ≤ truncExcMass μ S E :=
  Finset.sum_nonneg fun x _ => truncLoss_nonneg μ S E x

theorem truncKept_nonneg (μ : X → ℝ) (S E : Matrix X X ℝ) (T : ℝ) (i x : X) :
    0 ≤ truncKept μ S E T i x := by
  unfold truncKept
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem truncKept_le (μ : X → ℝ) (S E : Matrix X X ℝ) (T : ℝ) (i x : X) :
    truncKept μ S E T i x ≤ S i x ^ 2 := by
  unfold truncKept
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

theorem truncMass_nonneg (μ : X → ℝ) (S E : Matrix X X ℝ) (T : ℝ) (x : X) :
    0 ≤ truncMass μ S E T x :=
  Finset.sum_nonneg fun i _ => truncKept_nonneg μ S E T i x

/-- At a kept anchor the remaining mass is `μ_x` minus the loss. -/
theorem truncMass_of_kept {μ : X → ℝ} {S : Matrix X X ℝ} (hcol : ∀ x, ∑ i, S i x ^ 2 = μ x)
    {E : Matrix X X ℝ} {T : ℝ} {x : X}
    (hx : E x x ≤ T * μ x ∧ 2 * truncLoss μ S E x ≤ μ x) :
    truncMass μ S E T x = μ x - truncLoss μ S E x := by
  rw [← hcol x, truncMass, truncLoss, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : S i x ^ 2 ≤ 4 * (μ i * E x x)
  · simp [truncKept, hx.1, hx.2, h, not_lt.2 h]
  · simp [truncKept, h, not_le.1 h]

/-- At a deleted anchor the remaining mass is zero. -/
theorem truncMass_of_not_kept {μ : X → ℝ} {S E : Matrix X X ℝ} {T : ℝ} {x : X}
    (hx : ¬ (E x x ≤ T * μ x ∧ 2 * truncLoss μ S E x ≤ μ x)) : truncMass μ S E T x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [truncKept, ite_eq_right_iff.2 fun h => absurd ⟨h.1, h.2.1⟩ hx]

/-- An anchor with positive remaining mass is kept. -/
theorem kept_of_truncMass_pos {μ : X → ℝ} {S E : Matrix X X ℝ} {T : ℝ} {x : X}
    (h : 0 < truncMass μ S E T x) : E x x ≤ T * μ x ∧ 2 * truncLoss μ S E x ≤ μ x := by
  by_contra hx
  rw [truncMass_of_not_kept hx] at h
  exact lt_irrefl 0 h

/-- The remaining mass at an anchor is at most `μ_x`. -/
theorem truncMass_le {μ : X → ℝ} {S : Matrix X X ℝ} (hcol : ∀ x, ∑ i, S i x ^ 2 = μ x)
    (E : Matrix X X ℝ) (T : ℝ) (x : X) : truncMass μ S E T x ≤ μ x := by
  rw [← hcol x]
  exact Finset.sum_le_sum fun i _ => truncKept_le μ S E T i x

/-- **The anchors above the threshold.** The anchors with `E_xx > T μ_x` have mass at most
`tr E / T`. -/
theorem sum_trunc_threshold_le {μ : X → ℝ} {E : Matrix X X ℝ} (hE : ∀ x, 0 ≤ E x x) {T : ℝ}
    (hT : 0 < T) : ∑ x, (if T * μ x < E x x then μ x else 0) ≤ E.trace / T := by
  rw [Matrix.trace, Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · rw [le_div_iff₀ hT]
    simp only [diag_apply]
    linarith
  · exact div_nonneg (hE x) hT.le

/-- **The anchors losing more than half of their mass** have mass at most `2 δ`. -/
theorem sum_trunc_lossy_le (μ : X → ℝ) (S E : Matrix X X ℝ) :
    ∑ x, (if μ x < 2 * truncLoss μ S E x then μ x else 0) ≤ 2 * truncExcMass μ S E := by
  rw [truncExcMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · exact h.le
  · linarith [truncLoss_nonneg μ S E x]

/-- **All deletions together.** The mass removed by the three deletions is at most
`3 δ + tr E / T`, where `δ` is the mass of the deleted pairs. -/
theorem sum_sub_truncMass_le {μ : X → ℝ} {S : Matrix X X ℝ}
    (hcol : ∀ x, ∑ i, S i x ^ 2 = μ x) {E : Matrix X X ℝ} (hE : ∀ x, 0 ≤ E x x) {T : ℝ}
    (hT : 0 < T) :
    ∑ x, (μ x - truncMass μ S E T x) ≤ 3 * truncExcMass μ S E + E.trace / T := by
  rw [truncExcMass, Finset.mul_sum, Matrix.trace, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hl := truncLoss_nonneg μ S E x
  have hET : 0 ≤ E x x / T := div_nonneg (hE x) hT.le
  simp only [diag_apply]
  by_cases hx : E x x ≤ T * μ x ∧ 2 * truncLoss μ S E x ≤ μ x
  · rw [truncMass_of_kept hcol hx]
    linarith
  · rw [truncMass_of_not_kept hx, sub_zero]
    rcases not_and_or.1 hx with h | h
    · have : μ x < E x x / T := by
        rw [lt_div_iff₀ hT]
        linarith [not_le.1 h]
      linarith
    · linarith [not_le.1 h]

/-- **The conditional law is a probability law** at an anchor with positive remaining mass. -/
theorem isLaw_truncCond {μ : X → ℝ} {S E : Matrix X X ℝ} {T : ℝ} {x : X}
    (h : 0 < truncMass μ S E T x) : IsLaw (truncCond μ S E T x) := by
  refine ⟨fun i => div_nonneg (truncKept_nonneg μ S E T i x) h.le, ?_⟩
  simp only [truncCond]
  rw [← Finset.sum_div]
  exact div_self h.ne'

/-- The conditional law times the remaining mass is the kept joint weight. -/
theorem truncMass_mul_truncCond {μ : X → ℝ} {S E : Matrix X X ℝ} {T : ℝ} {x : X}
    (h : truncMass μ S E T x ≠ 0) (i : X) :
    truncMass μ S E T x * truncCond μ S E T x i = truncKept μ S E T i x := by
  rw [truncCond]
  field_simp

/-- **The likelihood ratio.** At an anchor with positive remaining mass the conditional law
satisfies `ν_i ≤ 8 T μ_i`. -/
theorem truncCond_le {μ : X → ℝ} (hμ : ∀ i, 0 ≤ μ i) {S : Matrix X X ℝ}
    (hcol : ∀ x, ∑ i, S i x ^ 2 = μ x) {E : Matrix X X ℝ} {T : ℝ} (hT : 0 ≤ T) {x : X}
    (h : 0 < truncMass μ S E T x) (i : X) : truncCond μ S E T x i ≤ 8 * T * μ i := by
  have hx := kept_of_truncMass_pos h
  have hm := truncMass_of_kept (T := T) hcol hx
  rw [truncCond, div_le_iff₀ h]
  unfold truncKept
  split_ifs with hk
  · have h1 : S i x ^ 2 ≤ 4 * (μ i * (T * μ x)) :=
      hk.2.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk.1 (hμ i))
        (by norm_num))
    have h2 : μ x ≤ 2 * truncMass μ S E T x := by
      rw [hm]
      linarith [hx.2]
    have h3 : 0 ≤ 4 * T * μ i := by
      have := hμ i
      positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  · have := hμ i
    positivity

/-- At an anchor with positive remaining mass the anchor has positive weight. -/
theorem pos_of_truncMass_pos {μ : X → ℝ} {S : Matrix X X ℝ} (hcol : ∀ x, ∑ i, S i x ^ 2 = μ x)
    {E : Matrix X X ℝ} {T : ℝ} {x : X} (h : 0 < truncMass μ S E T x) : 0 < μ x :=
  h.trans_le (truncMass_le hcol E T x)

/-- The paper's expected new potential: for `π ≥ 0` with anchor marginal `μ`,
`∑_x μ_x ∑_i (π_ix / μ_x) φ x i = ∑_i ∑_x π_ix φ x i`. The anchors with `μ_x = 0` contribute
zero on both sides (on the right because `π_ix = 0` there). -/
theorem transport_expect_eq {μ : X → ℝ} {π : X → X → ℝ} (hπ : ∀ i x, 0 ≤ π i x)
    (hcol : ∀ x, ∑ i, π i x = μ x) (φ : X → X → ℝ) :
    ∑ x, μ x * ∑ i, π i x / μ x * φ x i = ∑ i, ∑ x, π i x * φ x i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : μ x = 0
  · have h0 : ∀ i, π i x = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hπ i x).1 ((hcol x).trans hx) i
        (Finset.mem_univ i)
      exact this
    simp [hx, h0]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp

end Deletion

/-! ### The deleted pairs and the choice of the next anchor -/

section Choice

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- `|(S E)_ix|² ≤ μ_i E_xx` for an orthogonal projection `E`: Cauchy–Schwarz for row `i` of
`S` (squared norm `μ_i`) and column `x` of `E` (squared norm `E_xx`). -/
theorem trunc_sq_mul_proj_le {μ : X → ℝ} {S : Matrix X X ℝ} (hrow : ∀ i, ∑ x, S i x ^ 2 = μ i)
    {E : Matrix X X ℝ} (hEt : Eᵀ = E) (hE : E * E = E) (i x : X) :
    (S * E) i x ^ 2 ≤ μ i * E x x := by
  rw [Matrix.mul_apply]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => S i z) (fun z => E z x)
  rwa [sum_sq_col_of_proj hEt hE, hrow i] at h

/-- **The deleted pairs.** `δ = π{(i, x) : π_ix > 4 μ_i E_xx} ≤ 4 ‖S (I - E)‖_HS²`. -/
theorem truncExcMass_le {μ : X → ℝ} {S : Matrix X X ℝ} (hrow : ∀ i, ∑ x, S i x ^ 2 = μ i)
    {E : Matrix X X ℝ} (hEt : Eᵀ = E) (hE : E * E = E) :
    truncExcMass μ S E ≤ 4 * ∑ i, ∑ x, (S * (1 - E)) i x ^ 2 := by
  have hswap : truncExcMass μ S E =
      ∑ i, ∑ x, if 4 * (μ i * E x x) < S i x ^ 2 then S i x ^ 2 else 0 := by
    rw [truncExcMass]
    unfold truncLoss
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · have hb := trunc_sq_mul_proj_le hrow hEt hE i x
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    generalize S i x = a at h ⊢
    generalize (S * E) i x = b at hb ⊢
    have h1 : (2 * b) ^ 2 < a ^ 2 := by nlinarith
    have h2 := sq_lt_sq.1 h1
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha] at h2
      have h3 := abs_lt.1 h2
      nlinarith [mul_pos (sub_pos.2 h3.2) (by linarith : 0 < 3 * a - 2 * b)]
    · rw [abs_of_nonpos ha] at h2
      have h3 := abs_lt.1 h2
      nlinarith [mul_pos (by linarith : 0 < 2 * b - a) (by linarith : 0 < 2 * b - 3 * a)]
  · positivity

/-- **The choice of the next state.** Let `μ` be a probability law on the rows, `S` a matrix
whose rows and columns have squared norms `μ` (so `π_ix = S_ix²` is a joint law with both
marginals `μ`), `E` an orthogonal projection with `‖S (I - E)‖_HS² ≤ ε`, and `T > 0`. Let the
state proposed by the anchor `x` have the affine potential `ν ↦ ∑_i ν_i φ x i` with
`|φ x i| ≤ M`, let `F₀ ≤ M` be the current potential and `R > 0`. If the expected new potential
satisfies `∑_i ∑_x π_ix φ x i ≤ F₀ - R/20` and the deleted mass is small,
`80 M (12 ε + tr E / T) ≤ R`, then some anchor `x` with `μ_x > 0` and positive remaining mass
has a conditional law `ν = truncCond μ S E T x` of the remaining pairs which is a probability
law, has likelihood ratio `ν_i ≤ 8 T μ_i`, and decreases the potential by at least `R/40`. -/
theorem exists_anchor_bounded_ratio {μ : X → ℝ} (hμ : IsLaw μ) {S : Matrix X X ℝ}
    (hrow : ∀ i, ∑ x, S i x ^ 2 = μ i) (hcol : ∀ x, ∑ i, S i x ^ 2 = μ x)
    {E : Matrix X X ℝ} (hEt : Eᵀ = E) (hE : E * E = E) {ε : ℝ}
    (hε : ∑ i, ∑ x, (S * (1 - E)) i x ^ 2 ≤ ε) {T : ℝ} (hT : 0 < T)
    (φ : X → X → ℝ) {M F₀ R : ℝ} (hφ : ∀ x i, |φ x i| ≤ M) (hF₀ : F₀ ≤ M) (hR : 0 < R)
    (hdec : ∑ i, ∑ x, S i x ^ 2 * φ x i ≤ F₀ - R / 20)
    (hdel : 80 * M * (12 * ε + E.trace / T) ≤ R) :
    ∃ x, 0 < μ x ∧ 0 < truncMass μ S E T x ∧ IsLaw (truncCond μ S E T x) ∧
      (∀ i, truncCond μ S E T x i ≤ 8 * T * μ i) ∧
      ∑ i, truncCond μ S E T x i * φ x i ≤ F₀ - R / 40 := by
  set m := truncMass μ S E T with hm_def
  set kept := truncKept μ S E T with hkept_def
  set D := ∑ x, (μ x - m x) with hD_def
  have hEd : ∀ x, 0 ≤ E x x := fun x => diag_nonneg_of_proj hEt hE x
  -- the deleted mass
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun x _ => sub_nonneg.2 (truncMass_le hcol E T x)
  have hδ : truncExcMass μ S E ≤ 4 * ε := (truncExcMass_le hrow hEt hE).trans (by linarith)
  have hDη : D ≤ 12 * ε + E.trace / T := by
    have := sum_sub_truncMass_le hcol hEd hT
    linarith
  -- the total weight
  have htot : ∑ i, ∑ x, S i x ^ 2 = 1 := by
    simp only [hrow]
    exact hμ.2
  have hφM : ∀ x i, -M ≤ φ x i ∧ φ x i ≤ M := fun x i => abs_le.1 (hφ x i)
  -- `R ≤ 40 M`, hence `M > 0` and `D ≤ 1/2`
  have hlow : -M ≤ ∑ i, ∑ x, S i x ^ 2 * φ x i := by
    have : ∑ i, ∑ x, S i x ^ 2 * (-M) ≤ ∑ i, ∑ x, S i x ^ 2 * φ x i :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hφM x i).1 (sq_nonneg _)
    have h2 : ∑ i, ∑ x, S i x ^ 2 * (-M) = -M := by
      simp only [← Finset.sum_mul, htot, one_mul]
    linarith
  have hRM : R ≤ 40 * M := by linarith
  have hM : 0 < M := by linarith
  have hD1 : D ≤ 1 / 2 := by
    have h1 : 80 * M * D ≤ 40 * M := by
      have := mul_le_mul_of_nonneg_left hDη (by linarith : (0 : ℝ) ≤ 80 * M)
      linarith
    nlinarith
  have hmsum : ∑ x, m x = 1 - D := by
    rw [hD_def, Finset.sum_sub_distrib, hμ.2]
    ring
  -- the kept part of the expected potential
  have hkept : ∑ x, ∑ i, kept i x * φ x i ≤ F₀ - R / 20 + M * D := by
    have h1 : ∑ x, ∑ i, (S i x ^ 2 - kept i x) * (-φ x i) ≤
        ∑ x, ∑ i, (S i x ^ 2 - kept i x) * M :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(hφM x i).1])
          (sub_nonneg.2 (truncKept_le μ S E T i x))
    have h2 : ∑ x, ∑ i, (S i x ^ 2 - kept i x) * M = M * D := by
      rw [hD_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hcol x, mul_comm]
      rfl
    have h3 : ∑ x, ∑ i, (S i x ^ 2 - kept i x) * (-φ x i) =
        ∑ x, ∑ i, kept i x * φ x i - ∑ i, ∑ x, S i x ^ 2 * φ x i := by
      rw [Finset.sum_comm (f := fun i x => S i x ^ 2 * φ x i), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  -- the averaging argument
  by_contra hcon
  have hcon' : ∀ x, 0 < m x → F₀ - R / 40 < ∑ i, truncCond μ S E T x i * φ x i := by
    intro x hx
    by_contra hle
    refine hcon ⟨x, pos_of_truncMass_pos hcol hx, hx, isLaw_truncCond hx,
      truncCond_le hμ.1 hcol hT.le hx, not_lt.1 hle⟩
  have hterm : ∀ x, m x * (F₀ - R / 40) ≤ ∑ i, kept i x * φ x i := by
    intro x
    have hm0 : 0 ≤ m x := truncMass_nonneg μ S E T x
    rcases hm0.eq_or_lt with h0 | hpos
    · have hk0 : ∀ i, kept i x = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => truncKept_nonneg μ S E T i x).1 h0.symm i
          (Finset.mem_univ i)
      rw [← h0]
      simp [hk0]
    · have h1 := mul_lt_mul_of_pos_left (hcon' x hpos) hpos
      have h2 : m x * ∑ i, truncCond μ S E T x i * φ x i = ∑ i, kept i x * φ x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, hm_def, hkept_def, truncMass_mul_truncCond hpos.ne']
      linarith
  obtain ⟨x₀, hx₀⟩ : ∃ x, 0 < m x := by
    by_contra h
    push Not at h
    have : ∑ x, m x ≤ 0 := Finset.sum_nonpos fun x _ => h x
    linarith
  have hstrict : (∑ x, m x) * (F₀ - R / 40) < ∑ x, ∑ i, kept i x * φ x i := by
    rw [Finset.sum_mul]
    refine Finset.sum_lt_sum (fun x _ => hterm x) ⟨x₀, Finset.mem_univ _, ?_⟩
    have h1 := mul_lt_mul_of_pos_left (hcon' x₀ hx₀) hx₀
    have h2 : m x₀ * ∑ i, truncCond μ S E T x₀ i * φ x₀ i = ∑ i, kept i x₀ * φ x₀ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, hm_def, hkept_def, truncMass_mul_truncCond hx₀.ne']
    linarith
  rw [hmsum] at hstrict
  have hfin : R / 40 < 2 * M * D := by nlinarith
  have : 2 * M * D ≤ R / 40 := by nlinarith
  linarith

/-! ### The paper's coupling -/

variable {ι : Type*} [Fintype ι]

omit [Fintype X] [DecidableEq X] in
/-- The coupling kernel is the Hadamard product of `√μ √μ^T` and the Gaussian Gram matrix. -/
theorem trunc_couplingKernel_eq (μ : X → ℝ) (c : ℝ) (z : X → EuclideanSpace ℝ ι) :
    couplingKernel μ c z =
      vecMulVec (fun i => √(μ i)) (fun i => √(μ i)) ⊙ gaussGram c z := by
  ext i x
  simp [couplingKernel, hadamard_apply, vecMulVec_apply, gaussGram_apply]

/-- **The truncation projection.** For a probability law `μ`, a scale `c ≥ 0`, points
`z_i ∈ ℝ^d` (`d = |ι|`) with `2c ‖z_i‖² ≤ A` and a degree `s`, there is an orthogonal projection
`E` containing the range of the truncated Gram matrix `√μ √μ^T ⊙ G_{≤ s}` with `tr E ≤ (d+1)^s`
and `‖K^{1/2} (I - E)‖_HS² ≤ exp((e - 1) A - s)` for `K = couplingKernel μ c z`. -/
theorem trunc_proj_exists {μ : X → ℝ} (hμ : IsLaw μ) {c : ℝ} (hc : 0 ≤ c)
    (z : X → EuclideanSpace ℝ ι) (s : ℕ) {A : ℝ} (hA : ∀ i, 2 * c * ‖z i‖ ^ 2 ≤ A) :
    ∃ E : Matrix X X ℝ, Eᵀ = E ∧ E * E = E ∧
      (vecMulVec (fun i => √(μ i)) (fun i => √(μ i)) ⊙ gaussGramLow c z (s + 1)) * (1 - E) = 0 ∧
      E.trace ≤ ((Fintype.card ι : ℝ) + 1) ^ s ∧
      ∑ i, ∑ x, (CFC.sqrt (couplingKernel μ c z) * (1 - E)) i x ^ 2 ≤
        Real.exp ((Real.exp 1 - 1) * A - s) := by
  obtain ⟨E, hEt, hE, hlow, htr, -⟩ := exists_proj_of_mul_transpose (lowFeat μ z c (s + 1))
  rw [lowFeat_mul_transpose μ z hc] at hlow
  have hw : ∑ i, √(μ i) ^ 2 = 1 := by
    simp only [Real.sq_sqrt (hμ.1 _)]
    exact hμ.2
  refine ⟨E, hEt, hE, hlow, htr.trans ?_, ?_⟩
  · exact_mod_cast card_lowFeat_index_le (ι := ι) s
  · rw [trunc_couplingKernel_eq]
    exact sum_sq_sqrt_weighted_le hc z _ hw s hEt hE hlow hA

/-- **The choice of the next state for the paper's coupling.** Let `μ` be a probability law on
the rows, `c ≥ 0`, `z_i ∈ ℝ^d` with `2c ‖z_i‖² ≤ A`, `s` a truncation degree and `T > 0`, and let
`S = K^{1/2}` for `K = couplingKernel μ c z`, so that `π = coupling μ c z` has entries
`S_ix²`. If the expected new potential satisfies `∑_i ∑_x π_ix φ x i ≤ F₀ - R/20` with
`|φ| ≤ M`, `F₀ ≤ M`, `R > 0` and `80 M (12 exp((e-1) A - s) + (d+1)^s / T) ≤ R`, then there is
an orthogonal projection `E` containing the range of the truncated Gram matrix, of trace at most
`(d+1)^s`, and an anchor `x` with `μ_x > 0` whose conditional law `ν` of the remaining pairs is a
probability law with `ν_i ≤ 8 T μ_i` and `∑_i ν_i φ x i ≤ F₀ - R/40`. -/
theorem exists_anchor_bounded_ratio_coupling {μ : X → ℝ} (hμ : IsLaw μ) {c : ℝ} (hc : 0 ≤ c)
    (z : X → EuclideanSpace ℝ ι) (s : ℕ) {A : ℝ} (hA : ∀ i, 2 * c * ‖z i‖ ^ 2 ≤ A) {T : ℝ}
    (hT : 0 < T) (φ : X → X → ℝ) {M F₀ R : ℝ} (hφ : ∀ x i, |φ x i| ≤ M) (hF₀ : F₀ ≤ M)
    (hR : 0 < R) (hdec : ∑ i, ∑ x, coupling μ c z i x * φ x i ≤ F₀ - R / 20)
    (hdel : 80 * M * (12 * Real.exp ((Real.exp 1 - 1) * A - s) +
      ((Fintype.card ι : ℝ) + 1) ^ s / T) ≤ R) :
    ∃ E : Matrix X X ℝ, Eᵀ = E ∧ E * E = E ∧
      (vecMulVec (fun i => √(μ i)) (fun i => √(μ i)) ⊙ gaussGramLow c z (s + 1)) * (1 - E) = 0 ∧
      E.trace ≤ ((Fintype.card ι : ℝ) + 1) ^ s ∧
      ∃ x, 0 < μ x ∧ 0 < truncMass μ (CFC.sqrt (couplingKernel μ c z)) E T x ∧
        IsLaw (truncCond μ (CFC.sqrt (couplingKernel μ c z)) E T x) ∧
        (∀ i, truncCond μ (CFC.sqrt (couplingKernel μ c z)) E T x i ≤ 8 * T * μ i) ∧
        ∑ i, truncCond μ (CFC.sqrt (couplingKernel μ c z)) E T x i * φ x i ≤ F₀ - R / 40 := by
  obtain ⟨E, hEt, hE, hlow, htr, hε⟩ := trunc_proj_exists hμ hc z s hA
  refine ⟨E, hEt, hE, hlow, htr, ?_⟩
  obtain ⟨x₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hμ.2]; exact one_ne_zero : ∑ i, μ i ≠ 0)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφ x₀ x₀)
  refine exists_anchor_bounded_ratio hμ (fun i => sum_coupling_right hμ.1 hc z i)
    (fun x => sum_coupling_left hμ.1 hc z x) hEt hE hε hT φ hφ hF₀ hR hdec
    (le_trans ?_ hdel)
  have : E.trace / T ≤ ((Fintype.card ι : ℝ) + 1) ^ s / T :=
    div_le_div_of_nonneg_right htr hT.le
  have h80 : (0 : ℝ) ≤ 80 * M := by linarith
  nlinarith

end Choice

end CommunicationComplexity.CubeRootRank
