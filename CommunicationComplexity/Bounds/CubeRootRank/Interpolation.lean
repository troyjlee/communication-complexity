import CommunicationComplexity.Bounds.CubeRootRank.GaussianGram

/-!
# Comparison of two interpolation maps: the anchored points

Song–Zhang, Definition "Gaussian interpolation maps" and Lemma "Comparison of two interpolation
maps". `GaussianGram.lean` realizes the interpolation maps `J_{i,a}` as the matrices
`interp a z S i` for an arbitrary list of distinct points `z`, and proves the lemma in that
generality. This file specializes to the points of the definition, `z_h = W s_h / 2`.

## Setting

`S : Matrix X ι ℝ` has the vectors `s_h` as rows, `W : Matrix ι ι ℝ` is symmetric and invertible,
and `anchorPts W S h = W s_h / 2` as a point of `EuclideanSpace ℝ ι`.

## Results

* `anchorPts_injective`: distinct rows of `S` give distinct points.
* `interp_anchor_le`: the upper bound of part (b) in the form of the paper,
  `‖J_{i,a} v‖² ≤ (s_i^* v)² + 2 ‖W⁻¹ v‖² / a`.
* `interp_anchor_bounds`: both bounds of part (b).
* `interp_mul`: `J_{i,a}` for the rows `s_h^* U` is `J_{i,a} U`; `smul_interp_mul_eq_factor` and
  `interp_mul_gram_antitone` are parts (c) and (d) for the maps `J_{i,a} U` (the matrices
  `B_{ij} = J_{i,a_j} U` of the lemma "A scale with overlapping row projections").

## Status of the lemma "Comparison of two interpolation maps"

* Part (a) (the map is well defined and linear): `gaussFeat_mul_interp` (the interpolation
  equation holds) and `eq_interp_of_gaussFeat_mul` (it has no other solution in `ℝ^X`), both in
  `GaussianGram.lean`. `interp a z S i` is a matrix, so the map is linear.
* Part (b): `sq_le_interp` (lower bound, `GaussianGram.lean`) and `interp_anchor_le` (upper
  bound, this file; `interp_le_of_affine` in `GaussianGram.lean` is the version for general
  points).
* Part (c): `interp_factor` in `GaussianGram.lean`.
* Part (d): `interp_gram_antitone` in `GaussianGram.lean`.

## Differences from the paper

* The feature space is `ℝ^X` (the span of the features at the listed points) and not the direct
  sum of the tensor powers of `ℝ^d`. In `ℝ^X` the interpolation equation has exactly one
  solution, so "minimum norm" is automatic. `GaussianFock.lean` builds the paper's space and
  its minimum-norm interpolant `J_{i,a}`, and proves that it is `interp` followed by a linear
  isometry of `ℝ^X` into that space (`IsMinNormInterp.eq_interpH`, `inner_featMap`); it also
  states Parts (b) and (d) for `J_{i,a}` (`interpH_anchor_bounds`,
  `norm_sq_interpH_antitone`).
* The vectors `s_h` need not be unit vectors, `d ≤ n + 1` is not assumed, and no bound on
  `‖W s_h‖` is assumed. `W ⪰ I` is replaced by: `W` is symmetric with invertible determinant.
  These are weaker hypotheses.
* In part (c) the space `H_{b'} ⊗ H_{a-b'}` is `ℝ^(X × (X × X ⊕ X))`; the maps `A_i` are
  co-isometries (`A_i A_i^T = 1`), which is stronger than contractions.

## Not proved

Nothing in the lemma is left open in the finite realization. In the paper's Hilbert space
(`GaussianFock.lean`), Part (c) is not proved.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder InnerProductSpace

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- The points `z_h = W s_h / 2` of the definition "Gaussian interpolation maps"; the rows of `S`
are the vectors `s_h`. -/
noncomputable def anchorPts (W : Matrix ι ι ℝ) (S : Matrix X ι ℝ) (h : X) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 ((1 / 2 : ℝ) • W *ᵥ S h)

omit [Fintype X] [DecidableEq X] [DecidableEq ι] in
theorem anchorPts_apply (W : Matrix ι ι ℝ) (S : Matrix X ι ℝ) (h : X) (k : ι) :
    anchorPts W S h k = 1 / 2 * (W *ᵥ S h) k := rfl

omit [Fintype X] [DecidableEq X] in
/-- Distinct vectors `s_h` give distinct points `W s_h / 2` when `W` is invertible. -/
theorem anchorPts_injective {W : Matrix ι ι ℝ} (hW : IsUnit W.det) {S : Matrix X ι ℝ}
    (hS : Function.Injective S) : Function.Injective (anchorPts W S) := by
  intro h h' hh
  apply hS
  have h1 : W *ᵥ S h = W *ᵥ S h' := by
    funext k
    have := congrFun (congrArg (fun p : EuclideanSpace ℝ ι => (p : ι → ℝ)) hh) k
    simp only [anchorPts_apply] at this
    linarith
  have h2 := congrArg (W⁻¹ *ᵥ ·) h1
  simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hW] using h2

omit [DecidableEq X] [Fintype X] in
/-- `⟪z_h - z_i, 2 W⁻¹ v⟫ = (s_h - s_i)^* v` for a symmetric invertible `W`. -/
theorem inner_anchorPts_sub {W : Matrix ι ι ℝ} (hWt : Wᵀ = W) (hW : IsUnit W.det)
    (S : Matrix X ι ℝ) (h i : X) (v : ι → ℝ) :
    ⟪anchorPts W S h - anchorPts W S i, (WithLp.toLp 2 ((2 : ℝ) • W⁻¹ *ᵥ v) :
      EuclideanSpace ℝ ι)⟫_ℝ = (S *ᵥ v) h - (S *ᵥ v) i := by
  have h1 : ⟪anchorPts W S h - anchorPts W S i, (WithLp.toLp 2 ((2 : ℝ) • W⁻¹ *ᵥ v) :
      EuclideanSpace ℝ ι)⟫_ℝ = (W *ᵥ (S h - S i)) ⬝ᵥ (W⁻¹ *ᵥ v) := by
    simp only [PiLp.inner_apply, PiLp.sub_apply, anchorPts_apply, dotProduct, mulVec_sub,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1, dotProduct_mulVec, vecMul_mulVec, hWt, Matrix.mul_nonsing_inv _ hW, vecMul_one]
  simp [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- **Comparison of two interpolation maps, part (b), upper bound**, for the points
`z_h = W s_h / 2` with `W` symmetric and invertible and distinct `s_h`:
`‖J_{i,a} v‖² ≤ (s_i^* v)² + 2 ‖W⁻¹ v‖² / a`. -/
theorem interp_anchor_le {a : ℝ} (ha : 0 < a) {W : Matrix ι ι ℝ} (hWt : Wᵀ = W)
    (hW : IsUnit W.det) {S : Matrix X ι ℝ} (hS : Function.Injective S) (i : X) (v : ι → ℝ) :
    (interp a (anchorPts W S) S i *ᵥ v) ⬝ᵥ (interp a (anchorPts W S) S i *ᵥ v) ≤
      (S *ᵥ v) i ^ 2 + 2 * ((W⁻¹ *ᵥ v) ⬝ᵥ (W⁻¹ *ᵥ v)) / a := by
  have h := interp_le_of_affine ha (anchorPts_injective hW hS) S i v
    (WithLp.toLp 2 ((2 : ℝ) • W⁻¹ *ᵥ v) : EuclideanSpace ℝ ι) ((S *ᵥ v) i) fun h => by
      rw [inner_anchorPts_sub hWt hW]
      ring
  refine h.trans (le_of_eq ?_)
  have hn : ‖(WithLp.toLp 2 ((2 : ℝ) • W⁻¹ *ᵥ v) : EuclideanSpace ℝ ι)‖ ^ 2 =
      4 * ((W⁻¹ *ᵥ v) ⬝ᵥ (W⁻¹ *ᵥ v)) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hn]
  field_simp
  ring

/-- **Comparison of two interpolation maps, part (b)**, for the points `z_h = W s_h / 2`:
`(s_i^* v)² ≤ ‖J_{i,a} v‖² ≤ (s_i^* v)² + 2 ‖W⁻¹ v‖² / a`. -/
theorem interp_anchor_bounds {a : ℝ} (ha : 0 < a) {W : Matrix ι ι ℝ} (hWt : Wᵀ = W)
    (hW : IsUnit W.det) {S : Matrix X ι ℝ} (hS : Function.Injective S) (i : X) (v : ι → ℝ) :
    (S *ᵥ v) i ^ 2 ≤ (interp a (anchorPts W S) S i *ᵥ v) ⬝ᵥ (interp a (anchorPts W S) S i *ᵥ v) ∧
      (interp a (anchorPts W S) S i *ᵥ v) ⬝ᵥ (interp a (anchorPts W S) S i *ᵥ v) ≤
        (S *ᵥ v) i ^ 2 + 2 * ((W⁻¹ *ᵥ v) ⬝ᵥ (W⁻¹ *ᵥ v)) / a :=
  ⟨sq_le_interp ha (anchorPts_injective hW hS) S i v, interp_anchor_le ha hWt hW hS i v⟩

/-! ### Composition with a fixed matrix -/

section Compose

variable {E : Type*} [NormedAddCommGroup E] {κ : Type*} [Fintype κ]

omit [Fintype κ] [DecidableEq ι] in
/-- The interpolation map for the rows `s_h^* U` is `J_{i,a} U`. -/
theorem interp_mul (a : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) (i : X) :
    interp a z (S * U) i = interp a z S i * U := by
  simp only [interp, Matrix.mul_assoc]

variable [InnerProductSpace ℝ E]

omit [Fintype κ] [DecidableEq ι] in
/-- Part (c) for the maps `J_{i,a} U`: `g_c(z_i, z_x) J_{i,a} U = A_i V_x J_{x,b} U`. -/
theorem smul_interp_mul_eq_factor {a b : ℝ} (hb : 0 < b) (hab : b < a) {z : X → E}
    (hz : Function.Injective z) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) (i x : X) :
    gaussKernel (a * b / (a - b)) (z i) (z x) • (interp a z S i * U) =
      factorA a b z i * factorV a b z x * (interp b z S x * U) := by
  rw [← interp_mul, ← interp_mul]
  exact smul_interp_eq_factor hb hab hz (S * U) i x

omit [DecidableEq ι] in
/-- Part (d) for the maps `J_{i,a} U`: `(J_{i,a} U)^* (J_{i,a} U) ≤ (J_{i,b} U)^* (J_{i,b} U)`
for `a > b > 0`. -/
theorem interp_mul_gram_antitone {a b : ℝ} (hb : 0 < b) (hab : b < a) {z : X → E}
    (hz : Function.Injective z) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) (i : X) :
    (interp a z S i * U)ᵀ * (interp a z S i * U) ≤
      (interp b z S i * U)ᵀ * (interp b z S i * U) := by
  rw [← interp_mul, ← interp_mul]
  exact interp_gram_antitone hb hab hz (S * U) i

end Compose

end CommunicationComplexity.CubeRootRank
