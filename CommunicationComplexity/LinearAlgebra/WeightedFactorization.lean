import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Weighted factorization of a low-rank sign matrix

Let `A : Matrix X Y ℝ` have entries `±1` and rank `r`, and let `q` be a probability vector on
the columns. This file factors `A` through a Euclidean space of dimension at most `r`:

`A x y = ⟪u x, v y⟫` whenever `q y > 0`, with `‖u x‖ = 1` for every row and
`∑_y q y ‖v y‖² ≤ r`.

This is the factorization step of `LOVETT_RANK_PLAN.md`, §5, in a form that needs no singular
value decomposition. Put `b x = (√(q y) A x y)_y ∈ EuclideanSpace ℝ Y` (the rows of `A`
reweighted by `√q`), let `W` be their span, of dimension `k ≤ rank A`, and choose an
orthonormal basis `w₁, …, w_k` of `W`. Then

* `u x = (⟪w_j, b x⟫)_j`, the coordinates of `b x ∈ W`, so `‖u x‖ = ‖b x‖ = 1`;
* `v y = (w_j(y) / √(q y))_j`, so `⟪u x, v y⟫ = b x (y) / √(q y) = A x y` by expanding `b x` in
  the basis;
* `∑_y q y ‖v y‖² ≤ ∑_j ‖w_j‖² = k`.

The plan's balanced factorization (from the singular value decomposition of
`diag(√p) A diag(√q)`) has the same consequences for the discrepancy argument, which only uses the
product of the two weighted norms: here it is `1 · k ≤ r`.

## Main results

* `finrank_weightedRowSpace_le`: the reweighted rows span a space of dimension at most
  `rank A`;
* `inner_rowFactor_colFactor`, `norm_rowFactor`, `sum_mul_norm_sq_colFactor_le`: the three
  properties above;
* `exists_weightedFactorization`: the factorization as one existence statement.
-/

namespace CommunicationComplexity

open Matrix Module
open scoped RealInnerProductSpace

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The row `x` of `A` reweighted by `√q`: the vector `(√(q y) · A x y)_y`. -/
noncomputable def weightedRow (A : Matrix X Y ℝ) (q : Y → ℝ) (x : X) : EuclideanSpace ℝ Y :=
  WithLp.toLp 2 fun y => √(q y) * A x y

/-- The span of the reweighted rows. -/
noncomputable def weightedRowSpace (A : Matrix X Y ℝ) (q : Y → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ Y) :=
  Submodule.span ℝ (Set.range (weightedRow A q))

/-- The reweighted rows span a space of dimension at most `rank A`: they are the rows of
`A * diagonal √q`. -/
theorem finrank_weightedRowSpace_le (A : Matrix X Y ℝ) (q : Y → ℝ) :
    finrank ℝ (weightedRowSpace A q) ≤ A.rank := by
  classical
  have h := Matrix.rank_mul_le_left A (Matrix.diagonal fun y => √(q y))
  rw [Matrix.rank_eq_finrank_span_row] at h
  refine le_of_eq_of_le ?_ h
  have hfun : weightedRow A q =
      (WithLp.linearEquiv 2 ℝ (Y → ℝ)).symm ∘ (A * Matrix.diagonal fun y => √(q y)).row := by
    funext x
    ext y
    rw [Function.comp_apply, Matrix.row]
    simp only [weightedRow, WithLp.linearEquiv_symm_apply, WithLp.ofLp_toLp]
    change √(q y) * A x y = (A * diagonal fun y => √(q y)) x y
    rw [Matrix.mul_diagonal, mul_comm]
  have hW : weightedRowSpace A q =
      (Submodule.span ℝ (Set.range (A * Matrix.diagonal fun y => √(q y)).row)).map
        (WithLp.linearEquiv 2 ℝ (Y → ℝ)).symm.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp, weightedRowSpace, hfun]
    rfl
  rw [hW, LinearEquiv.finrank_map_eq]

variable (A : Matrix X Y ℝ) (q : Y → ℝ)

/-- The dimension `k` of the span of the reweighted rows. -/
noncomputable abbrev factorDim : ℕ := finrank ℝ (weightedRowSpace A q)

/-- An orthonormal basis `w₁, …, w_k` of the span of the reweighted rows. -/
noncomputable def factorBasis :
    OrthonormalBasis (Fin (factorDim A q)) ℝ (weightedRowSpace A q) :=
  stdOrthonormalBasis ℝ _

/-- The row factor `u x = (⟪w_j, b x⟫)_j`: the coordinates of the reweighted row `b x`. -/
noncomputable def rowFactor (x : X) : EuclideanSpace ℝ (Fin (factorDim A q)) :=
  (factorBasis A q).repr ⟨weightedRow A q x, Submodule.subset_span ⟨x, rfl⟩⟩

/-- The column factor `v y = (w_j(y) / √(q y))_j`. Only columns with `q y > 0` are used. -/
noncomputable def colFactor (y : Y) : EuclideanSpace ℝ (Fin (factorDim A q)) :=
  WithLp.toLp 2 fun j =>
    ((factorBasis A q j : weightedRowSpace A q) : EuclideanSpace ℝ Y).ofLp y / √(q y)

omit [Fintype X] in
/-- Expanding the reweighted row `b x` in the basis, evaluated at `y`. -/
theorem sum_rowFactor_mul_basis (x : X) (y : Y) :
    ∑ j, (rowFactor A q x).ofLp j *
        ((factorBasis A q j : weightedRowSpace A q) : EuclideanSpace ℝ Y).ofLp y =
      √(q y) * A x y := by
  have h := (factorBasis A q).sum_repr ⟨weightedRow A q x, Submodule.subset_span ⟨x, rfl⟩⟩
  have h' := congrArg (fun w : weightedRowSpace A q => (w : EuclideanSpace ℝ Y).ofLp y) h
  simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h'
  rw [rowFactor, h']
  rfl

omit [Fintype X] in
/-- **The factorization.** On columns of positive weight, `⟪u x, v y⟫ = A x y`. -/
theorem inner_rowFactor_colFactor (x : X) {y : Y} (hy : 0 < q y) :
    ⟪rowFactor A q x, colFactor A q y⟫ = A x y := by
  have hs : 0 < √(q y) := Real.sqrt_pos.2 hy
  rw [PiLp.inner_apply]
  simp only [colFactor, RCLike.inner_apply, conj_trivial]
  have : ∑ j, ((factorBasis A q j : weightedRowSpace A q) : EuclideanSpace ℝ Y).ofLp y /
        √(q y) * (rowFactor A q x).ofLp j =
      (∑ j, (rowFactor A q x).ofLp j *
        ((factorBasis A q j : weightedRowSpace A q) : EuclideanSpace ℝ Y).ofLp y) / √(q y) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this, sum_rowFactor_mul_basis]
  field_simp

omit [Fintype X] in
/-- **Unit row factors.** If the entries of `A` are `±1` and `q` is a probability vector, every
reweighted row has norm `1`, hence so does every row factor. -/
theorem norm_rowFactor (hA : ∀ x y, A x y ^ 2 = 1) (hq : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1)
    (x : X) : ‖rowFactor A q x‖ = 1 := by
  rw [rowFactor, LinearIsometryEquiv.norm_map]
  change ‖weightedRow A q x‖ = 1
  have h2 : ‖weightedRow A q x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [weightedRow]
    rw [← hq1]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_pow, Real.sq_sqrt (hq y), hA, mul_one]
  have := norm_nonneg (weightedRow A q x)
  nlinarith

omit [Fintype X] in
/-- **The weighted norm of the column factors** is at most the dimension `k`. -/
theorem sum_mul_norm_sq_colFactor_le (hq : ∀ y, 0 ≤ q y) :
    ∑ y, q y * ‖colFactor A q y‖ ^ 2 ≤ factorDim A q := by
  set w : Fin (factorDim A q) → EuclideanSpace ℝ Y :=
    fun j => ((factorBasis A q j : weightedRowSpace A q) : EuclideanSpace ℝ Y) with hw
  have hterm : ∀ y, q y * ‖colFactor A q y‖ ^ 2 ≤ ∑ j, (w j).ofLp y ^ 2 := by
    intro y
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [colFactor]
    rcases (hq y).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    · rw [Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
      rw [div_pow, Real.sq_sqrt hpos.le]
      field_simp
      rfl
  calc ∑ y, q y * ‖colFactor A q y‖ ^ 2
      ≤ ∑ y, ∑ j, (w j).ofLp y ^ 2 := Finset.sum_le_sum fun y _ => hterm y
    _ = ∑ j, ‖w j‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (EuclideanSpace.real_norm_sq_eq _).symm
    _ = factorDim A q := by
        have : ∀ j, ‖w j‖ = 1 := fun j => by
          rw [hw]
          exact (factorBasis A q).orthonormal.1 j
        simp [this]

/-- **Weighted factorization.** A matrix `A` with entries `±1`, together with a probability
vector `q` on its columns, factors as `A x y = ⟪u x, v y⟫` (on columns with `q y > 0`) through
`ℝ^k` with `k ≤ rank A`, unit row vectors `u x`, and `∑_y q y ‖v y‖² ≤ k`. -/
theorem exists_weightedFactorization (hA : ∀ x y, A x y ^ 2 = 1) (hq : ∀ y, 0 ≤ q y)
    (hq1 : ∑ y, q y = 1) :
    ∃ (k : ℕ) (u : X → EuclideanSpace ℝ (Fin k)) (v : Y → EuclideanSpace ℝ (Fin k)),
      k ≤ A.rank ∧ (∀ x, ‖u x‖ = 1) ∧ (∀ x y, 0 < q y → ⟪u x, v y⟫ = A x y) ∧
        ∑ y, q y * ‖v y‖ ^ 2 ≤ k :=
  ⟨factorDim A q, rowFactor A q, colFactor A q, finrank_weightedRowSpace_le A q,
    norm_rowFactor A q hA hq hq1, fun x _ hy => inner_rowFactor_colFactor A q x hy,
    sum_mul_norm_sq_colFactor_le A q hq⟩

end CommunicationComplexity
