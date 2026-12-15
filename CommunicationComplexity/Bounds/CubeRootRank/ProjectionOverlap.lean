import CommunicationComplexity.Bounds.CubeRootRank.Interpolation
import CommunicationComplexity.Bounds.CubeRootRank.VarianceBound

/-!
# Overlap of row projections at two levels

Song–Zhang, Lemma "A scale with overlapping row projections", the part after the choice of the
scale: the block estimate with the nuclear-norm product inequality, the trace pairing, and the
lower bound `∑_{ix} π_{ix} tr(P_i Q_x) ≥ r_j / 5` for the coupling `π_{ix} = ((K^{1/2})_{ix})²`.
The choice of the scale and the tail estimate are in `OverlapScale.lean`.

## Setting

All matrices are real and finite. `frob A = ∑ A_{ij}²` is the squared Hilbert–Schmidt norm.
Operators on the direct sum of `|X|` copies of `ℝ^ι` are matrices indexed by `ι × X`:
`blk F` has blocks `F i x`, `bdiag P` is Mathlib's `Matrix.blockDiagonal P` (its product,
transpose, identity and subtraction rules are Mathlib's) and `bkron R = R ⊗ 1`. The nuclear norm
is not defined; a bound `‖M‖_* ≤ c` is used in the dual form
`∀ U, U U^T ≤ 1 → tr(U^T M) ≤ c`.

`signMat M` is the sign of a symmetric matrix `M` with the convention `sign 0 = 1`, by the
continuous functional calculus. `specProj M c` is the spectral projection of a symmetric matrix
`M` for the eigenvalues at least `c`, by the continuous functional calculus.
`levelProj a z S U lam i` is the right singular projection of
`B = J_{i,a} U = interp a z S i * U` for the singular values at least `lam ≥ 0`, that is
`specProj (B^T B) lam²`. `couplingKernel μ c z` is `K_{ix} = √μ_i √μ_x g_c(z_i, z_x)` and
`coupling μ c z i x = ((K^{1/2})_{ix})²`.

## Results

* `trace_transpose_mul_mul_sq_le`: the nuclear-norm product inequality
  `‖A B‖_* ≤ ‖A‖_HS ‖B‖_HS`, in dual form, for rectangular `A : m × k`, `B : k × n` and test
  matrices `U : m × n`.
* `trace_sub_mul_sub_le_trace_signMat_mul`: the trace pairing
  `tr((X - Y)²) ≤ tr(Σ (X² - Y²))` for positive semidefinite `X`, `Y` and `Σ = signMat (X - Y)`.
  `signMat_transpose`, `signMat_mul_self`: `Σ` is symmetric and `Σ² = 1`.
  `exists_sign_trace_le` is the corollary with an unspecified symmetric orthogonal `Σ`.
* `frob_sub_half_le_frob_compress`: `‖S P‖_HS² - c/2 ≤ ‖P S P‖_HS²` when `‖P S² (1 - P)‖_* ≤ c`.
* `overlap_ge_of_factor`: the overlap estimate for abstract projections `P_i`, `Q_i`, a positive
  semidefinite `R` in place of `K^{1/2}`, and a factorization of the blocks
  `(R²)_{ix} P_i (1 - Q_x)` through a common space (the block estimate).
* `smul_specProj_le`, `compress_one_sub_specProj_le`, `exists_mul_eq_specProj`: the properties of
  spectral projections that are used; the last one is the map `H_i` with `H_i B_i = P_i` and
  `‖H_i‖_HS² ≤ tr P_i / lam²`.
* `sum_coupling_right`, `sum_coupling_left`: both marginals of the coupling are `μ`, for `μ ≥ 0`
  and `c ≥ 0`.
* `levelProj_overlap_ge`: the overlap estimate for the interpolation maps at two scales
  `a > b > 0` and thresholds `lam`, `lam/8`, assuming `r' ≤ 2 r` and the tail bound
  `∑ μ_x ‖J_{x,b} U (1 - Q_x)‖_HS² ≤ 6 (lam/8)² r`. The factorization is
  `smul_interp_mul_eq_factor` (part (c) of the comparison lemma) and the bound
  `‖P_i (1 - Q_i)‖_op ≤ 1/8` uses `interp_mul_gram_antitone` (part (d)).

## Differences from the paper

* The nuclear norm appears only in the dual form above, with test matrices `U`, `U U^T ≤ 1`.
  The polar decomposition is not used.
* In the trace pairing `Σ = signMat (X - Y)` is the sign of `X - Y` with the convention
  `sign 0 = 1`, so `Σ` is orthogonal.
* `overlap_ge_of_factor` is stated for an arbitrary positive semidefinite `R` and
  `μ_i = (R²)_{ii}`; the paper has `R = K^{1/2}`. Its hypotheses are consequences of the paper's
  setting: `(1 - Q_i) P_i (1 - Q_i) ≤ 1/64` is `‖P_i (1 - Q_i)‖_op ≤ 1/8`, the hypothesis
  `∑ μ_i tr Q_i ≤ 2 r` is `r_{j+1} ≤ B_0 r_j`, and the factorization hypothesis with
  `(∑ ‖F_i‖²)(∑ ‖G_x‖²) ≤ (6/64) r²` is the product of the two Hilbert–Schmidt bounds
  `r_j / λ_j²` and `6 λ_{j+1}² r_j`.
* In `levelProj_overlap_ge` the points `z` are any distinct points of a real inner product space,
  `S` is any matrix, `U` is any matrix (the paper has `z_h = W s_h / 2` and `U = D^{-1/2}` with
  `D ⪰ I`), and `μ` is any nonnegative weight. These are weaker hypotheses. The two inequalities
  `r' ≤ 2 r` and the tail bound are hypotheses here; `OverlapScale.lean` derives them at a
  maximizing scale.
* The feature spaces are finite dimensional, as in `GaussianGram.lean`.

## Not proved

Nothing in this file is left open; see `OverlapScale.lean` for the status of the lemma.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

/-! ### The squared Hilbert–Schmidt norm -/

section Frob

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- The squared Hilbert–Schmidt norm `‖A‖_HS²`: the sum of the squares of the entries. -/
def frob (A : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem frob_nonneg (A : Matrix m n ℝ) : 0 ≤ frob A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frob_eq_trace_transpose_mul (A : Matrix m n ℝ) : frob A = (Aᵀ * A).trace := by
  simp only [frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

theorem frob_eq_trace_mul_transpose (A : Matrix m n ℝ) : frob A = (A * Aᵀ).trace := by
  simp only [frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq]

theorem frob_transpose (A : Matrix m n ℝ) : frob Aᵀ = frob A := by
  rw [frob_eq_trace_transpose_mul, frob_eq_trace_mul_transpose, transpose_transpose]

theorem frob_smul (c : ℝ) (A : Matrix m n ℝ) : frob (c • A) = c ^ 2 * frob A := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- The squared Hilbert–Schmidt norm of an orthogonal projection is its trace. -/
theorem frob_of_proj {P : Matrix n n ℝ} (hPt : Pᵀ = P) (hP : P * P = P) : frob P = P.trace := by
  rw [frob_eq_trace_transpose_mul, hPt, hP]

theorem one_sub_proj_posSemidef [DecidableEq n] {P : Matrix n n ℝ} (hPt : Pᵀ = P)
    (hP : P * P = P) : (1 - P).PosSemidef := by
  have : (1 : Matrix n n ℝ) - P = (1 - P)ᴴ * (1 - P) := by
    simp [conjTranspose_eq_transpose_of_trivial, hPt, sub_mul, mul_sub, hP]
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem proj_posSemidef {P : Matrix n n ℝ} (hPt : Pᵀ = P) (hP : P * P = P) : P.PosSemidef := by
  have : P = Pᴴ * P := by rw [conjTranspose_eq_transpose_of_trivial, hPt, hP]
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

/-- `‖A B‖_HS² ≤ c ‖A‖_HS²` when `B B^T ≤ c`. -/
theorem frob_mul_le [DecidableEq n] (A : Matrix m n ℝ) {B : Matrix n k ℝ} {c : ℝ}
    (hB : B * Bᵀ ≤ c • (1 : Matrix n n ℝ)) : frob (A * B) ≤ c * frob A := by
  have h1 : frob (A * B) = (Aᵀ * A * (B * Bᵀ)).trace := by
    rw [frob_eq_trace_mul_transpose, transpose_mul,
      show A * B * (Bᵀ * Aᵀ) = A * (B * Bᵀ * Aᵀ) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show B * Bᵀ * Aᵀ * A = B * Bᵀ * (Aᵀ * A) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  have h2 : c * frob A = (Aᵀ * A * (c • (1 : Matrix n n ℝ))).trace := by
    rw [frob_eq_trace_transpose_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul]
  have h3 := trace_mul_nonneg_of_posSemidef (posSemidef_conjTranspose_mul_self A)
    (Matrix.le_iff.1 hB)
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.trace_sub] at h3
  rw [h1, h2]
  linarith

/-- Multiplying on the right by an orthogonal projection does not increase `‖·‖_HS`. -/
theorem frob_mul_proj_le [DecidableEq n] (A : Matrix m n ℝ) {P : Matrix n n ℝ} (hPt : Pᵀ = P)
    (hP : P * P = P) : frob (A * P) ≤ frob A := by
  have h := frob_mul_le A (B := P) (c := 1) (by
    rw [hPt, hP, one_smul, Matrix.le_iff]
    exact one_sub_proj_posSemidef hPt hP)
  rwa [one_mul] at h

/-- `‖H A‖_HS = ‖H‖_HS` when `A A^T = 1`. -/
theorem frob_mul_of_mul_transpose [DecidableEq n] (H : Matrix m n ℝ) {A : Matrix n k ℝ}
    (hA : A * Aᵀ = 1) : frob (H * A) = frob H := by
  rw [frob_eq_trace_mul_transpose, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, hA,
    Matrix.one_mul, ← frob_eq_trace_mul_transpose]

/-- `‖V B‖_HS = ‖B‖_HS` when `V^T V = 1`. -/
theorem frob_mul_of_transpose_mul [DecidableEq n] (B : Matrix n k ℝ) {V : Matrix m n ℝ}
    (hV : Vᵀ * V = 1) : frob (V * B) = frob B := by
  rw [frob_eq_trace_transpose_mul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV,
    Matrix.one_mul, ← frob_eq_trace_transpose_mul]

/-- The triangle inequality for the Hilbert–Schmidt norm. -/
theorem sqrt_frob_add_le (A B : Matrix m n ℝ) :
    Real.sqrt (frob (A + B)) ≤ Real.sqrt (frob A) + Real.sqrt (frob B) := by
  have hcs : (Aᵀ * B).trace ^ 2 ≤ frob A * frob B := by
    have := trace_mul_sq_le Aᵀ B
    rwa [transpose_transpose, ← frob_eq_trace_transpose_mul, ← frob_eq_trace_transpose_mul]
      at this
  have hexp : frob (A + B) = frob A + frob B + 2 * (Aᵀ * B).trace := by
    simp only [frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
      Matrix.add_apply]
    rw [Finset.sum_comm (f := fun i j => A j i * B j i), Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hA := frob_nonneg A
  have hB := frob_nonneg B
  have h1 : (Aᵀ * B).trace ≤ Real.sqrt (frob A) * Real.sqrt (frob B) := by
    rw [← Real.sqrt_mul hA]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)
  rw [Real.sqrt_le_left (by positivity)]
  rw [hexp]
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- **The nuclear-norm product inequality**, `‖A B‖_* ≤ ‖A‖_HS ‖B‖_HS`, in dual form: for every
`U` with `U U^T ≤ 1`, `tr(U^T A B)² ≤ ‖A‖_HS² ‖B‖_HS²`. The factors are rectangular: `A` is
`m × k`, `B` is `k × n` and the test matrix `U` is `m × n`. -/
theorem trace_transpose_mul_mul_sq_le [DecidableEq m] {U : Matrix m n ℝ}
    (hU : U * Uᵀ ≤ 1) (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    (Uᵀ * (A * B)).trace ^ 2 ≤ frob A * frob B := by
  have h1 := trace_mul_sq_le (Uᵀ * A) B
  rw [← Matrix.mul_assoc]
  refine h1.trans ?_
  rw [← frob_eq_trace_transpose_mul]
  refine mul_le_mul_of_nonneg_right ?_ (frob_nonneg B)
  have h2 : (Uᵀ * A * (Uᵀ * A)ᵀ).trace = frob (Aᵀ * U) := by
    rw [frob_eq_trace_transpose_mul]
    simp only [transpose_mul, transpose_transpose]
  rw [h2]
  have h3 := frob_mul_le Aᵀ (B := U) (c := 1) (by rwa [one_smul])
  rwa [one_mul, frob_transpose] at h3

theorem le_sqrt_mul_of_sq_le {t κ r : ℝ} (hr : 0 ≤ r) (h : t ^ 2 ≤ κ * r ^ 2) :
    t ≤ Real.sqrt κ * r := by
  have h1 : t ≤ Real.sqrt (κ * r ^ 2) := (le_abs_self _).trans (Real.abs_le_sqrt h)
  rcases le_or_gt 0 κ with hκ | hκ
  · rwa [Real.sqrt_mul hκ, Real.sqrt_sq hr] at h1
  · have : κ * r ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ.le (sq_nonneg _)
    have ht : t ^ 2 ≤ 0 := h.trans this
    have ht0 : t = 0 := by nlinarith [sq_nonneg t]
    rw [ht0, Real.sqrt_eq_zero_of_nonpos hκ.le, zero_mul]

end Frob

/-! ### The trace pairing -/

section Pairing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sign of a real symmetric matrix `M`, by the functional calculus with the convention
`sign 0 = 1`: in an orthonormal eigenbasis it is diagonal with the entry `1` at an eigenvalue
`≥ 0` and `-1` at an eigenvalue `< 0`. (For a matrix that is not symmetric the value is `0`.) -/
noncomputable def signMat (M : Matrix n n ℝ) : Matrix n n ℝ :=
  cfc (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) M

/-- An orthonormal eigenbasis `O` with eigenvalues `δ` of a symmetric matrix, in which its sign
is diagonal. -/
theorem exists_signMat_frame {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    ∃ (O : Matrix n n ℝ) (δ : n → ℝ), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ M = O * diagonal δ * Oᵀ ∧
      signMat M = O * diagonal (fun k => if 0 ≤ δ k then (1 : ℝ) else -1) * Oᵀ := by
  have hstar : star (hM.eigenvectorUnitary : Matrix n n ℝ) =
      (hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨(hM.eigenvectorUnitary : Matrix n n ℝ), hM.eigenvalues, ?_, ?_, ?_, ?_⟩
  · rw [← hstar]; exact Unitary.coe_star_mul_self _
  · rw [← hstar]; exact Unitary.coe_mul_star_self _
  · have := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← hstar]
    simpa using this
  · rw [signMat, hM.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, hstar]
    rfl

/-- The sign of a symmetric matrix is symmetric. -/
theorem signMat_transpose {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (signMat M)ᵀ = signMat M := by
  obtain ⟨O, δ, -, -, -, hS⟩ := exists_signMat_frame hM
  rw [hS]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- The sign of a symmetric matrix squares to the identity (the convention `sign 0 = 1`). -/
theorem signMat_mul_self {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    signMat M * signMat M = 1 := by
  obtain ⟨O, δ, hO1, hO2, -, hS⟩ := exists_signMat_frame hM
  rw [hS]
  calc O * diagonal (fun k => if 0 ≤ δ k then (1 : ℝ) else -1) * Oᵀ *
        (O * diagonal (fun k => if 0 ≤ δ k then (1 : ℝ) else -1) * Oᵀ)
      = O * (diagonal (fun k => if 0 ≤ δ k then (1 : ℝ) else -1) * (Oᵀ * O) *
          diagonal (fun k => if 0 ≤ δ k then (1 : ℝ) else -1)) * Oᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hO1, Matrix.mul_one, diagonal_mul_diagonal]
      have : (fun k => (if 0 ≤ δ k then (1 : ℝ) else -1) * (if 0 ≤ δ k then (1 : ℝ) else -1)) =
          fun _ => (1 : ℝ) := by
        funext k
        split_ifs <;> norm_num
      rw [this, diagonal_one, Matrix.mul_one, hO2]

/-- **The trace pairing.** For positive semidefinite `X`, `Y` and `Σ = signMat (X - Y)`, the
sign of `X - Y`: `tr((X - Y)²) ≤ tr(Σ (X² - Y²))`. -/
theorem trace_sub_mul_sub_le_trace_signMat_mul {X Y : Matrix n n ℝ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) :
    ((X - Y) * (X - Y)).trace ≤ (signMat (X - Y) * (X * X - Y * Y)).trace := by
  obtain ⟨O, δ, hO1, hO2, hΔ, hsign⟩ := exists_signMat_frame (hX.1.sub hY.1)
  rw [hsign]
  set s : n → ℝ := fun k => if 0 ≤ δ k then (1 : ℝ) else -1 with hs
  have hss : ∀ k, s k * s k = 1 := fun k => by
    simp only [hs]
    split_ifs <;> norm_num
  have hsδ : ∀ k, s k * δ k = |δ k| := fun k => by
    simp only [hs]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  set Sg := O * diagonal s * Oᵀ with hSg
  have hSgΔ : Sg * (X - Y) = O * diagonal (fun k => |δ k|) * Oᵀ := by
    rw [hΔ, hSg]
    calc O * diagonal s * Oᵀ * (O * diagonal δ * Oᵀ)
        = O * (diagonal s * (Oᵀ * O) * diagonal δ) * Oᵀ := by simp only [Matrix.mul_assoc]
      _ = O * diagonal (fun k => |δ k|) * Oᵀ := by
        rw [hO1, Matrix.mul_one, diagonal_mul_diagonal]
        simp only [hsδ]
  have hΔSg : (X - Y) * Sg = O * diagonal (fun k => |δ k|) * Oᵀ := by
    rw [hΔ, hSg]
    calc O * diagonal δ * Oᵀ * (O * diagonal s * Oᵀ)
        = O * (diagonal δ * (Oᵀ * O) * diagonal s) * Oᵀ := by simp only [Matrix.mul_assoc]
      _ = O * diagonal (fun k => |δ k|) * Oᵀ := by
        rw [hO1, Matrix.mul_one, diagonal_mul_diagonal]
        simp only [mul_comm (δ _), hsδ]
  -- the diagonal entries in the eigenbasis
  have hXd : ∀ k, 0 ≤ (Oᵀ * X * O) k k := fun k => by
    have := (hX.conjTranspose_mul_mul_same O).diag_nonneg (i := k)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hYd : ∀ k, 0 ≤ (Oᵀ * Y * O) k k := fun k => by
    have := (hY.conjTranspose_mul_mul_same O).diag_nonneg (i := k)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hδd : ∀ k, δ k = (Oᵀ * X * O) k k - (Oᵀ * Y * O) k k := fun k => by
    have h1 : Oᵀ * (X - Y) * O = diagonal δ := by
      rw [hΔ]
      calc Oᵀ * (O * diagonal δ * Oᵀ) * O = (Oᵀ * O) * diagonal δ * (Oᵀ * O) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal δ := by rw [hO1, Matrix.one_mul, Matrix.mul_one]
    have h2 := congrFun (congrFun h1 k) k
    rw [diagonal_apply_eq] at h2
    rw [← h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  have habs : ∀ k, |δ k| ≤ (Oᵀ * (X + Y) * O) k k := fun k => by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hδd k, abs_le]
    constructor <;> linarith [hXd k, hYd k]
  have hpair : (O * diagonal (fun k => |δ k|) * Oᵀ * (X + Y)).trace =
      ∑ k, |δ k| * (Oᵀ * (X + Y) * O) k k := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ]
    simp only [Matrix.trace, Matrix.diag_apply, diagonal_mul]
  have hsq : ((X - Y) * (X - Y)).trace = ∑ k, δ k ^ 2 := by
    have h1 : (X - Y) * (X - Y) = O * diagonal (fun k => δ k ^ 2) * Oᵀ := by
      rw [hΔ]
      calc O * diagonal δ * Oᵀ * (O * diagonal δ * Oᵀ)
          = O * (diagonal δ * (Oᵀ * O) * diagonal δ) * Oᵀ := by simp only [Matrix.mul_assoc]
        _ = O * diagonal (fun k => δ k ^ 2) * Oᵀ := by
          rw [hO1, Matrix.mul_one, diagonal_mul_diagonal]
          simp only [sq]
    rw [h1, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hO1, Matrix.mul_one,
      Matrix.trace_diagonal]
  have hid : (X - Y) * (X + Y) + (X + Y) * (X - Y) = (2 : ℝ) • (X * X - Y * Y) := by
    rw [two_smul]
    noncomm_ring
  have h2 : 2 * (Sg * (X * X - Y * Y)).trace =
      2 * ∑ k, |δ k| * (Oᵀ * (X + Y) * O) k k := by
    have e1 : (Sg * ((2 : ℝ) • (X * X - Y * Y))).trace = 2 * (Sg * (X * X - Y * Y)).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← e1, ← hid, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, hSgΔ, hpair,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hΔSg, hpair]
    ring
  have h3 : ∑ k, δ k ^ 2 ≤ ∑ k, |δ k| * (Oᵀ * (X + Y) * O) k k :=
    Finset.sum_le_sum fun k _ => by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left (habs k) (abs_nonneg _)
  rw [hsq]
  linarith

/-- The trace pairing with an unspecified sign matrix: for positive semidefinite `X`, `Y` there
is a symmetric orthogonal matrix `Σ` with `tr((X - Y)²) ≤ tr(Σ (X² - Y²))`. The witness is
`signMat (X - Y)`; see `trace_sub_mul_sub_le_trace_signMat_mul`. -/
theorem exists_sign_trace_le {X Y : Matrix n n ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ∃ Sg : Matrix n n ℝ, Sgᵀ = Sg ∧ Sg * Sgᵀ = 1 ∧
      ((X - Y) * (X - Y)).trace ≤ (Sg * (X * X - Y * Y)).trace :=
  ⟨signMat (X - Y), signMat_transpose (hX.1.sub hY.1),
    by rw [signMat_transpose (hX.1.sub hY.1), signMat_mul_self (hX.1.sub hY.1)],
    trace_sub_mul_sub_le_trace_signMat_mul hX hY⟩

/-- `M - R M R = 2 (P M P' + P' M P)` for `R = P' - P` and `P + P' = 1`. -/
theorem sub_reflect_mul_mul {P P' : Matrix n n ℝ} (h : P + P' = 1) (M : Matrix n n ℝ) :
    M - (P' - P) * M * (P' - P) = (2 : ℝ) • (P * M * P' + P' * M * P) := by
  have hM : M = (P + P') * M * (P + P') := by rw [h, Matrix.one_mul, Matrix.mul_one]
  nth_rewrite 1 [hM]
  rw [two_smul]
  noncomm_ring

/-- **The off-diagonal block of a square root.** For an orthogonal projection `P` and a positive
semidefinite `S`: if `‖P S² (1 - P)‖_* ≤ c` (in dual form) then
`‖S P‖_HS² - c/2 ≤ ‖P S P‖_HS²`. -/
theorem frob_sub_half_le_frob_compress {P S : Matrix n n ℝ} (hPt : Pᵀ = P) (hP : P * P = P)
    (hS : S.PosSemidef) {c : ℝ}
    (hc : ∀ U : Matrix n n ℝ, U * Uᵀ ≤ 1 → (Uᵀ * (P * (S * S) * (1 - P))).trace ≤ c) :
    frob (S * P) - c / 2 ≤ frob (P * S * P) := by
  have hSt : Sᵀ = S := by
    have := hS.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  set P' := 1 - P with hP'
  have hsum : P + P' = 1 := by rw [hP']; abel
  have hPP' : P * P' = 0 := by rw [hP', Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  have hP'P : P' * P = 0 := by rw [hP', Matrix.sub_mul, Matrix.one_mul, hP, sub_self]
  have hP'P' : P' * P' = P' := by
    rw [hP', Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP, sub_self,
      sub_zero]
  have hP't : P'ᵀ = P' := by rw [hP', transpose_sub, transpose_one, hPt]
  set R := P' - P with hR
  have hRt : Rᵀ = R := by rw [hR, transpose_sub, hP't, hPt]
  have hRR : R * R = 1 := by
    rw [hR]
    simp only [Matrix.sub_mul, Matrix.mul_sub, hP'P', hPP', hP'P, hP]
    rw [sub_zero, zero_sub, sub_neg_eq_add, add_comm, hsum]
  have hY : (R * S * R).PosSemidef := by
    have := hS.conjTranspose_mul_mul_same R
    rwa [conjTranspose_eq_transpose_of_trivial, hRt] at this
  have hD : (S - R * S * R).IsHermitian := hS.1.sub hY.1
  set Sg := signMat (S - R * S * R) with hSg_def
  have hSgt : Sgᵀ = Sg := signMat_transpose hD
  have hSg1 : Sg * Sgᵀ = 1 := by rw [hSgt, hSg_def, signMat_mul_self hD]
  have hpair := trace_sub_mul_sub_le_trace_signMat_mul hS hY
  rw [← hSg_def] at hpair
  have hYY : R * S * R * (R * S * R) = R * (S * S) * R := by
    calc R * S * R * (R * S * R) = R * S * (R * R) * S * R := by simp only [Matrix.mul_assoc]
      _ = R * (S * S) * R := by rw [hRR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have e1 := sub_reflect_mul_mul hsum S
  have e2 := sub_reflect_mul_mul hsum (S * S)
  rw [← hR] at e1 e2
  rw [hYY, e1, e2] at hpair
  -- the left side is `8 ‖P' S P‖²`
  have hL : ((2 : ℝ) • (P * S * P' + P' * S * P) * ((2 : ℝ) • (P * S * P' + P' * S * P))).trace =
      8 * frob (P' * S * P) := by
    have t1 : P * S * P' * (P * S * P') = 0 := by
      calc P * S * P' * (P * S * P') = P * S * (P' * P) * S * P' := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP'P]; simp
    have t2 : P' * S * P * (P' * S * P) = 0 := by
      calc P' * S * P * (P' * S * P) = P' * S * (P * P') * S * P := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPP']; simp
    have t3 : (P * S * P' * (P' * S * P)).trace = frob (P' * S * P) := by
      rw [frob_eq_trace_transpose_mul, transpose_mul, transpose_mul, hPt, hSt, hP't]
      simp only [Matrix.mul_assoc]
    have t4 : (P' * S * P * (P * S * P')).trace = frob (P' * S * P) := by
      rw [Matrix.trace_mul_comm, t3]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, t1, t2, zero_add, add_zero, Matrix.trace_add, t3, t4,
      smul_eq_mul]
    ring
  -- the right side is `4 tr(Σ P S² P')`
  have hRgt : (Sg * ((2 : ℝ) • (P * (S * S) * P' + P' * (S * S) * P))).trace =
      4 * (Sgᵀ * (P * (S * S) * P')).trace := by
    have t5 : (Sg * (P' * (S * S) * P)).trace = (Sg * (P * (S * S) * P')).trace := by
      rw [← Matrix.trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
        hPt, hP't, hSt, hSgt, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, t5, hSgt,
      smul_eq_mul]
    ring
  rw [hL, hRgt] at hpair
  have hcS := hc Sg (by rw [hSg1])
  -- split `‖S P‖²`
  have hsplit : frob (S * P) = frob (P * S * P) + frob (P' * S * P) := by
    rw [frob_eq_trace_transpose_mul (S * P), frob_eq_trace_transpose_mul (P * S * P),
      frob_eq_trace_transpose_mul (P' * S * P), ← Matrix.trace_add]
    congr 1
    have hPl : ∀ M : Matrix n n ℝ, P * (P * M) = P * M := fun M => by
      rw [← Matrix.mul_assoc, hP]
    have hP'l : ∀ M : Matrix n n ℝ, P' * (P' * M) = P' * M := fun M => by
      rw [← Matrix.mul_assoc, hP'P']
    simp only [transpose_mul, hPt, hSt, hP't, Matrix.mul_assoc, hPl, hP'l]
    rw [← Matrix.mul_add, ← Matrix.mul_add, ← Matrix.add_mul, hsum, Matrix.one_mul]
  linarith

end Pairing

/-! ### Block matrices -/

section Block

variable {I J K m n k : Type*}

/-- The matrix with blocks `F i j`, indexed by pairs (position in the block, block). -/
def blk (F : I → J → Matrix m n ℝ) : Matrix (m × I) (n × J) ℝ :=
  of fun p q => F p.2 q.2 p.1 q.1

theorem blk_apply (F : I → J → Matrix m n ℝ) (p : m × I) (q : n × J) :
    blk F p q = F p.2 q.2 p.1 q.1 := rfl

theorem blk_mul [Fintype J] [Fintype n] (F : I → J → Matrix m n ℝ) (G : J → K → Matrix n k ℝ) :
    blk F * blk G = blk fun i l => ∑ j, F i j * G j l := by
  ext ⟨a, i⟩ ⟨b, l⟩
  simp only [mul_apply, blk_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_comm

theorem blk_transpose (F : I → J → Matrix m n ℝ) : (blk F)ᵀ = blk fun j i => (F i j)ᵀ := rfl

theorem frob_blk [Fintype I] [Fintype J] [Fintype m] [Fintype n] (F : I → J → Matrix m n ℝ) :
    frob (blk F) = ∑ i, ∑ j, frob (F i j) := by
  simp only [frob, blk_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  exact Finset.sum_comm

theorem frob_blk_smul [Fintype I] [Fintype J] [Fintype m] [Fintype n] (R : Matrix I J ℝ)
    (M : I → J → Matrix m n ℝ) :
    frob (blk fun i j => R i j • M i j) = ∑ i, ∑ j, R i j ^ 2 * frob (M i j) := by
  rw [frob_blk]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => frob_smul _ _

variable [DecidableEq I]

/-- The block diagonal matrix with diagonal blocks `P i`: Mathlib's `Matrix.blockDiagonal`. -/
abbrev bdiag (P : I → Matrix m n ℝ) : Matrix (m × I) (n × I) ℝ :=
  Matrix.blockDiagonal P

theorem bdiag_eq_blk (P : I → Matrix m n ℝ) :
    bdiag P = blk fun i j => if i = j then P i else 0 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : i = j <;> simp [blk, Matrix.blockDiagonal_apply, h]

theorem bdiag_mul_blk [Fintype I] [Fintype n] (P : I → Matrix m n ℝ)
    (G : I → K → Matrix n k ℝ) : bdiag P * blk G = blk fun i l => P i * G i l := by
  rw [bdiag_eq_blk, blk_mul]
  refine congrArg blk ?_
  funext i l
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
  · intro j _ hj
    simp only [Ne.symm hj, ↓reduceIte, Matrix.zero_mul]
  · simp

theorem blk_mul_bdiag [Fintype I] [Fintype n] (F : J → I → Matrix m n ℝ)
    (Q : I → Matrix n k ℝ) : blk F * bdiag Q = blk fun i l => F i l * Q l := by
  rw [bdiag_eq_blk, blk_mul]
  refine congrArg blk ?_
  funext i l
  rw [Finset.sum_eq_single l]
  · simp only [↓reduceIte]
  · intro j _ hj
    simp only [hj, ↓reduceIte, Matrix.mul_zero]
  · simp

theorem bdiag_mul_bdiag [Fintype I] [Fintype n] (P : I → Matrix m n ℝ) (Q : I → Matrix n k ℝ) :
    bdiag P * bdiag Q = bdiag fun i => P i * Q i :=
  (Matrix.blockDiagonal_mul P Q).symm

theorem bdiag_transpose (P : I → Matrix m n ℝ) : (bdiag P)ᵀ = bdiag fun i => (P i)ᵀ :=
  Matrix.blockDiagonal_transpose P

theorem bdiag_one [DecidableEq m] : bdiag (fun _ : I => (1 : Matrix m m ℝ)) = 1 :=
  Matrix.blockDiagonal_one

theorem bdiag_sub (P Q : I → Matrix m n ℝ) :
    bdiag P - bdiag Q = bdiag fun i => P i - Q i :=
  (Matrix.blockDiagonal_sub P Q).symm

theorem one_sub_bdiag [DecidableEq m] (Q : I → Matrix m m ℝ) :
    1 - bdiag Q = bdiag fun i => 1 - Q i := by
  rw [← bdiag_one, bdiag_sub]

/-- The matrix `R ⊗ 1`: block `(i, j)` is `R i j` times the identity. -/
def bkron [DecidableEq m] (R : Matrix I J ℝ) : Matrix (m × I) (m × J) ℝ :=
  blk fun i j => R i j • (1 : Matrix m m ℝ)

omit [DecidableEq I] in
theorem bkron_mul [DecidableEq m] [Fintype m] [Fintype J] (R : Matrix I J ℝ)
    (R' : Matrix J K ℝ) : (bkron R : Matrix (m × I) (m × J) ℝ) * bkron R' = bkron (R * R') := by
  rw [bkron, bkron, blk_mul, bkron]
  congr 1
  funext i l
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Finset.sum_smul,
    Matrix.mul_apply, mul_comm]

omit [DecidableEq I] in
theorem bkron_transpose [DecidableEq m] (R : Matrix I J ℝ) :
    (bkron R : Matrix (m × I) (m × J) ℝ)ᵀ = bkron Rᵀ := by
  rw [bkron, blk_transpose, bkron]
  congr 1
  funext j i
  rw [transpose_smul, transpose_one, transpose_apply]

theorem bdiag_mul_bkron_mul_bdiag [DecidableEq m] [Fintype m] [Fintype I]
    (P Q : I → Matrix m m ℝ) (R : Matrix I I ℝ) :
    bdiag P * bkron R * bdiag Q = blk fun i x => R i x • (P i * Q x) := by
  rw [bkron, bdiag_mul_blk, blk_mul_bdiag]
  congr 1
  funext i x
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

end Block

/-! ### The overlap estimate -/

section Overlap

variable {X ι mid : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype mid]

omit [Fintype X] [DecidableEq X] [Fintype mid] in
/-- `tr(P (1 - Q)) ≤ c tr P` for orthogonal projections with `(1 - Q) P (1 - Q) ≤ c`, that is
`‖P (1 - Q)‖_op² ≤ c`. -/
theorem trace_proj_mul_one_sub_le {P Q : Matrix ι ι ℝ} (hPt : Pᵀ = P) (hP : P * P = P)
    (hQt : Qᵀ = Q) (hQ : Q * Q = Q) {c : ℝ} (hc : 0 ≤ c)
    (h : (1 - Q) * P * (1 - Q) ≤ c • (1 : Matrix ι ι ℝ)) :
    (P * (1 - Q)).trace ≤ c * P.trace := by
  have hQ' : (1 - Q) * (1 - Q) = 1 - Q := by
    simp [sub_mul, mul_sub, hQ]
  have hQ't : (1 - Q)ᵀ = 1 - Q := by rw [transpose_sub, transpose_one, hQt]
  have h1 : (c • (1 : Matrix ι ι ℝ) - (P * (1 - Q))ᵀ * (P * (1 - Q))).PosSemidef := by
    have e : (P * (1 - Q))ᵀ * (P * (1 - Q)) = (1 - Q) * P * (1 - Q) := by
      rw [transpose_mul, hQ't, hPt]
      calc (1 - Q) * P * (P * (1 - Q)) = (1 - Q) * (P * P) * (1 - Q) := by
            simp only [Matrix.mul_assoc]
        _ = (1 - Q) * P * (1 - Q) := by rw [hP]
    rw [e]
    exact Matrix.le_iff.1 h
  have h2 := posSemidef_smul_one_sub_mul_transpose hc h1
  have e2 : P * (1 - Q) * (P * (1 - Q))ᵀ = P * (1 - Q) * P := by
    rw [transpose_mul, hQ't, hPt]
    calc P * (1 - Q) * ((1 - Q) * P) = P * ((1 - Q) * (1 - Q)) * P := by
          simp only [Matrix.mul_assoc]
      _ = P * (1 - Q) * P := by rw [hQ']
  rw [e2] at h2
  have h3 := trace_mul_nonneg_of_posSemidef (proj_posSemidef hPt hP) h2
  have e3 : (P * (P * (1 - Q) * P)).trace = (P * (1 - Q)).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP]
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul, e3] at h3
  linarith

omit [Fintype X] [DecidableEq X] [Fintype mid] in
/-- `‖Q - P‖_HS² = tr Q - tr P + 2 tr(P (1 - Q))` for orthogonal projections. -/
theorem frob_proj_sub {P Q : Matrix ι ι ℝ} (hPt : Pᵀ = P) (hP : P * P = P)
    (hQt : Qᵀ = Q) (hQ : Q * Q = Q) :
    frob (Q - P) = Q.trace - P.trace + 2 * (P * (1 - Q)).trace := by
  rw [frob_eq_trace_transpose_mul, transpose_sub, hPt, hQt]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hP, hQ]
  rw [Matrix.trace_mul_comm Q P]
  ring

/-- **Overlap of projections at two levels, abstract form.** Let `R` be a positive semidefinite
`X × X` matrix and `μ` the diagonal of `R²`. Let `P i`, `Q i` be orthogonal projections of `ℝ^ι`
with `(1 - Q i) P i (1 - Q i) ≤ 1/64` and `∑ μ_i tr Q_i ≤ 2 r`, where `r = ∑ μ_i tr P_i`.
Suppose the blocks `(R²)_{ix} P_i (1 - Q_x)` factor as `F_i G_x` through a common space, with
`(∑ ‖F_i‖_HS²) (∑ ‖G_x‖_HS²) ≤ (6/64) r²` (the block estimate). Then
`∑_{ix} R_{ix}² tr(P_i Q_x) ≥ r / 5`. -/
theorem overlap_ge_of_factor {μ : X → ℝ} {R : Matrix X X ℝ} (hR : R.PosSemidef)
    (hRμ : ∀ i, (R * R) i i = μ i) {P Q : X → Matrix ι ι ℝ} (hPt : ∀ i, (P i)ᵀ = P i)
    (hP : ∀ i, P i * P i = P i) (hQt : ∀ i, (Q i)ᵀ = Q i) (hQ : ∀ i, Q i * Q i = Q i)
    (hPQ : ∀ i, (1 - Q i) * P i * (1 - Q i) ≤ (1 / 64 : ℝ) • (1 : Matrix ι ι ℝ))
    (hr : ∑ i, μ i * (Q i).trace ≤ 2 * ∑ i, μ i * (P i).trace)
    {F : X → Matrix ι mid ℝ} {G : X → Matrix mid ι ℝ}
    (hfac : ∀ i x, (R * R) i x • (P i * (1 - Q x)) = F i * G x)
    (hFG : (∑ i, frob (F i)) * ∑ x, frob (G x) ≤ 6 / 64 * (∑ i, μ i * (P i).trace) ^ 2) :
    (∑ i, μ i * (P i).trace) / 5 ≤ ∑ i, ∑ x, R i x ^ 2 * (P i * Q x).trace := by
  set r := ∑ i, μ i * (P i).trace with hr_def
  have hRt : Rᵀ = R := by
    have := hR.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hRs : ∀ i x, R x i = R i x := fun i x => congrFun (congrFun hRt i) x
  have hrow : ∀ i, ∑ x, R i x ^ 2 = μ i := fun i => by
    rw [← hRμ i, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [hRs i x, sq]
  have hcol : ∀ x, ∑ i, R i x ^ 2 = μ x := fun x => by
    rw [← hrow x]
    exact Finset.sum_congr rfl fun i _ => by rw [hRs]
  have hμ : ∀ i, 0 ≤ μ i := fun i => by
    rw [← hrow i]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htr : ∀ i, 0 ≤ (P i).trace := fun i => by
    rw [← frob_of_proj (hPt i) (hP i)]
    exact frob_nonneg _
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (htr i)
  -- the block matrices
  set Ph : Matrix (ι × X) (ι × X) ℝ := bdiag P with hPh_def
  set Qh : Matrix (ι × X) (ι × X) ℝ := bdiag Q with hQh_def
  set Sh : Matrix (ι × X) (ι × X) ℝ := bkron R with hSh_def
  have hPht : Phᵀ = Ph := by
    rw [hPh_def, bdiag_transpose]
    simp only [hPt]
  have hPhP : Ph * Ph = Ph := by
    rw [hPh_def, bdiag_mul_bdiag]
    simp only [hP]
  have hSht : Shᵀ = Sh := by rw [hSh_def, bkron_transpose, hRt]
  have hShS : Sh * Sh = bkron (R * R) := by rw [hSh_def, bkron_mul]
  have hSh : Sh.PosSemidef := by
    have hR0 := Matrix.nonneg_iff_posSemidef.2 hR
    have hsq := CFC.sqrt_mul_sqrt_self R hR0
    have hst : (CFC.sqrt R)ᵀ = CFC.sqrt R := by
      have h := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg R)).1
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    have : Sh = (bkron (CFC.sqrt R) : Matrix (ι × X) (ι × X) ℝ)ᴴ * bkron (CFC.sqrt R) := by
      rw [conjTranspose_eq_transpose_of_trivial, bkron_transpose, hst, bkron_mul, hsq]
    rw [this]
    exact posSemidef_conjTranspose_mul_self _
  have h1Q : 1 - Qh = bdiag fun x => 1 - Q x := one_sub_bdiag Q
  -- `‖S P‖² = ‖P S‖² = r`
  have hSP : frob (Sh * Ph) = r := by
    have e : Sh * Ph = blk fun i x => R i x • ((1 : Matrix ι ι ℝ) * P x) := by
      rw [← bdiag_mul_bkron_mul_bdiag, bdiag_one, Matrix.one_mul]
    rw [e, frob_blk_smul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, hcol, Matrix.one_mul, frob_of_proj (hPt x) (hP x)]
  have hPS : frob (Ph * Sh) = r := by
    rw [← hSP, ← frob_transpose (Sh * Ph), transpose_mul, hPht, hSht]
  -- the cross term
  have hcross : ∀ U : Matrix (ι × X) (ι × X) ℝ, U * Uᵀ ≤ 1 →
      (Uᵀ * (Ph * (Sh * Sh) * (1 - Qh))).trace ≤ Real.sqrt (6 / 64) * r := by
    intro U hU
    have e : Ph * (Sh * Sh) * (1 - Qh) =
        blk (fun i (_ : Unit) => F i) * blk (fun (_ : Unit) x => G x) := by
      rw [hShS, h1Q, bdiag_mul_bkron_mul_bdiag, blk_mul]
      refine congrArg blk ?_
      funext i x
      rw [Finset.univ_unique, Finset.sum_singleton, hfac]
    rw [e]
    refine le_sqrt_mul_of_sq_le hr0 ((trace_transpose_mul_mul_sq_le hU _ _).trans ?_)
    rw [frob_blk, frob_blk]
    simpa using hFG
  -- the correction term
  have hdiff : ∑ x, μ x * frob (Q x - P x) ≤ 33 / 32 * r := by
    have h1 : ∀ x, μ x * frob (Q x - P x) ≤
        μ x * (Q x).trace - μ x * (P x).trace + 1 / 32 * (μ x * (P x).trace) := fun x => by
      have h2 := trace_proj_mul_one_sub_le (hPt x) (hP x) (hQt x) (hQ x) (by norm_num) (hPQ x)
      rw [frob_proj_sub (hPt x) (hP x) (hQt x) (hQ x)]
      nlinarith [hμ x]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hcorr : ∀ U : Matrix (ι × X) (ι × X) ℝ, U * Uᵀ ≤ 1 →
      (Uᵀ * (Ph * (Sh * Sh) * (Qh - Ph))).trace ≤ Real.sqrt (33 / 32) * r := by
    intro U hU
    have e : Ph * (Sh * Sh) * (Qh - Ph) = Ph * Sh * (Sh * (Qh - Ph)) := by
      simp only [Matrix.mul_assoc]
    have e2 : Sh * (Qh - Ph) = blk fun i x => R i x • ((1 : Matrix ι ι ℝ) * (Q x - P x)) := by
      rw [← bdiag_mul_bkron_mul_bdiag, bdiag_one, Matrix.one_mul, hQh_def, hPh_def, bdiag_sub]
    have h2 : frob (Sh * (Qh - Ph)) ≤ 33 / 32 * r := by
      rw [e2, frob_blk_smul, Finset.sum_comm]
      refine le_trans (le_of_eq ?_) hdiff
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, hcol, Matrix.one_mul]
    rw [e]
    refine le_sqrt_mul_of_sq_le hr0 ((trace_transpose_mul_mul_sq_le hU _ _).trans ?_)
    rw [hPS]
    nlinarith
  -- the off-diagonal part of `T = S²`
  have hc : ∀ U : Matrix (ι × X) (ι × X) ℝ, U * Uᵀ ≤ 1 →
      (Uᵀ * (Ph * (Sh * Sh) * (1 - Ph))).trace ≤
        (Real.sqrt (6 / 64) + Real.sqrt (33 / 32)) * r := by
    intro U hU
    have e : Ph * (Sh * Sh) * (1 - Ph) =
        Ph * (Sh * Sh) * (1 - Qh) + Ph * (Sh * Sh) * (Qh - Ph) := by
      have : (1 - Qh) + (Qh - Ph) = 1 - Ph := by abel
      rw [← Matrix.mul_add, this]
    rw [e, Matrix.mul_add, Matrix.trace_add, add_mul]
    exact add_le_add (hcross U hU) (hcorr U hU)
  have h3 := frob_sub_half_le_frob_compress hPht hPhP hSh hc
  rw [hSP] at h3
  have hs1 : Real.sqrt (6 / 64) ≤ 307 / 1000 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hs2 : Real.sqrt (33 / 32) ≤ 1016 / 1000 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hcompress : r / 3 ≤ frob (Ph * Sh * Ph) := by nlinarith
  -- compare the two levels
  have hsplit : Ph * Sh * Ph = Ph * Sh * Qh * Ph + Ph * Sh * (1 - Qh) * Ph := by
    have : Qh + (1 - Qh) = 1 := by abel
    rw [← Matrix.add_mul, ← Matrix.mul_add, this, Matrix.mul_one]
  have hmain : frob (Ph * Sh * Qh) = ∑ i, ∑ x, R i x ^ 2 * (P i * Q x).trace := by
    rw [hPh_def, hQh_def, hSh_def, bdiag_mul_bkron_mul_bdiag, frob_blk_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [frob_eq_trace_mul_transpose, transpose_mul, hPt, hQt,
      show P i * Q x * (Q x * P i) = P i * (Q x * Q x) * P i by simp only [Matrix.mul_assoc],
      hQ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP]
  have hfirst : frob (Ph * Sh * Qh * Ph) ≤ ∑ i, ∑ x, R i x ^ 2 * (P i * Q x).trace := by
    rw [← hmain]
    exact frob_mul_proj_le _ hPht hPhP
  have hsecond : frob (Ph * Sh * (1 - Qh) * Ph) ≤ r / 64 := by
    have e : Ph * Sh * (1 - Qh) * Ph = blk fun i x => R i x • (P i * ((1 - Q x) * P x)) := by
      rw [h1Q, Matrix.mul_assoc, hPh_def, bdiag_mul_bdiag, hSh_def, bdiag_mul_bkron_mul_bdiag]
    rw [e, frob_blk_smul, hr_def, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ∀ x, R i x ^ 2 * frob (P i * ((1 - Q x) * P x)) ≤
        R i x ^ 2 * (1 / 64 * (P i).trace) := fun x => by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← frob_of_proj (hPt i) (hP i)]
      refine frob_mul_le (P i) ?_
      rw [transpose_mul, hPt, transpose_sub, transpose_one, hQt,
        show (1 - Q x) * P x * (P x * (1 - Q x)) = (1 - Q x) * (P x * P x) * (1 - Q x) by
          simp only [Matrix.mul_assoc], hP]
      exact hPQ x
    refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, hrow]
    ring
  have htri := sqrt_frob_add_le (Ph * Sh * Qh * Ph) (Ph * Sh * (1 - Qh) * Ph)
  rw [← hsplit] at htri
  set T := ∑ i, ∑ x, R i x ^ 2 * (P i * Q x).trace with hT
  have hT0 : 0 ≤ T := by
    rw [← hmain]
    exact frob_nonneg _
  have hu : Real.sqrt (r / 3) ≤ Real.sqrt T + Real.sqrt (r / 64) :=
    (Real.sqrt_le_sqrt hcompress).trans
      (htri.trans (add_le_add (Real.sqrt_le_sqrt hfirst) (Real.sqrt_le_sqrt hsecond)))
  have hu2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r / 3)
  have hw2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r / 64)
  have hg2 := Real.sq_sqrt hT0
  have huw : Real.sqrt (r / 3) * Real.sqrt (r / 64) ≤ 29 / 400 * r := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg r]⟩
  have hgw : Real.sqrt (r / 64) ≤ Real.sqrt (r / 3) :=
    Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg T, Real.sqrt_nonneg (r / 3), Real.sqrt_nonneg (r / 64)]

end Overlap

/-! ### Spectral projections -/

section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem conjDiag_mul {O : Matrix ι ι ℝ} (hO1 : Oᵀ * O = 1) (w w' : ι → ℝ) :
    O * diagonal w * Oᵀ * (O * diagonal w' * Oᵀ) = O * diagonal (fun k => w k * w' k) * Oᵀ := by
  calc O * diagonal w * Oᵀ * (O * diagonal w' * Oᵀ)
      = O * (diagonal w * (Oᵀ * O) * diagonal w') * Oᵀ := by simp only [Matrix.mul_assoc]
    _ = O * diagonal (fun k => w k * w' k) * Oᵀ := by
      rw [hO1, Matrix.mul_one, diagonal_mul_diagonal]

theorem conjDiag_one {O : Matrix ι ι ℝ} (hO2 : O * Oᵀ = 1) :
    O * diagonal (fun _ => (1 : ℝ)) * Oᵀ = 1 := by
  rw [diagonal_one, Matrix.mul_one, hO2]

theorem conjDiag_sub (O : Matrix ι ι ℝ) (w w' : ι → ℝ) :
    O * diagonal w * Oᵀ - O * diagonal w' * Oᵀ = O * diagonal (fun k => w k - w' k) * Oᵀ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

theorem smul_conjDiag (O : Matrix ι ι ℝ) (c : ℝ) (w : ι → ℝ) :
    c • (O * diagonal w * Oᵀ) = O * diagonal (fun k => c * w k) * Oᵀ := by
  have : diagonal (fun k => c * w k) = c • diagonal w := by
    rw [← diagonal_smul]
    rfl
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

theorem trace_conjDiag {O : Matrix ι ι ℝ} (hO1 : Oᵀ * O = 1) (w : ι → ℝ) :
    (O * diagonal w * Oᵀ).trace = ∑ k, w k := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hO1, Matrix.mul_one,
    Matrix.trace_diagonal]

theorem conjDiag_transpose (O : Matrix ι ι ℝ) (w : ι → ℝ) :
    (O * diagonal w * Oᵀ)ᵀ = O * diagonal w * Oᵀ := by
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

theorem conjDiag_posSemidef (O : Matrix ι ι ℝ) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) :
    (O * diagonal w * Oᵀ).PosSemidef := by
  have := (posSemidef_diagonal_iff.2 hw).mul_mul_conjTranspose_same O
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- The spectral projection of a real symmetric matrix `M` for the eigenvalues at least `c`,
by the functional calculus. (For a matrix that is not symmetric the value is `0`.) -/
noncomputable def specProj (M : Matrix ι ι ℝ) (c : ℝ) : Matrix ι ι ℝ :=
  cfc (fun x : ℝ => if c ≤ x then (1 : ℝ) else 0) M

/-- An orthonormal eigenbasis `O` with eigenvalues `d ≥ 0` of a positive semidefinite matrix, in
which every spectral projection is diagonal. -/
theorem exists_specProj_frame {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ∃ (O : Matrix ι ι ℝ) (d : ι → ℝ), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ (∀ k, 0 ≤ d k) ∧
      M = O * diagonal d * Oᵀ ∧
      ∀ c : ℝ, specProj M c = O * diagonal (fun k => if c ≤ d k then (1 : ℝ) else 0) * Oᵀ := by
  have hstar : star (hM.1.eigenvectorUnitary : Matrix ι ι ℝ) =
      (hM.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨(hM.1.eigenvectorUnitary : Matrix ι ι ℝ), hM.1.eigenvalues, ?_, ?_,
    hM.eigenvalues_nonneg, ?_, fun c => ?_⟩
  · rw [← hstar]; exact Unitary.coe_star_mul_self _
  · rw [← hstar]; exact Unitary.coe_mul_star_self _
  · have := hM.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← hstar]
    simpa using this
  · rw [specProj, hM.1.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, hstar]
    rfl

theorem specProj_transpose {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (c : ℝ) :
    (specProj M c)ᵀ = specProj M c := by
  obtain ⟨O, d, -, -, -, -, hP⟩ := exists_specProj_frame hM
  rw [hP, conjDiag_transpose]

theorem specProj_mul_self {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (c : ℝ) :
    specProj M c * specProj M c = specProj M c := by
  obtain ⟨O, d, hO1, -, -, -, hP⟩ := exists_specProj_frame hM
  rw [hP, conjDiag_mul hO1]
  congr 3
  funext k
  split_ifs <;> norm_num

theorem trace_specProj_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (c : ℝ) :
    0 ≤ (specProj M c).trace := by
  rw [← frob_of_proj (specProj_transpose hM c) (specProj_mul_self hM c)]
  exact frob_nonneg _

theorem trace_specProj_le_card {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (c : ℝ) :
    (specProj M c).trace ≤ Fintype.card ι := by
  obtain ⟨O, d, hO1, -, -, -, hP⟩ := exists_specProj_frame hM
  rw [hP, trace_conjDiag hO1]
  calc ∑ k, (if c ≤ d k then (1 : ℝ) else 0) ≤ ∑ _k : ι, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => by split_ifs <;> norm_num
    _ = Fintype.card ι := by simp

/-- `c P ≤ M` for the spectral projection `P` of `M ⪰ 0` for the eigenvalues at least `c`. -/
theorem smul_specProj_le {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (c : ℝ) :
    c • specProj M c ≤ M := by
  obtain ⟨O, d, -, -, hd, hMd, hP⟩ := exists_specProj_frame hM
  rw [Matrix.le_iff, hP]
  nth_rewrite 1 [hMd]
  rw [smul_conjDiag, conjDiag_sub]
  refine conjDiag_posSemidef O fun k => ?_
  split_ifs with h
  · linarith
  · linarith [hd k]

/-- `(1 - P) M (1 - P) ≤ c` for the spectral projection `P` of `M ⪰ 0` for the eigenvalues at
least `c ≥ 0`. -/
theorem compress_one_sub_specProj_le {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) :
    (1 - specProj M c) * M * (1 - specProj M c) ≤ c • (1 : Matrix ι ι ℝ) := by
  obtain ⟨O, d, hO1, hO2, hd, hMd, hP⟩ := exists_specProj_frame hM
  rw [Matrix.le_iff, hP]
  nth_rewrite 1 [hMd]
  rw [← conjDiag_one hO2, conjDiag_sub, conjDiag_mul hO1, conjDiag_mul hO1, smul_conjDiag,
    conjDiag_sub]
  refine conjDiag_posSemidef O fun k => ?_
  split_ifs with h
  · linarith
  · nlinarith [hd k, not_le.1 h]

/-- The partial inverse on the spectral subspace: for `c > 0` there is `H` with `H B = P`, the
spectral projection of `B^T B` for the eigenvalues at least `c`, and `‖H‖_HS² ≤ tr P / c`. -/
theorem exists_mul_eq_specProj {m : Type*} [Fintype m] (B : Matrix m ι ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ H : Matrix ι m ℝ, H * B = specProj (Bᵀ * B) c ∧
      frob H ≤ (specProj (Bᵀ * B) c).trace / c := by
  have hM : (Bᵀ * B).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self B
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨O, d, hO1, hO2, hd, hMd, hP⟩ := exists_specProj_frame hM
  set e : ι → ℝ := fun k => if c ≤ d k then (1 : ℝ) else 0 with he
  set N := O * diagonal (fun k => if c ≤ d k then (d k)⁻¹ else 0) * Oᵀ with hN
  have hNM : N * (Bᵀ * B) = O * diagonal e * Oᵀ := by
    rw [hMd, hN, conjDiag_mul hO1]
    congr 3
    funext k
    simp only [he]
    split_ifs with h
    · exact inv_mul_cancel₀ (hc.trans_le h).ne'
    · simp
  refine ⟨N * Bᵀ, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hNM, hP]
  · have h1 : frob (N * Bᵀ) = (N * (Bᵀ * B) * N).trace := by
      rw [frob_eq_trace_mul_transpose, transpose_mul, transpose_transpose, hN, conjDiag_transpose]
      simp only [Matrix.mul_assoc]
    rw [h1, hNM, hN, conjDiag_mul hO1, trace_conjDiag hO1, hP, trace_conjDiag hO1,
      Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [he]
    split_ifs with h
    · rw [one_mul, one_div]
      exact inv_anti₀ hc h
    · simp

end Spectral

/-! ### Two scales of the interpolation maps -/

section Scales

variable {X ι κ E : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E]

/-- `B^* B` for `B = J_{i,a} U`. -/
noncomputable def levelGram (a : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) (i : X) :
    Matrix κ κ ℝ :=
  (interp a z S i * U)ᵀ * (interp a z S i * U)

/-- The right singular projection of `B = J_{i,a} U` for the singular values at least `lam`, for
`0 ≤ lam`: the spectral projection of `B^* B` for the eigenvalues at least `lam²`. (The definition
squares `lam`, so for any real `lam` the cutoff for the singular values is `|lam|`.) -/
noncomputable def levelProj (a : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) (lam : ℝ)
    (i : X) : Matrix κ κ ℝ :=
  specProj (levelGram a z S U i) (lam ^ 2)

omit [DecidableEq κ] in
theorem levelGram_posSemidef (a : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) (i : X) :
    (levelGram a z S U i).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self (interp a z S i * U)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- The kernel `K_{ix} = √(μ_i μ_x) g_c(z_i, z_x)`. -/
noncomputable def couplingKernel (μ : X → ℝ) (c : ℝ) (z : X → E) : Matrix X X ℝ :=
  of fun i x => Real.sqrt (μ i) * Real.sqrt (μ x) * gaussKernel c (z i) (z x)

/-- The coupling `π_{ix} = ((K^{1/2})_{ix})²`. -/
noncomputable def coupling (μ : X → ℝ) (c : ℝ) (z : X → E) (i x : X) : ℝ :=
  CFC.sqrt (couplingKernel μ c z) i x ^ 2

theorem coupling_nonneg (μ : X → ℝ) (c : ℝ) (z : X → E) (i x : X) : 0 ≤ coupling μ c z i x :=
  sq_nonneg _

variable [InnerProductSpace ℝ E]

omit [DecidableEq X] in
theorem couplingKernel_nonneg (μ : X → ℝ) {c : ℝ} (hc : 0 ≤ c) (z : X → E) :
    0 ≤ couplingKernel μ c z := by
  have : couplingKernel μ c z =
      vecMulVec (fun i => Real.sqrt (μ i)) (fun i => Real.sqrt (μ i)) ⊙ gaussGram c z := by
    ext i x
    simp [couplingKernel, hadamard_apply, vecMulVec_apply, gaussGram_apply]
  rw [this]
  exact hadamard_nonneg (vecMulVec_self_nonneg _) (gaussGram_nonneg hc z)

omit [InnerProductSpace ℝ E] in
theorem sqrt_couplingKernel_transpose (μ : X → ℝ) (c : ℝ) (z : X → E) :
    (CFC.sqrt (couplingKernel μ c z))ᵀ = CFC.sqrt (couplingKernel μ c z) := by
  have h := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (couplingKernel μ c z))).1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

theorem sqrt_couplingKernel_mul_self_diag {μ : X → ℝ} (hμ : ∀ i, 0 ≤ μ i) {c : ℝ} (hc : 0 ≤ c)
    (z : X → E) (i : X) :
    (CFC.sqrt (couplingKernel μ c z) * CFC.sqrt (couplingKernel μ c z)) i i = μ i := by
  rw [CFC.sqrt_mul_sqrt_self _ (couplingKernel_nonneg μ hc z)]
  simp [couplingKernel, gaussKernel_self, Real.mul_self_sqrt (hμ i)]

/-- **The first marginal of the coupling is `μ`.** -/
theorem sum_coupling_right {μ : X → ℝ} (hμ : ∀ i, 0 ≤ μ i) {c : ℝ} (hc : 0 ≤ c) (z : X → E)
    (i : X) : ∑ x, coupling μ c z i x = μ i := by
  rw [← sqrt_couplingKernel_mul_self_diag hμ hc z i, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := congrFun (congrFun (sqrt_couplingKernel_transpose μ c z) i) x
  rw [transpose_apply] at this
  rw [coupling, sq, this]

/-- **The second marginal of the coupling is `μ`.** -/
theorem sum_coupling_left {μ : X → ℝ} (hμ : ∀ i, 0 ≤ μ i) {c : ℝ} (hc : 0 ≤ c) (z : X → E)
    (x : X) : ∑ i, coupling μ c z i x = μ x := by
  rw [← sum_coupling_right hμ hc z x]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrFun (congrFun (sqrt_couplingKernel_transpose μ c z) i) x
  rw [transpose_apply] at this
  rw [coupling, coupling, this]

/-- **Overlap of the row projections at two scales.** Let `a > b > 0`, `c = ab/(a - b)`,
`lam > 0`, `μ ≥ 0`, and let `P_i`, `Q_i` be the right singular projections of `J_{i,a} U` for the
singular values at least `lam` and of `J_{i,b} U` for the singular values at least `lam/8`. Put
`r = ∑ μ_i tr P_i`. If `∑ μ_i tr Q_i ≤ 2 r` and the tail of the second level satisfies
`∑ μ_x tr((1 - Q_x) B_x^* B_x (1 - Q_x)) ≤ 6 (lam/8)² r` with `B_x = J_{x,b} U` (the left side is
`∑ μ_x ‖B_x (1 - Q_x)‖_HS²`), then `∑_{ix} π_{ix} tr(P_i Q_x) ≥ r/5` for the coupling
`π = coupling μ c z`. -/
theorem levelProj_overlap_ge {z : X → E} (hz : Function.Injective z) (S : Matrix X ι ℝ)
    (U : Matrix ι κ ℝ) {a b : ℝ} (hb : 0 < b) (hab : b < a) {μ : X → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {lam : ℝ} (hlam : 0 < lam)
    (hr : ∑ i, μ i * (levelProj b z S U (lam / 8) i).trace ≤
      2 * ∑ i, μ i * (levelProj a z S U lam i).trace)
    (htail : ∑ x, μ x * ((1 - levelProj b z S U (lam / 8) x) * levelGram b z S U x *
        (1 - levelProj b z S U (lam / 8) x)).trace ≤
      6 * (lam / 8) ^ 2 * ∑ i, μ i * (levelProj a z S U lam i).trace) :
    (∑ i, μ i * (levelProj a z S U lam i).trace) / 5 ≤
      ∑ i, ∑ x, coupling μ (a * b / (a - b)) z i x *
        (levelProj a z S U lam i * levelProj b z S U (lam / 8) x).trace := by
  have hc : 0 ≤ a * b / (a - b) :=
    div_nonneg (mul_nonneg (hb.trans hab).le hb.le) (sub_pos.2 hab).le
  set P := levelProj a z S U lam with hPdef
  set Q := levelProj b z S U (lam / 8) with hQdef
  set r := ∑ i, μ i * (P i).trace with hr_def
  have hMa := levelGram_posSemidef a z S U
  have hMb := levelGram_posSemidef b z S U
  have hPt : ∀ i, (P i)ᵀ = P i := fun i => specProj_transpose (hMa i) _
  have hPP : ∀ i, P i * P i = P i := fun i => specProj_mul_self (hMa i) _
  have hQt : ∀ i, (Q i)ᵀ = Q i := fun i => specProj_transpose (hMb i) _
  have hQQ : ∀ i, Q i * Q i = Q i := fun i => specProj_mul_self (hMb i) _
  have hQ't : ∀ i, (1 - Q i)ᵀ = 1 - Q i := fun i => by
    rw [transpose_sub, transpose_one, hQt]
  have hr0 : 0 ≤ r :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (trace_specProj_nonneg (hMa i) _)
  -- the operator norm of `P_i (1 - Q_i)`
  have hPQ : ∀ i, (1 - Q i) * P i * (1 - Q i) ≤ (1 / 64 : ℝ) • (1 : Matrix κ κ ℝ) := by
    intro i
    have h1 : lam ^ 2 • P i ≤ levelGram b z S U i :=
      (smul_specProj_le (hMa i) _).trans (interp_mul_gram_antitone hb hab hz S U i)
    have h2 := star_left_conjugate_le_conjugate h1 (1 - Q i)
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hQ't] at h2
    have h3 := h2.trans (compress_one_sub_specProj_le (hMb i) (sq_nonneg (lam / 8)))
    have h4 := smul_le_smul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (lam ^ 2)⁻¹)
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul] at h4
    have e1 : (lam ^ 2)⁻¹ * lam ^ 2 = 1 := by field_simp
    have e2 : (lam ^ 2)⁻¹ * (lam / 8) ^ 2 = 1 / 64 := by
      field_simp
      norm_num
    rwa [e1, e2, one_smul] at h4
  -- the factors
  choose H hHB hHf using fun i =>
    exists_mul_eq_specProj (interp a z S i * U) (sq_pos_of_pos hlam)
  refine overlap_ge_of_factor (μ := μ) (R := CFC.sqrt (couplingKernel μ (a * b / (a - b)) z))
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _))
    (sqrt_couplingKernel_mul_self_diag hμ hc z) hPt hPP hQt hQQ hPQ hr
    (F := fun i => Real.sqrt (μ i) • (H i * factorA a b z i))
    (G := fun x => Real.sqrt (μ x) • (factorV a b z x * (interp b z S x * U * (1 - Q x))))
    (fun i x => ?_) ?_
  · rw [CFC.sqrt_mul_sqrt_self _ (couplingKernel_nonneg μ hc z)]
    have hf := smul_interp_mul_eq_factor hb hab hz S U i x
    have hP' : P i = H i * (interp a z S i * U) := (hHB i).symm
    calc couplingKernel μ (a * b / (a - b)) z i x • (P i * (1 - Q x))
        = (Real.sqrt (μ i) * Real.sqrt (μ x)) • (H i *
            (gaussKernel (a * b / (a - b)) (z i) (z x) • (interp a z S i * U)) * (1 - Q x)) := by
          rw [hP']
          simp only [couplingKernel, of_apply, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      _ = Real.sqrt (μ i) • (H i * factorA a b z i) *
            Real.sqrt (μ x) • (factorV a b z x * (interp b z S x * U * (1 - Q x))) := by
          rw [hf]
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
            mul_comm (Real.sqrt (μ x))]
  · have hF : ∑ i, frob (Real.sqrt (μ i) • (H i * factorA a b z i)) ≤ r / lam ^ 2 := by
      rw [hr_def, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [frob_smul, Real.sq_sqrt (hμ i),
        frob_mul_of_mul_transpose _ (factorA_mul_transpose_self hb hab hz i), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hHf i) (hμ i)
    have hG : ∑ x, frob (Real.sqrt (μ x) •
        (factorV a b z x * (interp b z S x * U * (1 - Q x)))) ≤ 6 * (lam / 8) ^ 2 * r := by
      refine le_trans (le_of_eq ?_) htail
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [frob_smul, Real.sq_sqrt (hμ x),
        frob_mul_of_transpose_mul _ (factorV_transpose_mul_self hab z x),
        frob_eq_trace_transpose_mul, transpose_mul, hQ't, levelGram]
      simp only [Matrix.mul_assoc]
    have hF0 : 0 ≤ ∑ i, frob (Real.sqrt (μ i) • (H i * factorA a b z i)) :=
      Finset.sum_nonneg fun _ _ => frob_nonneg _
    have hG0 : 0 ≤ ∑ x, frob (Real.sqrt (μ x) •
        (factorV a b z x * (interp b z S x * U * (1 - Q x)))) :=
      Finset.sum_nonneg fun _ _ => frob_nonneg _
    calc _ ≤ r / lam ^ 2 * (6 * (lam / 8) ^ 2 * r) :=
          mul_le_mul hF hG hG0 (by positivity)
      _ = 6 / 64 * r ^ 2 := by
          field_simp
          ring

end Scales

end CommunicationComplexity.CubeRootRank
