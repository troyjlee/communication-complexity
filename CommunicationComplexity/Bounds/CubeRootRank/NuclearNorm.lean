import CommunicationComplexity.Bounds.CubeRootRank.SingularCoordinates
import Mathlib.Algebra.Order.Chebyshev

/-!
# The nuclear norm and the polar factor of a real matrix

Song–Zhang's Lemma "Simultaneous tensor estimates for row or column differences" is stated
with the nuclear norm `‖B‖_*` of a rectangular real matrix, and its proof uses the polar
decomposition `B = R (B^T B)^{1/2}`. This file defines the nuclear norm and proves what the
proof needs of the polar factor.

## Results

* `nuclearNorm B` is the sum of the square roots of the eigenvalues of `B^T B` (the sum of the
  singular values of `B`), for a real matrix `B` with finitely many rows and columns.
* `exists_polar`: there are `R` (of the shape of `B`) and `M` with `M` positive semidefinite,
  `B^T R = M`, `M M = B^T B`, `tr M = ‖B‖_*`, and `R` a contraction on both sides:
  `‖R a‖² ≤ ‖a‖²` and `‖R^T g‖² ≤ ‖g‖²`.
* `nuclearNorm_eq_trace_sqrt`: `‖B‖_* = tr (B^T B)^{1/2}`, with the square root of the
  continuous functional calculus.
* `nuclearNorm_nonneg`, `sum_sq_le_of_contraction` (`‖R‖_HS² ≤` the number of columns),
  `nuclearNorm_sq_le_card_mul_trace` (`‖B‖_*² ≤ n tr(B^T B)` for `n` columns).

## Differences from the paper

The paper does not define the nuclear norm. The identity `B = R (B^T B)^{1/2}` itself is not
proved; the proof of the lemma uses only `M = B^T R = (B^T B)^{1/2}` and the two contraction
bounds.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {I n : Type*} [Fintype I] [Fintype n] [DecidableEq n]

/-- The nuclear norm of a real matrix: the sum of the square roots of the eigenvalues of
`B^T B`. -/
noncomputable def nuclearNorm (B : Matrix I n ℝ) : ℝ :=
  ∑ k, Real.sqrt ((isHermitian_conjTranspose_mul_self B).eigenvalues k)

theorem nuclearNorm_def (B : Matrix I n ℝ) :
    nuclearNorm B = ∑ k, Real.sqrt ((isHermitian_conjTranspose_mul_self B).eigenvalues k) :=
  rfl

theorem nuclearNorm_nonneg (B : Matrix I n ℝ) : 0 ≤ nuclearNorm B :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

omit [Fintype I] in
/-- Conjugates of diagonal matrices by an orthogonal matrix multiply coordinatewise. -/
theorem conj_diagonal_mul {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (f g : n → ℝ) :
    U * diagonal f * Uᵀ * (U * diagonal g * Uᵀ) = U * diagonal (fun k => f k * g k) * Uᵀ := by
  calc U * diagonal f * Uᵀ * (U * diagonal g * Uᵀ)
      = U * diagonal f * (Uᵀ * U) * diagonal g * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun k => f k * g k) * Uᵀ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]

omit [Fintype I] in
/-- The quadratic form of a conjugate of a diagonal matrix. -/
theorem dotProduct_conj_diagonal_mulVec (U : Matrix n n ℝ) (f : n → ℝ) (a : n → ℝ) :
    a ⬝ᵥ (U * diagonal f * Uᵀ) *ᵥ a = ∑ k, f k * (Uᵀ *ᵥ a) k ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [mulVec_diagonal]; ring

/-- **The polar factor.** For a real matrix `B` there are `R` and a positive semidefinite `M`
with `B^T R = M`, `M M = B^T B`, `tr M = ‖B‖_*`, `‖R a‖² ≤ ‖a‖²` and `‖R^T g‖² ≤ ‖g‖²`. -/
theorem exists_polar (B : Matrix I n ℝ) :
    ∃ (R : Matrix I n ℝ) (M : Matrix n n ℝ), M.PosSemidef ∧ Bᵀ * R = M ∧ M * M = Bᵀ * B ∧
      M.trace = nuclearNorm B ∧ (∀ a, R *ᵥ a ⬝ᵥ R *ᵥ a ≤ a ⬝ᵥ a) ∧
      ∀ g, g ᵥ* R ⬝ᵥ g ᵥ* R ≤ g ⬝ᵥ g := by
  have hY : (Bᴴ * B).IsHermitian := isHermitian_conjTranspose_mul_self B
  have hpsd : (Bᴴ * B).PosSemidef := posSemidef_conjTranspose_mul_self B
  obtain ⟨U, hUtU, hUUt, hspec⟩ := exists_orthogonal_diag hY
  have hnuc : nuclearNorm B = ∑ k, Real.sqrt (hY.eigenvalues k) := rfl
  have hd0 : ∀ k, 0 ≤ hY.eigenvalues k := fun k => hpsd.eigenvalues_nonneg k
  obtain ⟨d, hd⟩ : ∃ d, d = hY.eigenvalues := ⟨_, rfl⟩
  rw [← hd] at hspec hnuc hd0
  rw [conjTranspose_eq_transpose_of_trivial] at hspec
  set s : n → ℝ := fun k => Real.sqrt (d k) with hs
  have hs0 : ∀ k, 0 ≤ s k := fun k => Real.sqrt_nonneg _
  have hss : ∀ k, s k * s k = d k := fun k => Real.mul_self_sqrt (hd0 k)
  have hde : ∀ k, d k * (s k)⁻¹ = s k := fun k => by
    rcases (hs0 k).eq_or_lt with h | h
    · rw [← h, _root_.inv_zero, mul_zero]
    · rw [← hss k, mul_assoc, mul_inv_cancel₀ h.ne', mul_one]
  have hp1 : ∀ k, (s k)⁻¹ * d k * (s k)⁻¹ ≤ 1 := fun k => by
    rcases (hs0 k).eq_or_lt with h | h
    · rw [← h, _root_.inv_zero, mul_zero]; exact zero_le_one
    · rw [mul_assoc, hde k, inv_mul_cancel₀ h.ne']
  obtain ⟨R, hR⟩ : ∃ R : Matrix I n ℝ, R = B * (U * diagonal (fun k => (s k)⁻¹) * Uᵀ) :=
    ⟨_, rfl⟩
  have hBR : Bᵀ * R = U * diagonal s * Uᵀ := by
    rw [hR, ← Matrix.mul_assoc, hspec, conj_diagonal_mul hUtU]
    simp only [hde]
  have hRR : Rᵀ * R = U * diagonal (fun k => (s k)⁻¹ * d k * (s k)⁻¹) * Uᵀ := by
    have hT : (U * diagonal (fun k => (s k)⁻¹) * Uᵀ)ᵀ = U * diagonal (fun k => (s k)⁻¹) * Uᵀ := by
      simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    rw [hR, transpose_mul, hT, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, hspec,
      conj_diagonal_mul hUtU, conj_diagonal_mul hUtU]
    simp only [mul_assoc]
  have hc1 : ∀ a, R *ᵥ a ⬝ᵥ R *ᵥ a ≤ a ⬝ᵥ a := by
    intro a
    have e1 : R *ᵥ a ⬝ᵥ R *ᵥ a = a ⬝ᵥ (Rᵀ * R) *ᵥ a := by
      rw [← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
    have e2 : a ⬝ᵥ a = ∑ k, (Uᵀ *ᵥ a) k ^ 2 := by
      have h := dotProduct_conj_diagonal_mulVec U (fun _ => (1 : ℝ)) a
      have h1 : (diagonal fun _ : n => (1 : ℝ)) = 1 := diagonal_one
      rw [h1, Matrix.mul_one, hUUt, one_mulVec] at h
      simpa using h
    rw [e1, hRR, dotProduct_conj_diagonal_mulVec, e2]
    exact Finset.sum_le_sum fun k _ => by nlinarith [hp1 k, sq_nonneg ((Uᵀ *ᵥ a) k)]
  have hc2 : ∀ g, g ᵥ* R ⬝ᵥ g ᵥ* R ≤ g ⬝ᵥ g := by
    intro g
    classical
    have hH : ((1 : ℝ) • (1 : Matrix n n ℝ) - Rᵀ * R).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
        transpose_smul, transpose_one, transpose_mul, transpose_transpose]
    have h1 : ((1 : ℝ) • (1 : Matrix n n ℝ) - Rᵀ * R).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun a => ?_
      rw [star_trivial, sub_mulVec, dotProduct_sub, one_smul, one_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a, vecMul_transpose]
      linarith [hc1 a]
    have h2 := (posSemidef_smul_one_sub_mul_transpose zero_le_one h1).dotProduct_mulVec_nonneg g
    rw [star_trivial, sub_mulVec, dotProduct_sub, one_smul, one_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec g, mulVec_transpose] at h2
    linarith
  refine ⟨R, U * diagonal s * Uᵀ, ?_, hBR, ?_, ?_, hc1, hc2⟩
  · have h := (PosSemidef.diagonal (d := s) fun k => hs0 k).mul_mul_conjTranspose_same U
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · rw [conj_diagonal_mul hUtU, hspec]
    simp only [hss]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, trace_diagonal]
    exact hnuc.symm

/-- `‖B‖_* = tr (B^T B)^{1/2}`. -/
theorem nuclearNorm_eq_trace_sqrt (B : Matrix I n ℝ) :
    nuclearNorm B = (CFC.sqrt (Bᵀ * B)).trace := by
  obtain ⟨R, M, hM, -, hMM, htr, -, -⟩ := exists_polar B
  rw [CFC.sqrt_unique hMM (Matrix.nonneg_iff_posSemidef.2 hM), htr]

omit [DecidableEq n] in
/-- A contraction has squared Hilbert–Schmidt norm at most the number of its columns. -/
theorem sum_sq_le_of_contraction {R : Matrix I n ℝ}
    (h : ∀ a, R *ᵥ a ⬝ᵥ R *ᵥ a ≤ a ⬝ᵥ a) : ∑ i, ∑ k, R i k ^ 2 ≤ Fintype.card n := by
  classical
  rw [Finset.sum_comm]
  have hk : ∀ k, ∑ i, R i k ^ 2 ≤ 1 := fun k => by
    have h1 := h (Pi.single k 1)
    rw [mulVec_single_one, dotProduct_single, mul_one, Pi.single_eq_same] at h1
    simpa [dotProduct, sq] using h1
  calc ∑ k, ∑ i, R i k ^ 2 ≤ ∑ _k : n, (1 : ℝ) := Finset.sum_le_sum fun k _ => hk k
    _ = Fintype.card n := by simp

/-- `‖B‖_*² ≤ n tr(B^T B)` for a matrix with `n` columns. -/
theorem nuclearNorm_sq_le_card_mul_trace (B : Matrix I n ℝ) :
    nuclearNorm B ^ 2 ≤ Fintype.card n * (Bᵀ * B).trace := by
  have hY : (Bᴴ * B).IsHermitian := isHermitian_conjTranspose_mul_self B
  have hpsd : (Bᴴ * B).PosSemidef := posSemidef_conjTranspose_mul_self B
  have htr : (Bᵀ * B).trace = ∑ k, hY.eigenvalues k := by
    have h := hY.trace_eq_sum_eigenvalues
    have h' : (Bᵀ * B).trace = (Bᴴ * B).trace := by
      rw [conjTranspose_eq_transpose_of_trivial]
    rw [h', h]
    simp
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun k => Real.sqrt (hY.eigenvalues k))
  have e : ∀ k, Real.sqrt (hY.eigenvalues k) ^ 2 = hY.eigenvalues k := fun k =>
    Real.sq_sqrt (hpsd.eigenvalues_nonneg k)
  simp only [e, Finset.card_univ] at hcs
  rw [htr]
  exact hcs

end CommunicationComplexity.CubeRootRank
