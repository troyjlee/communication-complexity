import CommunicationComplexity
import CommunicationComplexityChecks.SqrtRank

/-!
# Sanity checks for the rank-discrepancy inequality (Stage 4)

These examples test the pieces of `LOVETT_RANK_PLAN.md`, §5:

* **signs:** the convention `signPM 0 = 1` and invariance under positive scaling;
* **scalar inequalities:** `1/8 ≤ 1/(2π)` (the slack in the constant), `t ≤ arcsin t`, and the
  tangent-line inequality, which is an equality at `a = √r`;
* **the Gaussian identity** in the parallel, antiparallel and orthogonal cases (the antiparallel
  case uses that a hyperplane is a null set, so the sign convention at `0` does not matter), and
  for a pair of non-unit vectors at angle `π/3`, which tests the normalization;
* **the weighted factorization** of a rank-one sign matrix lands in dimension at most `1`, and
  the bounds (5) for it;
* **the rank-discrepancy inequality** for a constant matrix (rank `1`; the exact value `1` is
  consistent with the bound `1/8`), the nonconstant rank-one matrix `eq2`, the `2 × 3` matrix
  `rect23` of rank `2` and its transpose, and arbitrary functions on nonempty inputs, where the
  hypothesis `1 ≤ r` is automatic.
-/

namespace CommunicationComplexityChecks.SqrtRankDiscrepancy

open CommunicationComplexity CommunicationComplexity.SqrtRank CommunicationComplexityChecks.SqrtRank
open MeasureTheory ProbabilityTheory Real InnerProductGeometry
open scoped RealInnerProductSpace

/-! ### Signs -/

example : signPM 0 = 1 := signPM_of_nonneg le_rfl
example : signPM (-1) = -1 := signPM_of_neg (by norm_num)
example (t : ℝ) : signPM (2 * t) = signPM t := signPM_mul_of_pos (by norm_num) t

/-! ### Scalar inequalities -/

-- The constant obtained, `1/(2π)`, is at least the pinned `1/8`.
example : (1 : ℝ) / 8 ≤ 1 / (2 * π) := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith [pi_le_four]

example : (1 / 2 : ℝ) ≤ arcsin (1 / 2) := le_arcsin_self (by norm_num) (by norm_num)

theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]

-- The tangent-line inequality is an equality at `a = √r` ...
example : ((3 : ℝ) * 4 - 2 ^ 2) / (2 * 4 * √4) = 1 / 2 := by
  rw [sqrt_four]
  norm_num

-- ... and strict elsewhere.
example : ((3 : ℝ) * 4 - 1 ^ 2) / (2 * 4 * √4) ≤ 1 / 1 := inv_ge_tangent (by norm_num) (by norm_num)

/-! ### The Gaussian sign-correlation identity -/

/-- The plane `ℝ²` as a Euclidean space. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The first basis vector. -/
noncomputable def e0 : E2 := EuclideanSpace.single 0 1

/-- The second basis vector. -/
noncomputable def e1 : E2 := EuclideanSpace.single 1 1

theorem e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := congrArg (fun v : E2 => v.ofLp 0) h
  simp [e0] at this

theorem e1_ne_zero : e1 ≠ 0 := by
  intro h
  have := congrArg (fun v : E2 => v.ofLp 1) h
  simp [e1] at this

theorem inner_e0_e1 : ⟪e0, e1⟫ = 0 := by
  simp [e0, e1, EuclideanSpace.inner_single_left]

-- Equal vectors: the signs always agree.
example : ∫ g, signPM ⟪e0, g⟫ * signPM ⟪e0, g⟫ ∂(stdGaussian E2) = 1 := by
  rw [integral_signPM_mul_signPM e0_ne_zero e0_ne_zero, angle_self e0_ne_zero]
  simp

-- Opposite vectors: the signs disagree almost surely (not at `g` with `⟪e0, g⟫ = 0`).
example : ∫ g, signPM ⟪e0, g⟫ * signPM ⟪-e0, g⟫ ∂(stdGaussian E2) = -1 := by
  rw [integral_signPM_mul_signPM e0_ne_zero (neg_ne_zero.2 e0_ne_zero), angle_neg_right,
    angle_self e0_ne_zero]
  field_simp
  ring

-- Orthogonal vectors: the signs are uncorrelated.
example : ∫ g, signPM ⟪e0, g⟫ * signPM ⟪e1, g⟫ ∂(stdGaussian E2) = 0 := by
  rw [integral_signPM_mul_signPM e0_ne_zero e1_ne_zero,
    (inner_eq_zero_iff_angle_eq_pi_div_two e0 e1).1 inner_e0_e1]
  field_simp
  ring

-- Non-unit vectors `2 e0` and `e0 + √3 e1`, at angle `π/3`: correlation `(2/π) arcsin (1/2) = 1/3`.
example : ∫ g, signPM ⟪(2 : ℝ) • e0, g⟫ * signPM ⟪e0 + √3 • e1, g⟫ ∂(stdGaussian E2) = 1 / 3 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := sq_sqrt (by norm_num)
  have hu : (2 : ℝ) • e0 ≠ 0 := smul_ne_zero (by norm_num) e0_ne_zero
  have hv : e0 + √3 • e1 ≠ 0 := by
    intro h
    have := congrArg (fun v : E2 => v.ofLp 0) h
    simp [e0, e1] at this
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hnu : ‖(2 : ℝ) • e0‖ = 2 := by rw [norm_smul, he0]; norm_num
  have hnv : ‖e0 + √3 • e1‖ = 2 := by
    have hsq : ‖e0 + √3 • e1‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [e0, e1, h3]
      norm_num
    nlinarith [norm_nonneg (e0 + √3 • e1)]
  have hinner : ⟪(2 : ℝ) • e0, e0 + √3 • e1⟫ = 2 := by
    rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, inner_e0_e1,
      real_inner_self_eq_norm_sq, he0]
    norm_num
  rw [integral_signPM_mul_signPM_eq_arcsin hu hv, hinner, hnu, hnv]
  have : (2 : ℝ) / (2 * 2) = sin (π / 6) := by rw [sin_pi_div_six]; norm_num
  rw [this, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  field_simp
  ring

/-! ### Weighted factorization -/

-- The rank-one matrix `eq2`, with the uniform column weights, factors through `ℝ^k`, `k ≤ 1`.
example : ∃ (k : ℕ) (u : Fin 2 → EuclideanSpace ℝ (Fin k)) (v : Fin 2 → EuclideanSpace ℝ (Fin k)),
    k ≤ 1 ∧ (∀ x, ‖u x‖ = 1) ∧ (∀ x y, ⟪u x, v y⟫ = signMatrix eq2 x y) := by
  obtain ⟨k, u, v, hk, hu, huv, -⟩ := exists_weightedFactorization (signMatrix eq2)
    (fun _ => 1 / 2) (fun x y => by rw [← sq_abs, abs_signMatrix_apply, one_pow])
    (fun _ => by norm_num) (by simp)
  exact ⟨k, u, v, rank_signMatrix_eq2 ▸ hk, hu, fun x y => huv x y (by norm_num)⟩

-- For a rank-one matrix the bounds (5) read `h ≥ 1` on the support and `∑ σ h ≤ 1`, so `h = 1`
-- on the support: the factorization is isometric there.
example (σ : FinDist (Fin 2 × Fin 2)) :
    ∃ (k : ℕ) (u : Fin 2 → EuclideanSpace ℝ (Fin k)) (v : Fin 2 → EuclideanSpace ℝ (Fin k)),
      (∀ x y, σ.prob (x, y) ≠ 0 → ⟪u x, v y⟫ = signMatrix eq2 x y ∧ 1 ≤ ‖u x‖ * ‖v y‖) ∧
      ∑ x, ∑ y, σ.prob (x, y) * (‖u x‖ * ‖v y‖) ≤ 1 ∧
      1 ≤ ∑ x, ∑ y, σ.prob (x, y) * (1 / (‖u x‖ * ‖v y‖)) := by
  have h := exists_factorization_bounds eq2 rank_signMatrix_eq2.ge σ
  rwa [rank_signMatrix_eq2, Nat.cast_one, sqrt_one, div_one] at h

/-! ### The rank-discrepancy inequality -/

-- It holds for all finite input types.
example : RankDiscrepancyBound (Fin 5) Bool := rankDiscrepancyBound _ _

-- A constant matrix has rank `1`; the bound `1/8` is consistent with the exact value `1`.
example : DiscAtLeast (fun (_ : Fin 2) (_ : Fin 3) => true) (1 / 8) := by
  have h := rankDiscrepancyBound (Fin 2) (Fin 3) (fun _ _ => true)
    (rank_signMatrix_const (X := Fin 2) (Y := Fin 3) true).ge
  rwa [rank_signMatrix_const, Nat.cast_one, sqrt_one, mul_one] at h

-- The nonconstant rank-one matrix `eq2`.
example : DiscAtLeast eq2 (1 / 8) := by
  have h := rankDiscrepancyBound (Fin 2) (Fin 2) eq2 rank_signMatrix_eq2.ge
  rwa [rank_signMatrix_eq2, Nat.cast_one, sqrt_one, mul_one] at h

-- The `2 × 3` matrix of rank `2`, and its `3 × 2` transpose.
example : DiscAtLeast rect23 (1 / (8 * √2)) := by
  have h := rankDiscrepancyBound (Fin 2) (Fin 3) rect23 (by rw [rank_signMatrix_rect23]; norm_num)
  rwa [rank_signMatrix_rect23, Nat.cast_ofNat] at h

example : DiscAtLeast (fun (y : Fin 3) (x : Fin 2) => rect23 x y) (1 / (8 * √2)) := by
  have h := rankDiscrepancyBound (Fin 3) (Fin 2) (fun y x => rect23 x y)
    (by rw [rank_signMatrix_swap, rank_signMatrix_rect23]; norm_num)
  rwa [rank_signMatrix_swap, rank_signMatrix_rect23, Nat.cast_ofNat] at h

-- On nonempty inputs the hypothesis `1 ≤ r` is automatic.
example (f : Fin 3 → Fin 4 → Bool) :
    DiscAtLeast f (1 / (8 * √((signMatrix f).rank : ℝ))) :=
  rankDiscrepancyBound _ _ f (one_le_rank_signMatrix f)

end CommunicationComplexityChecks.SqrtRankDiscrepancy
