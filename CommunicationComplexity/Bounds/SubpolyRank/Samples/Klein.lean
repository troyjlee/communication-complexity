import CommunicationComplexity.Bounds.SubpolyRank.Samples.Basic
import CommunicationComplexity.Bounds.CubeRootRank.SpectralFloor
import CommunicationComplexity.Bounds.CubeRootRank.ProjectionOverlap
import CommunicationComplexity.Probability.Entropy

/-!
# Klein's inequality and the matrix tools of §5.1

The matrix inequalities behind Luo's (5.1) (§5.1 of *A Subpolynomial Bound for the Log-Rank
Problem*, Hexagon 2612.02635v1), for real symmetric matrices given in orthonormal eigenbases
`C = U diag(b) U^T`, `C' = V diag(a) V^T`. No matrix logarithm or square root of the functional
calculus is used: the square roots are written in the eigenbases, and the logarithm enters only
through the scalars `ln b_l`.

* `sqrt_sub_sq_add_sub_le`: the scalar inequality `(√a - √b)² + a - b ≤ a ln a - a ln b` for
  `a ≥ 0`, `b > 0` (the paper's `a log(a/b) - a + b ≥ (√a - √b)²`).
* `neg_one_sub_mul_log_le`: `-(1 - p) ln(1 - p) ≤ p` for `p < 1`, the step of §5.1 from the
  two atom-deletion inequalities to `a_i ≤ S(C) + 1/K` that the paper leaves implicit.
* `trace_sub_conjDiag_sq`: `‖√C' - √C‖_HS² = ∑_{k,l} W_{kl}² (√a_k - √b_l)²` with
  `W = V^T U`, for any functions in place of the square roots.
* `klein_coords`: **Klein's inequality** in the two eigenbases: for probability vectors `a`, `b`
  and an orthogonal `W` with `b_l = 0 ⇒ a_k W_{kl}² = 0`,
  `∑_{k,l} W_{kl}² (√a_k - √b_l)² ≤ ∑_l (∑_k W_{kl}² a_k) (-ln b_l) - ∑_k (-a_k ln a_k)`,
  that is `‖√C' - √C‖_HS² ≤ -tr(C' log C) - S(C')`. The terms with `b_l = 0` vanish by the
  support hypothesis, so the value of `ln 0` never matters.
* `trace_mul_sq_le_two`: `tr(M X²) ≤ 2 tr(M Y²) + 2 tr((X - Y)²)` for symmetric `X`, `Y` and
  `0 ⪯ M ⪯ I` (the paper's "apply `D₀` and use the squared triangle inequality").
* `rank_moment_le`: the rank of `∑_i τ_i v_i v_i^T` is at most `dim span{v_i}`, and
  `sum_negMulLog_le_log_rank`: the entropy of a density matrix is at most the log of its rank.
-/

namespace CommunicationComplexity.SubpolyRank.Samples

open Matrix Real CubeRootRank

/-! ### Scalar inequalities -/

/-- `(√a - √b)² + a - b ≤ a ln a - a ln b` for `a ≥ 0`, `b > 0`. -/
theorem sqrt_sub_sq_add_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (√a - √b) ^ 2 + a - b ≤ a * log a - a * log b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [Real.sq_sqrt hb.le]
  · have hsa : 0 < √a := Real.sqrt_pos.2 ha'
    have hsb : 0 < √b := Real.sqrt_pos.2 hb
    set y := √b / √a with hy
    have hy0 : 0 < y := div_pos hsb hsa
    have hlog : log y ≤ y - 1 := log_le_sub_one_of_pos hy0
    have hly : log y = (log b - log a) / 2 := by
      rw [hy, log_div hsb.ne' hsa.ne', log_sqrt hb.le, log_sqrt ha]
      ring
    have hsa2 : √a * √a = a := mul_self_sqrt ha
    have hsb2 : √b * √b = b := mul_self_sqrt hb.le
    have hay : a * y = √a * √b := by
      rw [hy, mul_div_assoc', div_eq_iff hsa.ne']
      calc a * √b = (√a * √a) * √b := by rw [hsa2]
        _ = √a * √b * √a := by ring
    have h1 : a * (log b - log a) ≤ 2 * (√a * √b) - 2 * a := by
      have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * a)
      rw [hly] at this
      nlinarith
    nlinarith

/-- `-(1 - p) ln(1 - p) ≤ p` for `p < 1`. -/
theorem neg_one_sub_mul_log_le {p : ℝ} (hp1 : p < 1) :
    -((1 - p) * log (1 - p)) ≤ p := by
  have hq : 0 < 1 - p := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.2 hq)
  rw [log_inv] at h
  have h2 := mul_le_mul_of_nonneg_left h hq.le
  rw [mul_sub, mul_inv_cancel₀ hq.ne', mul_one] at h2
  linarith

/-! ### Matrix tools -/

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `tr(Z N Z) ≥ 0` for symmetric `Z` and positive semidefinite `N`. -/
theorem trace_sym_mul_mul_nonneg {Z N : Matrix n n ℝ} (hZ : Zᵀ = Z) (hN : N.PosSemidef) :
    0 ≤ (Z * N * Z).trace := by
  have h := (hN.conjTranspose_mul_mul_same Z).trace_nonneg
  rwa [conjTranspose_eq_transpose_of_trivial, hZ] at h

/-- **The squared triangle inequality.** `tr(M X²) ≤ 2 tr(M Y²) + 2 tr((X - Y)²)` for symmetric
`X`, `Y` and `0 ⪯ M ⪯ I`. -/
theorem trace_mul_sq_le_two {M X Y : Matrix n n ℝ} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (M * (X * X)).trace ≤ 2 * (M * (Y * Y)).trace + 2 * ((X - Y) * (X - Y)).trace := by
  obtain ⟨D, hD⟩ : ∃ D, D = X - Y := ⟨_, rfl⟩
  have hDt : Dᵀ = D := by rw [hD, transpose_sub, hX, hY]
  have hYDt : (Y - D)ᵀ = Y - D := by rw [transpose_sub, hY, hDt]
  have h1 := trace_sym_mul_mul_nonneg hYDt hM
  have h2 := trace_sym_mul_mul_nonneg hDt hM1
  have hXD : X = Y + D := by rw [hD]; abel
  have hid : X * M * X + (Y - D) * M * (Y - D) = (2 : ℝ) • (Y * M * Y) + (2 : ℝ) • (D * M * D) := by
    rw [hXD]
    simp only [add_mul, mul_add, sub_mul, mul_sub, two_smul]
    abel
  have ht := congrArg Matrix.trace hid
  rw [trace_add, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at ht
  have hc1 : (M * (X * X)).trace = (X * M * X).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hc2 : (M * (Y * Y)).trace = (Y * M * Y).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hc3 : (D * (1 - M) * D).trace = (D * D).trace - (D * M * D).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub]
  rw [hc1, hc2, ← hD]
  linarith

/-- `tr((V f V^T - U g U^T)²) = ∑_{k,l} W_{kl}² (f_k - g_l)²` with `W = V^T U`, for orthogonal
`U`, `V`. -/
theorem trace_sub_conjDiag_sq {U V : Matrix n n ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hV1 : Vᵀ * V = 1) (hV2 : V * Vᵀ = 1) (f g : n → ℝ) :
    ((V * diagonal f * Vᵀ - U * diagonal g * Uᵀ) *
        (V * diagonal f * Vᵀ - U * diagonal g * Uᵀ)).trace =
      ∑ k, ∑ l, (Vᵀ * U) k l ^ 2 * (f k - g l) ^ 2 := by
  set W := Vᵀ * U with hW
  set E := diagonal f * W - W * diagonal g with hE
  have hD : V * diagonal f * Vᵀ - U * diagonal g * Uᵀ = V * E * Uᵀ := by
    have e1 : V * (diagonal f * W) * Uᵀ = V * diagonal f * Vᵀ := by
      rw [hW]
      calc V * (diagonal f * (Vᵀ * U)) * Uᵀ = V * diagonal f * Vᵀ * (U * Uᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = V * diagonal f * Vᵀ := by rw [hU2, Matrix.mul_one]
    have e2 : V * (W * diagonal g) * Uᵀ = U * diagonal g * Uᵀ := by
      rw [hW]
      calc V * (Vᵀ * U * diagonal g) * Uᵀ = V * Vᵀ * (U * diagonal g * Uᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = U * diagonal g * Uᵀ := by rw [hV2, Matrix.one_mul]
    rw [hE, Matrix.mul_sub, Matrix.sub_mul, e1, e2]
  have hsym : (V * E * Uᵀ)ᵀ = V * E * Uᵀ := by
    rw [← hD, transpose_sub, conjDiag_transpose, conjDiag_transpose]
  have h1 : (V * E * Uᵀ) * (V * E * Uᵀ) = U * (Eᵀ * E) * Uᵀ := by
    calc (V * E * Uᵀ) * (V * E * Uᵀ) = (V * E * Uᵀ)ᵀ * (V * E * Uᵀ) := by rw [hsym]
      _ = U * (Eᵀ * E) * Uᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᵀ V, hV1, Matrix.one_mul]
  rw [hD, h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, trace_gram]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hE, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

/-- **Klein's inequality** in two eigenbases. For probability vectors `a`, `b` and an orthogonal
`W` (the overlap `V^T U` of the eigenbases of `C' = V diag(a) V^T` and `C = U diag(b) U^T`)
with `b_l = 0 ⇒ a_k W_{kl}² = 0` (`supp C' ⊆ supp C`):
`∑_{k,l} W_{kl}² (√a_k - √b_l)² ≤ ∑_l (∑_k W_{kl}² a_k) (-ln b_l) - ∑_k negMulLog a_k`. -/
theorem klein_coords {W : Matrix n n ℝ} (hW1 : Wᵀ * W = 1) (hW2 : W * Wᵀ = 1) {a b : n → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ l, 0 ≤ b l) (hsa : ∑ k, a k = 1) (hsb : ∑ l, b l = 1)
    (hsupp : ∀ l, b l = 0 → ∀ k, a k * W k l ^ 2 = 0) :
    ∑ k, ∑ l, W k l ^ 2 * (√(a k) - √(b l)) ^ 2 ≤
      ∑ l, (∑ k, W k l ^ 2 * a k) * (-log (b l)) - ∑ k, negMulLog (a k) := by
  have hrow : ∀ k, ∑ l, W k l ^ 2 = 1 := fun k => by
    have := congrFun (congrFun hW2 k) k
    simpa [mul_apply, sq] using this
  have hcol : ∀ l, ∑ k, W k l ^ 2 = 1 := fun l => by
    have := congrFun (congrFun hW1 l) l
    simpa [mul_apply, sq] using this
  -- the termwise inequality
  have hterm : ∀ k l, W k l ^ 2 * (√(a k) - √(b l)) ^ 2 ≤
      W k l ^ 2 * (a k * log (a k) - a k * log (b l)) - W k l ^ 2 * a k + W k l ^ 2 * b l := by
    intro k l
    rcases (hb l).eq_or_lt with h0 | hpos
    · have h := hsupp l h0.symm k
      rw [← h0]
      rcases mul_eq_zero.1 h with h' | h'
      · rw [h']
        simp
      · rw [h']
        simp
    · have := mul_le_mul_of_nonneg_left (sqrt_sub_sq_add_sub_le (ha k) hpos)
        (sq_nonneg (W k l))
      nlinarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hterm k l
  -- evaluate the right side
  have s1 : ∑ k, ∑ l, W k l ^ 2 * (a k * log (a k)) = ∑ k, a k * log (a k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, hrow, one_mul]
  have s2 : ∑ k, ∑ l, W k l ^ 2 * (a k * log (b l)) =
      ∑ l, (∑ k, W k l ^ 2 * a k) * log (b l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have s3 : ∑ k, ∑ l, W k l ^ 2 * a k = 1 := by
    rw [← hsa]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, hrow, one_mul]
  have s4 : ∑ k, ∑ l, W k l ^ 2 * b l = 1 := by
    rw [Finset.sum_comm, ← hsb]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, hcol, one_mul]
  have e1 : ∑ k, ∑ l, (W k l ^ 2 * (a k * log (a k) - a k * log (b l)) - W k l ^ 2 * a k +
      W k l ^ 2 * b l) =
      ∑ k, ∑ l, W k l ^ 2 * (a k * log (a k)) - ∑ k, ∑ l, W k l ^ 2 * (a k * log (b l)) -
        ∑ k, ∑ l, W k l ^ 2 * a k + ∑ k, ∑ l, W k l ^ 2 * b l := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [s1, s2, s3, s4] at e1
  rw [e1] at hsum
  have e2 : ∑ k, negMulLog (a k) = -∑ k, a k * log (a k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [negMulLog]
    ring
  have e3 : ∑ l, (∑ k, W k l ^ 2 * a k) * -log (b l) =
      -∑ l, (∑ k, W k l ^ 2 * a k) * log (b l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e2, e3]
  linarith

end Matrices

/-! ### Rank and entropy -/

/-- The rank of the second moment `∑_i τ_i v_i v_i^T` is at most `dim span{v_i}`. -/
theorem rank_moment_le {ι n : Type*} [Fintype ι] [Fintype n] (τ : ι → ℝ) (v : ι → n → ℝ) :
    (moment τ v).rank ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
  rw [Matrix.rank]
  refine Submodule.finrank_mono ?_
  intro y hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hy
  rw [Matrix.mulVecLin_apply, moment_def, sum_mulVec]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i)))

/-- The entropy `∑_l -b_l ln b_l` of a density matrix (nonnegative eigenvalues summing to one)
is at most the log of its rank. -/
theorem sum_negMulLog_le_log_rank {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℝ}
    (hC : C.IsHermitian) (hnn : ∀ l, 0 ≤ hC.eigenvalues l) (hsum : ∑ l, hC.eigenvalues l = 1) :
    ∑ l, negMulLog (hC.eigenvalues l) ≤ log C.rank := by
  classical
  set s := Finset.univ.filter fun l => hC.eigenvalues l ≠ 0 with hs
  have h := shannon_le_logb_card hnn hsum (s := s) fun l hl => by simp [hs, hl]
  have hcard : s.card = C.rank := by
    rw [hC.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  rw [shannon, ← Finset.sum_div, hcard, logb, div_le_div_iff_of_pos_right hlog2] at h
  exact h

end CommunicationComplexity.SubpolyRank.Samples
