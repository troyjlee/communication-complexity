import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins
import CommunicationComplexity.Bounds.SubpolyRank.Heat.ErrorNorm
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Common.Matrix

/-!
# Matrix tools for the maps of §4.3

Linear algebra on coordinate spaces used by the proof of `StructuralMaps` (Luo §4.3, lines
594–662): the maps of `Construct/Maps.lean` are given by matrices (`matCLM`), so their entries,
adjoints and norms are computed here once.

* `adjoint_matCLM_apply`: the adjoint of a matrix map is the transposed matrix (a matrix map and
  its entries, `matCLM_apply` and `ent_matCLM`, are in `Construct/Common/Matrix.lean`);
* `opNorm_le_of_sq`: an operator-norm bound from a bound on squared norms;
* `norm_matCLM_le_of_rowUnique`, `norm_matCLM_le_of_colUnique`: two Cauchy–Schwarz bounds for
  matrices with at most one nonzero entry in each row (resp. column): the operator norm is at most
  `K` if every column (resp. row) has squared sum at most `K²`;
* `tensIdL`: `(R ⊗ I) y` acts on the columns of `y` (`tensIdL_apply`), so
  `‖R ⊗ I‖ ≤ ‖R‖` (`norm_tensIdL_le`), it is additive in `R`, and its adjoint maps `m ⊗ w` to
  `R^* m ⊗ w` (`adjoint_tensIdL_tensM`);
* `splitT` is an isometry (`norm_splitT`); `‖(F ⊗ G) y‖ ≤ ‖F‖ ‖G‖ ‖y‖` (`norm_kron_le`) is in
  `Construct/Common/Matrix.lean`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Structural

open Heat Finset
open scoped InnerProductSpace

/-! ### Matrices -/

section Mat

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]

/-- The adjoint of a matrix map is the transposed matrix. -/
theorem adjoint_matCLM_apply (M : Matrix β α ℝ) (y : EuclideanSpace ℝ β) (a : α) :
    ContinuousLinearMap.adjoint (matCLM M) y a = ∑ b, M b a * y b := by
  rw [adjoint_apply_ent]
  simp only [ent_matCLM]

/-- An operator-norm bound from a bound on squared norms. -/
theorem opNorm_le_of_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, ‖f x‖ ^ 2 ≤ K ^ 2 * ‖x‖ ^ 2) : ‖f‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound f hK fun x => ?_
  have h' : ‖f x‖ ^ 2 ≤ (K * ‖x‖) ^ 2 := by rw [mul_pow]; exact h x
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _)) two_ne_zero).1 h'

/-- The square of a sum with at most one nonzero term is the sum of the squares. -/
theorem sq_sum_of_unique {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (h : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) : (∑ i, f i) ^ 2 = ∑ i, f i ^ 2 := by
  by_cases hex : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := hex
    have h1 : ∑ j, f j = f i := sum_eq_single i (fun j _ hj => by
      by_contra hne; exact hj (h j i hne hi)) (fun h' => absurd (mem_univ i) h')
    have h2 : ∑ j, f j ^ 2 = f i ^ 2 := sum_eq_single i (fun j _ hj => by
      by_contra hne
      exact hj (h j i (fun h0 => hne (by rw [h0]; ring)) hi)) (fun h' => absurd (mem_univ i) h')
    rw [h1, h2]
  · simp only [not_exists, ne_eq, not_not] at hex
    simp [hex]

/-- **Rows with at most one nonzero entry.** If every column has squared sum at most `K²`, the
operator norm is at most `K`. -/
theorem norm_matCLM_le_of_rowUnique (M : Matrix β α ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ b a a', M b a ≠ 0 → M b a' ≠ 0 → a = a')
    (hcol : ∀ a, ∑ b, M b a ^ 2 ≤ K ^ 2) : ‖matCLM M‖ ≤ K := by
  refine opNorm_le_of_sq _ hK fun x => ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [matCLM_apply]
  calc ∑ b, (∑ a, M b a * x a) ^ 2 = ∑ b, ∑ a, M b a ^ 2 * x a ^ 2 := by
        refine sum_congr rfl fun b _ => ?_
        rw [sq_sum_of_unique]
        · exact sum_congr rfl fun a _ => by ring
        · intro a a' ha ha'
          exact hrow b a a' (left_ne_zero_of_mul ha) (left_ne_zero_of_mul ha')
    _ = ∑ a, (∑ b, M b a ^ 2) * x a ^ 2 := by
        rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ a, K ^ 2 * x a ^ 2 :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hcol a) (sq_nonneg _)
    _ = K ^ 2 * ∑ a, x a ^ 2 := by rw [mul_sum]

/-- **Columns with at most one nonzero entry.** If every row has squared sum at most `K²`, the
operator norm is at most `K`. -/
theorem norm_matCLM_le_of_colUnique (M : Matrix β α ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hcol : ∀ a b b', M b a ≠ 0 → M b' a ≠ 0 → b = b')
    (hrow : ∀ b, ∑ a, M b a ^ 2 ≤ K ^ 2) : ‖matCLM M‖ ≤ K := by
  classical
  refine opNorm_le_of_sq _ hK fun x => ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [matCLM_apply]
  set g : β → α → ℝ := fun b a => if M b a ≠ 0 then x a else 0 with hg
  have hcs : ∀ b, (∑ a, M b a * x a) ^ 2 ≤ K ^ 2 * ∑ a, g b a ^ 2 := by
    intro b
    have he : ∑ a, M b a * x a = ∑ a, M b a * g b a := by
      refine sum_congr rfl fun a _ => ?_
      by_cases h : M b a = 0 <;> simp [hg, h]
    rw [he]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right (hrow b) (sum_nonneg fun _ _ => sq_nonneg _))
  have hcnt : ∀ a, ∑ b, g b a ^ 2 ≤ x a ^ 2 := by
    intro a
    by_cases hex : ∃ b, M b a ≠ 0
    · obtain ⟨b, hb⟩ := hex
      rw [sum_eq_single b]
      · simp [hg, hb]
      · intro b' _ hb'
        have : M b' a = 0 := by
          by_contra hne; exact hb' (hcol a b' b hne hb)
        simp [hg, this]
      · intro h'; exact absurd (mem_univ b) h'
    · simp only [not_exists, ne_eq, not_not] at hex
      simp only [hg, hex, ne_eq, not_true_eq_false, ite_false]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
      exact sq_nonneg _
  calc ∑ b, (∑ a, M b a * x a) ^ 2 ≤ ∑ b, K ^ 2 * ∑ a, g b a ^ 2 := sum_le_sum fun b _ => hcs b
    _ = K ^ 2 * ∑ a, ∑ b, g b a ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ K ^ 2 * ∑ a, x a ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hcnt a) (sq_nonneg _)

end Mat

/-! ### `R ⊗ I` -/

section Tens

variable {μ ω : Type*} [Fintype μ] [DecidableEq μ] [Fintype ω] [DecidableEq ω]

/-- `((R ⊗ I) y)_{(m, c)} = (R y_{·c})_m`. -/
theorem tensIdL_apply (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)
    (y : EuclideanSpace ℝ (μ × ω)) (q : μ × ω) :
    tensIdL R y q = R (ErrorEst.col q.2 y) q.1 := by
  rw [tensIdL, matCLM_apply, Heat.clm_apply_eq_sum R, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [Matrix.of_apply, ErrorEst.col, PiLp.toLp_apply]
  rw [sum_eq_single q.2]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact absurd (mem_univ _) h

theorem col_tensIdL (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)
    (y : EuclideanSpace ℝ (μ × ω)) (c : ω) :
    ErrorEst.col c (tensIdL R y) = R (ErrorEst.col c y) := by
  ext m
  simp only [ErrorEst.col, PiLp.toLp_apply, tensIdL_apply]

omit [DecidableEq μ] [DecidableEq ω] in
/-- `‖y‖² = ∑_c ‖y_{·c}‖²`. -/
theorem norm_sq_eq_sum_col (y : EuclideanSpace ℝ (μ × ω)) :
    ‖y‖ ^ 2 = ∑ c, ‖ErrorEst.col c y‖ ^ 2 :=
  ErrorEst.norm_sq_prod' y

/-- `‖(R ⊗ I) y‖² = ∑_c ‖R y_{·c}‖²`. -/
theorem norm_sq_tensIdL (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)
    (y : EuclideanSpace ℝ (μ × ω)) :
    ‖tensIdL R y‖ ^ 2 = ∑ c, ‖R (ErrorEst.col c y)‖ ^ 2 := by
  rw [norm_sq_eq_sum_col]
  simp only [col_tensIdL]

/-- `‖R ⊗ I‖ ≤ ‖R‖`. -/
theorem norm_tensIdL_le (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ) :
    ‖(tensIdL R : EuclideanSpace ℝ (μ × ω) →L[ℝ] EuclideanSpace ℝ (μ × ω))‖ ≤ ‖R‖ := by
  refine opNorm_le_of_sq _ (norm_nonneg _) fun y => ?_
  rw [norm_sq_tensIdL, norm_sq_eq_sum_col y, mul_sum]
  exact sum_le_sum fun c _ => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2

theorem tensIdL_sub_apply (R R' : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)
    (y : EuclideanSpace ℝ (μ × ω)) : tensIdL (R - R') y = tensIdL R y - tensIdL R' y := by
  ext q
  simp only [tensIdL_apply, PiLp.sub_apply, FunLike.coe_sub, Pi.sub_apply]

theorem tensIdL_one_apply (y : EuclideanSpace ℝ (μ × ω)) :
    tensIdL (1 : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ) y = y := by
  ext q
  simp [tensIdL_apply, ErrorEst.col]

end Tens

/-- The adjoint of `R ⊗ I` on `m ⊗ w`: `(R ⊗ I)^*(m ⊗ w) = R^* m ⊗ w`. -/
theorem adjoint_tensIdL_tensM {n : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ] {u : ℕ}
    (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ) (m : EuclideanSpace ℝ μ) (w : VPT n u) :
    ContinuousLinearMap.adjoint (tensIdL R) (tensM m w) =
      tensM (ContinuousLinearMap.adjoint R m) w := by
  ext q
  rw [tensIdL, adjoint_matCLM_apply]
  simp only [tensM, PiLp.toLp_apply, Matrix.of_apply, adjoint_apply_ent, Fintype.sum_prod_type,
    sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single q.2]
  · simp only [ite_true]; ring
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (mem_univ _) h

/-! ### The split -/

/-- `splitT` is an isometry. -/
theorem norm_splitT {n a b : ℕ} (x : VT n (a + b)) : ‖splitT x‖ = ‖x‖ := by
  have h : ‖splitT x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Fintype.sum_equiv (Fin.appendEquiv a b) _ _ fun p => rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

end CommunicationComplexity.SubpolyRank.Construct.Structural
