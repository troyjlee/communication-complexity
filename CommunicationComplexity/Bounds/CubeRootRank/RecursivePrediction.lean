import CommunicationComplexity.Bounds.CubeRootRank.ObservationCompose

/-!
# Recursive prediction at one anchor

Song–Zhang's lemma "Recursive prediction at one anchor" (analytic milestone 3 of
`docs/plans/CUBE_ROOT_RANK_PLAN.md`), on top of the lemma "Simultaneous conditional-variance
bounds" (`Prediction.lean`, `PredictionInformation.lean`) and of the composition of observations
on fibers (`ObservationCompose.lean`).

## Setting

`Y` is a finite type with a probability law `μ`, `v : Y → ι → ℝ` are the vectors `v_y ∈ ℝ^d`
(`d = |ι|`), `s : T → ι → ℝ` the finite list `(s_t)` with `⟨s_t, v_y⟩ = ±1` and `t₀ : T` the
anchor, so `S_y = ⟨s_{t₀}, v_y⟩` and `a_t = anchorVec s t₀ t = (s_{t₀} - s_t) / 2`.
`W ⪰ I` is a matrix and `Σ = diag(σ)` with `0 < σ ≤ 1`.

* `tensorCost k a F c = k c^T N^{∘2} c + k² c^T N^{∘3} c`, `N = anchorGram a F = (a_t^T F a_t')`,
  is `k ‖(F^{1/2})^{⊗2} M_2‖² + k² ‖(F^{1/2})^{⊗3} M_3‖²` for `M_j = ∑_t c_t a_t^{⊗j}`, and
  `residCost σ a c z = ‖Σ⁺ (z - M_1)‖²`, where `Σ⁺ = diag(pinvDiag σ)` is the guarded
  coordinatewise pseudoinverse (`1 / σ_α` where `σ_α ≠ 0`, and `0` where `σ_α = 0`). For a
  positive diagonal it is the paper's `‖Σ⁻¹ (z - M_1)‖²` (`residCost_eq_of_pos`).
* `IsAnchorRec k ρ W σ a F` is the recursion defining the matrices `F_i`: `F_0 = W²`, each
  `F_{i+1}` is symmetric and `z^T F_{i+1} z = ‖W z‖² + min_c {tensorCost k a F_i c +
  ρ residCost σ a c z}`, the minimum being attained. The paper has `ρ = r^{10}`.
* `anchorPoint s t₀ v R y = S_y (R⁻¹)^T v_y` is `w_i(y)` and `anchorTest s t₀ R t = R a_t` is
  `g_t`, for a root `R` of `F_i` (`R^T R = F_i`). For the positive square root `R = F_i^{1/2}`
  these are the paper's `S F_i^{-1/2} v` and `F_i^{1/2} a_t`.
* `cubeK r = 10⁴ r^{1/3}`, `cubeD r = 10⁸ r / k`, `cubeL r = D / k` are the paper's `k`, `D`, `L`.
* The observation is `recObs r μ w L n` of `ObservationCompose.lean` with `w i = w_{i+1}` and
  `n = ⌈log r⌉` steps; `log` is the natural logarithm.

## Results

* `exists_proj_leastSquares`: `min_c ‖b - V c‖² = b^T (1 - P) b` for a symmetric matrix `P`
  (the orthogonal projection onto the range of `V`), the minimum being attained.
* `exists_anchorStep`, `exists_isAnchorRec`: the matrices `F_i` exist (the minimum is the
  quadratic form `ℬ^T (1 - 𝒫_i) ℬ`); `IsAnchorRec.unique`: they are determined by the recursion.
  `residCost_eq_of_ne_zero`, `residCost_eq_of_pos`: for a diagonal without zero entries the
  residual cost is the one with the ordinary inverse.
* `IsAnchorRec.nonneg_and_le`, `IsAnchorRec.mono`, `IsAnchorRec.one_le`, `IsAnchorRec.posDef`:
  `F_{i+1} ⪰ F_i ⪰ I`. `dotProduct_inv_mulVec_anti`: `v^T B⁻¹ v ≤ v^T A⁻¹ v` for `0 ≺ A ⪯ B`.
  `IsAnchorRec.trace_inv_le_card`: `tr F_i⁻¹ ≤ d`.
* `inner_anchorTest_anchorPoint_binary`: `⟨g_t, w_i⟩ ∈ {0, 1}`; `norm_sq_anchorPoint`:
  `‖w_i(y)‖² = v_y^T F_i⁻¹ v_y`; `cubicNormSq_anchorTest`: `‖∑ c_t g_t^{⊗3}‖_HS² = c^T N^{∘3} c`.
* `IsAnchorRec.exists_step`: for every `i` and `h` there are coefficients `c` with
  `‖∑ c_t g_t^{⊗3}‖_HS² ≤ ‖h‖² / k²` and `E[(⟨h, w_{i+1}⟩ - ⟨∑ c_t g_t, w_i⟩)²] ≤ ‖h‖² / ρ`.
* `IsAnchorRec.recObs_bounds`: the lemma for general `k, ρ > 0`, `L ≥ 1`, `D ≥ tr F_1⁻¹` and
  any number `n` of steps: `I(Y; Z) ≤ n · 28 (1 + D / L) log²(2r)` and averaged posterior
  covariance of `w_{n+1}` at most `(qⁿ + (2 / ρ) ∑_{i<n} qⁱ) I`, `q = 8 (L / k)²`.
* `cube_params`: for `r ≥ 1`, `k ≥ 1`, `L ≥ 1`, `D / L = k` and `8 (L / k)² = 8 · 10⁻⁸`.
* `recursivePrediction` (**the lemma**, both parts) and `recursivePrediction_sqrt` (the same
  with the positive square roots `R_i = F_i^{1/2}`): for `r ≥ 2` and `tr F_1⁻¹ ≤ D`,
  `I(Y; Z) ≤ 112 k log³(2r)` and `E[Var(⟨u, w_{j_*}⟩ ∣ Z)] ≤ 4 r^{-10} ‖u‖²` for all `u`,
  `j_* = 1 + ⌈log r⌉`.

## Differences from the paper

* "`r` sufficiently large" is `r ≥ 2`. The paper's `I(Y; Z) = O(k log³(2r))` is
  `I(Y; Z) ≤ 112 k log³(2r)`.
* `W ⪰ I` is the Loewner order of `MatrixOrder`, so `W` is symmetric; `F_0 = W W` and
  `‖W z‖²` is `(W z) · (W z)`.
* The law `μ` is a probability law (`IsLaw`), not necessarily positive. `‖v_y‖ ≤ r^{10}` is
  stated as `v_y · v_y ≤ (r^{10})²`. The list `(s_t)` is nonempty because it contains the
  anchor `t₀`. `Σ` is given by its diagonal `σ` with `0 < σ ≤ 1`.
* **Diagonals with zero entries (pseudoinverse convention).** The paper's `Σ` is a positive
  diagonal, and `IsAnchorRec.exists_step`, `IsAnchorRec.recObs_bounds`, `recursivePrediction` and
  `recursivePrediction_sqrt` assume `0 < σ ≤ 1`. The definitions `residCost`, `IsAnchorRec` and
  the existence and uniqueness theorems `exists_anchorStep`, `exists_isAnchorRec`,
  `IsAnchorRec.unique` are stated for every `σ : ι → ℝ`. There `Σ⁻¹` is replaced by the guarded
  coordinatewise pseudoinverse `pinvDiag σ` (`1 / σ_α` if `σ_α ≠ 0`, and `0` if `σ_α = 0`), so a
  coordinate with `σ_α = 0` is not charged in the residual cost: this is a convention of the
  formalization outside the paper's setting, not a statement of the paper. For example in
  dimension one with `W = k = ρ = 1` and `a_t = 0`, the recursion gives `F_1 = 1` for `σ = 0`
  and `F_1 = 2` for `σ = 1` (both are checked in
  `CommunicationComplexityChecks/CubeRootRankRecursivePrediction.lean`). No division by a
  quantity that can be zero occurs in the definitions or in the constructions: the least-squares
  projection of `exists_proj_leastSquares` also uses `pinvDiag`, on the eigenvalues of `V V^T`.
* The matrices `F_i` are not defined by a formula but characterized by the predicate
  `IsAnchorRec` (the paper's defining identity for the quadratic form, with symmetry and
  attainment of the minimum); `recursivePrediction` holds for every sequence satisfying it.
  Existence and uniqueness are `exists_isAnchorRec` and `IsAnchorRec.unique`.
* The tensor norms in the cost are written through Gram matrices,
  `‖(F^{1/2})^{⊗j} M_j‖² = ∑_{t,t'} c_t c_{t'} (a_t^T F a_{t'})^j = c^T N^{∘j} c`; no tensor
  powers of matrices are defined. For `j = 3` and `F = R^T R` this is
  `cubicNormSq_anchorTest` with `cubicNormSq_eq_sum_sq`; for `j = 2` the identity is not
  proved (it is not used: only `c^T N^{∘2} c ≥ 0` is).
* `w_i` and `g_t` are defined for an arbitrary root `R_i` of `F_i` (`R_i^T R_i = F_i`), as
  `S (R_i⁻¹)^T v` and `R_i a_t`. The paper's choice is the positive square root
  (`recursivePrediction_sqrt`, where `(R_i⁻¹)^T = F_i^{-1/2}`). The identification of
  `(F_i^{1/2})⁻¹` with the square root of `T_i = F_i⁻¹` is not proved.
* The observation is the explicit `recObs`, with alphabet `RecObs r Y n`, and Part (b) is the
  quadratic form of the averaged posterior covariance: a bound on `condVar` of `⟨u, w_{j_*}⟩`
  for every vector `u`. Steps are numbered from `0` (`w i` is the paper's `w_{i+1}`).
* In the proof: `F_{i+1} ⪰ F_i` is proved directly from the minima (as in the paper) and
  `T_i ⪯ T_1`, `T_i ⪯ I` only as inequalities of quadratic forms; `E_1 ≤ 1` is
  `‖R_1⁻¹ u‖ ≤ ‖u‖`; the contraction factor `q = 8 · 10⁻⁸` is bounded by `e⁻¹⁰` (the paper:
  `e⁻¹⁶`), which gives `qⁿ ≤ r^{-10}` (the paper: `r^{-16}`), and `∑_{i<n} qⁱ ≤ 3/2`.
* The existence proof uses a square root `C` of `k N^{∘2} + k² N^{∘3}` in place of the two
  tensor components of the paper's map `𝒜_i`.

## Not proved

Nothing of the lemma is missing. Not proved: the identity
`‖(F^{1/2})^{⊗2} M_2‖² = c^T N^{∘2} c` for the quadratic tensor term and
`(F⁻¹)^{1/2} = (F^{1/2})⁻¹` (see above); that the hypothesis `tr F_1⁻¹ ≤ D` holds in the
application (it is discharged in the paper's Lemma 3.13; here only `tr F_i⁻¹ ≤ d`).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder InnerProductSpace

/-! ### The guarded coordinatewise pseudoinverse -/

section Pinv

variable {ι : Type*}

/-- **The guarded coordinatewise pseudoinverse** of the diagonal `σ`: `1 / σ_α` where
`σ_α ≠ 0`, and `0` where `σ_α = 0`. It is the diagonal of the Moore–Penrose pseudoinverse of
`diag(σ)`; for a diagonal without zero entries it is the diagonal of the ordinary inverse
(`pinvDiag_of_ne_zero`, `inv_diagonal_eq_of_ne_zero`). The zero entries are handled by the
explicit guard, not by the convention `0⁻¹ = 0`. -/
noncomputable def pinvDiag (σ : ι → ℝ) (α : ι) : ℝ :=
  if σ α = 0 then 0 else (σ α)⁻¹

theorem pinvDiag_of_eq_zero {σ : ι → ℝ} {α : ι} (h : σ α = 0) : pinvDiag σ α = 0 := by
  simp [pinvDiag, h]

theorem pinvDiag_of_ne_zero {σ : ι → ℝ} {α : ι} (h : σ α ≠ 0) : pinvDiag σ α = (σ α)⁻¹ := by
  simp [pinvDiag, h]

theorem mul_pinvDiag_of_ne_zero {σ : ι → ℝ} {α : ι} (h : σ α ≠ 0) :
    σ α * pinvDiag σ α = 1 := by
  rw [pinvDiag_of_ne_zero h, mul_inv_cancel₀ h]

/-- For a diagonal without zero entries, `diag(pinvDiag σ)` is the inverse of `diag(σ)`. -/
theorem inv_diagonal_eq_of_ne_zero [Fintype ι] [DecidableEq ι] {σ : ι → ℝ}
    (hσ : ∀ α, σ α ≠ 0) : (diagonal σ)⁻¹ = diagonal (pinvDiag σ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext α
  exact mul_pinvDiag_of_ne_zero (hσ α)

end Pinv

/-! ### Least squares and the inverse of a larger matrix -/

section LeastSquares

variable {m T : Type*} [Fintype m] [DecidableEq m] [Fintype T]

omit [Fintype m] [DecidableEq m] in
theorem eq_zero_of_mul_transpose_self_eq_zero {M : Matrix m T ℝ} (h : M * Mᵀ = 0) : M = 0 := by
  ext i j
  have h1 := congrFun (congrFun h i) i
  simp only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (M i j)).1 h1 j
    (Finset.mem_univ j)
  simpa using h2

/-- **Least squares as an orthogonal projection.** For every matrix `V` there is a symmetric
matrix `P` (the orthogonal projection onto the range of `V`) with
`min_c ‖b - V c‖² = b^T (1 - P) b` for every `b`, the minimum being attained. In the proof
`P = (V V^T) (V V^T)⁺`, the pseudoinverse being taken on the eigenvalues with the guarded
`pinvDiag` (zero eigenvalues are sent to zero explicitly). -/
theorem exists_proj_leastSquares (V : Matrix m T ℝ) :
    ∃ P : Matrix m m ℝ, Pᵀ = P ∧
      (∀ (b : m → ℝ) (c : T → ℝ), b ⬝ᵥ (1 - P) *ᵥ b ≤ (b - V *ᵥ c) ⬝ᵥ (b - V *ᵥ c)) ∧
      ∀ b : m → ℝ, ∃ c : T → ℝ, (b - V *ᵥ c) ⬝ᵥ (b - V *ᵥ c) = b ⬝ᵥ (1 - P) *ᵥ b := by
  have hA : (V * Vᵀ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  obtain ⟨U, hUtU, hUUt, hAU⟩ := exists_orthogonal_diag hA
  set lam := hA.eigenvalues with hlam
  set D : Matrix m m ℝ := diagonal fun i => lam i * pinvDiag lam i with hD
  set P : Matrix m m ℝ := U * D * Uᵀ with hP
  set X : Matrix m m ℝ := U * diagonal (fun i => pinvDiag lam i) * Uᵀ with hX
  have hAX : V * Vᵀ * X = P := by
    rw [hAU, hX, hP, hD]
    calc U * diagonal lam * Uᵀ * (U * diagonal (fun i => pinvDiag lam i) * Uᵀ)
        = U * (diagonal lam * (Uᵀ * U) * diagonal fun i => pinvDiag lam i) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUtU, Matrix.mul_one, diagonal_mul_diagonal]
  have hPA : P * (V * Vᵀ) = V * Vᵀ := by
    rw [hAU, hP, hD]
    calc U * (diagonal fun i => lam i * pinvDiag lam i) * Uᵀ * (U * diagonal lam * Uᵀ)
        = U * ((diagonal fun i => lam i * pinvDiag lam i) * (Uᵀ * U) * diagonal lam) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hUtU, Matrix.mul_one, diagonal_mul_diagonal]
          congr 3
          funext i
          by_cases hi : lam i = 0
          · simp [hi]
          · rw [mul_pinvDiag_of_ne_zero hi, one_mul]
  have hPP : P * P = P := by
    rw [hP]
    calc U * D * Uᵀ * (U * D * Uᵀ) = U * (D * (Uᵀ * U) * D) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hUtU, Matrix.mul_one, hD, diagonal_mul_diagonal]
          congr 3
          funext i
          by_cases hi : lam i = 0
          · simp [hi]
          · rw [mul_pinvDiag_of_ne_zero hi, one_mul]
  have hPt : Pᵀ = P := by
    simp only [hP, hD, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  set Q : Matrix m m ℝ := 1 - P with hQ
  have hQt : Qᵀ = Q := by rw [hQ, transpose_sub, transpose_one, hPt]
  have hQQ : Q * Q = Q := by
    rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP]
    simp
  have hQV : Q * V = 0 := by
    refine eq_zero_of_mul_transpose_self_eq_zero ?_
    rw [transpose_mul, hQt, ← Matrix.mul_assoc, Matrix.mul_assoc Q V, hQ, Matrix.sub_mul,
      Matrix.one_mul, hPA, sub_self, Matrix.zero_mul]
  -- `b^T Q b = ‖Q b‖²`
  have hquad : ∀ x : m → ℝ, x ⬝ᵥ Q *ᵥ x = (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := fun x => by
    conv_lhs => rw [← hQQ]
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hQt]
  have hPquad : ∀ x : m → ℝ, x ⬝ᵥ P *ᵥ x = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := fun x => by
    conv_lhs => rw [← hPP]
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hPt]
  refine ⟨P, hPt, fun b c => ?_, fun b => ⟨Vᵀ *ᵥ (X *ᵥ b), ?_⟩⟩
  · have h1 : Q *ᵥ (b - V *ᵥ c) = Q *ᵥ b := by
      rw [mulVec_sub, mulVec_mulVec, hQV, zero_mulVec, sub_zero]
    have h2 : (b - V *ᵥ c) ⬝ᵥ Q *ᵥ (b - V *ᵥ c) =
        (b - V *ᵥ c) ⬝ᵥ (b - V *ᵥ c) - (b - V *ᵥ c) ⬝ᵥ P *ᵥ (b - V *ᵥ c) := by
      rw [hQ, sub_mulVec, one_mulVec, dotProduct_sub]
    have h3 : 0 ≤ (b - V *ᵥ c) ⬝ᵥ P *ᵥ (b - V *ᵥ c) := by
      rw [hPquad]
      exact dotProduct_self_star_nonneg (v := P *ᵥ (b - V *ᵥ c))
    rw [hquad b, ← h1, ← hquad]
    linarith
  · have h1 : V *ᵥ (Vᵀ *ᵥ (X *ᵥ b)) = P *ᵥ b := by
      rw [mulVec_mulVec, mulVec_mulVec, ← hAX, Matrix.mul_assoc]
    have h2 : b - P *ᵥ b = Q *ᵥ b := by rw [hQ, sub_mulVec, one_mulVec]
    rw [h1, h2, hquad]

end LeastSquares

section Inverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The inverse is antitone, as quadratic forms**: for positive definite `A ≤ B`,
`v^T B⁻¹ v ≤ v^T A⁻¹ v`. -/
theorem dotProduct_inv_mulVec_anti {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : A ≤ B) (v : ι → ℝ) : v ⬝ᵥ B⁻¹ *ᵥ v ≤ v ⬝ᵥ A⁻¹ *ᵥ v := by
  have hAu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  have hBu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB.isUnit
  have hAt : Aᵀ = A := by
    have := hA.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  set x := A⁻¹ *ᵥ v with hx
  set y := B⁻¹ *ᵥ v with hy
  have hAx : A *ᵥ x = v := by rw [hx, mulVec_mulVec, Matrix.mul_nonsing_inv A hAu, one_mulVec]
  have hBy : B *ᵥ y = v := by rw [hy, mulVec_mulVec, Matrix.mul_nonsing_inv B hBu, one_mulVec]
  have hsymm : ∀ p q : ι → ℝ, p ⬝ᵥ A *ᵥ q = (A *ᵥ p) ⬝ᵥ q := fun p q => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAt]
  have h0 := hA.posSemidef.dotProduct_mulVec_nonneg (y - x)
  simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct] at h0
  rw [hAx, hsymm x y, hAx] at h0
  have h1 := dotProduct_mulVec_le_of_le h y
  rw [hBy] at h1
  have h2 := dotProduct_comm y v
  have h3 := dotProduct_comm x v
  linarith

/-- `tr F⁻¹ ≤ d` for `F ⪰ I` in dimension `d`. -/
theorem trace_inv_le_card_of_one_le {F : Matrix ι ι ℝ} (hF : F.PosDef) (h1 : 1 ≤ F) :
    F⁻¹.trace ≤ Fintype.card ι := by
  have h : ∀ α, F⁻¹ α α ≤ 1 := fun α => by
    have := dotProduct_inv_mulVec_anti PosDef.one hF h1 (Pi.single α 1)
    simpa using this
  calc F⁻¹.trace = ∑ α, F⁻¹ α α := rfl
    _ ≤ ∑ _α : ι, (1 : ℝ) := Finset.sum_le_sum fun α _ => h α
    _ = Fintype.card ι := by simp

end Inverse

/-! ### The matrices `F_i` -/

section Recursion

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T]

/-- The Gram matrix `N_{tt'} = a_t^T F a_{t'}` of the vectors `F^{1/2} a_t`. -/
def anchorGram (a : T → ι → ℝ) (F : Matrix ι ι ℝ) : Matrix T T ℝ :=
  (of a : Matrix T ι ℝ) * F * (of a : Matrix T ι ℝ)ᵀ

omit [DecidableEq ι] [Fintype T] in
theorem anchorGram_apply (a : T → ι → ℝ) (F : Matrix ι ι ℝ) (t t' : T) :
    anchorGram a F t t' = a t ⬝ᵥ F *ᵥ a t' := by
  simp only [anchorGram, Matrix.mul_apply, transpose_apply, of_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

omit [DecidableEq ι] in
theorem anchorGram_nonneg (a : T → ι → ℝ) {F : Matrix ι ι ℝ} (hF : 0 ≤ F) :
    0 ≤ anchorGram a F := by
  rw [Matrix.nonneg_iff_posSemidef] at hF ⊢
  have := hF.mul_mul_conjTranspose_same (of a : Matrix T ι ℝ)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

omit [DecidableEq ι] in
theorem anchorGram_mono (a : T → ι → ℝ) {F F' : Matrix ι ι ℝ} (h : F ≤ F') :
    anchorGram a F ≤ anchorGram a F' := by
  rw [Matrix.le_iff] at h ⊢
  have := h.mul_mul_conjTranspose_same (of a : Matrix T ι ℝ)
  rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at this

/-- The tensor part of the cost defining `F_{i+1}`:
`k ‖(F^{1/2})^{⊗2} M_2‖² + k² ‖(F^{1/2})^{⊗3} M_3‖²` for `M_j = ∑_t c_t a_t^{⊗j}`, written through
the Gram matrix `N = anchorGram a F` as `k c^T N^{∘2} c + k² c^T N^{∘3} c`
(`‖(F^{1/2})^{⊗j} M_j‖² = ∑_{t,t'} c_t c_{t'} (a_t^T F a_{t'})^j`). -/
def tensorCost (k : ℝ) (a : T → ι → ℝ) (F : Matrix ι ι ℝ) (c : T → ℝ) : ℝ :=
  k * (c ⬝ᵥ hpow (anchorGram a F) 2 *ᵥ c) + k ^ 2 * (c ⬝ᵥ hpow (anchorGram a F) 3 *ᵥ c)

/-- The residual cost `‖Σ⁺ (z - M_1)‖²` for the diagonal matrix `Σ = diag(σ)` and
`M_1 = ∑_t c_t a_t`, where `Σ⁺ = diag(pinvDiag σ)` is the guarded coordinatewise pseudoinverse.

**Convention.** The paper's `Σ` is a positive diagonal, and then this is the paper's
`‖Σ⁻¹ (z - M_1)‖²` with the ordinary inverse (`residCost_eq_of_ne_zero`,
`residCost_eq_of_pos`). The definition is made for every `σ`: a coordinate `α` with `σ_α = 0`
is *not charged* (its term is `0`, by the explicit guard in `pinvDiag`, whatever the residual
`z_α - (M_1)_α` is). This is a convention outside the paper's setting; no division by `σ_α`
occurs. -/
noncomputable def residCost (σ : ι → ℝ) (a : T → ι → ℝ) (c : T → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ α, (pinvDiag σ α * (z α - ∑ t, c t * a t α)) ^ 2

omit [DecidableEq ι] in
/-- For a diagonal without zero entries the residual cost is the sum of the squares of the
quotients `(z_α - (M_1)_α) / σ_α`. -/
theorem residCost_eq_of_ne_zero {σ : ι → ℝ} (hσ : ∀ α, σ α ≠ 0) (a : T → ι → ℝ) (c : T → ℝ)
    (z : ι → ℝ) : residCost σ a c z = ∑ α, ((z α - ∑ t, c t * a t α) / σ α) ^ 2 :=
  Finset.sum_congr rfl fun α _ => by rw [pinvDiag_of_ne_zero (hσ α), div_eq_inv_mul]

/-- **For a positive diagonal the residual cost is the paper's** `‖Σ⁻¹ (z - ∑_t c_t a_t)‖²`,
with the ordinary inverse of the matrix `Σ = diag(σ)`. -/
theorem residCost_eq_of_pos {σ : ι → ℝ} (hσ : ∀ α, 0 < σ α) (a : T → ι → ℝ) (c : T → ℝ)
    (z : ι → ℝ) :
    residCost σ a c z = ((diagonal σ)⁻¹ *ᵥ (z - ∑ t, c t • a t)) ⬝ᵥ
      ((diagonal σ)⁻¹ *ᵥ (z - ∑ t, c t • a t)) := by
  rw [inv_diagonal_eq_of_ne_zero fun α => (hσ α).ne']
  simp only [residCost, dotProduct, mulVec_diagonal, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun α _ => by ring

omit [DecidableEq ι] in
/-- A coordinate with `σ_α = 0` is not charged: if `σ = 0` the residual cost vanishes. -/
theorem residCost_zero (a : T → ι → ℝ) (c : T → ℝ) (z : ι → ℝ) :
    residCost (fun _ => 0) a c z = 0 :=
  Finset.sum_eq_zero fun α _ => by
    rw [pinvDiag_of_eq_zero (σ := fun _ => 0) (α := α) rfl, zero_mul, zero_pow two_ne_zero]

omit [DecidableEq ι] in
theorem residCost_nonneg (σ : ι → ℝ) (a : T → ι → ℝ) (c : T → ℝ) (z : ι → ℝ) :
    0 ≤ residCost σ a c z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype ι] [DecidableEq ι] in
theorem dotProduct_mulVec_nonneg_of_nonneg {A : Matrix T T ℝ} (h : 0 ≤ A) (c : T → ℝ) :
    0 ≤ c ⬝ᵥ A *ᵥ c := by
  simpa using dotProduct_mulVec_le_of_le h c

omit [DecidableEq ι] in
theorem tensorCost_nonneg {k : ℝ} (hk : 0 ≤ k) (a : T → ι → ℝ) {F : Matrix ι ι ℝ} (hF : 0 ≤ F)
    (c : T → ℝ) : 0 ≤ tensorCost k a F c := by
  have h2 := dotProduct_mulVec_nonneg_of_nonneg (hpow_nonneg (anchorGram_nonneg a hF) 2) c
  have h3 := dotProduct_mulVec_nonneg_of_nonneg (hpow_nonneg (anchorGram_nonneg a hF) 3) c
  unfold tensorCost
  positivity

omit [DecidableEq ι] in
/-- Increasing `F` in the positive semidefinite order increases the tensor cost (Schur). -/
theorem tensorCost_mono {k : ℝ} (hk : 0 ≤ k) (a : T → ι → ℝ) {F F' : Matrix ι ι ℝ} (hF : 0 ≤ F)
    (h : F ≤ F') (c : T → ℝ) : tensorCost k a F c ≤ tensorCost k a F' c := by
  have h2 := dotProduct_mulVec_le_of_le
    (hpow_le_hpow (anchorGram_nonneg a hF) (anchorGram_mono a h) 2) c
  have h3 := dotProduct_mulVec_le_of_le
    (hpow_le_hpow (anchorGram_nonneg a hF) (anchorGram_mono a h) 3) c
  unfold tensorCost
  have := mul_le_mul_of_nonneg_left h2 hk
  have := mul_le_mul_of_nonneg_left h3 (sq_nonneg k)
  linarith

/-- **The recursion defining the matrices `F_i`.** `F_0 = W²`, every `F_{i+1}` is symmetric, and
`z^T F_{i+1} z = ‖W z‖² + min_c {k ‖(F_i^{1/2})^{⊗2} M_2‖² + k² ‖(F_i^{1/2})^{⊗3} M_3‖² +
ρ ‖Σ⁻¹ (z - M_1)‖²}` for every `z`, the minimum over `c ∈ ℝ^T` being attained
(`M_j = ∑_t c_t a_t^{⊗j}`, `Σ = diag(σ)`; the paper has `ρ = r^{10}`). The tensor norms are
written through Gram matrices, see `tensorCost`.

**Convention.** The paper's `Σ` is a positive diagonal. The predicate is defined for every `σ`,
with `‖Σ⁻¹ (z - M_1)‖²` read as `residCost`: the guarded coordinatewise pseudoinverse
`pinvDiag σ` replaces `Σ⁻¹`, so coordinates with `σ_α = 0` are not charged. For a diagonal with
zero entries the predicate is therefore the recursion of the paper for the pseudoinverse, not
for an inverse; `recursivePrediction` assumes `0 < σ ≤ 1`. -/
def IsAnchorRec (k ρ : ℝ) (W : Matrix ι ι ℝ) (σ : ι → ℝ) (a : T → ι → ℝ)
    (F : ℕ → Matrix ι ι ℝ) : Prop :=
  F 0 = W * W ∧ ∀ i, (F (i + 1))ᵀ = F (i + 1) ∧ ∀ z : ι → ℝ,
    (∀ c : T → ℝ, z ⬝ᵥ F (i + 1) *ᵥ z ≤
      W *ᵥ z ⬝ᵥ W *ᵥ z + (tensorCost k a (F i) c + ρ * residCost σ a c z)) ∧
    ∃ c : T → ℝ, z ⬝ᵥ F (i + 1) *ᵥ z =
      W *ᵥ z ⬝ᵥ W *ᵥ z + (tensorCost k a (F i) c + ρ * residCost σ a c z)

omit [DecidableEq ι] in
theorem dotProduct_mul_self_mulVec {W : Matrix ι ι ℝ} (hW : Wᵀ = W) (z : ι → ℝ) :
    z ⬝ᵥ (W * W) *ᵥ z = W *ᵥ z ⬝ᵥ W *ᵥ z := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hW]

omit [Fintype ι] in
theorem transpose_eq_of_one_le {W : Matrix ι ι ℝ} (hW : 1 ≤ W) : Wᵀ = W := by
  have h := (Matrix.le_iff.1 hW).1
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one] at h
  exact sub_left_injective h

/-- `W ⪰ I` gives `‖W z‖² ≥ ‖z‖²`. -/
theorem dotProduct_le_mulVec_dotProduct_mulVec {W : Matrix ι ι ℝ} (hW : 1 ≤ W) (z : ι → ℝ) :
    z ⬝ᵥ z ≤ W *ᵥ z ⬝ᵥ W *ᵥ z := by
  have h1 := (Matrix.le_iff.1 hW).dotProduct_mulVec_nonneg z
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h1
  have h2 : 0 ≤ (W *ᵥ z - z) ⬝ᵥ (W *ᵥ z - z) := dotProduct_self_star_nonneg (v := W *ᵥ z - z)
  simp only [sub_dotProduct, dotProduct_sub] at h2
  have h3 := dotProduct_comm (W *ᵥ z) z
  linarith

namespace IsAnchorRec

variable {k ρ : ℝ} {W : Matrix ι ι ℝ} {σ : ι → ℝ} {a : T → ι → ℝ} {F : ℕ → Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem transpose_eq (h : IsAnchorRec k ρ W σ a F) (hW : Wᵀ = W) (i : ℕ) : (F i)ᵀ = F i := by
  cases i with
  | zero => rw [h.1, transpose_mul, hW]
  | succ i => exact (h.2 i).1

omit [DecidableEq ι] in
theorem isHermitian (h : IsAnchorRec k ρ W σ a F) (hW : Wᵀ = W) (i : ℕ) :
    (F i).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact h.transpose_eq hW i

omit [DecidableEq ι] in
/-- The matrices `F_i` are positive semidefinite and increasing. -/
theorem nonneg_and_le (h : IsAnchorRec k ρ W σ a F) (hk : 0 ≤ k) (hρ : 0 ≤ ρ) (hW : Wᵀ = W)
    (i : ℕ) : 0 ≤ F i ∧ F i ≤ F (i + 1) := by
  induction i with
  | zero =>
    have h0 : 0 ≤ F 0 := by
      rw [h.1, Matrix.nonneg_iff_posSemidef]
      have := posSemidef_conjTranspose_mul_self W
      rwa [conjTranspose_eq_transpose_of_trivial, hW] at this
    refine ⟨h0, le_of_forall_dotProduct_mulVec_le (h.isHermitian hW 0) (h.isHermitian hW 1)
      fun z => ?_⟩
    obtain ⟨c, hc⟩ := ((h.2 0).2 z).2
    rw [hc, h.1, dotProduct_mul_self_mulVec hW]
    have h1 := tensorCost_nonneg hk a (h.1 ▸ h0) c
    have h2 := mul_nonneg hρ (residCost_nonneg σ a c z)
    linarith
  | succ i ih =>
    refine ⟨ih.1.trans ih.2, le_of_forall_dotProduct_mulVec_le (h.isHermitian hW (i + 1))
      (h.isHermitian hW (i + 2)) fun z => ?_⟩
    obtain ⟨c, hc⟩ := ((h.2 (i + 1)).2 z).2
    rw [hc]
    have h1 := ((h.2 i).2 z).1 c
    have h2 := tensorCost_mono hk a ih.1 ih.2 c
    linarith

omit [DecidableEq ι] in
theorem nonneg (h : IsAnchorRec k ρ W σ a F) (hk : 0 ≤ k) (hρ : 0 ≤ ρ) (hW : Wᵀ = W) (i : ℕ) :
    0 ≤ F i :=
  (h.nonneg_and_le hk hρ hW i).1

omit [DecidableEq ι] in
theorem mono (h : IsAnchorRec k ρ W σ a F) (hk : 0 ≤ k) (hρ : 0 ≤ ρ) (hW : Wᵀ = W) :
    Monotone F :=
  monotone_nat_of_le_succ fun i => (h.nonneg_and_le hk hρ hW i).2

/-- `F_i ⪰ I` when `W ⪰ I`. -/
theorem one_le (h : IsAnchorRec k ρ W σ a F) (hk : 0 ≤ k) (hρ : 0 ≤ ρ) (hW : 1 ≤ W) (i : ℕ) :
    1 ≤ F i := by
  have hWt := transpose_eq_of_one_le hW
  refine le_trans ?_ (h.mono hk hρ hWt (Nat.zero_le i))
  refine le_of_forall_dotProduct_mulVec_le isHermitian_one (h.isHermitian hWt 0) fun z => ?_
  rw [h.1, dotProduct_mul_self_mulVec hWt, one_mulVec]
  exact dotProduct_le_mulVec_dotProduct_mulVec hW z

theorem posDef (h : IsAnchorRec k ρ W σ a F) (hk : 0 ≤ k) (hρ : 0 ≤ ρ) (hW : 1 ≤ W) (i : ℕ) :
    (F i).PosDef := by
  have h1 := PosDef.one.add_posSemidef (Matrix.le_iff.1 (h.one_le hk hρ hW i))
  rwa [add_sub_cancel] at h1

omit [DecidableEq ι] in
/-- The recursion determines the matrices `F_i`. -/
theorem unique {F' : ℕ → Matrix ι ι ℝ} (h : IsAnchorRec k ρ W σ a F)
    (h' : IsAnchorRec k ρ W σ a F') : F = F' := by
  funext i
  induction i with
  | zero => rw [h.1, h'.1]
  | succ i ih =>
    have hH : (F (i + 1)).IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact (h.2 i).1
    have hH' : (F' (i + 1)).IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact (h'.2 i).1
    refine le_antisymm (le_of_forall_dotProduct_mulVec_le hH hH' fun z => ?_)
      (le_of_forall_dotProduct_mulVec_le hH' hH fun z => ?_)
    · obtain ⟨c, hc⟩ := ((h'.2 i).2 z).2
      rw [hc, ← ih]
      exact ((h.2 i).2 z).1 c
    · obtain ⟨c, hc⟩ := ((h.2 i).2 z).2
      rw [hc, ih]
      exact ((h'.2 i).2 z).1 c

/-- `tr F_i⁻¹ ≤ d`: the trace hypothesis of `recursivePrediction` holds whenever `d ≤ D`. -/
theorem trace_inv_le_card (h : IsAnchorRec k ρ W σ a F) (hk : 0 ≤ k) (hρ : 0 ≤ ρ) (hW : 1 ≤ W)
    (i : ℕ) : (F i)⁻¹.trace ≤ Fintype.card ι :=
  trace_inv_le_card_of_one_le (h.posDef hk hρ hW i) (h.one_le hk hρ hW i)

end IsAnchorRec

end Recursion

/-! ### The vectors `w_i` and the binary tests -/

section Points

variable {ι T Y : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem inner_toLp_right (h : EuclideanSpace ℝ ι) (p : ι → ℝ) :
    ⟪h, (WithLp.toLp 2 p : EuclideanSpace ℝ ι)⟫_ℝ = WithLp.ofLp h ⬝ᵥ p := by
  rw [euclideanSpace_inner_eq_sum]
  rfl

omit [DecidableEq ι] in
theorem norm_sq_eq_dotProduct (h : EuclideanSpace ℝ ι) :
    ‖h‖ ^ 2 = WithLp.ofLp h ⬝ᵥ WithLp.ofLp h := by
  rw [← real_inner_self_eq_norm_sq, euclideanSpace_inner_eq_sum]
  rfl

/-- `a_t = (s - s_t) / 2` for the anchor `s = s_{t₀}`. -/
noncomputable def anchorVec (s : T → ι → ℝ) (t₀ t : T) : ι → ℝ :=
  (1 / 2 : ℝ) • (s t₀ - s t)

/-- The paper's `w_i = S T_i^{1/2} v` at the point `y`, for a root `R` of `F_i`
(`R^T R = F_i`): `S_y (R⁻¹)^T v_y` with `S_y = ⟨s_{t₀}, v_y⟩`. For the symmetric root
`R = F_i^{1/2}` this is `S_y F_i^{-1/2} v_y`. -/
noncomputable def anchorPoint (s : T → ι → ℝ) (t₀ : T) (v : Y → ι → ℝ) (R : Matrix ι ι ℝ)
    (y : Y) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 ((s t₀ ⬝ᵥ v y) • ((R⁻¹)ᵀ *ᵥ v y))

/-- The paper's `g_t = F_i^{1/2} a_t`, for a root `R` of `F_i`: `R a_t`. -/
noncomputable def anchorTest (s : T → ι → ℝ) (t₀ : T) (R : Matrix ι ι ℝ) (t : T) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (R *ᵥ anchorVec s t₀ t)

theorem mulVec_dotProduct_inv_transpose_mulVec {R : Matrix ι ι ℝ} (hR : IsUnit R.det)
    (x y : ι → ℝ) : (R *ᵥ x) ⬝ᵥ ((R⁻¹)ᵀ *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, Matrix.nonsing_inv_mul R hR,
    one_mulVec]

theorem inner_anchorTest_anchorPoint (s : T → ι → ℝ) (t₀ : T) (v : Y → ι → ℝ)
    {R : Matrix ι ι ℝ} (hR : IsUnit R.det) (t : T) (y : Y) :
    ⟪anchorTest s t₀ R t, anchorPoint s t₀ v R y⟫_ℝ =
      (s t₀ ⬝ᵥ v y) * (anchorVec s t₀ t ⬝ᵥ v y) := by
  rw [anchorPoint, inner_toLp_right, dotProduct_smul, smul_eq_mul]
  congr 1
  exact mulVec_dotProduct_inv_transpose_mulVec hR _ _

/-- The tests are binary: `⟨g_t, w_i⟩ = (1 - S ⟨s_t, v⟩) / 2 ∈ {0, 1}`. -/
theorem inner_anchorTest_anchorPoint_binary {s : T → ι → ℝ} (t₀ : T) {v : Y → ι → ℝ}
    (hs : ∀ t y, s t ⬝ᵥ v y = 1 ∨ s t ⬝ᵥ v y = -1) {R : Matrix ι ι ℝ} (hR : IsUnit R.det)
    (t : T) (y : Y) :
    ⟪anchorTest s t₀ R t, anchorPoint s t₀ v R y⟫_ℝ = 0 ∨
      ⟪anchorTest s t₀ R t, anchorPoint s t₀ v R y⟫_ℝ = 1 := by
  rw [inner_anchorTest_anchorPoint s t₀ v hR, anchorVec, smul_dotProduct, sub_dotProduct,
    smul_eq_mul]
  rcases hs t₀ y with h | h <;> rcases hs t y with h' | h' <;> rw [h, h'] <;> norm_num

theorem inner_anchorPoint (s : T → ι → ℝ) (t₀ : T) (v : Y → ι → ℝ) (R : Matrix ι ι ℝ)
    (h : EuclideanSpace ℝ ι) (y : Y) :
    ⟪h, anchorPoint s t₀ v R y⟫_ℝ = (s t₀ ⬝ᵥ v y) * ((R⁻¹ *ᵥ WithLp.ofLp h) ⬝ᵥ v y) := by
  rw [anchorPoint, inner_toLp_right, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
    vecMul_transpose]

/-- `‖w_i(y)‖² = v_y^T F_i⁻¹ v_y`. -/
theorem norm_sq_anchorPoint {s : T → ι → ℝ} (t₀ : T) {v : Y → ι → ℝ}
    (hs : ∀ t y, s t ⬝ᵥ v y = 1 ∨ s t ⬝ᵥ v y = -1) (R : Matrix ι ι ℝ) (y : Y) :
    ‖anchorPoint s t₀ v R y‖ ^ 2 = v y ⬝ᵥ (Rᵀ * R)⁻¹ *ᵥ v y := by
  have hS : (s t₀ ⬝ᵥ v y) * (s t₀ ⬝ᵥ v y) = 1 := by
    rcases hs t₀ y with h | h <;> rw [h] <;> norm_num
  rw [norm_sq_eq_dotProduct]
  show ((s t₀ ⬝ᵥ v y) • ((R⁻¹)ᵀ *ᵥ v y)) ⬝ᵥ ((s t₀ ⬝ᵥ v y) • ((R⁻¹)ᵀ *ᵥ v y)) = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hS, one_mul,
    dotProduct_mulVec _ (R⁻¹)ᵀ, vecMul_transpose, mulVec_mulVec, Matrix.mul_inv_rev,
    ← transpose_nonsing_inv, dotProduct_comm]

variable [Fintype T]

omit [DecidableEq ι] in
/-- The Gram matrix of the tests `g_t = R a_t` is `anchorGram a (R^T R)`, so the norm of the
cubic tensor is the cubic term of the cost. -/
theorem cubicNormSq_anchorTest (s : T → ι → ℝ) (t₀ : T) (R : Matrix ι ι ℝ) (c : T → ℝ) :
    cubicNormSq c (anchorTest s t₀ R) =
      c ⬝ᵥ hpow (anchorGram (anchorVec s t₀) (Rᵀ * R)) 3 *ᵥ c := by
  have h : ∀ t t', ⟪anchorTest s t₀ R t, anchorTest s t₀ R t'⟫_ℝ =
      anchorGram (anchorVec s t₀) (Rᵀ * R) t t' := fun t t' => by
    rw [anchorGram_apply, ← mulVec_mulVec, dotProduct_mulVec _ Rᵀ, vecMul_transpose, anchorTest,
      inner_toLp_right]
    rfl
  simp only [cubicNormSq, h, dotProduct, mulVec, hpow_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring

end Points

/-! ### The recursion step and the lemma -/

section Main

variable {ι T Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [Fintype Y]

/-- A root of a positive definite matrix is invertible. -/
theorem isUnit_det_of_transpose_mul_self {R F : Matrix ι ι ℝ} (hR : Rᵀ * R = F)
    (hF : F.PosDef) : IsUnit R.det := by
  have h := hF.det_pos
  rw [← hR, det_mul, det_transpose] at h
  exact isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at h

/-- **The coefficients for one step.** For every `i` and every vector `h` there are coefficients
`c` (a minimizer in the definition of `F_{i+1}` at `z = R_{i+1}⁻¹ h`) with
`‖∑_t c_t g_t^{⊗3}‖_HS² ≤ ‖h‖² / k²`, `g_t = R_i a_t`, and
`E[(⟨h, w_{i+1}⟩ - ⟨∑_t c_t g_t, w_i⟩)²] ≤ ‖h‖² / ρ`. -/
theorem IsAnchorRec.exists_step {k ρ : ℝ} {W : Matrix ι ι ℝ} {σ : ι → ℝ} {s : T → ι → ℝ}
    {t₀ : T} {F : ℕ → Matrix ι ι ℝ} (hF : IsAnchorRec k ρ W σ (anchorVec s t₀) F) (hk : 0 < k)
    (hρ : 0 < ρ) (hW : 1 ≤ W) (hσ : ∀ α, 0 < σ α ∧ σ α ≤ 1) {μ : Y → ℝ} {v : Y → ι → ℝ}
    (hiso : moment μ v = 1) (hs : ∀ t y, s t ⬝ᵥ v y = 1 ∨ s t ⬝ᵥ v y = -1)
    {R : ℕ → Matrix ι ι ℝ} (hR : ∀ i, (R i)ᵀ * R i = F i) (i : ℕ) (h : EuclideanSpace ℝ ι) :
    ∃ c : T → ℝ, cubicNormSq c (anchorTest s t₀ (R i)) ≤ 1 / k ^ 2 * ‖h‖ ^ 2 ∧
      ∑ y, μ y * (⟪h, anchorPoint s t₀ v (R (i + 1)) y⟫_ℝ -
        ⟪∑ t, c t • anchorTest s t₀ (R i) t, anchorPoint s t₀ v (R i) y⟫_ℝ) ^ 2 ≤
        1 / ρ * ‖h‖ ^ 2 := by
  have hWt := transpose_eq_of_one_le hW
  have hdet : ∀ i, IsUnit (R i).det := fun i =>
    isUnit_det_of_transpose_mul_self (hR i) (hF.posDef hk.le hρ.le hW i)
  set z : ι → ℝ := (R (i + 1))⁻¹ *ᵥ WithLp.ofLp h with hz
  have hRz : R (i + 1) *ᵥ z = WithLp.ofLp h := by
    rw [hz, mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet (i + 1)), one_mulVec]
  have hzF : z ⬝ᵥ F (i + 1) *ᵥ z = ‖h‖ ^ 2 := by
    rw [← hR (i + 1), ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hRz,
      norm_sq_eq_dotProduct]
  obtain ⟨c, hc⟩ := ((hF.2 i).2 z).2
  rw [hzF] at hc
  have hFi := hF.nonneg hk.le hρ.le hWt i
  have hA := dotProduct_mulVec_nonneg_of_nonneg
    (hpow_nonneg (anchorGram_nonneg (anchorVec s t₀) hFi) 2) c
  have hB := dotProduct_mulVec_nonneg_of_nonneg
    (hpow_nonneg (anchorGram_nonneg (anchorVec s t₀) hFi) 3) c
  have hres := residCost_nonneg σ (anchorVec s t₀) c z
  have hWz : 0 ≤ W *ᵥ z ⬝ᵥ W *ᵥ z := dotProduct_self_star_nonneg (v := W *ᵥ z)
  unfold tensorCost at hc
  have hkA := mul_nonneg hk.le hA
  have hkB := mul_nonneg (sq_nonneg k) hB
  have hρres := mul_nonneg hρ.le hres
  refine ⟨c, ?_, ?_⟩
  · rw [cubicNormSq_anchorTest, hR i, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · set x : ι → ℝ := fun α => z α - ∑ t, c t * anchorVec s t₀ t α with hx
    have hxv : ∀ y, x ⬝ᵥ v y = z ⬝ᵥ v y - ∑ t, c t * (anchorVec s t₀ t ⬝ᵥ v y) := by
      intro y
      simp only [dotProduct, hx, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
        Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun α _ => by ring
    have key : ∀ y, μ y * (⟪h, anchorPoint s t₀ v (R (i + 1)) y⟫_ℝ -
        ⟪∑ t, c t • anchorTest s t₀ (R i) t, anchorPoint s t₀ v (R i) y⟫_ℝ) ^ 2 =
        μ y * (x ⬝ᵥ v y) ^ 2 := by
      intro y
      have hS : (s t₀ ⬝ᵥ v y) ^ 2 = 1 := by
        rcases hs t₀ y with h | h <;> rw [h] <;> norm_num
      rw [inner_anchorPoint, sum_inner]
      simp only [inner_smul_left, conj_trivial, inner_anchorTest_anchorPoint s t₀ v (hdet i)]
      have e : (s t₀ ⬝ᵥ v y) * (z ⬝ᵥ v y) -
          ∑ t, c t * ((s t₀ ⬝ᵥ v y) * (anchorVec s t₀ t ⬝ᵥ v y)) =
          (s t₀ ⬝ᵥ v y) * (x ⬝ᵥ v y) := by
        rw [hxv, mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [← hz, e, mul_pow, hS, one_mul]
    simp only [key]
    rw [← dotProduct_moment_mulVec, hiso, one_mulVec]
    have h1 : x ⬝ᵥ x ≤ residCost σ (anchorVec s t₀) c z := by
      rw [residCost_eq_of_ne_zero fun α => (hσ α).1.ne']
      simp only [dotProduct]
      refine Finset.sum_le_sum fun α _ => ?_
      obtain ⟨hσ0, hσ1⟩ := hσ α
      have hxα : z α - ∑ t, c t * anchorVec s t₀ t α = x α := rfl
      rw [hxα, div_pow, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (x α))
        (sub_nonneg.2 (pow_le_one₀ hσ0.le hσ1 : σ α ^ 2 ≤ 1))]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hρ]
    nlinarith

variable [DecidableEq Y]

/-- **Recursive prediction at one anchor, general parameters.** Let `r ≥ 2`, `μ` a probability
law on at most `2^r` points, `v_y ∈ ℝ^d` with `d ≤ r + 1`, `E[v v^T] = I`, `‖v_y‖ ≤ r^{10}`,
vectors `s_t` with `⟨s_t, v_y⟩ = ±1`, an anchor `s_{t₀}`, `W ⪰ I`, `0 < σ ≤ 1`, `k, ρ > 0`,
`F` the matrices of `IsAnchorRec` and `R_i` roots of `F_i` (`R_i^T R_i = F_i`). Let `L ≥ 1` and
`tr F_1⁻¹ ≤ D`. For the observation `Z` obtained after `n` steps from the vectors
`w_i = S (R_i⁻¹)^T v`, `i = 1, …, n`:
`I(Y; Z) ≤ n · 28 (1 + D / L) log²(2r)`, and the averaged posterior covariance of `w_{n+1}` given
`Z` is at most `(qⁿ + (2 / ρ) ∑_{i<n} qⁱ) I` with `q = 8 L² / k²`. -/
theorem IsAnchorRec.recObs_bounds {r : ℕ} (hr : 2 ≤ r) {μ : Y → ℝ} (hμ : IsLaw μ)
    (hY : Fintype.card Y ≤ 2 ^ r) (hι : Fintype.card ι ≤ r + 1) {v : Y → ι → ℝ}
    (hiso : moment μ v = 1) (hv : ∀ y, v y ⬝ᵥ v y ≤ ((r : ℝ) ^ 10) ^ 2) {s : T → ι → ℝ}
    (hs : ∀ t y, s t ⬝ᵥ v y = 1 ∨ s t ⬝ᵥ v y = -1) {t₀ : T} {k ρ : ℝ} (hk : 0 < k)
    (hρ : 0 < ρ) {W : Matrix ι ι ℝ} (hW : 1 ≤ W) {σ : ι → ℝ} (hσ : ∀ α, 0 < σ α ∧ σ α ≤ 1)
    {F : ℕ → Matrix ι ι ℝ} (hF : IsAnchorRec k ρ W σ (anchorVec s t₀) F)
    {R : ℕ → Matrix ι ι ℝ} (hR : ∀ i, (R i)ᵀ * R i = F i) {L D : ℝ} (hL : 1 ≤ L)
    (hD : (F 1)⁻¹.trace ≤ D) (n : ℕ) :
    mutualInfo (recObs r μ (fun i => anchorPoint s t₀ v (R (i + 1))) L n) ≤
        n * (28 * (1 + D / L) * Real.log (2 * r) ^ 2) ∧
      ∀ u : EuclideanSpace ℝ ι,
        condVar (recObs r μ (fun i => anchorPoint s t₀ v (R (i + 1))) L n)
            (fun y => ⟪u, anchorPoint s t₀ v (R (n + 1)) y⟫_ℝ) ≤
          ((8 * L ^ 2 * (1 / k ^ 2)) ^ n +
            2 * (1 / ρ) * ∑ i ∈ Finset.range n, (8 * L ^ 2 * (1 / k ^ 2)) ^ i) * ‖u‖ ^ 2 := by
  have hWt := transpose_eq_of_one_le hW
  have hL0 : 0 < L := by linarith
  have hpd : ∀ i, (F i).PosDef := hF.posDef hk.le hρ.le hW
  have hdet : ∀ i, IsUnit (R i).det := fun i => isUnit_det_of_transpose_mul_self (hR i) (hpd i)
  set w : ℕ → Y → EuclideanSpace ℝ ι := fun i => anchorPoint s t₀ v (R (i + 1)) with hwdef
  have hnorm : ∀ i y, ‖w i y‖ ^ 2 = v y ⬝ᵥ (F (i + 1))⁻¹ *ᵥ v y := fun i y => by
    rw [hwdef, norm_sq_anchorPoint t₀ hs, hR]
  have hw : ∀ i y, ‖w i y‖ ≤ (r : ℝ) ^ 10 := by
    intro i y
    have h1 := dotProduct_inv_mulVec_anti PosDef.one (hpd (i + 1))
      (hF.one_le hk.le hρ.le hW (i + 1)) (v y)
    rw [inv_one, one_mulVec, ← hnorm] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      (h1.trans (hv y))
  have hD' : ∀ i, ∑ y, μ y * ‖w i y‖ ^ 2 ≤ D := by
    intro i
    refine le_trans ?_ hD
    rw [← Matrix.mul_one (F 1)⁻¹, ← hiso, trace_mul_moment]
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 y)
    rw [hnorm]
    exact dotProduct_inv_mulVec_anti (hpd 1) (hpd (i + 1))
      (hF.mono hk.le hρ.le hWt (Nat.le_add_left 1 i)) (v y)
  refine ⟨mutualInfo_recObs_le hr hμ hY hι w hw hL hD' n, fun u => ?_⟩
  have h0 : ∀ u : EuclideanSpace ℝ ι, ∑ y, μ y * ⟪u, w 0 y⟫_ℝ ^ 2 ≤ 1 * ‖u‖ ^ 2 := by
    intro u
    set x : ι → ℝ := (R 1)⁻¹ *ᵥ WithLp.ofLp u with hx
    have hRx : R 1 *ᵥ x = WithLp.ofLp u := by
      rw [hx, mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet 1), one_mulVec]
    have hterm : ∀ y, μ y * ⟪u, w 0 y⟫_ℝ ^ 2 = μ y * (x ⬝ᵥ v y) ^ 2 := by
      intro y
      have hS : (s t₀ ⬝ᵥ v y) ^ 2 = 1 := by
        rcases hs t₀ y with h | h <;> rw [h] <;> norm_num
      rw [hwdef]
      simp only [zero_add]
      rw [inner_anchorPoint, mul_pow, hS, one_mul]
    simp only [hterm]
    rw [← dotProduct_moment_mulVec, hiso, one_mulVec, one_mul, norm_sq_eq_dotProduct, ← hRx]
    have h1 := dotProduct_mulVec_le_of_le (hF.one_le hk.le hρ.le hW 1) x
    rw [one_mulVec, ← hR 1, ← mulVec_mulVec, dotProduct_mulVec x (R 1)ᵀ, vecMul_transpose] at h1
    exact h1
  have h := condVar_recObs_le (r := r) hμ.1 w hL0 (fun i => anchorTest s t₀ (R (i + 1)))
    (fun i t y => inner_anchorTest_anchorPoint_binary t₀ hs (hdet (i + 1)) t y)
    zero_le_one (by positivity : (0 : ℝ) ≤ 1 / k ^ 2) (by positivity : (0 : ℝ) ≤ 1 / ρ) h0
    (fun i h => hF.exists_step hk hρ hW hσ hiso hs hR (i + 1) h) n u
  rwa [mul_one] at h

end Main

/-! ### The paper's parameters -/

section Parameters

/-- The paper's `k = 10⁴ r^{1/3}`. -/
noncomputable def cubeK (r : ℕ) : ℝ := 10 ^ 4 * (r : ℝ) ^ (1 / 3 : ℝ)

/-- The paper's `D = 10⁸ r / k`. -/
noncomputable def cubeD (r : ℕ) : ℝ := 10 ^ 8 * r / cubeK r

/-- The paper's `L = D / k`. -/
noncomputable def cubeL (r : ℕ) : ℝ := cubeD r / cubeK r

/-- For `r ≥ 1`: `k ≥ 1`, `L = r^{1/3} ≥ 1`, `D / L = k`, and the contraction factor
`8 (L / k)²` is `8 · 10⁻⁸`. -/
theorem cube_params {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ cubeK r ∧ 1 ≤ cubeL r ∧ cubeD r / cubeL r = cubeK r ∧
      8 * cubeL r ^ 2 * (1 / cubeK r ^ 2) = 8 / 10 ^ 8 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set x : ℝ := (r : ℝ) ^ (1 / 3 : ℝ) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hr' (by norm_num)
  have hx3 : x ^ 3 = r := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hK : cubeK r = 10 ^ 4 * x := rfl
  have hD : cubeD r = 10 ^ 4 * x ^ 2 := by
    rw [cubeD, hK, ← hx3]
    field_simp
  have hL : cubeL r = x := by
    rw [cubeL, hD, hK]
    field_simp
  refine ⟨by rw [hK]; nlinarith, by rw [hL]; exact hx1, ?_, ?_⟩
  · rw [hD, hL, hK]
    field_simp
  · rw [hL, hK]
    field_simp

/-- `8 · 10⁻⁸ ≤ e⁻¹⁰`. -/
theorem contraction_le_exp : (8 / 10 ^ 8 : ℝ) ≤ Real.exp (-10) := by
  have h1 : Real.exp 10 = Real.exp 1 ^ 10 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h2 : Real.exp 1 ^ 10 ≤ (2.72 : ℝ) ^ 10 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) 10
  rw [Real.exp_neg, h1, le_inv_comm₀ (by positivity) (by positivity)]
  refine h2.trans ?_
  norm_num

end Parameters

/-! ### The lemma with the paper's parameters -/

section Lemma

variable {ι T Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [Fintype Y] [DecidableEq Y]

/-- **Recursive prediction at one anchor** (Song–Zhang). Let `r ≥ 2` and let `μ` be a
probability law on at most `2^r` points. Let `v_y ∈ ℝ^d`, `d ≤ r + 1`, with `E[v v^T] = I_d` and
`‖v_y‖ ≤ r^{10}`, let `(s_t)` be a finite list of vectors with `⟨s_t, v_y⟩ ∈ {-1, 1}`, `s_{t₀}`
the anchor, `a_t = (s_{t₀} - s_t) / 2`, `k = 10⁴ r^{1/3}`, `D = 10⁸ r / k`, `L = D / k`. Let
`W ⪰ I`, `Σ = diag(σ)` with `0 < σ ≤ 1`, and let `F_i` be the matrices defined by the recursion
`IsAnchorRec` with `ρ = r^{10}`, `R_i` roots of `F_i` (`R_i^T R_i = F_i`) and
`w_i = S (R_i⁻¹)^T v`, `S = ⟨s_{t₀}, v⟩`. Suppose `tr F_1⁻¹ ≤ D`. Then the observation `Z`
obtained by composing, for `i = 1, …, ⌈log r⌉`, the observation with dyadic bins for `w_i` on the
fibers of the previous ones satisfies

* (a) `I(Y; Z) ≤ 112 k log³(2r)`;
* (b) the averaged posterior covariance of `w_{j_*}`, `j_* = 1 + ⌈log r⌉`, is at most
  `4 r^{-10} I`: `E[Var(⟨u, w_{j_*}⟩ ∣ Z)] ≤ 4 r^{-10} ‖u‖²` for every `u`. -/
theorem recursivePrediction {r : ℕ} (hr : 2 ≤ r) {μ : Y → ℝ} (hμ : IsLaw μ)
    (hY : Fintype.card Y ≤ 2 ^ r) (hι : Fintype.card ι ≤ r + 1) {v : Y → ι → ℝ}
    (hiso : moment μ v = 1) (hv : ∀ y, v y ⬝ᵥ v y ≤ ((r : ℝ) ^ 10) ^ 2) {s : T → ι → ℝ}
    (hs : ∀ t y, s t ⬝ᵥ v y = 1 ∨ s t ⬝ᵥ v y = -1) {t₀ : T} {W : Matrix ι ι ℝ} (hW : 1 ≤ W)
    {σ : ι → ℝ} (hσ : ∀ α, 0 < σ α ∧ σ α ≤ 1) {F : ℕ → Matrix ι ι ℝ}
    (hF : IsAnchorRec (cubeK r) ((r : ℝ) ^ 10) W σ (anchorVec s t₀) F)
    {R : ℕ → Matrix ι ι ℝ} (hR : ∀ i, (R i)ᵀ * R i = F i)
    (hD : (F 1)⁻¹.trace ≤ cubeD r) :
    mutualInfo (recObs r μ (fun i => anchorPoint s t₀ v (R (i + 1))) (cubeL r)
        ⌈Real.log r⌉₊) ≤ 112 * cubeK r * Real.log (2 * r) ^ 3 ∧
      ∀ u : EuclideanSpace ℝ ι,
        condVar (recObs r μ (fun i => anchorPoint s t₀ v (R (i + 1))) (cubeL r) ⌈Real.log r⌉₊)
            (fun y => ⟪u, anchorPoint s t₀ v (R (⌈Real.log r⌉₊ + 1)) y⟫_ℝ) ≤
          4 / (r : ℝ) ^ 10 * ‖u‖ ^ 2 := by
  obtain ⟨hK1, hL1, hDL, hq⟩ := cube_params (by omega : 1 ≤ r)
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  set n := ⌈Real.log r⌉₊ with hn
  set l := Real.log (2 * r) with hl
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hlog2 := Real.log_two_gt_d9
  have hl' : l = Real.log 2 + Real.log r := by
    rw [hl, Real.log_mul (by norm_num) hr0.ne']
  obtain ⟨h1, h2⟩ := hF.recObs_bounds hr hμ hY hι hiso hv hs (by linarith) (by positivity) hW hσ
    hR hL1 hD n
  refine ⟨?_, fun u => ?_⟩
  · refine h1.trans ?_
    rw [hDL]
    have hn1 : (n : ℝ) ≤ 2 * l := by
      have := Nat.ceil_lt_add_one hlogr
      rw [hl']
      linarith
    have hl0 : 0 ≤ l := by rw [hl']; linarith
    have hB : 28 * (1 + cubeK r) * l ^ 2 ≤ 56 * cubeK r * l ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg l)
    calc (n : ℝ) * (28 * (1 + cubeK r) * l ^ 2) ≤ 2 * l * (56 * cubeK r * l ^ 2) :=
          mul_le_mul hn1 hB (by positivity) (by positivity)
      _ = 112 * cubeK r * l ^ 3 := by ring
  · refine (h2 u).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [hq]
    set q : ℝ := 8 / 10 ^ 8 with hqdef
    clear_value q
    have hq0 : 0 ≤ q := by rw [hqdef]; positivity
    have hsum : ∑ i ∈ Finset.range n, q ^ i ≤ 3 / 2 := by
      have hg := geom_sum_mul_neg q n
      have hS0 : 0 ≤ ∑ i ∈ Finset.range n, q ^ i :=
        Finset.sum_nonneg fun i _ => pow_nonneg hq0 i
      have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
      have hq1 : q ≤ 1 / 3 := by rw [hqdef]; norm_num
      have h3 := (mul_le_mul_of_nonneg_left (by linarith : (2 / 3 : ℝ) ≤ 1 - q) hS0).trans_eq hg
      generalize ∑ i ∈ Finset.range n, q ^ i = S at h3 ⊢
      linarith
    have hpow : q ^ n ≤ 1 / (r : ℝ) ^ 10 := by
      calc q ^ n ≤ Real.exp (-10) ^ n := pow_le_pow_left₀ hq0 (hqdef ▸ contraction_le_exp) n
        _ = Real.exp (n * (-10)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (-((10 : ℕ) * Real.log r)) := by
            refine Real.exp_le_exp.2 ?_
            have := Nat.le_ceil (Real.log r)
            push_cast
            linarith
        _ = 1 / (r : ℝ) ^ 10 := by
            rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hr0, one_div]
    have hr10 : (0 : ℝ) < 1 / (r : ℝ) ^ 10 := by positivity
    calc q ^ n + 2 * (1 / (r : ℝ) ^ 10) * ∑ i ∈ Finset.range n, q ^ i
        ≤ 1 / (r : ℝ) ^ 10 + 2 * (1 / (r : ℝ) ^ 10) * (3 / 2) := by
          have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * (1 / (r : ℝ) ^ 10))
          linarith
      _ = 4 / (r : ℝ) ^ 10 := by ring

/-- A positive semidefinite matrix is `R^T R` for its positive square root `R`. -/
theorem transpose_sqrt_mul_sqrt {F : Matrix ι ι ℝ} (hF : 0 ≤ F) :
    (CFC.sqrt F)ᵀ * CFC.sqrt F = F := by
  have hH := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg F)).1
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hH
  rw [hH]
  exact CFC.sqrt_mul_sqrt_self F hF

/-- **Recursive prediction at one anchor, with the positive square roots** `R_i = F_i^{1/2}`,
so that `w_i = S F_i^{-1/2} v = S T_i^{1/2} v` as in the paper. See `recursivePrediction`. -/
theorem recursivePrediction_sqrt {r : ℕ} (hr : 2 ≤ r) {μ : Y → ℝ} (hμ : IsLaw μ)
    (hY : Fintype.card Y ≤ 2 ^ r) (hι : Fintype.card ι ≤ r + 1) {v : Y → ι → ℝ}
    (hiso : moment μ v = 1) (hv : ∀ y, v y ⬝ᵥ v y ≤ ((r : ℝ) ^ 10) ^ 2) {s : T → ι → ℝ}
    (hs : ∀ t y, s t ⬝ᵥ v y = 1 ∨ s t ⬝ᵥ v y = -1) {t₀ : T} {W : Matrix ι ι ℝ} (hW : 1 ≤ W)
    {σ : ι → ℝ} (hσ : ∀ α, 0 < σ α ∧ σ α ≤ 1) {F : ℕ → Matrix ι ι ℝ}
    (hF : IsAnchorRec (cubeK r) ((r : ℝ) ^ 10) W σ (anchorVec s t₀) F)
    (hD : (F 1)⁻¹.trace ≤ cubeD r) :
    mutualInfo (recObs r μ (fun i => anchorPoint s t₀ v (CFC.sqrt (F (i + 1)))) (cubeL r)
        ⌈Real.log r⌉₊) ≤ 112 * cubeK r * Real.log (2 * r) ^ 3 ∧
      ∀ u : EuclideanSpace ℝ ι,
        condVar (recObs r μ (fun i => anchorPoint s t₀ v (CFC.sqrt (F (i + 1)))) (cubeL r)
            ⌈Real.log r⌉₊)
            (fun y => ⟪u, anchorPoint s t₀ v (CFC.sqrt (F (⌈Real.log r⌉₊ + 1))) y⟫_ℝ) ≤
          4 / (r : ℝ) ^ 10 * ‖u‖ ^ 2 :=
  recursivePrediction hr hμ hY hι hiso hv hs hW hσ hF
    (R := fun i => CFC.sqrt (F i))
    (fun i => transpose_sqrt_mul_sqrt (hF.nonneg
      (le_trans zero_le_one (cube_params (by omega : 1 ≤ r)).1) (by positivity)
      (transpose_eq_of_one_le hW) i)) hD

end Lemma

/-! ### Existence of the matrices `F_i` -/

section Existence

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

/-- **One step of the recursion exists**: for positive semidefinite `F` the minimum over `c` is
a quadratic form in `z`. With `𝒜 c = (C c, √ρ Σ⁺ M_1)`, `C^T C = k N^{∘2} + k² N^{∘3}`, and
`ℬ z = (0, √ρ Σ⁺ z)`, the minimum is `‖(1 - 𝒫) ℬ z‖²` for the orthogonal projection `𝒫` onto
the range of `𝒜`, and `F' = W^T W + ℬ^T (1 - 𝒫) ℬ`. Here `Σ⁺ = diag(pinvDiag σ)` is the guarded
coordinatewise pseudoinverse of `residCost` (the inverse `Σ⁻¹` for a positive diagonal); the
construction takes reciprocals only of nonzero diagonal entries. -/
theorem exists_anchorStep {k ρ : ℝ} (hk : 0 ≤ k) (hρ : 0 ≤ ρ) (W : Matrix ι ι ℝ) (σ : ι → ℝ)
    (a : T → ι → ℝ) {F : Matrix ι ι ℝ} (hF : 0 ≤ F) :
    ∃ F' : Matrix ι ι ℝ, 0 ≤ F' ∧ F'ᵀ = F' ∧ ∀ z : ι → ℝ,
      (∀ c : T → ℝ, z ⬝ᵥ F' *ᵥ z ≤
        W *ᵥ z ⬝ᵥ W *ᵥ z + (tensorCost k a F c + ρ * residCost σ a c z)) ∧
      ∃ c : T → ℝ, z ⬝ᵥ F' *ᵥ z =
        W *ᵥ z ⬝ᵥ W *ᵥ z + (tensorCost k a F c + ρ * residCost σ a c z) := by
  set N := anchorGram a F with hN
  set Q : Matrix T T ℝ := k • hpow N 2 + k ^ 2 • hpow N 3 with hQ
  have hQ0 : 0 ≤ Q :=
    add_nonneg (smul_nonneg_of_nonneg hk (hpow_nonneg (anchorGram_nonneg a hF) 2))
      (smul_nonneg_of_nonneg (sq_nonneg k) (hpow_nonneg (anchorGram_nonneg a hF) 3))
  set C := CFC.sqrt Q with hC
  have hCC : Cᵀ * C = Q := transpose_sqrt_mul_sqrt hQ0
  have htc : ∀ c : T → ℝ, tensorCost k a F c = (C *ᵥ c) ⬝ᵥ (C *ᵥ c) := fun c => by
    have h : (C *ᵥ c) ⬝ᵥ (C *ᵥ c) = c ⬝ᵥ Q *ᵥ c := by
      rw [← hCC, ← mulVec_mulVec, dotProduct_mulVec c Cᵀ, vecMul_transpose]
    rw [h, hQ, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul]
    rfl
  set d : ι → ℝ := fun α => √ρ * pinvDiag σ α with hd
  set V : Matrix (T ⊕ ι) T ℝ := fromRows C (of fun α t => d α * a t α) with hV
  set B : Matrix (T ⊕ ι) ι ℝ := fromRows 0 (diagonal d) with hB
  have hcost : ∀ (z : ι → ℝ) (c : T → ℝ), (B *ᵥ z - V *ᵥ c) ⬝ᵥ (B *ᵥ z - V *ᵥ c) =
      tensorCost k a F c + ρ * residCost σ a c z := by
    intro z c
    rw [htc, hB, hV, fromRows_mulVec, fromRows_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr,
      zero_mulVec, Pi.zero_apply, zero_sub, neg_mul_neg]
    congr 1
    rw [residCost, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 : (diagonal d *ᵥ z) α = d α * z α := mulVec_diagonal d z α
    have h2 : ((of fun α t => d α * a t α : Matrix ι T ℝ) *ᵥ c) α =
        d α * ∑ t, c t * a t α := by
      simp only [mulVec, dotProduct, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h1, h2, hd]
    have h3 := Real.mul_self_sqrt hρ
    generalize √ρ = sr at h3 ⊢
    rw [← h3]
    ring
  obtain ⟨P, hPt, hPle, hPeq⟩ := exists_proj_leastSquares V
  set F' : Matrix ι ι ℝ := Wᵀ * W + Bᵀ * (1 - P) * B with hF'
  have hquad : ∀ z : ι → ℝ, z ⬝ᵥ F' *ᵥ z =
      W *ᵥ z ⬝ᵥ W *ᵥ z + (B *ᵥ z) ⬝ᵥ (1 - P) *ᵥ (B *ᵥ z) := fun z => by
    rw [hF', add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec z Wᵀ,
      vecMul_transpose, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z Bᵀ,
      vecMul_transpose]
  have hF't : F'ᵀ = F' := by
    rw [hF']
    simp only [transpose_add, transpose_mul, transpose_transpose, transpose_sub, transpose_one,
      hPt, Matrix.mul_assoc]
  have hspec : ∀ z : ι → ℝ,
      (∀ c : T → ℝ, z ⬝ᵥ F' *ᵥ z ≤
        W *ᵥ z ⬝ᵥ W *ᵥ z + (tensorCost k a F c + ρ * residCost σ a c z)) ∧
      ∃ c : T → ℝ, z ⬝ᵥ F' *ᵥ z =
        W *ᵥ z ⬝ᵥ W *ᵥ z + (tensorCost k a F c + ρ * residCost σ a c z) := by
    intro z
    refine ⟨fun c => ?_, ?_⟩
    · rw [hquad, ← hcost]
      exact add_le_add le_rfl (hPle _ c)
    · obtain ⟨c, hc⟩ := hPeq (B *ᵥ z)
      exact ⟨c, by rw [hquad, ← hcost, hc]⟩
  refine ⟨F', ?_, hF't, hspec⟩
  rw [Matrix.nonneg_iff_posSemidef]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hF't]) fun z => ?_
  obtain ⟨c, hc⟩ := (hspec z).2
  rw [star_trivial, hc]
  have h1 : 0 ≤ W *ᵥ z ⬝ᵥ W *ᵥ z := dotProduct_self_star_nonneg (v := W *ᵥ z)
  have h2 := tensorCost_nonneg hk a hF c
  have h3 := mul_nonneg hρ (residCost_nonneg σ a c z)
  linarith

/-- **The matrices `F_i` exist**: for `k, ρ ≥ 0` and symmetric `W` there is a sequence
satisfying the recursion `IsAnchorRec`.

**Convention.** The paper's setting is a positive diagonal `σ`; there `IsAnchorRec` is the
paper's recursion with `Σ⁻¹` (`residCost_eq_of_pos`). The theorem is stated for every `σ`: for a
diagonal with zero entries the recursion is the one with the guarded coordinatewise
pseudoinverse `pinvDiag σ` (see `residCost`, `IsAnchorRec`), in which the coordinates with
`σ_α = 0` are not charged, and the sequence depends on that convention. For example in
dimension one with `W = k = ρ = 1`, `a_t = 0`: `F_1 = 1` for `σ = 0` and `F_1 = 2` for `σ = 1`.
`recursivePrediction` assumes `0 < σ ≤ 1`. -/
theorem exists_isAnchorRec {k ρ : ℝ} (hk : 0 ≤ k) (hρ : 0 ≤ ρ) {W : Matrix ι ι ℝ}
    (hW : Wᵀ = W) (σ : ι → ℝ) (a : T → ι → ℝ) : ∃ F, IsAnchorRec k ρ W σ a F := by
  have step : ∀ G : {G : Matrix ι ι ℝ // 0 ≤ G}, ∃ G' : {G' : Matrix ι ι ℝ // 0 ≤ G'},
      G'.1ᵀ = G'.1 ∧ ∀ z : ι → ℝ,
        (∀ c : T → ℝ, z ⬝ᵥ G'.1 *ᵥ z ≤
          W *ᵥ z ⬝ᵥ W *ᵥ z + (tensorCost k a G.1 c + ρ * residCost σ a c z)) ∧
        ∃ c : T → ℝ, z ⬝ᵥ G'.1 *ᵥ z =
          W *ᵥ z ⬝ᵥ W *ᵥ z + (tensorCost k a G.1 c + ρ * residCost σ a c z) := fun G => by
    obtain ⟨F', h0, h1, h2⟩ := exists_anchorStep hk hρ W σ a G.2
    exact ⟨⟨F', h0⟩, h1, h2⟩
  choose next hnext using step
  have h00 : (0 : Matrix ι ι ℝ) ≤ W * W := by
    rw [Matrix.nonneg_iff_posSemidef]
    have := posSemidef_conjTranspose_mul_self W
    rwa [conjTranspose_eq_transpose_of_trivial, hW] at this
  exact ⟨fun i => (Nat.rec (motive := fun _ => {G : Matrix ι ι ℝ // 0 ≤ G}) ⟨W * W, h00⟩
    (fun _ G => next G) i).1, rfl, fun i => hnext _⟩

end Existence

end CommunicationComplexity.CubeRootRank
