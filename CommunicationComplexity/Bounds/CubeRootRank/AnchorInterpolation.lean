import CommunicationComplexity.Bounds.CubeRootRank.RecursivePrediction
import CommunicationComplexity.Bounds.CubeRootRank.GramExpansion
import CommunicationComplexity.Bounds.CubeRootRank.Interpolation

/-!
# The interpolation bound at a common scale

Song–Zhang, proof of Lemma 3.13, after (55): from the Gram recursion to the interpolation estimate
`‖J_{x,t} C_x^{1/2}‖_HS ≤ 4 √d n^{-5}`, which uses the two parts of (55), `C_x s_x = 0` and the
refined covariance bound (`SignRefinement.lean`), as hypotheses (step 7 of
`docs/plans/CUBE_ROOT_RANK_PLAN.md`).

## Setting

`s : Matrix T ι ℝ` has the distinct vectors `s_t` as rows, `x₀ : T` is the anchor and
`a_t = (s_{x₀} - s_t) / 2` (`anchorVec s x₀`). `W ⪰ I`, `d = |ι| ≤ n + 1`, and
`Σ⁻² ⪯ d W²` is the hypothesis `∑_α (z_α / σ_α)² ≤ d ‖W z‖²`. The matrices `F_j` are those of
`IsAnchorRec` with `k = cubeK n` and `ρ = n^{10}`, and `N_j = (a_t^T F_j a_{t'})` is
`anchorGram a (F j)`. The depth is `l = ⌈log n⌉ + 1` (`cubeDepth`), the number of branchings
`h = ⌈(2l + 1) log(n^{12}) / log 8⌉` (`cubeBranch`) and the common scale `t = 64k(2h + 1)`
(`cubeScale`). The points are `z_t = W s_t / 2` (`anchorPts`), and `J = J_{x₀,t}` is
`interp t z s x₀`.

## Results

* `IsAnchorRec.le_smul_mul_self`: `F_j ⪯ P W²` whenever `1 + ρ d ≤ P` (take `c = 0` in the
  minimum and use `Σ⁻² ⪯ d W²`); `one_add_pow_ten_mul_le` is `1 + n^{10} d ≤ n^{12}`. Hence
  `N_j ⪯ n^{12} N_0`.
* `IsAnchorRec.anchorGram_succ_le`: `N_{j+1} ⪯ N_0 + k N_j^{∘2} + k² N_j^{∘3}` (take
  `z = ∑_t c_t a_t`, where the residual vanishes; `dotProduct_anchorGram_mulVec` is
  `c^T N c = z^T F z`).
* `anchorGram_cubeDepth_le_expEnt`: **the Gram inequality** `N_l ⪯ exp_ent(2t N_0)`, by
  `gramExpansion` with `P = n^{12}`; its hypothesis `P^{2l+1} ≤ 8^h` is
  `pow_cubeDepth_le_pow_cubeBranch`.
* `hadamard_anchorGram_le_gaussGram`: the Gram inequality conjugated by `diag(g)`,
  `g_t = g_t(z_t, z_{x₀}) = exp(-t ‖W a_t‖²)`, is `(g g^T) ∘ N_l ⪯ G` for the Gaussian Gram matrix
  `G = gaussGram t z`, because `z_t - z_{x₀} = -W a_t` and so
  `(g g^T) ∘ exp_ent(2t N_0) = G` (`gram_anchorPts_sub`, `gaussGram_eq_hadamard`).
* `interp_sq_le_of_gram_le`: if `(g g^T) ∘ (a_t^T M a_{t'}) ⪯ G` for a positive definite `M`,
  then `‖J c‖² ≤ 4 c^T M⁻¹ c` for every `c` with `s_{x₀}^T c = 0`.
* `trace_mul_mul_transpose_le` and `trace_inv_mul_le_mul_card`: the two trace steps
  `tr[J C J^T] ≤ 4 tr[F_l⁻¹ C]` and `tr[F_l⁻¹ C] ≤ ε d`.
* `trace_interp_le`: **the interpolation bound** `tr[J C J^T] ≤ 4 ε d` for `C ⪰ 0` with
  `C s_{x₀} = 0` and `C ⪯ ε F_l`.

## The proof of the vector bound

The feature space is `ℝ^T` (`GaussianGram.lean`): `J c = R⁻¹ y` for the feature matrix
`R = G^{1/2}` and `y_h = g_h s_h^T c` (`interp_mulVec`), so `‖J c‖² = y^T G⁻¹ y`
(`dotProduct_gaussFeat_inv`). For `s_{x₀}^T c = 0`, `y_h = -2 g_h a_h^T c`, so for every
`e : T → ℝ`, with `p = ∑_h e_h g_h a_h`, Cauchy–Schwarz in the inner product of `M`
(`sq_dotProduct_le_mul_inv`) gives
`(e^T y)² = 4 (p^T c)² ≤ 4 (p^T M p)(c^T M⁻¹ c) ≤ 4 (e^T G e)(c^T M⁻¹ c)`, the last step being
`p^T M p = e^T ((g g^T) ∘ N) e`. So `y y^T ⪯ κ G` with `κ = 4 c^T M⁻¹ c`, and
`y^T G⁻¹ y ≤ κ` (`dotProduct_inv_mulVec_le`).

## The trace

With `K = C^{1/2}`: `‖K s_{x₀}‖² = s_{x₀}^T C s_{x₀} = 0`, so every column `K e_j` is orthogonal
to `s_{x₀}`, and `tr[J C J^T] = ∑_j ‖J K e_j‖² ≤ 4 ∑_j (K e_j)^T F_l⁻¹ (K e_j) = 4 tr[F_l⁻¹ C]`.
With `L = (F_l⁻¹)^{1/2}`: `tr[F_l⁻¹ C] = ∑_j (L e_j)^T C (L e_j) ≤ ε ∑_j (L e_j)^T F_l (L e_j)
= ε tr[F_l L²] = ε d`. Both are instances of `trace_transpose_mul_mul_eq_sum`,
`tr[M^T A M] = ∑_j (M e_j)^T A (M e_j)`.

## Differences from the paper

* "`n` sufficiently large" is `n ≥ 2`: `1 + (n + 1) n^{10} ≤ n^{12}` holds for all `n ≥ 2`.
* The paper's contraction `𝒯` with `𝒯 ξ_t(z_i) = g_i F_l^{1/2} a_i` and the minimum-norm property
  of `J` are replaced by the positive semidefinite inequality `y y^T ⪯ κ G` in the finite
  feature space `ℝ^T`, where the interpolation equation has exactly one solution. The bound on
  `‖J c‖` is proved for each vector `c ⊥ s_{x₀}` and then summed over the columns of `C^{1/2}`.
* The paper's `F_l^{-1/2} C F_l^{-1/2} ⪯ 4 n^{-10} I` is the hypothesis `C ⪯ ε F_l` (as quadratic
  forms) for an arbitrary real `ε`, and the conclusion is `tr[J C J^T] ≤ 4 ε d`, the square of
  the paper's `‖J C^{1/2}‖_HS ≤ 2 √(ε d)`; for `ε = 4 n^{-10}` this is
  `‖J C^{1/2}‖_HS ≤ 4 √d n^{-5}`.
* No sign condition on `σ` is used. The minimum defining `F_{j+1}` is tested at two kinds of
  points: at `c = 0` for the uniform bound `F_j ⪯ P W²`, where the residual cost is the left side
  of the hypothesis `Σ⁻² ⪯ d W²`; and, for the Gram recursion, at an arbitrary list `c` with
  `z = ∑_t c_t a_t`, where the residual `z - ∑_t c_t a_t` vanishes, so the residual cost is `0`.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

/-- The depth `l = ⌈log n⌉ + 1` at which recursive prediction bounds the covariance. -/
noncomputable def cubeDepth (n : ℕ) : ℕ := ⌈Real.log n⌉₊ + 1

/-- The number of branchings `h = ⌈(2l + 1) log(n^{12}) / log 8⌉`, so that
`(n^{12})^{2l+1} ≤ 8^h`. -/
noncomputable def cubeBranch (n : ℕ) : ℕ :=
  ⌈(2 * cubeDepth n + 1 : ℝ) * Real.log ((n : ℝ) ^ 12) / Real.log 8⌉₊

/-- The common scale `t = 64 k (2h + 1)`. -/
noncomputable def cubeScale (n : ℕ) : ℝ := 64 * cubeK n * (2 * cubeBranch n + 1)

/-! ### Matrix tools -/

/-- The quadratic form of `N = (a_t^T M a_{t'})` at `c` is that of `M` at `∑_t c_t a_t`. -/
theorem dotProduct_anchorGram_mulVec {T ι : Type*} [Fintype T] [Fintype ι] (a : T → ι → ℝ)
    (M : Matrix ι ι ℝ) (c : T → ℝ) :
    c ⬝ᵥ anchorGram a M *ᵥ c = (c ᵥ* of a) ⬝ᵥ M *ᵥ (c ᵥ* of a) := by
  rw [anchorGram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- `(a_t^T (P M) a_{t'}) = P (a_t^T M a_{t'})`. -/
theorem anchorGram_smul {T ι : Type*} [Fintype T] [Fintype ι] (a : T → ι → ℝ) (P : ℝ)
    (M : Matrix ι ι ℝ) : anchorGram a (P • M) = P • anchorGram a M := by
  simp [anchorGram, Matrix.mul_smul, Matrix.smul_mul]

/-- **Cauchy–Schwarz in the inner product of a positive definite matrix**:
`(p^T c)² ≤ (p^T F p)(c^T F⁻¹ c)`. -/
theorem sq_dotProduct_le_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Matrix ι ι ℝ}
    (hF : F.PosDef) (p c : ι → ℝ) :
    (p ⬝ᵥ c) ^ 2 ≤ (p ⬝ᵥ F *ᵥ p) * (c ⬝ᵥ F⁻¹ *ᵥ c) := by
  have hu : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).1 hF.isUnit
  have hFt : Fᵀ = F := by
    have := hF.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  set q := F⁻¹ *ᵥ c with hq
  have hFq : F *ᵥ q = c := by rw [hq, mulVec_mulVec, Matrix.mul_nonsing_inv F hu, one_mulVec]
  have hpc : p ⬝ᵥ c = p ⬝ᵥ F *ᵥ q := by rw [hFq]
  have hcq : c ⬝ᵥ q = q ⬝ᵥ F *ᵥ q := by rw [dotProduct_comm, hFq]
  have hsym : q ⬝ᵥ F *ᵥ p = p ⬝ᵥ F *ᵥ q := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hFt, dotProduct_comm]
  have hquad : ∀ x : ℝ,
      0 ≤ (q ⬝ᵥ F *ᵥ q) * (x * x) + 2 * (p ⬝ᵥ F *ᵥ q) * x + p ⬝ᵥ F *ᵥ p := by
    intro x
    have h0 := hF.posSemidef.dotProduct_mulVec_nonneg (p + x • q)
    rw [star_trivial] at h0
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul] at h0
    rw [hsym] at h0
    nlinarith
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  rw [hpc, hcq]
  nlinarith [hd]

/-- `E^{∘2} = E ∘ E`. -/
theorem hpow_two_eq_hadamard {T : Type*} (E : Matrix T T ℝ) : hpow E 2 = E ⊙ E := by
  ext i j
  simp [hpow_apply, sq]

/-- `E^{∘3} = E ∘ E ∘ E`. -/
theorem hpow_three_eq_hadamard {T : Type*} (E : Matrix T T ℝ) : hpow E 3 = E ⊙ E ⊙ E := by
  ext i j
  simp [hpow_apply]
  ring

/-- `tr[M^T A M] = ∑_j (M e_j)^T A (M e_j)`, a sum over the columns of `M`. -/
theorem trace_transpose_mul_mul_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) :
    (Mᵀ * A * M).trace = ∑ j, (fun i => M i j) ⬝ᵥ A *ᵥ (fun i => M i j) := by
  simp only [trace, diag, mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `tr[M⁻¹ C] ≤ ε d` for a positive definite `M` and `C ⪯ ε M` (as quadratic forms): with
`L = (M⁻¹)^{1/2}`, `tr[M⁻¹ C] = tr[L C L] ≤ ε tr[L M L] = ε d`. -/
theorem trace_inv_mul_le_mul_card {ι : Type*} [Fintype ι] [DecidableEq ι] {M C : Matrix ι ι ℝ}
    (hM : M.PosDef) {ε : ℝ} (hCM : ∀ u, u ⬝ᵥ C *ᵥ u ≤ ε * (u ⬝ᵥ M *ᵥ u)) :
    (M⁻¹ * C).trace ≤ ε * Fintype.card ι := by
  have hMi0 : 0 ≤ M⁻¹ := Matrix.nonneg_iff_posSemidef.2 hM.inv.posSemidef
  set L := CFC.sqrt M⁻¹ with hL
  have hLL : L * L = M⁻¹ := CFC.sqrt_mul_sqrt_self _ hMi0
  have hLt : Lᵀ = L := by
    have hH := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M⁻¹)).1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hH
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hM.isUnit
  have e1 : (M⁻¹ * C).trace = (Lᵀ * C * L).trace := by
    rw [hLt, ← hLL, Matrix.mul_assoc L L C, Matrix.trace_mul_comm L (L * C)]
  have e2 : (Lᵀ * M * L).trace = Fintype.card ι := by
    rw [hLt, Matrix.trace_mul_comm (L * M) L, ← Matrix.mul_assoc, hLL,
      Matrix.nonsing_inv_mul _ hu, trace_one]
  rw [e1, ← e2, trace_transpose_mul_mul_eq_sum, trace_transpose_mul_mul_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hCM _

/-- **From vectors to the trace.** If `‖J c‖² ≤ κ c^T Q c` for every `c` orthogonal to `v`, then
`tr[J C J^T] ≤ κ tr[Q C]` for every positive semidefinite `C` with `C v = 0`: the columns of
`K = C^{1/2}` are orthogonal to `v` (`‖K v‖² = v^T C v = 0`), and
`tr[J C J^T] = ∑_j ‖J K e_j‖²`, `tr[Q C] = ∑_j (K e_j)^T Q (K e_j)`. -/
theorem trace_mul_mul_transpose_le {T ι : Type*} [Fintype T] [Fintype ι] [DecidableEq ι]
    {J : Matrix T ι ℝ} {Q C : Matrix ι ι ℝ} {v : ι → ℝ} {κ : ℝ}
    (hJ : ∀ c, v ⬝ᵥ c = 0 → (J *ᵥ c) ⬝ᵥ (J *ᵥ c) ≤ κ * (c ⬝ᵥ Q *ᵥ c))
    (hC : C.PosSemidef) (hCv : C *ᵥ v = 0) :
    (J * C * Jᵀ).trace ≤ κ * (Q * C).trace := by
  have hC0 : 0 ≤ C := Matrix.nonneg_iff_posSemidef.2 hC
  set K := CFC.sqrt C with hK
  have hKK : K * K = C := CFC.sqrt_mul_sqrt_self C hC0
  have hKt : Kᵀ = K := by
    have hH := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hH
  have hKv : K *ᵥ v = 0 := by
    have h1 : v ⬝ᵥ C *ᵥ v = 0 := by rw [hCv, dotProduct_zero]
    rw [← hKK, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hKt] at h1
    exact dotProduct_self_eq_zero.1 h1
  have hcol : ∀ j, v ⬝ᵥ (fun i => K i j) = 0 := by
    intro j
    have h1 : (fun i => K i j) = fun i => K j i := funext fun i => by
      rw [← transpose_apply K j i, hKt]
    rw [h1, dotProduct_comm]
    exact congrFun hKv j
  have e1 : (J * C * Jᵀ).trace = (Kᵀ * (Jᵀ * J) * K).trace := by
    calc (J * C * Jᵀ).trace = (Jᵀ * (J * (K * K))).trace := by
          rw [← hKK, Matrix.trace_mul_comm]
      _ = (K * (Jᵀ * J * K)).trace := by
          rw [show Jᵀ * (J * (K * K)) = (Jᵀ * J * K) * K by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
      _ = (Kᵀ * (Jᵀ * J) * K).trace := by rw [hKt]; simp only [Matrix.mul_assoc]
  have e2 : (Q * C).trace = (Kᵀ * Q * K).trace := by
    rw [hKt, ← hKK, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Q * K) K, Matrix.mul_assoc]
  rw [e1, e2, trace_transpose_mul_mul_eq_sum, trace_transpose_mul_mul_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact hJ _ (hcol j)

/-! ### The Gram recursion -/

/-- **The uniform bound** `F_j ⪯ P W²` for `1 + ρ d ≤ P`: `F_0 = W²`, and for `j ≥ 0` the choice
`c = 0` in the minimum gives `z^T F_{j+1} z ≤ ‖W z‖² + ρ ∑_α (z_α / σ_α)² ≤ (1 + ρ d) ‖W z‖²`. -/
theorem IsAnchorRec.le_smul_mul_self {T ι : Type*} [Fintype T] [Fintype ι] {k ρ P : ℝ}
    {W : Matrix ι ι ℝ} {σ : ι → ℝ} {a : T → ι → ℝ} {F : ℕ → Matrix ι ι ℝ}
    (hF : IsAnchorRec k ρ W σ a F) (hW : Wᵀ = W) (hρ : 0 ≤ ρ)
    (hWσ : ∀ z : ι → ℝ, ∑ α, (z α / σ α) ^ 2 ≤ Fintype.card ι * (W *ᵥ z ⬝ᵥ W *ᵥ z))
    (hP : 1 + ρ * Fintype.card ι ≤ P) (j : ℕ) : F j ≤ P • (W * W) := by
  have hWW : 0 ≤ W * W := by
    rw [Matrix.nonneg_iff_posSemidef]
    have := posSemidef_conjTranspose_mul_self W
    rwa [conjTranspose_eq_transpose_of_trivial, hW] at this
  have hP1 : 1 ≤ P := by
    have : 0 ≤ ρ * Fintype.card ι := by positivity
    linarith
  cases j with
  | zero =>
    rw [hF.1]
    calc W * W = (1 : ℝ) • (W * W) := (one_smul ℝ _).symm
      _ ≤ P • (W * W) := smul_le_smul_of_nonneg hP1 hWW
  | succ j =>
    refine le_of_forall_dotProduct_mulVec_le (hF.isHermitian hW (j + 1))
      (Matrix.nonneg_iff_posSemidef.1 (smul_nonneg_of_nonneg (by linarith) hWW)).1 fun z => ?_
    have h1 := ((hF.2 j).2 z).1 0
    have h2 : tensorCost k a (F j) 0 = 0 := by simp [tensorCost]
    have h3 : residCost σ a 0 z = ∑ α, (z α / σ α) ^ 2 := by simp [residCost]
    rw [h2, h3, zero_add] at h1
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_mul_self_mulVec hW]
    have hQ : 0 ≤ W *ᵥ z ⬝ᵥ W *ᵥ z := dotProduct_self_star_nonneg (v := W *ᵥ z)
    have h4 := mul_le_mul_of_nonneg_left (hWσ z) hρ
    have h5 := mul_le_mul_of_nonneg_right hP hQ
    nlinarith

/-- **The Gram recursion** `N_{j+1} ⪯ N_0 + k N_j^{∘2} + k² N_j^{∘3}`, `N_j = (a_t^T F_j a_{t'})`:
evaluate the minimum defining `z^T F_{j+1} z` at `z = ∑_t c_t a_t` with the coefficients `c`;
the residual vanishes. -/
theorem IsAnchorRec.anchorGram_succ_le {T ι : Type*} [Fintype T] [Fintype ι] {k ρ : ℝ}
    {W : Matrix ι ι ℝ} {σ : ι → ℝ} {a : T → ι → ℝ} {F : ℕ → Matrix ι ι ℝ}
    (hF : IsAnchorRec k ρ W σ a F) (hW : Wᵀ = W) (hk : 0 ≤ k) (hρ : 0 ≤ ρ) (j : ℕ) :
    anchorGram a (F (j + 1)) ≤
      anchorGram a (F 0) + k • (anchorGram a (F j) ⊙ anchorGram a (F j)) +
        k ^ 2 • (anchorGram a (F j) ⊙ anchorGram a (F j) ⊙ anchorGram a (F j)) := by
  have hN0 := anchorGram_nonneg a (hF.nonneg hk hρ hW 0)
  have hNj := anchorGram_nonneg a (hF.nonneg hk hρ hW j)
  have hN1 := anchorGram_nonneg a (hF.nonneg hk hρ hW (j + 1))
  have hR : 0 ≤ anchorGram a (F 0) + k • (anchorGram a (F j) ⊙ anchorGram a (F j)) +
      k ^ 2 • (anchorGram a (F j) ⊙ anchorGram a (F j) ⊙ anchorGram a (F j)) :=
    add_nonneg (add_nonneg hN0 (smul_nonneg_of_nonneg hk (hadamard_nonneg hNj hNj)))
      (smul_nonneg_of_nonneg (sq_nonneg k) (hadamard_nonneg (hadamard_nonneg hNj hNj) hNj))
  refine le_of_forall_dotProduct_mulVec_le (Matrix.nonneg_iff_posSemidef.1 hN1).1
    (Matrix.nonneg_iff_posSemidef.1 hR).1 fun c => ?_
  have h1 := ((hF.2 j).2 (c ᵥ* of a)).1 c
  have hres : residCost σ a c (c ᵥ* of a) = 0 := by
    unfold residCost
    refine Finset.sum_eq_zero fun α _ => ?_
    simp [vecMul, dotProduct]
  rw [hres, mul_zero, add_zero, tensorCost, hpow_two_eq_hadamard, hpow_three_eq_hadamard] at h1
  rw [dotProduct_anchorGram_mulVec, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_anchorGram_mulVec a (F 0), hF.1, dotProduct_mul_self_mulVec hW]
  linarith

/-- `1 + n^{10} d ≤ n^{12}` for `n ≥ 2` and `d ≤ n + 1`. -/
theorem one_add_pow_ten_mul_le {n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ n + 1) :
    1 + (n : ℝ) ^ 10 * d ≤ (n : ℝ) ^ 12 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (d : ℝ) ≤ n + 1 := by exact_mod_cast hd
  have h10 : 1 ≤ (n : ℝ) ^ 10 := one_le_pow₀ (by linarith)
  have hq : (0 : ℝ) ≤ (n : ℝ) ^ 2 - n - 2 := by nlinarith
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 10) hq,
    mul_le_mul_of_nonneg_left hd' (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 10)]

/-- The hypothesis `P^{2l+1} ≤ 8^h` of the Gram expansion for `P = n^{12}`, `l = cubeDepth n`
and `h = cubeBranch n`, from the ceiling in `cubeBranch`. -/
theorem pow_cubeDepth_le_pow_cubeBranch {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ 12) ^ (2 * cubeDepth n + 1) ≤ 8 ^ cubeBranch n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h8 : (0 : ℝ) < Real.log 8 := Real.log_pos (by norm_num)
  have hc := Nat.le_ceil ((2 * cubeDepth n + 1 : ℝ) * Real.log ((n : ℝ) ^ 12) / Real.log 8)
  rw [div_le_iff₀ h8] at hc
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow ((n : ℝ) ^ 12) (2 * cubeDepth n + 1), Real.log_pow 8 (cubeBranch n)]
  push_cast
  exact hc

/-- **The Gram inequality** `N_l ⪯ exp_ent(2t N_0)` at depth `l = cubeDepth n` and scale
`t = cubeScale n`, for `N_j = (a_t^T F_j a_{t'})` and any vectors `a_t`: `gramExpansion` with
`P = n^{12}` and `k = cubeK n`. -/
theorem anchorGram_cubeDepth_le_expEnt {T ι : Type*} [Fintype T] [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 2 ≤ n) (hι : Fintype.card ι ≤ n + 1) {W : Matrix ι ι ℝ} (hW : Wᵀ = W)
    {σ : ι → ℝ}
    (hWσ : ∀ z : ι → ℝ, ∑ α, (z α / σ α) ^ 2 ≤ Fintype.card ι * (W *ᵥ z ⬝ᵥ W *ᵥ z))
    {a : T → ι → ℝ} {F : ℕ → Matrix ι ι ℝ}
    (hF : IsAnchorRec (cubeK n) ((n : ℝ) ^ 10) W σ a F) :
    anchorGram a (F (cubeDepth n)) ≤ expEnt ((2 * cubeScale n) • anchorGram a (W * W)) := by
  have hk1 : 1 ≤ cubeK n := (cube_params (by omega : 1 ≤ n)).1
  have hk0 : 0 ≤ cubeK n := by linarith
  have hρ0 : (0 : ℝ) ≤ (n : ℝ) ^ 10 := by positivity
  have hP := one_add_pow_ten_mul_le hn hι
  have hP1 : (1 : ℝ) ≤ (n : ℝ) ^ 12 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
  have hNn : ∀ j, 0 ≤ anchorGram a (F j) := fun j =>
    anchorGram_nonneg a (hF.nonneg hk0 hρ0 hW j)
  have hle : ∀ j, anchorGram a (F j) ≤ (n : ℝ) ^ 12 • anchorGram a (F 0) := fun j => by
    have := anchorGram_mono a (hF.le_smul_mul_self hW hρ0 hWσ hP j)
    rwa [anchorGram_smul, ← hF.1] at this
  have hexp := gramExpansion (fun j => anchorGram a (F j)) (cubeDepth n) (cubeBranch n)
    ((n : ℝ) ^ 12) (cubeK n) hP1 hk1 (fun i _ => Matrix.nonneg_iff_posSemidef.1 (hNn i))
    (fun i _ => Matrix.le_iff.1 (hle i))
    (fun i _ => Matrix.le_iff.1 (hF.anchorGram_succ_le hW hk0 hρ0 i))
    (pow_cubeDepth_le_pow_cubeBranch (by omega))
  rw [← hF.1]
  exact Matrix.le_iff.2 hexp

/-! ### Conjugation by the Gaussian weights -/

/-- The Gram matrix of the differences `z_t - z_{x₀}` of the points `z_t = W s_t / 2` is
`N_0 = (a_t^T W² a_{t'})`, since `z_t - z_{x₀} = -W a_t`. -/
theorem gram_anchorPts_sub {T ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ} (hW : Wᵀ = W)
    (s : Matrix T ι ℝ) (x₀ : T) :
    gram ℝ (fun h => anchorPts W s h - anchorPts W s x₀) =
      anchorGram (anchorVec s x₀) (W * W) := by
  ext i j
  rw [gram_apply, anchorGram_apply, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hW]
  simp only [PiLp.inner_apply, PiLp.sub_apply, anchorPts_apply, RCLike.inner_apply, conj_trivial,
    dotProduct, anchorVec, mulVec_smul, mulVec_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **The conjugated Gram inequality.** With the weights
`g_t = g_t(z_t, z_{x₀}) = exp(-t ‖W a_t‖²)` at the points `z_t = W s_t / 2`,
`(g g^T) ∘ N_l ⪯ gaussGram t z`: conjugating `exp_ent(2t N_0)` by `diag(g)` gives the Gaussian
Gram matrix. -/
theorem hadamard_anchorGram_le_gaussGram {T ι : Type*} [Fintype T] [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 2 ≤ n) (hι : Fintype.card ι ≤ n + 1) {s : Matrix T ι ℝ} {W : Matrix ι ι ℝ}
    (hW : Wᵀ = W) {σ : ι → ℝ}
    (hWσ : ∀ z : ι → ℝ, ∑ α, (z α / σ α) ^ 2 ≤ Fintype.card ι * (W *ᵥ z ⬝ᵥ W *ᵥ z))
    {x₀ : T} {F : ℕ → Matrix ι ι ℝ}
    (hF : IsAnchorRec (cubeK n) ((n : ℝ) ^ 10) W σ (anchorVec s x₀) F) :
    vecMulVec (fun h => gaussKernel (cubeScale n) (anchorPts W s h) (anchorPts W s x₀))
        (fun h => gaussKernel (cubeScale n) (anchorPts W s h) (anchorPts W s x₀)) ⊙
        anchorGram (anchorVec s x₀) (F (cubeDepth n)) ≤
      gaussGram (cubeScale n) (anchorPts W s) := by
  rw [gaussGram_eq_hadamard (cubeScale n) (anchorPts W s) (anchorPts W s x₀),
    gram_anchorPts_sub hW]
  exact hadamard_le_hadamard_left (vecMulVec_self_nonneg _)
    (anchorGram_cubeDepth_le_expEnt hn hι hW hWσ hF)

/-! ### The interpolation bound -/

/-- **The vector bound.** Let `t > 0`, let the points `z` be distinct, `g_h = g_t(z_h, z_{x₀})`,
and let `M` be positive definite with `(g g^T) ∘ (a_h^T M a_{h'}) ⪯ gaussGram t z` for
`a_h = (s_{x₀} - s_h) / 2`. Then `‖J_{x₀,t} c‖² ≤ 4 c^T M⁻¹ c` for every `c` with
`s_{x₀}^T c = 0`. -/
theorem interp_sq_le_of_gram_le {T ι E : Type*} [Fintype T] [DecidableEq T] [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t)
    {z : T → E} (hz : Function.Injective z) {s : Matrix T ι ℝ} {x₀ : T} {M : Matrix ι ι ℝ}
    (hM : M.PosDef)
    (hG : vecMulVec (fun h => gaussKernel t (z h) (z x₀)) (fun h => gaussKernel t (z h) (z x₀)) ⊙
      anchorGram (anchorVec s x₀) M ≤ gaussGram t z)
    (c : ι → ℝ) (hc : s x₀ ⬝ᵥ c = 0) :
    (interp t z s x₀ *ᵥ c) ⬝ᵥ (interp t z s x₀ *ᵥ c) ≤ 4 * (c ⬝ᵥ M⁻¹ *ᵥ c) := by
  rw [interp_mulVec, dotProduct_gaussFeat_inv ht.le]
  have hMc : 0 ≤ c ⬝ᵥ M⁻¹ *ᵥ c := by
    have := hM.inv.posSemidef.dotProduct_mulVec_nonneg c
    rwa [star_trivial] at this
  have hκ : 0 ≤ 4 * (c ⬝ᵥ M⁻¹ *ᵥ c) := by positivity
  refine dotProduct_inv_mulVec_le (gaussGram_posDef ht hz) hκ ?_
  have hGn : 0 ≤ (4 * (c ⬝ᵥ M⁻¹ *ᵥ c)) • gaussGram t z :=
    smul_nonneg_of_nonneg hκ (gaussGram_nonneg ht.le z)
  refine le_of_forall_dotProduct_mulVec_le (isHermitian_vecMulVec_self _)
    (Matrix.nonneg_iff_posSemidef.1 hGn).1 fun e => ?_
  rw [dotProduct_vecMulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
  -- `s_h^T c = -2 a_h^T c` because `s_{x₀}^T c = 0`
  have hsa : ∀ h, (s *ᵥ c) h = -2 * (of (anchorVec s x₀) *ᵥ c) h := by
    intro h
    change s h ⬝ᵥ c = -2 * (anchorVec s x₀ h ⬝ᵥ c)
    simp only [anchorVec]
    rw [smul_dotProduct, sub_dotProduct, hc, smul_eq_mul]
    ring
  set g : T → ℝ := fun h => gaussKernel t (z h) (z x₀) with hg
  -- `p = ∑_h e_h g_h a_h`
  set p := (e * g) ᵥ* of (anchorVec s x₀) with hp
  have hey : (e ⬝ᵥ fun h => g h * (s *ᵥ c) h) = -2 * (p ⬝ᵥ c) := by
    rw [hp, ← dotProduct_mulVec]
    simp only [dotProduct, Pi.mul_apply, hsa, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  have hpG : p ⬝ᵥ M *ᵥ p ≤ e ⬝ᵥ gaussGram t z *ᵥ e := by
    rw [hp, ← dotProduct_anchorGram_mulVec, ← dotProduct_hadamard_vecMulVec_mulVec]
    exact dotProduct_mulVec_le_of_le hG e
  have hcs := sq_dotProduct_le_mul_inv hM p c
  have h5 := mul_le_mul_of_nonneg_right hpG hMc
  rw [hey]
  nlinarith

/-- **The interpolation bound.** Let `n ≥ 2`, `d = |ι| ≤ n + 1`, distinct rows `s_t`, `W ⪰ I`
with `Σ⁻² ⪯ d W²` (in the form `∑_α (z_α / σ_α)² ≤ d ‖W z‖²`), and `F` the recursion
`IsAnchorRec` with `k = 10⁴ n^{1/3}`, `ρ = n^{10}` at the anchor `x₀`. For every positive
semidefinite `C` with `C s_{x₀} = 0` and `C ⪯ ε F_l`, `l = cubeDepth n`, the interpolation map
`J = J_{x₀,t}` at the scale `t = cubeScale n` satisfies `tr[J C J^T] ≤ 4 ε d`. -/
theorem trace_interp_le {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 2 ≤ n) (hι : Fintype.card ι ≤ n + 1) {s : Matrix T ι ℝ}
    (hs : Function.Injective s) {W : Matrix ι ι ℝ} (hW : 1 ≤ W) {σ : ι → ℝ}
    (hWσ : ∀ z : ι → ℝ, ∑ α, (z α / σ α) ^ 2 ≤ Fintype.card ι * (W *ᵥ z ⬝ᵥ W *ᵥ z))
    {x₀ : T} {F : ℕ → Matrix ι ι ℝ}
    (hF : IsAnchorRec (cubeK n) ((n : ℝ) ^ 10) W σ (anchorVec s x₀) F)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hCs : C *ᵥ s x₀ = 0) {ε : ℝ}
    (hCF : ∀ u, u ⬝ᵥ C *ᵥ u ≤ ε * (u ⬝ᵥ F (cubeDepth n) *ᵥ u)) :
    (interp (cubeScale n) (anchorPts W s) s x₀ * C *
      (interp (cubeScale n) (anchorPts W s) s x₀)ᵀ).trace ≤ 4 * ε * Fintype.card ι := by
  have hk1 : 1 ≤ cubeK n := (cube_params (by omega : 1 ≤ n)).1
  have hk0 : 0 ≤ cubeK n := le_trans zero_le_one hk1
  have hρ0 : (0 : ℝ) ≤ (n : ℝ) ^ 10 := by positivity
  have hWt : Wᵀ = W := transpose_eq_of_one_le hW
  have hWpd : W.PosDef := by
    have h1 := PosDef.one.add_posSemidef (Matrix.le_iff.1 hW)
    rwa [add_sub_cancel] at h1
  have hWu : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hWpd.isUnit
  have ht : 0 < cubeScale n := by
    unfold cubeScale
    positivity
  have hFl := hF.posDef hk0 hρ0 hW (cubeDepth n)
  have hJ := interp_sq_le_of_gram_le ht (anchorPts_injective hWu hs) hFl
    (hadamard_anchorGram_le_gaussGram hn hι hWt hWσ hF)
  calc _ ≤ 4 * ((F (cubeDepth n))⁻¹ * C).trace := trace_mul_mul_transpose_le hJ hC hCs
    _ ≤ 4 * (ε * Fintype.card ι) :=
        mul_le_mul_of_nonneg_left (trace_inv_mul_le_mul_card hFl hCF) (by norm_num)
    _ = 4 * ε * Fintype.card ι := by ring

end CommunicationComplexity.CubeRootRank
