import CommunicationComplexity.Bounds.CubeRootRank.SecondVariation

/-!
# The variance bound and the second-moment bound of the preparation lemma

Parts (c) and (d) of Song–Zhang's lemma "A regular marginal law on the rows or columns of a
sign matrix", on a fixed finite nonempty support, for a minimizer `lam` of the objective of
`MarginalVariation.lean`, **assuming a spectral floor**.

* The paper's evaluation functions `e_1, …, e_m` lie in the span of the coordinates of the
  vectors `z_i`; here `e(i) = F^T z_i` for a matrix `F`, and the normalization
  `E_lam[e e^*] = I_m` is the hypothesis `F^T B F = 1`, `B = moment lam z`.
* The paper proves `B ⪰ n^{-16} I` (Part (b)) and uses it with `ε = n^{-100}`. Only
  `B ⪰ ε I` is needed, and it is a hypothesis here: `(moment lam z - ε • 1).PosSemidef`. It
  gives `F^T (B + ε I) F ≤ 2 I` (`posSemidef_two_sub_compress`), the paper's `G^* G ⪯ 2I`.

Results:

* `IsObjMin.variance_le` (Part (c)): `Var_lam(e^T A e) ≤ 4 V tr(A²)` for symmetric `A`. With
  `f = e^T A e - E_lam[e^T A e]`, `K = F A F^T` and `H = E_lam[f z z^T]` the variance is
  `tr[K H]`; the weighted Cauchy–Schwarz inequality `trace_mul_sq_le_weighted`, the second
  variation `tr[M⁻¹ H M⁻¹ H] ≤ V Var` and `tr[K M K M] = tr[A P A P] ≤ 4 tr(A²)` for
  `P = F^T M F ≤ 2I` give `Var² ≤ 4 tr(A²) V Var`.
* `IsObjMin.trace_mul_sub_two_le` (Part (d)): for every law `ρ` and every `0 ≤ Π ≤ I`,
  `tr[Π (E_ρ[e e^T] - 2I)] ≤ 10 V KL(ρ ‖ lam)`. The paper states
  `tr[(E_ρ[e e^*] - 2I)₊] ≲ V KL(ρ ‖ lam)`; the positive part has trace
  `tr[Π₊ (E_ρ[e e^*] - 2I)]` for the spectral projection `Π₊` onto the positive eigenspaces,
  which is one such `Π`. That identification is not formalized. The proof applies
  `c - 1 ≤ 1/4 + 5 (c - 1 - log c)` to the eigenvalues of `C_ρ = M^{-1/2} M_ρ M^{-1/2}` in an
  orthonormal eigenbasis (`trace_mul_sub_one_le`), so the matrix logarithm is not needed; the
  paper's unspecified constant becomes `10`.

## Out of scope

The spectral floor itself and the minimization over supports (they are in `SpectralFloor.lean`
and `SupportMin.lean`, which also restates Parts (c) and (d) for a minimizing pair), the bound
on `KL(lam ‖ π)` of Part (a), the bound `‖e(i)‖ ≤ n^{10}`, and the large-`n` estimates.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {ι n m : Type*} [Fintype ι] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### Matrix tools -/

omit [Fintype ι] [DecidableEq m] [Fintype m] in
/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef {X Y : Matrix n n ℝ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  have hY0 : (0 : Matrix n n ℝ) ≤ Y := Matrix.nonneg_iff_posSemidef.2 hY
  set Q : Matrix n n ℝ := CFC.sqrt Y with hQ
  have hQQ : Q * Q = Y := CFC.sqrt_mul_sqrt_self Y hY0
  have hQh : Qᴴ = Q := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Y)).1
  have h := (hX.conjTranspose_mul_mul_same Q).trace_nonneg
  rwa [hQh, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQ, Matrix.trace_mul_comm] at h

omit [Fintype ι] [DecidableEq n] [DecidableEq m] in
/-- The Cauchy–Schwarz inequality for the Hilbert–Schmidt inner product. -/
theorem trace_mul_sq_le (X : Matrix n m ℝ) (Y : Matrix m n ℝ) :
    (X * Y).trace ^ 2 ≤ (X * Xᵀ).trace * (Yᵀ * Y).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : n × m => X p.1 p.2)
    (fun p : n × m => Y p.2 p.1)
  simpa [sq] using this

omit [Fintype ι] in
/-- If `A^T A ≤ c I` with `c ≥ 0` then `A A^T ≤ c I`. (For `c < 0` and a `1 × 0`
matrix `A` the premise holds and the conclusion fails.) -/
theorem posSemidef_smul_one_sub_mul_transpose {A : Matrix n m ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : (c • (1 : Matrix m m ℝ) - Aᵀ * A).PosSemidef) :
    (c • (1 : Matrix n n ℝ) - A * Aᵀ).PosSemidef := by
  have hH : (c • (1 : Matrix n n ℝ) - A * Aᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
      transpose_smul, transpose_one, transpose_mul, transpose_transpose]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  rw [star_trivial]
  obtain ⟨y, hy⟩ : ∃ y, y = Aᵀ *ᵥ x := ⟨_, rfl⟩
  have hxy : x ⬝ᵥ (A * Aᵀ) *ᵥ x = y ⬝ᵥ y := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← hy]
  have hxAy : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← hy]
  have h1 : A *ᵥ y ⬝ᵥ A *ᵥ y ≤ c * (y ⬝ᵥ y) := by
    have h0 := h.dotProduct_mulVec_nonneg y
    have e : y ⬝ᵥ (c • (1 : Matrix m m ℝ) - Aᵀ * A) *ᵥ y =
        c * (y ⬝ᵥ y) - A *ᵥ y ⬝ᵥ A *ᵥ y := by
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        ← mulVec_mulVec, dotProduct_mulVec y Aᵀ, vecMul_transpose]
    rw [star_trivial, e] at h0
    linarith
  have hcs : (x ⬝ᵥ A *ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (A *ᵥ y ⬝ᵥ A *ᵥ y) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (A *ᵥ y)
    simpa [dotProduct, sq] using this
  rw [hxAy] at hcs
  have hs : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hxy]
  rcases hs.eq_or_lt with h0 | hpos
  · rw [← h0]; nlinarith
  · have h2 : (y ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (c * (y ⬝ᵥ y)) :=
      hcs.trans (mul_le_mul_of_nonneg_left h1 hxx)
    have h3 : (y ⬝ᵥ y) * (y ⬝ᵥ y) ≤ (c * (x ⬝ᵥ x)) * (y ⬝ᵥ y) := by nlinarith
    have := le_of_mul_le_mul_right h3 hpos
    linarith

omit [Fintype ι] [DecidableEq m] [Fintype m] in
/-- An orthogonal diagonalization of a real symmetric matrix. -/
theorem exists_orthogonal_diag {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    ∃ U : Matrix n n ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ S = U * diagonal hS.eigenvalues * Uᵀ := by
  have hstar : star (hS.eigenvectorUnitary : Matrix n n ℝ) =
      (hS.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨(hS.eigenvectorUnitary : Matrix n n ℝ), ?_, ?_, ?_⟩
  · rw [← hstar]; exact Unitary.coe_star_mul_self _
  · rw [← hstar]; exact Unitary.coe_mul_star_self _
  · have := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← hstar]
    simpa using this

omit [Fintype ι] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- `c - 1 ≤ 1/4 + 5 (c - 1 - log c)` for `c > 0`. -/
theorem sub_one_le_quarter_add {c : ℝ} (hc : 0 < c) :
    c - 1 ≤ 1 / 4 + 5 * (c - 1 - Real.log c) := by
  have h1 : Real.log c = Real.log (5 / 4) + Real.log (4 * c / 5) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 4 * c / 5)
  rw [h1]
  linarith

omit [Fintype ι] [DecidableEq m] [Fintype m] in
/-- For positive definite `C` and `0 ≤ W ≤ κ I`:
`tr[W (C - I)] ≤ tr W / 4 + 5 κ (tr C - d - log det C)`. The last bracket is
`tr[C - I - log C]`; the scalar inequality is applied in an eigenbasis of `C`. -/
theorem trace_mul_sub_one_le {C W : Matrix n n ℝ} (hC : C.PosDef) (hW : W.PosSemidef) {κ : ℝ}
    (hWκ : (κ • (1 : Matrix n n ℝ) - W).PosSemidef) :
    (W * (C - 1)).trace ≤
      W.trace / 4 + 5 * κ * (C.trace - Fintype.card n - Real.log C.det) := by
  obtain ⟨U, hU1, hU2, hsp⟩ := exists_orthogonal_diag hC.1
  have hdet := hC.1.det_eq_prod_eigenvalues
  have htr := hC.1.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet htr
  have hpos := hC.eigenvalues_pos
  generalize hC.1.eigenvalues = c at hsp hdet htr hpos
  set W' := Uᵀ * W * U with hW'
  have hW'psd : W'.PosSemidef := by
    have := hW.conjTranspose_mul_mul_same U
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hW'κ : (κ • (1 : Matrix n n ℝ) - W').PosSemidef := by
    have := hWκ.conjTranspose_mul_mul_same U
    rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU1] at this
  have hw0 : ∀ j, 0 ≤ W' j j := fun j => hW'psd.diag_nonneg
  have hwκ : ∀ j, W' j j ≤ κ := fun j => by
    have := hW'κ.diag_nonneg (i := j)
    simpa using this
  have hC1 : C - 1 = U * diagonal (fun j => c j - 1) * Uᵀ := by
    have hd : diagonal (fun j => c j - 1) = diagonal c - 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU2, ← hsp]
  have h1 : (W * (C - 1)).trace = ∑ j, W' j j * (c j - 1) := by
    rw [hC1, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← hW']
    simp [Matrix.trace, Matrix.mul_diagonal]
  have h2 : W.trace = ∑ j, W' j j := by
    have : W'.trace = W.trace := by
      rw [hW', Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    rw [← this]; rfl
  rw [h1, h2, htr, hdet, Real.log_prod (fun j _ => (hpos j).ne')]
  have hterm : ∀ j, W' j j * (c j - 1) ≤ W' j j / 4 + 5 * κ * (c j - 1 - Real.log (c j)) := by
    intro j
    have hs := sub_one_le_quarter_add (hpos j)
    have hd : 0 ≤ c j - 1 - Real.log (c j) := by
      have := Real.log_le_sub_one_of_pos (hpos j)
      linarith
    have ha := mul_le_mul_of_nonneg_left hs (hw0 j)
    have hb := mul_le_mul_of_nonneg_right (hwκ j) hd
    nlinarith
  refine (Finset.sum_le_sum fun j _ => hterm j).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  simp

omit [Fintype ι] [DecidableEq m] [Fintype m] in
/-- A weighted Cauchy–Schwarz inequality: for positive definite `M` and symmetric `K`, `H`,
`tr[K H]² ≤ tr[K M K M] · tr[M⁻¹ H M⁻¹ H]`. -/
theorem trace_mul_sq_le_weighted {M K H : Matrix n n ℝ} (hM : M.PosDef) (hK : Kᵀ = K)
    (hH : Hᵀ = H) :
    (K * H).trace ^ 2 ≤ (K * M * K * M).trace * (M⁻¹ * H * (M⁻¹ * H)).trace := by
  obtain ⟨R, hRt, hRR, hRu⟩ := exists_sqrt_of_posDef hM
  have hRit : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRt]
  have hMinv : M⁻¹ = R⁻¹ * R⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
  have h := trace_mul_sq_le (R * K * R) (R⁻¹ * H * R⁻¹)
  have h1 : (R * K * R * (R⁻¹ * H * R⁻¹)).trace = (K * H).trace := by
    have : R * K * R * (R⁻¹ * H * R⁻¹) = R * (K * H * R⁻¹) := by
      rw [show R * K * R * (R⁻¹ * H * R⁻¹) = R * K * (R * R⁻¹) * H * R⁻¹ by
        simp only [Matrix.mul_assoc], Matrix.mul_nonsing_inv _ hRu, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRu,
      Matrix.mul_one]
  have h2 : (R * K * R * (R * K * R)ᵀ).trace = (K * M * K * M).trace := by
    rw [transpose_mul, transpose_mul, hRt, hK]
    have : R * K * R * (R * (K * R)) = R * (K * M * K * R) := by
      rw [← hRR]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc (K * M * K), hRR]
  have h3 : ((R⁻¹ * H * R⁻¹)ᵀ * (R⁻¹ * H * R⁻¹)).trace = (M⁻¹ * H * (M⁻¹ * H)).trace := by
    rw [transpose_mul, transpose_mul, hRit, hH]
    have : R⁻¹ * (H * R⁻¹) * (R⁻¹ * H * R⁻¹) = R⁻¹ * (H * M⁻¹ * H * R⁻¹) := by
      rw [hMinv]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    have : H * M⁻¹ * H * R⁻¹ * R⁻¹ = H * (M⁻¹ * H * M⁻¹) := by
      rw [hMinv]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rwa [h1, h2, h3] at h

/-! ### The compressed moment -/

/-- If `B ≥ ε I` and `F^T B F = I`, then `F^T (B + ε I) F ≤ 2 I`. -/
theorem posSemidef_two_sub_compress {ε : ℝ} {lam : ι → ℝ} {z : ι → n → ℝ}
    (hfloor : (moment lam z - ε • (1 : Matrix n n ℝ)).PosSemidef) {F : Matrix n m ℝ}
    (hF : Fᵀ * moment lam z * F = 1) :
    ((2 : ℝ) • (1 : Matrix m m ℝ) - Fᵀ * regMoment ε lam z * F).PosSemidef := by
  have h := hfloor.conjTranspose_mul_mul_same F
  rw [conjTranspose_eq_transpose_of_trivial] at h
  have e : (2 : ℝ) • (1 : Matrix m m ℝ) - Fᵀ * regMoment ε lam z * F =
      Fᵀ * (moment lam z - ε • (1 : Matrix n n ℝ)) * F := by
    rw [regMoment, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, hF, two_smul]
    abel
  rwa [e]

/-! ### Part (c): the variance bound -/

/-- The quadratic form `e(i)^T A e(i)` of the evaluation vector `e(i) = F^T z_i`. -/
def evalQuad (F : Matrix n m ℝ) (A : Matrix m m ℝ) (z : ι → n → ℝ) (i : ι) : ℝ :=
  (Fᵀ *ᵥ z i) ⬝ᵥ A *ᵥ (Fᵀ *ᵥ z i)

omit [Fintype ι] [DecidableEq n] [DecidableEq m] in
theorem evalQuad_def (F : Matrix n m ℝ) (A : Matrix m m ℝ) (z : ι → n → ℝ) (i : ι) :
    evalQuad F A z i = (Fᵀ *ᵥ z i) ⬝ᵥ A *ᵥ (Fᵀ *ᵥ z i) := rfl

/-- **Part (c), the variance bound.** For a minimizer `lam` with `B ≥ ε I`, evaluation vectors
`e(i) = F^T z_i` with `E_lam[e e^T] = F^T B F = I`, and a symmetric `A`:
`Var_lam(e^T A e) ≤ 4 V tr(A²) = 4 V ‖A‖_HS²`. -/
theorem IsObjMin.variance_le {π : ι → ℝ} {V ε : ℝ} {z : ι → n → ℝ} {lam : ι → ℝ}
    (h : IsObjMin π V ε z lam) (hπ : ∀ i, 0 < π i) (hV : 0 < V) (hε : 0 < ε)
    (hfloor : (moment lam z - ε • (1 : Matrix n n ℝ)).PosSemidef) (F : Matrix n m ℝ)
    (hF : Fᵀ * moment lam z * F = 1) (A : Matrix m m ℝ) (hA : Aᵀ = A) :
    ∑ i, lam i * (evalQuad F A z i - ∑ j, lam j * evalQuad F A z j) ^ 2 ≤
      4 * V * (A * A).trace := by
  set q := evalQuad F A z with hq
  set μ₀ := ∑ j, lam j * q j with hμ₀
  set f : ι → ℝ := fun i => q i - μ₀ with hfdef
  have hf : ∑ i, lam i * f i = 0 := by
    simp only [hfdef, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.1.2, one_mul, hμ₀,
      sub_self]
  set M := regMoment ε lam z with hMdef
  have hM : M.PosDef := posDef_regMoment hε h.1.1 z
  set K := F * A * Fᵀ with hKdef
  have hK : Kᵀ = K := by
    rw [hKdef, transpose_mul, transpose_mul, transpose_transpose, hA, Matrix.mul_assoc]
  have hqK : ∀ i, q i = z i ⬝ᵥ K *ᵥ z i := fun i => by
    rw [hq, evalQuad, hKdef, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (z i) F,
      ← mulVec_transpose]
  set H := moment (fun i => lam i * f i) z with hHdef
  have hH : Hᵀ = H := isHermitian_moment _ z
  set Var := ∑ i, lam i * f i ^ 2 with hVar
  have hVar0 : 0 ≤ Var := Finset.sum_nonneg fun i _ => mul_nonneg (h.1.1 i) (sq_nonneg _)
  have hVarKH : Var = (K * H).trace := by
    rw [hHdef, trace_mul_moment]
    simp only [← hqK]
    have : ∀ i, lam i * f i ^ 2 = lam i * f i * q i - μ₀ * (lam i * f i) := fun i => by
      simp only [hfdef]; ring
    rw [hVar]
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hf, mul_zero, sub_zero]
  have hsv : (M⁻¹ * H * (M⁻¹ * H)).trace ≤ V * Var :=
    h.trace_inv_mul_moment_sq_le hπ hV hε f hf
  have hcs := trace_mul_sq_le_weighted hM hK hH
  set P := Fᵀ * M * F with hPdef
  have hP : P.PosSemidef := by
    have := hM.posSemidef.conjTranspose_mul_mul_same F
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hP2 : ((2 : ℝ) • (1 : Matrix m m ℝ) - P).PosSemidef :=
    posSemidef_two_sub_compress hfloor hF
  have hKM : (K * M * K * M).trace = (A * P * A * P).trace := by
    have : K * M * K * M = F * (A * P * A * Fᵀ * M) := by
      rw [hKdef, hPdef]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    congr 1
    rw [hPdef]; simp only [Matrix.mul_assoc]
  have hAPA : (A * P * A).PosSemidef := by
    have := hP.conjTranspose_mul_mul_same A
    rwa [conjTranspose_eq_transpose_of_trivial, hA] at this
  have hs1 : (A * P * A * P).trace ≤ 2 * (A * P * A).trace := by
    have h0 := trace_mul_nonneg_of_posSemidef hP2 hAPA
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm P] at h0
    linarith
  have hs2 : (A * P * A).trace ≤ 2 * (A * A).trace := by
    have h0 := (hP2.conjTranspose_mul_mul_same A).trace_nonneg
    have e : A * ((2 : ℝ) • (1 : Matrix m m ℝ) - P) * A = (2 : ℝ) • (A * A) - A * P * A := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [conjTranspose_eq_transpose_of_trivial, hA, e, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul] at h0
    linarith
  have hAA : 0 ≤ (A * A).trace := by
    have := (posSemidef_conjTranspose_mul_self A).trace_nonneg
    rwa [conjTranspose_eq_transpose_of_trivial, hA] at this
  have hfinal : Var ^ 2 ≤ 4 * (A * A).trace * (V * Var) := by
    rw [hVarKH] at hsv ⊢
    have h1 : (K * M * K * M).trace ≤ 4 * (A * A).trace := by rw [hKM]; linarith
    have h3 : 0 ≤ (K * M * K * M).trace := by
      rw [hKM]; exact trace_mul_nonneg_of_posSemidef hAPA hP
    calc (K * H).trace ^ 2 ≤ (K * M * K * M).trace * (M⁻¹ * H * (M⁻¹ * H)).trace := hcs
      _ ≤ (K * M * K * M).trace * (V * (K * H).trace) := mul_le_mul_of_nonneg_left hsv h3
      _ ≤ 4 * (A * A).trace * (V * (K * H).trace) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hV.le (hVarKH ▸ hVar0))
  rcases hVar0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : Var * Var ≤ 4 * V * (A * A).trace * Var := by nlinarith
    exact le_of_mul_le_mul_right this hpos

/-! ### Part (d): the second-moment bound -/

/-- **Part (d).** For a minimizer `lam` with `B ≥ ε I`, evaluation vectors `e(i) = F^T z_i`
with `F^T B F = I`, a law `ρ`, and a matrix `0 ≤ Π ≤ I`:
`tr[Π (E_ρ[e e^T] - 2I)] ≤ 10 V KL(ρ ‖ lam)`. For `Π` the spectral projection of
`E_ρ[e e^T] - 2I` onto its positive part the left-hand side is the paper's
`tr[(E_ρ[e e^*] - 2I)₊]`. -/
theorem IsObjMin.trace_mul_sub_two_le {π : ι → ℝ} {V ε : ℝ} {z : ι → n → ℝ} {lam : ι → ℝ}
    (h : IsObjMin π V ε z lam) (hπ : ∀ i, 0 < π i) (hV : 0 < V) (hε : 0 < ε)
    (hfloor : (moment lam z - ε • (1 : Matrix n n ℝ)).PosSemidef) (F : Matrix n m ℝ)
    (hF : Fᵀ * moment lam z * F = 1) {rho : ι → ℝ} (hrho : IsLaw rho) (Pi : Matrix m m ℝ)
    (hP0 : Pi.PosSemidef) (hP1 : (1 - Pi).PosSemidef) :
    (Pi * (Fᵀ * moment rho z * F - (2 : ℝ) • (1 : Matrix m m ℝ))).trace ≤
      10 * V * klSum rho lam := by
  set M := regMoment ε lam z with hMdef
  set Mρ := regMoment ε rho z with hMρdef
  have hM : M.PosDef := posDef_regMoment hε h.1.1 z
  have hMρ : Mρ.PosDef := posDef_regMoment hε hrho.1 z
  have hdetM := hM.det_pos
  obtain ⟨R, hRt, hRR, hRu⟩ := exists_sqrt_of_posDef hM
  have hRit : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRt]
  have hMinv : M⁻¹ = R⁻¹ * R⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
  have hdetRR : R.det * R.det = M.det := by rw [← det_mul, hRR]
  have hinj : Function.Injective (R⁻¹).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (Matrix.isUnit_nonsing_inv_det_iff.2 hRu))
  set C := R⁻¹ * Mρ * R⁻¹ with hCdef
  have hC : C.PosDef := by
    have := hMρ.conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial, hRit] at this
  set G := R * F with hGdef
  have hGt : Gᵀ = Fᵀ * R := by rw [hGdef, transpose_mul, hRt]
  have hGG : Gᵀ * G = Fᵀ * M * F := by
    rw [hGt, hGdef, ← hRR]; simp only [Matrix.mul_assoc]
  set W := G * Pi * Gᵀ with hWdef
  have hW : W.PosSemidef := by
    have := hP0.mul_mul_conjTranspose_same G
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hP2 : ((2 : ℝ) • (1 : Matrix m m ℝ) - Gᵀ * G).PosSemidef := by
    rw [hGG]; exact posSemidef_two_sub_compress hfloor hF
  have hGG2 := posSemidef_smul_one_sub_mul_transpose (by norm_num : (0 : ℝ) ≤ 2) hP2
  have hW2 : ((2 : ℝ) • (1 : Matrix n n ℝ) - W).PosSemidef := by
    have h1 := hP1.mul_mul_conjTranspose_same G
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      at h1
    have e : (2 : ℝ) • (1 : Matrix n n ℝ) - W =
        ((2 : ℝ) • (1 : Matrix n n ℝ) - G * Gᵀ) + (G * Gᵀ - G * Pi * Gᵀ) := by
      rw [hWdef]; abel
    rw [e]
    exact hGG2.add h1
  have hD := trace_mul_sub_one_le hC hW hW2
  -- the left-hand side
  have hRC : R * (C - 1) = (Mρ - M) * R⁻¹ := by
    have hMR : M * R⁻¹ = R := by
      rw [← hRR, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRu, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.mul_one, hCdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hRu, Matrix.one_mul, Matrix.sub_mul, hMR]
  have e1 : (W * (C - 1)).trace = (Pi * (Fᵀ * (Mρ - M) * F)).trace := by
    have : W * (C - 1) = R * (F * Pi * Fᵀ * (Mρ - M) * R⁻¹) := by
      rw [hWdef, hGdef, transpose_mul, hRt,
        show R * F * Pi * (Fᵀ * R) * (C - 1) = R * F * Pi * Fᵀ * (R * (C - 1)) by
          simp only [Matrix.mul_assoc], hRC]
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRu,
      Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : Fᵀ * (Mρ - M) * F = Fᵀ * moment rho z * F - 1 := by
    rw [hMρdef, hMdef, regMoment, regMoment, add_sub_add_right_eq_sub, Matrix.mul_sub,
      Matrix.sub_mul, hF]
  have e3 : W.trace ≤ 2 * Pi.trace := by
    have h0 := trace_mul_nonneg_of_posSemidef hP0 hP2
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul] at h0
    have : W.trace = (Pi * (Gᵀ * G)).trace := by
      rw [hWdef, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    linarith
  have e4 : C.trace - Fintype.card n - Real.log C.det =
      (M⁻¹ * (Mρ - M)).trace - (Real.log Mρ.det - Real.log M.det) := by
    have hdet : C.det = Mρ.det / M.det := by
      rw [hCdef, det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', ← hdetRR]
      have hRd : R.det ≠ 0 := hRu.ne_zero
      field_simp
    have htr : C.trace = (M⁻¹ * Mρ).trace := by
      rw [hCdef, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hMinv]
    rw [hdet, htr, Real.log_div hMρ.det_pos.ne' hdetM.ne', Matrix.mul_sub, Matrix.trace_sub,
      Matrix.nonsing_inv_mul _ hdetM.ne'.isUnit, Matrix.trace_one]
  have hdef := h.trace_sub_log_det_le hπ hV hε hrho
  rw [e1, e2, e4] at hD
  have hsplit : (Pi * (Fᵀ * moment rho z * F - (2 : ℝ) • (1 : Matrix m m ℝ))).trace =
      (Pi * (Fᵀ * moment rho z * F - 1)).trace - Pi.trace := by
    have : Fᵀ * moment rho z * F - (2 : ℝ) • (1 : Matrix m m ℝ) =
        Fᵀ * moment rho z * F - 1 - 1 := by
      rw [two_smul]; abel
    rw [this, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  have hPi0 := hP0.trace_nonneg
  rw [hsplit]
  linarith

end CommunicationComplexity.CubeRootRank
