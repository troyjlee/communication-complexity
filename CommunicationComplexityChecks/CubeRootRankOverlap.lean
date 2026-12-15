import CommunicationComplexity

/-!
# Sanity checks for the comparison of anchors

These examples test `CommunicationComplexity.Bounds.CubeRootRank.Interpolation`,
`ProjectionOverlap` and `OverlapScale`:

* **a concrete instance of the norm bounds** (`interp_anchor_bounds`): two rows `s = (1)`,
  `s = (-1)` in dimension one, `W = 1`, scale `a = 1`;
* the nuclear-norm product inequality at `U = 1` is the Cauchy–Schwarz inequality for the trace,
  and it applies to a rectangular product (`2 × 4` times `4 × 3`, test matrix `2 × 3`);
* the sign matrix of the trace pairing: `signMat 0 = 1`, `signMat 1 = 1`, `signMat (-1) = -1`;
  for `X = diag(5, 1)`, `Y = diag(4, 0)` the sign of `X - Y = 1` is `1`, while `diag(1, -1)` is
  another symmetric orthogonal matrix satisfying the trace inequality, so the existential form
  `exists_sign_trace_le` does not determine the sign;
* the spectral projection of a multiple `r • 1` of the identity is `1` if `c ≤ r` and `0`
  otherwise; for `B = 0` and the threshold `c = 0` no `H` has `H B = P`, so the hypothesis
  `c > 0` of `exists_mul_eq_specProj` cannot be dropped;
* **a concrete instance of the abstract overlap estimate** (`overlap_ge_of_factor`): one row,
  `P = diag(1, 0)`, `Q = 1`, with all hypotheses proved;
* **the block estimate cannot be dropped**: for six rows, `R = J/6`, `μ = 1/6` and
  `P_i = Q_i = e_i e_i^T`, every other hypothesis of `overlap_ge_of_factor` holds and the
  conclusion fails (`1/5 > 1/6`);
* **a concrete instance of the two-scale and the multi-scale statements**
  (`levelProj_overlap_ge`, `scaleProj_overlap_ge`, `exists_scale_overlap`): one row, the point
  `0` of `ℝ`, `S = U = (1)`, `μ = 1`, `t = 1`. All interpolation maps are `(1)`, all projections
  are `(1)`, `r_j = 1`, and the maximizing index is `j = 0 < L = 2`.
-/

namespace CommunicationComplexityChecks.CubeRootRankOverlap

open Matrix CommunicationComplexity.CubeRootRank
open scoped MatrixOrder

/-! ### The norm bounds -/

theorem injective_rows : Function.Injective (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) := by
  intro i j h
  have h0 := congrFun h 0
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢ <;> norm_num at h0

/-- Part (b) for two rows in dimension one, with every hypothesis proved. -/
example (i : Fin 2) (v : Fin 1 → ℝ) :
    ((!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ v) i ^ 2 ≤
        (interp 1 (anchorPts 1 !![1; -1]) !![1; -1] i *ᵥ v) ⬝ᵥ
          (interp 1 (anchorPts 1 !![1; -1]) !![1; -1] i *ᵥ v) ∧
      (interp 1 (anchorPts 1 !![1; -1]) !![1; -1] i *ᵥ v) ⬝ᵥ
          (interp 1 (anchorPts 1 !![1; -1]) !![1; -1] i *ᵥ v) ≤
        ((!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ v) i ^ 2 +
          2 * (((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ v) ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ v))
            / 1 :=
  interp_anchor_bounds one_pos transpose_one (by simp) injective_rows i v

/-! ### The trace inequalities -/

/-- At `U = 1` the product inequality is the Cauchy–Schwarz inequality for the trace. -/
example (A : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ) :
    (A * B).trace ^ 2 ≤ frob A * frob B := by
  have h := trace_transpose_mul_mul_sq_le (U := (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (by simp) A B
  simpa using h

/-- A rectangular product: `A` is `2 × 4`, `B` is `4 × 3` and the test matrix is `2 × 3`. -/
example (U : Matrix (Fin 2) (Fin 3) ℝ) (hU : U * Uᵀ ≤ 1)
    (A : Matrix (Fin 2) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 3) ℝ) :
    (Uᵀ * (A * B)).trace ^ 2 ≤ frob A * frob B :=
  trace_transpose_mul_mul_sq_le hU A B

/-- The sign of a multiple of the identity: `1` for `r ≥ 0` and `-1` for `r < 0`. -/
theorem signMat_smul_one {n : Type*} [Fintype n] [DecidableEq n] (r : ℝ) :
    signMat (r • (1 : Matrix n n ℝ)) = if 0 ≤ r then 1 else -1 := by
  rw [signMat, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap]
  split_ifs <;> simp

/-- The convention `sign 0 = 1`. -/
example : signMat (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have := signMat_smul_one (n := Fin 2) 0
  simpa using this

example : signMat (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have := signMat_smul_one (n := Fin 2) 1
  simpa using this

example : signMat (-1 : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  have := signMat_smul_one (n := Fin 2) (-1)
  rw [neg_smul, one_smul] at this
  rw [this]
  norm_num

/-- The fixed-sign form of the trace pairing. -/
example {X Y : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ((X - Y) * (X - Y)).trace ≤ (signMat (X - Y) * (X * X - Y * Y)).trace :=
  trace_sub_mul_sub_le_trace_signMat_mul hX hY

/-- The existential form does not determine the sign: for `X = diag(5, 1)`, `Y = diag(4, 0)`,
`X - Y = 1` has the sign `1`, and `Z = diag(1, -1) ≠ 1` is symmetric, orthogonal and satisfies
the trace inequality. -/
example :
    signMat (Matrix.diagonal ![(5 : ℝ), 1] - Matrix.diagonal ![(4 : ℝ), 0]) = 1 ∧
      (Matrix.diagonal ![(1 : ℝ), -1] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 ∧
      (Matrix.diagonal ![(1 : ℝ), -1])ᵀ = Matrix.diagonal ![(1 : ℝ), -1] ∧
      Matrix.diagonal ![(1 : ℝ), -1] * (Matrix.diagonal ![(1 : ℝ), -1])ᵀ = 1 ∧
      ((Matrix.diagonal ![(5 : ℝ), 1] - Matrix.diagonal ![(4 : ℝ), 0]) *
          (Matrix.diagonal ![(5 : ℝ), 1] - Matrix.diagonal ![(4 : ℝ), 0])).trace ≤
        (Matrix.diagonal ![(1 : ℝ), -1] *
          (Matrix.diagonal ![(5 : ℝ), 1] * Matrix.diagonal ![(5 : ℝ), 1] -
            Matrix.diagonal ![(4 : ℝ), 0] * Matrix.diagonal ![(4 : ℝ), 0])).trace := by
  have hXY : Matrix.diagonal ![(5 : ℝ), 1] - Matrix.diagonal ![(4 : ℝ), 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal, Matrix.one_apply]
  refine ⟨?_, ?_, diagonal_transpose _, ?_, ?_⟩
  · rw [hXY]
    have := signMat_smul_one (n := Fin 2) 1
    simpa using this
  · intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
    norm_num [Matrix.diagonal] at he
  · rw [diagonal_transpose, diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal, Matrix.one_apply]
  · norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal]

example {X Y : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ∃ Sg : Matrix (Fin 3) (Fin 3) ℝ, Sgᵀ = Sg ∧ Sg * Sgᵀ = 1 ∧
      ((X - Y) * (X - Y)).trace ≤ (Sg * (X * X - Y * Y)).trace :=
  exists_sign_trace_le hX hY

/-! ### Spectral projections of multiples of the identity -/

theorem specProj_smul_one {n : Type*} [Fintype n] [DecidableEq n] (r c : ℝ) :
    specProj (r • (1 : Matrix n n ℝ)) c = if c ≤ r then 1 else 0 := by
  rw [specProj, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap]
  split_ifs <;> simp

theorem specProj_one {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≤ 1) :
    specProj (1 : Matrix n n ℝ) c = 1 := by
  have := specProj_smul_one (n := n) 1 c
  simpa [hc] using this

/-- The threshold must be positive in `exists_mul_eq_specProj`: for `B = 0` and `c = 0` the
projection is `1`, and `H B = 0`. -/
example : ¬∃ H : Matrix (Fin 1) (Fin 1) ℝ,
    H * (0 : Matrix (Fin 1) (Fin 1) ℝ) = specProj ((0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 0) 0 := by
  rintro ⟨H, hH⟩
  have h1 : specProj ((0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 0) 0 = 1 := by
    have := specProj_smul_one (n := Fin 1) 0 0
    simpa using this
  rw [h1, Matrix.mul_zero] at hH
  have := congrFun (congrFun hH 0) 0
  simp at this

/-! ### The abstract overlap estimate -/

/-- One row, `R = (1)`, `P = diag(1, 0)`, `Q = 1`: every hypothesis of `overlap_ge_of_factor`
is proved, with the factors `F = G = 0`. -/
example :
    (∑ _i : Fin 1, (1 : ℝ) * (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace) / 5 ≤
      ∑ i : Fin 1, ∑ x : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i x ^ 2 *
        ((diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * 1).trace := by
  refine overlap_ge_of_factor (μ := fun _ => 1) (R := (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (P := fun _ => diagonal ![1, 0]) (Q := fun _ => 1) (mid := Fin 1) PosSemidef.one
    (fun i => by simp) (fun _ => diagonal_transpose _) (fun _ => ?_) (fun _ => transpose_one)
    (fun _ => Matrix.one_mul 1) (fun _ => ?_) ?_ (F := fun _ => 0) (G := fun _ => 0)
    (fun i x => by simp) ?_
  · rw [diagonal_mul_diagonal]
    congr 1
    funext k
    fin_cases k <;> simp
  · rw [sub_self, Matrix.zero_mul, Matrix.zero_mul]
    exact smul_nonneg (by norm_num) (Matrix.nonneg_iff_posSemidef.2 PosSemidef.one)
  · simp [Matrix.trace, Fin.sum_univ_two]
  · simp only [frob, Matrix.zero_apply]
    simp
    positivity

/-- **The block estimate cannot be dropped.** Six rows, `R = J/6` (so `μ_i = 1/6` and
`R_{ix}² = 1/36`), `P_i = Q_i = e_i e_i^T`: `R` is positive semidefinite with `(R²)_{ii} = μ_i`,
the `P_i` are orthogonal projections, `(1 - Q_i) P_i (1 - Q_i) = 0 ≤ 1/64`,
`∑ μ_i tr Q_i ≤ 2 ∑ μ_i tr P_i`, and the conclusion of `overlap_ge_of_factor` fails. -/
example : ∃ (R : Matrix (Fin 6) (Fin 6) ℝ) (μ : Fin 6 → ℝ)
    (P : Fin 6 → Matrix (Fin 6) (Fin 6) ℝ), R.PosSemidef ∧ (∀ i, (R * R) i i = μ i) ∧
      (∀ i, (P i)ᵀ = P i) ∧ (∀ i, P i * P i = P i) ∧
      (∀ i, (1 - P i) * P i * (1 - P i) ≤ (1 / 64 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)) ∧
      ∑ i, μ i * (P i).trace ≤ 2 * ∑ i, μ i * (P i).trace ∧
      ¬((∑ i, μ i * (P i).trace) / 5 ≤ ∑ i, ∑ x, R i x ^ 2 * (P i * P x).trace) := by
  have hPP : ∀ i : Fin 6, (diagonal (Pi.single i (1 : ℝ)) : Matrix (Fin 6) (Fin 6) ℝ) *
      diagonal (Pi.single i 1) = diagonal (Pi.single i 1) := fun i => by
    rw [diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases h : k = i
    · simp [h]
    · simp [h]
  have htr : ∀ i x : Fin 6, ((diagonal (Pi.single i (1 : ℝ)) : Matrix (Fin 6) (Fin 6) ℝ) *
      diagonal (Pi.single x 1)).trace = if i = x then 1 else 0 := fun i x => by
    rw [diagonal_mul_diagonal, Matrix.trace_diagonal]
    by_cases h : i = x
    · subst h
      simp [Pi.single_apply]
    · simp [Pi.single_apply, h, show ¬x = i from fun h' => h h'.symm]
  have htr1 : ∀ i : Fin 6, (diagonal (Pi.single i (1 : ℝ)) : Matrix (Fin 6) (Fin 6) ℝ).trace = 1 :=
    fun i => by simp [Matrix.trace_diagonal]
  refine ⟨(1 / 6 : ℝ) • vecMulVec (fun _ => 1) (fun _ => 1), fun _ => 1 / 6,
    fun i => diagonal (Pi.single i 1), ?_, fun i => ?_, fun i => diagonal_transpose _, hPP,
    fun i => ?_, ?_, ?_⟩
  · exact Matrix.nonneg_iff_posSemidef.1 (smul_nonneg (by norm_num) (vecMulVec_self_nonneg _))
  · simp [Matrix.mul_apply, vecMulVec_apply]
  · have : (1 - diagonal (Pi.single i (1 : ℝ)) : Matrix (Fin 6) (Fin 6) ℝ) *
        diagonal (Pi.single i 1) = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
    rw [this, Matrix.zero_mul]
    exact smul_nonneg (by norm_num) (Matrix.nonneg_iff_posSemidef.2 PosSemidef.one)
  · simp only [htr1]
    norm_num
  · simp only [htr, htr1, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    simp
    norm_num

/-! ### One row: the two-scale and the multi-scale statements -/

/-- The single point `0` of `ℝ`. -/
def z₀ : Fin 1 → ℝ := fun _ => 0

theorem interp_one (a : ℝ) (i : Fin 1) :
    interp a z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) i = 1 := by
  have hG : gaussGram a z₀ = 1 := by
    ext i j
    rw [gaussGram_apply, Subsingleton.elim i j]
    simp [z₀, gaussKernel_self]
  have hD : diagonal (fun h => gaussKernel a (z₀ h) (z₀ i)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [z₀, gaussKernel_self]
  rw [interp_def, gaussFeat_def, hG, CFC.sqrt_one, hD]
  simp

theorem levelGram_one (a : ℝ) (i : Fin 1) :
    levelGram a z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) i = 1 := by
  simp [levelGram, interp_one]

theorem levelProj_one (a : ℝ) {lam : ℝ} (hlam : lam ^ 2 ≤ 1) (i : Fin 1) :
    levelProj a z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) lam i = 1 := by
  rw [levelProj, levelGram_one, specProj_one hlam]

theorem scaleLam_sq_le (j : ℕ) : scaleLam (Fintype.card (Fin 1)) j ^ 2 ≤ 1 := by
  have h1 : (1 / 8 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) ≤ (1 / 8) ^ j := by positivity
  have h3 : scaleLam (Fintype.card (Fin 1)) j = (1 / 8) ^ j / 16 := by
    simp [scaleLam]
  rw [h3]
  nlinarith

theorem scaleProj_one (t : ℝ) (j : ℕ) (i : Fin 1) :
    scaleProj t z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) j i = 1 :=
  levelProj_one _ (scaleLam_sq_le j) i

theorem scaleRank_one (t : ℝ) (j : ℕ) :
    scaleRank (fun _ : Fin 1 => (1 : ℝ)) t z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) j = 1 := by
  simp [scaleRank, scaleProj_one]

theorem isLaw_one : IsLaw (fun _ : Fin 1 => (1 : ℝ)) :=
  ⟨fun _ => zero_le_one, by simp⟩

/-- The two-scale statement at `a = 2`, `b = 1`, `lam = 1`, with every hypothesis proved. Both
projections are `(1)` and the tail vanishes. -/
example :
    (∑ i : Fin 1, (1 : ℝ) * (levelProj 2 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 i).trace) / 5 ≤
      ∑ i, ∑ x, coupling (fun _ : Fin 1 => (1 : ℝ)) (2 * 1 / (2 - 1)) z₀ i x *
        (levelProj 2 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 i *
          levelProj 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (1 / 8) x).trace := by
  have h1 : ∀ i, levelProj 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 / 8) i = 1 := fun i => levelProj_one 1 (by norm_num) i
  have h2 : ∀ i, levelProj 2 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 i = 1 := fun i => levelProj_one 2 (by norm_num) i
  refine levelProj_overlap_ge (Function.injective_of_subsingleton _) 1 1 one_pos one_lt_two
    (fun _ => zero_le_one) one_pos ?_ ?_
  · simp only [h1, h2]
    simp
  · simp only [h1, h2]
    simp

/-- The multi-scale statement for one row: `r_0 = 1 > 1/2`, `j = 0` maximizes `2^{-j} r_j`, and
`0 < L`. Every hypothesis of `scaleProj_overlap_ge` is proved. -/
example :
    0 < scaleL (Fintype.card (Fin 1)) ∧
      scaleRank (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 / 5 ≤
        ∑ i, ∑ x, coupling (fun _ : Fin 1 => (1 : ℝ))
            (scaleA 1 (Fintype.card (Fin 1)) 0 * scaleA 1 (Fintype.card (Fin 1)) (0 + 1) /
              (scaleA 1 (Fintype.card (Fin 1)) 0 - scaleA 1 (Fintype.card (Fin 1)) (0 + 1)))
            z₀ i x *
          (scaleProj 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 i *
            scaleProj 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (0 + 1) x).trace := by
  refine scaleProj_overlap_ge (Function.injective_of_subsingleton _) 1 1 one_pos isLaw_one
    (by rw [scaleRank_one]; norm_num) (Nat.zero_le _) fun l _ => ?_
  rw [scaleRank_one, scaleRank_one]
  have : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  rw [pow_zero, div_one, div_le_one (by positivity)]
  exact this

/-- For one row a maximizing index exists, with all conclusions. -/
example : ∃ j < scaleL (Fintype.card (Fin 1)), ∃ c : ℝ,
    c = scaleA 1 (Fintype.card (Fin 1)) j * scaleA 1 (Fintype.card (Fin 1)) (j + 1) /
      (scaleA 1 (Fintype.card (Fin 1)) j - scaleA 1 (Fintype.card (Fin 1)) (j + 1)) ∧ 0 < c ∧
    (∀ l ≤ scaleL (Fintype.card (Fin 1)),
      scaleRank (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) l / 2 ^ l ≤
        scaleRank (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) j / 2 ^ j) ∧
    (∀ i x, 0 ≤ coupling (fun _ : Fin 1 => (1 : ℝ)) c z₀ i x) ∧
    (∀ i, ∑ x, coupling (fun _ : Fin 1 => (1 : ℝ)) c z₀ i x = 1) ∧
    (∀ x, ∑ i, coupling (fun _ : Fin 1 => (1 : ℝ)) c z₀ i x = 1) ∧
    scaleRank (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) j / 5 ≤
      ∑ i, ∑ x, coupling (fun _ : Fin 1 => (1 : ℝ)) c z₀ i x *
        (scaleProj 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) j i *
          scaleProj 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (j + 1) x).trace :=
  exists_scale_overlap (Function.injective_of_subsingleton _) 1 1 one_pos isLaw_one
    (by rw [scaleRank_one]; norm_num)

/-- If the single row has a nonzero projection at level `0`, then `r_0 > 1/2`. -/
example : 1 / 2 < scaleRank (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 := by
  classical
  refine half_lt_scaleRank_zero (fun _ => zero_le_one) 1 z₀ 1 1 ?_
  simp [scaleProj_one]
  norm_num

end CommunicationComplexityChecks.CubeRootRankOverlap
