import CommunicationComplexity.Bounds.CubeRootRank.ProjectionOverlap

/-!
# A scale with overlapping row projections

Song–Zhang, Lemma "A scale with overlapping row projections": at an index `j` maximizing
`2^{-j} r_j`, the projections of level `j` and `j + 1` overlap under a coupling of the row law
with itself.

## Setting

`d` is the number of columns of `U` (`Fintype.card κ`), `L = scaleL d = ⌈log₂(4d)⌉`,
`a_j = scaleA t d j = t (2 - j/L)`, `λ_j = scaleLam d j = 8^{-j}/(16 d)`.
`scaleProj t z S U j i` is `P_{ij}`, the right singular projection of
`B_{ij} = J_{i,a_j} U` for the singular values at least `λ_j`, and
`scaleRank μ t z S U j` is `r_j = ∑_i μ_i tr P_{ij}`. `IsLaw μ` says that `μ` is a probability
law on the finite set of rows.

## Results

* `inv_scaleLam_le`: `λ_L⁻¹ ≤ 2¹³ d⁴` for `d ≥ 1`.
* `trace_compress_le_sum`: the part of a positive semidefinite matrix below a threshold, split by
  a ladder of thresholds.
* `trace_specProj_mono`: for `0 ⪯ A ⪯ B` and `c > 0` the spectral projection of `A` for the
  eigenvalues at least `c` has trace at most that of `B`.
* `half_lt_scaleRank_zero`: if the rows with `P_{i0} ≠ 0` have mass more than `1/2` then
  `r_0 > 1/2`.
* `scaleProj_overlap_ge`: if `μ` is a law, `r_0 > 1/2` and `j ≤ L` maximizes `2^{-j} r_j` over
  the indices at most `L`, then `j < L` and `∑_{ix} π_{ix} tr(P_{ij} P_{x,j+1}) ≥ r_j / 5` for
  `π = coupling μ c z`, `c = a_j a_{j+1}/(a_j - a_{j+1})`. Both marginals of `π` are `μ`
  (`sum_coupling_right`, `sum_coupling_left` in `ProjectionOverlap.lean`).
* `exists_scale_overlap`: a maximizing index exists, and all conclusions hold at it.

## Differences from the paper

* The hypothesis `μ_X{i : P_{i0} ≠ 0} > 1/2` is replaced by its consequence `r_0 > 1/2`
  (`half_lt_scaleRank_zero` is the implication).
* The points `z` are any distinct points of a real inner product space, `S` is any matrix and
  `U` is any matrix with `d` columns; the paper has `z_h = W s_h / 2` and `U = D^{-1/2}` with
  `D ⪰ I` of size `d`. `t > 0` replaces `t ∈ [1, n]`. No `n` and no bound on `‖W s_h‖` appear.
  These are weaker hypotheses.
* `d ≥ 1` is not assumed; it follows from `r_0 > 1/2`.
* The projections are spectral projections of `B^* B` by the functional calculus, and the feature
  spaces are finite dimensional, as in `ProjectionOverlap.lean` and `GaussianGram.lean`.
* In the tail estimate the count of the eigenvalues of `B_{x,j+1}^* B_{x,j+1}` that are at least
  `λ_l²` is bounded by `tr P_{xl}` through `trace_specProj_mono`, whose proof compares ranks.

## Not proved

Nothing in this file. The potential `F(μ_X, D)` of the lemma and its bounds
`(log 2) R ≤ F(μ_X, D) ≲ R log²(2n) + 1` are in `TransportPotential.lean` (`transportPot`,
`log_two_mul_le_transportPot`, `transportPot_le`, `transportPot_anchor_bounds`).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

/-! ### Counting eigenvalues -/

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A number below `c 0` is below `c n` or lies under one of the steps `c h`, `h < n`, of a
ladder of thresholds. -/
theorem threshold_le_sum (c : ℕ → ℝ) (hc : ∀ h, 0 ≤ c h) (x : ℝ) (n : ℕ) :
    (if c 0 ≤ x then 0 else x) ≤
      ∑ h ∈ Finset.range n, c h * (if c (h + 1) ≤ x then (1 : ℝ) else 0) + c n := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    split_ifs with h
    · exact hc 0
    · exact (not_le.1 h).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : c (n + 1) ≤ x
    · simp only [h, ↓reduceIte, mul_one]
      linarith [hc (n + 1)]
    · have hs : 0 ≤ ∑ h ∈ Finset.range n, c h * (if c (h + 1) ≤ x then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun h _ => mul_nonneg (hc h) (by split_ifs <;> norm_num)
      simp only [h, ↓reduceIte, mul_zero, add_zero]
      split_ifs
      · linarith [hc (n + 1)]
      · linarith [not_le.1 h]

/-- **The tail below a threshold, by levels.** For `M ⪰ 0`, thresholds `c h ≥ 0` and the
spectral projections `E_h` of `M` for the eigenvalues at least `c h`:
`tr((1 - E_0) M (1 - E_0)) ≤ ∑_{h < n} c_h tr E_{h+1} + d c_n`, where `d` is the dimension. -/
theorem trace_compress_le_sum {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (c : ℕ → ℝ)
    (hc : ∀ h, 0 ≤ c h) (n : ℕ) :
    ((1 - specProj M (c 0)) * M * (1 - specProj M (c 0))).trace ≤
      ∑ h ∈ Finset.range n, c h * (specProj M (c (h + 1))).trace + Fintype.card ι * c n := by
  obtain ⟨O, d, hO1, hO2, -, hMd, hP⟩ := exists_specProj_frame hM
  have hL : ((1 - specProj M (c 0)) * M * (1 - specProj M (c 0))).trace =
      ∑ k, if c 0 ≤ d k then 0 else d k := by
    rw [hP]
    nth_rewrite 1 [hMd]
    rw [← conjDiag_one hO2, conjDiag_sub, conjDiag_mul hO1, conjDiag_mul hO1, trace_conjDiag hO1]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have hR : ∀ h, (specProj M (c (h + 1))).trace =
      ∑ k, if c (h + 1) ≤ d k then (1 : ℝ) else 0 := fun h => by
    rw [hP, trace_conjDiag hO1]
  rw [hL]
  simp only [hR]
  calc ∑ k, (if c 0 ≤ d k then 0 else d k)
      ≤ ∑ k, (∑ h ∈ Finset.range n, c h * (if c (h + 1) ≤ d k then (1 : ℝ) else 0) + c n) :=
        Finset.sum_le_sum fun k _ => threshold_le_sum c hc (d k) n
    _ = ∑ h ∈ Finset.range n, c h * ∑ k, (if c (h + 1) ≤ d k then (1 : ℝ) else 0) +
          Fintype.card ι * c n := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        simp only [Finset.mul_sum]

theorem eq_zero_of_dotProduct_conjDiag_nonpos {O : Matrix ι ι ℝ} (hO2 : O * Oᵀ = 1)
    {w : ι → ℝ} (hw : ∀ k, 0 < w k) {v : ι → ℝ}
    (h : v ⬝ᵥ (O * diagonal w * Oᵀ) *ᵥ v ≤ 0) : v = 0 := by
  set u := Oᵀ *ᵥ v with hu
  have e : v ⬝ᵥ (O * diagonal w * Oᵀ) *ᵥ v = ∑ k, w k * u k ^ 2 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← hu]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e] at h
  have hz : ∀ k, u k = 0 := by
    intro k
    by_contra hk
    have : 0 < ∑ k, w k * u k ^ 2 :=
      Finset.sum_pos' (fun k _ => mul_nonneg (hw k).le (sq_nonneg _))
        ⟨k, Finset.mem_univ _, mul_pos (hw k) (by positivity)⟩
    linarith
  have hv : v = O *ᵥ u := by rw [hu, mulVec_mulVec, hO2, one_mulVec]
  rw [hv, show u = 0 from funext hz, mulVec_zero]

/-- The trace of a spectral projection is its rank. -/
theorem trace_specProj_eq_rank {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (c : ℝ) :
    (specProj M c).trace = ((specProj M c).rank : ℝ) := by
  obtain ⟨O, d, hO1, hO2, -, -, hP⟩ := exists_specProj_frame hM
  have hdet : IsUnit O.det := (Matrix.isUnit_iff_isUnit_det O).1 ⟨⟨O, Oᵀ, hO2, hO1⟩, rfl⟩
  have hdet' : IsUnit Oᵀ.det := by rwa [det_transpose]
  rw [hP, trace_conjDiag hO1, rank_mul_eq_left_of_isUnit_det _ _ hdet',
    rank_mul_eq_right_of_isUnit_det _ _ hdet, rank_diagonal, Fintype.card_subtype,
    Finset.sum_boole]
  congr 2
  ext k
  simp

/-- **Monotonicity of the number of large eigenvalues.** For `0 ⪯ A ⪯ B` and `c > 0`, `A` has at
most as many eigenvalues at least `c` as `B`, in terms of the traces of the spectral
projections. -/
theorem trace_specProj_mono {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : A ≤ B) {c : ℝ} (hc : 0 < c) : (specProj A c).trace ≤ (specProj B c).trace := by
  rw [trace_specProj_eq_rank hA, trace_specProj_eq_rank hB, Nat.cast_le]
  have hker : ∀ v : ι → ℝ, specProj A c *ᵥ v = v → specProj B c *ᵥ v = 0 → v = 0 := by
    intro v hv1 hv2
    obtain ⟨O, d, hO1, hO2, -, hMd, hP⟩ := exists_specProj_frame hB
    have q1 : c * (v ⬝ᵥ v) ≤ v ⬝ᵥ B *ᵥ v := by
      have := dotProduct_mulVec_le_of_le ((smul_specProj_le hA c).trans hAB) v
      rwa [smul_mulVec, dotProduct_smul, hv1, smul_eq_mul] at this
    have hv3 : (1 - specProj B c) *ᵥ v = v := by rw [sub_mulVec, one_mulVec, hv2, sub_zero]
    have hBt : (1 - specProj B c)ᵀ = 1 - specProj B c := by
      rw [transpose_sub, transpose_one, specProj_transpose hB]
    have q2 : v ⬝ᵥ ((1 - specProj B c) * B * (1 - specProj B c)) *ᵥ v = v ⬝ᵥ B *ᵥ v := by
      rw [← mulVec_mulVec, hv3, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hBt, hv3]
    have e3 : c • (1 : Matrix ι ι ℝ) - (1 - specProj B c) * B * (1 - specProj B c) =
        O * diagonal (fun k => c * 1 - (1 - if c ≤ d k then (1 : ℝ) else 0) * d k *
          (1 - if c ≤ d k then (1 : ℝ) else 0)) * Oᵀ := by
      rw [hP]
      nth_rewrite 1 [hMd]
      rw [← conjDiag_one hO2, conjDiag_sub, conjDiag_mul hO1, conjDiag_mul hO1, smul_conjDiag,
        conjDiag_sub]
    refine eq_zero_of_dotProduct_conjDiag_nonpos hO2 (fun k => ?_) (v := v) (le_of_eq_of_le
      (congrArg (fun N : Matrix ι ι ℝ => v ⬝ᵥ N *ᵥ v) e3.symm) ?_)
    · split_ifs with h
      · simpa using hc
      · have := not_le.1 h
        simpa using this
    · show v ⬝ᵥ (c • (1 : Matrix ι ι ℝ) - (1 - specProj B c) * B * (1 - specProj B c)) *ᵥ v ≤ 0
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, q2, smul_eq_mul]
      linarith
  have h1 : (specProj A c).rank ≤ (specProj B c * specProj A c).rank := by
    have hk : LinearMap.ker (specProj B c * specProj A c).mulVecLin ≤
        LinearMap.ker (specProj A c).mulVecLin := by
      intro u hu
      rw [LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
      refine hker (specProj A c *ᵥ u) ?_ ?_
      · rw [mulVec_mulVec, specProj_mul_self hA]
      · rw [mulVec_mulVec]
        exact hu
    have r1 := LinearMap.finrank_range_add_finrank_ker (specProj B c * specProj A c).mulVecLin
    have r2 := LinearMap.finrank_range_add_finrank_ker (specProj A c).mulVecLin
    have r3 := Submodule.finrank_mono hk
    rw [Matrix.rank, Matrix.rank]
    omega
  exact h1.trans (rank_mul_le_left _ _)

/-- A nonzero spectral projection has trace at least one. -/
theorem one_le_trace_specProj {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {c : ℝ}
    (h : specProj M c ≠ 0) : 1 ≤ (specProj M c).trace := by
  obtain ⟨O, d, hO1, -, -, -, hP⟩ := exists_specProj_frame hM
  rw [hP] at h ⊢
  rw [trace_conjDiag hO1]
  have hex : ∃ k, c ≤ d k := by
    by_contra hcon
    push Not at hcon
    apply h
    have : (fun k => if c ≤ d k then (1 : ℝ) else 0) = fun _ => 0 := by
      funext k
      simp [not_le.2 (hcon k)]
    rw [this]
    simp
  obtain ⟨k, hk⟩ := hex
  calc (1 : ℝ) = if c ≤ d k then (1 : ℝ) else 0 := by simp [hk]
    _ ≤ ∑ k, if c ≤ d k then (1 : ℝ) else 0 :=
      Finset.single_le_sum (f := fun k => if c ≤ d k then (1 : ℝ) else 0)
        (fun k _ => by split_ifs <;> norm_num) (Finset.mem_univ k)

end Count

/-! ### The scales -/

/-- The number of levels `L = ⌈log₂(4d)⌉`. -/
def scaleL (d : ℕ) : ℕ := Nat.clog 2 (4 * d)

/-- The scales `a_j = t (2 - j/L)`. -/
noncomputable def scaleA (t : ℝ) (d j : ℕ) : ℝ := t * (2 - (j : ℝ) / scaleL d)

/-- The thresholds `λ_j = 8^{-j} / (16 d)`. -/
noncomputable def scaleLam (d j : ℕ) : ℝ := (1 / 8) ^ j / (16 * d)

theorem four_mul_le_two_pow_scaleL (d : ℕ) : 4 * d ≤ 2 ^ scaleL d :=
  Nat.le_pow_clog (by norm_num) _

theorem scaleL_pos {d : ℕ} (hd : 1 ≤ d) : 0 < scaleL d := by
  by_contra h
  have h0 : scaleL d = 0 := by omega
  have := four_mul_le_two_pow_scaleL d
  rw [h0] at this
  omega

theorem scaleLam_pos {d : ℕ} (hd : 1 ≤ d) (j : ℕ) : 0 < scaleLam d j := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold scaleLam
  positivity

theorem scaleLam_add (d j h : ℕ) : scaleLam d (j + h) = scaleLam d j * (1 / 8) ^ h := by
  unfold scaleLam
  rw [pow_add]
  ring

theorem scaleLam_succ (d j : ℕ) : scaleLam d (j + 1) = scaleLam d j / 8 := by
  rw [scaleLam_add]
  ring

theorem le_scaleA {t : ℝ} (ht : 0 ≤ t) {d l : ℕ} (hL : 0 < scaleL d) (hl : l ≤ scaleL d) :
    t ≤ scaleA t d l := by
  have hL' : (0 : ℝ) < scaleL d := by exact_mod_cast hL
  have h1 : (l : ℝ) / scaleL d ≤ 1 := by
    rw [div_le_one hL']
    exact_mod_cast hl
  unfold scaleA
  nlinarith

theorem scaleA_lt {t : ℝ} (ht : 0 < t) {d l l' : ℕ} (hL : 0 < scaleL d) (h : l < l') :
    scaleA t d l' < scaleA t d l := by
  have hL' : (0 : ℝ) < scaleL d := by exact_mod_cast hL
  have h1 : (l : ℝ) / scaleL d < (l' : ℝ) / scaleL d :=
    div_lt_div_of_pos_right (by exact_mod_cast h) hL'
  unfold scaleA
  nlinarith

/-- `λ_L⁻¹ ≤ 2¹³ d⁴`. -/
theorem inv_scaleLam_le {d : ℕ} (hd : 1 ≤ d) :
    (scaleLam d (scaleL d))⁻¹ ≤ 2 ^ 13 * (d : ℝ) ^ 4 := by
  have hlt : 2 ^ (scaleL d - 1) < 4 * d := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hL := scaleL_pos hd
  have h2 : (2 : ℝ) ^ scaleL d ≤ 8 * d := by
    have h3 : 2 ^ scaleL d < 8 * d := by
      have : 2 ^ scaleL d = 2 ^ (scaleL d - 1) * 2 := by
        rw [← pow_succ]
        congr 1
        omega
      omega
    exact_mod_cast h3.le
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h8 : (8 : ℝ) ^ scaleL d = ((2 : ℝ) ^ scaleL d) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h9 : ((2 : ℝ) ^ scaleL d) ^ 3 ≤ (8 * d) ^ 3 := by gcongr
  have e : (scaleLam d (scaleL d))⁻¹ = 16 * d * 8 ^ scaleL d := by
    unfold scaleLam
    rw [one_div, inv_pow, inv_div, div_inv_eq_mul]
  rw [e, h8]
  nlinarith [mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 16 * d)]

section Scales

variable {X ι κ E : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The projection `P_{ij}`: the right singular projection of `B_{ij} = J_{i,a_j} U` for the
singular values at least `λ_j`, with `d` the number of columns of `U`. -/
noncomputable def scaleProj (t : ℝ) (z : X → E) (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) (j : ℕ)
    (i : X) : Matrix κ κ ℝ :=
  levelProj (scaleA t (Fintype.card κ) j) z S U (scaleLam (Fintype.card κ) j) i

/-- The expected rank `r_j = ∑_i μ_i tr P_{ij}`. -/
noncomputable def scaleRank (μ : X → ℝ) (t : ℝ) (z : X → E) (S : Matrix X ι ℝ)
    (U : Matrix ι κ ℝ) (j : ℕ) : ℝ :=
  ∑ i, μ i * (scaleProj t z S U j i).trace

omit [InnerProductSpace ℝ E] in
theorem scaleRank_nonneg {μ : X → ℝ} (hμ : ∀ i, 0 ≤ μ i) (t : ℝ) (z : X → E)
    (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) (j : ℕ) : 0 ≤ scaleRank μ t z S U j :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (hμ i) (trace_specProj_nonneg (levelGram_posSemidef _ z S U i) _)

omit [InnerProductSpace ℝ E] in
theorem scaleRank_le_card {μ : X → ℝ} (hμ : IsLaw μ) (t : ℝ) (z : X → E)
    (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) (j : ℕ) :
    scaleRank μ t z S U j ≤ Fintype.card κ := by
  calc scaleRank μ t z S U j ≤ ∑ i, μ i * (Fintype.card κ : ℝ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (trace_specProj_le_card (levelGram_posSemidef _ z S U i) _) (hμ.1 i)
    _ = Fintype.card κ := by rw [← Finset.sum_mul, hμ.2, one_mul]

open Classical in
omit [InnerProductSpace ℝ E] in
/-- If the rows with `P_{i0} ≠ 0` have mass more than `1/2`, then `r_0 > 1/2`. -/
theorem half_lt_scaleRank_zero {μ : X → ℝ} (hμ : ∀ i, 0 ≤ μ i) (t : ℝ) (z : X → E)
    (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ)
    (h : 1 / 2 < ∑ i, if scaleProj t z S U 0 i ≠ 0 then μ i else 0) :
    1 / 2 < scaleRank μ t z S U 0 := by
  refine h.trans_le (Finset.sum_le_sum fun i _ => ?_)
  split_ifs with hi
  · have := one_le_trace_specProj (levelGram_posSemidef _ z S U i) hi
    have h2 := mul_le_mul_of_nonneg_left this (hμ i)
    rwa [mul_one] at h2
  · exact mul_nonneg (hμ i) (trace_specProj_nonneg (levelGram_posSemidef _ z S U i) _)

/-- **A scale with overlapping row projections.** Let `μ` be a probability law on the rows with
`r_0 > 1/2`, and let `j ≤ L` maximize `2^{-j} r_j`. Then `j < L` and, with
`c = a_j a_{j+1} / (a_j - a_{j+1})` and the coupling `π = coupling μ c z` (whose marginals are
both `μ`, see `sum_coupling_right` and `sum_coupling_left`),
`∑_{ix} π_{ix} tr(P_{ij} P_{x,j+1}) ≥ r_j / 5`. -/
theorem scaleProj_overlap_ge {z : X → E} (hz : Function.Injective z) (S : Matrix X ι ℝ)
    (U : Matrix ι κ ℝ) {t : ℝ} (ht : 0 < t) {μ : X → ℝ} (hμ : IsLaw μ)
    (h0 : 1 / 2 < scaleRank μ t z S U 0) {j : ℕ} (hj : j ≤ scaleL (Fintype.card κ))
    (hmax : ∀ l ≤ scaleL (Fintype.card κ),
      scaleRank μ t z S U l / 2 ^ l ≤ scaleRank μ t z S U j / 2 ^ j) :
    j < scaleL (Fintype.card κ) ∧
      scaleRank μ t z S U j / 5 ≤
        ∑ i, ∑ x, coupling μ (scaleA t (Fintype.card κ) j * scaleA t (Fintype.card κ) (j + 1) /
            (scaleA t (Fintype.card κ) j - scaleA t (Fintype.card κ) (j + 1))) z i x *
          (scaleProj t z S U j i * scaleProj t z S U (j + 1) x).trace := by
  set d := Fintype.card κ with hd_def
  set L := scaleL d with hL_def
  set r := scaleRank μ t z S U with hr_def
  have hrd : ∀ l, r l ≤ d := fun l => scaleRank_le_card hμ t z S U l
  have hr0 : ∀ l, 0 ≤ r l := fun l => scaleRank_nonneg hμ.1 t z S U l
  have hd : 1 ≤ d := by
    by_contra hcon
    have hd0 : d = 0 := by omega
    have := hrd 0
    rw [hd0] at this
    norm_num at this
    linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLpos : 0 < L := scaleL_pos hd
  have h4 : (4 : ℝ) * d ≤ 2 ^ L := by exact_mod_cast four_mul_le_two_pow_scaleL d
  -- maximality without division
  have hmax' : ∀ l ≤ L, r l * 2 ^ j ≤ r j * 2 ^ l := fun l hl => by
    have := hmax l hl
    rwa [div_le_div_iff₀ (by positivity) (by positivity)] at this
  have hrj : 2 ^ j / 2 < r j := by
    have := hmax' 0 (Nat.zero_le _)
    rw [pow_zero, mul_one] at this
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    nlinarith
  have hjL : j < L := by
    refine lt_of_le_of_ne hj fun hcon => ?_
    have := hrd j
    rw [hcon] at hrj
    rw [hcon] at this
    linarith
  refine ⟨hjL, ?_⟩
  have hb : 0 < scaleA t d (j + 1) := ht.trans_le (le_scaleA ht.le hLpos hjL)
  have hab : scaleA t d (j + 1) < scaleA t d j := scaleA_lt ht hLpos (Nat.lt_succ_self j)
  have hlam : 0 < scaleLam d j := scaleLam_pos hd j
  have hrr : r (j + 1) ≤ 2 * r j := by
    have := hmax' (j + 1) hjL
    rw [pow_succ] at this
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    exact le_of_mul_le_mul_right (by linarith) h2
  -- the tail of level `j + 1`
  set lam1 := scaleLam d (j + 1) with hlam1
  have hlam1pos : 0 < lam1 := scaleLam_pos hd _
  set n := L - (j + 1) with hn
  have hLn : L = j + 1 + n := by omega
  set c : ℕ → ℝ := fun h => scaleLam d (j + 1 + h) ^ 2 with hc_def
  have hch : ∀ h, c h = lam1 ^ 2 * (1 / 64) ^ h := fun h => by
    simp only [hc_def]
    rw [scaleLam_add, mul_pow, ← pow_mul, mul_comm h 2, pow_mul, ← hlam1]
    norm_num
  have hM := fun (l : ℕ) (x : X) => levelGram_posSemidef (scaleA t d l) z S U x
  have htail : ∑ x, μ x * ((1 - scaleProj t z S U (j + 1) x) *
      levelGram (scaleA t d (j + 1)) z S U x * (1 - scaleProj t z S U (j + 1) x)).trace ≤
      6 * lam1 ^ 2 * r j := by
    -- one row
    have hrow : ∀ x, ((1 - scaleProj t z S U (j + 1) x) *
        levelGram (scaleA t d (j + 1)) z S U x * (1 - scaleProj t z S U (j + 1) x)).trace ≤
        ∑ h ∈ Finset.range n, c h * (scaleProj t z S U (j + 1 + (h + 1)) x).trace + d * c n := by
      intro x
      refine (trace_compress_le_sum (hM (j + 1) x) c (fun h => sq_nonneg _) n).trans ?_
      refine add_le_add (Finset.sum_le_sum fun h hh => ?_) le_rfl
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hl : j + 1 + (h + 1) ≤ L := by
        have := Finset.mem_range.1 hh
        omega
      exact trace_specProj_mono (hM (j + 1) x) (hM (j + 1 + (h + 1)) x)
        (interp_mul_gram_antitone (ht.trans_le (le_scaleA ht.le hLpos hl))
          (scaleA_lt ht hLpos (by omega)) hz S U x)
        (sq_pos_of_pos (scaleLam_pos hd _))
    have hsum : ∑ x, μ x * ((1 - scaleProj t z S U (j + 1) x) *
        levelGram (scaleA t d (j + 1)) z S U x * (1 - scaleProj t z S U (j + 1) x)).trace ≤
        ∑ h ∈ Finset.range n, c h * r (j + 1 + (h + 1)) + d * c n := by
      calc _ ≤ ∑ x, μ x * (∑ h ∈ Finset.range n,
              c h * (scaleProj t z S U (j + 1 + (h + 1)) x).trace + d * c n) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hμ.1 x)
        _ = ∑ h ∈ Finset.range n, c h * r (j + 1 + (h + 1)) + d * c n := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun h _ => ?_
            simp only [hr_def, scaleRank, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
    -- the levels above `j + 1`
    have hlev : ∀ h ∈ Finset.range n, c h * r (j + 1 + (h + 1)) ≤
        lam1 ^ 2 * r j * 4 * (1 / 32) ^ h := by
      intro h hh
      have hl : j + 1 + (h + 1) ≤ L := by
        have := Finset.mem_range.1 hh
        omega
      have h1 := hmax' _ hl
      have e : (2 : ℝ) ^ (j + 1 + (h + 1)) = 2 ^ j * (4 * 2 ^ h) := by
        rw [show j + 1 + (h + 1) = j + (h + 2) by ring, pow_add, pow_add]
        norm_num
        ring
      rw [e] at h1
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      have h3 : r (j + 1 + (h + 1)) ≤ r j * (4 * 2 ^ h) :=
        le_of_mul_le_mul_right (by linarith) h2
      have e2 : (1 / 64 : ℝ) ^ h * 2 ^ h = (1 / 32) ^ h := by
        rw [← mul_pow]
        norm_num
      calc c h * r (j + 1 + (h + 1)) ≤ lam1 ^ 2 * (1 / 64) ^ h * (r j * (4 * 2 ^ h)) := by
            rw [hch]
            exact mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = lam1 ^ 2 * r j * 4 * ((1 / 64) ^ h * 2 ^ h) := by ring
        _ = lam1 ^ 2 * r j * 4 * (1 / 32) ^ h := by rw [e2]
    have hgeom : ∑ h ∈ Finset.range n, (1 / 32 : ℝ) ^ h ≤ 32 / 31 := by
      rw [geom_sum_eq (by norm_num)]
      have : (0 : ℝ) ≤ (1 / 32) ^ n := by positivity
      rw [div_le_iff_of_neg (by norm_num)]
      linarith
    -- the eigenvalues below `λ_L`
    have hlow : d * c n ≤ lam1 ^ 2 * r j := by
      have e1 : (2 : ℝ) ^ L = 2 ^ j * 2 * 2 ^ n := by rw [hLn, pow_add, pow_succ]
      have e2 : (1 / 64 : ℝ) ^ n * 2 ^ n ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have h64 : (0 : ℝ) ≤ (1 / 64) ^ n := by positivity
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      have h2j : (0 : ℝ) < 2 ^ j := by positivity
      rw [e1] at h4
      have h5 : (d : ℝ) * (1 / 64) ^ n ≤ r j := by
        have h6 : (4 : ℝ) * d * (1 / 64) ^ n ≤ 2 ^ j * 2 := by
          calc (4 : ℝ) * d * (1 / 64) ^ n ≤ 2 ^ j * 2 * 2 ^ n * (1 / 64) ^ n :=
                mul_le_mul_of_nonneg_right h4 h64
            _ = 2 ^ j * 2 * ((1 / 64) ^ n * 2 ^ n) := by ring
            _ ≤ 2 ^ j * 2 * 1 := mul_le_mul_of_nonneg_left e2 (by positivity)
            _ = 2 ^ j * 2 := mul_one _
        linarith
      rw [hch]
      calc (d : ℝ) * (lam1 ^ 2 * (1 / 64) ^ n) = lam1 ^ 2 * (d * (1 / 64) ^ n) := by ring
        _ ≤ lam1 ^ 2 * r j := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
    refine hsum.trans ?_
    have h7 : ∑ h ∈ Finset.range n, c h * r (j + 1 + (h + 1)) ≤
        lam1 ^ 2 * r j * 4 * (32 / 31) := by
      refine (Finset.sum_le_sum hlev).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hgeom
        (mul_nonneg (mul_nonneg (sq_nonneg _) (hr0 j)) (by norm_num))
    have h8 : 0 ≤ lam1 ^ 2 * r j := mul_nonneg (sq_nonneg _) (hr0 j)
    linarith
  have key := levelProj_overlap_ge hz S U hb hab hμ.1 hlam
    (by rw [← scaleLam_succ]; exact hrr)
    (by rw [← scaleLam_succ]; exact htail)
  rw [← scaleLam_succ] at key
  exact key

/-- A maximizing scale exists, and the conclusions of `scaleProj_overlap_ge` hold at it: for a
probability law `μ` on the rows with `r_0 > 1/2` there is `j < L` maximizing `2^{-j} r_j` over
`j ≤ L`, and at this `j` the coupling of `scaleProj_overlap_ge` is a joint law with both
marginals `μ` and expected overlap at least `r_j / 5`. -/
theorem exists_scale_overlap {z : X → E} (hz : Function.Injective z)
    (S : Matrix X ι ℝ) (U : Matrix ι κ ℝ) {t : ℝ} (ht : 0 < t) {μ : X → ℝ} (hμ : IsLaw μ)
    (h0 : 1 / 2 < scaleRank μ t z S U 0) :
    ∃ j < scaleL (Fintype.card κ), ∃ c : ℝ,
      c = scaleA t (Fintype.card κ) j * scaleA t (Fintype.card κ) (j + 1) /
        (scaleA t (Fintype.card κ) j - scaleA t (Fintype.card κ) (j + 1)) ∧ 0 < c ∧
      (∀ l ≤ scaleL (Fintype.card κ),
        scaleRank μ t z S U l / 2 ^ l ≤ scaleRank μ t z S U j / 2 ^ j) ∧
      (∀ i x, 0 ≤ coupling μ c z i x) ∧ (∀ i, ∑ x, coupling μ c z i x = μ i) ∧
      (∀ x, ∑ i, coupling μ c z i x = μ x) ∧
      scaleRank μ t z S U j / 5 ≤
        ∑ i, ∑ x, coupling μ c z i x *
          (scaleProj t z S U j i * scaleProj t z S U (j + 1) x).trace := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (scaleL (Fintype.card κ) + 1))
    (fun l => scaleRank μ t z S U l / 2 ^ l) ⟨0, by simp⟩
  have hj' : j ≤ scaleL (Fintype.card κ) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hmax' : ∀ l ≤ scaleL (Fintype.card κ),
      scaleRank μ t z S U l / 2 ^ l ≤ scaleRank μ t z S U j / 2 ^ j := fun l hl =>
    hmax l (Finset.mem_range.2 (Nat.lt_succ_iff.2 hl))
  obtain ⟨hjL, hov⟩ := scaleProj_overlap_ge hz S U ht hμ h0 hj' hmax'
  have hLpos : 0 < scaleL (Fintype.card κ) := by omega
  have hb : 0 < scaleA t (Fintype.card κ) (j + 1) := ht.trans_le (le_scaleA ht.le hLpos hjL)
  have hab : scaleA t (Fintype.card κ) (j + 1) < scaleA t (Fintype.card κ) j :=
    scaleA_lt ht hLpos (Nat.lt_succ_self j)
  have hc : 0 < scaleA t (Fintype.card κ) j * scaleA t (Fintype.card κ) (j + 1) /
      (scaleA t (Fintype.card κ) j - scaleA t (Fintype.card κ) (j + 1)) :=
    div_pos (mul_pos (hb.trans hab) hb) (sub_pos.2 hab)
  exact ⟨j, hjL, _, rfl, hc, hmax', fun i x => coupling_nonneg μ _ z i x,
    sum_coupling_right hμ.1 hc.le z, sum_coupling_left hμ.1 hc.le z, hov⟩

end Scales

end CommunicationComplexity.CubeRootRank
