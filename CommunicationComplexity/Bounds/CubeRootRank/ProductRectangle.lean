import CommunicationComplexity.Bounds.CubeRootRank.AnchorTrace
import CommunicationComplexity.Bounds.CubeRootRank.SignRefinement
import CommunicationComplexity.Bounds.CubeRootRank.AnchorSelection
import CommunicationComplexity.Bounds.CubeRootRank.PreparedCoordinates
import CommunicationComplexity.Bounds.CubeRootRank.TransportRectangle

/-!
# A monochromatic rectangle under a product law (Lemma 3.13) and the main theorem

Song–Zhang, Lemma 3.13 ("A monochromatic rectangle under a product law") and Theorem 3.1, the
last analytic milestone (step 7 of `docs/plans/CUBE_ROOT_RANK_PLAN.md`).

* `exists_rect_of_rowAnchors`: the proof of Lemma 3.13 after the choice of the margin, for
  singular coordinates on the positive supports of the two laws and a set `G` of good anchors
  (inequality (7), `GoodAnchor`) of mass at least `3/4` on the rows. With
  `W = (I + Σ⁻¹QΣ⁻¹ + Σ⁻²/d)^{1/2}` (`anchorW`), the anchors with `‖W s_x‖² ≤ 17` keep mass at
  least `1/2` (Markov); one representative of each class of equal rows among them is taken, and
  the row law is conditioned on them and pushed to the classes (`classLaw`). At each
  representative `x`, the trace bound (48)–(54) (`anchorRec_trace_le`) gives the hypothesis
  `tr F_1⁻¹ ≤ D_0` of recursive prediction (`recursivePrediction_sqrt`); revealing the sign
  `s_x^T v` (`signObs`) gives an observation with information at most
  `112 k log³(2n) + log 2` and covariance `C_x` with `C_x s_x = 0` and `C_x ⪯ 4 n^{-10} F_l`
  ((55));
  the Gram expansion then gives `tr[J_{x,t} C_x J_{x,t}^T] ≤ 16 d n^{-10}` at the common scale
  `t = cubeScale n` (`trace_interp_le`). Lemma 3.11 (`exists_transport_rectangle_of_le`, with
  `C = √17`) gives the rectangle, which is lifted back to the rows of the classes.
* `preparedRectBound`: **the rectangle lemma** in the prepared form `PreparedRectBound`, with
  the constant `10^18` and the threshold `n ≥ 2^130`. Both marginals are regularized
  (`exists_isRegularMarginal` with `V = n/k`), singular coordinates are taken on their positive
  supports (`exists_preparedCoords`), the anchor lemma (`exists_goodAnchors`, with `4V`) chooses
  the margin, and the rectangle is transferred back to the original product law by the
  log-likelihood bounds of Part (a).
* `mainBound`: **the cube-root rank bound** (`MainBound`), from `preparedRectBound` and
  `mainBound_of_preparedRectBound`.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder InnerProductSpace

universe u v

section Helpers

/-- `‖W s_h / 2‖ ≤ √17 / 2` when `‖W s_h‖² ≤ 17`. -/
theorem norm_anchorPts_le {X ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ} {S : Matrix X ι ℝ}
    {h : X} (hS : W *ᵥ S h ⬝ᵥ W *ᵥ S h ≤ 17) : ‖anchorPts W S h‖ ≤ Real.sqrt 17 / 2 := by
  rw [EuclideanSpace.norm_eq]
  have e : ∑ i, ‖anchorPts W S h i‖ ^ 2 = (W *ᵥ S h ⬝ᵥ W *ᵥ S h) / 4 := by
    simp only [anchorPts_apply, Real.norm_eq_abs, sq_abs, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- The positive square root of a positive definite matrix is invertible. -/
theorem isUnit_det_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Matrix ι ι ℝ}
    (hF : F.PosDef) : IsUnit (CFC.sqrt F).det := by
  have h := congrArg Matrix.det (transpose_sqrt_mul_sqrt hF.posSemidef.nonneg)
  rw [det_mul, det_transpose] at h
  have hd : F.det ≠ 0 := hF.det_pos.ne'
  refine isUnit_iff_ne_zero.2 fun h0 => hd ?_
  rw [← h, h0, mul_zero]

/-- **Density transfer.** If `log(λ_x / π_x) ≤ a` wherever `λ_x > 0`, with `π > 0`, then
`λ(A) ≤ e^a π(A)`. -/
theorem sum_le_exp_mul_sum {Ω : Type*} (A : Finset Ω) {lam π : Ω → ℝ} {a : ℝ}
    (hπ : ∀ x, 0 < π x) (hl : ∀ x, 0 ≤ lam x)
    (h : ∀ x, 0 < lam x → Real.log (lam x / π x) ≤ a) :
    ∑ x ∈ A, lam x ≤ Real.exp a * ∑ x ∈ A, π x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (hl x).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (Real.exp_pos a).le (hπ x).le
  · have h1 : lam x / π x ≤ Real.exp a := by
      rw [← Real.exp_log (div_pos hpos (hπ x))]
      exact Real.exp_le_exp.2 (h x hpos)
    rw [div_le_iff₀ (hπ x)] at h1
    linarith

end Helpers

section Core

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **Lemma 3.13 on the rows.** Let `n ≥ 2^130`, let the column type have at most `2^n`
elements, and let `sc` be singular coordinates (`r ≤ n + 1` of them) of a sign matrix `S` for
positive laws `μ`, `ν`, with `‖v_y‖ ≤ n^{10}`. If `Q` is positive semidefinite of trace one and
the rows `G` of mass at least `3/4` satisfy inequality (7) with `V = 4n/k` (`GoodAnchor`), then
some rectangle `A × B` on which `S` is constant has positive mass and
`-log(μ(A) ν(B)) ≤ 504000000 (1 + 17) t log⁵(2n) + 560000 b log³(2n) + 8 + log 2`, with
`t = cubeScale n` and `b = 112 k log³(2n) + log 2`. -/
theorem exists_rect_of_rowAnchors {n : ℕ} (hn : 2 ^ 130 ≤ n) (hY : Fintype.card Y ≤ 2 ^ n)
    {S : X → Y → ℤ} {μ : X → ℝ} {ν : Y → ℝ} {r : ℕ} (hr : r ≤ n + 1)
    (sc : SingularCoords S μ ν r) (hv : ∀ y, sc.v y ⬝ᵥ sc.v y ≤ ((n : ℝ) ^ 10) ^ 2)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.PosSemidef) (hQ1 : Q.trace = 1) {G : Finset X}
    (hG : ∀ x ∈ G, GoodAnchor sc.σ sc.u (4 * ((n : ℝ) / cubeK n)) Q x)
    (hGμ : 3 / 4 ≤ ∑ x ∈ G, μ x) :
    ∃ (A : Finset X) (B : Finset Y), (∃ b : ℤ, ∀ x ∈ A, ∀ y ∈ B, S x y = b) ∧
      0 < (∑ x ∈ A, μ x) * (∑ y ∈ B, ν y) ∧
      -Real.log ((∑ x ∈ A, μ x) * (∑ y ∈ B, ν y)) ≤
        504000000 * (1 + Real.sqrt 17 ^ 2) * cubeScale n * Real.log (2 * n) ^ 5 +
          560000 * (112 * cubeK n * Real.log (2 * n) ^ 3 + Real.log 2) *
            Real.log (2 * n) ^ 3 + 8 + Real.log 2 := by
  classical
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (by norm_num) hn
  obtain ⟨hK1, hL1, -, -⟩ := cube_params (le_trans (by norm_num) hn : 1 ≤ n)
  have hk0 : (0 : ℝ) < cubeK n := by linarith
  have hρ : (1 : ℝ) ≤ (n : ℝ) ^ 10 := one_le_pow₀ hn1
  have hσ1 : ∀ i, sc.σ i ≤ 1 := fun i => by
    have h := sc.sum_sigma_sq
    have h2 : sc.σ i ^ 2 ≤ 1 :=
      h ▸ Finset.single_le_sum (fun j _ => sq_nonneg (sc.σ j)) (Finset.mem_univ i)
    nlinarith [sc.σ_pos i]
  have hcard : Fintype.card (Fin r) ≤ n + 1 := by simpa using hr
  -- the rows `s_x = Σ u_x` and the matrix `W`
  set s : X → Fin r → ℝ := fun x i => sc.σ i * sc.u x i with hs
  set W := anchorW sc.σ Q with hWdef
  have hWt : Wᵀ = W := anchorW_transpose sc.σ_pos _
  have hW1 : 1 ≤ W := one_le_anchorW sc.σ_pos hQ
  have hsv : ∀ x y, s x ⬝ᵥ sc.v y = S x y := fun x y => by
    rw [sc.expansion x y]
    simp only [hs, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsign : ∀ x y, s x ⬝ᵥ sc.v y = 1 ∨ s x ⬝ᵥ sc.v y = -1 := fun x y => by
    rw [hsv]
    rcases sc.sign x y with h | h <;> simp [h]
  -- the anchors with `‖W s_x‖² ≤ 17`
  set G' := G.filter (fun x => W *ᵥ s x ⬝ᵥ W *ᵥ s x ≤ 17) with hG'def
  have hG'μ : 1 / 2 ≤ ∑ x ∈ G', μ x := by
    have hbad := sum_filter_anchorW_le sc hQ hQ1
    have hsplit :=
      Finset.sum_filter_add_sum_filter_not G (fun x => W *ᵥ s x ⬝ᵥ W *ᵥ s x ≤ 17) μ
    have hle : ∑ x ∈ G.filter (fun x => ¬ W *ᵥ s x ⬝ᵥ W *ᵥ s x ≤ 17), μ x ≤
        ∑ x ∈ Finset.univ.filter (fun x => 17 < W *ᵥ s x ⬝ᵥ W *ᵥ s x), μ x := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => sc.isLaw_μ.1 x
      intro x hx
      simp only [Finset.mem_filter, not_le, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    linarith
  have hG'pos : 0 < ∑ x ∈ G', μ x := by linarith
  -- one representative of each class of equal rows, and the law of the classes
  obtain ⟨R, hRG, hinj, hcov⟩ := exists_reps s G'
  set sR : R → Fin r → ℝ := fun a => s a with hsR
  have hsR_inj : Function.Injective sR := fun a b h => Subtype.ext (hinj a.2 b.2 h)
  set μR : R → ℝ := fun a => classLaw μ s G' a with hμR
  have hμRlaw : IsLaw μR := isLaw_classLaw sc.isLaw_μ.1 hG'pos hinj hcov
  have hRmem : ∀ a : R, (a : X) ∈ G ∧ W *ᵥ s a ⬝ᵥ W *ᵥ s a ≤ 17 := fun a =>
    Finset.mem_filter.1 (hRG a.2)
  -- the matrices `F_i` at each representative, and the trace hypothesis
  have hFex : ∀ a : R, ∃ F, IsAnchorRec (cubeK n) ((n : ℝ) ^ 10) W sc.σ (anchorVec sR a) F :=
    fun a => exists_isAnchorRec hk0.le (by positivity) hWt sc.σ_pos _
  choose F hF using hFex
  have hD : ∀ a : R, (F a 1)⁻¹.trace ≤ cubeD n := fun a => by
    have hgood : GoodAnchor sc.σ (sc.u ∘ Subtype.val) (4 * ((n : ℝ) / cubeK n)) Q a :=
      GoodAnchor.comp (e := (Subtype.val : R → X)) Subtype.val_injective (hG a (hRmem a).1)
    exact (anchorRec_trace_le sc.σ_pos sc.sum_sigma_sq (by positivity) hQ hgood hWt
      (anchorW_mul_self sc.σ_pos hQ) hk0 hρ (hF a)).trans (cube_trace_param_le hn hr)
  -- recursive prediction at each representative
  set l := ⌈Real.log n⌉₊ with hl
  set π₀ : (a : R) → Y → RecObs n Y l → ℝ := fun a =>
    recObs n ν (fun i => anchorPoint sR a sc.v (CFC.sqrt (F a (i + 1)))) (cubeL n) l
    with hπ₀def
  have hpred : ∀ a : R, mutualInfo (π₀ a) ≤ 112 * cubeK n * Real.log (2 * n) ^ 3 ∧
      ∀ u : EuclideanSpace ℝ (Fin r),
        condVar (π₀ a) (fun y => ⟪u, anchorPoint sR a sc.v (CFC.sqrt (F a (l + 1))) y⟫_ℝ) ≤
          4 / (n : ℝ) ^ 10 * ‖u‖ ^ 2 := fun a =>
    recursivePrediction_sqrt hn2 sc.isLaw_ν hY hcard sc.moment_v hv (s := sR) (t₀ := a)
      (fun t y => hsign t y) hW1
      (fun α => ⟨sc.σ_pos α, hσ1 α⟩) (hF a) (hD a)
  have hπ₀0 : ∀ a y q, 0 ≤ π₀ a y q := fun a y q =>
    recObs_nonneg sc.isLaw_ν.1 _ _ l y q
  have hπ₀sum : ∀ a y, ∑ q, π₀ a y q = ν y := fun a y =>
    sum_recObs sc.isLaw_ν.1 _ (by linarith) l y
  have hπ₀1 : ∀ a, ∑ y, ∑ q, π₀ a y q = 1 := fun a => by
    simp only [hπ₀sum]
    exact sc.isLaw_ν.2
  -- revealing the sign of the anchor
  set π : (a : R) → Y → RecObs n Y l × Bool → ℝ := fun a => signObs (π₀ a) sc.v (sR a)
    with hπdef
  have hJ : ∀ a : R, (interp (cubeScale n) (anchorPts W sR) sR a * posteriorCov (π a) sc.v *
      (interp (cubeScale n) (anchorPts W sR) sR a)ᵀ).trace ≤
        16 * Fintype.card (Fin r) / (n : ℝ) ^ 10 := fun a => by
    have hFl : (F a (cubeDepth n)).PosDef := (hF a).posDef hk0.le (by positivity) hW1 _
    have hRR : (CFC.sqrt (F a (cubeDepth n)))ᵀ * CFC.sqrt (F a (cubeDepth n)) =
        F a (cubeDepth n) := transpose_sqrt_mul_sqrt hFl.posSemidef.nonneg
    have hCF : ∀ u, u ⬝ᵥ posteriorCov (π a) sc.v *ᵥ u ≤
        4 / (n : ℝ) ^ 10 * (u ⬝ᵥ F a (cubeDepth n) *ᵥ u) := fun u => by
      have h := dotProduct_posteriorCov_signObs_le (hπ₀0 a) (s := sR) (t₀ := a) (hsign a)
        (isUnit_det_sqrt hFl) (hpred a).2 u
      rwa [hRR] at h
    have h := trace_interp_le hn2 hcard hsR_inj hW1
      (fun z => by simpa using sum_div_sq_le_anchorW sc.σ_pos hQ z) (hF a)
      (posteriorCov_signObs_posSemidef (hπ₀0 a) _ _)
      (posteriorCov_signObs_mulVec (hπ₀0 a) (hsign a)) hCF
    calc _ ≤ 4 * (4 / (n : ℝ) ^ 10) * Fintype.card (Fin r) := h
      _ = 16 * Fintype.card (Fin r) / (n : ℝ) ^ 10 := by ring
  -- Lemma 3.11
  obtain ⟨A, Y', ⟨σ', hσ', hAY⟩, hpos, hbound⟩ := exists_transport_rectangle_of_le
    (Zt := fun _ => RecObs n Y l × Bool) hn hcard hsR_inj
    (fun i => by
      have h := sc.sum_sigma_mul_u_sq i
      simp only [hsR, hs, dotProduct, ← sq]
      exact h.le)
    hW1 (C := Real.sqrt 17) (fun i => norm_anchorPts_le (hRmem i).2) (one_le_cubeScale
      (le_trans (by norm_num) hn)) sc.isLaw_ν sc.ν_pos sc.v (fun i y => hsign i y) sc.moment_v π
    (fun a y p => signObs_nonneg (hπ₀0 a) _ _ y p)
    (fun a y => by rw [sum_signObs, hπ₀sum])
    (b := 112 * cubeK n * Real.log (2 * n) ^ 3 + Real.log 2)
    (fun a => (mutualInfo_signObs_le (hπ₀0 a) (hπ₀1 a) _ _).trans
      (by linarith [(hpred a).1]))
    hJ hμRlaw
  -- lift the rectangle to the rows of the classes
  refine ⟨G'.filter (fun x => ∃ a ∈ A, s x = s a), Y', ?_, ?_, ?_⟩
  · refine ⟨if σ' = 1 then 1 else -1, fun x hx y hy => ?_⟩
    obtain ⟨a, ha, hxa⟩ := (Finset.mem_filter.1 hx).2
    have h1 : (S x y : ℝ) = σ' := by
      rw [← hsv, hxa]
      exact hAY a ha y hy
    rcases hσ' with h | h
    · rw [h] at h1
      simp only [h, ↓reduceIte]
      exact_mod_cast h1
    · rw [h] at h1
      have : σ' ≠ 1 := by rw [h]; norm_num
      simp only [this, ↓reduceIte]
      exact_mod_cast h1
  · rw [sum_filter_exists_eq hG'pos hinj A, mul_assoc]
    exact mul_pos hG'pos hpos
  · rw [sum_filter_exists_eq hG'pos hinj A, mul_assoc,
      Real.log_mul hG'pos.ne' hpos.ne', neg_add]
    have hlog2 : -Real.log (∑ x ∈ G', μ x) ≤ Real.log 2 := by
      rw [neg_le, ← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith)
    linarith

end Core

section Main

/-- **The rectangle lemma** (Song–Zhang, Lemma 3.13), in the prepared form: for `n ≥ 2^130`,
every function whose `0/1` matrix has real rank at most `n`, with pairwise distinct rows and
columns, has under every product law with full-support marginals a monochromatic rectangle of
mass at least `exp(-10^18 n^{1/3} log⁷(2n))`. -/
theorem preparedRectBound : PreparedRectBound.{u, v} := by
  refine ⟨10 ^ 18, 2 ^ 130, by norm_num, ?_⟩
  intro X Y _ _ f n hn hrank hfX hfY μ ν hμ hν
  classical
  -- the sign matrix
  set S : X → Y → ℤ := fun x y => if f x y then 1 else -1 with hSdef
  have hS : ∀ x y, S x y = 1 ∨ S x y = -1 := fun x y => by
    by_cases h : f x y <;> simp [hSdef, h]
  have hSabs : ∀ x y, |S x y| ≤ 1 := fun x y => by
    rcases hS x y with h | h <;> simp [h]
  have hSm : (Matrix.of fun x y => (S x y : ℝ)) = signMatrix f := by
    ext x y
    by_cases h : f x y <;> simp [hSdef, signMatrix, h]
  have hrS : (Matrix.of fun x y => (S x y : ℝ)).rank ≤ n + 1 := by
    rw [hSm]
    exact (rank_signMatrix_le_rank_boolMatrix_add_one f).trans (by omega)
  have hrT : (Matrix.of fun y x => ((fun y x => S x y) y x : ℝ)).rank ≤ n + 1 := by
    have e : (Matrix.of fun y x => ((fun y x => S x y) y x : ℝ)) =
        (Matrix.of fun x y => (S x y : ℝ))ᵀ := by
      ext y x
      rfl
    rw [e, Matrix.rank_transpose]
    exact hrS
  -- regularize both marginals
  obtain ⟨hV1, hVn⟩ := cube_reg_bounds hn
  have hN : 1000 ≤ n := le_trans (by norm_num) hn
  obtain ⟨lX, hlX⟩ := exists_isRegularMarginal hN hSabs hrS (π := μ.prob)
    ⟨μ.nonneg, μ.sum_eq_one⟩ hV1 hVn
  obtain ⟨lY, hlY⟩ := exists_isRegularMarginal hN (S := fun y x => S x y)
    (fun y x => hSabs x y) hrT (π := ν.prob) ⟨ν.nonneg, ν.sum_eq_one⟩ hV1 hVn
  -- singular coordinates on the positive supports, and the anchor lemma
  obtain ⟨r, hr, sc, hvX, hvY, hu, hv⟩ := exists_preparedCoords hS hrS hlX hlY
  obtain ⟨Q, hQ, hQ1, hcase⟩ := exists_goodAnchors sc (V := 4 * ((n : ℝ) / cubeK n))
    (by linarith) hvX hvY
  -- at most `2^n` rows and columns
  have hcX : Fintype.card {x // 0 < lX x} ≤ 2 ^ n :=
    (Fintype.card_subtype_le _).trans ((card_le_two_pow_rank f hfX).trans
      (Nat.pow_le_pow_right (by norm_num) hrank))
  have hcY : Fintype.card {y // 0 < lY y} ≤ 2 ^ n :=
    (Fintype.card_subtype_le _).trans ((card_le_two_pow_rank_swap f hfY).trans
      (Nat.pow_le_pow_right (by norm_num) hrank))
  -- the density bounds of Part (a)
  set a := 118 * ((n : ℝ) + 1) * Real.log (2 * (n : ℝ) + 2) / ((n : ℝ) / cubeK n) with ha
  have hmX : ∀ A : Finset {x // 0 < lX x}, ∑ x ∈ A, lX x ≤
      Real.exp a * μ.eventMass ↑(A.map (Function.Embedding.subtype _)) := fun A => by
    rw [FinDist.eventMass_coe_finset, Finset.sum_map]
    exact sum_le_exp_mul_sum A (fun x => hμ x) (fun x => hlX.isLaw.1 x)
      (fun x hx => hlX.log_div_le x hx)
  have hmY : ∀ B : Finset {y // 0 < lY y}, ∑ y ∈ B, lY y ≤
      Real.exp a * ν.eventMass ↑(B.map (Function.Embedding.subtype _)) := fun B => by
    rw [FinDist.eventMass_coe_finset, Finset.sum_map]
    exact sum_le_exp_mul_sum B (fun y => hν y) (fun y => hlY.isLaw.1 y)
      (fun y hy => hlY.log_div_le y hy)
  have hfin := cube_final_le hn
  -- the bound from the two masses
  have key : ∀ (mX mY pX pY : ℝ), 0 < mX * mY →
      -Real.log (mX * mY) ≤
        504000000 * (1 + Real.sqrt 17 ^ 2) * cubeScale n * Real.log (2 * n) ^ 5 +
          560000 * (112 * cubeK n * Real.log (2 * n) ^ 3 + Real.log 2) *
            Real.log (2 * n) ^ 3 + 8 + Real.log 2 →
      0 ≤ mX → 0 ≤ mY → mX ≤ Real.exp a * pX → mY ≤ Real.exp a * pY →
      Real.exp (-(10 ^ 18 * rate n)) ≤ pX * pY := by
    intro mX mY pX pY hm hlog hmX0 hmY0 hX hY
    have h1 : Real.exp (-(10 ^ 18 * rate n)) ≤ Real.exp (-(2 * a)) * (mX * mY) := by
      rw [← Real.exp_log hm, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : mX * mY ≤ Real.exp a * pX * (Real.exp a * pY) :=
      mul_le_mul hX hY hmY0 (le_trans hmX0 hX)
    have h3 : Real.exp (-(2 * a)) * (Real.exp a * pX * (Real.exp a * pY)) = pX * pY := by
      have : Real.exp (-(2 * a)) * Real.exp a * Real.exp a = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        rw [show -(2 * a) + a + a = 0 by ring, Real.exp_zero]
      linear_combination pX * pY * this
    calc Real.exp (-(10 ^ 18 * rate n)) ≤ Real.exp (-(2 * a)) * (mX * mY) := h1
      _ ≤ Real.exp (-(2 * a)) * (Real.exp a * pX * (Real.exp a * pY)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = pX * pY := h3
  have hbool : ∀ (x : X) (y : Y) (b : ℤ), S x y = b → f x y = decide (b = 1) := by
    intro x y b h
    by_cases hf : f x y
    · simp only [hSdef, hf, ↓reduceIte] at h
      simp [hf, ← h]
    · simp only [hSdef, hf] at h
      simp [hf, ← h]
  rcases hcase with ⟨G, hG, hGμ⟩ | ⟨G, hG, hGμ⟩
  · obtain ⟨A, B, ⟨b, hb⟩, hpos, hlog⟩ :=
      exists_rect_of_rowAnchors hn hcY hr sc hv hQ hQ1 hG hGμ
    refine ⟨↑(A.map (Function.Embedding.subtype _)), ↑(B.map (Function.Embedding.subtype _)),
      decide (b = 1), fun x hx y hy _ => ?_, ?_⟩
    · simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
        Finset.mem_coe] at hx hy
      obtain ⟨x, hxA, rfl⟩ := hx
      obtain ⟨y, hyB, rfl⟩ := hy
      exact hbool _ _ b (hb x hxA y hyB)
    · exact key _ _ _ _ hpos hlog (Finset.sum_nonneg fun x _ => hlX.isLaw.1 x)
        (Finset.sum_nonneg fun y _ => hlY.isLaw.1 y) (hmX A) (hmY B)
  · obtain ⟨A, B, ⟨b, hb⟩, hpos, hlog⟩ :=
      exists_rect_of_rowAnchors hn hcX hr sc.swap hu hQ hQ1 hG hGμ
    refine ⟨↑(B.map (Function.Embedding.subtype _)), ↑(A.map (Function.Embedding.subtype _)),
      decide (b = 1), fun x hx y hy _ => ?_, ?_⟩
    · simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
        Finset.mem_coe] at hx hy
      obtain ⟨x, hxB, rfl⟩ := hx
      obtain ⟨y, hyA, rfl⟩ := hy
      exact hbool _ _ b (hb y hyA x hxB)
    · rw [mul_comm] at hpos hlog
      exact key _ _ _ _ hpos hlog (Finset.sum_nonneg fun x _ => hlX.isLaw.1 x)
        (Finset.sum_nonneg fun y _ => hlY.isLaw.1 y) (hmX B) (hmY A)

/-- **The Song–Zhang cube-root rank bound** (Theorem 3.1): one absolute constant `C > 0` such
that every total Boolean function whose `0/1` matrix has real rank `r ≥ 1` has deterministic
complexity at most `C r^{1/3} log⁷(2r)` and, under every product distribution, a monochromatic
rectangle of mass at least `exp(-C r^{1/3} log⁷(2r))`. -/
theorem mainBound : MainBound.{u, v} :=
  mainBound_of_preparedRectBound preparedRectBound

end Main

end CommunicationComplexity.CubeRootRank
