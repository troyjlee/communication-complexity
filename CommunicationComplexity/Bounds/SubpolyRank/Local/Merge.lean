import CommunicationComplexity.Bounds.SubpolyRank.Local.Pins

/-!
# Lemma 2.1 from its matrix form

`localInterpBound_of_matrixRect : SignBasis → FitBridge → MatrixRect → LocalInterpBound`. This
is the start of §6 (l.1148–1161): choose the basis (`SignBasis`), form the points
`z_i = (p_i, R_i/√r)`, merge the rows with equal points (they are equal rows of `F`), carry the
fits over to the merged rows (`hasExpFit_push`), bound the interpolants by `FitBridge`
(`‖J_{x,a} v_y‖² ≤ F_{xy}² + M² = 1 + M² ≤ (M+1)²`), apply `MatrixRect`, and pull the rectangle
back. The basis has `r ≤ rank F` columns, so its `ℓ` is at most the lemma's.

## The merge

The merged rows are the points themselves: `P = {q // q ∈ image z}`, a type in `Type` whatever the
universe of the rows. A point `q` carries `p_q` (its first block) and the row `√r · q₂` (its second
block), so `locPts` at the merged rows is the inclusion of `P`, which is injective. The merged
function is `f'(q, y) = [0 < (S w_y)_q]`, the merged row law is the law of `i ↦ z_i`, and the
merged good set is the image of `G`.
-/

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

universe u v

/-! ### Carrying a fit to the merged rows -/

section Push

variable {X P : Type*} [Fintype X] [Fintype P] [DecidableEq P] {n : ℕ}

omit [Fintype X] [Fintype P] [DecidableEq P] in
theorem expGram_push (a : ℝ) {p : X → EuclideanSpace ℝ (Fin n)} {pt : X → P}
    {pP : P → EuclideanSpace ℝ (Fin n)} (hpP : ∀ i, pP (pt i) = p i) (x i j : X) :
    expGram a pP (pt x) (pt i) (pt j) = expGram a p x i j := by
  simp only [expGram_apply, hpP]

/-- **A fit at a row is a fit at its merged row.** If every row has the point of its merged row
and the targets factor through the merge, summing the coefficients over the fibers carries a
fit of norm at most `M` at `x` to one at `pt x`. -/
theorem hasExpFit_push (a : ℝ) {p : X → EuclideanSpace ℝ (Fin n)} {pt : X → P}
    (hpt : Function.Surjective pt) {pP : P → EuclideanSpace ℝ (Fin n)}
    (hpP : ∀ i, pP (pt i) = p i) (x : X) (c : P → ℝ) (M : ℝ)
    (h : HasExpFit a p x (fun i => c (pt i)) M) : HasExpFit a pP (pt x) c M := by
  obtain ⟨β, hβ, hβM⟩ := h
  set β' : P → ℝ := fun q => ∑ i, if pt i = q then β i else 0 with hβ'
  have hmul : ∀ i, (expGram a pP (pt x) *ᵥ β') (pt i) = (expGram a p x *ᵥ β) i := by
    intro i
    simp only [mulVec, dotProduct, hβ', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (pt j)]
    · simp only [ite_true, expGram_push a hpP]
    · intro q _ hq
      simp [Ne.symm hq]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨β', ?_, ?_⟩
  · funext q
    obtain ⟨i, rfl⟩ := hpt q
    rw [hmul i, hβ]
  · have hquad : β' ⬝ᵥ (expGram a pP (pt x) *ᵥ β') = β ⬝ᵥ (expGram a p x *ᵥ β) := by
      simp only [dotProduct]
      have : ∀ q, β' q * (expGram a pP (pt x) *ᵥ β') q =
          ∑ i, if pt i = q then β i * (expGram a p x *ᵥ β) i else 0 := by
        intro q
        simp only [hβ', Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rw [← hi, hmul i]
        · rw [zero_mul]
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    rw [hquad]
    exact hβM

end Push

/-! ### Masses under the merge -/

section Mass

variable {X P Y : Type*} [Fintype X] [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]

theorem sum_mass_le_image (μ : FinDist X) (ν : FinDist Y) (pt : X → P) (G : Finset (X × Y)) :
    ∑ q ∈ G, μ.prob q.1 * ν.prob q.2 ≤
      ∑ q ∈ G.image (fun q => (pt q.1, q.2)), (μ.law pt).prob q.1 * ν.prob q.2 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : X × Y => (pt q.1, q.2))
    (t := G.image (fun q => (pt q.1, q.2))) (fun q hq => Finset.mem_image_of_mem _ hq)]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [FinDist.law_prob]
  have hsub : ∑ q ∈ G with (pt q.1, q.2) = b, μ.prob q.1 * ν.prob q.2 =
      ∑ q ∈ G with (pt q.1, q.2) = b, μ.prob q.1 * ν.prob b.2 := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_filter] at hq
    rw [← hq.2]
  rw [hsub, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (ν.nonneg _)
  calc ∑ q ∈ G with (pt q.1, q.2) = b, μ.prob q.1
      = ∑ q ∈ (G.filter fun q => (pt q.1, q.2) = b).image Prod.fst, μ.prob q := by
        rw [Finset.sum_image]
        intro q₁ h₁ q₂ h₂ he
        rw [Finset.coe_filter] at h₁ h₂
        exact Prod.ext he ((congrArg Prod.snd h₁.2).trans (congrArg Prod.snd h₂.2).symm)
    _ ≤ ∑ i, if pt i = b.1 then μ.prob i else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => μ.nonneg i
        intro i hi
        rw [Finset.mem_image] at hi
        obtain ⟨q, hq, rfl⟩ := hi
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_univ _, congrArg Prod.fst hq.2⟩

omit [DecidableEq Y] in
theorem sum_mass_le_one (μ : FinDist X) (ν : FinDist Y) (G : Finset (X × Y)) :
    ∑ q ∈ G, μ.prob q.1 * ν.prob q.2 ≤ 1 := by
  calc ∑ q ∈ G, μ.prob q.1 * ν.prob q.2 ≤ ∑ q : X × Y, μ.prob q.1 * ν.prob q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun q _ _ => mul_nonneg (μ.nonneg _) (ν.nonneg _)
    _ = 1 := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, ν.sum_eq_one, mul_one, μ.sum_eq_one]

end Mass

/-! ### The merged points -/

section Points

variable {n r : ℕ}

/-- The first block of a point of `ℝⁿ ⊕ ℝ^r`. -/
noncomputable def fstPt (q : EuclideanSpace ℝ (Fin n ⊕ Fin r)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k => q (Sum.inl k)

/-- The second block of a point, scaled back by `√r`. -/
noncomputable def sndRow (q : EuclideanSpace ℝ (Fin n ⊕ Fin r)) : Fin r → ℝ :=
  fun k => Real.sqrt r * q (Sum.inr k)

theorem locPts_fstPt_sndRow {P : Type*} (e : P → EuclideanSpace ℝ (Fin n ⊕ Fin r)) (q : P) :
    locPts (fun q => fstPt (e q)) (Matrix.of fun q => sndRow (e q)) q = e q := by
  ext k
  rcases k with k | k
  · rfl
  · have hr : (r : ℝ) ≠ 0 := by
      have := k.pos
      exact_mod_cast this.ne'
    have hs : Real.sqrt r ≠ 0 := Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (Nat.cast_nonneg r) hr.symm)
    rw [locPts_apply_inr, Fintype.card_fin]
    simp only [sndRow, Matrix.of_apply]
    field_simp

theorem fstPt_locPts {X : Type*} (p : X → EuclideanSpace ℝ (Fin n)) (R : Matrix X (Fin r) ℝ)
    (i : X) : fstPt (locPts p R i) = p i := by
  ext k
  rfl

theorem sndRow_locPts {X : Type*} (p : X → EuclideanSpace ℝ (Fin n)) (R : Matrix X (Fin r) ℝ)
    (i : X) : sndRow (locPts p R i) = R i := by
  funext k
  have hr : (r : ℝ) ≠ 0 := by
    have := k.pos
    exact_mod_cast this.ne'
  have hs : Real.sqrt r ≠ 0 := Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (Nat.cast_nonneg r) hr.symm)
  simp only [sndRow, locPts_apply_inr, Fintype.card_fin]
  field_simp

end Points

/-! ### Lemma 2.1 from `MatrixRect` -/

theorem lg_le_logb {r k n : ℕ} (hr : r ≤ k) :
    lg r n ≤ Real.logb 2 (16 + (k : ℝ) ^ 2 + n) := by
  rw [lg]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  have : (r : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have : (r : ℝ) ≤ k := by exact_mod_cast hr
    nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  linarith

theorem lg_nonneg (r n : ℕ) : 0 ≤ lg r n := by
  rw [lg]
  refine Real.logb_nonneg (by norm_num) ?_
  have : (0 : ℝ) ≤ (r : ℝ) ^ 2 + n := by positivity
  linarith

/-- **Lemma 2.1 from its matrix form.** -/
theorem localInterpBound_of_matrixRect (hB : SignBasis.{u, v}) (hFB : FitBridge)
    (hM : MatrixRect.{v}) : LocalInterpBound.{u, v} := by
  obtain ⟨C₀, hC₀, hrect⟩ := hM
  refine ⟨C₀, hC₀, ?_⟩
  intro X Y _ _ f μ ν n p a M c G hp ha hM0 hc hG hfit
  classical
  obtain ⟨r, R, w, hr, hR, hw, hF⟩ := hB X Y f
  set Rm : Matrix X (Fin r) ℝ := Matrix.of R with hRm
  set z : X → EuclideanSpace ℝ (Fin n ⊕ Fin r) := locPts p Rm with hz
  let P : Type := {q : EuclideanSpace ℝ (Fin n ⊕ Fin r) // q ∈ Finset.univ.image z}
  let _ : Fintype P := Finset.Subtype.fintype _
  let _ : DecidableEq P := Classical.decEq _
  let pt : X → P := fun i => ⟨z i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hpt : Function.Surjective pt := by
    intro q
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 q.2
    exact ⟨i, Subtype.ext hi⟩
  let pP : P → EuclideanSpace ℝ (Fin n) := fun q => fstPt q.1
  let SP : Matrix P (Fin r) ℝ := Matrix.of fun q => sndRow q.1
  have hpP : ∀ i, pP (pt i) = p i := fun i => fstPt_locPts p Rm i
  have hSP : ∀ i, SP (pt i) = R i := fun i => sndRow_locPts p Rm i
  have hloc : locPts pP SP = Subtype.val := funext fun q => locPts_fstPt_sndRow Subtype.val q
  have hinj : Function.Injective (locPts pP SP) := by
    rw [hloc]
    exact Subtype.val_injective
  -- the merged function
  have hSw : ∀ i y, (SP *ᵥ w y) (pt i) = signMatrix f i y := by
    intro i y
    rw [hF]
    simp only [mulVec, dotProduct, hSP]
  let f' : P → Y → Bool := fun q y => decide (0 < (SP *ᵥ w y) q)
  have hsign : ∀ i y, signMatrix f i y = 1 ∨ signMatrix f i y = -1 := by
    intro i y
    rw [signMatrix_apply]
    split_ifs <;> simp
  have hf' : ∀ i y, f' (pt i) y = f i y := by
    intro i y
    simp only [f', hSw, signMatrix_apply]
    cases f i y <;> simp
  have hf'S : ∀ q y, signMatrix f' q y = (SP *ᵥ w y) q := by
    intro q y
    obtain ⟨i, rfl⟩ := hpt q
    rw [signMatrix_apply, hf', hSw, signMatrix_apply]
  -- the merged data
  set G' := G.image (fun q => (pt q.1, q.2)) with hG'
  have hG'mass : c ≤ ∑ q ∈ G', (μ.law pt).prob q.1 * ν.prob q.2 :=
    hG.trans (sum_mass_le_image μ ν pt G)
  have hfit' : ∀ q ∈ G', (jmap a (locPts pP SP) SP q.1 *ᵥ w q.2) ⬝ᵥ
      (jmap a (locPts pP SP) SP q.1 *ᵥ w q.2) ≤ (M + 1) ^ 2 := by
    intro q hq
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hq
    have h0 := hfit (x, y) hxy
    have h1 : HasExpFit a pP (pt x) (fun j => (SP *ᵥ w y) j - (SP *ᵥ w y) (pt x)) M := by
      refine hasExpFit_push a hpt hpP x _ M ?_
      simpa only [hSw] using h0
    have h2 := hFB pP SP hinj a M (by linarith) hM0 (w y) (pt x) h1
    refine h2.trans ?_
    rw [hSw]
    rcases hsign x y with h | h <;> rw [h] <;> nlinarith
  have hR' : ∀ q k, SP q k = 1 ∨ SP q k = -1 := by
    intro q k
    obtain ⟨i, rfl⟩ := hpt q
    rw [hSP]
    exact hR i k
  have hp' : ∀ q, ‖pP q‖ ≤ 2 := by
    intro q
    obtain ⟨i, rfl⟩ := hpt q
    rw [hpP]
    exact hp i
  have hrect' := hrect r n f' (μ.law pt) ν pP SP w a M c G' hinj hp' hR' hw hf'S ha hM0 hc
    hG'mass hfit'
  -- pull the rectangle back
  have hc1 : c ≤ 1 := hG.trans (sum_mass_le_one μ ν G)
  have hlog : 0 ≤ Real.log (1 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  have hlg := lg_le_logb (n := n) hr
  have hlg0 := lg_nonneg r n
  intro ℓ
  have hexp : C₀ * ((1 + a) * lg r n ^ 4 + (1 + M ^ 2) * lg r n ^ 3 + lg r n * Real.log (1 / c)) ≤
      C₀ * ((1 + a) * ℓ ^ 4 + (1 + M ^ 2) * ℓ ^ 3 + ℓ * Real.log (1 / c)) := by
    refine mul_le_mul_of_nonneg_left ?_ hC₀.le
    have h4 : lg r n ^ 4 ≤ ℓ ^ 4 := pow_le_pow_left₀ hlg0 hlg 4
    have h3 : lg r n ^ 3 ≤ ℓ ^ 3 := pow_le_pow_left₀ hlg0 hlg 3
    have ha1 : 0 ≤ 1 + a := by linarith
    have hM1 : 0 ≤ 1 + M ^ 2 := by positivity
    gcongr
  obtain ⟨A', B, b, hmono, hmass⟩ := hrect'
  refine ⟨pt ⁻¹' A', B, b, ?_, ?_⟩
  · intro i hi y hy _
    have := hmono (pt i) hi y hy (by simp [Problem.total])
    simp only [Problem.total_value] at this ⊢
    rw [← hf']
    exact this
  · rw [← FinDist.eventMass_law]
    refine le_trans ?_ hmass
    exact Real.exp_le_exp.2 (neg_le_neg hexp)

end CommunicationComplexity.SubpolyRank.Local
