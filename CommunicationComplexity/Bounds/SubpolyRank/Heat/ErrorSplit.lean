import CommunicationComplexity.Bounds.SubpolyRank.Heat.ErrorSymm

/-!
# One split of the error term `C`

The core of (3.7) (Luo, §3.3, lines 350–371 of the source), for one ordered split `a + b = u`
with the first `a` slots together. With `f = f(t)` and `Φ = Φ_{a+b}`, the placement is
`Φ (∇^a f ⊗ ∇^b f)` (`masked f (stdM (a+b) a)`, `masked_std_append`), and the factorization
(3.3) `Φ = 𝓛((U_a + V_a) ⊗ (U_b + V_b))` splits it into three terms
(`(U_a+V_a)⊗(U_b+V_b) = U_a⊗U_b + V_a⊗(U_b+V_b) + U_a⊗V_b`):

* **the retained term** `𝓛(U_a ⊗ U_b)(∇^a f ⊗ ∇^b f)`. On the orders `a + s'`, `b + l'` of
  `f` it is the Gaussian insertion of the test tensor `Q_{a,b}(Z_{a+s'} ⊗ Z_{b+l'})` of (iv),
  times `d_{a,s'} d_{b,l'}` (`dw_fFock`, `papp_ev_ev`); `pn_retained_le` bounds it by
  `retB = ∑_{s',l'} d_{a,s'} d_{b,l'} √((s'+l')!) L^{-10}` (lines 355–362). This uses that
  `Z_s(t)` is symmetric (`symmC_heatZ`), so that for a word `κ` of length `a`,
  `∂_κ ev(Z_s) = (s)_a · ev(slice κ Z_s)`, with the falling factorial `(s)_a` and the slice of
  `Z_s` on its first `a` slots (`dw_ev`);
* **the difference terms** `𝓛(V_a ⊗ (U_b+V_b))` and `𝓛(U_a ⊗ V_b)`. With `V_a^* V_a ⪯ Φ_a^* Φ_a`
  and contractivity of `𝓛`, `U_b + V_b`, `U_a`, and Lemma 3.2 (`sum_fockSq_dw_mul_le`) for the
  `b` derivatives of the factor `f`, the first is at most `√((D)_b) ‖f Φ_a ∇^a f‖ =
  √((D)_b)/c_a ‖W_a‖` (lines 363–371; `pn2_diff_left_le`), and the second likewise
  (`pn2_diff_right_le`).

`split_bound` collects the three. The constants are estimated in `Heat/Error.lean`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.ErrorEst

open MvPolynomial Finset
open scoped InnerProductSpace

variable {n : ℕ} {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-! ### Degrees -/

theorem totalDegree_gw {m : ℕ} (ι : Fin m → Fin n) : (gw ι).totalDegree ≤ m := by
  unfold gw
  exact (totalDegree_finsetProd _ _).trans (by simp)

theorem totalDegree_ev {m : ℕ} (Z : VT n m) : (ev Z).totalDegree ≤ m := by
  unfold ev
  exact totalDegree_finsetSum_le fun ι _ => (totalDegree_smul_le _ _).trans (totalDegree_gw ι)

theorem totalDegree_fFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : (fFock E Φ T t).totalDegree ≤ dD E := by
  apply totalDegree_finsetSum_le
  intro s hs
  exact (totalDegree_smul_le _ _).trans ((totalDegree_ev _).trans (mem_Icc.mp hs).2)

theorem degLT_fFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (t : ℝ) :
    DegLT (fFock E Φ T t) (dD E + 1) :=
  degLT_of_totalDegree_le (totalDegree_fFock E Φ T t)

theorem dw_sum {h : ℕ} (ι : Fin h → Fin n) {α : Type*} (s : Finset α) (p : α → Pol n) :
    dw ι (∑ i ∈ s, p i) = ∑ i ∈ s, dw ι (p i) :=
  map_sum (dwL ι) _ _

/-! ### Derivatives of `f` -/

/-- `d_{a,s'} = ζ^{(a+s')/2} (a+s')_a / (a+s')!`, the coefficient of `⟨Z_{a+s'}(κ, ·), g^{⊗ s'}⟩`
in `∂_κ f`. -/
noncomputable def dco (E a s' : ℕ) : ℝ :=
  (dD E : ℝ) ^ (20 * (a + s')) / ((a + s').factorial : ℝ) * ((a + s').descFactorial a : ℝ)

theorem dco_nonneg (E a s' : ℕ) : 0 ≤ dco E a s' := by unfold dco; positivity

/-- `∂_κ f = ∑_{s'} d_{a,s'} ⟨Z_{a+s'}(κ, ·), g^{⊗ s'}⟩` for `|κ| = a ≥ 1`. -/
theorem dw_fFock {E : ℕ} {Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u} (hI : Intertwines E Φ)
    {T : ∀ s, VT n s} (hT : SymmT E T) (t : ℝ) {a : ℕ} (ha : 1 ≤ a) (κ : Fin a → Fin n) :
    dw κ (fFock E Φ T t) = ∑ s' ∈ range (dD E + 1 - a),
      dco E a s' • ev (slice κ (heatZ E Φ T (a + s') t)) := by
  unfold fFock
  rw [dw_sum]
  simp only [dw_smul]
  set g : ℕ → Pol n := fun s =>
    ((dD E : ℝ) ^ (20 * s) / (s.factorial : ℝ)) • dw κ (ev (heatZ E Φ T s t)) with hg
  have hg0 : ∀ s, s < a → g s = 0 := fun s hs => by
    simp only [g]
    rw [dw_eq_zero ((degLT_of_totalDegree_le (totalDegree_ev _)).mono (by omega)) κ, smul_zero]
  change ∑ s ∈ Icc 1 (dD E), g s = _
  rw [← Finset.Ico_add_one_right_eq_Icc]
  by_cases haD : a ≤ dD E + 1
  · rw [← sum_Ico_consecutive g ha haD, sum_eq_zero (fun s hs => hg0 s (mem_Ico.mp hs).2),
      zero_add, sum_Ico_eq_sum_range]
    refine sum_congr rfl fun s' hs' => ?_
    have hs'' : a + s' ≤ dD E := by have := mem_range.mp hs'; omega
    simp only [g]
    rw [dw_ev κ _ (symmC_heatZ hI hT (by omega) (by omega) t), smul_smul]
    rfl
  · have : dD E + 1 - a = 0 := by omega
    rw [this, range_zero, sum_empty]
    exact sum_eq_zero fun s hs => hg0 s (by have := mem_Ico.mp hs; omega)

/-! ### The factorized form of one split -/

section Split

variable {E : ℕ} {Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u} {a b : ℕ}

/-- `𝓛 (G₁ ⊗ G₂)`. -/
noncomputable def LK (F' : Factor μ Φ a b) (G₁ : VT n a →L[ℝ] EuclideanSpace ℝ F'.ι₁)
    (G₂ : VT n b →L[ℝ] EuclideanSpace ℝ F'.ι₂) :
    EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n)) →ₗ[ℝ] Cod n (μ (a + b)) (a + b) :=
  F'.Lab.toLinearMap ∘ₗ kronL G₁ G₂

theorem LK_apply (F' : Factor μ Φ a b) (G₁ : VT n a →L[ℝ] EuclideanSpace ℝ F'.ι₁)
    (G₂ : VT n b →L[ℝ] EuclideanSpace ℝ F'.ι₂) (y : EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n))) :
    LK F' G₁ G₂ y = F'.Lab (kron G₁ G₂ y) := rfl

theorem LK_split (F' : Factor μ Φ a b) :
    LK F' (F'.U₁ + F'.V₁) (F'.U₂ + F'.V₂) =
      LK F' F'.U₁ F'.U₂ + LK F' F'.V₁ (F'.U₂ + F'.V₂) + LK F' F'.U₁ F'.V₂ := by
  unfold LK
  rw [kronL_add_left, kronL_add_right, LinearMap.comp_add, LinearMap.comp_add]
  abel

/-- `∂_κ f ∂_{κ'} f`. -/
noncomputable def Y2 (p : Pol n) : (Fin a → Fin n) × (Fin b → Fin n) → Pol n :=
  fun q => dw q.1 p * dw q.2 p

theorem sl_splitT (p : Pol n) (α : Fin n →₀ ℕ) :
    splitT (sl α (masked p (stdM (a + b) a))) = sl α (Y2 (a := a) (b := b) p) := by
  ext q
  simp only [splitT, sl, Y2, masked_std_append]

/-- The placement with the first `a` slots together, in factorized form. -/
theorem pn_placement_le (F' : Factor μ Φ a b) (p : Pol n) :
    pn (papp (Φ (a + b)).toLinearMap (masked p (stdM (a + b) a))) ≤
      pn (papp (LK F' F'.U₁ F'.U₂) (Y2 p)) + pn (papp (LK F' F'.V₁ (F'.U₂ + F'.V₂)) (Y2 p)) +
        pn (papp (LK F' F'.U₁ F'.V₂) (Y2 p)) := by
  have h1 : pn (papp (Φ (a + b)).toLinearMap (masked p (stdM (a + b) a))) ≤
      1 * pn (papp (LK F' (F'.U₁ + F'.V₁) (F'.U₂ + F'.V₂)) (Y2 p)) := by
    apply pn_le_of_sl _ _ zero_le_one
    intro α
    rw [sl_papp, sl_papp, one_mul, ContinuousLinearMap.coe_coe, F'.factor, sl_splitT, LK_apply]
  rw [one_mul, LK_split, papp_add_map, papp_add_map] at h1
  have h2 := pn_add_le (papp (LK F' F'.U₁ F'.U₂) (Y2 p) +
    papp (LK F' F'.V₁ (F'.U₂ + F'.V₂)) (Y2 p)) (papp (LK F' F'.U₁ F'.V₂) (Y2 p))
  have h3 := pn_add_le (papp (LK F' F'.U₁ F'.U₂) (Y2 p))
    (papp (LK F' F'.V₁ (F'.U₂ + F'.V₂)) (Y2 p))
  linarith

/-! ### The difference terms -/

/-- `Φ_u ∇^u p`, without the factor `c_u`. -/
noncomputable def Pf (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) (p : Pol n) :
    CodIdx n μ u → Pol n :=
  papp (Φ u).toLinearMap fun ι => dw ι p

theorem bOp_eq (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) (p : Pol n) :
    bOp E Φ u p = cB E u • Pf Φ u p := by
  funext q
  simp only [bOp, Pf, papp, Pi.smul_apply, ContinuousLinearMap.coe_coe]
  rfl

theorem papp_mul_right {K K' : Type*} [Fintype K] [DecidableEq K]
    (G : EuclideanSpace ℝ K →ₗ[ℝ] EuclideanSpace ℝ K') (Y : K → Pol n) (r : Pol n) :
    papp G (fun k => Y k * r) = fun k' => papp G Y k' * r := by
  funext k'
  simp only [papp, sum_mul, smul_mul_assoc]

theorem papp_mul_left {K K' : Type*} [Fintype K] [DecidableEq K]
    (G : EuclideanSpace ℝ K →ₗ[ℝ] EuclideanSpace ℝ K') (Y : K → Pol n) (r : Pol n) :
    papp G (fun k => r * Y k) = fun k' => r * papp G Y k' := by
  funext k'
  simp only [papp, mul_sum, mul_smul_comm]

/-- `‖W_u‖² = c_u² ∑_q ‖f Φ_u ∇^u f‖²`. -/
theorem pn2_wFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (t : ℝ)
    (u : ℕ) : pn2 (wFock E Φ T u t) =
      cB E u ^ 2 * pn2 (fun q => fFock E Φ T t * Pf Φ u (fFock E Φ T t) q) := by
  rw [← pn2_smul]
  congr 1
  funext q
  simp only [wFock, bOp_eq, Pi.smul_apply, mul_smul_comm]

theorem lab_sq_le (F' : Factor μ Φ a b) (y : EuclideanSpace ℝ (F'.ι₁ × F'.ι₂)) :
    ‖F'.Lab y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc ‖F'.Lab y‖ ≤ ‖F'.Lab‖ * ‖y‖ := F'.Lab.le_opNorm y
    _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right F'.norm_Lab (norm_nonneg _)
    _ = ‖y‖ := one_mul _

/-- **The first difference term**: `‖𝓛(V_a ⊗ (U_b + V_b))(∇^a p ⊗ ∇^b p)‖² ≤ (D)_b ‖p Φ_a ∇^a p‖²`
for `deg p ≤ D`. -/
theorem pn2_diff_left_le (F' : Factor μ Φ a b) {p : Pol n} {D : ℕ} (hp : DegLT p (D + 1)) :
    pn2 (papp (LK F' F'.V₁ (F'.U₂ + F'.V₂)) (Y2 p)) ≤
      (D.descFactorial b : ℝ) * pn2 (fun q => p * Pf Φ a p q) := by
  have h1 : pn2 (papp (LK F' F'.V₁ (F'.U₂ + F'.V₂)) (Y2 p)) ≤
      1 * ∑ κ' : Fin b → Fin n, pn2 (papp (Φ a).toLinearMap fun κ => Y2 p (κ, κ')) := by
    apply pn2_le_of_sl
    intro α
    rw [sl_papp, one_mul, LK_apply]
    refine (lab_sq_le F' _).trans ?_
    refine (norm_kron_sq_le_left _ _ _).trans ?_
    have hG : ‖F'.U₂ + F'.V₂‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) F'.norm_UV₂
    refine (mul_le_mul_of_nonneg_right hG (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
    rw [one_mul]
    refine sum_le_sum fun c _ => ?_
    rw [sl_papp, ContinuousLinearMap.coe_coe]
    exact pow_le_pow_left₀ (norm_nonneg _) (F'.dom₁ _) 2
  rw [one_mul] at h1
  refine h1.trans ?_
  have h2 : ∀ κ' : Fin b → Fin n, papp (Φ a).toLinearMap (fun κ => Y2 p (κ, κ')) =
      fun q => Pf Φ a p q * dw κ' p := fun κ' =>
    papp_mul_right (Φ a).toLinearMap (fun κ => dw κ p) (dw κ' p)
  simp only [h2, pn2]
  rw [Finset.sum_comm, mul_sum]
  refine sum_le_sum fun q _ => ?_
  simp only [mul_comm (Pf Φ a p q)]
  exact sum_fockSq_dw_mul_le hp _ b

/-- **The second difference term**: `‖𝓛(U_a ⊗ V_b)(∇^a p ⊗ ∇^b p)‖² ≤ (D)_a ‖p Φ_b ∇^b p‖²`. -/
theorem pn2_diff_right_le (F' : Factor μ Φ a b) {p : Pol n} {D : ℕ} (hp : DegLT p (D + 1)) :
    pn2 (papp (LK F' F'.U₁ F'.V₂) (Y2 p)) ≤
      (D.descFactorial a : ℝ) * pn2 (fun q => p * Pf Φ b p q) := by
  have h1 : pn2 (papp (LK F' F'.U₁ F'.V₂) (Y2 p)) ≤
      1 * ∑ κ : Fin a → Fin n, pn2 (papp (Φ b).toLinearMap fun κ' => Y2 p (κ, κ')) := by
    apply pn2_le_of_sl
    intro α
    rw [sl_papp, one_mul, LK_apply]
    refine (lab_sq_le F' _).trans ?_
    refine (norm_kron_sq_le_right _ _ _).trans ?_
    have hG : ‖F'.U₁‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) F'.norm_U₁
    refine (mul_le_mul_of_nonneg_right hG (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
    rw [one_mul]
    refine sum_le_sum fun c _ => ?_
    rw [sl_papp, ContinuousLinearMap.coe_coe]
    exact pow_le_pow_left₀ (norm_nonneg _) (F'.dom₂ _) 2
  rw [one_mul] at h1
  refine h1.trans ?_
  have h2 : ∀ κ : Fin a → Fin n, papp (Φ b).toLinearMap (fun κ' => Y2 p (κ, κ')) =
      fun q => dw κ p * Pf Φ b p q := fun κ =>
    papp_mul_left (Φ b).toLinearMap (fun κ' => dw κ' p) (dw κ p)
  simp only [h2, pn2]
  rw [Finset.sum_comm, mul_sum]
  exact sum_le_sum fun q _ => sum_fockSq_dw_mul_le hp _ a

/-! ### The retained term -/

theorem papp_ev_ev (F' : Factor μ Φ a b) {s' l' : ℕ} (Zs : VT n (a + s')) (Zl : VT n (b + l')) :
    papp (LK F' F'.U₁ F'.U₂) (fun q => ev (slice q.1 Zs) * ev (slice q.2 Zl)) =
      fun c => ∑ r : (Fin s' → Fin n) × (Fin l' → Fin n),
        testT F' Zs Zl (c, r) • (gw r.1 * gw r.2) := by
  funext c
  simp only [papp, LK_apply, ev, slice, sum_mul_sum, smul_sum]
  simp only [testT, sum_smul, Fintype.sum_prod_type]
  conv_lhs => enter [2, κ]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun ι' _ => ?_
  conv_lhs => enter [2, κ]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun ι'' _ => ?_
  refine sum_congr rfl fun κ _ => sum_congr rfl fun κ' _ => ?_
  rw [smul_mul_smul_comm, smul_smul]
  congr 1
  ring

/-- Gaussian insertion of the test tensor: `‖⟨Q(Z ⊗ Z'), g^{⊗(s'+l')}⟩‖² ≤ (s'+l')! ‖Q(Z ⊗ Z')‖²`. -/
theorem pn2_insert_le {Q : Type*} [Fintype Q] {s' l' : ℕ}
    (Y : EuclideanSpace ℝ (Q × ((Fin s' → Fin n) × (Fin l' → Fin n)))) :
    pn2 (fun c : Q => ∑ r : (Fin s' → Fin n) × (Fin l' → Fin n), Y (c, r) • (gw r.1 * gw r.2)) ≤
      ((s' + l').factorial : ℝ) * ‖Y‖ ^ 2 := by
  unfold pn2
  rw [norm_sq_prod, mul_sum]
  refine sum_le_sum fun c _ => ?_
  have h := sum_pair_gw (n := n) (a := s') (b := l') (fun r => Y (c, r))
  simp only at h ⊢
  rw [h]
  refine (fockSq_ev_le _).trans (le_of_eq ?_)
  have h2 := norm_pair_sq (n := n) (a := s') (b := l') (fun r => Y (c, r))
  simp only at h2
  rw [h2, EuclideanSpace.real_norm_sq_eq]

/-- `retB = ∑_{s',l'} d_{a,s'} d_{b,l'} √((s'+l')!) L^{-10}`. -/
noncomputable def retB (E a b : ℕ) : ℝ :=
  ∑ s' ∈ range (dD E + 1 - a), ∑ l' ∈ range (dD E + 1 - b),
    dco E a s' * dco E b l' * √((s' + l').factorial : ℝ) * (lL E ^ 10)⁻¹

/-- **The retained term** is at most `retB`, by (iv). -/
theorem pn_retained_le {T : ∀ s, VT n s} (hI : Intertwines E Φ) (hT : SymmT E T)
    {F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b} (hiv : CondIV E Φ F T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ 2 * dD E) :
    pn (papp (LK (F a b ha hb hab) (F a b ha hb hab).U₁ (F a b ha hb hab).U₂)
      (Y2 (fFock E Φ T t))) ≤ retB E a b := by
  set F' := F a b ha hb hab
  have hY : Y2 (a := a) (b := b) (fFock E Φ T t) = ∑ s' ∈ range (dD E + 1 - a),
      ∑ l' ∈ range (dD E + 1 - b), (dco E a s' * dco E b l') •
        fun q : (Fin a → Fin n) × (Fin b → Fin n) =>
          ev (slice q.1 (heatZ E Φ T (a + s') t)) * ev (slice q.2 (heatZ E Φ T (b + l') t)) := by
    funext q
    simp only [Y2, dw_fFock hI hT t ha, dw_fFock hI hT t hb, sum_mul_sum, Finset.sum_apply,
      Pi.smul_apply, smul_mul_smul_comm]
  rw [hY, papp_sum]
  refine (pn_sum_le _ _).trans (sum_le_sum fun s' hs' => ?_)
  rw [papp_sum]
  refine (pn_sum_le _ _).trans (sum_le_sum fun l' hl' => ?_)
  have hc0 : 0 ≤ dco E a s' * dco E b l' := mul_nonneg (dco_nonneg _ _ _) (dco_nonneg _ _ _)
  rw [papp_smul, pn_smul, papp_ev_ev, abs_of_nonneg hc0]
  suffices key : pn (fun c => ∑ r : (Fin s' → Fin n) × (Fin l' → Fin n),
      testT F' (heatZ E Φ T (a + s') t) (heatZ E Φ T (b + l') t) (c, r) • (gw r.1 * gw r.2)) ≤
      √((s' + l').factorial : ℝ) * (lL E ^ 10)⁻¹ by
    calc _ ≤ (dco E a s' * dco E b l') * (√((s' + l').factorial : ℝ) * (lL E ^ 10)⁻¹) :=
          mul_le_mul_of_nonneg_left key hc0
      _ = _ := by ring
  have hs : a + s' ≤ dD E := by have := mem_range.mp hs'; omega
  have hl : b + l' ≤ dD E := by have := mem_range.mp hl'; omega
  have h4 := hiv a s' b l' ha hb hs hl t ht
  have h5 := pn2_insert_le (testT F' (heatZ E Φ T (a + s') t) (heatZ E Φ T (b + l') t))
  rw [pn, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (lL E ^ 10)⁻¹),
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt (h5.trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h4 2) (by positivity)

/-! ### One split -/

/-- **One split** (lines 350–371): the placement of orders `a + b` with the first `a` slots
together is at most `retB + √((D)_b) ‖f Φ_a ∇^a f‖ + √((D)_a) ‖f Φ_b ∇^b f‖`. -/
theorem split_bound {T : ∀ s, VT n s} (hI : Intertwines E Φ) (hT : SymmT E T)
    {F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b} (hiv : CondIV E Φ F T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ 2 * dD E) :
    pn (papp (Φ (a + b)).toLinearMap (masked (fFock E Φ T t) (stdM (a + b) a))) ≤
      retB E a b +
        √((dD E).descFactorial b : ℝ) * pn (fun q => fFock E Φ T t * Pf Φ a (fFock E Φ T t) q) +
        √((dD E).descFactorial a : ℝ) * pn (fun q => fFock E Φ T t * Pf Φ b (fFock E Φ T t) q) := by
  set F' := F a b ha hb hab
  have hp := degLT_fFock E Φ T t
  refine (pn_placement_le F' _).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact pn_retained_le hI hT hiv ht ha hb hab
  · rw [pn, pn, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (pn2_diff_left_le F' hp)
  · rw [pn, pn, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (pn2_diff_right_le F' hp)

end Split

end CommunicationComplexity.SubpolyRank.Heat.ErrorEst
