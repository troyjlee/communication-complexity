import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialCoverEv
import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialCount

/-!
# The cover identity for `P(0)`

Luo, §3.3, lines 422–426 of the source: for symmetric `T_s`, the order `s` coefficient of
`P(0) = X(0) + S(0)`, in the convention `ζ^{s/2}/s!`, is `C_s(T)` restricted to input orders at
most `D` (`CoverIdentity`, proved here as `coverIdentity_proof`).

Both sides are brought to the same sum over types `t = (h, m, m')` (`boxSum`):
`∑_t [m + h, m' + h ∈ [1, D]] ζ^{(h+m+m')/2}/(h! m! m'!) Q_t`, with `Q_t` the canonical cover
form of `Heat/InitialCoverEv.lean` (`Gf`).

* The cover side (`rhs_eq`): each cover term is `Q_{type(I,J)}` (`ev_coverT_eq`), and there are
  `s!/(h! m! m'!)` covers of each type (`card_fiber`, `card_coversHM`).
* The polynomial side (`lhs_eq`): `X(0) = f²` is the `h = 0` term of
  `∑_h (ζ^{h/2} h!)^{-1} ∑_{k,k'} ∏_j μ₀(g_{k_j}, g_{k'_j}) ∂_k f ∂_{k'} f` and `S(0)` is the rest
  (`pFock_zero_eq`); then `∂_k ⟨T_{m+h}, g^{⊗(m+h)}⟩ = (m+h)!/m! ⟨T_{m+h}(·, k), g^{⊗m}⟩`
  (`dw_evf`) turns the `(h, m + h, m' + h)` term into `(m+h)!(m'+h)!/(m! m'!) Q_{(h,m,m')}`
  (`Y_eq`).
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Initial

open MvPolynomial Finset

variable {n : ℕ}

/-- The canonical cover form of type `t = (h, m, m')` built from `T_{m+h}` and `T_{m'+h}`. -/
noncomputable def Gf (A : HeatAlg n) (T : ∀ s, VT n s) (t : ℕ × ℕ × ℕ) : Pol n :=
  Qc A t.1 t.2.1 t.2.2 (fun w => T (t.2.1 + t.1) w) (fun w => T (t.2.2 + t.1) w)

/-- `ζ^{(h+m+m')/2}/(h! m! m'!)`. -/
noncomputable def coefT (D : ℕ) (t : ℕ × ℕ × ℕ) : ℝ :=
  (D : ℝ) ^ (20 * (t.1 + t.2.1 + t.2.2)) /
    ((t.1.factorial : ℝ) * t.2.1.factorial * t.2.2.factorial)

/-- The types `(h, m, m')` with all three entries at most `D`. -/
def box (D : ℕ) : Finset (ℕ × ℕ × ℕ) := range (D + 1) ×ˢ (range (D + 1) ×ˢ range (D + 1))

/-- The common form of both sides of the cover identity. -/
noncomputable def boxSum (D : ℕ) (A : HeatAlg n) (T : ∀ s, VT n s) : Pol n :=
  ∑ t ∈ box D, if condT D t then coefT D t • Gf A T t else 0

/-! ### The cover side -/

theorem rhs_eq (E : ℕ) (A : HeatAlg n) (T : ∀ s, VT n s) (hT : SymmT E T) :
    ∑ s ∈ Icc 1 (2 * dD E), ((dD E : ℝ) ^ (20 * s) / s.factorial) • ev (coverSumLe E A T s) =
      boxSum (dD E) A T := by
  classical
  set D := dD E with hD
  have hR : ∀ s, ev (coverSumLe E A T s) = ∑ t ∈ box D,
      ((((covers s).filter (fun IJ => IJ.1.card ≤ D ∧ IJ.2.card ≤ D)).filter
        (fun IJ => ctype IJ = t)).card : ℝ) • Gf A T t := by
    intro s
    rw [coverSumLe, ev_sum]
    have hterm : ∀ IJ ∈ (covers s).filter (fun IJ => IJ.1.card ≤ D ∧ IJ.2.card ≤ D),
        ev (coverT A IJ.1 IJ.2 (T IJ.1.card) (T IJ.2.card)) = Gf A T (ctype IJ) := by
      intro IJ hIJ
      simp only [covers, mem_filter, mem_univ, true_and, ne_empty_iff_one_le_card] at hIJ
      obtain ⟨⟨hI, hJ, hu⟩, hID, hJD⟩ := hIJ
      obtain ⟨cI, cJ, -⟩ := cover_cards IJ.1 IJ.2 hu
      exact ev_coverT_eq A IJ.1 IJ.2 hu T (hT _ (by omega) (by omega))
        (hT _ (by omega) (by omega))
    rw [sum_congr rfl hterm]
    have hmaps : ∀ IJ ∈ (covers s).filter (fun IJ => IJ.1.card ≤ D ∧ IJ.2.card ≤ D),
        ctype IJ ∈ box D := by
      intro IJ hIJ
      simp only [covers, mem_filter, mem_univ, true_and] at hIJ
      obtain ⟨⟨-, -, hu⟩, hID, hJD⟩ := hIJ
      obtain ⟨cI, cJ, -⟩ := cover_cards IJ.1 IJ.2 hu
      simp only [box, ctype, mem_product, mem_range]
      omega
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_congr rfl (fun IJ hIJ => by rw [(mem_filter.mp hIJ).2]), sum_const,
      Nat.cast_smul_eq_nsmul]
  simp only [hR, smul_sum]
  rw [sum_comm]
  unfold boxSum
  refine sum_congr rfl fun t _ => ?_
  simp only [smul_smul, ← sum_smul, card_fiber]
  obtain ⟨h, m, m'⟩ := t
  split_ifs with hc
  · rw [sum_eq_single (h + m + m')]
    · simp only [true_and]
      rw [ite_eq_left hc]
      congr 1
      have key : ((coversHM (h + m + m') h m).card : ℝ) *
          ((h.factorial : ℝ) * m.factorial * m'.factorial) = (h + m + m').factorial := by
        exact_mod_cast card_coversHM h m m'
      have hf : (0 : ℝ) < (h + m + m').factorial := by exact_mod_cast Nat.factorial_pos _
      have hf' : (0 : ℝ) < (h.factorial : ℝ) * m.factorial * m'.factorial := by positivity
      unfold coefT
      simp only
      field_simp
      rw [← key]
      ring
    · intro s _ hs
      have : ¬ (h + m + m' = s ∧ condT D (h, m, m')) := fun h' => hs h'.1.symm
      simp only at this ⊢
      rw [ite_eq_right this, Nat.cast_zero, mul_zero]
    · intro hn
      exfalso
      apply hn
      simp only [condT] at hc
      rw [mem_Icc]
      omega
  · rw [sum_eq_zero (fun s _ => ?_), zero_smul]
    have : ¬ (h + m + m' = s ∧ condT D (h, m, m')) := fun h' => hc h'.2
    simp only at this ⊢
    rw [ite_eq_right this, Nat.cast_zero, mul_zero]

/-! ### The polynomial side -/

theorem sum_comm4 {α β γ δ M : Type*} [AddCommMonoid M] (s1 : Finset α) (s2 : Finset β)
    (s3 : Finset γ) (s4 : Finset δ) (F : α → β → γ → δ → M) :
    ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, F a b c d =
      ∑ c ∈ s3, ∑ d ∈ s4, ∑ a ∈ s1, ∑ b ∈ s2, F a b c d :=
  calc _ = ∑ a ∈ s1, ∑ c ∈ s3, ∑ b ∈ s2, ∑ d ∈ s4, F a b c d :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c ∈ s3, ∑ a ∈ s1, ∑ b ∈ s2, ∑ d ∈ s4, F a b c d := sum_comm
    _ = ∑ c ∈ s3, ∑ a ∈ s1, ∑ d ∈ s4, ∑ b ∈ s2, F a b c d :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- `∑_ι g^ι ∑_{k,k'} (∏_r c_{k_r k'_r}^{ι_r}) Q_{k,k'} = ∑_{k,k'} ∏_r μ₀(g_{k_r}, g_{k'_r}) Q_{k,k'}`:
the Gaussian factors of `S` assemble into the products `μ₀`. -/
theorem sum_gw_mul_sum {h : ℕ} (A : HeatAlg n) (Q : (Fin h → Fin n) → (Fin h → Fin n) → Pol n) :
    ∑ ι : Fin h → Fin n, gw ι * ∑ k : Fin h → Fin n, ∑ k' : Fin h → Fin n,
      (∏ r, A.c (some (k r)) (some (k' r)) (some (ι r))) • Q k k' =
      ∑ k : Fin h → Fin n, ∑ k' : Fin h → Fin n, (∏ r, mP A (k r) (k' r)) * Q k k' := by
  classical
  have hprod : ∀ k k' : Fin h → Fin n, ∑ ι : Fin h → Fin n,
      (∏ r, A.c (some (k r)) (some (k' r)) (some (ι r))) • gw ι = ∏ r, mP A (k r) (k' r) := by
    intro k k'
    simp only [mP, Fintype.prod_sum, smul_eq_C_mul, gw, map_prod, ← prod_mul_distrib]
  simp only [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k' _ => ?_
  rw [← hprod, Finset.sum_mul]
  refine sum_congr rfl fun ι _ => ?_
  rw [smul_mul_assoc]

/-- `W_h = ∑_{k,k'} ∏_j μ₀(g_{k_j}, g_{k'_j}) ∂_k f ∂_{k'} f`. -/
noncomputable def Wf (A : HeatAlg n) (f : Pol n) (h : ℕ) : Pol n :=
  ∑ k : Fin h → Fin n, ∑ k' : Fin h → Fin n, (∏ j, mP A (k j) (k' j)) * (dw k f * dw k' f)

theorem sum_Icc_one_eq {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → M) :
    ∑ h ∈ Icc 1 N, F h = ∑ h ∈ range N, F (h + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' F 0 N 1]
  rfl

/-- `P(0) = ∑_{h=0}^{D} (ζ^{h/2} h!)^{-1} W_h`: the term `h = 0` is `X(0) = f²`, the others are
`S(0)`. -/
theorem pFock_zero_eq (E : ℕ) (A : HeatAlg n) {μ : ℕ → Type} [∀ u, Fintype (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) :
    pFock E A Φ T 0 = ∑ h ∈ range (dD E + 1),
      (((dD E : ℝ) ^ (20 * h) * h.factorial)⁻¹) • Wf A (fFock E Φ T 0) h := by
  rw [sum_range_succ', pFock, xFock, sFock, sum_Icc_one_eq, add_comm]
  congr 1
  · refine sum_congr rfl fun h _ => ?_
    rw [sum_gw_mul_sum]
    rfl
  · simp only [Wf, sum_words_zero, dw_zero, Fin.prod_univ_zero, one_mul, mul_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    ring

/-- `Y_{h,a,b} = ∑_{k,k'} ∏_j μ₀(g_{k_j}, g_{k'_j}) ∂_k ⟨T_a, g^{⊗a}⟩ ∂_{k'} ⟨T_b, g^{⊗b}⟩`. -/
noncomputable def Yf (A : HeatAlg n) (T : ∀ s, VT n s) (h a b : ℕ) : Pol n :=
  ∑ k : Fin h → Fin n, ∑ k' : Fin h → Fin n,
    (∏ j, mP A (k j) (k' j)) * (dw k (ev (T a)) * dw k' (ev (T b)))

theorem Wf_eq (E : ℕ) (A : HeatAlg n) {μ : ℕ → Type} [∀ u, Fintype (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (h : ℕ) :
    Wf A (fFock E Φ T 0) h = ∑ a ∈ Icc 1 (dD E), ∑ b ∈ Icc 1 (dD E),
      (((dD E : ℝ) ^ (20 * a) / a.factorial) * ((dD E : ℝ) ^ (20 * b) / b.factorial)) •
        Yf A T h a b := by
  have hd : ∀ k : Fin h → Fin n, dw k (fFock E Φ T 0) =
      ∑ a ∈ Icc 1 (dD E), ((dD E : ℝ) ^ (20 * a) / a.factorial) • dw k (ev (T a)) := by
    intro k
    rw [fFock_zero]
    simp only [dw, map_sum, map_smul]
  have hprod : ∀ k k' : Fin h → Fin n,
      (∏ j, mP A (k j) (k' j)) * (dw k (fFock E Φ T 0) * dw k' (fFock E Φ T 0)) =
        ∑ a ∈ Icc 1 (dD E), ∑ b ∈ Icc 1 (dD E),
          (((dD E : ℝ) ^ (20 * a) / a.factorial) * ((dD E : ℝ) ^ (20 * b) / b.factorial)) •
            ((∏ j, mP A (k j) (k' j)) * (dw k (ev (T a)) * dw k' (ev (T b)))) := by
    intro k k'
    rw [hd k, hd k', sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [smul_mul_smul_comm, mul_smul_comm]
  simp only [Wf, Yf, hprod, smul_sum]
  exact sum_comm4 _ _ _ _ _

theorem Yf_eq_zero_left (A : HeatAlg n) (T : ∀ s, VT n s) {h a : ℕ} (hlt : a < h) (b : ℕ) :
    Yf A T h a b = 0 := by
  simp only [Yf, ev_eq_evf, dw_evf_of_lt hlt, zero_mul, mul_zero, sum_const_zero]

theorem Yf_eq_zero_right (A : HeatAlg n) (T : ∀ s, VT n s) {h b : ℕ} (a : ℕ) (hlt : b < h) :
    Yf A T h a b = 0 := by
  simp only [Yf, ev_eq_evf, dw_evf_of_lt hlt, mul_zero, sum_const_zero]

theorem isSymmW_T {E : ℕ} {T : ∀ s, VT n s} (hT : SymmT E T) {s : ℕ} (h1 : 1 ≤ s)
    (h2 : s ≤ 2 * dD E) : IsSymmW (fun κ => T s κ) :=
  isSymmW_of_perm fun σ κ => by
    have := congrArg (fun z : VT n s => z κ) (hT s h1 h2 σ)
    simp only [permT] at this
    exact this

/-- **The `(h, m + h, m' + h)` term**: `Y = (m+h)!/m! · (m'+h)!/m'! · Q_{(h,m,m')}`. -/
theorem Yf_eq (A : HeatAlg n) (T : ∀ s, VT n s) (h m m' : ℕ)
    (hx : IsSymmW (fun κ => T (m + h) κ)) (hy : IsSymmW (fun κ => T (m' + h) κ)) :
    Yf A T h (m + h) (m' + h) =
      (((m + h).descFactorial h : ℝ) * ((m' + h).descFactorial h : ℝ)) • Gf A T (h, m, m') := by
  have hsm : ∀ (d1 d2 : ℝ) (P U V : Pol n), P * ((d1 • U) * (d2 • V)) = (d1 * d2) • (P * (U * V)) :=
    fun d1 d2 P U V => by rw [smul_mul_smul_comm, mul_smul_comm]
  simp only [Yf, ev_eq_evf, dw_evf h m (m + h) rfl _ hx, dw_evf h m' (m' + h) rfl _ hy,
    Fin.cast_eq_self, hsm, ← Finset.smul_sum]
  congr 1
  have hexp : ∀ k k' : Fin h → Fin n, (∏ j, mP A (k j) (k' j)) *
      (evf (fun κ : Fin m → Fin n => T (m + h) (Fin.append κ k)) *
        evf (fun κ' : Fin m' → Fin n => T (m' + h) (Fin.append κ' k'))) =
      ∑ κ : Fin m → Fin n, ∑ κ' : Fin m' → Fin n,
        C (T (m + h) (Fin.append κ k) * T (m' + h) (Fin.append κ' k')) *
          (gw κ * gw κ' * ∏ j, mP A (k j) (k' j)) := by
    intro k k'
    rw [evf, evf, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun κ' _ => ?_
    simp only [smul_eq_C_mul, map_mul]
    ring
  simp only [hexp, Gf, Qc]
  rw [sum_comm4]
  refine sum_congr rfl fun κ _ => ?_
  rw [Finset.sum_comm]

/-- Re-indexing `a ∈ [1, D]` by `m = a - h` when the terms with `a < h` vanish. -/
theorem sum_Icc_reindex {M : Type*} [AddCommMonoid M] (D h : ℕ) (F : ℕ → M)
    (hF : ∀ a, a < h → F a = 0) :
    ∑ a ∈ Icc 1 D, F a =
      ∑ m ∈ range (D + 1), if 1 ≤ m + h ∧ m + h ≤ D then F (m + h) else 0 := by
  classical
  rw [← sum_filter]
  rw [← sum_filter_of_ne (p := fun a => h ≤ a) (fun a _ hne => by
    by_contra hlt; exact hne (hF a (not_le.mp hlt)))]
  apply sum_nbij' (fun a => a - h) (fun m => m + h)
  · intro a ha; simp only [mem_filter, mem_Icc, mem_range] at ha ⊢; omega
  · intro m hm; simp only [mem_filter, mem_Icc, mem_range] at hm ⊢; omega
  · intro a ha; simp only [mem_filter, mem_Icc] at ha; omega
  · intro m _; show m + h - h = m; omega
  · intro a ha
    simp only [mem_filter, mem_Icc] at ha
    congr 1
    omega

theorem lhs_eq (E : ℕ) (A : HeatAlg n) {μ : ℕ → Type} [∀ u, Fintype (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (hT : SymmT E T) :
    pFock E A Φ T 0 = boxSum (dD E) A T := by
  classical
  set D := dD E with hD
  rw [pFock_zero_eq, boxSum, box, sum_product]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_product, Wf_eq, sum_Icc_reindex D h _ (fun a ha => by
    simp only [Yf_eq_zero_left A T ha, smul_zero, sum_const_zero]), smul_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases hP1 : 1 ≤ m + h ∧ m + h ≤ D
  · rw [ite_eq_left hP1, sum_Icc_reindex D h _ (fun b hb => by
      rw [Yf_eq_zero_right A T _ hb, smul_zero]), smul_sum]
    refine sum_congr rfl fun m' _ => ?_
    by_cases hP2 : 1 ≤ m' + h ∧ m' + h ≤ D
    · have hc : condT D (h, m, m') := ⟨hP1.1, hP1.2, hP2.1, hP2.2⟩
      rw [ite_eq_left hP2, ite_eq_left hc,
        Yf_eq A T h m m' (isSymmW_T hT hP1.1 (by omega)) (isSymmW_T hT hP2.1 (by omega)),
        smul_smul, smul_smul]
      congr 1
      have e1 : (m.factorial : ℝ) * (m + h).descFactorial h = (m + h).factorial := by
        have := Nat.factorial_mul_descFactorial (n := m + h) (k := h) (by omega)
        rw [show m + h - h = m by omega] at this
        exact_mod_cast this
      have e2 : (m'.factorial : ℝ) * (m' + h).descFactorial h = (m' + h).factorial := by
        have := Nat.factorial_mul_descFactorial (n := m' + h) (k := h) (by omega)
        rw [show m' + h - h = m' by omega] at this
        exact_mod_cast this
      unfold coefT
      simp only
      rw [← e1, ← e2]
      have hD0 : (D : ℝ) ≠ 0 := by
        have : 1 ≤ m + h := hP1.1
        have : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
        positivity
      have hdesc1 : ((m + h).descFactorial h : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.mpr (by omega)).ne'
      have hdesc2 : ((m' + h).descFactorial h : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.mpr (by omega)).ne'
      field_simp
      rw [← hD, div_eq_iff (pow_ne_zero _ hD0), ← pow_add, ← pow_add]
      congr 1
      ring
    · have hc : ¬ condT D (h, m, m') := fun hc => hP2 ⟨hc.2.2.1, hc.2.2.2⟩
      rw [ite_eq_right hP2, ite_eq_right hc, smul_zero]
  · rw [ite_eq_right hP1, smul_zero]
    symm
    refine sum_eq_zero fun m' _ => ?_
    have hc : ¬ condT D (h, m, m') := fun hc => hP1 ⟨hc.1, hc.2.1⟩
    rw [ite_eq_right hc]

/-- **The cover identity** (lines 422–426): for symmetric `T_s`,
`P(0) = ∑_{s=1}^{2D} ζ^{s/2}/s! ⟨C_s(T)|_{|I|,|J| ≤ D}, g^{⊗s}⟩`. -/
theorem coverIdentity_proof : CoverIdentity := by
  intro E n A μ _ Φ T hT
  rw [lhs_eq E A Φ T hT, rhs_eq E A T hT]

end CommunicationComplexity.SubpolyRank.Heat.Initial
