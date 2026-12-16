import CommunicationComplexity.Bounds.SubpolyRank.Heat.ErrorNorm

/-!
# Words, placements, and Gaussian insertion

Combinatorial facts behind (3.7) (Luo, §3.3, lines 345–373 of the source) and the Gaussian
insertion bound of §3.2 (lines 316–320).

* `cnt ι` is the content (multi-index) of a word `ι ∈ [n]^m`, and `dw_eq_dmono`:
  `∂_ι = ∂^{cnt ι}`, so ordered derivatives depend only on the content.
* `dw_mul`: the Leibniz rule for `∂_ι (p r)`, as a sum over masks `χ : [m] → Bool` that send each
  derivative to `p` (`true`) or to `r` (`false`); `masked p χ ι` is the term of `χ` with
  `p = r`. `dw_mul_self_sub`: `∂_ι(p²) - 2 p ∂_ι p` is the sum over the masks that use both
  factors, the "placements of positive orders `a + b = u`" of line 351.
* `exists_perm_std`, `masked_perm`: a mask with `a` true slots is a slot permutation of the mask
  `stdM u a` with the first `a` slots true; `sum_nc`: there are `binom(u, a)` of them.
* `SymmC`: a tensor whose entries depend only on the content of the index; `symmC_of_perm`: a
  tensor fixed by all slot permutations is one (the fibres of two words with equal content are
  matched by `Equiv.ofFiberEquiv`).
* `dw_ev`: for such `Z` of order `a + s'`, `∂_κ ⟨Z, g^{⊗(a+s')}⟩ = (a+s')_a ⟨Z(κ, ·), g^{⊗ s'}⟩`.
* `fockSq_ev_le`: `‖⟨W, g^{⊗m}⟩‖² ≤ m! ‖W‖²` for every (not necessarily symmetric) `W`; this is
  the insertion bound (`sec3-heat.md`, F13), derived from `⟨g^ι, p⟩ = (∂_ι p)(0)` and the
  normal ordering of Lemma 3.2 (`fockSq_mul_expand`).
-/

namespace CommunicationComplexity.SubpolyRank.Heat.ErrorEst

open MvPolynomial Finset

variable {n : ℕ}

/-! ### Contents of words -/

/-- The content `∑_r e_{ι_r}` of a word. -/
noncomputable def cnt {m : ℕ} (ι : Fin m → Fin n) : Fin n →₀ ℕ := ∑ r, Finsupp.single (ι r) 1

theorem cnt_cons {m : ℕ} (i : Fin n) (ι : Fin m → Fin n) :
    cnt (Fin.cons i ι : Fin (m + 1) → Fin n) = Finsupp.single i 1 + cnt ι := by
  simp [cnt, Fin.sum_univ_succ]

theorem cnt_append {a b : ℕ} (κ : Fin a → Fin n) (κ' : Fin b → Fin n) :
    cnt (Fin.append κ κ') = cnt κ + cnt κ' := by
  simp [cnt, Fin.sum_univ_add]

theorem cnt_comp_equiv {m m' : ℕ} (e : Fin m' ≃ Fin m) (ι : Fin m → Fin n) :
    cnt (ι ∘ e) = cnt ι :=
  Equiv.sum_comp e (fun r => Finsupp.single (ι r) 1)

theorem cnt_comp_cast {m m' : ℕ} (h : m' = m) (ι : Fin m → Fin n) :
    cnt (ι ∘ Fin.cast h) = cnt ι :=
  cnt_comp_equiv (finCongr h) ι

theorem cnt_apply {m : ℕ} (ι : Fin m → Fin n) (j : Fin n) :
    cnt ι j = (univ.filter fun r => ι r = j).card := by
  rw [Finset.card_filter]
  simp only [cnt, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- `∂_ι = ∂^{cnt ι}`. -/
theorem dw_eq_dmono {m : ℕ} (ι : Fin m → Fin n) (p : Pol n) : dw ι p = dmono (cnt ι) p := by
  induction m with
  | zero => simp [cnt, dmono_zero]
  | succ m ih =>
    rw [← Fin.cons_self_tail ι, dw_cons, ih, pderiv_dmono, cnt_cons, add_comm]

/-! ### Masks and the Leibniz rule -/

/-- The content of the letters of `ι` in the slots where `χ` is true. -/
noncomputable def cntM {m : ℕ} (ι : Fin m → Fin n) (χ : Fin m → Bool) : Fin n →₀ ℕ :=
  ∑ r, if χ r then Finsupp.single (ι r) 1 else 0

theorem cntM_cons {m : ℕ} (i : Fin n) (ι : Fin m → Fin n) (b : Bool) (χ : Fin m → Bool) :
    cntM (Fin.cons i ι : Fin (m + 1) → Fin n) (Fin.cons b χ : Fin (m + 1) → Bool) =
      (if b then Finsupp.single i 1 else 0) + cntM ι χ := by
  simp [cntM, Fin.sum_univ_succ]

theorem not_cons {m : ℕ} (b : Bool) (χ : Fin m → Bool) :
    (fun j => !(Fin.cons b χ : Fin (m + 1) → Bool) j) = Fin.cons (!b) (fun j => !χ j) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem sum_bool_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (F : (Fin (m + 1) → Bool) → M) :
    ∑ χ, F χ = ∑ χ : Fin m → Bool, (F (Fin.cons true χ) + F (Fin.cons false χ)) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) (fun p => F (Fin.cons p.1 p.2)) F
    (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]

/-- The term of the mask `χ` in the Leibniz expansion of `∂_ι (p p)`. -/
noncomputable def masked {m : ℕ} (p : Pol n) (χ : Fin m → Bool) (ι : Fin m → Fin n) : Pol n :=
  dmono (cntM ι χ) p * dmono (cntM ι fun j => !χ j) p

/-- **The Leibniz rule** for ordered derivatives, over masks. -/
theorem dw_mul {m : ℕ} (ι : Fin m → Fin n) (p r : Pol n) :
    dw ι (p * r) = ∑ χ : Fin m → Bool, dmono (cntM ι χ) p * dmono (cntM ι fun j => !χ j) r := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    simp [cntM, dmono_zero]
  | succ m ih =>
    rw [← Fin.cons_self_tail ι, dw_cons, ih, map_sum, sum_bool_succ]
    refine sum_congr rfl fun χ _ => ?_
    rw [Derivation.leibniz, pderiv_dmono, pderiv_dmono, not_cons, not_cons, cntM_cons, cntM_cons,
      cntM_cons, cntM_cons]
    simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, zero_add,
      smul_eq_mul]
    rw [add_comm (cntM _ χ), add_comm (cntM _ fun j => !χ j)]
    ring

/-- The number of true slots of a mask. -/
def nc {u : ℕ} (χ : Fin u → Bool) : ℕ := (univ.filter fun r => χ r = true).card

theorem nc_le {u : ℕ} (χ : Fin u → Bool) : nc χ ≤ u :=
  (card_filter_le _ _).trans (by simp)

theorem nc_eq_zero {u : ℕ} {χ : Fin u → Bool} (h : nc χ = 0) : χ = fun _ => false := by
  funext r
  have := Finset.card_eq_zero.mp h
  have hr : r ∉ univ.filter fun r => χ r = true := by rw [this]; simp
  simpa using hr

theorem nc_eq_top {u : ℕ} {χ : Fin u → Bool} (h : nc χ = u) : χ = fun _ => true := by
  funext r
  have h' : (univ.filter fun r => χ r = true) = univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h)
  have hr : r ∈ univ.filter fun r => χ r = true := by rw [h']; exact mem_univ r
  simpa using hr

theorem masked_false {m : ℕ} (p : Pol n) (ι : Fin m → Fin n) :
    masked p (fun _ => false) ι = p * dw ι p := by
  simp [masked, cntM, cnt, dmono_zero, dw_eq_dmono]

theorem masked_true {m : ℕ} (p : Pol n) (ι : Fin m → Fin n) :
    masked p (fun _ => true) ι = dw ι p * p := by
  simp [masked, cntM, cnt, dmono_zero, dw_eq_dmono]

/-- `∂_ι(p²) - 2 p ∂_ι p` is the sum over the masks that use both factors. -/
theorem dw_mul_self_sub {u : ℕ} (hu : 1 ≤ u) (ι : Fin u → Fin n) (p : Pol n) :
    dw ι (p * p) - 2 * (p * dw ι p) =
      ∑ χ : Fin u → Bool, if 0 < nc χ ∧ nc χ < u then masked p χ ι else 0 := by
  have hsplit : ∀ χ : Fin u → Bool, masked p χ ι =
      (if nc χ = 0 then masked p χ ι else 0) + (if nc χ = u then masked p χ ι else 0) +
        (if 0 < nc χ ∧ nc χ < u then masked p χ ι else 0) := by
    intro χ
    have := nc_le χ
    split_ifs <;> first | (exfalso; omega) | simp
  have e0 : ∑ χ : Fin u → Bool, (if nc χ = 0 then masked p χ ι else 0) = p * dw ι p := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · have : nc (fun _ : Fin u => false) = 0 := by simp [nc]
      simp only [this, ↓reduceIte, masked_false]
    · intro χ _ hχ
      simp only [ite_eq_right_iff]
      exact fun h => absurd (nc_eq_zero h) hχ
    · simp
  have e1 : ∑ χ : Fin u → Bool, (if nc χ = u then masked p χ ι else 0) = dw ι p * p := by
    rw [Finset.sum_eq_single (fun _ => true)]
    · have : nc (fun _ : Fin u => true) = u := by simp [nc]
      simp only [this, ↓reduceIte, masked_true]
    · intro χ _ hχ
      simp only [ite_eq_right_iff]
      exact fun h => absurd (nc_eq_top h) hχ
    · simp
  have hL : dw ι (p * p) = ∑ χ : Fin u → Bool, masked p χ ι := dw_mul ι p p
  rw [hL, sum_congr rfl fun χ _ => hsplit χ, sum_add_distrib, sum_add_distrib, e0, e1]
  ring

/-! ### Standard placements -/

/-- The mask with the first `a` slots true. -/
def stdM (u a : ℕ) : Fin u → Bool := fun r => decide (r.val < a)

theorem nc_stdM {u a : ℕ} (h : a ≤ u) : nc (stdM u a) = a := by
  simp only [nc, stdM, decide_eq_true_eq]
  rw [Fin.card_filter_val_lt]
  omega

/-- Two maps on `Fin m` whose fibres have equal sizes differ by a permutation. -/
theorem exists_perm_of_fiber {m : ℕ} {β : Type*} [DecidableEq β] (f g : Fin m → β)
    (h : ∀ c, (univ.filter fun r => f r = c).card = (univ.filter fun r => g r = c).card) :
    ∃ σ : Equiv.Perm (Fin m), ∀ r, g r = f (σ r) := by
  have e : ∀ c, {r // g r = c} ≃ {r // f r = c} := fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h c])
  exact ⟨Equiv.ofFiberEquiv e, fun r => (Equiv.ofFiberEquiv_map e r).symm⟩

theorem card_false {u : ℕ} (χ : Fin u → Bool) :
    (univ.filter fun r => χ r = false).card = u - nc χ := by
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin u)))
    (fun r => χ r = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at this
  unfold nc
  omega

/-- Every mask is a slot permutation of the standard mask with as many true slots. -/
theorem exists_perm_std {u : ℕ} (χ : Fin u → Bool) :
    ∃ σ : Equiv.Perm (Fin u), ∀ r, stdM u (nc χ) r = χ (σ r) := by
  refine exists_perm_of_fiber χ (stdM u (nc χ)) fun c => ?_
  cases c
  · rw [card_false, card_false, nc_stdM (nc_le χ)]
  · change nc χ = nc (stdM u (nc χ))
    rw [nc_stdM (nc_le χ)]

theorem cntM_comp_perm {u : ℕ} (σ : Equiv.Perm (Fin u)) (ι : Fin u → Fin n)
    (χ : Fin u → Bool) : cntM (ι ∘ σ) (χ ∘ σ) = cntM ι χ :=
  Equiv.sum_comp σ (fun r => if χ r then Finsupp.single (ι r) 1 else 0)

/-- A placement equals the standard placement after permuting the slots of the word. -/
theorem masked_perm {u : ℕ} (p : Pol n) (χ : Fin u → Bool) (σ : Equiv.Perm (Fin u))
    (hσ : ∀ r, stdM u (nc χ) r = χ (σ r)) (ι : Fin u → Fin n) :
    masked p χ ι = masked p (stdM u (nc χ)) (ι ∘ σ) := by
  have h1 : stdM u (nc χ) = χ ∘ σ := funext hσ
  unfold masked
  rw [h1]
  have h3 : (fun j => !(χ ∘ σ) j) = (fun j => !χ j) ∘ σ := rfl
  rw [h3, cntM_comp_perm, cntM_comp_perm]

theorem cntM_append_std {a b : ℕ} (κ : Fin a → Fin n) (κ' : Fin b → Fin n) :
    cntM (Fin.append κ κ') (stdM (a + b) a) = cnt κ := by
  simp [cntM, stdM, cnt, Fin.sum_univ_add]

theorem cntM_append_std_not {a b : ℕ} (κ : Fin a → Fin n) (κ' : Fin b → Fin n) :
    cntM (Fin.append κ κ') (fun j => !stdM (a + b) a j) = cnt κ' := by
  simp [cntM, stdM, cnt, Fin.sum_univ_add]

/-- The standard placement is `∂_κ p ∂_{κ'} p`. -/
theorem masked_std_append {a b : ℕ} (p : Pol n) (κ : Fin a → Fin n) (κ' : Fin b → Fin n) :
    masked p (stdM (a + b) a) (Fin.append κ κ') = dw κ p * dw κ' p := by
  rw [masked, cntM_append_std, cntM_append_std_not, dw_eq_dmono, dw_eq_dmono]

/-- Masks as subsets. -/
def maskEquiv (u : ℕ) : Finset (Fin u) ≃ (Fin u → Bool) where
  toFun S r := decide (r ∈ S)
  invFun χ := univ.filter fun r => χ r = true
  left_inv S := by ext r; simp
  right_inv χ := by funext r; simp

/-- There are `binom(u, a)` masks with `a` true slots. -/
theorem sum_nc {M : Type*} [AddCommMonoid M] (u : ℕ) (g : ℕ → M) :
    ∑ χ : Fin u → Bool, g (nc χ) = ∑ a ∈ range (u + 1), u.choose a • g a := by
  rw [← Equiv.sum_comp (maskEquiv u)]
  have : ∀ S : Finset (Fin u), nc (maskEquiv u S) = S.card := fun S => by
    simp [nc, maskEquiv]
  simp only [this]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card, card_univ, Fintype.card_fin]

/-! ### Symmetric tensors -/

/-- The entries of `Z` depend only on the content of the index. -/
def SymmC {m : ℕ} (Z : VT n m) : Prop := ∀ ι ι' : Fin m → Fin n, cnt ι = cnt ι' → Z ι = Z ι'

/-- A tensor fixed by all slot permutations has entries depending only on the content. -/
theorem symmC_of_perm {m : ℕ} {Z : VT n m} (h : ∀ σ, permT σ Z = Z) : SymmC Z := by
  intro ι ι' hc
  obtain ⟨σ, hσ⟩ := exists_perm_of_fiber ι ι' fun c => by
    rw [← cnt_apply, ← cnt_apply, hc]
  have e : ι' = ι ∘ σ := funext hσ
  have := congrArg (fun z : VT n m => z ι) (h σ)
  simp only [permT] at this
  rw [e, this]

/-- The slice `Z(κ, ·)` on the first `a` slots. -/
noncomputable def slice {a s' : ℕ} (κ : Fin a → Fin n) (Z : VT n (a + s')) : VT n s' :=
  WithLp.toLp 2 fun ι' => Z (Fin.append κ ι')

theorem symmC_slice {a s' : ℕ} (κ : Fin a → Fin n) {Z : VT n (a + s')} (hZ : SymmC Z) :
    SymmC (slice κ Z) := by
  intro ι ι' hc
  exact hZ _ _ (by rw [cnt_append, cnt_append, hc])

theorem symmC_cast {m m' : ℕ} (h : m' = m) {Z : VT n m} (hZ : SymmC Z) :
    SymmC (WithLp.toLp 2 fun ι : Fin m' → Fin n => Z (ι ∘ Fin.cast h.symm) : VT n m') := by
  intro ι ι' hc
  exact hZ _ _ (by rw [cnt_comp_cast, cnt_comp_cast, hc])

theorem ev_cast {m m' : ℕ} (h : m' = m) (Z : VT n m) :
    ev (WithLp.toLp 2 fun ι : Fin m' → Fin n => Z (ι ∘ Fin.cast h.symm) : VT n m') = ev Z := by
  subst h
  rfl

/-! ### Derivatives of `⟨Z, g^{⊗ s}⟩` -/

theorem gw_cons {m : ℕ} (i : Fin n) (ι : Fin m → Fin n) :
    gw (Fin.cons i ι : Fin (m + 1) → Fin n) = X i * gw ι := by
  simp [gw, Fin.prod_univ_succ]

theorem gw_append {a b : ℕ} (κ : Fin a → Fin n) (κ' : Fin b → Fin n) :
    gw (Fin.append κ κ') = gw κ * gw κ' := by
  simp [gw, Fin.prod_univ_add]

theorem pderiv_gw {m : ℕ} (ι : Fin (m + 1) → Fin n) (i : Fin n) :
    pderiv i (gw ι) = ∑ j : Fin (m + 1), if ι j = i then gw (Fin.removeNth j ι) else 0 := by
  classical
  induction m with
  | zero =>
    rw [Fin.sum_univ_one]
    have hg : gw ι = X (ι 0) := by simp [gw]
    have h0 : gw (Fin.removeNth 0 ι) = 1 := by simp [gw]
    rw [hg, h0, pderiv_X, Pi.single_apply]
  | succ m ih =>
    obtain ⟨k, ι', rfl⟩ : ∃ k ι', ι = Fin.cons k ι' :=
      ⟨ι 0, Fin.tail ι, (Fin.cons_self_tail ι).symm⟩
    rw [gw_cons, Derivation.leibniz, ih, pderiv_X,
      Fin.sum_univ_succ (f := fun j => if (Fin.cons k ι' : Fin (m + 2) → Fin n) j = i then
        gw (Fin.removeNth j (Fin.cons k ι' : Fin (m + 2) → Fin n)) else 0)]
    simp only [Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_succ,
      removeNth_succ_cons, gw_cons, smul_eq_mul, Pi.single_apply, mul_sum]
    rw [add_comm]
    congr 1
    · split_ifs <;> simp
    · refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp

theorem cnt_insertNth {s : ℕ} (j : Fin (s + 1)) (i : Fin n) (ι : Fin s → Fin n) :
    cnt (Fin.insertNth j i ι : Fin (s + 1) → Fin n) = Finsupp.single i 1 + cnt ι := by
  simp only [cnt]
  rw [Fin.sum_univ_succAbove _ j]
  simp [Fin.insertNth_apply_succAbove]

/-- One derivative of `⟨Z, g^{⊗(s+1)}⟩` for content-symmetric `Z`. -/
theorem pderiv_ev {s : ℕ} (Z : VT n (s + 1)) (hZ : SymmC Z) (i : Fin n) :
    pderiv i (ev Z) =
      ((s + 1 : ℕ) : ℝ) • ev (WithLp.toLp 2 fun ι : Fin s → Fin n => Z (Fin.cons i ι) : VT n s) := by
  classical
  unfold ev
  simp only [map_sum, Derivation.map_smul, pderiv_gw, smul_sum]
  rw [Finset.sum_comm]
  have key : ∀ j : Fin (s + 1), ∑ ι : Fin (s + 1) → Fin n,
      Z ι • (if ι j = i then gw (Fin.removeNth j ι) else 0) =
      ∑ ι' : Fin s → Fin n, Z (Fin.cons i ι') • gw ι' := by
    intro j
    rw [sum_words_insertNth j]
    simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
    rw [Finset.sum_eq_single i]
    · refine sum_congr rfl fun ι' _ => ?_
      rw [hZ (Fin.insertNth j i ι') (Fin.cons i ι') (by rw [cnt_insertNth, cnt_cons])]
      simp
    · intro k _ hk
      exact sum_eq_zero fun ι' _ => by simp [hk]
    · simp
  rw [sum_congr rfl fun j _ => key j, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sum]

/-- **Derivatives of `⟨Z, g^{⊗(a+s')}⟩`**: for content-symmetric `Z`,
`∂_κ ⟨Z, g^{⊗(a+s')}⟩ = (a+s')_a ⟨Z(κ, ·), g^{⊗ s'}⟩`. -/
theorem dw_ev {a s' : ℕ} (κ : Fin a → Fin n) (Z : VT n (a + s')) (hZ : SymmC Z) :
    dw κ (ev Z) = ((a + s').descFactorial a : ℝ) • ev (slice κ Z) := by
  induction a generalizing s' with
  | zero =>
    have h : 0 + s' = s' := by omega
    simp only [dw_zero, Nat.descFactorial_zero, Nat.cast_one, one_smul, slice]
    have e : ∀ ι' : Fin s' → Fin n, Fin.append κ ι' = ι' ∘ Fin.cast h := fun ι' =>
      Fin.append_left_nil κ ι' rfl
    simp only [e]
    exact (ev_cast h.symm Z).symm
  | succ a ih =>
    have h : a + (s' + 1) = a + 1 + s' := by omega
    rw [← Fin.cons_self_tail κ, dw_cons]
    set i := κ 0
    set κ' := Fin.tail κ
    set Z' : VT n (a + (s' + 1)) := WithLp.toLp 2 fun ι => Z (ι ∘ Fin.cast h.symm)
    have hZ' : SymmC Z' := symmC_cast h hZ
    have hev : ev Z' = ev Z := ev_cast h Z
    rw [← hev, ih κ' Z' hZ', Derivation.map_smul, pderiv_ev _ (symmC_slice κ' hZ') i, smul_smul]
    have hc : ((a + (s' + 1)).descFactorial a : ℝ) * ((s' + 1 : ℕ) : ℝ) =
        ((a + 1 + s').descFactorial (a + 1) : ℝ) := by
      rw [show a + (s' + 1) = a + 1 + s' by omega, Nat.descFactorial_succ,
        show a + 1 + s' - a = s' + 1 by omega]
      push_cast
      ring
    rw [hc]
    congr 2
    ext ι
    simp only [slice, Z']
    exact hZ _ _ (by
      rw [cnt_comp_cast, cnt_append, cnt_cons, cnt_append, cnt_cons]
      abel)

/-! ### The insertion bound -/

theorem fock_one_left (p : Pol n) : fock 1 p = p.coeff 0 := by
  rw [fock_eq_left (s := {0}) (by simp), sum_singleton]
  simp [mfact]

/-- `⟨g^ι, p⟩ = (∂_ι p)(0)`. -/
theorem fock_gw {m : ℕ} (ι : Fin m → Fin n) (p : Pol n) : fock (gw ι) p = (dw ι p).coeff 0 := by
  induction m generalizing p with
  | zero =>
    have : gw ι = 1 := by simp [gw]
    rw [this, fock_one_left, dw_zero]
  | succ m ih =>
    rw [← Fin.cons_self_tail ι, gw_cons, fock_X_mul, ih, dw_pderiv, dw_cons]

theorem coeff_zero_sq_le (q : Pol n) : (q.coeff 0) ^ 2 ≤ fockSq q := by
  by_cases h : q.coeff 0 = 0
  · rw [h, zero_pow two_ne_zero]; exact fockSq_nonneg q
  have hm : (0 : Fin n →₀ ℕ) ∈ q.support := mem_support_iff.mpr h
  rw [fockSq, fock_eq_left (s := q.support) Subset.rfl]
  have ht : ∀ α ∈ q.support, 0 ≤ (mfact α : ℝ) * q.coeff α * q.coeff α := fun α _ => by
    rw [mul_assoc]; exact mul_nonneg (mfact_pos _).le (mul_self_nonneg _)
  simpa [mfact, sq] using single_le_sum ht hm

theorem coeff_zero_dop_one (r : Pol n) : (dop r 1).coeff 0 = r.coeff 0 := by
  rw [← fock_one_left, ← fock_mul_dop, mul_one, fock_comm, fock_one_left]

/-- `∑_{ι ∈ [n]^m} (∂_ι p)(0)² ≤ m! ‖p‖²`. -/
theorem sum_coeff0_dw_sq_le (p : Pol n) (m : ℕ) :
    ∑ ι : Fin m → Fin n, ((dw ι p).coeff 0) ^ 2 ≤ m.factorial * fockSq p := by
  set H := p.totalDegree
  have hp : DegLT p (H + 1) := degLT_of_totalDegree_le le_rfl
  by_cases hm : m ≤ H
  · have e := fockSq_mul_expand hp 1
    rw [mul_one] at e
    have hterm : ((m.factorial : ℝ))⁻¹ * ∑ ι : Fin m → Fin n, fockSq (dop (dw ι p) 1) ≤
        fockSq p := by
      rw [e]
      exact single_le_sum (f := fun h => ((h.factorial : ℝ))⁻¹ *
          ∑ ι : Fin h → Fin n, fockSq (dop (dw ι p) 1))
        (fun h _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => fockSq_nonneg _))
        (mem_range.mpr (by omega))
    have h2 : ∑ ι : Fin m → Fin n, ((dw ι p).coeff 0) ^ 2 ≤
        ∑ ι : Fin m → Fin n, fockSq (dop (dw ι p) 1) := sum_le_sum fun ι _ => by
      rw [← coeff_zero_dop_one]; exact coeff_zero_sq_le _
    have hf : (0 : ℝ) < m.factorial := by positivity
    calc ∑ ι : Fin m → Fin n, ((dw ι p).coeff 0) ^ 2
        ≤ ∑ ι : Fin m → Fin n, fockSq (dop (dw ι p) 1) := h2
      _ = m.factorial * (((m.factorial : ℝ))⁻¹ *
            ∑ ι : Fin m → Fin n, fockSq (dop (dw ι p) 1)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hf.ne', one_mul]
      _ ≤ m.factorial * fockSq p := mul_le_mul_of_nonneg_left hterm hf.le
  · have h0 : ∀ ι : Fin m → Fin n, dw ι p = 0 := fun ι => dw_eq_zero (hp.mono (by omega)) ι
    have h1 : ∑ ι : Fin m → Fin n, ((dw ι p).coeff 0) ^ 2 = 0 :=
      sum_eq_zero fun ι _ => by rw [h0]; simp
    rw [h1]
    exact mul_nonneg (by positivity) (fockSq_nonneg p)

/-- **Gaussian insertion**: `‖⟨W, g^{⊗m}⟩‖² ≤ m! ‖W‖²`. -/
theorem fockSq_ev_le {m : ℕ} (W : VT n m) : fockSq (ev W) ≤ m.factorial * ‖W‖ ^ 2 := by
  set x := fockSq (ev W)
  have hx0 : 0 ≤ x := fockSq_nonneg _
  have h1 : x = ∑ ι, W ι * (dw ι (ev W)).coeff 0 := by
    simp only [x, fockSq]
    conv_lhs => arg 1; rw [ev]
    rw [fock_sum_left]
    simp [fock_smul_left, fock_gw]
  have h2 : x ^ 2 ≤ (∑ ι, W ι ^ 2) * ∑ ι : Fin m → Fin n, ((dw ι (ev W)).coeff 0) ^ 2 := by
    rw [h1]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  rw [← EuclideanSpace.real_norm_sq_eq] at h2
  have h3 := sum_coeff0_dw_sq_le (ev W) m
  have h4 : x * x ≤ (m.factorial * ‖W‖ ^ 2) * x := by
    have := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    nlinarith
  rcases hx0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right h4 hpos
  · rw [← hzero]; positivity

/-- Pairs of words as words: `∑_{(ι, ι')} Y_{ι ι'} g^ι g^{ι'} = ⟨Y, g^{⊗(a+b)}⟩`. -/
theorem sum_pair_gw {a b : ℕ} (Y : (Fin a → Fin n) × (Fin b → Fin n) → ℝ) :
    ∑ p, Y p • (gw p.1 * gw p.2) =
      ev (WithLp.toLp 2 fun ι : Fin (a + b) → Fin n => Y ((Fin.appendEquiv a b).symm ι) :
        VT n (a + b)) := by
  unfold ev
  rw [← Equiv.sum_comp (Fin.appendEquiv a b)]
  refine sum_congr rfl fun p _ => ?_
  simp only [Equiv.symm_apply_apply]
  rw [show (Fin.appendEquiv a b) p = Fin.append p.1 p.2 from rfl, gw_append]

theorem norm_pair_sq {a b : ℕ} (Y : (Fin a → Fin n) × (Fin b → Fin n) → ℝ) :
    ‖(WithLp.toLp 2 fun ι : Fin (a + b) → Fin n => Y ((Fin.appendEquiv a b).symm ι) :
        VT n (a + b))‖ ^ 2 = ∑ p, Y p ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp (Fin.appendEquiv a b)]
  simp

end CommunicationComplexity.SubpolyRank.Heat.ErrorEst
