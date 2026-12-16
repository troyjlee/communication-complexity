import CommunicationComplexity.Bounds.SubpolyRank.Construct.ThirdComb

/-!
# `C_s(T) = Δ_s(W²)` for `T_s = Δ_s W` in the damped algebra (§4.6, hypothesis (iii))

The identity behind "Synthesis with external constants gives exactly (iii), since the two factors
must together use every argument of the split" (Luo §4.6, lines 833–835): for the damped,
grade-truncated algebra `V⁺` of §4.3 (structure constants `dc`) and the tensors `T_s = Δ_s W`
(`tensT`) of any coefficient function `W` without constant term,
`C_s(T) = ∑_{I ∪ J = [s]} C_{I,J}(T_{|I|}, T_{|J|}) = Δ_s(W²)` (`coverSum_tensT`), where `W²` has
the coefficients `sqC W` of `ThirdComb.lean`.

The proof writes a word on `I` as a word on `[s]` with the unit `none` off `I` (`oext`), so that the
sum over ordered covers and words becomes a sum over pairs of words `a, b ∈ (Option (Fin n))^s`
with the slot factor `c(a_r, b_r, κ_r)` (`coverSum_apply_eq`). With `c = dc` the slot factor forces
`ν(a_r) + ν(b_r) = ν(κ_r)` for the monomials `ν(·)` of the coordinates, which turns the sum into a
sum over the slotwise splittings `a_r ≤ l_r` of the output monomials `l_r` (`sum_pairs_eq`); the
splitting identity `core_identity` finishes. No grade truncation intervenes: every splitting of a
coordinate monomial is again a coordinate monomial or the unit.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Third

open Finset Heat
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-! ### Words on a subset of the slots -/

section Slots

variable {s : ℕ}

/-- The `j`-th element of `I ⊆ [s]` in increasing order. -/
noncomputable abbrev emb (I : Finset (Fin s)) (j : Fin I.card) : Fin s := I.orderEmbOfFin rfl j

theorem emb_mem (I : Finset (Fin s)) (j : Fin I.card) : emb I j ∈ I :=
  I.orderEmbOfFin_mem rfl j

theorem pos_emb (I : Finset (Fin s)) (j : Fin I.card) : pos I (emb I j) (emb_mem I j) = j := by
  unfold pos emb
  have : (⟨I.orderEmbOfFin rfl j, emb_mem I j⟩ : {x // x ∈ I}) = I.orderIsoOfFin rfl j :=
    Subtype.ext (Finset.coe_orderIsoOfFin_apply I rfl j).symm
  rw [this, OrderIso.symm_apply_apply]

theorem emb_pos (I : Finset (Fin s)) (r : Fin s) (h : r ∈ I) : emb I (pos I r h) = r := by
  unfold pos emb
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem prod_finset_emb {M : Type*} [CommMonoid M] (I : Finset (Fin s)) (f : Fin s → M) :
    ∏ r ∈ I, f r = ∏ j, f (emb I j) := by
  conv_lhs => rw [← I.map_orderEmbOfFin_univ rfl]
  rw [prod_map]
  rfl

theorem sum_finset_emb {M : Type*} [AddCommMonoid M] (I : Finset (Fin s)) (f : Fin s → M) :
    ∑ r ∈ I, f r = ∑ j, f (emb I j) := by
  conv_lhs => rw [← I.map_orderEmbOfFin_univ rfl]
  rw [sum_map]
  rfl

variable {n : ℕ}

/-- A word on `I`, extended by the unit `none` to a word on `[s]`. -/
noncomputable def oext (I : Finset (Fin s)) (α : Fin I.card → Fin n) : Fin s → Option (Fin n) :=
  fun r => if h : r ∈ I then some (α (pos I r h)) else none

/-- The slots of a word on `[s]` that do not carry the unit. -/
def osupp (a : Fin s → Option (Fin n)) : Finset (Fin s) := univ.filter fun r => a r ≠ none

theorem oext_of_mem (I : Finset (Fin s)) (α : Fin I.card → Fin n) {r : Fin s} (h : r ∈ I) :
    oext I α r = some (α (pos I r h)) := by
  simp [oext, h]

theorem oext_of_not_mem (I : Finset (Fin s)) (α : Fin I.card → Fin n) {r : Fin s} (h : r ∉ I) :
    oext I α r = none := by
  simp [oext, h]

theorem osupp_oext (I : Finset (Fin s)) (α : Fin I.card → Fin n) : osupp (oext I α) = I := by
  ext r
  by_cases h : r ∈ I
  · simp [osupp, oext_of_mem I α h, h]
  · simp [osupp, oext_of_not_mem I α h, h]

theorem oext_emb (I : Finset (Fin s)) (α : Fin I.card → Fin n) (j : Fin I.card) :
    oext I α (emb I j) = some (α j) := by
  rw [oext_of_mem I α (emb_mem I j), pos_emb]

/-- Words on `I` are the words on `[s]` with support `I`. -/
theorem sum_oext {M : Type*} [AddCommMonoid M] (I : Finset (Fin s))
    (F : (Fin s → Option (Fin n)) → M) :
    ∑ α : Fin I.card → Fin n, F (oext I α) = ∑ a ∈ univ.filter (fun a => osupp a = I), F a := by
  refine sum_bij' (fun α _ => oext I α)
    (fun a ha j => (a (emb I j)).get (by
      have hI := (mem_filter.1 ha).2
      have hm : emb I j ∈ osupp a := hI ▸ emb_mem I j
      simp only [osupp, mem_filter, mem_univ, true_and] at hm
      exact Option.ne_none_iff_isSome.1 hm)) ?_ ?_ ?_ ?_ ?_
  · intro α _
    exact mem_filter.2 ⟨mem_univ _, osupp_oext I α⟩
  · intro a _
    exact mem_univ _
  · intro α _
    funext j
    simp [oext_emb]
  · intro a ha
    have hI := (mem_filter.1 ha).2
    funext r
    by_cases h : r ∈ I
    · rw [oext_of_mem _ _ h]
      simp only [emb_pos, Option.some_get]
    · rw [oext_of_not_mem _ _ h]
      have : r ∉ osupp a := hI ▸ h
      simp only [osupp, mem_filter, mem_univ, true_and, not_not] at this
      exact this.symm
  · intro α _
    rfl

theorem prod_oext {M : Type*} [CommMonoid M] (I : Finset (Fin s)) (α : Fin I.card → Fin n)
    (g : Option (Fin n) → M) (hg : g none = 1) :
    ∏ r, g (oext I α r) = ∏ j, g (some (α j)) := by
  rw [← prod_subset (subset_univ I) (fun r _ hr => by rw [oext_of_not_mem I α hr, hg]),
    prod_finset_emb]
  exact prod_congr rfl fun j _ => by rw [oext_emb]

theorem sum_oext_apply {M : Type*} [AddCommMonoid M] (I : Finset (Fin s)) (α : Fin I.card → Fin n)
    (g : Option (Fin n) → M) (hg : g none = 0) :
    ∑ r, g (oext I α r) = ∑ j, g (some (α j)) := by
  rw [← sum_subset (subset_univ I) (fun r _ hr => by rw [oext_of_not_mem I α hr, hg]),
    sum_finset_emb]
  exact sum_congr rfl fun j _ => by rw [oext_emb]

/-- The term of `C_{I,J}(x, y)` at `κ`, with the words extended by the unit: the slot factor of
`coverT` is the structure constant `c(a_r, b_r, κ_r)`. -/
theorem coverT_apply_eq (A : HeatAlg n) (I J : Finset (Fin s)) (x : VT n I.card)
    (y : VT n J.card) (κ : Fin s → Fin n) :
    coverT A I J x y κ =
      ∑ α, ∑ β, x α * y β * ∏ r, A.c (oext I α r) (oext J β r) (some (κ r)) := by
  unfold coverT
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  congr 1
  refine prod_congr rfl fun r _ => ?_
  by_cases hI : r ∈ I
  · by_cases hJ : r ∈ J
    · simp only [hI, hJ, dite_true, oext_of_mem I α hI, oext_of_mem J β hJ]
    · simp only [hI, hJ, dite_true, dite_false, oext_of_mem I α hI, oext_of_not_mem J β hJ]
      rw [A.comm, A.unit_mul]
      simp
  · by_cases hJ : r ∈ J
    · simp only [hI, hJ, dite_true, dite_false, oext_of_not_mem I α hI, oext_of_mem J β hJ]
      rw [A.unit_mul]
      simp
    · simp only [hI, hJ, dite_false, oext_of_not_mem I α hI, oext_of_not_mem J β hJ]
      rw [A.unit_mul]
      simp

/-- **Covers as pairs of words.** If `X` vanishes on the all-unit word, the sum over ordered covers
`I ∪ J = [s]` of `∑_{α, β} X(α) X(β) ∏_r c(α_r, β_r, κ_r)` (words extended by the unit) is the sum
over all pairs of words on `[s]`. -/
theorem sum_covers_eq (c : Fin s → Option (Fin n) → Option (Fin n) → ℝ)
    (hc : ∀ r, c r none none = 0) (X : (Fin s → Option (Fin n)) → ℝ) (hX : X (fun _ => none) = 0) :
    ∑ IJ ∈ (univ : Finset (Finset (Fin s) × Finset (Fin s))).filter
        (fun IJ => IJ.1 ≠ ∅ ∧ IJ.2 ≠ ∅ ∧ IJ.1 ∪ IJ.2 = univ),
      ∑ α : Fin IJ.1.card → Fin n, ∑ β : Fin IJ.2.card → Fin n,
        X (oext IJ.1 α) * X (oext IJ.2 β) * ∏ r, c r (oext IJ.1 α r) (oext IJ.2 β r) =
      ∑ a : Fin s → Option (Fin n), ∑ b : Fin s → Option (Fin n),
        X a * X b * ∏ r, c r (a r) (b r) := by
  set G : (Fin s → Option (Fin n)) → (Fin s → Option (Fin n)) → ℝ :=
    fun a b => X a * X b * ∏ r, c r (a r) (b r) with hG
  have hfib : ∀ IJ : Finset (Fin s) × Finset (Fin s),
      (∑ α : Fin IJ.1.card → Fin n, ∑ β : Fin IJ.2.card → Fin n,
        X (oext IJ.1 α) * X (oext IJ.2 β) * ∏ r, c r (oext IJ.1 α r) (oext IJ.2 β r)) =
      ∑ a ∈ univ.filter (fun a => osupp a = IJ.1), ∑ b ∈ univ.filter (fun b => osupp b = IJ.2),
        G a b := by
    intro IJ
    rw [← sum_oext IJ.1 (fun a => ∑ b ∈ univ.filter (fun b => osupp b = IJ.2), G a b)]
    refine sum_congr rfl fun α _ => ?_
    rw [← sum_oext IJ.2 (fun b => G (oext IJ.1 α) b)]
  have hall : ∀ a : Fin s → Option (Fin n), osupp a = ∅ → a = fun _ => none := by
    intro a ha
    funext r
    have : r ∉ osupp a := by rw [ha]; exact Finset.notMem_empty r
    simpa [osupp] using this
  simp only [hfib]
  rw [sum_filter_of_ne]
  · rw [Fintype.sum_prod_type]
    simp only
    have : ∀ I : Finset (Fin s), (∑ J : Finset (Fin s),
        ∑ a ∈ univ.filter (fun a => osupp a = I), ∑ b ∈ univ.filter (fun b => osupp b = J),
          G a b) = ∑ a ∈ univ.filter (fun a => osupp a = I), ∑ b, G a b := by
      intro I
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      exact sum_fiberwise univ osupp (G a)
    simp only [this]
    exact sum_fiberwise univ osupp (fun a => ∑ b, G a b)
  · intro IJ _ hne
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hne
      refine sum_eq_zero fun a ha => sum_eq_zero fun b _ => ?_
      rw [hall a ((mem_filter.1 ha).2.trans h)]
      simp [hG, hX]
    · intro h
      apply hne
      refine sum_eq_zero fun a _ => sum_eq_zero fun b hb => ?_
      rw [hall b ((mem_filter.1 hb).2.trans h)]
      simp [hG, hX]
    · by_contra h
      obtain ⟨r, hr⟩ : ∃ r, r ∉ IJ.1 ∪ IJ.2 := by
        by_contra h'
        push Not at h'
        exact h (eq_univ_of_forall h')
      apply hne
      refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
      have har : a r = none := by
        have : r ∉ osupp a := (mem_filter.1 ha).2 ▸ fun h' => hr (mem_union_left _ h')
        simpa [osupp] using this
      have hbr : b r = none := by
        have : r ∉ osupp b := (mem_filter.1 hb).2 ▸ fun h' => hr (mem_union_right _ h')
        simpa [osupp] using this
      simp only [hG]
      rw [prod_eq_zero (mem_univ r) (by rw [har, hbr, hc]), mul_zero]

end Slots

/-! ### The damped algebra on coordinate monomials -/

section Damped

variable (gr : τ → ℕ) (base : Finset τ) (g : ℕ)

theorem bmon_mem (i : Fin (nB gr base g)) : bmon gr base g i ∈ monSet gr base g :=
  ((Fintype.equivFin (Mon gr base g)).symm i).2

theorem bmon_injective : Function.Injective (bmon gr base g) := by
  intro i j h
  exact (Fintype.equivFin (Mon gr base g)).symm.injective (Subtype.ext h)

theorem mdeg_bmon_pos (i : Fin (nB gr base g)) : 0 < mdeg (bmon gr base g i) :=
  (mem_filter.1 (bmon_mem gr base g i)).2.1

theorem bmon_ne_zero (i : Fin (nB gr base g)) : bmon gr base g i ≠ 0 := by
  intro h
  have := mdeg_bmon_pos gr base g i
  rw [h, mdeg_zero] at this
  exact lt_irrefl 0 this

theorem omon_none : omon gr base g none = 0 := rfl

theorem omon_some (i : Fin (nB gr base g)) : omon gr base g (some i) = bmon gr base g i := rfl

theorem damp_zero : damp 0 = 1 := by simp [damp]

theorem damp_pos (l : ℕ) : 0 < damp l := by
  unfold damp
  positivity

/-- The structure constants of the damped algebra on a coordinate output: the factors must add up
to the output monomial, with the unit as the empty monomial. -/
theorem dc_some (o o' : Option (Fin (nB gr base g))) (l : Fin (nB gr base g)) :
    dc gr base g o o' (some l) =
      if bmon gr base g l = omon gr base g o + omon gr base g o' then
        damp (mdeg (omon gr base g o)) * damp (mdeg (omon gr base g o')) /
          damp (mdeg (bmon gr base g l)) * mulCoef (omon gr base g o) (omon gr base g o')
      else 0 := by
  have hd := damp_pos (mdeg (bmon gr base g l))
  rcases o with _ | i <;> rcases o' with _ | j
  · simp only [dc, omon_none, add_zero, reduceCtorEq, ite_false]
    rw [ite_eq_right (fun h => bmon_ne_zero gr base g l h)]
  · simp only [dc, omon_none, omon_some, zero_add, Option.some.injEq]
    by_cases h : j = l
    · subst h
      simp [mdeg_zero, damp_zero, mulCoef_zero_left, hd.ne']
    · rw [ite_eq_right h, ite_eq_right (fun e => h (bmon_injective gr base g e).symm)]
  · simp only [dc, omon_none, omon_some, add_zero, Option.some.injEq]
    by_cases h : i = l
    · subst h
      simp [mdeg_zero, damp_zero, mulCoef_zero_right, hd.ne']
    · rw [ite_eq_right h, ite_eq_right (fun e => h (bmon_injective gr base g e).symm)]
  · rw [omon_some, omon_some]
    rfl

/-- The coordinate of the unit or of a coordinate monomial. -/
noncomputable def omInv (μ : τ → ℕ) : Option (Fin (nB gr base g)) :=
  if h : μ ∈ monSet gr base g then some (Fintype.equivFin (Mon gr base g) ⟨μ, h⟩) else none

theorem omon_omInv {μ : τ → ℕ} (h : μ = 0 ∨ μ ∈ monSet gr base g) :
    omon gr base g (omInv gr base g μ) = μ := by
  unfold omInv
  by_cases hm : μ ∈ monSet gr base g
  · rw [dite_eq_left hm, omon_some]
    simp [bmon]
  · rw [dite_eq_right hm, omon_none]
    exact (h.resolve_right hm).symm

theorem omInv_omon (o : Option (Fin (nB gr base g))) : omInv gr base g (omon gr base g o) = o := by
  rcases o with _ | i
  · unfold omInv
    rw [omon_none, dite_eq_right]
    intro h
    have := (mem_filter.1 h).2.1
    rw [mdeg_zero] at this
    exact lt_irrefl 0 this
  · unfold omInv
    rw [omon_some, dite_eq_left (bmon_mem gr base g i)]
    congr 1
    have : (⟨bmon gr base g i, bmon_mem gr base g i⟩ : Mon gr base g) =
        (Fintype.equivFin (Mon gr base g)).symm i := rfl
    rw [this, Equiv.apply_symm_apply]

/-- Below a coordinate monomial there are only the unit and coordinate monomials. -/
theorem le_bmon {μ : τ → ℕ} (l : Fin (nB gr base g)) (h : μ ≤ bmon gr base g l) :
    μ = 0 ∨ μ ∈ monSet gr base g := by
  by_cases h0 : μ = 0
  · exact Or.inl h0
  · right
    have hl := bmon_mem gr base g l
    simp only [monSet, mem_filter, Fintype.mem_piFinset] at hl ⊢
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have := hl.1 i
      have hi : μ i ≤ bmon gr base g l i := h i
      split_ifs at this ⊢ with hb
      · simp only [mem_range] at this ⊢
        omega
      · simp only [mem_singleton] at this ⊢
        omega
    · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra hc
        exact h0 (funext fun i => not_not.1 fun hi => hc ⟨i, hi⟩)
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
        (single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (mem_univ i))
    · exact le_trans (sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)) hl.2.2

/-- `X̃(a) = W(∑ a_r) splitCoef(∑ a_r, a) / ∏_r d_{|a_r|}`: the entry of `Δ_s W` in the damped basis
at the slot monomials `a` (the unit allowed). -/
noncomputable def Xt {s : ℕ} (W : (τ → ℕ) → ℝ) (a : Fin s → τ → ℕ) : ℝ :=
  W (∑ r, a r) * splitCoef (∑ r, a r) a / ∏ r, damp (mdeg (a r))

theorem tensT_apply (W : (τ → ℕ) → ℝ) (s : ℕ) (κ : Fin s → Fin (nB gr base g)) :
    tensT gr base g W s κ = Xt W (fun r => bmon gr base g (κ r)) := rfl

omit [DecidableEq τ] in
theorem splitCoef_congr {s s' : ℕ} (ν : τ → ℕ) (κ : Fin s → τ → ℕ) (κ' : Fin s' → τ → ℕ)
    (h1 : ∏ k, mfact (κ k) = ∏ k, mfact (κ' k))
    (h2 : ∏ k, (mdeg (κ k)).factorial = ∏ k, (mdeg (κ' k)).factorial) :
    splitCoef ν κ = splitCoef ν κ' := by
  unfold splitCoef
  rw [h1, h2]

/-- The entry of `T_{|I|} = Δ_{|I|} W` at a word on `I` is `X̃` at the word extended by the unit. -/
theorem tensT_eq_Xt_oext (W : (τ → ℕ) → ℝ) {s : ℕ} (I : Finset (Fin s))
    (α : Fin I.card → Fin (nB gr base g)) :
    tensT gr base g W I.card α = Xt W (fun r => omon gr base g (oext I α r)) := by
  rw [tensT_apply]
  unfold Xt
  have hsum : ∑ r, omon gr base g (oext I α r) = ∑ j, bmon gr base g (α j) :=
    sum_oext_apply I α (omon gr base g) rfl
  have hf : ∏ r, mfact (omon gr base g (oext I α r)) = ∏ j, mfact (bmon gr base g (α j)) :=
    prod_oext I α (fun o => mfact (omon gr base g o)) mfact_zero
  have hd : ∏ r, (mdeg (omon gr base g (oext I α r))).factorial =
      ∏ j, (mdeg (bmon gr base g (α j))).factorial :=
    prod_oext I α (fun o => (mdeg (omon gr base g o)).factorial) (by simp [omon_none, mdeg_zero])
  have hdamp : ∏ r, damp (mdeg (omon gr base g (oext I α r))) =
      ∏ j, damp (mdeg (bmon gr base g (α j))) :=
    prod_oext I α (fun o => damp (mdeg (omon gr base g o))) (by simp [omon_none, mdeg_zero, damp_zero])
  rw [hsum, hdamp, splitCoef_congr _ _ _ hf hd]

/-- `C_s(Δ W)` at `κ` as a sum over pairs of words on `[s]`. -/
theorem coverSum_apply_eq (A : HeatAlg (nB gr base g)) (W : (τ → ℕ) → ℝ) (hW : W 0 = 0) (s : ℕ)
    (κ : Fin s → Fin (nB gr base g)) :
    coverSum A (fun s => tensT gr base g W s) s κ =
      ∑ a : Fin s → Option (Fin (nB gr base g)), ∑ b : Fin s → Option (Fin (nB gr base g)),
        Xt W (fun r => omon gr base g (a r)) * Xt W (fun r => omon gr base g (b r)) *
          ∏ r, A.c (a r) (b r) (some (κ r)) := by
  unfold coverSum
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [coverT_apply_eq, tensT_eq_Xt_oext]
  exact sum_covers_eq (fun r o o' => A.c o o' (some (κ r))) (fun r => by rw [A.unit_mul]; simp)
    (fun a => Xt W (fun r => omon gr base g (a r))) (by simp [Xt, omon_none, hW])

/-- **Splittings of the output monomials.** Pairs of words `a, b` on `[s]` whose monomials add up
slotwise to those of `κ` are the slotwise splittings `x_r ≤ ν(κ_r)`, through `x_r = ν(a_r)`. -/
theorem sum_pairs_eq {s : ℕ} (κ : Fin s → Fin (nB gr base g))
    (F : (Fin s → τ → ℕ) → (Fin s → τ → ℕ) → ℝ) :
    ∑ a : Fin s → Option (Fin (nB gr base g)), ∑ b : Fin s → Option (Fin (nB gr base g)),
      (if ∀ r, bmon gr base g (κ r) = omon gr base g (a r) + omon gr base g (b r) then
        F (fun r => omon gr base g (a r)) (fun r => omon gr base g (b r)) else 0) =
      ∑ x ∈ Fintype.piFinset (fun r => boxF (bmon gr base g (κ r))),
        F x (fun r => bmon gr base g (κ r) - x r) := by
  rw [← sum_product' univ univ, ← sum_filter]
  refine sum_nbij' (fun p r => omon gr base g (p.1 r))
    (fun x => (fun r => omInv gr base g (x r),
      fun r => omInv gr base g (bmon gr base g (κ r) - x r))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hc := (mem_filter.1 hp).2
    rw [Fintype.mem_piFinset]
    intro r
    rw [mem_boxF, hc r]
    exact le_self_add
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, fun r => ?_⟩
    have hle := mem_boxF.1 (hx r)
    simp only
    rw [omon_omInv gr base g (le_bmon gr base g (κ r) hle),
      omon_omInv gr base g (le_bmon gr base g (κ r) tsub_le_self), add_tsub_cancel_of_le hle]
  · intro p hp
    have hc := (mem_filter.1 hp).2
    ext r
    · simp only
      rw [omInv_omon]
    · simp only
      rw [hc r, add_tsub_cancel_left, omInv_omon]
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    funext r
    exact omon_omInv gr base g (le_bmon gr base g (κ r) (mem_boxF.1 (hx r)))
  · intro p hp
    have hc := (mem_filter.1 hp).2
    simp only
    congr 1
    funext r
    rw [hc r, add_tsub_cancel_left]

/-- **`C_s(Δ W) = Δ_s(W²)`** in the damped algebra of §4.3, for every coefficient function `W`
with `W(0) = 0` and every `s` (Luo §4.6, lines 833–835). -/
theorem coverSum_tensT (A : HeatAlg (nB gr base g)) (hA : A.c = dc gr base g)
    (W : (τ → ℕ) → ℝ) (hW : W 0 = 0) (s : ℕ) :
    coverSum A (fun s => tensT gr base g W s) s = tensT gr base g (sqC W) s := by
  ext κ
  rw [coverSum_apply_eq gr base g A W hW s κ, tensT_apply, hA]
  set lam : Fin s → τ → ℕ := fun r => bmon gr base g (κ r) with hlam
  have hD : (0 : ℝ) < ∏ r, damp (mdeg (lam r)) := prod_pos fun r _ => damp_pos _
  set F : (Fin s → τ → ℕ) → (Fin s → τ → ℕ) → ℝ := fun x y => W (∑ r, x r) * W (∑ r, y r) *
    (splitCoef (∑ r, x r) x * splitCoef (∑ r, y r) y * ∏ r, mulCoef (x r) (y r)) /
      ∏ r, damp (mdeg (lam r)) with hF
  -- the slot factors of `dc`
  have hterm : ∀ a b : Fin s → Option (Fin (nB gr base g)),
      Xt W (fun r => omon gr base g (a r)) * Xt W (fun r => omon gr base g (b r)) *
        ∏ r, dc gr base g (a r) (b r) (some (κ r)) =
      if ∀ r, bmon gr base g (κ r) = omon gr base g (a r) + omon gr base g (b r) then
        F (fun r => omon gr base g (a r)) (fun r => omon gr base g (b r))
      else 0 := by
    intro a b
    simp only [dc_some, hF]
    rw [prod_ite_zero]
    simp only [mem_univ, true_implies]
    split_ifs with h
    · unfold Xt
      have hx : (0 : ℝ) < ∏ r, damp (mdeg (omon gr base g (a r))) :=
        prod_pos fun r _ => damp_pos _
      have hy : (0 : ℝ) < ∏ r, damp (mdeg (omon gr base g (b r))) :=
        prod_pos fun r _ => damp_pos _
      have hprod : ∏ r, (damp (mdeg (omon gr base g (a r))) * damp (mdeg (omon gr base g (b r))) /
          damp (mdeg (bmon gr base g (κ r))) *
            mulCoef (omon gr base g (a r)) (omon gr base g (b r))) =
          (∏ r, damp (mdeg (omon gr base g (a r)))) * (∏ r, damp (mdeg (omon gr base g (b r)))) /
            (∏ r, damp (mdeg (lam r))) *
              ∏ r, mulCoef (omon gr base g (a r)) (omon gr base g (b r)) := by
        rw [prod_mul_distrib, prod_div_distrib, prod_mul_distrib]
      rw [hprod]
      field_simp
    · rw [mul_zero]
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => hterm a b, sum_pairs_eq gr base g κ F]
  simp only [hF]
  rw [← sum_div, core_identity]
  rfl

end Damped

end CommunicationComplexity.SubpolyRank.Construct.Third
