import CommunicationComplexity.Bounds.SubpolyRank.Construct.Stages.Layout

/-!
# The names of the coordinates, and their number (§4.7, lines 846–857)

A concrete `Layout`. A name is a tuple `(j, c, g, i)` of natural numbers:

* `(0, 0, 1, i)` with `i < r`: the initial variables (grade one);
* `(j, c, g, i)` with `2 ≤ j ≤ m`, `c < N_*`, `1 ≤ g ≤ G_j` and `i < r^{(C_j + cK E) g}`: the room
  of cycle `c` of stage `j`, with `C_j = j (cK E + 1)`.

The variables at the start of cycle `c` of stage `j` are the names `(j', c', …)` with `j' < j`, or
`j' = j` and `c' < c`; the room of the cycle is `j' = j, c' = c`. The names do not depend on any
value (§4.7, lines 853–855).

The base of stage `j + 1` has at most `r + j N_* r^{(C_j + cK) g}`, hence at most
`r^{C_{j+1} g}`, variables of grade `g` as soon as `(m + 1) N_* ≤ r` (`base_card`): the exponent
grows by `cK E + 1` per stage ("the exponent `C` grows by at most an absolute constant per round",
counting the same round of all cycles of a stage together). The total number of names is at most
`nBound = (m + 1)(N_* + 1)(G_m + 1)(r^{(C_m + cK) G_m} + 1)`, whose logarithm is
`(C_m + cK) G_m J` plus logarithmic terms (`MasterFacts.log_nBound` in `Bounds.lean` bounds it by
`k⁵`).

`exists_layout`: a layout on `Fin n` with `1 ≤ n ≤ nBound`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Stages

open Heat

/-- The exponent of the base counts at stage `j`: `C_j = j (cK E + 1)`. -/
def cexp (E j : ℕ) : ℕ := j * (cK E + 1)

section Names

variable (cs : ℝ) (r : ℕ)

/-- A valid name. -/
def ValidName (v : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2.1 = 1 ∧ v.2.2.2 < r) ∨
    (2 ≤ v.1 ∧ v.1 ≤ pm cs r ∧ v.2.1 < nStar (pE cs r) ∧ 1 ≤ v.2.2.1 ∧ v.2.2.1 ≤ pG cs r v.1 ∧
      v.2.2.2 < r ^ ((cexp (pE cs r) v.1 + cK (pE cs r)) * v.2.2.1))

noncomputable instance : DecidablePred (ValidName cs r) := fun v => by unfold ValidName; infer_instance

/-- The exponent of the largest room. -/
noncomputable def qMax : ℕ := (cexp (pE cs r) (pm cs r) + cK (pE cs r)) * pG cs r (pm cs r)

/-- A box containing all names. -/
noncomputable def nameBox : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (pm cs r + 1) ×ˢ Finset.range (nStar (pE cs r) + 1) ×ˢ
    Finset.range (pG cs r (pm cs r) + 1) ×ˢ Finset.range (r ^ qMax cs r + 1)

/-- The names. -/
noncomputable def names : Finset (ℕ × ℕ × ℕ × ℕ) := (nameBox cs r).filter (ValidName cs r)

/-- The bound on the number of names. -/
noncomputable def nBound : ℕ :=
  (pm cs r + 1) * (nStar (pE cs r) + 1) * (pG cs r (pm cs r) + 1) * (r ^ qMax cs r + 1)

theorem card_names_le : (names cs r).card ≤ nBound cs r := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp [nameBox, nBound, Finset.card_product, mul_assoc]

/-- The facts on the parameters that the layout uses. -/
structure NameParams : Prop where
  one_le_r : 1 ≤ r
  one_le_N : 1 ≤ nStar (pE cs r)
  G_pos : ∀ j, 1 ≤ pG cs r j
  G_mono : ∀ a b, a ≤ b → pG cs r a ≤ pG cs r b
  count : (pm cs r + 1) * nStar (pE cs r) ≤ r

variable {cs r}

theorem cexp_mono {E a b : ℕ} (h : a ≤ b) : cexp E a ≤ cexp E b :=
  Nat.mul_le_mul_right _ h

theorem one_le_cK (E : ℕ) : 1 ≤ cK E := by unfold cK pemax; omega

theorem mem_names_of_valid (hN : NameParams cs r) {v : ℕ × ℕ × ℕ × ℕ} (hv : ValidName cs r v) :
    v ∈ names cs r := by
  have hr := hN.one_le_r
  have hQ : 1 ≤ qMax cs r :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := one_le_cK (pE cs r); omega)
      (by have := hN.G_pos (pm cs r); omega))
  refine Finset.mem_filter.2 ⟨?_, hv⟩
  simp only [nameBox, Finset.mem_product, Finset.mem_range]
  rcases hv with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · have hGm := hN.G_pos (pm cs r)
    have : r ≤ r ^ qMax cs r := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ qMax cs r := Nat.pow_le_pow_right hr hQ
    refine ⟨by omega, by omega, by omega, by omega⟩
  · have hG := hN.G_mono _ _ h2
    have : r ^ ((cexp (pE cs r) v.1 + cK (pE cs r)) * v.2.2.1) ≤ r ^ qMax cs r := by
      refine Nat.pow_le_pow_right hr ?_
      unfold qMax
      exact Nat.mul_le_mul (Nat.add_le_add_right (cexp_mono h2) _) (h5.trans hG)
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem valid_of_mem {v : ℕ × ℕ × ℕ × ℕ} (hv : v ∈ names cs r) : ValidName cs r v :=
  (Finset.mem_filter.1 hv).2

/-- The type of names. -/
abbrev Nm (cs : ℝ) (r : ℕ) : Type := {v // v ∈ names cs r}

end Names

section Build

variable {cs : ℝ} {r : ℕ} (hN : NameParams cs r)

/-- The variables at the start of cycle `c` of stage `j`. -/
noncomputable def oldN (cs : ℝ) (r j c : ℕ) : Finset (Nm cs r) :=
  Finset.univ.filter fun v => v.1.1 < j ∨ (v.1.1 = j ∧ v.1.2.1 < c)

/-- The room of cycle `c` of stage `j`. -/
noncomputable def roomN (cs : ℝ) (r j c : ℕ) : Finset (Nm cs r) :=
  Finset.univ.filter fun v => v.1.1 = j ∧ v.1.2.1 = c

/-- The initial variable `(0, 0, 1, c)`. -/
def initN (c : Fin r) : Nm cs r :=
  ⟨(0, 0, 1, c), mem_names_of_valid hN (Or.inl ⟨rfl, rfl, rfl, c.2⟩)⟩

include hN in
theorem base_card_le {jp : ℕ} (hjp : 1 ≤ jp) (hjm : jp + 1 ≤ pm cs r) {g : ℕ} (hg : 1 ≤ g) :
    ((oldN cs r (jp + 1) 0).filter (fun v : Nm cs r => v.1.2.2.1 = g)).card ≤
      r ^ (cexp (pE cs r) (jp + 1) * g) := by
  have hr := hN.one_le_r
  obtain ⟨M, hM⟩ : ∃ M, M = r ^ ((cexp (pE cs r) jp + cK (pE cs r)) * g) := ⟨_, rfl⟩
  -- the names of grade `g` in the base lie in a box
  have hbox : ((oldN cs r (jp + 1) 0).filter (fun v : Nm cs r => v.1.2.2.1 = g)).map
      (Function.Embedding.subtype _) ⊆
      Finset.range (jp + 1) ×ˢ Finset.range (nStar (pE cs r)) ×ˢ {g} ×ˢ Finset.range M := by
    intro w hw
    rw [Finset.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    simp only [oldN, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hj, hgv⟩ := hv
    have hval := valid_of_mem v.2
    simp only [Function.Embedding.coe_subtype, Finset.mem_product, Finset.mem_range,
      Finset.mem_singleton]
    rcases hval with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · have hN1 := hN.one_le_N
      refine ⟨by omega, by omega, hgv, ?_⟩
      have : r ≤ M := by
        rw [hM, ← hgv, h3, mul_one]
        calc r = r ^ 1 := (pow_one r).symm
          _ ≤ _ := Nat.pow_le_pow_right hr (by have := one_le_cK (pE cs r); omega)
      omega
    · refine ⟨by omega, h3, hgv, ?_⟩
      have : r ^ ((cexp (pE cs r) v.1.1 + cK (pE cs r)) * v.1.2.2.1) ≤ M := by
        rw [hM, ← hgv]
        exact Nat.pow_le_pow_right hr
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right (cexp_mono (by omega)) _))
      omega
  have hc := Finset.card_le_card hbox
  rw [Finset.card_map] at hc
  refine hc.trans ?_
  simp only [Finset.card_product, Finset.card_range, Finset.card_singleton, one_mul]
  have hcount : (jp + 1) * nStar (pE cs r) ≤ r :=
    (Nat.mul_le_mul_right _ (by omega)).trans hN.count
  calc (jp + 1) * (nStar (pE cs r) * M) = ((jp + 1) * nStar (pE cs r)) * M := by ring
    _ ≤ r * M := Nat.mul_le_mul_right _ hcount
    _ ≤ r ^ g * M := Nat.mul_le_mul_right _ (by
        calc r = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ g := Nat.pow_le_pow_right hr hg)
    _ = r ^ (cexp (pE cs r) (jp + 1) * g) := by
        rw [hM, ← pow_add]
        congr 1
        unfold cexp
        ring

include hN in
theorem room_card_le {jp c : ℕ} (hjp : 1 ≤ jp) (hjm : jp + 1 ≤ pm cs r)
    (hc : c < nStar (pE cs r)) {g : ℕ} (hg : 1 ≤ g) (hgG : g ≤ pG cs r (jp + 1)) :
    r ^ ((cexp (pE cs r) (jp + 1) + cK (pE cs r)) * g) ≤
      ((roomN cs r (jp + 1) c).filter (fun v : Nm cs r => v.1.2.2.1 = g)).card := by
  set M := r ^ ((cexp (pE cs r) (jp + 1) + cK (pE cs r)) * g)
  let f : Fin M ↪ Nm cs r :=
    ⟨fun i => ⟨(jp + 1, c, g, i), mem_names_of_valid hN
      (Or.inr ⟨by omega, hjm, hc, hg, hgG, i.2⟩)⟩, by
      intro i i' h
      simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and] at h
      exact Fin.ext h⟩
  have hsub : Finset.univ.map f ⊆
      (roomN cs r (jp + 1) c).filter (fun v : Nm cs r => v.1.2.2.1 = g) := by
    intro v hv
    rw [Finset.mem_map] at hv
    obtain ⟨i, -, rfl⟩ := hv
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this

/-- **The layout of names.** -/
noncomputable def nameLayout : Layout cs r (Nm cs r) where
  gr v := v.1.2.2.1
  ι := initN hN
  old := oldN cs r
  room := roomN cs r
  C := cexp (pE cs r)
  gr_pos v := by
    rcases valid_of_mem v.2 with ⟨-, -, h, -⟩ | ⟨-, -, -, h, -⟩ <;> omega
  ι_inj c c' h := by
    simp only [initN, Subtype.mk.injEq, Prod.mk.injEq, true_and] at h
    exact Fin.ext h
  gr_ι _ := rfl
  old_init v := by
    simp only [oldN, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases valid_of_mem v.2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, -⟩
      · refine ⟨⟨v.1.2.2.2, h4⟩, Subtype.ext ?_⟩
        simp only [initN]
        ext <;> simp [h1, h2, h3]
      · omega
    · rintro ⟨c, rfl⟩
      left; simp [initN]
  old_succ jp c _ _ _ := by
    ext v
    simp only [oldN, roomN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  room_disj jp c _ _ _ := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [oldN, roomN, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    omega
  old_next jp _ _ := by
    ext v
    simp only [oldN, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases valid_of_mem v.2 with ⟨h1, -⟩ | ⟨h1, -, h3, -⟩ <;> omega
  base_grade jp _ _ v hv := by
    simp only [oldN, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases valid_of_mem v.2 with ⟨-, -, h3, -⟩ | ⟨h1, -, -, -, h5, -⟩
    · rw [h3]; exact hN.G_pos jp
    · exact h5.trans (hN.G_mono _ _ (by omega))
  base_card jp h1 h2 g hg := base_card_le hN h1 h2 hg
  room_card jp c h1 h2 h3 g hg hgG := room_card_le hN h1 h2 h3 hg hgG
  old_final := by
    ext v
    simp only [oldN, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases valid_of_mem v.2 with ⟨h1, -⟩ | ⟨-, h2, -⟩ <;> omega

include hN in
/-- **A layout on `Fin n`** with `1 ≤ n ≤ nBound`. -/
theorem exists_layout : ∃ (n : ℕ) (_ : Layout cs r (Fin n)), 1 ≤ n ∧ n ≤ nBound cs r := by
  refine ⟨Fintype.card (Nm cs r), (nameLayout hN).map (Fintype.equivFin _), ?_, ?_⟩
  · have := Fintype.card_le_of_injective _ (nameLayout hN).ι_inj
    rw [Fintype.card_fin] at this
    exact hN.one_le_r.trans this
  · rw [Fintype.card_coe]
    exact card_names_le cs r

end Build

end CommunicationComplexity.SubpolyRank.Construct.Stages
