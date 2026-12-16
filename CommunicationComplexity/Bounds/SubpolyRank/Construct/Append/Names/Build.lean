import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Names.Count

/-!
# Building the local sets and the names of the appends (§4.4, §4.7)

Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), §4.4, lines
681–686 ("Append to `p_x` all entries of `α Y_{x,e,a,s,t}`. Each coordinate records the stage,
cycle, round, time, tensor order `s`, active subset `I`, column position, moment monomial and
external monomials. All anchors use the same coordinate names … A coordinate has grade equal to
the sum of its moment and external grades, between one and `b_a + D g₀ ≤ G`"), and the count of
§4.7, lines 846–856 (milestone-0 report, finding F47: the induction over the rounds).

The construction is a recursion on the round `e`:
* `locSeq 0 = base`, `locSeq (e + 1) = locSeq e ∪ nm_e(entries of round e + 1)`, where
  `nameFn S` names the entries with moments in `S` (`Ent`) by distinct variables of `room \ S` of
  the entry's grade (`Good`), chosen by choice when such a naming exists;
* the name of an appended entry `d = (e, κ, x)` of `NIdx` is `nameFn (locSeq e) (κ, x)` (`nmSeq`).

The invariant (`invariant`): for `e ≤ e_max`, `locSeq e ⊆ base ∪ room` and `locSeq e` has at most
`r^{(C + 6e) g}` variables of grade `g ≥ 1`. A naming of round `e + 1` exists
(`exists_good`): by `card_fiber_le` there are at most `r^{(C + 6e + 1) g} K ≤ r^{(C + 6e + 5) g}`
entries of grade `g` (`K ≤ r⁴`), every entry has grade in `[1, G]`, and `room \ locSeq e` has at
least `r^{(C + cK E) g} - r^{(C + 6e) g}` variables of grade `g ≤ G`; a graded injection then
exists (`exists_graded_injective`). The new set has at most
`r^{(C+6e) g} + r^{(C+6e+5) g} ≤ r^{(C + 6(e+1)) g}` variables of grade `g`.

`names_of_counts` collects `LocRel` and `NameRel` for `locSeq` and `nmSeq`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append.Names

open Heat Finset

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-! ### Graded injections -/

omit [Fintype τ] [DecidableEq τ] in
/-- If every grade `g` has at most as many elements of `A` as variables of `T`, there is an
injection of `A` into `T` preserving grades. -/
theorem exists_graded_injective {A : Type*} [Fintype A] (f : A → ℕ) (gr : τ → ℕ) (T : Finset τ)
    (h : ∀ g, (univ.filter fun a => f a = g).card ≤ (T.filter (gr · = g)).card) :
    ∃ φ : A → τ, Function.Injective φ ∧ ∀ a, φ a ∈ T ∧ gr (φ a) = f a := by
  classical
  have hne : ∀ g, Nonempty (↥(univ.filter fun a => f a = g) ↪ ↥(T.filter (gr · = g))) :=
    fun g => Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; exact h g)
  let emb := fun g => Classical.choice (hne g)
  have hmem : ∀ a, a ∈ univ.filter (fun a' => f a' = f a) := fun a => by simp
  have hspec : ∀ a, (emb (f a) ⟨a, hmem a⟩).1 ∈ T ∧ gr (emb (f a) ⟨a, hmem a⟩).1 = f a :=
    fun a => mem_filter.1 (emb (f a) ⟨a, hmem a⟩).2
  refine ⟨fun a => (emb (f a) ⟨a, hmem a⟩).1, fun a b hab => ?_, hspec⟩
  have hfab : f a = f b := by
    rw [← (hspec a).2, ← (hspec b).2]
    exact congrArg gr hab
  have key : ∀ g (hb : b ∈ univ.filter fun a' => f a' = g),
      (emb g ⟨b, hb⟩).1 = (emb (f b) ⟨b, hmem b⟩).1 := by
    intro g hb
    have hg : g = f b := ((mem_filter.1 hb).2).symm
    subst hg
    rfl
  have hb' : b ∈ univ.filter fun a' => f a' = f a := by simp [hfab]
  have hab' : (emb (f a) ⟨a, hmem a⟩).1 = (emb (f a) ⟨b, hb'⟩).1 := by
    rw [key (f a) hb']
    exact hab
  have := (emb (f a)).injective (Subtype.ext hab')
  exact congrArg Subtype.val this

/-! ### The construction -/

section Build

variable (gr : τ → ℕ) (base room : Finset τ) (E G r : ℕ)

/-- A naming of the entries of one round with moments in `S`: injective, by variables of `room`
not in `S`, each of the grade of its entry. -/
def Good (S : Finset τ) (f : Ent gr base E G r S → τ) : Prop :=
  Function.Injective f ∧ ∀ x, f x ∈ room ∧ f x ∉ S ∧ gr (f x) = agrade gr base E G r S x

/-- An entry mentions a variable (its moment has positive degree). Used only to give `nameFn` a
value when no naming exists, which never happens under the hypotheses of `invariant`. -/
theorem exists_var {S : Finset τ} (x : Ent gr base E G r S) : ∃ v : τ, x.2.1.1.1.1 v ≠ 0 := by
  have h := (mem_monSet' x.2.1.1.1.2).1
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := x.2.1.1.1.1) h.ne'
  exact ⟨v, hv⟩

open Classical in
/-- The names of the entries of one round with moments in `S`: a `Good` naming if one exists. -/
noncomputable def nameFn (S : Finset τ) : Ent gr base E G r S → τ :=
  if h : ∃ f, Good gr base room E G r S f then h.choose
  else fun x => (exists_var gr base E G r x).choose

/-- The local sets: `locSeq 0 = base` and `locSeq (e + 1)` adds the names of round `e + 1`. -/
noncomputable def locSeq : ℕ → Finset τ
  | 0 => base
  | e + 1 => locSeq e ∪ univ.image (nameFn gr base room E G r (locSeq e))

/-- The names of all appended entries: the entry `(e, κ, x)` is named by `nameFn` of round
`e + 1`. -/
noncomputable def nmSeq : NIdx gr base E G r (locSeq gr base room E G r) → τ :=
  fun d => nameFn gr base room E G r (locSeq gr base room E G r d.1) d.2

theorem nameFn_good {S : Finset τ} (h : ∃ f, Good gr base room E G r S f) :
    Good gr base room E G r S (nameFn gr base room E G r S) := by
  unfold nameFn
  rw [dite_eq_left h]
  exact h.choose_spec

theorem locSeq_zero : locSeq gr base room E G r 0 = base := rfl

theorem locSeq_succ (e : ℕ) :
    locSeq gr base room E G r (e + 1) =
      locSeq gr base room E G r e ∪ univ.image (nameFn gr base room E G r (locSeq gr base room E G r e)) :=
  rfl

theorem locSeq_mono : Monotone (locSeq gr base room E G r) :=
  monotone_nat_of_le_succ fun e => by
    rw [locSeq_succ]
    exact subset_union_left

theorem nameFn_mem_succ (e : ℕ) (x : Ent gr base E G r (locSeq gr base room E G r e)) :
    nameFn gr base room E G r (locSeq gr base room E G r e) x ∈ locSeq gr base room E G r (e + 1) := by
  rw [locSeq_succ]
  exact mem_union_right _ (mem_image_of_mem _ (mem_univ x))

end Build

/-! ### The count of one round -/

/-- `r^{c g} + r^{(c+1) g} r⁴ ≤ r^{(c+6) g}` for `r ≥ 2`, `g ≥ 1`. -/
theorem pow_step {r : ℝ} (hr : 2 ≤ r) (c g : ℕ) (hg : 1 ≤ g) :
    r ^ (c * g) + r ^ ((c + 1) * g) * r ^ 4 ≤ r ^ ((c + 6) * g) := by
  have hr1 : 1 ≤ r := by linarith
  have h1 : r ^ ((c + 1) * g) * r ^ 4 ≤ r ^ ((c + 5) * g) := by
    calc r ^ ((c + 1) * g) * r ^ 4 ≤ r ^ ((c + 1) * g) * r ^ (4 * g) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) (by positivity)
      _ = r ^ ((c + 5) * g) := by rw [← pow_add]; congr 1; ring
  have h2 : r ^ (c * g) ≤ r ^ ((c + 5) * g) := pow_le_pow_right₀ hr1 (by nlinarith)
  have h3 : r ^ ((c + 6) * g) = r ^ g * r ^ ((c + 5) * g) := by rw [← pow_add]; congr 1; ring
  have h4 : 2 ≤ r ^ g := hr.trans (le_self_pow₀ hr1 (by omega))
  have h5 : 0 ≤ r ^ ((c + 5) * g) := by positivity
  rw [h3]
  nlinarith

section Count

variable {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) {base room : Finset τ} {E G r : ℕ}

include hgr in
/-- **A naming of one round exists** when `S` has at most `r^{c g}` variables of grade `g`, the
base too, and the room has at least `r^{(c+6) g}` variables of each grade `1 ≤ g ≤ G`. -/
theorem exists_good (S : Finset τ) (c : ℕ) (hr : 2 ≤ (r : ℝ))
    (hK : ((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1) * 9 ^ (dD E + 1) ≤ (r : ℝ) ^ 3)
    (hS : ∀ g : ℕ, 1 ≤ g → ((S.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (c * g))
    (hB : ∀ g : ℕ, 1 ≤ g → ((base.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (c * g))
    (hroom : ∀ g : ℕ, 1 ≤ g → g ≤ G →
      (r : ℝ) ^ ((c + 6) * g) ≤ (room.filter (gr · = g)).card) :
    ∃ f, Good gr base room E G r S f := by
  obtain ⟨φ, hinj, hφ⟩ := exists_graded_injective (agrade gr base E G r S) gr (room \ S)
    fun g => by
      by_cases hg : 1 ≤ g ∧ g ≤ G
      · have hfib := card_fiber_le hgr base S E G r c hr hS hB g
        have hr0 : (0 : ℝ) ≤ r := by linarith
        have hK4 : ((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1) * 9 ^ (dD E + 1) * r ≤
            (r : ℝ) ^ 4 := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right hK hr0
        have hstep := pow_step hr c g hg.1
        have hsub : room.filter (gr · = g) ⊆ (room \ S).filter (gr · = g) ∪ S.filter (gr · = g) := by
          intro v hv
          rw [mem_filter] at hv
          by_cases hvS : v ∈ S
          · exact mem_union_right _ (mem_filter.2 ⟨hvS, hv.2⟩)
          · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hv.1, hvS⟩, hv.2⟩)
        have hcard : ((room.filter (gr · = g)).card : ℝ) ≤
            (((room \ S).filter (gr · = g)).card : ℝ) + ((S.filter (gr · = g)).card : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
        have hroom' := hroom g hg.1 hg.2
        have hSg := hS g hg.1
        have hpow : ((r : ℝ) ^ (c + 1)) ^ g = (r : ℝ) ^ ((c + 1) * g) := by rw [← pow_mul]
        rw [hpow] at hfib
        have : ((univ.filter fun x => agrade gr base E G r S x = g).card : ℝ) ≤
            (((room \ S).filter (gr · = g)).card : ℝ) := by
          have h6 : (r : ℝ) ^ ((c + 1) * g) *
              (((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1) * 9 ^ (dD E + 1) * r) ≤
              (r : ℝ) ^ ((c + 1) * g) * (r : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left hK4 (by positivity)
          linarith
        exact_mod_cast this
      · have : (univ.filter fun x => agrade gr base E G r S x = g) = ∅ := by
          refine filter_eq_empty_iff.2 fun x _ hx => hg ⟨?_, ?_⟩
          · rw [← hx]; exact one_le_agrade hgr base E G r S x
          · rw [← hx]; exact agrade_le gr base E G r S x
        rw [this, card_empty]
        exact Nat.zero_le _
  exact ⟨φ, hinj, fun x => ⟨(mem_sdiff.1 (hφ x).1).1, (mem_sdiff.1 (hφ x).1).2, (hφ x).2⟩⟩

include hgr in
/-- **The count grows by `6` per round**: adding a `Good` naming of a round to `S` keeps at most
`r^{(c+6) g}` variables of grade `g`. -/
theorem count_succ (S : Finset τ) (c : ℕ) (hr : 2 ≤ (r : ℝ))
    (hK : ((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1) * 9 ^ (dD E + 1) ≤ (r : ℝ) ^ 3)
    (hS : ∀ g : ℕ, 1 ≤ g → ((S.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (c * g))
    (hB : ∀ g : ℕ, 1 ≤ g → ((base.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (c * g))
    (f : Ent gr base E G r S → τ) (hf : Good gr base room E G r S f) (g : ℕ) (hg : 1 ≤ g) :
    (((S ∪ univ.image f).filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ ((c + 6) * g) := by
  have hfib := card_fiber_le hgr base S E G r c hr hS hB g
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hK4 : ((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1) * 9 ^ (dD E + 1) * r ≤ (r : ℝ) ^ 4 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hK hr0
  have hpow : ((r : ℝ) ^ (c + 1)) ^ g = (r : ℝ) ^ ((c + 1) * g) := by rw [← pow_mul]
  rw [hpow] at hfib
  have himg : ((univ.image f).filter (gr · = g)).card ≤
      (univ.filter fun x => agrade gr base E G r S x = g).card := by
    rw [filter_image]
    refine card_image_le.trans (le_of_eq ?_)
    congr 1
    exact filter_congr fun x _ => by rw [(hf.2 x).2.2]
  have hunion : (((S ∪ univ.image f).filter (gr · = g)).card : ℝ) ≤
      ((S.filter (gr · = g)).card : ℝ) + ((univ.filter fun x => agrade gr base E G r S x = g).card : ℝ) := by
    have h1 : ((S ∪ univ.image f).filter (gr · = g)).card ≤
        (S.filter (gr · = g)).card + ((univ.image f).filter (gr · = g)).card := by
      rw [filter_union]
      exact card_union_le _ _
    exact_mod_cast h1.trans (Nat.add_le_add_left himg _)
  have h6 : (r : ℝ) ^ ((c + 1) * g) *
      (((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1) * 9 ^ (dD E + 1) * r) ≤
      (r : ℝ) ^ ((c + 1) * g) * (r : ℝ) ^ 4 :=
    mul_le_mul_of_nonneg_left hK4 (by positivity)
  have hstep := pow_step hr c g hg
  have hSg := hS g hg
  linarith

end Count

/-! ### The invariant and the relations -/

section Main

variable {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) {base room : Finset τ} {E G r : ℕ}

include hgr in
/-- **The invariant of the rounds** (milestone-0 report F47): for `e ≤ e_max`, `locSeq e` has at
most `r^{(C + 6e) g}` variables of grade `g ≥ 1` and lies in `base ∪ room`, and for `e < e_max`
the names of round `e + 1` are a `Good` naming. -/
theorem invariant (C : ℕ) (hr : 2 ≤ (r : ℝ))
    (hK : ((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1) * 9 ^ (dD E + 1) ≤ (r : ℝ) ^ 3)
    (hbase : ∀ g : ℕ, 1 ≤ g → ((base.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (C * g))
    (hroom : ∀ g : ℕ, 1 ≤ g → g ≤ G →
      (r : ℝ) ^ ((C + cK E) * g) ≤ (room.filter (gr · = g)).card) :
    ∀ e, e ≤ pemax E →
      (∀ g : ℕ, 1 ≤ g → (((locSeq gr base room E G r e).filter (gr · = g)).card : ℝ) ≤
        (r : ℝ) ^ ((C + 6 * e) * g)) ∧
      locSeq gr base room E G r e ⊆ base ∪ room ∧
      (e < pemax E → Good gr base room E G r (locSeq gr base room E G r e)
        (nameFn gr base room E G r (locSeq gr base room E G r e))) := by
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hB : ∀ e g, 1 ≤ g → ((base.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ ((C + 6 * e) * g) :=
    fun e g hg => (hbase g hg).trans (pow_le_pow_right₀ hr1 (Nat.mul_le_mul_right _ (by omega)))
  have hgood : ∀ e, e < pemax E →
      (∀ g : ℕ, 1 ≤ g → (((locSeq gr base room E G r e).filter (gr · = g)).card : ℝ) ≤
        (r : ℝ) ^ ((C + 6 * e) * g)) →
      Good gr base room E G r (locSeq gr base room E G r e)
        (nameFn gr base room E G r (locSeq gr base room E G r e)) := by
    intro e he hS
    refine nameFn_good gr base room E G r
      (exists_good hgr _ (C + 6 * e) hr hK hS (hB e) fun g hg1 hgG => ?_)
    refine le_trans ?_ (hroom g hg1 hgG)
    refine pow_le_pow_right₀ hr1 (Nat.mul_le_mul_right _ ?_)
    unfold cK
    omega
  intro e
  induction e with
  | zero =>
    intro _
    have h0 : ∀ g : ℕ, 1 ≤ g → (((locSeq gr base room E G r 0).filter (gr · = g)).card : ℝ) ≤
        (r : ℝ) ^ ((C + 6 * 0) * g) := by
      intro g hg
      simpa [locSeq_zero] using hbase g hg
    refine ⟨h0, ?_, fun he => hgood 0 he h0⟩
    rw [locSeq_zero]
    exact subset_union_left
  | succ e ih =>
    intro he
    obtain ⟨hS, hsub, -⟩ := ih (by omega)
    have hg := hgood e (by omega) hS
    have hS' : ∀ g : ℕ, 1 ≤ g →
        (((locSeq gr base room E G r (e + 1)).filter (gr · = g)).card : ℝ) ≤
          (r : ℝ) ^ ((C + 6 * (e + 1)) * g) := by
      intro g hg1
      rw [locSeq_succ]
      have := count_succ hgr _ (C + 6 * e) hr hK hS (hB e) _ hg g hg1
      have he6 : C + 6 * e + 6 = C + 6 * (e + 1) := by ring
      rwa [he6] at this
    refine ⟨hS', ?_, fun he' => hgood (e + 1) he' hS'⟩
    rw [locSeq_succ]
    refine union_subset hsub ?_
    intro v hv
    obtain ⟨x, -, rfl⟩ := mem_image.1 hv
    exact mem_union_right _ (hg.2 x).1

include hgr in
/-- **The local sets and the names** (§4.4, lines 681–686; §4.7, lines 846–856): under the
counts of the base and the room, `locSeq` satisfies `LocRel` and `nmSeq` satisfies `NameRel`. -/
theorem names_of_counts (C : ℕ) (hr : 2 ≤ (r : ℝ))
    (hK : ((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1) * 9 ^ (dD E + 1) ≤ (r : ℝ) ^ 3)
    (hbase : ∀ g : ℕ, 1 ≤ g → ((base.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (C * g))
    (hroom : ∀ g : ℕ, 1 ≤ g → g ≤ G →
      (r : ℝ) ^ ((C + cK E) * g) ≤ (room.filter (gr · = g)).card) :
    LocRel E base room (locSeq gr base room E G r) ∧
      NameRel gr base room E G r (locSeq gr base room E G r) (nmSeq gr base room E G r) := by
  have hinv := invariant hgr C hr hK hbase hroom
  have hgood : ∀ e : Fin (pemax E), Good gr base room E G r (locSeq gr base room E G r e)
      (nameFn gr base room E G r (locSeq gr base room E G r e)) :=
    fun e => (hinv e e.2.le).2.2 e.2
  refine ⟨⟨locSeq_zero gr base room E G r,
    fun e _ => locSeq_mono gr base room E G r (Nat.le_succ e), (hinv _ le_rfl).2.1⟩, ?_,
    fun d => ⟨((hgood d.1).2 d.2).1, ((hgood d.1).2 d.2).2.1,
      nameFn_mem_succ gr base room E G r d.1 d.2, ((hgood d.1).2 d.2).2.2⟩⟩
  have hlt : ∀ (e e' : Fin (pemax E)) (x : Ent gr base E G r (locSeq gr base room E G r e))
      (x' : Ent gr base E G r (locSeq gr base room E G r e')), (e : ℕ) < e' →
      nameFn gr base room E G r (locSeq gr base room E G r e) x ≠
        nameFn gr base room E G r (locSeq gr base room E G r e') x' := by
    intro e e' x x' hee' heq
    have h1 := nameFn_mem_succ gr base room E G r e x
    have h2 : locSeq gr base room E G r (e + 1) ⊆ locSeq gr base room E G r e' :=
      locSeq_mono gr base room E G r (by omega)
    exact ((hgood e').2 x').2.1 (heq ▸ h2 h1)
  rintro ⟨e, x⟩ ⟨e', x'⟩ h
  have hee : e = e' := by
    rcases lt_trichotomy (e : ℕ) e' with hlt' | heq | hgt
    · exact absurd h (hlt e e' x x' hlt')
    · exact Fin.ext heq
    · exact absurd h.symm (hlt e' e x' x hgt)
  subst hee
  have := (hgood e).1 h
  subst this
  rfl

end Main

end CommunicationComplexity.SubpolyRank.Construct.Append.Names
