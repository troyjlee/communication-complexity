import CommunicationComplexity.Query.Adversary
import CommunicationComplexity.Partition.Interfaces

/-!
# Query bounds for the pointer function (Theorem 5)

This file proves `pointerBounds : PointerBounds`: for `k ≥ 1` the pointer function
`pointerFn k` on `Σ^{k×k}` has `P^dt = k²` and `UP^dt ≤ 2k − 1` (Theorem 5 of Göös, Pitassi and
Watson, explicitly), following `PARTITION_PLAN.md` §2.1 (Stage 2).

## The adversary

`Ptr.ptrAdv ρ` says: there is a list `L` of *critical cells*, in distinct columns, such that
* the columns of `L` are exactly the full columns of `ρ`;
* `L[r]` has bit `0` and points to `L[r + 1]`, the last one having a null pointer (`ChainOK`);
* every other assigned cell is `(1, ⊥)`.

The list is the plan's `c_t, …, c₁` (newest first). The adversary answers `(1, ⊥)` unless the
queried cell is the last unassigned cell of its column; then it answers `(0, L.head?)` and the
cell becomes the new head. With one unassigned cell `(i, j)` left, the other `k − 1` columns are
full, so `L` has length `k − 1`. Answering `(0, ⊥)` gives value `0` (every column has a `0`);
answering `(1, L.head?)` (or `(1, (i, j))` if `L = []`, i.e. `k = 1`) gives value `1`: column `j`
is all ones, its only non-null pointer is at row `i`, and the walk from it visits `L`
(`ptrWalk_chain`), whose cells have bit `0` and whose columns are the `k − 1` others. So
`P^dt = k²` (`QueryAdv.queryComplexity_eq_card`).

## The certificates

`Ptr.AccWith M j i₀ c` is the check `PtrAccepts M j` with its witnesses `i₀` (the row of the first
non-null pointer of column `j`) and `c` (its target) explicit. For an accepted `M` the
certificate is `M` restricted to `readSet j M c`: column `j` and the cells reached in fewer than
`k − 1` steps from `c`, at most `k + (k − 1)` cells. The family `ptrCerts k` of all these
restrictions is sound (an input that agrees with `M` on `readSet j M c` passes the same check,
`accWith_of_agree`) and unambiguous: at most one column passes (`eq_of_accWith`), its first
pointer is unique (`target_eq_of_accWith`), and given these the read cells are determined by the
input.
-/

namespace CommunicationComplexity.Partition

namespace Ptr

open PartialAssignment QueryAdv Finset

variable {k : ℕ}

/-! ### Walks along chains -/

/-- The chain condition: the cell `L[r]` has bit `0` and points to `L[r + 1]`, with a null
pointer at the end of the list. -/
def ChainOK (ρ : Fin k × Fin k → Option (PtrSym k)) (L : List (Fin k × Fin k)) : Prop :=
  ∀ r d, L[r]? = some d → ρ d = some (false, L[r + 1]?)

/-- Following the pointers of an input consistent with a chain `L` walks along `L`. -/
theorem ptrWalk_chain {ρ : Fin k × Fin k → Option (PtrSym k)} {L : List (Fin k × Fin k)}
    (hL : ChainOK ρ L) {M : Fin k × Fin k → PtrSym k} (hM : Consistent ρ M) (x : Fin k × Fin k) :
    ∀ s, s < L.length → ptrWalk M (L.head?.getD x) s = L[s]?
  | 0, hs => by
    cases L with
    | nil => simp at hs
    | cons c L => rfl
  | s + 1, hs => by
    have ih := ptrWalk_chain hL hM x s (by omega)
    have hd : L[s]? = some L[s] := List.getElem?_eq_getElem (by omega)
    rw [ptrWalk, ih, hd, Option.bind_some, hM _ _ (hL s _ hd)]

/-- The columns of the cells of a list, as a set of `some`s. -/
theorem image_getElem?_map_snd (L : List (Fin k × Fin k)) :
    (range L.length).image (fun s => L[s]?.map Prod.snd) =
      (L.map Prod.snd).toFinset.image some := by
  ext x
  simp only [mem_image, mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨L[s].2, List.mem_map.2 ⟨L[s], List.getElem_mem hs, rfl⟩,
      by rw [List.getElem?_eq_getElem hs]; rfl⟩
  · rintro ⟨j', hj', rfl⟩
    obtain ⟨s, hs⟩ := List.mem_iff_getElem?.1 hj'
    rw [List.getElem?_map] at hs
    refine ⟨s, ?_, hs⟩
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hs
    simp at hs

/-! ### The adversary -/

/-- **The pointer adversary** (`PARTITION_PLAN.md` §2.1): a list `L` of critical cells in
distinct columns, which are exactly the full columns, forming a chain (`ChainOK`), with every
other assigned cell equal to `(1, ⊥)`. -/
def ptrAdv (ρ : Fin k × Fin k → Option (PtrSym k)) : Prop :=
  ∃ L : List (Fin k × Fin k), (L.map Prod.snd).Nodup ∧ ChainOK ρ L ∧
    (∀ j, (∀ i, ρ (i, j) ≠ none) ↔ j ∈ L.map Prod.snd) ∧
    ∀ d, d ∉ L → ∀ v, ρ d = some v → v = (true, none)

/-- (a) The empty assignment satisfies the adversary, with no critical cell. -/
theorem ptrAdv_empty : ptrAdv (fun _ : Fin k × Fin k => (none : Option (PtrSym k))) := by
  refine ⟨[], List.nodup_nil, fun r d h => by simp at h, fun j => ?_,
    fun d _ v h => by simp at h⟩
  simp only [List.map_nil, List.not_mem_nil, iff_false, not_forall, not_not]
  exact ⟨⟨0, j.pos⟩, trivial⟩

/-- (b) The adversary's answer: `(1, ⊥)`, unless the cell is the last unassigned one of its
column; then `(0, ·)` pointing to the previous critical cell. -/
theorem ptrAdv_extend {ρ : Fin k × Fin k → Option (PtrSym k)} (hρ : ptrAdv ρ)
    (d : Fin k × Fin k) (hd : ρ d = none) : ∃ a, ptrAdv (Function.update ρ d (some a)) := by
  obtain ⟨i, j⟩ := d
  obtain ⟨L, hnd, hch, hfull, hother⟩ := hρ
  have hjL : j ∉ L.map Prod.snd := fun hj => (hfull j).2 hj i hd
  have hdL : (i, j) ∉ L := fun h => hjL (List.mem_map.2 ⟨_, h, rfl⟩)
  have hchain : ∀ a, ChainOK (Function.update ρ (i, j) (some a)) L := by
    intro a r d hd'
    have hdL' : d ≠ (i, j) := fun h => hdL (h ▸ List.mem_of_getElem? hd')
    rw [Function.update_of_ne hdL']
    exact hch r d hd'
  have hcol : ∀ a j', j' ≠ j → ((∀ i', Function.update ρ (i, j) (some a) (i', j') ≠ none) ↔
      j' ∈ L.map Prod.snd) := by
    intro a j' hj'
    rw [← hfull j']
    refine forall_congr' fun i' => ?_
    rw [Function.update_of_ne (by simp [hj'])]
  by_cases hlast : ∃ i', i' ≠ i ∧ ρ (i', j) = none
  · obtain ⟨i', hi'i, hi'⟩ := hlast
    refine ⟨(true, none), L, hnd, hchain _, fun j' => ?_, fun d hd v hv => ?_⟩
    · by_cases hj' : j' = j
      · subst hj'
        simp only [hjL, iff_false, not_forall, not_not]
        exact ⟨i', by rw [Function.update_of_ne (by simp [hi'i])]; exact hi'⟩
      · exact hcol _ j' hj'
    · by_cases hdij : d = (i, j)
      · subst hdij
        simp only [Function.update_self, Option.some.injEq] at hv
        exact hv.symm
      · rw [Function.update_of_ne hdij] at hv
        exact hother d hd v hv
  · push Not at hlast
    refine ⟨(false, L.head?), (i, j) :: L, ?_, ?_, fun j' => ?_, fun d hd v hv => ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨hjL, hnd⟩
    · intro r d hd'
      cases r with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hd'
        subst hd'
        simp [List.head?_eq_getElem?]
      | succ r =>
        simp only [List.getElem?_cons_succ] at hd' ⊢
        exact hchain _ r d hd'
    · by_cases hj' : j' = j
      · subst hj'
        simp only [List.map_cons, List.mem_cons, true_or, iff_true]
        intro i''
        by_cases hi'' : i'' = i
        · subst hi''
          simp
        · rw [Function.update_of_ne (by simp [hi''])]
          exact hlast i'' hi''
      · simp only [List.map_cons, List.mem_cons, hj', false_or]
        exact hcol _ j' hj'
    · simp only [List.mem_cons, not_or] at hd
      rw [Function.update_of_ne hd.1] at hv
      exact hother d hd.2 v hv

/-- (c) for one unassigned cell: answering `(0, ⊥)` gives value `0`, answering `(1, ·)` with a
pointer to the newest critical cell gives value `1`. -/
theorem ptrAdv_last {ρ : Fin k × Fin k → Option (PtrSym k)} (hρ : ptrAdv ρ)
    (hcard : (unassigned ρ).card = 1) :
    ∃ z z', Consistent ρ z ∧ Consistent ρ z' ∧ pointerFn k z ≠ pointerFn k z' := by
  obtain ⟨L, hnd, hch, hfull, hother⟩ := hρ
  obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_eq_one.1 hcard
  have hun : ∀ x, ρ x = none ↔ x = (i, j) := fun x => by
    rw [← mem_unassigned, hij, mem_singleton]
  have hjL : j ∉ L.map Prod.snd := fun hj => (hfull j).2 hj i ((hun _).2 rfl)
  have hcols : ∀ j', j' ≠ j → j' ∈ L.map Prod.snd := fun j' hj' =>
    (hfull j').1 fun i' h => hj' (Prod.ext_iff.1 ((hun _).1 h)).2
  have hset : (L.map Prod.snd).toFinset = univ.erase j := by
    ext j'
    simp only [List.mem_toFinset, mem_erase, mem_univ, and_true]
    exact ⟨fun h hj => hjL (hj ▸ h), hcols j'⟩
  have hlen : L.length = k - 1 := by
    rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup hnd, hset,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  -- The cells of column `j` other than `(i, j)` are `(1, ⊥)`.
  have hcolj : ∀ (a : PtrSym k) i', i' ≠ i → fill ρ (fun _ => a) (i', j) = (true, none) := by
    intro a i' hi'
    have hne : ρ (i', j) ≠ none := fun h => hi' (Prod.ext_iff.1 ((hun _).1 h)).1
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
    have hnot : (i', j) ∉ L := fun h => hjL (List.mem_map.2 ⟨_, h, rfl⟩)
    rw [consistent_fill ρ _ _ _ hv]
    exact hother _ hnot v hv
  have hfill : ∀ a : PtrSym k, fill ρ (fun _ => a) (i, j) = a := fun a =>
    fill_of_eq_none ((hun _).2 rfl) _
  refine ⟨fill ρ fun _ => (false, none), fill ρ fun _ => (true, some (L.head?.getD (i, j))),
    consistent_fill _ _, consistent_fill _ _, ?_⟩
  have h0 : pointerFn k (fill ρ fun _ => (false, none)) = false := by
    rw [Bool.eq_false_iff, Ne, pointerFn_eq_true_iff]
    rintro ⟨j', hbits, -⟩
    by_cases hj' : j' = j
    · subst hj'
      have := hbits i
      rw [hfill] at this
      exact Bool.false_ne_true this
    · obtain ⟨d, hdL, hdj⟩ := List.mem_map.1 (hcols j' hj')
      obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 hdL
      have := hbits d.1
      rw [show (d.1, j') = d from Prod.ext rfl hdj.symm,
        consistent_fill ρ _ d _ (hch r d hr)] at this
      exact Bool.false_ne_true this
  have h1 : pointerFn k (fill ρ fun _ => (true, some (L.head?.getD (i, j)))) = true := by
    have hwalk := ptrWalk_chain hch
      (consistent_fill ρ fun _ => (true, some (L.head?.getD (i, j)))) (i, j)
    rw [pointerFn_eq_true_iff]
    refine ⟨j, fun i' => ?_, i, L.head?.getD (i, j), by rw [hfill], fun i' hi' => ?_,
      fun s hs => ?_, ?_⟩
    · by_cases hi' : i' = i
      · subst hi'
        rw [hfill]
      · rw [hcolj _ i' hi']
    · rw [hcolj _ i' (ne_of_lt hi')]
    · rw [← hlen] at hs
      have hd : L[s]? = some L[s] := List.getElem?_eq_getElem hs
      refine ⟨L[s], by rw [hwalk s hs, hd], ?_⟩
      rw [consistent_fill ρ _ _ _ (hch s _ hd)]
    · rw [← hset, ← image_getElem?_map_snd, hlen]
      refine image_congr fun s hs => ?_
      rw [hwalk s (by rw [hlen]; exact mem_range.1 hs)]
  rw [h0, h1]
  exact Bool.false_ne_true

/-- The pointer adversary satisfies (a)–(c). -/
theorem isAdversary_ptrAdv (k : ℕ) : IsAdversary (pointerFn k) (ptrAdv (k := k)) :=
  IsAdversary.of_last ptrAdv_empty (fun _ hρ d hd => ptrAdv_extend hρ d hd)
    (fun _ hρ hc => ptrAdv_last hρ hc)

/-- `P^dt(pointerFn k) = k²`, for every `k` (including `k = 0` and `k = 1`). -/
theorem queryComplexity_pointerFn (k : ℕ) : queryComplexity (pointerFn k) = k ^ 2 := by
  rw [queryComplexity_eq_card (isAdversary_ptrAdv k), Fintype.card_prod, Fintype.card_fin, sq]

/-! ### The certificates -/

/-- The check `PtrAccepts M j` with the row `i₀` of the first non-null pointer of column `j` and
its target `c` explicit. -/
def AccWith (M : Fin k × Fin k → PtrSym k) (j i₀ : Fin k) (c : Fin k × Fin k) : Prop :=
  (∀ i, (M (i, j)).1 = true) ∧ (M (i₀, j)).2 = some c ∧ (∀ i, i < i₀ → (M (i, j)).2 = none) ∧
    (∀ s, s < k - 1 → ∃ d, ptrWalk M c s = some d ∧ (M d).1 = false) ∧
    (range (k - 1)).image (fun s => (ptrWalk M c s).map Prod.snd) = (univ.erase j).image some

theorem ptrAccepts_iff_exists_accWith {M : Fin k × Fin k → PtrSym k} {j : Fin k} :
    PtrAccepts M j ↔ ∃ i₀ c, AccWith M j i₀ c := by
  unfold PtrAccepts AccWith
  constructor
  · rintro ⟨h1, i₀, c, h2, h3, h4, h5⟩
    exact ⟨i₀, c, h1, h2, h3, h4, h5⟩
  · rintro ⟨i₀, c, h1, h2, h3, h4, h5⟩
    exact ⟨h1, i₀, c, h2, h3, h4, h5⟩

theorem pointerFn_eq_true_iff_accWith {M : Fin k × Fin k → PtrSym k} :
    pointerFn k M = true ↔ ∃ j i₀ c, AccWith M j i₀ c := by
  unfold pointerFn
  rw [decide_eq_true_iff]
  simp only [ptrAccepts_iff_exists_accWith]

/-- **At most one column passes**: the walk from an accepting column `j` meets every other
column at a cell of bit `0`, so no other column is all ones. -/
theorem eq_of_accWith {M : Fin k × Fin k → PtrSym k} {j j' i₀ i₀' : Fin k}
    {c c' : Fin k × Fin k} (h : AccWith M j i₀ c) (h' : AccWith M j' i₀' c') : j = j' := by
  by_contra hne
  have hmem : some j' ∈ (univ.erase j).image some :=
    mem_image.2 ⟨j', mem_erase.2 ⟨Ne.symm hne, mem_univ _⟩, rfl⟩
  rw [← h.2.2.2.2] at hmem
  obtain ⟨s, hs, hsj⟩ := mem_image.1 hmem
  obtain ⟨d, hd, hd1⟩ := h.2.2.2.1 s (mem_range.1 hs)
  rw [hd, Option.map_some] at hsj
  have hdj : d.2 = j' := Option.some_injective _ hsj
  have := h'.1 d.1
  rw [show (d.1, j') = d from Prod.ext rfl hdj.symm, hd1] at this
  exact Bool.false_ne_true this

/-- The first non-null pointer of a column is unique. -/
theorem target_eq_of_accWith {M : Fin k × Fin k → PtrSym k} {j i₀ i₀' : Fin k}
    {c c' : Fin k × Fin k} (h : AccWith M j i₀ c) (h' : AccWith M j i₀' c') : c = c' := by
  have key : i₀ = i₀' := by
    rcases lt_trichotomy i₀ i₀' with hlt | heq | hgt
    · have := h'.2.2.1 i₀ hlt
      rw [h.2.1] at this
      exact absurd this (by simp)
    · exact heq
    · have := h.2.2.1 i₀' hgt
      rw [h'.2.1] at this
      exact absurd this (by simp)
  subst key
  exact Option.some_injective _ (h.2.1.symm.trans h'.2.1)

/-- The cells read by the check for column `j` with first pointer target `c`: column `j` and the
cells reached in fewer than `k − 1` steps from `c`. -/
def readSet (j : Fin k) (M : Fin k × Fin k → PtrSym k) (c : Fin k × Fin k) :
    Finset (Fin k × Fin k) :=
  univ.image (fun i => (i, j)) ∪ (range (k - 1)).biUnion fun s => (ptrWalk M c s).toFinset

theorem mem_readSet {j : Fin k} {M : Fin k × Fin k → PtrSym k} {c d : Fin k × Fin k} :
    d ∈ readSet j M c ↔ d.2 = j ∨ ∃ s, s < k - 1 ∧ ptrWalk M c s = some d := by
  simp only [readSet, mem_union, mem_image, mem_univ, true_and, mem_biUnion, mem_range,
    Option.mem_toFinset, Option.mem_def]
  constructor
  · rintro (⟨i, rfl⟩ | h)
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨d.1, Prod.ext rfl h.symm⟩
    · exact Or.inr h

theorem card_readSet_le (j : Fin k) (M : Fin k × Fin k → PtrSym k) (c : Fin k × Fin k) :
    (readSet j M c).card ≤ k + (k - 1) := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  · refine card_biUnion_le.trans ?_
    calc ∑ s ∈ range (k - 1), (ptrWalk M c s).toFinset.card
        ≤ ∑ _s ∈ range (k - 1), 1 := sum_le_sum fun s _ => by
          rw [Option.card_toFinset]
          cases ptrWalk M c s <;> simp
      _ = k - 1 := by simp

/-- Following pointers only reads the cells on the walk. -/
theorem ptrWalk_congr {M M' : Fin k × Fin k → PtrSym k} {c : Fin k × Fin k} {n : ℕ}
    (h : ∀ s, s < n → ∀ d, ptrWalk M c s = some d → M' d = M d) :
    ∀ s, s ≤ n → ptrWalk M' c s = ptrWalk M c s
  | 0, _ => rfl
  | s + 1, hs => by
    rw [ptrWalk, ptrWalk, ptrWalk_congr h s (by omega)]
    cases hw : ptrWalk M c s with
    | none => rfl
    | some d => simp [h s (by omega) d hw]

/-- **Soundness**: an input that agrees with `M` on the cells read by an accepting check passes
the same check, and reads the same cells. -/
theorem accWith_of_agree {M M' : Fin k × Fin k → PtrSym k} {j i₀ : Fin k} {c : Fin k × Fin k}
    (hacc : AccWith M j i₀ c) (hagree : ∀ d ∈ readSet j M c, M' d = M d) :
    AccWith M' j i₀ c ∧ readSet j M' c = readSet j M c := by
  have hwalk : ∀ s, s < k - 1 → ptrWalk M' c s = ptrWalk M c s := fun s hs =>
    ptrWalk_congr (n := k - 1) (fun s hs d hd => hagree d (mem_readSet.2 (Or.inr ⟨s, hs, hd⟩)))
      s hs.le
  have hcol : ∀ i, M' (i, j) = M (i, j) := fun i => hagree _ (mem_readSet.2 (Or.inl rfl))
  obtain ⟨h1, h2, h3, h4, h5⟩ := hacc
  refine ⟨⟨fun i => by rw [hcol]; exact h1 i, by rw [hcol]; exact h2,
    fun i hi => by rw [hcol]; exact h3 i hi, fun s hs => ?_, ?_⟩, ?_⟩
  · obtain ⟨d, hd, hd1⟩ := h4 s hs
    refine ⟨d, by rw [hwalk s hs]; exact hd, ?_⟩
    rw [hagree d (mem_readSet.2 (Or.inr ⟨s, hs, hd⟩))]
    exact hd1
  · rw [← h5]
    refine image_congr fun s hs => ?_
    rw [hwalk s (mem_range.1 hs)]
  · unfold readSet
    congr 1
    refine biUnion_congr rfl fun s hs => ?_
    rw [hwalk s (mem_range.1 hs)]

theorem width_restrictTo {ι β : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (z : ι → β) : width (restrictTo S z) = S.card := by
  unfold width
  congr 1
  ext i
  simp [support, restrictTo_apply]

theorem consistent_restrictTo {ι β : Type*} [DecidableEq ι] (S : Finset ι) (z : ι → β) :
    Consistent (restrictTo S z) z := by
  intro i a h
  rw [restrictTo_apply] at h
  split_ifs at h
  exact Option.some_injective _ h

open Classical in
/-- **The `1`-certificates of the pointer function**: the restrictions of the accepted inputs to
the cells their check reads. -/
noncomputable def ptrCerts (k : ℕ) : Finset (Fin k × Fin k → Option (PtrSym k)) :=
  univ.filter fun ρ => ∃ M j i₀ c, AccWith M j i₀ c ∧ ρ = restrictTo (readSet j M c) M

theorem mem_ptrCerts {ρ : Fin k × Fin k → Option (PtrSym k)} :
    ρ ∈ ptrCerts k ↔ ∃ M j i₀ c, AccWith M j i₀ c ∧ ρ = restrictTo (readSet j M c) M := by
  simp [ptrCerts]

/-- A certificate consistent with `M` is the restriction of `M` to the cells its own accepting
check reads. -/
theorem eq_restrictTo_of_mem_ptrCerts {ρ : Fin k × Fin k → Option (PtrSym k)}
    (hρ : ρ ∈ ptrCerts k) {M : Fin k × Fin k → PtrSym k} (hM : Consistent ρ M) :
    ∃ j i₀ c, AccWith M j i₀ c ∧ ρ = restrictTo (readSet j M c) M := by
  obtain ⟨M', j, i₀, c, hacc, rfl⟩ := mem_ptrCerts.1 hρ
  have hagree : ∀ d ∈ readSet j M' c, M d = M' d := fun d hd =>
    hM d (M' d) (by simp [restrictTo_apply, hd])
  obtain ⟨hacc', hset⟩ := accWith_of_agree hacc hagree
  refine ⟨j, i₀, c, hacc', ?_⟩
  rw [hset]
  funext d
  simp only [restrictTo_apply]
  split_ifs with hd
  · rw [hagree d hd]
  · rfl

/-- The pointer certificates are an unambiguous family of `1`-certificates of width
`k + (k − 1)`. -/
theorem isUnambCerts_ptrCerts (k : ℕ) :
    IsUnambCerts (pointerFn k) true (ptrCerts k) (k + (k - 1)) := by
  refine ⟨fun ρ hρ => ?_, fun ρ hρ M hM => ?_, fun M hM => ?_⟩
  · obtain ⟨M, j, i₀, c, -, rfl⟩ := mem_ptrCerts.1 hρ
    rw [width_restrictTo]
    exact card_readSet_le j M c
  · obtain ⟨j, i₀, c, hacc, -⟩ := eq_restrictTo_of_mem_ptrCerts hρ hM
    exact pointerFn_eq_true_iff_accWith.2 ⟨j, i₀, c, hacc⟩
  · obtain ⟨j, i₀, c, hacc⟩ := pointerFn_eq_true_iff_accWith.1 hM
    refine ⟨restrictTo (readSet j M c) M,
      ⟨mem_ptrCerts.2 ⟨M, j, i₀, c, hacc, rfl⟩, consistent_restrictTo _ _⟩, ?_⟩
    rintro ρ ⟨hρ, hρM⟩
    obtain ⟨j', i₀', c', hacc', rfl⟩ := eq_restrictTo_of_mem_ptrCerts hρ hρM
    obtain rfl := eq_of_accWith hacc hacc'
    obtain rfl := target_eq_of_accWith hacc hacc'
    rfl

/-- `UP^dt(pointerFn k) ≤ k + (k − 1)`. -/
theorem unambCertWidth_pointerFn_le (k : ℕ) :
    unambCertWidth (pointerFn k) true ≤ k + (k - 1) :=
  unambCertWidth_le ⟨ptrCerts k, isUnambCerts_ptrCerts k⟩

end Ptr

open Ptr

/-- **Theorem 5, explicitly**: `P^dt(pointerFn k) = k²` and `UP^dt(pointerFn k) ≤ 2k − 1` for
`k ≥ 1`. -/
theorem pointerBounds : PointerBounds := fun k hk =>
  ⟨queryComplexity_pointerFn k, (unambCertWidth_pointerFn_le k).trans (by omega)⟩

end CommunicationComplexity.Partition
