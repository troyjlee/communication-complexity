import CommunicationComplexity.Query.Certificate
import Mathlib.Data.Fintype.Prod

/-!
# Adversary lower bounds for decision trees

An adversary for `f : (ι → α) → Bool` is a predicate `P` on partial assignments such that
* (a) `P` holds for the empty assignment;
* (b) if `P ρ` and `i` is unassigned, then `P (ρ[i ↦ a])` for some answer `a`;
* (c) if `P ρ` and `ρ` is not total, then two total extensions of `ρ` have different values.

Every decision tree computing such an `f` has depth at least `|ι|`: by induction on the tree, a
tree that is correct on the total extensions of a partial assignment `ρ` with `P ρ` has depth at
least the number of variables `ρ` leaves unassigned (`card_unassigned_le_depth`). So
`queryComplexity f = |ι|` (`queryComplexity_eq_card`). This is the adversary framework of
`PARTITION_PLAN.md` §2.1 (Stage 2).

Property (c) follows from (b) and its special case for a single unassigned variable
(`IsAdversary.of_last`), which is how the adversaries below are built.

**`AND` composition** (§2.1). For an adversary `P` of `g : (κ → α) → Bool` on a nonempty set `κ`,
`andAdv g P` is an adversary of `blockAnd q g`, the `AND` of `q` copies of `g` on disjoint blocks
of variables: each block is either not total and satisfies `P`, or total with value `1`. So
`queryComplexity (blockAnd q g) = q |κ|` (`queryComplexity_blockAnd`).

## Main definitions

* `QueryAdv.unassigned ρ`: the variables left unassigned by `ρ`;
* `QueryAdv.IsAdversary f P`: properties (a)–(c);
* `QueryAdv.blockAnd q g`: `AND_q ∘ g^q`, and `QueryAdv.andAdv g P`, its adversary.

## Main results

* `QueryAdv.card_unassigned_le_depth`, `QueryAdv.queryComplexity_eq_card`;
* `QueryAdv.IsAdversary.of_last`: (c) from (b) and the case of one unassigned variable;
* `QueryAdv.isAdversary_andAdv`, `QueryAdv.queryComplexity_blockAnd`.
-/

namespace CommunicationComplexity.QueryAdv

open PartialAssignment Finset

universe u v w

variable {ι : Type u} {α : Type v}

/-! ### Partial assignments -/

/-- The variables left unassigned by the partial assignment `ρ`. -/
def unassigned [Fintype ι] (ρ : ι → Option α) : Finset ι :=
  univ.filter fun i => ρ i = none

@[simp] theorem mem_unassigned [Fintype ι] {ρ : ι → Option α} {i : ι} :
    i ∈ unassigned ρ ↔ ρ i = none := by
  simp [unassigned]

theorem unassigned_empty [Fintype ι] : unassigned (fun _ : ι => (none : Option α)) = univ := by
  ext i
  simp

theorem unassigned_update [Fintype ι] [DecidableEq ι] (ρ : ι → Option α) (i : ι) (a : α) :
    unassigned (Function.update ρ i (some a)) = (unassigned ρ).erase i := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

/-- An input consistent with `ρ[i ↦ a]`, for `i` unassigned in `ρ`, is consistent with `ρ`. -/
theorem consistent_of_update [DecidableEq ι] {ρ : ι → Option α} {i : ι} (hi : ρ i = none)
    {a : α} {z : ι → α} (hz : Consistent (Function.update ρ i (some a)) z) : Consistent ρ z := by
  intro j b hj
  have hji : j ≠ i := by
    rintro rfl
    rw [hi] at hj
    exact absurd hj (by simp)
  exact hz j b (by rw [Function.update_of_ne hji]; exact hj)

/-- An input consistent with `ρ[i ↦ a]` has value `a` at `i`. -/
theorem consistent_update_apply [DecidableEq ι] {ρ : ι → Option α} {i : ι} {a : α} {z : ι → α}
    (hz : Consistent (Function.update ρ i (some a)) z) : z i = a :=
  hz i a (by simp)

/-- An input consistent with `ρ` and with value `a` at `i` is consistent with `ρ[i ↦ a]`. -/
theorem consistent_update [DecidableEq ι] {ρ : ι → Option α} {i : ι} {a : α} {z : ι → α}
    (hz : Consistent ρ z) (hzi : z i = a) : Consistent (Function.update ρ i (some a)) z := by
  intro j b hj
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, Option.some.injEq] at hj
    rw [hzi, hj]
  · rw [Function.update_of_ne hji] at hj
    exact hz j b hj

/-- Fill the unassigned variables of `ρ` from `z`. -/
def fill (ρ : ι → Option α) (z : ι → α) : ι → α :=
  fun i => (ρ i).getD (z i)

theorem consistent_fill (ρ : ι → Option α) (z : ι → α) : Consistent ρ (fill ρ z) := by
  intro i a h
  simp [fill, h]

theorem fill_of_eq_none {ρ : ι → Option α} {i : ι} (h : ρ i = none) (z : ι → α) :
    fill ρ z i = z i := by
  simp [fill, h]

/-! ### The adversary framework -/

section Framework

/-- `P` is an **adversary** for `f` (`PARTITION_PLAN.md` §2.1): (a) it holds for the empty
assignment, (b) every unassigned variable has an answer that keeps it, and (c) a partial
assignment satisfying it with an unassigned variable has two total extensions with different
values. -/
structure IsAdversary [Fintype ι] [DecidableEq ι] (f : (ι → α) → Bool)
    (P : (ι → Option α) → Prop) : Prop where
  /-- (a) The empty assignment satisfies `P`. -/
  empty : P fun _ => none
  /-- (b) An unassigned variable can be answered keeping `P`. -/
  extend : ∀ ρ, P ρ → ∀ i, ρ i = none → ∃ a, P (Function.update ρ i (some a))
  /-- (c) A partial assignment satisfying `P` that is not total does not determine `f`. -/
  split : ∀ ρ, P ρ → (unassigned ρ).Nonempty →
    ∃ z z', Consistent ρ z ∧ Consistent ρ z' ∧ f z ≠ f z'

variable [Fintype ι] [DecidableEq ι] {f : (ι → α) → Bool} {P : (ι → Option α) → Prop}

/-- Property (c) follows from (b) and its case of exactly one unassigned variable: answer the
other unassigned variables by (b) first. -/
theorem IsAdversary.of_last (h0 : P fun _ => none)
    (hext : ∀ ρ, P ρ → ∀ i, ρ i = none → ∃ a, P (Function.update ρ i (some a)))
    (hlast : ∀ ρ, P ρ → (unassigned ρ).card = 1 →
      ∃ z z', Consistent ρ z ∧ Consistent ρ z' ∧ f z ≠ f z') :
    IsAdversary f P := by
  refine ⟨h0, hext, ?_⟩
  suffices h : ∀ n ρ, P ρ → (unassigned ρ).card = n + 1 →
      ∃ z z', Consistent ρ z ∧ Consistent ρ z' ∧ f z ≠ f z' by
    intro ρ hρ hne
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Finset.card_pos.2 hne).ne'
    exact h n ρ hρ hn
  intro n
  induction n with
  | zero => exact hlast
  | succ n ih =>
    intro ρ hρ hcard
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < (unassigned ρ).card)
    have hi' : ρ i = none := mem_unassigned.1 hi
    obtain ⟨a, ha⟩ := hext ρ hρ i hi'
    have hcard' : (unassigned (Function.update ρ i (some a))).card = n + 1 := by
      rw [unassigned_update, Finset.card_erase_of_mem hi, hcard]
      rfl
    obtain ⟨z, z', hz, hz', hne⟩ := ih _ ha hcard'
    exact ⟨z, z', consistent_of_update hi' hz, consistent_of_update hi' hz', hne⟩

variable [Fintype α]

/-- **The adversary bound**: a tree that is correct on every total extension of a partial
assignment `ρ` with `P ρ` has depth at least the number of variables unassigned by `ρ`. -/
theorem card_unassigned_le_depth (hP : IsAdversary f P) :
    ∀ (T : DTree ι α Bool) (ρ : ι → Option α), P ρ →
      (∀ z, Consistent ρ z → T.eval z = f z) → (unassigned ρ).card ≤ T.depth
  | .leaf o, ρ, hρ, hT => by
    by_contra h
    have hpos : 0 < (unassigned ρ).card := by
      rw [DTree.depth_leaf] at h
      omega
    obtain ⟨z, z', hz, hz', hne⟩ := hP.split ρ hρ (Finset.card_pos.1 hpos)
    exact hne ((hT z hz).symm.trans (hT z' hz'))
  | .query i next, ρ, hρ, hT => by
    cases hi : ρ i with
    | some a =>
      have hnext : ∀ z, Consistent ρ z → (next a).eval z = f z := by
        intro z hz
        rw [← hT z hz, DTree.eval_query, hz i a hi]
      exact (card_unassigned_le_depth hP (next a) ρ hρ hnext).trans
        (DTree.depth_next_lt i next a).le
    | none =>
      obtain ⟨a, ha⟩ := hP.extend ρ hρ i hi
      have hnext : ∀ z, Consistent (Function.update ρ i (some a)) z → (next a).eval z = f z := by
        intro z hz
        rw [← hT z (consistent_of_update hi hz), DTree.eval_query, consistent_update_apply hz]
      have h := card_unassigned_le_depth hP (next a) _ ha hnext
      have hmem : i ∈ unassigned ρ := mem_unassigned.2 hi
      rw [unassigned_update, ← Nat.succ_le_succ_iff, Nat.succ_eq_add_one,
        Finset.card_erase_add_one hmem] at h
      exact h.trans (Nat.succ_le_of_lt (DTree.depth_next_lt i next a))

/-- A function with an adversary has full query complexity: `P^dt(f) = |ι|`. -/
theorem queryComplexity_eq_card (hP : IsAdversary f P) : queryComplexity f = Fintype.card ι := by
  refine le_antisymm (queryComplexity_le_card f) ?_
  obtain ⟨T, hT, hc⟩ := hasDTree_queryComplexity f
  have h := card_unassigned_le_depth hP T (fun _ => none) hP.empty fun z _ => hc z
  rw [unassigned_empty, Finset.card_univ] at h
  exact h.trans hT

end Framework

/-! ### `AND` composition -/

section And

variable {κ : Type w} {q : ℕ}

/-- The block `b` of an assignment to the variables `Fin q × κ`. -/
def block {β : Type*} (ρ : Fin q × κ → β) (b : Fin q) : κ → β :=
  fun c => ρ (b, c)

/-- **`AND_q ∘ g^q`**: the value is `1` iff `g` has value `1` on every block. -/
def blockAnd (q : ℕ) (g : (κ → α) → Bool) (z : Fin q × κ → α) : Bool :=
  decide (∀ b : Fin q, g (fun c => z (b, c)) = true)

theorem blockAnd_eq_true_iff {g : (κ → α) → Bool} {z : Fin q × κ → α} :
    blockAnd q g z = true ↔ ∀ b, g (block z b) = true := by
  simp only [blockAnd, decide_eq_true_eq]
  rfl

theorem consistent_block {ρ : Fin q × κ → Option α} {z : Fin q × κ → α} (h : Consistent ρ z)
    (b : Fin q) : Consistent (block ρ b) (block z b) :=
  fun c a hc => h (b, c) a hc

variable [DecidableEq κ]

theorem block_update_self (ρ : Fin q × κ → Option α) (b : Fin q) (c : κ) (x : Option α) :
    block (Function.update ρ (b, c) x) b = Function.update (block ρ b) c x := by
  funext c'
  by_cases h : c' = c
  · subst h
    simp [block]
  · simp [block, h]

theorem block_update_of_ne (ρ : Fin q × κ → Option α) {b b' : Fin q} (h : b' ≠ b) (c : κ)
    (x : Option α) : block (Function.update ρ (b, c) x) b' = block ρ b' := by
  funext c'
  simp [block, h]

variable [Fintype κ]

omit [DecidableEq κ] in
theorem mem_unassigned_block {ρ : Fin q × κ → Option α} {b : Fin q} {c : κ} :
    c ∈ unassigned (block ρ b) ↔ (b, c) ∈ unassigned ρ := by
  simp [block]

/-- The adversary for `blockAnd q g` built from an adversary `Pg` for `g`: every block is either
not total and satisfies `Pg`, or total with value `1`. -/
def andAdv (g : (κ → α) → Bool) (Pg : (κ → Option α) → Prop) (ρ : Fin q × κ → Option α) :
    Prop :=
  ∀ b, ((unassigned (block ρ b)).Nonempty ∧ Pg (block ρ b)) ∨
    ∃ w, block ρ b = (fun c => some (w c)) ∧ g w = true

omit [DecidableEq κ] in
/-- A block with an unassigned variable is in the first case of `andAdv`. -/
theorem andAdv_block {g : (κ → α) → Bool} {Pg : (κ → Option α) → Prop}
    {ρ : Fin q × κ → Option α} (hρ : andAdv g Pg ρ) {b : Fin q} {c : κ} (hbc : ρ (b, c) = none) :
    (unassigned (block ρ b)).Nonempty ∧ Pg (block ρ b) := by
  rcases hρ b with h | ⟨w, hw, -⟩
  · exact h
  · have := congrFun hw c
    simp [block, hbc] at this

/-- **`AND` composition** of adversaries (`PARTITION_PLAN.md` §2.1). -/
theorem isAdversary_andAdv [Nonempty κ] {g : (κ → α) → Bool} {Pg : (κ → Option α) → Prop}
    (hP : IsAdversary g Pg) : IsAdversary (blockAnd q g) (andAdv g Pg) := by
  refine IsAdversary.of_last ?_ ?_ ?_
  · intro b
    left
    refine ⟨?_, hP.empty⟩
    change (unassigned fun _ : κ => (none : Option α)).Nonempty
    rw [unassigned_empty]
    exact univ_nonempty
  · rintro ρ hρ ⟨b, c⟩ hbc
    have hblock := andAdv_block hρ hbc
    by_cases hlast : ∃ c', c' ≠ c ∧ ρ (b, c') = none
    · obtain ⟨c', hc'c, hc'⟩ := hlast
      obtain ⟨a, ha⟩ := hP.extend _ hblock.2 c hbc
      refine ⟨a, fun b' => ?_⟩
      by_cases hb' : b' = b
      · subst hb'
        left
        rw [block_update_self]
        refine ⟨⟨c', ?_⟩, ha⟩
        rw [mem_unassigned, Function.update_of_ne hc'c]
        exact hc'
      · rw [block_update_of_ne _ hb']
        exact hρ b'
    · push Not at hlast
      obtain ⟨z, z', hz, hz', hne⟩ := hP.split _ hblock.2 hblock.1
      obtain ⟨v, hv, hgv⟩ : ∃ v, Consistent (block ρ b) v ∧ g v = true := by
        cases h : g z
        · refine ⟨z', hz', ?_⟩
          rw [h] at hne
          cases h' : g z' <;> simp_all
        · exact ⟨z, hz, h⟩
      refine ⟨v c, fun b' => ?_⟩
      by_cases hb' : b' = b
      · subst hb'
        right
        refine ⟨v, ?_, hgv⟩
        rw [block_update_self]
        funext c'
        by_cases hc' : c' = c
        · subst hc'
          simp
        · rw [Function.update_of_ne hc']
          obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (hlast c' hc')
          change ρ (b', c') = some (v c')
          rw [hx, hv c' x hx]
      · rw [block_update_of_ne _ hb']
        exact hρ b'
  · intro ρ hρ hcard
    obtain ⟨⟨b, c⟩, hbc⟩ := Finset.card_eq_one.1 hcard
    have hun : ∀ x, ρ x = none ↔ x = (b, c) := fun x => by
      rw [← mem_unassigned, hbc, mem_singleton]
    have hblock := andAdv_block hρ ((hun _).2 rfl)
    have htot : ∀ b', b' ≠ b → ∃ w, block ρ b' = (fun c => some (w c)) ∧ g w = true := by
      intro b' hb'
      rcases hρ b' with ⟨⟨c', hc'⟩, -⟩ | h
      · rw [mem_unassigned_block, mem_unassigned, hun] at hc'
        exact absurd (Prod.ext_iff.1 hc').1 hb'
      · exact h
    obtain ⟨z, z', hz, hz', hne⟩ := hP.split _ hblock.2 hblock.1
    have key : ∀ v, Consistent (block ρ b) v → blockAnd q g (fill ρ fun x => v x.2) = g v := by
      intro v hv
      have hb : block (fill ρ fun x => v x.2) b = v := by
        funext c'
        change (ρ (b, c')).getD (v c') = v c'
        cases h : ρ (b, c') with
        | none => rfl
        | some x => exact (hv c' x h).symm
      have hb' : ∀ b', b' ≠ b → g (block (fill ρ fun x => v x.2) b') = true := by
        intro b' hb'
        obtain ⟨w, hw, hgw⟩ := htot b' hb'
        have : block (fill ρ fun x => v x.2) b' = w := by
          funext c'
          change (ρ (b', c')).getD (v c') = w c'
          have := congrFun hw c'
          simp only [block] at this
          rw [this]
          rfl
        rw [this]
        exact hgw
      cases hgv : g v
      · rw [Bool.eq_false_iff]
        intro h
        have := blockAnd_eq_true_iff.1 h b
        rw [hb, hgv] at this
        exact Bool.false_ne_true this
      · refine blockAnd_eq_true_iff.2 fun b' => ?_
        by_cases hb'b : b' = b
        · subst hb'b
          rw [hb, hgv]
        · exact hb' b' hb'b
    refine ⟨fill ρ fun x => z x.2, fill ρ fun x => z' x.2, consistent_fill _ _,
      consistent_fill _ _, ?_⟩
    rw [key z hz, key z' hz']
    exact hne

/-- `P^dt(AND_q ∘ g^q) = q |κ|` when `g` has an adversary on a nonempty set `κ`. -/
theorem queryComplexity_blockAnd [Fintype α] [Nonempty κ] {g : (κ → α) → Bool}
    {Pg : (κ → Option α) → Prop} (hP : IsAdversary g Pg) :
    queryComplexity (blockAnd q g) = q * Fintype.card κ := by
  rw [queryComplexity_eq_card (isAdversary_andAdv hP), Fintype.card_prod, Fintype.card_fin]

end And

end CommunicationComplexity.QueryAdv
