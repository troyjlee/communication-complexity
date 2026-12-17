import CommunicationComplexity.ArthurMerlin.Probes
import Mathlib.Algebra.Field.ZMod

/-!
# A quadratic system for the row promise

The flag chooses one of two certificates. A nonzero flag requires a selector
in every row with nonzero inner product against that row. With the flag zero,
every hit row must use at least one slot, and distinct rows cannot share a
slot. This is equivalent to the promise. The witnesses may be chosen privately.
-/

namespace CommunicationComplexity.ArthurMerlin.Rows

namespace Certificate

abbrev Bit := ZMod 2

/-- The wires represent a flag, a selector per data cell, and slot assignments. -/
abbrev Wire (m k : ℕ) :=
  Unit ⊕ (Fin m × Fin k) ⊕ (Fin m × Fin (m / 4))

variable {m k : ℕ}

def flag : Wire m k := .inl ()
def pick (i : Fin m) (j : Fin k) : Wire m k := .inr (.inl (i, j))
def slot (i : Fin m) (b : Fin (m / 4)) : Wire m k := .inr (.inr (i, b))

/-- These are the equations to be verified, prior to secret sharing. -/
structure Satisfies (u : Data m k) (a : Wire m k → Bit) : Prop where
  /-- The selector has the required inner product. -/
  row : ∀ i, (∑ j, if u i j then a (pick i j) else 0) = a flag
  /-- With the flag zero, a hit row occupies a slot. -/
  uses : ∀ i j, u i j = true → (∑ b, a (slot i b)) = 1 - a flag
  /-- Slot supports of distinct rows are disjoint. -/
  disjoint : ∀ i j b, i ≠ j → a (slot i b) * a (slot j b) = 0

private def active (u : Data m k) : Finset (Fin m) :=
  Finset.univ.filter fun i => hit u i = true

private theorem card_active (u : Data m k) : Fintype.card (active u) = count u := by
  rw [Fintype.card_coe]
  rfl

/-- Soundness for all wire assignments, including assignments with several
slots marked on a single row. -/
theorem Satisfies.promise_of {u : Data m k} {a : Wire m k → Bit} (h : Satisfies u a) :
    promise u := by
  by_cases hf : a flag = 0
  · right
    have has (i : active u) : ∃ b, a (slot i b) ≠ 0 := by
      have hi : hit u i = true := (Finset.mem_filter.mp i.property).2
      obtain ⟨j, hj⟩ := of_decide_eq_true hi
      have hb := h.uses i j hj
      by_contra! hn
      simp [hf, hn] at hb
    choose f hne using has
    have hinj : Function.Injective f := by
      intro i j he
      apply Subtype.ext
      by_contra hij
      have hz := h.disjoint i j (f i) hij
      exact (mul_ne_zero (hne i) (he.symm ▸ hne j)) hz
    have hc := Fintype.card_le_of_injective f hinj
    rw [card_active, Fintype.card_fin] at hc
    omega
  · left
    apply decide_eq_true
    intro i
    apply decide_eq_true
    by_contra! hn
    have hzero : ∀ j, u i j = false := fun j => by simpa using hn j
    exact hf (by simpa [hzero] using (h.row i).symm)

private theorem of_full {u : Data m k} (hu : full u = true) :
    ∃ a, Satisfies u a := by
  have hex (i : Fin m) : ∃ j, u i j = true :=
    of_decide_eq_true ((show ∀ i, hit u i = true from of_decide_eq_true hu) i)
  choose f hf using hex
  let a : Wire m k → Bit
    | .inl _ => 1
    | .inr (.inl p) => if p.2 = f p.1 then 1 else 0
    | .inr (.inr _) => 0
  refine ⟨a, ⟨fun i => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩⟩
  · rw [Finset.sum_eq_single (f i)]
    · simp [hf, a, pick, flag]
    · intro j _ hj
      simp [pick, a, hj]
    · simp
  · simp [a, slot, flag]
  · simp [a, slot]

private theorem of_sparse {u : Data m k} (hu : 4 * count u ≤ m) :
    ∃ a, Satisfies u a := by
  obtain ⟨e⟩ : Nonempty (active u ↪ Fin (m / 4)) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_active, Fintype.card_fin]; omega)
  let alloc := fun (i : Fin m) (b : Fin (m / 4)) =>
    if hi : i ∈ active u then (if e ⟨i, hi⟩ = b then (1 : Bit) else 0) else 0
  let a : Wire m k → Bit
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr p) => alloc p.1 p.2
  refine ⟨a, ⟨fun _ => ?_, fun i j hij => ?_, fun i j b hne => ?_⟩⟩
  · simp [pick, a, flag]
  · have hi : i ∈ active u :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (show ∃ j, u i j = true from ⟨j, hij⟩)⟩
    simp only [a, slot, alloc, dite_eq_left hi, flag, sub_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  · change alloc i b * alloc j b = 0
    by_cases hi : i ∈ active u
    · by_cases hj : j ∈ active u
      · by_cases hb : e ⟨i, hi⟩ = b
        · have hd : e ⟨j, hj⟩ ≠ b := fun eq =>
            hne (congrArg Subtype.val (e.injective (hb.trans eq.symm)))
          simp [alloc, hj, hd]
        · simp [alloc, hi, hb]
      · simp [alloc, hj]
    · simp [alloc, hi]

/-- Exact characterization of the promise by the quadratic system. -/
theorem promise_iff (u : Data m k) : promise u ↔ ∃ a, Satisfies u a := by
  constructor
  · exact fun hu => hu.elim of_full of_sparse
  · exact fun ⟨_, h⟩ => h.promise_of

/-- Use any satisfying assignment on the promise. Off the promise use zeros. -/
noncomputable def witness (u : Data m k) : Wire m k → Bit := by
  classical
  exact if h : promise u then Classical.choose ((promise_iff u).mp h) else fun _ => 0

theorem witness_spec {u : Data m k} (hu : promise u) : Satisfies u (witness u) := by
  classical
  unfold witness
  rw [dite_eq_left hu]
  exact Classical.choose_spec ((promise_iff u).mp hu)

end Certificate
end CommunicationComplexity.ArthurMerlin.Rows
