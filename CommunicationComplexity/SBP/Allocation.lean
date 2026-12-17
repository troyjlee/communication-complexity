import CommunicationComplexity.SBP.Counting
import CommunicationComplexity.ArthurMerlin.PromiseWitness

/-!
# A quadratic certificate for the approximate-counting promise

A nonzero flag selects distinct one-positions for `ℓ` requests. A zero flag
assigns distinct slots to all one-positions, with only `⌊ℓ/2⌋` slots.
The equations enforce disjoint supports, so assignments that mark several
positions per request also certify the appropriate inequality.
-/

namespace CommunicationComplexity.SBP.Counting.Allocation

abbrev Bit := ArthurMerlin.Rows.Certificate.Bit
abbrev Index (ℓ : ℕ) := Fin (ℓ ^ 2)
abbrev Wire (ℓ : ℕ) :=
  Unit ⊕ (Fin ℓ × Index ℓ) ⊕ (Index ℓ × Fin (ℓ / 2))

variable {ℓ : ℕ}

def flag : Wire ℓ := .inl ()
def pick (a : Fin ℓ) (i : Index ℓ) : Wire ℓ := .inr (.inl (a, i))
def slot (i : Index ℓ) (b : Fin (ℓ / 2)) : Wire ℓ := .inr (.inr (i, b))

/-- All equations are over the two-element field. -/
structure Valid (u : Bits (Index ℓ)) (w : Wire ℓ → Bit) : Prop where
  request : ∀ a, (∑ i, if u i then w (pick a i) else 0) = w flag
  separate : ∀ a b i, a ≠ b → w (pick a i) * w (pick b i) = 0
  assign : ∀ i, u i = true → (∑ b, w (slot i b)) = 1 - w flag
  disjoint : ∀ i j b, i ≠ j → w (slot i b) * w (slot j b) = 0

private def active (u : Bits (Index ℓ)) : Finset (Index ℓ) :=
  Finset.univ.filter fun i => u i = true

private theorem size (u : Bits (Index ℓ)) : Fintype.card (active u) = weight u :=
  Fintype.card_coe _

private theorem mem {u : Bits (Index ℓ)} {i : Index ℓ} : i ∈ active u ↔ u i = true := by
  simp [active]

theorem Valid.promised {u : Bits (Index ℓ)} {w : Wire ℓ → Bit} (h : Valid u w) :
    u ∈ (problem ℓ).domain := by
  by_cases hf : w flag = 0
  · right
    have hs (i : active u) : ∃ b, w (slot i b) ≠ 0 := by
      by_contra! hn
      have hx := h.assign i (mem.mp i.property)
      simp [hf, hn] at hx
    choose f hne using hs
    have hinj : Function.Injective f := by
      intro i j he
      apply Subtype.ext
      by_contra hij
      exact (mul_ne_zero (hne i) (he.symm ▸ hne j)) (h.disjoint i j (f i) hij)
    simpa only [size, Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  · left
    have hs (a : Fin ℓ) : ∃ i : active u, w (pick a i) ≠ 0 := by
      by_contra! hn
      apply hf
      rw [← h.request a]
      refine Finset.sum_eq_zero fun i _ => ?_
      split
      · rename_i hi
        exact hn ⟨i, mem.mpr hi⟩
      · rfl
    choose f hne using hs
    have hinj : Function.Injective f := by
      intro a b he
      by_contra hab
      exact (mul_ne_zero (hne a) (he.symm ▸ hne b)) (h.separate a b (f a) hab)
    simpa only [size, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

private theorem large {u : Bits (Index ℓ)} (hu : ℓ ≤ weight u) :
    ∃ w, Valid u w := by
  obtain ⟨e⟩ : Nonempty (Fin ℓ ↪ active u) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, size])
  let w : Wire ℓ → Bit
    | .inl _ => 1
    | .inr (.inl p) => if p.2 = (e p.1).val then 1 else 0
    | .inr (.inr _) => 0
  refine ⟨w, ⟨fun a => ?_, fun a b i hab => ?_, fun _ _ => ?_, fun _ _ _ _ => ?_⟩⟩
  · rw [Finset.sum_eq_single (e a).val]
    · simp [w, flag, pick, mem.mp (e a).property]
    · intro i _ hi
      simp [w, pick, hi]
    · simp
  · by_cases ha : i = (e a).val
    · have hb : i ≠ (e b).val := fun hb => hab (e.injective (Subtype.ext (ha.symm.trans hb)))
      simp [w, pick, hb]
    · simp [w, pick, ha]
  · simp [w, flag, slot]
  · simp [w, slot]

private theorem small {u : Bits (Index ℓ)} (hu : weight u ≤ ℓ / 2) :
    ∃ w, Valid u w := by
  obtain ⟨e⟩ : Nonempty (active u ↪ Fin (ℓ / 2)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [size, Fintype.card_fin])
  let f (i : Index ℓ) (b : Fin (ℓ / 2)) :=
    if hi : i ∈ active u then (if e ⟨i, hi⟩ = b then (1 : Bit) else 0) else 0
  let w : Wire ℓ → Bit
    | .inl _ => 0
    | .inr (.inl _) => 0
    | .inr (.inr p) => f p.1 p.2
  refine ⟨w, ⟨fun _ => ?_, fun _ _ _ _ => ?_, fun i hi => ?_, fun i j b hij => ?_⟩⟩
  · simp [w, flag, pick]
  · simp [w, pick]
  · simp only [w, slot, f, dite_eq_left (mem.mpr hi), flag, sub_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  · change f i b * f j b = 0
    by_cases hi : i ∈ active u
    · by_cases hj : j ∈ active u
      · by_cases hb : e ⟨i, hi⟩ = b
        · have hn : e ⟨j, hj⟩ ≠ b := fun h =>
            hij (congrArg Subtype.val (e.injective (hb.trans h.symm)))
          simp [f, hj, hn]
        · simp [f, hi, hb]
      · simp [f, hj]
    · simp [f, hi]

theorem valid_iff (u : Bits (Index ℓ)) :
    u ∈ (problem ℓ).domain ↔ ∃ w, Valid u w :=
  ⟨fun h => Or.elim h large small, fun ⟨_, h⟩ => h.promised⟩

noncomputable def assignment (u : Bits (Index ℓ)) : Wire ℓ → Bit := by
  classical
  exact if h : u ∈ (problem ℓ).domain then Classical.choose ((valid_iff u).mp h) else fun _ => 0

theorem assigned {u : Bits (Index ℓ)} (hu : u ∈ (problem ℓ).domain) :
    Valid u (assignment u) := by
  classical
  unfold assignment
  rw [dite_eq_left hu]
  exact Classical.choose_spec ((valid_iff u).mp hu)

end CommunicationComplexity.SBP.Counting.Allocation
