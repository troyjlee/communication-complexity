import CommunicationComplexity.Query.DecisionTree

/-!
# Unambiguous certificates

A partial assignment `ρ : ι → Option α` fixes the variables `i` with `ρ i = some a`. An input
`z` is consistent with `ρ` if it agrees with `ρ` wherever `ρ` is defined. The width of `ρ` is the
number of variables it fixes.

Following Section 1.1 of Göös, Pitassi and Watson, *Deterministic Communication vs. Partition
Number*, a nondeterministic decision tree for `f` is a family of `1`-certificates: partial
assignments that force `f = 1`. It is unambiguous if each input is consistent with at most one of
them. Since the family must accept every `1`-input, each `1`-input is consistent with exactly one
certificate, so the certificates partition `f⁻¹(1)` into subcubes. `UP^dt(f)` is the least
possible maximum width. Here the accepting value `b` is a parameter, so `coUP^dt(f)` is
`unambCertWidth f false`.

## Main definitions

* `PartialAssignment.Consistent ρ z`, `PartialAssignment.support ρ`, `PartialAssignment.width ρ`;
* `IsUnambCerts f b C w`: `C` is an unambiguous family of `b`-certificates of width at most `w`;
* `HasUnambCerts f b w`, `unambCertWidth f b`: `UP^dt(f)` for `b = true`, `coUP^dt(f)` for
  `b = false`.

## Main results

* `hasUnambCerts_card`: the total assignments with value `b` form an unambiguous family of width
  `|ι|`, so `unambCertWidth f b ≤ |ι|`.
-/

namespace CommunicationComplexity

universe u v

variable {ι : Type u} {α : Type v}

namespace PartialAssignment

/-- `z` is consistent with the partial assignment `ρ`: it agrees with `ρ` wherever `ρ` is
defined. -/
def Consistent (ρ : ι → Option α) (z : ι → α) : Prop :=
  ∀ i a, ρ i = some a → z i = a

/-- The variables fixed by `ρ`. -/
def support [Fintype ι] (ρ : ι → Option α) : Finset ι :=
  Finset.univ.filter fun i => (ρ i).isSome

/-- The width of `ρ`: the number of variables it fixes. -/
def width [Fintype ι] (ρ : ι → Option α) : ℕ :=
  (support ρ).card

theorem width_le_card [Fintype ι] (ρ : ι → Option α) : width ρ ≤ Fintype.card ι :=
  Finset.card_filter_le _ _

/-- A total input `z`, viewed as a partial assignment, is consistent exactly with itself. -/
theorem consistent_some_iff {z z' : ι → α} : Consistent (fun i => some (z i)) z' ↔ z' = z := by
  constructor
  · intro h
    funext i
    exact h i (z i) rfl
  · rintro rfl i a h
    exact Option.some_injective _ h

end PartialAssignment

open PartialAssignment

/-- `C` is an unambiguous family of `b`-certificates for `f` of width at most `w`: every member
fixes at most `w` variables, every input consistent with a member has value `b`, and every input
with value `b` is consistent with exactly one member. -/
def IsUnambCerts [Fintype ι] (f : (ι → α) → Bool) (b : Bool) (C : Finset (ι → Option α))
    (w : ℕ) : Prop :=
  (∀ ρ ∈ C, width ρ ≤ w) ∧ (∀ ρ ∈ C, ∀ z, Consistent ρ z → f z = b) ∧
    ∀ z, f z = b → ∃! ρ, ρ ∈ C ∧ Consistent ρ z

theorem isUnambCerts_iff [Fintype ι] {f : (ι → α) → Bool} {b : Bool} {C : Finset (ι → Option α)}
    {w : ℕ} :
    IsUnambCerts f b C w ↔ (∀ ρ ∈ C, width ρ ≤ w) ∧ (∀ ρ ∈ C, ∀ z, Consistent ρ z → f z = b) ∧
      ∀ z, f z = b → ∃! ρ, ρ ∈ C ∧ Consistent ρ z :=
  Iff.rfl

/-- `f` has an unambiguous family of `b`-certificates of width at most `w`. -/
def HasUnambCerts [Fintype ι] (f : (ι → α) → Bool) (b : Bool) (w : ℕ) : Prop :=
  ∃ C : Finset (ι → Option α), IsUnambCerts f b C w

theorem HasUnambCerts.mono [Fintype ι] {f : (ι → α) → Bool} {b : Bool} {w w' : ℕ} (h : w ≤ w')
    (hw : HasUnambCerts f b w) : HasUnambCerts f b w' := by
  obtain ⟨C, hC, hs, hu⟩ := hw
  exact ⟨C, fun ρ hρ => (hC ρ hρ).trans h, hs, hu⟩

/-- The total assignments with value `b` are an unambiguous family of width `|ι|`. -/
theorem hasUnambCerts_card [Fintype ι] [Fintype α] (f : (ι → α) → Bool) (b : Bool) :
    HasUnambCerts f b (Fintype.card ι) := by
  classical
  refine ⟨(Finset.univ.filter fun z => f z = b).image fun z i => some (z i),
    fun ρ _ => width_le_card ρ, ?_, fun z hz => ⟨fun i => some (z i), ?_, ?_⟩⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ρ ⟨z, hz, rfl⟩ z' hz'
    rw [consistent_some_iff.1 hz']
    exact hz
  · exact ⟨Finset.mem_image.2 ⟨z, by simpa using hz, rfl⟩, consistent_some_iff.2 rfl⟩
  · rintro ρ ⟨hρ, hc⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    obtain ⟨z', -, rfl⟩ := hρ
    rw [consistent_some_iff.1 hc]

open Classical in
/-- The least width of an unambiguous family of `b`-certificates for `f`: `UP^dt(f)` for
`b = true` and `coUP^dt(f)` for `b = false`. Defined for finite `ι` and `α`. -/
noncomputable def unambCertWidth [Fintype ι] [Fintype α] (f : (ι → α) → Bool) (b : Bool) : ℕ :=
  Nat.find ⟨_, hasUnambCerts_card f b⟩

section unambCertWidth

variable [Fintype ι] [Fintype α] {f : (ι → α) → Bool} {b : Bool}

theorem hasUnambCerts_unambCertWidth (f : (ι → α) → Bool) (b : Bool) :
    HasUnambCerts f b (unambCertWidth f b) := by
  classical
  exact Nat.find_spec (⟨_, hasUnambCerts_card f b⟩ : ∃ w, HasUnambCerts f b w)

theorem unambCertWidth_le {w : ℕ} (h : HasUnambCerts f b w) : unambCertWidth f b ≤ w := by
  classical
  exact Nat.find_min' (⟨_, hasUnambCerts_card f b⟩ : ∃ w, HasUnambCerts f b w) h

theorem unambCertWidth_le_card (f : (ι → α) → Bool) (b : Bool) :
    unambCertWidth f b ≤ Fintype.card ι :=
  unambCertWidth_le (hasUnambCerts_card f b)

end unambCertWidth

end CommunicationComplexity
