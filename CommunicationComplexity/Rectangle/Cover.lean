import CommunicationComplexity.Rectangle.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rectangle covers and cover numbers

A `b`-cover of `P` is a family of `b`-monochromatic rectangles whose union contains every valid
input with value `b`. Covers may overlap. `HasCover P b k` says that a cover by `k` rectangles
exists. For finite input types, `coverNumber P b` (the paper's `C_b`) is the least such `k`. It
is defined only after `exists_hasCover` shows that some cover exists.

## Main results

* `IsCover.hasCover`: a cover indexed by any finite type of size at most `k` gives a cover by
  exactly `k` rectangles (pad with empty rectangles);
* `HasCover.mono`, `HasCover.of_reduction`, `hasCover_swap_iff`, `hasCover_zero_iff`;
* `hasCover_iff_coverNumber_le`: `HasCover P b k ↔ C_b(P) ≤ k`.
-/

namespace CommunicationComplexity

variable {X Y X' Y' : Type*}

/-- `R` is a `b`-cover of `P`: each `R i` is a `b`-monochromatic rectangle, and every valid
input with value `b` lies in some `R i`. -/
structure IsCover (P : Problem X Y) (b : Bool) {ι : Type*} (R : ι → Set X × Set Y) : Prop where
  /-- Every rectangle is `b`-monochromatic. -/
  mono : ∀ i, IsMonoRect P b (R i).1 (R i).2
  /-- Every valid `b`-input is covered. -/
  covers : ∀ x y, (x, y) ∈ P.domain → P.value x y = b → ∃ i, x ∈ (R i).1 ∧ y ∈ (R i).2

/-- `P` has a `b`-cover by `k` rectangles. -/
def HasCover (P : Problem X Y) (b : Bool) (k : ℕ) : Prop :=
  ∃ R : Fin k → Set X × Set Y, IsCover P b R

variable {P : Problem X Y} {b : Bool}

/-- A cover indexed by a finite type with at most `k` elements gives a cover by `k` rectangles:
reindex into `Fin k` and fill the unused indices with empty rectangles. -/
theorem IsCover.hasCover {ι : Type*} [Fintype ι] {R : ι → Set X × Set Y} (h : IsCover P b R)
    {k : ℕ} (hk : Fintype.card ι ≤ k) : HasCover P b k := by
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  classical
  refine ⟨Function.extend e R fun _ => (∅, ∅), ⟨fun j => ?_, fun x y hv hb => ?_⟩⟩
  · by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact h.mono i
    · rw [Function.extend_apply' _ _ _ hj]
      exact IsMonoRect.empty_left P b ∅
  · obtain ⟨i, hx, hy⟩ := h.covers x y hv hb
    exact ⟨e i, by rw [e.injective.extend_apply]; exact ⟨hx, hy⟩⟩

theorem HasCover.mono {k k' : ℕ} (h : k ≤ k') (hk : HasCover P b k) : HasCover P b k' := by
  obtain ⟨R, hR⟩ := hk
  exact hR.hasCover (by simpa using h)

/-- Covers pull back along local reductions. -/
theorem HasCover.of_reduction {Q : Problem X' Y'} (r : P.Reduction Q) {k : ℕ}
    (h : HasCover Q b k) : HasCover P b k := by
  obtain ⟨R, hR⟩ := h
  refine ⟨fun i => (r.mapA ⁻¹' (R i).1, r.mapB ⁻¹' (R i).2), ⟨fun i => (hR.mono i).comap r, ?_⟩⟩
  intro x y hv hb
  exact hR.covers _ _ (r.valid x y hv) ((r.value_eq x y hv).trans hb)

theorem hasCover_swap_iff {k : ℕ} : HasCover P.swap b k ↔ HasCover P b k := by
  constructor <;> rintro ⟨R, hR⟩
  · refine ⟨fun i => ((R i).2, (R i).1), ⟨fun i => IsMonoRect.swap_iff.1 (hR.mono i), ?_⟩⟩
    intro x y hv hb
    obtain ⟨i, hy, hx⟩ := hR.covers y x hv hb
    exact ⟨i, hx, hy⟩
  · refine ⟨fun i => ((R i).2, (R i).1), ⟨fun i => IsMonoRect.swap_iff.2 (hR.mono i), ?_⟩⟩
    intro y x hv hb
    obtain ⟨i, hx, hy⟩ := hR.covers x y hv hb
    exact ⟨i, hy, hx⟩

theorem hasCover_compl_iff {k : ℕ} : HasCover P.compl b k ↔ HasCover P (!b) k := by
  constructor <;> rintro ⟨R, hR⟩
  · refine ⟨R, ⟨fun i => IsMonoRect.compl_iff.1 (hR.mono i), fun x y hv hb => ?_⟩⟩
    exact hR.covers x y hv (by simp [hb])
  · refine ⟨R, ⟨fun i => IsMonoRect.compl_iff.2 (hR.mono i), fun x y hv hb => ?_⟩⟩
    exact hR.covers x y hv (by simpa using congrArg (!·) hb)

/-- A cover by zero rectangles exists iff no valid input has value `b`. -/
theorem hasCover_zero_iff :
    HasCover P b 0 ↔ ∀ x y, (x, y) ∈ P.domain → P.value x y ≠ b := by
  constructor
  · rintro ⟨R, hR⟩ x y hv hb
    obtain ⟨i, -⟩ := hR.covers x y hv hb
    exact i.elim0
  · intro h
    exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun x y hv hb => (h x y hv hb).elim⟩⟩

/-- Finite problems have covers: one singleton rectangle for each input. -/
theorem hasCover_card [Fintype X] [Fintype Y] (P : Problem X Y) (b : Bool) :
    HasCover P b (Fintype.card (X × Y)) := by
  classical
  let R : X × Y → Set X × Set Y := fun p =>
    if (p ∈ P.domain → P.value p.1 p.2 = b) then ({p.1}, {p.2}) else (∅, ∅)
  refine IsCover.hasCover (R := R) ⟨fun p => ?_, fun x y hv hb => ⟨(x, y), ?_⟩⟩ le_rfl
  · by_cases hp : p ∈ P.domain → P.value p.1 p.2 = b
    · simp only [R, ite_eq_left hp]
      exact IsMonoRect.singleton_iff.2 hp
    · simp only [R, ite_eq_right hp]
      exact IsMonoRect.empty_left P b ∅
  · have hxy : (x, y) ∈ P.domain → P.value x y = b := fun _ => hb
    simp only [R, ite_eq_left hxy]
    exact ⟨Set.mem_singleton x, Set.mem_singleton y⟩

theorem exists_hasCover [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) :
    ∃ k, HasCover P b k := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact ⟨_, hasCover_card P b⟩

open Classical in
/-- The cover number `C_b(P)`: the least number of `b`-monochromatic rectangles covering the
valid `b`-inputs. It is defined for finite input types, where `exists_hasCover` provides a
cover. -/
noncomputable def coverNumber [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) : ℕ :=
  Nat.find (exists_hasCover P b)

section coverNumber

variable [Finite X] [Finite Y]

theorem hasCover_coverNumber (P : Problem X Y) (b : Bool) : HasCover P b (coverNumber P b) := by
  classical
  exact Nat.find_spec (exists_hasCover P b)

theorem coverNumber_le {k : ℕ} (h : HasCover P b k) : coverNumber P b ≤ k := by
  classical
  exact Nat.find_min' (exists_hasCover P b) h

theorem hasCover_iff_coverNumber_le {k : ℕ} : HasCover P b k ↔ coverNumber P b ≤ k :=
  ⟨coverNumber_le, fun h => (hasCover_coverNumber P b).mono h⟩

theorem coverNumber_eq_zero_iff :
    coverNumber P b = 0 ↔ ∀ x y, (x, y) ∈ P.domain → P.value x y ≠ b := by
  rw [← hasCover_zero_iff, hasCover_iff_coverNumber_le, Nat.le_zero]

theorem coverNumber_le_of_reduction [Finite X'] [Finite Y'] {Q : Problem X' Y'}
    (r : P.Reduction Q) : coverNumber P b ≤ coverNumber Q b :=
  coverNumber_le ((hasCover_coverNumber Q b).of_reduction r)

theorem coverNumber_swap : coverNumber P.swap b = coverNumber P b :=
  le_antisymm (coverNumber_le (hasCover_swap_iff.2 (hasCover_coverNumber P b)))
    (coverNumber_le (hasCover_swap_iff.1 (hasCover_coverNumber P.swap b)))

theorem coverNumber_compl : coverNumber P.compl b = coverNumber P (!b) :=
  le_antisymm (coverNumber_le (hasCover_compl_iff.2 (hasCover_coverNumber P (!b))))
    (coverNumber_le (hasCover_compl_iff.1 (hasCover_coverNumber P.compl b)))

end coverNumber

end CommunicationComplexity
