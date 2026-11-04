import CommunicationComplexity.Basic
import Mathlib.Data.Set.Prod

/-!
# Monochromatic rectangles

A rectangle is an unbundled pair `A : Set X`, `B : Set Y`, with points `A ×ˢ B`. For a promised
problem `P`, the rectangle is `b`-monochromatic when every **valid** point of `A ×ˢ B` has value
`b`. Points outside the promise are unconstrained, and a rectangle is never intersected with the
promise, since the intersection is generally not a product.

## Main results

* `exists_eq_prod_iff`: a set of pairs is a product iff it is closed under cross pairs;
* `IsMonoRect` and its behavior under subsets, transposition (`swap_iff`), complementation
  (`compl_iff`), restriction, and pullback along local reductions (`comap`).

Intersections of rectangles are rectangles by `Set.prod_inter_prod`, and finite products have
cardinality `Finset.card_product` / `Set.ncard_prod`. See `docs/CONVENTIONS.md`,
"Rectangles and covers".
-/

namespace CommunicationComplexity

variable {X Y X' Y' : Type*}

/-- **Cross-pair characterization.** A set of pairs is a product `A ×ˢ B` iff whenever it
contains `(x, y)` and `(x', y')` it also contains `(x, y')`. -/
theorem exists_eq_prod_iff (S : Set (X × Y)) :
    (∃ (A : Set X) (B : Set Y), S = A ×ˢ B) ↔
      ∀ x y x' y', (x, y) ∈ S → (x', y') ∈ S → (x, y') ∈ S := by
  constructor
  · rintro ⟨A, B, rfl⟩ x y x' y' h h'
    exact ⟨h.1, h'.2⟩
  · intro h
    refine ⟨Prod.fst '' S, Prod.snd '' S, Set.Subset.antisymm ?_ ?_⟩
    · intro p hp
      exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    · rintro ⟨x, y'⟩ ⟨⟨⟨x₁, y⟩, hxy, rfl⟩, ⟨⟨x', y₁⟩, hxy', rfl⟩⟩
      exact h x₁ y x' y₁ hxy hxy'

/-- `A × B` is `b`-monochromatic for `P`: every valid input in `A ×ˢ B` has value `b`. -/
def IsMonoRect (P : Problem X Y) (b : Bool) (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, (x, y) ∈ P.domain → P.value x y = b

namespace IsMonoRect

variable {P : Problem X Y} {b : Bool} {A A' : Set X} {B B' : Set Y}

theorem mono (h : IsMonoRect P b A B) (hA : A' ⊆ A) (hB : B' ⊆ B) : IsMonoRect P b A' B' :=
  fun x hx y hy hv => h x (hA hx) y (hB hy) hv

theorem empty_left (P : Problem X Y) (b : Bool) (B : Set Y) : IsMonoRect P b ∅ B :=
  fun _ hx => hx.elim

theorem empty_right (P : Problem X Y) (b : Bool) (A : Set X) : IsMonoRect P b A ∅ :=
  fun _ _ _ hy => hy.elim

theorem singleton_iff {x : X} {y : Y} :
    IsMonoRect P b {x} {y} ↔ ((x, y) ∈ P.domain → P.value x y = b) := by
  simp [IsMonoRect]

/-- Transposition: rectangles of `P.swap` are the transposed rectangles of `P`. -/
theorem swap_iff : IsMonoRect P.swap b B A ↔ IsMonoRect P b A B :=
  ⟨fun h x hx y hy hv => h y hy x hx hv, fun h y hy x hx hv => h x hx y hy hv⟩

/-- `b`-rectangles of the complement are the `!b`-rectangles of `P`. -/
theorem compl_iff : IsMonoRect P.compl b A B ↔ IsMonoRect P (!b) A B := by
  simp only [IsMonoRect, Problem.compl_domain, Problem.compl_value]
  constructor <;> intro h x hx y hy hv
  · simpa using congrArg (!·) (h x hx y hy hv)
  · simp [h x hx y hy hv]

theorem restrict (h : IsMonoRect P b A B) (D : Set (X × Y)) : IsMonoRect (P.restrict D) b A B :=
  fun x hx y hy hv => h x hx y hy hv.1

/-- Pullback along a local reduction: the preimage of a `b`-rectangle of `Q` is a
`b`-rectangle of `P`. -/
theorem comap {Q : Problem X' Y'} (r : P.Reduction Q) {A : Set X'} {B : Set Y'}
    (h : IsMonoRect Q b A B) : IsMonoRect P b (r.mapA ⁻¹' A) (r.mapB ⁻¹' B) :=
  fun x hx y hy hv => (r.value_eq x y hv).symm.trans (h _ hx _ hy (r.valid x y hv))

end IsMonoRect

end CommunicationComplexity
