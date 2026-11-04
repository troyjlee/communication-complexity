import Mathlib.Data.Set.Defs
import Mathlib.Logic.Function.Defs

/-!
# Promised Boolean communication problems

Alice holds `x : X`, Bob holds `y : Y`, and they must determine a Boolean value. A problem
carries a promise `domain ⊆ X × Y`: correctness is required only on valid inputs, and `value` is
arbitrary outside the promise. A total problem has `domain = Set.univ`.

The protocol modules are generic in the output type. This structure is the Boolean,
promise-aware special case used by rectangles and certificates. See `docs/CONVENTIONS.md`,
"Problems and promises".

## Main definitions

* `Problem`, `Problem.total`;
* `Problem.compl` (negate the answer), `Problem.swap` (exchange the parties),
  `Problem.restrict` (strengthen the promise), `Problem.comap` (pull back along local maps);
* `Problem.Reduction`: a local reduction, with identity and composition, and the reductions
  induced by the operations above.

Every complexity measure in the library is monotone along local reductions; see
`HasCover.of_reduction`, `HasCertificates.of_reduction` and `HasProtocol.of_reduction`.
-/

namespace CommunicationComplexity

universe u v

/-- A promised Boolean two-party problem. Only inputs in `domain` matter; `value` is arbitrary
outside `domain`. -/
@[ext]
structure Problem (X : Type u) (Y : Type v) where
  /-- The promise: the inputs on which an answer is required. -/
  domain : Set (X × Y)
  /-- The required answer on valid inputs. -/
  value : X → Y → Bool

namespace Problem

variable {X X' X'' : Type*} {Y Y' Y'' : Type*}

/-- The total problem computing `f` on every input. -/
def total (f : X → Y → Bool) : Problem X Y where
  domain := Set.univ
  value := f

@[simp] theorem total_domain (f : X → Y → Bool) : (total f).domain = Set.univ := rfl

@[simp] theorem total_value (f : X → Y → Bool) : (total f).value = f := rfl

/-- The complement: the same promise with negated answers. `N₀(P)` is `N₁(P.compl)`. -/
def compl (P : Problem X Y) : Problem X Y where
  domain := P.domain
  value x y := !P.value x y

@[simp] theorem compl_domain (P : Problem X Y) : P.compl.domain = P.domain := rfl

@[simp] theorem compl_value (P : Problem X Y) (x : X) (y : Y) :
    P.compl.value x y = !P.value x y := rfl

@[simp] theorem compl_compl (P : Problem X Y) : P.compl.compl = P := by
  ext <;> simp

/-- Exchange the roles of Alice and Bob: Alice now holds `y` and Bob holds `x`. -/
def swap (P : Problem X Y) : Problem Y X where
  domain := {p | (p.2, p.1) ∈ P.domain}
  value y x := P.value x y

@[simp] theorem mem_swap_domain (P : Problem X Y) (y : Y) (x : X) :
    (y, x) ∈ P.swap.domain ↔ (x, y) ∈ P.domain := Iff.rfl

@[simp] theorem swap_value (P : Problem X Y) (y : Y) (x : X) :
    P.swap.value y x = P.value x y := rfl

@[simp] theorem swap_swap (P : Problem X Y) : P.swap.swap = P := rfl

/-- Strengthen the promise to `P.domain ∩ D`. -/
def restrict (P : Problem X Y) (D : Set (X × Y)) : Problem X Y where
  domain := P.domain ∩ D
  value := P.value

@[simp] theorem restrict_domain (P : Problem X Y) (D : Set (X × Y)) :
    (P.restrict D).domain = P.domain ∩ D := rfl

@[simp] theorem restrict_value (P : Problem X Y) (D : Set (X × Y)) :
    (P.restrict D).value = P.value := rfl

/-- Pull a problem back along local maps: Alice applies `f` and Bob applies `g`. -/
def comap (Q : Problem X' Y') (f : X → X') (g : Y → Y') : Problem X Y where
  domain := {p | (f p.1, g p.2) ∈ Q.domain}
  value x y := Q.value (f x) (g y)

@[simp] theorem mem_comap_domain (Q : Problem X' Y') (f : X → X') (g : Y → Y') (x : X) (y : Y) :
    (x, y) ∈ (Q.comap f g).domain ↔ (f x, g y) ∈ Q.domain := Iff.rfl

@[simp] theorem comap_value (Q : Problem X' Y') (f : X → X') (g : Y → Y') (x : X) (y : Y) :
    (Q.comap f g).value x y = Q.value (f x) (g y) := rfl

/-- A local reduction from `P` to `Q`. Alice maps her input with `mapA` and Bob his with `mapB`,
without communicating. Valid inputs of `P` go to valid inputs of `Q` with the same answer, so any
protocol or certificate system for `Q` solves `P` at the same cost. -/
structure Reduction (P : Problem X Y) (Q : Problem X' Y') where
  /-- Alice's local map. -/
  mapA : X → X'
  /-- Bob's local map. -/
  mapB : Y → Y'
  /-- Valid inputs go to valid inputs. -/
  valid : ∀ x y, (x, y) ∈ P.domain → (mapA x, mapB y) ∈ Q.domain
  /-- Answers are preserved on valid inputs. -/
  value_eq : ∀ x y, (x, y) ∈ P.domain → Q.value (mapA x) (mapB y) = P.value x y

namespace Reduction

/-- The identity reduction. -/
protected def id (P : Problem X Y) : Reduction P P where
  mapA := id
  mapB := id
  valid _ _ h := h
  value_eq _ _ _ := rfl

/-- Composition of reductions. -/
def comp {P : Problem X Y} {Q : Problem X' Y'} {R : Problem X'' Y''} (r : Reduction P Q)
    (s : Reduction Q R) : Reduction P R where
  mapA := s.mapA ∘ r.mapA
  mapB := s.mapB ∘ r.mapB
  valid x y h := s.valid _ _ (r.valid x y h)
  value_eq x y h := (s.value_eq _ _ (r.valid x y h)).trans (r.value_eq x y h)

/-- A reduction also reduces the complements. -/
def compl {P : Problem X Y} {Q : Problem X' Y'} (r : Reduction P Q) :
    Reduction P.compl Q.compl where
  mapA := r.mapA
  mapB := r.mapB
  valid := r.valid
  value_eq x y h := by simp [r.value_eq x y h]

/-- A reduction also reduces the swapped problems. -/
def swap {P : Problem X Y} {Q : Problem X' Y'} (r : Reduction P Q) :
    Reduction P.swap Q.swap where
  mapA := r.mapB
  mapB := r.mapA
  valid y x h := r.valid x y h
  value_eq y x h := r.value_eq x y h

/-- Strengthening the promise is a reduction to the original problem. -/
def ofRestrict (P : Problem X Y) (D : Set (X × Y)) : Reduction (P.restrict D) P where
  mapA := id
  mapB := id
  valid _ _ h := h.1
  value_eq _ _ _ := rfl

/-- A pulled-back problem reduces to the original one. -/
def ofComap (Q : Problem X' Y') (f : X → X') (g : Y → Y') : Reduction (Q.comap f g) Q where
  mapA := f
  mapB := g
  valid _ _ h := h
  value_eq _ _ _ := rfl

end Reduction

end Problem

end CommunicationComplexity
