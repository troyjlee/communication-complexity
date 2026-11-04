import Mathlib.Data.Set.Defs

/-!
# Promised Boolean communication problems

Alice holds `x : X`, Bob holds `y : Y`, and they must determine a Boolean value. A problem
carries a promise `domain ⊆ X × Y`: correctness is required only on valid inputs, and `value` is
arbitrary outside the promise. A total problem has `domain = Set.univ`.

The protocol modules (Milestone 1) will be generic in the output type. This structure is the
Boolean, promise-aware special case used by rectangles and certificates. See `docs/CONVENTIONS.md`,
"Problems and promises".
-/

namespace CommunicationComplexity

universe u v

/-- A promised Boolean two-party problem. Only inputs in `domain` matter; `value` is arbitrary
outside `domain`. -/
structure Problem (X : Type u) (Y : Type v) where
  /-- The promise: the inputs on which an answer is required. -/
  domain : Set (X × Y)
  /-- The required answer on valid inputs. -/
  value : X → Y → Bool

namespace Problem

variable {X : Type u} {Y : Type v}

/-- The total problem computing `f` on every input. -/
def total (f : X → Y → Bool) : Problem X Y where
  domain := Set.univ
  value := f

@[simp] theorem total_domain (f : X → Y → Bool) : (total f).domain = Set.univ := rfl

@[simp] theorem total_value (f : X → Y → Bool) : (total f).value = f := rfl

end Problem

end CommunicationComplexity
