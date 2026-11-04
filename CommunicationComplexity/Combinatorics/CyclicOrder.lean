import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Card

/-!
# Cyclic order along a permutation

`InCyclicOrder σ w x y` says that the distinct points `w, x, y` follow the cyclic order
`(w x y)` along `σ`. Start at `w` and apply `σ` repeatedly; then `x` is reached strictly before
`y`, and both within the first `Fintype.card α` steps. In the paper's cycle notation,
`σ = (w … x … y …)`, where `(1 4)` means `σ 1 = 4`.

The orientation follows applications of `σ`, not of `σ⁻¹`. Lemmas about this notion
(rotation invariance, and that exactly one of `(w x y)` and `(w y x)` holds for a full cycle) are
Milestone 3 work.
-/

namespace CommunicationComplexity

open Equiv

variable {α : Type*} [Fintype α]

/-- The distinct points `w, x, y` follow the cyclic order `(w x y)` along `σ`: for some
`i < j < Fintype.card α`, `σ ^ i` sends `w` to `x` and `σ ^ j` sends `w` to `y`. -/
def InCyclicOrder (σ : Perm α) (w x y : α) : Prop :=
  w ≠ x ∧ w ≠ y ∧ x ≠ y ∧
    ∃ i j : Fin (Fintype.card α), i < j ∧ (σ ^ (i : ℕ)) w = x ∧ (σ ^ (j : ℕ)) w = y

instance [DecidableEq α] (σ : Perm α) (w x y : α) : Decidable (InCyclicOrder σ w x y) := by
  unfold InCyclicOrder
  infer_instance

end CommunicationComplexity
