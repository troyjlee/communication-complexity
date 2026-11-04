import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Card

/-!
# Cyclic order along a permutation

`InCyclicOrder σ w x y` says that the distinct points `w, x, y` follow the cyclic order
`(w x y)` along `σ`. Start at `w` and apply `σ` repeatedly; then `x` is reached strictly before
`y`, and both within the first `Fintype.card α` steps. In the paper's cycle notation,
`σ = (w … x … y …)`, where `(1 4)` means `σ 1 = 4`.

The orientation follows applications of `σ`, not of `σ⁻¹`.

**Use this only for full cycles.** If `σ` is a full cycle, its first `Fintype.card α` steps from
`w` visit each point exactly once, so the predicate is the cyclic order. For other permutations it
is still defined but is not a cyclic order. On a shorter orbit the traversal wraps around, and
both orientations can hold. For example, `σ = (0 1 2)` on `Fin 5` satisfies both
`InCyclicOrder σ 0 1 2` and `InCyclicOrder σ 0 2 1` (see `CommunicationComplexityChecks`). Every
statement that uses it assumes that `σ` is a full cycle, as `Lemma46` does for `b⁻¹ * a`.
Milestone 3 will prove lemmas for full cycles, including rotation invariance and that exactly one
of `(w x y)` and `(w y x)` holds.
-/

namespace CommunicationComplexity

open Equiv

variable {α : Type*} [Fintype α]

/-- For a full cycle `σ`, the distinct points `w, x, y` follow the cyclic order `(w x y)` along
`σ`. Formally, for some `i < j < Fintype.card α`, `σ ^ i` sends `w` to `x` and `σ ^ j` sends `w`
to `y`. Use it only when `σ` is a full cycle; see the module docstring. -/
def InCyclicOrder (σ : Perm α) (w x y : α) : Prop :=
  w ≠ x ∧ w ≠ y ∧ x ≠ y ∧
    ∃ i j : Fin (Fintype.card α), i < j ∧ (σ ^ (i : ℕ)) w = x ∧ (σ ^ (j : ℕ)) w = y

instance [DecidableEq α] (σ : Perm α) (w x y : α) : Decidable (InCyclicOrder σ w x y) := by
  unfold InCyclicOrder
  infer_instance

end CommunicationComplexity
