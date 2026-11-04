import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Fin

/-!
# Full cycles

A permutation is a *full cycle* when it has a single orbit on the whole type. This is
`σ.IsCycleOn Set.univ`, not Mathlib's `IsCycle`: `IsCycle` excludes the identity and allows fixed
points outside the cycle. With this definition the unique permutation of a one-point type is a
full cycle. On an empty type every permutation is a full cycle vacuously. That case lies outside
the main theorem's domain (see `docs/CONVENTIONS.md`, "Permutations and the size parameter").
-/

namespace CommunicationComplexity

open Equiv

variable {α : Type*}

/-- `σ` is a full cycle: any two points lie in the same `σ`-orbit. -/
def IsFullCycle (σ : Perm α) : Prop :=
  σ.IsCycleOn Set.univ

theorem isFullCycle_iff_forall_sameCycle {σ : Perm α} :
    IsFullCycle σ ↔ ∀ x y, σ.SameCycle x y := by
  simp [IsFullCycle, Perm.IsCycleOn, σ.bijective]

instance [Fintype α] [DecidableEq α] (σ : Perm α) : Decidable (IsFullCycle σ) :=
  decidable_of_iff _ isFullCycle_iff_forall_sameCycle.symm

/-- The rotation `i ↦ i + 1` of `Fin n` is a full cycle for every `n`, including `0` and `1`. -/
theorem isFullCycle_finRotate (n : ℕ) : IsFullCycle (finRotate n) := by
  rcases n with _ | _ | n
  · exact Perm.isCycleOn_of_subsingleton (α := Fin 0) _ _
  · exact Perm.isCycleOn_of_subsingleton (α := Fin 1) _ _
  · have h := (isCycle_finRotate (n := n)).isCycleOn
    have hs : {x | finRotate (n + 2) x ≠ x} = Set.univ := by
      ext x
      simp
    rw [hs] at h
    exact h

end CommunicationComplexity
