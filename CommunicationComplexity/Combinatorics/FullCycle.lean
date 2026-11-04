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

section Positions

variable [Fintype α] {σ : Perm α}

theorem IsFullCycle.isCycleOn_finsetUniv (hσ : IsFullCycle σ) :
    σ.IsCycleOn ((Finset.univ : Finset α) : Set α) := by
  rw [Finset.coe_univ]
  exact hσ

/-- Along a full cycle, every point is reached from `w` within `Fintype.card α` steps. -/
theorem IsFullCycle.exists_pow_eq (hσ : IsFullCycle σ) (w x : α) :
    ∃ k < Fintype.card α, (σ ^ k) w = x := by
  simpa using hσ.isCycleOn_finsetUniv.exists_pow_eq (Finset.mem_univ w) (Finset.mem_univ x)

/-- Along a full cycle, the first `Fintype.card α` iterates of `w` are distinct. -/
theorem IsFullCycle.pow_apply_inj (hσ : IsFullCycle σ) (w : α) {i j : ℕ}
    (hi : i < Fintype.card α) (hj : j < Fintype.card α) (h : (σ ^ i) w = (σ ^ j) w) : i = j := by
  have := (hσ.isCycleOn_finsetUniv.pow_apply_eq_pow_apply (Finset.mem_univ w)).1 h
  rw [Finset.card_univ] at this
  exact Nat.ModEq.eq_of_lt_of_lt this hi hj

/-- A full cycle returns to `w` after `Fintype.card α` steps. -/
theorem IsFullCycle.pow_card_apply (hσ : IsFullCycle σ) (w : α) :
    (σ ^ Fintype.card α) w = w := by
  have := (hσ.isCycleOn_finsetUniv.pow_apply_eq (Finset.mem_univ w) (n := Fintype.card α)).2
  simpa using this

end Positions

end CommunicationComplexity
