import Mathlib.GroupTheory.Perm.Centralizer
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

section Invariance

theorem isFullCycle_inv_iff {σ : Perm α} : IsFullCycle σ⁻¹ ↔ IsFullCycle σ :=
  Perm.isCycleOn_inv

/-- **Relabeling.** Transporting a full cycle along an equivalence gives a full cycle. -/
theorem IsFullCycle.permCongr {β : Type*} {σ : Perm α} (hσ : IsFullCycle σ) (e : α ≃ β) :
    IsFullCycle (e.permCongr σ) := by
  rw [isFullCycle_iff_forall_sameCycle] at hσ ⊢
  intro x y
  obtain ⟨k, hk⟩ := hσ (e.symm x) (e.symm y)
  refine ⟨k, ?_⟩
  have hpow : e.permCongr σ ^ k = e.permCongr (σ ^ k) := (map_zpow e.permCongrHom σ k).symm
  rw [hpow, Equiv.permCongr_apply, hk, Equiv.apply_symm_apply]

/-- A full cycle on at least two points has no fixed points. -/
theorem IsFullCycle.apply_ne [Fintype α] {σ : Perm α} (hσ : IsFullCycle σ)
    (h : 1 < Fintype.card α) (x : α) : σ x ≠ x :=
  Perm.IsCycleOn.apply_ne hσ (Set.nontrivial_univ_iff.2 (Fintype.one_lt_card_iff_nontrivial.1 h))
    (Set.mem_univ x)

end Invariance

section Count

variable [Fintype α] [DecidableEq α]

/-- On at least two points, the full cycles are the permutations of cycle type `{card α}`. -/
theorem isFullCycle_iff_cycleType {σ : Perm α} (h : 2 ≤ Fintype.card α) :
    IsFullCycle σ ↔ σ.cycleType = {Fintype.card α} := by
  constructor
  · intro hσ
    have hne : ∀ x, σ x ≠ x := hσ.apply_ne (by omega)
    have hcyc : σ.IsCycle := Perm.isCycle_iff_exists_isCycleOn.2
      ⟨Set.univ, Set.nontrivial_univ_iff.2 (Fintype.one_lt_card_iff_nontrivial.1 (by omega)), hσ,
        fun x _ => Set.mem_univ x⟩
    have hsupp : σ.support = Finset.univ :=
      Finset.eq_univ_iff_forall.2 fun x => Perm.mem_support.2 (hne x)
    rw [hcyc.cycleType, hsupp, Finset.card_univ]
  · intro hσ
    have hcyc : σ.IsCycle := Perm.card_cycleType_eq_one.1 (by rw [hσ]; rfl)
    have hsupp : σ.support = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [← Perm.sum_cycleType, hσ, Multiset.sum_singleton]
    have h' := hcyc.isCycleOn
    have hs : {x | σ x ≠ x} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Perm.mem_support.1 (hsupp ▸ Finset.mem_univ x)
    rw [hs] at h'
    exact h'

end Count

/-- **Counting full cycles.** For `n ≥ 1` there are `(n - 1)!` full cycles in `Perm (Fin n)`. -/
theorem card_isFullCycle {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun σ : Perm (Fin n) => IsFullCycle σ).card = (n - 1).factorial := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have hall : ∀ σ : Perm (Fin 1), IsFullCycle σ := fun σ => Perm.isCycleOn_of_subsingleton σ _
    simp [hall]
  · rw [Finset.filter_congr fun σ _ => isFullCycle_iff_cycleType (by simpa using h)]
    rw [Fintype.card_fin, Perm.card_of_cycleType_singleton h (by simp), Fintype.card_fin,
      Nat.choose_self, mul_one]

end CommunicationComplexity
