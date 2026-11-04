import CommunicationComplexity.Combinatorics.FullCycle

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
For full cycles, this file proves rotation invariance (`InCyclicOrder.rotate`), exclusivity
(`InCyclicOrder.not_swap`), and totality (`inCyclicOrder_total`). Thus exactly one of
`(w x y)` and `(w y x)` holds for distinct `w, x, y`.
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

variable {σ : Perm α} {w x y : α}

/-- **Rotation.** On a full cycle, `(w x y)` implies `(x y w)`. -/
theorem InCyclicOrder.rotate (hσ : IsFullCycle σ) (h : InCyclicOrder σ w x y) :
    InCyclicOrder σ x y w := by
  obtain ⟨hwx, hwy, hxy, i, j, hij, hi, hj⟩ := h
  have hi0 : (i : ℕ) ≠ 0 := by
    intro h0
    apply hwx
    rw [← hi, h0, pow_zero, Perm.one_apply]
  have hn := j.isLt
  have hij' : (i : ℕ) < j := hij
  refine ⟨hxy, hwx.symm, hwy.symm, ⟨j - i, by omega⟩, ⟨Fintype.card α - i, by omega⟩,
    Fin.mk_lt_mk.2 (by omega), ?_, ?_⟩
  · simp only
    rw [← hi, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hij'.le, hj]
  · simp only
    rw [← hi, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hσ.pow_card_apply]

/-- **Exclusivity.** On a full cycle, `(w x y)` and `(w y x)` do not both hold. -/
theorem InCyclicOrder.not_swap (hσ : IsFullCycle σ) (h : InCyclicOrder σ w x y) :
    ¬ InCyclicOrder σ w y x := by
  obtain ⟨-, -, -, i, j, hij, hi, hj⟩ := h
  rintro ⟨-, -, -, i', j', hij', hi', hj'⟩
  have h₁ : (i' : ℕ) = j := hσ.pow_apply_inj w i'.isLt j.isLt (hi'.trans hj.symm)
  have h₂ : (j' : ℕ) = i := hσ.pow_apply_inj w j'.isLt i.isLt (hj'.trans hi.symm)
  have : (i : ℕ) < j := hij
  have : (i' : ℕ) < j' := hij'
  omega

/-- **Totality.** On a full cycle, distinct `w, x, y` satisfy `(w x y)` or `(w y x)`. -/
theorem inCyclicOrder_total (hσ : IsFullCycle σ) (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y) :
    InCyclicOrder σ w x y ∨ InCyclicOrder σ w y x := by
  obtain ⟨i, hi, hix⟩ := hσ.exists_pow_eq w x
  obtain ⟨j, hj, hjy⟩ := hσ.exists_pow_eq w y
  rcases lt_trichotomy i j with h | rfl | h
  · exact Or.inl ⟨hwx, hwy, hxy, ⟨i, hi⟩, ⟨j, hj⟩, Fin.mk_lt_mk.2 h, hix, hjy⟩
  · exact absurd (hix.symm.trans hjy) hxy
  · exact Or.inr ⟨hwy, hwx, hxy.symm, ⟨j, hj⟩, ⟨i, hi⟩, Fin.mk_lt_mk.2 h, hjy, hix⟩

end CommunicationComplexity
