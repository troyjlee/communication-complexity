import CommunicationComplexity

/-!
# Sanity checks for the risk prototypes

These pin down the orientation of edge compatibility with a witness, including the wraparound
at the witness, and check the entropy normalization (bits) on small cases.
-/

namespace CommunicationComplexityChecks.Prototypes

open CommunicationComplexity Equiv

/-! ### Edge compatibility along `C = finRotate 5 = (0 1 2 3 4)` with witness `w = 0` -/

-- The cycle's own edges are compatible, except the one entering the witness.
example : EdgeCompatible (finRotate 5) 0 0 1 := by decide
example : EdgeCompatible (finRotate 5) 0 3 4 := by decide
example : ¬ EdgeCompatible (finRotate 5) 0 4 0 := by decide
-- A forward non-cycle edge is compatible; a backward edge is not.
example : EdgeCompatible (finRotate 5) 0 1 4 := by decide
example : ¬ EdgeCompatible (finRotate 5) 0 3 2 := by decide
-- Loops are never compatible.
example : ¬ EdgeCompatible (finRotate 5) 0 2 2 := by decide

/-- With `U = {1, 3}` and `V = {2, 4}`, the cycle's matching `1 ↦ 2, 3 ↦ 4` is the only
compatible matching. The crossing matching `1 ↦ 4, 3 ↦ 2` uses the backward edge `(3, 2)`. -/
example : ∀ τ : Fin 5 → Fin 5, Set.BijOn τ ({1, 3} : Finset (Fin 5)) ({2, 4} : Finset (Fin 5)) →
    (∀ u ∈ ({1, 3} : Finset (Fin 5)), EdgeCompatible (finRotate 5) 0 u (τ u)) →
    τ 1 = 2 ∧ τ 3 = 4 := by
  intro τ hτ hc
  have hC : Set.BijOn (finRotate 5) ({1, 3} : Finset (Fin 5)) ({2, 4} : Finset (Fin 5)) := by
    refine ⟨?_, (finRotate 5).injective.injOn, ?_⟩
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl <;> decide
    · intro y hy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨1, by simp, by decide⟩
      · exact ⟨3, by simp, by decide⟩
  have hCc : ∀ u ∈ ({1, 3} : Finset (Fin 5)), EdgeCompatible (finRotate 5) 0 u (finRotate 5 u) := by
    decide
  have h := matching_eqOn_of_cyclicOrder (isFullCycle_finRotate 5) 0 hC hCc hτ hc
  exact ⟨by simpa using h 1 (by simp), by simpa using h 3 (by simp)⟩

/-! ### Entropy is measured in bits -/

example : (FinDist.uniform (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty).entropy = 2 := by
  rw [FinDist.entropy_uniform, Finset.card_univ, Fintype.card_fin]
  rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one] <;>
    norm_num

-- A point mass has entropy zero.
example : (FinDist.uniform ({0} : Finset (Fin 3)) (Finset.singleton_nonempty 0)).entropy = 0 := by
  simp [FinDist.entropy_uniform]

end CommunicationComplexityChecks.Prototypes
