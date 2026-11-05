import CommunicationComplexity

/-!
# Sanity checks for equation (5) and the weighted Lemma 4.6

These examples test `GraphConnectivity/ShrinkFiber.lean` and
`GraphConnectivity/WeightedEntropyBound.lean`:

* `lemma46Weighted_bound` with the uniform distribution on `A` gives the statement of
  `lemma46_bound` with the same constant `K = 4`, so the weighted bound specializes to the
  original one;
* equation (5) is sharp for every `n`: the fiber of `shrink u u` through the identity consists of
  the `n + 1` transpositions `swap u w` (with `swap u u = 1`), so it has exactly `n + 1`
  elements (`card_shrink_fiber_one`), with a concrete instance on `Fin 3`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.GraphConnectivity Equiv

/-! ### The weighted Lemma 4.6 specializes to Lemma 4.6 -/

/-- `lemma46Weighted_bound` for the uniform distribution on `A` is `lemma46_bound`. -/
example {n : ℕ} (hn : 2 ≤ n) {A : Finset (Perm (Fin n))} (hAne : A.Nonempty)
    {b : Perm (Fin n)} (hA : ∀ a ∈ A, IsFullCycle (b⁻¹ * a)) :
    (∑ u : Fin n, ∑ a ∈ A, Real.logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) /
        (n * A.card) ≤
      Real.logb 2 n - Real.logb 2 A.card / (2 * n) + 4 * logLogError n := by
  classical
  have key := lemma46Weighted_bound hn hA (μ := FinDist.uniform A hAne)
    fun a ha => FinDist.mem_of_uniform_prob_ne_zero ha
  rw [FinDist.entropy_uniform] at key
  have hsum : ∀ u : Fin n, ∑ a, (FinDist.uniform A hAne).prob a *
      Real.logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1) =
      (∑ a ∈ A, Real.logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) / A.card := by
    intro u
    simp only [FinDist.uniform_prob, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, inv_mul_eq_div]
  simp only [hsum, ← Finset.sum_div, div_div] at key
  rwa [mul_comm (A.card : ℝ)] at key

/-! ### Equation (5) is sharp -/

/-- Every transposition `swap u w` has the same shrink at `(u, u)` as the identity. -/
theorem shrink_swap_eq_shrink_one {n : ℕ} (u w : Fin (n + 1)) :
    shrink u u (swap u w) = shrink u u 1 := by
  have hs : spliceOut (swap u w) u u = spliceOut (1 : Perm (Fin (n + 1))) u u := by
    refine Equiv.ext fun x => Subtype.ext ?_
    have hxu : (x : Fin (n + 1)) ≠ u := x.2
    rw [spliceOut_apply, spliceOut_apply, Perm.one_apply, ite_eq_right hxu]
    by_cases hxw : (x : Fin (n + 1)) = w
    · rw [hxw, swap_apply_right, ite_eq_left rfl, swap_apply_left]
    · rw [swap_apply_of_ne_of_ne hxu hxw, ite_eq_right hxu]
  unfold shrink
  rw [hs]

/-- **Equation (5) is attained.** For every `n` and `u`, the fiber of `shrink u u` through the
identity has exactly `n + 1` elements. -/
theorem card_shrink_fiber_one {n : ℕ} (u : Fin (n + 1)) :
    (Finset.univ.filter fun b' : Perm (Fin (n + 1)) => shrink u u b' = shrink u u 1).card =
      n + 1 := by
  refine le_antisymm (shrinkFiberBound n u u 1) ?_
  calc n + 1 = (Finset.univ.image fun w : Fin (n + 1) => swap u w).card := by
        rw [Finset.card_image_of_injective _ fun w w' h => by
          simpa using congrArg (fun p : Perm (Fin (n + 1)) => p u) h]
        rw [Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.card_le_card fun p hp => by
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, shrink_swap_eq_shrink_one u w⟩

/-- A concrete instance: on `Fin 3`, three permutations shrink at `(0, 0)` to the identity. -/
example : (Finset.univ.filter fun b' : Perm (Fin 3) =>
    shrink (0 : Fin 3) 0 b' = shrink (0 : Fin 3) 0 1).card = 3 :=
  card_shrink_fiber_one 0

end CommunicationComplexityChecks
