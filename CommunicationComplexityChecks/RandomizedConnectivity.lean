import CommunicationComplexity

/-!
# Sanity checks for the randomized connectivity targets

These examples test the definitions behind `GraphConnectivity/RandomizedInterfaces.lean`:

* `rejectMass` is a probability, it is `0` on an accepted point mass and `1` on a rejected one,
  so the hypotheses `rejectMass μ ν ≤ δ` of `Lemma52` and `Lemma53` are satisfiable for every
  `δ ≥ 0` and are not satisfied by every pair for `δ < 1`;
* `connRecBound` starts at `0` and follows the stated recurrence;
* `Lemma46Weighted` implies `Lemma46`: the uniform distribution on `A` recovers the original
  statement, so the weighted form is a generalization and not a different claim;
* the bound `a · n · log₂ (min (1/ε) n)` of Theorem 5.1 is positive in the stated range.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.GraphConnectivity Equiv

/-! ### `rejectMass` -/

example {n : ℕ} (μ ν : FinDist (Perm (Fin n))) : 0 ≤ rejectMass μ ν ∧ rejectMass μ ν ≤ 1 :=
  ⟨FinDist.eventMass_nonneg _ _, FinDist.eventMass_le_one _ _⟩

/-- The point mass at the accepted input `(finRotate 3, 1)` has `Δ = 0`. -/
example : rejectMass (FinDist.uniform {finRotate 3} (Finset.singleton_nonempty _))
    (FinDist.uniform {(1 : Perm (Fin 3))} (Finset.singleton_nonempty _)) = 0 := by
  refine FinDist.eventMass_eq_zero_of_support _ fun p hp => ?_
  rw [FinDist.prod_prob] at hp
  have h1 := FinDist.mem_of_uniform_prob_ne_zero (left_ne_zero_of_mul hp)
  have h2 := FinDist.mem_of_uniform_prob_ne_zero (right_ne_zero_of_mul hp)
  rw [Finset.mem_singleton] at h1 h2
  rw [Set.mem_ofPred_eq, h1, h2]
  decide

/-- The point mass at the rejected input `(1, 1)` has `Δ = 1`. -/
example : rejectMass (FinDist.uniform {(1 : Perm (Fin 3))} (Finset.singleton_nonempty _))
    (FinDist.uniform {(1 : Perm (Fin 3))} (Finset.singleton_nonempty _)) = 1 := by
  refine FinDist.eventMass_eq_one_of_support _ fun p hp => ?_
  rw [FinDist.prod_prob] at hp
  have h1 := FinDist.mem_of_uniform_prob_ne_zero (left_ne_zero_of_mul hp)
  have h2 := FinDist.mem_of_uniform_prob_ne_zero (right_ne_zero_of_mul hp)
  rw [Finset.mem_singleton] at h1 h2
  rw [Set.mem_ofPred_eq, h1, h2]
  decide

/-! ### `connRecBound` -/

example (K δ : ℝ) : connRecBound K δ 1 = 0 := connRecBound_one K δ

/-- With `K = 0`, `S'_2 = 2 log₂ 2 / (1 + 1/8) = 16/9`. -/
example (δ : ℝ) : connRecBound 0 δ 2 = 16 / 9 := by
  rw [connRecBound_add_two, connRecBound_one]
  norm_num

/-! ### `Lemma46Weighted` generalizes `Lemma46` -/

theorem lemma46_of_lemma46Weighted (h : Lemma46Weighted) : Lemma46 := by
  classical
  obtain ⟨K, hK, hW⟩ := h
  refine ⟨K, hK, fun n hn A b hAne hA => ?_⟩
  have key := hW n hn A b hA (FinDist.uniform A hAne)
    (fun a ha => FinDist.mem_of_uniform_prob_ne_zero ha)
  rw [FinDist.entropy_uniform] at key
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hAne.card_pos.ne'
  have hsum : ∀ u : Fin n, ∑ a, (FinDist.uniform A hAne).prob a *
      Real.logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1) =
      (∑ a ∈ A, Real.logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) / A.card := by
    intro u
    simp only [FinDist.uniform_prob, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, inv_mul_eq_div]
  simp only [hsum, ← Finset.sum_div, div_div] at key
  rwa [mul_comm (A.card : ℝ)] at key

/-! ### The bound of Theorem 5.1 is positive -/

example {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 3) :
    0 < Real.logb 2 (min ε⁻¹ n) := by
  have h3 : (3 : ℝ) < ε⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hε0]
    simpa using hε
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.logb_pos one_lt_two (lt_min (by linarith) (by linarith))

end CommunicationComplexityChecks
