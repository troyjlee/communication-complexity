import CommunicationComplexity

/-!
# Sanity checks for the conditional-entropy toolkit

These examples test `Probability/ConditioningEntropy.lean` on concrete and generic inputs:

* two independent uniform draws on `Fin 2` and `Fin 4` have entropy `1 + 2 = 3` bits, and the
  first keeps its full entropy of `1` bit given the second;
* Markov's inequality bounds the mass of `{i > 2}` under the uniform distribution on `Fin 4` by
  `E i / 2 = 3/4` (the true mass is `1/4`);
* coarsening to a constant recovers `H[X | Y] ≤ H[X]`, and coarsening to the second coordinate
  gives `H[X | (Y, Z)] ≤ H[X | Z]`;
* the hypotheses of `condEntropy_le_split` are satisfiable: both halves of `Fin 2` have mass
  `1/2` under the uniform distribution;
* Jensen for `√` on two points: `(√0 + √4)/2 ≤ √2`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity Real

/-! ### Independence -/

/-- Uniform draws on `Fin 2` and `Fin 4`, taken independently, carry `3` bits. -/
example : ((FinDist.unif (Fin 2)).prod (FinDist.unif (Fin 4))).entropy = 3 := by
  rw [FinDist.entropy_prod, FinDist.entropy_unif, FinDist.entropy_unif, Fintype.card_fin,
    Fintype.card_fin, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, logb_pow,
    show ((2 : ℕ) : ℝ) = 2 by norm_num, logb_self_eq_one one_lt_two]
  norm_num

/-- Given the independent `Fin 4` coordinate, the uniform `Fin 2` coordinate keeps its bit. -/
example : FinDist.condEntropy ((FinDist.unif (Fin 2)).prod (FinDist.unif (Fin 4)))
    (fun p => p.1) (fun p => p.2) = 1 := by
  rw [FinDist.condEntropy_prod_fst, FinDist.entropy_unif, Fintype.card_fin,
    show ((2 : ℕ) : ℝ) = 2 by norm_num, logb_self_eq_one one_lt_two]

/-! ### Markov's inequality -/

/-- Under the uniform distribution on `Fin 4`, `P(i > 2) ≤ E i / 2 = 3/4`. -/
example : (FinDist.unif (Fin 4)).eventMass {i | (2 : ℝ) < (i : ℕ)} ≤ 3 / 4 := by
  refine (FinDist.eventMass_lt_le_div _ (fun i : Fin 4 => ((i : ℕ) : ℝ))
    (fun _ => Nat.cast_nonneg _) two_pos).trans_eq ?_
  simp [FinDist.unif_prob, Fin.sum_univ_four]
  norm_num

/-! ### Coarsening -/

/-- Coarsening to a constant: conditioning reduces entropy. -/
example {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) : FinDist.condEntropy μ X Y ≤ (μ.law X).entropy := by
  have h := FinDist.condEntropy_le_condEntropy_comp μ X Y (fun _ => ())
  rwa [show ((fun _ => ()) ∘ Y) = fun _ => () from rfl, FinDist.condEntropy_const] at h

/-- Coarsening to the second coordinate: `H[X | (Y, Z)] ≤ H[X | Z]`. -/
example {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    FinDist.condEntropy μ X (fun ω => (Y ω, Z ω)) ≤ FinDist.condEntropy μ X Z :=
  FinDist.condEntropy_le_condEntropy_comp μ X (fun ω => (Y ω, Z ω)) Prod.snd

/-! ### Splitting on an event -/

/-- Both halves of `Fin 2` have positive mass under the uniform distribution, so
`condEntropy_le_split` applies to the event `{0}`. -/
example {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X : Fin 2 → α) (Y : Fin 2 → β) : ∃ (hE : 0 < (FinDist.unif (Fin 2)).eventMass {0})
      (hEc : 0 < (FinDist.unif (Fin 2)).eventMass {0}ᶜ),
      FinDist.condEntropy (FinDist.unif (Fin 2)) X Y ≤
        1 + (FinDist.unif (Fin 2)).eventMass {0} *
            FinDist.condEntropy ((FinDist.unif (Fin 2)).cond {0} hE) X Y +
          (FinDist.unif (Fin 2)).eventMass {0}ᶜ *
            FinDist.condEntropy ((FinDist.unif (Fin 2)).cond {0}ᶜ hEc) X Y := by
  have hpos : ∀ i : Fin 2, 0 < (FinDist.unif (Fin 2)).prob i := fun i => by
    rw [FinDist.unif_prob]
    positivity
  have hE : 0 < (FinDist.unif (Fin 2)).eventMass {0} :=
    (FinDist.eventMass_pos_iff _ _).2 ⟨0, rfl, hpos 0⟩
  have hEc : 0 < (FinDist.unif (Fin 2)).eventMass {0}ᶜ :=
    (FinDist.eventMass_pos_iff _ _).2 ⟨1, by decide, hpos 1⟩
  exact ⟨hE, hEc, FinDist.condEntropy_le_split _ X Y {0} hE hEc⟩

/-! ### Jensen for the square root -/

/-- Equal weights on the points `0` and `4`: `(√0 + √4)/2 ≤ √((0 + 4)/2)`. -/
example : (1 / 2 : ℝ) * √0 + 1 / 2 * √4 ≤ √(1 / 2 * 0 + 1 / 2 * 4) := by
  have h := sum_mul_sqrt_le_sqrt_sum_mul (Finset.univ : Finset (Fin 2)) (fun _ => 1 / 2)
    ![0, 4] (fun _ _ => by norm_num) (by norm_num) fun i _ => by fin_cases i <;> norm_num
  simpa [Fin.sum_univ_two] using h

end CommunicationComplexityChecks
