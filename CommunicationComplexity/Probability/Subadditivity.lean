import CommunicationComplexity.Probability.ConditionalEntropy

/-!
# Subadditivity of entropy

All three results come from Gibbs' inequality (`shannon_le_crossEntropy`), comparing the joint
law with the product of its marginals.

## Main results

* `FinDist.entropy_law_pair_le`: `H[(X, Y)] ≤ H[X] + H[Y]`;
* `FinDist.condEntropy_le_entropy`: `H[X | Y] ≤ H[X]`, so conditioning reduces entropy;
* `FinDist.entropy_law_pi_le`: `H[X] ≤ ∑ₖ H[X k]` for `X : Ω → (ι → β)` with `ι` finite.
-/

namespace CommunicationComplexity

namespace FinDist

open Real

variable {Ω α β ι : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq α] [DecidableEq β] [DecidableEq ι]

/-- A point probability of a law is at most the probability of any coarser event. -/
theorem law_prob_le_of_imp (μ : FinDist Ω) {X : Ω → α} {Y : Ω → β} {x : α} {y : β}
    (h : ∀ ω, X ω = x → Y ω = y) : (μ.law X).prob x ≤ (μ.law Y).prob y := by
  simp only [law_prob]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hx : X ω = x
  · simp [hx, h ω hx]
  · simp only [hx, ite_false]
    split_ifs
    exacts [μ.nonneg ω, le_rfl]

/-- The cross-entropy of a law against a function of one coordinate is that coordinate's
entropy. -/
theorem sum_law_mul_logb_comp (μ : FinDist Ω) (X : Ω → α) (f : α → β) :
    ∑ a, (μ.law X).prob a * -logb 2 ((μ.law (f ∘ X)).prob (f a)) = (μ.law (f ∘ X)).entropy := by
  rw [sum_law_mul μ X fun a => -logb 2 ((μ.law (f ∘ X)).prob (f a)), entropy_eq_sum]
  exact (sum_law_mul μ (f ∘ X) fun b => -logb 2 ((μ.law (f ∘ X)).prob b)).symm

/-- **Pair subadditivity**: `H[(X, Y)] ≤ H[X] + H[Y]`. -/
theorem entropy_law_pair_le (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    (μ.law fun ω => (X ω, Y ω)).entropy ≤ (μ.law X).entropy + (μ.law Y).entropy := by
  set Z : Ω → α × β := fun ω => (X ω, Y ω) with hZ
  set p := μ.law Z
  have hX : μ.law X = μ.law (Prod.fst ∘ Z) := rfl
  have hY : μ.law Y = μ.law (Prod.snd ∘ Z) := rfl
  set q : α × β → ℝ := fun z => (μ.law X).prob z.1 * (μ.law Y).prob z.2
  have hqsum : ∑ z, q z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [q, ← Finset.mul_sum, (μ.law Y).sum_eq_one, mul_one, (μ.law X).sum_eq_one]
  have hle₁ : ∀ z, p.prob z ≤ (μ.law X).prob z.1 := fun z =>
    law_prob_le_of_imp μ fun ω h => by rw [← h]
  have hle₂ : ∀ z, p.prob z ≤ (μ.law Y).prob z.2 := fun z =>
    law_prob_le_of_imp μ fun ω h => by rw [← h]
  have hpos : ∀ z, p.prob z ≠ 0 → 0 < (μ.law X).prob z.1 ∧ 0 < (μ.law Y).prob z.2 := fun z h =>
    ⟨lt_of_lt_of_le (lt_of_le_of_ne (p.nonneg z) (Ne.symm h)) (hle₁ z),
      lt_of_lt_of_le (lt_of_le_of_ne (p.nonneg z) (Ne.symm h)) (hle₂ z)⟩
  have hgibbs : p.entropy ≤ ∑ z, p.prob z * -logb 2 (q z) :=
    shannon_le_crossEntropy p.nonneg p.sum_eq_one (fun z => mul_nonneg ((μ.law X).nonneg _) ((μ.law Y).nonneg _)) hqsum.le
    fun z h => (mul_pos (hpos z h).1 (hpos z h).2).ne'
  have hcross : ∑ z, p.prob z * -logb 2 (q z) =
      ∑ z, p.prob z * -logb 2 ((μ.law (Prod.fst ∘ Z)).prob z.1) +
        ∑ z, p.prob z * -logb 2 ((μ.law (Prod.snd ∘ Z)).prob z.2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : p.prob z = 0
    · simp [hz]
    · obtain ⟨h₁, h₂⟩ := hpos z hz
      simp only [q, ← hX, ← hY]
      rw [logb_mul h₁.ne' h₂.ne']
      ring
  rw [hcross, sum_law_mul_logb_comp, sum_law_mul_logb_comp, ← hX, ← hY] at hgibbs
  exact hgibbs

/-- **Conditioning reduces entropy**: `H[X | Y] ≤ H[X]`. -/
theorem condEntropy_le_entropy (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropy μ X Y ≤ (μ.law X).entropy := by
  have h₁ := chain_rule μ X Y
  have h₂ := entropy_law_pair_le μ X Y
  linarith

/-- **Subadditivity**: the entropy of a finite tuple of random variables is at most the sum of
their entropies. -/
theorem entropy_law_pi_le (μ : FinDist Ω) (X : Ω → ι → β) :
    (μ.law X).entropy ≤ ∑ k, (μ.law fun ω => X ω k).entropy := by
  set p := μ.law X
  have hcoord : ∀ k, (μ.law fun ω => X ω k) = μ.law ((fun x => x k) ∘ X) := fun k => rfl
  set q : (ι → β) → ℝ := fun x => ∏ k, (μ.law fun ω => X ω k).prob (x k)
  have hqsum : ∑ x, q x = 1 := by
    have := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset β))
      fun k b => (μ.law fun ω => X ω k).prob b
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp [(FinDist.sum_eq_one _)]
  have hle : ∀ x k, p.prob x ≤ (μ.law fun ω => X ω k).prob (x k) := fun x k =>
    law_prob_le_of_imp μ fun ω h => by rw [h]
  have hpos : ∀ x, p.prob x ≠ 0 → ∀ k, 0 < (μ.law fun ω => X ω k).prob (x k) := fun x h k =>
    lt_of_lt_of_le (lt_of_le_of_ne (p.nonneg x) (Ne.symm h)) (hle x k)
  have hgibbs : p.entropy ≤ ∑ x, p.prob x * -logb 2 (q x) :=
    shannon_le_crossEntropy p.nonneg p.sum_eq_one (fun x => Finset.prod_nonneg fun k _ => (μ.law _).nonneg _) hqsum.le
    fun x h => (Finset.prod_pos fun k _ => hpos x h k).ne'
  have hcross : ∑ x, p.prob x * -logb 2 (q x) =
      ∑ k, ∑ x, p.prob x * -logb 2 ((μ.law ((fun x => x k) ∘ X)).prob (x k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : p.prob x = 0
    · simp [hx]
    · rw [← Finset.mul_sum]
      congr 1
      simp only [q, logb, ← hcoord]
      rw [log_prod fun k _ => (hpos x hx k).ne', Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hcross] at hgibbs
  refine hgibbs.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [sum_law_mul_logb_comp, hcoord]

end FinDist

end CommunicationComplexity
