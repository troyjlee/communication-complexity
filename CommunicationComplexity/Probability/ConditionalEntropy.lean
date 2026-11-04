import CommunicationComplexity.Probability.Entropy

/-!
# Conditional entropy

For random variables `X : Ω → α` and `Y : Ω → β` on a finite probability space `μ`,
`condEntropy μ X Y` is `H[X | Y]`. It averages, over values `y` weighted by `P(Y = y)`, the
entropy of the conditional law `x ↦ P(X = x, Y = y) / P(Y = y)`. A value `y` with
`P(Y = y) = 0` contributes nothing: its weight is zero, and so are its conditional weights,
because Lean defines division by zero as zero.

## Main results

* `FinDist.chain_rule`: `H[(X, Y)] = H[Y] + H[X | Y]`;
* `FinDist.condEntropy_le_fiber`: `H[X | F ∘ X] ≤ E log₂ |{x ∈ supp(law X) : F x = F X}|`.
  This is the fiber bound of plan §4.D, which the recurrence of Lemma 4.3 uses in place of the
  paper's auxiliary label `β`.

Two further facts the plan lists are not part of this prototype: conditioning reduces entropy, and
joint subadditivity. Both need Gibbs' inequality, and they are Milestone 4 work.
-/

namespace CommunicationComplexity

namespace FinDist

open Real

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The conditional entropy `H[X | Y]` in bits. -/
noncomputable def condEntropy (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  ∑ y, (μ.law Y).prob y *
    shannon fun x => (μ.law fun ω => (X ω, Y ω)).prob (x, y) / (μ.law Y).prob y

/-- **Chain rule**: `H[(X, Y)] = H[Y] + H[X | Y]`. -/
theorem chain_rule (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    (μ.law fun ω => (X ω, Y ω)).entropy = (μ.law Y).entropy + condEntropy μ X Y := by
  set p := μ.law fun ω => (X ω, Y ω) with hp
  set q := μ.law Y with hq
  -- For each `y`: `∑ₓ η(p(x,y)) = η(q y) + q y · ∑ₓ η(p(x,y) / q y)`, where `η = negMulLog`.
  have key : ∀ y, ∑ x, negMulLog (p.prob (x, y)) =
      negMulLog (q.prob y) + q.prob y * ∑ x, negMulLog (p.prob (x, y) / q.prob y) := by
    intro y
    have hmarg : q.prob y = ∑ x, p.prob (x, y) := law_snd μ X Y y
    by_cases hy : q.prob y = 0
    · have hzero : ∀ x, p.prob (x, y) = 0 := fun x =>
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => p.nonneg (x, y)).1
          (hmarg ▸ hy) x (Finset.mem_univ x)
      simp [hy, hzero]
    · have hsplit : ∀ x, negMulLog (p.prob (x, y)) =
          p.prob (x, y) / q.prob y * negMulLog (q.prob y) +
            q.prob y * negMulLog (p.prob (x, y) / q.prob y) := by
        intro x
        rw [← negMulLog_mul, mul_div_cancel₀ _ hy]
      rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Finset.sum_div, ← hmarg, div_self hy, one_mul]
  rw [entropy, entropy, shannon, shannon, condEntropy, Fintype.sum_prod_type_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [shannon]
  rw [← Finset.sum_div, ← Finset.sum_div, key y]
  ring

/-- **Fiber bound.** `H[X | F ∘ X]` is at most the expected `log₂` of the number of support
points of `X` in the fiber of `F` through `X`. -/
theorem condEntropy_le_fiber (μ : FinDist Ω) (X : Ω → α) (F : α → β) :
    condEntropy μ X (F ∘ X) ≤
      ∑ ω, μ.prob ω *
        logb 2 (Finset.univ.filter fun x => (μ.law X).prob x ≠ 0 ∧ F x = F (X ω)).card := by
  set q := μ.law (F ∘ X) with hq
  let fiber : β → Finset α := fun y => Finset.univ.filter fun x => (μ.law X).prob x ≠ 0 ∧ F x = y
  have hpair : ∀ x y, (μ.law fun ω => (X ω, (F ∘ X) ω)).prob (x, y) =
      if F x = y then (μ.law X).prob x else 0 := fun x y => law_pair_comp_apply μ X F x y
  -- Each conditional law is a probability vector supported in the fiber.
  have hterm : ∀ y, q.prob y *
      shannon (fun x => (μ.law fun ω => (X ω, (F ∘ X) ω)).prob (x, y) / q.prob y) ≤
        q.prob y * logb 2 (fiber y).card := by
    intro y
    by_cases hy : q.prob y = 0
    · simp [hy]
    refine mul_le_mul_of_nonneg_left (shannon_le_logb_card (fun x => ?_) ?_ fun x hx => ?_)
      (q.nonneg y)
    · exact div_nonneg ((μ.law _).nonneg _) (q.nonneg y)
    · rw [← Finset.sum_div, ← law_snd μ X (F ∘ X) y, div_self hy]
    · rw [hpair] at hx
      by_cases hFx : F x = y
      · rw [ite_eq_left hFx] at hx
        exact Finset.mem_filter.2 ⟨Finset.mem_univ x, fun h => hx (by simp [h]), hFx⟩
      · simp [hFx] at hx
  calc condEntropy μ X (F ∘ X) ≤ ∑ y, q.prob y * logb 2 (fiber y).card :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = ∑ ω, μ.prob ω * logb 2 (fiber (F (X ω))).card :=
        sum_law_mul μ (F ∘ X) fun y => logb 2 (fiber y).card

/-- **Entropy through a function.** `H[X] ≤ H[F ∘ X] + E log₂ |{x ∈ supp(law X) : F x = F X}|`.
This combines the chain rule with the fiber bound. -/
theorem entropy_law_le_comp_add_fiber (μ : FinDist Ω) (X : Ω → α) (F : α → β) :
    (μ.law X).entropy ≤ (μ.law (F ∘ X)).entropy +
      ∑ ω, μ.prob ω *
        logb 2 (Finset.univ.filter fun x => (μ.law X).prob x ≠ 0 ∧ F x = F (X ω)).card := by
  have hchain := chain_rule μ X (F ∘ X)
  have hinj : (μ.law fun ω => (X ω, (F ∘ X) ω)).entropy = (μ.law X).entropy :=
    entropy_law_comp_of_injective μ X (f := fun x => (x, F x)) fun _ _ h => congrArg Prod.fst h
  rw [hinj] at hchain
  rw [hchain]
  linarith [condEntropy_le_fiber μ X F]

end FinDist

end CommunicationComplexity
