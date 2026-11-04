import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Finite probability distributions

`FinDist Ω` is a probability distribution on a finite type with real weights. Random variables
are functions `X : Ω → α` on a finite probability space, and `μ.law X` is the distribution of
`X`. This is the single finite-probability interface of the library. Entropy is built on it, and
`FinDist.ofPMF` connects it with mathlib's `PMF`, which the randomized protocols will use.

## Main definitions and results

* `FinDist`, `FinDist.uniform`, `FinDist.law`, `FinDist.ofPMF`;
* `FinDist.sum_law_mul`: expectations can be computed through the law;
* `FinDist.law_pair_comp_apply`, `FinDist.law_snd`: the law of `(X, F ∘ X)` and marginals.
-/

namespace CommunicationComplexity

/-- A probability distribution on a finite type, with real weights. -/
structure FinDist (Ω : Type*) [Fintype Ω] where
  /-- The probability of each outcome. -/
  prob : Ω → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ ω, 0 ≤ prob ω
  /-- Probabilities sum to one. -/
  sum_eq_one : ∑ ω, prob ω = 1

namespace FinDist

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]

theorem prob_le_one (μ : FinDist Ω) (ω : Ω) : μ.prob ω ≤ 1 :=
  μ.sum_eq_one ▸ Finset.single_le_sum (fun i _ => μ.nonneg i) (Finset.mem_univ ω)

/-- The uniform distribution on a nonempty finset `s`. -/
noncomputable def uniform [DecidableEq Ω] (s : Finset Ω) (hs : s.Nonempty) : FinDist Ω where
  prob ω := if ω ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg ω := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hs.card_pos.ne')

theorem uniform_prob [DecidableEq Ω] (s : Finset Ω) (hs : s.Nonempty) (ω : Ω) :
    (uniform s hs).prob ω = if ω ∈ s then (s.card : ℝ)⁻¹ else 0 := rfl

/-- The law of the random variable `X : Ω → α` under `μ`. -/
noncomputable def law [DecidableEq α] (μ : FinDist Ω) (X : Ω → α) : FinDist α where
  prob a := ∑ ω, if X ω = a then μ.prob ω else 0
  nonneg a := Finset.sum_nonneg fun ω _ => by
    split_ifs
    · exact μ.nonneg ω
    · exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp [μ.sum_eq_one]

variable [DecidableEq α] [DecidableEq β]

theorem law_prob (μ : FinDist Ω) (X : Ω → α) (a : α) :
    (μ.law X).prob a = ∑ ω, if X ω = a then μ.prob ω else 0 := rfl

/-- The expectation of `g ∘ X` computed through the law of `X`. -/
theorem sum_law_mul (μ : FinDist Ω) (X : Ω → α) (g : α → ℝ) :
    ∑ a, (μ.law X).prob a * g a = ∑ ω, μ.prob ω * g (X ω) := by
  simp only [law_prob, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [ite_mul]

/-- The law of the pair `(X, F ∘ X)`. -/
theorem law_pair_comp_apply (μ : FinDist Ω) (X : Ω → α) (F : α → β) (x : α) (y : β) :
    (μ.law fun ω => (X ω, F (X ω))).prob (x, y) = if F x = y then (μ.law X).prob x else 0 := by
  simp only [law_prob, Prod.mk.injEq]
  split_ifs with h
  · refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : X ω = x
    · simp [hω, h]
    · simp [hω]
  · refine Finset.sum_eq_zero fun ω _ => ?_
    rw [ite_eq_right]
    rintro ⟨rfl, h'⟩
    exact h h'

/-- The second marginal of the law of a pair. -/
theorem law_snd (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (y : β) :
    (μ.law Y).prob y = ∑ x, (μ.law fun ω => (X ω, Y ω)).prob (x, y) := by
  simp only [law_prob, Prod.mk.injEq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [ite_and]

/-- An outcome's probability is at most the probability of its value. -/
theorem prob_le_law_prob_self (μ : FinDist Ω) (X : Ω → α) (ω : Ω) :
    μ.prob ω ≤ (μ.law X).prob (X ω) := by
  rw [law_prob]
  have := Finset.single_le_sum (f := fun ω' => if X ω' = X ω then μ.prob ω' else 0)
    (fun ω' _ => by split_ifs; exacts [μ.nonneg ω', le_rfl]) (Finset.mem_univ ω)
  simpa using this

/-- Values of positive probability are attained. -/
theorem mem_image_of_law_prob_ne_zero (μ : FinDist Ω) (X : Ω → α) {a : α}
    (h : (μ.law X).prob a ≠ 0) : a ∈ Finset.univ.image X := by
  by_contra hmem
  apply h
  refine Finset.sum_eq_zero fun ω _ => ite_eq_right fun hω => hmem ?_
  exact Finset.mem_image.2 ⟨ω, Finset.mem_univ ω, hω⟩

/-- A value of positive probability is the image of an outcome of positive probability. -/
theorem exists_of_law_prob_ne_zero (μ : FinDist Ω) (X : Ω → α) {a : α}
    (h : (μ.law X).prob a ≠ 0) : ∃ ω, X ω = a ∧ μ.prob ω ≠ 0 := by
  by_contra hne
  refine h (Finset.sum_eq_zero fun ω _ => ?_)
  split_ifs with hω
  · by_contra h'
    exact hne ⟨ω, hω, h'⟩
  · rfl

/-- Under an injective map, the law of `f ∘ X` at `f a` is the law of `X` at `a`. -/
theorem law_comp_apply_of_injective (μ : FinDist Ω) (X : Ω → α) {f : α → β}
    (hf : Function.Injective f) (a : α) : (μ.law (f ∘ X)).prob (f a) = (μ.law X).prob a := by
  simp [law_prob, hf.eq_iff]

omit [Fintype α] [DecidableEq α] in
/-- The law of `f ∘ X` vanishes outside the range of `f`. -/
theorem law_comp_apply_of_not_mem_range (μ : FinDist Ω) (X : Ω → α) {f : α → β} {b : β}
    (hb : b ∉ Set.range f) : (μ.law (f ∘ X)).prob b = 0 :=
  Finset.sum_eq_zero fun ω _ => ite_eq_right fun h => hb ⟨X ω, h⟩

/-- The product of two distributions: independent draws. -/
noncomputable def prod (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  prob p := μ.prob p.1 * ν.prob p.2
  nonneg p := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, ν.sum_eq_one, μ.sum_eq_one]

omit [DecidableEq α] [DecidableEq β] in
theorem prod_prob (μ : FinDist α) (ν : FinDist β) (p : α × β) :
    (μ.prod ν).prob p = μ.prob p.1 * ν.prob p.2 := rfl

end FinDist

/-- A `PMF` on a finite type, as a `FinDist`. -/
noncomputable def FinDist.ofPMF {Ω : Type*} [Fintype Ω] (p : PMF Ω) : FinDist Ω where
  prob ω := (p ω).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_eq_one := by
    have h := p.tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun ω _ => p.apply_ne_top ω, h, ENNReal.toReal_one]

end CommunicationComplexity
