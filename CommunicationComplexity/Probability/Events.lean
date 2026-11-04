import CommunicationComplexity.Probability.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Probabilities of events

For a finite distribution `μ : FinDist Ω` and a set `S : Set Ω`, `μ.eventMass S` is the
probability of `S`: the sum of `μ.prob` over the points of `S`. The definition uses
`Set.indicator`, so statements can use arbitrary sets without decidability assumptions.

## Main definitions and results

* `FinDist.eventMass`, with `eventMass_nonneg`, `eventMass_le_one`, `eventMass_empty`,
  `eventMass_univ`, `eventMass_mono`, `eventMass_compl`;
* additivity: `eventMass_union` (disjoint sets), `eventMass_union_le`,
  `eventMass_inter_add_diff`, and `eventMass_biUnion` (finite pairwise disjoint families);
* `eventMass_law`: the probability of `S` under the law of `X` is the probability of
  `X ⁻¹' S`;
* `eventMass_uniform`: under the uniform distribution on `s`, an event has probability
  `|s ∩ S| / |s|`;
* `FinDist.mix w μ`: the mixture of the distributions `μ i` with weights `w`, itself a
  distribution on the index type, and `eventMass_mix`;
* support lemmas: a set containing the support has mass `1`, a set missing it has mass `0`, and
  intersecting with a set containing it changes nothing.
-/

namespace CommunicationComplexity

namespace FinDist

variable {Ω α : Type*} [Fintype Ω] [Fintype α]

/-- The probability of the event `S`. -/
noncomputable def eventMass (μ : FinDist Ω) (S : Set Ω) : ℝ :=
  ∑ ω, S.indicator μ.prob ω

variable (μ : FinDist Ω) {S T : Set Ω}

theorem eventMass_eq_sum_ite (S : Set Ω) [DecidablePred (· ∈ S)] :
    μ.eventMass S = ∑ ω, if ω ∈ S then μ.prob ω else 0 := by
  unfold eventMass
  exact Finset.sum_congr rfl fun ω _ => by rw [Set.indicator_apply]

theorem eventMass_coe_finset (t : Finset Ω) : μ.eventMass ↑t = ∑ ω ∈ t, μ.prob ω := by
  classical
  rw [eventMass_eq_sum_ite]
  simp only [Finset.mem_coe]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem eventMass_nonneg (S : Set Ω) : 0 ≤ μ.eventMass S :=
  Finset.sum_nonneg fun ω _ => Set.indicator_nonneg (fun ω _ => μ.nonneg ω) ω

theorem eventMass_mono (h : S ⊆ T) : μ.eventMass S ≤ μ.eventMass T :=
  Finset.sum_le_sum fun ω _ => Set.indicator_le_indicator_of_subset h μ.nonneg ω

@[simp] theorem eventMass_empty : μ.eventMass ∅ = 0 := by
  simp [eventMass]

@[simp] theorem eventMass_univ : μ.eventMass Set.univ = 1 := by
  simp [eventMass, μ.sum_eq_one]

theorem eventMass_le_one (S : Set Ω) : μ.eventMass S ≤ 1 :=
  (μ.eventMass_mono (Set.subset_univ S)).trans_eq μ.eventMass_univ

theorem eventMass_union (h : Disjoint S T) :
    μ.eventMass (S ∪ T) = μ.eventMass S + μ.eventMass T := by
  unfold eventMass
  rw [Set.indicator_union_of_disjoint h, Finset.sum_add_distrib]

theorem eventMass_union_le (S T : Set Ω) :
    μ.eventMass (S ∪ T) ≤ μ.eventMass S + μ.eventMass T := by
  have h := congrArg (fun f => ∑ ω, f ω) (Set.indicator_union_add_inter μ.prob S T)
  simp only [Pi.add_apply, Finset.sum_add_distrib] at h
  unfold eventMass
  linarith [μ.eventMass_nonneg (S ∩ T), show μ.eventMass (S ∩ T) = ∑ ω, (S ∩ T).indicator μ.prob ω
    from rfl]

theorem eventMass_inter_add_diff (S T : Set Ω) :
    μ.eventMass (S ∩ T) + μ.eventMass (S \ T) = μ.eventMass S := by
  rw [← μ.eventMass_union (Set.disjoint_sdiff_inter.symm), Set.inter_union_sdiff]

theorem eventMass_compl (S : Set Ω) : μ.eventMass Sᶜ = 1 - μ.eventMass S := by
  rw [← μ.eventMass_univ, ← Set.union_compl_self S, μ.eventMass_union disjoint_compl_right]
  ring

/-- Finite additivity over a pairwise disjoint family. -/
theorem eventMass_biUnion {ι : Type*} (s : Finset ι) (t : ι → Set Ω)
    (h : (↑s : Set ι).PairwiseDisjoint t) :
    μ.eventMass (⋃ i ∈ s, t i) = ∑ i ∈ s, μ.eventMass (t i) := by
  unfold eventMass
  rw [Finset.indicator_biUnion s t h, Finset.sum_comm]

/-- A point of positive uniform probability lies in the support set. -/
theorem mem_of_uniform_prob_ne_zero [DecidableEq Ω] {s : Finset Ω} {hs : s.Nonempty} {ω : Ω}
    (h : (uniform s hs).prob ω ≠ 0) : ω ∈ s := by
  by_contra hω
  rw [uniform_prob, ite_eq_right hω] at h
  exact h rfl

/-- Intersecting with a set containing the support does not change the mass. -/
theorem eventMass_inter_of_support
    (h : ∀ ω, μ.prob ω ≠ 0 → ω ∈ T) : μ.eventMass (S ∩ T) = μ.eventMass S := by
  classical
  unfold eventMass
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Set.indicator_apply, Set.indicator_apply]
  by_cases h0 : μ.prob ω = 0
  · split_ifs <;> simp [h0]
  · simp only [Set.mem_inter_iff, h ω h0, and_true]

/-- A set missing the support has mass `0`. -/
theorem eventMass_eq_zero_of_support 
    (h : ∀ ω, μ.prob ω ≠ 0 → ω ∉ S) : μ.eventMass S = 0 := by
  classical
  unfold eventMass
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [Set.indicator_apply]
  by_cases h0 : μ.prob ω = 0
  · split_ifs <;> simp [h0]
  · simp [h ω h0]

/-- A set containing the support has mass `1`. -/
theorem eventMass_eq_one_of_support 
    (h : ∀ ω, μ.prob ω ≠ 0 → ω ∈ T) : μ.eventMass T = 1 := by
  have := eventMass_inter_of_support μ (S := Set.univ) h
  rwa [Set.univ_inter, eventMass_univ] at this

variable [DecidableEq α]

/-- The probability of `S` under the law of `X` is the probability of `X ⁻¹' S`. -/
theorem eventMass_law (X : Ω → α) (S : Set α) : (μ.law X).eventMass S = μ.eventMass (X ⁻¹' S) := by
  classical
  rw [eventMass_eq_sum_ite, eventMass_eq_sum_ite]
  have := μ.sum_law_mul X fun a => if a ∈ S then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [this]
  rfl

omit [Fintype α] [DecidableEq α] in
/-- Under the uniform distribution on `s`, the event `S` has probability `|s ∩ S| / |s|`. -/
theorem eventMass_uniform [DecidableEq Ω] (s : Finset Ω) (hs : s.Nonempty) (S : Set Ω)
    [DecidablePred (· ∈ S)] :
    (uniform s hs).eventMass S = ((s.filter (· ∈ S)).card : ℝ) / s.card := by
  rw [eventMass_eq_sum_ite]
  have key : ∀ ω, (if ω ∈ S then (uniform s hs).prob ω else 0) =
      if ω ∈ s.filter (· ∈ S) then (s.card : ℝ)⁻¹ else 0 := by
    intro ω
    rw [uniform_prob]
    by_cases h1 : ω ∈ S <;> by_cases h2 : ω ∈ s <;> simp [h1, h2, Finset.mem_filter]
  simp only [key]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- The mixture of the distributions `μ i` with weights `w i`. -/
noncomputable def mix {ι : Type*} [Fintype ι] (w : FinDist ι) (μ : ι → FinDist Ω) : FinDist Ω where
  prob ω := ∑ i, w.prob i * (μ i).prob ω
  nonneg ω := Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((μ i).nonneg ω)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, FinDist.sum_eq_one, mul_one]

theorem mix_prob {ι : Type*} [Fintype ι] (w : FinDist ι) (μ : ι → FinDist Ω) (ω : Ω) :
    (mix w μ).prob ω = ∑ i, w.prob i * (μ i).prob ω := rfl

omit [Fintype α] [DecidableEq α] in
/-- An event has the mixed probability `∑ i, w i · μ_i(S)` under a mixture. -/
theorem eventMass_mix {ι : Type*} [Fintype ι] (w : FinDist ι) (μ : ι → FinDist Ω) (S : Set Ω) :
    (mix w μ).eventMass S = ∑ i, w.prob i * (μ i).eventMass S := by
  classical
  simp only [eventMass_eq_sum_ite, mix_prob, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp

end FinDist

end CommunicationComplexity
