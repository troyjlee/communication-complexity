import CommunicationComplexity.Probability.ConditioningEntropy
import CommunicationComplexity.Probability.Uniform

/-!
# Conditioning a uniform law on the fiber of an outcome

Tools for the conditionings of Section 7 of `docs/nondeterministic.pdf` (Stage 3 of
`BOUNDED_ROUNDS_PLAN.md`), stated for any finite uniform probability space and any history
`H : Ω → ι`.

* `condAt H ω`: the uniform law conditioned on the fiber `{H = H ω}`, which has positive mass
  because it contains `ω` (`unif_eventMass_fiber_pos`). It depends only on `H ω`
  (`condAt_congr`). Conditional probabilities are ratios of counts (`law_condAt_prob_eq_card`,
  `eventMass_condAt_eq_card`).
* Total probability over the fibers (`sum_condAt_expect`, `eventMass_eq_sum_condAt`), and
  averaging a fiberwise bound over a union of fibers (`eventMass_inter_le_of_condAt`; the
  weighted form `eventMass_inter_le_mul_of_condAt` bounds `Pr(S | G)`).
* Uniformity by symmetry (`law_condAt_prob_eq_inv_card`): if any two values of `V` are exchanged
  by a bijection that preserves `G`, then `V` is uniform given `G`.
* The counting step of Lemma 7.5 (`card_filter_card_fiber_lt_le`, `eventMass_condAt_large_le`).
* Chaining of events (`eventMass_le_of_chain`), as at the end of Section 7.1.
* `law_prod_comp_swap`, `uniform_congr`: small facts about product and uniform laws.

Conditioning is only on fibers that contain the given outcome, hence of positive mass. No
statement relies on `x / 0 = 0`.
-/

namespace CommunicationComplexity

namespace FinDist

open Finset

/-! ### Product and uniform laws -/

section ProductLaws

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq γ]
  [DecidableEq δ]

/-- Under a product distribution, functions of the two coordinates, listed second coordinate
first, have the product law. -/
theorem law_prod_comp_swap (μ : FinDist α) (ν : FinDist β) (F : α → γ) (G : β → δ) :
    (μ.prod ν).law (fun p => (G p.2, F p.1)) = (ν.law G).prod (μ.law F) :=
  ext (funext fun x => by
    rw [law_prob, prod_prob, law_prob, law_prob, Fintype.sum_prod_type, Finset.sum_mul_sum,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [ite_zero_mul_ite_zero, prod_prob]
    exact if_congr (by simp [Prod.ext_iff]) (by ring) rfl)

/-- Uniform laws on equal sets are equal. -/
theorem uniform_congr {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {s t : Finset Ω} (h : s = t)
    (hs : s.Nonempty) (ht : t.Nonempty) : uniform s hs = uniform t ht :=
  ext (funext fun ω => by simp only [uniform_prob, h])

end ProductLaws

/-! ### Conditioning on the fiber of an outcome -/

section CondAt

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

/-- Under the uniform law every fiber `{H = H ω}` has positive mass: it contains `ω`. -/
theorem unif_eventMass_fiber_pos (H : Ω → ι) (ω : Ω) :
    0 < (unif Ω).eventMass {ω' | H ω' = H ω} :=
  ((unif Ω).eventMass_pos_iff _).2 ⟨ω, rfl, by rw [unif_prob]; positivity⟩

/-- **The conditional law given the history `H` at the outcome `ω`**: the uniform law on `Ω`
conditioned on the fiber `{H = H ω}`, which has positive mass (`unif_eventMass_fiber_pos`). The
paper's conditioning on `(Γ_{i−1}, M_i) = (γ_{i−1}, m_i)` is `condAt H ω` for an outcome `ω`
with `H ω = (γ_{i−1}, m_i)`. -/
noncomputable def condAt (H : Ω → ι) (ω : Ω) : FinDist Ω :=
  (unif Ω).cond {ω' | H ω' = H ω} (unif_eventMass_fiber_pos H ω)

theorem condAt_eq (H : Ω → ι) (ω : Ω) :
    condAt H ω = (unif Ω).cond {ω' | H ω' = H ω} (unif_eventMass_fiber_pos H ω) :=
  rfl

/-- `condAt H ω` depends only on `H ω`. -/
theorem condAt_congr {H : Ω → ι} {ω ω' : Ω} (h : H ω = H ω') : condAt H ω = condAt H ω' :=
  cond_congr_set _ (by rw [h]) _ _

theorem condAt_prob_of_ne {H : Ω → ι} {ω ω' : Ω} (h : H ω' ≠ H ω) : (condAt H ω).prob ω' = 0 :=
  cond_prob_of_notMem _ _ h

/-- `condAt H ω` is supported on the fiber of `ω`. -/
theorem eq_of_condAt_prob_ne_zero {H : Ω → ι} {ω ω' : Ω} (h : (condAt H ω).prob ω' ≠ 0) :
    H ω' = H ω :=
  (unif Ω).mem_of_cond_prob_ne_zero _ h

/-- Events that agree on the fiber of `ω` have the same conditional mass. -/
theorem eventMass_condAt_congr {H : Ω → ι} {ω : Ω} {S T : Set Ω}
    (h : ∀ ω', H ω' = H ω → (ω' ∈ S ↔ ω' ∈ T)) :
    (condAt H ω).eventMass S = (condAt H ω).eventMass T := by
  rw [condAt, ← eventMass_cond_inter_self _ _ S, ← eventMass_cond_inter_self _ _ T]
  congr 1
  ext ω'
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h ω' h2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(h ω' h2).2 h1, h2⟩

/-- **Total expectation** over the fibers of a history: averaging the conditional expectations
`E[g | H = H ω]` over `ω` gives `E[g]`. -/
theorem sum_condAt_expect (H : Ω → ι) (g : Ω → ℝ) :
    ∑ ω, (unif Ω).prob ω * ∑ ω', (condAt H ω).prob ω' * g ω' = ∑ ω, (unif Ω).prob ω * g ω := by
  classical
  set μ := unif Ω
  have hF : ∀ ω, 0 < μ.eventMass {ω' | H ω' = H ω} := unif_eventMass_fiber_pos H
  have hcond : ∀ ω ω', (condAt H ω).prob ω' =
      if H ω' = H ω then μ.prob ω' / μ.eventMass {x | H x = H ω} else 0 := by
    intro ω ω'
    split_ifs with h
    · exact cond_prob_of_mem _ _ h
    · exact cond_prob_of_notMem _ _ h
  have hset : ∀ ω ω', H ω' = H ω → {x | H x = H ω} = {x | H x = H ω'} := by
    intro ω ω' h
    rw [h]
  have hmass : ∀ ω', ∑ ω, (if H ω' = H ω then μ.prob ω else 0) =
      μ.eventMass {x | H x = H ω'} := by
    intro ω'
    rw [eventMass_eq_sum_ite]
    exact Finset.sum_congr rfl fun ω _ => by
      simp only [Set.mem_ofPred_eq, eq_comm]
  calc ∑ ω, μ.prob ω * ∑ ω', (condAt H ω).prob ω' * g ω'
      = ∑ ω', ∑ ω, (if H ω' = H ω then μ.prob ω else 0) *
          (μ.prob ω' / μ.eventMass {x | H x = H ω'} * g ω') := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω' _ => Finset.sum_congr rfl fun ω _ => ?_
        rw [hcond]
        split_ifs with h
        · rw [hset ω ω' h]
        · simp
    _ = ∑ ω', μ.prob ω' * g ω' * ((∑ ω, if H ω' = H ω then μ.prob ω else 0) /
          μ.eventMass {x | H x = H ω'}) := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> ring
    _ = ∑ ω, μ.prob ω * g ω := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        rw [hmass, div_self (hF ω').ne', mul_one]

/-- Random variables that agree on the fiber of `ω₀` have the same conditional law. -/
theorem law_condAt_congr {α : Type*} [Fintype α] [DecidableEq α] {H : Ω → ι} {ω₀ : Ω}
    {V V' : Ω → α} (h : ∀ ω, H ω = H ω₀ → V ω = V' ω) :
    (condAt H ω₀).law V = (condAt H ω₀).law V' :=
  ext (funext fun a => by
    simp only [law_prob]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : H ω = H ω₀
    · rw [h ω hω]
    · simp [condAt_prob_of_ne hω])

/-- Under the uniform law, a conditional probability given `H` is a ratio of counts. -/
theorem law_condAt_prob_eq_card {α : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (H : Ω → ι) (V : Ω → α) (ω : Ω) (a : α) :
    ((condAt H ω).law V).prob a =
      ((univ.filter fun ω' => H ω' = H ω ∧ V ω' = a).card : ℝ) /
        (univ.filter fun ω' => H ω' = H ω).card := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hF : (univ.filter fun ω' => H ω' = H ω).Nonempty := ⟨ω, by simp⟩
  have hF' : (0 : ℝ) < (univ.filter fun ω' => H ω' = H ω).card := by exact_mod_cast hF.card_pos
  have hmass : (unif Ω).eventMass {ω' | H ω' = H ω} =
      ((univ.filter fun ω' => H ω' = H ω).card : ℝ) / Fintype.card Ω := by
    rw [unif, eventMass_uniform]
    simp [Set.mem_ofPred_eq]
  rw [law_prob]
  have hterm : ∀ ω', (if V ω' = a then (condAt H ω).prob ω' else 0) =
      if (H ω' = H ω ∧ V ω' = a) then ((univ.filter fun ω' => H ω' = H ω).card : ℝ)⁻¹ else 0 := by
    intro ω'
    rw [condAt, cond_prob, hmass]
    by_cases h1 : H ω' = H ω <;> by_cases h2 : V ω' = a <;>
      simp [h1, h2, Set.indicator, unif_prob]
    field_simp
  simp only [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Under the uniform law, a conditional event probability given `H` is a ratio of counts. -/
theorem eventMass_condAt_eq_card [DecidableEq ι] (H : Ω → ι) (ω : Ω) (S : Set Ω)
    [DecidablePred (· ∈ S)] :
    (condAt H ω).eventMass S =
      ((univ.filter fun ω' => H ω' = H ω ∧ ω' ∈ S).card : ℝ) /
        (univ.filter fun ω' => H ω' = H ω).card := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hF : (univ.filter fun ω' => H ω' = H ω).Nonempty := ⟨ω, by simp⟩
  have hF' : (0 : ℝ) < (univ.filter fun ω' => H ω' = H ω).card := by exact_mod_cast hF.card_pos
  have hmass : (unif Ω).eventMass {ω' | H ω' = H ω} =
      ((univ.filter fun ω' => H ω' = H ω).card : ℝ) / Fintype.card Ω := by
    rw [unif, eventMass_uniform]
    simp [Set.mem_ofPred_eq]
  rw [eventMass_eq_sum_ite]
  have hterm : ∀ ω', (if ω' ∈ S then (condAt H ω).prob ω' else 0) =
      if (H ω' = H ω ∧ ω' ∈ S) then ((univ.filter fun ω' => H ω' = H ω).card : ℝ)⁻¹ else 0 := by
    intro ω'
    rw [condAt, cond_prob, hmass]
    by_cases h1 : H ω' = H ω <;> by_cases h2 : ω' ∈ S <;>
      simp [h1, h2, Set.indicator, unif_prob]
    field_simp
  simp only [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Total probability** over the fibers of a history. -/
theorem eventMass_eq_sum_condAt (H : Ω → ι) (S : Set Ω) :
    (unif Ω).eventMass S = ∑ ω, (unif Ω).prob ω * (condAt H ω).eventMass S := by
  classical
  have h := sum_condAt_expect H (fun ω => if ω ∈ S then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [eventMass_eq_sum_ite, ← h]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [eventMass_eq_sum_ite]

/-- **Averaging a conditional bound.** If `G` is a union of fibers of `H` and, on the fiber of
every `ω ∈ G`, the event `S` has conditional probability at most `δ`, then `Pr(S ∩ G) ≤ δ`. -/
theorem eventMass_inter_le_of_condAt (H : Ω → ι) {S G : Set Ω} {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : ∀ ω ω', H ω = H ω' → ω ∈ G → ω' ∈ G)
    (h : ∀ ω ∈ G, (condAt H ω).eventMass S ≤ δ) : (unif Ω).eventMass (S ∩ G) ≤ δ := by
  rw [eventMass_eq_sum_condAt H]
  calc ∑ ω, (unif Ω).prob ω * (condAt H ω).eventMass (S ∩ G) ≤ ∑ ω, (unif Ω).prob ω * δ := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ ((unif Ω).nonneg ω)
        by_cases hω : ω ∈ G
        · exact ((condAt H ω).eventMass_mono Set.inter_subset_left).trans (h ω hω)
        · rw [(condAt H ω).eventMass_eq_zero_of_support fun ω' hω' hS =>
            hω (hG _ _ (eq_of_condAt_prob_ne_zero hω') hS.2)]
          exact hδ
    _ = δ := by rw [← Finset.sum_mul, (unif Ω).sum_eq_one, one_mul]

/-- **Averaging a conditional bound, weighted.** If `G` is a union of fibers of `H` and, on the
fiber of every `ω ∈ G`, the event `S` has conditional probability at most `δ`, then
`Pr(S ∩ G) ≤ δ · Pr(G)`, i.e. `Pr(S | G) ≤ δ`. -/
theorem eventMass_inter_le_mul_of_condAt (H : Ω → ι) {S G : Set Ω} {δ : ℝ}
    (hG : ∀ ω ω', H ω = H ω' → ω ∈ G → ω' ∈ G)
    (h : ∀ ω ∈ G, (condAt H ω).eventMass S ≤ δ) :
    (unif Ω).eventMass (S ∩ G) ≤ δ * (unif Ω).eventMass G := by
  classical
  rw [eventMass_eq_sum_condAt H, eventMass_eq_sum_ite (unif Ω) G, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hω : ω ∈ G
  · rw [ite_eq_left hω, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (((condAt H ω).eventMass_mono Set.inter_subset_left).trans
      (h ω hω)) ((unif Ω).nonneg ω)
  · rw [ite_eq_right hω, mul_zero, (condAt H ω).eventMass_eq_zero_of_support fun ω' hω' hS =>
      hω (hG _ _ (eq_of_condAt_prob_ne_zero hω') hS.2), mul_zero]

end CondAt

/-! ### Uniformity by symmetry -/

section Symmetry

variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype α] [DecidableEq α]

/-- A bijection of `Ω` preserving the history `G` preserves every conditional law given `G`,
pointwise. -/
theorem condAt_prob_equiv {G : Ω → ι} (e : Ω ≃ Ω) (he : ∀ ω, G (e ω) = G ω) (ω₀ ω : Ω) :
    (condAt G ω₀).prob (e ω) = (condAt G ω₀).prob ω := by
  rw [condAt, cond_prob, cond_prob]
  by_cases h : G ω = G ω₀ <;> simp [Set.indicator, h, he, unif_prob]

/-- **Uniformity by symmetry.** If any two values of `V` can be exchanged by a bijection of `Ω`
that preserves the history `G`, then `V` is uniform given `G`. -/
theorem law_condAt_prob_eq_inv_card {G : Ω → ι} {V : Ω → α}
    (h : ∀ z z' : α, ∃ e : Ω ≃ Ω, (∀ ω, G (e ω) = G ω) ∧ ∀ ω, V (e ω) = Equiv.swap z z' (V ω))
    (ω₀ : Ω) (z : α) : ((condAt G ω₀).law V).prob z = (Fintype.card α : ℝ)⁻¹ := by
  have hconst : ∀ z z', ((condAt G ω₀).law V).prob z' = ((condAt G ω₀).law V).prob z := by
    intro z z'
    obtain ⟨e, he, hV⟩ := h z z'
    rw [law_prob, law_prob, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [condAt_prob_equiv e he, hV]
    congr 1
    exact propext ⟨fun h' => by simpa using congrArg (Equiv.swap z z') h',
      fun h' => by rw [h', Equiv.swap_apply_left]⟩
  have hsum := ((condAt G ω₀).law V).sum_eq_one
  rw [Finset.sum_congr rfl fun z' _ => hconst z z', Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

end Symmetry

/-! ### The counting step of Lemma 7.5 -/

section Counting

/-- Fibers of `H` in `s` with fewer than `θ` points cover at most `K θ` points, if `H` takes at
most `K` values on `s`. -/
theorem card_filter_card_fiber_lt_le {Ω ι : Type*} [DecidableEq ι] (s : Finset Ω) (H : Ω → ι)
    {K : ℕ} (hK : (s.image H).card ≤ K) {θ : ℝ} (hθ : 0 ≤ θ) :
    ((s.filter fun ω => ((s.filter fun ω' => H ω' = H ω).card : ℝ) < θ).card : ℝ) ≤ K * θ := by
  classical
  set T := s.filter fun ω => ((s.filter fun ω' => H ω' = H ω).card : ℝ) < θ
  have hcard : T.card = ∑ h ∈ s.image H, (T.filter fun ω => H ω = h).card :=
    Finset.card_eq_sum_card_fiberwise fun ω hω =>
      Finset.mem_image_of_mem H (Finset.mem_filter.1 hω).1
  have hterm : ∀ h ∈ s.image H, ((T.filter fun ω => H ω = h).card : ℝ) ≤ θ := by
    intro h _
    rcases (T.filter fun ω => H ω = h).eq_empty_or_nonempty with he | ⟨ω, hω⟩
    · rw [he, Finset.card_empty, Nat.cast_zero]
      exact hθ
    · obtain ⟨hωT, hωh⟩ := Finset.mem_filter.1 hω
      have hsmall := (Finset.mem_filter.1 hωT).2
      refine le_trans ?_ hsmall.le
      rw [← hωh]
      exact_mod_cast Finset.card_le_card fun ω' hω' => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hω'
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, h2⟩
  rw [hcard, Nat.cast_sum]
  calc ∑ h ∈ s.image H, ((T.filter fun ω => H ω = h).card : ℝ) ≤ ∑ _h ∈ s.image H, θ :=
        Finset.sum_le_sum hterm
    _ = (s.image H).card * θ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * θ := by gcongr

variable {Ω ι κ α : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι]
  [DecidableEq κ] [Fintype α] [DecidableEq α]

/-- **The counting step of Lemma 7.5**, for a uniform probability space. Let `H` refine a
history `G`, take at most `K` values on each fiber of `G`, and let `V` have conditional
probabilities at most `1/D` given `G`. Then the probability that some value of `V` has
conditional probability more than `K t / D` given `H` is at most `1/t`: such a fiber of `H` has
less than a `1/(K t)` fraction of its `G`-fiber, and at most `K` of them fit in each `G`-fiber.
In Lemma 7.5, `G` is the revealed `U_0, …, U_{i−2}`, `H` adds the messages of the first `i`
rounds (at most `2^c` values), `V = (A_i, B_i)`, `D = (n!)²` and `t = 2^n`. -/
theorem eventMass_condAt_large_le (G : Ω → κ) (H : Ω → ι) (V : Ω → α)
    (hHG : ∀ ω ω', H ω = H ω' → G ω = G ω') {K : ℕ}
    (hK : ∀ ω₀, ((univ.filter fun ω => G ω = G ω₀).image H).card ≤ K) {D : ℝ} (hD : 0 < D)
    (hV : ∀ ω₀ a, D * ((condAt G ω₀).law V).prob a ≤ 1) {t : ℝ} (ht : 0 < t) :
    (unif Ω).eventMass {ω | ∃ a, K * t < D * ((condAt H ω).law V).prob a} ≤ t⁻¹ := by
  classical
  set bad := {ω | ∃ a, K * t < D * ((condAt H ω).law V).prob a}
  rw [eventMass_eq_sum_condAt G]
  have hfib : ∀ ω₀, (condAt G ω₀).eventMass bad ≤ t⁻¹ := by
    intro ω₀
    set s := univ.filter fun ω => G ω = G ω₀
    have hs : (0 : ℝ) < s.card := by
      exact_mod_cast Finset.card_pos.2 (⟨ω₀, by simp [s]⟩ : s.Nonempty)
    have hK1 : 1 ≤ K := le_trans (Finset.card_pos.2 ⟨H ω₀, Finset.mem_image_of_mem H
      (by simp)⟩) (hK ω₀)
    have hKt : (0 : ℝ) < K * t := mul_pos (by exact_mod_cast hK1) ht
    rw [eventMass_condAt_eq_card]
    have hsub : (univ.filter fun ω => G ω = G ω₀ ∧ ω ∈ bad) ⊆
        s.filter fun ω => ((s.filter fun ω' => H ω' = H ω).card : ℝ) < s.card / (K * t) := by
      intro ω hω
      obtain ⟨hG, a, ha⟩ := (Finset.mem_filter.1 hω).2
      have hFH : (univ.filter fun ω' => H ω' = H ω) = s.filter fun ω' => H ω' = H ω := by
        ext ω'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
        exact ⟨fun h => ⟨(hHG _ _ h).trans hG, h⟩, fun h => h.2⟩
      have hFHpos : (0 : ℝ) < (s.filter fun ω' => H ω' = H ω).card := by
        exact_mod_cast Finset.card_pos.2
          (⟨ω, by simp [s, hG]⟩ : (s.filter fun ω' => H ω' = H ω).Nonempty)
      rw [law_condAt_prob_eq_card, hFH] at ha
      have hVa := hV ω₀ a
      rw [law_condAt_prob_eq_card] at hVa
      have hsubV : ((univ.filter fun ω' => H ω' = H ω ∧ V ω' = a).card : ℝ) ≤
          (univ.filter fun ω' => G ω' = G ω₀ ∧ V ω' = a).card := by
        exact_mod_cast Finset.card_le_card fun ω' hω' => by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hω').2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hHG _ _ h1).trans hG, h2⟩
      refine Finset.mem_filter.2 ⟨by simp [s, hG], ?_⟩
      rw [lt_div_iff₀ hKt]
      rw [mul_div_assoc', lt_div_iff₀ hFHpos] at ha
      rw [mul_div_assoc', div_le_one hs] at hVa
      nlinarith
    calc ((univ.filter fun ω => G ω = G ω₀ ∧ ω ∈ bad).card : ℝ) / s.card
        ≤ (K * (s.card / (K * t))) / s.card := by
          gcongr
          exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
            (card_filter_card_fiber_lt_le s H (hK ω₀) (by positivity))
      _ = t⁻¹ := by field_simp
  calc ∑ ω, (unif Ω).prob ω * (condAt G ω).eventMass bad ≤ ∑ ω, (unif Ω).prob ω * t⁻¹ :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfib ω) ((unif Ω).nonneg ω)
    _ = t⁻¹ := by rw [← Finset.sum_mul, (unif Ω).sum_eq_one, one_mul]

end Counting

/-! ### Chaining -/

section Chain

variable {Ω : Type*} [Fintype Ω]

/-- **Chaining** (end of Section 7.1). If `Pr(E_0) = 0` and
`Pr(E_i ∧ ¬E_{i−1} ∧ ¬E'_i) ≤ β` for `1 ≤ i ≤ k`, then
`Pr(E_k) ≤ ∑_{i=1}^{k} Pr(E'_i) + k β`, from
`Pr(E_i) ≤ Pr(E_i ∧ ¬E_{i−1} ∧ ¬E'_i) + Pr(E'_i) + Pr(E_{i−1})`. -/
theorem eventMass_le_of_chain (μ : FinDist Ω) (E E' : ℕ → Set Ω) {β : ℝ}
    (h0 : μ.eventMass (E 0) = 0) (k : ℕ)
    (hstep : ∀ i, 1 ≤ i → i ≤ k → μ.eventMass (E i ∩ (E (i - 1))ᶜ ∩ (E' i)ᶜ) ≤ β) :
    μ.eventMass (E k) ≤ ∑ i ∈ Finset.range k, μ.eventMass (E' (i + 1)) + k * β := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hsub : E (k + 1) ⊆ (E (k + 1) ∩ (E k)ᶜ ∩ (E' (k + 1))ᶜ) ∪ E k ∪ E' (k + 1) := by
      intro ω hω
      by_cases h1 : ω ∈ E k
      · exact Or.inl (Or.inr h1)
      · by_cases h2 : ω ∈ E' (k + 1)
        · exact Or.inr h2
        · exact Or.inl (Or.inl ⟨⟨hω, h1⟩, h2⟩)
    have h1 := hstep (k + 1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at h1
    have h2 := ih fun i hi hik => hstep i hi (by omega)
    calc μ.eventMass (E (k + 1))
        ≤ μ.eventMass ((E (k + 1) ∩ (E k)ᶜ ∩ (E' (k + 1))ᶜ) ∪ E k ∪ E' (k + 1)) :=
          μ.eventMass_mono hsub
      _ ≤ μ.eventMass ((E (k + 1) ∩ (E k)ᶜ ∩ (E' (k + 1))ᶜ) ∪ E k) +
            μ.eventMass (E' (k + 1)) := μ.eventMass_union_le _ _
      _ ≤ μ.eventMass (E (k + 1) ∩ (E k)ᶜ ∩ (E' (k + 1))ᶜ) + μ.eventMass (E k) +
            μ.eventMass (E' (k + 1)) := by
          gcongr
          exact μ.eventMass_union_le _ _
      _ ≤ ∑ i ∈ Finset.range (k + 1), μ.eventMass (E' (i + 1)) + ((k + 1 : ℕ) : ℝ) * β := by
          rw [Finset.sum_range_succ]
          push_cast
          linarith

end Chain

end FinDist

end CommunicationComplexity
