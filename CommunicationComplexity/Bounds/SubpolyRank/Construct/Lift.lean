import CommunicationComplexity.Bounds.SubpolyRank.Construct.Maps

/-!
# Lemma 4.1 for column types in any universe

`TwoSamples` (Lemma 4.1) is stated for index types in `Type`. `twoSamples_lift` transports it to a
column type `Y : Type v` through `Fintype.equivFin Y`: the law, the list `u` and the conditioned
laws are carried along, and the conclusion is restated as `SampleProp` for the conditioned law.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

universe v

open scoped InnerProductSpace

/-- **Lemma 4.1, reindexed** to a column type in any universe. -/
theorem twoSamples_lift (h : TwoSamples) :
    ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
      ∀ (Y : Type v) [Fintype Y] (ν : FinDist Y) (ι : Type) [Fintype ι]
        (u : Y → EuclideanSpace ℝ ι), (∀ y, ‖u y‖ ≤ 1) →
        Real.log (2 + 2 * (Module.finrank ℝ (Submodule.span ℝ (Set.range u)) : ℝ)) ≤
          1e-8 * Real.log k ^ 2 →
        ∃ (S : Set Y) (hS : 0 < ν.eventMass S),
          Real.exp (-(k * Real.log (1 + (Module.finrank ℝ (Submodule.span ℝ (Set.range u)) : ℝ))))
            ≤ ν.eventMass S ∧
          SampleProp (ν.cond S hS) u k := by
  obtain ⟨k₀, hk⟩ := h
  refine ⟨k₀, fun k hk₀ Y _ ν ι _ u hu hlog => ?_⟩
  classical
  let e : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  let ν' : FinDist (Fin (Fintype.card Y)) :=
    { prob := fun i => ν.prob (e.symm i)
      nonneg := fun i => ν.nonneg _
      sum_eq_one := by rw [← ν.sum_eq_one]; exact e.symm.sum_comp ν.prob }
  let u' : Fin (Fintype.card Y) → EuclideanSpace ℝ ι := fun i => u (e.symm i)
  have hrange : Set.range u' = Set.range u := e.symm.surjective.range_comp u
  have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range u')) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range u)) := by rw [hrange]
  have hlog' : Real.log (2 + 2 * (Module.finrank ℝ (Submodule.span ℝ (Set.range u')) : ℝ)) ≤
      1e-8 * Real.log k ^ 2 := by rw [hd]; exact hlog
  obtain ⟨S', hS', hmass, hQ⟩ := hk k hk₀ (Fin (Fintype.card Y)) ν' ι u' (fun i => hu _) hlog'
  have hev : ∀ T : Set (Fin (Fintype.card Y)), ν.eventMass (e ⁻¹' T) = ν'.eventMass T := by
    intro T
    simp only [FinDist.eventMass]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : e y ∈ T
    · rw [Set.indicator_of_mem (show y ∈ e ⁻¹' T from hy), Set.indicator_of_mem hy]
      simp [ν']
    · rw [Set.indicator_of_notMem (show y ∉ e ⁻¹' T from hy), Set.indicator_of_notMem hy]
  have hS : 0 < ν.eventMass (e ⁻¹' S') := by rw [hev]; exact hS'
  have hcond : ∀ i, (ν.cond (e ⁻¹' S') hS).prob (e.symm i) = (ν'.cond S' hS').prob i := by
    intro i
    simp only [FinDist.cond_prob]
    rw [hev]
    congr 1
    by_cases hi : i ∈ S'
    · rw [Set.indicator_of_mem (show e.symm i ∈ e ⁻¹' S' by simpa using hi),
        Set.indicator_of_mem hi]
    · rw [Set.indicator_of_notMem (show e.symm i ∉ e ⁻¹' S' by simpa using hi),
        Set.indicator_of_notMem hi]
  refine ⟨e ⁻¹' S', hS, ?_, ?_⟩
  · rw [hev, ← hd]; exact hmass
  · intro K _ _ Q hQn hind
    have h1 : ∑ y, (ν.cond (e ⁻¹' S') hS).prob y * ‖Q (tens (u y) (u y))‖ ^ 2 =
        ∑ i, (ν'.cond S' hS').prob i * ‖Q (tens (u' i) (u' i))‖ ^ 2 := by
      rw [← e.symm.sum_comp]
      exact Finset.sum_congr rfl fun i _ => by rw [hcond]
    have h2 : ∑ y, ∑ y', (ν.cond (e ⁻¹' S') hS).prob y * (ν.cond (e ⁻¹' S') hS).prob y' *
          ‖Q (tens (u y) (u y'))‖ ^ 2 =
        ∑ i, ∑ i', (ν'.cond S' hS').prob i * (ν'.cond S' hS').prob i' *
          ‖Q (tens (u' i) (u' i'))‖ ^ 2 := by
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e.symm.sum_comp]
      exact Finset.sum_congr rfl fun i' _ => by rw [hcond, hcond]
    rw [h1]
    exact hQ K Q hQn (h2 ▸ hind)

end CommunicationComplexity.SubpolyRank.Construct
