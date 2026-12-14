import CommunicationComplexity

/-!
# Sanity checks for the first milestone of the cube-root rank bound

These examples test `CommunicationComplexity.Bounds.CubeRootRank`:

* the conditional theorems take exactly the pinned hypotheses, in every pair of universes, and
  the prepared hypothesis is the weaker one;
* the rate at small arguments: `rate 0 = 0` and `rate 1 = (ln 2)^7 > 0`, so the bound at `0/1`
  rank one is not vacuous;
* weighted rectangles on degenerate inputs: a constant function has a rectangle of mass `1`
  under every product distribution (in particular under point masses), mass more than `1` is
  impossible, and the rank-only bound `2 ^ (-(r + 1))` holds with zero weights allowed;
* a rectangle found on the supports is monochromatic at every point: the definition quantifies
  over all of `A × B`.
-/

namespace CommunicationComplexityChecks.CubeRootRankReduction

open CommunicationComplexity CommunicationComplexity.CubeRootRank

universe u v

/-! ### Hypotheses and conclusions -/

example : PreparedRectBound.{u, v} → WeightedRectBound.{u, v} :=
  weightedRectBound_of_preparedRectBound

example : WeightedRectBound.{u, v} → MainBound.{u, v} := mainBound_of_weightedRectBound

example : PreparedRectBound.{u, v} → MainBound.{u, v} := mainBound_of_preparedRectBound

/-- The prepared form is the weaker hypothesis. -/
example (h : WeightedRectBound.{u, v}) : PreparedRectBound.{u, v} := by
  obtain ⟨C, n₀, hC, H⟩ := h
  exact ⟨C, n₀, hC, fun X Y _ _ f n hn hr _ _ μ ν _ _ => H X Y f n hn hr μ ν⟩

/-- The two conclusions of `MainBound` for one function, as they are used. -/
example (h : MainBound.{u, v}) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (f : X → Y → Bool), 1 ≤ (boolMatrix ℝ f).rank →
        (detComplexity (Problem.total f) : ℝ) ≤ C * rate (boolMatrix ℝ f).rank := by
  obtain ⟨C, hC, H⟩ := h
  exact ⟨C, hC, fun X Y _ _ _ _ f hr => (H X Y f hr).1⟩

/-! ### The rate -/

example : rate 0 = 0 := by simp [rate]

example : rate 1 = Real.log 2 ^ 7 := rate_one

example : 0 < rate 1 := rate_one_pos

example : rate 8 = 2 * Real.log 16 ^ 7 := by
  have h : ((8 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [rate, h]
  norm_num

/-! ### Weighted rectangles on degenerate inputs -/

/-- A constant function has a rectangle of full mass under every product distribution. -/
example {X Y : Type*} [Fintype X] [Fintype Y] (b : Bool) (μ : FinDist X) (ν : FinDist Y) :
    HasWeightedMonoRect (fun _ _ => b) μ ν 1 :=
  ⟨Set.univ, Set.univ, b, fun _ _ _ _ _ => rfl, by simp⟩

/-- No rectangle has mass more than `1`. -/
example {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) (μ : FinDist X)
    (ν : FinDist Y) {m : ℝ} (h : HasWeightedMonoRect f μ ν m) : m ≤ 1 := by
  obtain ⟨A, B, b, -, hm⟩ := h
  nlinarith [μ.eventMass_le_one A, μ.eventMass_nonneg A, ν.eventMass_le_one B,
    ν.eventMass_nonneg B]

/-- The rank-only bound, for arbitrary marginals. -/
example {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) (μ : FinDist X)
    (ν : FinDist Y) :
    HasWeightedMonoRect f μ ν ((1 / 2 : ℝ) ^ ((boolMatrix ℝ f).rank + 1)) :=
  hasWeightedMonoRect_of_rank f μ ν

/-- Monochromaticity is pointwise on the whole rectangle, including points of weight zero. -/
example {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) (μ : FinDist X)
    (ν : FinDist Y) {m : ℝ} (h : HasWeightedMonoRect f μ ν m) :
    ∃ (A : Set X) (B : Set Y) (b : Bool), (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
      m ≤ μ.eventMass A * ν.eventMass B := by
  obtain ⟨A, B, b, hmono, hm⟩ := h
  exact ⟨A, B, b, fun x hx y hy => hmono x hx y hy trivial, hm⟩

end CommunicationComplexityChecks.CubeRootRankReduction
