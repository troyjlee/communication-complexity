import CommunicationComplexity.Bounds.SqrtRankMain
import CommunicationComplexity.Probability.Events

/-!
# Target statements for the Song–Zhang cube-root rank bound

This file states, but does not prove, the target of `docs/plans/CUBE_ROOT_RANK_PLAN.md` and the
analytic statement it is reduced to. Each is a `Prop`-valued definition, so nothing here is
assumed. The `*_iff` theorems restate the definitions by `Iff.rfl`, so that `lean-loop` protects
the statement text.

Throughout, the rank is the real rank of the **`0/1`** matrix `boolMatrix ℝ f`, as in the paper,
and `rate r = r^{1/3} (ln (2r))^7`. A product distribution is a pair of marginals
`μ : FinDist X`, `ν : FinDist Y`; the mass of a rectangle `A × B` is
`μ.eventMass A * ν.eventMass B`. Zero weights are allowed. A rectangle is monochromatic
pointwise on all of `A × B` (`IsMonoRect (Problem.total f) b A B`), not only on the supports.

| Definition | Statement |
| --- | --- |
| `HasWeightedMonoRect f μ ν m` | a monochromatic rectangle of `μ ⊗ ν`-mass at least `m` |
| `MainBound` | the paper's main theorem: `D(f) ≤ C · rate r` and rectangle mass `≥ exp(-C · rate r)` under every product law, for rank `r ≥ 1` |
| `WeightedRectBound` | the paper's rectangle lemma: for `n ≥ n₀` and rank at most `n`, mass `≥ exp(-C · rate n)` under every product law |
| `PreparedRectBound` | the same, only for marginals of full support and matrices with distinct rows and distinct columns |

`WeightedRectBound` and `PreparedRectBound` carry an upper bound `n` on the rank, not the rank
itself: restricting to supports and merging duplicate rows and columns can lower the rank, even
to that of a constant matrix, and the paper's parameters are functions of `n`.

`Bounds/CubeRootRank/Reduction.lean` proves
`PreparedRectBound → WeightedRectBound → MainBound`, and `ProductRectangle.lean` proves
`PreparedRectBound` (`preparedRectBound`), hence `MainBound` (`mainBound`).
-/

namespace CommunicationComplexity.CubeRootRank

universe u v

/-- The rate `H(r) = r^{1/3} (ln (2r))^7`. -/
noncomputable def rate (r : ℕ) : ℝ :=
  (r : ℝ) ^ (1 / 3 : ℝ) * (Real.log (2 * (r : ℝ))) ^ 7

theorem rate_def (r : ℕ) :
    rate r = (r : ℝ) ^ (1 / 3 : ℝ) * (Real.log (2 * (r : ℝ))) ^ 7 := rfl

/-- `f` has a monochromatic rectangle `A × B` of mass at least `m` under the product of `μ` and
`ν`. -/
def HasWeightedMonoRect {X : Type*} {Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (μ : FinDist X) (ν : FinDist Y) (m : ℝ) : Prop :=
  ∃ (A : Set X) (B : Set Y) (b : Bool),
    IsMonoRect (Problem.total f) b A B ∧ m ≤ μ.eventMass A * ν.eventMass B

theorem hasWeightedMonoRect_iff {X : Type*} {Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (μ : FinDist X) (ν : FinDist Y) (m : ℝ) :
    HasWeightedMonoRect f μ ν m ↔
      ∃ (A : Set X) (B : Set Y) (b : Bool),
        IsMonoRect (Problem.total f) b A B ∧ m ≤ μ.eventMass A * ν.eventMass B :=
  Iff.rfl

/-- **The cube-root rank bound** (Song–Zhang, main theorem). One absolute constant `C > 0`: every
total Boolean function `f` on nonempty finite types whose `0/1` matrix has real rank `r ≥ 1` has
deterministic (public-output) complexity at most `C · rate r`, and under every product
distribution it has a monochromatic rectangle of mass at least `exp(-C · rate r)`. -/
def MainBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
      [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
      let r := (boolMatrix ℝ f).rank
      1 ≤ r →
        (detComplexity (Problem.total f) : ℝ) ≤ C * rate r ∧
        ∀ (μ : FinDist X) (ν : FinDist Y),
          ∃ (A : Set X) (B : Set Y) (b : Bool),
            IsMonoRect (Problem.total f) b A B ∧
            Real.exp (-(C * rate r)) ≤ μ.eventMass A * ν.eventMass B

theorem mainBound_iff :
    MainBound.{u, v} ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
          [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
          let r := (boolMatrix ℝ f).rank
          1 ≤ r →
            (detComplexity (Problem.total f) : ℝ) ≤ C * rate r ∧
            ∀ (μ : FinDist X) (ν : FinDist Y),
              ∃ (A : Set X) (B : Set Y) (b : Bool),
                IsMonoRect (Problem.total f) b A B ∧
                Real.exp (-(C * rate r)) ≤ μ.eventMass A * ν.eventMass B :=
  Iff.rfl

/-- **A monochromatic rectangle under every product law** (Song–Zhang, the rectangle lemma).
There are an absolute constant `C > 0` and a threshold `n₀` such that for every `n ≥ n₀`, every
total Boolean function whose `0/1` matrix has real rank at most `n`, and every product
distribution, some monochromatic rectangle has mass at least `exp(-C · rate n)`. -/
def WeightedRectBound : Prop :=
  ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
      n₀ ≤ n → (boolMatrix ℝ f).rank ≤ n →
        ∀ (μ : FinDist X) (ν : FinDist Y),
          HasWeightedMonoRect f μ ν (Real.exp (-(C * rate n)))

theorem weightedRectBound_iff :
    WeightedRectBound.{u, v} ↔
      ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
        ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
          n₀ ≤ n → (boolMatrix ℝ f).rank ≤ n →
            ∀ (μ : FinDist X) (ν : FinDist Y),
              HasWeightedMonoRect f μ ν (Real.exp (-(C * rate n))) :=
  Iff.rfl

/-- **The rectangle lemma after preparation.** The statement of `WeightedRectBound` restricted
to marginals of full support and to functions with pairwise distinct rows and pairwise distinct
columns. This is the form in which the paper's proof starts, after restricting to the positive
supports and merging identical rows and columns. -/
def PreparedRectBound : Prop :=
  ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
      n₀ ≤ n → (boolMatrix ℝ f).rank ≤ n →
        Function.Injective f → Function.Injective (fun y x => f x y) →
          ∀ (μ : FinDist X) (ν : FinDist Y),
            (∀ x, 0 < μ.prob x) → (∀ y, 0 < ν.prob y) →
              HasWeightedMonoRect f μ ν (Real.exp (-(C * rate n)))

theorem preparedRectBound_iff :
    PreparedRectBound.{u, v} ↔
      ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
        ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
          n₀ ≤ n → (boolMatrix ℝ f).rank ≤ n →
            Function.Injective f → Function.Injective (fun y x => f x y) →
              ∀ (μ : FinDist X) (ν : FinDist Y),
                (∀ x, 0 < μ.prob x) → (∀ y, 0 < ν.prob y) →
                  HasWeightedMonoRect f μ ν (Real.exp (-(C * rate n))) :=
  Iff.rfl

end CommunicationComplexity.CubeRootRank
