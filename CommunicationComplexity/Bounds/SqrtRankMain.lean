import CommunicationComplexity.Bounds.SqrtRank
import CommunicationComplexity.Bounds.DiscrepancyAmplification
import CommunicationComplexity.Bounds.LowRankCleanup
import CommunicationComplexity.Bounds.RankDiscrepancy
import CommunicationComplexity.Bounds.NisanWigderson

/-!
# Lovett's square-root-rank bound

Every finite total Boolean function `f` has a deterministic protocol of depth at most
`C √(r + 1) log₂ (r + 2)`, where `r` is the real rank of its `±1` sign matrix and `C` is one
universal constant (`exists_hasProtocol_sqrt_rank`, the statement of `LOVETT_RANK_PLAN.md` §2).

This module discharges every pinned interface of `Bounds/SqrtRankInterfaces.lean` with the
theorem that proves it:

| Interface | Proved by | Module |
| --- | --- | --- |
| `AmplificationBound` (3) | `amplificationBound` | `Bounds/DiscrepancyAmplification.lean` |
| `RankDiscrepancyBound` (4) | `rankDiscrepancyBound` | `Bounds/RankDiscrepancy.lean` |
| `CleanupBound` | `cleanupBound` | `Bounds/LowRankCleanup.lean` |
| `SlabRankBound` | `slabRankBound` | `Bounds/LowRankCleanup.lean` |
| `DistinctRowsBound` | `distinctRowsBound` | `Bounds/LowRankCleanup.lean` |
| `NisanWigdersonBound` | `nisanWigdersonBound_of` | `Bounds/NisanWigderson.lean` |
| `LargeMonoRectBound` (7) | `largeMonoRectBound_of_ingredients` | `Bounds/LowRankRectangles.lean` |
| `SqrtRankBound` | `sqrtRankBound_of_ingredients` | `Bounds/SqrtRank.lean` |

No step assumes any of these statements; `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. The explicit constant from the ingredients is `C = 2881`.

## Main results

* `SqrtRank.nisanWigdersonBound`, `SqrtRank.largeMonoRectBound`: the protocol theorem and the
  large-rectangle guarantee, unconditionally and in every pair of universes;
* `SqrtRank.sqrtRankBound`, `exists_hasProtocol_sqrt_rank`: the target;
* `exists_hasProtocol_sqrt_rank_unshifted`: `C' √r log₂ r` for `r ≥ 2`;
* `detComplexity_le_sqrt_rank`, `exists_hasProtocol_sqrt_rank_fintype`,
  `exists_hasProtocol_sqrt_rank_boolMatrix`: the `detComplexity` form, arbitrary finite input
  types, and the existing `0/1` rank.
-/

namespace CommunicationComplexity

namespace SqrtRank

universe u v

/-- The Nisan–Wigderson protocol theorem, with the algebra of Stage 3 discharged. -/
theorem nisanWigdersonBound : NisanWigdersonBound.{u, v} :=
  nisanWigdersonBound_of (fun X Y _ _ => slabRankBound X Y)
    (fun X Y _ _ => distinctRowsBound X Y) (fun Y X _ _ => distinctRowsBound Y X)

/-- The large monochromatic rectangle guarantee (7), with (3), (4) and cleanup discharged. -/
theorem largeMonoRectBound : LargeMonoRectBound.{u, v} :=
  largeMonoRectBound_of_ingredients (fun X Y _ _ => amplificationBound X Y)
    (fun X Y _ _ => rankDiscrepancyBound X Y) (fun X Y _ _ => cleanupBound X Y)

/-- **Lovett's bound**, as the pinned target statement. -/
theorem sqrtRankBound : SqrtRankBound :=
  sqrtRankBound_of_ingredients (fun X Y _ _ => amplificationBound X Y)
    (fun X Y _ _ => rankDiscrepancyBound X Y) (fun X Y _ _ => cleanupBound X Y)
    nisanWigdersonBound

/-- The unshifted form for `r ≥ 2`. -/
theorem sqrtRankBoundUnshifted : SqrtRankBoundUnshifted :=
  sqrtRankBoundUnshifted_of sqrtRankBound

end SqrtRank

/-- **Lovett's square-root-rank bound** (`LOVETT_RANK_PLAN.md` §2): one constant `C > 0` such
that every `f : Fin m → Fin n → Bool` has a deterministic protocol of depth at most
`C √(r + 1) log₂ (r + 2)`, where `r` is the real rank of the `±1` sign matrix of `f`. -/
theorem exists_hasProtocol_sqrt_rank :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
      let r := (signMatrix f).rank
      ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
        (c : ℝ) ≤ C * Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2) :=
  SqrtRank.sqrtRankBound

/-- The unshifted form: `C' √r log₂ r` for sign-matrix rank `r ≥ 2`. -/
theorem exists_hasProtocol_sqrt_rank_unshifted :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
      let r := (signMatrix f).rank
      2 ≤ r → ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
        (c : ℝ) ≤ C * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ) :=
  SqrtRank.sqrtRankBoundUnshifted

/-- The `detComplexity` form. -/
theorem detComplexity_le_sqrt_rank :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
      (detComplexity (Problem.total f) : ℝ) ≤
        C * Real.sqrt (((signMatrix f).rank : ℝ) + 1) *
          Real.logb 2 (((signMatrix f).rank : ℝ) + 2) :=
  SqrtRank.sqrtRankBound.detComplexity_le

/-- Arbitrary finite input types. -/
theorem exists_hasProtocol_sqrt_rank_fintype :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type*) (Y : Type*) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
        (c : ℝ) ≤ C * Real.sqrt (((signMatrix f).rank : ℝ) + 1) *
          Real.logb 2 (((signMatrix f).rank : ℝ) + 2) :=
  SqrtRank.sqrtRankBound.exists_hasProtocol_fintype

/-- The same bound in terms of the rank of the existing `0/1` matrix `boolMatrix ℝ f`. -/
theorem exists_hasProtocol_sqrt_rank_boolMatrix :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
      ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
        (c : ℝ) ≤ C * Real.sqrt (((boolMatrix ℝ f).rank : ℝ) + 1) *
          Real.logb 2 (((boolMatrix ℝ f).rank : ℝ) + 2) :=
  SqrtRank.sqrtRankBound.exists_hasProtocol_boolMatrix

end CommunicationComplexity
