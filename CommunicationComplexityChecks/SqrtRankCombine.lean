import CommunicationComplexity

/-!
# Sanity checks for the conditional combination steps (Stages 5 and 7)

These examples test `CommunicationComplexity.Bounds.LowRankRectangles` and
`CommunicationComplexity.Bounds.SqrtRank`:

* the hypotheses of the combination theorems are exactly the pinned statements of
  `Bounds/SqrtRankInterfaces.lean`, at the advertised universes;
* the exponent `q = lowRankRectExponent` at small ranks: `q(0) = 8`, `q(1) = 56`, `q(4) = 202`;
* at `r = 1` the exponent is tight to one bit: `192 · 4^24 = 3 · 2^54` lies strictly between
  `2^55` and `2^56`;
* the phase map `k ↦ ⌊3k/4⌋` at small `k`, and the concrete depth function `sqrtRankDepth 2880`
  satisfies the recurrence of `NisanWigdersonBound` for the concrete exponent.
-/

namespace CommunicationComplexityChecks.SqrtRankCombine

open CommunicationComplexity CommunicationComplexity.SqrtRank

/-! ### The hypotheses are the pinned statements -/

example (X Y : Type) [Fintype X] [Fintype Y] :
    AmplificationBound X Y → RankDiscrepancyBound X Y →
      (∀ (A : Finset X) (B : Finset Y), CleanupBound A B) → ExplicitMonoRectBound X Y :=
  explicitMonoRectBound_of X Y

example : (∀ (X Y : Type) [Fintype X] [Fintype Y], ExplicitMonoRectBound X Y) →
    LargeMonoRectBound.{0, 0} :=
  largeMonoRectBound_of

-- The Stage 5 composition works in any universes.
universe u v in
example :
    (∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y], AmplificationBound X Y) →
      (∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y], RankDiscrepancyBound X Y) →
        (∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y], CleanupBound X Y) →
          LargeMonoRectBound.{u, v} :=
  largeMonoRectBound_of_ingredients

example : LargeMonoRectBound.{0, 0} → NisanWigdersonBound.{0, 0} → SqrtRankBound :=
  sqrtRankBound_of

example : SqrtRankBound → SqrtRankBoundUnshifted :=
  sqrtRankBoundUnshifted_of

example :
    (∀ (X Y : Type) [Fintype X] [Fintype Y], AmplificationBound X Y) →
      (∀ (X Y : Type) [Fintype X] [Fintype Y], RankDiscrepancyBound X Y) →
        (∀ (X Y : Type) [Fintype X] [Fintype Y], CleanupBound X Y) →
          NisanWigdersonBound.{0, 0} → SqrtRankBound :=
  sqrtRankBound_of_ingredients

/-! ### The exponent at small ranks -/

example : lowRankRectExponent 0 = 8 := by
  norm_num [lowRankRectExponent]

theorem lowRankRectExponent_one : lowRankRectExponent 1 = 56 := by
  norm_num [lowRankRectExponent, Nat.clog_one_right]

example : lowRankRectExponent 4 = 202 := by
  have hs : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc : Nat.clog 2 4 = 2 := by
    rw [show 4 = 2 ^ 2 by norm_num, Nat.clog_pow 2 2 one_lt_two]
  unfold lowRankRectExponent
  rw [hs, hc]
  norm_num

-- The bound `q(r) ≤ 110 √(r+1) log₂(r+2)` at `r = 0` reads `8 ≤ 110`.
example : (lowRankRectExponent 0 : ℝ) ≤ 110 * Real.sqrt ((0 : ℕ) + 1) * Real.logb 2 ((0 : ℕ) + 2) :=
  lowRankRectExponent_le 0

/-! ### Tightness at `r = 1` -/

-- The explicit fraction at `r = 1` is `1/(192 · 4^24)`, and `2^56` covers it.
example : (192 : ℝ) * 4 ^ 24 ≤ 2 ^ lowRankRectExponent 1 := by
  have h := lowRank_explicit_le_two_pow (r := 1) le_rfl
  norm_num at h ⊢
  exact h

-- One bit less would not: `2^55 < 192 · 4^24`.
example : (2 : ℝ) ^ (lowRankRectExponent 1 - 1) < 192 * 4 ^ 24 := by
  rw [lowRankRectExponent_one]
  norm_num

/-! ### The recurrence -/

-- The phase map strictly decreases the rank bound from `k ≥ 2`, and reaches `1` from `2`.
example : 3 * 2 / 4 = 1 := rfl
example : 3 * 3 / 4 = 2 := rfl
example : 3 * 4 / 4 = 3 := rfl
example (k : ℕ) (hk : 2 ≤ k) : 3 * k / 4 < k := by omega

-- The square-root gain at `k = 2`: `√2 ≤ (11/12) √3`.
example : Real.sqrt (((3 * 2 / 4 : ℕ) : ℝ) + 1) ≤ 11 / 12 * Real.sqrt (((2 : ℕ) : ℝ) + 1) :=
  sqrtRank_sqrt_three_quarters_le le_rfl

-- With the concrete exponent (`C₁ = 110`), `D = sqrtRankDepth 2880` satisfies the recurrence of
-- `NisanWigdersonBound`.
example :
    2 ≤ sqrtRankDepth 2880 1 ∧
      ∀ k : ℕ, 2 ≤ k →
        sqrtRankDepth 2880 (3 * k / 4) + 2 * lowRankRectExponent k + 2 * Nat.clog 2 (k + 1) +
            16 ≤ sqrtRankDepth 2880 k := by
  have h := sqrtRankDepth_recurrence lowRankRectExponent_le
  rwa [show (24 * 110 + 240 : ℝ) = 2880 by norm_num] at h

/-! ### The unconditional theorem (Stage 7) -/

-- Every pinned interface is discharged: the target holds with nothing assumed.
example : SqrtRankBound := sqrtRankBound
example : SqrtRankBoundUnshifted := sqrtRankBoundUnshifted
example : NisanWigdersonBound.{0, 0} := nisanWigdersonBound
example : LargeMonoRectBound.{0, 0} := largeMonoRectBound

-- The final statement in the plan's words, instantiated: equality on `Fin 2` (sign-matrix rank
-- one) has a protocol within the bound for the universal constant.
example : ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ,
    HasProtocol (Problem.total fun (x y : Fin 2) => decide (x = y)) c ∧
      (c : ℝ) ≤ C * Real.sqrt (((signMatrix fun (x y : Fin 2) => decide (x = y)).rank : ℝ) + 1) *
        Real.logb 2 (((signMatrix fun (x y : Fin 2) => decide (x = y)).rank : ℝ) + 2) := by
  obtain ⟨C, hC, h⟩ := CommunicationComplexity.exists_hasProtocol_sqrt_rank
  exact ⟨C, hC, h 2 2 _⟩

end CommunicationComplexityChecks.SqrtRankCombine
