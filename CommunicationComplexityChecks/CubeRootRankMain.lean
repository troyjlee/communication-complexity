import CommunicationComplexity

/-!
# Sanity checks for the assembled cube-root rank bound

These examples test the last milestone of `CommunicationComplexity.Bounds.CubeRootRank`:

* `mainBound` and `preparedRectBound` prove exactly the pinned statements `MainBound` and
  `PreparedRectBound` of `Interfaces.lean`, in every pair of universes, and the weighted form
  `WeightedRectBound` follows;
* the main theorem at `0/1` rank one (a constant function on one point), where `rate 1` is
  positive, so the protocol and rectangle bounds are not vacuous there;
* the sign refinement on a two-point example: after revealing `⟨s₀, v⟩ = ±1` the posterior
  covariance kills `s₀` (`posteriorCov_signObs_mulVec`), here for a constant observation;
* the parameters of the assembly: the common scale is at least one, and the regularization
  scale `n/k` lies in `[1, n]` at the threshold `n = 2^130`.
-/

namespace CommunicationComplexityChecks.CubeRootRankMain

open CommunicationComplexity CommunicationComplexity.CubeRootRank
open Matrix

universe u v

/-! ### The headline statements -/

example : MainBound.{u, v} := mainBound

example : PreparedRectBound.{u, v} := preparedRectBound

example : WeightedRectBound.{u, v} := weightedRectBound_of_preparedRectBound preparedRectBound

/-- The two conclusions of the main theorem at `0/1` rank one: the constant function `true` on
one point has a protocol of cost at most `C (ln 2)^7` and, under the point masses, a
monochromatic rectangle of mass at least `exp(-C (ln 2)^7)`. -/
example : ∃ C : ℝ, 0 < C ∧
    (detComplexity (Problem.total fun (_ : Unit) (_ : Unit) => true) : ℝ) ≤
        C * Real.log 2 ^ 7 ∧
      ∀ (μ : FinDist Unit) (ν : FinDist Unit), ∃ (A : Set Unit) (B : Set Unit) (b : Bool),
        IsMonoRect (Problem.total fun (_ : Unit) (_ : Unit) => true) b A B ∧
          Real.exp (-(C * Real.log 2 ^ 7)) ≤ μ.eventMass A * ν.eventMass B := by
  obtain ⟨C, hC, h⟩ := mainBound.{0, 0}
  have hr : (boolMatrix ℝ fun (_ : Unit) (_ : Unit) => true).rank = 1 := by
    have e : (boolMatrix ℝ fun (_ : Unit) (_ : Unit) => true) = (1 : Matrix Unit Unit ℝ) := by
      ext i j
      simp [boolMatrix]
    rw [e, Matrix.rank_one]
    simp
  have h1 := h Unit Unit (fun _ _ => true)
  simp only [hr, le_refl, forall_const, rate_one] at h1
  exact ⟨C, hC, h1⟩

/-! ### Revealing the anchor sign -/

/-- On `Y = Bool` with `v_y = ±1` in one coordinate and `s₀ = 1`, the refined observation of a
constant observation has posterior covariance killing `s₀`. -/
example :
    posteriorCov (signObs (fun (_ : Bool) (_ : Unit) => (1 / 2 : ℝ))
        (fun y (_ : Unit) => if y then (1 : ℝ) else -1) fun _ => 1)
      (fun y (_ : Unit) => if y then (1 : ℝ) else -1) *ᵥ (fun _ => 1) = 0 :=
  posteriorCov_signObs_mulVec (fun _ _ => by norm_num) fun y => by
    cases y <;> simp [dotProduct]

/-! ### Parameters -/

example : 1 ≤ cubeScale (2 ^ 130) := one_le_cubeScale (by norm_num)

example : 1 ≤ ((2 ^ 130 : ℕ) : ℝ) / cubeK (2 ^ 130) ∧
    ((2 ^ 130 : ℕ) : ℝ) / cubeK (2 ^ 130) ≤ ((2 ^ 130 : ℕ) : ℝ) :=
  cube_reg_bounds le_rfl

end CommunicationComplexityChecks.CubeRootRankMain
