import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Brouwer's fixed-point theorem: the three parts of the analytic proof

This file states the three parts of the analytic proof of Brouwer's fixed-point theorem for the
closed unit ball `B` of a real inner product space `E`, and proves the theorem for `B` from them
(`exists_fixedPoint_of_parts`). Each part is a `Prop`-valued definition with an `Iff.rfl`
restatement; nothing is assumed. The parts are stated for every real inner product space and
proved in the sibling files, step 2 for every real inner product space and steps 1 and 3 for
finite-dimensional ones:

* `SmoothApprox E` (step 1, `smoothApprox` in `SmoothApprox.lean`): a continuous self-map of `B`
  without fixed points can be replaced by a `C¹` map of `E` that maps `B` into the open unit ball
  and still has no fixed point on `B`. This is the Stone–Weierstrass theorem.
* `C1RetractionOfFixedPointFree E` (step 2, `c1RetractionOfFixedPointFree` in
  `Retraction.lean`): such a `C¹` map gives a retraction `F` of `B` onto the unit sphere that is
  `C¹` on an open set containing `B`: `F(x)` is the point where the ray from `h(x)` through `x`
  leaves the ball.
* `NoC1Retraction E` (step 3, `noC1Retraction` in `NoRetraction.lean`): no such retraction
  exists. The proof differentiates `‖F‖² = 1` to get `det DF = 0` on `B`, and compares this with
  the change of variables for the injective maps `x ↦ x + t (F x - x)`, `t` small, which map `B`
  onto `B`: `∫_B det (1 + t (DF - 1))` is a polynomial in `t` that equals `vol B` for small
  `t > 0`, hence at `t = 1`, where it is `0`.

Steps 1 and 2 are steps of a proof by contradiction: once the theorem is proved, their hypotheses
(a self-map of `B` without fixed points) are never met in finite dimension. Their reusable content
is in the general lemmas they are proved from, `exists_contDiff_near` (smooth approximation on
compact sets) and `norm_add_root_smul_eq_one`.
-/

namespace CommunicationComplexity.Brouwer

open Metric Set

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Step 1.** A continuous self-map `g` of the closed unit ball without fixed points has a
`C¹` replacement `h : E → E` that maps the closed unit ball into the open unit ball and has no
fixed point on the closed unit ball. -/
def SmoothApprox : Prop :=
  ∀ g : E → E, ContinuousOn g (closedBall 0 1) → MapsTo g (closedBall 0 1) (closedBall 0 1) →
    (∀ x ∈ closedBall (0 : E) 1, g x ≠ x) →
    ∃ h : E → E, ContDiff ℝ 1 h ∧ ∀ x ∈ closedBall (0 : E) 1, ‖h x‖ < 1 ∧ h x ≠ x

theorem smoothApprox_iff :
    SmoothApprox E ↔
      ∀ g : E → E, ContinuousOn g (closedBall 0 1) →
        MapsTo g (closedBall 0 1) (closedBall 0 1) →
        (∀ x ∈ closedBall (0 : E) 1, g x ≠ x) →
        ∃ h : E → E, ContDiff ℝ 1 h ∧ ∀ x ∈ closedBall (0 : E) 1, ‖h x‖ < 1 ∧ h x ≠ x :=
  Iff.rfl

/-- **Step 2.** A `C¹` map `h : E → E` that maps the closed unit ball into the open unit ball and
has no fixed point on the closed unit ball gives a map `F`, `C¹` on an open set `U` containing
the closed unit ball, that maps the closed unit ball into the unit sphere and fixes every point
of the sphere. -/
def C1RetractionOfFixedPointFree : Prop :=
  ∀ h : E → E, ContDiff ℝ 1 h → (∀ x ∈ closedBall (0 : E) 1, ‖h x‖ < 1 ∧ h x ≠ x) →
    ∃ (U : Set E) (F : E → E), IsOpen U ∧ closedBall (0 : E) 1 ⊆ U ∧ ContDiffOn ℝ 1 F U ∧
      MapsTo F (closedBall 0 1) (sphere 0 1) ∧ ∀ x ∈ sphere (0 : E) 1, F x = x

theorem c1RetractionOfFixedPointFree_iff :
    C1RetractionOfFixedPointFree E ↔
      ∀ h : E → E, ContDiff ℝ 1 h → (∀ x ∈ closedBall (0 : E) 1, ‖h x‖ < 1 ∧ h x ≠ x) →
        ∃ (U : Set E) (F : E → E), IsOpen U ∧ closedBall (0 : E) 1 ⊆ U ∧ ContDiffOn ℝ 1 F U ∧
          MapsTo F (closedBall 0 1) (sphere 0 1) ∧ ∀ x ∈ sphere (0 : E) 1, F x = x :=
  Iff.rfl

/-- **Step 3: no `C¹` retraction.** No map `F`, `C¹` on an open set `U` containing the closed
unit ball, maps the closed unit ball into the unit sphere and fixes every point of the sphere. -/
def NoC1Retraction : Prop :=
  ∀ (U : Set E) (F : E → E), IsOpen U → closedBall (0 : E) 1 ⊆ U → ContDiffOn ℝ 1 F U →
    MapsTo F (closedBall 0 1) (sphere 0 1) → (∀ x ∈ sphere (0 : E) 1, F x = x) → False

theorem noC1Retraction_iff :
    NoC1Retraction E ↔
      ∀ (U : Set E) (F : E → E), IsOpen U → closedBall (0 : E) 1 ⊆ U → ContDiffOn ℝ 1 F U →
        MapsTo F (closedBall 0 1) (sphere 0 1) → (∀ x ∈ sphere (0 : E) 1, F x = x) → False :=
  Iff.rfl

variable {E}

/-- **Brouwer's fixed-point theorem for the closed unit ball, from the three parts.** -/
theorem exists_fixedPoint_of_parts (h₁ : SmoothApprox E) (h₂ : C1RetractionOfFixedPointFree E)
    (h₃ : NoC1Retraction E) (g : E → E) (hg : ContinuousOn g (closedBall 0 1))
    (hmaps : MapsTo g (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : E) 1, g x = x := by
  by_contra hfix
  push Not at hfix
  obtain ⟨h, hh, hhB⟩ := h₁ g hg hmaps hfix
  obtain ⟨U, F, hU, hBU, hF, hFS, hFid⟩ := h₂ h hh hhB
  exact h₃ U F hU hBU hF hFS hFid

end CommunicationComplexity.Brouwer
