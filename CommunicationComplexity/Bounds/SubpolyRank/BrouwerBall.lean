import CommunicationComplexity.Bounds.SubpolyRank.Interfaces
import CommunicationComplexity.Analysis.Brouwer.FixedPoint

/-!
# Brouwer's fixed-point theorem for the ball of `ℝⁿ`

The pinned statement `BrouwerBall` (`Interfaces.lean`), which §4.4 of Luo's paper uses, holds:
a map of `EuclideanSpace ℝ (Fin n)` that is continuous on the closed unit ball and maps it into
itself has a fixed point in it. This is the case `E = EuclideanSpace ℝ (Fin n)` of
`Brouwer.exists_fixedPoint_closedBall_one`, proved in `CommunicationComplexity/Analysis/Brouwer/`
by the analytic route (smooth approximation, a retraction along rays, and the volume argument
against a `C¹` retraction of the ball onto the sphere).
-/

namespace CommunicationComplexity.SubpolyRank

/-- **Brouwer's fixed-point theorem for the closed unit ball of `ℝⁿ`**, the pinned statement
`BrouwerBall`. -/
theorem brouwerBall : BrouwerBall := fun _ g hg hmaps =>
  Brouwer.exists_fixedPoint_closedBall_one g hg hmaps

end CommunicationComplexity.SubpolyRank
