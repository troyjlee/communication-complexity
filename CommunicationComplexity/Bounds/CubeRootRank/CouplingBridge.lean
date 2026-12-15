import CommunicationComplexity.Bounds.CubeRootRank.Prediction
import CommunicationComplexity.Bounds.CubeRootRank.ProjectionOverlap

/-!
# The two Gaussian couplings agree

`Prediction.lean` (the lemma "Simultaneous conditional-variance bounds") and
`ProjectionOverlap.lean` (the lemma "A scale with overlapping row projections") each define the
coupling `π_{xy} = ((K^{1/2})_{xy})²` of the paper for the kernel
`K_{xy} = √μ_x √μ_y exp(-a ‖w_x - w_y‖²)`: the first as `obsCoupling μ w L` at
`a = 1 / (2L)`, the second as `coupling μ c z` at `a = c`. This file shows that they are the
same matrix, so that results about one apply to the other.

## Results

* `obsKernel_eq_couplingKernel`: `obsKernel μ w L = couplingKernel μ (1 / (2L)) w`.
* `obsCoupling_eq_coupling`: `obsCoupling μ w L = coupling μ (1 / (2L)) w`.

Both hold for every `μ`, `w` and `L`; no positivity is needed, since the two definitions are
written with the same square roots and the same Gaussian kernel.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Type*} [NormedAddCommGroup E]

omit [Fintype Y] [DecidableEq Y] in
/-- The kernel of the observation is the kernel of the coupling at `c = 1 / (2L)`. -/
theorem obsKernel_eq_couplingKernel (μ : Y → ℝ) (w : Y → E) (L : ℝ) :
    obsKernel μ w L = couplingKernel μ (1 / (2 * L)) w := by
  ext x y
  simp [obsKernel, couplingKernel, hadamard_apply, vecMulVec_apply, gaussGram_apply]

/-- **The two couplings agree**: `obsCoupling μ w L = coupling μ (1 / (2L)) w`. -/
theorem obsCoupling_eq_coupling (μ : Y → ℝ) (w : Y → E) (L : ℝ) :
    obsCoupling μ w L = coupling μ (1 / (2 * L)) w := by
  funext x y
  simp only [obsCoupling, obsRoot, coupling, obsKernel_eq_couplingKernel]

end CommunicationComplexity.CubeRootRank
