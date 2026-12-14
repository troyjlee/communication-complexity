# Formalizing the Song–Zhang cube-root rank bound

The main new theorem to formalize is Lemma 3.13. It gives a monochromatic rectangle of large mass for **every product distribution**. The repository's Nisan–Wigderson theorem turns its uniform specialization into a deterministic protocol. Proving this implication first gives the analytic work a precise target. [Song and Zhang, Lemma 3.13](https://hexagonmath.org/pdf/2612.01226v1#page=26) · [Authors’ proof source](https://hexagonmath.org/api/v1/works/2612.01226v1/source?path=20_proof.tex)

## The Lean target

Let $H(r)=r^{1/3}(\ln(2r))^7$. A single absolute constant bounds the public-output deterministic cost by $C H(r)$ bits and guarantees rectangle mass at least $\exp(-C H(r))$. The paper takes $r$ to be the real rank of the **0/1** matrix. The following proposed declaration type-checks against the project pin. [Theorem 3.1, p. 6](https://hexagonmath.org/pdf/2612.01226v1#page=6)

```lean
import CommunicationComplexity.Bounds.SqrtRankMain
import CommunicationComplexity.Probability.Events

namespace CommunicationComplexity.CubeRootRank

universe u v

noncomputable def rate (r : ℕ) : ℝ :=
  (r : ℝ) ^ (1 / 3 : ℝ) * (Real.log (2 * (r : ℝ))) ^ 7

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

end CommunicationComplexity.CubeRootRank
```

The rectangle is pointwise monochromatic on $A\times B$. Zero weights are allowed in either marginal. The implementation should export the rectangle and protocol conclusions separately, then combine their constants by taking a maximum.

## First milestone — turn weighted rectangles into protocols

**Status: done.** `Bounds/CubeRootRank/Interfaces.lean` pins `MainBound` and the rectangle lemma in two forms, `WeightedRectBound` (rank at most $n\ge n_0$, every product law) and `PreparedRectBound` (the same for full-support marginals and distinct rows and columns). `Bounds/CubeRootRank/Reduction.lean` proves `PreparedRectBound → WeightedRectBound → MainBound`. The analytic milestones must prove `PreparedRectBound`.

Prove a conditional Lean theorem with the weighted rectangle conclusion as its sole mathematical hypothesis. This milestone can be completed before the analytic estimates.

1. **Handle small ranks and support.** Apply `exists_finset_card_le_rank_cols_determine_rows` to `boolMatrix ℝ f` and to its transpose. This gives at most $2^r$ distinct rows and $2^r$ distinct columns. A heaviest row class and its majority output under the column law give a rectangle of mass at least $2^{-(r+1)}$. This absorbs every $1\le r<n_0$ into one constant when Lemma 3.13 supplies the result for $r\ge n_0$. Boolean rank zero gives a constant-zero matrix. For compression under a product law, first restrict to the positive supports, push each marginal to its classes, then pull the rectangle back inside those supports. Prove equality of the masses and pointwise monochromaticity. [Coordinate separation and row representatives](../../CommunicationComplexity/LinearAlgebra/LowRankAlgebra.lean) · [Mass under a pushforward](../../CommunicationComplexity/Probability/Events.lean)
2. **Produce the exact rectangle exponent expected by Lean.** Write $C_R$ for the all-ranks rectangle constant and set $q(s)=\lceil C_R H(s+1)/\ln 2\rceil$. Given sign-matrix rank at most $s$, Boolean rank is at most $s+1$. Apply the weighted theorem to the uniform marginals, use monotonicity of $H$ on $[1,\infty)$, and clear the two cardinality denominators. The goal is `SqrtRank.IsMonoRectExponent q`, including its quantification over all finite input types and hence all submatrices. Empty input types satisfy its cardinality inequality directly. [Both rank inequalities](../../CommunicationComplexity/LinearAlgebra/SignMatrix.lean) · [Uniform event mass](../../CommunicationComplexity/Bounds/LowRankRectangles.lean) · [Exact exponent interface](../../CommunicationComplexity/Bounds/SqrtRankInterfaces.lean)
3. **Pay for one phase at its current rank.** Use `SqrtRank.nisanWigdersonBound`. Its precise inputs are $2\le D(1)$ and, for $s\ge2$,

   $$
   D(\lfloor3s/4\rfloor)+2q(s)+2\lceil\log_2(s+1)\rceil+16\ \le\ D(s).
   $$

   Take $D(s)=\lceil B H(s+1)\rceil$. For $j=\lfloor3s/4\rfloor$, the integer inequality $6(j+1)\le5(s+1)$ gives $H(j+1)\le(5/6)^{1/3}H(s+1)$. Its fixed slack covers the phase cost and rounding for large enough $B$. Apply the protocol theorem at $s=r+1$ using the opposite rank inequality. Since $r+2\le3r$ for $r\ge1$, $H(r+2)\le c H(r)$ for an absolute $c$. Apply `detComplexity_le` to the resulting protocol. This calculation preserves the seventh power of the logarithm. [Proved protocol theorem](../../CommunicationComplexity/Bounds/SqrtRankMain.lean) · [Existing ceiling-recurrence argument](../../CommunicationComplexity/Bounds/SqrtRank.lean) · [Deterministic complexity](../../CommunicationComplexity/Protocol/Deterministic.lean)

## Foundations to reuse

| Need | Available in the project or pinned Mathlib | Work needed for this proof |
| --- | --- | --- |
| Finite observations and posteriors | `FinDist.prod`, `law`, `cond`, conditional entropy, mutual information, and `FinDist.klDiv_mul_log_two`. [Finite laws](../../CommunicationComplexity/Probability/Finite.lean) · [Conditioning](../../CommunicationComplexity/Probability/ConditioningEntropy.lean) · [Mutual information](../../CommunicationComplexity/Probability/MutualInformation.lean) · [KL divergence](../../CommunicationComplexity/Probability/Divergence.lean) | Represent a channel as `Y → FinDist Z`. Derive its joint law, expected posterior KL, covariance under refinement, and the information bound for observations sampled independently conditional on $Y$. Use the support hypothesis for KL and convert the library’s bits to nats by multiplying by $\ln 2$. |
| Weighted matrix coordinates | The existing factorization supplies unit row vectors under one marginal. Mathlib supplies singular values and Hermitian eigenbases. [Weighted factorization](../../CommunicationComplexity/LinearAlgebra/WeightedFactorization.lean) · [Singular values at the project pin](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/InnerProductSpace/SingularValues.lean) | Construct $S(x,y)=u_x^\top\Sigma v_y$ on positive supports. Divide singular vectors by the square roots of the weights and retain positive singular values. Check $\mathbb E[uu^\top]=\mathbb E[vv^\top]=I$, $\lVert\Sigma u_x\rVert=\lVert\Sigma v_y\rVert=1$, and $\operatorname{tr}(\Sigma^2)=1$. |
| Matrix estimates | Mathlib supplies Loewner order, `CFC.sqrt`, `Matrix.PosSemidef.hadamard` and a scoped Frobenius norm. [Matrix order](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Matrix/Order.lean) · [Matrix norms](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/Matrix/Normed.lean) | Give the operator, Hilbert–Schmidt and nuclear norms explicit names where they coexist. Derive the polar-factor identities, $\lVert AB\rVert_*\le\lVert A\rVert_{\rm HS}\lVert B\rVert_{\rm HS}$, spectral cutoffs, and the log-determinant tangent inequality. Use finite product indices for quadratic and cubic tensors. |

## Analytic milestones

The module names below are proposed files under `CommunicationComplexity/Bounds/CubeRootRank/`. Throughout the analytic argument, $n$ is a sufficiently large upper bound on the original Boolean rank, $k=10^4 n^{1/3}$, and $d\le n+1$ is the sign-matrix rank on the prepared supports. Carry $n$ through every restriction. A restriction can lower the rank even to a constant matrix.

1. **Regularize the marginals** (`RegularMarginal`, Lemma 3.2). On each candidate support maximize the determinant of the second moment, then minimize KL plus the scaled log-determinant potential over the finite union of simplices. Choose the law before quantifying over isotropic coordinate families. Prove the log-likelihood bound $O(k\log(2n))$, the pointwise norm bound $n^{10}$, and the variance bound $4(n/k)\lVert A\rVert_{\rm HS}^2$. Theorem 3.1 uses parts (a–c). Part (d) is a separate extension. [§3.1](https://hexagonmath.org/pdf/2612.01226v1#page=6)

2. **Find good anchors on one margin** (`SingularCoordinates` and `AnchorEstimate`, Definition 3.3 and Lemmas 3.4–3.5). Prove the four-entry sign identity and sum it against arbitrary coefficient lists. Combine it with compact separation and the quadratic variance estimate. The result chooses one margin and **one** trace-one positive semidefinite matrix $Q$ for a set of anchors of mass at least $3/4$. At every such anchor, inequality (7) holds for **all** coefficient lists. [§3.2](https://hexagonmath.org/pdf/2612.01226v1#page=10)

3. **Predict at a single anchor** (`GaussianGram` and `Prediction`, Lemmas 3.6–3.7). Construct one finite observation that serves all binary linear tests. Its coupling uses $\pi_{ij}=((K^{1/2})_{ij})^2$ with $K_{ij}=\sqrt{\mu_i\mu_j}\exp(-\lVert w_i-w_j\rVert^2/(2L))$ at scale $L\ge1$. Prove its marginal identity, the finite-degree tail estimate, and the conditional-variance inequality. For the iteration, realize each minimization as an orthogonal projection, then compose channels on positive-probability fibers. Assuming $\operatorname{tr}(F_1^{-1})\le D_0=10^8 n/k$, obtain information $O(k\log^3(2n))$ and averaged posterior covariance of the transformed vector at most $4n^{-10}I$. Keep the contraction factor $8(D_0/k^2)^2=8\cdot10^{-8}$ explicit. [§3.3](https://hexagonmath.org/pdf/2612.01226v1#page=12)

4. **Bound the iterated Gram matrices** (`GramExpansion`, Lemma 3.12). **Status: done** (`CubeRootRank.gramExpansion` in `Bounds/CubeRootRank/GramExpansion.lean`; the tree count is replaced by a weight $\sum c\rho^m$ with $\rho=1/(8k)$). This step needs only positive semidefinite matrices, Hadamard products, and the scalar exponential series. Expand $N_{j+1}\preceq N_0+kN_j^{\circ 2}+k^2N_j^{\circ 3}$ depth first, stop after $h$ branchings, and bound the number of unfinished factors by $2l+1$ at depth $l$. (The Lean proof uses a cutoff of the same kind but not the same one: a budget is charged one unit per binary and two per ternary branching, truncated at zero. The statement needs $P,k\ge1$.) Given $N_j\preceq P N_0$, choose $8^h\ge P^{2l+1}$ and prove $N_l\preceq\exp_{\rm ent}(2t N_0)$ for $t=64k(2h+1)$, using the **entrywise** exponential. Allow a singular initial Gram matrix because row differences can be linearly dependent. [Lemma 3.12](https://hexagonmath.org/pdf/2612.01226v1#page=25)

5. **Compare different anchors** (`Interpolation` and `ProjectionOverlap`, Definition 3.8 and Lemmas 3.9–3.10). Construct the minimum-norm maps $J_{x,a}$ and their common factorization across scales. Use it with the nuclear-norm product inequality in the block estimate (26). The deliverable is expected projection overlap at least $r_j/5$ at a maximizing scale, with both marginals of the coupling equal to the current row law. [§3.4](https://hexagonmath.org/pdf/2612.01226v1#page=18)

6. **Extract an exact rectangle** (`TransportRectangle`, Lemma 3.11). Track the current row law, the matrix $D\succeq I$, and their log-determinant potential. Starting from the projection overlap, turn expected decrease into an anchor choice with a bounded likelihood ratio. Within $O(\log^3(2n))$ updates, rows with zero initial-scale projection must carry at least half the current mass. Combine the selected observations, choose one posterior with low KL and low averaged error, and take at most $d$ basis rows. Their majority predictions hold on a common column event of posterior mass at least $3/4$. Every retained row is constant there. Split the rows by their sign and transfer column mass back by KL. [Lemma 3.11](https://hexagonmath.org/pdf/2612.01226v1#page=22)

7. **Assemble Lemma 3.13 and Theorem 3.1** (`ProductRectangle` and `Main`). Discharge the trace hypothesis of step 3 from the good-anchor inequality in step 2 via (48)–(54). Combine prediction with step 4 to obtain the local interpolation estimate required by step 6. Transfer the resulting rectangle to the original law and invoke the protocol implication from the first milestone. [§§3.5–3.6](https://hexagonmath.org/pdf/2612.01226v1#page=26)

### Two early proof prototypes

- **Changing support in Lemma 3.2.** **Status: the comparison (1) is done** (`Bounds/CubeRootRank/SupportChange.lean`: `exists_latticeCoords`, `LatticeCoords.exists_transition`, `exists_isDetMax`, `IsDetMax.dotProduct_inv_mulVec_le`, `one_le_det_compress_mul`, `phi_sub_phi_ge`). Compatible lattice coordinates work: the transition between the two bases is an integer matrix $T$ with independent columns, and the proof extends $T$ one column at a time, so no simultaneous lattice basis is needed. In Lean $\det_+(C)$ is written $\det(T^\top A^{-1}T)\det A'$; its identification with the product of the positive eigenvalues of $C$ is open, as are the bounds $0\le\Phi\le 8d\ell$, the variations at the optimizing weights, the spectral floor and the second variation. Prove (1) first for a lower-dimensional subset, in compatible coordinates for the integer lattices. Extend a lattice basis of the smaller span by independent sign vectors. Integrality bounds the absolute determinant below by one, while the Gram determinant bounds the contribution of the added directions. This compares the two normalizations using the product of the positive eigenvalues on the smaller span. For a fixed candidate support inside $\operatorname{supp}\pi$, justify variations at the optimizing weights. Adding a missing atom of weight $t$ contributes $t\log t+O(t)$ to KL, while the regularized log determinant changes by $O(t)$. Then prove the spectral floor $B\succeq n^{-16}I$ and take the second variation on the positive support. [Lemma 3.2, pp. 7–9](https://hexagonmath.org/pdf/2612.01226v1#page=7)
- **A common finite Gram representation for Lemma 3.9(c).** **Status: done** (`Bounds/CubeRootRank/GaussianGram.lean`: `gaussGram_posDef`, `interp_factor`, `sq_le_interp`, `interp_le_of_affine`, `interp_gram_antitone`, `vecMulVec_le_gaussGram_quadratic`, `trace_compress_gaussGram_le`). The finite realization suffices for Lemma 3.9: $A_i$ is shared over $x$, $V_x$ over $i$, and neither depends on the vectors $s_h$. Test vectors become inequalities $yy^\top\preceq\kappa G$. Still open from this item: the rank bound for the truncated Gram matrix, and repeated points in Lemma 3.6 (merge them first). Realize Gaussian features on the finite row list as columns of the Gram square root. After merging duplicate rows on the prepared column support, prove strict positivity of this Gram matrix by polynomial interpolation on the distinct row points. Write $z_i=Ws_i/2$. For scales $a>b>0$, use one auxiliary list containing all $z_h-a z_i/(a-b)$ and $-b z_x/(a-b)$. Translation invariance of the Gram entries gives an isometry for each $i$. Tensoring with the feature at $-b z_x/(a-b)$ gives an isometry for each $x$. Completing the square should yield $g_c(z_i,z_x)J_{i,a}=A_i V_x J_{x,b}$, where $c=ab/(a-b)$. Check that $A_i$ is shared over $x$ and $V_x$ over $i$ before building the block proof. Also prove the degree-one and degree-two test-vector bounds and the truncated-series tail used by prediction. These checks determine whether the finite realization suffices throughout. [Interpolation identity](https://hexagonmath.org/pdf/2612.01226v1#page=18) · [Gaussian truncation and tests](https://hexagonmath.org/pdf/2612.01226v1#page=13)

### Where the seventh power enters

Write $L_n=\ln(2n)$. Orient the margin selected by Lemma 3.5 as the rows, set $s_x=\Sigma u_x$, and take $W$ to be the positive square root of $I+\Sigma^{-1}Q\Sigma^{-1}+\Sigma^{-2}/d$. Condition on good anchors with $\|Ws_x\|\le\sqrt{17}$, retaining at least half the mass. Keep the original singular coordinates when conditioning and extend coefficient lists by zero on discarded rows when applying (7). The trace estimate and Lemma 3.7 give information $b=O(kL_n^3)$ for each retained anchor. Reveal its sign as one additional bit. This gives $C_xs_x=0$ for the averaged posterior covariance $C_x$ of the original column vector. Apply Lemma 3.12 with $P=n^{12}$ and depth $l=1+\lceil\ln n\rceil$. This gives a **common** scale $t=O(kL_n^2)$ at which $\|J_{x,t}C_x^{1/2}\|_{\rm HS}\le4\sqrt d\,n^{-5}$ for every retained anchor. [Lemma 3.13, (48)–(55)](https://hexagonmath.org/pdf/2612.01226v1#page=26)

Lemma 3.11 charges $O(1+tL_n^5+bL_n^3)$ at this fixed anchor norm. The two terms contribute $O(kL_n^7)$ and $O(kL_n^6)$ respectively. Transferring the two prepared marginals and the conditioning back to the input law adds $O(kL_n)+\ln 2$ to the log inverse mass. Keep each constant and large-$n$ threshold independent of the matrix, supports, and laws. The small-rank argument in the first milestone then applies with one absolute constant. [End of Lemma 3.13](https://hexagonmath.org/pdf/2612.01226v1#page=28)

## Verification

Lean accepted the target declaration above and the application of `SqrtRank.nisanWigdersonBound` at Boolean rank plus one given its stated inputs. Separate Lean checks proved the displayed contraction bound for $H$, the scalar sign identity underlying Lemma 3.4, and the scalar completed-square identity used in Lemma 3.9(c). Analytic milestone 4, the second early prototype and the comparison (1) of the first early prototype are proved in Lean (see their status notes above). The other analytic milestones, and so `PreparedRectBound`, are open proof obligations.

During implementation, check the weighted statement on point masses, duplicate rows with unequal weights, and matrices that become constant on the positive supports. Check the protocol bound at Boolean rank one, where $\ln(2r)$ is positive. Finish by building the library and checks with `lake build --wfail` and running `#print axioms` on the unconditional rectangle and protocol theorems. Their dependencies should be limited to `propext`, `Classical.choice` and `Quot.sound`, as in the existing rank-bound checks. [Project conventions](../CONVENTIONS.md) · [Axiom checks for the existing rank bound](../../CommunicationComplexityChecks/Axioms.lean)
