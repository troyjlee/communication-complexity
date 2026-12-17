# Formalizing Luo's subpolynomial log-rank bound

Luo proves that a total Boolean function whose sign matrix has real rank $r$ has a deterministic protocol of cost $\exp(O(\sqrt{\log r\,\log\log r}))$, so $o(r^\varepsilon)$ for every $\varepsilon>0$. The proof has two halves:

- Lemma 2.1 turns *local* interpolation data into a monochromatic rectangle. Its proof (§6) adapts the Gaussian transport of Song–Zhang, which this library has formalized.
- Proposition 2.2 constructs that data with polynomial-size parameters in $k=\exp(J/E)$. Its proof (§§3–5) is new: a heat-equation estimate for polynomial products, a probabilistic lemma comparing independent and repeated samples, and a fixed-point construction.

The library's Nisan–Wigderson theorem turns the rectangle bound into a protocol. [Luo, Theorem 1.1, p. 1](https://hexagonmath.org/pdf/2612.02635v1#page=1) · [Proof of Theorem 1.1, p. 4](https://hexagonmath.org/pdf/2612.02635v1#page=4) · [Author's source](https://hexagonmath.org/api/v1/works/2612.02635v1/source?path=log-rank.tex)

**Caution.** This is version 1, posted 2026-12-16. The site labels the text "primarily AI-generated", and the paper's last section says the main ideas and proof strategies were developed by an AI system ("6.3 Astra"). The proofs are much more compressed than Song–Zhang's: 25 pages, of which §4, the construction, takes 7. So this plan puts the risk first. Milestone 0 reads the proof for correctness and pins the Lean interfaces, and the riskiest self-contained parts are formalized before the construction that combines them.

## The Lean target

Write $\ell(x)=\max(1,\ln x)$. The paper takes every logarithm in $H_C$ to be at least one, so $H_C(r)=\exp(C\sqrt{\ell(r)\,\ell(\ell(r))})$. Rank is the real rank of the **sign** matrix, as in the paper. A rectangle's cost under $\mu\times\nu$ is $-\ln(\mu(A)\nu(B))$. The following proposed declarations type-check against the project pin. The two companions are `sorry` there.

```lean
import CommunicationComplexity.Bounds.CubeRootRank.ProductRectangle

namespace CommunicationComplexity.SubpolyRank

open SqrtRank

universe u v

noncomputable def logOne (x : ℝ) : ℝ := max 1 (Real.log x)

noncomputable def subRate (C : ℝ) (r : ℕ) : ℝ :=
  Real.exp (C * Real.sqrt (logOne r * logOne (logOne r)))

def MainBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
      [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
      let r := (signMatrix f).rank
      (detComplexity (Problem.total f) : ℝ) ≤ subRate C r ∧
      ∀ (μ : FinDist X) (ν : FinDist Y),
        ∃ (A : Set X) (B : Set Y) (b : Bool),
          IsMonoRect (Problem.total f) b A B ∧
          Real.exp (-(subRate C r)) ≤ μ.eventMass A * ν.eventMass B

theorem subRate_le_rpow (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in Filter.atTop, subRate C r ≤ (r : ℝ) ^ ε := sorry

theorem subRate_le_rate (C : ℝ) :
    ∀ᶠ r : ℕ in Filter.atTop, subRate C r ≤ CubeRootRank.rate r := sorry

end CommunicationComplexity.SubpolyRank
```

Notes on this target:

- The hypothesis $r\ge1$ of the paper is automatic: a sign matrix on nonempty types has a nonzero entry.
- A companion should state the bound for the rank of the 0/1 matrix, which differs by at most one ($H_C(r+1)\le H_{C'}(r)$).
- `subRate_le_rate` shows that the new theorem implies the cube-root bound for large ranks. It is a check on the target, not a step of the proof.

## How the proof fits together

Set $J=\ln r$, $E=\lfloor c_*\sqrt{J/\ln J}\rfloor$ and $k=\exp(J/E)$. Section 3 then fixes

$$D=20E,\quad R=D^{10^6},\quad L=R^D,\quad B=4R^E,\quad \eta=L^{-4},\quad \zeta=D^{40},\quad \lambda_u=L^4D^{40(2D-u)},$$

and §4.1 chooses $c_*$ so small that $k\ge L^{10^8}$. [(3.1), p. 4](https://hexagonmath.org/pdf/2612.02635v1#page=4) · [§4.1, p. 9](https://hexagonmath.org/pdf/2612.02635v1#page=9)

| Paper | Uses | Pages |
| --- | --- | --- |
| Theorem 1.1 | Lemma 2.1, Proposition 2.2, the Nisan–Wigderson reduction in the form of Lovett's Theorem 1.4 | 1, 4 |
| Lemma 2.1 (local interpolation gives a rectangle) | §6: coupling (6.1), cluster (6.3), transport (6.4), trace inequality (6.5), anchor selection (6.6), common columns | 3–4, 20–23 |
| Proposition 2.2 (common row representation) | §4: Proposition 3.1, Lemma 4.1, Brouwer's fixed-point theorem, a limit $\rho\downarrow0$ | 4, 9–15 |
| Proposition 3.1 (heat estimate) | Lemma 3.2, an ODE for $X=f^2$ and $P=X+S$ | 5–8 |
| Lemma 4.1 (two samples) | §5: entropy restriction, low-rank projection, partial matchings, three-lines concentration | 9, 16–19 |
| Corollary 1.2, Proposition 7.1 | Hatami–Hosseini–Lovett, Theorem I.2; an example | 2, 23–24 |

## Milestone 0: read for correctness and pin the interfaces

**Status: the read is done and the statements are pinned.** Five referees read §3, §4.1–4.3, §4.4–4.7, §5 and §§2, 6 line by line and checked the constants numerically. They found no errors and no open gaps; 212 steps verified, 11 short gaps filled, and 15 ambiguities resolved in favor of the reading the later use needs. `Bounds/SubpolyRank/Interfaces.lean` pins `MainBound`, `LocalInterpBound`, `CommonRowRepr`, `Heat.HeatEstimate`, `TwoSamples` and `BrouwerBall`, and records the chosen readings; `CommunicationComplexityChecks/SubpolyRankInterfaces.lean` shows that their hypotheses can be met and that Lemma 2.1 and Proposition 2.2 compose. The findings that change later milestones are noted in the milestone sections below. The reports themselves are kept outside the repository.

Do this first. Have one reader per section (§3, §4, §5, §6) check every estimate adversarially, and check the explicit constants numerically or symbolically. Points to settle first (these are places to check, not errors found):

1. **§4.4, the fixed point.** Brouwer's theorem gives proposals that agree with the operators $A_s$ recomputed from the appended points. Mathlib at the pin has no Brouwer theorem. Check whether the dependence is continuous as claimed. Check also whether a contraction argument (Banach, which Mathlib has) could replace the fixed point.
2. **§4.4–4.5, the limit $\rho\downarrow0$.** The proof claims that identities and operator inequalities persist in the limit, and proves (4.7) only in the limit. The constants $O_{\rm inst}$ in (4.8)–(4.9) are said to be uniform in $\rho$ and $D_0$. Check each quantity used after the limit.
3. **§4.6–4.7, union bounds and counting.** Check $(2+L^{20})D^44^Dc_0^4L^{22}k^{-1/1024}<1/4$ and the coordinate count $\log n_0=O((1+mD)G_mJ)$. In particular, the exponent $C$ grows by an absolute constant per round. Check that $\log n_0\le k^{O(1)}$ holds with an absolute exponent.
4. **§3.3, the ODE contradiction.** Check (3.7)–(3.9) and $(xz)'\le-x^2+6xz$. From these, $e^{-6t}xz$ decreases at rate at least $e^{-6t}x^2\ge e^{-6}\zeta^4/256$. This contradicts $x(0)z(0)\le L^{-1.16}$ without integrating.
5. **§5, Lemma 4.1.** Check the choices $\kappa=k^{1/4}$ and $\delta=\kappa^{-1/128}$, and the matching bound $\mathbb E x^Z\le(1-(l/t)^2)^{1-x}$. Check (5.6), and that the final inequality fails for $t\le\kappa^{1/4}$.
6. **§6.** Check the mass transfer (6.1), the cluster bound (6.3) and the argument with $W_u$ that keeps the selected anchors' good column sets intersecting.
7. **Theorem 1.1.** Check that $\ell=\log_2(16+r^2+n_0)\le k^{O(1)}$, so that the cost $k^{O(1)}$ is $H_{O(1)}(r)$, with constants independent of the matrix and the laws.

Then pin the statements in `Bounds/SubpolyRank/Interfaces.lean`, as `Interfaces.lean` did for Song–Zhang:

- `MainBound`, above;
- `LocalInterpBound` (Lemma 2.1), with an absolute constant in place of $O(\cdot)$;
- `CommonRowRepr` (Proposition 2.2), with $a,M,\log n_0,\log(1/c)\le k^{C_3}$ and a threshold $r_0$;
- `HeatEstimate` (Proposition 3.1);
- `TwoSamples` (Lemma 4.1).

The fits in Lemma 2.1 live in the Hilbert space of the feature map $q_a(z)=\bigoplus_j a^{j/2}(j!)^{-1/2}z^{\otimes j}$. Milestone 0 pinned them in Gram form instead (`HasExpFit`): some $\beta$ has $K\beta=c$ and $\beta^\top K\beta\le M^2$, where $K_{ij}=e^{a\langle p_i-p_x,\,p_j-p_x\rangle}$. For $M\ge0$ this is equivalent to a fit of norm at most $M$ in the feature space, singular $K$ included; the milestone-0 audit checked this in a probe. Milestone 2 proves the bridge to the feature space where §6 needs the vector.

## Milestone 1: the reduction (small, low risk)

**Status: proved** in `Bounds/SubpolyRank/Reduction.lean`: `mainBound_of_local_common : LocalInterpBound → CommonRowRepr → MainBound`, the companions `subRate_le_rpow`, `subRate_le_rate` and `mainBound_boolRank` (the bound for the rank of the 0/1 matrix, with constant $2C$). The depth is $\lceil150(\rho(k+1)+\ln(k+2))\ln(k+2)\rceil$; the extra $\ln(k+2)$ pays for the $\lceil\log_2(k+1)\rceil$ term of the recurrence. The step $k\le H_{2/c_*}(r)$ needs $E\ge(c_*/2)\sqrt{J/\ln J}$, which holds once $J\ge\max(e,64/c_*^4)$ (`kThreshold`). The milestone-0 audit's minor findings are fixed: `CommonRowRepr` now requires $n_0\ge1$, and the pins' helpers have protected unfolding equations.

Generalize `Bounds/CubeRootRank/Reduction.lean` from `rate` to any monotone rate $H$. Its recurrence is `SqrtRank.NisanWigdersonBound`:

$$D(\lfloor 3k/4\rfloor)+2q(k)+2\lceil\log_2(k+1)\rceil+16\le D(k).$$

A subpolynomial rate does not decrease by a constant factor from $k$ to $3k/4$, so take $D(k)=\lceil B\,H(k+1)\log_2(k+2)\rceil$: the logarithm supplies the decrease. Then $H(r)\log r\le H_{C+1}(r)$, which matches the paper's $O(\log^2r+\sum_j c(r/2^j))$. Small ranks use `hasWeightedMonoRect_of_rank`, absorbing $r<r_0$ into $C$, since $H_C(r)\ge e^C$. Deliverables:

- `LocalInterpBound → CommonRowRepr → MainBound`, with the averaging over $\mu$ from the proof of Theorem 1.1;
- the companions.

About 500 lines.

## Milestone 2: Lemma 2.1, from local fits to a rectangle (medium–large)

**Status: proved** (`Bounds/SubpolyRank/Local/` and `LocalInterp.lean`, about 4,900 lines): `SubpolyRank.localInterpBound : LocalInterpBound`. The first loop proved Lemma 2.1 from nine pinned leaves (`Local.localInterpBound_of_leaves`), with the coupling mass (6.1) (`couplingMass`, by the truncation-projection route without Ky Fan), the merging of equal rows (`localInterpBound_of_matrixRect`; the finite interpolation needs distinct points) and the whole of §6.3's glue (`matrixRect_of_parts`, with explicit parameters $d=2K+5$, $m=140(K+3)$, $\Lambda=100N^2$, $K=\lceil\ell\rceil$). The second loop proved the leaves: `signBasis` (a sign factorization with coefficients at most one, constructed from a maximum-volume column basis; the statement asks only for the factorization), `fitBridge` (the third claim of (6.2), the referee's gap 6.2d, in Gram form by the Schur product theorem; it gives the sharper $\lVert J_{x,a}v\rVert^2\le F_{xy}^2+M^2$), `selection` (the potential $W_u$ with Jensen over $m$-tuples), `traceIneq` ((6.5), with a pseudo-inverse $B^{-1/2}$ in place of the paper's "on the range of $B$"), `levelStep` and `dropStep` (the potential drop from which the eligibility bound (6.6) follows, with a three-exponent Hölder inequality), and `tensorRep`, `commutatorBound` and `clusterStep` (the cluster bound (6.3); the commutator bound handles the case $\lambda_i=0<\lambda_j$ that the referee flagged). Two choices differ from the paper's text: the number of rounds is a fixed $m=O(\ell)$ instead of the first $m$ with $h_m\le n^{-16}$, so the thresholds carry a floor, $H_u=4N(95/96)^u+1/(16N)$, because the case $f<n^{-16}/2$ of (6.6) uses $h_u>n^{-16}$, which the paper's stopping rule guarantees for $u<m$; and eligibility is read as current (referee finding 6.6j). No errors were found in §6.

§6 adapts Song–Zhang §3.4. The difference: Song–Zhang's Lemma 3.11 assumes a prediction guarantee under one column law, while here each anchor has its own good column set $E_x$. [§6, pp. 20–23](https://hexagonmath.org/pdf/2612.02635v1#page=20)

| Step | Available in the library | New work |
| --- | --- | --- |
| Feature map, minimum-norm interpolants, linearity | `GaussianFock.lean` (`TPow`, `tpow`, `featMap`, `interpH`), `Interpolation.lean` | The undamped map $q_a$, and the Gaussian kernel $e^{-a\lVert u-v\rVert^2/2}$ (the library's `gaussKernel` has $e^{-a\lVert u-v\rVert^2}$) |
| Transport (6.4), $g_q(z_i,z_x)J_{i,a}=A_iV_xJ_{x,b}$ | Song–Zhang Lemma 3.9(c): `interp_factor` (`Interpolation.lean`) | Restate at the paper's scales |
| Coupling $\pi=(K^{1/2})^{\circ2}$ with both marginals $p$ | `coupling` (`ProjectionOverlap.lean`), `obsCoupling_eq_coupling` | (6.1): coupling mass $\ge1/100$ gives product mass $\exp(-O((1+R^2/L)\ell))$, by spectral truncation; milestone 0 found it follows from the library's truncation lemmas without Ky Fan |
| Low-rank truncation of the feature Gram matrix | `exists_proj_low` (`PredictionInformation.lean`) | The trace bound $1/2000$ at degree $m_0$ |
| Nuclear norm, polar factor | `nuclearNorm` (`NuclearNorm.lean`), `exists_polar` | The trace inequality (6.5), $(\operatorname{tr}BH)^3\le\lVert BH\rVert_*^2\operatorname{tr}(B\sqrt HP\sqrt H)$ (apparently new) |
| Cluster (6.3) | — | The tensor identity $J_{x,t}(v_y-v_{y'})=2^{1-d}U^*(w_y-w_{y'})^{\otimes d}$, the commutator $D_fK-KD_f=CE$, Markov, a heavy ball |
| Anchor selection (6.6) and common columns | The potential pattern of `TransportStep.lean` and `TransportIteration.lean` | $F_i(D)$, eligibility $h_u=8n(95/96)^u$, and Jensen over $m$-tuples for $W_u$ |
| Maximum-determinant basis, Cramer coefficients at most one | — (`IsDetMax` in `SupportChange.lean` is a different maximization) | A short lemma, also used in §4.1 |

About 3–5k lines. Medium risk: the argument is a variant of one the library already proves.

## Milestone 3: Lemma 4.1, two samples (large, self-contained)

**Status: proved** (`Bounds/SubpolyRank/Samples/` and `TwoSamples.lean`, about 9,000 lines): `SubpolyRank.twoSamples : TwoSamples`. The first loop proved §5.1, with (5.1) and (5.2) (`entropyRestriction`, `mgfOfRegular`: the minimizer is taken over the finitely many events of positive mass, von Neumann entropy is written in eigenbases, and the tail bound is summed over unit buckets instead of integrated), and reduced the lemma to four pinned parts (`twoSamples_of_parts`). The second loop proved them: `lowRankProjection` (§5.2: dyadic classes with $\lceil(\ln\kappa)^2\rceil$ intervals and a quadratic pigeonhole in place of the root-mean-square triangle inequality), `symmBound` (§5.3, by the closed form found in milestone 0 rather than the paper's cycle count), `tailBound` (§5.4: three lines on scalar matrix elements, the edge $\operatorname{Re}z=-1/2$ from $Y-PYP=(1-P)Y(1-P)$, so no Löwner–Heinz or functional calculus) and `comparison` (§5.5, at scales $l=2^{J+j}$, $t=4l$, $\varepsilon=1/\kappa$). Steps the paper leaves implicit are proved: $a_i\le S(C)+1/K$ from the atom-deletion inequalities, the single-atom case, that whole-slot permutations move only the tested factors, and the facts $p_i\le1$, $\sigma_i\ge p_i$ and the $\delta^{-2}$ cost of conditioning both indices in §5.2. No errors were found in §5.

This lemma is about vectors in a finite-dimensional Hilbert space and does not mention communication, so it can run in parallel with everything else. [Lemma 4.1, p. 9](https://hexagonmath.org/pdf/2612.02635v1#page=9) · [§5, pp. 16–19](https://hexagonmath.org/pdf/2612.02635v1#page=16)

- **§5.1, entropy restriction.**
  - Von Neumann entropy via `CFC.log`; Mathlib has its operator monotonicity and concavity.
  - The inequality $\lVert\sqrt{C'}-\sqrt C\rVert_F^2\le-\operatorname{tr}(C'\log C)-S(C')$, from the scalar inequality $a\log(a/b)-a+b\ge(\sqrt a-\sqrt b)^2$ in two eigenbases.
  - The events are subsets of a finite list, so a minimizer exists without compactness.
  - The tails (5.1)–(5.2).
- **§5.2, low-rank projection.** Dyadic spectral intervals; singular vectors via the eigenbasis of $H^\top H$, as for `exists_singularCoords`; (5.3)–(5.4).
- **§5.3, partial matchings.** A finite combinatorial computation of $\mathbb Ex^Z$ over random partial matchings, counted with rising factorials. Self-contained but intricate. Milestone 0 found a cycle-free closed form, $\lVert\Pi q\rVert^2=\sum_{0\le m\le l}((l)_m/(t)_m)^2h_m(\sigma)$, which avoids the graph combinatorics. Here $h_m$ is the complete homogeneous symmetric polynomial and $\sigma$ the list of squared singular values of the residual $C_i-\xi_i\upsilon_i^*$; the squared singular values of $C_i$ itself give the wrong answer even at rank one.
- **§5.4, concentration.**
  - Complex powers $R_s^z$ of positive definite matrices, through their eigendecomposition.
  - The Cauchy estimate (Mathlib `norm_deriv_le_of_forall_mem_sphere_norm_le`). Milestone 0 found that the three-lines theorem can be avoided: $R^{iy}$ is unitary and Löwner–Heinz (`CFC.rpow_le_rpow`) handles real exponents.
  - Exponential Markov bounds.
- **§5.5.** The comparison of the two experiments, (5.7).

About 4–7k lines. High risk: dense estimates.

## Milestone 4: Proposition 3.1, the heat estimate, and Lemma 3.2 (large)

**Status: proved** (`Bounds/SubpolyRank/Heat/` and `HeatEstimate.lean`, about 9,700 lines): `Heat.heatEstimate : Heat.HeatEstimate`, with $E_0=1$. The first loop proved Lemma 3.2 for real polynomials in the Fock model (`lemma32`, via the normal-ordering identity `fock_mul_mul_expand`) and the energy lemma (`energy_lemma`: the monotonicity of $e^{-6t}xz$, with $K^{1/2}$ replaced by a variational bound), and reduced the proposition to seven pinned steps (`heatEstimate_of_steps`), each assuming only the conditions its proof uses, since (i)–(iv) together are contradictory. The second loop proved them: `squareStep` ((3.6); the slot identity "on order $s$, $A$ acts as $A_s$" needs only intertwining), `errorStep` ((3.7); with constant $4D^{-16}$; it uses that $Z_s(t)$ stays symmetric, which the paper takes from line 253), `sharedSmallStep` and `sharedStep` ((3.8); the unexposed slots must be bounded by exactly 1, not 4, which the paper leaves implicit), and `initialXStep`, `initialPStep`, `persistentStep` ((3.9); the cover count of lines 424–426 is proved, and `persistentStep` uses a monotonicity argument). The pins ask $1/100$ where the paper writes $o(1)$; every constant holds for all $E\ge1$. No errors were found in §3.

**Design: no Gaussian measure.** The proof uses the complex Gaussian only through the Fock inner product $\langle z^\alpha,z^\beta\rangle=\alpha!\,[\alpha=\beta]$ on polynomials, and through $\lVert\langle T,g^{\otimes s}\rangle_{\rm bil}\rVert_2^2=s!\lVert T\rVert^2$. So define polynomials by their coefficients, with this inner product. The one measure-theoretic step, $\lVert f\rVert_4^2\ge\lVert f\rVert_2^2$, also follows algebraically: the $\alpha=0$ term of the expansion in Lemma 3.2's proof gives $\lVert f^2\rVert\ge\lVert M_f^*f\rVert\ge\lVert f\rVert^2$. All tensors are real, so try to stay over $\mathbb R$. The paper takes real parts only in $\operatorname{Re}\langle P,X\rangle$. [§3, pp. 4–8](https://hexagonmath.org/pdf/2612.02635v1#page=4)

- **Objects.**
  - Tensor powers as functions on index tuples (`TPow`).
  - The algebra $V^+=\mathbb R1\oplus V$: commutative, associative, a unit of norm one, multiplication of norm at most 4 on $V\otimes V$.
  - The contractions $\Phi_u$ with the factorization (3.3), and the operators $A_s$ of (3.4).
- **Lemma 3.2.** Algebraic, from $M_p^*=\bar p(\partial)$ and the product rule.
- **The ODE.**
  - $Z_s(t)=e^{-tA_s}T_s$ in finite dimension (Mathlib `hasDerivAt_exp_smul_const`).
  - The estimates (3.6)–(3.9) and the differential inequalities for $x$ and $z$.
  - The final contradiction by monotonicity of $e^{-6t}x(t)z(t)$; no integral is needed.

About 5–8k lines (milestone 0's estimate). Its constants hold already for every $E\ge1$. The crux is the identity (3.8), which needs the module property (3.2).

## Milestone 5: Proposition 2.2, the common row representation (very large)

**Status: proved** (`Bounds/SubpolyRank/Construct/`, `CommonRow.lean` and `CommonRowRepr.lean`, about 18,000 lines): `SubpolyRank.commonRowRepr : CommonRowRepr`, by `commonRowRepr_of_finiteTranslate` and `Append.finiteTranslate` (the translation argument at fixed $\rho$, §4.5 lines 709–794, with Frobenius norms throughout and the external index contracted jointly; the constant of the new-variable term is $10^6D^2$, sharper than the $2\cdot10^6D^3$ of F25), through `commonRowRepr_of_remaining` and `Append.appendNames` (the naming and counting of the appended variables, §4.4 lines 681–686 and §4.7 lines 846–856: a recursion on the rounds with at most $r^{(C+6e)g}$ variables of grade $g$ after round $e$, by a weighted count; four hypotheses of the pin are not needed). The first loop reduced the proposition to twelve parts (`commonRowRepr_of_parts`, with exponent $C=5$, $a=hG_m$, $M=2R^E2^{-m}/\gamma$, $c=e^{-kL^{10}}$) and proved the contradiction on a good cycle (`Construct.cycleOutcome_of_parts`, which applies `Heat.heatEstimate` to the objects of §4.3 and `twoSamples` to the vectors $u_y$ before the appends). The second loop proved eleven of them: `paramBounds` (every threshold, with $c_*=10^{-7}$; the union bound needs only $k\ge L^{5.5\cdot10^4}$), `maxDetBasis` (a maximum Gram-determinant set of `rank` columns, which serves as the paper's maximum minor), `fitBridge` (a graded feature space with kernel $e^{a\langle z,w\rangle}$), `dampedAlgebra` (squared norm at most $8$; the paper's $16$), `structuralMaps` ($\lVert\mathcal A_u\rVert\le1$ by induction through $\mathcal A_{k+1}=\Delta_2(\mathcal A_k\otimes\mathcal A_1)$ and (4.5); the grade truncation F34 makes (3.2) exact), `tensorBounds`, `secondHyp` and `thirdHyp` (hypotheses (ii) and (iii) on a good cycle; (ii) uses only that $\bar R_1$ kills the limiting moment evaluations), `gridToAll`, `excMass` and `stageProcess` (no early stopping; the maximization of lines 563–576 run forward as the invariant $a_j\le2R^E/2^j$; the coordinate exponent counted per stage, under $(m+1)N_*\le r$). The twelfth, `CycleValues`, is proved from `StructuralMaps`, `AppendNames` and `FiniteTranslate` (`Append.cycleValues_of_remaining`): its glue applies Brouwer's theorem at $\rho_n=1/(n+2)$ jointly to the proposals and arrays, takes a convergent subsequence, and reads `LimitRel` and (4.7) off the limit; $\bar R$ is $\sqrt{\lim(I-P)}$, and the limit $\bar P$ need not be a projection (F12). Readings: the span dimension is at most $r$ (the targets are a linear image of the column); the test (iv) uses only the first $a$ and $b$ slots, as the pinned Proposition 3.1 requires, so the union bound runs over $(N_{\rm grid}+1)(D+1)^4$ tests. No errors were found in §4.

[§4, pp. 9–15](https://hexagonmath.org/pdf/2612.02635v1#page=9)

- **§4.1.** The scaled points from a maximum-determinant minor. Graded variables. Symmetric coordinates $p_\nu=\sqrt{l!/\nu!}\,z^\nu$. The stage minimization (4.2).
- **§4.2.** Stages and cycles, and the stopping rule. Then (4.4), the final bound $a_m\le R^E2^{1-m}$ for every final surviving pair: if it fails, maximizing $2^ja_j$ over the pair's stages selects a good cycle. (The Lean proof runs this as a forward invariant, which also handles the retained failures.)
- **§4.3.** The damped basis and the algebra $V$. The maps $\Phi_u$, $Q_{a,b}$ and $\mathcal L_{a,b}$, and (4.5).
- **§4.4.** Simultaneous appends at all anchors, the fixed point and the limit $\rho\downarrow0$.
- **§4.5.** The translation argument (4.7)–(4.9) for two independent columns.
- **§4.6.** Hypotheses (i)–(iv) of Proposition 3.1 on a good cycle, using Lemma 4.1. This contradiction proves (4.4).
- **§4.7.** Counting coordinates and costs; the bounds $a,M,\log n_0,\log(1/c)\le k^{O(1)}$.

About 8–15k lines. Highest risk: the most compressed part of the paper, and milestone 0 may change it.

## Brouwer's fixed-point theorem (a separate track)

**Status: proved** in `Analysis/Brouwer/` (about 1000 lines), by route (a), analytically: `SubpolyRank.brouwerBall : BrouwerBall`, and in general form `Brouwer.exists_fixedPoint_closedBall` (any closed ball of a finite-dimensional real inner product space) and `exists_fixedPoint_closedBall_of_normedSpace` (any finite-dimensional real normed space, which covers the finite product of balls of §4.4 with the sup norm). The proof smooths a fixed-point-free map by Stone–Weierstrass (`exists_contDiff_near`), retracts along rays onto the sphere, and rules out a $C^1$ retraction $F$ (`noC1Retraction`): for small $t$ the map $x+t(F(x)-x)$ is a bijection of the ball (Banach's fixed-point theorem), so by the change of variables $\int_B\det(I+t\,Dw)=\operatorname{vol}(B)$; this is a polynomial in $t$ (Lagrange interpolation), but $\det DF=0$. No other formalization of Brouwer or Sperner was used. Options (b) and (c) are no longer needed.

Mathlib at the pin has no fixed-point theorem for continuous self-maps of a ball. The options:

- **(a) Formalize it**, for a finite product of closed balls in Euclidean spaces. Possible routes are Sperner's lemma or a no-retraction argument, perhaps 2–5k lines. First look for an existing Lean 4 formalization to port.
- **(b) Replace the fixed point** by an argument that milestone 0 finds, for example a contraction.
- **(c) Carry it as a hypothesis.** (Milestone 0 found no way around the fixed point, and reduced it to one Euclidean ball: `BrouwerBall`.) State a `BrouwerFixedPoint` proposition as an explicit hypothesis of `CommonRowRepr` and `MainBound` until (a) lands, so the main line is not blocked. Nothing is assumed silently: the conditional theorem says so in its statement.

Recommendation: (c) at once, and (a) in parallel.

## Milestone 6: assembly and checks

**Status: proved.** `SubpolyRank.mainBound : MainBound` (`Bounds/SubpolyRank/Main.lean`) follows from `localInterpBound` and `commonRowRepr` by `mainBound_of_local_common`, with the companions `mainBound_boolMatrix` (the `0/1` rank, constant doubled) and `detComplexity_le_mul_rpow` (the cost is $o(r^\varepsilon)$, uniformly in $f$). Their axiom guards are in `CommunicationComplexityChecks/Axioms.lean`. The reader is `papers/Luo26/`; CI compiles its verification file. A coverage check against the paper found Theorem 1.1, Lemma 2.1 and Propositions 2.2 and 3.1 covered as printed, Lemma 4.1 in a stronger form, and Lemma 3.2 for real coefficients only (the paper states it for holomorphic polynomials; only the real case is used). Corollary 1.2 and Proposition 7.1 are not formalized. `hasExpFit_iff_feature` (`Bounds/SubpolyRank/FeatureForm.lean`) shows that the Gram-form fits are the paper's fits in the feature space of `q_a`.

- Prove `MainBound` and the companions. Add axiom guards: the dependencies should be `propext`, `Classical.choice` and `Quot.sound` only.
- Write a reader in `papers/Luo26/` with `/ezlean`, and run `/lean-check` against the paper.
- **Out of scope:**
  - Corollary 1.2. It needs Hatami–Hosseini–Lovett's Theorem I.2 (parity decision trees for XOR functions), which the library does not have. At most, a conditional statement.
  - Proposition 7.1. It shows that the dimension condition of Lemma 4.1 is necessary up to a constant. Optional.

## Order, parallelism and size

The order is:

1. Milestone 0, then milestone 1 (with the interface pins).
2. Milestones 2, 3 and 4 and the Brouwer track, in parallel, one worktree and one `lean-loop` each.
3. Milestone 5.
4. Milestone 6.

The pinned interfaces are the protected `lean-loop` targets. Milestones 3 and 4 come before milestone 5 because §4 rests on both: if either fails, the construction does not matter.

The total estimate is 20–40k lines, more than Song–Zhang (about 21k lines in `Bounds/CubeRootRank/`). The largest uncertainty is §4.

## Verification

When this plan was written, Lean accepted the target declarations above (`MainBound`, `subRate`, and the statements of the two companions `subRate_le_rpow` and `subRate_le_rate`) in a scratch file against the pin. Since then, milestone 0 pinned `MainBound`, `subRate` and the interfaces in `Bounds/SubpolyRank/Interfaces.lean`; milestone 1 proved the two companions and the reduction `mainBound_of_local_common` in `Reduction.lean`; and milestones 3 and 4 and the Brouwer track are proved (`twoSamples`, `Heat.heatEstimate`, `brouwerBall`). Milestones 2 and 5 proved `LocalInterpBound` (`localInterpBound`) and `CommonRowRepr` (`commonRowRepr`), and milestone 6 proved `MainBound` (`mainBound`) from them, with only the axioms `propext`, `Classical.choice` and `Quot.sound`. The status lines of the milestones and of the Brouwer track say what each proved.
