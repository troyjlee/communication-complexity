# Changelog

## 0.4.0 (2026-12-18)

Separations of communication classes on total Boolean functions, with explicit constants. The
functions take two `N`-bit strings, and `B = ⌈log₂ N⌉`. The plans
[`AM_TOTAL_PLAN.md`](docs/plans/AM_TOTAL_PLAN.md),
[`SBP_QUERY_PLAN.md`](docs/plans/SBP_QUERY_PLAN.md),
[`SBP_COMMUNICATION_PLAN.md`](docs/plans/SBP_COMMUNICATION_PLAN.md),
[`SBP_WEIGHT_PLAN.md`](docs/plans/SBP_WEIGHT_PLAN.md) and
[`SBP_QMA_PLAN.md`](docs/plans/SBP_QMA_PLAN.md) give the models and the proofs.

- AM versus MA: a family of total functions in AM and outside MA
  (`ArthurMerlin.exists_inAM_not_inMA`). For every `N ≥ 2^1524`, `ArthurMerlin.total_separation`
  gives a total function with AM certificates of `3B` bits, perfect completeness and soundness
  error `1/4`, while every MA protocol of error `1/3` with `a` proof bits and `c` bits of
  communication has `N < (256(a + c + 2))^36`; `ArthurMerlin.total_product_bound` gives
  `N < 2^228 (13(a + 1)(c + 1))^18`. `ArthurMerlin.total_separation_verifier` and
  `ArthurMerlin.inAM_iff_verifier` give the same class with interactive verifiers.
- SBP query complexity is not closed under intersection for total functions
  (`SBP.not_closed_under_intersection`). For every `N ≥ 224 · 8^11`,
  `SBP.Counting.total_separation` gives a function with four queries at threshold at least
  `1/(2N)`, whose AND on two copies needs depth `c` with `N < (64c)^11`; with a private encoding
  of the weight, `SBP.Weight.query_bounds` gives six queries and `N < (2^20 c)^2 B^3` for every
  `N ≥ 2^256`.
- SBP communication is not closed under intersection either
  (`SBP.communication_not_closed_under_intersection`), and a family in SBP is outside MA
  (`SBP.exists_inSBP_not_inMA`). For every `N ≥ 2^465`, `SBP.communication_separation` gives SBP
  cost `6B`, cost `k` on two copies only if `N < (64k)^55`, and MA only if
  `N < (4736(a + 1)(c + 1))^55`.
- SBP versus QMA: a family of total functions in SBP and outside QMA
  (`QMA.exists_inSBP_not_inQMA`). For every `N ≥ 2^256`, `QMA.weight_communication_bounds` gives
  SBP cost `26B` while every QMA verifier with `a` proof qubits and `c` qubits of communication
  has `N < (2^35(a + c + 1))^4 B^2`; for every `N ≥ 2^800`, `QMA.communication_bounds` gives SBP
  cost `18B` and `N B^10 < (2^28(a + c + 1))^22`. The lower bounds hold for an expanded verifier
  model that contains every fixed-schedule QMA protocol (`QMA.Run.protocol`,
  `QMA.Run.protocol_flip`).
- `ApproxDegree/` gains six modules ported from
  [`approx-degree-or`](https://github.com/troyjlee/approx-degree-or): the alternation theorem,
  best approximations and the explicit Chebyshev bounds from version 0.1.0, and the reduction to
  the Boolean cube from version 0.2.0, whose dual witness for OR
  (`ApproxDegree.exists_dualWitness_OR_sqrt`) the AM separation uses.
- New axiom checks in `CommunicationComplexityChecks/`: `ArthurMerlin.lean`, `SBP.lean`,
  `Weight.lean`, `QMA.lean` and `ApproxDegreeCube.lean`.

## 0.3.0 (2026-12-17)

Luo's subpolynomial log-rank bound ([*A Subpolynomial Bound for the Log-Rank
Problem*](https://hexagonmath.org/pdf/2612.02635v1)), proved without hypotheses:

- `SubpolyRank.mainBound` (Theorem 1.1): one absolute constant `C > 0` such that every Boolean
  matrix whose `±1` form has real rank `r` has a deterministic protocol of cost at most
  `H_C(r) = exp(C √(ℓ(r) ℓ(ℓ(r))))`, with `ℓ(x) = max(1, ln x)`, and, under every product
  distribution, a monochromatic rectangle of mass at least `exp(−H_C(r))`;
- its forms for the `0/1` rank (`SubpolyRank.mainBound_boolMatrix`) and as `o(r^ε)` for every
  `ε > 0` (`SubpolyRank.detComplexity_le_mul_rpow`);
- the paper's intermediate results: Lemma 2.1 (`SubpolyRank.localInterpBound`), Proposition 2.2
  (`SubpolyRank.commonRowRepr`), Proposition 3.1 (`SubpolyRank.Heat.heatEstimate`) and Lemma 4.1
  (`SubpolyRank.twoSamples`);
- the paper's form of a fit, with its feature map `q_a` (`SubpolyRank.hasExpFit_iff_feature`):
  for `a > 0` and `M ≥ 0` the library's Gram-form fits are exactly the paper's fits
  `⟨w, q_a(p_i − p_x)⟩ = c_i` with `‖w‖ ≤ M`;
- Brouwer's fixed-point theorem for closed balls in finite-dimensional real normed spaces
  (`Brouwer.exists_fixedPoint_closedBall`, `exists_fixedPoint_closedBall_of_normedSpace`), which
  Mathlib lacks and §4.4 of the paper uses.

A reader's guide to the paper, [`papers/Luo26/`](papers/Luo26/README.md), shows the statements,
with a Lean file that CI compiles to check them.

More of the Song–Zhang paper in the paper's own form:

- Definition 3.3: the number of singular coordinates is the real rank of the sign matrix
  (`SingularCoords.eq_rank`), and coordinates with exactly `rank S` coordinates exist
  (`exists_singularCoords_rank`).
- Lemma 2.1(b)–(d): the chain rule for relative entropy (`klSum_prod_chain`), relative entropy
  from a product law (`klSum_prod_eq`) and `I(Y; Z) = H(Y) − H(Y | Z)`
  (`mutualInfo_eq_entropy_sub`); and `mutualInfo_law_eq`, which shows that the cube-root files'
  mutual information (nats) is `log 2` times `FinDist.mutualInfo` (bits).
- Definition 3.8 and Lemma 3.9(a), (b), (d) in the paper's Hilbert space, the direct sum of the
  tensor powers of `ℝ^d` (`GaussianFock.lean`): the Gaussian feature map exists and has the
  Gaussian kernel (`exists_isGaussFeat`, `IsGaussFeat.inner_eq`); the minimum-norm interpolant
  `J_{i,a}` exists, is unique and linear (`isMinNormInterp_interpH`,
  `IsMinNormInterp.eq_interpH`), and equals the library's finite matrix `interp` followed by a
  linear isometry (`inner_featMap`, `IsMinNormInterp.inner_eq`).

The reader [`papers/SZ26/`](papers/SZ26/README.md) and [`docs/RESULTS.md`](docs/RESULTS.md) now
list these, and the reader's "What is not formalized" names Lemma 2.1(a) (data processing),
Lemma 2.1(f) for a general two-valued `B`, and Lemma 3.9(c) in the paper's spaces.

## 0.2.0 (2026-12-16)

The Song–Zhang cube-root rank bound ([*Communication is Bounded by Cubic Root of
Rank*](https://hexagonmath.org/2612.01226v1)), proved without hypotheses:

- `CubeRootRank.mainBound` (Theorems 1.1 and 3.1): one absolute constant `C` such that every
  Boolean matrix whose `0/1` form has real rank `r ≥ 1` has a deterministic protocol of cost at
  most `C r^{1/3} log⁷(2r)` and, under every product distribution, a monochromatic rectangle of
  mass at least `exp(−C r^{1/3} log⁷(2r))`;
- `CubeRootRank.preparedRectBound` and `weightedRectBound_of_preparedRectBound` (Lemma 3.13): a
  monochromatic rectangle of mass at least `exp(−C n^{1/3} log⁷(2n))` under every product law,
  for real rank at most `n ≥ n₀`;
- Lean counterparts of the paper's intermediate lemmas (Lemmas 3.2 and 3.4–3.12), listed in
  [`docs/RESULTS.md`](docs/RESULTS.md) with their differences from the paper.

It also adds a reader's guide to the paper, [`papers/SZ26/`](papers/SZ26/README.md), with a Lean
file that CI compiles to check the statements it shows.

## 0.1.0 (2026-12-11)

First public release. The results are listed in [`docs/RESULTS.md`](docs/RESULTS.md):

- the two-party foundations: rectangles, certificates, protocol trees, one-way and randomized
  models, amplification, the log-rank and discrepancy bounds, Yao's principle and Newman's
  theorem;
- Zhang's bounds for graph connectivity: nondeterministic (Theorem 1.1), randomized
  (Theorem 1.2) and bounded-round (Theorems 1.3, 1.4 and 6.2, Corollary 6.3);
- disjointness by corruption and by information complexity, INDEX, greater-than, Lovett's
  square-root-rank bound, and Göös–Pitassi–Watson with the Raz–McKenzie simulation theorem;
- the number-on-the-forehead model: generalized inner product, Exact-`N`, and deterministic and
  randomized lower bounds for disjointness.

It also includes a reader's guide to Zhang's paper, [`papers/Zha26/`](papers/Zha26/README.md),
with a Lean file that CI compiles to check the statements it shows.
