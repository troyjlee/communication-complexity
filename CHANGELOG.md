# Changelog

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
