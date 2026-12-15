# Changelog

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
