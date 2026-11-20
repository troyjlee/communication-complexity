# Changelog

## 0.1.0 (2026-11-19)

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
