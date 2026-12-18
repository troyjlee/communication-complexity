# Communication complexity in Lean

[![CI](https://github.com/troyjlee/communication-complexity/actions/workflows/ci.yml/badge.svg)](https://github.com/troyjlee/communication-complexity/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25091158.svg)](https://doi.org/10.5281/zenodo.25091158)

A Lean 4 and Mathlib library for communication complexity. It covers the two-party model
(deterministic, nondeterministic, randomized, one-way and bounded-round protocols, and information
complexity) and the multiparty number-on-the-forehead model, and proves lower bounds from classic
and recent papers. Its first application was Zhijun Zhang's *Settling Nondeterministic
Communication Complexity of Graph Connectivity* [Zha26]. Its latest is Sherstov's lower bound for
randomized multiparty disjointness [She13], in the form given by Rao and Yehudayoff [RY15].

- [`papers/Zha26/`](papers/Zha26/README.md) is a reader's guide to Zhang's paper. It shows the
  Lean statements of the main theorems with every definition they use, explains each in ordinary
  mathematical language, and says where the Lean statements differ from the paper.
- [`docs/RESULTS.md`](docs/RESULTS.md) lists the results with their Lean names.
- [`docs/CONVENTIONS.md`](docs/CONVENTIONS.md) fixes the models, the encodings and the
  conventions for constants.
- [`docs/plans/`](docs/plans/) holds one plan per group of results. Each plan states its target
  theorems with their constants, follows a source proof, and records where the formalization
  departs from it.

## Main results

All names are in the `CommunicationComplexity` namespace.

**Graph connectivity** (Zhang [Zha26]). Alice and Bob each hold some of the edges of an
`N`-vertex graph and decide whether the graph is connected.

- The nondeterministic complexity is `Θ(N log N)` (Theorem 1.1:
  `GraphConnectivity.conn_lowerBound`, `conn_upperBound`, `conn_certComplexity_isTheta`), through
  Theorem 4.1 for a permutation problem (`theorem41`). Explicitly, every certificate system has
  length at least `(1/80) N log₂ N` once `N ≥ 2^162` (`conn_lowerBound_threshold`).
- Randomized protocols with error `ε ∈ (0, 1/3)` cost `Ω(N log min(1/ε, N))` (Theorem 1.2,
  `GraphConnectivity.connRandomizedLowerBound`), so the complexity at error `1/N` is
  `Θ(N log N)`.
- `r`-round protocols cost `Ω(N/r · log N)` for `r = O(log N)` (Theorem 1.3,
  `Rounds.connRoundLowerBound`). The same holds for bipartiteness, cycle-freeness, and Eulerian
  and Hamiltonian graphs (Theorem 6.2), and `p`-pass streaming algorithms need
  `Ω(N/p² · log N)` bits of memory (Corollary 6.3, `Rounds.streamingConnLowerBound`). The
  underlying bound for the composed problem `IP∘PC` is Theorem 1.4 (`Rounds.ipPcLowerBound`).

**Two-party classics.**

- Foundations: rectangles, covers, certificates and protocol trees; amplification; the log-rank
  and discrepancy bounds; Yao's minimax principle; Newman's theorem; and the
  Aho–Ullman–Yannakakis bound `D ≤ (N₀ + 1)(N₁ + 2)`.
- Disjointness: `D(DISJ_n) = n + 1` (`Examples.disjointness_detComplexity`). Randomized
  protocols cost `Ω(n)`, by Razborov's corruption lemma (`Examples.disjointness_publicCoin_linear`)
  and, independently, at least `n (1 − 2ε)² / 16` by information complexity
  (`disjInformationLowerBound`, Bar-Yossef–Jayram–Kumar–Sivakumar).
- INDEX: one-way protocols cost at least `n (1 − h(ε))` (`indexOneWayLowerBound`,
  Kremer–Nisan–Ron), against `⌈log₂ n⌉ + 1` bits for two-way protocols (`index_separation`).
- Greater-than: `D(GT_n) = n + 1`, and `Θ(log n)` with public coins
  (`GreaterThan.gt_publicCoin_theta`, `GreaterThan.gt_separation`).
- Lovett's bound: every Boolean matrix whose `±1` form has real rank `r` has a deterministic
  protocol of depth at most `2881 √(r + 1) log₂ (r + 2)` (`exists_hasProtocol_sqrt_rank`).
- The cube-root rank bound (Song–Zhang,
  [2612.01226](https://hexagonmath.org/pdf/2612.01226v1)): one absolute constant `C` such that
  every Boolean matrix whose `0/1` form has real rank `r ≥ 1` has a deterministic protocol of
  cost at most `C r^{1/3} log⁷(2r)` and, under every product distribution, a monochromatic
  rectangle of mass at least `exp(−C r^{1/3} log⁷(2r))` (`CubeRootRank.mainBound`).
- The subpolynomial rank bound (Luo,
  [2612.02635](https://hexagonmath.org/pdf/2612.02635v1)): one absolute constant `C` such that
  every Boolean matrix whose `±1` form has real rank `r` has a deterministic protocol of cost at
  most `H_C(r) = exp(C √(ℓ(r) · ℓ(ℓ(r))))`, where `ℓ(x) = max(1, ln x)` (the paper takes each
  logarithm to be at least one), and, under every product distribution, a monochromatic
  rectangle of mass at least `exp(−H_C(r))` (`SubpolyRank.mainBound`). The cost is
  `o(r^ε)` for every `ε > 0` (`SubpolyRank.detComplexity_le_mul_rpow`). The proof includes
  Brouwer's fixed-point theorem for closed balls (`Brouwer.exists_fixedPoint_closedBall`).
- Deterministic communication against the partition number (Göös–Pitassi–Watson):
  `D ≥ Ω̃(log^{1.5} χ)` and `D ≥ Ω̃(log² χ₁)` for explicit families (`Partition.gpwTheorem1`,
  `Partition.gpwTheorem2`), with the Raz–McKenzie simulation theorem
  (`Partition.simulationTheorem`).

**Arthur–Merlin, SBP and QMA on total functions.** Separations of communication classes on
total Boolean functions of two `N`-bit strings, with explicit constants; `B = ⌈log₂ N⌉`. The
plans `AM_TOTAL_PLAN.md` and `SBP_*_PLAN.md` in [`docs/plans/`](docs/plans/) give the models.

- AM versus MA: a family of total functions in AM and outside MA
  (`ArthurMerlin.exists_inAM_not_inMA`). For every `N ≥ 2^1524` there is one with AM
  certificates of `3B` bits, perfect completeness and soundness error `1/4`, while every MA
  protocol of error `1/3` with `a` proof bits and `c` bits of communication has
  `N < (256(a + c + 2))^36` (`ArthurMerlin.total_separation`). The proof uses an explicit dual
  polynomial for OR on the cube, ported from
  [`approx-degree-or`](https://github.com/troyjlee/approx-degree-or).
- SBP: query and communication SBP are not closed under intersection for total functions
  (`SBP.not_closed_under_intersection`, `SBP.communication_not_closed_under_intersection`), and a
  family in SBP is outside MA (`SBP.exists_inSBP_not_inMA`).
- SBP versus QMA: a family of total functions in SBP and outside QMA
  (`QMA.exists_inSBP_not_inQMA`). For every `N ≥ 2^256` there is one with SBP cost `26B` for
  which every QMA verifier with `a` proof qubits and `c` qubits of communication has
  `N < (2^35(a + c + 1))^4 B^2` (`QMA.weight_communication_bounds`).

**Number on the forehead.** `k` players each see every input but their own and write on a shared
blackboard.

- The model, the cube bound and generalized discrepancy, after Lee–Shraibman [LS09]. Generalized
  inner product costs at least `n / 4^{k−1} + log₂ (1 − 2ε)`, and Grolmusz's protocol costs
  `(k − 1)(⌈n / (2^{k−1} − 1)⌉ + 1)` (`NOF.gip_bounds`).
- Randomized disjointness: every public-coin protocol with error `ε ≤ 1/3` costs at least
  `√n / (2^77 k 2^k) − 1`, which is `Ω(√n / (k 2^k))` (Sherstov [She13]:
  `NOF.nofDisjRand_lowerBound_explicit`, `NOF.nofDisjRandLowerBound`). The library also proves
  the earlier bounds `n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4` (Lee–Shraibman and
  Chattopadhyay–Ada, `NOF.nofDisj_lowerBound_explicit`) and `(n / 4^k)^{1/4} / 500 − 3`
  (Sherstov [She12]), and compares them with the new bound.
- Deterministic disjointness costs at least `n / 4^{k+1}` (Rao–Yehudayoff [RY15],
  `NOF.nofDisjDetLowerBound`).
- Exact-`N` for three players (Chandra–Furst–Lipton): the cost tends to infinity with `N`, by the
  corners theorem, and `35 √(log₂ N)` bits suffice (`NOF.exactNLowerBound`,
  `NOF.exactNUpperBound`).

One statement of these papers is not formalized: Theorem 6.2 for planarity, since Mathlib has no
planar graphs.

## Dependencies

Lean `v4.35.0-rc2` and Mathlib, pinned to commit `0653561` in [`lean-toolchain`](lean-toolchain),
[`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json). There are no
other dependencies. The modules in `CommunicationComplexity/ApproxDegree/` are ported from the
author's approximate-degree library [`approx-degree-or`](https://github.com/troyjlee/approx-degree-or) (version 0.1.0; `CubeReduction.lean` from
version 0.2.0) and adapted to this toolchain; each records its source file.

## Build

Install [elan](https://lean-lang.org/install/), then run from the repository root:

```sh
lake exe cache get
lake build --wfail
```

The cache command fetches compiled Mathlib. The default build compiles the
`CommunicationComplexity` library and the `CommunicationComplexityChecks` examples and treats
warnings as errors. `LEAN_NUM_THREADS=1` helps on machines with limited memory.

## Verification

The library has no `sorry` and no axioms of its own.
[`CommunicationComplexityChecks/Axioms.lean`](CommunicationComplexityChecks/Axioms.lean), part of
the default build, uses `#guard_msgs` to require that each headline theorem depends on exactly
`[propext, Classical.choice, Quot.sound]`, so a new axiom or a `sorry` fails the build. CI runs
the build on every push. It also compiles
[`papers/Zha26/VerifyHeadlineTheorems.lean`](papers/Zha26/VerifyHeadlineTheorems.lean),
[`papers/SZ26/VerifyHeadlineTheorems.lean`](papers/SZ26/VerifyHeadlineTheorems.lean) and
[`papers/Luo26/VerifyHeadlineTheorems.lean`](papers/Luo26/VerifyHeadlineTheorems.lean), which
restate each theorem shown in the [Zhang reader](papers/Zha26/README.md), the
[Song–Zhang reader](papers/SZ26/README.md) and the [Luo reader](papers/Luo26/README.md) word for
word and prove it by citing the library, so these restatements cannot drift from what the library
proves. CI does not compare the Markdown readers with these files: that each Lean block in a
reader is copied exactly from its source is checked when the reader is written.

Most groups state their targets first, as definitions in an `Interfaces.lean` file (for example
`NOF.NofDisjRandLowerBound`), and prove them in other files. Theorems such as
`NOF.disjRandTargets` collect the proved targets without hypotheses. The checks library applies
the results to small cases, which shows that their hypotheses can be met and their bounds are not
vacuous.

Lean checks the statements and the proofs. Whether a statement says what the paper says is a
matter of interpretation; the plans and the docstrings record each choice.

## How this was built

Troy Lee directed the work. The Lean code was written by Claude (Anthropic) in Claude Code and
audited by Codex (OpenAI), between 4 November and 16 December 2026.

- **Plans.** Each group of results began with a plan in [`docs/plans/`](docs/plans/): the target
  statements with their constants, the route through the source proof, the Mathlib API to reuse,
  and a division into stages. Most plans were audited by Codex before work began.
- **Protected statements.** Once a target statement was written, a later change to it needed the
  author's explicit approval. This is why the `Interfaces.lean` files restate their definitions as
  theorems by `Iff.rfl`: the statement text itself is checked.
- **A write–audit loop for each stage**, run by the author's `lean-loop` tool. Claude writes the
  stage. A gate then checks the build with `--wfail`, the axioms, a list of banned constructs, and
  that no protected statement changed. Codex then audits the stage adversarially: it reads the
  changes against the papers and the plan, writes and runs its own Lean probes (for example, that
  a hypothesis can be met), and either approves or lists findings. Claude fixes or disputes each
  finding. A stage gets at most three audits; anything still open goes to the author.
- **Parallel stages.** Independent stages were written in parallel by Claude subagents in
  separate git worktrees, and merged after their audits.
- **Records.** Each plan's status and "As built" paragraphs record what was proved and where the
  formalization departs from the plan or the paper, including errors found in sources. The audit
  reports are not part of this repository.

## References

Each plan lists its sources in full. The main ones:

- [Zha26] Z. Zhang, *Settling Nondeterministic Communication Complexity of Graph Connectivity*,
  [ECCC TR26-269](https://eccc.weizmann.ac.il/report/2026/269/).
- [LS09] T. Lee and A. Shraibman, *Lower Bounds in Communication Complexity*, Foundations and
  Trends in TCS 3(4), 2009, [doi:10.1561/0400000040](https://doi.org/10.1561/0400000040).
- [She12] A. Sherstov, *The multiparty communication complexity of set disjointness*, STOC 2012.
- [She13] A. Sherstov, *Communication lower bounds using directional derivatives*, J. ACM 61(6),
  2014; ECCC TR13-005.
- [RY15] A. Rao and A. Yehudayoff, *Simplified lower bounds on the multiparty communication
  complexity of disjointness*, CCC 2015; ECCC TR14-060.
- S. Lovett, *Communication is bounded by root of rank*, J. ACM 63(1), 2016,
  [arXiv:1306.1877](https://arxiv.org/abs/1306.1877).
- Z. Song and X. Zhang, *Communication is Bounded by Cubic Root of Rank*, Hexagon 2612.01226v1,
  2026, [hexagonmath.org/2612.01226v1](https://hexagonmath.org/2612.01226v1).
- J. Luo, *A Subpolynomial Bound for the Log-Rank Problem*, Hexagon 2612.02635v1, 2026,
  [hexagonmath.org/pdf/2612.02635v1](https://hexagonmath.org/pdf/2612.02635v1).
- M. Göös, T. Pitassi and T. Watson, *Deterministic communication vs. partition number*, FOCS 2015.
- A. Razborov, *On the distributional complexity of disjointness*, Theoretical Computer Science
  106(2), 1992.
- Z. Bar-Yossef, T. S. Jayram, R. Kumar and D. Sivakumar, *An information statistics approach to
  data stream and communication complexity*, JCSS 68(4), 2004.

## License and attribution

Apache License 2.0. Formalization by Troy Lee, with AI-assisted development using Claude and
Codex. [`CITATION.cff`](CITATION.cff) provides citation metadata for the software; please also
cite the papers above for the mathematical results. Releases are archived on Zenodo: version 0.4.0
is [doi:10.5281/zenodo.25366491](https://doi.org/10.5281/zenodo.25366491), version 0.3.0 is
[doi:10.5281/zenodo.25320485](https://doi.org/10.5281/zenodo.25320485), version 0.2.0 is
[doi:10.5281/zenodo.25245869](https://doi.org/10.5281/zenodo.25245869), version 0.1.0 is
[doi:10.5281/zenodo.25091159](https://doi.org/10.5281/zenodo.25091159), and
[doi:10.5281/zenodo.25091158](https://doi.org/10.5281/zenodo.25091158) always resolves to the latest
version.
