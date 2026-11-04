# Communication complexity in Lean

A Lean 4 library for two-party communication complexity. Its first substantial application is the
nondeterministic lower bound of Zhijun Zhang, *Settling Nondeterministic Communication Complexity
of Graph Connectivity* (ECCC TR26-269, [`docs/nondeterministic.pdf`](docs/nondeterministic.pdf)),
Theorem 4.1.

- Plan: [`COMMUNICATION_COMPLEXITY_PLAN.md`](COMMUNICATION_COMPLEXITY_PLAN.md)
- Conventions: [`docs/CONVENTIONS.md`](docs/CONVENTIONS.md)
- Reuse audit: [`docs/REUSE_AUDIT.md`](docs/REUSE_AUDIT.md)

## Status

- **Milestone 0** (audit and specification) is done. The conventions are fixed, and the target
  statements are stated in `CommunicationComplexity/GraphConnectivity/Interfaces.lean`: the
  lower and upper bounds of Theorem 4.1 for the permutation problem `BConn n`, and Lemma 4.6.
- **Milestone 1** (rectangle foundation) covers problems and local reductions, monochromatic
  rectangles and covers, and certificate systems. The following are proved:
  - certificates are equivalent to covers, so `N_b = ⌈log₂ C_b⌉`;
  - complement duality;
  - the counting and fooling-set bounds;
  - deterministic public-output protocol trees, whose transcripts are rectangles, so `N_b ≤ D`;
  - for equality on `m` bits, `N₁ = m` and `C₁ = 2^m`, `N₀ ≤ ⌈log₂ 2m⌉`, and
    `m ≤ D ≤ m + 1`.

**None of the paper's target statements is proved yet.** They are the goals of Milestones 3–6.

## Building

```sh
lake exe cache get
lake build --wfail
```

Lean `v4.35.0-rc2` with a pinned mathlib commit; see `lakefile.toml`.
