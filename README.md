# Communication complexity in Lean

A Lean 4 library for two-party communication complexity. Its first substantial application is the
nondeterministic lower bound of Zhijun Zhang, *Settling Nondeterministic Communication Complexity
of Graph Connectivity* (ECCC TR26-269, [`docs/nondeterministic.pdf`](docs/nondeterministic.pdf)),
Theorem 4.1.

- Plan: [`COMMUNICATION_COMPLEXITY_PLAN.md`](COMMUNICATION_COMPLEXITY_PLAN.md)
- Conventions: [`docs/CONVENTIONS.md`](docs/CONVENTIONS.md)
- Reuse audit: [`docs/REUSE_AUDIT.md`](docs/REUSE_AUDIT.md)

## Status

Milestone 0 (audit and specification). The project builds. The conventions are fixed, and the
target statements are stated in `CommunicationComplexity/GraphConnectivity/Interfaces.lean`:
the lower and upper bounds of Theorem 4.1 for the permutation problem `BConn n`, and Lemma 4.6.
**None of the target statements is proved yet.** The only proved results are small lemmas about
certificate systems and full cycles, and the sanity checks in `CommunicationComplexityChecks`.

## Building

```sh
lake exe cache get
lake build --wfail
```

Lean `v4.35.0-rc2` with a pinned mathlib commit; see `lakefile.toml`.
