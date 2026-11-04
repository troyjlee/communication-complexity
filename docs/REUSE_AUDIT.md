# Reuse audit (Milestone 0)

This audit was done on 2026-11-04 against our pin, Lean `v4.35.0-rc2` and mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. The external repositories were shallow-cloned and
read, not built. Line numbers refer to the commits named below.

## AUY83 Lean development

Repository: <https://github.com/Mintpath/auy-83-lean>, commit `4d343ad` (2026-07-25).

- **Pins.** Lean `v4.28.0` with mathlib tag `v4.28.0`, about 6200 mathlib commits behind ours.
- **License.** Inconsistent: the `LICENSE` file is Apache-2.0, but the README and the file
  headers say MIT. This must be clarified before any text is copied.
- **Size.** About 1,600 lines in `Basic`, `FoolingSets`, `Rectangles`, `Formulas`, `GF2` and
  `LowerBounds`. Every file imports all of `Mathlib`.
- **Model.** Inputs are full assignments `Fin n → Bool` with a variable partition. Matrix
  entries are `commMatrixEntry f S αL αR`. There is no general `X → Y → Bool` problem and no
  promise.
- **Rectangles and covers.** A rectangle is a pair of `Finset`s of assignments. `pp₁` is the
  `sInf` of the sizes of covers of the 1-entries (`Rectangles.lean:78`).
- **Protocols.** `ProtocolTree` (`Rectangles.lean:88`) is a binary tree with leaves labelled by
  `(Bool, Rectangle)`. Its validity condition only asks that the leaves be monochromatic and
  cover everything, so the splits do not determine the rectangles. It has no cost or depth, no
  transcripts and no output convention, and the library has no deterministic or nondeterministic
  complexity.
- **Results.** The fooling-set bound `foolingSet_le_pp₁` and a counting bound
  `cover_size_counting` (`LowerBounds.lean`), inner-product bounds on `pp₁`, and multi-output
  fooling-set comparisons. Its formula-size measure is never related to `pp₁` by a theorem.
- **Escape hatches.** None. The proofs rely heavily on `grind`, `aesop`, `simp +decide`, `erw`
  and `induction'`, so they are likely to break across 6200 mathlib commits.

**Decision (project owner, 2026-11-04): no code from this development.** Nothing is copied,
adapted or translated from it, with or without attribution, and it is not a dependency. Its
definitions are too specialized for our promised, type-generic problems, its protocol trees are
not protocols, and its license is inconsistent. The fooling-set and cover-counting bounds are
standard results. Milestone 1 proves them independently on `Problem X Y`, citing the original
paper (Aho, Ullman and Yannakakis, STOC 1983) or a textbook, not this development.

## PFR entropy development

Repository: <https://github.com/teorth/pfr>, `master` at `7e7fadf` (2026-10-29). License
Apache-2.0.

- **Pins.** Lean `v4.36.0-rc2`, with a mathlib commit 1016 commits **ahead** of ours (our pin is
  an ancestor). A Lake dependency would force a toolchain upgrade, and extraction means
  backporting.
- **Definitions** (`PFR/ForMathlib/Entropy/`). `entropy X μ` is the measure entropy of
  `μ.map X`, computed with `negMulLog`, so it is in **nats**. `condEntropy` and `mutualInfo` are
  defined from it.
- **Setup required.** Measurable random variables on a measure space, a countable codomain with
  `MeasurableSingletonClass`, `FiniteRange X`, and `IsZeroOrProbabilityMeasure μ`.
- **Lemmas we need**, all in `Entropy/Basic.lean`:
  - entropy of a uniform variable: `IsUniform.entropy_eq`, `entropy_eq_log_card`;
  - bounds by the size of the support: `entropy_le_log_card` (line 82),
    `entropy_le_log_card_of_mem`;
  - chain rule: `chain_rule` (line 575);
  - conditioning reduces entropy: `condEntropy_le_entropy` (line 1076);
  - subadditivity: `entropy_pair_le_add` (line 740);
  - injective maps and functions of a variable: `entropy_comp_of_injective`, `entropy_comp_le`.
  
  The fiber bound `H(X | F(X)) ≤ E log₂ |fiber|` is not present. It follows from
  `condEntropy_eq_sum` and `entropy_le_log_card_of_mem`.
- **Import closure** of `Entropy/Basic`: 27 PFR files, about 6,000 lines, including kernel
  entropy and disintegration. Its only external dependency is mathlib.

**Decision (project owner, 2026-11-04): a self-written finite entropy.** Two options were
considered:

1. extract a trimmed copy of PFR's `Entropy/Measure.lean` and part of `Entropy/Basic.lean`, with
   Apache-2.0 attribution, and backport it to our pin;
2. write a small finite Shannon entropy in bits on `Real.negMulLog`.

Option 2 was chosen. The application needs entropy only of finite distributions (uniform ones and
their conditionals), and option 2 avoids measure theory and the backport. PFR is not a
dependency, and no code is taken from it; at most it serves as a guide to statements. The
implementation is in `CommunicationComplexity/Probability/`:

- `FinDist`, a real-weighted distribution on a finite type, with a bridge `FinDist.ofPMF` from
  mathlib's `PMF`;
- laws of random variables;
- `shannon`, `FinDist.entropy` and `FinDist.condEntropy`.

The library keeps this single entropy definition (see `CONVENTIONS.md`).

## Pinned mathlib

- **Shannon entropy.** There is none for a general finite distribution. What exists is
  `Real.negMulLog`, `Real.binEntropy` and `Real.qaryEntropy` (functions of `p`), the KL
  divergence `klDiv`, and topological entropy.
- **Permutations.**
  - `Equiv.Perm.SameCycle`, `Equiv.Perm.IsCycleOn`, `IsCycle.isCycleOn`.
  - `instDecidableRelSameCycle` (`GroupTheory/Perm/Cycle/Factors.lean`).
  - `isCycle_finRotate`, `support_finRotate`.
  - `card_of_cycleType_singleton` (`GroupTheory/Perm/Centralizer.lean`) counts the `n`-cycles in
    `Perm α` as `(n-1)! * choose (card α) n`, which is `(n-1)!` when `card α = n`.
  - No lemma links `IsCycleOn univ` with `∀ x y, SameCycle`. This project proves
    `isFullCycle_iff_forall_sameCycle`.
- **Logarithms.**
  - `Nat.clog_le_iff_le_pow`, `Nat.lt_clog_iff_pow_lt`, `Nat.le_pow_clog`, `Nat.clog_pow`.
  - `Real.logb` basics, and `Real.natCeil_logb_natCast : ⌈logb b n⌉₊ = Nat.clog b n`.
- **Graphs.**
  - `SimpleGraph.Connected` with `Connected.mono`, and `sup_adj`.
  - Decidability of `Connected` and `Reachable` on finite graphs
    (`Combinatorics/SimpleGraph/Connectivity/Finite.lean`).
- **Probability.** `PMF` and `IsZeroOrProbabilityMeasure` are present.
