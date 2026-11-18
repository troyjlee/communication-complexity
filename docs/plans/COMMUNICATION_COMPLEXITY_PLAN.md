# Plan for a Lean communication complexity library

The aim is to build a reusable Lean 4 library for two-party communication
complexity, with the nondeterministic lower bound in
[Zhijun Zhang, *Settling Nondeterministic Communication Complexity of Graph
Connectivity*](https://eccc.weizmann.ac.il/report/2026/269/) (ECCC TR26-269) as the first substantial application.
The immediate target is Theorem 4.1, particularly its lower-bound direction;
the relevant proof is in Sections 4 and 4.1, printed pages 8–14. The library
should also define deterministic and randomized communication and establish
enough standard results to make those definitions useful independently.

The recommended order is to build a small, coherent foundation, prove the
rectangle-cover characterization of nondeterminism, and then develop the
permutation and entropy tools needed by the paper. Randomized models belong in
the initial library, but the paper's randomized lower bounds and a comprehensive
information complexity theory should follow the nondeterministic theorem.

This is an implementation plan, not a claim that the proposed declarations
already exist or compile. `README.md` records which milestones are done;
Milestone 0's conventions are in `docs/CONVENTIONS.md` and its reuse audit in
`docs/REUSE_AUDIT.md`.

## 1. Precise mathematical targets

Write `Perm n := Equiv.Perm (Fin n)`. Define the Boolean communication problem
`BConn n` on pairs of permutations by

\[
  \operatorname{BConn}_n(a,b)=1
  \quad\Longleftrightarrow\quad
  b^{-1}a\text{ has one orbit on }\operatorname{Fin}(n).
\]

Thus `BConn n` corresponds to the paper's `bConn` on **2n vertices**. The size
parameter in the Lean application should consistently count vertices on one
side, with a separate translation to the paper's vertex count.

The main lower-bound statement should first have explicit asymptotic
quantifiers:

\[
  \exists c>0\;\exists n_0\;\forall n\ge n_0,\qquad
  c\,n\log_2 n\le N_1(\operatorname{BConn}_n).
\]

Here `N₁` is the accepting-certificate complexity defined below. Also export
the corresponding result for the operational nondeterministic model, together
with an `Asymptotics.IsBigO` formulation of the lower bound. For example,
`n ↦ n * log₂ n` is big-O of the real-valued complexity function. Do not express
an asymptotic lower bound as an inequality required at every small input size.

There are three completion levels:

1. **Core application:** the above lower bound, with all supporting lemmas
   proved and the connection to nondeterministic protocols established.
2. **Full Theorem 4.1:** add an upper bound by transmitting Alice's permutation,
   giving `N₁(BConn n) = Θ(n log n)` and the operational counterpart.
3. **Ordinary graph connectivity:** explicitly reduce `BConn` to connectivity
   with disjoint edge ownership in simple graphs, and prove the matching upper
   bound. This supplies the graph-model interpretation in Theorem 1.1.

The query lower bound in Corollary 4.2 and the randomized theorems in Sections
5–7 are subsequent applications, not prerequisites for these three levels.

## 2. Core design and conventions

### Problems, promises, and reductions

Use arbitrary types `X`, `Y`, and `O` for protocol definitions. Add `Fintype`
assumptions where cardinalities, enumeration, finite probability, or numerical
complexities require them.

Start with a promised Boolean problem: a domain `D ⊆ X × Y` and a function
`f : X → Y → Bool`, whose values outside `D` are irrelevant. A total problem
has `D = Set.univ`. Keep protocol output types generic so that a specification
relation `R : X → Y → O → Prop` can later support search problems without
changing the protocol datatype.

Define local reductions by maps `α : X → X'` and `β : Y → Y'`, with proofs
that valid inputs map to valid inputs and that answers are preserved. Prove
composition, restriction, relabeling, and complexity monotonicity once for
each model. Input swapping and output complementation should have named
lemmas; bounds involving an output owner must account for swapping that owner.

For promised problems, a monochromatic rectangle is a genuine product
`A × B` whose **valid** inputs all have the specified value. Its points outside
the promise are permitted. In particular, intersecting a product with a
non-product promise does not generally give another product.
For a fooling set on a promise, each pair of distinct elements must have a
cross-pair that is both valid and has the opposite output value.

### Deterministic protocols

Use a finite binary protocol tree with three constructors: an output leaf,
an Alice node labelled by `X → Bool`, and a Bob node labelled by `Y → Bool`.
The node determines which local function is evaluated; its result chooses the
next subtree. Define execution, transcripts, correctness on a promise, and
worst-case bit cost. Tree depth is a convenient initial cost convention;
normalization should remove unreachable branches when comparing with a
semantic maximum over executions.

The first core model should have **public output leaves**: the output is
determined by the transcript. Separately define terminal output by Alice or
Bob as a function of that party's input and the transcript. The paper uses
output by the receiver of the last message. For Boolean output, prove that
publishing a receiver's answer costs at most one extra bit. Name the
complexities so this distinction is visible, rather than identifying them by
definition.

Start numerical results with predicates such as “there exists a correct
protocol of cost at most `c`.” Define minimum costs over natural numbers only
after proving existence for finite input spaces. If extending numerical
complexities to arbitrary input spaces, use `WithTop ℕ` for impossibility,
rather than letting an empty minimization silently return zero.

One-way communication is a restriction on speakers, not on tree depth.
Later introduce message protocols with explicit binary encodings and message
boundaries, proving their compilation to bit trees. Define a round as one
message in that model. A bound on the number of tree edges is a bit bound,
not a round bound. Preserve the paper's Alice-first convention where relevant.

### Nondeterminism and rectangle covers

Make the accepting side explicit. A cost-`c` certificate system has a shared
certificate `w : Fin c → Bool` and two local predicates `checkA x w` and
`checkB y w`. Correctness requires, for every promised input,

\[
  f(x,y)=1\iff\exists w,\;\operatorname{checkA}(x,w)
                                \land\operatorname{checkB}(y,w).
\]

This measures certificate length; local computation is free and the two
checks are required to be local. Define `N₀` by reversing the accepting value,
equivalently by applying `N₁` to the complement. The paper's nondeterministic
lower bound is for certifying **connectivity**, not non-connectivity.

Let `C_b(f)` be the minimum number of `b`-monochromatic rectangles covering
the valid `b`-inputs. Prove

\[
  N_b(f)=\left\lceil\log_2\max(1,C_b(f))\right\rceil.
\]

Use `Nat.clog 2` for the integer logarithm. Handle the empty accepting set
explicitly: it has cover number zero and certificate complexity zero, using
an always-rejecting verifier.

Also provide an operational nondeterministic model and its comparison with
certificates. Charge guessed bits as well as communicated verification bits;
acceptance means that some guessed execution accepts. An accepting transcript
of cost at most `c` yields a rectangle, with at most `2^c` accepting transcripts
after a suitable bounded-length normalization. Conversely, a cover can be
verified using its rectangle index and at most two extra bits for public
output, or one for Bob's output. Prove these conversions with their constants.
The exact logarithm-of-cover equality belongs to the certificate convention;
verification communication must not disappear from an operational definition.

### Randomized protocols

Use Mathlib's `PMF` with a small finite-distribution interface shared by the
randomized and entropy developments. Initially work with finite random seed
spaces and state that scope explicitly.

- **Public coins:** a distribution over deterministic protocols, independent
  of the inputs, with the sampled protocol known to both parties. Equivalently,
  a public seed selects the protocol. Every supported protocol has cost at
  most the stated budget.
- **Private coins:** independent seed spaces for Alice and Bob, with a
  deterministic protocol on `(X × SeedA)` and `(Y × SeedB)`. Each node may use
  only the speaking party's augmented input. Arbitrary distributions over
  public protocol trees do not by themselves define private randomness.
- **Correctness:** for each promised input, the probability of an incorrect
  answer is at most `ε ∈ [0,1]`. Keep worst-case input error separate from
  average error under an input distribution supported on the promise.
  The communication budget is worst case
  over inputs and supported seeds, as in the paper.

Define public-coin, private-coin, distributional, and one-sided-error variants
with explicit parameters. Prove that deterministic protocols embed in both
randomized models, and that a private-coin protocol can be simulated with
public coins. Specify which input value may incur error in each one-sided
variant; majority amplification requires an initial error below `1/2`.
Infinite random tapes and equivalence with broader probabilistic
models can be added through a separate normalization theorem if needed.

### Arithmetic and probability conventions

Communication costs and cardinalities are natural numbers; entropy and
analytic estimates are real numbers. Centralize coercion and logarithm
lemmas. Use `log₂ x = Real.log x / Real.log 2` for entropy in bits and prove
bridges to `Nat.clog 2`. Do not assume an imported entropy API uses base two.

Uniform distributions require a nonempty finite set. Conditioning lemmas
must distinguish positive-probability events; null fibers contribute zero
to averaged conditional entropy. Empty rectangles should be handled before
taking logarithms of their sizes.

## 3. Initial reusable results

The following gives the library a useful textbook core without making all of
communication complexity a prerequisite for the application.

| Area | Initial results | Priority |
| --- | --- | --- |
| Rectangles | Product and cross-pair characterizations; intersections; transpose; pullback along local maps; cardinality of a product | Required |
| Deterministic protocols | Each transcript defines a rectangle; public-output leaves partition the input space into monochromatic rectangles; at most `2^c` leaves at depth `c` | Required |
| Basic upper bounds | Sending an encoding of one party's input; constant functions; one-way protocols; local preprocessing and reductions | Required |
| Nondeterminism | Certificate/cover equivalence; complement duality; `N₀,N₁ ≤ D` for compatible output conventions | Required |
| Counting bounds | If each accepting rectangle contains at most `M` points of a finite accepting set `S`, every `k`-rectangle cover satisfies `|S| ≤ kM` | Required |
| Fooling sets | A `b`-fooling set has at most one element in each `b`-rectangle; obtain a logarithmic certificate lower bound | Early library result |
| Randomized foundations | Error monotonicity, model simulations, local reductions, and fixing coins under a specified input distribution | Early library result |
| Distributional bounds | The lower-bound direction of Yao's principle from averaging; full finite minimax equivalence as a later theorem | Early, then extend |
| Amplification | Independent repetition and majority, with a proved error estimate and explicit communication/round accounting | After basic probability support |
| Rank and discrepancy | Deterministic log-rank lower bound over a field; distributional discrepancy bound for public-coin protocols | After the target theorem |
| Further comparisons | Deterministic upper bounds from two-sided certificate covers for total functions; private/public coin comparisons via Newman's theorem | Later |

Keep arbitrary rectangle partitions distinct from partitions induced by
protocol trees. A partition into `k` rectangles does not automatically supply
a protocol of depth `ceil(log₂ k)`.

Use small standard problems as substantive checks of the definitions:

- **Equality on `m` bits:** the diagonal is a `2^m`-element 1-fooling set,
  and its singleton cover proves `N₁ = m`; deterministic complexity is
  linear. A differing coordinate and its bit orientation give short
  certificates for inequality.
- **Disjointness:** specify that output 1 means disjoint. Complementary pairs
  give a large 1-fooling set; non-disjointness has certificates consisting of
  an intersecting coordinate.
- **Randomized equality:** shared random parity tests give constant
  communication for constant error and `O(log(1/ε))` communication in general.
  This also checks that public random bits are free while certificate bits
  are charged. In particular, do not assert that one-sided public-coin
  communication always upper-bounds certificate complexity without charging
  for the seed.

## 4. The paper's proof as a sequence of formal developments

### A. Full cycles and the number of accepting inputs

Define full cycles using transitivity on all vertices, preferably
`p.IsCycleOn Set.univ`, for `n ≥ 1`. Mathlib's `IsCycle` excludes the identity
and allows fixed points outside a nontrivial cycle, so it is insufficient on
its own. In particular, the unique permutation on `Fin 1` must count as a
full cycle. Give the empty type an explicit convention outside the main
theorem's domain.

Develop invariance under inverse and relabeling, cyclic order of three
distinct vertices, and the linear order obtained by choosing a starting
vertex on a full cycle. Specify permutation multiplication by its action on
elements before translating expressions such as `b⁻¹ * a`.

Prove the cycle-counting identity and the resulting accepting-input count:

\[
  |\{c:\operatorname{Perm}(n):c\text{ is a full cycle}\}|=(n-1)!,
  \qquad
  T_n=|\operatorname{BConn}_n^{-1}(1)|=n!(n-1)!.
\]

The second identity comes from the bijection `(b,c) ↦ (b*c,b)`. The first
can use an ordering of all vertices after a chosen starting vertex, with
`n = 1` treated explicitly.

### B. Rectangle shrinking: Lemma 4.4

For a nonempty 1-rectangle `A × B`, with `n > 1`, choose `u,v` such that
some `a ∈ A` satisfies `a(u)=v`. Show that every `b ∈ B` satisfies `b(u) ≠ v`.
Define the two operations from the paper:

- Restrict such an `a` to a bijection from vertices other than `u` to vertices
  other than `v`.
- Shortcut `b` on the same types by redirecting `b⁻¹(v)` to `b(u)` and leaving
  all other remaining images unchanged.

First construct these as equivalences between subtypes. Prove their basic
evaluation, inverse, and reconstruction lemmas there. Only then transport
them to `Fin (n-1)` using fixed equivalences for the deleted vertex sets.
The renaming must depend only on `u,v`, so the images still form a product.

Prove algebraically that the reduced relative permutation is a full cycle
with `u` deleted. This establishes that the reduced rectangle is a
1-rectangle for `BConn (n-1)` and avoids making a graph-theory formalization
a prerequisite for Lemma 4.4.

### C. Collision multiplicities: Lemma 4.5

For distinct `x,y`, define

\[
  W_{x,y}(b)=\{w\notin\{x,y\}:\ (w,x,y)\text{ has this cyclic order in }
                              b^{-1}a\text{ for every }a\in A\}.
\]

With `z=b⁻¹(v)`, prove that another `b' ∈ B` with the same shortcut is
either `b`, or is uniquely determined by a vertex `w` and satisfies
`b⁻¹*b' = (u w z)`. Prove the three-cycle surgery fact: the wrong cyclic
order splits a full cycle into three orbits, whereas the compatible order
preserves one orbit. This gives an injection into `Option {w // w ∈ W}` and hence

\[
  |\{b'\in B:\operatorname{shortcut}_{u,v}(b')
                      =\operatorname{shortcut}_{u,v}(b)\}|
  \le |W_{u,b^{-1}(v)}(b)|+1.
\]

The orientation of the three-cycle and its multiplication side are important
proof obligations. Small explicit permutations are useful checks while
developing these lemmas.

### D. Finite entropy and the coloring argument: Lemma 4.6

This is the largest mathematical component. Separate it into reusable lemmas
rather than formalizing the entire argument in one declaration.

The required entropy interface is modest: entropy of a uniform distribution,
invariance under an injective encoding on the support, the chain rule,
conditioning reduces entropy, joint subadditivity, and support-size bounds
for conditional distributions. Include the fiber bound

\[
  H(X\mid F(X))\le
  \mathbb E\log_2|\{x\in\operatorname{supp}(X):F(x)=F(X)\}|.
\]

Use this actual fiber cardinality in the recurrence. It avoids introducing
the paper's auxiliary label `β` with a bound depending on the sampled value.

The coloring proof then has four parts:

1. **Finite hitting sets.** If a family of at most `m` subsets of an
   `n`-element set each has size at least `k`, where `0 < k ≤ n`, prove an appropriate
   `O((n/k) log(m+1))` sampling bound for a tuple hitting them all. An
   elementary proof uses the miss probability `(1-k/n)^t` and a union bound.
   A full Chernoff-bound library is unnecessary here.
2. **Dyadic coloring.** Group directed edges by
   `2^(i-1) ≤ |W_{u,v}(b)|+1 < 2^i`. For each group choose a hitting tuple
   for `W_{u,v}(b) ∪ {u}`. Color an edge by its group and the first hitting
   index. Use explicit integer group counts and sample sizes, then derive
   the logarithmic bounds. For example, sample size
   `ceil((n / 2^(i-1)) * (2 ln n + 1))` makes the union bound over fewer
   than `n²` edges strictly less than one for `n ≥ 2`. Take the division
   over the reals before applying the natural-number ceiling.
3. **Reconstruction.** Prove that incoming and outgoing vertex colors
   uniquely determine each cycle in the family. For a color with witness
   `w`, cut a reference cycle just before `w`. All edges of that color go
   forward in the resulting order; its actual cycle edges have rank
   difference one. Any matching with the same endpoint sets has the same
   sum of rank differences. Positivity forces all differences to remain
   one, hence the matching is unique. Explicitly show that an edge entering
   `w` cannot have this color, which handles the cyclic wraparound.
   Use integer rank differences so that subtraction is not truncated.
4. **Entropy estimate.** The injective color encoding gives
   `H(A) ≤ sum H(outgoing colors) + sum H(incoming colors)`.
   Bound both averages by the entropy of the color of a uniformly sampled
   cycle edge. For incoming edges, justify the reindexing using the fact
   that each cycle is a bijection. The group/index bounds then give the
   estimate below.

For independent uniform `U ∈ Fin n` and `A ∈ A`, the desired result for each
fixed `b ∈ B` is

\[
  \mathbb E\log_2(|W_{U,b^{-1}(A(U))}(b)|+1)
  \le \log_2 n-\frac{H(A)}{2n}+K E(n),
\]

where one convenient regularized error term is
`E(n) = 1 + log₂(log₂(n+2))`. Prove a single absolute constant `K ≥ 0` works
uniformly over `n`, the rectangle, and `b`; it must not depend on the chosen
rectangle. This replaces the paper's `O(log log n)` notation with a usable
Lean statement and avoids small-input logarithm singularities.

### E. Rectangle recurrence: Lemma 4.3

Define `M_n` as the maximum **natural-number cardinality** of a 1-rectangle,
and set `S_n = log₂ M_n`. Prove maximum attainment and `M_n ≥ 1` for `n ≥ 1`.
This avoids taking a real supremum of logarithms of empty rectangles.

Choose a maximizing rectangle. By swapping the parties, arrange `|A| ≥ |B|`;
the inverse-cycle lemma justifies this symmetry. For independent uniform
`A,B`, obtain `H(A,B)=S_n` and `H(A)≥S_n/2`.

Condition on `A(u)=v`, use the shrinking rectangle and the conditional fiber
bound, and then average Lemma 4.6 over `u` and `b`. The resulting theorem is

\[
  \left(1+\frac1{4n}\right)S_n
  \le S_{n-1}+2\log_2 n+K E(n) \qquad(n\ge2).
\]

Do not assume the shortcut of uniform `B` is uniform: its nonuniformity is
exactly what the collision and conditional entropy estimates address.

### F. Solve the recurrence and obtain the communication bound

Set `g(n)=2 log₂ n + K E(n)`. Since `g` is nonnegative and nondecreasing,
the recurrence and `S_1=0` imply by direct induction

\[
  S_n\le\frac45 n\,g(n)
       =\frac85 n\log_2 n+\frac{4K}{5}nE(n).
\]

This direct induction can replace the paper's product-sum expansion: after
substitution the factor is
`(4n/(4n+1)) * (4(n-1)/5 + 1) = 4n/5`.

Apply the generic cover counting theorem to obtain

\[
  N_1(\operatorname{BConn}_n)\ge\log_2 T_n-S_n.
\]

Full Stirling asymptotics are optional. For the first lower bound it suffices
to prove, by retaining a fixed large fraction of the factorial factors,

\[
  \log_2(n!(n-1)!)\ge\frac95 n\log_2 n-Cn
\]

for sufficiently large `n`. Together with `E(n)=o(log n)`, this already
leaves a positive multiple of `n log n`. Add the sharper factorial
asymptotics later if desirable. Finish with explicit quantifiers and then
derive the standard asymptotic statements.

### G. Connect the permutation problem to graph connectivity

For ordinary connectivity, take inputs `G_A, G_B : SimpleGraph (Fin N)`,
promise that their edge sets are disjoint, and ask whether `G_A ⊔ G_B` is
connected. An overlapping-input variant can be defined separately.

Define the matching-union graph on `Fin n ⊕ Fin n` and prove that its connected
components correspond to the orbits of `b⁻¹*a`. This is a semantic bridge
between the graph and permutation presentations. Shared matching edges do
not affect connectivity, although they matter for edge ownership and for
describing the union as a cycle.

For the paper's disjoint-edge simple-graph model, give an explicit reduction.
One option replaces each of the original `2n` vertices by an Alice port and
a Bob port, joins each pair by a fixed edge, puts Alice's matching between
Alice ports, and Bob's matching between Bob ports. Assign the fixed edges to
Alice. This produces a simple graph on `4n` vertices with disjoint ownership,
using only local input transformations, and preserves connectivity. Prove
these properties rather than using the disjointness promise informally.

Extend the bound from these sizes to all sufficiently large vertex counts
by attaching extra vertices as fixed leaves to a designated vertex. For an
upper bound on ordinary connectivity, Alice can send her component labels;
this gives `O(N log N)` communication without first needing a spanning-forest
encoding theorem. The paper's spanning-forest protocol can then be added as
another useful graph result.

## 5. Module boundaries and dependencies

The following are proposed module groups; individual files can be split when
their APIs become clear.

```text
CommunicationComplexity.lean
CommunicationComplexity/
  Basic.lean                     # problems, promises, local reductions
  Rectangle/{Basic,Cover,FoolingSet}.lean
  Protocol/{Deterministic,Transcript,Output,OneWay,Message}.lean
  Nondeterministic/{Certificate,Cover,Operational}.lean
  Randomized/{PublicCoin,PrivateCoin,Distributional,Amplification}.lean
  Bounds/{RectangleSize,Rank,Discrepancy}.lean
  Probability/{Finite,Entropy,ConditionalEntropy,HittingSet}.lean
  Combinatorics/{FullCycle,CyclicOrder,DeleteVertex,CycleSurgery}.lean
  Combinatorics/MatchingUniqueness.lean
  Analysis/{Logarithms,FactorialBounds,Recurrence}.lean
  Examples/{Equality,Disjointness,InnerProduct}.lean
  GraphConnectivity/
    Basic.lean
    PermutationProblem.lean
    CountInputs.lean
    ShrinkRectangle.lean
    CollisionBound.lean
    Coloring.lean
    EntropyBound.lean
    RectangleRecurrence.lean
    NondeterministicLowerBound.lean
    GraphReduction.lean
    UpperBound.lean
```

Generic probability and permutation lemmas should have statements independent
of communication problems and be suitable for eventual upstreaming. Core
protocol and rectangle modules must not import graph connectivity or entropy.
Provide small import entry points as well as an umbrella module.

```mermaid
flowchart TD
  A[Problems, rectangles, deterministic protocols] --> B[Certificates and rectangle covers]
  B --> C[Generic rectangle-size lower bound]
  D[Full cycles, deletion, cyclic order] --> E[Shrinking and collision bounds]
  F[Finite probability and entropy] --> G[Hitting sets and cycle-color encoding]
  D --> G
  E --> H[Rectangle recurrence]
  G --> H
  H --> I[Quantitative rectangle-size estimate]
  J[Cycle counting and elementary analysis] --> I
  I --> K[BConn nondeterministic lower bound]
  C --> K
  K --> L[Simple graph connectivity via reduction]
  A --> R[Public and private randomized protocols]
  F --> R
```

## 6. Reuse audit before implementation

Pin a compatible Lean/mathlib version before committing to declaration names.
The following sources were inspected while preparing this plan; online
documentation is not a substitute for checking the pinned checkout.

| Source | Relevant material and proposed use |
| --- | --- |
| [Mathlib permutation cycles](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Perm/Cycle/Basic.html) | `SameCycle`, `IsCycle`, and `IsCycleOn`; use the existing permutation theory and add full-cycle/deletion interfaces only where needed. |
| [Mathlib natural logarithms](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Log.html) | `Nat.clog` and power/logarithm inequalities for exact bit counts. |
| [Mathlib probability mass functions](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/ProbabilityMassFunction/Basic.html) | Probability laws underlying finite random protocols and the entropy facade. |
| [PFR entropy development](https://teorth.github.io/pfr/docs/PFR/ForMathlib/Entropy/Basic.html) | Existing entropy, conditional entropy, chain rules, and support bounds. Assess a compatible import or a small attributed extraction before reproving them. |
| [AUY83 Lean development](https://github.com/Mintpath/auy-83-lean) | An existing project covering rectangles, fooling sets, protocol trees, and lower-bound machinery. **Decided in Milestone 0: no code from it**, neither as a dependency nor by copying or adapting. See `docs/REUSE_AUDIT.md`. |

A nearby local mathlib checkout also contains `SimpleGraph` connectivity,
finite permutation infrastructure, and `Real.negMulLog`; the neighboring
cut-query project has a finite-vector entropy support bound. These are useful
audit leads, not dependencies selected by this plan. In particular, do not
assume that a ready-made Shannon conditional entropy API is already in the
chosen mathlib release merely because KL-divergence tools are present.

For entropy, prefer a thin finite API backed by an existing development.
If importing it would impose substantial unrelated dependencies, implement
the required finite-sum interface using mathlib's analytic inequalities and
provide a compatibility theorem. Avoid maintaining two unconnected
definitions of entropy or probability across the randomized and application
modules. **Decided after Milestone 1:** a self-written finite entropy in bits
(`CommunicationComplexity/Probability/`), with a bridge from `PMF`; no PFR code.

## 7. Milestones and completion criteria

| Milestone | Work | Completion criterion |
| --- | --- | --- |
| 0. Audit and specification | Initialize Lake, pin dependencies, settle output/certificate/promise conventions, inspect reuse candidates | A short conventions document and a buildable project; concrete interfaces for the final theorem and Lemma 4.6 |
| 1. Rectangle foundation | Problems, reductions, deterministic bit protocols, transcripts, certificates, covers, counting bounds | Equality's certificate lower bound follows from the public APIs; cover equivalence is proved |
| 2. Broader models | Receiver output, one-way protocols, public/private coins, distributional error, coin fixing | Deterministic/randomized simulations and a randomized equality example compile |
| 3. Permutation application | Full cycles, counting, cyclic order, deletion, surgery, Lemmas 4.4–4.5 | Exact accepting-input count and the shrinking/collision theorems are proved, including the `n=1` boundary |
| 4. Entropy and coloring | Reused finite entropy API, hitting tuples, matching uniqueness, injective color encoding | Lemma 4.6 holds with a uniform quantified constant and all side conditions explicit |
| 5. Main lower bound | Lemma 4.3, recurrence induction, factorial estimate, cover bound | The final `Ω(n log n)` theorem has no unproved helper assumptions |
| 6. Graph interpretation and upper bounds | Matching/orbit equivalence, disjoint simple-graph reduction, padding, one-way upper bounds | Full Theorem 4.1 and the ordinary connectivity corollary are available |
| 7. Extend the textbook library | Amplification, rank, discrepancy, minimax, further deterministic/nondeterministic comparisons | Results are demonstrated on standard examples and use the same core models |

The main technical risks are cycle surgery, the injectivity of the coloring
encoding, and entropy API integration. After Milestone 1, prototype the
cyclic-order matching-uniqueness lemma and the conditional fiber entropy
lemma early. These establish whether the selected representations support
the two hardest parts before investing in the remaining library breadth.

For each milestone, require a successful `lake build`, documented theorem
statements with references to the relevant paper lemma where appropriate,
and inspection of the exported theorems' assumptions. Use `#print axioms` on
the central results to check that no `sorryAx` or project-specific unproved
axiom remains; standard Lean logical axioms are expected. During development,
small finite examples should check cycle orientations, base cases, and cost
conventions. Such examples supplement the proofs rather than replace them.

The first implementation slice should be problems → rectangles → certificate
covers → the counting lower bound → equality. It delivers a useful general
library component quickly and fixes the interface through which the paper's
much deeper combinatorial estimate will eventually become a communication
lower bound.

## 8. First session target

A reasonable first session is Milestone 0 plus the first implementation slice
above. It should end with a buildable project whose public API proves the
certificate/cover equivalence, the counting lower bound, and the
certificate complexity of equality. The proofs are short and standard, so the
session's effort goes into the conventions that every later milestone
inherits. The equality theorem then checks that those conventions work end to
end. Deterministic protocol trees are deliberately excluded. They complete
Milestone 1 in the next session and do not affect these interfaces.

**Setup and audit (time-boxed).**

- Initialize Lake with `lakefile.toml`, `autoImplicit = false`, an umbrella
  `CommunicationComplexity.lean`, and a separate `CommunicationComplexityChecks`
  library for examples and the axiom audit. Pin `leanprover/lean4:v4.35.0-rc2`
  and the matching mathlib tag, as the neighboring projects do. Fetch mathlib's
  prebuilt cache instead of building it. Do not depend on sibling directories.
- Audit the AUY83 development within a fixed time limit. Check its
  toolchain, its rectangle and protocol definitions, and the hypotheses of its
  lower-bound theorems. Record whether to depend on it, extract from it with
  attribution, or only borrow ideas. Also record which mathlib release the PFR
  entropy development pins. The entropy decision itself can wait until
  before Milestone 4.
- Write a short `docs/CONVENTIONS.md` that fixes the promised-problem structure,
  the representation of rectangles and covers, Boolean versus propositional
  outputs, certificates as `Fin c → Bool`, the accepting-side naming of `N₀`
  and `N₁`, and the one-side vertex count `n` used by `BConn n`.

**Modules and proofs.** State the results as existence predicates first, as
in §2. Minimum numerical costs are a stretch goal.

| Module | Content to prove |
| --- | --- |
| `Basic.lean` | Promised Boolean problems, total problems, complement, input swap, and local reductions with identity and composition |
| `Rectangle/Basic.lean` | Rectangles, monochromaticity on valid inputs only, the cross-pair characterization of products, transpose, pullback along local maps, and the cardinality of a finite product |
| `Rectangle/Cover.lean` | `b`-covers of the valid `b`-inputs, and existence of a finite cover by singletons |
| `Nondeterministic/Certificate.lean` | Cost-`c` certificate systems. A cost-`c` system exists iff a `b`-cover with at most `2^c` rectangles exists, including the empty accepting set. Monotonicity under local reductions |
| `Bounds/RectangleSize.lean` | If each `b`-rectangle meets a finite accepting set `S` in at most `M` points, every `k`-cover satisfies `|S| ≤ kM`. Derive the resulting certificate lower bound |
| `Examples/Equality.lean` | For equality on `m` bits, a cost-`m` 1-certificate system exists, and no cost-`c` system with `c < m` exists |

**Completion check.**

- `lake build --wfail` succeeds.
- The project contains no `sorry`, `admit`, or project axiom.
- In the checks library, `#print axioms` shows only the standard axioms for the
  certificate/cover equivalence, the counting bound, and both equality
  theorems.
- The equality proofs use only the public certificate and counting APIs, which
  is Milestone 1's criterion.

End with a short status note covering what was proved, any conventions changed
during implementation, and open items.

**Stretch goals, in order.**

1. The exact formula `N_b(f) = Nat.clog 2 (max 1 (C_b f))` with minimum costs
   over finite types.
2. Complement duality.
3. The fooling-set bound, with a second derivation of the equality lower bound
   from it.
4. The deterministic protocol datatype and the transcript-rectangle lemma.

**Minimum acceptable outcome.** If setup or the audit takes longer than
expected, stop after completing the conventions document, `Basic.lean`, and
`Rectangle/Basic.lean`, all fully proved. Record the intended statements of the
remaining theorems in the conventions document instead of committing them with
`sorry`.

**Following session.** Add deterministic protocol trees and transcripts to
complete Milestone 1. Then, per the risk note in §7, prototype the
matching-uniqueness lemma and the conditional fiber entropy bound before
broadening the library. The entropy prototype requires the PFR
dependency decision.
