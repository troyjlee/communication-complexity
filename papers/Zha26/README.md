# Zhang's connectivity paper in Lean: the headline theorems

**Paper:** Zhijun Zhang, [*Settling Nondeterministic Communication Complexity of Graph
Connectivity*](https://eccc.weizmann.ac.il/report/2026/269/), ECCC TR26-269.

This page shows the Lean statements of the paper's four headline theorems and explains how to
read them. You do not need to read any Lean proofs. Lean's kernel checks those, so what matters
is whether the *statements* say what the paper says. With the reading guide below, you can
compare each statement with the paper in a few minutes. At the end we explain how to confirm
that the proofs are complete.

| Paper | Lean theorem (namespace `CommunicationComplexity`) |
| --- | --- |
| Theorem 1.1: nondeterministic complexity of connectivity | [`GraphConnectivity.conn_certComplexity_isTheta`](#theorem-11-nondeterministic-complexity) |
| Theorem 1.2: randomized complexity with error `ε` | [`GraphConnectivity.connRandomizedLowerBound`](#theorem-12-randomized-protocols-with-small-error) |
| Theorem 1.3: `r`-round protocols for connectivity | [`Rounds.connRoundLowerBound`](#theorem-13-protocols-with-few-rounds) |
| Theorem 1.4: `r`-round protocols for `IP∘PC` | [`Rounds.ipPcLowerBound`](#theorem-14-inner-product-composed-with-pointer-chasing) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted.

## How to read the statements

### Problems and graph connectivity

| Paper | Lean | Meaning |
| --- | --- | --- |
| a two-party problem | `P : Problem X Y` | Alice holds `x : X`, Bob holds `y : Y`; `P.domain` is the promise, `P.value x y` the answer |
| vertex set `[N]` | `Fin N` | `{0, …, N − 1}` |
| Alice's edges `E_A`, Bob's edges `E_B` | `G H : SimpleGraph (Fin N)` | simple undirected graphs: no loops, no multiple edges |
| `G = (V, E_A ∪ E_B)` | `G ⊔ H` | the graph whose edges are those of `G` together with those of `H` |
| `Conn_N` | `Conn (Fin N)` | is `G ⊔ H` connected? |
| connected | [`SimpleGraph.Connected`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.html#SimpleGraph.Connected) | there is a vertex, and any two vertices are joined by a walk |
| `log x` (base 2) | [`Real.logb 2 x`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Log/Base.html#Real.logb), written `logb 2 x` after `open Real` | the base-2 logarithm; Lean's convention is `logb 2 0 = 0` |
| `⌈log₂ m⌉` | [`Nat.clog 2 m`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Log.html#Nat.clog) | the ceiling of the base-2 logarithm of a natural number |
| `n`-permutations `𝒫_n` | `Perm (Fin n)` | bijections of `Fin n`; `σ * τ` applies `τ` first |
| `N`, `k` in a bound | `N`, `k`, read as `(N : ℝ)`, `(k : ℝ)` | in `1 / 80 * N * logb 2 N ≤ k`, Lean converts the natural numbers `N` and `k` to reals automatically, so all arithmetic in the bounds is in `ℝ` and `1 / 80` is the real number `1/80` |

The definitions, from [Basic.lean](../../CommunicationComplexity/Basic.lean#L33)
([`Problem.total`](../../CommunicationComplexity/Basic.lean#L45)) and
[GraphConnectivity/Connectivity.lean](../../CommunicationComplexity/GraphConnectivity/Connectivity.lean#L39):

```lean
@[ext]
structure Problem (X : Type u) (Y : Type v) where
  /-- The promise: the inputs on which an answer is required. -/
  domain : Set (X × Y)
  /-- The required answer on valid inputs. -/
  value : X → Y → Bool
```

```lean
def total (f : X → Y → Bool) : Problem X Y where
  domain := Set.univ
  value := f
```

```lean
noncomputable def Conn (V : Type*) : Problem (SimpleGraph V) (SimpleGraph V) where
  domain := {p | Disjoint p.1 p.2}
  value G H := decide (G ⊔ H).Connected
```

A `Problem X Y` is a Boolean function with a promise: answers are required only on inputs in
`domain`. `Problem.total f` has no promise. In `Conn V`, Alice holds a simple graph `G` and Bob
a simple graph `H` on the same vertex set `V`, and the answer is whether `G ⊔ H` is connected.
The promise `Disjoint G H` says that no edge belongs to both graphs (`conn_domain_iff` in this
folder's [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)), which is the paper's
model: "Alice and Bob receive disjoint edge sets `E_A, E_B` of an `N`-vertex undirected graph".
`decide` turns the proposition "`G ⊔ H` is connected" into a `Bool`; the source line just
before the definition, `open Classical in`, lets it do so for any proposition. The answer is
`true` exactly when `G ⊔ H` is connected (`conn_value_iff`). The theorems use
`V = Fin N`, so `N` is the number of vertices, as in the paper.

In the bounds, `N` and the cost `k` or `c` are natural numbers, but `logb 2 N` is a real number,
so Lean reads the whole inequality in `ℝ`: `1 / 80 * N * logb 2 N ≤ k` means
`(1/80 : ℝ) · N · log₂ N ≤ k`, with no natural-number division or truncated subtraction
(`conn_lowerBound_threshold_casts` restates it with every conversion written out).

### The bipartite version

The paper's formal Theorems 4.1, 5.1 and 6.1 are stated for `bConn_N`: the graph is promised to
be bipartite with `N/2` vertices on each side, and Alice's and Bob's edges are perfect matchings
across the sides. Equivalently, they hold permutations `a, b` of `[N/2]`, and the graph is
connected exactly when `b⁻¹a` is a single `(N/2)`-cycle. Lean states this permutation form
([GraphConnectivity/PermutationProblem.lean](../../CommunicationComplexity/GraphConnectivity/PermutationProblem.lean#L25),
[Combinatorics/FullCycle.lean](../../CommunicationComplexity/Combinatorics/FullCycle.lean#L21)):

```lean
def BConn (n : ℕ) : Problem (Perm (Fin n)) (Perm (Fin n)) :=
  Problem.total fun a b => decide (IsFullCycle (b⁻¹ * a))
```

```lean
def IsFullCycle (σ : Perm α) : Prop :=
  σ.IsCycleOn Set.univ
```

Here `n` counts the vertices on one side, so the paper's `N` is `2n`, and `α` in `IsFullCycle`
is any type (from a `variable` line).
[`σ.IsCycleOn Set.univ`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Perm/Cycle/Basic.html#Equiv.Perm.IsCycleOn)
says that any two points lie in the same cycle of `σ`, so for `n ≥ 1` it says that `σ` is a
single `n`-cycle. `BConn n` has no promise: every pair of permutations is a valid input.

A lower bound for `bConn` is the stronger statement. Certificates for connectivity on `N`
vertices give certificates of the same length for `bConn` on `⌊N/4⌋` vertices per side, through
a gadget that makes the two edge sets disjoint and through padding (`bconn_cert_of_conn` in
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)), and the library derives the
randomized and round lower bounds for connectivity from those for `bConn` in the same way
(`bconn_randomized_implies_conn`, `bconn_round_implies_conn`). The headline theorems below are the
general forms of Section 1; the `bConn` forms are shown as companions.

### Nondeterminism: certificates and covers

The paper's nondeterministic complexity `N(Conn_N)` is the cost of certifying that the graph is
connected. Lean measures it by the length of a certificate that both players check locally
([Nondeterministic/Certificate.lean](../../CommunicationComplexity/Nondeterministic/Certificate.lean#L29),
[Nondeterministic/Cover.lean](../../CommunicationComplexity/Nondeterministic/Cover.lean#L56)):

```lean
structure CertificateSystem (P : Problem X Y) (b : Bool) (c : ℕ) where
  /-- Alice's check: depends only on her input and the certificate. -/
  checkA : X → (Fin c → Bool) → Prop
  /-- Bob's check: depends only on his input and the certificate. -/
  checkB : Y → (Fin c → Bool) → Prop
  /-- Completeness and soundness on the promise. -/
  correct : ∀ x y, (x, y) ∈ P.domain → (P.value x y = b ↔ ∃ w, checkA x w ∧ checkB y w)
```

```lean
def HasCertificates (P : Problem X Y) (b : Bool) (c : ℕ) : Prop :=
  Nonempty (CertificateSystem P b c)
```

```lean
noncomputable def certComplexity [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) : ℕ :=
  Nat.find (exists_hasCertificates P b)
```

A certificate is a string `w` of `c` bits. Alice checks it against her input, Bob against his,
and neither sees the other's input. On every valid input, the answer is `b` exactly when some
certificate passes both checks: a correct answer `b` always has a certificate, and a wrong one
never does. The checks are arbitrary predicates, so local computation is free and only the
certificate length counts. `HasCertificates P b c` says that such a system exists, and
[`Nat.find`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Find.html#Nat.find)
makes `certComplexity P b` the least such `c`. The paper's `N` is `certComplexity P true`:
certificates prove that the answer is `true`, that is, that the graph is connected. (`Nat.find`
needs a proof that some length works; the [appendix](#appendix-the-minima-are-well-defined)
shows it.)

The paper's argument counts rectangles instead: `N(f)` is the logarithm of the least number of
1-monochromatic rectangles covering the 1-inputs. The library proves that the two agree
([Rectangle/Basic.lean](../../CommunicationComplexity/Rectangle/Basic.lean#L43),
[Rectangle/Cover.lean](../../CommunicationComplexity/Rectangle/Cover.lean#L28),
[Nondeterministic/Cover.lean](../../CommunicationComplexity/Nondeterministic/Cover.lean#L78)):

```lean
def IsMonoRect (P : Problem X Y) (b : Bool) (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, (x, y) ∈ P.domain → P.value x y = b
```

```lean
structure IsCover (P : Problem X Y) (b : Bool) {ι : Type*} (R : ι → Set X × Set Y) : Prop where
  /-- Every rectangle is `b`-monochromatic. -/
  mono : ∀ i, IsMonoRect P b (R i).1 (R i).2
  /-- Every valid `b`-input is covered. -/
  covers : ∀ x y, (x, y) ∈ P.domain → P.value x y = b → ∃ i, x ∈ (R i).1 ∧ y ∈ (R i).2
```

```lean
def HasCover (P : Problem X Y) (b : Bool) (k : ℕ) : Prop :=
  ∃ R : Fin k → Set X × Set Y, IsCover P b R
```

```lean
noncomputable def coverNumber [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) : ℕ :=
  Nat.find (exists_hasCover P b)
```

```lean
theorem certComplexity_eq_clog_coverNumber (P : Problem X Y) (b : Bool) :
    certComplexity P b = Nat.clog 2 (coverNumber P b)
```

Here `X` and `Y` are finite types (the `[Finite X] [Finite Y]` arguments come from a `variable`
line of the source file). A rectangle `A × B` is `b`-monochromatic when every valid input in it
has value `b`; inputs outside the promise may lie in it. `coverNumber P b` is the least number
of such rectangles covering all valid inputs of value `b`, and the theorem says
`N_b = ⌈log₂ C_b⌉`.

### Protocols, randomness and rounds

**Deterministic protocols.** A `Protocol X Y O` is a protocol tree
([Protocol/Deterministic.lean](../../CommunicationComplexity/Protocol/Deterministic.lean#L37)):

```lean
inductive Protocol (X : Type u) (Y : Type v) (O : Type w) : Type (max u v w) where
  /-- Stop with output `o`. -/
  | output (o : O)
  /-- Alice sends the bit `f x`; the protocol continues with `next (f x)`. -/
  | alice (f : X → Bool) (next : Bool → Protocol X Y O)
  /-- Bob sends the bit `g y`; the protocol continues with `next (g y)`. -/
  | bob (g : Y → Bool) (next : Bool → Protocol X Y O)
```

```lean
def run : Protocol X Y O → X → Y → O
  | output o, _, _ => o
  | alice f next, x, y => (next (f x)).run x y
  | bob g next, x, y => (next (g y)).run x y
```

```lean
def depth : Protocol X Y O → ℕ
  | output _ => 0
  | alice _ next => max (next false).depth (next true).depth + 1
  | bob _ next => max (next false).depth (next true).depth + 1
```

```lean
def Solves (π : Protocol X Y Bool) (P : Problem X Y) : Prop :=
  ∀ x y, (x, y) ∈ P.domain → π.run x y = P.value x y
```

```lean
def HasProtocol {X Y : Type*} (P : Problem X Y) (c : ℕ) : Prop :=
  ∃ π : Protocol X Y Bool, π.depth ≤ c ∧ π.Solves P
```

At an `alice f next` node Alice sends the bit `f x`, computed from her input alone, and the
protocol continues with `next (f x)`; Bob's nodes are the same with `g y`. The leaves `output o`
are public: the bits sent so far determine the output. The cost is `depth`, the length of the
longest branch, which is the worst-case number of bits sent. This is the usual cost of a
protocol tree ([Protocol/Deterministic.lean](../../CommunicationComplexity/Protocol/Deterministic.lean#L50),
[#L56](../../CommunicationComplexity/Protocol/Deterministic.lean#L56),
[#L119](../../CommunicationComplexity/Protocol/Deterministic.lean#L119),
[#L156](../../CommunicationComplexity/Protocol/Deterministic.lean#L156)).

**Public coins.** A randomized protocol is a list of deterministic protocols, one for each seed,
with a probability distribution on the seeds
([Probability/Finite.lean](../../CommunicationComplexity/Probability/Finite.lean#L24),
[Randomized/Basic.lean](../../CommunicationComplexity/Randomized/Basic.lean#L47)):

```lean
structure FinDist (Ω : Type*) [Fintype Ω] where
  /-- The probability of each outcome. -/
  prob : Ω → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ ω, 0 ≤ prob ω
  /-- Probabilities sum to one. -/
  sum_eq_one : ∑ ω, prob ω = 1
```

```lean
def wrong (P : Problem X Y) (o : Bool) (x : X) (y : Y) : ℝ :=
  if o = P.value x y then 0 else 1
```

```lean
noncomputable def errProb (P : Problem X Y) {n : ℕ} (μ : FinDist (Fin n))
    (π : Fin n → Protocol X Y Bool) (x : X) (y : Y) : ℝ :=
  ∑ r, μ.prob r * wrong P ((π r).run x y) x y
```

```lean
def HasPublicCoinProtocol (P : Problem X Y) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (n : ℕ) (μ : FinDist (Fin n)) (π : Fin n → Protocol X Y Bool),
    (∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) ∧ ∀ x y, (x, y) ∈ P.domain → errProb P μ π x y ≤ ε
```

The seed `r` is drawn from `μ` on the finite set `Fin n` and both players see it, so these are
public coins. `errProb P μ π x y` is the probability that the protocol answers `(x, y)` wrongly.
`HasPublicCoinProtocol P ε c` asks that every seed of positive probability gives a protocol of
depth at most `c`, and that the error is at most `ε` on every valid input. Cost and error are
both worst case over inputs, as in the paper ("communication is always measured in the worst
case").

**Protocols in which only the last receiver outputs.** The paper's round model uses a second kind
of tree, whose leaves are outputs of one player
([Protocol/Output.lean](../../CommunicationComplexity/Protocol/Output.lean#L30)):

```lean
inductive LProtocol (X : Type u) (Y : Type v) (O : Type w) : Type (max u v w) where
  /-- Alice outputs `f x`. -/
  | outA (f : X → O)
  /-- Bob outputs `g y`. -/
  | outB (g : Y → O)
  /-- Alice sends `f x`; continue with `next (f x)`. -/
  | alice (f : X → Bool) (next : Bool → LProtocol X Y O)
  /-- Bob sends `g y`; continue with `next (g y)`. -/
  | bob (g : Y → Bool) (next : Bool → LProtocol X Y O)
```

`run` and `depth` are defined as for `Protocol`
([#L45](../../CommunicationComplexity/Protocol/Output.lean#L45),
[#L52](../../CommunicationComplexity/Protocol/Output.lean#L52)); a leaf `outA f` sends nothing
and outputs `f x`. The rounds are counted by two predicates
([Rounds/Interfaces.lean](../../CommunicationComplexity/Rounds/Interfaces.lean#L70)):

```lean
def WithinRounds : Bool → ℕ → LProtocol X Y O → Prop
  | _, _, outA _ => True
  | _, _, outB _ => True
  | false, k, alice _ next => 1 ≤ k ∧ ∀ β, WithinRounds false k (next β)
  | true, k, alice _ next => 2 ≤ k ∧ ∀ β, WithinRounds false (k - 1) (next β)
  | true, k, bob _ next => 1 ≤ k ∧ ∀ β, WithinRounds true k (next β)
  | false, k, bob _ next => 2 ≤ k ∧ ∀ β, WithinRounds true (k - 1) (next β)
```

```lean
def OutputBy : Bool → LProtocol X Y O → Prop
  | b, outA _ => b = false
  | b, outB _ => b = true
  | b, alice _ next => ∀ β, OutputBy b (next β)
  | b, bob _ next => ∀ β, OutputBy b (next β)
```

```lean
def IsRoundProtocol (r : ℕ) (π : LProtocol X Y O) : Prop :=
  π.WithinRounds false r ∧ π.OutputBy (decide (r % 2 = 1))
```

In `WithinRounds s k π`, the flag `s` says whose round it is (`false` for Alice, `true` for
Bob) and `k` counts the rounds left, the current one included. The current speaker may send any
number of bits while `k ≥ 1`. When the other player speaks, a new round begins, which needs
`k ≥ 2` and leaves `k − 1`. `OutputBy b π` says that every leaf is an output of Bob (`b = true`)
or of Alice (`b = false`). So `IsRoundProtocol r π` is the paper's convention (Section 3 and its
footnote 10): Alice sends in round 1 (possibly nothing), the speakers alternate, there are at
most `r` rounds, and the receiver of round `r` outputs, which is Bob when `r` is odd and Alice
when `r` is even. Lean fixes the outputting player by the parity of `r` on every path, even one
that stops early. A protocol whose last message on some path falls in an earlier round of the
other parity, with that message's receiver outputting, is therefore not an `r`-round protocol in
Lean as it stands; it becomes one if that player sends the answer as one more bit, in a round it
is allowed to speak in. So the two conventions differ by at most one bit.

Round protocols with public coins
([Information/Interfaces.lean](../../CommunicationComplexity/Information/Interfaces.lean#L163),
[Rounds/Interfaces.lean](../../CommunicationComplexity/Rounds/Interfaces.lean#L148)):

```lean
noncomputable def oneWayErrProb (P : Problem X Y) {m : ℕ} (μ : FinDist (Fin m))
    (π : Fin m → LProtocol X Y Bool) (x : X) (y : Y) : ℝ :=
  ∑ r, μ.prob r * wrong P ((π r).run x y) x y
```

```lean
def HasRoundPublicCoinProtocol (P : Problem X Y) (r : ℕ) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (m : ℕ) (μ : FinDist (Fin m)) (π : Fin m → LProtocol X Y Bool),
    (∀ s, μ.prob s ≠ 0 → (π s).depth ≤ c ∧ (π s).IsRoundProtocol r) ∧
      ∀ x y, (x, y) ∈ P.domain → oneWayErrProb P μ π x y ≤ ε
```

Despite its name, `oneWayErrProb` is the error probability of any `LProtocol`, one-way or not.
`HasRoundPublicCoinProtocol P r ε c` is `HasPublicCoinProtocol P ε c` with local outputs and
with every protocol of positive probability an `r`-round protocol.

For example, in this protocol Alice sends her bit, then Bob sends his, then Alice outputs their
AND:

```lean
example : LProtocol Bool Bool Bool :=
  .alice id fun a => .bob id fun b => .outA fun _ => a && b
```

Round 1 is Alice's bit and round 2 is Bob's, and Alice, the receiver of round 2, outputs. So it
is a 2-round protocol but not a 1-round protocol; it has depth 2 and computes `x && y`. These
facts are `example_isRoundProtocol_two`, `example_not_isRoundProtocol_one` and
`example_depth_run` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean).

### The shape of a lower-bound theorem

Theorems 1.2–1.4 are lower bounds of this form. Theorem 1.1 is stated with `Θ`; its explicit
lower-bound companion has this form with certificates in place of protocols and with the numbers
`a = 1/80`, `N₀ = 2^162` in place of the existential constants:

```text
[∀ ε < 1/2,] ∃ a > 0, [∃ b > 0,] ∃ N₀, ∀ N ≥ N₀, ∀ [parameters in their range], ∀ c : ℕ,
  [a protocol of the given kind solves the problem on size N with cost c] →
    a · f(N, parameters) ≤ c
```

Check these points when reading one:

1. **The constants come first.** `a` and `N₀` (and, in Theorems 1.3 and 1.4, the bound `b` on
   the number of rounds) are chosen before `N`, so one constant works for every large `N`: this
   is the `Ω(f)`. In Theorems 1.3 and 1.4 the error `ε` is quantified before the constants, so
   they may depend on `ε`. That is the paper's "constant error". The statements give no values
   for these constants, so they say nothing about how large `N₀` is or how small `a` and `b` are;
   only Theorem 1.1 has an explicit companion.
2. **The parameters come after the constants.** In Theorem 1.2 the error `ε` is chosen after `N`,
   so it may depend on `N`, as the paper's `ε = ε(N)` does.
3. **What is counted.** The cost is the depth of every protocol of positive probability: the
   worst-case number of bits sent. Local computation is free.
4. **What is correct.** The error is at most `ε` on every input that satisfies the promise.
5. **The kind of protocol.** Public coins with a finite seed space; public output (Theorem 1.2)
   or output by the receiver of the last round (Theorems 1.3 and 1.4).
6. **The bound.** It is written with `Real.logb 2` on real numbers. The junk value
   `logb 2 0 = 0` never matters here, since every theorem is about large `N`.

## Theorem 1.1: nondeterministic complexity

**Paper.** Theorem 1.1 (informal version of Theorem 4.1): the nondeterministic communication
complexity of `N`-vertex graph connectivity is `Θ(N log N)`. Theorem 4.1 states this for the
bipartite version `bConn_N` with `N` even; the upper bound is the one-way protocol in which
Alice sends a spanning forest of her edges.

The theorem,
[GraphConnectivity/Connectivity.lean](../../CommunicationComplexity/GraphConnectivity/Connectivity.lean#L452):

```lean
theorem conn_certComplexity_isTheta :
    (fun N : ℕ => (N : ℝ) * logb 2 N) =Θ[atTop]
      fun N => (certComplexity (Conn (Fin N)) true : ℝ)
```

**Reading it.**
- The right side is `N(Conn_N)`: the least length of a certificate system proving that the union
  of the two graphs on `N` vertices is connected.
- In Mathlib,
  [`f =Θ[atTop] g`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Asymptotics/Defs.html#Asymptotics.IsTheta)
  means that `f = O(g)` and `g = O(f)`: there are constants `C₁, C₂` with
  `‖f N‖ ≤ C₁ ‖g N‖` and `‖g N‖ ≤ C₂ ‖f N‖` for all large enough `N`. Both sides here are
  nonnegative, so this says `N log₂ N ≤ C₁ · N(Conn_N)` and `N(Conn_N) ≤ C₂ · N log₂ N` for all
  large `N`. That is the paper's `Θ(N log N)`.

**Differences from the paper.**
- *Certificates or covers.* The paper proves its lower bound by counting 1-monochromatic
  rectangles. `certComplexity_eq_clog_coverNumber` above shows that Lean's `N` is
  `⌈log₂ C₁⌉`, the logarithm of the cover number. Some texts define nondeterministic complexity
  with a protocol that also sends the two check bits, which adds a constant; the operational
  companion below shows that the lower bound survives that model too. Additive constants do not
  affect `Θ`.
- *Theorem 1.1 or Theorem 4.1.* The displayed theorem is Theorem 1.1: the general model of
  Section 1 (simple graphs with disjoint edge sets), on every large `N`, with no parity
  condition. Theorem 4.1, for `bConn_N`, is the companion `theorem41` below; its lower bound is
  the stronger one (`bconn_cert_of_conn`).
- *Hidden constants.* `Θ` hides the constants and the threshold. `conn_lowerBound_threshold`
  gives explicit constants for the lower bound, and `conn_hasProtocol` an explicit upper bound;
  `conn_upperBound` is the `O(N log N)` form of the latter, with an existential constant.

**Companion statements.** The lower bound with explicit constants, and the upper bound by a
deterministic protocol, explicitly and in `O` form
([GraphConnectivity/Connectivity.lean](../../CommunicationComplexity/GraphConnectivity/Connectivity.lean#L430),
[#L346](../../CommunicationComplexity/GraphConnectivity/Connectivity.lean#L346),
[#L366](../../CommunicationComplexity/GraphConnectivity/Connectivity.lean#L366)):

```lean
theorem conn_lowerBound_threshold {N : ℕ} (hN : 2 ^ 162 ≤ N) {k : ℕ}
    (hk : HasCertificates (Conn (Fin N)) true k) : 1 / 80 * N * logb 2 N ≤ k
```

```lean
theorem conn_hasProtocol (N : ℕ) : HasProtocol (Conn (Fin N)) (N * Nat.clog 2 N + 1)
```

```lean
theorem conn_upperBound : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ k : ℕ,
    (k : ℝ) ≤ C * N * logb 2 N ∧ HasProtocol (Conn (Fin N)) k
```

The explicit lower bound is `N(Conn_N) ≥ (1/80) N log₂ N`, but only for `N ≥ 2^162`. Below that
threshold it says nothing; the asymptotic statement says nothing about any particular `N`
either. The upper bound is a deterministic protocol of cost `N ⌈log₂ N⌉ + 1`, which is
`O(N log N)`. A deterministic protocol gives a certificate system of the same length (the library
lemma `hasCertificates_of_hasProtocol`, used in the proof of `conn_certComplexity_isTheta`). In
the library's protocol Alice sends, for each vertex, the least vertex of its component in her
graph, instead of the paper's spanning forest.

Theorem 4.1, for `bConn` with `n = N/2` vertices per side, is a named `Prop` built from two others
([GraphConnectivity/Interfaces.lean](../../CommunicationComplexity/GraphConnectivity/Interfaces.lean#L71),
[#L48](../../CommunicationComplexity/GraphConnectivity/Interfaces.lean#L48),
[#L60](../../CommunicationComplexity/GraphConnectivity/Interfaces.lean#L60),
[GraphConnectivity/UpperBound.lean](../../CommunicationComplexity/GraphConnectivity/UpperBound.lean#L62)):

```lean
def Theorem41 : Prop :=
  BConnLowerBound ∧ BConnUpperBound
```

```lean
def BConnLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ,
    HasCertificates (BConn n) true k → c * n * Real.logb 2 n ≤ k
```

```lean
def BConnUpperBound : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ k : ℕ,
    (k : ℝ) ≤ C * n * Real.logb 2 n ∧ HasCertificates (BConn n) true k
```

```lean
theorem theorem41 : Theorem41
```

Together the two halves say `N(bConn_N) = Θ(N log N)`, written with `n = N/2`, which changes only
the constants. `theorem41_unfolded` restates it with both halves unfolded.

The operational model guesses bits and then runs a deterministic protocol, and charges both the
guessed and the communicated bits
([Nondeterministic/Operational.lean](../../CommunicationComplexity/Nondeterministic/Operational.lean#L34),
[GraphConnectivity/Operational.lean](../../CommunicationComplexity/GraphConnectivity/Operational.lean#L37)):

```lean
structure NondetProtocol (X Y : Type*) (m d : ℕ) where
  /-- The protocol run after guessing `g`. -/
  proto : (Fin m → Bool) → Protocol X Y Bool
  /-- Every guessed protocol has depth at most `d`. -/
  depth_le : ∀ g, (proto g).depth ≤ d
```

```lean
def NondetProtocol.Accepts {m d : ℕ} (π : NondetProtocol X Y m d) (x : X) (y : Y) : Prop :=
  ∃ g, (π.proto g).run x y = true
```

```lean
def HasNondetProtocol (P : Problem X Y) (b : Bool) (c : ℕ) : Prop :=
  ∃ m d, m + d ≤ c ∧ ∃ π : NondetProtocol X Y m d,
    ∀ x y, (x, y) ∈ P.domain → (P.value x y = b ↔ π.Accepts x y)
```

```lean
theorem conn_nondet_lowerBound_threshold {N : ℕ} (hN : 2 ^ 162 ≤ N) {c : ℕ}
    (h : HasNondetProtocol (Conn (Fin N)) true c) : 1 / 80 * N * logb 2 N ≤ c
```

## Theorem 1.2: randomized protocols with small error

**Paper.** Theorem 1.2 (informal version of Theorem 5.1): the randomized communication
complexity of `N`-vertex graph connectivity with error probability `ε = ε(N)` is
`Ω(N · log(min(1/ε, N)))`. Theorem 5.1 states this for `bConn_N`, `N > 1` even, and
`ε = ε(N) ∈ (0, 1/3)`, "regardless of the number of rounds".

The statement is a named `Prop`
([GraphConnectivity/RandomizedInterfaces.lean](../../CommunicationComplexity/GraphConnectivity/RandomizedInterfaces.lean#L208)),
and the theorem proves it
([GraphConnectivity/RandomizedMain.lean](../../CommunicationComplexity/GraphConnectivity/RandomizedMain.lean#L56)):

```lean
def ConnRandomizedLowerBound : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
    HasPublicCoinProtocol (Conn (Fin N)) ε c → a * N * Real.logb 2 (min ε⁻¹ N) ≤ c
```

```lean
theorem connRandomizedLowerBound : ConnRandomizedLowerBound
```

**Reading it.**
- `a > 0` and `N₀` come first. Then `N ≥ N₀`, then any error `ε` with `0 < ε < 1/3`, so `ε` may
  depend on `N`, but `a` and `N₀` do not depend on `ε`.
- For every public-coin protocol for connectivity on `N` vertices with error at most `ε` and
  cost `c`: `a · N · log₂ min(1/ε, N) ≤ c`. This is `Ω(N log min(1/ε, N))`, uniformly in the
  choice of `ε(N)`.
- `ε⁻¹` is the real reciprocal; since `ε > 0`, Lean's convention `0⁻¹ = 0` plays no role.
- `connRandomizedLowerBound_unfolded` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
  restates the theorem with `ConnRandomizedLowerBound` unfolded as displayed.
- The hypothesis can be met: for every `N` and every `ε ≥ 0` there is a public-coin protocol of
  cost `N ⌈log₂ N⌉ + 1` (`conn_publicCoin_exists`).

**Differences from the paper.**
- *Theorem 1.2 or Theorem 5.1.* The displayed theorem is Theorem 1.2, for the general model.
  Theorem 5.1, for `bConn_N`, is the companion `bconnRandomizedLowerBound` below; it is the
  stronger statement (`bconn_randomized_implies_conn`).
- *Who outputs.* Lean's protocols have public output; in the paper's convention only the
  receiver of the last message outputs. Announcing the answer costs one more bit, so the bound
  applies to the paper's protocols with `c + 1` in place of `c`. `conn_randomized_receiverOutput`
  in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) proves this for every
  public-coin protocol with local outputs. The extra bit does not affect `Ω`.
- *Finite seed spaces.* The seeds range over a finite set `Fin n`. This loses nothing: the
  graphs on `N` vertices form a finite set, and for finite input sets there are only finitely
  many protocol trees of depth at most `c` (`protocols_finite`). So any public-coin protocol of
  cost `c`, however its coins are drawn, is a probability distribution on a finite set of trees,
  and listing that set gives a seed space `Fin n`. This last step, which leaves Lean's finite
  setting, is not formalized.
- *Public coins.* The paper's proof uses public randomness (Section 5). Public coins give the
  stronger lower bound, and the private-coin form below is a corollary.
- *Range of the error.* As in Theorem 5.1, `ε` is in the open interval `(0, 1/3)`. Theorem 1.2
  as stated in Section 1 names no upper limit; for `1/3 ≤ ε < 1/2` the bound is `Ω(N)`, which
  the paper attributes to [BFS86]. Lean's statement says nothing in that range. The logarithms
  are base 2 in both.

**Companion statement.** The private-coin form
([GraphConnectivity/RandomizedMain.lean](../../CommunicationComplexity/GraphConnectivity/RandomizedMain.lean#L66),
[Randomized/Basic.lean](../../CommunicationComplexity/Randomized/Basic.lean#L74)):

```lean
theorem conn_privateCoin_lowerBound :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
      HasPrivateCoinProtocol (Conn (Fin N)) ε c → a * N * Real.logb 2 (min ε⁻¹ N) ≤ c
```

```lean
noncomputable def privErrProb (P : Problem X Y) {nA nB : ℕ} (μA : FinDist (Fin nA))
    (μB : FinDist (Fin nB)) (π : Protocol (X × Fin nA) (Y × Fin nB) Bool) (x : X) (y : Y) : ℝ :=
  ∑ ra, ∑ rb, μA.prob ra * μB.prob rb * wrong P (π.run (x, ra) (y, rb)) x y
```

```lean
def HasPrivateCoinProtocol (P : Problem X Y) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (nA nB : ℕ) (μA : FinDist (Fin nA)) (μB : FinDist (Fin nB))
    (π : Protocol (X × Fin nA) (Y × Fin nB) Bool),
    π.depth ≤ c ∧ ∀ x y, (x, y) ∈ P.domain → privErrProb P μA μB π x y ≤ ε
```

Alice's nodes see her input and her own seed `ra`, Bob's see his input and `rb`, and the seeds
are independent.

Theorem 5.1, for `bConn` with `n = N/2` vertices per side
([GraphConnectivity/RandomizedInterfaces.lean](../../CommunicationComplexity/GraphConnectivity/RandomizedInterfaces.lean#L195),
[GraphConnectivity/RandomizedMain.lean](../../CommunicationComplexity/GraphConnectivity/RandomizedMain.lean#L51)):

```lean
def BConnRandomizedLowerBound : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
    HasPublicCoinProtocol (BConn n) ε c → a * n * Real.logb 2 (min ε⁻¹ n) ≤ c
```

```lean
theorem bconnRandomizedLowerBound : BConnRandomizedLowerBound
```

`bconnRandomizedLowerBound_unfolded` restates it with the definition unfolded.

## Theorem 1.3: protocols with few rounds

**Paper.** Theorem 1.3 (informal version of Theorem 6.1): the `r`-round randomized communication
complexity of `N`-vertex graph connectivity with constant error probability is
`Ω(N/r · log N)`. Theorem 6.1 states it for `bConn_N` with `N > 1` even, `r = o(log N)` and any
constant error probability less than `1/2`; its proof first proves the bound for `Conn_N`. For
`r = Ω(log N)` the paper notes that the bound follows from the `Ω(N)` bound of [BFS86].

The statement
([Rounds/Interfaces.lean](../../CommunicationComplexity/Rounds/Interfaces.lean#L415)) and the
theorem ([Rounds/Main.lean](../../CommunicationComplexity/Rounds/Main.lean#L168)):

```lean
def ConnRoundLowerBound : Prop :=
  ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ b * Real.logb 2 N → ∀ c : ℕ, HasRoundPublicCoinProtocol (Conn (Fin N)) r ε c →
      a * N * Real.logb 2 N / r ≤ c
```

```lean
theorem connRoundLowerBound : ConnRoundLowerBound
```

**Reading it.**
- The error `ε < 1/2` is fixed first, and `a > 0`, `b > 0` and `N₀` may depend on it.
- For `N ≥ N₀` and every number of rounds `r` with `1 ≤ r ≤ b log₂ N`: every `r`-round
  public-coin protocol for connectivity on `N` vertices with error at most `ε` and cost `c` has
  `a · N log₂ N / r ≤ c`. Since `r ≥ 1`, the division is by a positive number.
- `connRoundLowerBound_unfolded` restates the theorem with `ConnRoundLowerBound` unfolded.
- The hypothesis can be met: for every `N`, every `r ≥ 1` and every `ε ≥ 0` there is an
  `r`-round public-coin protocol (`conn_roundPublicCoin_exists`).

**Differences from the paper.**
- *Theorem 1.3 or Theorem 6.1.* The displayed theorem is Theorem 1.3, for the general model.
  Theorem 6.1, for `bConn_N`, is the companion `bconnRoundLowerBound` below; it is the stronger
  statement (`bconn_round_implies_conn`).
- *The number of rounds, small `r`.* Theorem 6.1 asks for `r = o(log N)`; Lean allows every
  `r ≤ b log₂ N` for one constant `b > 0` that the theorem provides. This implies the
  `o(log N)` form: if `r(N) = o(log N)`, then `r(N) ≤ b log₂ N` for all large `N`.
  `connRound_littleO_form` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) proves
  it for `Conn`: for each `ε < 1/2` and each `r : ℕ → ℕ` with `r(N) ≥ 1` and
  [`r =o[atTop] log₂`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Asymptotics/Defs.html#Asymptotics.IsLittleO),
  there is `a > 0` with `a · N log₂ N / r(N) ≤ c` for all large `N`. `bconnRound_littleO_form`
  does the same for `bConn`. The theorem does not say how small `b` may be.
- *The number of rounds, large `r`.* Theorem 1.3 as stated in Section 1 names no limit on `r`;
  for `r = Ω(log N)` the paper relies on [BFS86]. **For `r > b log₂ N` the Lean statement says
  nothing, so it is weaker than Theorem 1.3 as stated in Section 1.** Theorem 6.1 itself, with
  its `r = o(log N)`, follows from the companion `bconnRoundLowerBound`
  (`bconnRound_littleO_form`).
- *The round model.* As in the paper: Alice speaks first, the speakers alternate, and the
  receiver of round `r` outputs. The cost counts every bit. As explained in the reading guide,
  Lean fixes the outputting player by the parity of `r`, so a protocol of the paper's kind may
  need one more bit to fit; this does not affect the `Ω`.
- *The error.* Any `ε < 1/2` is allowed, as in the paper's "constant error probability less than
  `1/2`", and the constants depend on `ε`. For `ε < 0` the hypothesis cannot be met, since error
  probabilities are nonnegative (`error_nonneg_of_hasRoundPublicCoinProtocol`), so only
  `0 ≤ ε < 1/2` carries content.
- *Finite seed spaces.* As for Theorem 1.2; `lprotocols_finite` is the finiteness fact for
  protocols with local outputs.

**Companion statement.** For one round the bound is tight
([Rounds/Main.lean](../../CommunicationComplexity/Rounds/Main.lean#L223),
[Rounds/Interfaces.lean](../../CommunicationComplexity/Rounds/Interfaces.lean#L161)):

```lean
def HasRoundProtocol (P : Problem X Y) (r c : ℕ) : Prop :=
  ∃ π : LProtocol X Y Bool, π.depth ≤ c ∧ π.IsRoundProtocol r ∧
    ∀ x y, (x, y) ∈ P.domain → π.run x y = P.value x y
```

```lean
theorem conn_oneRound_tight :
    ∀ ε : ℝ, ε < 1 / 2 → ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∀ c : ℕ, HasRoundPublicCoinProtocol (Conn (Fin N)) 1 ε c → a * N * Real.logb 2 N ≤ c) ∧
        HasRoundProtocol (Conn (Fin N)) 1 (N * Nat.clog 2 N)
```

`HasRoundProtocol P r c` is a deterministic `r`-round protocol of cost at most `c`. So one-round
protocols for connectivity cost at least `a N log₂ N` and at most `N ⌈log₂ N⌉`.

Theorem 6.1, for `bConn` with `n = N/2` vertices per side
([Rounds/Interfaces.lean](../../CommunicationComplexity/Rounds/Interfaces.lean#L400),
[Rounds/Main.lean](../../CommunicationComplexity/Rounds/Main.lean#L162)):

```lean
def BConnRoundLowerBound : Prop :=
  ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ b * Real.logb 2 n → ∀ c : ℕ, HasRoundPublicCoinProtocol (BConn n) r ε c →
      a * n * Real.logb 2 n / r ≤ c
```

```lean
theorem bconnRoundLowerBound : BConnRoundLowerBound
```

`bconnRoundLowerBound_unfolded` restates it with the definition unfolded.

## Theorem 1.4: inner product composed with pointer chasing

**Paper.** The input of `IP∘PC_{n,r}` is two bit vectors `X, Y ∈ {0,1}^n` and `2r` permutations
`A_1, …, A_r, B_1, …, B_r` of `[n]`. Alice holds `A_i, B_i` for odd `i`; Bob holds `X`, `Y` and
`A_i, B_i` for even `i`. The output is the binary inner product
`⟨A_r ⋯ A_1 X, B_r ⋯ B_1 Y⟩`, where a permutation `σ` acts as the permutation matrix
`σ_{j,i} = 𝟙(j = σ(i))`. Theorem 1.4 (informal version of Theorems 7.1 and C.1): the `r`-round
randomized communication complexity of `IP∘PC_{n,r}` with constant error probability is
`Ω(n log n)`, for `r ≪ n`. Theorem 7.1 states it for `n ≥ 1`, `r = o(log n)` and any constant
error probability less than `1/2`. Theorem C.1 extends it to `r = O(n^η)` for a fixed
`η ∈ (0, 1)`, with a constant that depends on `η`.

The problem
([Rounds/Interfaces.lean](../../CommunicationComplexity/Rounds/Interfaces.lean#L179),
[Examples/RandomizedEquality.lean](../../CommunicationComplexity/Examples/RandomizedEquality.lean#L30)):

```lean
abbrev IpPcAlice (n r : ℕ) : Type :=
  Fin ((r + 1) / 2) → Perm (Fin n) × Perm (Fin n)
```

```lean
abbrev IpPcBob (n r : ℕ) : Type :=
  (Fin n → Bool) × (Fin n → Bool) × (Fin (r / 2) → Perm (Fin n) × Perm (Fin n))
```

```lean
def ipPcPair {n r : ℕ} (α : IpPcAlice n r) (β : IpPcBob n r) (i : Fin r) :
    Perm (Fin n) × Perm (Fin n) :=
  if h : i.val % 2 = 0 then α ⟨i.val / 2, by have := i.isLt; omega⟩
  else β.2.2 ⟨i.val / 2, by have := i.isLt; omega⟩
```

```lean
def chainPerm {n r : ℕ} (f : Fin r → Perm (Fin n)) : Perm (Fin n) :=
  (List.ofFn f).reverse.prod
```

```lean
def permAct {n : ℕ} (σ : Perm (Fin n)) (w : Fin n → Bool) : Fin n → Bool :=
  fun j => w (σ⁻¹ j)
```

```lean
def dotTerm (x : Fin m → Bool) (j : Fin m) (c : Bool) : ZMod 2 :=
  if (x j && c) = true then 1 else 0
```

```lean
def dot (x r : Fin m → Bool) : ZMod 2 :=
  ∑ j, dotTerm x j (r j)
```

```lean
def ipPC (n r : ℕ) : Problem (IpPcAlice n r) (IpPcBob n r) :=
  Problem.total fun α β =>
    decide (Examples.dot (permAct (chainPerm fun i => (ipPcPair α β i).1) β.1)
      (permAct (chainPerm fun i => (ipPcPair α β i).2) β.2.1) = 1)
```

Call the pair `(A_i, B_i)` the `i`-th layer. Layers are numbered from 0 in Lean: index
`i : Fin r` is the paper's layer `i + 1`.
- Alice's input `α` lists the layers `1, 3, 5, …`; there are `⌈r/2⌉ = (r + 1)/2` of them
  (natural division rounds down). Bob's input is a triple `(X, Y, β')`, where `β'` lists the
  layers `2, 4, …`, `⌊r/2⌋` of them. A triple is a nested pair, so for Bob's input `β`, `β.1` is
  `X`, `β.2.1` is `Y` and `β.2.2` is `β'`.
- `ipPcPair α β i` is layer `i + 1`: Alice's entry `i/2` when `i` is even (an odd layer), Bob's
  entry `i/2` when `i` is odd.
- `chainPerm f` is the product `f (r−1) * ⋯ * f 0`, in which `f 0` acts first; with two layers it
  is `f 1 * f 0` (`chainPerm_two`). So `chainPerm fun i => (ipPcPair α β i).1` is
  `A_r ⋯ A_1`.
- `permAct σ w` moves the bit in position `i` to position `σ i` (`permAct_apply_self`), which is
  what the permutation matrix `σ_{j,i} = 𝟙(j = σ(i))` does to a vector. Products act right
  factor first (`permAct_mul`), as matrices do.
- `dot x y` is `∑_j x_j y_j` in `ZMod 2`, the binary inner product. It lives in the namespace
  `Examples` (hence `Examples.dot` in `ipPC`), and its length `m` comes from a `variable` line of
  its source file.
- `ipPC n r` has no promise, and its value is `true` exactly when
  `⟨A_r ⋯ A_1 X, B_r ⋯ B_1 Y⟩ = 1 (mod 2)`. The `by … omega` terms in `ipPcPair` only prove that
  the index `i/2` is in range.

The statement
([Rounds/Interfaces.lean](../../CommunicationComplexity/Rounds/Interfaces.lean#L383)) and the
theorem ([Rounds/IpPcFull.lean](../../CommunicationComplexity/Rounds/IpPcFull.lean#L407)):

```lean
def IpPcLowerBound : Prop :=
  ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ b * Real.logb 2 n → ∀ c : ℕ, HasRoundPublicCoinProtocol (ipPC n r) r ε c →
      a * n * Real.logb 2 n ≤ c
```

```lean
theorem ipPcLowerBound : IpPcLowerBound
```

**Reading it.**
- As in Theorem 1.3: `ε < 1/2` first, then `a, b > 0` and `n₀` depending on `ε`, then `n ≥ n₀`
  and `1 ≤ r ≤ b log₂ n`.
- The protocol has `r` rounds and the problem has `r` layers, as in the paper (the layers of
  odd index belong to Alice, who speaks in the odd rounds): an `r`-round
  public-coin protocol for `IP∘PC_{n,r}` with error at most `ε` and cost `c` has
  `a · n log₂ n ≤ c`. The bound does not decrease with `r`.
- `ipPcLowerBound_unfolded` restates the theorem with `IpPcLowerBound` unfolded.
- The hypothesis can be met for every `n` and every `r ≥ 1` (`ipPC_roundPublicCoin_exists`).

**Differences from the paper.**
- *The number of rounds, compared with Theorem 7.1.* As for Theorem 1.3, Lean's `r ≤ b log₂ n`
  implies the paper's `r = o(log n)`; `ipPc_littleO_form` proves the paper's form.
- *The number of rounds, compared with Theorem 1.4.* Theorem 1.4 also cites Theorem C.1, which
  allows `r` up to `O(n^η)`. Lean covers only `r ≤ b log₂ n`. **For `r` between `b log₂ n` and
  `O(n^η)`, the Lean statement says nothing, so it is weaker than Theorem 1.4 as stated.** It
  implies Theorem 7.1, which is what the reduction to connectivity (Theorem 6.1) uses.
- *Constants.* `a` and `b` are existential in the statement.

## What is not formalized

- **Theorem C.1** (Appendix C), and with it the part of Theorem 1.4 for more than `b log₂ n`
  rounds, has no Lean statement.
- **The `Ω(N)` bound of [BFS86]**, which the paper cites for Theorem 1.3 with `r = Ω(log N)`
  rounds and which covers errors `1/3 ≤ ε < 1/2` in Theorem 1.2, has no Lean statement here. So
  Theorem 1.3 for more than `b log₂ N` rounds, and Theorem 1.2 for `ε ≥ 1/3`, are not
  formalized.
- **Corollary 4.2** (zero-error cut-query algorithms for connectivity need `Ω(N)` queries in
  expectation) has no Lean statement. Its proof uses Newman's theorem and a simulation of cut
  queries by communication.
- **Theorem 6.2 for planarity** is not formalized, since Mathlib has no planar graphs. Theorem
  6.2 for bipartite, cycle-free, Eulerian and Hamiltonian graphs, and Corollary 6.3 (streaming),
  are proved in the library but are not headline theorems; this page does not show them.
- **Appendix B** (round-efficient protocols for pointer chasing on permutations) is not
  formalized; no headline theorem depends on it.

Some proofs differ from the paper's. The last step of Theorem 5.1 uses the corruption bound
instead of the paper's mutual-information argument over the transcript, and Theorem 7.1 is proved
for every error below `1/2` directly instead of first reducing the error to `1/3`. These change
the proofs, not the statements. The paper uses standard facts without proof (Stirling's
approximation and the information-theoretic tools of Appendix A); the Lean proofs assume none of
them, as the axiom checks below show.

## Check it yourself

You do not need to trust this page. [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
restates every theorem shown above word for word, as `check_…`, and proves each one by citing
the library. The theorems whose statement is a named `Prop` are also restated with the definition
unfolded, as `…_unfolded`. Every other displayed definition is restated from the page and proved
by `rfl`: one equation per case for definitions by cases, and the type of every field and
constructor for structures and inductive types. If the file compiles, the library proves exactly
the displayed statements, and its definitions are the displayed ones. The file also proves the
small facts this page cites: `conn_domain_iff`, `conn_value_iff`,
`conn_lowerBound_threshold_casts`, `bconn_cert_of_conn`, `bconn_randomized_implies_conn`,
`bconn_round_implies_conn`, `conn_publicCoin_exists`, `conn_roundPublicCoin_exists`,
`ipPC_roundPublicCoin_exists`, `conn_randomized_receiverOutput`, `connRound_littleO_form`,
`bconnRound_littleO_form`, `ipPc_littleO_form`, `error_nonneg_of_hasRoundPublicCoinProtocol`,
`permAct_apply_self`, `permAct_mul`, `chainPerm_two`, `protocols_finite`, `lprotocols_finite`,
and the three facts about the example protocol.

After every theorem, `#print axioms` lists the axioms its proof depends on, and `#guard_msgs`
makes the file fail to compile unless that list is exactly the one written above it. Each list
names only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound` (two of the
small facts use fewer). `#print axioms` follows every dependency down to the axioms,
so an unfinished proof anywhere beneath a headline theorem would show up as `sorryAx`, and an
extra assumption would show up by name.

Lean's kernel checked every proof of the library when `lake build` compiled it. Compiling this
file checks the proofs in the file itself and reads the library's compiled results; it does not
recheck the library. To run the checks, install Lean's toolchain manager
[`elan`](https://github.com/leanprover/elan), then:

```sh
git clone https://github.com/troyjlee/communication-complexity.git
cd communication-complexity
lake exe cache get        # download prebuilt Mathlib
lake build CommunicationComplexity.GraphConnectivity.RandomizedMain \
  CommunicationComplexity.Rounds.Main
lake env lean papers/Zha26/VerifyHeadlineTheorems.lean
```

The last command should finish with no output: no errors and no warnings.

## Appendix: the minima are well defined

`certComplexity` and `coverNumber` are defined with `Nat.find`, which needs a proof that some
value works. These theorems supply it
([Nondeterministic/Cover.lean](../../CommunicationComplexity/Nondeterministic/Cover.lean#L47),
[Rectangle/Cover.lean](../../CommunicationComplexity/Rectangle/Cover.lean#L113)):

```lean
theorem exists_hasCertificates [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) :
    ∃ c, HasCertificates P b c
```

```lean
theorem exists_hasCover [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) :
    ∃ k, HasCover P b k
```

For finite input types a certificate system and a cover always exist (for example, Alice can
write her whole input into the certificate). So `certComplexity P b` is the true least length,
not a default value that Lean returns when nothing qualifies.
