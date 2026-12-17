# Luo's subpolynomial log-rank bound in Lean: the headline theorems

**Paper:** Jason Luo, [*A Subpolynomial Bound for the Log-Rank
Problem*](https://hexagonmath.org/2612.02635v1), Hexagon 2612.02635v1, 2026
([PDF](https://hexagonmath.org/pdf/2612.02635v1)).

This page shows the Lean statements of the paper's main theorem and of the two remarks that
follow it, and explains how to read them. You do not need to read any Lean proofs. Lean's kernel
checks those, so what matters is whether the *statements* say what the paper says. With the
reading guide below, you can compare each statement with the paper in a few minutes. At the end
we explain how to confirm that the proofs are complete.

| Paper | Lean theorem (namespace `CommunicationComplexity.SubpolyRank`) |
| --- | --- |
| Theorem 1.1: protocols of cost `H_C(r) = exp(C √(log r · log log r))` and large monochromatic rectangles | [`mainBound`](#theorem-11-the-subpolynomial-log-rank-bound) |
| After Theorem 1.1: the theorem for `0/1` matrices | [`mainBound_boolMatrix`](#after-theorem-11-01-matrices-and-subpolynomial-growth) |
| After Theorem 1.1: the cost is `o(r^ε)` for every fixed `ε > 0` | [`detComplexity_le_mul_rpow`, with `subRate_le_rpow`](#after-theorem-11-01-matrices-and-subpolynomial-growth) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted. The one `example` block is
in this folder's verification file.

## How to read the statements

### Matrices, rank and rectangles

| Paper | Lean | Meaning |
| --- | --- | --- |
| finite sets of rows and columns | `X : Type u` and `Y : Type v`, with `[Fintype X]` and `[Fintype Y]` | finite types; `u` and `v` are universe levels (see Theorem 1.1 below) |
| finite sign matrix `F` | `signMatrix f`, for `f : X → Y → Bool` | the real `X × Y` matrix with entry `1` where `f` is `true` and `−1` where it is `false` |
| real rank `r = rank F` | `(signMatrix f).rank` | [`Matrix.rank`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Rank.html#Matrix.rank): the dimension of the column space over `ℝ` |
| the `0/1` matrix of the same function | `boolMatrix ℝ f` | entry `1` where `f` is `true` and `0` elsewhere |
| product distribution `μ × ν` | a pair `μ : FinDist X`, `ν : FinDist Y` | the two marginals; the product is never formed |
| mass of a rectangle `A × B` | `μ.eventMass A * ν.eventMass B` | `μ(A) · ν(B)` |
| monochromatic rectangle `A × B` | `IsMonoRect (Problem.total f) b A B` | `f x y = b` for every `x ∈ A` and `y ∈ B` |
| `D(F)` | `detComplexity (Problem.total f)` | see [Protocols](#protocols) |
| `log`, `exp` | [`Real.log`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Log/Basic.html#Real.log), `Real.exp` | natural logarithm and exponential; the paper's logarithms are natural too |
| `H_C(r)` | `subRate C r` | see [The bound](#the-bound-h_c) |
| (no counterpart) | `MainBound.{u, v}` | the proposition `MainBound` at the universe levels `u` and `v` |

The definitions, from
[LinearAlgebra/SignMatrix.lean](../../CommunicationComplexity/LinearAlgebra/SignMatrix.lean#L39),
[Bounds/Rank.lean](../../CommunicationComplexity/Bounds/Rank.lean#L30),
[Basic.lean](../../CommunicationComplexity/Basic.lean#L33)
([`Problem.total`](../../CommunicationComplexity/Basic.lean#L45)),
[Rectangle/Basic.lean](../../CommunicationComplexity/Rectangle/Basic.lean#L43),
[Probability/Finite.lean](../../CommunicationComplexity/Probability/Finite.lean#L24) and
[Probability/Events.lean](../../CommunicationComplexity/Probability/Events.lean#L35):

```lean
def signMatrix (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if f x y then 1 else -1
```

```lean
def boolMatrix (f : X → Y → Bool) : Matrix X Y F :=
  Matrix.of fun x y => if f x y then 1 else 0
```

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
def IsMonoRect (P : Problem X Y) (b : Bool) (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, (x, y) ∈ P.domain → P.value x y = b
```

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
noncomputable def eventMass (μ : FinDist Ω) (S : Set Ω) : ℝ :=
  ∑ ω, S.indicator μ.prob ω
```

In these blocks, `X`, `Y` and `Ω` are types, declared by `variable` lines of their files or as
parameters of the block itself (with a `[Fintype …]` instance where a sum or a rank needs one),
and `F` is a field (not the paper's matrix `F`). `F` is an explicit
argument of `boolMatrix`, which is why the field comes first in `boolMatrix ℝ f`. `Type*` stands
for a type in any universe, `@[ext]` only registers a lemma for proving two problems equal, and
`noncomputable` marks a definition that Lean does not evaluate (it involves real numbers or a
choice).

`signMatrix f` is the paper's sign matrix. The paper states its theorem for a finite matrix `F`
with entries `±1`; Lean states it for the Boolean function `f` with `F = signMatrix f`. Nothing is
lost: every `±1` matrix is `signMatrix f` for the function that is `true` where the entry is `1`
(`exists_signMatrix_eq` in this folder's [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)).
The rank is the ordinary real rank of this `±1` matrix, as in the paper ("The rank throughout is
the ordinary real rank of the given matrix"). It is not the *sign-rank* of a matrix (the least
rank of a real matrix with the same sign pattern), and it is not the rank of the `0/1` matrix
`boolMatrix ℝ f`, which can differ from it by one (see below).

The library treats two-party problems in general, with a promise (`domain`); `Problem.total f`
is the problem with no promise, whose answer at `(x, y)` is `f x y`. For it,
`IsMonoRect (Problem.total f) b A B` says that `f x y = b` at every point of `A × B`
(`isMonoRect_total_iff`), including points of zero mass. Equivalently, the sign matrix is
constant on `A × B`, equal to `1` if `b` is `true` and to `−1` otherwise
(`isMonoRect_total_iff_signMatrix`). This is the paper's monochromatic rectangle.

A `FinDist` is a probability law with real weights: nonnegative and summing to one. Zero weights
are allowed, as in the paper. A law can exist only on a nonempty type, since its weights sum to
one (`nonempty_of_finDist`). `eventMass` adds up the weights of the points in a set:
`S.indicator μ.prob ω` is `μ.prob ω` for `ω ∈ S` and `0` otherwise.

Three facts about the rank, from
[LinearAlgebra/SignMatrix.lean](../../CommunicationComplexity/LinearAlgebra/SignMatrix.lean#L159)
([`rank_signMatrix_le_rank_boolMatrix_add_one`](../../CommunicationComplexity/LinearAlgebra/SignMatrix.lean#L88),
[`rank_boolMatrix_le_rank_signMatrix_add_one`](../../CommunicationComplexity/LinearAlgebra/SignMatrix.lean#L96)):

```lean
theorem one_le_rank_signMatrix [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool) :
    1 ≤ (signMatrix f).rank
```

```lean
theorem rank_signMatrix_le_rank_boolMatrix_add_one [Fintype Y] (f : X → Y → Bool) :
    (signMatrix f).rank ≤ (boolMatrix ℝ f).rank + 1
```

```lean
theorem rank_boolMatrix_le_rank_signMatrix_add_one [Fintype Y] (f : X → Y → Bool) :
    (boolMatrix ℝ f).rank ≤ (signMatrix f).rank + 1
```

The first says that a sign matrix with at least one row and one column has rank at least one:
its entries are `±1`, so it is not zero. A matrix with no rows or no columns has rank `0`, so for
the sign matrix the paper's hypothesis `r ≥ 1` says exactly that `X` and `Y` are nonempty
(`one_le_rank_iff_nonempty`). The other two are the paper's remark that "changing the output
alphabet changes rank by at most one": the sign matrix is twice the `0/1` matrix minus the
all-ones matrix, which has rank at most one.

### The bound `H_C`

The bound of the theorem, from
[Bounds/SubpolyRank/Interfaces.lean](../../CommunicationComplexity/Bounds/SubpolyRank/Interfaces.lean#L72):

```lean
noncomputable def logOne (x : ℝ) : ℝ := max 1 (Real.log x)
```

```lean
noncomputable def subRate (C : ℝ) (r : ℕ) : ℝ :=
  Real.exp (C * Real.sqrt (logOne r * logOne (logOne r)))
```

Write `ℓ(x) = max(1, ln x)` for `logOne x`. Then `subRate C r = exp(C √(ℓ(r) · ℓ(ℓ(r))))`, where
[`Real.sqrt`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Real/Sqrt.html#Real.sqrt)
is the real square root. The rank `r` is a natural number, which Lean converts to a real number
before applying `logOne`. The paper defines `H_C(r) = exp(C √(log r · log log r))` and says: "In
the upper bound `H_C` we take each logarithm to be at least one." `logOne` is that convention:

- From `r = e^e` (about `15.2`) on, both logarithms are at least one, and `subRate C r` is exactly
  `exp(C √(ln r · ln ln r))` (`subRate_eq_paper`).
- Below that, the convention matters. Applying "at least one" to `ln ln r` as a whole, or to the
  inner logarithm first, gives the same number: `ℓ(ℓ(r)) = max(1, ln ln r)` for every rank
  `r ≥ 2` (`logOne_logOne_eq`; where `ln ln r` is negative, both sides are `1`). At `r = 1`,
  `ln ln 1 = ln 0` is undefined, and `ℓ(ℓ(1)) = ℓ(1) = 1`.
- `H_C(r) ≥ e^C` at every rank, for `C ≥ 0` (`exp_le_subRate_all`), and `H_C(1) = e^C`
  (`subRate_one_eq`).

Lean's `Real.log` returns `0` at `0` and is defined on negative numbers. In `ℓ(ℓ(r))` the outer
logarithm is applied to `ℓ(r) ≥ 1`, so neither convention enters there. The inner `ln r` is a junk
value only at `r = 0`, a rank that the main theorem never meets. In the `0/1` companion, the one
statement where it can occur, the conclusions at rank `0` hold with any budget, so the value of
`H_C(0)` does not matter (`boolRank_zero_any_budget`).

### Protocols

A deterministic protocol is a binary tree in which each internal node belongs to Alice or to
Bob ([Protocol/Deterministic.lean](../../CommunicationComplexity/Protocol/Deterministic.lean#L37)):

```lean
inductive Protocol (X : Type u) (Y : Type v) (O : Type w) : Type (max u v w) where
  /-- Stop with output `o`. -/
  | output (o : O)
  /-- Alice sends the bit `f x`; the protocol continues with `next (f x)`. -/
  | alice (f : X → Bool) (next : Bool → Protocol X Y O)
  /-- Bob sends the bit `g y`; the protocol continues with `next (g y)`. -/
  | bob (g : Y → Bool) (next : Bool → Protocol X Y O)
```

An Alice node holds a function `f : X → Bool`, so the bit she sends depends only on her input,
and the protocol continues in the subtree chosen by that bit. A leaf `output o` ends the protocol
with the output `o`. Both players see every bit, so both know which leaf is reached: the output
is public, as in the paper, where Alice and Bob together "determine `F_xy`". For example, this
protocol on single bits lets Alice send her bit, then Bob his, and outputs their AND (`example`
introduces an unnamed declaration that Lean checks):

```lean
example : Protocol Bool Bool Bool :=
  Protocol.alice (fun x => x) fun a => Protocol.bob (fun y => y) fun b => Protocol.output (a && b)
```

It has depth `2` and computes `x AND y` on every input (`and_protocol_example` in
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)).

A protocol's output, its depth, and what it means to solve a problem
([`run`](../../CommunicationComplexity/Protocol/Deterministic.lean#L50),
[`depth`](../../CommunicationComplexity/Protocol/Deterministic.lean#L56),
[`Solves`](../../CommunicationComplexity/Protocol/Deterministic.lean#L119),
[`HasProtocol`](../../CommunicationComplexity/Protocol/Deterministic.lean#L156),
[`detComplexity`](../../CommunicationComplexity/Protocol/Deterministic.lean#L239)):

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

```lean
noncomputable def detComplexity [Finite X] (P : Problem X Y) : ℕ :=
  Nat.find (exists_hasProtocol P)
```

`depth` is the length of the longest root-to-leaf path in the tree. The paper's cost `D(F)` is
the "minimum worst-case cost of a deterministic protocol", the largest number of bits sent on any
input. A path that no input follows still counts toward the depth, so the depth is at least the
number of bits sent on every input: `bitsSent_le_depth` in
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) defines the number of bits sent on an
input and proves this. Lean's `D` is therefore at least the paper's, and an upper bound on Lean's
`D` implies the same bound on the paper's.

`detComplexity P` is the least `c` such that `P` has a protocol of depth at most `c`. It asks
for `[Finite X]`, which Lean derives from the `[Fintype X]` of the theorems below.
[`Nat.find`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Find.html#Nat.find)
returns the least natural number with a property, given a proof that one exists
(`exists_hasProtocol`, which holds for finite `X`). The definition is preceded by
`open Classical in`, which only supplies the decision procedure that `Nat.find` asks for; the
number returned is the least one in any case. The library proves this characterization
([Protocol/Deterministic.lean](../../CommunicationComplexity/Protocol/Deterministic.lean#L254)),
for a problem `P : Problem X Y` on a finite type `X`:

```lean
theorem hasProtocol_iff_detComplexity_le {c : ℕ} : HasProtocol P c ↔ detComplexity P ≤ c
```

So `detComplexity (Problem.total f) ≤ c` says exactly that some protocol of depth at most `c`
outputs `f x y` on every input `(x, y)`.

### The shape of the theorems

The main theorem has this form:

```text
∃ C : ℝ, 0 < C ∧
  ∀ (X : Type u) (Y : Type v) [finite, nonempty] (f : X → Y → Bool),
    let r := the real rank of the ±1 sign matrix of f
    D(f) ≤ H_C(r) ∧
    ∀ (μ : FinDist X) (ν : FinDist Y),
      ∃ A B b, A × B is b-monochromatic ∧ exp(−H_C(r)) ≤ μ(A) · ν(B)
```

The companion for `0/1` matrices has the same form, with the rank of the `0/1` matrix. Check
these points when reading one:

1. **The constant comes first.** `∃ C` stands before the types and the function, so one constant
   works for every matrix: it is the paper's absolute constant. (It comes after the universe
   levels; see *Universe levels* under Theorem 1.1.)
2. **The rank is the paper's.** It is the real rank of the `±1` matrix `signMatrix f`. The `0/1`
   companion uses `boolMatrix ℝ f` instead.
3. **No rank hypothesis.** The paper assumes `r ≥ 1`. The theorems assume instead that `X` and
   `Y` are nonempty, which for the sign matrix is the same thing (`one_le_rank_iff_nonempty`).
4. **Every product law.** `μ` and `ν` are chosen after `f` and before the rectangle, so the
   rectangle may depend on the law, as in the paper. Zero weights are allowed.
5. **Mass, not cost.** The paper bounds the cost `−log(μ(A) ν(B))` of the rectangle; Lean bounds
   its mass from below. `exp(−H) ≤ μ(A) ν(B)` says exactly that the mass is positive and the cost
   is at most `H` (`mass_iff_cost`).
6. **Monochromatic everywhere.** The rectangle is monochromatic at every point of `A × B`, not
   only on the points of positive mass. A rectangle of positive mass has `A` and `B` nonempty
   (`nonempty_of_mass_pos`).
7. **Real arithmetic.** `(detComplexity (Problem.total f) : ℝ)` converts the natural number
   `D(f)` to a real, and every bound is an inequality between real numbers.

## Theorem 1.1: the subpolynomial log-rank bound

**Paper.** [Theorem 1.1](https://hexagonmath.org/pdf/2612.02635v1#page=1): there is an absolute
constant `C` such that for every finite sign matrix `F` of real rank `r ≥ 1`,
`D(F) ≤ H_C(r) := exp(C √(log r · log log r))`. Under every product distribution, `F` has a
monochromatic rectangle of cost at most `H_C(r)`. Just before the theorem, the paper defines the
cost of `A × B` under `μ × ν` as `−log(μ(A) ν(B))`, takes logarithms to be natural, and takes each
logarithm in `H_C` to be at least one.

The statement is a named proposition
([Bounds/SubpolyRank/Interfaces.lean](../../CommunicationComplexity/Bounds/SubpolyRank/Interfaces.lean#L87)):

```lean
def MainBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
      [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
      let r := (signMatrix f).rank
      (detComplexity (Problem.total f) : ℝ) ≤ subRate C r ∧
      ∀ (μ : FinDist X) (ν : FinDist Y),
        ∃ (A : Set X) (B : Set Y) (b : Bool),
          IsMonoRect (Problem.total f) b A B ∧
          Real.exp (-(subRate C r)) ≤ μ.eventMass A * ν.eventMass B
```

The theorem,
[Bounds/SubpolyRank/Main.lean](../../CommunicationComplexity/Bounds/SubpolyRank/Main.lean#L34):

```lean
theorem mainBound : MainBound.{u, v}
```

**Reading it.**
- `∃ C : ℝ, 0 < C ∧ ∀ (X : Type u) (Y : Type v) …`: one positive constant `C` for all finite
  nonempty `X`, `Y` and all `f`.
- `let r := (signMatrix f).rank` names the real rank of the `±1` matrix. There is no hypothesis
  `1 ≤ r`: on nonempty types it always holds (`one_le_rank_signMatrix`).
- The first conclusion is `D(f) ≤ H_C(r)`: some protocol of depth at most `H_C(r)` computes `f`.
- The second conclusion: for every product law, some rectangle `A × B` on which `f` takes the
  single value `b` has mass at least `exp(−H_C(r))`, that is, cost at most `H_C(r)`.
- Both conclusions use the same `C`, as in the paper.
- `check_mainBound_unfolded` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
  restates the theorem with `MainBound` unfolded, as displayed above.
- `theorem11_paper_form` in the same file restates it in the paper's own terms, and proves it
  from `mainBound`: one `C > 0` such that for every finite matrix `F` with entries `±1` and rank
  `r ≥ 1`, with no nonemptiness hypothesis, `F` is the sign matrix of some `f` with
  `D(f) ≤ H_C(r)`, and under every product law some rectangle on which `F` is constant has
  positive mass and cost `−ln(μ(A) ν(B)) ≤ H_C(r)`.

**Differences from the paper.**
- *Sign matrices and Boolean functions.* The paper quantifies over sign matrices `F`, Lean over
  Boolean functions `f`. Every `±1` matrix is a `signMatrix f` (`exists_signMatrix_eq`), its
  monochromatic rectangles are those of `f` (`isMonoRect_total_iff_signMatrix`), and a protocol
  that outputs `f x y` determines `F_xy`. `theorem11_paper_form` combines these.
- *Nonempty types.* `[Nonempty X]` and `[Nonempty Y]` replace the paper's `r ≥ 1`. For the sign
  matrix they say the same thing (`one_le_rank_iff_nonempty`), so the theorem covers every matrix
  the paper's does, and no other.
- *The logarithms.* `subRate` implements the paper's convention that each logarithm in `H_C` is at
  least one. For `r ≥ e^e` it is the paper's formula exactly (`subRate_eq_paper`); below, the two
  ways of applying the convention to `ln ln r` agree for `r ≥ 2` (`logOne_logOne_eq`). See
  [The bound](#the-bound-h_c).
- *The cost of a rectangle.* The statement bounds the mass `μ(A) ν(B)` from below by
  `exp(−H_C(r))`, which says exactly that the mass is positive and the cost is at most `H_C(r)`
  (`mass_iff_cost`).
- *The cost of a protocol.* Lean measures a protocol by the depth of its tree, the paper by the
  largest number of bits sent on an input. The depth is at least the paper's cost
  (`bitsSent_le_depth`), so Lean's bound implies the paper's.
- *Universe levels.* Lean sorts types into a hierarchy `Type 0, Type 1, …` of universes, and a
  statement cannot quantify over universe levels inside it. `mainBound : MainBound.{u, v}` holds
  at every pair of levels `u`, `v` for the row and column types, but its constant is chosen after
  the levels, so the statement allows a different constant at each pair. For the finite sets of
  the paper, `Type` (level `0`) suffices, and there the statement gives one constant.
- *The value of `C`.* Neither the paper nor the statement gives a value. The constant is
  existential: the proof builds one from the constants of Lemma 2.1 and Proposition 2.2 and from
  a rank threshold, but no statement records its value, and the library does not compute it.
  Since `H_C(r) ≥ e^C` at every rank (`exp_le_subRate_all`), the bound is at least `e^C` even for
  matrices of rank one. Like the paper's, the statement holds at every rank but gives no value
for `C`.

**Two theorems named `mainBound`.** The library also contains Song–Zhang's
`CubeRootRank.MainBound` and `CubeRootRank.mainBound`, with the same short names. On this page
`MainBound` and `mainBound` always mean the ones in the namespace
`CommunicationComplexity.SubpolyRank`.

**How it is proved.** `mainBound` is `mainBound_of_local_common localInterpBound commonRowRepr`
([`mainBound_of_local_common`](../../CommunicationComplexity/Bounds/SubpolyRank/Reduction.lean#L729)).
Lemma 2.1 and Proposition 2.2, whose Lean forms are listed
[below](#other-results-of-the-paper-in-the-library), give a rectangle of mass at least
`exp(−H_C(r))` at every rank above a threshold, after averaging over the row law as in the paper.
Smaller ranks use an elementary bound (`CubeRootRank.hasWeightedMonoRect_of_rank`: mass at least
`2^{−(r′+1)}` for a `0/1` rank `r′`), absorbed into the constant. The library's own
Nisan–Wigderson theorem (`SqrtRank.nisanWigdersonBound`) then turns the rectangles into a
protocol. For this step the paper cites the Nisan–Wigderson reduction in the form of Lovett's
Theorem 1.4.

## After Theorem 1.1: 0/1 matrices and subpolynomial growth

**Paper.** Right after [Theorem 1.1](https://hexagonmath.org/pdf/2612.02635v1#page=1): "In
particular, for every fixed `ε > 0`, the communication cost is `o(r^ε)`. The theorem applies to
`0/1` matrices as well, since changing the output alphabet changes rank by at most one. The rank
throughout is the ordinary real rank of the given matrix."

**`0/1` matrices.** The theorem for the rank of the `0/1` matrix,
[Bounds/SubpolyRank/Main.lean](../../CommunicationComplexity/Bounds/SubpolyRank/Main.lean#L40):

```lean
theorem mainBound_boolMatrix :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
        [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
        let r := (boolMatrix ℝ f).rank
        (detComplexity (Problem.total f) : ℝ) ≤ subRate C r ∧
        ∀ (μ : FinDist X) (ν : FinDist Y),
          ∃ (A : Set X) (B : Set Y) (b : Bool),
            IsMonoRect (Problem.total f) b A B ∧
            Real.exp (-(subRate C r)) ≤ μ.eventMass A * ν.eventMass B
```

- This is `MainBound` with `r` the real rank of the `0/1` matrix `boolMatrix ℝ f`, and with a
  constant of its own. Its proof
  ([`mainBound_boolRank`](../../CommunicationComplexity/Bounds/SubpolyRank/Reduction.lean#L807))
  takes twice the constant of `mainBound`, using the paper's argument: the rank of the sign matrix
  is at most the `0/1` rank plus one, and `H_C(r + 1) ≤ H_{2C}(r)`.
- There is no hypothesis `r ≥ 1`. The `0/1` rank is `0` only when `f` is `false` everywhere
  (`rank_boolMatrix_eq_zero_iff`). Then `D(f) = 0` and the whole matrix is a monochromatic
  rectangle of mass one, so both conclusions hold with any budget `H ≥ 0` in place of `H_C(0)`
  (`boolRank_zero_any_budget`). The value `H_C(0)`, which goes through Lean's `Real.log 0 = 0`,
  therefore does not matter. So the statement also covers the all-`0` matrix, which the paper's
  `r ≥ 1` excludes.

**`o(r^ε)`.** The cost bound,
[Bounds/SubpolyRank/Main.lean](../../CommunicationComplexity/Bounds/SubpolyRank/Main.lean#L55):

```lean
theorem detComplexity_le_mul_rpow {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ : ℕ, ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
      [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
      r₀ ≤ (signMatrix f).rank →
        (detComplexity (Problem.total f) : ℝ) ≤ δ * ((signMatrix f).rank : ℝ) ^ ε
```

- For every `ε > 0` and every `δ > 0` there is a rank threshold `r₀` such that every `f` whose
  sign matrix has rank `r ≥ r₀` has `D(f) ≤ δ r^ε`. This is the definition of `D(f) = o(r^ε)`,
  with one threshold for all matrices: `r₀` is chosen before `X`, `Y` and `f`. Every threshold
  is met by some matrix (`rank_unbounded`: the identity pattern on `r₀ + 1` points has
  sign-matrix rank at least `r₀`), so the statement is not vacuous.
- `((signMatrix f).rank : ℝ) ^ ε` is a real power of the rank, converted to a real number.

It is proved from `mainBound` and a property of the bound itself, and the library also compares
`H_C` with the rate of Song–Zhang's cube-root bound
([Bounds/SubpolyRank/Reduction.lean](../../CommunicationComplexity/Bounds/SubpolyRank/Reduction.lean#L738),
[`subRate_le_rate`](../../CommunicationComplexity/Bounds/SubpolyRank/Reduction.lean#L791),
[`rate`](../../CommunicationComplexity/Bounds/CubeRootRank/Interfaces.lean#L39)):

```lean
theorem subRate_le_rpow (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in Filter.atTop, subRate C r ≤ (r : ℝ) ^ ε
```

```lean
theorem subRate_le_rate (C : ℝ) :
    ∀ᶠ r : ℕ in Filter.atTop, subRate C r ≤ CubeRootRank.rate r
```

```lean
noncomputable def rate (r : ℕ) : ℝ :=
  (r : ℝ) ^ (1 / 3 : ℝ) * (Real.log (2 * (r : ℝ))) ^ 7
```

- [`∀ᶠ r : ℕ in Filter.atTop, P r`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/Filter/Defs.html#Filter.Eventually)
  says that `P r` holds for all large enough `r`: there is an `N` with `P r` for every `r ≥ N`.
- `subRate_le_rpow`: for every `C` and every `ε > 0`, `H_C(r) ≤ r^ε` for all large `r`, so
  `H_C(r) = r^{o(1)}`. With the constant of `mainBound` and `ε/2` in place of `ε`, it gives
  `detComplexity_le_mul_rpow`: the other factor `r^{ε/2}` eventually exceeds `1/δ`.
- `subRate_le_rate`: for every `C`, `H_C(r) ≤ r^{1/3} ln⁷(2r)` for all large `r`. The right side
  is `rate r`, the rate of Song–Zhang's theorem in its [reader](../SZ26/README.md), which uses the
  rank of the `0/1` matrix. With the `0/1` companion above, Theorem 1.1 therefore implies their
  protocol bound, with constant one, for every matrix of large enough `0/1` rank
  (`cube_root_bound_for_large_rank`). This checks the statement; the proof of Theorem 1.1 does
  not use it.

**Differences from the paper.**
- *One threshold for all matrices.* The paper's "the communication cost is `o(r^ε)`" leaves the
  uniformity implicit; in Lean the threshold `r₀` depends only on `ε` and `δ` (and on the universe
  levels, as the constant of Theorem 1.1 does).
- *Rank `0` in the `0/1` form.* The `0/1` companion also covers the all-`0` matrix, as above.
- *The constants.* The constant of the `0/1` companion and the threshold `r₀` are existential,
  like the constant of Theorem 1.1.

## Other results of the paper in the library

The library also proves Lean counterparts of the paper's lemmas and propositions, which this
page does not compare clause by clause. Their statements are named propositions in
[Bounds/SubpolyRank/Interfaces.lean](../../CommunicationComplexity/Bounds/SubpolyRank/Interfaces.lean),
whose module docstring records the reading chosen wherever the paper's statement is ambiguous:

- Lemma 2.1, local interpolation gives a rectangle:
  [`localInterpBound`](../../CommunicationComplexity/Bounds/SubpolyRank/LocalInterp.lean#L35)
  proves
  [`LocalInterpBound`](../../CommunicationComplexity/Bounds/SubpolyRank/Interfaces.lean#L145),
  with one absolute constant and with the fits (2.1) in Gram form, `HasExpFit`: some `β` has
  `Kβ = c` and `βᵀKβ ≤ M²`, for `K_ij = exp(a ⟨p_i − p_x, p_j − p_x⟩)`. A fit of norm at most `M`
  in any feature space with this kernel, such as the paper's `q_a`, gives one in Gram form
  (`Construct.Bridge.hasExpFit_of_feature`, in `Bounds/SubpolyRank/Construct/BridgeGram.lean`).
- Proposition 2.2, the common row representation:
  [`commonRowRepr`](../../CommunicationComplexity/Bounds/SubpolyRank/CommonRowRepr.lean#L30)
  proves
  [`CommonRowRepr`](../../CommunicationComplexity/Bounds/SubpolyRank/Interfaces.lean#L185),
  with existential `c_*`, exponent and rank threshold, dimension `n₀ ≥ 1`, and the fits in Gram
  form. Conversely, `w = ∑_j β_j q_a(p_j − p_x)` turns a Gram fit into a fit of norm at most `M`
  in the paper's sense:
  [`hasExpFit_iff_feature`](../../CommunicationComplexity/Bounds/SubpolyRank/FeatureForm.lean#L97)
  proves the two forms equivalent for `a > 0` and `M ≥ 0`, with the paper's map `q_a` defined as
  `expFeature` (`inner_expFeature`: `⟨q_a(z), q_a(w)⟩ = e^{a⟨z, w⟩}`). The Lean proof of
  Theorem 1.1 passes the Gram fits of Proposition 2.2 directly to Lemma 2.1 and does not use it.
- Proposition 3.1, the heat estimate:
  [`Heat.heatEstimate`](../../CommunicationComplexity/Bounds/SubpolyRank/HeatEstimate.lean#L28)
  proves
  [`Heat.HeatEstimate`](../../CommunicationComplexity/Bounds/SubpolyRank/Interfaces.lean#L460):
  there is `E₀` such that for `E ≥ E₀` (and `D = 20E`), no data meeting the hypotheses of §3.1
  satisfy (i)–(iv) together. The algebra `V⁺ = ℝ1 ⊕ V` is given by its structure constants.
- Lemma 3.2, the weighted derivative inequality:
  [`Heat.lemma32`](../../CommunicationComplexity/Bounds/SubpolyRank/Heat/ProductRule.lean#L668),
  squared, for finite families of polynomials with real coefficients (in place of Hilbert-space
  values), with the inner product `⟨z^α, z^β⟩ = α! [α = β]` that the paper's proof uses for the
  Gaussian. The paper states it for holomorphic polynomials, so complex coefficients are not
  covered; the Lean proof of Proposition 3.1 needs only the real case.
- Lemma 4.1, two samples:
  [`twoSamples`](../../CommunicationComplexity/Bounds/SubpolyRank/TwoSamples.lean#L24) proves
  [`TwoSamples`](../../CommunicationComplexity/Bounds/SubpolyRank/Interfaces.lean#L232), for
  vectors in `ℝ^ι` (a finite list spans a finite-dimensional space), with a restriction of cost at
  most `k ln(1 + d₀) ≤ k ln N` (the paper's `O(k log N)`, with constant one), and with `Q`
  ranging over the linear maps of norm at most one into every real inner product space. The
  column type, the index type `ι` and the target space are in `Type`.
- Brouwer's fixed-point theorem, which §4.4 uses without proof:
  [`brouwerBall`](../../CommunicationComplexity/Bounds/SubpolyRank/BrouwerBall.lean#L19) proves
  [`BrouwerBall`](../../CommunicationComplexity/Bounds/SubpolyRank/Interfaces.lean#L269), the
  theorem for the closed unit ball of `ℝⁿ`. The library proves it in `Analysis/Brouwer/`, by
  smooth approximation and the nonexistence of a `C¹` retraction of the ball onto its boundary,
  and also for every closed ball of a finite-dimensional real normed space
  (`Brouwer.exists_fixedPoint_closedBall_of_normedSpace`), a form that includes finite products
  of balls, such as the product of contraction balls in §4.4. It is proved, not assumed.

The verification file cites each of these five results with its axioms, and checks the axioms
of the other library theorems this page names. The statements of these five are described here
in words, not displayed; the library's checks
([CommunicationComplexityChecks/SubpolyRankInterfaces.lean](../../CommunicationComplexityChecks/SubpolyRankInterfaces.lean))
show that their hypotheses can be met, which matters most for Proposition 3.1, a statement that
no data satisfy (i)–(iv).

## What is not formalized

Theorem 1.1 and the two remarks after it are formalized in full. Lemma 2.1, Proposition 2.2,
Proposition 3.1 and Lemma 4.1 are proved in the forms listed above, and Lemma 3.2 in the real
case. Two statements of the paper are not formalized:

- **Corollary 1.2** (XOR functions): if `f : F₂ⁿ → {−1, 1}` has Fourier sparsity `s`, it has a
  parity decision tree of depth at most `H_{C′}(s)`. The paper proves it from Theorem 1.1, the fact
  that the matrix `(f(x + y))_{x,y}` has rank `s`, and Hatami, Hosseini and Lovett's Theorem I.2
  (parity decision tree depth `O(D(F)^6)` for the XOR matrix `F`). The library has neither parity
  decision trees nor that theorem, and it states no conditional form of the corollary.
- **Proposition 7.1** (§7, the dimension requirement): an example showing that the scale
  `(log k)²` in Lemma 4.1 is necessary up to a constant for arbitrary lists. The proof of
  Theorem 1.1 does not use it.

The paper cites two results without proof on the way to Theorem 1.1: the Nisan–Wigderson
reduction in the form of Lovett's Theorem 1.4, and Brouwer's fixed-point theorem. The Lean proofs
assume neither: the library proves its own Nisan–Wigderson theorem
(`SqrtRank.nisanWigdersonBound`) and Brouwer's theorem (above). The paper's proofs also rely on
standard facts of linear algebra and analysis. The Lean proofs assume none of them: the axiom
checks below show that the proofs use nothing beyond Lean's standard axioms.

## Check it yourself

You do not need to trust this page's theorem statements. The definition blocks are copied
exactly from the linked files, where you can compare them.
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) restates each Lean theorem shown above
word for word, as `check_…`, and proves it by citing the
library: if the file compiles, the library proves exactly these statements. It also restates
`MainBound` with its definition unfolded (`check_mainBound_unfolded`), cites the five
intermediate results listed above (`check_localInterpBound`, `check_commonRowRepr`,
`check_heatEstimate`, `check_twoSamples`, `check_brouwerBall`), and proves the small facts this
page cites:
`exists_signMatrix_eq`, `isMonoRect_total_iff`, `isMonoRect_total_iff_signMatrix`,
`one_le_rank_iff_nonempty`, `rank_boolMatrix_eq_zero_iff`, `logOne_logOne_eq`,
`subRate_eq_paper`, `exp_le_subRate_all`, `subRate_one_eq`, `boolRank_zero_any_budget`, `mass_iff_cost`,
`nonempty_of_mass_pos`, `nonempty_of_finDist`, `theorem11_paper_form`,
`cube_root_bound_for_large_rank`, `rank_unbounded`, `bitsSent_le_depth` and
`and_protocol_example`.

After each theorem, `#print axioms` lists the axioms its proof depends on, and `#guard_msgs`
makes the file fail to compile unless the list is exactly the expected one: Lean's standard
axioms `propext`, `Classical.choice` and `Quot.sound`, or fewer. Lean's kernel checked every
proof when `lake build` compiled the library, and `#print axioms` follows every dependency of a
theorem down to the axioms, so an unfinished proof anywhere beneath a theorem would show up there
as `sorryAx`.

To run the checks, install Lean's toolchain manager
[`elan`](https://github.com/leanprover/elan), then:

```sh
git clone https://github.com/troyjlee/communication-complexity.git
cd communication-complexity
lake exe cache get        # download prebuilt Mathlib
lake build CommunicationComplexity.Bounds.SubpolyRank.Main \
  CommunicationComplexity.Bounds.SubpolyRank.BrouwerBall \
  CommunicationComplexity.Bounds.SubpolyRank.FeatureForm
lake env lean papers/Luo26/VerifyHeadlineTheorems.lean
```

The last command should finish with no output.
