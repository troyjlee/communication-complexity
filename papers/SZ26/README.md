# The Song–Zhang cube-root rank bound in Lean: the headline theorems

**Paper:** Zhao Song and Xinzhi Zhang, [*Communication is Bounded by Cubic Root of
Rank*](https://hexagonmath.org/2612.01226v1), Hexagon 2612.01226v1, 2026
([PDF](https://hexagonmath.org/pdf/2612.01226v1)).

This page shows the Lean statements of the paper's main theorem and of its central lemma, and
explains how to read them. You do not need to read any Lean proofs. Lean's kernel checks those,
so what matters is whether the *statements* say what the paper says. With the reading guide
below, you can compare each statement with the paper in a few minutes. At the end we explain
how to confirm that the proofs are complete.

| Paper | Lean theorem (namespace `CommunicationComplexity.CubeRootRank`) |
| --- | --- |
| Theorem 1.1 (informal) and Theorem 3.1: protocols of cost `O(r^{1/3} log⁷(2r))` and large monochromatic rectangles | [`mainBound`](#theorems-11-and-31-the-cube-root-rank-bound) |
| Lemma 3.13: a monochromatic rectangle under every product law | [`preparedRectBound`, with `weightedRectBound_of_preparedRectBound`](#lemma-313-a-monochromatic-rectangle-under-every-product-law) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted. The one `example` block is
in this folder's verification file.

## How to read the statements

### Matrices, rank and rectangles

| Paper | Lean | Meaning |
| --- | --- | --- |
| finite nonempty sets `X`, `Y` | `X : Type u` with `[Fintype X]` and `[Nonempty X]` | a finite type with at least one element; `u` is a universe level (see Theorem 3.1 below) |
| total Boolean function `f : X × Y → {0, 1}` | `f : X → Y → Bool` | `true` stands for `1` and `false` for `0` |
| communication matrix `M` | `boolMatrix ℝ f` | the real `X × Y` matrix with entry `1` where `f` is `true` and `0` elsewhere |
| real rank `r = rank M` | `(boolMatrix ℝ f).rank` | [`Matrix.rank`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Rank.html#Matrix.rank): the dimension of the column space over `ℝ` |
| product law `μ_X ⊗ μ_Y` | a pair `μ : FinDist X`, `ν : FinDist Y` | the two marginals; the product is never formed |
| mass of `A × B` | `μ.eventMass A * ν.eventMass B` | `μ_X(A) · μ_Y(B)` |
| monochromatic rectangle `A × B` | `IsMonoRect (Problem.total f) b A B` | `f x y = b` for every `x ∈ A` and `y ∈ B` |
| `D(M)` | `detComplexity (Problem.total f)` | see [Protocols](#protocols) |
| `log`, `exp` | [`Real.log`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Log/Basic.html#Real.log), `Real.exp` | natural logarithm and exponential; the paper's logarithms are natural too |
| `r^{1/3}` | `(r : ℝ) ^ (1 / 3 : ℝ)` | a real power of the real number `r`; `1 / 3` is the real number `1/3`, not a division of natural numbers |
| `r^{1/3} log⁷(2r)` | `rate r` | defined below |
| (no counterpart) | `MainBound.{u, v}` | the proposition `MainBound` at the universe levels `u` and `v` |

The definitions, from [Bounds/Rank.lean](../../CommunicationComplexity/Bounds/Rank.lean#L30),
[Basic.lean](../../CommunicationComplexity/Basic.lean#L33)
([`Problem.total`](../../CommunicationComplexity/Basic.lean#L45)),
[Rectangle/Basic.lean](../../CommunicationComplexity/Rectangle/Basic.lean#L43),
[Probability/Finite.lean](../../CommunicationComplexity/Probability/Finite.lean#L24),
[Probability/Events.lean](../../CommunicationComplexity/Probability/Events.lean#L35) and
[Bounds/CubeRootRank/Interfaces.lean](../../CommunicationComplexity/Bounds/CubeRootRank/Interfaces.lean#L39):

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

```lean
noncomputable def rate (r : ℕ) : ℝ :=
  (r : ℝ) ^ (1 / 3 : ℝ) * (Real.log (2 * (r : ℝ))) ^ 7
```

In these blocks, `X`, `Y` and `Ω` are types with `[Fintype …]` instances, declared by `variable`
lines of their files, and `F` is a field. `F` is an explicit argument of `boolMatrix`, which is
why the field comes first in `boolMatrix ℝ f`. `Type*` stands for a type in any universe, `@[ext]`
only registers a lemma for proving two problems equal, and `noncomputable` marks a definition
that Lean does not evaluate (it involves real numbers or a choice).

In `boolMatrix ℝ f`, the field is `ℝ`, so `(boolMatrix ℝ f).rank` is the real rank of the `0/1`
matrix, as in the paper. The library treats two-party problems in general, with a promise
(`domain`); `Problem.total f` is the problem with no promise, whose answer at `(x, y)` is
`f x y`. For it, `IsMonoRect (Problem.total f) b A B` says that `f x y = b` at every point of
`A × B` (`isMonoRect_total_iff` in this folder's
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)), including points of zero mass.

A `FinDist` is a probability law with real weights: nonnegative and summing to one. Zero weights
are allowed, as in the paper. A law can exist only on a nonempty type, since its weights sum to
one (`nonempty_of_finDist`). `eventMass` adds up the weights of the points in a set:
`S.indicator μ.prob ω` is `μ.prob ω` for `ω ∈ S` and `0` otherwise.

The rate is the paper's `r^{1/3} log⁷(2r)`. Lean's `Real.log` returns `0` at `0` and is defined on
negative numbers, but neither convention matters here: for `r ≥ 1` the argument `2r` is at least
`2`, and `rate r > 0` (`rate_pos`). The rank is `0` only for the all-zero matrix
(`rank_eq_zero_iff_all_false`), so the theorems' hypothesis `r ≥ 1` excludes nothing else.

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
is public, as in the paper. For example, this protocol on single bits lets Alice send her bit,
then Bob his, and outputs their AND (`example` introduces an unnamed declaration that Lean
checks):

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

`depth` is the length of the longest root-to-leaf path in the tree. The paper's cost is the
largest number of bits sent on any input. A path that no input follows still counts toward the
depth, so the depth is at least the number of bits sent on every input: `bitsSent_le_depth` in
[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) defines the number of bits sent on an
input and proves this. Lean's `D` is therefore at least the paper's, and an upper bound on Lean's
`D` implies the same bound on the paper's.

`detComplexity P` is the least `c` such that `P` has a protocol of depth at most `c`.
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
    let r := the real rank of the 0/1 matrix of f
    1 ≤ r →
      D(f) ≤ C · rate r ∧
      ∀ (μ : FinDist X) (ν : FinDist Y),
        ∃ A B b, A × B is b-monochromatic ∧ exp(−C · rate r) ≤ μ(A) · ν(B)
```

The rectangle lemma has the same rectangle clause, with a threshold `n ≥ n₀` and a rank bound
`n` in place of `r`. Check these points when reading one:

1. **The constant comes first.** `∃ C` stands before the types and the function, so one constant
   works for every matrix: it is the absolute constant of the paper's `O(·)`. (It comes after the
   universe levels; see *Universe levels* under Theorem 3.1.)
2. **The rank is the paper's.** It is the real rank of the `0/1` matrix, not of the `±1` matrix
   (the paper's proof uses the `±1` matrix internally; its statements use the `0/1` matrix).
3. **Every product law.** `μ` and `ν` are chosen after `f` and before the rectangle, so the
   rectangle may depend on the law, as in the paper. Zero weights are allowed.
4. **Monochromatic everywhere.** The rectangle is monochromatic at every point of `A × B`, not
   only on the points of positive mass. A rectangle of positive mass has `A` and `B` nonempty
   (`nonempty_of_mass_pos`).
5. **Real arithmetic.** `(detComplexity (Problem.total f) : ℝ)` converts the natural number
   `D(f)` to a real, and every bound is an inequality between real numbers.

## Theorems 1.1 and 3.1: the cube-root rank bound

**Paper.** Theorem 1.1 (informal): every finite total Boolean matrix of real rank `r ≥ 1` has
deterministic communication complexity `O(r^{1/3} log⁷(2r))`.
[Theorem 3.1](https://hexagonmath.org/pdf/2612.01226v1#page=6) (formal): let `M` be a finite
total Boolean matrix of real rank `r ≥ 1`. For an absolute constant `C > 0`, put
`f(r) := C r^{1/3} log⁷(2r)`. Then `D(M) ≤ f(r)`. (Here `f(r)` is the paper's notation for the
bound; elsewhere on this page `f` is the Boolean function.) For each product probability law `π₀` there
is a monochromatic rectangle of mass at least `exp(−f(r))` under `π₀`.

The statement is a named proposition
([Bounds/CubeRootRank/Interfaces.lean](../../CommunicationComplexity/Bounds/CubeRootRank/Interfaces.lean#L63)):

```lean
def MainBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
      [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
      let r := (boolMatrix ℝ f).rank
      1 ≤ r →
        (detComplexity (Problem.total f) : ℝ) ≤ C * rate r ∧
        ∀ (μ : FinDist X) (ν : FinDist Y),
          ∃ (A : Set X) (B : Set Y) (b : Bool),
            IsMonoRect (Problem.total f) b A B ∧
            Real.exp (-(C * rate r)) ≤ μ.eventMass A * ν.eventMass B
```

The theorem,
[Bounds/CubeRootRank/ProductRectangle.lean](../../CommunicationComplexity/Bounds/CubeRootRank/ProductRectangle.lean#L363):

```lean
theorem mainBound : MainBound.{u, v}
```

**Reading it.**
- `∃ C : ℝ, 0 < C ∧ ∀ (X : Type u) (Y : Type v) …`: one positive constant `C` for all finite
  nonempty `X`, `Y` and all `f`.
- `let r := (boolMatrix ℝ f).rank` names the real rank of the `0/1` matrix, and `1 ≤ r` is the
  paper's `r ≥ 1`; it excludes only the all-zero matrix (`rank_eq_zero_iff_all_false`).
- The first conclusion is `D(f) ≤ C r^{1/3} log⁷(2r)`: some protocol of depth at most
  `C · rate r` computes `f`.
- The second conclusion: for every product law, some rectangle `A × B` on which `f` takes the
  single value `b` has mass at least `exp(−C · rate r)`.
- Both conclusions use the same `C`, as in the paper's `f(r)`.
- `check_mainBound_unfolded` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
  restates the theorem with `MainBound` unfolded, as displayed above.

**Differences from the paper.**
- *Theorems 1.1 and 3.1 are one statement.* Theorem 1.1 is the first conclusion of Theorem 3.1,
  and `MainBound` states both.
- *The cost of a protocol.* Lean measures a protocol by the depth of its tree, the paper by the
  largest number of bits sent on an input. The depth is at least the paper's cost
  (`bitsSent_le_depth`), so Lean's bound implies the paper's.
- *Nonempty sets.* `[Nonempty X]` and `[Nonempty Y]` are the paper's assumption that `X` and `Y`
  are nonempty. They exclude nothing further: a matrix with no rows or no columns has rank `0`,
  so `1 ≤ r` already implies them (`nonempty_of_one_le_rank`).
- *Universe levels.* Lean sorts types into a hierarchy `Type 0, Type 1, …` of universes, and a
  statement cannot quantify over universe levels inside it. `mainBound : MainBound.{u, v}` holds
  at every pair of levels, but its constant is chosen after the levels, so the statement allows
  a different constant at each pair. For the finite sets of the paper, `Type` (level `0`)
  suffices, and there the statement gives one constant.
- *The value of `C`.* Neither the paper nor the statement gives a value. The constant is
  existential: the proof constructs one from the constants of the rectangle lemma below, but no
  statement records its value.

**Companion statement.** The paper derives Theorem 3.1 from Lemma 3.13: a rank-only bound
handles small rank, and repeated removal of large monochromatic rectangles gives the protocol.
The library proves this step
([Bounds/CubeRootRank/Reduction.lean](../../CommunicationComplexity/Bounds/CubeRootRank/Reduction.lean#L550)):

```lean
theorem mainBound_of_weightedRectBound (h : WeightedRectBound.{u, v}) : MainBound.{u, v}
```

`WeightedRectBound` is the rectangle lemma, shown next. `mainBound` itself is the combination
of this step with the rectangle lemma.

## Lemma 3.13: a monochromatic rectangle under every product law

**Paper.** [Lemma 3.13](https://hexagonmath.org/pdf/2612.01226v1#page=26): for any product law
on any finite total Boolean matrix of sufficiently large real rank `n` there is a monochromatic
rectangle of log inverse mass `O(n^{1/3} log⁷(2n))`.

The library states the lemma in a general form and in the prepared form in which the paper's
proof begins
([Interfaces.lean](../../CommunicationComplexity/Bounds/CubeRootRank/Interfaces.lean#L93),
[`HasWeightedMonoRect`](../../CommunicationComplexity/Bounds/CubeRootRank/Interfaces.lean#L47),
[`PreparedRectBound`](../../CommunicationComplexity/Bounds/CubeRootRank/Interfaces.lean#L113)):

```lean
def WeightedRectBound : Prop :=
  ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
      n₀ ≤ n → (boolMatrix ℝ f).rank ≤ n →
        ∀ (μ : FinDist X) (ν : FinDist Y),
          HasWeightedMonoRect f μ ν (Real.exp (-(C * rate n)))
```

```lean
def HasWeightedMonoRect {X : Type*} {Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (μ : FinDist X) (ν : FinDist Y) (m : ℝ) : Prop :=
  ∃ (A : Set X) (B : Set Y) (b : Bool),
    IsMonoRect (Problem.total f) b A B ∧ m ≤ μ.eventMass A * ν.eventMass B
```

```lean
def PreparedRectBound : Prop :=
  ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
      n₀ ≤ n → (boolMatrix ℝ f).rank ≤ n →
        Function.Injective f → Function.Injective (fun y x => f x y) →
          ∀ (μ : FinDist X) (ν : FinDist Y),
            (∀ x, 0 < μ.prob x) → (∀ y, 0 < ν.prob y) →
              HasWeightedMonoRect f μ ν (Real.exp (-(C * rate n)))
```

The theorems,
[ProductRectangle.lean](../../CommunicationComplexity/Bounds/CubeRootRank/ProductRectangle.lean#L250)
and [Reduction.lean](../../CommunicationComplexity/Bounds/CubeRootRank/Reduction.lean#L347):

```lean
theorem preparedRectBound : PreparedRectBound.{u, v}
```

```lean
theorem weightedRectBound_of_preparedRectBound (h : PreparedRectBound.{u, v}) :
    WeightedRectBound.{u, v}
```

**Reading it.**
- `∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ … n₀ ≤ n →`: a constant and a threshold, both chosen before the
  matrix. "Sufficiently large" is `n ≥ n₀`.
- `(boolMatrix ℝ f).rank ≤ n`: the rank is at most `n`, and the bound is stated in terms of `n`.
- `∀ (μ : FinDist X) (ν : FinDist Y)`: every product law.
- `HasWeightedMonoRect f μ ν (Real.exp (-(C * rate n)))`: a monochromatic rectangle of mass at
  least `exp(−C n^{1/3} log⁷(2n))`, that is, of log inverse mass at most
  `C n^{1/3} log⁷(2n)`.
- `PreparedRectBound` adds two hypotheses on `f` and two on the law, one for each marginal. `Function.Injective f`
  says that distinct `x` give distinct rows `f x`, and `Function.Injective (fun y x => f x y)`
  says the same of columns. `0 < μ.prob x` and `0 < ν.prob y` say that both marginals have full
  support. This is where the paper's proof starts: "Restrict `M` to the positive supports of
  the given product law and identify identical rows and columns". `preparedRectBound` proves
  the lemma in this form.
- `weightedRectBound_of_preparedRectBound` carries out that first step: the prepared form
  implies the general form. Together they prove `WeightedRectBound` (`weightedRectBound_holds`
  in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)), and `weightedRectBound_unfolded`
  restates it with every definition unfolded.

**Differences from the paper.**
- *Rank at most `n`.* The paper states the lemma for a matrix of rank `n`; Lean allows rank at
  most `n`, with the bound in terms of `n`. This is stronger: taking `n` to be the rank gives the
  paper's form (`lemma313_paper_form`).
- *Explicit constants.* The proof of
  [`preparedRectBound`](../../CommunicationComplexity/Bounds/CubeRootRank/ProductRectangle.lean#L250)
  begins with `refine ⟨10 ^ 18, 2 ^ 130, …⟩`, and the proof of `weightedRectBound_of_preparedRectBound` passes the same `C` and `n₀` on. So
  the lemma is proved with `C = 10^18` and `n₀ = 2^130`. The statements themselves only assert
  that some `C` and `n₀` exist, as the paper's `O(·)` and "sufficiently large" do. These values
  are far from optimal. Every matrix of rank at most `n` has, under every product law, a
  monochromatic rectangle of mass at least `2^{-(n+1)}` (`elementary_rect`, the library's
  `hasWeightedMonoRect_of_rank`), and `exp(−10^18 · rate n)` is smaller than that until `n` is
  about `2^163`: at `n = 2^130`, `10^18 · rate n ≈ 5.6 · 10^44` while `(n + 1) log 2 ≈ 9.4 · 10^38`.
  Like the paper's lemma, the statement is asymptotic. The constant of `mainBound`, built from
  these, is larger still.
- *Universe levels.* As in Theorem 3.1, `C` and `n₀` are chosen after the universe levels.
- *Empty types.* `WeightedRectBound` has no nonemptiness hypotheses. None is needed: a law on an
  empty type does not exist (`nonempty_of_finDist`), so the statement says nothing there.

## Other results of the paper in the library

The library also proves Lean counterparts of the paper's other lemmas, which this page does not
compare clause by clause (all in `Bounds/CubeRootRank/`):

- Lemma 2.1, relative entropy and information: Parts (b), (c) and the identity
  `I(Y; Z) = H(Y) − H(Y | Z)` of Part (d) as `klSum_prod_chain`, `klSum_prod_eq` and
  `mutualInfo_eq_entropy_sub` (`InformationIdentities.lean`); the nonnegativity in Part (a) as
  `Terminal.klSum_nonneg` (`JointObservation.lean`), for laws `ρ`, `π` with `supp ρ ⊆ supp π`
  (otherwise the paper's divergence is `+∞`, while `klSum` is a real number that can be
  negative); Part (e) as `mutualInfo_fiberCompose`
  (`ObservationCompose.lean`); and Part (f) when `B` is a function of `Y` as
  `mutualInfo_signObs_le` (`SignRefinement.lean`). These use natural logarithms;
  `mutualInfo_law_eq` relates them to the library's mutual information in bits.
- Lemma 3.2, a regular marginal law: `exists_isRegularMarginal` (`RegularMarginal.lean`), with
  Part (d) in a different form (see below).
- Definition 3.3 and Lemma 3.4, singular coordinates and the mixed identity:
  `exists_singularCoords_rank` (`SingularRank.lean`), with exactly `rank S` coordinates, and
  `SingularCoords.mixed_identity` (`SingularCoordinates.lean`). Every system of singular
  coordinates has `rank S` coordinates (`SingularCoords.eq_rank`); the main theorem uses only
  `r ≤ rank S` (`SingularCoords.le_rank`).
- Lemma 3.5, simultaneous tensor estimates: `exists_goodAnchors` (`AnchorEstimate.lean`).
- Lemma 3.6, simultaneous conditional-variance bounds: `condVar_binCoupling_le`
  (`Prediction.lean`) and `mutualInfo_dyadic_le` (`PredictionInformation.lean`).
- Lemma 3.7, recursive prediction at one anchor: `recursivePrediction`
  (`RecursivePrediction.lean`).
- Definition 3.8, Gaussian interpolation maps: `IsGaussFeat`, `featSpan` and `IsMinNormInterp`
  (`GaussianFock.lean`) state the definition in the Hilbert direct sum of the tensor powers of
  `ℝ^d`, and `exists_isGaussFeat` and `IsGaussFeat.inner_eq` give the feature map and its
  Gaussian kernel. The rest of the library works with a finite realization, the matrices
  `interp` (`GaussianGram.lean`) on `ℝ^X`. The paper's `J_{i,a}` is `interp` followed by a linear
  isometry of `ℝ^X` into the Hilbert space (`IsMinNormInterp.eq_interpH`), so
  `⟨J v, J w⟩ = (interp v) · (interp w)` (`IsMinNormInterp.inner_eq`).
- Lemma 3.9, comparison of two interpolation maps: Part (a) as `isMinNormInterp_interpH` and
  `IsMinNormInterp.eq_interpH`; Part (b) as `interpH_anchor_bounds` (`GaussianFock.lean`), from
  `interp_anchor_bounds` (`Interpolation.lean`); Part (c) as `interp_factor`
  (`GaussianGram.lean`), in the finite realization only (see below); Part (d) as
  `norm_sq_interpH_antitone` (`GaussianFock.lean`), from `interp_gram_antitone`
  (`GaussianGram.lean`).
- Lemma 3.10, a scale with overlapping row projections: `scaleProj_overlap_ge`
  (`OverlapScale.lean`).
- Lemma 3.11, from local predictions to a rectangle: `exists_transport_rectangle`
  (`TransportRectangle.lean`).
- Lemma 3.12, expansion by number of branchings: `gramExpansion` (`GramExpansion.lean`).

The verification file checks that each of these names exists. The library's list of results,
[docs/RESULTS.md](../../docs/RESULTS.md), states each with its hypotheses and records where the
Lean statement or proof departs from the paper's.

## What is not formalized

Theorems 1.1 and 3.1 and Lemma 3.13 are formalized in full. These parts of intermediate
statements are not:

- **Lemma 2.1(a) and (f).** The second half of Part (a), that relative entropy cannot increase
  under a map of the sample space (data processing), is not formalized. Part (f) is formalized
  only when the two-valued `B` is a function of `Y` (`mutualInfo_signObs_le`), the only case
  the paper uses. The paper uses data processing in the proofs of Lemmas 3.6 and 3.11; the Lean
  proofs argue without it.

- **Lemma 3.2(d)** bounds `tr[(E_ρ[e e^*] − 2I)_+] ≲ V · KL(ρ ‖ λ)`, where `A_+` is the positive
  part of a symmetric matrix. The library proves
  `tr[Π (E_ρ[e e^*] − 2I)] ≤ 10 V · KL(ρ ‖ λ)` for every symmetric matrix `Π` with
  `0 ⪯ Π ⪯ I` (the field `trace_le` of `IsRegularMarginal`). Since `tr[A_+]` is the largest
  value of `tr[Π A]` over such `Π`, the two forms are equivalent, but the library does not prove
  this equivalence. Neither the paper's proof of Lemma 3.13 nor the Lean proof of the main
  theorem uses Part (d): both use Parts (a)–(c) only.
- **Lemma 3.9(c)** factors `J_{i,a}` through the Hilbert tensor product `H_{b'} ⊗ H_{a−b'}`,
  with isometries `V_x` and contractions `A_i`. The library proves the factorization only in the
  finite realization, through `ℝ^(X × (X × X ⊕ X))` with co-isometries `A_i`
  (`interp_factor`). The paper uses Part (c) to prove Part (d) and in the proof of Lemma 3.10;
  the Lean proofs use the finite factorization, and Part (d) is also proved for the paper's maps
  (`norm_sq_interpH_antitone`).

Some claims made inside the paper's proofs are not formalized because the Lean proofs take
another route, among them the identification of a determinant with the product `det₊` of
positive eigenvalues in the proof of Lemma 3.2, the uniqueness of a determinant-maximizing
second moment there, and the invariance of a rank under a change of factorization in the
potential used by Lemmas 3.10 and 3.11. [docs/RESULTS.md](../../docs/RESULTS.md) lists these with the other differences.

The paper's proofs also rely on standard facts (for example, about relative entropy and positive
semidefinite matrices). The Lean proofs assume none of them: the axiom checks below show that
the proofs use nothing beyond Lean's standard axioms.

## Check it yourself

You do not need to trust this page. [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)
restates each Lean theorem shown above word for word, as `check_…`, and proves it by citing the
library: if the file compiles, the library proves exactly these statements. It also restates the
two targets with their definitions unfolded (`check_mainBound_unfolded`,
`check_preparedRectBound_unfolded`) and proves the small facts this page cites:
`isMonoRect_total_iff`, `nonempty_of_finDist`, `rate_pos`, `rank_eq_zero_iff_all_false`,
`nonempty_of_mass_pos`, `bitsSent_le_depth`, `and_protocol_example`, `nonempty_of_one_le_rank`,
`weightedRectBound_holds`, `weightedRectBound_unfolded`, `lemma313_paper_form` and
`elementary_rect`.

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
lake build CommunicationComplexity.Bounds.CubeRootRank.ProductRectangle \
  CommunicationComplexity.Bounds.CubeRootRank.SingularRank \
  CommunicationComplexity.Bounds.CubeRootRank.InformationIdentities \
  CommunicationComplexity.Bounds.CubeRootRank.GaussianFock
lake env lean papers/SZ26/VerifyHeadlineTheorems.lean
```

The last command should finish with no output.
