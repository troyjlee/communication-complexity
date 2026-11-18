# Corruption and randomized Disjointness: formalization plan

Implement the ordinary corruption lower bound for the existing randomized
protocol model, then prove Razborov's rectangle lemma and use it to obtain
`R_{1/3}(DISJ_n) = Ω(n)`. The lower bound will hold for public coins and hence
also for private coins. The existing deterministic upper bound supplies the
matching `O(n)` bound.

**Status (2026-11-05): completed.** Every stage is implemented and audited, one
`lean-loop` per stage. The final theorem is
`Examples.disjointness_publicCoin_linear` in
`Examples/RandomizedDisjointness.lean`. It imports the witness
`Disjointness.corruptionBound_hardDist` and Razborov's lemma
`Disjointness.razborov` from `Disjointness/Corruption.lean`. Their inputs are
`Disjointness/Sampling.lean`, `Disjointness/Distribution.lean`,
`Probability/SubsetEntropy.lean`, `Bounds/Corruption.lean` and
`Probability/Events.lean`. No step assumes Razborov's lemma.

The sampling identities are implemented as normalized finite sums over
partitions with directly counted constant fibers, not as `FinDist` laws. The
statements are those of §4.

The rest of this document is the plan as written before implementation. The
repository and mathlib APIs below were inspected on 2026-11-05; the rational
constants and amplification step were also checked in Lean against the
existing library.

## 1. Final statements and conventions

The main theorem should live in `CommunicationComplexity.Examples` and have
this statement, using the existing definition of `disjointness`:

```lean
theorem disjointness_publicCoin_linear :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ c : ℕ,
      HasPublicCoinProtocol (disjointness n) (1 / 3) c →
        a * (n : ℝ) ≤ (c : ℝ)
```

Also export the analogous private-coin statement and
`HasPublicCoinProtocol (disjointness n) (1 / 3) (n + 1)`.
An explicit quantified lower bound fits the repository's conventions and
does not require introducing a minimum randomized-complexity function.

The application must expose its corruption witness as well as its protocol
lower bound: for a fixed positive rectangle-error parameter, a balanced input
distribution makes every nearly `true` rectangle exponentially small.
`true` means **disjoint**, as in `Examples/Disjointness.lean`.

Use `FinDist`, real probabilities, base-two logarithms, and the current
public-output, worst-case-depth protocol model. Rectangles remain products
`A ×ˢ B`; for promise problems the input distribution must be supported on
`P.domain`. Intersecting a rectangle with a promise does not make a new
rectangle.

## 2. Existing foundations to reuse

| Existing module/API | Role |
| --- | --- |
| `Probability/Finite.lean`: `FinDist.uniform`, `law`, `sum_law_mul` | Finite distributions, sampling laws, changes of variables |
| `Protocol/Transcript.lean`: rectangular transcript fibers, `card_paths_le` | Mathematical leaf-partition interpretation |
| `Bounds/Discrepancy.lean`: `abs_corr_le` | Template for a weighted protocol-tree induction |
| `Randomized/Basic.lean`: `HasPublicCoinProtocol.hasDistributional` | Fix the public seed under the hard distribution |
| `Randomized/Basic.lean`: `.of_reduction`, private-to-public simulation | Padding and private-coin corollary |
| `Randomized/Amplification.lean`: `HasPublicCoinProtocol.amplify` | Reduce error `1/3` to a smaller fixed constant |
| `Probability/Entropy.lean`, `Subadditivity.lean`, `Uniform.lean` | Uniform-family entropy and entropy subadditivity |
| `Examples/Disjointness.lean` | Existing input type, output convention, deterministic upper bound |

Only the coin-fixing direction of Yao is needed. The general corruption
module should import neither entropy nor the Disjointness development.

## 3. General corruption theorem

### Finite event probabilities

Add `Probability/Events.lean`, built on `Probability/Finite.lean`, with:

* `FinDist.eventMass (μ : FinDist Ω) (S : Set Ω) : ℝ`, defined by a finite
  indicator sum;
* nonnegativity, normalization, monotonicity, complement, disjoint union,
  finite disjoint sums, and `eventMass_law`;
* uniform event mass as a cardinality ratio;
* `FinDist.mix` with explicit nonnegative weights summing to one, and the
  corresponding event-mass formula.

Use classical decidability internally so public statements can use sets.
Add only the averaging/fiber lemmas actually required by the sampling proof.

### Predicate and textbook measure

In `Bounds/Corruption.lean`, define the following predicate. Here `M` is a
probability upper bound, not a number of communication bits.

```lean
def CorruptionBound (P : Problem X Y) (ν : FinDist (X × Y))
    (b : Bool) (δ M : ℝ) : Prop :=
  ∀ (A : Set X) (B : Set Y),
    ν.eventMass ((A ×ˢ B) ∩ {p | P.value p.1 p.2 ≠ b}) ≤
        δ * ν.eventMass (A ×ˢ B) →
      ν.eventMass (A ×ˢ B) ≤ M
```

Assume `[Fintype X] [Fintype Y]`. The empty rectangle implies `0 ≤ M`.
The predicate is the convenient proof interface, following `DiscBound`.
Also define `maxAlmostMonoMass` by a finite maximum over pairs of finsets
and prove that `CorruptionBound ... M` is equivalent to
`maxAlmostMonoMass ... ≤ M`. The empty rectangle ensures this maximum exists.
This recovers the book's `δ-mono_ν(f)` exactly.

The primary distributional and public-coin theorems should conclude

\[
  \nu(f=b)-\varepsilon-\varepsilon/\delta
  \;\le\; 2^c M. \tag{1}
\]

Hypotheses are a cost-`c`, error-`ε` protocol, `0 ≤ ε`, `0 < δ`,
`CorruptionBound P ν b δ M`, and, for the public-coin version, support on
`P.domain`. The distributional protocol predicate already includes support.
The inequality holds for every positive `δ`; the useful parameter choices
make its left side positive.

**Source correction.** Theorem 4.12 in the
[Lee–Shraibman book](https://doi.org/10.1561/0400000040), §4.5 (preprint version, printed
pp. 60–61),
has a missing logarithm in its displayed communication lower bound and
uses the wrong error parameter in the denominator. Its proof gives (1),
with `M = δ-mono_ν(f)`. When `q = ν(f=b)-ε-ε/δ > 0` and `M > 0`, derive
the logarithmic corollary `log₂(q/M) ≤ c`.

### Proof implementation

For a rectangle `R`, put

\[
  W(R)=\nu(R)-\nu(R\cap\{f\ne b\})/\delta.
\]

The corruption hypothesis implies `W(R) ≤ M`: a nearly monochromatic
rectangle has mass at most `M`, while any other rectangle has `W(R) < 0`.
Prove by protocol-tree induction that the sum of these weights over the
inputs on which a protocol outputs `b` is at most `2^depth · M`.
Generalize the induction over the current row and column sets, as
`abs_corr_le` does. A node splits one side of the rectangle, a `b` leaf uses
`W(R) ≤ M`, and another leaf contributes zero.

An error-`ε` protocol accepts mass at least `ν(f=b)-ε`, and the wrong
accepted mass is at most `ε`. This proves (1). Apply existing coin fixing
to obtain the public-coin theorem. This implements the book's leaf argument
without first building a separate API for collections of transcript fibers.

## 4. The Disjointness distribution and rectangle lemma

For `k ≥ 1`, set `n = 4k-1`. On pairs of subsets of `Fin n`, define

\[
  S_j=\{(x,y):|x|=|y|=k,\ |x\cap y|=j\},\qquad j\in\{0,1\}.
\]

Let `μ₀` and `μ₁` be uniform on `S₀` and `S₁`, and put
`ν = (μ₀+μ₁)/2`. Prove the supports are nonempty before constructing the
uniform distributions. Keep `0 < k` explicit in specialized definitions;
the eventual threshold will be at least one. Then

\[
  \nu(\mathrm{DISJ}=\mathrm{true})=1/2,
  \quad \nu(R\cap\{\mathrm{DISJ}=\mathrm{false}\})=\mu_1(R)/2.
\]

The central combinatorial target is a concrete constant-factor version of
Razborov's lemma:

\[
  \exists\kappa>0\ \exists k_0\ge1\ \forall k\ge k_0\ \forall R,
  \qquad \mu_1(R)\ge \frac1{18}\mu_0(R)-2^{-\kappa k}. \tag{2}
\]

`R` ranges over all rectangles, including empty rectangles and rectangles
containing inputs outside `S₀ ∪ S₁`. The measures ignore those other inputs.
The constants in (2) are the targets derived below, not a claim about the
exact constants used in Razborov's original paper.

The reference theorem is
[Razborov, *On the distributional complexity of disjointness* (1992)](https://people.cs.uchicago.edu/~razborov/files/dis.pdf).
For a partition-and-entropy proof and a stronger quantitative version, see
[Braun–Fiorini–Pokutta–Steurer, §3.1, Lemma 4](https://bayesianestimation.org/paper/approxlp.pdf).
The fixed-constant argument below only needs an entropy gap at `1/4`.

### Sampling identities

Define a finite type of ordered partitions `(T₁,T₂,{i})` of `Fin (4k-1)`,
with `|T₁|=|T₂|=2k-1`. Use a subtype of a finite product to obtain its
finite structure. For a row family `A`, let `p₀` be its density among
`k`-subsets of `T₁`, and let `p₁` be its density among sets consisting of
`i` and a `(k-1)`-subset of `T₁`. Define `q₀,q₁` for the column family
`B` and `T₂`.

Under the uniform partition law, prove

\[
  E[p_0q_0]=E[p_1q_0]=E[p_0q_1]=\mu_0(A\times B),
  \qquad E[p_1q_1]=\mu_1(A\times B). \tag{3}
\]

Implement these as equalities of finite sampling laws, followed by
`sum_law_mul`. Conditional subset choices have constant-size fibers, so
uniform sampling can be represented on a finite type of full experiments.
For a fixed eligible output pair, the numbers of compatible partitions are:

| Inclusion mode for `i` | Number of compatible partitions |
| --- | --- |
| Neither set | `(2k-1) * choose (2k-2) (k-1)` |
| First set only, or second set only | `k * choose (2k-1) k` |
| Both sets | `choose (2k) k` |

These counts are independent of the particular output pair and give the
required uniform laws. Subset-choice denominators are also constant;
`choose (2k-1) k = choose (2k-1) (k-1)`.

Separately prove the finite averaging identity obtained by first fixing
`T₂`, then taking `i` uniformly in its complement `U`, which has size
`2k`; `T₁ = U \ {i}`. Use explicit fiber equivalences and finite sums,
so no general conditional-probability framework is needed. Prove the
symmetric version with `T₁` fixed.

### Entropy of a dense family of fixed-size subsets

Add a reusable lemma in `Probability/SubsetEntropy.lean`. Let `F` be a
nonempty family of `k`-subsets of a `2k`-element universe, of density `p`.
For a uniformly chosen member of `F`, let `r_i` be the inclusion probability
of coordinate `i`. Write

\[
  h(t)=\operatorname{Real.binEntropy}(t)/\log 2,
  \qquad g=1-h(1/4)>0.
\]

The existing uniform-entropy and subadditivity theorems give

\[
  \log_2|F|\le\sum_i h(r_i).
\]

Use mathlib's `binEntropy_strictMonoOn`, `binEntropy_le_log_two`, and
`binEntropy_lt_log_two`, with the conversion from natural-log entropy to
bits. If `J = {i : r_i < 1/4}`, then

\[
  g|J|\le 2k-\log_2|F|
       \le \log_2(2k+1)-\log_2 p. \tag{4}
\]

The last inequality uses
`choose (2k) k ≥ 2^(2k)/(2k+1)`, obtained from
`Nat.sum_range_choose` and `Nat.choose_le_middle`.
Represent a uniformly chosen member of `F` on the subtype of members, and
encode it by its membership bits; prove that encoding injective before
applying the existing entropy theorems.

Choose `κ = g/8`. Using `log x = o(x)`, choose `k₀ ≥ 1` so that
`log₂(2k+1) ≤ κk` for all `k ≥ k₀`. Mathlib already has
`Real.isLittleO_log_rpow_atTop`. Thus, if `p ≥ τ := 2^(-κk)`, (4) implies
`|J| ≤ k/4`, so at most `1/8` of the coordinates have `r_i < 1/4`.
All uses of logarithms require and retain the nonempty-family and
positive-density hypotheses.

### Weighted exceptional partitions

Fix `T₂` and let `p` be the row-family density among `k`-subsets of
`U = T₂ᶜ`. For uniform `i ∈ U`, establish

\[
  p_1=2p r_i,\quad p_0=2p(1-r_i),\quad E_i[p_0]=p.
\]

If `p ≥ τ`, the entropy lemma shows that `p₁ < p₀/3` holds for at most
`1/8` of the choices of `i`. Since `p₀ ≤ 2p` and `q₀` is constant when
`T₂` is fixed, this gives the weighted estimate

\[
 E[p_0q_0\,\mathbf1_{p_1<p_0/3}]
 \le \tfrac14\mu_0(R)+2\tau.
\]

Here `2τ` covers the partitions with `p < τ`. The symmetric column estimate
has the same bound. Bounding the unweighted probability of exceptional
partitions would not suffice: the weight `p₀q₀` must stay in these estimates.

Outside their union, `p₁q₁ ≥ p₀q₀/9`. Consequently (3) yields

\[
 \mu_1(R)\ge\tfrac19(\tfrac12\mu_0(R)-4\tau)
             \ge\tfrac1{18}\mu_0(R)-\tau,
\]

which proves (2). This is the main new proof obligation in the project.

## 5. From the rectangle lemma to Ω(n)

Take `δ = 1/38`. If `R` is `δ`-monochromatic toward `true` under `ν`,
then, writing `x=μ₀(R)` and `y=μ₁(R)`,

\[
  y/2\le\tfrac1{38}(x+y)/2,
  \qquad y\ge x/18-\tau.
\]

These imply `(x+y)/2 ≤ 18τ`. Therefore export

\[
 \operatorname{CorruptionBound}
 (\mathrm{DISJ}_{4k-1},\nu,\mathrm{true},1/38,18\cdot2^{-\kappa k}).
 \tag{5}
\]

With protocol error `ε = 1/156`, (1) and (5) give

\[
 \frac14
 =\frac12-\frac1{156}-\frac{1/156}{1/38}
 \le 18\cdot2^{c-\kappa k}.
\]

Hence `c ≥ κk-log₂72 ≥ κk-7`. Keep the exponential inequality as an
exported theorem too; it avoids logarithmic side conditions for callers.
Use `Real.rpow` for the real exponent and ordinary natural powers for
protocol cost, with explicit conversion lemmas at this boundary.

For a protocol with error `1/3`, existing majority amplification with
`t = 40` gives error at most

\[
  \tfrac23(\tfrac89)^{40}\le\tfrac1{156}
\]

and communication at most `81c`. This constant calculation has been checked
with `norm_num` using the actual `.amplify` and `.mono` APIs. Thus

\[
  81c\ge\kappa k-7. \tag{6}
\]

For arbitrary sufficiently large `n`, take `k = (n+1)/4` using natural
division. Then `4k-1 ≤ n` and `k ≥ n/8` once `n ≥ 8`. Define a local
reduction from `disjointness (4k-1)` to `disjointness n` by mapping both
finsets along `Fin.castLE`; prove that this preserves disjointness. Apply
`HasPublicCoinProtocol.of_reduction` and then (6). Increase `n₀` so that
`k ≥ k₀` and `κk ≥ 14`. One permissible final constant is

\[
  a=\kappa/1296>0,
  \qquad c\ge\frac{\kappa k}{162}\ge a n.
\]

Private coins follow by the existing simulation. The upper bound follows
from `disjointness_detComplexity_le`, `hasProtocol_detComplexity`, cost
monotonicity, and `HasProtocol.hasPublicCoin`.

If a corruption witness for every sufficiently large `n` is desired as an
additional interface, push `ν` forward along the same pair of local
embeddings. A rectangle pulls back to a rectangle, so (5) transfers via
`eventMass_law`.

## 6. Implementation milestones

All paths below are under `CommunicationComplexity/`, except the checks.

| Stage | Files | Completion criterion |
| --- | --- | --- |
| 1. General theorem | `Probability/Events.lean`, `Bounds/Corruption.lean` | Event/mix API; predicate and finite-maximum bridge; distributional, public-coin, and logarithmic bounds fully proved |
| 2. Hard distribution and sampling | `Disjointness/Distribution.lean`, `Disjointness/Sampling.lean` | Nonempty supports, balanced mixture, all four identities (3), and both iterated-averaging identities |
| 3. Dense-family estimate | `Probability/SubsetEntropy.lean` | Binary-entropy bridge, central-binomial estimate, (4), and a uniform threshold `κ > 0`, `k₀ ≥ 1` |
| 4. Razborov's lemma | `Disjointness/Corruption.lean` | Weighted exceptional-set bounds, (2), and ordinary corruption witness (5), with no unproved combinatorial hypotheses |
| 5. Randomized Disjointness | `Examples/RandomizedDisjointness.lean` | Small-error bound, 81-fold amplification, padding, quantified public/private `Ω(n)` statements, and public-coin `O(n)` upper bound |
| 6. Integration | Root imports, `CommunicationComplexityChecks/Corruption.lean`, README, conventions, reuse audit | Build, theorem-assumption audit, documented public API and completed status |

Stage 3 is mathematically independent of Stage 2. Stage 4 joins them.
Keep sampling identities separate from the entropy estimates so the difficult
weighted argument is expressed using a small algebraic interface.

The first implementation session should finish Stage 1. Next establish the
fixed-`T₂` averaging identity and the dense-family entropy estimate early:
these resolve the main representation risks before filling in the entire
application. Completed stages should contain only fully proved declarations.

## 7. Validation and completion gates

* Run `lake build --wfail` for each completed stage.
* Add meaningful interface checks for `b = false`, zero-mass rectangles,
  and distributions supported on a proper promise. These guard against
  silently proving only a total-function or accepting-output special case.
* Check the sampling identities on the smallest admissible slice, `k = 1`,
  using exact finite calculations; this tests the distinguished-coordinate
  convention. Entropy thresholds apply only to sufficiently large `k`.
* Keep the rational corruption conversion and 81-fold amplification as
  small checked examples. No floating-point estimate is needed.
* Audit the central general theorem, Razborov lemma, witness (5), and final
  public/private lower bounds with `#print axioms`. Only `propext`,
  `Classical.choice`, and `Quot.sound` are permitted by repository conventions.
* Add no `sorry`, `admit`, project axiom, or `native_decide`. In particular,
  the final theorem must not retain Razborov's lemma as an assumption.

The work is complete when the final quantified lower bound imports the
proved corruption witness, that witness imports the proved rectangle lemma,
and the entire chain passes the kernel and axiom checks.
