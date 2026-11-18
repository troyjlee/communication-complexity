# The square-root-rank upper bound: proof comparison and Lean plan

**Status (2026-11-05): completed.** `exists_hasProtocol_sqrt_rank` in
`Bounds/SqrtRankMain.lean` proves the §2 target with the explicit constant `C = 2881`, with no
hypotheses, from the pinned stage statements of `Bounds/SqrtRankInterfaces.lean`. Stage 1 fixed
the interfaces; Stages 2, 3, 4 and 6 and the conditional parts of Stages 5 and 7 were written in
parallel against those pins, each audited in its own `lean-loop`, and Stage 7 discharges every
pin. Departures from the route below: Stage 4 uses an unbalanced factorization (an orthonormal
basis of the span of the reweighted rows) instead of the balanced singular-value factorization,
and proves the averaging bounds (5) termwise; Stage 2 maximizes `μ(S)^(t+1)/μ(S∩E)^t` over the
eligible rectangles instead of `μ(S)/β(S)^t`; the protocol recurrence has explicit constants
(`2q(k) + 2⌈log₂(k+1)⌉ + 16` per phase) and compresses at every phase. The rest of this document
is the plan as written before implementation.

The target is Lovett's deterministic upper bound

\[
  D(f)=O(\sqrt r\,\log r),
\]

where `r` is the real rank of the **sign matrix** of a total Boolean
function. Preserve the single logarithm in this target.

**Selected route:** use Shraibman's elementary rebalancing step, retain its
dependence on the mass of the chosen rectangle, and amplify by maximizing a
potential over finitely many rectangles. Follow this with the shared
low-rank cleanup lemma and a precise version of Lovett's rank-sensitive
Nisan-Wigderson construction. This is a refinement of the supplied arguments,
not a verbatim formalization of either paper.

Both papers import the rank-discrepancy inequality. Proving that inequality
is a separate, substantial part of this plan; it is not already in the
repository. A weighted factorization and Gaussian rounding proof is specified
below so the final result has no unproved analytic prerequisite.

This is an implementation plan. The new main theorems are not implemented.
The repository and pinned mathlib were inspected on 2026-11-05. The scalar
inequalities for the potential argument and the integer rank-drop arithmetic
were checked in Lean in a temporary file.

## 1. Comparison of the supplied proofs

References are to the arXiv versions of
[Lovett, *Communication is bounded by root of rank*](https://arxiv.org/abs/1306.1877v2)
(J. ACM 63(1), 2016) and
[Shraibman, *The Corruption Bound, Log-Rank, and Communication Complexity*](https://arxiv.org/abs/1409.4035v2)
(Inf. Process. Lett. 141, 2019).

| Route | Main additional machinery | Bound obtained |
| --- | --- | --- |
| Lovett, Section 3 as written | Minimax for a game between rectangles and balanced distributions, a distribution on rectangles, independent intersections, and a quantitative power estimate | Large almost-monochromatic rectangles with exponent `O(δ⁻¹ log(1/ε))`; with the rank-sensitive protocol theorem, the target `O(√r log r)` |
| Shraibman, Sections 3 and 5 as written | Rebalance the two signs, extract one biased rectangle, and iterate a multiplicative density reduction | Theorem 8 gives `hmono₁/₂ = O(d log d)`, where `d = 1/δ`. Composing Theorems 4 and 8 gives `O(d log d log² r)`, hence `O(√r log³ r)` using `d = O(√r)` |
| Shraibman plus Lovett's stronger protocol conversion | Same elementary rectangle argument, with the rank-dependent size bound used at each phase | Removes one of those logarithms, giving `O(√r log² r)` |
| Selected refinement | Shraibman's one-step calculation plus a finite maximum and an elementary natural-power inequality | Recovers the sharp rectangle exponent and then `O(√r log r)` |

The extra logarithm in the elementary rectangle proof comes from bounding
the retained mass and the improvement in density separately. Keeping their
relationship gives the stronger amplification lemma in Section 4 below.

The repository has a proof of Yao's principle, but its public theorem is
specific to protocol error vectors. Lovett's rectangle game would require a
generic finite minimax lemma or an adaptation of the separation argument.
The selected route needs neither that extension nor a distribution over
rectangles. The existing minimax proof remains a useful fallback reference,
not a prerequisite.

## 2. Target statement and existing conventions

Add a sign encoding compatible with the existing `sgn`:

```lean
def signMatrix (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if f x y then 1 else -1
```

This is the ordinary rank of this particular matrix, not the separate
complexity measure called sign-rank. The existing `boolMatrix ℝ f` uses
entries `0,1`, so its rank must not silently be substituted.

An all-ranks statement can use harmless shifts to include empty matrices
and rank one:

```lean
theorem exists_hasProtocol_sqrt_rank :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
      let r := (signMatrix f).rank
      ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
        (c : ℝ) ≤ C * Real.sqrt ((r : ℝ) + 1) *
          Real.logb 2 ((r : ℝ) + 2)
```

Derive the `detComplexity` version and a wrapper for arbitrary finite input
types. The constant is universal, independent of the matrix dimensions and
the function. For `r ≥ 2`, also state the unshifted `C' * sqrt r * log₂ r`
bound. Empty input spaces have cost zero; a rank-one sign matrix can be
nonconstant, so `sqrt r * log₂ r` cannot be the all-ranks statement.

Prove the encoding bridges

\[
 A=2B-J,\quad B=(A+J)/2,\qquad
 \operatorname{rank}(A)\le\operatorname{rank}(B)+1,
 \quad\operatorname{rank}(B)\le\operatorname{rank}(A)+1.
\]

They provide a corollary in terms of the existing `0,1` rank. Shraibman's
choice of which Boolean value maps to `+1` differs by a global negation;
this changes neither rank nor deterministic communication.

Keep protocol costs as natural numbers and prove the existence predicate
before the minimum-cost corollary. This is a theorem about total functions.
Rectangular restrictions can use promised problems internally when composing
protocols, but their matrices are actual submatrices.

## 3. Reuse audit and missing interfaces

| Available | Use |
| --- | --- |
| `Bounds/Rank.lean` | Rank subadditivity, constant-matrix rank, existing `0,1` encoding |
| `Bounds/Discrepancy.lean` | `sgn`, `rectBias`, and the rectangle-bias convention |
| `Probability/Finite.lean` | `FinDist`, finite laws and sums |
| `Probability/Events.lean` | `eventMass`, uniform cardinality ratios, mixtures, additivity and `eventMass_law` |
| `Bounds/Corruption.lean` | Existing `maxAlmostMonoMass` interface for optional restatements of the rectangle guarantee |
| `Protocol/Deterministic.lean` | `HasProtocol`, local reductions, encodings and `detComplexity` |
| `Protocol/Compose.lean` | `bind`, `depth_bind_le`, transmission of finite indices |
| `Rectangle/Basic.lean` | Rectangles, pullbacks and monochromaticity |
| mathlib `LinearAlgebra/Matrix/Rank` | Submatrix rank, transpose, rank as dimension of a span |
| mathlib `Analysis/InnerProductSpace/SingularValues` | Singular values, positivity and support cardinality equal to rank |
| mathlib `Probability/Distributions/Gaussian/Multivariate` | Standard Gaussian and invariance under linear isometries |

The event-mass and mixture API from `CORRUPTION_DISJOINTNESS_PLAN.md` landed
in the workspace during this audit. Reuse the now-existing
`Probability/Events.lean` and add conditioning on an event of positive mass,
with its event-mass formula. The generic corruption lower bound has also
landed, although neither that theorem nor the Disjointness application is a
prerequisite for this project.

The following are new work: a discrepancy **lower** bound quantified over
distributions; amplification; low-rank cleanup; weighted spectral
factorization; the Gaussian sign-correlation identity; compression of repeated
rows and columns; the slab-rank inequality; and the rank-sensitive protocol.
The existing `DiscBound` is an upper bound for one distribution and does not
provide the rank-discrepancy theorem.

Use predicates and witnesses before defining optimized complexity measures.
In particular, no infimum over distributions, `hmono`, margin complexity,
factorization norm, or Grothendieck constant is needed for the selected proof.

## 4. Elementary amplification with the sharp exponent

### Discrepancy interface

Introduce a predicate with the mathematical meaning

\[
 \operatorname{DiscAtLeast}(f,\delta)
 \iff \forall\sigma\ \exists R\text{ rectangle},\quad
       \left|\sum_{z\in R}\sigma(z)\operatorname{sgn}(f(z))\right|
       \ge\delta.
\]

Here `σ : FinDist (X × Y)`. Continue to expose a rectangle by its two
sets; enumerate finite-set representatives internally for finite maxima and
bridge them to `rectBias`. Prove that the predicate is inherited by
nonempty submatrices by extending a distribution by zero.

If `σ` assigns mass `1/2` to each output value, a rectangle of absolute
bias at least `δ` yields a rectangle of bias at least `δ/3` toward either
specified output. If the first bias has the wrong sign, split its complement
into three rectangles and use that the total bias is zero.

### Keep the mass in the rebalancing calculation

Fix an input distribution `μ` and a majority output `b`. For a positive-mass
rectangle `S`, let `β` be its conditional error fraction toward `b`, and
assume `0 < β ≤ 1/2`. Rebalance `μ` conditioned on `S` so that errors and
correct inputs each have probability `1/2`; call the result `σ`.

Find a subrectangle `T ⊆ S` with positive `σ`-bias `γ ≥ κ := δ/3`.
Intersecting a globally obtained rectangle with `S` preserves rectangularity
and its `σ`-mass. Put `m = σ(T)`. Then `κ ≤ γ ≤ m ≤ 1`, and

\[
 s:=\frac{\mu(T)}{\mu(S)}=m+(1-2\beta)\gamma\ge m,
 \qquad
 \beta'=\frac{\beta(m-\gamma)}s
          \le\beta(1-\kappa/m). \tag{1}
\]

This is Shraibman's calculation with the mass parameter retained. State its
Lean version using event masses and multiply out positive denominators in
the proof. Construct a conditional or rebalanced distribution only after
proving all required masses positive.

### Finite maximum instead of iteration

Let `0 < ε ≤ 1/2`, `0 < δ ≤ 1`, and

\[
  t=\lceil1/\kappa\rceil=\lceil3/\delta\rceil.
\]

The scalar lemma needed is

\[
 (1-\kappa/m)^t<m\quad\text{whenever }0<\kappa\le m
       \text{ and }t\kappa\ge1. \tag{2}
\]

It follows without logarithms from

\[
 a^t(1+t(1-a))\le1\quad(0\le a\le1).
\]

This natural-power inequality, (2), and the mass/error calculation (1) have
been checked in Lean. Use `Nat.ceil` only to establish `tκ ≥ 1`.

If the whole input distribution already has error below `ε`, use the whole
rectangle. Otherwise, among the finitely many positive-mass rectangles with
`ε ≤ β(S) ≤ 1/2`, maximize

\[
  \Phi(S)=\mu(S)/\beta(S)^t.
\]

The whole rectangle is eligible, so `Φ(S) ≥ 1`, and consequently
`μ(S) ≥ ε^t`. Apply (1) to this maximizing rectangle. If `β(T) ≥ ε`,
then `T` is also eligible, while (2) implies

\[
 \Phi(T)\ge
 \frac{m\mu(S)}{\beta(S)^t(1-\kappa/m)^t}>\Phi(S),
\]

a contradiction. The zero-error case is handled before dividing by
`β(T)^t`. We have therefore proved

\[
  \exists T:\quad \mu(T)\ge(\delta/3)\,
       \varepsilon^{\lceil3/\delta\rceil},\qquad
  \mu(T\cap\{f\ne b\})\le\varepsilon\mu(T). \tag{3}
\]

The finite maximum must explicitly exclude zero-mass rectangles. The
majority output stays fixed throughout the argument. For `ε ≤ 1/2`, the
mass bound in (3) is `2^{-O(δ⁻¹ log(1/ε))}`. Keep (3) as the primary
theorem and derive this logarithmic form separately.

This refinement obtains the rectangle guarantee needed from Lovett's
Lemma 3.1. It is not the weaker black-box iteration of Shraibman's
Theorem 8. Work with error fractions directly: a fraction `ε` of errors
corresponds to signed expectation `1-2ε`, not `1-ε`.

## 5. Proving the shared rank-discrepancy ingredient

The required theorem is

\[
 r\ge1\quad\Longrightarrow\quad
 \operatorname{DiscAtLeast}(f,1/(8\sqrt r)). \tag{4}
\]

Lovett cites this as Theorem 2.1. The underlying results are from
[Linial-Mendelson-Schechtman-Shraibman](https://www.weizmann.ac.il/math/gideon/sites/math.gideon/files/uploads/lmss.pdf)
and
[Linial-Shraibman](https://doi.org/10.1017/S0963548308009656).
The usual factorization-norm approach entails additional geometric theory.
For the current mathlib pin, use the following direct proof for each fixed
input distribution. It avoids proving a general ellipsoid or Grothendieck
theorem.

### Weighted factorization

Fix `μ`, let `p_x,q_y` be its marginals, and restrict to their positive
supports. This restriction preserves all probability mass. Let `A` be the
sign matrix and form

\[
 B_{xy}=\sqrt{p_x}\,A_{xy}\sqrt{q_y}.
\]

Then `rank B ≤ r` and `Σ B_xy² = 1`. Factor `B` using its positive
singular values `σ_j`, splitting each singular value equally between the
two factors. Divide the resulting row and column vectors by `sqrt p_x`
and `sqrt q_y`. The resulting vectors satisfy

\[
 \langle u_x,v_y\rangle=A_{xy},\qquad
 \sum_xp_x\|u_x\|^2=\sum_yq_y\|v_y\|^2=L:=\sum_j\sigma_j,
 \qquad L\le\sqrt r.
\]

The last inequality is finite Cauchy-Schwarz, using `Σ σ_j² = 1` and at
most `r` nonzero singular values. Thus, for `h_xy = ‖u_x‖ ‖v_y‖`,

\[
 h_{xy}\ge1,\qquad
 \sum_{xy}\mu_{xy}h_{xy}\le L\le\sqrt r,\qquad
 \sum_{xy}\mu_{xy}/h_{xy}\ge1/\sqrt r. \tag{5}
\]

The first averaging inequality is Cauchy-Schwarz under `μ`, followed by the
marginal identities. The second is the weighted arithmetic/harmonic-mean
inequality, also obtained by Cauchy-Schwarz.

Mathlib has singular values and their rank-sized support, but the balanced
factorization and the sum-of-squares identity above still need proofs.
Build only the finite-dimensional spectral lemmas used here, from the
orthonormal eigenbasis of `BᵀB`; a general nuclear-norm library is unnecessary.

### Gaussian sign rounding

For unit vectors `u,v`, prove the standard identity

\[
 E_g[\operatorname{sign}\langle g,u\rangle
       \operatorname{sign}\langle g,v\rangle]
       =\frac2\pi\arcsin\langle u,v\rangle, \tag{6}
\]

where `g` is standard Gaussian. Use signs taking values in `{-1,1}`,
including a fixed convention at zero. Nonzero linear forms vanish with
probability zero. Prove (6) by reduction to a plane and the angle formula
for random hyperplanes; handle parallel and antiparallel vectors separately.
The angle formula is the elementary rounding fact used in
[Goemans-Williamson, Section 3](https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf).

The pinned library has `stdGaussian` and `stdGaussian_map`, but a search did
not find the sign-correlation/angle identity. This is a required new lemma,
not a presumed existing API. Continuous probability stays inside this
analytic argument; protocol and finite input distributions remain `FinDist`.

Apply (6) to normalized `u_x,v_y`. Since their inner product is
`A_xy/h_xy`, oddness of arcsine and `arcsin t ≥ t` for `0 ≤ t ≤ 1` imply

\[
 E_g\sum_{xy}\mu_{xy}A_{xy}
       \operatorname{sign}\langle g,u_x\rangle
       \operatorname{sign}\langle g,v_y\rangle
       \ge\frac2{\pi\sqrt r}.
\]

For each `g`, the sign assignments partition the matrix into four
rectangles. The expression is at most four times the largest absolute
rectangle bias. Integrate this pointwise inequality and select a rectangle
attaining that finite maximum. This gives discrepancy at least
`1/(2π sqrt r) ≥ 1/(8 sqrt r)`, proving (4).

This avoids converting a continuously sampled direction into a finite
randomized protocol. The Gaussian argument proves a deterministic matrix
inequality only.

## 6. Almost monochromatic to monochromatic

Formalize Lovett's Claim 4.1 directly. If a nonempty sign matrix has rank
at most `r ≥ 1` and at most a `1/(4r)` fraction of entries differ from
some value, then it has a monochromatic subrectangle of relative area
at least `1/8`.

1. Retain the at least half of the rows with error fraction at most `1/(2r)`.
2. Choose a spanning set of at most `r` of these retained rows. Do not assume
   there are exactly `r` independent rows after restriction.
3. Remove every column containing an error in one of the selected rows.
   A union bound retains at least half the columns.
4. All selected rows agree on these columns. Every other retained row is
   in their span and is therefore constant on these columns. Because its
   entries are signs, that constant is `+1` or `-1`.
5. Choose the more numerous constant row value, retaining at least half
   the remaining rows. The resulting area fraction is at least `1/8`.

Only counting and finite-dimensional linear algebra are needed. The output
color need not be prescribed for the deterministic protocol application.

Apply (3) under the uniform input distribution, with
`δ = 1/(8 sqrt r)` and `ε = 1/(4r)`, then apply cleanup. Every nonempty
sign matrix of rank at most `r ≥ 1` therefore has a monochromatic rectangle
of relative area at least

\[
  \frac1{192\sqrt r}
     \left(\frac1{4r}\right)^{\lceil24\sqrt r\rceil}
       \ge 2^{-C_0\sqrt r\log_2(r+1)}. \tag{7}
\]

The final inequality only requires elementary logarithm, square-root and
ceiling estimates. Prove a monotone integer exponent `q(r)` with
`q(r) ≤ C₁ sqrt(r+1) log₂(r+2)` and a rectangle fraction `2^(-q(r))`.
Natural exponents simplify the later protocol bound.

## 7. A precise Nisan-Wigderson protocol

Using just the coarse statement `D ≤ O(log² r + q log r)` would lose an
extra logarithm. The rectangle exponent must be evaluated at the decreasing
rank in successive phases.

### Algebra and compression

First prove these two ingredients.

* **Repeated rows and columns.** A rank-`r` sign matrix has at most `2^r`
  distinct rows and at most `2^r` distinct columns. A spanning set of at
  most `r` columns distinguishes the rows, and vice versa. Select
  representatives and construct local maps to them, preserving all values.
  After this zero-communication reduction, the total area is at most `2^(2r)`.
* **Slab-rank inequality.** If `R = A × B` is monochromatic in a nonempty
  matrix `M`, let `M_top` retain rows `A` and `M_left` retain columns `B`.
  Prove
  `rank M_top + rank M_left ≤ rank M + rank R ≤ rank M + 1`.
  One proof uses the row space and restriction to columns `B`, comparing
  kernels on the full row space and the span of rows `A` by rank-nullity.
  Hence at least one slab has rank at most `floor((rank M + 1)/2)`.

Use the slab inequality itself, rather than inferring a slab rank directly
from the ranks of the two off-diagonal blocks in Lovett's proof sketch.
For an integer upper bound `k ≥ 2`, a rank at most `(k+1)/2` is at most
`3k/4`; the needed integer arithmetic has been checked with `omega`.

### One phase as a chain of nested rectangles

Start with a subproblem of rank at most `k`, and stop whenever its rank is
at most `floor(3k/4)`. Otherwise choose a monochromatic rectangle of relative
area at least `ρ = 2^(-q(k))`. One of its two slabs has the required small
rank. Designate that slab as an exit and continue in its complement.

The complement is another rectangle, obtained by deleting rows or columns,
and has area at most `(1-ρ)` times the current area. Thus the continuation
rectangles form a nested chain `S₀ ⊇ S₁ ⊇ ...`. Each difference is a
rectangle with small rank. Terminate with the last small-rank rectangle,
or with an empty continuation. Prove termination by decreasing finite area.

If the initial area is `N`, a quantitative bound on the number of exits is
`O(ρ⁻¹ log(N+1))`: after `t` continuing steps the area is at most
`N(1-ρ)^t ≤ N exp(-ρt)`. An integer area below one is zero.

### Locate the exit with a short protocol

Do not execute this potentially long chain one cut at a time. Prove a
separate protocol lemma that locates an input's exit from a nested chain of
`L` rectangles in at most `2 * Nat.clog 2 (L+1)` bits, allowing a fixed
additive constant if convenient.

At each binary-search probe, Alice sends whether her input belongs to the
row set, and Bob sends whether his belongs to the column set. Both players
then know membership in that continuation rectangle. Membership is monotone
along the chain, so binary search identifies the first exit. Its two-bit
test must be implemented as actual `Protocol.alice`/`Protocol.bob` nodes.

Use the protocol's generic output type for the exit index, then `bind` the
protocol for that smaller-rank subproblem. Specify correctness only on the
starting rectangle and extend local tests to the ambient input types.
This gives the needed compression directly; a theorem balancing arbitrary
protocol trees is not required.

Since the initial compression gave `N ≤ 2^(2r)`, each phase costs

\[
  O(q(k)+\log(r+1)).
\]

Iterate `k ↦ floor(3k/4)` until `k ≤ 1`. The base case has at most two
distinct rows and a public-output protocol of cost at most two. Rank zero
on a nonempty sign matrix is impossible. Strong induction on the natural
rank bound supports the construction, with `depth_bind_le` for its cost.

The total cost is bounded by

\[
 O\!\left(\log^2(r+1)+
     \sum_{i\ge0}\sqrt{(3/4)^i r}\,\log(r+1)\right)
   =O(\sqrt r\log(r+1)).
\]

Use the convergent geometric series with ratio `sqrt(3/4)` and absorb
`log²(r+1)` using `log(r+1) ≤ C sqrt r` for `r ≥ 1`. This is the
rank-sensitive step that preserves the target logarithm.

## 8. Modules, milestones and completion criteria

Paths below are relative to `CommunicationComplexity/`. Names are proposed.

| Stage | Modules | Deliverable |
| --- | --- | --- |
| 1. Interfaces | `LinearAlgebra/SignMatrix.lean`, extend `Probability/Events.lean`, `Bounds/DiscrepancyLower.lean` | Sign encoding and rank bridges; reuse event masses and add positive-mass conditioning; hereditary discrepancy predicate |
| 2. Elementary amplification | `Bounds/DiscrepancyAmplification.lean` | Balanced positive-bias extraction, rebalancing identity, finite-potential argument and explicit bound (3) |
| 3. Low-rank algebra | `LinearAlgebra/SignMatrix.lean`, `Bounds/LowRankCleanup.lean` | Small spanning families, distinct-row/column bounds, slab inequality and the `1/8` cleanup theorem |
| 4. Rank and discrepancy | `LinearAlgebra/WeightedFactorization.lean`, `Probability/GaussianSigns.lean`, `Bounds/RankDiscrepancy.lean` | Weighted spectral factorization, Gaussian angle identity, and unconditional theorem (4) |
| 5. Large monochromatic rectangles | `Bounds/LowRankRectangles.lean` | Combine (3), (4), cleanup and elementary estimates to prove (7) with a monotone integer exponent |
| 6. Protocol construction | `Protocol/NestedRectangles.lean`, `Bounds/NisanWigderson.lean` | Binary-search exit protocol, rank-reduction phases, and a depth bound that sums the rank-dependent rectangle exponents |
| 7. Final theorem | `Bounds/SqrtRank.lean`, root imports, checks and documentation | Uniform constant, all-ranks statement, unshifted `r ≥ 2` corollary and `0,1`-rank corollary |

Stages 2 and 3 can be completed independently once the interfaces are fixed.
Stage 4 is the main analytic risk. Stage 6 is the main protocol-construction
risk. Prototype the Gaussian two-vector identity and the nested-chain exit
protocol early, before spending time polishing asymptotic constants.

The first implementation slice should establish the sign-matrix rank convention,
the positive-mass conditioning bridge, and the elementary amplification theorem. It gives a
useful standalone result and checks the selected refinement. Then complete
the two risk prototypes and proceed through the remaining milestones.

Do not count a conditional theorem assuming (4), or assuming the
Nisan-Wigderson protocol theorem, as completion of the requested bound.
Such implications can be useful intermediate lemmas, but all assumptions
must be discharged in `Bounds/SqrtRank.lean`.

## 9. Validation and paper details that matter

* Run `lake build --wfail` at each completed stage. Audit the central
  amplification, rank-discrepancy, cleanup, protocol and final theorems
  using `#print axioms`; allow only the repository's standard axioms
  `propext`, `Classical.choice` and `Quot.sound`.
* Add interface examples for empty input types, constant matrices, a
  nonconstant rank-one sign matrix, rectangular matrices, and both Boolean
  output conventions. Check that the public-output bit is included.
* Check the nested-chain protocol on chains with alternating row and
  column deletions, including a final empty continuation. Its correctness
  and cost need general proofs, not just examples.
* Keep denominators positive explicitly: event mass, both signs' masses
  when rebalancing, positive marginal weights, vector norms, and rank
  before applying (4). Return a monochromatic rectangle immediately when
  one output has zero mass.
* In Shraibman's Section 5, after changing to a positive-bias rectangle the
  safe mass guarantee is `1/(3d)`, not the `1/d` in the last sentence. This
  changes only a constant; the selected proof consistently uses `κ = δ/3`.
* Lovett's cleanup proof uses minority fraction `1/(4r)`. Keeping fractions
  explicit avoids the factor-of-two slip between error fraction and signed
  expectation at the end of the amplification proof.
* Handle the additive one in the slab-rank inequality with integer rounding
  and a base case. Do not replace it by exact halving without justification.
* Add no unproved project axiom, `sorry`, `admit`, or `native_decide`.
  The final build must include the analytic and protocol prerequisites,
  not only the final asymptotic algebra.

Completion means a kernel-checked protocol of the stated depth for every
finite total Boolean function, with the same universal constant across all
input dimensions and with the full `O(√r log r)` dependence.
