# Greater-than: formalization plan

Formalize the standard picture of the greater-than problem `GT_n`: Alice holds an `n`-bit number
`x`, Bob holds an `n`-bit number `y`, and they decide whether `x > y`. It is the textbook example
of an exponential gap between deterministic and randomized communication.

- **Deterministic:** `D(GT_n) = n + 1` for `n ≥ 1`.
- **Nondeterministic:** `C₀ = 2^n` and `C₁ = 2^n − 1` rectangles, so `N₀ = n`, and `N₁ = n` for
  `n ≥ 2`.
- **Public coins, upper bound:** error `ε` costs `O(log n + log(1/ε))` bits, by noisy binary
  search for the longest common prefix (the random walk of Feige, Raghavan, Peleg and Upfal,
  *Computing with noisy information*, 1994; for `GT` see e.g. Rao and Yehudayoff, *Communication
  Complexity and Applications*).
- **Public coins, lower bound:** `Ω(log n)` for every fixed error `ε < 1/2` (Viola, *The
  communication complexity of addition*; Braverman and Weinstein, *A discrepancy lower bound for
  information complexity*, argue through discrepancy). The proof here is a self-contained
  discrepancy bound `2/√n` under the distribution that picks the depth of the first differing bit
  uniformly.
- **Private coins:** `O(log n)` at error `1/3`, by Newman's theorem.

So the public-coin complexity of `GT_n` at constant error is `Θ(log n)`, against `n + 1`
deterministically, and Newman's theorem carries the upper bound to private coins.

**Status (2026-11-07): complete.** All six targets of
`CommunicationComplexity/GreaterThan/Interfaces.lean` are proved, and `gtTargets`
(`GreaterThan/Main.lean`) collects them without hypotheses. Stage 1 stated the targets; Stages 2,
3 and 4 (wave 1) proved the deterministic, discrepancy and noisy-search bounds; Stage 5 (wave 2)
added private coins, the final theorems and the documentation. The As-built notes in §4 record
where the proofs depart from this plan.

**Out of scope.**
- Bounded rounds (Miltersen, Nisan, Safra and Wigderson: `r` rounds need `Ω(n^{1/r})`) and the
  one-way bound `Ω(n)`. The one-way bound reduces from augmented INDEX, which the library does
  not have.
- The information complexity of `GT` (`Ω(log n)` by Braverman and Weinstein): the discrepancy
  bound gives the communication bound directly.
- Sharp constants. The constants below are what the planned proofs give.

The repository APIs named below were inspected on 2026-11-07.

## 1. Target statements

As in the earlier plans, each target is a `Prop`-valued definition with an `Iff.rfl` pin, so
nothing is assumed. A final module discharges all of them.

### 1.1 The problem

`greaterThan n : Problem (Fin (2 ^ n)) (Fin (2 ^ n))` is `Problem.total fun x y => decide (y < x)`.
The value `true` means that Alice's number is larger. Inputs are numbers rather than bit strings,
so the statement reads as integer comparison. The proofs use the bits `x.val.testBit i` and the
high parts `x.val / 2 ^ j`.

### 1.2 The targets

- `GtDetComplexity`: `∀ n, 0 < n → detComplexity (greaterThan n) = n + 1`.
- `GtCoverNumber`: `∀ n, coverNumber (greaterThan n) false = 2 ^ n ∧
  coverNumber (greaterThan n) true = 2 ^ n - 1`. This holds at `n = 0` too: `GT_0` is constant
  `false`, one rectangle covers its only input, and no rectangle is needed for `true`.
- `GtCertComplexity`: `∀ n, certComplexity (greaterThan n) false = n ∧
  (2 ≤ n → certComplexity (greaterThan n) true = n)`. At `n = 1` the only input of value `true`
  is `(1, 0)`, so `N₁(GT_1) = ⌈log₂ 1⌉ = 0`; the checks prove this, so the restriction is needed.
- `GtPublicCoinUpperBound`: `∃ K : ℕ, ∀ n k : ℕ, HasPublicCoinProtocol (greaterThan n)
  ((1 / 2) ^ k) (K * (Nat.clog 2 (n + 1) + k + 1))`. One constant for all `n` and all errors
  `2^{-k}`, i.e. `O(log n + log(1/ε))`.
- `GtPublicCoinLowerBound`: `∀ (n c : ℕ) (ε : ℝ), ε ≤ 1 / 2 →
  HasPublicCoinProtocol (greaterThan n) ε c → (1 - 2 * ε) ^ 2 * n ≤ 4 ^ (c + 1)`. For `n > 0`
  and `ε < 1/2` this gives `c ≥ (log₂ n)/2 + log₂ (1 − 2ε) − 1` (both restrictions are needed to
  take logarithms: at `ε = 1/2` a fair public coin has cost `0`). At `ε = 1/3` this is
  `c ≥ (log₂ n)/2 − 1 − log₂ 3`. The squared statement is explicit and holds for every `n`,
  including `n = 0`.
- `GtPrivateCoinUpperBound`: `∃ K : ℕ, ∀ n : ℕ, HasPrivateCoinProtocol (greaterThan n) (1 / 3)
  (K * (Nat.clog 2 (n + 1) + 1))`.

The models are the library's: `detComplexity` counts the bits of a public-output protocol tree
(the final answer is announced, so `D(EQ_m) = m + 1`). `coverNumber P b` and
`certComplexity P b = ⌈log₂ C_b⌉` (`certComplexity_eq_clog_coverNumber`) are the
nondeterministic measures. `HasPublicCoinProtocol P ε c` is a finite seed distribution with a
public-output protocol of depth `≤ c` for each supported seed and worst-case error `≤ ε`.
`HasPrivateCoinProtocol` gives each party its own finite seed.

The final module also exports the explicit constants (§6), the logarithmic form of the lower
bound, the `Θ(log n)` statement at error `1/3`, the separation from `D(GT_n) = n + 1`, the
private-coin lower bound (private coins are a special case of public coins), and `gtTargets`, the
conjunction of the six targets.

## 2. Mathematical route and design decisions

### 2.1 Deterministic and nondeterministic bounds (Stage 2)

1. **Fooling sets.** The diagonal `{(x, x)}` is a `false`-fooling set of size `2^n`. For
   `x ≠ y` one of the cross pairs `(x, y)` and `(y, x)` has value `true`. The pairs
   `{(x + 1, x) : x < 2^n − 1}` form a `true`-fooling set of size `2^n − 1`. For `a < b` the cross
   pair `(a + 1, b)` has value `false`, since `b ≥ a + 1`.
2. **`D(GT_n) = n + 1`.** For `n ≥ 1`, `IsFoolingSet.card_add_one_le_two_pow` applies to the
   diagonal and the input `(1, 0)`, which has value `true`. This gives `2^n + 1 ≤ 2^c`, so
   `c ≥ n + 1`. For the upper bound, Alice sends her number and Bob announces the answer
   (`hasProtocol_of_card_le` with `card = 2^n`).
3. **Covers.** The `false`-cover consists of the `2^n` rectangles `{x ≤ y} × {y}`. The
   `true`-cover consists of the `2^n − 1` rectangles `{x > y} × {y}` for `y < 2^n − 1`, indexed by
   `Fin (2 ^ n - 1)`. The lower bounds come from the fooling sets (`card_le_of_isCover`).
4. **Certificates.** `certComplexity_eq_clog_coverNumber` gives `⌈log₂ 2^n⌉ = n` and
   `⌈log₂ (2^n − 1)⌉ = n` for `n ≥ 2`, since `2^{n−1} < 2^n − 1 ≤ 2^n`.

### 2.2 The discrepancy lower bound (Stage 3)

Write `pre d x = x.val / 2 ^ (n − d)` for the top `d` bits of `x` (`d ≤ n`). The bit at depth
`d < n` is `bit_d x = (x.val / 2 ^ (n − d − 1)) % 2`. Then `pre (d + 1) x = 2 · pre d x + bit_d x`.

1. **The hard distribution** (`n ≥ 1`). Pick a depth `d < n` uniformly, a prefix `p < 2^d`
   uniformly, which party gets the bit `1` at depth `d` uniformly, and the remaining
   `n − d − 1` bits of each number uniformly. A pair `(x, y)` with `x ≠ y` whose first differing
   bit is at depth `d` has probability `w_d = 2^{d+1} / (n · 4^n)`, and `ν(x, x) = 0`. There are
   `2^{2n−d−1}` such pairs, so each depth has mass `1/n` and `ν` is a distribution. One
   construction: `ν(x, y) = ∑_{d < n} w_d · [pre d x = pre d y ∧ pre (d+1) x ≠ pre (d+1) y]`, a sum
   with at most one nonzero term. A pushforward of a sampler is an equally good choice. For
   `n = 0` the target is trivial, since its left side is `0`.
2. **The bias identity.** On pairs with first difference at depth `d`, `sgn(y < x) = +1` iff
   `bit_d x = 1`. Let `A_{d,p,b} = {x ∈ A : pre (d+1) x = 2p + b}`. Then
   `rectBias (greaterThan n) ν A B = ∑_{d<n} w_d ∑_{p<2^d} (|A_{d,p,1}| |B_{d,p,0}| −
   |A_{d,p,0}| |B_{d,p,1}|)`.
3. **Densities.** Let `α_d(p) = |{x ∈ A : pre d x = p}| / 2^{n−d}`, so `α_0 = |A|/2^n` and
   `α_n(x) ∈ {0, 1}`. Write `α = α_d(p)`, `a = (α_{d+1}(2p+1) − α_{d+1}(2p)) / 2`, and similarly
   `β, b` for `B`. Then `α_{d+1}(2p + c) = α ± a`, and since `w_d · 4^{n−d−1} = 1/(n · 2^{d+1})`
   the identity becomes
   `rectBias = (1/n) ∑_{d<n} 2^{−d} ∑_{p<2^d} (a β − α b)`.
4. **Square function.** From `(u² + v²)/2 = ((u+v)/2)² + ((u−v)/2)²`:
   `2^{−(d+1)} ∑_{p'<2^{d+1}} α_{d+1}(p')² = 2^{−d} ∑_{p<2^d} (α_d(p)² + a_d(p)²)`. Telescoping
   over `d < n` gives `∑_{d<n} 2^{−d} ∑_p a_d(p)² = 2^{−n} ∑_x α_n(x)² − α_0² ≤ 1`.
5. **Cauchy–Schwarz** with weights `2^{−d}` on the index set `{(d, p)}`, whose total weight is
   `n`, gives `∑_d 2^{−d} ∑_p |a_d(p)| ≤ √n`. The same holds for `b`. Since `0 ≤ α, β ≤ 1`,
   `|rectBias| ≤ (1/n)(√n + √n) = 2/√n`. This is `DiscBound (greaterThan n) ν (2 / √n)`.
6. **The bound.** `HasPublicCoinProtocol.one_sub_two_mul_le` (`ν` is supported on the domain,
   which is everything) gives `1 − 2ε ≤ 2^c · 2/√n`. For `ε ≤ 1/2` both sides are nonnegative.
   Squaring gives `(1 − 2ε)² n ≤ 4^{c+1}`.

This is the same route as `innerProduct_publicCoin_lowerBound`, with a bespoke distribution in
place of the uniform one. Under the uniform distribution the discrepancy of `GT` is a constant:
the rectangle `[0, 2^{n−1}) × [2^{n−1}, 2^n)` is monochromatic.

### 2.3 Noisy binary search (Stage 4)

**The search.** Let `agree x y j :⇔ x.val / 2^j = y.val / 2^j`: the numbers agree on all bits of
index `≥ j`. This is monotone in `j` and true for `j ≥ n`. Let
`j* = Nat.find (∃ j, agree x y j) ≤ n`. If `j* = 0` then `x = y` and the value is `false`.
Otherwise bit `j* − 1` is the highest bit where the numbers differ, and
`x > y ⇔ x.val.testBit (j* − 1)`. The parties search for `j*` with noisy tests of `agree`.

**One-sided prefix tests.** Let `topBits j x : Fin n → Bool := fun i => decide (j ≤ i) &&
x.val.testBit i`. Then `topBits j x = topBits j y ↔ agree x y j` for `x, y < 2^n`. The test with
seed `s : Fin t → Fin n → Bool` is `(parityProtocol t s).comap (topBits j) (topBits j)`, with cost
`t + 1` (`depth_parityProtocol`). If `agree x y j` holds, it always answers `true`. Otherwise it
answers `true` with probability exactly `(1/2)^t` over uniform `s` (`two_mul_card_dot_eq` and the
product count in `equality_hasOneSidedPublicCoin`; factor that count out as a lemma).

**The tree.** Let `D = ⌈log₂ (n + 1)⌉`, so `n < 2^D` and `j* < 2^D`. A node `(ℓ, b)` with
`ℓ ≤ D` and `b < 2^ℓ` stands for the interval `I(ℓ, b) = [b · 2^{D−ℓ}, (b+1) · 2^{D−ℓ})` of
candidates for `j*`. The root is `(0, 0)` and the leaves are `(D, b) = {b}`. The node `(ℓ, b)`
is on the path to the target leaf `τ = (D, j*)` iff `j* ∈ I(ℓ, b)` iff
`j* / 2^{D−ℓ} = b`. With `lo = b · 2^{D−ℓ}` and `hi = (b + 1) · 2^{D−ℓ} − 1`, monotonicity gives
`j* ∈ I(ℓ, b) ⇔ agree hi ∧ (lo = 0 ∨ ¬ agree (lo − 1))`.

**The walk** (random walk with backtracking). Each leaf carries a counter `k ≥ 0`, which
extends it by an infinite path. Each step runs three tests with fresh seeds: `agree hi`,
`agree (lo − 1)` (ignored when `lo = 0`), and `agree mid` with `mid = (2b + 1) · 2^{D−ℓ−1} − 1`
(ignored at leaves). Call the node *consistent* if the tests say `j* ∈ I(ℓ, b)`.
- At an inner node: if consistent, go to the left child `(ℓ+1, 2b)` when `agree mid` passes and
  to the right child otherwise; if inconsistent, go to the parent (the root stays put).
- At a leaf with counter `k`: if consistent, `k + 1`; if inconsistent, `k − 1` when `k > 0` and
  the parent when `k = 0`.

After `T` steps, if the walk is at a leaf `b` with `k ≥ 1`, Alice announces
`if b = 0 then false else x.val.testBit (b − 1)` in one bit. Otherwise the output is `false`.
The state can be `(ℓ, b, k)` with `k = 0` off the leaves, or a path `List Bool` with a counter.
The implementer chooses; a path makes the tree distance below a common-prefix computation.

**Potential.** Let `dist` be the tree distance from `(ℓ, b)` to `τ`: `(ℓ − m) + (D − m)`, where
`m` is the depth of their deepest common ancestor. Set `Φ = −k` at `τ` with counter `k`, and
`Φ = dist + k` elsewhere. Then:
- `Φ(start) = Φ(root) = D`.
- **Good steps** (all three test answers correct) lower `Φ` by exactly `1`:
  - a consistent inner node lies on the path to `τ`, and the step goes to the correct child;
  - an inconsistent node does not, and going to its parent, or down its counter, approaches `τ`;
  - at `τ` the counter grows.
- **Every step** changes `Φ` by at most `1`: it moves along one edge of the extended tree.
- So `Φ_T ≤ D − (T − bad) + bad = D − T + 2 · bad`. If `Φ_T < 0`, the walk is at `τ` with
  `k ≥ 1` and the output is correct.

The error event is therefore contained in `{2 · bad ≥ T − D}`.

**The tail bound** (generic, `Probability/`). Take a process `s_{i+1} = F(s_i, ω_i)` driven by
i.i.d. seeds `ω ∼ μ^T` (`FinDist.pi`), and a predicate `B(s, ω)` with
`μ{ω : B(s, ω)} ≤ p` for every state `s`. Then `E[2^{#bad}] ≤ (1 + p)^T`, where
`#bad = #{i < T : B(s_i, ω_i)}`. The proof is by induction on `T`, generalizing the start state:
split `Fin (T + 1) → Ω` as `Ω × (Fin T → Ω)`, factor `2^{[B s ω₀]} · 2^{#bad of the rest}`, and
bound the inner expectation by the induction hypothesis at `F(s, ω₀)`. Markov's inequality gives
`Pr[#bad ≥ k] ≤ (1 + p)^T / 2^k`. Here `B` says that some test of the step answers wrongly, and
`p = 3 · 2^{−t}` by the union bound.

**Parameters.** Take `t = 7`, so `p = 3/128 ≤ 1/32`. Take `T = 3D + 4k + 6`. An error needs
`#bad ≥ D + 2k + 3`, which has probability at most
`(33/32)^{3D+4k+6} / 2^{D+2k+3} ≤ (1/2)^k`. This uses `(33/32)^3 ≤ 2`, `(33/32)^4 ≤ 2` and
`(33/32)^6 ≤ 8`. The cost is `3(t + 1) = 24` bits per step plus the final bit:
`24T + 1 = 72D + 96k + 145 ≤ 145 (D + k + 1)`. So `K = 145` in `GtPublicCoinUpperBound`.

**As a protocol.** Fix the seed `ω : Fin T → (Fin 3 → Fin t → Fin n → Bool)`. Then:
- `stepProtocol σ (ω i)` chains the three tests with `Protocol.bind` and `Protocol.map` and
  outputs the next state.
- `walkProtocol` iterates it with `bind`. Its run is the process `F` with the test answers
  `decide (∀ r, dot (topBits j x) (s r) = dot (topBits j y) (s r))`, and its depth is at most
  `24 T`.
- A final `bind` adds the one-bit answer.

The seed distribution is `FinDist.pi (FinDist.unif _) T`, transported to `Fin m` by
`Fintype.equivFin` as in `equality_hasOneSidedPublicCoin`.

A simpler protocol amplifies each step of an ordinary binary search to error `1/(3D)`. It costs
`O(log n · log log n)`, which does not meet `GtPublicCoinUpperBound`; the walk is what gives
`Θ(log n)`.

### 2.4 Private coins and integration (Stage 5)

`HasPublicCoinProtocol.hasPrivateCoin_newman` with:
- public error `1/4` (`k = 2`) and `δ = 1/12`, so `ε + δ = 1/3 ≤ 1/2`;
- `t = 1024 (n + 1)`, since `|X| |Y| = 4^n < (1 + 32/9)^{n+1} ≤ exp(t δ² / 2)`
  (`Real.add_one_le_exp`);
- `⌈log₂ t⌉ ≤ 10 + ⌈log₂ (n + 1)⌉`.

The private-coin cost is `145 (D + 3) + 10 + D ≤ 446 (D + 1)` (as built, from the explicit
public-coin cost: `73 D + 347`, so `K = 347`). The lower bound carries over to
private coins through `HasPrivateCoinProtocol.hasPublicCoin`.

## 3. Existing foundations to reuse

- Problems and the deterministic model: `Problem.total`, `Protocol` (`bind`, `map`, `comap`,
  `run_bind`, `depth_bind_le`, `run_comap`, `depth_comap`), `hasProtocol_of_card_le`,
  `detComplexity`, `detComplexity_le`.
- Fooling sets and covers: `IsFoolingSet`, `IsFoolingSet.card_add_one_le_two_pow`,
  `clog_card_add_one_le_detComplexity`, `card_le_of_isCover`, `HasCover`, `IsCover.hasCover`,
  `coverNumber_le`, `certComplexity_eq_clog_coverNumber`. `Examples/Disjointness.lean` and
  `Examples/Equality.lean` are templates.
- Randomized models: `HasPublicCoinProtocol`, `errProb`, `wrong`, `HasProtocol.hasPublicCoin`,
  `HasPublicCoinProtocol.mono`, `HasPrivateCoinProtocol`, `HasPrivateCoinProtocol.hasPublicCoin`,
  `HasPublicCoinProtocol.hasPrivateCoin_newman`.
- Hashing: `parityProtocol`, `run_parityProtocol`, `depth_parityProtocol`, `dot`,
  `two_mul_card_dot_eq` (`Examples/RandomizedEquality.lean`).
- Seeds: `FinDist.pi`, `pi_prob`, `sum_pi_mul_prod`, `FinDist.unif`, `FinDist.eventMass`, and
  the `Fintype.equivFin` transport of `equality_hasOneSidedPublicCoin`.
- Discrepancy: `sgn`, `rectBias`, `DiscBound`, `HasPublicCoinProtocol.one_sub_two_mul_le`
  (`Bounds/Discrepancy.lean`), with `innerProduct_publicCoin_lowerBound` as a template.

## 4. Stages

### Stage 1: plan and target statements (this loop)

- This plan.
- `GreaterThan/Interfaces.lean`: `greaterThan` and the six pinned targets.
- `CommunicationComplexityChecks/GreaterThan.lean`:
  - small values;
  - the lower bound's hypotheses are satisfiable (a deterministic protocol of cost `n + 1`);
  - `N₁(GT_1) = 0`, so `2 ≤ n` is needed;
  - the upper-bound target is sublinear, so it beats the trivial protocol for large `n`.

### Stage 2: deterministic and nondeterministic (`GreaterThan/Deterministic.lean`)

`gtDetComplexity : GtDetComplexity`, `gtCoverNumber : GtCoverNumber` and
`gtCertComplexity : GtCertComplexity` (§2.1), together with the fooling sets and covers.

**As built.** `CommunicationComplexity/GreaterThan/Deterministic.lean` proves the three targets
as planned, with helpers in `GreaterThan.Det`: the fooling sets `Det.diagonal`
(`isFoolingSet_diagonal`, size `2 ^ n`) and `Det.succPairs` (`isFoolingSet_succPairs`,
`mem_succPairs : p.1 = p.2 + 1`, size `2 ^ n - 1`), the covers `Det.hasCover_false`,
`Det.hasCover_true`, `Det.coverNumber_false/true`, `Det.certComplexity_true :
N₁(GT_n) = ⌈log₂ (2 ^ n - 1)⌉` for every `n`, `Det.clog_two_pow_sub_one` (`n ≥ 2`),
`Det.le_of_hasProtocol` (lower bound via `card_add_one_le_two_pow` with `z = (1, 0)`) and
`Det.detComplexity_zero : D(GT_0) = 0`. Checks: `CommunicationComplexityChecks/
GreaterThanDeterministic.lean` (small values, `n = 0, 1` edge cases, `D(GT_n) = D(EQ_n)`). No
departures from §2.1.

### Stage 3: the discrepancy bound (`GreaterThan/Discrepancy.lean`)

The hard distribution `gtHardDist n` (`n ≥ 1`), the bias identity, the density square function,
`gt_discBound : DiscBound (greaterThan n) (gtHardDist n) (2 / √n)`, and
`gtPublicCoinLowerBound : GtPublicCoinLowerBound` (§2.2).

**As built.** `GreaterThan/DensityMartingale.lean` (helpers in `GreaterThan.Disc`) holds the
square-function part: `blockSum`, `pairCount`, the regrouping by blocks `sum_sum_ite_div_eq`, the
parallelogram identity summed over blocks `sum_blockSum_sgnBit_sq`, and the square function
`sum_sqFun_le`. `GreaterThan/Discrepancy.lean` holds `gtHardDist n hn` (`hn : 0 < n`; a sum over
depths of indicators, `gtHardDist_prob`), its mass `sum_hardProb`, the bias identity
(`rectBias_eq`, `two_mul_levelBias`), `abs_rectBias_le`,
`gt_discBound n hn : DiscBound (greaterThan n) (gtHardDist n hn) (2 / Real.sqrt n)` and
`gtPublicCoinLowerBound`. Departures, all within the same route: the proofs work with counts
rather than densities; levels are counted from the least significant bit (`k = n - 1 - d`,
converted once by `hardProb_eq`); the sums of squared densities are pair counts `pairCount`, so
the parallelogram identity needs no child blocks; and step 5 uses AM–GM,
`2 |a| |b| ≤ t a² + b² / t`, in place of Cauchy–Schwarz, which gives `|rectBias| ≤ t / n + 1 / t`
for every `t > 0`, and `t = √n` gives `2 / √n`. Checks are in
`CommunicationComplexityChecks/GreaterThanDiscrepancy.lean`.

### Stage 4: noisy binary search

- `Probability/BadSteps.lean`: the process `iterate F`, `badCount F B`, the exponential moment
  `∑ ω, (μ.pi T).prob ω * 2 ^ badCount F B T s ω ≤ (1 + p) ^ T`, and its tail form.
- `GreaterThan/PrefixTest.lean`: `agree`, `j*` and the value from `j*`, `topBits`, and the
  one-sided test with its error `(1/2)^t`.
- `GreaterThan/NoisySearch.lean`: the tree, the walk, the potential and its three lemmas, and the
  deterministic analysis `Φ_T ≤ D − T + 2 · bad`.
- `GreaterThan/Protocol.lean`: the protocol trees, run and depth, the explicit
  `gt_hasPublicCoin_explicit : HasPublicCoinProtocol (greaterThan n) ((1/2)^k)
  (72 * Nat.clog 2 (n + 1) + 96 * k + 145)`, and `gtPublicCoinUpperBound`.

**As built.** `Probability/BadSteps.lean`: `FinDist.runSteps`, `FinDist.badCount`,
`FinDist.sum_pi_two_pow_badCount_le`, `FinDist.sum_pi_badCount_ge_le`, and the marginal lemma
`FinDist.sum_pi_mul_apply`. `GreaterThan/PrefixTest.lean` (helpers in `GreaterThan.Search`):
`agree`, `jstar`, `agree_iff_jstar_le`, `value_eq_testBit`, `leafAnswer_jstar`, `topBits_eq_iff`,
`testProtocol` (cost `t + 1`), `testDist`, `testAnswer_of_agree`, `sum_testDist_testAnswer` (pass
probability exactly `(1/2)^t`, from `two_mul_card_dot_eq` and `FinDist.sum_pi_mul_prod`) and
`sum_testDist_wrong_le`. `GreaterThan/NoisySearch.lean`: states `(lvl, idx, cnt)` with the
invariant `Valid`, the thresholds `thr`, the transition `step D σ a` on answers `a : Fin 3 → Bool`,
the recursive tree distance `dist` (no common ancestors), the potential `pot`, the lemmas
`pot_root`, `pot_step_truth`, `pot_step_le`, `eq_target_of_pot_neg`, and the analysis
`pot_runSteps_le` (`Φ_T + T ≤ Φ_0 + 2 · #bad`, for the process `FinDist.runSteps (walkStep D ans)`
and any answer function `ans`) with `runSteps_root_eq_target`. `GreaterThan/Protocol.lean`:
`stepProtocol` (`seqAll 3` tests, then `map (step D σ)`), `walkProtocol`, `gtProtocol`,
`run_walkProtocol`, `depth_gtProtocol` (`≤ 3(t + 1) T + 1`), `sum_stepDist_isBad_le`
(`≤ 3 · (1/2)^t`), `wrong_gtProtocol_le`, `tail_estimate`, `gt_hasPublicCoin_explicit` and
`gtPublicCoinUpperBound` (`K = 145`), with the constants of §6. Departures: the seed law is a
product of uniform laws (`T` step seeds, three tests each, `t` hash strings each) rather than one
uniform law on the whole tuple; a step counts as bad when any of its three answers is wrong, even
an answer the walk ignores (`lo - 1` when `lo = 0`, `mid` at a leaf), which only over-counts;
`n = 0` needs no special case; `runSteps` and `badCount` do not require `[Fintype Ω]`. Checks:
`CommunicationComplexityChecks/GreaterThanSearch.lean`.

### Stage 5: private coins and integration (`GreaterThan/Main.lean`)

- `gtPrivateCoinUpperBound` (§2.4) and the private-coin lower bound.
- `gt_publicCoin_lowerBound_log`.
- `gt_publicCoin_theta`: at error `1/3`, every protocol costs at least
  `(log₂ n)/2 − 1 − log₂ 3`, and one costs at most `145 (⌈log₂ (n + 1)⌉ + 3)`.
- `gt_separation`: `D(GT_n) = n + 1` against `O(log n)`.
- `gtTargets`.
- README, a `docs/CONVENTIONS.md` section, this status block, and checks in
  `CommunicationComplexityChecks/GreaterThanMain.lean`.

**As built.** `GreaterThan/Main.lean`. Newman is applied to the explicit public-coin protocol
(`gt_hasPublicCoin_explicit n 2`, error `1/4`, cost `72 D + 337`) rather than to the pinned form
`145 (D + 3)`, so `gt_hasPrivateCoin_explicit` has cost `72 D + 337 + ⌈log₂ (1024 (n + 1))⌉ ≤
73 D + 347` and `gtPrivateCoinUpperBound` takes `K = 347` (the plan's `446` was looser). The
Newman hypothesis is `card_mul_card_lt_exp_newman`: `4^n ≤ exp(32/9)^n < exp(32 (n + 1)/9)`,
using `1 + 32/9 ≤ exp(32/9)`. `gt_privateCoin_lowerBound` and `gt_privateCoin_lowerBound_log`
carry the lower bounds to private coins. `gt_publicCoin_lowerBound_log` takes `0 < n` and
`ε < 1/2`, which settles the Stage 1 MINOR F1; the checks show that `ε = 1/2` breaks it.
`gt_publicCoin_theta` uses the explicit cost `72 ⌈log₂ (n + 1)⌉ + 337` in place of the planned
`145 (⌈log₂ (n + 1)⌉ + 3)`, and adds `72 ⌈log₂ (n + 1)⌉ + 337 ≤ 72 log₂ n + 409`
(`clog_succ_le_logb_add_one`, through `2^{⌊log₂ n⌋} ≤ n`). `gt_separation` adds that the
private-coin cost is below `n + 1` for `n ≥ 2048`; the checks show that it is not at `n = 1100`.
The Stage 1 MINOR F2 is settled by `gtPublicCoinUpperBound_sublinear` in
`CommunicationComplexityChecks/GreaterThan.lean`, which quantifies over every fixed `k`.

## 5. Schedule and parallel tracks

```
Stage 1 (plan) ─┬─ Stage 2 (deterministic) ──┐
                ├─ Stage 3 (discrepancy) ────┼─ Stage 5 (integration)
                └─ Stage 4 (noisy search) ───┘
```

Wave 1 runs Stages 2, 3 and 4 in parallel, one worktree and branch each. They touch disjoint
new files. The shared files are append-only: the umbrella imports, the checks imports, and
`.lean-loop` targets. Stage 4 is the long pole. Wave 2 is Stage 5.

## 6. Constants

| Quantity | Value |
| --- | --- |
| hash bits per test | `t = 7`, error `1/128` per test |
| bad step | some test wrong, probability `≤ 3/128 ≤ 1/32` |
| tree depth | `D = ⌈log₂ (n + 1)⌉` |
| steps for error `2^{-k}` | `T = 3D + 4k + 6` |
| public-coin cost | `24T + 1 = 72D + 96k + 145`, so `K = 145` |
| discrepancy | `2/√n` under the first-difference distribution |
| public-coin lower bound | `(1 − 2ε)² n ≤ 4^{c+1}`; at `ε = 1/3`, `c ≥ (log₂ n)/2 − 1 − log₂ 3` |
| Newman | public error `1/4`, `δ = 1/12`, `t = 1024 (n + 1)` |
| private-coin cost | `73 D + 347 ≤ 347 (D + 1)` at error `1/3` (planned: `≤ 446 (D + 1)`) |

## 7. Validation and completion gates

- `lake build --wfail` passes with no warnings.
- Every target uses only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, and no proof relies on `x / 0 = 0` or `logb 2 0`.
- The pinned statements do not change.
- Each stage adds checks in `CommunicationComplexityChecks/`. They exercise its hypotheses at
  small `n`, including `n = 0` and `n = 1`, and a concrete protocol run where feasible.

## 8. Risks

- **The walk** is the largest piece. The tree distance needs the deepest common ancestor.
  Mitigation: represent nodes as paths (`List Bool`) so that the ancestor is a common prefix, or
  keep `(ℓ, b)` with an explicit ancestor-depth function and the characterization
  `j* ∈ I(ℓ, b) ⇔ j* / 2^{D−ℓ} = b`. Prove the three potential lemmas by cases on the node type.
- **Seed plumbing.** Transporting between `Fin m` and tuples of seeds, and splitting
  `Fin (T + 1) → Ω` in the tail bound. Mitigation: `Fin.consEquiv`/`Fin.prod_univ_succ`, and the
  existing patterns in `Randomized/Amplification.lean` (`repeatDist`) and
  `equality_hasOneSidedPublicCoin`.
- **The bias identity** regroups a double sum by depth and prefix. Mitigation: define `ν` as a
  sum over depths of indicators, and regroup with `Finset.sum_fiberwise` over `pre (d + 1)`.
- **Edge cases** `n = 0` (`D = 0`, the root is a leaf) and `n = 1`. The targets are stated for
  every `n`, so the stages must handle them, by special cases where convenient.
