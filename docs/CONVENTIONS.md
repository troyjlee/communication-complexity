# Conventions

These conventions bind every module of the library. They were fixed in Milestone 0 of
[`COMMUNICATION_COMPLEXITY_PLAN.md`](plans/COMMUNICATION_COMPLEXITY_PLAN.md). A change requires
updating this file and saying why. Sections marked *(Milestone N)* fix interfaces that are
not yet implemented.

## Toolchain and build

- Lean `leanprover/lean4:v4.35.0-rc2` with mathlib commit
  `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The neighboring projects use the same pin. The
  pin lives in `lakefile.toml`, and `lake-manifest.json` is committed. Upgrade deliberately, in a
  change of its own.
- `lake build --wfail` must pass. `autoImplicit` is disabled in both libraries.
- No `sorry`, `admit`, `axiom` declarations, `native_decide`, `implemented_by`, `extern`, `unsafe`,
  or `debug.skipKernelTC`. Kernel-checked `decide` is fine. Central results may depend only on
  `propext`, `Classical.choice` and `Quot.sound`.
- `CommunicationComplexity` is the library. `CommunicationComplexityChecks` holds examples and
  sanity checks, and nothing in the library imports it.
- No dependencies on sibling directories or absolute paths.

## Namespaces and modules

- The root namespace is `CommunicationComplexity`. Material specific to Zhang's paper lives in
  `CommunicationComplexity.GraphConnectivity`.
- Generic permutation, probability and analysis notions live in `CommunicationComplexity` under
  `Combinatorics/`, `Probability/` and `Analysis/`. Their statements do not mention communication
  problems, so they can be upstreamed later.
- Core protocol and rectangle modules never import `GraphConnectivity` or entropy modules.
- The module layout follows plan §5. Docstrings of paper-specific declarations cite the section or
  lemma of the paper.

## Problems and promises

- `Problem X Y` has a promise `domain : Set (X × Y)` and an answer `value : X → Y → Bool`.
  `Problem.total f` has `domain = Set.univ`.
- `value` is arbitrary outside `domain`, so every correctness notion quantifies over
  `(x, y) ∈ P.domain` only.
- *(Later)* Search problems will use a specification `R : X → Y → O → Prop`. Protocol datatypes
  are therefore generic in the output type `O`.
- A local reduction `Problem.Reduction P Q` consists of maps `mapA : X → X'` and
  `mapB : Y → Y'` that send valid inputs to valid inputs and preserve answers. It comes with
  identity and composition, and with the reductions `ofRestrict` (strengthening the promise) and
  `ofComap` (pulling back along local maps; relabeling by equivalences is the special case of
  maps in both directions). Reductions transfer to complements (`Reduction.compl`) and swapped
  problems (`Reduction.swap`).
- Each model proves its own monotonicity along reductions (`HasCover.of_reduction`,
  `HasCertificates.of_reduction`, `HasProtocol.of_reduction`). It also proves its behaviour under
  input swapping (`*_swap_iff`) and output complementation (`*_compl_iff`). For public output,
  swapping the parties changes nothing. Models with a designated output owner also swap the
  owner. The receiver convention is symmetric (`hasReceiverProtocol_swap_iff`). One-way from
  Alice becomes one-way from Bob (`hasOneWayProtocol_swap_iff`, `HasOneWayProtocolFromBob`).
  Under complement, one-sided error on value `b` becomes one-sided error on value `!b`.
  Distributional laws push the input distribution forward along the reduction or along
  `Prod.swap`.

## Booleans and propositions

- Problem answers and protocol outputs are `Bool`. Mathematical properties are `Prop`. `decide`
  connects them, using a `Decidable` instance. For example, `BConn` uses
  `decide (IsFullCycle (b⁻¹ * a))`, and `bconn_value_eq_true_iff` converts back.
- Certificate checks are `Prop`-valued. Local computation is free, so checks need not be
  decidable.

## Rectangles and covers

- A rectangle is an unbundled pair `A : Set X`, `B : Set Y`, whose points are `A ×ˢ B`. Counting
  arguments use a `Finset` of inputs against `Set` rectangles, so there are no separate `Finset`
  rectangles. `exists_eq_prod_iff` is the cross-pair characterization of products.
- `A × B` is `b`-monochromatic for `P` (`IsMonoRect P b A B`) when every **valid** point of
  `A ×ˢ B` has value `b`. Invalid points are unconstrained. Never intersect a rectangle with the
  promise, because the result is generally not a product.
- `IsCover P b R` says that the family `R` of `b`-monochromatic rectangles contains every valid
  input with value `b` in its union. The family may be indexed by any type. `HasCover P b k` uses
  `R : Fin k → Set X × Set Y`, and `IsCover.hasCover` reindexes a finite family. For finite input
  types, `coverNumber P b` (`C_b(P)`) is the least such `k`. `hasCover_card`, a cover by
  singletons, shows that one exists. An empty accepting set has `C_b = 0`
  (`coverNumber_eq_zero_iff`).
- Partitions induced by protocol trees are kept distinct from arbitrary rectangle partitions.
- A `b`-fooling set on a promise (`IsFoolingSet`) requires each pair of distinct elements to have
  a cross pair that is valid and has value `!b`.
- The counting bound (`card_le_mul_of_isCover`) phrases "a rectangle contains at most `M` points
  of `S`" without decidability: every subset of `S` inside the rectangle has at most `M`
  elements.

## Certificates and nondeterminism

- `CertificateSystem P b c` has checks `checkA : X → (Fin c → Bool) → Prop` and `checkB`. For
  every valid `(x, y)`, `P.value x y = b` holds iff some certificate `w` passes both checks.
  `HasCertificates P b c := Nonempty (CertificateSystem P b c)`.
- `N₁` accepts the value `true` and `N₀` accepts `false`. The paper's `𝐍(bConn_N)` is `N₁`,
  which certifies connectivity.
- Numerical results start as predicates. A lower bound has the form
  `∀ k, HasCertificates P b k → L ≤ k`, and an upper bound has the form
  `∃ k ≤ U, HasCertificates P b k`. Once `N_b(P)` is the least cost, these say `L ≤ N_b(P)` and
  `N_b(P) ≤ U`. By `HasCertificates.mono`, `HasCertificates P b k ↔ N_b(P) ≤ k`.
- Minimal costs over finite input types use `Nat.find`, after existence is proved:
  `coverNumber`, `certComplexity` (`N_b`) and `detComplexity` (`D`), with `[Finite X]` (and
  `[Finite Y]`) arguments. Infinite input types would use `WithTop ℕ`, never a minimum over an
  empty set that silently returns `0`.
- `hasCertificates_iff_hasCover` says that `b`-certificates of length `c` are the same as
  `b`-covers by `2 ^ c` rectangles. Hence `N_b(P) = Nat.clog 2 (C_b P)`
  (`certComplexity_eq_clog_coverNumber`), which equals `Nat.clog 2 (max 1 (C_b P))`
  (`certComplexity_eq_clog_max`). Complement duality is `N_b(P.compl) = N_{!b}(P)`.
- The operational model (`NondetProtocol`, `HasNondetProtocol`) guesses `m` bits and then runs a
  public-output protocol of depth `d`. It charges `m + d`. Certificates of length `c` give cost
  `c + 2` (`hasNondetProtocol_of_hasCertificates`), and cost `c` gives certificates of length `c`
  (`hasCertificates_of_hasNondetProtocol`). So `N_b ≤ nondetComplexity ≤ N_b + 2`, and the lower
  bounds hold in both models.

## Protocols and outputs

- A deterministic protocol (`Protocol X Y O`) is a finite binary tree with three constructors:
  `output o`, `alice f next` with `f : X → Bool`, and `bob g next` with `g : Y → Bool`. The
  speaker's bit `β` selects the subtree `next β`. Cost is the syntactic depth, which bounds every
  transcript's length (`length_transcript_le_depth`). A comparison with the semantic maximum over
  executions would first normalize away unreachable branches; nothing so far needs it.
- `HasProtocol P c` says that some protocol of depth at most `c` computes `P.value` on every
  valid input. `detComplexity` is `D(P)`. Transcript fibers are products and determine the
  output. A tree of depth `d` has at most `2 ^ d` paths. Together these give `N_b(P) ≤ D(P)`
  (`certComplexity_le_detComplexity`).
- The core model has public output leaves, where the transcript determines the output. Local
  output is a separate model (`LProtocol`), whose leaves are `outA f` or `outB g`.
  `ReceiverOutputs` is the paper's convention that only the receiver of the last message outputs.
  The complexities are named by predicate: `HasProtocol` for public output,
  `HasReceiverProtocol`, and `HasOneWayProtocol`. Public output converts to receiver output at no
  cost, and receiver output converts to public output with one extra bit.
- One-way (`IsOneWay`) restricts who speaks: only Alice sends, and Bob outputs. It places no
  restriction on depth.
- *(Later)* Rounds are counted in a message model with explicit message boundaries, never by tree
  depth.
- Randomized protocols draw seeds from `Fin n` with a `FinDist`, the same finite-probability
  interface as the entropy development, which also bridges from `PMF`.
  - Public coins (`HasPublicCoinProtocol`): one deterministic protocol per seed, with every
    supported seed of depth `≤ c`.
  - Private coins (`HasPrivateCoinProtocol`): one protocol on `X × Fin nA` and `Y × Fin nB` with
    independent seeds.
  - One-sided error (`HasOneSidedPublicCoinProtocol P b ε c`): errors are allowed only on valid
    inputs of value `b`.
  - Distributional error (`HasDistributionalProtocol`): taken under an input distribution `ν`,
    which must be supported on valid inputs. Without that, answers outside the promise would
    count.

  Worst-case error is over valid inputs only. Private coins are simulated by public coins at equal
  cost and error, and coin fixing gives the easy direction of Yao's principle.

## Textbook bounds (Milestone 7)

- Repetition runs protocols in sequence (`Protocol.bind`, `Protocol.seqAll`) and combines their
  public outputs. Costs add.
  - Seeds of `k` repetitions are tuples `Fin k → Fin n` with the product law `FinDist.pi`,
    transported to `Fin (n ^ k)` by `finFunctionFinEquiv`.
  - Only communication is counted. Amplification makes no claim about rounds.
- Majority amplification is stated for `0 < ε ≤ 1/2`, with the explicit error
  `2ε (4ε(1-ε))^t`. One-sided amplification needs no condition on `ε`.
- Matrices of total problems are 0/1 matrices over a field (`boolMatrix F f`). Rank bounds are
  stated with `Nat.clog`, so no real logarithm of `0` arises. Promise problems have no single
  matrix and are not covered.
- Discrepancy uses signs `sgn true = 1`, `sgn false = -1`. A discrepancy bound is a predicate on
  all rectangles (`DiscBound P ν γ`), not a supremum.
- Minimax is for finite `X`, `Y`. Distributions in it are supported on valid inputs, matching
  `HasDistributionalProtocol`.
- Newman's theorem fixes `t` seeds by a union bound over all of `X × Y`. Its elementary
  Chernoff bound needs `ε + δ ≤ 1/2`.
- Aho–Ullman–Yannakakis is for total problems (`P.domain = Set.univ`). It uses certificate
  systems as indexed rectangle covers.
- `disjointness n` takes subsets `Finset (Fin n)`, and its value `true` means disjoint. Its
  deterministic lower bound `n + 1` needs `n ≥ 1`: `DISJ_0` is constant, with `D = 0`.
- `IsDetFoolingSet` bounds protocol leaves, so it gives `D` directly. Its elements may have both
  values, and only pairs with equal values need a separating cross pair. `IsFoolingSet` bounds
  rectangle covers, so it gives `N_b`.

## Events and corruption

- Event probabilities are `FinDist.eventMass μ S` for arbitrary sets `S`, defined with
  `Set.indicator`; proofs use classical decidability internally.
- `CorruptionBound P ν b δ M` is a predicate on all rectangles, like `DiscBound`. Its finite
  maximum form is `maxAlmostMonoMass`. Here `M` is a probability bound, not a bit count.
- Rectangles stay products `A ×ˢ B`. Intersecting one with a promise is not a rectangle, so a
  promise is handled by requiring `ν` to be supported on `P.domain`.
- Corruption bounds are stated in exponential form `ν(f = b) - ε - ε/δ ≤ 2^c · M`. The
  logarithmic form assumes the left side is positive.

## Randomized Disjointness

- The hard distribution lives on `Pt k = Fin (4k - 1)` for `k ≥ 1`; definitions that need
  nonempty supports take `hk : 1 ≤ k` explicitly. `true` means disjoint, as in
  `Examples.disjointness`.
- A partition is `(T, i)` with `|T| = 2k - 1` and `i ∉ T`: Bob's side is `T`, Alice's side is
  `(insert i T)ᶜ`, and `flip` exchanges them. Densities are stored as counts (`row`, `col`); the
  common denominator `C(2k-1, k)` and the constant fiber sizes cancel against the normalization
  `compatCount_mul_card_slice`, so random partitions are normalized finite sums rather than
  `FinDist`s.
- The constants (`δ = 1/38`, error `1/156`, `81` runs, `κ = g/8` with `g = 1 - h(1/4)`) are the
  plan's targets. `κ = denseExponent` is explicit; a threshold `k₀ ≥ 1` is only proved to exist
  (`exists_logb_two_mul_add_one_le`), and the asymptotic statements quantify both
  existentially.
- Reused rather than rebuilt: coin fixing (`HasPublicCoinProtocol.hasDistributional`), majority
  amplification, `HasPublicCoinProtocol.of_reduction`, the private-to-public simulation, uniform
  entropy and subadditivity (`entropy_law_unif_of_injective`, `entropy_law_pi_le`),
  `FinDist.uniform`, `FinDist.mix` and `eventMass_uniform`. New general lemmas:
  `card_powersetCard_filter_subset_disjoint` (forced-in, forced-out subset counts),
  `FinDist.entropy_bool`, and the support lemmas in `Probability/Events.lean`.

## Sign matrices and the square-root-rank bound

- `signMatrix f` has entries `±1` with `true ↦ 1`, matching `sgn`. Its real rank is the rank in
  Lovett's bound; it differs from the rank of the `0/1` matrix `boolMatrix ℝ f` by at most one,
  and it is not sign-rank.
- `DiscAtLeast f δ` quantifies over all `σ : FinDist (X × Y)` and is vacuous on empty input
  types. It is stated with `Set` rectangles through `signedRectMass` and bridged to `rectBias`
  and `DiscBound`.
- `Bounds/SqrtRankInterfaces.lean` pins, with `Iff.rfl` theorems, the statements that the stages
  of `LOVETT_RANK_PLAN.md` hand to each other. Stages were written in parallel against these pins
  and `Bounds/SqrtRankMain.lean` discharges every one of them. Conditional lemmas
  (`*_of`, `*_of_ingredients`) take pinned `Prop`s as hypotheses; the final theorems take none.
- Conditioning (`FinDist.cond`) and rebalancing (`FinDist.rebalance`) take proofs of positive
  mass as arguments. Potentials and ratios are multiplied out, so no statement divides by a
  quantity that may vanish.
- The protocol recurrence `D (⌊3k/4⌋) + 2 q(k) + 2 ⌈log₂(k+1)⌉ + 16 ≤ D k` is the coordinator's
  explicit form of the plan's `O(q(k) + log(r+1))` per phase; the proof uses `14` bits fewer.
- Gaussian integration (`stdGaussian`) appears only inside the rank–discrepancy proof; finite
  input distributions are `FinDist` throughout.

## Randomized connectivity (Zhang, Section 5)

- `GraphConnectivity/RandomizedInterfaces.lean` pins the statements of `RANDOMIZED_CONNECTIVITY_PLAN.md` with `Iff.rfl` theorems, and `GraphConnectivity/RandomizedMain.lean` discharges them.
  - Theorem 5.1 is `bconnRandomizedLowerBound`, and Theorem 1.2 is `connRandomizedLowerBound`.
  - The conditional steps (`lemma53_of`, `lemma52_of_lemma53`, and the `*_of` lemmas of `RandomizedLowerBound.lean`) take pinned `Prop`s as hypotheses. The final theorems take none.
- `BConn n` counts one side, so the paper's `N = 2n`.
- The error bound is `a · n · log₂ (min ε⁻¹ n)`, for `0 < ε < 1/3`.
  - `a` and `n₀` are chosen before `ε`, so `ε` may depend on `n`.
- `rejectMass μ ν` is the paper's `Δ(Q)` for the product `Q = μ ⊗ ν`.
- `connRecBound K δ n` is the paper's `S'_{n,δ}`, with `log log n` replaced by `E(n)`.
  - It equals `S'_{n,0} + √δ · R_n` with `R_n ≥ 0`. This is how footnote 15 (concavity) is handled.
- Lemma 5.2 is stated for every product distribution, so the maximum `S_{n,δ}` is never formed.
- Lemma 5.3 is stated for `n + 1` vertices, because `shrink` maps `Perm (Fin (n + 1))` to `Perm (Fin n)`.
  - It uses one good event `G = {b ∈ B*, a ∈ A*(b)}` in place of the paper's indicators `I` and `J`.
- Theorem 5.1 is derived from the corruption bound (`HasPublicCoinProtocol.corruption_le`) under the uniform distribution on all pairs. It does not use transcript entropy and mutual information.
  - Larger errors are reduced to `ε ≤ n^{-10}` by majority amplification.
- Constants:
  - `K = 4` in the weighted Lemma 4.6;
  - `K = 7` in Lemmas 5.3 and 5.2;
  - `δ = n^{-8}` in the small-error case;
  - small-error threshold `2^12100` for `a = 1/5`;
  - `a₀/5670` for all errors;
  - a further factor `1/16` for `Conn (Fin N)`.
- Conditioning uses `FinDist.cond` only on events of positive mass.
  - Logarithms of fiber sizes are bounded only at support points, where the fiber is nonempty.

## Permutations and the size parameter

- Permutations of `Fin n` are written `Equiv.Perm (Fin n)`, without an abbreviation. In mathlib
  `b⁻¹ * a` is the composite `b⁻¹ ∘ a`, which is the paper's `b⁻¹ a`.
- `BConn n` counts the vertices on **one side**. The paper's `bConn_N` has `N = 2n` vertices, and
  statements in `n` translate to statements in `N` with changed constants.
- `IsFullCycle σ := σ.IsCycleOn Set.univ`. It is decidable through
  `isFullCycle_iff_forall_sameCycle`. The identity of `Fin 1` is a full cycle.
- On `Fin 0` every permutation is a full cycle vacuously, so `BConn 0` accepts its only input.
  This case lies outside every target statement: the lower bound is for `n ≥ n₀`, and Lemma 4.6
  requires `n ≥ 2`, as Lemma 4.3 does.
- `InCyclicOrder σ w x y` says that `w, x, y` are distinct and that, starting at `w` and applying
  `σ`, `x` is reached strictly before `y` within `Fintype.card α` steps. This is the paper's
  "`(w x y)` along `σ`", and the orientation follows `σ`, not `σ⁻¹`. **It is used only for full
  cycles.** On a shorter orbit the traversal wraps around and both orientations can hold, as
  for `(0 1 2)` on `Fin 5`. Every statement involving it must assume that `σ` is a full cycle.
- `compatibleSet A b x y` is the paper's `𝒲_{(x,y)}(b)`, with `A : Finset (Equiv.Perm (Fin n))`.
- Vertex deletion: `spliceOut e u v : {x // x ≠ u} ≃ {y // y ≠ v}` sends `x ↦ e x`, except that the
  point sent to `v` goes to `e u` instead. If `a u = v` it is the restriction `a_{(u,v)}`, and it
  is the shortcut `b_{(u,v)}` for any `b`. Constructions are done first on subtypes. Only then are
  they renamed to `Fin n`, by `finSuccAboveEquiv`, using equivalences that depend only on the
  deleted vertices.
- Lemmas 4.4–4.5 are stated from `BConn (n + 1)` to `BConn n`. This avoids `n - 1` and makes the
  boundary case (one vertex per side) `n = 0`. `shrink u v` is the composite of splicing and
  renaming.
- The 3-cycle `u ↦ w ↦ z ↦ u` is written `swap u z * swap u w`. Its inverse is `u ↦ z ↦ w ↦ u`.

## Logarithms and real arithmetic

- Costs and cardinalities are natural numbers. Entropy and analytic estimates are real numbers.
- Real logarithms are `Real.logb 2`. Bit counts use `Nat.clog 2` and `Nat.log 2`. Bridges
  between them will be collected in `Analysis/Logarithms.lean`.
- Lean defines `x / 0 = 0` and `Real.logb 2 0 = 0`. No statement may rely on these values.
  Hypotheses such as `2 ≤ n` and `A.Nonempty` make divisions and logarithms meaningful.
- The paper's `O(log log n)` becomes `K * logLogError n`, where
  `logLogError n = 1 + log₂ (log₂ (n + 2))` and the single constant `K` is uniform in all other
  parameters.
- Asymptotic results have explicit quantifiers, `∃ c > 0, ∃ n₀, ∀ n ≥ n₀, …`.
  `Asymptotics.IsBigO` forms are derived from them. An asymptotic inequality is never required
  at every small input size.

## Information complexity

- `Information/Interfaces.lean` pins the statements of `INFORMATION_COMPLEXITY_PLAN.md` with
  `Iff.rfl` theorems, and `Information/Main.lean` discharges the last one
  (`disjInformationLowerBound`); `informationTargets` collects all five. The conditional steps
  of `Information/DisjointnessInfo.lean` (`*_of`) take pinned `Prop`s as hypotheses. The final
  theorems take none.
- Mutual information is defined through conditional entropy:
  `I(X; Y) = H(X) − H(X | Y)` and `I(X; Y | Z) = H(X | Z) − H(X | (Y, Z))`, in bits. There is
  no separate sum of `log (p / (p q))` terms.
- `hellingerSq p q = 1 − ∑ √(p q)` and `tvDist p q = (∑ |p − q|) / 2`. `bitMix p q` is a uniform
  bit together with a sample from `p` or `q`, and `I(p, q)` in the plan means
  `mutualInfo (bitMix p q) Prod.fst Prod.snd`.
- `klDiv p q = ∑ p log₂ (p / q)` in bits. It is meaningful only when the support of `p` lies in
  that of `q`, and every theorem about it assumes this.
- Transcripts include the public seed: `fullTranscript π c r x y = (r, first c bits)`, of type
  `Fin m × Transcript c`. A supported seed of a cost-`c` protocol has depth at most `c`, so the
  cut keeps every bit. With the seed in the transcript, the laws factor into a part for each
  player, and no private-coin protocol has to be built. Private coins follow from
  `HasPrivateCoinProtocol.hasPublicCoin`.
- The Disjointness argument runs on bit vectors (`disjBits n`); `true` means disjoint, as in
  `Examples.disjointness`. The hard distribution `hardDistInfo n` draws i.i.d. triples
  `(d, x, y)`: `d` uniform, then `x = 0` and `y` uniform if `d = false`, and `y = 0` and `x`
  uniform if `d = true`.
- The embedding into AND uses no new protocol: for each coordinate and pattern of the others it
  forms the factored family of transcript laws, defined for all four input bits.
- One-way protocols (`HasOneWayPublicCoinProtocol`) are `LProtocol`s with `IsOneWay`, from Alice
  to Bob. `binEntropyBits` is the binary entropy in bits, evaluated only on `[0, 1]`.
- Constants: `(1 − 2ε)² / 16` per coordinate, `n/144` for Disjointness at `ε = 1/3`, and
  `n (1 − h(ε))` for INDEX, with `1/15 < 1 − h(1/3)`.
- Conditioning is on events of positive mass only, and no proof relies on `x / 0 = 0`,
  `logb 2 0` or `√` of a negative number.

## Bounded rounds (Zhang, Sections 6–7)

- `Rounds/Interfaces.lean` pins the statements of `BOUNDED_ROUNDS_PLAN.md` with `Iff.rfl`
  theorems, and `Rounds/Main.lean` discharges the last ones; `roundsTargets` collects all eleven
  (eight target definitions, with `GraphPropRoundLowerBound` at four properties).
  The conditional steps (`*_of`) take pinned `Prop`s as hypotheses. The final theorems take none.
- **The round model** is the paper's: Alice speaks in round 1, the speakers alternate, messages may
  be empty, and only the receiver of round `r` outputs. `LProtocol.IsRoundProtocol r π` is
  `π.WithinRounds false r ∧ π.OutputBy (decide (r % 2 = 1))`. A path may end early; the receiver of
  round `r` still outputs. One-way protocols are one-round protocols
  (`LProtocol.IsOneWay.isRoundProtocol_one`).
- `HasRoundPublicCoinProtocol P r ε c`: a seed distribution with an `r`-round `LProtocol` of depth
  at most `c` for each supported seed, and worst-case error at most `ε` on valid inputs. Private
  coins are not treated.
- **`IP∘PC_{n,r}`**: `permAct σ w = w ∘ σ⁻¹`, and `chainPerm f = f (r−1) * ⋯ * f 0`, so round
  `i + 1` of the paper is index `i`. Alice holds the pairs of odd rounds, Bob holds `X`, `Y` and
  the pairs of even rounds. `U_0 = (X, Y)` and `U_i = (A_i, B_i)` (`ipPcU`, `ipPcPi`); the owner of
  `U_i` sends in round `i` (`ipPcOwner`).
- `cycleCount σ` counts the classes of `Perm.SameCycle`, fixed points included (the paper's
  `cyc`). Mathlib's `cycleType` omits fixed points and is not used.
- **Histories.** Every conditioning is a fiber of a history `H : Ω → ι` under the uniform law:
  `condAt H ω` is the uniform law on `{H = H ω}`, which has positive mass. `RectFibers H` is the
  cut-and-paste property, and `IsRoundHistory H` says that each `H i` refines the previous
  conditioning by data of the sender of round `i`. The paper's appeals to the rectangle property
  are `law_condAt_eq_of_refines` (refining by one party leaves the other party's laws unchanged)
  and `law_pair_condAt_eq_prod`.
- `ipPcHist π i` is the paper's `(Γ_{i−1}, M_i)`, and `ipPcFullHist π i` adds the virtual messages
  `M̂_{≤ i}` (Section 7.2). `M̂_i = ⌊−log₂ q⌋₊` is evaluated only at the outcome's own value, whose
  conditional probability `q` is positive.
- Divergences are written without logarithms of probabilities where possible: `2^{D₂}` is
  `4^n ∑ P²` (`collisionAt`), `D∞ ≤ d` is `(n!)² Q(p) ≤ 2^d`, and `D₁ = log₂((n!)²) − H(Q)`
  (`infoLoss`).
- `r = o(log n)` is the hypothesis `r ≤ b log₂ n` for an existential `b > 0`. Constant error is a
  quantifier `∀ ε < 1/2`; no amplification is used.
- Constants: `K = 2` in Claim 7.4, `K = 4` in Lemma 7.3, `K₁ = 6` in the step inequality; weak
  bound `a = 1/4`, `b = 1/28`; Theorem 7.1 `a = (1 − 2ε)/32`, `b = 1/28`,
  `n₀ = max 2 (⌈72900/(1/2 − ε)²⌉₊ + 1)`; factors `1/208` (`IP∘PC` to `bConn`), `1/16` (`bConn` to
  connectivity), `n = ⌊N/(64r + 42)⌋` in Theorem 6.2, and `r = 2p − 1` with a factor `1/4` for
  streaming.
- `GraphProp V Q` has Alice's and Bob's graphs on `V`, the promise that their edge sets are
  disjoint, and value `decide (Q (G ⊔ H))`. Planarity is out of scope.
- `log₂ n` appears in a denominator only with `n ≥ 2`, and no proof relies on `x / 0 = 0` or
  `logb 2 0`.

## Greater-than (`GREATER_THAN_PLAN.md`)

- `GreaterThan/Interfaces.lean` pins the six targets with `Iff.rfl` theorems, and
  `GreaterThan/Main.lean` discharges the last one; `gtTargets` collects all six.
- `greaterThan n : Problem (Fin (2 ^ n)) (Fin (2 ^ n))` is total with value `decide (y < x)`:
  inputs are numbers, and `true` means that Alice's number is larger. The proofs read bits as
  `x.val.testBit i` and high parts as `x.val / 2 ^ j`.
- `D = ⌈log₂ (n + 1)⌉` is the depth of the dyadic tree over the candidate positions of the first
  differing bit. `n = 0` (one input, constant `false`) and `n = 1` are covered by every theorem
  that does not exclude them; `N₁ = n` needs `n ≥ 2`, since `N₁(GT_1) = 0`.
- **Error and cost.** Public-coin errors are `(1/2)^k`; the explicit cost is
  `72 D + 96 k + 145` (`gt_hasPublicCoin_explicit`), so `K = 145` in the pinned form
  `K (D + k + 1)`. Each walk step runs three one-sided hashed prefix tests, each of `t = 7` hash
  bits and one answer bit; `T = 3D + 4k + 6` steps and a final bit cost `24 T + 1`.
- **Private coins** use Newman with public error `1/4`, `δ = 1/12` and `t = 1024 (n + 1)` seeds,
  for cost `73 D + 347` (`gt_hasPrivateCoin_explicit`), so `K = 347`.
- **The lower bound** is pinned without logarithms, as `(1 − 2ε)² n ≤ 4^{c+1}` for `ε ≤ 1/2`,
  and holds for every `n`. Its logarithmic form needs `n > 0` and `ε < 1/2`
  (`gt_publicCoin_lowerBound_log`); no proof relies on `logb 2 0` or `x / 0 = 0`. The hard
  distribution `gtHardDist n hn` puts the first differing bit at a uniform depth (weight
  `2^{d+1}/(n 4^n)` per pair) and needs `0 < n`; its discrepancy bound is `2/√n`.
- **Seeds.** A walk of `T` steps draws `T` independent step seeds (`FinDist.pi`), transported to
  `Fin m` by `Fintype.equivFin`. The tail bound `E[2^{#bad}] ≤ (1 + p)^T`
  (`FinDist.sum_pi_two_pow_badCount_le`) holds for any process driven by independent seeds.

## Partition number (`PARTITION_PLAN.md`)

- `Partition/Interfaces.lean` pins the seven targets with `Iff.rfl` theorems, and
  `Partition/Main.lean` discharges the last three; `partitionTargets` collects all seven. The
  conditional step `simulation_lowerBound_of` takes the pinned `ThicknessLemma` and
  `ProjectionLemma` as hypotheses. The final theorems take none.
- **Partial assignments** are `ι → Option α`: certificates (`Consistent`, `width`), and the
  projections of the simulation. Points are total functions on one fixed index type, and the
  paper's `A_I ⊆ [m]^I` is `proj I A`, the image of `A` under `restrictTo I`. So sets on different
  coordinate sets live in one type, and no dependent types are needed. Facts about projections
  used by several stages live in `Partition/Projections.lean`.
- **Degrees.** `avgDeg I i A = |A_I| / |A_{I∖{i}}|` is a real quotient. It is unfolded only with
  `A` nonempty, so the denominator is positive, and is cleared with `le_div_iff₀` or
  `div_lt_iff₀`. The Thickness Lemma's threshold `d / (2|I|)` is compared with other thresholds
  only for `I ≠ ∅`; `I = ∅` is a separate base case.
- **Deficiencies are cardinalities.** `α(A') ≤ α(A) + 1` is `|A_I| ≤ 2 |A'_I|`, and
  `β(B_I) ≤ N²` is `(2^m)^{|I|} ≤ 2^{N²} |B_I|`, so no conclusion is met through `log₂ 0`.
- **Sampling** is with replacement: a sample is `j : Fin s → Fin m`, with `U = image j`, and every
  probability is a count over `Fin s → Fin m` (`Fin.consEquiv` adds one draw). Counting is in `ℕ`:
  deficiencies `2^m ≤ 2^K |W|`, and `(1 − N^{−3})^{N^7} ≤ 2^{−N^4}` in place of `e^{−N^4}`.
- **Bits.** `bitEncode h f` reads symbol `i` from the bits `(i, t)`, `t < s`, decoded by
  `h : (Fin s → Bool) → α`. The lower bound `P^dt(f) ≤ P^dt(bitEncode h f)` needs `h`
  surjective; `exists_surjective_bits` gives one with `s = ⌈log₂ |α|⌉`
  (`ptrBits k = ⌈log₂ (2k² + 2)⌉` for the pointer alphabet).
- **`Ω̃` is explicit.** The polylogarithmic factors are `(log₂ log₂ χ)²` in Theorem 1 and
  `(log₂ log₂ χ₁)³` in Theorem 2, and `K ≤ log₂ χ` keeps the family infinite and every logarithm
  positive. Logarithms are taken only of numbers proved positive (`χ_b ≥ N^20` for nonconstant
  functions, `N ≥ 5`); no proof relies on `x / 0 = 0`, `logb 2 0` or natural subtraction
  underflow.
- **Thresholds and constants.** The Projection Lemma holds for `N ≥ 5` (`N₀ = 5`), the simulation
  for `N ≥ 5` with `c = 1/2`. The families are stated for `k ≥ 2`, and Theorems 1 and 2 use
  `k = 2^j` with `j = max 3 ⌈K⌉₊`, `c = 1/20000` and `c = 1/200000`.

## Number on the forehead (`NOF_PLAN.md`)

- `NOF/Interfaces.lean` pins the thirteen targets with `Iff.rfl` theorems, and `NOF/Main.lean`
  discharges the last three; `nofTargets` collects all thirteen. The conditional steps
  `gip_lowerBound_of`, `patternTensorBound_of` and `nofDisj_lowerBound_of` take pinned targets as
  hypotheses. The final theorems take none.
- **Separate types.** `NOF/` has its own problem type (`NOFProblem`) and protocol type
  (`NOFProtocol`), in namespace `CommunicationComplexity.NOF`. The two-party types are unchanged.
  `NofTwoParty` ties the models together through `NOFProblem.toTwoParty`, where Alice holds `x 0`
  and Bob holds `x 1`.
- **Players and inputs.** Players form an arbitrary type `ι`, finite where a statement needs it.
  Inputs are dependent tuples `x : ∀ i, X i`.
  - `Fin k` for GIP, equality and disjointness; `Fin 3` for Exact-`N`.
  - `Option (Fin p)` for pattern tensors: player `none` holds the table and player `some i` holds
    pointers.
- **Blindness.** A speaker's bit is a function of the whole input with a proof of `Blind i f`.
  `Blind` and `IsCylinder` are stated by agreement off `i`, not by `Function.update`, so the
  definitions need no `DecidableEq ι`.
- **Outputs and coins.** Public output at the leaves and blackboard communication, as in the core
  model. Randomized protocols use public coins only (`HasNOFPublicCoinProtocol`): seeds from a
  `FinDist` on `Fin n`, every supported seed of depth `≤ c`, error over valid inputs only.
- **Cylinder intersections** are sets, `C = ⋂ᵢ Sᵢ` with `Sᵢ` a cylinder in direction `i`.
  Discrepancy bounds are predicates over all cylinder intersections: `CylDiscBound P ν γ` for a
  distribution, and a bound on `cylMass ψ C` for a signed weight `ψ` (generalized discrepancy).
- **Averages.** The cube bound and the pattern-tensor bound use the uniform average `𝔼`
  (`Finset.expect`) and assume every `X i` nonempty, so no average is over an empty type.
  - The cube bound doubles every player except `i₀`. Corner `U ⊆ univ.erase i₀` is
    `Function.update (U.piecewise b a) i₀ z`.
- **Answers.** `gip` is `true` when the number of all-ones columns is odd. `nofDisj` is `true`
  when no column is all ones, so `true` means disjoint, as in `Examples.disjointness`.
- **Numbers.** Numerical results are predicates (`∀ c, Has… c → L ≤ c` and `Has… U`).
  Asymptotic targets quantify their constants existentially (`NofDisjLowerBound`,
  `ExactNUpperBound`).
- **Approximate degree.** `ApproxDegree/` holds material ported from the approximate-degree
  library [`approx-degree-or`](https://github.com/troyjlee/approx-degree-or) (version 0.1.0, and version 0.2.0 for
  `CubeReduction.lean`). Each module records its source
  file. It is copied and adapted to the pinned toolchain, never imported as a Lake
  dependency. It does not mention communication.

## Deterministic NOF disjointness (`NOF_DISJ_DET_PLAN.md`)

- `NOF/DisjDet/Interfaces.lean` pins the three targets (`DisjBlockDiscBound`,
  `BlockPairEstimate`, `NofDisjDetLowerBound`) with `Iff.rfl` theorems. The conditional steps
  `disjBlockDiscBound_of` and `nofDisjDet_lowerBound_of` (with `nofDisjDet_lowerBound_explicit_of`)
  take pinned targets as hypotheses. `NOF/DisjDet/Main.lean` discharges them, and
  `disjDetTargets` collects all three. Helpers live in sub-namespaces of
  `CommunicationComplexity.NOF.DisjDet`: `Blocks`, `BlockPair`, `Disc` and `Lower`.
- **Players.** The discrepancy bound uses players `Option (Fin p)`: `none` is the free player and
  `some j` are the `p` constrained players. Inputs are
  `DisjDet.Inp p U = Option (Fin p) → U → Bool`.
  The induction step removes player `some 0` (`drop`, `insert0`). The lower bound transfers to
  `nofDisj k n` along `(finSuccEquiv p).symm : Option (Fin p) ≃ Fin (p + 1)`.
- **Blocks.** Blocks are pairwise disjoint `Finset`s `B : I → Finset U` of one ambient universe,
  with a default input off the blocks, so the induction step's new blocks need no change of type.
  `validSet B y` is the support of the hard distribution, and averages over it are finite sums.
- **Squared form, no junk values.** `DisjBlockDiscBound` is [RY15] (7) squared and multiplied out,
  without square roots or divisions. Weights `1 / |A(x)|` and `1 / |Q|` appear only where the
  denominator is proved positive, and comparisons of square roots are done by comparing squares.

## Randomized NOF disjointness (`NOF_DISJ_RAND_PLAN.md`)

- `NOF/DisjRand/Interfaces.lean` pins the four targets (`GammaXorDiscBound`, `ParityApprox`,
  `NofDisjRandLowerBound`, `NofDisjQuarterLowerBound`), and `NOF/DisjRand/PartOneInterfaces.lean`
  pins the three statements inside Sherstov's induction (`GammaRecurrence`, `LambdaDecomposition`,
  `Claim416`), all with `Iff.rfl` theorems. The conditional steps `gammaRecurrence_of_claim416`,
  `gammaXorDiscBound_of` and `nofDisjRand_lowerBound_of` take pinned statements as hypotheses.
  `NOF/DisjRand/Main.lean` discharges them; `disjRandTargets` and `disjRandPartOneTargets`
  collect all seven.
- **Explicit forms.** Each conditional step also has an explicit form
  (`St.lambdaDecomposition_explicit`, `Ind.gammaRecurrence_explicit`,
  `Disc.gammaXorDiscBound_explicit`, `LB.lowerBound_explicit`, `Quarter.lowerBound_explicit`). It
  takes the body of the hypothesis at a given constant, written out inline, and concludes with a
  closed-form constant, with no existentials. `Main.lean` chains them: `c = 1/1024`,
  `c₀ = 40960001`, and `√n / (2^{77} k 2^k) − 1 ≤ c` (`nofDisjRand_lowerBound_explicit`).
- **Helpers** live in sub-namespaces of `CommunicationComplexity.NOF.DisjRand`: `Sym` (the
  symmetrization), `PA` (`ParityApprox`), `LB` (the lower bound), `P1` (part one's definitions:
  histograms, the distributions and `Γ`; and the Cauchy–Schwarz step), `An` (analytic estimates
  and Lemma 4.17), `St` (the statistics of Theorem 4.12), `Sim` (the simulation layer), `Ind`
  (Lemma 4.15), `C416` (Claim 4.16), `Disc` (Theorem 4.18 and Corollary 4.19) and `Quarter`
  (Stage A).
- **The block game.** Inputs are player-major, `Fin k → Fin m × Fin ℓ → Bool`, and
  `block x i` is the `i`-th block. Expectations under `γ^m` are weighted finite sums
  `Σ_x 1_C(x) ∏ᵢ γ(block x i) ∏ᵢ disjSign(block x i)`, with no probability monad. `disjSign` is
  `1` when the sets meet and `−1` when they are disjoint ([She13]'s `DISJ`).
- **Powers.** Statements avoid real exponents where they can. `GammaXorDiscBound` is a fourth
  power, and `GammaRecurrence` concludes a square. `Real.rpow` appears only with base `2` or a
  nonnegative base (`2^{c α² m}`, `n^{1/(k+1)}`, `(n / 4^k)^{1/4}`). ℕ subtraction in
  `GammaRecurrence` is the paper's `max{0, ·}`.

## Probability and entropy

- Where a distribution is uniform, interfaces avoid entropy. The entropy `ℍ(A)` of a uniform
  `A ∼ 𝒜` is written `log₂ |A|`, and expectations are finite averages.
- The library has one definition of finite probability and one of entropy, shared by the
  randomized and application modules. The entropy is self-written (see
  [`REUSE_AUDIT.md`](REUSE_AUDIT.md)).
- `FinDist Ω` is a distribution on a finite type with real weights `prob`, which are nonnegative
  and sum to `1`. Random variables are functions `X : Ω → α`, and `μ.law X` is the distribution
  of `X`. `FinDist.ofPMF` converts mathlib's `PMF` on a finite type.
- `shannon w = ∑ₐ negMulLog (w a) / log 2` is in bits and accepts any weight function.
  `FinDist.entropy μ = shannon μ.prob`. The entropy of `X` is `(μ.law X).entropy`.
- `FinDist.condEntropy μ X Y` is `H[X | Y] = ∑_y P(Y = y) · shannon (x ↦ P(X = x, Y = y) / P(Y = y))`.
  A value `y` with `P(Y = y) = 0` contributes nothing; its conditional weights are `0` by Lean's
  division convention, and its weight is `0`.
- `FinDist.unif Ω` is the uniform distribution on a nonempty finite type. A uniform element of a
  finset `A` is modelled as `unif {a // a ∈ A}`, and independent uniform pairs as `unif (ι × Ω)`.
- The available facts are the chain rule, `H[X | F X] ≤ E log₂ |fiber|`, Gibbs' inequality,
  concavity, subadditivity (`entropy_law_pair_le`, `entropy_law_pi_le`) and
  `condEntropy_le_entropy`. Each is proved on this finite interface.

## Target statements

`CommunicationComplexity/GraphConnectivity/Interfaces.lean` states the goals of later
milestones as `Prop`-valued definitions:

| Definition | Meaning | Milestone |
| --- | --- | --- |
| `BConnLowerBound` | `c n log₂ n ≤ N₁(BConn n)` for some `c > 0` and all large `n`; **proved** (`bconn_lowerBound`, `c = 1/5`) | 5 |
| `BConnUpperBound` | `N₁(BConn n) ≤ C n log₂ n` for all large `n`; **proved** (`bconn_upperBound`, `C = 2`) | 6 |
| `Theorem41` | both bounds; **proved** (`theorem41`) | 5–6 |
| `Lemma46` | the averaged bound on `log₂ (|𝒲| + 1)` with one constant `K`; **proved** (`lemma46`, `K = 4`) | 4 |

A milestone discharges a statement with a theorem whose type is the definition, for example
`theorem bconn_lowerBound : BConnLowerBound`. The `*_iff` theorems restate each definition by
`Iff.rfl`, so that `lean-loop` protects its text. `CommunicationComplexityChecks/Interfaces.lean`
checks the definitions on small cases and shows that the statements are not vacuous.

## Verification discipline

Every milestone must pass `lake build --wfail`, with an axiom check of its central results; the
`lean-loop` gate performs both. Cycle orientations, base cases and cost conventions also get
small kernel-checked examples. These examples supplement the proofs and never replace them.
