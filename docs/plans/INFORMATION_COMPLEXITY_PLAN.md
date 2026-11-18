# Information-theoretic lower bounds: formalization plan

Add an information-theory layer to the library and use it for two classical lower bounds:

- **INDEX** (Kremer–Nisan–Ron): a one-way public-coin protocol with error `ε ≤ 1/2` needs
  `n (1 − h(ε))` bits, while two-way protocols need only `⌈log₂ n⌉ + 1`. This is an
  exponential separation between one-way and two-way protocols.
- **Disjointness by information complexity** (Bar-Yossef, Jayram, Kumar and Sivakumar, "An
  information statistics approach to data stream and communication complexity", JCSS 2004,
  "BJKS" below): a public-coin protocol with error `ε ≤ 1/2` needs `n (1 − 2ε)² / 16` bits.
  - The library already proves `R(DISJ) = Ω(n)` by corruption, through Razborov's lemma
    (`disjointness_publicCoin_linear`). This second proof is independent of that one, has an
    explicit constant (`n/144` at `ε = 1/3`), and builds the information-cost and direct-sum
    machinery.

The source papers are not in the repository. The statements are standard; this plan writes them
out in full and fixes every constant.

**Status (2026-11-06): completed.** Every stage is implemented, and every target of
`CommunicationComplexity/Information/Interfaces.lean` is proved without hypotheses:
- `transcriptRectangle` and `infoLeCommunication` (`Information/Transcripts.lean`);
- `andInfoBound` (`Information/AndBound.lean`);
- `indexOneWayLowerBound` (`Information/Index.lean`);
- `disjInformationLowerBound` (`Information/Main.lean`, from the conditional
  `Information/DisjointnessInfo.lean`).

Every stage was approved in round 1 of its audit. Stages 1–6 had no findings. Stage 7
(`Information/Main.lean`: the unconditional theorems, the private-coin and error-`1/3` forms, and
the INDEX separation) had one minor documentation finding: this list omitted the Stage 2b
departures. The first bullet below fixes it.
Departures from the route of §2 and §8, none of which changes a target:
- Stage 2b (`Probability/Divergence.lean`) proves three inequalities differently:
  - `D(p‖q) ≥ 2 h²(p, q)` (`klDiv_ge_hellingerSq`) holds term by term,
    `p ln (p / q) ≥ 2 (p − √(p q))`, from `ln x ≥ 1 − 1/x` at `x = √p / √q`. §2 item 4(a)
    instead uses Jensen for `ln`.
  - `h²(p, r) ≤ 2 (h²(p, q) + h²(q, r))` (`hellingerSq_le_two_mul_add`), used for `I ≥ h²/2`,
    follows from the pointwise inequality `(a − c)² ≤ 2 ((a − b)² + (b − c)²)` applied to
    square roots. §2 item 4(a) derives it from the triangle inequality, which is also proved
    (`hellinger_triangle`).
  - Pinsker (`tvDist_sq_le_klDiv`) uses the termwise inequality
    `3 (p − q)² ≤ (2 p + 4 q) (p ln (p / q) − p + q)`, proved by the mean value theorem, and then
    Cauchy–Schwarz. §8 instead proposes reducing to two points.
- Stage 3 bounds the transcript term `I((X,Y); L | (R, D)) ≤ c` in one step with
  `condEntropy_le_of_support`, conditioning on `(R, D)`, instead of first dropping `D`.
- Stage 6 builds the embedded family on the other coordinates and splits coordinate `i` off with
  `Equiv.funSplitAt`, instead of overwriting it with `Function.update`. The two give the same
  distribution; the proof does not need that equality, so it is not formalized.

The sanity checks are in `CommunicationComplexityChecks/Information.lean` and the `Info*.lean`
files next to it.

The repository APIs named below were inspected on 2026-11-05.

## 1. Target statements

Each target is a `Prop`-valued definition with an `Iff.rfl` pin, as in
`GraphConnectivity/Interfaces.lean`, so nothing is assumed. Conditional steps take targets as
hypotheses (`disjInformationLowerBound_of`), and a final module discharges all of them.

```lean
def IndexOneWayLowerBound : Prop :=
  ∀ (n : ℕ) (ε : ℝ) (c : ℕ), 0 ≤ ε → ε ≤ 1 / 2 → HasOneWayPublicCoinProtocol (index n) ε c →
    (n : ℝ) * (1 - binEntropyBits ε) ≤ c

def DisjInformationLowerBound : Prop :=
  ∀ (n : ℕ) (ε : ℝ) (c : ℕ), ε ≤ 1 / 2 → HasPublicCoinProtocol (Examples.disjointness n) ε c →
    (n : ℝ) * (1 - 2 * ε) ^ 2 / 16 ≤ c
```

The intermediate targets:

| Target | Content |
| --- | --- |
| `TranscriptRectangle` | For every public-coin protocol, `Pr_r[fullTranscript π c r x y = τ] = a(x, τ) · b(y, τ)` with `a, b ≥ 0` |
| `InfoLeCommunication` | For a cost-`c` public-coin protocol and inputs `(D, X, Y) ∼ ζ` independent of the seed, `I((X, Y); T | D) ≤ c` |
| `AndInfoBound` | For a factored family `P u v` with an event `S`, `P 0 0 (S) ≥ 1 − ε`, `P 1 1 (S) ≤ ε` and `ε ≤ 1/2`: `(1 − 2ε)² / 16 ≤ (I(B; P_{0,B}) + I(B; P_{B,0})) / 2` |

The definitions, all pinned by `rfl` theorems:

- `FinDist.mutualInfo μ X Y = H(X) − H(X | Y)`.
- `FinDist.condMutualInfo μ X Y Z = H(X | Z) − H(X | (Y, Z))`.
- `FinDist.hellingerSq p q = 1 − ∑ √(p q)`.
- `FinDist.tvDist p q = (∑ |p − q|) / 2`.
- `FinDist.bitMix p q`, the distribution of `(B, sample)` with `B` uniform, the sample drawn from
  `p` when `B = false` and from `q` when `B = true`.
- `Transcript c`, the lists of at most `c` bits, with a `Fintype` instance.
- `fullTranscript π c r x y = (r, (π r).transcript x y |>.take c)`.
- `index n = total (fun x i => x i)`.
- `oneWayErrProb`, and `HasOneWayPublicCoinProtocol P ε c`: every supported seed is an
  `LProtocol` of depth `≤ c` with `IsOneWay`, and the worst-case error is at most `ε`.

The final module also exports:
- the private-coin form of the Disjointness bound;
- the deterministic upper bounds for INDEX: `HasProtocol (index n) (⌈log₂ n⌉ + 1)`, and
  `HasOneWayProtocol (index n) n`;
- the separation at `ε = 1/3`, with `1 − h(1/3) > 0`;
- the information-cost bound itself: `I((X, Y); T | D) ≥ n (1 − 2ε)² / 16` under the hard
  distribution.

**Conventions.**
- Logarithms are in base two; `binEntropyBits` is the existing binary entropy in bits
  (`Probability/SubsetEntropy.lean`).
- No statement relies on `x / 0 = 0`, `logb 2 0` or `√` of a negative number.
- `IndexOneWayLowerBound` assumes `0 ≤ ε`, so that `h(ε)` has its intended meaning. For
  `n ≥ 1` the error is nonnegative anyway.
- `DisjInformationLowerBound` needs only `ε ≤ 1/2`, because a protocol for the total problem
  `disjointness n` cannot have negative error.
- `true` means disjoint, as in `Examples/Disjointness.lean`.

## 2. Mathematical route and design decisions

1. **Public coins, with the seed in the transcript.** For a public-coin protocol `(μ, π)` let
   `T = (r, transcript of π r)`. Since the transcripts of a deterministic protocol are
   rectangles (`Protocol.transcript_cross`),
   `Pr[T = (r, t) | x, y] = μ(r) · 1[x ∈ A_{r,t}] · 1[y ∈ B_{r,t}]`, a product of a function of
   `x` and a function of `y`.
   - So BJKS works directly in the library's public-coin model, and no private-coin protocol
     needs to be built.
   - Private coins follow from `HasPrivateCoinProtocol.hasPublicCoin`.
   - Information is at most communication even though the seed may carry many bits:
     `I((X,Y); (R, L) | D) = I((X,Y); R | D) + I((X,Y); L | R, D)`. The first term is `0` because
     the seed is independent of the inputs, and the second is at most
     `H(L | R) ≤ max_r log₂ |paths(π r)| ≤ c` (`Protocol.card_paths_le`).
2. **A fixed finite transcript type.** `fullTranscript` keeps only the first `c` bits. This
   gives the fixed `Fintype` `Fin m × Transcript c` for every protocol. A supported seed of a
   cost-`c` protocol has depth at most `c`, so nothing is cut, and the checks file proves this.
   Unsupported seeds have probability `0`.
3. **Embedding without a new protocol.** In BJKS, the information about coordinate `i` is
   bounded below through a protocol for AND, in which the parties sample the other coordinates
   privately. This plan works with distributions instead:
   - Fix the other coordinates' "zero" pattern `d_{-i}`.
   - The transcript distribution with coordinate `i` set to `(u, v)` and the other coordinates
     drawn from the hard distribution is `Π_{uv} = E[a((u, x_{-i}), τ) · b((v, y_{-i}), τ)]`.
   - Given `d_{-i}`, `x_{-i}` and `y_{-i}` are independent, so this equals
     `E[a(·)] · E[b(·)]`. It is again a factored family, defined for every `(u, v)`, including
     `(1, 1)`, which the hard distribution never produces.
4. **The single-coordinate estimate.** Write `h²` for `hellingerSq` and `I(p, q)` for
   `mutualInfo (bitMix p q)` (the Jensen–Shannon divergence).
   - (a) `I(p, q) ≥ h²(p, q) / 2`. Proof: `I(p, q) = (D(p‖m) + D(q‖m)) / 2` with
     `m = (p + q)/2`, and `D(p‖m) ≥ −(2/ln 2) ln ∑√(p m) ≥ 2 h²(p, m)` by Jensen for `ln`. Since
     `h = √h²` is half the Euclidean distance between `√p` and `√q` times `√2`, it is a metric,
     and `h²(p,q) ≤ 2(h²(p,m) + h²(q,m))`.
   - (b) Cut-and-paste: in a factored family,
     `∑√(P₀₀ P₁₁) = ∑√(a₀ b₀ a₁ b₁) = ∑√(P₀₁ P₁₀)`, so `h²(P₀₀, P₁₁) = h²(P₀₁, P₁₀)`.
   - (c) `tv ≤ √2 · h`, by Cauchy–Schwarz on `|p − q| = |√p − √q| (√p + √q)`. Also
     `tv(P₀₀, P₁₁) ≥ P₀₀(S) − P₁₁(S) ≥ 1 − 2ε`.
   - (d) Chain:
     `(I(P₀₀,P₀₁) + I(P₀₀,P₁₀))/2 ≥ (h²(P₀₀,P₀₁) + h²(P₀₀,P₁₀))/4 ≥ (h(P₀₁,P₀₀) + h(P₀₀,P₁₀))²/8
     ≥ h²(P₀₁,P₁₀)/8 = h²(P₀₀,P₁₁)/8 ≥ tv²/16 ≥ (1 − 2ε)²/16`.
     The last step uses `1 − 2ε ≥ 0`.
5. **The hard distribution and the direct sum.**
   - Coordinates are i.i.d. triples `(d_i, x_i, y_i)` with `d_i` uniform. If `d_i = false`,
     then `x_i = 0` and `y_i` is uniform; if `d_i = true`, then `y_i = 0` and `x_i` is uniform.
     So the inputs are always disjoint. Use `FinDist.pi`.
   - With `D = (d_i)` and `Z_i = (x_i, y_i)`:
     - superadditivity: `I(Z; T | D) ≥ ∑_i I(Z_i; T | D)`, by the chain rule and
       `I(Z_i; Z_{<i} | D) = 0`;
     - `I(Z_i; T | D) = E_{d_{-i}} (I(Π₀₀, Π₀₁) + I(Π₀₀, Π₁₀)) / 2`, because given `D = d`,
       `Z_i` is `(0, B)` or `(B, 0)` with `B` uniform.
   - The event `S` is "the output is `true`". The output is a function of the full transcript
     on supported seeds (`Protocol.run_eq_of_transcript_eq`). Worst-case error `≤ ε` gives
     `Π₀₀(S) ≥ 1 − ε`, since the input is disjoint, and `Π₁₁(S) ≤ ε`, since coordinate `i`
     intersects.
   - Summing, `c ≥ I(Z; T | D) ≥ n (1 − 2ε)² / 16`.
6. **Bit vectors.** The argument runs on bit-vector Disjointness over `(Fin n → Bool)²`. The
   theorem for `Examples.disjointness n` (finsets) follows by the local reduction
   `x ↦ univ.filter (x ·)` and `HasPublicCoinProtocol.of_reduction`.
7. **INDEX, one seed at a time.**
   - For each seed `r`, the one-way protocol sends a message `M_r(x)` that depends on `x`
     alone. Bob's output is a function of `(M_r(x), i)`.
   - Let `ε_{r,i}` be the error at coordinate `i` under uniform `x`.
   - Binary Fano gives `H(X_i | M_r) ≤ h(ε_{r,i})`. Conditional subadditivity gives
     `n = H(X) ≤ H(M_r) + ∑_i h(ε_{r,i}) ≤ c + ∑_i h(ε_{r,i})`.
   - Averaging the worst-case bound gives `E_r ∑_i ε_{r,i} ≤ nε`, so some supported `r` has
     `∑_i ε_{r,i} ≤ nε`.
   - Concavity of `h` and its monotonicity on `[0, 1/2]` give `∑_i h(ε_{r,i}) ≤ n h(ε)`.
   - No conditioning on the seed is needed.
8. **Out of scope.** Round-based protocol models, pointer chasing, and Zhang's bounded-round
   theorems (Sections 6–7) are left for a later plan. Pinsker's inequality is in the toolkit
   (step 1 of the agreed scope) but no later stage uses it.

## 3. Existing foundations to reuse

| Module / API | Role |
| --- | --- |
| `Probability/ConditioningEntropy.lean`: `condEntropy_eq_sum_cond`, `condEntropy_le_condEntropy_comp`, `chain_rule_condEntropy`, `condEntropy_le_of_support`, `condEntropy_le_split`, `condEntropy_prod_fst`, `entropy_prod`, `condEntropy_eq_sub`, `sum_mul_sqrt_le_sqrt_sum_mul` | Conditional-entropy algebra |
| `Probability/Entropy.lean`, `ConditionalEntropy.lean`, `Subadditivity.lean` | `entropy`, `condEntropy`, `chain_rule`, Gibbs' inequality (`shannon_le_crossEntropy`), `entropy_law_pi_le` |
| `Probability/Independent.lean`: `FinDist.pi`; `Finite.lean`: `prod`, `law` | The hard distribution; the joint space with the seed |
| `Probability/SubsetEntropy.lean`: `binEntropyBits`; Mathlib `Real.binEntropy` (concavity, monotonicity) | Binary entropy and Fano |
| `Protocol/Transcript.lean`: `transcript`, `transcript_cross`, `exists_eq_prod_transcript_fiber`, `run_eq_of_transcript_eq`, `paths`, `card_paths_le`, `length_transcript_le_depth` | Rectangle property; information is at most communication |
| `Protocol/Output.lean`: `LProtocol`, `IsOneWay`, `HasOneWayProtocol`, `hasOneWayProtocol_of_factor` | One-way model; the INDEX upper bound |
| `Protocol/Deterministic.lean`: `hasProtocol_of_card_le`, swap laws | The two-way INDEX upper bound |
| `Randomized/Basic.lean`: `HasPublicCoinProtocol`, `errProb`, `wrong`, `.of_reduction`, `HasPrivateCoinProtocol.hasPublicCoin`, `HasProtocol.hasPublicCoin` | Randomized models |
| `Examples/Disjointness.lean`: `disjointness` | The target problem |

## 4. Stages

### Stage 1: plan and target statements (this loop)

- `Information/Interfaces.lean`: the definitions and pins of §1.
- `CommunicationComplexityChecks/Information.lean`:
  - `hellingerSq p p = 0` and `tvDist p p = 0`;
  - `index` values;
  - deterministic one-way protocols embed with error `0`, so the model is not vacuous;
  - `fullTranscript` cuts nothing at depth `≤ c`;
  - the hypotheses of `AndInfoBound` can be satisfied with `ε = 0`.
- The `config.toml` targets and the `brief.md` section.

### Stage 2a: mutual information (`Probability/MutualInformation.lean`)

**Basic facts.**
- `mutualInfo_nonneg`.
- `mutualInfo_comm`.
- `mutualInfo_eq_entropy_add_sub`: `I = H(X) + H(Y) − H(X,Y)`.
- `mutualInfo_le_entropy_right`: `I(X;Y) ≤ H(Y)`.
- Data processing: `mutualInfo_comp_le`.

**Conditional mutual information.**
- `condMutualInfo_nonneg` (from coarsening).
- `condMutualInfo_comm`.
- `condMutualInfo_le_condEntropy`.
- The chain rule `condMutualInfo_pair`: `I(X; (Y, W) | Z) = I(X; W | Z) + I(X; Y | (W, Z))`.
- The average form `condMutualInfo_eq_sum_cond`: `I(X; Y | Z) = ∑_z P(z) · I_{μ|Z=z}(X; Y)`.

**Independence.** `condMutualInfo_eq_zero_of_indep`: if every conditional law of `(X, Y)` given
`Z = z` is the product of its marginals, then `I(X; Y | Z) = 0`. It has an unconditional version.

**Entropy bounds.**
- Conditional subadditivity, `condEntropy_pi_le`: `H(X | M) ≤ ∑_i H(X_i | M)`.
- Binary Fano, `condEntropy_le_binEntropyBits`: for `X : Ω → Bool` and a guess `g ∘ Y`,
  `H(X | Y) ≤ h(Pr[g Y ≠ X])`. Proof: coarsen to `g Y`, then use that `X` is determined by
  `(X ⊕ g Y, g Y)`.

**Superadditivity**, `condMutualInfo_pi_ge_sum`. Let `Ω = S × (Fin n → α)` with
`μ = ν.prod (κ.pi n)`, `D ω = (f (ω.2 i))_i`, `Z ω = (g (ω.2 i))_i`, and any `T : Ω → τ`.
Then `I(Z; T | D) ≥ ∑_i I(Z_i; T | D)`.

### Stage 2b: divergences (`Probability/Divergence.lean`)

This stage runs in parallel with 2a. It uses only `chain_rule` and the Stage 2 conditional
tools of the randomized-connectivity plan.

- **Hellinger basics.** `hellingerSq_nonneg`, `hellingerSq_le_one`, `hellingerSq_comm`,
  `hellingerSq_self`.
- **Hellinger is a metric.** `hellinger_triangle`:
  `√h²(p,r) ≤ √h²(p,q) + √h²(q,r)`, via `2h² = ‖√p − √q‖²`.
- **TV versus Hellinger.**
  - `tvDist_sq_le_two_mul_hellingerSq`: `tv² ≤ 2 h²`.
  - `sub_le_tvDist`: `P(S) − Q(S) ≤ tv(P, Q)`.
- **Cut-and-paste.** `hellingerSq_cutPaste`: for `P u v τ = a u τ · b v τ`,
  `h²(P₀₀, P₁₁) = h²(P₀₁, P₁₀)`.
- **The bit mixture.**
  - `mutualInfo_bitMix_eq`: `I = H(m) − (H(p) + H(q))/2`.
  - `mutualInfo_bitMix_ge_hellingerSq`: `I ≥ h²(p, q)/2`.
- **KL divergence.**
  - `klDiv p q` in bits, defined as a sum over the support of `p`, under the hypothesis that the
    support of `p` lies in that of `q`.
  - `klDiv_nonneg` (Gibbs).
  - `klDiv_ge_hellingerSq`: `D(p‖q) ≥ 2 h²(p,q)`.
  - Pinsker, `tvDist_sq_le_klDiv`: `tv(p,q)² ≤ (ln 2 / 2) · D(p‖q)`. The standard proof
    reduces to two points and uses a one-variable calculus inequality.

### Stage 3: transcripts (`Information/Transcripts.lean`)

- **`transcriptRectangle : TranscriptRectangle`.**
  - Take `a x (r, t) = μ(r) · 1[x ∈ A_{r,t}]` and `b y (r, t) = 1[y ∈ B_{r,t}]`. The fibers of
    the cut transcript are products, by `exists_eq_prod_transcript_fiber`; cutting to the first
    `c` bits is the transcript of the protocol cut at depth `c`, or argue via `transcript_cross`.
  - Also prove that the output is a function of the full transcript for supported seeds.
- **`infoLeCommunication : InfoLeCommunication`.** By the chain rule over `T = (R, L)`:
  - `I((X,Y); R | D) = 0`, since `μ.prod ζ` is a product;
  - `I((X,Y); L | (R, D)) ≤ H(L | R) ≤ c`, since for each supported `r` the cut transcript lies
    in `(π r).paths`, a set of at most `2^c` elements.

### Stage 4: INDEX (`Information/Index.lean`)

- **`indexOneWayLowerBound : IndexOneWayLowerBound`**, following §2 item 7. A one-way
  `LProtocol` needs a message function `aliceMessage : X → List Bool`, with the output a
  function of `(aliceMessage x, y)` and at most `2^c` messages.
- **Upper bounds.** `index_hasProtocol : HasProtocol (index n) (Nat.clog 2 n + 1)`: Bob sends
  `i`, then Alice sends `x i`; use `hasProtocol_of_card_le` on the swapped problem. Also
  `index_hasOneWayProtocol : HasOneWayProtocol (index n) n`.
- **Separation.** `index_oneWay_twoWay_separation`, with an explicit positive constant
  `1 − h(1/3)`.

### Stage 5: the AND estimate (`Information/AndBound.lean`)

`andInfoBound : AndInfoBound`, following §2 item 4, from the Stage 2b lemmas. This is a short
stage.

### Stage 6: direct sum and Disjointness (`Information/DisjointnessInfo.lean`)

All results here are conditional on `TranscriptRectangle`, `InfoLeCommunication` and
`AndInfoBound`, so the stage can run in parallel with Stages 3–5.

- **Definitions.**
  - `hardCoord : FinDist (Bool × Bool × Bool)` and `hardDistInfo n := hardCoord.pi n`.
  - Bit-vector Disjointness `disjBits n`, and its reduction to `Examples.disjointness n`.
  - The embedded family `Π^{i,d}_{uv}` for each coordinate `i` and each pattern `d` of the
    other coordinates.
- **Lemmas.**
  - The embedded family is factored, from `TranscriptRectangle` and the independence of
    `x_{-i}` and `y_{-i}`.
  - It has the error event: `Π₀₀(S) ≥ 1 − ε` and `Π₁₁(S) ≤ ε`.
  - The decomposition of `I(Z_i; T | D)` over `d`.
  - Superadditivity, from Stage 2a.
- **`disj_infoCost_ge_of`**, the information-cost bound
  `I((X, Y); T | D) ≥ n (1 − 2ε)² / 16`.
- **`disjInformationLowerBound_of (hR) (hI) (hA) : DisjInformationLowerBound`.**

### Stage 7: integration (`Information/Main.lean`)

- Discharge every target without hypotheses.
- Add the private-coin form of the Disjointness bound and the INDEX separation.
- Update the README, a `docs/CONVENTIONS.md` section, and this status block.

## 5. Schedule and parallel tracks

```
Stage 1 ── Stage 2a ─┬─ Stage 3 (needs 2a) ──────────────────────┐
           Stage 2b ─┼─ Stage 4 (needs 2a) ──────────────────────┤
                     ├─ Stage 5 (needs 2b) ──────────────────────┼── Stage 7
                     └─ Stage 6 (needs 2a; conditional on the    │
                        pinned TranscriptRectangle,              │
                        InfoLeCommunication, AndInfoBound) ──────┘
```

- **Wave 1:** Stages 2a and 2b.
- **Wave 2:** Stages 3, 4, 5 and 6.
- **Wave 3:** Stage 7.

The workflow is the one used for the randomized-connectivity plan:
- one worktree and branch per parallel track;
- subagents write code, and the coordinating session runs every gate, audit, merge and finish;
- audit records and `.lean-loop/` stay gitignored, and their `brief.md` sections and targets are
  merged by hand;
- the root import lists are merged by union.

**Expected sizes.**
- Stage 2a: 400–550 lines;
- Stage 2b: 350–500 lines (Pinsker is the largest part);
- Stage 3: 250–400 lines;
- Stage 4: 250–400 lines;
- Stage 5: 150–250 lines;
- Stage 6: 600–900 lines (the hardest stage);
- Stage 7: under 150 lines.

## 6. Constants

| Quantity | Value |
| --- | --- |
| `I(p, q)` versus `h²` | `I ≥ h²/2` (the proof gives `h²/(2 ln 2)`) |
| `tv` versus `h` | `tv² ≤ 2 h²` |
| per coordinate | `(1 − 2ε)² / 16` |
| Disjointness | `c ≥ n (1 − 2ε)² / 16`, which is `n/144` at `ε = 1/3` |
| INDEX | `c ≥ n (1 − h(ε))`; `1 − h(1/3) ≈ 0.082` |

## 7. Validation and completion gates

- `lake build --wfail` passes. There is no `sorry`, `admit`, `axiom` or `native_decide`.
  Proved results use only `propext`, `Classical.choice` and `Quot.sound`.
- The zero-division scan reports no hits. No proof relies on `x / 0 = 0`, `logb 2 0`, or `√`
  of a negative number. Conditioning is on events of positive mass only.
- Each stage adds its headline theorems to `config.toml` targets and its section to `brief.md`,
  and extends the checks.
- The protected statements of §1 never change without the user's approval.

## 8. Risks

- **Stage 6 bookkeeping.** There are three nested conditionings: on `D`, on coordinate `i`, and
  the mixture over the other coordinates. Keep the embedded family an explicit sum, and prove
  its identification with the conditional laws once.
- **Conditional mutual information on `FinDist`.** Express everything through `condEntropy` and
  the Stage 2 tools of the previous plan. Avoid new sums of `shannon` terms.
- **Pinsker.** This is the only analytic inequality. Use the two-point reduction (the
  data-processing inequality for KL on the event `{p > q}`), and `x log(x/y) + (1−x) log((1−x)/(1−y)) ≥ 2(x−y)²/ln 2`, proved by
  differentiating in `y`.
- **`Transcript c` has a noncomputable `Fintype` instance** (`Fintype.ofFinite`). This is
  harmless: decidable equality comes from `List Bool`.
