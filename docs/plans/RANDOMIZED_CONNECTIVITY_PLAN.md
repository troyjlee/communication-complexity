# Randomized connectivity with small error (Zhang, Theorem 5.1): formalization plan

Formalize Section 5 of Zhang, *Settling Nondeterministic Communication Complexity of Graph
Connectivity* ([ECCC TR26-269](https://eccc.weizmann.ac.il/report/2026/269/), printed pages 14–21 = PDF pages 16–24). The result is
`R_ε(bConn_N) = Ω(N · log min(1/ε, N))` for every error `ε ∈ (0, 1/3)`, with any number of
rounds. The same bound for `N`-vertex graph connectivity is the paper's Theorem 1.2. Together
with the existing `Θ(N log N)` deterministic upper bound, this settles the small-error randomized
complexity, for example `Θ(N log N)` at `ε = 1/poly(N)`.

**Status (2026-11-05): completed.** Every stage is implemented and was approved in round 1 of
its audit. Stages 1–6 had no findings. Stage 7 had one minor documentation finding: this status
block had claimed "no findings" for Stage 7 before its audit ended. The finding is fixed by the
present wording. The final theorems are in
`GraphConnectivity/RandomizedMain.lean`:
- `bconnRandomizedLowerBound : BConnRandomizedLowerBound` (Theorem 5.1);
- `connRandomizedLowerBound : ConnRandomizedLowerBound` (Theorem 1.2);
- `bconnSmallErrorLowerBound`;
- the private-coin forms;
- the explicit `K = 7` forms (`corruptionBound_bconn`, `bconn_smallError_explicit`,
  `bconn_smallError_threshold`);
- the `Θ(N log N)` consequence at error `1/N`.

No step assumes a pinned statement. Modules by stage:
- **Stage 1:** `RandomizedInterfaces.lean`.
- **Stage 2:** `Probability/ConditioningEntropy.lean`.
- **Stage 3:** `ShrinkFiber.lean`, `WeightedEntropyBound.lean` and
  `Probability/WeightedAveraging.lean`.
- **Stage 4:** `AlmostMonoEntropy.lean` (Lemma 5.3).
- **Stage 5:** `RandomizedRecurrence.lean` (Lemma 5.2).
- **Stage 6:** `RandomizedLowerBound.lean`.
- **Stage 7:** `RandomizedMain.lean`.

Departures from §6 and §4:
- **Threshold.** The small-error threshold is `2^⌈(12K+26)²⌉` (`2^12100` for `K = 7`), not the
  estimated `2^300`.
- **Stage 4.** It splits on whether the good event has positive mass, and applies the weighted
  Lemma 4.6 to the conditional laws of `A` given `B` under `π | G`. It does not use explicit
  weights.

The rest of this document is the plan as written before implementation.

The repository APIs named below were inspected on 2026-11-05.

## 1. Target statements

All targets are `Prop`-valued definitions with `Iff.rfl` pins, as in
`GraphConnectivity/Interfaces.lean`, so nothing is assumed. A stage discharges a target by
proving a theorem whose type is the definition. Conditional steps take earlier targets as
hypotheses (`lemma52_of_lemma53 : Lemma53 → Lemma52`), and a final module discharges everything.

```lean
/-- Theorem 5.1. -/
def BConnRandomizedLowerBound : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
    HasPublicCoinProtocol (BConn n) ε c → a * n * Real.logb 2 (min ε⁻¹ n) ≤ c

/-- Theorem 1.2: `N`-vertex connectivity with disjoint edge ownership. -/
def ConnRandomizedLowerBound : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
    HasPublicCoinProtocol (Conn (Fin N)) ε c → a * N * Real.logb 2 (min ε⁻¹ N) ≤ c
```

The intermediate targets, in proof order:

| Target | Paper | Content |
| --- | --- | --- |
| `ShrinkFiberBound` | eq. (5) | `|{b' : b'_{(u,v)} = b_{(u,v)}}| ≤ n + 1` on `Perm (Fin (n + 1))`, with `b u = v` allowed |
| `Lemma46Weighted` | footnote 13 | Lemma 4.6 with `H(μ)` for any `μ` supported in `A`, in place of `log₂ |A|` |
| `Lemma53` | Lemma 5.3 | `E_u H(B | A(u), B_{(u,A(u))}) ≤ log₂(n+1) − H(μ)/(2(n+1)) + K(E(n+1) + √δ (n+1)³ log₂(n+1))` |
| `Lemma52` | Lemma 5.2 | `H(μ ⊗ ν) ≤ S'_{n,δ} = connRecBound K δ n` whenever `Δ(μ ⊗ ν) ≤ δ` |
| `BConnSmallErrorLowerBound` | proof of Thm 5.1, first case | `a n log₂ n ≤ c` whenever `ε n^10 ≤ 1` |

Two auxiliary definitions are frozen by equation pins:

- `rejectMass μ ν = (μ.prod ν).eventMass {p | (BConn n).value p.1 p.2 = false}`, the paper's
  `Δ(Q)` for `Q = μ ⊗ ν`. Every product distribution is `μ.prod ν` for its marginals.
- `connRecBound K δ`: `0` at `n = 0, 1`, and
  `(1 + 1/(4n)) S'_n = S'_{n−1} + 2 log₂ n + K (E(n) + √δ n³ log₂ n)` for `n ≥ 2`
  (`connRecBound_add_two`, `connRecBound_recurrence`). This is the paper's recursion, with
  `log log n` replaced by the repository's `E(n) = logLogError n`.

The final module should also export:

- the private-coin forms of both theorems, through `HasPrivateCoinProtocol.hasPublicCoin`;
- the corruption witness:
  `CorruptionBound (BConn n) (uniform) true δ (2 ^ connRecBound K δ n / (n! · n!))`;
- the solved recurrence, and an explicit small-error inequality with no hidden constants, in
  the style of `bconn_lowerBound_explicit`.

**Conventions.**
- `BConn n` counts one side, so the paper's `N = 2n`.
- Logarithms are `Real.logb 2`.
- The paper's `O(log log n)` is `K * logLogError n`.
- `δ ∈ [0, 1]` becomes `0 ≤ δ`.
- No statement relies on `x / 0 = 0`, `logb 2 0` or the square root of a negative number:
  `ε > 0` is assumed where `ε⁻¹` appears, and `δ ≥ 0` wherever `√δ` appears.
- Lemma 5.3 is stated for `n + 1` vertices, because `shrink : Perm (Fin (n + 1)) → Perm (Fin n)`.
- For `b u = v`, `shrink u v b` is the restriction of `b`. That is exactly the paper's extended
  `b_{(u,v)}` from Section 5.1.

## 2. The paper's proof, and where the formal proof departs

**The paper.**
- `S_{n,δ}` is the largest entropy of a product distribution `Q` on `P_n × P_n` with
  `Pr_Q(bConn = 0) ≤ δ`.
- **Lemma 5.2** bounds it by the recursion `S'`. The proof is by induction, the same
  decomposition as Lemma 4.3:
  - restrict at `(u, A(u))`;
  - apply the inductive hypothesis to the conditional product distributions;
  - use Jensen in `δ`;
  - bound the remaining term `H(B | A(u), B_{(u,A(u))})` by **Lemma 5.3**.
- **Lemma 5.3** reduces to Lemmas 4.5 and 4.6 on a 1-monochromatic rectangle `A*(b) × B*(b)`,
  after discarding two small bad events with indicators `I` and `J`.
- **Theorem 5.1:**
  - It solves the recursion: `S'_{n,δ} ≤ (8/5) n log n + O(n log log n + √δ n⁴ log n)`.
  - For `ε ≤ n^{−10}` and `δ = n^{−8}`, it conditions on the protocol transcript under the
    uniform distribution on accepted inputs. It shows that typical transcripts are almost
    1-monochromatic, and compares entropies through mutual information.
  - Larger `ε` are reduced to this case by repetition.

**Departures.** All of them prove the same statements.

1. **Theorem 5.1 through the corruption bound.** The repository already proves
   `HasPublicCoinProtocol.corruption_le : ν(f = b) − ε − ε/δ ≤ 2^c · M` for any
   `CorruptionBound P ν b δ M` (`Bounds/Corruption.lean`, audited). The paper's transcript
   argument is this bound in entropy language:
   - a typical output-1 transcript is a `δ`-almost 1-monochromatic rectangle;
   - Markov's inequality there is the `ε/δ` term.

   Take `ν` uniform on `Perm (Fin n)²`. A rectangle `A × B` that is `δ`-almost 1-monochromatic
   gives the product distribution `unif A ⊗ unif B` with `Δ ≤ δ`. Lemma 5.2 then bounds
   `|A||B| ≤ 2^{S'_{n,δ}}`. Also `ν(BConn = 1) = n!(n−1)!/n!² = 1/n` (`card_bconn_accepting`).

   This removes transcripts as random variables, mutual information and the chain rule for
   mutual information.

   Lemma 5.2 is still needed for general product distributions, not only uniform ones on
   rectangles. Its induction passes through `(μ | A(u) = v).law shrink`, which is not uniform:
   `shrink` is up to `(n+1)`-to-one.
2. **No maximum.** `Lemma52` quantifies over all product distributions. The supremum
   `S_{n,δ}` ranges over a continuum, and its attainment is never needed.
   - The paper's "fix `Q` to be the maximizer" becomes "fix any `Q`".
   - Its "WLOG `H(A) ≥ S_{n,δ}/2`" becomes "WLOG `H(μ) ≥ H(ν)`". Swapping the factors is
     harmless, because `b⁻¹a` is a full cycle iff `a⁻¹b` is (`IsMonoRect.bconn_swap`).
3. **Concavity made explicit (footnote 15).** By induction, `connRecBound K δ n = P_n + R_n √δ`
   with `R_n ≥ 0` for `K ≥ 0`. The Jensen step `E_v S'_{n−1,δ_v} ≤ S'_{n−1,E δ_v}` is therefore
   Jensen for `√·`, and monotonicity in `δ` is immediate.
4. **One good event in Lemma 5.3.** Instead of the successive indicators `I` (for `B ∈ B*`) and
   `J` (for `A ∈ A*(B*)`), use the single event `G = {(a, b) | b ∈ B*, a ∈ A*(b)}`, with
   `Pr(Gᶜ) ≤ √δ + (n+1)³ √δ`. The costs add up as in the paper's (6)–(8). This needs one split
   lemma instead of two, and one conditioned distribution `ρ = (μ ⊗ ν) | G`.
5. **Fiber bounds instead of labels.** The paper's labels `β_{(u,A(u))}(B)` are replaced by the
   fiber bound for conditional entropy. The formal Lemma 4.3 already does this
   (`entropy_law_le_comp_add_fiber`).
6. **Footnote 13 is proved, not assumed.** The paper applies Lemma 4.6 to the non-uniform
   `Q*_A(b)` and says the same proof applies. Stage 3 reruns the proof of `lemma46_bound` with a
   general `μ`. The checks file already shows that `Lemma46Weighted` implies `Lemma46`.
7. **Amplification.** Use the library's majority amplification
   `HasPublicCoinProtocol.amplify : error 2ε(4ε(1−ε))^t at cost (2t+1)c`, together with
   `hasPublicCoin_amplify_third`. This replaces the paper's binomial union bound.

**Reading notes.** Section 5 was read in full while writing this plan. No gap was found. The
points below were checked because a careless formalization could get them wrong:

- **Restriction preserves connectivity** (the claim `E_v δ_{(u,v)} ≤ δ` in Lemma 5.2's proof).
  - If `a u = v` and `b⁻¹a` is a full cycle, then the shrunk pair is accepted
    (`shrink_inv_mul_shrink`, `IsFullCycle.spliceOut`). This holds for every `b`.
  - If also `b u = v`, then `b⁻¹a` fixes `u`, so the original pair is rejected and the
    implication is vacuous.
  - Hence `{shrunk pair rejected} ∩ {a u = v} ⊆ {pair rejected}`.
- **Size of `B*(b)`.** `|B*(b)| ≤ (n+1)³`: there are `(n+1)²` choices of `(u, v)`, each with
  fiber at most `n + 1` by eq. (5). This union bound gives `Pr(A ∉ A*(b)) ≤ (n+1)³ √δ` for
  `b ∈ B*`.
- **Monochromatic rectangle.** `A*(b) × B*(b)` is a 1-rectangle by definition, and `b ∈ B*(b)`.
  So Lemma 4.5 (`card_shrink_fiber_le`) applies with `A := A*(b)`, `B := B*(b)`, and the
  weighted Lemma 4.6 applies to `μ | A*(b)`, whose support is `A*(b)`.
- **Equation (4)** uses `H(A,B | Γ, (O,T) ≠ (1,1), Z = 1) ≤ H(A,B | Z = 1)`. This holds because
  the right side is the maximal entropy on `bConn⁻¹(1)`. Conditioning on an event does not
  reduce entropy in general. The corruption route does not need this step.
- **"WLOG `√δ n³ < 1`" in Lemma 5.3** needs the constant `K ≥ 1`, because then the right side is
  at least `log₂(n+1)`, while each conditional entropy is at most `log₂(n+1)` by eq. (5).

## 3. Existing foundations to reuse

| Module / API | Role |
| --- | --- |
| `GraphConnectivity/PermutationProblem.lean`: `BConn`, `compatibleSet` | The problem and the paper's `𝒲` |
| `GraphConnectivity/ShrinkRectangle.lean`: `shrink`, `shrink_inv_mul_shrink`, `isMonoRect_shrink` | `a_{(u,v)}`, `b_{(u,v)}`, restriction preserves acceptance |
| `Combinatorics/DeleteVertex.lean`: `spliceOut_eq_cases`, `IsFullCycle.spliceOut` | Fiber structure of `shrink` (eq. (5)) |
| `GraphConnectivity/CollisionBound.lean`: `card_shrink_fiber_le` | Lemma 4.5 on `A*(b) × B*(b)` |
| `GraphConnectivity/EntropyBound.lean`: `lemma46_bound`, `coloring_error_le` | Proof template for the weighted Lemma 4.6 (`K = 4`) |
| `GraphConnectivity/Coloring.lean`: `exists_coloring`, `eq_of_colors_eq` | Reused unchanged by the weighted Lemma 4.6 |
| `GraphConnectivity/RectangleRecurrence.lean`: `shrink_injOn`, `logb_card_mul_card_le`, `IsMonoRect.bconn_swap` | Decomposition pattern of Lemma 4.3; injectivity of `(a u, a_{(u,a u)})` |
| `GraphConnectivity/NondeterministicLowerBound.lean`: `rectLog_le`, `logb_factorial_mul_factorial_ge` | Solving the recurrence; factorial estimates |
| `GraphConnectivity/CountInputs.lean`: `card_bconn_accepting` | `ν(BConn = 1) = 1/n` |
| `GraphConnectivity/Connectivity.lean`: `bconnToPort`, `Conn.relabel`, `padReduction` | Reduction `BConn ⌊N/4⌋ ≤ Conn (Fin N)` for Theorem 1.2 |
| `Probability/Entropy.lean`, `ConditionalEntropy.lean`, `Subadditivity.lean`, `Uniform.lean` | `entropy`, `condEntropy`, `chain_rule`, `condEntropy_le_fiber`, `entropy_law_le_comp_add_fiber`, `entropy_law_comp_of_injective`, `entropy_law_pair_le`, `entropy_law_pi_le`, `entropy_law_sigma_le`, `sum_entropy_le_card_mul_entropy` |
| `Probability/Events.lean`, `Conditioning.lean` | `eventMass`, `FinDist.cond`, `eventMass_cond`, support lemmas |
| `Bounds/Corruption.lean`: `CorruptionBound`, `HasPublicCoinProtocol.corruption_le`, `HasPrivateCoinProtocol.corruption_le` | The protocol bound |
| `Randomized/Amplification.lean`: `HasPublicCoinProtocol.amplify`; `Examples/RandomizedDisjointness.lean`: `hasPublicCoin_amplify_third` | Error reduction |
| `Randomized/Basic.lean`: `HasPublicCoinProtocol.of_reduction`, `.mono`, `HasPrivateCoinProtocol.hasPublicCoin` | Reductions and coin models |

## 4. Stages

### Stage 1: plan and target statements (this loop)

- `GraphConnectivity/RandomizedInterfaces.lean`: the definitions and pins of §1.
- `CommunicationComplexityChecks/RandomizedConnectivity.lean`:
  - `rejectMass` is a probability, `0` on an accepted point mass and `1` on a rejected one;
  - small values of `connRecBound`;
  - `Lemma46Weighted → Lemma46`;
  - positivity of `log₂ min(1/ε, n)` in the stated range.
- `.lean-loop/config.toml` targets and the `.lean-loop/brief.md` section.

### Stage 2: conditional-entropy toolkit (`Probability/ConditioningEntropy.lean`)

The steps below are generic. Each has a short proof from `chain_rule`, `entropy_law_pair_le` and
`shannon_le_logb_card`. Below, `μ : FinDist Ω`, `X : Ω → α`, `Y : Ω → β`, and `H(X | Y)` is
`condEntropy μ X Y`.

1. `entropy_prod`: `(μ.prod ν).entropy = μ.entropy + ν.entropy`.
2. `condEntropy_eq_sum_cond`:
   `H(X | Y) = ∑_{y, Pr(Y=y) > 0} Pr(Y = y) · H((μ | Y = y).law X)`.
   This bridges `condEntropy`'s definition to entropies of conditional laws.
3. `condEntropy_le_condEntropy_comp`: `H(X | Y) ≤ H(X | g ∘ Y)` (coarsening).
   - Proof idea: submodularity, obtained by applying `entropy_law_pair_le` to each conditional
     law in item 2.
   - Special cases: `H(X | (Y, Z)) ≤ H(X | Z)`, and `condEntropy_le_entropy`.
4. `condEntropy_le_of_support`: if `μ ω ≠ 0 → X ω ∈ S (Y ω)` for finsets `S`, then
   `H(X | Y) ≤ ∑ ω, μ ω · log₂ |S (Y ω)|`. This is the fiber bound with a supplied fiber, for
   conditioning variables that are not functions of `X`.
5. `condEntropy_le_split`: for an event `E` with `0 < μ(E)` and `0 < μ(Eᶜ)`,
   `H(X | Y) ≤ 1 + μ(E) · H_{μ|E}(X | Y) + μ(Eᶜ) · H_{μ|Eᶜ}(X | Y)`.
   - Proof: `H(X|Y) ≤ H((X, 1_E) | Y) = H(1_E | Y) + H(X | (Y, 1_E))`, `H(1_E | Y) ≤ 1`, and
     item 2 over the two values of `1_E`.
   - When `μ(Eᶜ) = 0`, `μ | E = μ`.
6. `condEntropy_prod_fst`: under `μ.prod ν`, `H(A | B) = H(μ)`.
7. `eventMass_gt_le` (Markov): for `f ≥ 0` and `t > 0`, `μ{f > t} ≤ (∑ μ ω f ω)/t`.
8. Jensen for `√`: for probability weights `w`, `∑ w_i √x_i ≤ √(∑ w_i x_i)`. Use Mathlib's
   `concaveOn_sqrt` / `ConcaveOn.le_map_sum`.
9. Weighted vertex averaging, for the weighted Lemma 4.6.
   - Generalize `sum_entropy_le_card_mul_entropy` from `unif Ω` to `(unif ι).prod μ`.
   - Prove the measure-preserving-equivalence form of `law_unif_comp_equiv`: an equivalence of
     `ι × Ω` that permutes `ι` within each fiber preserves `(unif ι).prod μ`.

Item 9 may instead go into Stage 3, which is its only user.

### Stage 3: equation (5) and the weighted Lemma 4.6

**Files:** `GraphConnectivity/ShrinkFiber.lean` and `GraphConnectivity/WeightedEntropyBound.lean`.

**Equation (5)** (`shrinkFiberBound : ShrinkFiberBound`). Given `shrink u v b'`, two cases:
- if `b' u = v`, the restriction determines `b'`, so there is at most one such `b'`;
- if `b' u = w ≠ v`, the splice determines `b'` given `w` (`spliceOut_eq_cases`, or its proof),
  so there are at most `n` such `b'`.

The total is at most `n + 1`.

**Weighted Lemma 4.6** (`lemma46Weighted : Lemma46Weighted`, `K = 4`). Copy `lemma46_bound`
with `μ` in place of the uniform distribution on `{a // a ∈ A}`:
- work on `{a // a ∈ A}` with `μ` restricted to it, which is valid because the support is
  in `A`;
- `entropy_law_comp_of_injective` replaces `entropy_law_unif_of_injective`;
- Stage 2 item 9 replaces the uniform averaging and the equivalence step;
- `entropy_law_sigma_le` and `coloring_error_le` are already general.

The result is the target with `μ.entropy` in place of `log₂ |A|`.

### Stage 4: Lemma 5.3 (`GraphConnectivity/AlmostMonoEntropy.lean`)

`lemma53_of (h46 : Lemma46Weighted) (h5 : ShrinkFiberBound) : Lemma53`. Then
`lemma53 : Lemma53` follows from Stage 3. Use `K = 7`, or any explicit `K ≥ 1` that the
arithmetic gives.

Fix `n ≥ 1`, `δ ≥ 0` and `μ, ν` on `Perm (Fin (n+1))` with `Δ(μ ⊗ ν) ≤ δ`. Write
`Y_u(a, b) = (a u, shrink u (a u) b)` and `L = log₂(n+1)`.

**Definitions.** `ρ` is a `FinDist.cond`, and the rest are finsets by `filter`.
- `slice b = μ{a | (a, b) rejected}`.
- `B* = {b | ν b ≠ 0 ∧ slice b ≤ √δ}`.
- `B*(b) = {b' ∈ B* | ∃ u v, shrink u v b' = shrink u v b}`.
- `A*(b) = {a | μ a ≠ 0 ∧ ∀ b' ∈ B*(b), (a, b') accepted}`.
- `G = {(a, b) | b ∈ B* ∧ a ∈ A*(b)}`.
- `ρ = (μ ⊗ ν) | G`.

**Proof outline.**

1. **Trivial regime, `2 (n+1)³ √δ ≥ 1`.**
   - Each `H(B | Y_u) ≤ L`, by Stage 2 item 4 with `S(v, s) = {b' | shrink u v b' = s}` and
     eq. (5).
   - The right side is at least `L − L/2 + K L/2 ≥ L`, using `H(μ) ≤ log₂ (n+1)! ≤ (n+1) L`
     and `K ≥ 1`.
   - From here on, assume `2(n+1)³ √δ < 1`.
2. **Bad mass.** `Pr(Gᶜ) ≤ √δ + (n+1)³ √δ =: p < 1`, so `Pr(G) > 0`.
   - Markov (Stage 2 item 7) on `slice`, whose `ν`-average is `Δ ≤ δ`, gives
     `ν(B*ᶜ) ≤ √δ`. For `δ = 0`, every `b` in the support has `slice b = 0`.
   - For `b ∈ B*`, the union bound over `B*(b)` gives `μ(A*(b)ᶜ) ≤ |B*(b)| √δ ≤ (n+1)³ √δ`,
     using eq. (5).
3. **Split** (Stage 2 item 5, with `E = G`). For each `u`:
   `H(B | Y_u) ≤ 1 + p L + Pr(G) · H_ρ(B | Y_u)`. On `Gᶜ`, Stage 2 item 4 with eq. (5) bounds the
   conditional entropy by `L`.
4. **Fiber inside the rectangle.** For `(a, b)` in the support of `ρ`:
   - the set `{b' ∈ B* | shrink u (a u) b' = shrink u (a u) b}` lies in `B*(b)`;
   - by `card_shrink_fiber_le` on the 1-rectangle `A*(b) × B*(b)`, it has at most
     `|𝒲^{A*(b)}_{(u, b⁻¹(a u))}(b)| + 1` elements;
   - Stage 2 item 4 then gives `H_ρ(B | Y_u) ≤ E_ρ log₂(|𝒲| + 1)`.
5. **Weighted Lemma 4.6, per `b`.**
   - For `b` with `ρ_B(b) > 0`, the conditional law is `ρ(· | b) = μ | A*(b)`.
   - Averaging step 4 over `u` and applying `Lemma46Weighted` for each such `b` gives
     `E_u H_ρ(B | Y_u) ≤ L − E_{b∼ρ_B} H(μ | A*(b))/(2(n+1)) + 4 E(n+1)`.
6. **Alice's entropy** (paper (8)). By Stage 2 items 6 and 5 (the split on `G` again),
   `H(μ) = H_{μ⊗ν}(A | B) ≤ 1 + p · log₂ (n+1)! + Pr(G) · E_{b∼ρ_B} H(μ | A*(b))`. The last
   step is Stage 2 item 2 applied to `ρ`.
7. **Combine.** Average step 3 over `u`, insert 5 and 6, and use `Pr(G) ≤ 1` on the positive
   terms. This gives
   `E_u H(B | Y_u) ≤ L − H(μ)/(2(n+1)) + 4E + 1 + 1/(2(n+1)) + (3/2) p L`, and
   `(3/2) p L ≤ 3 (n+1)³ √δ L`. Since `E ≥ 1`, `K = 7` suffices.

### Stage 5: Lemma 5.2 from Lemma 5.3 (`GraphConnectivity/RandomizedRecurrence.lean`)

`lemma52_of_lemma53 (h : Lemma53) : Lemma52`, with the same `K`. This can run in parallel with
Stage 4.

1. **Shape of `S'`.** `connRecBound K δ n = connRecBound K 0 n + R_n √δ` with `R_n ≥ 0`. Hence
   `connRecBound K · n` is monotone, and
   `∑_v w_v · connRecBound K δ_v n ≤ connRecBound K (∑_v w_v δ_v) n` (Stage 2 item 8).
2. **Induction on `n ≥ 1`.** The base case `n = 1`: `Perm (Fin 1)` is a singleton, so both
   sides are `0`.
3. **Step `n → n + 1`.** Let `π = μ.prod ν`, fix `u`, and write `V = A u`,
   `A' = shrink u V A`, `B' = shrink u V B`.
   - `H(π) = H(V, A', B', B)`. The map is injective because `(V, A')` determines `A`
     (`shrink_injOn`).
   - Chain rule and coarsening (Stage 2 item 3) give
     `H(π) ≤ H(V) + H((A', B') | V) + H(B | V, B')`.
   - `H(V) ≤ L`.
   - By Stage 2 item 2, `H((A', B') | V) = ∑_v Pr(V = v) · H(μ_v ⊗ ν_v)`, where
     `μ_v = (μ | a u = v).law (shrink u v)` and `ν_v = ν.law (shrink u v)`. The conditional
     law is a product, because `V` depends only on `A`.
   - `Δ(μ_v ⊗ ν_v) ≤ δ_v := Pr(rejected | V = v)`, because restriction preserves acceptance
     (§2, reading notes). Also `∑_v Pr(V = v) δ_v = Δ(μ ⊗ ν) ≤ δ`.
   - The inductive hypothesis and step 1 give `H((A', B') | V) ≤ connRecBound K δ n`.
4. **Apply Lemma 5.3.** Average over `u` and apply `Lemma53`. By swapping the factors if
   needed, assume `H(μ) ≥ H(π)/2`. Rearranging gives
   `(1 + 1/(4(n+1))) H(π) ≤ connRecBound K δ n + 2L + K(E(n+1) + √δ (n+1)³ L)`, which is
   `H(π) ≤ connRecBound K δ (n+1)` by `connRecBound_recurrence`.

### Stage 6: from Lemma 5.2 to Theorems 5.1 and 1.2 (`GraphConnectivity/RandomizedLowerBound.lean`)

Everything here is conditional on `Lemma52`, so it can start right after Stage 1.

1. **Solved recurrence.** For `n ≥ 1`, `K, δ ≥ 0`:
   `connRecBound K δ n ≤ (4/5) n (2 log₂ n + K E(n) + K √δ n³ log₂ n)`.
   - This is the induction of `rectLog_le` with the nondecreasing term
     `g(n) = 2 log₂ n + K(E(n) + √δ n³ log₂ n)`.
   - Factor out a generic "recurrence with nondecreasing inhomogeneity" lemma, and reprove
     `rectLog_le` from it if convenient.
2. **Corruption witness.** For `0 ≤ δ`, Lemma 5.2 gives
   `CorruptionBound (BConn n) (FinDist.uniform univ _) true δ (2 ^ connRecBound K δ n / (n! · n!))`.
   - An empty rectangle has mass `0`.
   - For a nonempty one, `Δ(unif A ⊗ unif B)` is the corrupted fraction, and
     `H = log₂ |A| + log₂ |B|` (`entropy_uniform`).
3. **Small error** (`bconnSmallErrorLowerBound_of (h : Lemma52) : BConnSmallErrorLowerBound`).
   Take `δ = n^{−8}`, so `√δ n⁴ = 1`.
   - If `ε n^{10} ≤ 1` and `n ≥ 3`, then `1/n − ε − ε/δ ≥ 1/(2n)`.
   - `corruption_le` and item 1 give the explicit bound
     `c ≥ 2 log₂ n! − log₂(2n) − connRecBound K δ n
        ≥ (2/5) n log₂ n − 2n/ln 2 − 1 − (1 + 4K/5) log₂ n − (4/5) K n E(n)`.
   - From this, `c ≥ (1/5) n log₂ n` for `n ≥ n₁`, with an explicit `n₁`: `2^300` suffices for
     `K = 7`, by the method of `lowerBound_remainder_le`.
4. **All errors** (`bconnRandomizedLowerBound_of (h : BConnSmallErrorLowerBound) :
   BConnRandomizedLowerBound`). Let `a₀` be the small-error constant.
   - **`ε ≤ n^{−10}`:** direct, since `log₂ min(1/ε, n) ≤ log₂ n`.
   - **`n^{−10} < ε ≤ 1/64`:**
     - `2ε(4ε(1−ε))^t ≤ (√ε)^t` for `t ≥ 1`.
     - With `t = ⌈20 log₂ n / log₂(1/ε)⌉₊`, the amplified error is at most `n^{−10}`, and
       `2t + 1 ≤ 70 log₂ n / log₂(1/ε)`.
     - Hence `c ≥ (a₀/70) n log₂(1/ε)`.
   - **`1/64 < ε < 1/3`:** first apply `hasPublicCoin_amplify_third`, at cost `81c` and error
     `1/156`, then the previous case. This works because `log₂ min(1/ε, n) ≤ 6` here.
5. **Graph connectivity** (`connRandomizedLowerBound_of`).
   - Compose `bconnToPort`, `Conn.relabel` and `padReduction` into a reduction from
     `BConn ⌊N/4⌋` to `Conn (Fin N)`, and apply `HasPublicCoinProtocol.of_reduction`.
   - Then `log₂ min(1/ε, ⌊N/4⌋) ≥ (1/2) log₂ min(1/ε, N)` for `N ≥ 64`.
6. **Private coins.** Derive both private-coin forms from the public-coin ones.

### Stage 7: integration (`GraphConnectivity/RandomizedMain.lean`)

- Discharge the targets: `lemma53`, `lemma52`, `bconnSmallErrorLowerBound`,
  `bconnRandomizedLowerBound`, `connRandomizedLowerBound`, and the private-coin and explicit
  forms.
- Check that `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`, and that
  the zero-division scan is clean.
- Update the README, `docs/CONVENTIONS.md` and the status block of this plan.

## 5. Schedule and parallel tracks

```
Stage 1 ──┬── Stage 2 ──┬── Stage 4 (needs 2, 3) ──┐
          ├── Stage 3 ──┘                          ├── Stage 7
          │             └── Stage 5 (needs 2; takes Lemma53 as hypothesis) ──┤
          └── Stage 6 (takes Lemma52 as hypothesis) ─────────────────────────┘
```

- **Wave 1:** Stages 2, 3 and 6 run in parallel, one worktree and branch each.
- **Wave 2:** Stages 4 and 5 run once Stages 2 and 3 are merged.
- **Wave 3:** Stage 7.

The workflow is the one used for the Lovett plan:
- subagents write code;
- the coordinating session runs every gate, audit, merge and finish;
- audit records and `.lean-loop/` are gitignored, so each worktree keeps its own copies and the
  coordinator merges `brief.md` sections and `config.toml` targets by hand. In git, only the root
  import lists are shared between tracks, and they are merged by union.

Before each audit, check for declaration-name clashes between tracks.

**Expected sizes.** These are rough guesses from the comparable existing files:
- Stage 2: 300–450 lines;
- Stage 3: 250–350 lines;
- Stage 4: 450–700 lines (the hardest);
- Stage 5: 350–500 lines;
- Stage 6: 350–500 lines;
- Stage 7: under 100 lines.

## 6. Constants

| Constant | Value | Where |
| --- | --- | --- |
| `K` in `Lemma46Weighted` | `4` | Stage 3, as in `lemma46` |
| `K` in `Lemma53`, `Lemma52` | `7` (any explicit `K ≥ 1` the arithmetic gives) | Stages 4–5 |
| `δ` | `n^{−8}` | Stage 6 item 3 |
| small-error threshold | `ε n^{10} ≤ 1` | `BConnSmallErrorLowerBound` |
| small-error constant | `1/5` for `n ≥ n₁` (about `2^300`) | Stage 6 item 3 |
| `a` in Theorem 5.1 | about `a₀ / (70 · 81)` | Stage 6 item 4 |
| `a` in Theorem 1.2 | about `a / 16` | Stage 6 item 5 |

## 7. Validation and completion gates

- `lake build --wfail` passes. There is no `sorry`, `admit`, `axiom` or `native_decide`.
  Proved results use only the three standard axioms.
- The zero-division scan reports no hits. No statement or proof relies on `x / 0 = 0`,
  `logb 2 0` or `√` of a negative number.
- Each stage adds its headline theorems to `.lean-loop/config.toml` targets and its section to
  `.lean-loop/brief.md`, and extends `CommunicationComplexityChecks/RandomizedConnectivity.lean`.
- The protected statements of §1 never change without the user's approval.

## 8. Risks

- **Conditional-entropy bookkeeping.** This is the most likely source of friction in Stages 4
  and 5. Stage 2 exists so that later stages manipulate entropies of `FinDist.cond`
  distributions, not raw `shannon` sums.
- **Decidability and finsets of permutations.** `B*`, `B*(b)` and `A*(b)` are `filter`s over
  `Perm (Fin (n+1))`. Use `open Classical` locally, as `maxRect` does, and keep instance
  arguments out of statements.
- **Weighted averaging.** `sum_entropy_le_card_mul_entropy` and `law_unif_comp_equiv` are stated
  for uniform spaces. The product versions (Stage 2 item 9) are the only new ingredient of the
  weighted Lemma 4.6.
- **Large thresholds.** `n₀ ≈ 2^300` is harmless for an asymptotic statement, as `2^160` was for
  Theorem 4.1.
