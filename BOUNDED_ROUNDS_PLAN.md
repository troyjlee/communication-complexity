# Bounded-round lower bounds for connectivity: formalization plan

Formalize Sections 6 and 7 of Zhijun Zhang, *Settling Nondeterministic Communication Complexity
of Graph Connectivity* (ECCC TR26-269, [`docs/nondeterministic.pdf`](docs/nondeterministic.pdf),
printed pages 21–36). With the earlier plans this completes the paper's four headline results
(Theorems 1.1–1.4). The results:

- **Theorem 7.1** (Theorem 1.4): for `r = o(log n)`, every `r`-round randomized protocol for the
  composed problem `IP∘PC_{n,r}` with constant error `< 1/2` costs `Ω(n log n)`. The weaker bound
  of Section 7.1, `Ω(n/r · log n)`, comes first.
- **Theorem 6.1** (Theorem 1.3): for `r = o(log N)`, `r`-round randomized protocols for `bConn_N`
  and for `N`-vertex connectivity cost `Ω(N/r · log N)`.
- **Theorem 6.2**: the same bound for deciding whether a graph is bipartite, cycle-free, Eulerian
  or Hamiltonian.
- **Corollary 6.3**: a `p`-pass randomized streaming algorithm for connectivity needs
  `Ω(N/p² · log N)` bits of memory.

**Status (2026-11-07): complete.** Every target is proved without hypotheses
(`roundsTargets`, `Rounds/Main.lean`): Theorem 7.1 (`ipPcLowerBound`), Theorem 6.1
(`bconnRoundLowerBound`, `connRoundLowerBound`), Theorem 6.2 for the four properties, and
Corollary 6.3 (`streamingConnLowerBound`). Stages 1–6 are approved and merged; Stage 7 is
the integration. The target statements are in
`CommunicationComplexity/Rounds/Interfaces.lean`, and the sanity checks in
`CommunicationComplexityChecks/Rounds.lean`.

**Out of scope.**
- Planarity in Theorem 6.2. Mathlib has no notion of planar graphs, and the paper's argument
  needs Kuratowski's theorem in one direction (a `K₅` minor rules out planarity) and an explicit
  embedding in the other.
- Appendix C (the bound for more rounds) and Appendix B (round-efficient protocols for pointer
  chasing). Section 6 needs only Theorem 7.1.

The repository APIs named below were inspected on 2026-11-06.

## 1. Target statements

As in the earlier plans, each target is a `Prop`-valued definition with an `Iff.rfl` pin, so
nothing is assumed. Conditional steps take targets as hypotheses (`*_of`), and a final module
discharges all of them.

### 1.1 The model

**Rounds.** The paper's convention (Section 3, footnote 10): Alice sends in round 1, the speakers
alternate, and only the receiver of the last round outputs. Messages may have any length,
including zero. For a protocol with local outputs (`LProtocol`, `Protocol/Output.lean`):

- `LProtocol.WithinRounds s k π`: the current round belongs to `s` (`false` for Alice), and `k`
  rounds remain, counting the current one. The current speaker may continue while `1 ≤ k`. A
  change of speaker starts a new round and needs `2 ≤ k`. Leaves are always allowed.
- `LProtocol.OutputBy b π`: every leaf is an output of Bob (`b = true`) or of Alice
  (`b = false`).
- `LProtocol.IsRoundProtocol r π := π.WithinRounds false r ∧ π.OutputBy (decide (r % 2 = 1))`.
  The receiver of round `r` is Bob when `r` is odd. A path may end before round `r`; the later
  rounds are then empty, and the receiver of round `r` still outputs. If Bob speaks first,
  Alice's round 1 is empty and counts as a round.
- `HasRoundPublicCoinProtocol P r ε c`: a distribution `μ` on seeds and `LProtocol`s `π s`. Every
  supported seed has depth at most `c` and is an `r`-round protocol, and the worst-case error
  `oneWayErrProb P μ π x y` (defined for every `LProtocol`, `Information/Interfaces.lean`) is at
  most `ε` on valid inputs.
- `HasRoundProtocol P r c`: a deterministic `r`-round protocol of depth at most `c` that solves
  `P`. Used for the matching upper bounds.

The output convention matters. A model that let a path end early with the receiver of its own
last message outputting would be a different (stronger) model: at round `r − 1` the receiver of
that round holds the pair `(A_r, B_r)`. The paper's proof of Lemma 7.7 needs the output to come
from the holder of `(A_{r−1}, B_{r−1})`.

**`IP∘PC_{n,r}`** (Section 1.1). The input is two bit vectors `X, Y ∈ {0,1}^n` and `2r`
permutations `A_1, …, A_r, B_1, …, B_r` of `[n]`. Alice holds `A_i, B_i` for odd `i`. Bob holds
`X`, `Y` and `A_i, B_i` for even `i`. The answer is `⟨A_r ⋯ A_1 X, B_r ⋯ B_1 Y⟩ mod 2`.
- `permAct σ w = w ∘ σ⁻¹`, the permutation matrix of Section 3: `(σ w)(σ i) = w i`.
- `chainPerm f = f (r−1) * ⋯ * f 0` for `f : Fin r → Perm (Fin n)`, so `f 0` acts first. Round
  `i + 1` of the paper is index `i : Fin r`.
- `IpPcAlice n r = Fin ((r + 1) / 2) → Perm (Fin n) × Perm (Fin n)`, the pairs of rounds
  `1, 3, 5, …`.
- `IpPcBob n r = (Fin n → Bool) × (Fin n → Bool) × (Fin (r / 2) → Perm (Fin n) × Perm (Fin n))`:
  `X`, `Y` and the pairs of rounds `2, 4, …`.
- `ipPcPair α β i`: the pair of round `i + 1`. It is Alice's entry `i / 2` for even `i`, and
  Bob's entry `i / 2` for odd `i`.
- `ipPC n r`: the total problem with value `decide (dot (permAct A X) (permAct B Y) = 1)`, where
  `A` and `B` are the `chainPerm`s of the two coordinates of `ipPcPair` and `dot` is the inner
  product mod 2 of `Examples/RandomizedEquality.lean`.

**Cycles.** `cycleCount σ = Nat.card (Quotient (Perm.SameCycle.setoid σ))`, the paper's `cyc(σ)`
with fixed points counted.

**Graph properties** (Theorem 6.2). `GraphProp V Q` is the problem with Alice's and Bob's simple
graphs on `V`, the promise that their edge sets are disjoint, and the value `decide (Q (G ⊔ H))`.
It is `Conn V` (`GraphConnectivity/Connectivity.lean`) when `Q` is `Connected`. The four
properties are:
- bipartite, `G.Colorable 2`;
- cycle-free, `G.IsAcyclic`;
- Eulerian, `HasEulerianCircuit G`: some closed walk is Eulerian (`Walk.IsEulerian`);
- Hamiltonian, `G.IsHamiltonian` (Mathlib).

**Streaming** (Corollary 6.3).
- A deterministic `p`-pass algorithm with `S` bits of memory, `StreamAlg N p S`, has states
  `Fin (2 ^ S)`, an initial state, a transition `step k` for each pass `k`, and an output map.
  Pass `k` folds `step k` over the stream, starting from the previous pass's final state.
- `IsEdgeStream G s`: the list `s` contains each edge of `G` exactly once and nothing else.
- `HasConnStreamAlg N p ε S`: a distribution over such algorithms (public randomness, fixed for
  all passes). On every graph and every stream of its edges, the probability of a wrong answer
  to "is `G` connected?" is at most `ε`.

### 1.2 The targets

Constant error `< 1/2` is a quantifier: `∀ ε < 1/2`, then constants depending on `ε`.
`r = o(log n)` is replaced by the stronger `r ≤ b log₂ n` with an existential `b > 0`: a
function `r(n) = o(log n)` satisfies it eventually, with the same constant `a`.

```lean
-- Claim 7.4: one constant K, all n ≥ 2, m, σ, and Q with maximum probability ≤ M
def CycleMomentBound : Prop :=
  ∃ K : ℝ, ∀ n m : ℕ, 2 ≤ n → ∀ (σ : Fin m → Perm (Fin n))
    (Q : FinDist (Fin m → Perm (Fin n))) (M : ℝ), (∀ τ, Q.prob τ ≤ M) →
      ∑ τ, Q.prob τ * 2 ^ (∑ i, cycleCount ((σ i)⁻¹ * τ i)) ≤
        ((n.factorial : ℝ) ^ m * M * 2 ^ (K * m * n)) ^ (1 / Real.logb 2 n)

-- Lemma 7.3: E_{w,z} 2^{D₂(Q^{(w,z)})} = ∑_{w,z} ∑_u Q^{(w,z)}(u)² ≤ 2^{(D∞(Q) + K n)/log n}
def CollisionGainBound : Prop :=
  ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (Q : FinDist (Perm (Fin n) × Perm (Fin n))) (M : ℝ),
    (∀ p, Q.prob p ≤ M) →
      ∑ w : Fin n → Bool, ∑ z : Fin n → Bool,
          ∑ u, ((Q.law fun p => (permAct p.1 w, permAct p.2 z)).prob u) ^ 2 ≤
        ((n.factorial : ℝ) ^ 2 * M * 2 ^ (K * n)) ^ (1 / Real.logb 2 n)

-- Section 7.1 and Theorem 7.1
def IpPcWeakLowerBound : Prop :=
  ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ b * Real.logb 2 n → ∀ c : ℕ, HasRoundPublicCoinProtocol (ipPC n r) r ε c →
      a * n * Real.logb 2 n / r ≤ c
def IpPcLowerBound : Prop := -- the same with conclusion a * n * Real.logb 2 n ≤ c

-- Theorem 6.1, for bConn_N (N = 2n) and for Conn (Fin N)
def BConnRoundLowerBound : Prop := -- as IpPcWeakLowerBound, for BConn n
def ConnRoundLowerBound : Prop := -- as IpPcWeakLowerBound, for Conn (Fin N)

-- Theorem 6.2, for each of the four properties Q
def GraphPropRoundLowerBound (Q : ∀ N : ℕ, SimpleGraph (Fin N) → Prop) : Prop :=
  -- as ConnRoundLowerBound, for GraphProp (Fin N) (Q N)

-- Corollary 6.3
def StreamingConnLowerBound : Prop :=
  ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : ℕ, 1 ≤ p →
    (p : ℝ) ≤ b * Real.logb 2 N → ∀ S : ℕ, HasConnStreamAlg N p ε S →
      a * N * Real.logb 2 N / p ^ 2 ≤ S
```

**Notes on the statements.**
- `D∞(Q) = log₂ (|U| · max Q)`. A bound `M` on the probabilities replaces the maximum, so
  `2^{D∞(Q)} ≤ (n!)^m M`. `2^{D₂(P)} = |U| · ∑ P(u)²`, so the expectation over uniform
  `(w, z) ∈ ({0,1}^n)²` of `2^{D₂}` is the double sum in `CollisionGainBound`. No logarithm of
  a probability appears.
- `CycleMomentBound` holds for `m = 0` too (both sides are at least `1`), so the paper's
  `m ≥ 1` is dropped.
- A negative error is impossible, so `ε < 1/2` needs no lower bound.
- `r = 0` is excluded: `IP∘PC_{n,0}` is Bob's own inner product.

Private coins are not treated: the round-bounded private-coin model is not defined here, and
public coins are the stronger model.

The final module also exports:
- the matching upper bound: `HasRoundProtocol (Conn (Fin N)) 1 (N · ⌈log₂ N⌉)`, the one-way
  protocol of `conn_hasProtocol` with Bob outputting. So for constant `r` the `r`-round
  complexity of connectivity is `Θ(N log N)`;
- a trivial protocol for `IP∘PC_{n,r}` with exactly `r` rounds, in which one party sends their
  input (Alice for odd `r`, Bob in round 2 for even `r`), which checks that the hypotheses are
  satisfiable.

## 2. Mathematical route and design decisions

1. **The probability space.** After coin fixing, a deterministic `r`-round protocol `π` has
   error at most `ε` on uniformly random inputs. Write `U_0 = (X, Y)` and `U_i = (A_i, B_i)` for
   `1 ≤ i ≤ r`; all are independent and uniform. Alice's input is `(U_1, U_3, …)` and Bob's is
   `(U_0, U_2, …)`, so the owner of `U_i` sends in round `i`. Write `W_0 = X`, `Z_0 = Y`,
   `W_i = A_i W_{i−1}` and `Z_i = B_i Z_{i−1}`. Then the answer is `⟨W_r, Z_r⟩`.
2. **Histories with rectangle fibers.** Every conditioning in Section 7 is on an event of the
   form `{H = h}`, where the history `H` collects revealed inputs, round messages and, in
   Section 7.2, virtual messages. Each such event is a rectangle `S × T` of Alice's and Bob's
   inputs, so under the uniform prior the conditional law is uniform on `S` times uniform on `T`.
   - Each refinement reveals a function of one party's input and the current history.
   - It keeps the rectangle form, and leaves the other party's conditional law unchanged.
   - This is the only "rectangle property" the paper uses. It is proved once, for general
     finite products, and every conditional law in the proof is a marginal of a uniform law on a
     set.
3. **Round transcripts.** For an `r`-round `LProtocol`, `roundPrefix π i x y` is the transcript up
   to the end of round `i`.
   - The event `{roundPrefix π i = t}` is a rectangle.
   - The round-`(i+1)` prefix is determined by the round-`i` prefix and the sender's input.
   - The output is determined by the receiver's input and the full transcript.
   - There are at most `2^c` prefixes for depth `c`.
4. **The single-round inequalities, as pure statements.**
   - **Lemma 7.3** (`CollisionGainBound`): expand
     `E_{w,z} 2^{D₂} = E_{(a,b),(a',b') ∼ Q} Pr_{w,z}[a⁻¹a' w = w] Pr_{w,z}[b⁻¹b' z = z] · 4^n`.
     A permutation `σ` fixes exactly `2^{cyc σ}` bit vectors (vectors constant on cycles,
     `fixedVectors_card`). Then apply Claim 7.4 with `m = 2`.
   - **Claim 7.4** (`CycleMomentBound`):
     - Reduce to `σ = 1` by left translation, which keeps `M`.
     - Split at `t = (log₂((n!)^m M) + K m n) / log₂ n`. Small terms give at most `2^t`.
     - Large terms: at most `2^{mn} n^{mn − t}` tuples have `∑ cyc > t`. Each has probability at
       most `M`, and `n! ≥ (n/e)^n` (`log_factorial_ge`). So they contribute at most `1` once
       `K ≥ 4`.
     - Hence the left side is at most `2^t + 1 ≤ 2^{t+1}`; `K = 5` suffices.
   - **Counting by cycles**: `#{σ ∈ S_n : cyc σ = s} ≤ 2^n n^{n−s}`. Use `Perm.decomposeFin`:
     removing an element is a bijection `S_{n+1} ≃ Fin (n+1) × S_n`, and it lowers `cyc` by one
     exactly when the element is a fixed point. That gives the recursion
     `N(n+1, s) = N(n, s−1) + n N(n, s)`. The paper's encoding by cycle minima is the same
     argument.
   - **Identity (14)**: for `Q'` the law of `a⁻¹b`,
     `∑_{w,z} (E_Q (−1)^{⟨aw, bz⟩})² = 2^n E_{c,c' ∼ Q'} 2^{cyc(c⁻¹c')}`, by
     `∑_w (−1)^{⟨w, v⟩} = 2^n [v = 0]` and the fixed-vector count. Also `max Q' ≤ n! · max Q`,
     the paper's `D∞(Q') ≤ D∞(Q)`.
   - **Step inequality** (the core of Lemmas 7.6 and 7.9.2). Let `P` be a law on `({0,1}^n)²`
     with `4^n ∑ P² ≤ 2^φ`, and let `Q` be a law on `Perm²` with `(n!)² max Q ≤ 2^d`. Then
     `Pr_{(w,z) ∼ P}[4^n ∑ (Q^{(w,z)})² > 2^{φ + (d + K₁ n)/log₂ n}] ≤ 2^{−n / log₂ n}`
     with `K₁ = 13`, by Markov and Cauchy–Schwarz as in the paper (any `K₁ ≥ 12` works with
     Lemma 7.3's `K = 10`).
   - **Final inequality** (the core of Lemmas 7.7 and 7.9.3). Let `|f| ≤ P` pointwise and `Q`
     be as above. Then `|∑_{w,z} f(w,z) E_Q (−1)^{⟨aw, bz⟩}| ≤ 2^{(−n + φ + (d + 5n)/log₂ n)/2}`,
     by Cauchy–Schwarz, identity (14) and Claim 7.4 with `m = 1`.
5. **The weak bound (Section 7.1).**
   - Use deterministic thresholds `Φ_i = i (c + 14 n) / log₂ n` in place of the paper's
     `∑_{j ≤ i} (L_j + K n)/log n`. Since `L_j ≤ c`, this only weakens Lemma 7.5's event. The
     step inequality with `d = c + n` raises the threshold by `(c + n + 13 n)/log₂ n` per round.
   - **Lemma 7.5**: `Pr[D∞(U_i | γ_{i−1}, m_i) > c + n] ≤ 2^{−n}`. Fix the other party's input
     and the revealed components. The round-`i` prefixes take at most `2^c` values, and a prefix
     whose fiber has fewer than `(n!)^{2t} 2^{−c−n}` points contributes at most that many.
   - **Lemma 7.6**: the step inequality. Its hypothesis on `P` comes from `¬E_{i−1}` and item 2:
     the law of `(W_{i−1}, Z_{i−1})` does not change when the other party's information is
     revealed.
   - **Lemma 7.7**: the final inequality. Given `(γ_{r−1}, m_r)`, the output depends only on
     `U_{r−1}`, and `(W_r, Z_r)` only on `U_r` and `(W_{r−1}, Z_{r−1})`.
   - **Chaining** gives `Pr[correct] ≤ 1/2 + 2^{−n/4} + r (2^{−n} + 2^{−n/log₂ n})`.
     This is below `1 − ε` for large `n` once `Φ_r = r(c + 14n)/log₂ n ≤ n/2`. So `a = 1/4` and
     `b = 1/56` work for every `ε < 1/2`, with `n₀` depending on `ε`.
6. **The full bound (Section 7.2).**
   - **Virtual messages**: `M̂_i = ⌊−log₂ Pr(U_i = u_i | γ_{i−1}, m_i)⌋` refines the history by
     a function of `U_i` alone, so item 2 applies unchanged.
     - Equation (15): given `M̂_i`, all probabilities of `U_i` lie within a factor `2` of each
       other, so `D∞ ≤ D₁ + 1`.
     - Lemma 7.8: `M̂_i` takes at most `2 r log₂ n! + 2` values, since supported probabilities
       are at least `(n!)^{−2r}`.
   - **Lemma 7.9.1**:
     `E ∑_i D₁(U_i | γ_{i−1}, m'_i) = ∑_i I(U_i; Γ_{i−1}, M'_i) ≤ I(U_{≤r}; M'_{≤r}) ≤ c + C r log₂ n`,
     by the chain rule (`condMutualInfo_pair`) and Fact A.3. Fact A.3: if `I(X; Z | W) = 0`,
     then `I(X; Y | W) ≤ I(X; Y | W, Z)`, by two chain rules and nonnegativity.
   - The thresholds `Φ_i = ∑_{j ≤ i} (D₁(U_j | γ_{j−1}, m'_j) + 1 + 14 n) / log₂ n` are now
     functions of the history. Items 2 and 3 are the step and final inequalities as before.
   - **Constant error without amplification**: put `δ = (1 − 2ε)/4`. Replace the paper's event
     `∑ D₁ > 20L` by `∑ D₁ > T` with `T = (c + C r log₂ n)/δ`. Markov gives `Pr ≤ δ`, and
     `Φ_r ≤ n/2` once `c ≤ δ n log₂ n / 8`. So `a = (1 − 2ε)/32` works.
7. **The reduction (Section 6.1), in permutation form.** Two lemmas replace the graph.
   - **Layered full cycle**: for `1 ≤ K`, if `σ (k, v) = (k + 1 mod K, ψ_k v)` on `Fin K × S`,
     then `σ` is a full cycle iff `ψ_{K−1} ∘ ⋯ ∘ ψ_0` is a full cycle on `S`. The hypothesis
     `1 ≤ K` is needed: with `K = 0` the carrier is empty, so `σ` is vacuously a full cycle, while
     the empty composite is the identity on `S`.
   - **Layers to `BConn`**: for `1 ≤ L`, let `Θ = ψ_{L−1} ∘ ⋯ ∘ ψ_0` on `S`, where each `ψ_ℓ` is
     computed by one party. Then "`Θ` is a full cycle" reduces locally to `BConn (L · |S|)`. Alice's
     permutation maps `(k, v)` to `(k, ψ^A_k v)`, and Bob's has inverse
     `(k, u) ↦ (k + 1, ψ^B_k u)`. A layer owned by one party is the identity for the other. So
     `b⁻¹ a (k, v) = (k + 1, ψ^B_k ψ^A_k v)`, and the layered lemma applies.
   - The layers on `S = Fin n × Fin 4`, from the paper:
     - four blocks, each a product layer `σ_X^{X_j}` or `σ_Y^{Y_j}` on the last index (Bob's);
     - then `A_1, …, A_r, B_r⁻¹, …, B_1⁻¹` (blocks 1 and 3) or `B_1, …, B_r, A_r⁻¹, …, A_1⁻¹`
       (blocks 2 and 4) on the middle index, owned by the owner of each round;
     - then the fixed shift `(j, k) ↦ (j + 1, k)` for `j < n − 1`, and
       `(n − 1, k) ↦ (0, π k)`;
     - in all, `L = 8r + 5` layers.
   - By equations (10) and (11), the four blocks map `(j, k)` to `(j, τ^{X_j Y_{C j}} k)`, where
     `C = (B_r ⋯ B_1)⁻¹ A_r ⋯ A_1`. With the shift, `Θ (j, k) = (j + 1, τ^{X_j Y_{C j}} k)` for
     `j < n − 1` and `Θ (n − 1, k) = (0, π τ^{X_{n−1} Y_{C (n−1)}} k)`. The layered lemma (with
     `K = n` and `S = Fin 4`) reduces "`Θ` is a full cycle" to "`π τ^O` is a full cycle on
     `Fin 4`", where `O = ∑_j X_j Y_{C j} = ⟨A X, B Y⟩ mod 2`.
   - In 0-indexed labels, `σ_X = (0 1)(2 3)`, `σ_Y = (1 2)`, `τ = (0 3)(1 2)` and `π = (0 1 2 3)`.
     `σ_Y σ_X σ_Y σ_X = τ`, `π` is a 4-cycle and `π τ = (1 3)` is not; all are checked by
     `decide`. So `BConn = ¬ IP∘PC`, through a local reduction with `m = 4n(8r + 5)`.
   - **Padding**: `BConn m` reduces to `BConn m'` for `1 ≤ m ≤ m'`. Bob extends `b` by the
     identity, and Alice composes the extension of `a` with the cycle
     `(0 m m+1 … m'−1)`. This inserts the new points into the cycle through `0`.
   - `Conn (Fin N)` follows from the port gadget `bconnToPort`, `Conn.relabel` and
     `padReduction`. All of these are local reductions, which preserve rounds, depth and error.
   - **Constants**: given `n ≥ n₀` and `r ≤ b log₂ n`, take `n' = ⌊n / (4(8r + 5))⌋`. Then
     `log₂ n' ≥ (log₂ n)/2` for large `n`.
8. **Other graph properties (Section 6.2).** Build the graph of the reduction explicitly: the
   union of Alice's and Bob's matchings, with `e₁, e₂` the two shift edges into `(0, 0, 0)` and
   `(0, 0, 2)` (the paper's `(0,1,1)` and `(0,1,3)`, 0-indexed). It is a single cycle if the
   answer is `0`. Otherwise it is three cycles, and `e₁, e₂` lie on different ones: the cycles of
   `π τ` are `{0}`, `{2}` and `{1, 3}`. `matchingGraph_reachable_iff` identifies components with cycles of
   `b⁻¹ a`.
   - **Bipartite**: subdivide `e₁` and `e₂`. A single even cycle stays even, while three cycles
     give two odd cycles.
   - **Cycle-free**: delete `e₁` and `e₂`. A single cycle becomes two paths, while three cycles
     keep a cycle through neither edge.
   - **Eulerian, Hamiltonian**: every vertex has degree `2`, so each holds iff the graph is
     connected.
   - **Vertex counts**, for every `N` (the targets quantify over all large `N`, not only even
     `N` as in footnote 16). The padding depends on the property:
     - bipartite and cycle-free: add isolated vertices. They keep a 2-coloring
       (`Colorable.map`) and lie on no cycle.
     - Eulerian and Hamiltonian: subdivide a Bob edge into a path of the needed length. This keeps
       the graph a disjoint union of cycles with the same number of cycles, so each property still
       holds iff there is one cycle. Isolated vertices would break Hamiltonicity.
     - Subdivision must not be used for bipartiteness: an odd number of new vertices turns the
       accepting even cycle into an odd one.
     - The checks file shows both facts on small graphs: the 4-cycle is bipartite and the 5-cycle
       is not, while isolated vertices keep any bipartite graph bipartite on any larger vertex
       set, odd or even.
9. **Streaming (Corollary 6.3).** Run Alice's edges, then Bob's (disjoint by the promise).
   - Pass `k`: Alice runs her part and sends the state (`S` bits); Bob runs his part and sends
     the state back, except after the last pass, when he outputs.
   - That is a `(2p − 1)`-round protocol with communication `(2p − 1) S`, and its receiver of the
     last round is Bob.
   - Theorem 6.1 with `r = 2p − 1` gives `(2p − 1) S ≥ a N log₂ N / (2p − 1)`, so
     `S ≥ (a/4) N log₂ N / p²`.

## 3. Existing foundations to reuse

| Module / API | Role |
| --- | --- |
| `Protocol/Output.lean`: `LProtocol`, `run`, `depth`, `comap`, `map`, `IsOneWay`, `hasOneWayProtocol_of_factor` | The round model; one-round protocols; closure under reductions |
| `Information/Interfaces.lean`: `oneWayErrProb` | Error of public-coin `LProtocol`s |
| `Randomized/Basic.lean`: `wrong`, `pointDist`, coin-fixing pattern of `HasPublicCoinProtocol.hasDistributional` | Randomized model, Yao's easy direction |
| `Probability/Finite.lean`, `Uniform.lean`, `Conditioning.lean`, `Events.lean`: `FinDist`, `law`, `prod`, `unif`, `cond`, `eventMass` | Conditional laws on rectangles |
| `Probability/MutualInformation.lean`: `condMutualInfo_pair`, `condMutualInfo_nonneg`, `mutualInfo_le_entropy_right`, `condMutualInfo_eq_zero_of_indep` | Lemma 7.9.1 |
| `Probability/ConditioningEntropy.lean`: `condEntropy_le_of_support`, `condEntropy_eq_sum_cond` | `D₁` averages, entropy of message tuples |
| `Analysis/FactorialBounds.lean`: `log_factorial_ge` | `n! ≥ (n/e)^n` in Claim 7.4 |
| `Combinatorics/FullCycle.lean`: `IsFullCycle`, `IsFullCycle.permCongr` | Full cycles in the layered lemma |
| `GraphConnectivity/PermutationProblem.lean`, `Connectivity.lean`, `MatchingGraph.lean`: `BConn`, `Conn`, `bconnToPort`, `Conn.relabel`, `padReduction`, `conn_hasProtocol`, `matchingGraph_reachable_iff` | The reductions and the upper bound |
| `Examples/RandomizedEquality.lean`: `dot` | Inner product mod 2 |
| Mathlib: `Perm.SameCycle.setoid`, `Perm.decomposeFin`, `SimpleGraph.Colorable`, `IsAcyclic`, `IsHamiltonian`, `Walk.IsEulerian` | Cycles; graph properties |

## 4. Stages

### Stage 1: plan and target statements (this loop)

- `Rounds/Interfaces.lean`: the definitions and pins of §1.
- `CommunicationComplexityChecks/Rounds.lean`:
  - small values of `permAct`, `chainPerm` and `ipPC`;
  - `cycleCount 1 = n`, and the point mass at `σ` gives `2^{mn}` on the left of
    `CycleMomentBound`, so the bound is not vacuous;
  - the round model: a protocol in which Alice sends one bit and Bob outputs is a 1-round
    protocol, but not a 2-round one (the receiver of round 2 is Alice); a protocol in which Bob
    speaks first needs 2 rounds;
  - one-way protocols are 1-round protocols, so `HasRoundPublicCoinProtocol (ipPC n 1) 1 0 c`
    holds for some `c`;
  - `GraphProp V Connected` agrees with `Conn V`;
  - parity of padding: the 4-cycle is bipartite and the 5-cycle is not, and adding isolated
    vertices keeps a graph bipartite (§2 item 8).
- The `config.toml` targets and the `brief.md` section.

### Stage 2a: round transcripts and conditioning on rectangles (`Rounds/History.lean`)

- **Coin fixing**: a public-coin `r`-round protocol with worst-case error `ε` has a supported seed
  whose deterministic `r`-round protocol has uniform-average error at most `ε`.
- **Round prefixes** (§2 item 3): `roundPrefix`, its rectangle fibers, sender determination,
  output determination, and the `2^c` bound on prefixes.
- **Rectangle histories** (§2 item 2), for finite products `Ωᴬ × Ωᴮ` under a product of uniform
  laws:
  - a history whose fibers are rectangles has conditional law `unif S ⊗ unif T` on each fiber of
    positive mass;
  - refining by `(h, ω) ↦ g(h, ωᴬ)` (or by `ωᴮ`) keeps rectangle fibers, and leaves the law of
    every function of `ωᴮ` (or `ωᴬ`) on each fiber unchanged;
  - the two sides are independent on each fiber.
- **IP∘PC bookkeeping**: `U_i`, `W_i`, `Z_i` as functions of `(α, β)`, `⟨W_r, Z_r⟩` is the
  value of `ipPC`, and the ownership of each `U_i`.
- **As built.** `roundPrefix π i` follows `WithinRounds` (`roundPrefixFrom`); its values form a
  prefix-free set of tree paths, which gives the `2^c` bound. `RectFibers H` is the cut-and-paste
  property `H (a, b) = H (a', b') → H (a, b') = H (a, b)`, with fibers `fiberA H h ×ˢ fiberB H h`;
  `rectFibers_roundPrefix_reveal` is the paper's `Γ_i`. The receiver's output function is built by
  replaying the transcript (`replayA`, `replayB`), with no choice. The paper's `(A_i, B_i)` is
  `ipPcPerms α β i` (1-indexed), and `W_i`, `Z_i` are `ipPcW`, `ipPcZ`. The file is about twice
  the estimated size, mostly the six-case inductions over senders; a few generic `FinDist` lemmas
  live in it rather than under `Probability/`.

### Stage 2b: cycles and collision bounds (`Rounds/Cycles.lean`)

- `fixedVectors_card`: `#{w : w ∘ σ = w} = 2^{cycleCount σ}`.
- Counting by cycles (§2 item 4), and the tail bound for `m`-tuples.
- `cycleMomentBound : CycleMomentBound` with `K = 5`, and
  `collisionGainBound : CollisionGainBound` with `K = 10`.
- Identity (14), `max Q' ≤ n! · max Q`, and the step and final inequalities of §2 item 4.
- **As built.** The constants are smaller than expected: `K = 2` for Claim 7.4 (`cycleMoment_le`),
  `K = 4` for Lemma 7.3 (`collisionGain_le`), `K₁ = 6` in `collision_step` and `2n` in place of
  `5n` in `bias_final`. `collision_step_of_le` and `bias_final_of_le` give every larger constant,
  so the thresholds of §2 item 5 are unchanged.
  - Claim 7.4 does not split at `t`. By the power-mean inequality with exponent `log₂ n ≥ 1`,
    `E_Q 2^C ≤ (E_Q n^C)^{1/log₂ n} ≤ (M ∑_τ n^C)^{1/log₂ n}`, and
    `∑_{σ ∈ S_n} n^{cyc σ} = n (n + 1) ⋯ (2n − 1) ≤ n! · 4^n` (`sum_pow_cycleCount`). Stirling
    (`log_factorial_ge`) is not needed.
  - `sum_pow_cycleCount` (`∑_σ q^{cyc σ} = ∏_{k<n} (q + k)`) is proved through
    `Perm.decomposeFin` by counting invariant colorings, in place of the `N(n, s)` recursion. The
    tail bound `card_cycleCount_tail_le` follows from it by Markov's inequality; no other result
    depends on it.

### Stage 2c: closure and the reduction (`Rounds/Reduction.lean`)

- Round protocols are closed under local reductions (`comap`), complements (`map not`) and
  monotonicity. `HasRoundPublicCoinProtocol.of_reduction` and `.compl`.
- The layered full-cycle lemma, the layers-to-`BConn` reduction, the IP∘PC layers and their
  composite `Θ`, and the `Fin 4` computations.
- `ipPcToBConn : (ipPC n r).Reduction (BConn (4 * n * (8 * r + 5))).compl`, padding for `BConn`,
  and the chain to `Conn (Fin N)`.
- Conditional theorems:
  - `bconnRoundLowerBound_of (h : IpPcLowerBound) : BConnRoundLowerBound`;
  - `connRoundLowerBound_of (h : BConnRoundLowerBound) : ConnRoundLowerBound`;
  - the corresponding `Ω(N/r² · log N)` forms from `IpPcWeakLowerBound`.
- **As built.** The layers are `blockX ++ blockY ++ blockX ++ blockY ++ [shift]`, `2r + 1` layers
  per block and `8r + 5` in all, so the size is exactly `4n(8r + 5)` (`ipPcToBConn`, no
  hypotheses; `n = 0` is handled separately). `sum_dotTerm_eq_dot` checks `∑_j X_j Y_{C j}`
  against the `permAct`/`chainPerm` conventions of `ipPC`. Padding adds one point at a time
  (`bconnPadSucc`): Alice composes with a transposition with `0`, so the new points enter the
  cycle through `0` in the order `0 → m' − 1 → ⋯ → m`, which is equivalent to the cycle of §2
  item 7. The asymptotics use one transfer lemma, `lowerBound_transfer`, whose only analytic input
  is `log₂ x ≤ 3√x`; it holds for every `N ≥ N₀ = n₀² + 1` with no "large `n`" limit. The
  constants are `a/208` from `IP∘PC` to `BConn` and `a/16` from `BConn` to `Conn`. Three checks on
  `BConn 52` use `decide +kernel` (kernel-checked; plain `decide` exceeds the elaborator's
  recursion depth).

### Stage 3: the weak bound (`Rounds/IpPcWeak.lean`)

`ipPcWeakLowerBound : IpPcWeakLowerBound`, following §2 item 5, from Stages 2a and 2b. The
events and the chaining are written so that Stage 4 can reuse them with thresholds that depend on
the history.

**As built.** Generic fiber conditioning is in `Probability/FiberConditioning.lean` (`condAt H ω`,
the uniform law on the fiber of `ω`, which always has positive mass). The events and Lemmas 7.6
and 7.7 are proved in `Rounds/IpPcWeakEvents.lean` for any history family satisfying
`IsRoundHistory` (each `H i` refines `(H (i−1), W_{i−2}, Z_{i−2})` by data of the sender of round
`i`), with thresholds and min-entropy bounds that may depend on the history, so Stage 4 can reuse
them. `CollisionGrowth` is the paper's `E_i` literally (the collision of `(W_i, Z_i)` given
`(Γ_{i−1}, W_{i−1}, Z_{i−1}, M_i)`); `IsRoundHistory.law_ipPcWZ_eq` proves that it is the
collision of `Q^{(w,z)}`. With Stage 2b's `K₁ = 6` the thresholds are `Φ_i = i(c + 7n)/log₂ n`,
and the constants are `a = 1/4`, `b = 1/28`, `n₀ = max 2 (⌈18225/(1/2 − ε)²⌉ + 1)`, with no
limits (`2^y ≥ y²/5` and `(log₂ n)² ≤ 9n`). About 1880 library lines in three files.

### Stage 4: the full bound (`Rounds/IpPcFull.lean`)

`ipPcLowerBound : IpPcLowerBound`, following §2 item 6, from Stage 3's infrastructure and the
mutual-information toolkit.

**As built.** The virtual messages are a list `vmsgs π i` defined by recursion on `i`: `M̂_i` is
`⌊−log₂ q⌋₊` for the conditional probability `q > 0` of the actual `(A_i, B_i)` given
`(Γ_{i−1}, M_i)` including `M̂_{<i}` (`vmsgBase`). `ipPcFullHist π i = (ipPcHist π i, vmsgs π i)` is
an `IsRoundHistory`, so Stage 3's Lemmas 7.6 and 7.7 apply unchanged, with
`Φ_i = ∑_{j ≤ i} (D₁ + 1 + 6n)/log₂ n` and `d = D₁ + 1`. Equation (15) is a level-set lemma
(refining by `⌊−log₂ q⌋₊` keeps the probabilities within a factor `2`) and an abstract entropy bound
(`Probability/FiberEntropy.lean`). Lemma 7.9.1 does not use Fact A.3 or independence: `(U_{<i}, G)`
determines the round-`i` history, where `G` is all real and virtual messages, so the chain rule for
`H(U_0, …, U_r | G)` bounds `E ∑ D₁` by `H(G) ≤ c + r log₂(N + 1)` with `N = ⌊log₂ |Ω|⌋₊`
(Lemma 7.8 in the form `q ≥ 1/|Ω|`). Constant error: `T = 2(c + r log₂(N + 1) + 1)/δ` with
`δ = 1/2 − ε`, and the constants are `a = (1 − 2ε)/32`, `b = 1/28`,
`n₀ = max 2 (⌈72900/δ²⌉₊ + 1)`. About 1380 library lines in three files.

### Stage 5: other graph properties (`Rounds/GraphProperties.lean`)

Conditional on `IpPcLowerBound`, following §2 item 8:
- `bipartiteRoundLowerBound_of`;
- `acyclicRoundLowerBound_of`;
- `eulerianRoundLowerBound_of`;
- `hamiltonianRoundLowerBound_of`;

each concluding `GraphPropRoundLowerBound` for its property. The checks include an odd `N`
for each property.

**As built.** Generic graphs of permutations are in `Combinatorics/PermGraph.lean`: every graph is
`arcGraph D σ` (arcs `u → σ u` for `u ∈ D`), the union of the two matchings is the graph of
`dcPerm a b` on `T ⊕ T` with `T = Fin (8r + 5) × (Fin n × Fin 4)`, and each party owns the arcs out
of its own vertices. The edge sets are disjoint because no orbit has size `2`. `e₁`, `e₂` are
Alice's fixed edges out of the left vertices `(0, (0, 0))` and `(0, (0, 2))` (layer `0` is Bob's,
so Alice's permutation is the identity there); they lie on the same cycles as the paper's shift
edges. Eulerian and Hamiltonian padding subdivides Bob's edge at the right vertex `(0, (0, 0))`.
With `n = ⌊N / (64r + 42)⌋`, every `N ≥ n(64r + 42)` is reached; the transfer is
`lowerBound_transfer` with `k(r) = 64r + 42`. About 1450 library lines.

### Stage 6: streaming (`Rounds/Streaming.lean`)

`streamingConnLowerBound_of (h : ConnRoundLowerBound) : StreamingConnLowerBound`, following §2
item 9. The protocol sends a state of `S` bits with `S` one-bit nodes, in alternating rounds.

### Stage 7: integration (`Rounds/Main.lean`)

- Discharge every target without hypotheses.
- Add the one-round upper bound for `Conn (Fin N)` and the trivial protocol for `IP∘PC`.
- Update the README, a `docs/CONVENTIONS.md` section, and this status block.

**As built.** `Rounds/Main.lean` supplies `ipPcLowerBound` to the conditional theorems of Stages
2c, 5 and 6 and collects all eleven targets in `roundsTargets` (eight target definitions, with
`GraphPropRoundLowerBound` at four properties). One-way protocols are one-round protocols
(`LProtocol.IsOneWay.isRoundProtocol_one`), which gives `conn_hasRoundProtocol_one` (cost
`N ⌈log₂ N⌉`, Bob outputs) and `ipPC_hasRoundProtocol_one`;
`HasRoundProtocol.hasRoundPublicCoinProtocol` turns them into public-coin protocols with error
`0`. A one-round protocol meets the `IP∘PC` hypotheses only for odd `r`, since for even `r` Alice
must output, so the Stage 7 cleanup (after the audit's finding F1) adds
`hasRoundProtocol_of_fintype` and `ipPC_hasRoundProtocol`: exactly `r` rounds for every `r ≥ 1`,
with Bob sending his input in round 2 when `r` is even. `conn_oneRound_tight` states the
one-round `Θ(N log N)` bound for every `ε < 1/2` (Theorem 6.1 at `r = 1`, for
`N ≥ 2^{⌈1/b⌉}`). Checks in `CommunicationComplexityChecks/RoundsMain.lean`.

## 5. Schedule and parallel tracks

```
Stage 1 ─┬─ Stage 2a ─┬─ Stage 3 ─── Stage 4 ──────────┐
         ├─ Stage 2b ─┘                                 │
         └─ Stage 2c ─┬─ Stage 5 (needs 2c; conditional │
                      │   on IpPcLowerBound) ───────────┼── Stage 7
                      └─ Stage 6 (needs 2c; conditional │
                          on ConnRoundLowerBound) ──────┘
```

- **Wave 1:** Stages 2a, 2b and 2c.
- **Wave 2:** Stages 3, 5 and 6.
- **Wave 3:** Stage 4.
- **Wave 4:** Stage 7.

Stage 4 follows Stage 3 because it reuses Stage 3's events and chaining. Stage 3's weak theorem
is also a fallback: with Stage 2c it gives the optimal `Ω(N log N)` for every constant number of
rounds.

The workflow is the one used for the earlier plans:
- one worktree and branch per parallel track;
- subagents write code, and the coordinating session runs every gate, audit, merge and finish;
- audit records and `.lean-loop/` stay gitignored, and their `brief.md` sections and targets are
  merged by hand;
- the root import lists are merged by union.

**Expected sizes.**

| Stage | Lines |
| --- | --- |
| 2a | 450–650 |
| 2b | 450–650 |
| 2c | 450–650 |
| 3 | 600–900 |
| 4 | 600–900 (the hardest stage) |
| 5 | 500–800 |
| 6 | 250–400 |
| 7 | under 200 |

## 6. Constants

These are the expected values. The targets quantify all of them existentially.

| Quantity | Value |
| --- | --- |
| Claim 7.4 | `K = 5` (needs `K − 1 ≥ 2 + log₂ e`); built with `K = 2` |
| Lemma 7.3 | `K = 10` (Claim 7.4 with `m = 2`); built with `K = 4` |
| Step inequality | `K₁ = 13`, failure probability `2^{−n/log₂ n}`; built with `K₁ = 6` |
| Final inequality | `5n`; built with `2n` |
| Thresholds | `Φ_i = i (c + 14 n)/log₂ n` (weak), increments `(D₁ + 1 + 14 n)/log₂ n` (full) |
| Weak bound | `a = 1/4`, `b = 1/56`, for every `ε < 1/2` |
| Full bound | `a = (1 − 2ε)/32`, `b = 1/56`; built with `b = 1/28` |
| Reduction | `m = 4n(8r + 5)` per side, `n' = ⌊n / (4(8r + 5))⌋` |
| Streaming | `r = 2p − 1`, a factor `1/4` |

## 7. Validation and completion gates

- `lake build --wfail` passes. There is no `sorry`, `admit`, `axiom` or `native_decide`.
  Proved results use only `propext`, `Classical.choice` and `Quot.sound`.
- The zero-division scan reports no hits. No proof relies on `x / 0 = 0`, `logb 2 0`, or `√` of
  a negative number. Conditioning is on events of positive mass only. `log₂ n` appears in a
  denominator only with `n ≥ 2`.
- Each stage adds its headline theorems to `config.toml` targets and its section to `brief.md`,
  and extends the checks.
- The protected statements of §1 never change without the user's approval.

## 8. Risks

- **Bookkeeping in Stages 3 and 4.** The proof conditions on many nested histories. Keep every
  conditioning as a fiber of a rectangle history (§2 item 2), and every probability as a ratio of
  counts on a product of sets. Prove the "law unchanged under the other party's refinement"
  lemma once, and use it for each of the paper's appeals to the rectangle property.
- **Cycle counting.** Mathlib counts cycles through `cycleType`, which omits fixed points. Work
  with `SameCycle` classes. The merge lemma (composing with a transposition of two points in
  different cycles lowers the count by one) may be missing from Mathlib. Then prove it through
  `Perm.decomposeFin` directly, or count fixed bit vectors instead.
- **Real exponents.** `t` in Claim 7.4 is real. State tail bounds with `Real.rpow`, and keep
  `n ≥ 2` so that `log₂ n ≥ 1`.
- **The output convention.** The model must have the receiver of round `r` output, as in §1.1;
  the checks show that the alternative is a different model.
- **Stage 5's graph model.** Subdividing edges changes the vertex type. Build the graphs on
  `Fin N` directly from the layered structure, and reuse `matchingGraph_reachable_iff` only for
  the identification of components.
