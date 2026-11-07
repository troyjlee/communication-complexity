import CommunicationComplexity.Rounds.IpPcFull
import CommunicationComplexity.Rounds.GraphProperties
import CommunicationComplexity.Rounds.Streaming
import CommunicationComplexity.GraphConnectivity.Operational

/-!
# Bounded-round lower bounds: the unconditional theorems

Stage 7 of `BOUNDED_ROUNDS_PLAN.md`. This file discharges the remaining targets of
`Rounds/Interfaces.lean` (Sections 6 and 7 of `docs/nondeterministic.pdf`) and adds the matching
upper bounds. The other targets are proved in their own files:

* `cycleMomentBound` (Claim 7.4) and `collisionGainBound` (Lemma 7.3), in `Rounds/Cycles.lean`;
* `ipPcWeakLowerBound` (Section 7.1), in `Rounds/IpPcWeak.lean`;
* `ipPcLowerBound` (Theorem 7.1), in `Rounds/IpPcFull.lean`.

The conditional steps (`bconnRoundLowerBound_of` and `connRoundLowerBound_of` in
`Rounds/Reduction.lean`, the four `*RoundLowerBound_of` of `Rounds/GraphProperties.lean`, and
`streamingConnLowerBound_of` in `Rounds/Streaming.lean`) take pinned targets as hypotheses. Here
they are supplied.

## Main results

* `bconnRoundLowerBound` and `connRoundLowerBound` (**Theorem 6.1**, Theorem 1.3): for every
  `ε < 1/2` there are `a, b > 0` and `N₀` such that every `r`-round public-coin protocol with
  error `ε` for `bConn` on `n` vertices per side (resp. for connectivity of `N`-vertex graphs),
  with `1 ≤ r ≤ b log₂ N`, costs at least `a N log₂ N / r`.
* `bipartiteRoundLowerBound`, `acyclicRoundLowerBound`, `eulerianRoundLowerBound` and
  `hamiltonianRoundLowerBound` (**Theorem 6.2**, without planarity): the same bound for deciding
  whether `G ⊔ H` is bipartite, cycle-free, Eulerian or Hamiltonian, for every large `N`.
* `streamingConnLowerBound` (**Corollary 6.3**): a `p`-pass public-coin streaming algorithm for
  connectivity with error `ε < 1/2` and `1 ≤ p ≤ b log₂ N` needs `a N log₂ N / p²` bits of memory.
* `roundsTargets`: all twelve targets of `Rounds/Interfaces.lean`, without hypotheses.
* `conn_hasRoundProtocol_one`: a deterministic one-round protocol for connectivity of cost
  `N ⌈log₂ N⌉` (Alice sends her component labels and Bob outputs), and `conn_oneRound_tight`:
  for every `ε < 1/2` the one-round public-coin complexity of connectivity is `Θ(N log N)`.
* `ipPC_hasRoundProtocol_one`: Alice sends her input in one round, so the hypotheses of the
  `IP∘PC` targets are satisfiable for every `n` and `r`.

No statement here assumes a target: every theorem is proved from the library alone. The weaker
`Ω(N/r² · log N)` forms of Theorem 6.1 from Section 7.1 alone are `bconnRoundLowerBound_weak_of`
and `connRoundLowerBound_weak_of` applied to `ipPcWeakLowerBound`; they are subsumed here.
-/

namespace CommunicationComplexity

/-! ### Deterministic round protocols -/

namespace LProtocol

variable {X Y O : Type*}

/-- A one-way protocol from Alice stays within one round. -/
theorem IsOneWay.withinRounds_one : ∀ {π : LProtocol X Y O}, π.IsOneWay → π.WithinRounds false 1
  | .outA _, h => h.elim
  | .outB _, _ => trivial
  | .alice _ _, h => ⟨le_rfl, fun β => IsOneWay.withinRounds_one (h β)⟩
  | .bob _ _, h => h.elim

/-- In a one-way protocol from Alice, Bob outputs. -/
theorem IsOneWay.outputBy_true : ∀ {π : LProtocol X Y O}, π.IsOneWay → π.OutputBy true
  | .outA _, h => h.elim
  | .outB _, _ => rfl
  | .alice _ _, h => fun β => IsOneWay.outputBy_true (h β)
  | .bob _ _, h => h.elim

/-- **One-way protocols are one-round protocols** in the paper's convention: Alice speaks in
round 1, and Bob, the receiver of round 1, outputs. -/
theorem IsOneWay.isRoundProtocol_one {π : LProtocol X Y O} (h : π.IsOneWay) :
    π.IsRoundProtocol 1 :=
  ⟨h.withinRounds_one, h.outputBy_true⟩

end LProtocol

variable {X Y : Type*}

/-- A deterministic one-way protocol is a one-round protocol of the same cost. -/
theorem hasRoundProtocol_one_of_hasOneWay {P : Problem X Y} {c : ℕ}
    (h : HasOneWayProtocol P c) : HasRoundProtocol P 1 c := by
  obtain ⟨π, hd, hw, hπ⟩ := h
  exact ⟨π, hd, hw.isRoundProtocol_one, hπ⟩

/-- A deterministic `r`-round protocol is an `r`-round public-coin protocol with error `0` (one
seed). -/
theorem HasRoundProtocol.hasRoundPublicCoinProtocol {P : Problem X Y} {r c : ℕ}
    (h : HasRoundProtocol P r c) : HasRoundPublicCoinProtocol P r 0 c := by
  obtain ⟨π, hd, hr, hπ⟩ := h
  refine ⟨1, pointDist, fun _ => π, fun _ _ => ⟨hd, hr⟩, fun x y hv => ?_⟩
  simp [oneWayErrProb, wrong, hπ x y hv]

namespace Rounds

open GraphConnectivity

/-! ### The targets -/

/-- **Theorem 6.1 for `bConn`** (`BConnRoundLowerBound`): for every `ε < 1/2` there are
`a, b > 0` and `n₀` such that, for `n ≥ n₀` and `1 ≤ r ≤ b log₂ n`, every `r`-round public-coin
protocol for `BConn n` with error `ε` costs at least `a n log₂ n / r`. From Theorem 7.1 by the
local reduction `IP∘PC_{n', r} ≤ ¬bConn` of Section 6.1 and padding. -/
theorem bconnRoundLowerBound : BConnRoundLowerBound :=
  bconnRoundLowerBound_of ipPcLowerBound

/-- **Theorem 6.1** (Theorem 1.3; `ConnRoundLowerBound`): for every `ε < 1/2` there are `a, b > 0`
and `N₀` such that, for `N ≥ N₀` and `1 ≤ r ≤ b log₂ N`, every `r`-round public-coin protocol for
connectivity of `N`-vertex graphs with error `ε` costs at least `a N log₂ N / r`. -/
theorem connRoundLowerBound : ConnRoundLowerBound :=
  connRoundLowerBound_of bconnRoundLowerBound

/-- **Theorem 6.2, bipartiteness**: the bound of Theorem 6.1 for deciding whether `G ⊔ H` is
2-colorable. -/
theorem bipartiteRoundLowerBound : GraphPropRoundLowerBound fun _ G => G.Colorable 2 :=
  bipartiteRoundLowerBound_of ipPcLowerBound

/-- **Theorem 6.2, cycle-freeness**: the bound of Theorem 6.1 for deciding whether `G ⊔ H` is
acyclic. -/
theorem acyclicRoundLowerBound : GraphPropRoundLowerBound fun _ G => G.IsAcyclic :=
  acyclicRoundLowerBound_of ipPcLowerBound

/-- **Theorem 6.2, Eulerian graphs**: the bound of Theorem 6.1 for deciding whether `G ⊔ H` has
an Eulerian circuit. -/
theorem eulerianRoundLowerBound : GraphPropRoundLowerBound fun _ G => HasEulerianCircuit G :=
  eulerianRoundLowerBound_of ipPcLowerBound

/-- **Theorem 6.2, Hamiltonian graphs**: the bound of Theorem 6.1 for deciding whether `G ⊔ H`
is Hamiltonian. -/
theorem hamiltonianRoundLowerBound : GraphPropRoundLowerBound fun _ G => G.IsHamiltonian :=
  hamiltonianRoundLowerBound_of ipPcLowerBound

/-- **Corollary 6.3** (`StreamingConnLowerBound`): for every `ε < 1/2` there are `a, b > 0` and
`N₀` such that, for `N ≥ N₀` and `1 ≤ p ≤ b log₂ N`, every `p`-pass public-coin streaming
algorithm for connectivity of `N`-vertex graphs with error `ε` on every edge stream uses at least
`a N log₂ N / p²` bits of memory. -/
theorem streamingConnLowerBound : StreamingConnLowerBound :=
  streamingConnLowerBound_of connRoundLowerBound

/-- Every target of `Rounds/Interfaces.lean`, without hypotheses. -/
theorem roundsTargets :
    CycleMomentBound ∧ CollisionGainBound ∧ IpPcWeakLowerBound ∧ IpPcLowerBound ∧
      BConnRoundLowerBound ∧ ConnRoundLowerBound ∧
      GraphPropRoundLowerBound (fun _ G => G.Colorable 2) ∧
      GraphPropRoundLowerBound (fun _ G => G.IsAcyclic) ∧
      GraphPropRoundLowerBound (fun _ G => HasEulerianCircuit G) ∧
      GraphPropRoundLowerBound (fun _ G => G.IsHamiltonian) ∧ StreamingConnLowerBound :=
  ⟨cycleMomentBound, collisionGainBound, ipPcWeakLowerBound, ipPcLowerBound,
    bconnRoundLowerBound, connRoundLowerBound, bipartiteRoundLowerBound, acyclicRoundLowerBound,
    eulerianRoundLowerBound, hamiltonianRoundLowerBound, streamingConnLowerBound⟩

/-! ### Upper bounds -/

/-- **The matching upper bound**: connectivity on `N` vertices has a deterministic one-round
protocol of cost `N ⌈log₂ N⌉`. Alice sends the labels of the components of her graph, and Bob,
the receiver of round 1, outputs (`conn_hasOneWayProtocol`). -/
theorem conn_hasRoundProtocol_one (N : ℕ) :
    HasRoundProtocol (Conn (Fin N)) 1 (N * Nat.clog 2 N) :=
  hasRoundProtocol_one_of_hasOneWay (conn_hasOneWayProtocol N)

/-- **One round: connectivity costs `Θ(N log N)`** for every error `ε < 1/2`. There are `a > 0`
and `N₀` such that for `N ≥ N₀` every one-round public-coin protocol with error `ε` costs at
least `a N log₂ N`, while a deterministic one-round protocol of cost `N ⌈log₂ N⌉` exists. This is
Theorem 6.1 at `r = 1`, which needs `1 ≤ b log₂ N`, i.e. `N ≥ 2^{⌈1/b⌉}`. -/
theorem conn_oneRound_tight :
    ∀ ε : ℝ, ε < 1 / 2 → ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∀ c : ℕ, HasRoundPublicCoinProtocol (Conn (Fin N)) 1 ε c → a * N * Real.logb 2 N ≤ c) ∧
        HasRoundProtocol (Conn (Fin N)) 1 (N * Nat.clog 2 N) := by
  intro ε hε
  obtain ⟨a, b, ha, hb, N₀, h⟩ := connRoundLowerBound ε hε
  set k := ⌈1 / b⌉₊ with hk
  refine ⟨a, ha, max N₀ (2 ^ k), fun N hN => ⟨fun c hc => ?_, conn_hasRoundProtocol_one N⟩⟩
  have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNk : 2 ^ k ≤ N := le_trans (le_max_right _ _) hN
  have hlog : (k : ℝ) ≤ Real.logb 2 N := by
    have h2k : ((2 ^ k : ℕ) : ℝ) ≤ N := by exact_mod_cast hNk
    have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    calc (k : ℝ) = Real.logb 2 ((2 ^ k : ℕ) : ℝ) := by
          push_cast
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      _ ≤ Real.logb 2 N := Real.logb_le_logb_of_le one_lt_two hpos h2k
  have hr : ((1 : ℕ) : ℝ) ≤ b * Real.logb 2 N := by
    have h1 : 1 / b ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : 1 ≤ b * (k : ℝ) := by
      rw [div_le_iff₀ hb] at h1
      linarith
    push_cast
    nlinarith
  have := h N hN₀ 1 le_rfl hr c hc
  rwa [Nat.cast_one, div_one] at this

/-- **The `IP∘PC` hypotheses are satisfiable**: Alice sends her input, so `IP∘PC_{n,r}` has a
deterministic one-round protocol of cost `⌈log₂ |IpPcAlice n r|⌉`, and hence a one-round
public-coin protocol with error `0`. -/
theorem ipPC_hasRoundProtocol_one (n r : ℕ) :
    HasRoundProtocol (ipPC n r) 1 (Nat.clog 2 (Fintype.card (IpPcAlice n r))) :=
  hasRoundProtocol_one_of_hasOneWay
    (hasOneWayProtocol_of_card_le _ (Nat.le_pow_clog Nat.one_lt_two _))

end Rounds

end CommunicationComplexity
