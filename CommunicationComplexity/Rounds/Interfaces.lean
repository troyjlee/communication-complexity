import CommunicationComplexity.Information.Interfaces
import CommunicationComplexity.GraphConnectivity.RandomizedInterfaces
import CommunicationComplexity.Examples.RandomizedEquality
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Trails

/-!
# Target statements for bounded-round lower bounds (Zhang, Sections 6–7)

This file states, but does not prove, the results of `BOUNDED_ROUNDS_PLAN.md`: Theorems 6.1, 6.2
and 7.1, Corollary 6.3, the weaker bound of Section 7.1, Lemma 7.3 and Claim 7.4 of
[Zha26] (Z. Zhang, *Settling Nondeterministic Communication Complexity of Graph Connectivity*,
ECCC TR26-269, printed pages 21–36).

## The model

* `LProtocol.IsRoundProtocol r π`: the paper's `r`-round protocols (Section 3, footnote 10).
  Alice sends in round 1 (possibly nothing), the speakers alternate, there are at most `r`
  rounds, and only the receiver of round `r` outputs: Bob if `r` is odd, Alice if `r` is even.
  Built from `WithinRounds` (the round structure) and `OutputBy` (who outputs).
* `HasRoundPublicCoinProtocol P r ε c`: a public-coin protocol whose supported seeds are
  `r`-round protocols of depth at most `c`, with worst-case error at most `ε`.
* `HasRoundProtocol P r c`: a deterministic `r`-round protocol of depth at most `c`.

## The problems

* `ipPC n r`, the paper's `IP∘PC_{n,r}`: Alice holds the pairs `(A_i, B_i)` of the odd rounds,
  Bob holds `X, Y` and the pairs of the even rounds, and the answer is
  `⟨A_r ⋯ A_1 X, B_r ⋯ B_1 Y⟩ mod 2`. Permutations act on bit vectors as permutation matrices
  (`permAct`), and `chainPerm` composes the pairs' coordinates with `A_1` acting first.
* `GraphProp V Q`: deciding the graph property `Q` of `G ⊔ H` with disjoint edge ownership, as
  in `Conn`.
* `StreamAlg`, `HasConnStreamAlg`: `p`-pass streaming algorithms with `S` bits of memory for
  connectivity, with public randomness and worst-case error over graphs and edge orders.

## The targets

* `CycleMomentBound` (Claim 7.4) and `CollisionGainBound` (Lemma 7.3). The paper's `D∞(Q)` is
  `log₂ (|U| · max Q)`; a bound `M` on the probabilities replaces the maximum. The expectation over
  uniform `(w, z)` of `2^{D₂(Q^{(w,z)})} = 4^n ∑_u Q^{(w,z)}(u)²` is the double sum
  `∑_{w,z} ∑_u Q^{(w,z)}(u)²`.
* `IpPcWeakLowerBound` (Section 7.1) and `IpPcLowerBound` (Theorem 7.1).
* `BConnRoundLowerBound` and `ConnRoundLowerBound` (Theorem 6.1).
* `GraphPropRoundLowerBound Q` (Theorem 6.2), for the properties bipartite
  (`G.Colorable 2`), cycle-free (`G.IsAcyclic`), Eulerian (`HasEulerianCircuit G`) and
  Hamiltonian (`G.IsHamiltonian`). Planarity is out of scope: Mathlib has no planar graphs.
* `StreamingConnLowerBound` (Corollary 6.3).

"Constant error `< 1/2`" is `∀ ε < 1/2` followed by constants depending on `ε`. The paper's
`r = o(log n)` is replaced by the stronger `r ≤ b log₂ n` for an existential `b > 0`. Each target
is a `Prop`-valued definition, so nothing here is assumed; the `*_iff` and `*_eq` theorems restate
the definitions by `Iff.rfl` or `rfl` so that `lean-loop` protects their texts.
-/

namespace CommunicationComplexity

/-! ### Round-bounded protocols -/

namespace LProtocol

universe u v w

variable {X : Type u} {Y : Type v} {O : Type w}

/-- `WithinRounds s k π`: the current round belongs to `s` (`false` for Alice, `true` for Bob),
and `k` rounds remain, counting the current one. The current speaker may keep speaking while
`1 ≤ k`; a change of speaker starts a new round and needs `2 ≤ k`. -/
def WithinRounds : Bool → ℕ → LProtocol X Y O → Prop
  | _, _, outA _ => True
  | _, _, outB _ => True
  | false, k, alice _ next => 1 ≤ k ∧ ∀ β, WithinRounds false k (next β)
  | true, k, alice _ next => 2 ≤ k ∧ ∀ β, WithinRounds false (k - 1) (next β)
  | true, k, bob _ next => 1 ≤ k ∧ ∀ β, WithinRounds true k (next β)
  | false, k, bob _ next => 2 ≤ k ∧ ∀ β, WithinRounds true (k - 1) (next β)

theorem withinRounds_outA (s : Bool) (k : ℕ) (f : X → O) :
    (outA f : LProtocol X Y O).WithinRounds s k := by
  cases s <;> trivial

theorem withinRounds_outB (s : Bool) (k : ℕ) (g : Y → O) :
    (outB g : LProtocol X Y O).WithinRounds s k := by
  cases s <;> trivial

/-- Alice speaks in Alice's round: the round continues. -/
theorem withinRounds_aliceRound_alice (k : ℕ) (f : X → Bool) (next : Bool → LProtocol X Y O) :
    (alice f next).WithinRounds false k ↔ 1 ≤ k ∧ ∀ β, (next β).WithinRounds false k :=
  Iff.rfl

/-- Alice speaks in Bob's round: a new round starts. -/
theorem withinRounds_bobRound_alice (k : ℕ) (f : X → Bool) (next : Bool → LProtocol X Y O) :
    (alice f next).WithinRounds true k ↔ 2 ≤ k ∧ ∀ β, (next β).WithinRounds false (k - 1) :=
  Iff.rfl

/-- Bob speaks in Bob's round: the round continues. -/
theorem withinRounds_bobRound_bob (k : ℕ) (g : Y → Bool) (next : Bool → LProtocol X Y O) :
    (bob g next).WithinRounds true k ↔ 1 ≤ k ∧ ∀ β, (next β).WithinRounds true k :=
  Iff.rfl

/-- Bob speaks in Alice's round: a new round starts. -/
theorem withinRounds_aliceRound_bob (k : ℕ) (g : Y → Bool) (next : Bool → LProtocol X Y O) :
    (bob g next).WithinRounds false k ↔ 2 ≤ k ∧ ∀ β, (next β).WithinRounds true (k - 1) :=
  Iff.rfl

/-- `OutputBy b π`: every leaf of `π` is an output of Bob (`b = true`) or of Alice
(`b = false`). -/
def OutputBy : Bool → LProtocol X Y O → Prop
  | b, outA _ => b = false
  | b, outB _ => b = true
  | b, alice _ next => ∀ β, OutputBy b (next β)
  | b, bob _ next => ∀ β, OutputBy b (next β)

theorem outputBy_outA (b : Bool) (f : X → O) :
    (outA f : LProtocol X Y O).OutputBy b ↔ b = false :=
  Iff.rfl

theorem outputBy_outB (b : Bool) (g : Y → O) :
    (outB g : LProtocol X Y O).OutputBy b ↔ b = true :=
  Iff.rfl

theorem outputBy_alice (b : Bool) (f : X → Bool) (next : Bool → LProtocol X Y O) :
    (alice f next).OutputBy b ↔ ∀ β, (next β).OutputBy b :=
  Iff.rfl

theorem outputBy_bob (b : Bool) (g : Y → Bool) (next : Bool → LProtocol X Y O) :
    (bob g next).OutputBy b ↔ ∀ β, (next β).OutputBy b :=
  Iff.rfl

/-- **The paper's `r`-round protocols** (Section 3, footnote 10). Alice sends in round 1,
possibly nothing; the speakers alternate in at most `r` rounds; and only the receiver of round
`r` outputs, which is Bob for odd `r` and Alice for even `r`. A path may end before round `r`:
the remaining rounds are empty, and the receiver of round `r` still outputs. -/
def IsRoundProtocol (r : ℕ) (π : LProtocol X Y O) : Prop :=
  π.WithinRounds false r ∧ π.OutputBy (decide (r % 2 = 1))

theorem isRoundProtocol_iff (r : ℕ) (π : LProtocol X Y O) :
    π.IsRoundProtocol r ↔ π.WithinRounds false r ∧ π.OutputBy (decide (r % 2 = 1)) :=
  Iff.rfl

end LProtocol

variable {X Y : Type*}

/-- `P` has an `r`-round public-coin protocol of cost `≤ c` and worst-case error `≤ ε`: every
supported seed is an `r`-round `LProtocol` of depth at most `c`. The error `oneWayErrProb` is
defined for every `LProtocol`. -/
def HasRoundPublicCoinProtocol (P : Problem X Y) (r : ℕ) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (m : ℕ) (μ : FinDist (Fin m)) (π : Fin m → LProtocol X Y Bool),
    (∀ s, μ.prob s ≠ 0 → (π s).depth ≤ c ∧ (π s).IsRoundProtocol r) ∧
      ∀ x y, (x, y) ∈ P.domain → oneWayErrProb P μ π x y ≤ ε

theorem hasRoundPublicCoinProtocol_iff (P : Problem X Y) (r : ℕ) (ε : ℝ) (c : ℕ) :
    HasRoundPublicCoinProtocol P r ε c ↔
      ∃ (m : ℕ) (μ : FinDist (Fin m)) (π : Fin m → LProtocol X Y Bool),
        (∀ s, μ.prob s ≠ 0 → (π s).depth ≤ c ∧ (π s).IsRoundProtocol r) ∧
          ∀ x y, (x, y) ∈ P.domain → oneWayErrProb P μ π x y ≤ ε :=
  Iff.rfl

/-- `P` has a deterministic `r`-round protocol of cost `≤ c`. -/
def HasRoundProtocol (P : Problem X Y) (r c : ℕ) : Prop :=
  ∃ π : LProtocol X Y Bool, π.depth ≤ c ∧ π.IsRoundProtocol r ∧
    ∀ x y, (x, y) ∈ P.domain → π.run x y = P.value x y

theorem hasRoundProtocol_iff (P : Problem X Y) (r c : ℕ) :
    HasRoundProtocol P r c ↔
      ∃ π : LProtocol X Y Bool, π.depth ≤ c ∧ π.IsRoundProtocol r ∧
        ∀ x y, (x, y) ∈ P.domain → π.run x y = P.value x y :=
  Iff.rfl

namespace Rounds

open Equiv GraphConnectivity

/-! ### `IP∘PC` -/

/-- A permutation acting on a bit vector as a permutation matrix (Section 3): `(σ w)(σ i) = w i`,
so `σ w = w ∘ σ⁻¹`. -/
def permAct {n : ℕ} (σ : Perm (Fin n)) (w : Fin n → Bool) : Fin n → Bool :=
  fun j => w (σ⁻¹ j)

theorem permAct_eq {n : ℕ} (σ : Perm (Fin n)) (w : Fin n → Bool) :
    permAct σ w = fun j => w (σ⁻¹ j) :=
  rfl

/-- `chainPerm f = f (r - 1) * ⋯ * f 0`: `f 0` acts first. For the pairs of `IP∘PC` this is the
paper's `A_r ⋯ A_1` (round `i + 1` is index `i`). -/
def chainPerm {n r : ℕ} (f : Fin r → Perm (Fin n)) : Perm (Fin n) :=
  (List.ofFn f).reverse.prod

theorem chainPerm_eq {n r : ℕ} (f : Fin r → Perm (Fin n)) :
    chainPerm f = (List.ofFn f).reverse.prod :=
  rfl

/-- Alice's input in `IP∘PC_{n,r}`: the pairs `(A_i, B_i)` of the odd rounds `i = 1, 3, 5, …`. -/
abbrev IpPcAlice (n r : ℕ) : Type :=
  Fin ((r + 1) / 2) → Perm (Fin n) × Perm (Fin n)

/-- Bob's input in `IP∘PC_{n,r}`: `X`, `Y` and the pairs of the even rounds `i = 2, 4, …`. -/
abbrev IpPcBob (n r : ℕ) : Type :=
  (Fin n → Bool) × (Fin n → Bool) × (Fin (r / 2) → Perm (Fin n) × Perm (Fin n))

/-- The pair `(A_{i+1}, B_{i+1})` of round `i + 1`: Alice's entry `i / 2` for even `i` (odd
rounds), Bob's entry `i / 2` for odd `i` (even rounds). -/
def ipPcPair {n r : ℕ} (α : IpPcAlice n r) (β : IpPcBob n r) (i : Fin r) :
    Perm (Fin n) × Perm (Fin n) :=
  if h : i.val % 2 = 0 then α ⟨i.val / 2, by have := i.isLt; omega⟩
  else β.2.2 ⟨i.val / 2, by have := i.isLt; omega⟩

theorem ipPcPair_eq {n r : ℕ} (α : IpPcAlice n r) (β : IpPcBob n r) (i : Fin r) :
    ipPcPair α β i =
      if h : i.val % 2 = 0 then α ⟨i.val / 2, by have := i.isLt; omega⟩
      else β.2.2 ⟨i.val / 2, by have := i.isLt; omega⟩ :=
  rfl

/-- **`IP∘PC_{n,r}`** (Section 1.1): the value is the inner product mod 2 of
`A_r ⋯ A_1 X` and `B_r ⋯ B_1 Y`. -/
def ipPC (n r : ℕ) : Problem (IpPcAlice n r) (IpPcBob n r) :=
  Problem.total fun α β =>
    decide (Examples.dot (permAct (chainPerm fun i => (ipPcPair α β i).1) β.1)
      (permAct (chainPerm fun i => (ipPcPair α β i).2) β.2.1) = 1)

theorem ipPC_eq (n r : ℕ) :
    ipPC n r = Problem.total fun α β =>
      decide (Examples.dot (permAct (chainPerm fun i => (ipPcPair α β i).1) β.1)
        (permAct (chainPerm fun i => (ipPcPair α β i).2) β.2.1) = 1) :=
  rfl

/-! ### Cycles -/

/-- `cyc(σ)`: the number of cycles of `σ`, fixed points included. -/
noncomputable def cycleCount {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid σ))

theorem cycleCount_eq {n : ℕ} (σ : Perm (Fin n)) :
    cycleCount σ = Nat.card (Quotient (Perm.SameCycle.setoid σ)) :=
  rfl

/-! ### Graph properties and streaming -/

open Classical in
/-- Deciding the graph property `Q` of `G ⊔ H`, where Alice holds `G`, Bob holds `H`, and the
promise is that their edge sets are disjoint. `Conn V` is the case `Q = Connected`. -/
noncomputable def GraphProp (V : Type*) (Q : SimpleGraph V → Prop) :
    Problem (SimpleGraph V) (SimpleGraph V) where
  domain := {p | Disjoint p.1 p.2}
  value G H := decide (Q (G ⊔ H))

theorem graphProp_domain (V : Type*) (Q : SimpleGraph V → Prop) :
    (GraphProp V Q).domain = {p | Disjoint p.1 p.2} :=
  rfl

theorem graphProp_value_eq_true_iff {V : Type*} (Q : SimpleGraph V → Prop) (G H : SimpleGraph V) :
    (GraphProp V Q).value G H = true ↔ Q (G ⊔ H) := by
  classical
  simp [GraphProp]

/-- `G` has an Eulerian circuit: a closed walk that uses every edge exactly once. -/
def HasEulerianCircuit {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsEulerian

theorem hasEulerianCircuit_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    HasEulerianCircuit G ↔ ∃ (u : V) (p : G.Walk u u), p.IsEulerian :=
  Iff.rfl

/-- A deterministic `p`-pass streaming algorithm on edges of graphs on `Fin N` with `S` bits of
memory. The states are `Fin (2 ^ S)`. Pass `k` folds `step k` over the stream, starting from
`init` in the first pass and from the final state of the previous pass afterwards; `out` reads
the answer from the final state. -/
structure StreamAlg (N p S : ℕ) where
  /-- The initial state. -/
  init : Fin (2 ^ S)
  /-- The transition of pass `k` on one edge. -/
  step : Fin p → Fin (2 ^ S) → Sym2 (Fin N) → Fin (2 ^ S)
  /-- The answer read from the final state. -/
  out : Fin (2 ^ S) → Bool

/-- The answer of the streaming algorithm `A` on the stream `s`, after `p` passes. -/
def StreamAlg.run {N p S : ℕ} (A : StreamAlg N p S) (s : List (Sym2 (Fin N))) : Bool :=
  A.out ((List.finRange p).foldl (fun q k => s.foldl (A.step k) q) A.init)

theorem streamAlg_run_eq {N p S : ℕ} (A : StreamAlg N p S) (s : List (Sym2 (Fin N))) :
    A.run s = A.out ((List.finRange p).foldl (fun q k => s.foldl (A.step k) q) A.init) :=
  rfl

/-- `s` lists every edge of `G` exactly once, and nothing else. -/
def IsEdgeStream {N : ℕ} (G : SimpleGraph (Fin N)) (s : List (Sym2 (Fin N))) : Prop :=
  s.Nodup ∧ ∀ e, e ∈ s ↔ e ∈ G.edgeSet

theorem isEdgeStream_iff {N : ℕ} (G : SimpleGraph (Fin N)) (s : List (Sym2 (Fin N))) :
    IsEdgeStream G s ↔ s.Nodup ∧ ∀ e, e ∈ s ↔ e ∈ G.edgeSet :=
  Iff.rfl

open Classical in
/-- The probability that the randomized streaming algorithm `(μ, A)` answers "is `G`
connected?" wrongly on the stream `s`. -/
noncomputable def streamErr {N p S m : ℕ} (μ : FinDist (Fin m)) (A : Fin m → StreamAlg N p S)
    (G : SimpleGraph (Fin N)) (s : List (Sym2 (Fin N))) : ℝ :=
  ∑ t, μ.prob t * if (A t).run s = decide G.Connected then 0 else 1

open Classical in
theorem streamErr_eq {N p S m : ℕ} (μ : FinDist (Fin m)) (A : Fin m → StreamAlg N p S)
    (G : SimpleGraph (Fin N)) (s : List (Sym2 (Fin N))) :
    streamErr μ A G s = ∑ t, μ.prob t * if (A t).run s = decide G.Connected then 0 else 1 :=
  rfl

/-- Connectivity on `Fin N` has a `p`-pass streaming algorithm with `S` bits of memory and public
randomness, fixed for all passes, whose error is at most `ε` on every graph and every stream of
its edges. -/
def HasConnStreamAlg (N p : ℕ) (ε : ℝ) (S : ℕ) : Prop :=
  ∃ (m : ℕ) (μ : FinDist (Fin m)) (A : Fin m → StreamAlg N p S),
    ∀ (G : SimpleGraph (Fin N)) (s : List (Sym2 (Fin N))), IsEdgeStream G s →
      streamErr μ A G s ≤ ε

theorem hasConnStreamAlg_iff (N p : ℕ) (ε : ℝ) (S : ℕ) :
    HasConnStreamAlg N p ε S ↔
      ∃ (m : ℕ) (μ : FinDist (Fin m)) (A : Fin m → StreamAlg N p S),
        ∀ (G : SimpleGraph (Fin N)) (s : List (Sym2 (Fin N))), IsEdgeStream G s →
          streamErr μ A G s ≤ ε :=
  Iff.rfl

/-! ### Claim 7.4 and Lemma 7.3 -/

/-- **Claim 7.4.** There is one constant `K` such that for all `n ≥ 2`, `m`, permutations
`σ_1, …, σ_m` and every distribution `Q` on `m`-tuples of permutations with all probabilities at
most `M`: `E_{τ ∼ Q} 2^{∑ᵢ cyc(σᵢ⁻¹ τᵢ)} ≤ 2^{(D∞(Q) + K m n) / log₂ n}`, where
`2^{D∞(Q)} ≤ (n!)^m M`. -/
def CycleMomentBound : Prop :=
  ∃ K : ℝ, ∀ n m : ℕ, 2 ≤ n → ∀ (σ : Fin m → Perm (Fin n)) (Q : FinDist (Fin m → Perm (Fin n)))
    (M : ℝ), (∀ τ, Q.prob τ ≤ M) →
      ∑ τ, Q.prob τ * (2 : ℝ) ^ (∑ i, cycleCount ((σ i)⁻¹ * τ i)) ≤
        ((n.factorial : ℝ) ^ m * M * (2 : ℝ) ^ (K * m * n)) ^ (1 / Real.logb 2 n)

theorem cycleMomentBound_iff :
    CycleMomentBound ↔
      ∃ K : ℝ, ∀ n m : ℕ, 2 ≤ n → ∀ (σ : Fin m → Perm (Fin n))
        (Q : FinDist (Fin m → Perm (Fin n))) (M : ℝ), (∀ τ, Q.prob τ ≤ M) →
          ∑ τ, Q.prob τ * (2 : ℝ) ^ (∑ i, cycleCount ((σ i)⁻¹ * τ i)) ≤
            ((n.factorial : ℝ) ^ m * M * (2 : ℝ) ^ (K * m * n)) ^ (1 / Real.logb 2 n) :=
  Iff.rfl

/-- **Lemma 7.3.** There is one constant `K` such that for all `n ≥ 2` and every distribution
`Q` on pairs of permutations with all probabilities at most `M`:
`E_{w,z} 2^{D₂(Q^{(w,z)})} ≤ 2^{(D∞(Q) + K n) / log₂ n}`, where `Q^{(w,z)}` is the law of
`(a w, b z)` for `(a, b) ∼ Q`, `(w, z)` is uniform on `({0,1}^n)²`, and `2^{D∞(Q)} ≤ (n!)² M`.
Since `2^{D₂(P)} = 4^n ∑ P²`, the expectation is the double sum on the left. -/
def CollisionGainBound : Prop :=
  ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (Q : FinDist (Perm (Fin n) × Perm (Fin n))) (M : ℝ),
    (∀ p, Q.prob p ≤ M) →
      ∑ w : Fin n → Bool, ∑ z : Fin n → Bool,
          ∑ u, ((Q.law fun p => (permAct p.1 w, permAct p.2 z)).prob u) ^ 2 ≤
        ((n.factorial : ℝ) ^ 2 * M * (2 : ℝ) ^ (K * n)) ^ (1 / Real.logb 2 n)

theorem collisionGainBound_iff :
    CollisionGainBound ↔
      ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (Q : FinDist (Perm (Fin n) × Perm (Fin n))) (M : ℝ),
        (∀ p, Q.prob p ≤ M) →
          ∑ w : Fin n → Bool, ∑ z : Fin n → Bool,
              ∑ u, ((Q.law fun p => (permAct p.1 w, permAct p.2 z)).prob u) ^ 2 ≤
            ((n.factorial : ℝ) ^ 2 * M * (2 : ℝ) ^ (K * n)) ^ (1 / Real.logb 2 n) :=
  Iff.rfl

/-! ### `IP∘PC`: Section 7.1 and Theorem 7.1 -/

/-- **The weaker bound of Section 7.1.** For every error `ε < 1/2` there are `a, b > 0` and
`n₀` such that for `n ≥ n₀` and `1 ≤ r ≤ b log₂ n`, every `r`-round public-coin protocol for
`IP∘PC_{n,r}` with error `ε` costs at least `a · n log₂ n / r`. -/
def IpPcWeakLowerBound : Prop :=
  ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ b * Real.logb 2 n → ∀ c : ℕ, HasRoundPublicCoinProtocol (ipPC n r) r ε c →
      a * n * Real.logb 2 n / r ≤ c

theorem ipPcWeakLowerBound_iff :
    IpPcWeakLowerBound ↔
      ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
        (r : ℝ) ≤ b * Real.logb 2 n → ∀ c : ℕ, HasRoundPublicCoinProtocol (ipPC n r) r ε c →
          a * n * Real.logb 2 n / r ≤ c :=
  Iff.rfl

/-- **Theorem 7.1** (Theorem 1.4). For every error `ε < 1/2` there are `a, b > 0` and `n₀` such
that for `n ≥ n₀` and `1 ≤ r ≤ b log₂ n`, every `r`-round public-coin protocol for `IP∘PC_{n,r}`
with error `ε` costs at least `a · n log₂ n`. -/
def IpPcLowerBound : Prop :=
  ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ b * Real.logb 2 n → ∀ c : ℕ, HasRoundPublicCoinProtocol (ipPC n r) r ε c →
      a * n * Real.logb 2 n ≤ c

theorem ipPcLowerBound_iff :
    IpPcLowerBound ↔
      ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
        (r : ℝ) ≤ b * Real.logb 2 n → ∀ c : ℕ, HasRoundPublicCoinProtocol (ipPC n r) r ε c →
          a * n * Real.logb 2 n ≤ c :=
  Iff.rfl

/-! ### Connectivity: Theorem 6.1 -/

/-- **Theorem 6.1 for `bConn_N`** (`N = 2n`). For every error `ε < 1/2` there are `a, b > 0` and
`n₀` such that for `n ≥ n₀` and `1 ≤ r ≤ b log₂ n`, every `r`-round public-coin protocol for
`BConn n` with error `ε` costs at least `a · n log₂ n / r`. -/
def BConnRoundLowerBound : Prop :=
  ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ b * Real.logb 2 n → ∀ c : ℕ, HasRoundPublicCoinProtocol (BConn n) r ε c →
      a * n * Real.logb 2 n / r ≤ c

theorem bconnRoundLowerBound_iff :
    BConnRoundLowerBound ↔
      ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
        (r : ℝ) ≤ b * Real.logb 2 n → ∀ c : ℕ, HasRoundPublicCoinProtocol (BConn n) r ε c →
          a * n * Real.logb 2 n / r ≤ c :=
  Iff.rfl

/-- **Theorem 6.1** (Theorem 1.3), for connectivity on `N` vertices with disjoint edge ownership:
every `r`-round public-coin protocol with error `ε < 1/2` costs at least `a · N log₂ N / r` for
`N ≥ N₀` and `1 ≤ r ≤ b log₂ N`. -/
def ConnRoundLowerBound : Prop :=
  ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ b * Real.logb 2 N → ∀ c : ℕ, HasRoundPublicCoinProtocol (Conn (Fin N)) r ε c →
      a * N * Real.logb 2 N / r ≤ c

theorem connRoundLowerBound_iff :
    ConnRoundLowerBound ↔
      ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r : ℕ, 1 ≤ r →
        (r : ℝ) ≤ b * Real.logb 2 N → ∀ c : ℕ, HasRoundPublicCoinProtocol (Conn (Fin N)) r ε c →
          a * N * Real.logb 2 N / r ≤ c :=
  Iff.rfl

/-! ### Other graph properties: Theorem 6.2 -/

/-- **Theorem 6.2** for the property `Q`: every `r`-round public-coin protocol deciding `Q` for
graphs on `N` vertices with disjoint edge ownership and error `ε < 1/2` costs at least
`a · N log₂ N / r` for `N ≥ N₀` and `1 ≤ r ≤ b log₂ N`. The plan proves it for bipartiteness
(`G.Colorable 2`), cycle-freeness (`G.IsAcyclic`), Eulerian graphs (`HasEulerianCircuit G`) and
Hamiltonian graphs (`G.IsHamiltonian`). -/
def GraphPropRoundLowerBound (Q : ∀ N : ℕ, SimpleGraph (Fin N) → Prop) : Prop :=
  ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ b * Real.logb 2 N → ∀ c : ℕ,
      HasRoundPublicCoinProtocol (GraphProp (Fin N) (Q N)) r ε c → a * N * Real.logb 2 N / r ≤ c

theorem graphPropRoundLowerBound_iff (Q : ∀ N : ℕ, SimpleGraph (Fin N) → Prop) :
    GraphPropRoundLowerBound Q ↔
      ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r : ℕ, 1 ≤ r →
        (r : ℝ) ≤ b * Real.logb 2 N → ∀ c : ℕ,
          HasRoundPublicCoinProtocol (GraphProp (Fin N) (Q N)) r ε c →
            a * N * Real.logb 2 N / r ≤ c :=
  Iff.rfl

/-! ### Streaming: Corollary 6.3 -/

/-- **Corollary 6.3.** For every error `ε < 1/2` there are `a, b > 0` and `N₀` such that for
`N ≥ N₀` and `1 ≤ p ≤ b log₂ N`, every `p`-pass randomized streaming algorithm for connectivity
on `N` vertices with error `ε` uses at least `a · N log₂ N / p²` bits of memory. -/
def StreamingConnLowerBound : Prop :=
  ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : ℕ, 1 ≤ p →
    (p : ℝ) ≤ b * Real.logb 2 N → ∀ S : ℕ, HasConnStreamAlg N p ε S →
      a * N * Real.logb 2 N / p ^ 2 ≤ S

theorem streamingConnLowerBound_iff :
    StreamingConnLowerBound ↔
      ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : ℕ, 1 ≤ p →
        (p : ℝ) ≤ b * Real.logb 2 N → ∀ S : ℕ, HasConnStreamAlg N p ε S →
          a * N * Real.logb 2 N / p ^ 2 ≤ S :=
  Iff.rfl

end Rounds

end CommunicationComplexity
