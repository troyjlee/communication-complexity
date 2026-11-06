import CommunicationComplexity.Rounds.Interfaces

/-!
# Streaming lower bound for connectivity (Zhang, Corollary 6.3)

This file is Stage 6 of `BOUNDED_ROUNDS_PLAN.md` (plan §2 item 9). It derives Corollary 6.3 of
`docs/nondeterministic.pdf` (Section 6), the `Ω(N log₂ N / p²)` memory bound for `p`-pass
streaming algorithms for connectivity, from Theorem 6.1 (`ConnRoundLowerBound`).

## Sending a block of bits

* `LProtocol.aliceSends n f next`: Alice sends the `n` bits `f x 0, …, f x (n - 1)` as `n`
  one-bit messages, and the protocol continues with `next` of the bits received. `bobSends` is
  the same for Bob. Their `run`, `depth`, `WithinRounds` and `OutputBy` are computed once.
* `LProtocol.WithinRounds.mono` (more rounds allowed) and `LProtocol.WithinRounds.of_not` (an
  empty round of the other party may be put in front) are the two facts about the round count
  that the simulation needs.

## The simulation (proof of Corollary 6.3)

* A state `Fin (2 ^ S)` is sent as `S` bits through the bijection `stateBits S`.
* `edgeList G` is a fixed duplicate-free list of the edges of `G`. On a valid input of
  `Conn (Fin N)` the edge sets of `G` and `H` are disjoint, so `edgeList G ++ edgeList H` is an
  edge stream of `G ⊔ H` (`isEdgeStream_edgeList_append`).
* `streamProtocol A` simulates the `p`-pass algorithm `A` on that stream. In pass `k` Alice runs
  `step k` over her edges and sends the state; Bob runs it over his edges and sends the state
  back, except after the last pass, when he outputs `A.out` of the final state. Its rounds are
  Alice, Bob, …, Alice: `2p − 1` rounds whose last receiver is Bob, and its depth is at most
  `(2p − 1) S` (`isRoundProtocol_streamProtocol`, `depth_streamProtocol_le`). It computes
  `A.run (edgeList G ++ edgeList H)` (`run_streamProtocol`).
* `hasRoundPublicCoinProtocol_of_hasConnStreamAlg`: for `1 ≤ p`, a `p`-pass algorithm with `S`
  bits and error `ε` gives a `(2p − 1)`-round public-coin protocol for `Conn (Fin N)` of cost
  `(2p − 1) S` and error `ε`, with the same seeds.
* `streamingConnLowerBound_of : ConnRoundLowerBound → StreamingConnLowerBound`. Theorem 6.1 with
  `r = 2p − 1 ≤ 2p` gives `a N log₂ N / (2p − 1) ≤ (2p − 1) S`, so
  `S ≥ a N log₂ N / (2p − 1)² ≥ (a / 4) N log₂ N / p²`. The constants are `a / 4`, `b / 2` and
  the same threshold `N₀`.

The only divisions are by `p ≥ 1` and `2p − 1 ≥ 1`, and no logarithm of `0` is used.
-/

namespace CommunicationComplexity

namespace LProtocol

universe u v w

variable {X : Type u} {Y : Type v} {O : Type w}

/-! ### Two facts about round counts -/

/-- Allowing more rounds keeps a protocol within the bound. -/
theorem WithinRounds.mono {π : LProtocol X Y O} {s : Bool} {k k' : ℕ}
    (h : π.WithinRounds s k) (hk : k ≤ k') : π.WithinRounds s k' := by
  induction π generalizing s k k' with
  | outA f => exact withinRounds_outA s k' f
  | outB g => exact withinRounds_outB s k' g
  | alice f next ih =>
    cases s
    · exact ⟨h.1.trans hk, fun β => ih β (h.2 β) hk⟩
    · exact ⟨h.1.trans hk, fun β => ih β (h.2 β) (by omega)⟩
  | bob g next ih =>
    cases s
    · exact ⟨h.1.trans hk, fun β => ih β (h.2 β) (by omega)⟩
    · exact ⟨h.1.trans hk, fun β => ih β (h.2 β) hk⟩

/-- An empty round may be put in front: a protocol within `k - 1` rounds that starts with the
other party's round is within `k` rounds that start with the round of `s`. -/
theorem WithinRounds.of_not {π : LProtocol X Y O} {s : Bool} {k : ℕ}
    (h : π.WithinRounds (!s) (k - 1)) : π.WithinRounds s k := by
  cases π with
  | outA f => exact withinRounds_outA s k f
  | outB g => exact withinRounds_outB s k g
  | alice f next =>
    cases s
    · exact ⟨by have := h.1; omega, fun β => (h.2 β).mono (by omega)⟩
    · exact ⟨by have := h.1; omega, h.2⟩
  | bob g next =>
    cases s
    · exact ⟨by have := h.1; omega, h.2⟩
    · exact ⟨by have := h.1; omega, fun β => (h.2 β).mono (by omega)⟩

/-! ### Sending a block of bits -/

/-- Alice sends the `n` bits `f x 0, …, f x (n - 1)` as `n` one-bit messages; the protocol
continues with `next` of the bits received. -/
def aliceSends : (n : ℕ) → (X → Fin n → Bool) → ((Fin n → Bool) → LProtocol X Y O) →
    LProtocol X Y O
  | 0, _, next => next finZeroElim
  | n + 1, f, next =>
    alice (fun x => f x 0) fun β => aliceSends n (fun x => Fin.tail (f x)) fun w =>
      next (Fin.cons β w)

/-- Bob sends the `n` bits `g y 0, …, g y (n - 1)` as `n` one-bit messages; the protocol
continues with `next` of the bits received. -/
def bobSends : (n : ℕ) → (Y → Fin n → Bool) → ((Fin n → Bool) → LProtocol X Y O) →
    LProtocol X Y O
  | 0, _, next => next finZeroElim
  | n + 1, g, next =>
    bob (fun y => g y 0) fun β => bobSends n (fun y => Fin.tail (g y)) fun w =>
      next (Fin.cons β w)

theorem run_aliceSends (n : ℕ) (f : X → Fin n → Bool) (next : (Fin n → Bool) → LProtocol X Y O)
    (x : X) (y : Y) : (aliceSends n f next).run x y = (next (f x)).run x y := by
  induction n with
  | zero => exact congrArg (fun w => (next w).run x y) (Subsingleton.elim _ _)
  | succ n ih =>
    change (aliceSends n (fun x => Fin.tail (f x)) fun w => next (Fin.cons (f x 0) w)).run x y = _
    rw [ih, Fin.cons_self_tail]

theorem run_bobSends (n : ℕ) (g : Y → Fin n → Bool) (next : (Fin n → Bool) → LProtocol X Y O)
    (x : X) (y : Y) : (bobSends n g next).run x y = (next (g y)).run x y := by
  induction n with
  | zero => exact congrArg (fun w => (next w).run x y) (Subsingleton.elim _ _)
  | succ n ih =>
    change (bobSends n (fun y => Fin.tail (g y)) fun w => next (Fin.cons (g y 0) w)).run x y = _
    rw [ih, Fin.cons_self_tail]

theorem depth_aliceSends_le (n : ℕ) (f : X → Fin n → Bool)
    {next : (Fin n → Bool) → LProtocol X Y O} {d : ℕ} (h : ∀ w, (next w).depth ≤ d) :
    (aliceSends n f next).depth ≤ n + d := by
  induction n generalizing d with
  | zero => simpa [aliceSends] using h finZeroElim
  | succ n ih =>
    simp only [aliceSends, depth]
    have h0 := ih (fun x => Fin.tail (f x)) (next := fun w => next (Fin.cons false w))
      (fun w => h _)
    have h1 := ih (fun x => Fin.tail (f x)) (next := fun w => next (Fin.cons true w))
      (fun w => h _)
    omega

theorem depth_bobSends_le (n : ℕ) (g : Y → Fin n → Bool)
    {next : (Fin n → Bool) → LProtocol X Y O} {d : ℕ} (h : ∀ w, (next w).depth ≤ d) :
    (bobSends n g next).depth ≤ n + d := by
  induction n generalizing d with
  | zero => simpa [bobSends] using h finZeroElim
  | succ n ih =>
    simp only [bobSends, depth]
    have h0 := ih (fun y => Fin.tail (g y)) (next := fun w => next (Fin.cons false w))
      (fun w => h _)
    have h1 := ih (fun y => Fin.tail (g y)) (next := fun w => next (Fin.cons true w))
      (fun w => h _)
    omega

/-- Alice's bits stay in Alice's round. -/
theorem withinRounds_aliceSends (n : ℕ) (f : X → Fin n → Bool)
    {next : (Fin n → Bool) → LProtocol X Y O} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ w, (next w).WithinRounds false k) : (aliceSends n f next).WithinRounds false k := by
  induction n with
  | zero => exact h _
  | succ n ih => exact ⟨hk, fun β => ih _ fun w => h _⟩

/-- Bob's bits stay in Bob's round. -/
theorem withinRounds_bobSends (n : ℕ) (g : Y → Fin n → Bool)
    {next : (Fin n → Bool) → LProtocol X Y O} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ w, (next w).WithinRounds true k) : (bobSends n g next).WithinRounds true k := by
  induction n with
  | zero => exact h _
  | succ n ih => exact ⟨hk, fun β => ih _ fun w => h _⟩

theorem outputBy_aliceSends (n : ℕ) (f : X → Fin n → Bool)
    {next : (Fin n → Bool) → LProtocol X Y O} {b : Bool} (h : ∀ w, (next w).OutputBy b) :
    (aliceSends n f next).OutputBy b := by
  induction n with
  | zero => exact h _
  | succ n ih => exact fun β => ih _ fun w => h _

theorem outputBy_bobSends (n : ℕ) (g : Y → Fin n → Bool)
    {next : (Fin n → Bool) → LProtocol X Y O} {b : Bool} (h : ∀ w, (next w).OutputBy b) :
    (bobSends n g next).OutputBy b := by
  induction n with
  | zero => exact h _
  | succ n ih => exact fun β => ih _ fun w => h _

end LProtocol

namespace Rounds

open GraphConnectivity LProtocol

/-! ### States as bits, graphs as edge lists -/

/-- A state of `S` bits of memory, `Fin (2 ^ S)`, as a bit vector: a fixed bijection. -/
def stateBits (S : ℕ) : Fin (2 ^ S) ≃ (Fin S → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)

/-- A fixed duplicate-free list of the edges of `G`. -/
noncomputable def edgeList {N : ℕ} (G : SimpleGraph (Fin N)) : List (Sym2 (Fin N)) :=
  (Set.toFinite G.edgeSet).toFinset.toList

theorem mem_edgeList {N : ℕ} (G : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) :
    e ∈ edgeList G ↔ e ∈ G.edgeSet := by
  rw [edgeList, Finset.mem_toList, Set.Finite.mem_toFinset]

theorem isEdgeStream_edgeList {N : ℕ} (G : SimpleGraph (Fin N)) : IsEdgeStream G (edgeList G) :=
  ⟨Finset.nodup_toList _, mem_edgeList G⟩

/-- Streams of the edges of two edge-disjoint graphs concatenate to a stream of the edges of their
union. -/
theorem IsEdgeStream.append {N : ℕ} {G H : SimpleGraph (Fin N)} {s t : List (Sym2 (Fin N))}
    (hs : IsEdgeStream G s) (ht : IsEdgeStream H t) (hGH : Disjoint G H) :
    IsEdgeStream (G ⊔ H) (s ++ t) := by
  refine ⟨List.nodup_append.2 ⟨hs.1, ht.1, fun e he e' he' hee => ?_⟩, fun e => ?_⟩
  · subst hee
    exact Set.disjoint_left.1 (SimpleGraph.disjoint_edgeSet.2 hGH) ((hs.2 e).1 he)
      ((ht.2 e).1 he')
  · rw [List.mem_append, SimpleGraph.edgeSet_sup, Set.mem_union, hs.2, ht.2]

/-- On a valid input of `Conn (Fin N)`, Alice's edges followed by Bob's are an edge stream of
`G ⊔ H`. -/
theorem isEdgeStream_edgeList_append {N : ℕ} {G H : SimpleGraph (Fin N)} (hGH : Disjoint G H) :
    IsEdgeStream (G ⊔ H) (edgeList G ++ edgeList H) :=
  (isEdgeStream_edgeList G).append (isEdgeStream_edgeList H) hGH

/-! ### The simulation -/

variable {N p S : ℕ}

/-- The state after running the passes `ks` in order over the stream `s`, from the state `q`. -/
def StreamAlg.passes (A : StreamAlg N p S) (s : List (Sym2 (Fin N))) (ks : List (Fin p))
    (q : Fin (2 ^ S)) : Fin (2 ^ S) :=
  ks.foldl (fun q k => s.foldl (A.step k) q) q

theorem StreamAlg.run_eq_passes (A : StreamAlg N p S) (s : List (Sym2 (Fin N))) :
    A.run s = A.out (A.passes s (List.finRange p) A.init) :=
  rfl

/-- The second half of a pass (Corollary 6.3). Bob holds the state `q` in the middle of pass `k`,
and the passes `ks` remain. He runs `step k` over his edges. If no pass remains he outputs
`A.out` of the result; otherwise he sends it as `S` bits, Alice runs the next pass over her edges
and sends the state back, and the simulation continues. -/
noncomputable def simBob (A : StreamAlg N p S) :
    List (Fin p) → Fin p → Fin (2 ^ S) → LProtocol (SimpleGraph (Fin N)) (SimpleGraph (Fin N)) Bool
  | [], k, q => outB fun H => A.out ((edgeList H).foldl (A.step k) q)
  | k' :: ks, k, q =>
    bobSends S (fun H => stateBits S ((edgeList H).foldl (A.step k) q)) fun w =>
      aliceSends S (fun G => stateBits S ((edgeList G).foldl (A.step k') ((stateBits S).symm w)))
        fun w' => simBob A ks k' ((stateBits S).symm w')

/-- The simulation of the passes `ks` from the state `q` (Corollary 6.3). With no pass, Bob
outputs `A.out q`. Otherwise Alice runs the first pass over her edges, sends the state as `S`
bits, and `simBob` continues. -/
noncomputable def simPasses (A : StreamAlg N p S) :
    List (Fin p) → Fin (2 ^ S) → LProtocol (SimpleGraph (Fin N)) (SimpleGraph (Fin N)) Bool
  | [], q => outB fun _ => A.out q
  | k :: ks, q =>
    aliceSends S (fun G => stateBits S ((edgeList G).foldl (A.step k) q)) fun w =>
      simBob A ks k ((stateBits S).symm w)

/-- **The simulation of a `p`-pass streaming algorithm** (Corollary 6.3): all `p` passes from the
initial state, over Alice's edges followed by Bob's. -/
noncomputable def streamProtocol (A : StreamAlg N p S) :
    LProtocol (SimpleGraph (Fin N)) (SimpleGraph (Fin N)) Bool :=
  simPasses A (List.finRange p) A.init

theorem run_simBob (A : StreamAlg N p S) (ks : List (Fin p)) (k : Fin p) (q : Fin (2 ^ S))
    (G H : SimpleGraph (Fin N)) :
    (simBob A ks k q).run G H =
      A.out (A.passes (edgeList G ++ edgeList H) ks ((edgeList H).foldl (A.step k) q)) := by
  induction ks generalizing k q with
  | nil => rfl
  | cons k' ks ih =>
    simp only [simBob, run_bobSends, run_aliceSends, Equiv.symm_apply_apply, ih]
    simp only [StreamAlg.passes, List.foldl_cons, List.foldl_append]

theorem run_simPasses (A : StreamAlg N p S) (ks : List (Fin p)) (q : Fin (2 ^ S))
    (G H : SimpleGraph (Fin N)) :
    (simPasses A ks q).run G H = A.out (A.passes (edgeList G ++ edgeList H) ks q) := by
  cases ks with
  | nil => rfl
  | cons k ks =>
    simp only [simPasses, run_aliceSends, Equiv.symm_apply_apply, run_simBob]
    simp only [StreamAlg.passes, List.foldl_cons, List.foldl_append]

/-- The simulation computes the streaming algorithm's answer on Alice's edges followed by Bob's. -/
theorem run_streamProtocol (A : StreamAlg N p S) (G H : SimpleGraph (Fin N)) :
    (streamProtocol A).run G H = A.run (edgeList G ++ edgeList H) :=
  run_simPasses A _ _ G H

theorem depth_simBob_le (A : StreamAlg N p S) (ks : List (Fin p)) (k : Fin p) (q : Fin (2 ^ S)) :
    (simBob A ks k q).depth ≤ 2 * ks.length * S := by
  induction ks generalizing k q with
  | nil => exact Nat.zero_le _
  | cons k' ks ih =>
    refine (depth_bobSends_le _ _ fun w =>
      depth_aliceSends_le _ _ fun w' => ih k' ((stateBits S).symm w')).trans ?_
    simp only [List.length_cons]
    ring_nf
    exact le_rfl

theorem depth_simPasses_le (A : StreamAlg N p S) (ks : List (Fin p)) (q : Fin (2 ^ S)) :
    (simPasses A ks q).depth ≤ (2 * ks.length - 1) * S := by
  cases ks with
  | nil => exact Nat.zero_le _
  | cons k ks =>
    refine (depth_aliceSends_le _ _ fun w => depth_simBob_le A ks k ((stateBits S).symm w)).trans ?_
    simp only [List.length_cons]
    rw [show 2 * (ks.length + 1) - 1 = 2 * ks.length + 1 by omega]
    ring_nf
    exact le_rfl

/-- Bob's half of the current pass and the `ks.length` later passes take `2 · ks.length` rounds,
starting with Bob's. -/
theorem withinRounds_simBob (A : StreamAlg N p S) (ks : List (Fin p)) (k : Fin p)
    (q : Fin (2 ^ S)) : (simBob A ks k q).WithinRounds true (2 * ks.length) := by
  induction ks generalizing k q with
  | nil => exact withinRounds_outB _ _ _
  | cons k' ks ih =>
    simp only [simBob, List.length_cons]
    refine withinRounds_bobSends _ _ (by omega) fun w => WithinRounds.of_not ?_
    refine withinRounds_aliceSends _ _ (by omega) fun w' => WithinRounds.of_not ?_
    exact (ih k' ((stateBits S).symm w')).mono (by omega)

theorem withinRounds_simPasses (A : StreamAlg N p S) (ks : List (Fin p)) (q : Fin (2 ^ S)) :
    (simPasses A ks q).WithinRounds false (2 * ks.length - 1) := by
  cases ks with
  | nil => exact withinRounds_outB _ _ _
  | cons k ks =>
    simp only [simPasses, List.length_cons]
    refine withinRounds_aliceSends _ _ (by omega) fun w => WithinRounds.of_not ?_
    exact (withinRounds_simBob A ks k ((stateBits S).symm w)).mono (by omega)

theorem outputBy_simBob (A : StreamAlg N p S) (ks : List (Fin p)) (k : Fin p) (q : Fin (2 ^ S)) :
    (simBob A ks k q).OutputBy true := by
  induction ks generalizing k q with
  | nil => rfl
  | cons k' ks ih =>
    exact outputBy_bobSends _ _ fun w => outputBy_aliceSends _ _ fun w' => ih _ _

theorem outputBy_simPasses (A : StreamAlg N p S) (ks : List (Fin p)) (q : Fin (2 ^ S)) :
    (simPasses A ks q).OutputBy true := by
  cases ks with
  | nil => rfl
  | cons k ks => exact outputBy_aliceSends _ _ fun w => outputBy_simBob _ _ _ _

/-- The simulation is a `(2p − 1)`-round protocol: Alice, Bob, …, Alice, and Bob, the receiver
of round `2p − 1`, outputs. -/
theorem isRoundProtocol_streamProtocol (A : StreamAlg N p S) (hp : 1 ≤ p) :
    (streamProtocol A).IsRoundProtocol (2 * p - 1) := by
  refine ⟨?_, ?_⟩
  · have h := withinRounds_simPasses A (List.finRange p) A.init
    rwa [List.length_finRange] at h
  · rw [show decide ((2 * p - 1) % 2 = 1) = true from decide_eq_true (by omega)]
    exact outputBy_simPasses _ _ _

/-- The simulation sends at most `(2p − 1) S` bits. -/
theorem depth_streamProtocol_le (A : StreamAlg N p S) :
    (streamProtocol A).depth ≤ (2 * p - 1) * S := by
  have h := depth_simPasses_le A (List.finRange p) A.init
  rwa [List.length_finRange] at h

/-! ### Corollary 6.3 -/

open Classical in
/-- The error of the simulating protocol on a valid input is the error of the streaming algorithm
on the edge stream `edgeList G ++ edgeList H` of `G ⊔ H`. -/
theorem oneWayErrProb_streamProtocol {m : ℕ} (μ : FinDist (Fin m)) (A : Fin m → StreamAlg N p S)
    (G H : SimpleGraph (Fin N)) :
    oneWayErrProb (Conn (Fin N)) μ (fun t => streamProtocol (A t)) G H =
      streamErr μ A (G ⊔ H) (edgeList G ++ edgeList H) := by
  simp only [oneWayErrProb, streamErr, wrong, run_streamProtocol, Conn]

/-- **The simulation in Corollary 6.3** (Section 6). For `1 ≤ p`, a `p`-pass randomized streaming
algorithm for connectivity with `S` bits of memory and error `ε` gives a `(2p − 1)`-round
public-coin protocol for `Conn (Fin N)` of cost `(2p − 1) S` and error `ε`: the seeds are the
same, and on each seed Alice and Bob simulate the passes over Alice's edges followed by Bob's
(`streamProtocol`). -/
theorem hasRoundPublicCoinProtocol_of_hasConnStreamAlg {N p : ℕ} {ε : ℝ} {S : ℕ} (hp : 1 ≤ p)
    (h : HasConnStreamAlg N p ε S) :
    HasRoundPublicCoinProtocol (Conn (Fin N)) (2 * p - 1) ε ((2 * p - 1) * S) := by
  obtain ⟨m, μ, A, hA⟩ := h
  refine ⟨m, μ, fun t => streamProtocol (A t), fun t _ =>
    ⟨depth_streamProtocol_le (A t), isRoundProtocol_streamProtocol (A t) hp⟩, fun G H hGH => ?_⟩
  rw [oneWayErrProb_streamProtocol]
  exact hA _ _ (isEdgeStream_edgeList_append hGH)

/-- **Corollary 6.3** (Section 6), from Theorem 6.1. For every error `ε < 1/2` there are
`a, b > 0` and `N₀` such that for `N ≥ N₀` and `1 ≤ p ≤ b log₂ N`, every `p`-pass randomized
streaming algorithm for connectivity on `N` vertices with error `ε` uses at least
`a N log₂ N / p²` bits. With `(a, b, N₀)` from `ConnRoundLowerBound`, the constants are
`(a / 4, b / 2, N₀)`: the simulation has `r = 2p − 1 ≤ 2p ≤ b log₂ N` rounds and cost
`(2p − 1) S`, so `a N log₂ N ≤ (2p − 1)² S ≤ 4 p² S`. -/
theorem streamingConnLowerBound_of (h : ConnRoundLowerBound) : StreamingConnLowerBound := by
  intro ε hε
  obtain ⟨a, b, ha, hb, N₀, hT⟩ := h ε hε
  refine ⟨a / 4, b / 2, by positivity, by positivity, N₀, fun N hN p hp hpN S hS => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hrc : ((2 * p - 1 : ℕ) : ℝ) = 2 * p - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hrN : ((2 * p - 1 : ℕ) : ℝ) ≤ b * Real.logb 2 N := by
    rw [hrc]
    linarith
  have key := hT N hN (2 * p - 1) (by omega) hrN _
    (hasRoundPublicCoinProtocol_of_hasConnStreamAlg hp hS)
  rw [Nat.cast_mul, hrc, div_le_iff₀ (by linarith)] at key
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hsq : (2 * (p : ℝ) - 1) * (2 * p - 1) ≤ 4 * p ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hsq hS0]

end Rounds

end CommunicationComplexity
