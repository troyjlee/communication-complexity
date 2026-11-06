import CommunicationComplexity

/-!
# Sanity checks for the streaming simulation of Corollary 6.3

These examples test `Rounds/Streaming.lean`:

* for `p = 1` the simulation is literally "Alice sends the state, Bob outputs": a 1-round
  protocol, of depth exactly `1` for `S = 1`;
* for `p = 2` it is a 3-round protocol, of depth exactly `3` for `S = 1`;
* for every `p ≥ 1` it is not a `2p`-round protocol: Bob outputs, but the receiver of an even
  round is Alice, so the round count `2p − 1` is forced by the output convention;
* a tiny algorithm on `N = 2` vertices that remembers whether it has seen an edge: the simulation
  answers correctly on concrete inputs, whether the only edge is Alice's or Bob's, and the
  algorithm is a zero-error 1-pass algorithm with 1 bit of memory, so the hypothesis of
  `hasRoundPublicCoinProtocol_of_hasConnStreamAlg` is satisfiable; it gives a 1-round 1-bit
  zero-error protocol for `Conn (Fin 2)`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Rounds CommunicationComplexity.LProtocol
  CommunicationComplexity.GraphConnectivity

/-! ### The shape of the simulation -/

/-- For `p = 1`, Alice sends the state after her edges, and Bob outputs after his. -/
example {N S : ℕ} (A : StreamAlg N 1 S) :
    streamProtocol A =
      aliceSends S (fun G => stateBits S ((edgeList G).foldl (A.step 0) A.init)) fun w =>
        outB fun H => A.out ((edgeList H).foldl (A.step 0) ((stateBits S).symm w)) :=
  rfl

example {N S : ℕ} (A : StreamAlg N 1 S) :
    (streamProtocol A).IsRoundProtocol 1 ∧ (streamProtocol A).depth ≤ S :=
  ⟨isRoundProtocol_streamProtocol A le_rfl, by simpa using depth_streamProtocol_le A⟩

/-- One pass with one bit of memory: one bit is sent. -/
example {N : ℕ} (A : StreamAlg N 1 1) : (streamProtocol A).depth = 1 :=
  rfl

/-- Two passes: Alice, Bob, Alice, so three rounds. -/
example {N S : ℕ} (A : StreamAlg N 2 S) :
    (streamProtocol A).IsRoundProtocol 3 ∧ (streamProtocol A).depth ≤ 3 * S :=
  ⟨isRoundProtocol_streamProtocol A (by norm_num), depth_streamProtocol_le A⟩

/-- Two passes with one bit of memory: three bits are sent. -/
example {N : ℕ} (A : StreamAlg N 2 1) : (streamProtocol A).depth = 3 :=
  rfl

/-- No protocol has only Bob's outputs and only Alice's outputs. -/
theorem not_outputBy_false_of_outputBy_true {X Y O : Type*} :
    ∀ {π : LProtocol X Y O}, π.OutputBy true → ¬ π.OutputBy false
  | .outA _, h, _ => Bool.noConfusion h
  | .outB _, _, h' => Bool.noConfusion h'
  | .alice _ _, h, h' => not_outputBy_false_of_outputBy_true (h false) (h' false)
  | .bob _ _, h, h' => not_outputBy_false_of_outputBy_true (h false) (h' false)

/-- The simulation is not a `2p`-round protocol: the receiver of round `2p` is Alice. -/
example {N p S : ℕ} (A : StreamAlg N p S) (hp : 1 ≤ p) :
    ¬ (streamProtocol A).IsRoundProtocol (2 * p) := by
  intro h
  have hb : decide (2 * p % 2 = 1) = false := decide_eq_false (by omega)
  have h2 := h.2
  rw [hb] at h2
  have h1 := (isRoundProtocol_streamProtocol A hp).2
  rw [show decide ((2 * p - 1) % 2 = 1) = true from decide_eq_true (by omega)] at h1
  exact not_outputBy_false_of_outputBy_true h1 h2

/-! ### A tiny streaming algorithm on two vertices -/

/-- One pass, one bit: the state becomes `1` at the first edge; the answer is "an edge was
seen". -/
def seenAlg : StreamAlg 2 1 1 where
  init := 0
  step _ _ _ := 1
  out q := decide (q = 1)

theorem foldl_const_one (s : List (Sym2 (Fin 2))) (q : Fin (2 ^ 1)) :
    s.foldl (fun _ _ => (1 : Fin (2 ^ 1))) q = if s = [] then q else 1 := by
  induction s generalizing q with
  | nil => rfl
  | cons e s ih =>
    rw [List.foldl_cons, ih]
    simp

theorem seenAlg_run (s : List (Sym2 (Fin 2))) : seenAlg.run s = decide (s ≠ []) := by
  change decide (s.foldl (fun _ _ => (1 : Fin (2 ^ 1))) 0 = 1) = _
  rw [foldl_const_one]
  by_cases hs : s = [] <;> simp [hs]

theorem edgeList_bot {N : ℕ} : edgeList (⊥ : SimpleGraph (Fin N)) = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun e he => by
    rw [mem_edgeList, SimpleGraph.edgeSet_bot] at he
    exact he

theorem edgeList_top_ne_nil : edgeList (⊤ : SimpleGraph (Fin 2)) ≠ [] := fun h => by
  have : s(0, 1) ∈ edgeList (⊤ : SimpleGraph (Fin 2)) := by
    rw [mem_edgeList, SimpleGraph.mem_edgeSet]
    decide
  rw [h] at this
  exact List.not_mem_nil this

/-- Alice holds the only edge: the simulation answers "connected". -/
example : (streamProtocol seenAlg).run ⊤ ⊥ = true ∧ (Conn (Fin 2)).value ⊤ ⊥ = true := by
  refine ⟨?_, ?_⟩
  · rw [run_streamProtocol, seenAlg_run, edgeList_bot, List.append_nil]
    exact decide_eq_true edgeList_top_ne_nil
  · rw [conn_value_eq_true_iff, sup_bot_eq]
    exact SimpleGraph.connected_top

/-- Bob holds the only edge: the simulation answers "connected". -/
example : (streamProtocol seenAlg).run ⊥ ⊤ = true ∧ (Conn (Fin 2)).value ⊥ ⊤ = true := by
  refine ⟨?_, ?_⟩
  · rw [run_streamProtocol, seenAlg_run, edgeList_bot, List.nil_append]
    exact decide_eq_true edgeList_top_ne_nil
  · rw [conn_value_eq_true_iff, bot_sup_eq]
    exact SimpleGraph.connected_top

/-- No edge at all: the simulation answers "disconnected". -/
example : (streamProtocol seenAlg).run ⊥ ⊥ = false ∧ (Conn (Fin 2)).value ⊥ ⊥ = false := by
  refine ⟨?_, ?_⟩
  · rw [run_streamProtocol, seenAlg_run, edgeList_bot]
    rfl
  · rw [Bool.eq_false_iff, Ne, conn_value_eq_true_iff, sup_bot_eq]
    intro h
    exact absurd (SimpleGraph.reachable_bot.1 (h.preconnected 0 1)) (by decide)

/-- A graph on two vertices is connected iff it has an edge. -/
theorem connected_fin_two_iff (G : SimpleGraph (Fin 2)) : G.Connected ↔ G ≠ ⊥ := by
  constructor
  · rintro h rfl
    exact absurd (SimpleGraph.reachable_bot.1 (h.preconnected 0 1)) (by decide)
  · intro hG
    have h01 : G.Adj 0 1 := by
      by_contra h
      apply hG
      ext x y
      have h10 : ¬ G.Adj 1 0 := fun h' => h h'.symm
      fin_cases x <;> fin_cases y <;> simp [h, h10]
    have : Nonempty (Fin 2) := ⟨0⟩
    refine ⟨fun x y => ?_⟩
    fin_cases x <;> fin_cases y
    exacts [.refl _, h01.reachable, h01.symm.reachable, .refl _]

open Classical in
/-- The tiny algorithm is a zero-error 1-pass connectivity algorithm with 1 bit of memory, so
the hypothesis of `hasRoundPublicCoinProtocol_of_hasConnStreamAlg` is satisfiable. -/
theorem hasConnStreamAlg_two : HasConnStreamAlg 2 1 0 1 := by
  refine ⟨1, pointDist, fun _ => seenAlg, fun G s hs => ?_⟩
  have hrun : seenAlg.run s = decide G.Connected := by
    rw [seenAlg_run, Bool.decide_congr (connected_fin_two_iff G)]
    refine Bool.decide_congr (not_congr ?_)
    rw [List.eq_nil_iff_forall_not_mem, ← SimpleGraph.edgeSet_eq_empty,
      Set.eq_empty_iff_forall_notMem]
    exact forall_congr' fun e => not_congr (hs.2 e)
  simp [streamErr, hrun]

/-- Through the simulation: a 1-round, 1-bit, zero-error protocol for connectivity on two
vertices. -/
example : HasRoundPublicCoinProtocol (Conn (Fin 2)) 1 0 1 :=
  hasRoundPublicCoinProtocol_of_hasConnStreamAlg le_rfl hasConnStreamAlg_two

end CommunicationComplexityChecks
