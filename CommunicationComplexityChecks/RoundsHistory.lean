import CommunicationComplexity
import CommunicationComplexityChecks.Rounds

/-!
# Sanity checks for round transcripts and rectangle histories

These examples test the definitions of `Rounds/History.lean`:

* round prefixes follow the round model of `WithinRounds`: Alice's bits form round 1 even when
  she sends several; if Bob speaks first, round 1 is empty and his bits belong to round 2; a path
  may end early, after which every later prefix is the whole transcript;
* a concrete round-prefix fiber is the expected rectangle, and `a || b` is not a rectangle
  history;
* the bound on prefixes is attained (`4 = 2 ^ 2` prefixes for depth `2`);
* the sender and receiver in the determination lemmas cannot be swapped: round 1's prefix is not
  a function of Bob's input, and the output of a 2-round protocol is not a function of Bob's
  input and the transcript;
* coin fixing applies to `IP∘PC_{n,1}`, whose hypothesis is satisfiable, and gives a
  deterministic protocol without errors;
* a conditional law on a rectangle fiber, computed;
* the `IP∘PC` bookkeeping: `U_i` alternates between the parties, and `W_1`, `Z_1` on a small
  input.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Rounds CommunicationComplexity.LProtocol
  Equiv

/-! ### Round prefixes -/

/-- Bob sends his bit, and Alice outputs it. -/
def bobFirst : LProtocol Unit Bool Bool :=
  .bob id fun b => .outA fun _ => b

/-- Bob speaks first: round 1 (Alice's) is empty, and Bob's bit is round 2. -/
example (y : Bool) :
    bobFirst.roundPrefix 1 () y = [] ∧ bobFirst.roundPrefix 2 () y = [y] := by
  cases y <;> exact ⟨rfl, rfl⟩

/-- Alice sends both of her bits, then Bob sends his bit, and Alice outputs. -/
def aliceTwoThenBob : LProtocol (Bool × Bool) Bool Bool :=
  .alice (·.1) fun _ => .alice (·.2) fun _ => .bob id fun _ => .outA (·.1)

example : aliceTwoThenBob.IsRoundProtocol 2 :=
  ⟨⟨by decide, fun _ => ⟨by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ _ => rfl⟩

/-- Alice's two bits form round 1; Bob's bit is round 2. -/
example (a b c : Bool) :
    aliceTwoThenBob.roundPrefix 1 (a, b) c = [a, b] ∧
      aliceTwoThenBob.roundPrefix 2 (a, b) c = [a, b, c] := by
  cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl⟩

/-- Alice sends a bit `b`. If `b = false`, Bob outputs at once: the path ends in round 1. If
`b = true`, Bob sends his bit (round 2), Alice echoes it (round 3), and Bob outputs. -/
def earlyEnd : LProtocol Bool Bool Bool :=
  .alice id fun b =>
    if b then .bob id fun c => .alice (fun _ => c) fun d => .outB fun _ => d
    else .outB id

theorem earlyEnd_isRoundProtocol : earlyEnd.IsRoundProtocol 3 := by
  refine ⟨⟨by decide, fun b => ?_⟩, fun b => ?_⟩
  · cases b
    · trivial
    · exact ⟨by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · cases b
    · rfl
    · exact fun _ _ => rfl

/-- The path through `b = false` ends in round 1: every later prefix is the whole transcript. -/
example (y : Bool) :
    earlyEnd.roundPrefix 1 false y = [false] ∧ earlyEnd.roundPrefix 3 false y = [false] := by
  cases y <;> exact ⟨rfl, rfl⟩

/-- The path through `b = true` has three nonempty rounds. -/
example (y : Bool) :
    earlyEnd.roundPrefix 1 true y = [true] ∧ earlyEnd.roundPrefix 2 true y = [true, y] ∧
      earlyEnd.roundPrefix 3 true y = [true, y, y] := by
  cases y <;> exact ⟨rfl, rfl, rfl⟩

/-- In a 3-round protocol the receiver of round 3 is Bob, and the output is a function of the
transcript and Bob's input. -/
example : ∃ F : List Bool → Bool → Bool,
    ∀ x y, earlyEnd.run x y = F (earlyEnd.roundPrefix 3 x y) y :=
  (run_determined_by_receiver earlyEnd_isRoundProtocol).1 rfl

/-! ### Rectangle fibers -/

/-- The fiber of the 2-round prefix `[true, false, true]` is the rectangle
`{(true, false)} × {true}`. -/
example : {p : (Bool × Bool) × Bool | aliceTwoThenBob.roundPrefix 2 p.1 p.2 = [true, false, true]}
    = ({(true, false)} : Set (Bool × Bool)) ×ˢ ({true} : Set Bool) := by
  ext ⟨⟨a, b⟩, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- `a || b` is not a rectangle history: `(false, true)` and `(true, false)` lie in the fiber of
`true`, but the cross pair `(false, false)` does not. -/
example : ¬ RectFibers fun ω : Bool × Bool => ω.1 || ω.2 :=
  fun h => absurd (h false true true false rfl) (by decide)

/-- **The bound `2 ^ depth` is attained.** Alice sends both of her bits: four prefixes for a
protocol of depth `2`. -/
def aliceTwo : LProtocol (Bool × Bool) Unit Bool :=
  .alice (·.1) fun _ => .alice (·.2) fun _ => .outB fun _ => true

example : aliceTwo.depth = 2 := rfl

example : (Finset.univ.image fun p : (Bool × Bool) × Unit => aliceTwo.roundPrefix 1 p.1 p.2).card
    = 2 ^ aliceTwo.depth := by
  decide

/-! ### The determination lemmas name the right party -/

/-- Round 1 is Alice's: its prefix is not a function of the round-0 prefix and Bob's input. -/
example : ¬ ∃ G : List Bool → Unit → List Bool,
    ∀ x y, aliceBitRound.roundPrefix 1 x y = G (aliceBitRound.roundPrefix 0 x y) y := by
  rintro ⟨G, hG⟩
  have h : aliceBitRound.roundPrefix 1 true () = aliceBitRound.roundPrefix 1 false () := by
    rw [hG, hG, roundPrefix_zero, roundPrefix_zero]
  exact absurd h (by decide)

/-- …and it is a function of the round-0 prefix and Alice's input. -/
example : ∃ F : List Bool → Bool → List Bool,
    ∀ x y, aliceBitRound.roundPrefix 1 x y = F (aliceBitRound.roundPrefix 0 x y) x :=
  (roundPrefix_succ_determined aliceBitRound 0).1 rfl

/-- Bob sends a constant bit, and Alice outputs her own bit: a 2-round protocol. -/
def bobConstThenAlice : LProtocol Bool Unit Bool :=
  .bob (fun _ => true) fun _ => .outA id

theorem bobConstThenAlice_isRoundProtocol : bobConstThenAlice.IsRoundProtocol 2 :=
  ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => rfl⟩

/-- The receiver of round 2 is Alice: the output is not a function of the transcript and Bob's
input… -/
example : ¬ ∃ F : List Bool → Unit → Bool,
    ∀ x y, bobConstThenAlice.run x y = F (bobConstThenAlice.roundPrefix 2 x y) y := by
  rintro ⟨F, hF⟩
  have h1 := hF true ()
  have h2 := hF false ()
  exact absurd (h1.trans h2.symm) (by decide)

/-- …but it is a function of the transcript and Alice's input. -/
example : ∃ G : List Bool → Bool → Bool,
    ∀ x y, bobConstThenAlice.run x y = G (bobConstThenAlice.roundPrefix 2 x y) x :=
  (run_determined_by_receiver bobConstThenAlice_isRoundProtocol).2 rfl

/-! ### Coin fixing -/

/-- Coin fixing applies to `IP∘PC_{n,1}` (the hypothesis holds: Alice sends her input), and gives
a deterministic 1-round protocol without errors under the uniform law. -/
example (n : ℕ) : ∃ π : LProtocol (IpPcAlice n 1) (IpPcBob n 1) Bool,
    π.depth ≤ Fintype.card (IpPcAlice n 1) ∧ π.IsRoundProtocol 1 ∧
      ∑ p : IpPcAlice n 1 × IpPcBob n 1, wrong (ipPC n 1) (π.run p.1 p.2) p.1 p.2 ≤
        0 * Fintype.card (IpPcAlice n 1 × IpPcBob n 1) :=
  (hasRoundPublicCoin_of_hasOneWay (hasOneWayProtocol_of_card_le _
    (Nat.lt_two_pow_self).le)).exists_det_sum_wrong_le rfl

/-! ### Conditional laws on rectangle fibers -/

/-- Alice reveals her bit. -/
def revealA : Bool × Bool → Bool := fun ω => ω.1

theorem revealA_pos : 0 < (FinDist.unif (Bool × Bool)).eventMass {ω | revealA ω = true} :=
  (FinDist.eventMass_pos_iff _ _).2 ⟨(true, true), rfl, by
    rw [FinDist.unif_prob]
    positivity⟩

example : fiberA revealA true = {true} ∧ fiberB revealA true = Finset.univ := by
  decide

/-- On the fiber `{ωᴬ = true}`, the point `(true, false)` has conditional probability `1/2`:
Alice's side is the single point `true`, and Bob's side is uniform on `Bool`. -/
example : ((FinDist.unif (Bool × Bool)).cond {ω | revealA ω = true} revealA_pos).prob
    (true, false) = 1 / 2 := by
  rw [condLaw_rectFiber_eq_prod (H := revealA) (rectFibers_fst fun a => a) true revealA_pos,
    FinDist.prod_prob,
    FinDist.uniform_prob, FinDist.uniform_prob]
  have hA : fiberA revealA true = {true} := by decide
  have hB : fiberB revealA true = Finset.univ := by decide
  simp [hA, hB]

/-- Alice's refinement leaves the law of Bob's bit unchanged. -/
example (hpos : 0 < (FinDist.unif (Bool × Bool)).eventMass
      {ω | refineA (fun _ => ()) (fun _ a => a) ω = ((), true)}) :
    ((FinDist.unif (Bool × Bool)).cond {ω | refineA (fun _ => ()) (fun _ a => a) ω = ((), true)}
        hpos).law (fun ω => ω.2) =
      ((FinDist.unif (Bool × Bool)).cond {ω | (fun _ => ()) ω = ()}
        (eventMass_pos_of_refineA hpos)).law (fun ω => ω.2) :=
  law_refineA_bob_eq (rectFibers_const ()) (fun _ a => a) id () true hpos

/-- The paper's `Γ_i` for `earlyEnd`, with Alice's and Bob's inputs revealed, is a rectangle
history. -/
example : RectFibers fun p : Bool × Bool => (p.1, p.2, earlyEnd.roundPrefix 2 p.1 p.2) :=
  rectFibers_roundPrefix_reveal earlyEnd 2 id id

/-! ### `IP∘PC` bookkeeping -/

/-- `U_0 = (X, Y)`, `U_1` is Alice's first pair, `U_2` is Bob's first pair, `U_3` is Alice's
second pair. -/
example {n : ℕ} (α : IpPcAlice n 3) (β : IpPcBob n 3) :
    ipPcU α β 0 = .inl (β.1, β.2.1) ∧ ipPcU α β 1 = .inr (α 0) ∧
      ipPcU α β 2 = .inr (β.2.2 0) ∧ ipPcU α β 3 = .inr (α 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Beyond round `r` the pairs are trivial. -/
example {n : ℕ} (α : IpPcAlice n 3) (β : IpPcBob n 3) : ipPcPerms α β 4 = (1, 1) := rfl

/-- The small input of `CommunicationComplexityChecks/Rounds.lean`: `n = 2`, `r = 1`, `A₁ = 1`,
`B₁` the transposition, `X = (1, 0)`, `Y = (0, 1)`. Then `W_1 = X`, `Z_1 = (1, 0)`, and the value
`⟨W_1, Z_1⟩ = 1` is `true`. -/
example : ipPcW (n := 2) (r := 1) (fun _ => (1, swap 0 1)) (![true, false], ![false, true],
      finZeroElim) 1 = ![true, false] ∧
    ipPcZ (n := 2) (r := 1) (fun _ => (1, swap 0 1)) (![true, false], ![false, true],
      finZeroElim) 1 = ![true, false] := by
  constructor <;> decide

example : (ipPC 2 1).value (fun _ => (1, swap 0 1)) (![true, false], ![false, true], finZeroElim)
    = decide (Examples.dot (ipPcW (n := 2) (r := 1) (fun _ => (1, swap 0 1))
        (![true, false], ![false, true], finZeroElim) 1)
      (ipPcZ (n := 2) (r := 1) (fun _ => (1, swap 0 1))
        (![true, false], ![false, true], finZeroElim) 1) = 1) :=
  ipPC_value_eq_dot_W_Z _ _

end CommunicationComplexityChecks
