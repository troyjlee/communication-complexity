import CommunicationComplexity

/-!
# Sanity checks for Milestone 2

These check the receiver convention on small trees, the constant-error randomized equality
protocol, the deterministic/randomized gap for equality, and the comparison of the two
nondeterministic models.
-/

namespace CommunicationComplexityChecks.BroaderModels

open CommunicationComplexity CommunicationComplexity.Examples

/-! ### The receiver convention -/

/-- Alice sends `x`, and Bob outputs `x && y`. This is one-way and obeys the receiver
convention. -/
def andOneWay : LProtocol Bool Bool Bool :=
  .alice id fun β => .outB fun y => β && y

example : andOneWay.IsOneWay := fun _ => trivial
example : andOneWay.ReceiverOutputs none := fun _ => trivial
example : andOneWay.depth = 1 := rfl
example (x y : Bool) : andOneWay.run x y = (x && y) := rfl

-- Alice speaking last and then outputting violates the receiver convention.
example : ¬ (LProtocol.alice id fun _ => LProtocol.outA id : LProtocol Bool Bool Bool).ReceiverOutputs
    none := fun h => h true

/-! ### Randomized equality -/

-- Constant error with three bits, for every input length `m`.
example (m : ℕ) : HasPublicCoinProtocol (equality m) (1 / 4) 3 := by
  have := equality_hasPublicCoin m 2
  norm_num at this
  exact this

-- Deterministically, equality on 100 bits needs at least 100 bits.
example : 100 ≤ detComplexity (equality 100) := equality_le_detComplexity 100

/-! ### The two nondeterministic models -/

example (m : ℕ) : certComplexity (equality m) true ≤ nondetComplexity (equality m) true :=
  certComplexity_le_nondetComplexity _ _
example (m : ℕ) : nondetComplexity (equality m) true ≤ m + 2 := by
  have := nondetComplexity_le_certComplexity_add_two (equality m) true
  rw [equality_certComplexity] at this
  exact this

end CommunicationComplexityChecks.BroaderModels
