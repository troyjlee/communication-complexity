import CommunicationComplexity

/-!
# Sanity checks for the Milestone 1 foundation

Small examples that pin down the conventions of the rectangle, certificate and protocol APIs:
the bit orientation of protocol trees, public output, the role of the promise in
monochromatic rectangles, and the complement and swap conventions.
-/

namespace CommunicationComplexityChecks.Foundations

open CommunicationComplexity CommunicationComplexity.Examples CommunicationComplexity.Protocol

/-! ### Protocol trees -/

/-- Alice sends her bit `x`, Bob sends his bit `y`, and the leaf outputs `x && y`. -/
def andProtocol : Protocol Bool Bool Bool :=
  .alice id fun β => .bob id fun γ => .output (β && γ)

example : andProtocol.depth = 2 := rfl
example : andProtocol.run true false = false := rfl
example : andProtocol.run true true = true := rfl
-- The transcript lists the bits in the order sent: Alice's first.
example : andProtocol.transcript true false = [true, false] := rfl
example : andProtocol.paths.card = 4 := by decide
example : andProtocol.Solves (Problem.total (· && ·)) := by
  intro x y _
  cases x <;> cases y <;> rfl
example : HasProtocol (Problem.total (· && ·) : Problem Bool Bool) 2 :=
  ⟨andProtocol, le_rfl, fun x y _ => by cases x <;> cases y <;> rfl⟩
-- Swapping turns Alice nodes into Bob nodes.
example : andProtocol.swap.run false true = andProtocol.run true false := rfl

/-! ### Promises -/

-- Rectangles constrain only valid inputs. Under the promise `x = y`, equality is constant on
-- valid inputs, so the single rectangle `univ × univ` is a `1`-cover and `0` certificate bits
-- suffice.
example : HasCertificates ((equality 2).restrict {p | p.1 = p.2}) true 0 := by
  rw [hasCertificates_iff_hasCover]
  refine ⟨fun _ => (Set.univ, Set.univ), ⟨fun _ x _ y _ hv => ?_, fun _ _ _ _ => ⟨0, trivial, trivial⟩⟩⟩
  simpa using hv.2
-- Without the promise, `0` bits do not suffice.
example : ¬ HasCertificates (equality 2) true 0 := fun h => by
  simpa using le_of_hasCertificates_equality h

/-! ### Complement and swap -/

example : (equality 3).compl.value (fun _ => true) (fun _ => true) = false := by decide
-- `N₀(EQ.compl) = N₁(EQ)`.
example : certComplexity (equality 3).compl false = 3 := by
  rw [certComplexity_compl]
  exact equality_certComplexity 3
example : certComplexity (equality 3).swap true = 3 := by
  rw [certComplexity_swap]
  exact equality_certComplexity 3

/-! ### Cover numbers and the logarithm -/

example : coverNumber (equality 3) true = 8 := coverNumber_equality 3
-- `N₁ = ⌈log₂ C₁⌉`, here `3 = ⌈log₂ 8⌉`.
example : Nat.clog 2 (coverNumber (equality 3) true) = 3 := by
  rw [← certComplexity_eq_clog_coverNumber, equality_certComplexity]
-- Equality on `0` bits is constant, so `N₁ = 0` and `C₁ = 1`.
example : coverNumber (equality 0) true = 1 := coverNumber_equality 0

end CommunicationComplexityChecks.Foundations
