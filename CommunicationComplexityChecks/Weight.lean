import CommunicationComplexity.SBP
import CommunicationComplexity.QMA

/-!
# Private weight encoding, boundary cases and axiom checks
-/

/-- info: 'CommunicationComplexity.SBP.Weight.hub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.hub

/-- info: 'CommunicationComplexity.SBP.Weight.couple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.couple

/-- info: 'CommunicationComplexity.SBP.Weight.AddOK.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.AddOK.sound

/-- info: 'CommunicationComplexity.SBP.Weight.idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.idempotent

/-- info: 'CommunicationComplexity.SBP.Weight.Works.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.Works.sound

/-- info: 'CommunicationComplexity.SBP.Weight.works_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.works_trace

/-- info: 'CommunicationComplexity.SBP.Weight.local_test' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.local_test

/-- info: 'CommunicationComplexity.SBP.Weight.network_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.network_sound

/-- info: 'CommunicationComplexity.SBP.Weight.network_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.network_complete

/-- info: 'CommunicationComplexity.SBP.Weight.private_operands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.private_operands

/-- info: 'CommunicationComplexity.SBP.Weight.compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.compile

/-- info: 'CommunicationComplexity.SBP.Weight.Spec.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.Spec.balanced

/-- info: 'CommunicationComplexity.SBP.Weight.domain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.domain_iff

/-- info: 'CommunicationComplexity.SBP.Weight.length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.length_le

/-- info: 'CommunicationComplexity.SBP.Weight.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.certificate

/-- info: 'CommunicationComplexity.SBP.Weight.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.scale

/-- info: 'CommunicationComplexity.SBP.Weight.query_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SBP.Weight.query_bounds

/-- info: 'CommunicationComplexity.QMA.weight_encodings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.weight_encodings

/-- info: 'CommunicationComplexity.QMA.weight_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.weight_bounds

/-- info: 'CommunicationComplexity.QMA.target_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.target_bounds

/-- info: 'CommunicationComplexity.QMA.weight_communication_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.weight_communication_bounds

namespace CommunicationComplexity.SBP.Weight

-- Two-bit addition discards the last carry but checks every carry equation.
example : AddOK (digits 2 3) (digits 2 1) (digits 2 0) (digits 3 6) := by
  unfold AddOK Cell
  decide

example : ¬ AddOK (digits 2 3) (digits 2 1) (digits 2 0) (digits 3 4) := by
  unfold AddOK Cell
  decide

-- At ℓ = 4 the only excluded weight is 3.
private def prefixOnes (k : ℕ) : Word ((2^2)^2) := fun i => decide (i.val < k)

example : ∃ x, (spec 2).Accepts 4 (prefixOnes 2) x := by
  apply (domain_iff (m := 2) (by decide) _).mp
  change 4 ≤ Counting.weight (prefixOnes 2) ∨ Counting.weight (prefixOnes 2) ≤ 2
  decide

example : ¬ ∃ x, (spec 2).Accepts 4 (prefixOnes 3) x := by
  intro h
  have hw := (domain_iff (m := 2) (by decide) _).mpr h
  exact (by decide : ¬ (4 ≤ Counting.weight (prefixOnes 3) ∨ Counting.weight (prefixOnes 3) ≤ 2)) hw

example : ∃ x, (spec 2).Accepts 4 (prefixOnes 4) x := by
  apply (domain_iff (m := 2) (by decide) _).mp
  change 4 ≤ Counting.weight (prefixOnes 4) ∨ Counting.weight (prefixOnes 4) ≤ 2
  decide

example : ∃ x, (spec 2).Accepts 4 (prefixOnes 16) x := by
  apply (domain_iff (m := 2) (by decide) _).mp
  change 4 ≤ Counting.weight (prefixOnes 16) ∨ Counting.weight (prefixOnes 16) ≤ 2
  decide

example : QMA.Encodings 16384 6 2 3 0 := QMA.weight_encodings le_rfl le_rfl
example : QMA.Bounds 1 4 2 := QMA.weight_bounds

example {N : ℕ} (hN : 2^256 ≤ N) :
    ∃ F : Word N → Word N → Bool, HasSBPProtocol (Problem.total F) (26 * Nat.clog 2 N) ∧
      ∀ a c, HasQMAProtocol F a c → N < (2^35 * (a+c+1))^4 * Nat.clog 2 N ^ 2 :=
  QMA.weight_communication_bounds hN

end CommunicationComplexity.SBP.Weight
