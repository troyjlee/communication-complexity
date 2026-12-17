import CommunicationComplexity.QMA

/-!
# Axiom checks and small examples for QMA communication
-/

/-- info: 'CommunicationComplexity.QMA.Verifier.correct_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.Verifier.correct_iff

/-- info: 'CommunicationComplexity.QMA.Run.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.Run.expand

/-- info: 'CommunicationComplexity.QMA.Run.protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.Run.protocol

/-- info: 'CommunicationComplexity.QMA.Run.protocol_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.Run.protocol_flip

/-- info: 'CommunicationComplexity.QMA.Verifier.trace_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.Verifier.trace_factors

/-- info: 'CommunicationComplexity.QMA.trace_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.trace_matrix

/-- info: 'CommunicationComplexity.QMA.kernel_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.kernel_decay

/-- info: 'CommunicationComplexity.QMA.fiber_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.fiber_gap

/-- info: 'CommunicationComplexity.QMA.truncation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.truncation

/-- info: 'CommunicationComplexity.QMA.raw_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.raw_polynomial

/-- info: 'CommunicationComplexity.QMA.Low.growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.Low.growth

/-- info: 'CommunicationComplexity.QMA.smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.smoothing

/-- info: 'CommunicationComplexity.QMA.hyperbola_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.hyperbola_eval

/-- info: 'CommunicationComplexity.QMA.degree_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.degree_lower

/-- info: 'CommunicationComplexity.QMA.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.lower_bound

/-- info: 'CommunicationComplexity.QMA.ip_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.ip_lower

/-- info: 'CommunicationComplexity.QMA.binary_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.binary_bounds

/-- info: 'CommunicationComplexity.QMA.counting_ip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.counting_ip

/-- info: 'CommunicationComplexity.QMA.communication_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.communication_bounds

/-- info: 'CommunicationComplexity.QMA.communication_hard_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.communication_hard_family

/-- info: 'CommunicationComplexity.QMA.exists_inSBP_not_inQMA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.exists_inSBP_not_inQMA

/-- info: 'CommunicationComplexity.QMA.Encodings.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.Encodings.bounds

/-- info: 'CommunicationComplexity.QMA.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.packed

/-- info: 'CommunicationComplexity.QMA.field_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.field_grid

/-- info: 'CommunicationComplexity.QMA.boolean_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.QMA.boolean_grid

namespace CommunicationComplexityChecks.QMA
open CommunicationComplexity CommunicationComplexity.QMA
open Matrix

/-- A unit amplitude gives acceptance one on a one-dimensional witness. -/
example : accept (a := 0) (fun _ (_ : Unit) => 1) (fun _ => 1) = 1 := by
  simp [accept, energy, Proof, Matrix.mulVec, dotProduct]

/-- Opposite phases of the two message amplitudes interfere destructively. -/
example (v : State Unit Unit Unit Unit 0) :
    step (fun _ m => if m then -1 else 1) (fun _ _ => 1) v () () 0 = 0 := by
  ext p
  simp [step, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]

/-- Parity at a single IP block sees Bob's support. -/
example : ipLift 2 (fun z : Word 1 => z 0)
    (fun _ _ => true) (fun _ => {0}) = true := by
  simp [ipLift, NOF.chi]

example : ipLift 2 (fun z : Word 1 => z 0)
    (fun _ _ => true) (fun _ => {0, 1}) = false := by
  norm_num [ipLift, NOF.chi, Finset.prod_insert]

/-- The bound for a concrete encoding has no transcript hypothesis. -/
example {ℓ : ℕ} [NeZero ℓ] (hℓ : 2^30 ≤ ℓ) {a c : ℕ}
    (h : HasQMAProtocol (ipLift (100 * Nat.clog 2 (2 * SBP.Counting.length ℓ))
      (SBP.Counting.answer ℓ)) a c) :
    Nat.clog 2 ℓ * ℓ ≤ (2^26 * (a+c+1))^2 :=
  (counting_ip hℓ).2 a c h

example : ∃ F : ArthurMerlin.Family, SBP.InSBP F ∧ ¬ InQMA F :=
  exists_inSBP_not_inQMA

end CommunicationComplexityChecks.QMA
