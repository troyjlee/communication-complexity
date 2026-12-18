import CommunicationComplexity.ArthurMerlin

/-!
# Checks for total AM and MA bounds

Test a four-row layout with a single global promise check. This tiny layout
makes every case decidable. Its check arity is four and has no asymptotic use.
-/

namespace CommunicationComplexityChecks.ArthurMerlin

open CommunicationComplexity CommunicationComplexity.ArthurMerlin.Rows

private instance {m k : ℕ} (u : Data m k) : Decidable (promise u) := by
  unfold promise
  infer_instance

private def demo : Layout (Fin 4) 4 1 1 4 where
  cell i _ := i
  read _ i := i
  fails _ z := decide (¬ promise (fun i => fun _ : Fin 1 => z i))

private theorem demo_check (z : Fin 4 → Bool) :
    demo.bad z = false ↔ promise (fun i => fun _ : Fin 1 => z i) := by
  rw [Layout.bad, decide_eq_false_iff_not]
  constructor
  · intro hn
    by_contra h
    exact hn ⟨0, decide_eq_true h⟩
  · rintro hp ⟨i, hi⟩
    exact (of_decide_eq_true hi) hp

private theorem demo_sound : demo.Sound := fun z hz => (demo_check z).mp hz

-- One hit is allowed on a no input. Two hits constitute a failed check.
example : demo.answer (fun i => decide (i.val < 1)) = false := by decide
example : demo.answer (fun i => decide (i.val < 2)) = true := by decide
example : demo.answer (fun _ => true) = true := by decide

-- Four seeds and at most 2^4 + 2 rectangles for each.
example : HasAMCover (demo.problem Bool.xor) 0 (1 / 4) 4 18 := by
  simpa using demo.hasAMCover demo_sound Bool.xor

private def copy (u : Data 4 1) (_ : Unit) (i : Fin 4) : Bool := u i 0

-- The raw data, with no transcript, pass the check on promised inputs.
example : demo.Honest (encode copy) := by
  apply honest_of_run
  intro u hu r
  have he : (fun i => fun _ : Fin 1 => u i 0) = u := by
    funext i j
    exact congrArg (u i) (Subsingleton.elim _ _)
  constructor
  · rw [demo_check]
    change promise (fun i => fun _ : Fin 1 => u i 0)
    rwa [he]
  · exact he

-- A probed position costs exactly one data bit in this example.
example (D : ℕ) : Private (encode copy) D := by
  apply Couples.private
  intro T hT
  refine ⟨T.image (fun i => (i, (0 : Fin 1))), Finset.card_image_le.trans hT,
    fun _ _ _ _ h => ⟨Equiv.refl _, fun _ i hi => ?_⟩⟩
  exact h (i, 0) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

-- The product lower bound rules out one proof bit and one verification bit.
example {X Y : Type*} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {ν : FinDist (X × Y)} (h : DiscBound (Problem.total f) ν ((2 : ℝ) ^ 53)⁻¹) :
    ¬ HasMAProtocol (Problem.total f) (1 / 3) 1 1 := by
  intro hma
  have hb := hma.cost_of_discrepancy (fun _ _ => trivial) h
  norm_num at hb

end CommunicationComplexityChecks.ArthurMerlin

/-- info: 'CommunicationComplexity.HasMAProtocol.cost_of_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.HasMAProtocol.cost_of_discrepancy

/-- info: 'CommunicationComplexity.HasAMCover.totalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.HasAMCover.totalize

/-- info: 'CommunicationComplexity.ArthurMerlin.Rows.Layout.hasAMCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Rows.Layout.hasAMCover

/-- info: 'CommunicationComplexity.ArthurMerlin.IndexLift.discBound_of_lowMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.IndexLift.discBound_of_lowMass

/-- info: 'CommunicationComplexity.ArthurMerlin.Rows.Couples.private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Rows.Couples.private

/-- info: 'CommunicationComplexity.ArthurMerlin.Rows.exists_rowLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Rows.exists_rowLaws

/-- info: 'CommunicationComplexity.ArthurMerlin.Rows.Layout.binary_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Rows.Layout.binary_bounds

/-- info: 'CommunicationComplexity.ArthurMerlin.Parity.Checks.sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Parity.Checks.sum_eq_zero

/-- info: 'CommunicationComplexity.ArthurMerlin.Parity.view_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Parity.view_coupling

/-- info: 'CommunicationComplexity.ArthurMerlin.Parity.network_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Parity.network_coupling

/-- info: 'CommunicationComplexity.ArthurMerlin.Rows.couples_of_probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Rows.couples_of_probes

/-- info: 'CommunicationComplexity.ArthurMerlin.Rows.Layout.binary_bounds_of_probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Rows.Layout.binary_bounds_of_probes

/-- info: 'CommunicationComplexity.ArthurMerlin.Rows.Certificate.promise_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Rows.Certificate.promise_iff

/-- info: 'CommunicationComplexity.ArthurMerlin.Rows.Certificate.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Rows.Certificate.zero_iff

/-- info: 'CommunicationComplexity.ArthurMerlin.Rows.Certificate.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Rows.Certificate.sound

/-- info: 'CommunicationComplexity.ArthurMerlin.Rows.Certificate.generate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Rows.Certificate.generate_correct

/-- info: 'CommunicationComplexity.ArthurMerlin.Rows.Certificate.finite_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.Rows.Certificate.finite_bounds

/-- info: 'CommunicationComplexity.ArthurMerlin.total_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.total_separation

/-- info: 'CommunicationComplexity.ArthurMerlin.total_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.total_bounds

/-- info: 'CommunicationComplexity.ArthurMerlin.eventually_hard_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.eventually_hard_family

/-- info: 'CommunicationComplexity.ArthurMerlin.exists_inAM_not_inMA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.exists_inAM_not_inMA

/-- info: 'CommunicationComplexity.HasAMProtocol.verifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.HasAMProtocol.verifier

/-- info: 'CommunicationComplexity.HasAMVerifier.protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.HasAMVerifier.protocol

/-- info: 'CommunicationComplexity.ArthurMerlin.total_separation_verifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.total_separation_verifier

/-- info: 'CommunicationComplexity.ArthurMerlin.inAM_iff_verifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.inAM_iff_verifier

/-- info: 'CommunicationComplexity.DiscBound.map_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.DiscBound.map_reduction

/-- info: 'CommunicationComplexity.ArthurMerlin.total_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.total_discrepancy

/-- info: 'CommunicationComplexity.ArthurMerlin.total_product_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ArthurMerlin.total_product_bound
