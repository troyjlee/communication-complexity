import CommunicationComplexity

/-!
# Sanity checks for transcripts as random variables

These examples test `Information/Transcripts.lean`:

* a public-coin protocol of cost `c` (`HasPublicCoinProtocol`) satisfies the hypothesis of
  `infoLeCommunication`, for every input distribution and auxiliary variable;
* for such a protocol, the output under a supported seed is a function of the full transcript;
* the rectangle factorization holds with no depth hypothesis, even when the cut removes bits;
* the bound of `infoLeCommunication` is attained: when Alice sends a uniform bit, the transcript
  carries exactly `1 = c` bit of information about the inputs.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity

/-! ### Public-coin protocols of cost `c` -/

/-- A public-coin protocol of cost `c` reveals at most `c` bits about the inputs, for every
input distribution `ζ` with an auxiliary variable. -/
example {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq X]
    [DecidableEq Y] {P : Problem X Y} {ε : ℝ} {c : ℕ} (h : HasPublicCoinProtocol P ε c)
    (ζ : FinDist (A × X × Y)) :
    ∃ (m : ℕ) (μ : FinDist (Fin m)) (π : Fin m → Protocol X Y Bool),
      (∀ x y, (x, y) ∈ P.domain → errProb P μ π x y ≤ ε) ∧
        FinDist.condMutualInfo (μ.prod ζ) (fun ω => (ω.2.2.1, ω.2.2.2))
          (fun ω => fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2) (fun ω => ω.2.1) ≤ c := by
  obtain ⟨m, μ, π, hd, herr⟩ := h
  exact ⟨m, μ, π, herr, infoLeCommunication m c μ π hd ζ⟩

/-- In a public-coin protocol of cost `c`, the output under a supported seed is a function of
the full transcript. -/
example {X Y : Type*} {P : Problem X Y} {ε : ℝ} {c : ℕ} (h : HasPublicCoinProtocol P ε c) :
    ∃ (m : ℕ) (μ : FinDist (Fin m)) (π : Fin m → Protocol X Y Bool),
      (∀ x y, (x, y) ∈ P.domain → errProb P μ π x y ≤ ε) ∧
        ∀ r, μ.prob r ≠ 0 → ∀ x x' y y',
          fullTranscript π c r x y = fullTranscript π c r x' y' →
            (π r).run x y = (π r).run x' y' := by
  obtain ⟨m, μ, π, hd, herr⟩ := h
  exact ⟨m, μ, π, herr, fun r hr _ _ _ _ => run_eq_of_fullTranscript_eq π (hd r hr)⟩

/-! ### Rectangles without a depth hypothesis -/

/-- Alice sends her input bit, and the bit is the output. -/
def sendBit : Protocol Bool Unit Bool :=
  .alice id fun b => .output b

example : sendBit.depth = 1 := rfl

/-- On input `true`, the full transcript of `sendBit` with one bit is `(0, [true])` with
probability `1`. -/
example : (pointDist.law fun r => fullTranscript (fun _ => sendBit) 1 r true ()).prob
    (0, ⟨[true], le_rfl⟩) = 1 := by
  rw [law_fullTranscript_prob_eq_ite]
  refine (ite_eq_left rfl).trans ?_
  rw [pointDist, FinDist.uniform_prob, ite_eq_left (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.cast_one, inv_one]

/-- With the cut `c = 0` the bit of `sendBit` is removed, and the factorization still holds. -/
example : ∃ a : Bool → Fin 1 × Transcript 0 → ℝ, ∃ b : Unit → Fin 1 × Transcript 0 → ℝ,
    (∀ x τ, 0 ≤ a x τ) ∧ (∀ y τ, 0 ≤ b y τ) ∧
      ∀ x y τ, (pointDist.law fun r => fullTranscript (fun _ => sendBit) 0 r x y).prob τ =
        a x τ * b y τ :=
  transcriptRectangle 1 0 pointDist fun _ => sendBit

/-! ### The bound is attained -/

/-- When Alice sends a uniform bit (with trivial `D` and `Y`), the full transcript of `sendBit`
carries exactly one bit of information about the inputs, so the bound `c = 1` of
`infoLeCommunication` is attained. -/
example : FinDist.condMutualInfo (pointDist.prod (FinDist.unif (Unit × Bool × Unit)))
    (fun ω => (ω.2.2.1, ω.2.2.2)) (fun ω => fullTranscript (fun _ => sendBit) 1 ω.1 ω.2.2.1 ω.2.2.2)
    (fun ω => ω.2.1) = 1 := by
  set ν := pointDist.prod (FinDist.unif (Unit × Bool × Unit))
  -- The inputs are a function of the transcript, so `H((X, Y) | (T, D)) = 0`.
  have h0 : FinDist.condEntropy ν (fun ω => (ω.2.2.1, ω.2.2.2))
      (fun ω => (fullTranscript (fun _ => sendBit) 1 ω.1 ω.2.2.1 ω.2.2.2, ω.2.1)) = 0 := by
    have hle := FinDist.condEntropy_comp_le ν
      (fun ω => (fullTranscript (fun _ => sendBit) 1 ω.1 ω.2.2.1 ω.2.2.2, ω.2.1))
      (fun ω => (fullTranscript (fun _ => sendBit) 1 ω.1 ω.2.2.1 ω.2.2.2, ω.2.1))
      (fun p => (p.1.2.1.headD false, ()))
    rw [FinDist.condEntropy_self] at hle
    exact le_antisymm hle (FinDist.condEntropy_nonneg _ _ _)
  -- With `D` constant, `H((X, Y) | D) = H(X, Y) = H(ν) = 0 + 1`.
  have h1 : FinDist.condEntropy ν (fun ω => (ω.2.2.1, ω.2.2.2)) (fun ω => ω.2.1) = 1 := by
    change FinDist.condEntropy ν (fun ω => (ω.2.2.1, ω.2.2.2)) (fun _ => ()) = 1
    rw [FinDist.condEntropy_const, FinDist.entropy_law_eq_of_comp ν
      (V₁ := fun ω => (ω.2.2.1, ω.2.2.2)) (V₂ := id)
      (fun ω => (ω.2.2.1, ω.2.2.2)) (fun p => (0, (), p.1, p.2)) (fun _ => rfl)
      (fun ω => Prod.ext (Subsingleton.elim _ _) rfl), FinDist.law_id, FinDist.entropy_prod,
      pointDist, FinDist.entropy_uniform, FinDist.entropy_unif]
    rw [Finset.card_univ, Fintype.card_fin, Nat.cast_one, Real.logb_one, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_unit, Fintype.card_bool, mul_one, one_mul, Nat.cast_ofNat,
      Real.logb_self_eq_one one_lt_two, zero_add]
  rw [FinDist.condMutualInfo_eq, h0, h1, sub_zero]

end CommunicationComplexityChecks
