import CommunicationComplexity.NOF.Protocol
import CommunicationComplexity.NOF.Interfaces

/-!
# Two players: the NOF model is the two-party model

`NOF_PLAN.md` §2.1, item 5 (Stage 2 in §4); [LS09] Chapter 8 introduction. With players
`Fin 2`, Alice holds `x 0` and Bob holds `x 1` (`NOFProblem.toTwoParty`, along
`piFinTwoEquiv`). In the NOF model player `1` sees `x 0` and player `0` sees `x 1`.

* `NOFProtocol.toTwoParty`: a node `speak 1 f` reads only `x 0`, so it becomes an Alice node; a
  node `speak 0 f` reads only `x 1`, so it becomes a Bob node. The Alice node computes
  "`f (a, b) = true` for some `b`", which on actual inputs is `f (a, b)` by blindness; no
  element of `X 1` has to be chosen, so empty input types need no special case.
* `NOFProtocol.ofTwoParty`: `alice f ↦ speak 1 (f ∘ (· 0))`, `bob g ↦ speak 0 (g ∘ (· 1))`.
* Both translations preserve depth and output. Public coins translate seed by seed, with the
  same seed space and distribution.
* `nofTwoParty : NofTwoParty`.
-/

namespace CommunicationComplexity.NOF

open CommunicationComplexity

universe v w

namespace Model

variable {X : Fin 2 → Type v}

/-- The input with Alice's part `a` and Bob's part `b`. -/
def mk2 (a : X 0) (b : X 1) : ∀ i, X i :=
  (piFinTwoEquiv X).symm (a, b)

@[simp] theorem mk2_zero (a : X 0) (b : X 1) : mk2 a b 0 = a :=
  rfl

@[simp] theorem mk2_one (a : X 0) (b : X 1) : mk2 a b 1 = b :=
  rfl

@[simp] theorem mk2_eta (x : ∀ i, X i) : mk2 (x 0) (x 1) = x :=
  (piFinTwoEquiv X).symm_apply_apply x

/-- Inputs with the same Bob part agree off coordinate `0`. -/
theorem mk2_agree_zero (a a' : X 0) (b : X 1) : ∀ j, j ≠ 0 → mk2 a b j = mk2 a' b j := by
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · rfl

/-- Inputs with the same Alice part agree off coordinate `1`. -/
theorem mk2_agree_one (a : X 0) (b b' : X 1) : ∀ j, j ≠ 1 → mk2 a b j = mk2 a b' j := by
  intro j hj
  fin_cases j
  · rfl
  · exact absurd rfl hj

theorem mem_toTwoParty_domain (P : NOFProblem X) (a : X 0) (b : X 1) :
    (a, b) ∈ P.toTwoParty.domain ↔ mk2 a b ∈ P.domain :=
  Iff.rfl

theorem toTwoParty_value_mk2 (P : NOFProblem X) (a : X 0) (b : X 1) :
    P.toTwoParty.value a b = P.value (mk2 a b) :=
  rfl

end Model

open Model

namespace NOFProtocol

variable {X : Fin 2 → Type v} {O : Type w}

open Classical in
/-- **NOF to two-party.** `speak 0 f` becomes a Bob node and `speak 1 f` an Alice node. -/
noncomputable def toTwoParty : NOFProtocol X O → Protocol (X 0) (X 1) O
  | output o => .output o
  | speak i f _ next =>
    if i = 0 then
      .bob (fun b => decide (∃ a, f (mk2 a b) = true)) fun β => (next β).toTwoParty
    else
      .alice (fun a => decide (∃ b, f (mk2 a b) = true)) fun β => (next β).toTwoParty

open Classical in
@[simp] theorem run_toTwoParty (π : NOFProtocol X O) (a : X 0) (b : X 1) :
    π.toTwoParty.run a b = π.run (mk2 a b) := by
  induction π with
  | output o => rfl
  | speak i f hf next ih =>
    by_cases hi : i = 0
    · subst hi
      have hdec : decide (∃ a', f (mk2 a' b) = true) = f (mk2 a b) := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        exact ⟨fun ⟨a', ha'⟩ => (hf _ _ (mk2_agree_zero a' a b)) ▸ ha', fun h => ⟨a, h⟩⟩
      simp only [toTwoParty, ↓reduceIte, Protocol.run, run_speak, hdec, ih]
    · have hi1 : i = 1 := by
        fin_cases i
        · exact absurd rfl hi
        · rfl
      subst hi1
      have hdec : decide (∃ b', f (mk2 a b') = true) = f (mk2 a b) := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        exact ⟨fun ⟨b', hb'⟩ => (hf _ _ (mk2_agree_one a b' b)) ▸ hb', fun h => ⟨b, h⟩⟩
      simp only [toTwoParty, hi, ↓reduceIte, Protocol.run, run_speak, hdec, ih]

@[simp] theorem depth_toTwoParty (π : NOFProtocol X O) : π.toTwoParty.depth = π.depth := by
  induction π with
  | output o => rfl
  | speak i f hf next ih =>
    by_cases hi : i = 0
    · simp only [toTwoParty, hi, ↓reduceIte, Protocol.depth, depth_speak, ih]
    · simp only [toTwoParty, hi, ↓reduceIte, Protocol.depth, depth_speak, ih]

/-- **Two-party to NOF.** Alice's bits are written by player `1`, who sees `x 0`; Bob's by
player `0`, who sees `x 1`. -/
def ofTwoParty : Protocol (X 0) (X 1) O → NOFProtocol X O
  | .output o => output o
  | .alice f next => speak 1 (fun x => f (x 0)) ((blind_apply (by decide)).comp f) fun β =>
      ofTwoParty (next β)
  | .bob g next => speak 0 (fun x => g (x 1)) ((blind_apply (by decide)).comp g) fun β =>
      ofTwoParty (next β)

@[simp] theorem run_ofTwoParty (π : Protocol (X 0) (X 1) O) (x : ∀ i, X i) :
    (ofTwoParty π).run x = π.run (x 0) (x 1) := by
  induction π with
  | output o => rfl
  | alice f next ih => exact ih _
  | bob g next ih => exact ih _

@[simp] theorem depth_ofTwoParty (π : Protocol (X 0) (X 1) O) :
    (ofTwoParty π).depth = π.depth := by
  induction π with
  | output o => rfl
  | alice f next ih => simp [ofTwoParty, Protocol.depth, ih]
  | bob g next ih => simp [ofTwoParty, Protocol.depth, ih]

end NOFProtocol

open NOFProtocol

section Bridge

variable {X : Fin 2 → Type v} (P : NOFProblem X)

/-- **Deterministic bridge**: with two players, NOF protocols and two-party protocols for
`P.toTwoParty` have the same costs. -/
theorem hasNOFProtocol_iff_hasProtocol (c : ℕ) :
    HasNOFProtocol P c ↔ HasProtocol P.toTwoParty c := by
  constructor
  · rintro ⟨π, hd, hπ⟩
    exact ⟨π.toTwoParty, by simpa using hd, fun a b hv => by
      rw [run_toTwoParty, hπ (mk2 a b) hv, toTwoParty_value_mk2]⟩
  · rintro ⟨π, hd, hπ⟩
    refine ⟨ofTwoParty π, by simpa using hd, fun x hx => ?_⟩
    have hv : (x 0, x 1) ∈ P.toTwoParty.domain := by
      rw [mem_toTwoParty_domain, mk2_eta]
      exact hx
    rw [run_ofTwoParty, hπ _ _ hv, toTwoParty_value_mk2, mk2_eta]

/-- **Public-coin bridge**: seed by seed, at every error and cost. -/
theorem hasNOFPublicCoinProtocol_iff_hasPublicCoinProtocol (ε : ℝ) (c : ℕ) :
    HasNOFPublicCoinProtocol P ε c ↔ HasPublicCoinProtocol P.toTwoParty ε c := by
  constructor
  · rintro ⟨n, μ, π, hd, herr⟩
    refine ⟨n, μ, fun r => (π r).toTwoParty, fun r hr => by simpa using hd r hr,
      fun a b hv => ?_⟩
    have h := herr (mk2 a b) hv
    simpa [errProb, nofErrProb, wrong, nofWrong, toTwoParty_value_mk2] using h
  · rintro ⟨n, μ, π, hd, herr⟩
    refine ⟨n, μ, fun r => ofTwoParty (π r), fun r hr => by simpa using hd r hr,
      fun x hx => ?_⟩
    have hv : (x 0, x 1) ∈ P.toTwoParty.domain := by
      rw [mem_toTwoParty_domain, mk2_eta]
      exact hx
    have h := herr _ _ hv
    simpa [errProb, nofErrProb, wrong, nofWrong, toTwoParty_value_mk2] using h

end Bridge

/-- **Two players** ([LS09] Chapter 8): the NOF model with two players is the two-party model,
deterministically and with public coins. -/
theorem nofTwoParty : NofTwoParty := fun P c =>
  ⟨hasNOFProtocol_iff_hasProtocol P c,
    fun ε => hasNOFPublicCoinProtocol_iff_hasPublicCoinProtocol P ε c⟩

end CommunicationComplexity.NOF
