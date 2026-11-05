import CommunicationComplexity

/-!
# Sanity checks for the information-complexity definitions

These examples test the definitions behind `Information/Interfaces.lean`:

* `hellingerSq` and `tvDist` vanish on equal distributions;
* `index n` asks for Alice's bit at Bob's index;
* deterministic one-way protocols are one-way public-coin protocols with error `0`, so
  `HasOneWayPublicCoinProtocol` is not vacuous;
* `fullTranscript` does not cut the transcript of a protocol of depth at most `c`;
* the hypotheses of `AndInfoBound` are satisfiable with `ε = 0`, by point masses at `(u, v)`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity

/-! ### Distances -/

example {α : Type*} [Fintype α] (p : FinDist α) : FinDist.hellingerSq p p = 0 := by
  rw [FinDist.hellingerSq_eq]
  have h : ∀ a, Real.sqrt (p.prob a * p.prob a) = p.prob a := fun a =>
    Real.sqrt_mul_self (p.nonneg a)
  simp only [h, p.sum_eq_one, sub_self]

example {α : Type*} [Fintype α] (p : FinDist α) : FinDist.tvDist p p = 0 := by
  simp [FinDist.tvDist_eq]

/-! ### INDEX and one-way protocols -/

example (x : Fin 3 → Bool) (i : Fin 3) : (index 3).value x i = x i := rfl

/-- A deterministic one-way protocol is a one-way public-coin protocol with error `0`. -/
theorem hasOneWayPublicCoin_of_hasOneWay {X Y : Type*} {P : Problem X Y} {c : ℕ}
    (h : HasOneWayProtocol P c) : HasOneWayPublicCoinProtocol P 0 c := by
  obtain ⟨π, hd, hw, hπ⟩ := h
  refine ⟨1, pointDist, fun _ => π, fun _ _ => ⟨hd, hw⟩, fun x y hv => ?_⟩
  simp [oneWayErrProb, wrong, hπ x y hv]

/-! ### Transcripts -/

/-- For a seed of depth at most `c`, the full transcript keeps every bit. -/
example {X Y : Type*} {m c : ℕ} (π : Fin m → Protocol X Y Bool) (r : Fin m)
    (hr : (π r).depth ≤ c) (x : X) (y : Y) :
    ((fullTranscript π c r x y).2 : List Bool) = (π r).transcript x y := by
  rw [fullTranscript_eq]
  exact List.take_of_length_le (((π r).length_transcript_le_depth x y).trans hr)

/-! ### The hypotheses of `AndInfoBound` are satisfiable -/

/-- The point mass at `(u, v)` on `Bool × Bool`. -/
noncomputable def pointPair (u v : Bool) : FinDist (Bool × Bool) :=
  FinDist.uniform {(u, v)} (Finset.singleton_nonempty _)

example : ∃ a b : Bool → Bool × Bool → ℝ, (∀ u τ, 0 ≤ a u τ) ∧ (∀ v τ, 0 ≤ b v τ) ∧
    ∀ u v τ, (pointPair u v).prob τ = a u τ * b v τ := by
  refine ⟨fun u τ => if τ.1 = u then 1 else 0, fun v τ => if τ.2 = v then 1 else 0,
    fun u τ => by dsimp only; split_ifs <;> norm_num,
    fun v τ => by dsimp only; split_ifs <;> norm_num,
    fun u v τ => ?_⟩
  obtain ⟨s, t⟩ := τ
  simp only [pointPair, FinDist.uniform_prob, Finset.mem_singleton, Prod.mk.injEq,
    Finset.card_singleton, Nat.cast_one, inv_one]
  by_cases hs : s = u <;> by_cases ht : t = v <;> simp [hs, ht]

example : 1 - (0 : ℝ) ≤ (pointPair false false).eventMass {(false, false)} ∧
    (pointPair true true).eventMass {(false, false)} ≤ 0 := by
  constructor
  · have h1 : (pointPair false false).eventMass {(false, false)} = 1 :=
      FinDist.eventMass_eq_one_of_support _ fun p hp => by
        have := FinDist.mem_of_uniform_prob_ne_zero hp
        rw [Finset.mem_singleton] at this
        exact this
    rw [h1]
    norm_num
  · rw [FinDist.eventMass_eq_zero_of_support _ fun p hp => by
      have := FinDist.mem_of_uniform_prob_ne_zero hp
      rw [Finset.mem_singleton] at this
      rw [this]
      decide]

end CommunicationComplexityChecks
