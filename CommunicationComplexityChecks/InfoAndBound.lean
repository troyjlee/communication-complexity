import CommunicationComplexityChecks.Information

/-!
# Sanity checks for the AND estimate

These examples test `Information/AndBound.lean`:

* `andInfoBound` applies to the factored family of point masses at `(u, v)` with the event
  `{(0, 0)}` at `ε = 0`, and gives the bound `1/16`;
* the Hellinger form `andHellingerSq_bound` gives `1/4` on the same family.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity

/-- The point masses at `(u, v)` form a factored family. -/
theorem andBound_pointPair_factored :
    ∃ a b : Bool → Bool × Bool → ℝ, (∀ u τ, 0 ≤ a u τ) ∧ (∀ v τ, 0 ≤ b v τ) ∧
      ∀ u v τ, (pointPair u v).prob τ = a u τ * b v τ := by
  refine ⟨fun u τ => if τ.1 = u then 1 else 0, fun v τ => if τ.2 = v then 1 else 0,
    fun u τ => by dsimp only; split_ifs <;> norm_num,
    fun v τ => by dsimp only; split_ifs <;> norm_num,
    fun u v τ => ?_⟩
  obtain ⟨s, t⟩ := τ
  simp only [pointPair, FinDist.uniform_prob, Finset.mem_singleton, Prod.mk.injEq,
    Finset.card_singleton, Nat.cast_one, inv_one]
  by_cases hs : s = u <;> by_cases ht : t = v <;> simp [hs, ht]

/-- The event `{(0, 0)}` separates `pointPair 0 0` from `pointPair 1 1` with error `0`. -/
theorem andBound_pointPair_event :
    ∃ S : Set (Bool × Bool), 1 - (0 : ℝ) ≤ (pointPair false false).eventMass S ∧
      (pointPair true true).eventMass S ≤ 0 := by
  refine ⟨{(false, false)}, ?_, ?_⟩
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

/-- `andInfoBound` on the point masses at `ε = 0`: the average information is at least
`1/16`. -/
example : (1 : ℝ) / 16 ≤
    (FinDist.mutualInfo (FinDist.bitMix (pointPair false false) (pointPair false true))
        Prod.fst Prod.snd +
      FinDist.mutualInfo (FinDist.bitMix (pointPair false false) (pointPair true false))
        Prod.fst Prod.snd) / 2 := by
  have h := andInfoBound pointPair 0 andBound_pointPair_factored (by norm_num)
    andBound_pointPair_event
  norm_num at h ⊢
  linarith

/-- The Hellinger form on the point masses at `ε = 0` gives `1/4`. -/
example : (1 : ℝ) / 4 ≤
    FinDist.hellingerSq (pointPair false false) (pointPair false true) +
      FinDist.hellingerSq (pointPair false false) (pointPair true false) := by
  have h := andHellingerSq_bound pointPair 0 andBound_pointPair_factored (by norm_num)
    andBound_pointPair_event
  norm_num at h ⊢
  linarith

end CommunicationComplexityChecks
