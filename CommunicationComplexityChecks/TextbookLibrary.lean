import CommunicationComplexity

/-!
# Sanity checks for Milestone 7

These check the combiners used by amplification, and instantiate the rank, discrepancy, minimax,
Newman and Aho–Ullman–Yannakakis results on small standard cases. The last section checks the
deterministic bounds for disjointness and equality.
-/

namespace CommunicationComplexityChecks.TextbookLibrary

open CommunicationComplexity CommunicationComplexity.Examples

/-! ### Combiners -/

example : majority 1 ![true, false, true] = true := by decide
example : majority 1 ![false, false, true] = false := by decide
example : majority 0 ![true] = true := by decide
-- One-sided combiner for error on value `false`: answer `false` once some run says `false`.
example : anyEq false ![true, false, true] = false := by decide
example : anyEq false ![true, true] = true := by decide
-- With no runs the combiner answers `!b`, matching error `ε ^ 0 = 1` on value-`b` inputs.
example : anyEq false (Fin.elim0 : Fin 0 → Bool) = true := by decide

-- One-sided repetition stops as soon as a run answers `b`: here the first run already does, so
-- the second protocol is never started.
example (π : Protocol Bool Bool Bool) :
    firstEq true 2 ![Protocol.output true, π] = Protocol.output true := rfl

/-! ### Log-rank -/

-- The identity matrix of equality on 3 bits has rank 8.
example : (boolMatrix ℚ fun x y : Fin 3 → Bool => decide (x = y)).rank = 8 := by
  rw [boolMatrix_equality, Matrix.rank_one]
  simp

/-! ### Discrepancy: inner product -/

-- Inner product on 10 bits has no public-coin protocol of cost 2 and error 1/3:
-- `(1/3)^2 · 2^10 > 4^2`.
example : ¬ HasPublicCoinProtocol (innerProduct 10) (1 / 3) 2 := fun h => by
  have := innerProduct_publicCoin_lowerBound h (by norm_num)
  norm_num at this

/-! ### Minimax -/

-- Yao's principle in both directions, for equality on 2 bits.
example (ε : ℝ) (c : ℕ) :
    HasPublicCoinProtocol (equality 2) ε c ↔
      ∀ ν : FinDist ((Fin 2 → Bool) × (Fin 2 → Bool)),
        (∀ p, ν.prob p ≠ 0 → p ∈ (equality 2).domain) →
          HasDistributionalProtocol (equality 2) ν ε c :=
  hasPublicCoin_iff_forall_hasDistributional

/-! ### Aho–Ullman–Yannakakis -/

-- Trivial certificates of length `m` on both sides give `D(EQ_m) ≤ (m + 1)(m + 2)`.
example (m : ℕ) : HasProtocol (equality m) ((m + 1) * (m + 2)) :=
  hasProtocol_of_hasCertificates_false_true rfl
    (hasCertificates_of_card_le _ _ (by simp)) (hasCertificates_of_card_le _ _ (by simp))

/-! ### Disjointness and the deterministic fooling-set bound -/

-- `true` means disjoint.
example : (disjointness 3).value {0} {1, 2} = true := by decide
example : (disjointness 3).value {0, 1} {1} = false := by decide

-- No protocol of depth 3 solves disjointness on 3 elements, and depth 4 suffices.
example : ¬ HasProtocol (disjointness 3) 3 := fun h =>
  absurd (le_of_hasProtocol_disjointness (by decide) h) (by decide)
example : detComplexity (disjointness 3) = 4 := disjointness_detComplexity (by decide)

-- For `n = 0` the problem is constant.
example : detComplexity (disjointness 0) = 0 := disjointness_zero_detComplexity

-- The certificate complexities differ exponentially: `N₁ = 8`, `N₀ = 3` on 8 elements.
example : certComplexity (disjointness 8) true = 8 := disjointness_certComplexity 8
example : certComplexity (disjointness 8) false = 3 := by
  rw [disjointness_certComplexity_false]
  decide

-- Equality on one bit needs two bits of communication.
example : detComplexity (equality 1) = 2 := equality_detComplexity (by decide)

end CommunicationComplexityChecks.TextbookLibrary
