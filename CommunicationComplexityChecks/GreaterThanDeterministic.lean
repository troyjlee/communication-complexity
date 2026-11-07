import CommunicationComplexity

/-!
# Sanity checks for the deterministic and nondeterministic complexity of greater-than

These examples test `GreaterThan/Deterministic.lean`:

* `D(GT_n) = n + 1` at `n = 1, 3`, and `D(GT_0) = 0`, so the hypothesis `0 < n` of
  `GtDetComplexity` is needed; the hypothesis is satisfiable;
* `C₀(GT_n) = 2 ^ n` and `C₁(GT_n) = 2 ^ n - 1` at `n = 0, 1, 2`;
* `N₀(GT_n) = n` at `n = 0, 1`, and `N₁(GT_n) = ⌈log₂ (2 ^ n - 1)⌉`: `0` at `n = 0, 1` and `n` at
  `n = 2, 3`, so the restriction `2 ≤ n` in `GtCertComplexity` is exactly right;
* the fooling sets have the claimed sizes at `n = 2`;
* `D(GT_n) = D(EQ_n)` for `n ≥ 1`: deterministically greater-than is no easier than equality.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.GreaterThan

/-! ### Deterministic complexity -/

example : detComplexity (greaterThan 3) = 4 := gtDetComplexity 3 (by norm_num)
example : detComplexity (greaterThan 1) = 2 := gtDetComplexity 1 (by norm_num)

/-- At `n = 0` the problem is constant, so `0 < n` is needed in `GtDetComplexity`. -/
example : detComplexity (greaterThan 0) = 0 := Det.detComplexity_zero
example : detComplexity (greaterThan 0) ≠ 0 + 1 := by rw [Det.detComplexity_zero]; decide

/-- For `n ≥ 1`, greater-than and equality have the same deterministic complexity. -/
example (n : ℕ) (hn : 0 < n) :
    detComplexity (greaterThan n) = detComplexity (Examples.equality n) := by
  rw [gtDetComplexity n hn, Examples.equality_detComplexity hn]

/-! ### Cover numbers -/

example : coverNumber (greaterThan 2) true = 3 := (gtCoverNumber 2).2
example : coverNumber (greaterThan 2) false = 4 := (gtCoverNumber 2).1
example : coverNumber (greaterThan 1) true = 1 := (gtCoverNumber 1).2
example : coverNumber (greaterThan 0) true = 0 := (gtCoverNumber 0).2
example : coverNumber (greaterThan 0) false = 1 := (gtCoverNumber 0).1

/-! ### Certificate complexity -/

example : certComplexity (greaterThan 0) false = 0 := (gtCertComplexity 0).1
example : certComplexity (greaterThan 1) false = 1 := (gtCertComplexity 1).1
example : certComplexity (greaterThan 2) true = 2 := (gtCertComplexity 2).2 le_rfl
example : certComplexity (greaterThan 3) true = 3 := (gtCertComplexity 3).2 (by norm_num)

/-- At `n = 1` the formula `N₁ = ⌈log₂ (2 ^ n - 1)⌉` gives `0`, not `1`. -/
example : certComplexity (greaterThan 1) true = 0 := by
  rw [Det.certComplexity_true]
  simp

example : certComplexity (greaterThan 0) true = 0 := by
  rw [Det.certComplexity_true]
  simp

/-! ### Fooling sets -/

example : (Det.diagonal 2).card = 4 := Det.card_diagonal 2
example : (Det.succPairs 2).card = 3 := Det.card_succPairs 2
example : ((2 : Fin (2 ^ 2)), (1 : Fin (2 ^ 2))) ∈ Det.succPairs 2 :=
  Det.mem_succPairs.2 rfl
example : IsFoolingSet (greaterThan 3) true (Det.succPairs 3) := Det.isFoolingSet_succPairs 3

end CommunicationComplexityChecks
