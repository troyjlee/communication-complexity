import CommunicationComplexity

/-!
# Sanity checks for the unconditional randomized connectivity theorems

* The final theorems inhabit exactly the pinned target statements.
* Theorem 5.1 at polynomially small error gives the `Ω(n log n)` bound for `BConn n`.
* At constant error the bound is `Ω(n)`, the `log₂ (1/ε)` factor being a positive constant.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.GraphConnectivity

example : BConnRandomizedLowerBound := bconnRandomizedLowerBound
example : ConnRandomizedLowerBound := connRandomizedLowerBound
example : BConnSmallErrorLowerBound := bconnSmallErrorLowerBound
example : Lemma52 ∧ Lemma53 ∧ Lemma46Weighted ∧ ShrinkFiberBound :=
  ⟨lemma52, lemma53, lemma46Weighted, shrinkFiberBound⟩

/-- Theorem 5.1 at error `1/n`: cost `Ω(n log n)` for `BConn n`. -/
theorem bconn_publicCoin_lowerBound_inv :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ c : ℕ,
      HasPublicCoinProtocol (BConn n) (1 / n) c → a * n * Real.logb 2 n ≤ c := by
  obtain ⟨a, ha, n₀, h⟩ := bconnRandomizedLowerBound
  refine ⟨a, ha, max n₀ 4, fun n hn c hc => ?_⟩
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hpos : (0 : ℝ) < n := by linarith
  have hε : (1 : ℝ) / n < 1 / 3 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith
  have key := h n (le_of_max_le_left hn) (1 / n) (by positivity) hε c hc
  rwa [one_div, inv_inv, min_self] at key

/-- At error `1/4`, the bound is linear: `a · n · log₂ 4 = 2 a n` once `n ≥ 4`. -/
example : ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ c : ℕ,
    HasPublicCoinProtocol (BConn n) (1 / 4) c → 2 * a * n ≤ c := by
  obtain ⟨a, ha, n₀, h⟩ := bconnRandomizedLowerBound
  refine ⟨a, ha, max n₀ 4, fun n hn c hc => ?_⟩
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have key := h n (le_of_max_le_left hn) (1 / 4) (by norm_num) (by norm_num) c hc
  have hmin : min ((1 : ℝ) / 4)⁻¹ n = 4 := by
    rw [show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num]
    exact min_eq_left hn4
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [hmin, h4] at key
  linarith

end CommunicationComplexityChecks
