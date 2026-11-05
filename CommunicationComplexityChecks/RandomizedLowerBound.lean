import CommunicationComplexity

/-!
# Sanity checks for the conditional randomized connectivity bounds

These examples test `GraphConnectivity/RandomizedLowerBound.lean`, whose results are conditional
on `Lemma52`:

* the chain `Lemma52 → BConnSmallErrorLowerBound → BConnRandomizedLowerBound →
  ConnRandomizedLowerBound` composes, and gives the private-coin forms;
* the corruption witness is available for every `n ≥ 1` and `δ ≥ 0` from `Lemma52`;
* the solved recurrence `connRecBound_le` at `n = 2`, `K = 0` gives `S'_2 ≤ 16/5`, consistent
  with the exact value `S'_2 = 16/9`;
* the small-error threshold `2 ^ ⌈(12K + 26)²⌉₊` is `2 ^ 12100` for the plan's `K = 7`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.GraphConnectivity Equiv

/-! ### The conditional chain -/

example (h : Lemma52) : BConnSmallErrorLowerBound := bconnSmallErrorLowerBound_of h

example (h : Lemma52) : BConnRandomizedLowerBound :=
  bconnRandomizedLowerBound_of (bconnSmallErrorLowerBound_of h)

example (h : Lemma52) : ConnRandomizedLowerBound :=
  connRandomizedLowerBound_of (bconnRandomizedLowerBound_of (bconnSmallErrorLowerBound_of h))

example (h : Lemma52) :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
      HasPrivateCoinProtocol (Conn (Fin N)) ε c → a * N * Real.logb 2 (min ε⁻¹ N) ≤ c :=
  conn_privateCoin_lowerBound_of
    (connRandomizedLowerBound_of (bconnRandomizedLowerBound_of (bconnSmallErrorLowerBound_of h)))

example (h : Lemma52) :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
      HasPrivateCoinProtocol (BConn n) ε c → a * n * Real.logb 2 (min ε⁻¹ n) ≤ c :=
  bconn_privateCoin_lowerBound_of (bconnRandomizedLowerBound_of (bconnSmallErrorLowerBound_of h))

/-! ### The corruption witness -/

example (h : Lemma52) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
    CorruptionBound (BConn n) (FinDist.uniform Finset.univ Finset.univ_nonempty) true δ
      ((2 : ℝ) ^ connRecBound K δ n / ((n.factorial : ℝ) * n.factorial)) := by
  obtain ⟨K, hK0, hK⟩ := h
  exact ⟨K, hK0, fun n hn δ hδ => corruptionBound_bconn_of hK hn hδ⟩

/-! ### The solved recurrence at a small `n` -/

/-- With `K = 0` and `n = 2`, `connRecBound_le` gives `S'_2 ≤ (4/5) · 2 · 2 log₂ 2 = 16/5`. -/
example (δ : ℝ) (hδ : 0 ≤ δ) : connRecBound 0 δ 2 ≤ 16 / 5 := by
  have h := connRecBound_le (K := 0) le_rfl hδ (n := 2) (by norm_num)
  norm_num [Real.logb_self_eq_one] at h
  linarith

/-- The exact value `S'_2 = 16/9` (with `K = 0`) is indeed below the bound `16/5`. -/
example (δ : ℝ) : connRecBound 0 δ 2 = 16 / 9 ∧ (16 / 9 : ℝ) ≤ 16 / 5 := by
  refine ⟨?_, by norm_num⟩
  rw [connRecBound_add_two, connRecBound_one]
  norm_num

/-! ### The explicit small-error threshold -/

/-- For the plan's constant `K = 7`, the threshold exponent `⌈(12K + 26)²⌉₊` is `12100`. -/
example : ⌈(12 * (7 : ℝ) + 26) ^ 2⌉₊ = 12100 := by
  rw [show (12 * (7 : ℝ) + 26) ^ 2 = ((12100 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

end CommunicationComplexityChecks
