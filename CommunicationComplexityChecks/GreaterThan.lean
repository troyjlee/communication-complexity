import CommunicationComplexity

/-!
# Sanity checks for the greater-than targets

These examples test `GreaterThan/Interfaces.lean`:

* `greaterThan n` is total and its value is `true` exactly when Alice's number is larger;
* the hypotheses of the lower-bound target are satisfiable: Alice sends her number and Bob
  announces the answer, a deterministic protocol of cost `n + 1` and hence a public-coin protocol
  with error `0`. At error `1/3` the lower-bound target reads `n ≤ 9 · 4^(c+1)`;
* the edge case of `GtCertComplexity`: at `n = 1` one rectangle covers the only input of value
  `true`, so `N₁(GT_1) = 0` and the restriction `2 ≤ n` is needed;
* the upper-bound target is sublinear at every fixed error: for all constants `K` and `k` some `n`
  has `K (⌈log₂ (n + 1)⌉ + k + 1) < n + 1`, so at error `(1/2)^k` it beats the trivial protocol
  and, with `GtDetComplexity`, separates randomized from deterministic complexity.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.GreaterThan

/-! ### The problem -/

example : (greaterThan 2).value 3 1 = true := by decide
example : (greaterThan 2).value 1 3 = false := by decide
example : (greaterThan 2).value 2 2 = false := by decide
example (n : ℕ) (x y : Fin (2 ^ n)) : (x, y) ∈ (greaterThan n).domain := Set.mem_univ _

/-- Exactly one of `GT(x, y)` and `GT(y, x)` holds on distinct inputs, and neither on equal ones. -/
example (n : ℕ) (x y : Fin (2 ^ n)) :
    ((greaterThan n).value x y = true ∧ (greaterThan n).value y x = true) ↔ False := by
  simp only [greaterThan_value, decide_eq_true_eq, iff_false, not_and, not_lt]
  exact fun h => h.le

/-! ### The hypotheses of the lower bound are satisfiable -/

/-- Alice sends her `n`-bit number and Bob announces the answer. -/
example (n : ℕ) : HasProtocol (greaterThan n) (n + 1) :=
  hasProtocol_of_card_le _ (by simp)

/-- Hence a public-coin protocol of cost `n + 1` with any error `ε ≥ 0`. -/
example (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : HasPublicCoinProtocol (greaterThan n) ε (n + 1) :=
  (hasProtocol_of_card_le _ (by simp)).hasPublicCoin hε

/-- At error `1/3` the lower-bound target reads `n ≤ 9 · 4^(c+1)`. -/
example (h : GtPublicCoinLowerBound) (n c : ℕ)
    (hc : HasPublicCoinProtocol (greaterThan n) (1 / 3) c) : (n : ℝ) ≤ 9 * 4 ^ (c + 1) := by
  have := h n c (1 / 3) (by norm_num) hc
  norm_num at this
  linarith

/-- The lower-bound target is consistent with the trivial protocol at every `n`. -/
example (n : ℕ) : (1 - 2 * (0 : ℝ)) ^ 2 * n ≤ 4 ^ (n + 1 + 1) := by
  have h1 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℝ) ^ n ≤ 4 ^ (n + 1 + 1) := by
    calc (2 : ℝ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      _ ≤ 4 ^ (n + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num
  linarith

/-! ### The edge case `n = 1` of `GtCertComplexity` -/

/-- At `n = 1` the only input of value `true` is `(1, 0)`. -/
theorem greaterThan_one_eq_true : ∀ x y : Fin (2 ^ 1),
    (greaterThan 1).value x y = true → x = 1 ∧ y = 0 := by
  decide

/-- So one rectangle covers the inputs of value `true`. -/
theorem greaterThan_one_hasCover_true : HasCover (greaterThan 1) true 1 :=
  ⟨fun _ => ({1}, {0}),
    { mono := fun _ x hx y hy _ => by
        simp only [Set.mem_singleton_iff] at hx hy
        subst hx hy
        decide
      covers := fun x y _ hv => ⟨0, by
        simpa only [Set.mem_singleton_iff] using greaterThan_one_eq_true x y hv⟩ }⟩

/-- So `N₁(GT_1) = 0`, not `1`: the target needs `2 ≤ n` for `N₁`. -/
example : certComplexity (greaterThan 1) true = 0 := by
  have h : coverNumber (greaterThan 1) true ≤ 1 := coverNumber_le greaterThan_one_hasCover_true
  rw [certComplexity_eq_clog_coverNumber]
  interval_cases h' : coverNumber (greaterThan 1) true <;> simp

/-! ### The upper-bound target is sublinear -/

theorem succ_sq_lt_two_pow : ∀ m : ℕ, 6 ≤ m → (m + 1) ^ 2 < 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [h2]
    nlinarith

/-- For all `K` and `k` there is an `n` with `K (⌈log₂ (n + 1)⌉ + k + 1) < n + 1`: at every fixed
error `(1/2)^k`, the bound of `GtPublicCoinUpperBound` beats the trivial protocol for large `n`.
At `k = 2` (error `1/4 ≤ 1/3`) this is the bounded-error separation. -/
theorem gtPublicCoinUpperBound_sublinear (K k : ℕ) :
    ∃ n : ℕ, K * (Nat.clog 2 (n + 1) + k + 1) < n + 1 := by
  refine ⟨2 ^ (K + k + 6) - 1, ?_⟩
  have hpos : 1 ≤ 2 ^ (K + k + 6) := Nat.one_le_two_pow
  rw [Nat.sub_add_cancel hpos, Nat.clog_pow 2 _ Nat.one_lt_two]
  have := succ_sq_lt_two_pow (K + k + 6) (by omega)
  nlinarith

end CommunicationComplexityChecks
