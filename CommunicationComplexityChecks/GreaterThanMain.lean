import CommunicationComplexity

/-!
# Sanity checks for the final greater-than theorems

These examples test `GreaterThan/Main.lean` (Stage 5 of `GREATER_THAN_PLAN.md`):

* `gtTargets` supplies each of the six pinned targets;
* the private-coin protocol at small `n`: cost `347` at `n = 0` and `420` at `n = 1`;
* the logarithmic lower bound is not vacuous: a zero-error public-coin protocol for `GT_16` costs at
  least one bit, and at error `1/3` a protocol for `GT_{2^20}` costs at least `8` bits;
* the restriction `ε < 1/2` of the logarithmic form is needed: at `ε = 1/2` a fair public coin
  answers `GT_16` with cost `0`, while the logarithmic inequality would demand `1 ≤ 0`
  (the Stage 1 MINOR finding F1);
* the upper bound of `gt_publicCoin_theta` is attained at `n = 1`;
* the cutoff `n ≥ 2048` of `gt_separation` is needed up to a factor of two: at `n = 1100` the
  private-coin cost `73 ⌈log₂ 1101⌉ + 347 = 1150` exceeds `n + 1`;
* the private-coin lower bound at error `1/3` reads `n ≤ 9 · 4^(c+1)`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.GreaterThan Real

/-! ### The targets -/

example : GtDetComplexity := gtTargets.1
example : GtCoverNumber := gtTargets.2.1
example : GtCertComplexity := gtTargets.2.2.1
example : GtPublicCoinUpperBound := gtTargets.2.2.2.1
example : GtPublicCoinLowerBound := gtTargets.2.2.2.2.1
example : GtPrivateCoinUpperBound := gtTargets.2.2.2.2.2

/-! ### Private coins at small `n` -/

example : HasPrivateCoinProtocol (greaterThan 0) (1 / 3) 347 := by
  simpa using gt_hasPrivateCoin_explicit 0

example : HasPrivateCoinProtocol (greaterThan 1) (1 / 3) 420 := by
  have h : Nat.clog 2 (1 + 1) = 1 := Nat.clog_pow 2 1 Nat.one_lt_two
  simpa [h] using gt_hasPrivateCoin_explicit 1

/-- The private-coin lower bound at error `1/3` reads `n ≤ 9 · 4^(c+1)`. -/
example (n c : ℕ) (h : HasPrivateCoinProtocol (greaterThan n) (1 / 3) c) :
    (n : ℝ) ≤ 9 * 4 ^ (c + 1) := by
  have := gt_privateCoin_lowerBound n c (1 / 3) (by norm_num) h
  norm_num at this
  linarith

/-! ### The logarithmic lower bound -/

theorem logb_two_pow (k : ℕ) : logb 2 ((2 : ℝ) ^ k) = k := by
  rw [logb_pow, logb_self_eq_one one_lt_two, mul_one]

/-- A zero-error public-coin protocol for `GT_16` costs at least one bit. -/
example (c : ℕ) (h : HasPublicCoinProtocol (greaterThan 16) 0 c) : 1 ≤ c := by
  have hl := gt_publicCoin_lowerBound_log (by norm_num) (by norm_num) h
  have h16 : logb 2 ((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, logb_two_pow]
    norm_num
  rw [h16] at hl
  norm_num at hl
  exact_mod_cast hl

/-- At error `1/3`, a public-coin protocol for `GT_{2^20}` costs at least `8` bits:
`c ≥ 20/2 − 1 − log₂ 3 > 7`. -/
example (c : ℕ) (h : HasPublicCoinProtocol (greaterThan (2 ^ 20)) (1 / 3) c) : 8 ≤ c := by
  have hl := (gt_publicCoin_theta (by positivity)).1 c h
  have h20 : logb 2 (((2 ^ 20 : ℕ) : ℕ) : ℝ) = 20 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_pow]
    norm_num
  have h3 : logb 2 3 < 2 := by
    rw [logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
    norm_num
  rw [h20] at hl
  have : (7 : ℝ) < c := by linarith
  exact_mod_cast this

/-- A fair public coin has error `1/2` at cost `0`, for any problem. -/
theorem fair_hasPublicCoin {X Y : Type*} (P : Problem X Y) : HasPublicCoinProtocol P (1 / 2) 0 := by
  refine ⟨2, FinDist.unif (Fin 2), fun r => Protocol.output (decide (r = 1)), fun _ _ => le_rfl, ?_⟩
  intro x y _
  cases hv : P.value x y <;>
    norm_num [errProb, Fin.sum_univ_two, FinDist.unif_prob, Protocol.run, wrong, hv]

/-- So the logarithmic form fails at `ε = 1/2`: the hypothesis `ε < 1/2` of
`gt_publicCoin_lowerBound_log` is needed (the squared target allows `ε = 1/2`). -/
example : ¬ ∀ (c : ℕ) (ε : ℝ), HasPublicCoinProtocol (greaterThan 16) ε c →
    logb 2 ((16 : ℕ) : ℝ) / 2 + logb 2 (1 - 2 * ε) - 1 ≤ c := by
  intro h
  have hl := h 0 (1 / 2) (fair_hasPublicCoin _)
  have h16 : logb 2 ((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, logb_two_pow]
    norm_num
  rw [h16] at hl
  norm_num at hl

/-! ### The upper bounds and the separation -/

/-- At `n = 1` the upper bound `72 ⌈log₂ (n + 1)⌉ + 337 ≤ 72 log₂ n + 409` of
`gt_publicCoin_theta` is an equality. -/
example : ((72 * Nat.clog 2 (1 + 1) + 337 : ℕ) : ℝ) = 72 * logb 2 ((1 : ℕ) : ℝ) + 409 := by
  rw [Nat.clog_pow 2 1 Nat.one_lt_two]
  norm_num

/-- The separation at `n = 2048`: the private-coin cost `73 · 12 + 347 = 1223` is below
`D(GT_2048) = 2049`. -/
example : detComplexity (greaterThan 2048) = 2049 ∧
    HasPrivateCoinProtocol (greaterThan 2048) (1 / 3) (73 * Nat.clog 2 2049 + 347) ∧
    73 * Nat.clog 2 2049 + 347 < 2049 := by
  obtain ⟨hd, -, hp, hlt⟩ := gt_separation (n := 2048) (by norm_num)
  exact ⟨hd, hp, hlt le_rfl⟩

/-- The cutoff is needed: at `n = 1100`, `⌈log₂ 1101⌉ ≥ 11`, so the private-coin cost
`73 ⌈log₂ 1101⌉ + 347 ≥ 1150` exceeds `n + 1 = 1101`. -/
example : ¬ 73 * Nat.clog 2 (1100 + 1) + 347 < 1100 + 1 := by
  have h : 10 < Nat.clog 2 (1100 + 1) := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 (by norm_num)
  omega

end CommunicationComplexityChecks
