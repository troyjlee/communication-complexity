import CommunicationComplexity.GreaterThan.Deterministic
import CommunicationComplexity.GreaterThan.Discrepancy
import CommunicationComplexity.GreaterThan.Protocol
import CommunicationComplexity.Randomized.Newman

/-!
# Greater-than: the unconditional theorems

Stage 5 of `GREATER_THAN_PLAN.md`. This file discharges the last target of
`GreaterThan/Interfaces.lean`, `GtPrivateCoinUpperBound`, and states the final forms of the
bounds. The other five targets are proved in their own files:

* `gtDetComplexity`, `gtCoverNumber` and `gtCertComplexity` (`GreaterThan/Deterministic.lean`);
* `gtPublicCoinLowerBound`, by the discrepancy bound `gt_discBound`
  (`GreaterThan/Discrepancy.lean`);
* `gtPublicCoinUpperBound`, by noisy binary search through `gt_hasPublicCoin_explicit`
  (`GreaterThan/Protocol.lean`).

## Main results

* `gt_hasPrivateCoin_explicit`: error `1/3` with private coins at cost
  `73 ⌈log₂ (n + 1)⌉ + 347`, by Newman's theorem (`hasPrivateCoin_newman`) applied to the
  public-coin protocol of error `1/4`, with `δ = 1/12` and `t = 1024 (n + 1)` seeds.
* `gtPrivateCoinUpperBound : GtPrivateCoinUpperBound`, with `K = 347`.
* `gt_privateCoin_lowerBound`: the pinned lower bound `(1 − 2ε)² n ≤ 4^{c+1}` for private coins.
* `gt_publicCoin_lowerBound_log`: for `0 < n` and `ε < 1/2`, a public-coin protocol of cost `c`
  and error `ε` has `c ≥ (log₂ n)/2 + log₂ (1 − 2ε) − 1`. Both restrictions are needed to take
  logarithms: at `ε = 1/2` a fair public coin answers with cost `0`, and `log₂ 0` is not used.
* `gt_publicCoin_theta`: **`Θ(log n)` at error `1/3`**. For `0 < n`, every public-coin protocol
  costs at least `(log₂ n)/2 − 1 − log₂ 3`, and one costs `72 ⌈log₂ (n + 1)⌉ + 337`, which is at
  most `72 log₂ n + 409`.
* `gt_separation`: for `0 < n`, `D(GT_n) = n + 1`, while public and private coins solve `GT_n`
  with error `1/3` in `O(log n)` bits; the private-coin cost is below `n + 1` once `n ≥ 2048`.
* `gtTargets`: the six targets of `GreaterThan/Interfaces.lean`, without hypotheses.

The plan estimated the private-coin cost as `145 (D + 3) + 10 + D ≤ 446 (D + 1)`, from the
pinned form `K (D + k + 1)` of the public-coin bound. The explicit public-coin cost
`72 D + 96 k + 145` gives `73 D + 347` instead, so `K = 347`.

No statement here assumes a target: every theorem is proved from the library alone.
-/

namespace CommunicationComplexity.GreaterThan

open CommunicationComplexity Real

/-! ### Private coins -/

/-- The hypothesis of Newman's theorem at `δ = 1/12` and `t = 1024 (n + 1)`:
`|X| |Y| = 4^n < (1 + 32/9)^n ≤ exp(32 n / 9) < exp(t δ² / 2) = exp(32 (n + 1) / 9)`. -/
theorem card_mul_card_lt_exp_newman (n : ℕ) :
    (Fintype.card (Fin (2 ^ n)) * Fintype.card (Fin (2 ^ n)) : ℝ) <
      exp ((1024 * (n + 1) : ℕ) * (1 / 12 : ℝ) ^ 2 / 2) := by
  have hc : (Fintype.card (Fin (2 ^ n)) * Fintype.card (Fin (2 ^ n)) : ℝ) = 4 ^ n := by
    simp only [Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  have he : ((1024 * (n + 1) : ℕ) : ℝ) * (1 / 12 : ℝ) ^ 2 / 2 = 32 / 9 * n + 32 / 9 := by
    push_cast
    ring
  rw [hc, he]
  calc (4 : ℝ) ^ n ≤ exp (32 / 9) ^ n :=
        pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (32 / 9 : ℝ)]) n
    _ = exp (32 / 9 * n) := by rw [← exp_nat_mul]; ring_nf
    _ < exp (32 / 9 * n + 32 / 9) := exp_lt_exp.2 (by linarith)

/-- Announcing one of `t = 1024 (n + 1)` seeds costs `⌈log₂ t⌉ ≤ 10 + ⌈log₂ (n + 1)⌉` bits. -/
theorem clog_newman_le (n : ℕ) : Nat.clog 2 (1024 * (n + 1)) ≤ 10 + Nat.clog 2 (n + 1) := by
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two, pow_add, show (2 : ℕ) ^ 10 = 1024 by norm_num]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog Nat.one_lt_two _)

/-- At error `1/3`, public coins solve `GT_n` with `72 ⌈log₂ (n + 1)⌉ + 337` bits: the protocol of
`gt_hasPublicCoin_explicit` at `k = 2` has error `1/4`. -/
theorem gt_hasPublicCoin_oneThird (n : ℕ) :
    HasPublicCoinProtocol (greaterThan n) (1 / 3) (72 * Nat.clog 2 (n + 1) + 337) :=
  (gt_hasPublicCoin_explicit n 2).mono (by norm_num) (by omega)

/-- **Private coins, explicit**: `GT_n` has a private-coin protocol with error `1/3` and cost
`73 ⌈log₂ (n + 1)⌉ + 347`. Newman's theorem turns the public-coin protocol of error `1/4` and cost
`72 ⌈log₂ (n + 1)⌉ + 337` into a private-coin protocol of error `1/4 + 1/12 = 1/3`, at the extra
cost `⌈log₂ (1024 (n + 1))⌉ ≤ 10 + ⌈log₂ (n + 1)⌉`. -/
theorem gt_hasPrivateCoin_explicit (n : ℕ) :
    HasPrivateCoinProtocol (greaterThan n) (1 / 3) (73 * Nat.clog 2 (n + 1) + 347) := by
  have h := (gt_hasPublicCoin_explicit n 2).hasPrivateCoin_newman (δ := 1 / 12)
    (t := 1024 * (n + 1)) (by positivity) (by norm_num) (by norm_num) (by positivity)
    (card_mul_card_lt_exp_newman n)
  refine h.mono (by norm_num) ?_
  have := clog_newman_le n
  omega

/-- **Private coins, upper bound** (the target `GtPrivateCoinUpperBound`): `O(log n)` at error
`1/3`, with `K = 347`. -/
theorem gtPrivateCoinUpperBound : GtPrivateCoinUpperBound :=
  ⟨347, fun n => (gt_hasPrivateCoin_explicit n).mono le_rfl (by omega)⟩

/-- **Private coins, lower bound**: a private-coin protocol for `GT_n` of cost `c` and error
`ε ≤ 1/2` satisfies `(1 − 2ε)² n ≤ 4^{c+1}`. Private coins are a special case of public coins. -/
theorem gt_privateCoin_lowerBound (n c : ℕ) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (h : HasPrivateCoinProtocol (greaterThan n) ε c) : (1 - 2 * ε) ^ 2 * n ≤ 4 ^ (c + 1) :=
  gtPublicCoinLowerBound n c ε hε h.hasPublicCoin

/-! ### The lower bound in logarithmic form -/

/-- Taking `log₂` of `a² n ≤ 4^{c+1}`, for `0 < n` and `0 < a`. -/
theorem logb_le_of_sq_mul_le {n c : ℕ} {a : ℝ} (hn : 0 < n) (ha : 0 < a)
    (h : a ^ 2 * n ≤ 4 ^ (c + 1)) : logb 2 n / 2 + logb 2 a - 1 ≤ c := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := logb_le_logb_of_le (b := 2) one_lt_two (by positivity) h
  have hlhs : logb 2 (a ^ 2 * n) = 2 * logb 2 a + logb 2 n := by
    rw [logb_mul (by positivity) hn'.ne', logb_pow]
    push_cast
    ring
  have hrhs : logb 2 ((4 : ℝ) ^ (c + 1)) = 2 * (c + 1) := by
    rw [show (4 : ℝ) ^ (c + 1) = 2 ^ (2 * (c + 1)) by rw [pow_mul]; norm_num, logb_pow,
      logb_self_eq_one one_lt_two]
    push_cast
    ring
  rw [hlhs, hrhs] at hl
  linarith

/-- **Public coins, lower bound in logarithmic form**: for `0 < n` and `ε < 1/2`, a public-coin
protocol for `GT_n` of cost `c` and error `ε` has `c ≥ (log₂ n)/2 + log₂ (1 − 2ε) − 1`.
Both restrictions are needed to take logarithms of `(1 − 2ε)² n ≤ 4^{c+1}`
(`gtPublicCoinLowerBound`): at `ε = 1/2` a fair public coin answers with cost `0`
(`CommunicationComplexityChecks/GreaterThanMain.lean`). -/
theorem gt_publicCoin_lowerBound_log {n c : ℕ} {ε : ℝ} (hn : 0 < n) (hε : ε < 1 / 2)
    (h : HasPublicCoinProtocol (greaterThan n) ε c) :
    logb 2 n / 2 + logb 2 (1 - 2 * ε) - 1 ≤ c :=
  logb_le_of_sq_mul_le hn (by linarith) (gtPublicCoinLowerBound n c ε hε.le h)

/-- The logarithmic lower bound for private coins. -/
theorem gt_privateCoin_lowerBound_log {n c : ℕ} {ε : ℝ} (hn : 0 < n) (hε : ε < 1 / 2)
    (h : HasPrivateCoinProtocol (greaterThan n) ε c) :
    logb 2 n / 2 + logb 2 (1 - 2 * ε) - 1 ≤ c :=
  gt_publicCoin_lowerBound_log hn hε h.hasPublicCoin

/-! ### `Θ(log n)` and the separation -/

/-- `⌈log₂ (n + 1)⌉ ≤ log₂ n + 1` for `0 < n`, through `⌈log₂ (n + 1)⌉ ≤ ⌊log₂ n⌋ + 1` and
`2^{⌊log₂ n⌋} ≤ n`. -/
theorem clog_succ_le_logb_add_one {n : ℕ} (hn : 0 < n) :
    (Nat.clog 2 (n + 1) : ℝ) ≤ logb 2 n + 1 := by
  have h1 : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 1 :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
  have h2 : (Nat.log 2 n : ℝ) ≤ logb 2 n := by
    rw [le_logb_iff_rpow_le one_lt_two (by exact_mod_cast hn), rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have h3 : (Nat.clog 2 (n + 1) : ℝ) ≤ Nat.log 2 n + 1 := by exact_mod_cast h1
  linarith

/-- **`Θ(log n)` at error `1/3`**: for `0 < n`, every public-coin protocol for `GT_n` with error
`1/3` costs at least `(log₂ n)/2 − 1 − log₂ 3`, and one costs `72 ⌈log₂ (n + 1)⌉ + 337`, which is
at most `72 log₂ n + 409`. -/
theorem gt_publicCoin_theta {n : ℕ} (hn : 0 < n) :
    (∀ c : ℕ, HasPublicCoinProtocol (greaterThan n) (1 / 3) c →
        logb 2 n / 2 - 1 - logb 2 3 ≤ c) ∧
      HasPublicCoinProtocol (greaterThan n) (1 / 3) (72 * Nat.clog 2 (n + 1) + 337) ∧
      ((72 * Nat.clog 2 (n + 1) + 337 : ℕ) : ℝ) ≤ 72 * logb 2 n + 409 := by
  refine ⟨fun c h => ?_, gt_hasPublicCoin_oneThird n, ?_⟩
  · have hl := gt_publicCoin_lowerBound_log hn (by norm_num) h
    have h3 : logb 2 (1 - 2 * (1 / 3 : ℝ)) = -logb 2 3 := by
      rw [show (1 - 2 * (1 / 3 : ℝ)) = 3⁻¹ by norm_num, logb_inv]
    linarith
  · have := clog_succ_le_logb_add_one hn
    push_cast
    linarith

/-- `73 (j + 1) + 347 ≤ 2^j` for `j ≥ 12`. -/
theorem privateCost_le_two_pow : ∀ j : ℕ, 12 ≤ j → 73 * (j + 1) + 347 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h12 : 2 ^ 12 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    omega

/-- The private-coin cost `73 ⌈log₂ (n + 1)⌉ + 347` is below the deterministic cost `n + 1` once
`n ≥ 2048`. With `m = ⌈log₂ (n + 1)⌉`: if `m ≤ 12`, then `73 m + 347 ≤ 1223 < n + 1`; otherwise
`73 m + 347 ≤ 2^{m−1} < n + 1`. -/
theorem privateCost_lt_succ {n : ℕ} (hn : 2048 ≤ n) : 73 * Nat.clog 2 (n + 1) + 347 < n + 1 := by
  have hlt : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 :=
    Nat.pow_pred_clog_lt_self Nat.one_lt_two (by omega)
  rcases le_or_gt (Nat.clog 2 (n + 1)) 12 with hm | hm
  · omega
  · have := privateCost_le_two_pow (Nat.clog 2 (n + 1) - 1) (by omega)
    have hs : Nat.clog 2 (n + 1) - 1 + 1 = Nat.clog 2 (n + 1) := by omega
    rw [hs] at this
    omega

/-- **The separation**: for `0 < n`, `D(GT_n) = n + 1`, while `GT_n` has a public-coin protocol
with error `1/3` and cost `72 ⌈log₂ (n + 1)⌉ + 337` and a private-coin protocol with error `1/3`
and cost `73 ⌈log₂ (n + 1)⌉ + 347`. The private-coin cost is below `n + 1` once `n ≥ 2048`, and
is exponentially smaller as `n` grows. -/
theorem gt_separation {n : ℕ} (hn : 0 < n) :
    detComplexity (greaterThan n) = n + 1 ∧
      HasPublicCoinProtocol (greaterThan n) (1 / 3) (72 * Nat.clog 2 (n + 1) + 337) ∧
      HasPrivateCoinProtocol (greaterThan n) (1 / 3) (73 * Nat.clog 2 (n + 1) + 347) ∧
      (2048 ≤ n → 73 * Nat.clog 2 (n + 1) + 347 < n + 1) :=
  ⟨gtDetComplexity n hn, gt_hasPublicCoin_oneThird n, gt_hasPrivateCoin_explicit n,
    privateCost_lt_succ⟩

/-! ### The targets -/

/-- Every target of `GreaterThan/Interfaces.lean`, without hypotheses. -/
theorem gtTargets :
    GtDetComplexity ∧ GtCoverNumber ∧ GtCertComplexity ∧ GtPublicCoinUpperBound ∧
      GtPublicCoinLowerBound ∧ GtPrivateCoinUpperBound :=
  ⟨gtDetComplexity, gtCoverNumber, gtCertComplexity, gtPublicCoinUpperBound,
    gtPublicCoinLowerBound, gtPrivateCoinUpperBound⟩

end CommunicationComplexity.GreaterThan
