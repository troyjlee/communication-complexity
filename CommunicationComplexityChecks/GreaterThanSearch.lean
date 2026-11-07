import CommunicationComplexity.GreaterThan.Protocol
import CommunicationComplexity.Probability.Uniform

/-!
# Sanity checks for the noisy binary search protocol for greater-than

These examples test Stage 4 of `GREATER_THAN_PLAN.md` (`Probability/BadSteps.lean`,
`GreaterThan/PrefixTest.lean`, `GreaterThan/NoisySearch.lean`, `GreaterThan/Protocol.lean`):

* `gt_hasPublicCoin_explicit` at concrete parameters: error `1/4 ≤ 1/3` with `k = 2`; the edge
  cases `n = 0` (where `D = 0` and the root is a leaf) and `n = 1`; and at `n = 2^20 - 1` the cost
  `1777` is far below the `n + 1 = 2^20` bits of the trivial protocol;
* `gtPublicCoinUpperBound` gives the target at error `1/3` with `145 (D + 3)` bits;
* the tail bound on a toy process (fair coins, every head is bad), whose hypothesis holds with
  `p = 1/2`;
* the first differing bit and the value from it on concrete numbers, and the one-sided test
  (always `true` on agreeing inputs, error at most `1/128` with `t = 7`);
* the deterministic walk on tiny instances by `decide`: with correct answers it walks down to the
  target leaf in `D` steps and then raises the counter; with all-wrong answers at the root it stays
  put; the potential starts at `D`;
* the parameters of the protocol satisfy the hypotheses of `wrong_gtProtocol_le` and of
  `runSteps_root_eq_target`.
-/

namespace CommunicationComplexityChecks.GreaterThanSearch

open CommunicationComplexity CommunicationComplexity.GreaterThan
open CommunicationComplexity.GreaterThan.Search

/-! ### The explicit bound at concrete parameters -/

/-- Error `1/4 ≤ 1/3` with `k = 2`. -/
example (n : ℕ) :
    HasPublicCoinProtocol (greaterThan n) (1 / 3) (72 * Nat.clog 2 (n + 1) + 96 * 2 + 145) :=
  (gt_hasPublicCoin_explicit n 2).mono (by norm_num) le_rfl

/-- `n = 0`: the tree has depth `D = 0`, and the cost is `96 k + 145`. -/
example (k : ℕ) : HasPublicCoinProtocol (greaterThan 0) ((1 / 2) ^ k) (96 * k + 145) := by
  have h := gt_hasPublicCoin_explicit 0 k
  rwa [show Nat.clog 2 (0 + 1) = 0 by simp, Nat.mul_zero, Nat.zero_add] at h

/-- `n = 1`: the tree has depth `D = 1`. -/
example (k : ℕ) : HasPublicCoinProtocol (greaterThan 1) ((1 / 2) ^ k) (96 * k + 217) := by
  have h := gt_hasPublicCoin_explicit 1 k
  have hD : Nat.clog 2 (1 + 1) = 1 := by
    rw [show 1 + 1 = 2 ^ 1 by rfl, Nat.clog_pow 2 1 one_lt_two]
  rw [hD] at h
  exact h.mono le_rfl (by omega)

/-- At `n = 2^20 - 1` the depth is `D = 20`. -/
theorem clog_two_pow_twenty : Nat.clog 2 (2 ^ 20 - 1 + 1) = 20 := by
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.clog_pow 2 20 one_lt_two]

/-- At `n = 2^20 - 1` and error `1/4`, `1777` bits suffice, far below the `2^20` bits of the
trivial protocol. -/
example : HasPublicCoinProtocol (greaterThan (2 ^ 20 - 1)) (1 / 4) 1777 := by
  have h := gt_hasPublicCoin_explicit (2 ^ 20 - 1) 2
  rw [clog_two_pow_twenty] at h
  exact h.mono (by norm_num) (by norm_num)

example : 1777 < 2 ^ 20 - 1 + 1 := by norm_num

/-- The target with `K = 145`, at error `1/3`. -/
example (n : ℕ) :
    HasPublicCoinProtocol (greaterThan n) (1 / 3) (145 * (Nat.clog 2 (n + 1) + 2 + 1)) := by
  obtain ⟨K, hK⟩ := gtPublicCoinUpperBound
  have := gt_hasPublicCoin_explicit n 2
  exact this.mono (by norm_num) (by omega)

/-! ### The tail bound on a toy process -/

/-- Fair coins; every head is a bad step. A fresh coin is bad with probability `1/2`. -/
theorem toy_hp : ∀ _s : Unit, ∑ ω, (FinDist.unif Bool).prob ω * (if ω = true then 1 else 0) ≤
    (1 / 2 : ℝ) := by
  intro _
  simp [FinDist.unif_prob]

/-- Hence at least `k` heads among `T` coins have probability at most `(3/2)^T / 2^k`. -/
example (T k : ℕ) :
    ∑ ω, ((FinDist.unif Bool).pi T).prob ω *
        (if k ≤ FinDist.badCount (fun s (_ : Bool) => s) (fun (_ : Unit) ω => ω = true) T () ω
          then 1 else 0) ≤ (1 + 1 / 2 : ℝ) ^ T / 2 ^ k :=
  FinDist.sum_pi_badCount_ge_le _ _ _ toy_hp T () k

/-- The bad count of the toy process counts the heads. -/
example : FinDist.badCount (fun s (_ : Bool) => s) (fun (_ : Unit) ω => ω = true) 3 ()
    ![true, false, true] = 2 := by decide

/-! ### The first differing bit and the prefix tests -/

/-- `5 = 101₂` and `3 = 011₂` first differ at bit `2`, so `j* = 3`. -/
theorem jstar_five_three : jstar (n := 3) 5 3 = 3 :=
  le_antisymm (agree_iff_jstar_le.1 (by decide))
    (not_lt.1 fun h => absurd (agree_iff_jstar_le.2 (Nat.lt_succ_iff.1 h)) (by decide))

/-- The value is read off bit `j* - 1 = 2` of `x = 5`. -/
example : leafAnswer (jstar (5 : Fin (2 ^ 3)) 3) (5 : Fin (2 ^ 3)) = true := by
  rw [leafAnswer_jstar]
  decide

/-- Equal inputs have `j* = 0`. -/
example (n : ℕ) (x : Fin (2 ^ n)) : jstar x x = 0 :=
  Nat.le_zero.1 (agree_iff_jstar_le.1 rfl)

/-- The top bits from `j` on agree exactly when the numbers agree above `j`. -/
example : topBits (n := 3) 2 5 = topBits 2 4 := topBits_eq_iff.2 (by decide)
example : topBits (n := 3) 1 5 ≠ topBits 1 3 := fun h => absurd (topBits_eq_iff.1 h) (by decide)

/-- On agreeing inputs the test always answers `true`. -/
example (s : Fin 7 → Fin 3 → Bool) : testAnswer 7 2 s (5 : Fin (2 ^ 3)) 4 = true :=
  testAnswer_of_agree s (by decide)

/-- With `t = 7` the test errs with probability at most `1/128`. -/
example (n j : ℕ) (x y : Fin (2 ^ n)) :
    ∑ s, (testDist n 7).prob s *
      (if testAnswer 7 j s x y = decide (agree x y j) then 0 else 1) ≤ (1 / 128 : ℝ) := by
  have := sum_testDist_wrong_le 7 j x y
  norm_num at this ⊢
  exact this

/-- A step errs with probability at most `3/128 ≤ 1/32`. -/
example (n D : ℕ) (x y : Fin (2 ^ n)) (σ : State) :
    ∑ ω₀, (stepDist n 7).prob ω₀ *
      (if IsBad D (jstar x y) (answers D 7 x y) σ ω₀ then 1 else 0) ≤ (1 / 32 : ℝ) :=
  (sum_stepDist_isBad_le D 7 x y σ).trans (by norm_num)

/-! ### The deterministic walk on tiny instances -/

/-- The correct answers, ignoring the seed. -/
def goodAns (D j : ℕ) : State → Unit → Fin 3 → Bool :=
  fun σ _ => truth D j σ

/-- `D = 2`, target `j = 3`: correct answers walk down to the leaf `3` in two steps. -/
example : FinDist.runSteps (walkStep 2 (goodAns 2 3)) 2 root (fun _ => ()) = ⟨2, 3, 0⟩ := by
  decide

/-- One more correct step raises the counter, and the walk accepts. -/
example : FinDist.runSteps (walkStep 2 (goodAns 2 3)) 3 root (fun _ => ()) = ⟨2, 3, 1⟩ := by
  decide

example : Accepts 2 (FinDist.runSteps (walkStep 2 (goodAns 2 3)) 3 root (fun _ => ())) := by
  decide

/-- `D = 3`, target `j = 5`. -/
example : FinDist.runSteps (walkStep 3 (goodAns 3 5)) 5 root (fun _ => ()) = ⟨3, 5, 2⟩ := by
  decide

/-- `D = 0` (`n = 0`): the root is the leaf `0`, and correct answers raise its counter. -/
example : FinDist.runSteps (walkStep 0 (goodAns 0 0)) 2 root (fun _ => ()) = ⟨0, 0, 2⟩ := by
  decide

/-- All-wrong answers make the root inconsistent, and the root stays put. -/
example : step 2 root (fun _ => false) = root := by decide

/-- A wrong turn followed by correct answers: the walk backtracks to the path. -/
example : step 2 (step 2 root ![true, false, true]) (truth 2 3 (step 2 root ![true, false, true]))
    = root := by decide

/-- The potential starts at `D` and drops by one per correct step. -/
example : pot 3 5 root = 3 := pot_root
example : pot 3 5 (FinDist.runSteps (walkStep 3 (goodAns 3 5)) 5 root (fun _ => ())) = -2 := by
  decide

/-- With no bad steps, `T = D + 1` steps already suffice. -/
example (D j : ℕ) (hj : j < 2 ^ D) :
    (FinDist.runSteps (walkStep D (goodAns D j)) (D + 1) root (fun _ => ())).idx = j := by
  refine (runSteps_root_eq_target hj (goodAns D j) (D + 1) _ ?_).2.1
  have : FinDist.badCount (walkStep D (goodAns D j)) (IsBad D j (goodAns D j)) (D + 1) root
      (fun _ => ()) = 0 := by
    generalize root = σ
    induction D + 1 generalizing σ with
    | zero => rfl
    | succ T ih =>
      rw [FinDist.badCount_succ]
      simp only [IsBad, goodAns, ne_eq, not_true_eq_false, ite_false, Nat.zero_add]
      exact ih _
  omega

/-! ### The parameters -/

/-- `T = 3D + 4k + 6` steps and the threshold `K = D + 2k + 3` satisfy `D + 2K ≤ T`, and the cost
is `24 T + 1`. -/
example (D k : ℕ) : D + 2 * (D + 2 * k + 3) ≤ 3 * D + 4 * k + 6 ∧
    (3 * D + 4 * k + 6) * (3 * (7 + 1)) + 1 = 72 * D + 96 * k + 145 := by
  exact ⟨by omega, by ring⟩

/-- The target index is always below `2 ^ D` for `D = ⌈log₂ (n + 1)⌉`. -/
example (n : ℕ) (x y : Fin (2 ^ n)) : jstar x y < 2 ^ Nat.clog 2 (n + 1) :=
  lt_of_le_of_lt (jstar_le x y) (Nat.lt_of_succ_le (Nat.le_pow_clog one_lt_two _))

end CommunicationComplexityChecks.GreaterThanSearch
