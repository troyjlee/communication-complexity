import CommunicationComplexity.GraphConnectivity.RectangleRecurrence
import CommunicationComplexity.GraphConnectivity.CountInputs
import CommunicationComplexity.Bounds.RectangleSize
import CommunicationComplexity.Analysis.FactorialBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The nondeterministic lower bound: Theorem 4.1

This file proves the target statement `BConnLowerBound` (`bconn_lowerBound`) with `c = 1/5`
and the explicit threshold `n₀ = 2^160`.

1. **Solving the recurrence** (`rectLog_le`). Put `g(n) = 2 log₂ n + 4 E(n)`, which is
   nonnegative and nondecreasing. Lemma 4.3 and `S_1 = 0` give `S_n ≤ (4/5) n g(n)` by direct
   induction, since `(4n/(4n+1)) · ((4/5)(n−1) + 1) = 4n/5`.
2. **Counting** (`card_accepting_le_two_pow_mul_maxRect`). A `1`-rectangle contains at most
   `M_n` accepting inputs, so `T_n ≤ 2^k M_n` for every cost-`k` 1-certificate system.
3. **Factorials** (`logb_factorial_mul_factorial_ge`).
   `log₂ (n!(n−1)!) ≥ 2n log₂ n − 2n / ln 2 − log₂ n`.
4. **Explicit remainder** (`lowerBound_remainder_le`). For `n ≥ 2^160`, the remaining terms
   `log₂ n + (16/5) n E(n) + 2n / ln 2` are at most `(1/5) n log₂ n`. The proof uses elementary
   logarithm estimates, not limits.

Combining these gives the explicit inequality `bconn_lowerBound_explicit` for every `n ≥ 1`:
`k ≥ log₂ T_n − S_n ≥ (2/5) n log₂ n − 2n / ln 2 − log₂ n − (16/5) n E(n)`. With step 4 it gives
the explicit-threshold form `bconn_lowerBound_threshold`, `(1/5) n log₂ n ≤ k` for `n ≥ 2^160`.
`bconn_lowerBound` follows with `c = 1/5`, `n₀ = 2^160`. The file also gives the
lower bound for the minimal certificate length (`bconn_certComplexity_ge`) and the big-O form
`n log₂ n = O(N₁(BConn n))` (`bconn_certComplexity_isBigO`).

Plan §1 also asks for the same bound in an operational nondeterministic model, with guessed and
communicated bits charged. That model is Milestone 2 work and does not exist yet. Its comparison
with certificates will transfer this bound.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv Real Filter

/-- `g(n) = 2 log₂ n + 4 E(n)`, the inhomogeneous term of the recurrence. -/
noncomputable def recurrenceTerm (n : ℕ) : ℝ :=
  2 * logb 2 n + 4 * logLogError n

theorem one_le_logb_two_add_two (n : ℕ) : 1 ≤ logb 2 ((n : ℝ) + 2) := by
  rw [← logb_self_eq_one one_lt_two]
  exact logb_le_logb_of_le one_lt_two (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

theorem logLogError_nonneg (n : ℕ) : 0 ≤ logLogError n := by
  have := logb_nonneg one_lt_two (one_le_logb_two_add_two n)
  unfold logLogError
  linarith

theorem logLogError_mono (n : ℕ) : logLogError n ≤ logLogError (n + 1) := by
  unfold logLogError
  have h1 := one_le_logb_two_add_two n
  have h2 : logb 2 ((n : ℝ) + 2) ≤ logb 2 (((n + 1 : ℕ) : ℝ) + 2) :=
    logb_le_logb_of_le one_lt_two (by positivity) (by push_cast; linarith)
  linarith [logb_le_logb_of_le one_lt_two (by linarith) h2]

theorem logb_natCast_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ logb 2 (n : ℝ) :=
  logb_nonneg one_lt_two (by exact_mod_cast hn)

theorem recurrenceTerm_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ recurrenceTerm n := by
  have := logb_natCast_nonneg hn
  have := logLogError_nonneg n
  unfold recurrenceTerm
  linarith

theorem recurrenceTerm_mono {n : ℕ} (hn : 1 ≤ n) : recurrenceTerm n ≤ recurrenceTerm (n + 1) := by
  unfold recurrenceTerm
  have h1 : logb 2 (n : ℝ) ≤ logb 2 ((n + 1 : ℕ) : ℝ) :=
    logb_le_logb_of_le one_lt_two (by exact_mod_cast hn) (by push_cast; linarith)
  linarith [logLogError_mono n]

/-- **The solved recurrence**: `S_n ≤ (4/5) n g(n)` for `n ≥ 1`. -/
theorem rectLog_le {n : ℕ} (hn : 1 ≤ n) : rectLog n ≤ 4 / 5 * n * recurrenceTerm n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [rectLog_one]
    have := recurrenceTerm_nonneg (n := 1) le_rfl
    positivity
  | succ m hm ih =>
    have hrec := rectLog_recurrence hm
    have hg0 := recurrenceTerm_nonneg (n := m + 1) (by omega)
    have hgdef : recurrenceTerm (m + 1) =
        2 * logb 2 ((m : ℝ) + 1) + 4 * logLogError (m + 1) := by
      simp [recurrenceTerm]
    have hS : rectLog m ≤ 4 / 5 * m * recurrenceTerm (m + 1) :=
      ih.trans (mul_le_mul_of_nonneg_left (recurrenceTerm_mono hm) (by positivity))
    have hpos : (0 : ℝ) < 1 + 1 / (4 * ((m : ℝ) + 1)) := by positivity
    have hexp : (1 + 1 / (4 * ((m : ℝ) + 1))) * (4 / 5 * ((m : ℝ) + 1) * recurrenceTerm (m + 1)) =
        (4 / 5 * m + 1) * recurrenceTerm (m + 1) := by
      field_simp
      ring
    have key : (1 + 1 / (4 * ((m : ℝ) + 1))) * rectLog (m + 1) ≤
        (1 + 1 / (4 * ((m : ℝ) + 1))) * (4 / 5 * ((m : ℝ) + 1) * recurrenceTerm (m + 1)) := by
      rw [hexp]
      nlinarith
    push_cast
    exact le_of_mul_le_mul_left key hpos

/-- **Counting.** A cost-`k` 1-certificate system for `BConn n`, `n ≥ 1`, forces
`T_n = n!(n−1)! ≤ 2^k · M_n`. -/
theorem card_accepting_le_two_pow_mul_maxRect {n k : ℕ} (hn : 1 ≤ n)
    (h : HasCertificates (BConn n) true k) :
    n.factorial * (n - 1).factorial ≤ 2 ^ k * maxRect n := by
  classical
  rw [← card_bconn_accepting hn]
  refine card_le_two_pow_mul_of_hasCertificates (fun A B hAB T _ hT => ?_) (fun p hp => ?_) h
  · have hmono : IsMonoRect (BConn n) true ((T.image Prod.fst : Finset _) : Set (Perm (Fin n)))
        (T.image Prod.snd : Finset _) := by
      refine hAB.mono (fun x hx => ?_) (fun y hy => ?_)
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        exact (hT p hp).1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
        exact (hT p hp).2
    calc T.card ≤ ((T.image Prod.fst) ×ˢ (T.image Prod.snd)).card :=
          Finset.card_le_card fun p hp =>
            Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
      _ = (T.image Prod.fst).card * (T.image Prod.snd).card := Finset.card_product _ _
      _ ≤ maxRect n := card_mul_card_le_maxRect hmono
  · exact ⟨Set.mem_univ _, (Finset.mem_filter.1 hp).2⟩

/-- `log₂ (n!(n−1)!) ≥ 2n log₂ n − 2n / ln 2 − log₂ n` for `n ≥ 1`. -/
theorem logb_factorial_mul_factorial_ge {n : ℕ} (hn : 1 ≤ n) :
    2 * n * logb 2 n - 2 * n / Real.log 2 - logb 2 n ≤
      logb 2 ((n.factorial * (n - 1).factorial : ℕ) : ℝ) := by
  have h := log_factorial_ge hn
  have hfac : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := log_pos one_lt_two
  have hf1 : (0 : ℝ) < (n - 1).factorial := by exact_mod_cast (n - 1).factorial_pos
  have hf2 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have e1 : Real.log (n.factorial : ℝ) = Real.log n + Real.log ((n - 1).factorial : ℝ) := by
    rw [← hfac, Nat.cast_mul, Real.log_mul hn0.ne' hf1.ne']
  rw [Nat.cast_mul]
  simp only [Real.logb]
  rw [Real.log_mul hf2.ne' hf1.ne', le_div_iff₀ hlog2]
  have hrw : (2 * n * (Real.log n / Real.log 2) - 2 * n / Real.log 2 - Real.log n / Real.log 2) *
      Real.log 2 = 2 * n * Real.log n - 2 * n - Real.log n := by
    field_simp
  rw [hrw]
  linarith

/-- **The explicit lower bound for `BConn`.** For every `n ≥ 1`, every cost-`k` 1-certificate
system for `BConn n` satisfies
`(2/5) n log₂ n − 2n / ln 2 − log₂ n − (16/5) n E(n) ≤ k`.

This contains no hidden constants. Numerically (not formalized), the left side is negative for
`n ≤ 2^63`. The constant `K = 4` and the `log log n` term of Lemma 4.6 make the inequality
informative only for astronomically large `n`. -/
theorem bconn_lowerBound_explicit {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hk : HasCertificates (BConn n) true k) :
    2 / 5 * n * logb 2 n - 2 * n / Real.log 2 - logb 2 n - 16 / 5 * n * logLogError n ≤ k := by
  have hcount := card_accepting_le_two_pow_mul_maxRect hn hk
  have hM1 := one_le_maxRect n
  have hT0 : (0 : ℝ) < ((n.factorial * (n - 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos n.factorial_pos (n - 1).factorial_pos
  have hlogT : logb 2 ((n.factorial : ℝ) * (n - 1).factorial) ≤ k + rectLog n := by
    have h := logb_le_logb_of_le one_lt_two hT0
      (show ((n.factorial * (n - 1).factorial : ℕ) : ℝ) ≤ ((2 ^ k * maxRect n : ℕ) : ℝ) by
        exact_mod_cast hcount)
    have hR : logb 2 ((2 : ℝ) ^ k * maxRect n) = k + rectLog n := by
      rw [logb_mul (by positivity) (by exact_mod_cast (by omega : maxRect n ≠ 0)), logb_pow,
        logb_self_eq_one one_lt_two, mul_one, rectLog]
    push_cast at h
    rw [hR] at h
    exact h
  have hfact := logb_factorial_mul_factorial_ge hn
  push_cast at hfact
  have hS := rectLog_le hn
  have hexp : 4 / 5 * (n : ℝ) * recurrenceTerm n =
      8 / 5 * n * logb 2 n + 16 / 5 * n * logLogError n := by
    unfold recurrenceTerm
    ring
  rw [hexp] at hS
  linarith

/-- **The explicit threshold.** For `n ≥ 2^160`,
`log₂ n + (16/5) n E(n) + 2n / ln 2 ≤ (1/5) n log₂ n`. The proof is elementary. Put
`x = log₂ (n + 2)`. Then `log₂ x ≤ 7 + (3/2)(x/128 − 1)` by `log y ≤ y − 1` at `y = x/128`,
`ln 2 ≥ 2/3`, `log₂ n ≥ x − 1` and `log₂ n ≤ n`, and these suffice once `x ≥ 160`. Numerically,
the inequality first holds near `n = 2^146`. -/
theorem lowerBound_remainder_le {n : ℕ} (hn : 2 ^ 160 ≤ n) :
    logb 2 n + 16 / 5 * n * logLogError n + 2 * n / Real.log 2 ≤ 1 / 5 * n * logb 2 n := by
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hnr : (2 : ℝ) ^ 160 ≤ n := by exact_mod_cast hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog2 : 0 < Real.log 2 := log_pos one_lt_two
  have hlog2' : 2 / 3 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  set x := logb 2 ((n : ℝ) + 2) with hx
  have hL160 : 160 ≤ logb 2 (n : ℝ) := by
    have h : logb 2 ((2 : ℝ) ^ 160) = 160 := by
      rw [logb_pow, logb_self_eq_one one_lt_two]
      norm_num
    rw [← h]
    exact logb_le_logb_of_le one_lt_two (by positivity) hnr
  have hlow : x - 1 ≤ logb 2 n := by
    have h := logb_le_logb_of_le one_lt_two (by linarith : (0 : ℝ) < n + 2)
      (by linarith : (n : ℝ) + 2 ≤ 2 * n)
    rw [logb_mul two_ne_zero hn0.ne', logb_self_eq_one one_lt_two] at h
    linarith
  have hxL : logb 2 (n : ℝ) ≤ x := logb_le_logb_of_le one_lt_two hn0 (by linarith)
  have hx160 : 160 ≤ x := le_trans hL160 hxL
  have hup : logb 2 n ≤ n := by
    have h2n : (n : ℝ) < 2 ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self
    exact ((logb_lt_iff_lt_rpow one_lt_two hn0).2 h2n).le
  have hlogx : logb 2 x ≤ 7 + 3 / 2 * (x / 128 - 1) := by
    have h128 : logb 2 (128 : ℝ) = 7 := by
      rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, logb_pow, logb_self_eq_one one_lt_two]
      norm_num
    have hpos : 0 < x / 128 := by positivity
    have hsplit : logb 2 x = logb 2 (x / 128) + 7 := by
      rw [logb_div (by linarith) (by norm_num), h128]
      ring
    have hl : Real.log (x / 128) ≤ x / 128 - 1 := Real.log_le_sub_one_of_pos hpos
    have hd : logb 2 (x / 128) ≤ 3 / 2 * (x / 128 - 1) := by
      rw [logb, div_le_iff₀ hlog2]
      have hnn : 0 ≤ x / 128 - 1 := by linarith
      nlinarith
    linarith
  have h2log : 2 / Real.log 2 ≤ 3 := by
    rw [div_le_iff₀ hlog2]
    linarith
  have hE : logLogError n = 1 + logb 2 x := rfl
  rw [hE]
  have h1 : 16 / 5 * n * (1 + logb 2 x) ≤ 16 / 5 * n * (1 + (7 + 3 / 2 * (x / 128 - 1))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 2 * n / Real.log 2 ≤ 3 * n := by
    rw [mul_comm, mul_div_assoc]
    nlinarith
  have h3 : 1 / 5 * n * (x - 1) ≤ 1 / 5 * n * logb 2 n :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  have h4 : (n : ℝ) * 160 ≤ n * x := mul_le_mul_of_nonneg_left hx160 hn0.le
  nlinarith

/-- **The explicit-threshold lower bound for `BConn`.** For every `n ≥ 2^160`, every cost-`k`
1-certificate system for `BConn n` has `(1/5) n log₂ n ≤ k`. -/
theorem bconn_lowerBound_threshold {n : ℕ} (hn : 2 ^ 160 ≤ n) {k : ℕ}
    (hk : HasCertificates (BConn n) true k) : 1 / 5 * n * logb 2 n ≤ k := by
  have h1 := bconn_lowerBound_explicit (le_trans Nat.one_le_two_pow hn) hk
  have h2 := lowerBound_remainder_le hn
  linarith

/-- **Theorem 4.1, lower bound.** This proves the protected target `BConnLowerBound` with
`c = 1/5` and `n₀ = 2^160`. -/
theorem bconn_lowerBound : BConnLowerBound :=
  ⟨1 / 5, by norm_num, 2 ^ 160, fun _ hn _ hk => bconn_lowerBound_threshold hn hk⟩

/-- The lower bound for the minimal certificate length:
`c · n · log₂ n ≤ N₁(BConn n)` for all large `n`. -/
theorem bconn_certComplexity_ge : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    c * n * logb 2 n ≤ certComplexity (BConn n) true := by
  obtain ⟨c, hc, n₀, h⟩ := bconn_lowerBound
  exact ⟨c, hc, n₀, fun n hn => h n hn _ (hasCertificates_certComplexity _ _)⟩

/-- **Big-O form**: `n log₂ n = O(N₁(BConn n))` as `n → ∞`. -/
theorem bconn_certComplexity_isBigO :
    (fun n : ℕ => (n : ℝ) * logb 2 n) =O[atTop]
      fun n => (certComplexity (BConn n) true : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := bconn_certComplexity_ge
  refine Asymptotics.isBigO_iff.2 ⟨c⁻¹, ?_⟩
  filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
  have hn0 : n₀ ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnn : 0 ≤ (n : ℝ) * logb 2 n := mul_nonneg (Nat.cast_nonneg _) (logb_natCast_nonneg hn1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (Nat.cast_nonneg _)]
  calc (n : ℝ) * logb 2 n = c⁻¹ * (c * n * logb 2 n) := by
        field_simp
    _ ≤ c⁻¹ * certComplexity (BConn n) true :=
        mul_le_mul_of_nonneg_left (h n hn0) (inv_nonneg.2 hc.le)

end CommunicationComplexity.GraphConnectivity
