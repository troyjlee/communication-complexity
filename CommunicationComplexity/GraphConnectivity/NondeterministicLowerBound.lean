import CommunicationComplexity.GraphConnectivity.RectangleRecurrence
import CommunicationComplexity.GraphConnectivity.CountInputs
import CommunicationComplexity.Bounds.RectangleSize
import CommunicationComplexity.Analysis.FactorialBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The nondeterministic lower bound: Theorem 4.1

This file proves the target statement `BConnLowerBound` (`bconn_lowerBound`) with `c = 1/5`.

1. **Solving the recurrence** (`rectLog_le`). Put `g(n) = 2 log₂ n + 4 E(n)`, which is
   nonnegative and nondecreasing. Lemma 4.3 and `S_1 = 0` give `S_n ≤ (4/5) n g(n)` by direct
   induction, since `(4n/(4n+1)) · ((4/5)(n−1) + 1) = 4n/5`.
2. **Counting** (`card_accepting_le_two_pow_mul_maxRect`). A `1`-rectangle contains at most
   `M_n` accepting inputs, so `T_n ≤ 2^k M_n` for every cost-`k` 1-certificate system.
3. **Factorials** (`logb_factorial_mul_factorial_ge`).
   `log₂ (n!(n−1)!) ≥ 2n log₂ n − 2n / ln 2 − log₂ n`.
4. **Asymptotics** (`exists_lowerBound_threshold`). The remaining terms
   `log₂ n + (16/5) n E(n) + 2n / ln 2` are at most `(1/5) n log₂ n` for all large `n`, because
   `log₂ log₂ n = o(log₂ n)`.

Combining these, `k ≥ log₂ T_n − S_n ≥ (2/5) n log₂ n − (1/5) n log₂ n`. The file also gives the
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

theorem logb_natCast_nonneg (n : ℕ) : 0 ≤ logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact logb_nonneg one_lt_two (by exact_mod_cast hn)

theorem recurrenceTerm_nonneg (n : ℕ) : 0 ≤ recurrenceTerm n := by
  have := logb_natCast_nonneg n
  have := logLogError_nonneg n
  unfold recurrenceTerm
  linarith

theorem recurrenceTerm_mono (n : ℕ) : recurrenceTerm n ≤ recurrenceTerm (n + 1) := by
  unfold recurrenceTerm
  have h1 : logb 2 (n : ℝ) ≤ logb 2 ((n + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact logb_le_logb_of_le one_lt_two (by exact_mod_cast hn) (by push_cast; linarith)
  linarith [logLogError_mono n]

/-- **The solved recurrence**: `S_n ≤ (4/5) n g(n)` for `n ≥ 1`. -/
theorem rectLog_le {n : ℕ} (hn : 1 ≤ n) : rectLog n ≤ 4 / 5 * n * recurrenceTerm n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [rectLog_one]
    have := recurrenceTerm_nonneg 1
    positivity
  | succ m hm ih =>
    have hrec := rectLog_recurrence hm
    have hg0 := recurrenceTerm_nonneg (m + 1)
    have hgdef : recurrenceTerm (m + 1) =
        2 * logb 2 ((m : ℝ) + 1) + 4 * logLogError (m + 1) := by
      simp [recurrenceTerm]
    have hS : rectLog m ≤ 4 / 5 * m * recurrenceTerm (m + 1) :=
      ih.trans (mul_le_mul_of_nonneg_left (recurrenceTerm_mono m) (by positivity))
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
  have h := log_factorial_ge n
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

/-- **The asymptotic threshold.** For all large `n`,
`log₂ n + (16/5) n E(n) + 2n / ln 2 ≤ (1/5) n log₂ n`. -/
theorem exists_lowerBound_threshold : ∃ n₀ : ℕ, ∀ n ≥ n₀, 2 ≤ n ∧
    logb 2 n + 16 / 5 * n * logLogError n + 2 * n / Real.log 2 ≤ 1 / 5 * n * logb 2 n := by
  have hlog2 : 0 < Real.log 2 := log_pos one_lt_two
  have hlog : ∀ᶠ x : ℝ in atTop, logb 2 x ≤ x / 32 := by
    have h := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < Real.log 2 / 32 by positivity)
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hx0] at hx
    rw [logb, div_le_iff₀ hlog2]
    calc Real.log x ≤ |Real.log x| := le_abs_self _
      _ ≤ Real.log 2 / 32 * x := hx
      _ = x / 32 * Real.log 2 := by ring
  have htend : Tendsto (fun n : ℕ => logb 2 ((n : ℝ) + 2)) atTop atTop :=
    (tendsto_logb_atTop one_lt_two).comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in atTop, (logb 2 (logb 2 ((n : ℝ) + 2)) ≤ logb 2 ((n : ℝ) + 2) / 32 ∧
      100 ≤ logb 2 ((n : ℝ) + 2)) ∧ 2 ≤ n :=
    (htend.eventually (hlog.and (eventually_ge_atTop 100))).and (eventually_ge_atTop 2)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn => ⟨(hn₀ n hn).2, ?_⟩⟩
  obtain ⟨⟨hx1, hx2⟩, hn2⟩ := hn₀ n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hlow : logb 2 ((n : ℝ) + 2) - 1 ≤ logb 2 n := by
    have h := logb_le_logb_of_le one_lt_two (by linarith : (0 : ℝ) < n + 2)
      (by linarith : (n : ℝ) + 2 ≤ 2 * n)
    rw [logb_mul two_ne_zero hn0.ne', logb_self_eq_one one_lt_two] at h
    linarith
  have hup : logb 2 n ≤ n := by
    have h2n : (n : ℝ) < 2 ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self
    exact ((logb_lt_iff_lt_rpow one_lt_two hn0).2 h2n).le
  have h2log : 2 / Real.log 2 ≤ 3 := by
    have := Real.log_two_gt_d9
    rw [div_le_iff₀ hlog2]
    norm_num at this
    linarith
  have hE : logLogError n = 1 + logb 2 (logb 2 ((n : ℝ) + 2)) := rfl
  rw [hE]
  have h1 : 16 / 5 * n * (1 + logb 2 (logb 2 ((n : ℝ) + 2))) ≤
      16 / 5 * n * (1 + logb 2 ((n : ℝ) + 2) / 32) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 2 * n / Real.log 2 ≤ 3 * n := by
    rw [mul_comm, mul_div_assoc]
    nlinarith
  have h3 : 1 / 5 * n * (logb 2 ((n : ℝ) + 2) - 1) ≤ 1 / 5 * n * logb 2 n :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  have h4 : (n : ℝ) * 74 ≤ n * logb 2 ((n : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hn0.le
  nlinarith

/-- **Theorem 4.1, lower bound.** This proves the protected target `BConnLowerBound` with
`c = 1/5`. -/
theorem bconn_lowerBound : BConnLowerBound := by
  obtain ⟨n₀, hn₀⟩ := exists_lowerBound_threshold
  refine ⟨1 / 5, by norm_num, n₀, fun n hn k hk => ?_⟩
  obtain ⟨hn2, hineq⟩ := hn₀ n hn
  have hn1 : 1 ≤ n := by omega
  have hcount := card_accepting_le_two_pow_mul_maxRect hn1 hk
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
  have hfact := logb_factorial_mul_factorial_ge hn1
  push_cast at hfact
  have hS := rectLog_le hn1
  have hexp : 4 / 5 * (n : ℝ) * recurrenceTerm n =
      8 / 5 * n * logb 2 n + 16 / 5 * n * logLogError n := by
    unfold recurrenceTerm
    ring
  rw [hexp] at hS
  linarith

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
  have hnn : 0 ≤ (n : ℝ) * logb 2 n := mul_nonneg (Nat.cast_nonneg _) (logb_natCast_nonneg n)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (Nat.cast_nonneg _)]
  calc (n : ℝ) * logb 2 n = c⁻¹ * (c * n * logb 2 n) := by
        field_simp
    _ ≤ c⁻¹ * certComplexity (BConn n) true :=
        mul_le_mul_of_nonneg_left (h n hn0) (inv_nonneg.2 hc.le)

end CommunicationComplexity.GraphConnectivity
