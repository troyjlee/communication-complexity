import CommunicationComplexity.GraphConnectivity.NondeterministicLowerBound
import CommunicationComplexity.Protocol.Transcript

/-!
# The upper bound for `BConn` and Theorem 4.1

Alice can write her permutation into the certificate, so `N₁(BConn n) ≤ ⌈log₂ n!⌉ ≤ 2 n log₂ n`
for `n ≥ 2` (`bconn_upperBound`). Deterministically, Alice sends her permutation and Bob announces
the answer, at a cost of `⌈log₂ n!⌉ + 1` bits (`bconn_hasProtocol`). Together with the lower bound
this is **Theorem 4.1** for the permutation problem (`theorem41`), and the asymptotic form
`n log₂ n =Θ N₁(BConn n)` (`bconn_certComplexity_isTheta`).
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv Real Filter

/-- Alice's permutation is a certificate: `N₁(BConn n) ≤ ⌈log₂ n!⌉`. -/
theorem bconn_hasCertificates (n : ℕ) : HasCertificates (BConn n) true (Nat.clog 2 n.factorial) :=
  hasCertificates_of_card_le _ _ (by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.le_pow_clog Nat.one_lt_two _)

/-- Alice sends her permutation and Bob announces the answer: `D(BConn n) ≤ ⌈log₂ n!⌉ + 1`. -/
theorem bconn_hasProtocol (n : ℕ) : HasProtocol (BConn n) (Nat.clog 2 n.factorial + 1) :=
  hasProtocol_of_card_le _ (by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.le_pow_clog Nat.one_lt_two _)

/-- `⌈log₂ m⌉ < log₂ m + 1` for `m ≥ 1`. -/
theorem clog_lt_logb_add_one {m : ℕ} (hm : 1 ≤ m) : (Nat.clog 2 m : ℝ) < logb 2 m + 1 := by
  have h := Real.natCeil_logb_natCast 2 m
  push_cast at h
  rw [← h]
  exact Nat.ceil_lt_add_one (logb_nonneg one_lt_two (by exact_mod_cast hm))

/-- `log₂ n! ≤ n log₂ n`, since `n! ≤ n^n`. -/
theorem logb_factorial_le (n : ℕ) : logb 2 (n.factorial : ℝ) ≤ n * logb 2 n := by
  have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  rw [← logb_pow]
  exact logb_le_logb_of_le one_lt_two (by exact_mod_cast n.factorial_pos) hle

theorem one_le_logb_natCast {n : ℕ} (hn : 2 ≤ n) : 1 ≤ logb 2 (n : ℝ) := by
  rw [← logb_self_eq_one one_lt_two]
  exact logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hn)

/-- `⌈log₂ n!⌉ ≤ 2 n log₂ n` for `n ≥ 2`. -/
theorem clog_factorial_le {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n.factorial : ℝ) ≤ 2 * n * logb 2 n := by
  have h1 := clog_lt_logb_add_one (Nat.one_le_iff_ne_zero.2 n.factorial_ne_zero)
  have h2 := logb_factorial_le n
  have h3 := one_le_logb_natCast hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- **Theorem 4.1, upper bound.** This proves the protected target `BConnUpperBound` with
`C = 2`. -/
theorem bconn_upperBound : BConnUpperBound :=
  ⟨2, 2, fun n hn => ⟨Nat.clog 2 n.factorial, clog_factorial_le hn, bconn_hasCertificates n⟩⟩

/-- **Theorem 4.1** for the permutation problem: `N₁(BConn n) = Θ(n log n)`. -/
theorem theorem41 : Theorem41 :=
  ⟨bconn_lowerBound, bconn_upperBound⟩

/-- **Theorem 4.1, asymptotic form**: `n log₂ n =Θ N₁(BConn n)`. -/
theorem bconn_certComplexity_isTheta :
    (fun n : ℕ => (n : ℝ) * logb 2 n) =Θ[atTop]
      fun n => (certComplexity (BConn n) true : ℝ) := by
  refine ⟨bconn_certComplexity_isBigO, Asymptotics.isBigO_iff.2 ⟨2, ?_⟩⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hle : certComplexity (BConn n) true ≤ Nat.clog 2 n.factorial :=
    certComplexity_le (bconn_hasCertificates n)
  have hnn : 0 ≤ (n : ℝ) * logb 2 n :=
    mul_nonneg (Nat.cast_nonneg _) (logb_natCast_nonneg (by omega))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hnn]
  calc (certComplexity (BConn n) true : ℝ) ≤ Nat.clog 2 n.factorial := by exact_mod_cast hle
    _ ≤ 2 * n * logb 2 n := clog_factorial_le hn
    _ = 2 * ((n : ℝ) * logb 2 n) := by ring

end CommunicationComplexity.GraphConnectivity
