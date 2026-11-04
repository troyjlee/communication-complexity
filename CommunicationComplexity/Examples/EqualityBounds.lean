import CommunicationComplexity.Bounds.Rank
import CommunicationComplexity.Examples.RandomizedEquality
import CommunicationComplexity.Randomized.Amplification
import CommunicationComplexity.Randomized.Newman

/-!
# Equality and the Milestone 7 library

* `equality_le_detComplexity_of_rank`: the log-rank bound gives `m ≤ D(EQ_m)`, because the
  matrix of equality is the identity, of rank `2^m`.
* `equality_hasOneSided_amplified`: one-sided amplification of a single parity test gives error
  `(1/2)^k` with `2k` bits.
* `equality_hasPublicCoin_majority`: majority amplification of the error-`1/4` protocol gives
  error `(1/2)(3/4)^t` with `3(2t+1)` bits.
* `equality_hasPrivateCoin`: Newman's theorem gives a **private-coin** protocol of error `1/4`
  and cost `4 + ⌈log₂(512m + 128)⌉ = O(log m)`, against the deterministic lower bound `m`.
-/

namespace CommunicationComplexity.Examples

open CommunicationComplexity

/-- The 0/1 matrix of equality is the identity. -/
theorem boolMatrix_equality (F : Type*) [Field F] (m : ℕ) :
    boolMatrix F (fun x y : Fin m → Bool => decide (x = y)) = 1 := by
  ext x y
  simp [boolMatrix, Matrix.one_apply]

/-- **Log-rank for equality**: `m ≤ D(EQ_m)`. -/
theorem equality_le_detComplexity_of_rank (m : ℕ) : m ≤ detComplexity (equality m) := by
  have h := clog_rank_boolMatrix_le_detComplexity (F := ℚ)
    (fun x y : Fin m → Bool => decide (x = y))
  rw [boolMatrix_equality, Matrix.rank_one, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.clog_pow _ _ (by norm_num)] at h
  exact h

/-- One-sided amplification of a single parity test: error `(1/2)^k` with `2k` bits. -/
theorem equality_hasOneSided_amplified (m k : ℕ) :
    HasOneSidedPublicCoinProtocol (equality m) false ((1 / 2) ^ k) (k * 2) := by
  have := (equality_hasOneSidedPublicCoin m 1).amplify k
  simpa using this

/-- Majority amplification of the error-`1/4` protocol: error `(1/2)(3/4)^t` with `3(2t+1)`
bits. -/
theorem equality_hasPublicCoin_majority (m t : ℕ) :
    HasPublicCoinProtocol (equality m) (1 / 2 * (3 / 4) ^ t) ((2 * t + 1) * 3) := by
  have := (equality_hasPublicCoin m 2).amplify (by norm_num) (by norm_num) t
  convert this using 2 <;> norm_num

/-- **Private-coin equality in `O(log m)` bits**, by Newman's theorem applied to three parity
tests (error `1/8`, cost `4`) with `δ = 1/8` and `t = 512m + 128` samples. -/
theorem equality_hasPrivateCoin (m : ℕ) :
    HasPrivateCoinProtocol (equality m) (1 / 4) (4 + Nat.clog 2 (512 * m + 128)) := by
  have hcard : (Fintype.card (Fin m → Bool) * Fintype.card (Fin m → Bool) : ℝ) <
      Real.exp ((512 * m + 128 : ℕ) * (1 / 8 : ℝ) ^ 2 / 2) := by
    have hc : (Fintype.card (Fin m → Bool) * Fintype.card (Fin m → Bool) : ℝ) = 4 ^ m := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      rw [← mul_pow]
      norm_num
    have he : ((512 * m + 128 : ℕ) : ℝ) * (1 / 8 : ℝ) ^ 2 / 2 = 4 * m + 1 := by
      push_cast
      ring
    rw [hc, he]
    calc (4 : ℝ) ^ m ≤ Real.exp 4 ^ m :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 4]) m
      _ = Real.exp (4 * m) := by rw [← Real.exp_nat_mul]; ring_nf
      _ < Real.exp (4 * m + 1) := Real.exp_lt_exp.2 (by linarith)
  have := (equality_hasPublicCoin m 3).hasPrivateCoin_newman (δ := 1 / 8) (by positivity)
    (by norm_num) (by norm_num) (by omega) hcard
  convert this using 1
  norm_num

end CommunicationComplexity.Examples
