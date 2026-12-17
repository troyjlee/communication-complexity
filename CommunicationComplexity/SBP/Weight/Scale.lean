import CommunicationComplexity.SBP.Weight.Sizes
import Mathlib.Data.Nat.Log

/-!
# Choosing the encoding scale at a prescribed input length

The query application uses j = 3 logarithms, the communication application
uses j = 4 to include the cost of the inner-product blocks.
-/

namespace CommunicationComplexity.SBP.Weight

private theorem growth (k : ℕ) (hk : 8 ≤ k) : 16 * (k+1) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem scale {N j : ℕ} (hN : 2^256 ≤ N) (hj : j ≤ 4) :
    ∃ m : ℕ, 36 ≤ m ∧ m ≤ Nat.clog 2 N ∧ Nat.clog 2 N ≤ 2^m ∧
      2^17 * Nat.clog 2 N ^ j * (2^m)^2 ≤ N ∧
      N < 2^23 * Nat.clog 2 N ^ j * (2^m)^2 := by
  let b := Nat.clog 2 N
  let c := Nat.clog 2 b
  have hl := Nat.le_log_of_pow_le Nat.one_lt_two hN
  have hl' : Nat.log 2 N ≤ b := Nat.log_le_clog _ _
  have hu : b ≤ Nat.log 2 N + 1 := Nat.clog_le_of_le_pow
    (Nat.lt_pow_succ_log_self Nat.one_lt_two N).le
  have hb : 2^8 ≤ b := by omega
  have hp := Nat.le_log_of_pow_le Nat.one_lt_two hb
  have hc : c ≤ Nat.log 2 b + 1 := Nat.clog_le_of_le_pow
    (Nat.lt_pow_succ_log_self Nat.one_lt_two b).le
  have hd : 16 * c ≤ b := (Nat.mul_le_mul_left 16 hc).trans
    ((growth _ hp).trans (Nat.pow_log_le_self _ (by omega)))
  have he : c*j ≤ 4*c := (Nat.mul_le_mul_left c hj).trans_eq (mul_comm _ _)
  let m := (Nat.log 2 N - c*j - 17) / 2
  have hm : 36 ≤ m := by unfold m; omega
  have hm' : m ≤ b := by unfold m; omega
  have hf : 2^c ≤ 2*b := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans ?_
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  refine ⟨m, hm, hm', (show b ≤ 16*(m+1) by unfold m; omega).trans
    (growth _ (by omega)), ?_, ?_⟩
  · have hc' : b ≤ 2^c := Nat.le_pow_clog Nat.one_lt_two b
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hc' j))).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show 17+c*j+m*2 ≤ Nat.log 2 N by
      unfold m; omega)).trans (Nat.pow_log_le_self 2 (by omega))
  · calc
      _ < 2^19 * (2^c)^j * (2^m)^2 := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        exact (Nat.lt_pow_succ_log_self Nat.one_lt_two N).trans_le
          (Nat.pow_le_pow_right (by decide) (by unfold m; omega))
      _ ≤ 2^19 * (2*b)^j * (2^m)^2 := by gcongr
      _ ≤ _ := by
        rw [mul_pow, ← mul_assoc, ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) (by omega)))

end CommunicationComplexity.SBP.Weight
