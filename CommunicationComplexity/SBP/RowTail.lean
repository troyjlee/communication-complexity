import CommunicationComplexity.NOF.GIP
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Concentration for one row of an index table

A row contributes independent signs. We only need the case where the
total weight is at most two and each individual weight is small.
-/

namespace CommunicationComplexity.SBP.Index

open Finset Real
open scoped BigOperators

variable {M : ℕ}

/-- The centered likelihood of a match to a given output bit. -/
noncomputable def sign (b u : Bool) : ℝ := if u = b then 1 else -1

private theorem mgf (b : Bool) (w : Fin M → ℝ) (t : ℝ) :
    (𝔼 r : Fin M → Bool, exp (t * ∑ j, w j * sign b (r j))) ≤
      exp (t ^ 2 / 2 * ∑ j, w j ^ 2) := by
  simp only [Finset.mul_sum, Real.exp_sum]
  rw [NOF.GIP.expect_pi_prod (fun j u => exp (t * (w j * sign b u)))]
  refine Finset.prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => (exp_pos _).le) fun j _ => ?_
  have he : (𝔼 u, exp (t * (w j * sign b u))) = cosh (t * w j) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    cases b <;> simp [sign, cosh_eq, add_comm]
  rw [he, show t ^ 2 / 2 * w j ^ 2 = (t * w j) ^ 2 / 2 by ring]
  exact cosh_le_exp_half_sq _

/-- A failure probability of at most twice the inverse of two to the
power `q²` for an additive change of more than `1/q`. -/
theorem row_tail {q : ℕ} (hq : 0 < q) (b : Bool) (w : Fin M → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j ≤ 2)
    (hm : ∀ j, 8 * (q : ℝ) ^ 4 * w j ≤ 2) :
    (𝔼 r : Fin M → Bool, if 1 / (q : ℝ) < |∑ j, w j * sign b (r j)| then (1 : ℝ) else 0)
      ≤ 2 / 2 ^ (q ^ 2) := by
  let Q := (q : ℝ)
  have hQ : 0 < Q := by unfold Q; exact_mod_cast hq
  let t := 2 * Q ^ 3
  have ht : 0 < t := by unfold t; positivity
  have hv : 8 * Q ^ 4 * (∑ j, w j ^ 2) ≤ 4 := by
    rw [Finset.mul_sum]
    refine le_trans (b := ∑ j, 2 * w j) (sum_le_sum fun j _ => ?_) ?_
    · rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm j) (hw j)
    · rw [← Finset.mul_sum]
      linarith
  have hvar : t ^ 2 / 2 * (∑ j, w j ^ 2) ≤ Q ^ 2 := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg Q)]
  let X (r : Fin M → Bool) := ∑ j, w j * sign b (r j)
  have hpoint (r) : (if 1 / Q < |X r| then (1 : ℝ) else 0) * exp (2 * Q ^ 2) ≤
      exp (t * X r) + exp (-t * X r) := by
    split
    next h =>
      rw [one_mul]
      have he : 2 * Q ^ 2 ≤ t * |X r| := by
        refine le_trans (b := t * (1 / Q)) ?_ (mul_le_mul_of_nonneg_left h.le ht.le)
        unfold t
        field_simp
        norm_num
      rcases le_total 0 (X r) with h'|h'
      · rw [abs_of_nonneg h'] at he
        exact (exp_le_exp.mpr he).trans (le_add_of_nonneg_right (exp_pos _).le)
      · rw [abs_of_nonpos h', mul_neg, ← neg_mul] at he
        exact (exp_le_exp.mpr he).trans (le_add_of_nonneg_left (exp_pos _).le)
    · rw [zero_mul]
      positivity
  have h := expect_le_expect (s := univ) (fun r _ => hpoint r)
  rw [← expect_mul, expect_add_distrib] at h
  have h' := h.trans (add_le_add (mgf b w t) (mgf b w (-t)))
  rw [neg_sq] at h'
  have h'' := h'.trans (add_le_add (exp_le_exp.mpr hvar) (exp_le_exp.mpr hvar))
  rw [two_mul, exp_add, ← two_mul, ← mul_assoc] at h''
  have hu := le_of_mul_le_mul_right h'' (exp_pos _)
  refine (le_div_iff₀ (by positivity)).mpr (le_trans ?_ hu)
  refine mul_le_mul_of_nonneg_left ?_ (expect_nonneg fun _ _ => by split <;> norm_num)
  have he : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have hh := pow_le_pow_left₀ (by norm_num) he (q ^ 2)
  rw [exp_one_pow, Nat.cast_pow] at hh
  exact hh

end CommunicationComplexity.SBP.Index
