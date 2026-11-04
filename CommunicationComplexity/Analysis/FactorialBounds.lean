import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A factorial lower bound

`log n! ≥ n log n − n`, which is `n! ≥ (n / e)^n`. It follows from the single term `n^n / n!` of
the series for `e^n`. This is all the Stirling-type information the lower bound needs.
-/

namespace CommunicationComplexity

/-- `n log n − n ≤ log n!`. -/
theorem log_factorial_ge (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h := Real.pow_div_factorial_le_exp (n : ℝ) hn'.le n
  have hpos : 0 < (n : ℝ) ^ n / n.factorial := by positivity
  have := Real.log_le_log hpos h
  rw [Real.log_exp, Real.log_div (by positivity) hfac.ne', Real.log_pow] at this
  linarith

end CommunicationComplexity
