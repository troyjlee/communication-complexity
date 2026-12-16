import CommunicationComplexity.Bounds.SubpolyRank.Construct.Params

/-!
# The scales `D, R, L` of (3.1) as powers of `L`

Elementary bounds on the scales of (3.1) at `E ≥ 1` (`D = 20E`, `R = D^{10⁶}`, `L = R^D`,
`B = 4R^E`) used by the parameter estimates of `Construct/ParamBounds.lean` (Luo §4.1, lines
489–505, and §4.6, lines 803–806): `ln R = 10⁶ ln D`, `ln L = 20E · 10⁶ ln D ≥ 1`, and
`D + 1 ≤ L`, `c₀ = 1 + √D B ≤ L`, `⌈L^{20}⌉ + 1 ≤ L^{21}`. Nothing is evaluated numerically: every
bound compares powers of `D` (or `R`) through their exponents.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open Heat

namespace Param

variable {E : ℕ}

theorem dD_cast (E : ℕ) : (dD E : ℝ) = 20 * E := by
  simp [dD]

theorem twenty_le_D (hE : 1 ≤ E) : (20 : ℝ) ≤ dD E := by
  rw [dD_cast]
  have : (1 : ℝ) ≤ E := by exact_mod_cast hE
  linarith

theorem D_pos (hE : 1 ≤ E) : (0 : ℝ) < dD E := by
  linarith [twenty_le_D hE]

/-- `ln D ≥ 1`, as `D ≥ 20 > e`. -/
theorem one_le_logD (hE : 1 ≤ E) : 1 ≤ Real.log (dD E) := by
  rw [Real.le_log_iff_exp_le (D_pos hE)]
  have := Real.exp_one_lt_d9
  linarith [twenty_le_D hE]

theorem rR_pos (hE : 1 ≤ E) : 0 < rR E := by
  unfold rR
  exact pow_pos (D_pos hE) _

theorem one_le_rR (hE : 1 ≤ E) : 1 ≤ rR E := by
  unfold rR
  exact one_le_pow₀ (by linarith [twenty_le_D hE])

theorem D_sq_le_rR (hE : 1 ≤ E) : (dD E : ℝ) ^ 2 ≤ rR E := by
  unfold rR
  exact pow_le_pow_right₀ (by linarith [twenty_le_D hE]) (by norm_num)

theorem rR_pow_le_lL (hE : 1 ≤ E) {n : ℕ} (hn : n ≤ dD E) : rR E ^ n ≤ lL E :=
  pow_le_pow_right₀ (one_le_rR hE) hn

theorem rR_le_lL (hE : 1 ≤ E) : rR E ≤ lL E := by
  have h := rR_pow_le_lL hE (n := 1) (by simp only [dD]; omega)
  rwa [pow_one] at h

theorem lL_pos (hE : 1 ≤ E) : 0 < lL E := by
  unfold lL
  exact pow_pos (rR_pos hE) _

/-- `ln R = 10⁶ ln D`, for `E ≥ 1` (where `D, R > 0`). -/
theorem log_rR (_hE : 1 ≤ E) : Real.log (rR E) = 10 ^ 6 * Real.log (dD E) := by
  unfold rR
  rw [Real.log_pow]
  push_cast
  ring

/-- `ln L = 20E · 10⁶ ln D`, for `E ≥ 1`. -/
theorem log_lL (hE : 1 ≤ E) : Real.log (lL E) = 20 * E * (10 ^ 6 * Real.log (dD E)) := by
  unfold lL
  rw [Real.log_pow, log_rR hE]
  push_cast [dD]
  ring

/-- `ln L ≥ 2·10⁷ E`. -/
theorem le_log_lL (hE : 1 ≤ E) : 2 * 10 ^ 7 * (E : ℝ) ≤ Real.log (lL E) := by
  rw [log_lL hE]
  have h := one_le_logD hE
  have hE0 : (0 : ℝ) ≤ E := by positivity
  nlinarith

theorem one_le_log_lL (hE : 1 ≤ E) : 1 ≤ Real.log (lL E) := by
  have h := le_log_lL hE
  have : (1 : ℝ) ≤ E := by exact_mod_cast hE
  nlinarith

/-- `ln L = D ln R`, so `E ln R ≤ ln L / 20`. -/
theorem log_lL_eq_mul (hE : 1 ≤ E) : Real.log (lL E) = 20 * E * Real.log (rR E) := by
  rw [log_lL hE, log_rR hE]

theorem three_le_lL (hE : 1 ≤ E) : 3 ≤ lL E := by
  have h1 := D_sq_le_rR hE
  have h2 := rR_le_lL hE
  have h3 := twenty_le_D hE
  nlinarith

/-- `D + 1 ≤ L`. -/
theorem dD_succ_le (hE : 1 ≤ E) : (dD E + 1 : ℝ) ≤ lL E := by
  have h1 := D_sq_le_rR hE
  have h2 := rR_le_lL hE
  have h3 := twenty_le_D hE
  nlinarith

theorem c0_nonneg (hE : 1 ≤ E) : 0 ≤ c0 E := by
  unfold c0 bB
  have := rR_pos hE
  positivity

/-- `c₀ = 1 + √D B ≤ L`: `1 + 4√D R^E ≤ D² R^E ≤ R^{E+1} ≤ R^D`. -/
theorem c0_le (hE : 1 ≤ E) : c0 E ≤ lL E := by
  unfold c0 bB
  have hD := twenty_le_D hE
  have hsq : Real.sqrt (dD E) ≤ dD E := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsq0 : 0 ≤ Real.sqrt (dD E) := Real.sqrt_nonneg _
  have hRE : 1 ≤ rR E ^ E := one_le_pow₀ (one_le_rR hE)
  have h1 : 1 + Real.sqrt (dD E) * (4 * rR E ^ E) ≤ (dD E : ℝ) ^ 2 * rR E ^ E := by
    have ha : Real.sqrt (dD E) * (4 * rR E ^ E) ≤ dD E * (4 * rR E ^ E) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    have hb : (1 : ℝ) ≤ dD E * rR E ^ E := by nlinarith
    have hc : (5 : ℝ) * (dD E * rR E ^ E) ≤ dD E * (dD E * rR E ^ E) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  have h2 : (dD E : ℝ) ^ 2 * rR E ^ E ≤ rR E ^ (E + 1) := by
    rw [pow_succ' (rR E) E]
    exact mul_le_mul_of_nonneg_right (D_sq_le_rR hE) (by linarith)
  have h3 : rR E ^ (E + 1) ≤ lL E := rR_pow_le_lL hE (by simp only [dD]; omega)
  linarith

/-- `⌈L^{20}⌉ + 1 ≤ L^{21}`. -/
theorem gridN_succ_le (hE : 1 ≤ E) : (gridN E + 1 : ℝ) ≤ lL E ^ 21 := by
  have hL := three_le_lL hE
  have h1 : (gridN E : ℝ) < lL E ^ 20 + 1 := by
    unfold gridN
    exact Nat.ceil_lt_add_one (by positivity)
  have h2 : 1 ≤ lL E ^ 20 := one_le_pow₀ (by linarith)
  have h3 : lL E ^ 21 = lL E * lL E ^ 20 := by ring
  nlinarith

end Param

end CommunicationComplexity.SubpolyRank.Construct
