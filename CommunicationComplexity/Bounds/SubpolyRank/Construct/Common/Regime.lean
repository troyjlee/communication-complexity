import CommunicationComplexity.Bounds.SubpolyRank.Reduction

/-!
# `E ≤ c_* √(J / ln J)` in the regime of large rank (§4.1)

The parameter `E = ⌊c_* √(J / ln J)⌋` of Luo §4.1 (lines 489–505, display (4.1)) exceeds a fixed
`E₀` once `J = ln r` is large: `le_mul_sqrt_div_log` gives `M ≤ c_* √(J / ln J)` for
`J ≥ max(e, 4M⁴/c_*⁴)`. It is shared by `Construct/ParamBounds.lean` and
`Construct/Stages/Regime.lean`; it was proved twice before the consolidation pass of
milestone 6. The bound `ln J ≤ 2√J` it uses is `log_le_two_mul_sqrt` of `Reduction.lean`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

/-- `M ≤ c_* √(J / ln J)` once `J ≥ max(e, 4M⁴/c_*⁴)`: `ln J ≤ 2√J` gives
`J / ln J ≥ √J / 2 ≥ M²/c_*²`. -/
theorem le_mul_sqrt_div_log {cs J M : ℝ} (hcs : 0 < cs) (hM : 0 ≤ M) (he : Real.exp 1 ≤ J)
    (hJM : 4 * M ^ 4 / cs ^ 4 ≤ J) : M ≤ cs * Real.sqrt (J / Real.log J) := by
  have hJ0 : 0 < J := lt_of_lt_of_le (Real.exp_pos 1) he
  have hlnJ : 1 ≤ Real.log J := by
    rw [Real.le_log_iff_exp_le hJ0]
    exact he
  have hsqrtJ : 2 * M ^ 2 / cs ^ 2 ≤ Real.sqrt J := by
    rw [Real.le_sqrt (by positivity) hJ0.le]
    calc (2 * M ^ 2 / cs ^ 2) ^ 2 = 4 * M ^ 4 / cs ^ 4 := by ring
      _ ≤ J := hJM
  have hratio : M ^ 2 / cs ^ 2 ≤ J / Real.log J := by
    rw [le_div_iff₀ (by linarith)]
    have h1 := log_le_two_mul_sqrt hJ0
    have h2 : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJ0.le
    have h3 : M ^ 2 / cs ^ 2 * Real.log J ≤ M ^ 2 / cs ^ 2 * (2 * Real.sqrt J) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : M ^ 2 / cs ^ 2 * (2 * Real.sqrt J) ≤ Real.sqrt J * Real.sqrt J := by
      have : M ^ 2 / cs ^ 2 * (2 * Real.sqrt J) = (2 * M ^ 2 / cs ^ 2) * Real.sqrt J := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hsqrtJ (Real.sqrt_nonneg _)
    linarith
  have h1 : Real.sqrt (M ^ 2 / cs ^ 2) = M / cs := by
    rw [show M ^ 2 / cs ^ 2 = (M / cs) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h2 : M / cs ≤ Real.sqrt (J / Real.log J) := h1 ▸ Real.sqrt_le_sqrt hratio
  have h3 := mul_le_mul_of_nonneg_left h2 hcs.le
  rwa [mul_div_cancel₀ _ hcs.ne'] at h3

end CommunicationComplexity.SubpolyRank.Construct
