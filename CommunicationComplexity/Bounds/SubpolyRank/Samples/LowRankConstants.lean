import CommunicationComplexity.Bounds.SubpolyRank.Samples.LowRankAlgebra

/-!
# §5.2: the constants

The two numerical inequalities used in §5.2 of the paper ("Finding a low-rank projection",
lines 919–946), in terms of `L = ln κ` (`κ = e^L`, `k = κ⁴`, `δ = κ^{-1/128} = e^{-L/128}`):
the Jensen bound (line 929, `E_{ν,ν} g ≤ κ^{-5/2}` in the paper) leaves room for the discarded
response, and the pigeonhole over the `≤ (L² + 1)²` ordered pairs of dyadic classes keeps `3δ`
out of the repeated response `√δ / 2` (lines 941–946). Both hold for all large `L`, which is
all the existential threshold `k₀` of `LowRankProjection` needs; no explicit `L₀` is computed.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.LowRank

open Real Filter Topology

/-- Eventually `L² e^{-L} < c`. -/
theorem eventually_sq_mul_exp_neg_lt {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, L ^ 2 * exp (-L) < c :=
  (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).eventually (gt_mem_nhds hc)

/-- Eventually `L⁸ e^{-L/256} < c`. -/
theorem eventually_pow_eight_mul_exp_neg_lt {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, L ^ 8 * exp (-(L / 256)) < c := by
  have h1 : Tendsto (fun L : ℝ => (L / 256) ^ 8 * exp (-(L / 256))) atTop (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 256))
  have h2 : 0 < c / 256 ^ 8 := by positivity
  filter_upwards [h1.eventually (gt_mem_nhds h2)] with L hL
  have e : L ^ 8 * exp (-(L / 256)) = 256 ^ 8 * ((L / 256) ^ 8 * exp (-(L / 256))) := by ring
  rw [e]
  calc 256 ^ 8 * ((L / 256) ^ 8 * exp (-(L / 256))) < 256 ^ 8 * (c / 256 ^ 8) :=
        mul_lt_mul_of_pos_left hL (by positivity)
    _ = c := by field_simp

/-- **The constants of §5.2.** For large `L = ln κ` (with `κ = e^L`, `k = κ⁴`):

* the Jensen bound times `4κ` is below `δ = κ^{-1/128}`:
  `4 e^L · 64 e^{-4L} (3 ln 2 + L/128 + 4 · 1.6·10⁻⁷ e^L L²) ≤ e^{-L/128}`;
* the pigeonhole over the pairs of dyadic classes leaves `3δ`:
  `6 e^{-L/128} (L² + 1)⁴ + 8 e^{-3L} ≤ e^{-L/256} / 2`. -/
theorem constants : ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
    4 * exp L * (64 * exp (-(4 * L)) * (3 * log 2 + L / 128 + 4 * 1.6e-7 * exp L * L ^ 2)) ≤
        exp (-(L / 128)) ∧
      6 * exp (-(L / 128)) * (L ^ 2 + 1) ^ 4 + 8 * exp (-(3 * L)) ≤ exp (-(L / 256)) / 2 := by
  have hev := ((eventually_ge_atTop (1 : ℝ)).and (eventually_sq_mul_exp_neg_lt
    (by norm_num : (0 : ℝ) < 1 / 1025))).and (eventually_pow_eight_mul_exp_neg_lt
    (by norm_num : (0 : ℝ) < 1 / 208))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hev
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨⟨hL1, hA⟩, hB⟩ := hL₀ L hL
  constructor
  · -- `≤ 1025 L² e^{-2L} ≤ e^{-L/128}`
    have e1 : 4 * exp L * (64 * exp (-(4 * L)) *
        (3 * log 2 + L / 128 + 4 * 1.6e-7 * exp L * L ^ 2)) =
        256 * (3 * log 2 + L / 128) * exp (-(3 * L)) +
          256 * (4 * 1.6e-7) * L ^ 2 * exp (-(2 * L)) := by
      have h1 : exp L * exp (-(4 * L)) = exp (-(3 * L)) := by rw [← exp_add]; ring_nf
      have h2 : exp L * exp (-(4 * L)) * exp L = exp (-(2 * L)) := by
        rw [h1, ← exp_add]; ring_nf
      linear_combination (256 * (3 * log 2 + L / 128)) * h1 +
        (256 * (4 * 1.6e-7) * L ^ 2) * h2
    rw [e1]
    have h3 : exp (-(3 * L)) ≤ exp (-(2 * L)) := exp_le_exp.2 (by linarith)
    have hl2 : log 2 ≤ 2 - 1 := log_le_sub_one_of_pos two_pos
    have h4 : 3 * log 2 + L / 128 ≤ 4 * L ^ 2 := by nlinarith
    have h5 : 0 ≤ 3 * log 2 + L / 128 := by nlinarith [log_pos one_lt_two]
    have h6 : exp (-(2 * L)) = exp (-L) * exp (-L) := by rw [← exp_add]; ring_nf
    have h7 : exp (-L) ≤ exp (-(L / 128)) := exp_le_exp.2 (by linarith)
    have h8 : 0 < exp (-L) := exp_pos _
    calc 256 * (3 * log 2 + L / 128) * exp (-(3 * L)) +
          256 * (4 * 1.6e-7) * L ^ 2 * exp (-(2 * L))
        ≤ 256 * (4 * L ^ 2) * exp (-(2 * L)) + 1 * L ^ 2 * exp (-(2 * L)) := by
          have a1 : 256 * (3 * log 2 + L / 128) * exp (-(3 * L)) ≤
              256 * (4 * L ^ 2) * exp (-(2 * L)) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul h4 h3 (exp_pos _).le (by positivity))
              (by norm_num)
          have a2 : 256 * (4 * 1.6e-7) * L ^ 2 * exp (-(2 * L)) ≤ 1 * L ^ 2 * exp (-(2 * L)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
              (exp_pos _).le
          linarith
      _ = 1025 * (L ^ 2 * exp (-L)) * exp (-L) := by rw [h6]; ring
      _ ≤ 1 * exp (-L) := by
          refine mul_le_mul_of_nonneg_right ?_ h8.le
          linarith
      _ ≤ exp (-(L / 128)) := by rw [one_mul]; exact h7
  · -- `≤ e^{-L/256} (104 L⁸ e^{-L/256}) ≤ e^{-L/256} / 2`
    have e2 : exp (-(L / 128)) = exp (-(L / 256)) * exp (-(L / 256)) := by
      rw [← exp_add]; ring_nf
    have h3 : exp (-(3 * L)) ≤ exp (-(L / 256)) * exp (-(L / 256)) := by
      rw [← e2]; exact exp_le_exp.2 (by linarith)
    have h4 : (L ^ 2 + 1) ^ 4 ≤ 16 * L ^ 8 := by
      have : L ^ 2 + 1 ≤ 2 * L ^ 2 := by nlinarith
      calc (L ^ 2 + 1) ^ 4 ≤ (2 * L ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 16 * L ^ 8 := by ring
    have h5 : 1 ≤ L ^ 8 := one_le_pow₀ hL1
    set t := exp (-(L / 256)) with ht
    have ht0 : 0 < t := exp_pos _
    rw [e2]
    calc 6 * (t * t) * (L ^ 2 + 1) ^ 4 + 8 * exp (-(3 * L))
        ≤ 6 * (t * t) * (16 * L ^ 8) + 8 * (t * t) := by gcongr
      _ ≤ t * (104 * (L ^ 8 * t)) := by nlinarith [mul_pos ht0 ht0]
      _ ≤ t * (104 * (1 / 208)) := by gcongr
      _ = t / 2 := by ring

end CommunicationComplexity.SubpolyRank.Samples.LowRank
