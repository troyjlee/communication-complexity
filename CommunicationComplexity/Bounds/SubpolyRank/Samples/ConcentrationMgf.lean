import CommunicationComplexity.Bounds.SubpolyRank.Samples.Pins

/-!
# §5.4: from the variance bound to the tail bound (5.6)

The scalar half of §5.4 of Luo's *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon
2612.02635v1). A spectral law gives the values `x_k` the weights `c_k²` with `∑ c_k² = 1`; its
moment generating function is `φ(u) = ∑ c_k² e^{u x_k}` (`mgf`) and its mean `m = ∑ c_k² x_k`.

* `log_mgf_le_two_mul`: the paper's `F(u) ≤ 2 F(u/2) + 32 s L₀² u²` for `|u| ≤ 1/(8 L₀ √s)`,
  `F = log φ`, from the variance bound `φ(2u) - φ(u)² ≤ 64 s L₀² u² φ(2u)` at `u/2`
  (with `-log(1 - y) ≤ 2y` for `0 ≤ y ≤ 1/4`).
* `gap_le`: "the second inequality follows by iteration at zero", `F(u) ≤ u m + 64 s L₀² u²`
  for `|u| ≤ 1/(8 L₀ √s)`. The limit `2ⁿ F(u/2ⁿ) → u m` is replaced by the elementary bound
  `F(h) - h m ≤ h² ∑ c_k² x_k²` for `|h x_k| ≤ 1` and a choice of `n`.
* `tail_of_variance`: exponential Markov at `u = ±1/(8 L₀ √s)` gives (5.6),
  `∑_{|x_k - m| > a} c_k² ≤ 2 exp(1 - a/(8 L₀ √s))`.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Concentration

open Real

variable {V : Type*} [Fintype V]

/-- The moment generating function `φ(u) = ∑ c_k² e^{u x_k}` of the spectral law. -/
noncomputable def mgf (c x : V → ℝ) (u : ℝ) : ℝ := ∑ k, c k ^ 2 * exp (u * x k)

theorem mgf_def (c x : V → ℝ) (u : ℝ) : mgf c x u = ∑ k, c k ^ 2 * exp (u * x k) := rfl

theorem mgf_pos {c : V → ℝ} (x : V → ℝ) (hc : ∑ k, c k ^ 2 = 1) (u : ℝ) : 0 < mgf c x u := by
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    simp [h] at hc
  refine Finset.sum_pos' (fun i _ => by positivity) ⟨k, Finset.mem_univ _, ?_⟩
  exact mul_pos (by positivity) (exp_pos _)

/-- `-log(1 - y) ≤ 2y` for `0 ≤ y ≤ 1/2`. -/
theorem neg_log_one_sub_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) : -log (1 - y) ≤ 2 * y := by
  have h1 : 0 < 1 - y := by linarith
  have h := one_sub_inv_le_log_of_pos h1
  have h2 : 1 - (1 - y)⁻¹ = -(y / (1 - y)) := by field_simp; ring
  have h3 : y / (1 - y) ≤ 2 * y := by
    rw [div_le_iff₀ h1]
    nlinarith
  linarith

section Doubling

variable {c x : V → ℝ} {L : ℝ} {s : ℕ}

/-- The paper's `F(u) ≤ 2 F(u/2) + 32 s L₀² u²` for `|u| ≤ 1/(8 L₀ √s)`, from the variance
bound at `u/2`. -/
theorem log_mgf_le_two_mul (hc : ∑ k, c k ^ 2 = 1) (hL : 0 < L) (hs : 1 ≤ s)
    (hvar : ∀ u : ℝ, |u| ≤ 1 / (4 * L) →
      mgf c x (2 * u) - mgf c x u ^ 2 ≤ 64 * s * L ^ 2 * u ^ 2 * mgf c x (2 * u))
    {u : ℝ} (hu : |u| ≤ 1 / (8 * L * √s)) :
    log (mgf c x u) ≤ 2 * log (mgf c x (u / 2)) + 32 * s * L ^ 2 * u ^ 2 := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsq : 1 ≤ √(s : ℝ) := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hs1
  have hsq2 : √(s : ℝ) ^ 2 = s := sq_sqrt (by linarith)
  -- `|u/2| ≤ 1/(4L)`
  have hu2 : |u / 2| ≤ 1 / (4 * L) := by
    rw [abs_div, abs_two]
    have : 1 / (8 * L * √s) ≤ 1 / (8 * L) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h8 : 1 / (8 * L) / 2 ≤ 1 / (4 * L) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc |u| / 2 ≤ 1 / (8 * L) / 2 := by gcongr; exact hu.trans this
      _ ≤ 1 / (4 * L) := h8
  have hv := hvar (u / 2) hu2
  rw [show 2 * (u / 2) = u by ring] at hv
  -- `y = 16 s L² u² ≤ 1/4`
  set y := 16 * s * L ^ 2 * u ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hu_sq : u ^ 2 ≤ 1 / (64 * L ^ 2 * s) := by
    have h0 : 0 ≤ |u| := abs_nonneg u
    have := pow_le_pow_left₀ h0 hu 2
    rw [sq_abs] at this
    calc u ^ 2 ≤ (1 / (8 * L * √s)) ^ 2 := this
      _ = 1 / (64 * L ^ 2 * s) := by rw [div_pow, mul_pow, mul_pow, hsq2]; ring
  have hy4 : y ≤ 1 / 4 := by
    have : y = 16 * s * L ^ 2 * u ^ 2 := rfl
    calc y ≤ 16 * s * L ^ 2 * (1 / (64 * L ^ 2 * s)) := by
          rw [this]; gcongr
      _ = 1 / 4 := by field_simp; ring
  have hφ := mgf_pos x hc u
  have hφ2 := mgf_pos x hc (u / 2)
  have hmain : mgf c x u * (1 - y) ≤ mgf c x (u / 2) ^ 2 := by
    have : 64 * s * L ^ 2 * (u / 2) ^ 2 = y := by rw [hy]; ring
    rw [this] at hv
    nlinarith
  have hlog : log (mgf c x u) + log (1 - y) ≤ 2 * log (mgf c x (u / 2)) := by
    have e : 2 * log (mgf c x (u / 2)) = log (mgf c x (u / 2) ^ 2) := by
      rw [log_pow]; norm_num
    rw [← log_mul hφ.ne' (by linarith), e]
    exact log_le_log (mul_pos hφ (by linarith)) hmain
  have := neg_log_one_sub_le hy0 (by linarith)
  have h32 : 2 * y = 32 * s * L ^ 2 * u ^ 2 := by rw [hy]; ring
  linarith

/-- The gap `G(u) = log φ(u) - u m`. -/
noncomputable def gap (c x : V → ℝ) (u : ℝ) : ℝ := log (mgf c x u) - u * ∑ k, c k ^ 2 * x k

/-- Near zero, `G(h) ≤ h² ∑ c_k² x_k²` when `|h x_k| ≤ 1` for all `k`. -/
theorem gap_le_sq (hc : ∑ k, c k ^ 2 = 1) {h : ℝ} (hh : ∀ k, |h * x k| ≤ 1) :
    gap c x h ≤ h ^ 2 * ∑ k, c k ^ 2 * x k ^ 2 := by
  have hφ := mgf_pos x hc h
  have h1 := log_le_sub_one_of_pos hφ
  have h2 : mgf c x h - 1 - h * ∑ k, c k ^ 2 * x k =
      ∑ k, c k ^ 2 * (exp (h * x k) - 1 - h * x k) := by
    have e : ∑ k, c k ^ 2 * (exp (h * x k) - 1 - h * x k) =
        mgf c x h - ∑ k, c k ^ 2 - h * ∑ k, c k ^ 2 * x k := by
      rw [mgf_def, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e, hc]
  have h3 : ∑ k, c k ^ 2 * (exp (h * x k) - 1 - h * x k) ≤ ∑ k, c k ^ 2 * (h * x k) ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    have := abs_exp_sub_one_sub_id_le (hh k)
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans this) (by positivity)
  have h4 : ∑ k, c k ^ 2 * (h * x k) ^ 2 = h ^ 2 * ∑ k, c k ^ 2 * x k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  unfold gap
  linarith

/-- The doubling inequality for the gap: `G(u) ≤ 2 G(u/2) + 32 s L₀² u²`. -/
theorem gap_le_two_mul (hc : ∑ k, c k ^ 2 = 1) (hL : 0 < L) (hs : 1 ≤ s)
    (hvar : ∀ u : ℝ, |u| ≤ 1 / (4 * L) →
      mgf c x (2 * u) - mgf c x u ^ 2 ≤ 64 * s * L ^ 2 * u ^ 2 * mgf c x (2 * u))
    {u : ℝ} (hu : |u| ≤ 1 / (8 * L * √s)) :
    gap c x u ≤ 2 * gap c x (u / 2) + 32 * s * L ^ 2 * u ^ 2 := by
  have := log_mgf_le_two_mul hc hL hs hvar hu
  unfold gap
  linarith

/-- Iterating the doubling inequality: `G(u) ≤ 2ⁿ G(u/2ⁿ) + 64 s L₀² u²`. -/
theorem gap_le_pow (hc : ∑ k, c k ^ 2 = 1) (hL : 0 < L) (hs : 1 ≤ s)
    (hvar : ∀ u : ℝ, |u| ≤ 1 / (4 * L) →
      mgf c x (2 * u) - mgf c x u ^ 2 ≤ 64 * s * L ^ 2 * u ^ 2 * mgf c x (2 * u))
    (n : ℕ) : ∀ u : ℝ, |u| ≤ 1 / (8 * L * √s) →
      gap c x u ≤ 2 ^ n * gap c x (u / 2 ^ n) + 64 * s * L ^ 2 * u ^ 2 := by
  induction n with
  | zero =>
    intro u _
    simp only [pow_zero, div_one, one_mul, le_add_iff_nonneg_right]
    positivity
  | succ n ih =>
    intro u hu
    have hu' : |u / 2| ≤ 1 / (8 * L * √s) := by
      rw [abs_div, abs_two]
      have : 0 ≤ |u| := abs_nonneg u
      linarith
    have h1 := gap_le_two_mul hc hL hs hvar hu
    have h2 := ih (u / 2) hu'
    rw [show u / 2 / 2 ^ n = u / 2 ^ (n + 1) by rw [div_div, pow_succ, mul_comm]] at h2
    have e1 : (2 : ℝ) ^ (n + 1) * gap c x (u / 2 ^ (n + 1)) =
        2 * (2 ^ n * gap c x (u / 2 ^ (n + 1))) := by rw [pow_succ]; ring
    have e2 : 64 * (s : ℝ) * L ^ 2 * (u / 2) ^ 2 = 16 * s * L ^ 2 * u ^ 2 := by ring
    rw [e1]
    linarith

/-- "Iteration at zero": `F(u) ≤ u m + 64 s L₀² u²` for `|u| ≤ 1/(8 L₀ √s)`. -/
theorem gap_le (hc : ∑ k, c k ^ 2 = 1) (hL : 0 < L) (hs : 1 ≤ s)
    (hvar : ∀ u : ℝ, |u| ≤ 1 / (4 * L) →
      mgf c x (2 * u) - mgf c x u ^ 2 ≤ 64 * s * L ^ 2 * u ^ 2 * mgf c x (2 * u))
    {u : ℝ} (hu : |u| ≤ 1 / (8 * L * √s)) :
    gap c x u ≤ 64 * s * L ^ 2 * u ^ 2 := by
  set S := ∑ k, c k ^ 2 * x k ^ 2 with hS
  set B := ∑ k, |x k| with hB
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  have hxB : ∀ k, |x k| ≤ B := fun k =>
    Finset.single_le_sum (f := fun k => |x k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|u| * B + u ^ 2 * S / δ) one_lt_two
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hA : 0 ≤ |u| * B := mul_nonneg (abs_nonneg u) hB0
  have hD : 0 ≤ u ^ 2 * S / δ := by positivity
  set h := u / 2 ^ n with hh
  have hhx : ∀ k, |h * x k| ≤ 1 := by
    intro k
    rw [abs_mul, hh, abs_div, abs_of_pos h2n, div_mul_eq_mul_div, div_le_one h2n]
    calc |u| * |x k| ≤ |u| * B := mul_le_mul_of_nonneg_left (hxB k) (abs_nonneg u)
      _ ≤ 2 ^ n := by linarith
  have h1 := gap_le_sq hc hhx
  have h2 : 2 ^ n * gap c x h ≤ δ := by
    have e : 2 ^ n * (h ^ 2 * S) = u ^ 2 * S / 2 ^ n := by
      rw [hh]; field_simp
    have e2 : u ^ 2 * S / 2 ^ n ≤ δ := by
      rw [div_le_iff₀ h2n]
      have : u ^ 2 * S / δ ≤ 2 ^ n := by linarith
      rw [div_le_iff₀ hδ] at this
      linarith
    calc 2 ^ n * gap c x h ≤ 2 ^ n * (h ^ 2 * S) := mul_le_mul_of_nonneg_left h1 h2n.le
      _ = u ^ 2 * S / 2 ^ n := e
      _ ≤ δ := e2
  have h3 := gap_le_pow hc hL hs hvar n u hu
  linarith

/-- **(5.6)** from the variance bound, by exponential Markov at `u = ±1/(8 L₀ √s)`: if
`φ(2u) - φ(u)² ≤ 64 s L₀² u² φ(2u)` for `|u| ≤ 1/(4 L₀)`, then for `a ≥ 0`,
`∑_{|x_k - m| > a} c_k² ≤ 2 exp(1 - a/(8 L₀ √s))`, `m = ∑ c_k² x_k`. -/
theorem tail_of_variance (hc : ∑ k, c k ^ 2 = 1) (hL : 0 < L) (hs : 1 ≤ s)
    (hvar : ∀ u : ℝ, |u| ≤ 1 / (4 * L) →
      mgf c x (2 * u) - mgf c x u ^ 2 ≤ 64 * s * L ^ 2 * u ^ 2 * mgf c x (2 * u))
    (a : ℝ) :
    ∑ k, (if a < |x k - ∑ l, c l ^ 2 * x l| then c k ^ 2 else 0) ≤
      2 * exp (1 - a / (8 * L * √s)) := by
  set m := ∑ l, c l ^ 2 * x l with hm
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsq : 0 < √(s : ℝ) := sqrt_pos.2 (by linarith)
  have hsq2 : √(s : ℝ) ^ 2 = s := sq_sqrt (by linarith)
  set u₀ := 1 / (8 * L * √s) with hu₀
  have hu₀0 : 0 < u₀ := by positivity
  have hK : 64 * s * L ^ 2 * u₀ ^ 2 = 1 := by
    rw [hu₀, div_pow, mul_pow, mul_pow, hsq2]
    field_simp
    ring
  have hG₁ : gap c x u₀ ≤ 1 := by
    have := gap_le hc hL hs hvar (u := u₀) (by rw [abs_of_pos hu₀0])
    linarith
  have hG₂ : gap c x (-u₀) ≤ 1 := by
    have := gap_le hc hL hs hvar (u := -u₀) (by rw [abs_neg, abs_of_pos hu₀0])
    rw [neg_sq] at this
    linarith
  -- the two exponential moments
  have hφ₁ := mgf_pos x hc u₀
  have hφ₂ := mgf_pos x hc (-u₀)
  have hE₁ : ∑ k, c k ^ 2 * exp (u₀ * (x k - m) - u₀ * a) = exp (gap c x u₀ - u₀ * a) := by
    have : ∀ k, c k ^ 2 * exp (u₀ * (x k - m) - u₀ * a) =
        exp (-(u₀ * m) - u₀ * a) * (c k ^ 2 * exp (u₀ * x k)) := by
      intro k
      rw [← mul_assoc, mul_comm _ (c k ^ 2), mul_assoc, ← exp_add]
      ring_nf
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, ← mgf_def, gap,
      ← exp_log hφ₁]
    rw [← exp_add, exp_log hφ₁, ← hm]
    congr 1
    ring
  have hE₂ : ∑ k, c k ^ 2 * exp (-u₀ * (x k - m) - u₀ * a) = exp (gap c x (-u₀) - u₀ * a) := by
    have : ∀ k, c k ^ 2 * exp (-u₀ * (x k - m) - u₀ * a) =
        exp (u₀ * m - u₀ * a) * (c k ^ 2 * exp (-u₀ * x k)) := by
      intro k
      rw [← mul_assoc, mul_comm _ (c k ^ 2), mul_assoc, ← exp_add]
      ring_nf
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, ← mgf_def, gap,
      ← exp_log hφ₂]
    rw [← exp_add, exp_log hφ₂, ← hm]
    congr 1
    ring
  -- the indicator bound
  have hind : ∀ k, (if a < |x k - m| then c k ^ 2 else 0) ≤
      c k ^ 2 * exp (u₀ * (x k - m) - u₀ * a) + c k ^ 2 * exp (-u₀ * (x k - m) - u₀ * a) := by
    intro k
    have h0 : 0 ≤ c k ^ 2 := by positivity
    split_ifs with hk
    · rcases lt_abs.1 hk with hk | hk
      · have : 1 ≤ exp (u₀ * (x k - m) - u₀ * a) := by
          apply one_le_exp
          nlinarith
        nlinarith [exp_pos (-u₀ * (x k - m) - u₀ * a)]
      · have : 1 ≤ exp (-u₀ * (x k - m) - u₀ * a) := by
          apply one_le_exp
          nlinarith
        nlinarith [exp_pos (u₀ * (x k - m) - u₀ * a)]
    · positivity
  calc ∑ k, (if a < |x k - m| then c k ^ 2 else 0)
      ≤ ∑ k, (c k ^ 2 * exp (u₀ * (x k - m) - u₀ * a) +
          c k ^ 2 * exp (-u₀ * (x k - m) - u₀ * a)) := Finset.sum_le_sum fun k _ => hind k
    _ = exp (gap c x u₀ - u₀ * a) + exp (gap c x (-u₀) - u₀ * a) := by
      rw [Finset.sum_add_distrib, hE₁, hE₂]
    _ ≤ exp (1 - u₀ * a) + exp (1 - u₀ * a) := by
      gcongr
    _ = 2 * exp (1 - a / (8 * L * √s)) := by
      rw [hu₀, one_div_mul_eq_div]
      ring

end Doubling

end CommunicationComplexity.SubpolyRank.Samples.Concentration
