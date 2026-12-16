import CommunicationComplexity.Bounds.SubpolyRank.Local.Basic

/-!
# §6.3: numerical facts for the parameters

The numerical side of `Local/Assembly.lean`: bounds on `e`, `ln 2000`, `e^{13}`, the parameter
`ℓ = log₂(16 + r² + n)` (`four_le_lg`, `le_two_pow_ceil_lg`, `log_le_lg`), the lower bound
`exp(-(13 + s ln(x+1))) ≤ 1/(300000 (x+1)^s)` for the masses of `CouplingMass` and
`ClusterBound`, and `final_arith`, the comparison of the total cost with
`300000((1+a)ℓ⁴ + (1+M²)ℓ³ + ℓ ln(1/c))`.
-/

namespace CommunicationComplexity.SubpolyRank.Local

theorem exp_one_sub_one_le_two : Real.exp 1 - 1 ≤ 2 := by
  have := Real.exp_one_lt_d9
  linarith

theorem exp_one_sub_one_nonneg : 0 ≤ Real.exp 1 - 1 := by
  have := Real.add_one_le_exp (1 : ℝ)
  linarith

theorem pow_le_exp_nat (k : ℕ) : (2.7 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith) k

theorem log_two_thousand_le : Real.log 2000 ≤ 8 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := pow_le_exp_nat 8
  norm_num at this ⊢
  linarith

theorem log_two_thousand_nonneg : 0 ≤ Real.log 2000 :=
  Real.log_nonneg (by norm_num)

/-- `exp(-(13 + s ln(x+1))) ≤ 1/(300000 (x+1)^s)`. -/
theorem exp_neg_le_inv (x s : ℕ) :
    Real.exp (-(13 + s * Real.log ((x : ℝ) + 1))) ≤ 1 / (300000 * ((x : ℝ) + 1) ^ s) := by
  have hx : (0 : ℝ) < x + 1 := by positivity
  have h1 : Real.exp (s * Real.log ((x : ℝ) + 1)) = ((x : ℝ) + 1) ^ s := by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  have h13 : (300000 : ℝ) ≤ Real.exp 13 := by
    have := pow_le_exp_nat 13
    norm_num at this ⊢
    linarith
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, h1, one_div, mul_inv]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (Real.exp_pos 13) (by norm_num)).2 h13)
    (by positivity)

theorem four_le_lg (r n : ℕ) : 4 ≤ lg r n := by
  rw [lg, Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have : (0 : ℝ) ≤ (r : ℝ) ^ 2 + n := by positivity
  norm_num
  linarith

theorem le_two_pow_ceil_lg (r n : ℕ) :
    16 + (r : ℝ) ^ 2 + n ≤ (2 : ℝ) ^ ⌈lg r n⌉₊ := by
  have h := (Real.logb_le_iff_le_rpow (b := 2) (x := 16 + (r : ℝ) ^ 2 + n)
    (y := (⌈lg r n⌉₊ : ℝ)) (by norm_num) (by positivity)).1 (Nat.le_ceil _)
  rwa [Real.rpow_natCast] at h

theorem ceil_lg_le (r n : ℕ) : (⌈lg r n⌉₊ : ℝ) ≤ lg r n + 1 :=
  (Nat.ceil_lt_add_one (by linarith [four_le_lg r n])).le

theorem log_le_lg {r n : ℕ} {x : ℝ} (hx : 0 < x) (hxN : x ≤ 16 + (r : ℝ) ^ 2 + n) :
    Real.log x ≤ lg r n := by
  have hN : (0 : ℝ) < 16 + (r : ℝ) ^ 2 + n := by positivity
  have h1 : Real.log (16 + (r : ℝ) ^ 2 + n) = lg r n * Real.log 2 := by
    rw [lg, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  have h2 := Real.log_two_lt_d9
  have h3 := four_le_lg r n
  have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc Real.log x ≤ Real.log (16 + (r : ℝ) ^ 2 + n) := Real.log_le_log hx hxN
    _ = lg r n * Real.log 2 := h1
    _ ≤ lg r n * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = lg r n := mul_one _

/-- **The total cost.** With `m = 140(K+3)` anchors, `K ≤ ℓ + 1`, the step cost `13 + s L₂` with
`s ≤ 20(2K+5)a(2K+7) + 9`, the cluster cost `13 + s' L₁` with `s' ≤ 32(2K+5)(M+1)² + 9`, and
`L₁, L₂ ≤ ℓ`: `1 + m(13 + s'L₁) + 2m(ln(1/c) + 13 + sL₂) ≤ 300000((1+a)ℓ⁴ + (1+M²)ℓ³ + ℓ ln(1/c))`.
-/
theorem final_arith {ℓ a M Lc K s s' L₁ L₂ : ℝ} (hℓ : 4 ≤ ℓ) (ha : 1 ≤ a) (hLc : 0 ≤ Lc)
    (hK0 : 0 ≤ K) (hK : K ≤ ℓ + 1) (hs0 : 0 ≤ s)
    (hs : s ≤ 20 * ((2 * K + 5) * a * (2 * K + 7)) + 9) (hs'0 : 0 ≤ s')
    (hs' : s' ≤ 32 * ((2 * K + 5) * (M + 1) ^ 2) + 9) (hL₁ : 0 ≤ L₁) (hL₁ℓ : L₁ ≤ ℓ)
    (hL₂ : 0 ≤ L₂) (hL₂ℓ : L₂ ≤ ℓ) :
    1 + 140 * (K + 3) * (13 + s' * L₁) + 2 * (140 * (K + 3)) * (Lc + 13 + s * L₂) ≤
      300000 * ((1 + a) * ℓ ^ 4 + (1 + M ^ 2) * ℓ ^ 3 + ℓ * Lc) := by
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hd : 2 * K + 5 ≤ 4 * ℓ := by linarith
  have hl : 2 * K + 7 ≤ 5 * ℓ := by linarith
  have hm : 140 * (K + 3) ≤ 280 * ℓ := by linarith
  have hdl : (2 * K + 5) * (2 * K + 7) ≤ 4 * ℓ * (5 * ℓ) :=
    mul_le_mul hd hl (by linarith) (by linarith)
  have htl : (2 * K + 5) * a * (2 * K + 7) ≤ 20 * a * ℓ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hdl (by linarith : (0 : ℝ) ≤ a)
    nlinarith
  have hs2 : s ≤ 400 * a * ℓ ^ 2 + 9 := by linarith
  set u : ℝ := 1 + M ^ 2 with hu
  have hu1 : 1 ≤ u := by nlinarith
  have hM2 : (M + 1) ^ 2 ≤ 2 * u := by nlinarith [sq_nonneg (M - 1)]
  have hdM : (2 * K + 5) * (M + 1) ^ 2 ≤ 4 * ℓ * (2 * u) :=
    mul_le_mul hd hM2 (sq_nonneg _) (by linarith)
  have hs'2 : s' ≤ 256 * ℓ * u + 9 := by linarith
  have hsL : s * L₂ ≤ (400 * a * ℓ ^ 2 + 9) * ℓ := mul_le_mul hs2 hL₂ℓ hL₂ (by positivity)
  have hs'L : s' * L₁ ≤ (256 * ℓ * u + 9) * ℓ :=
    mul_le_mul hs'2 hL₁ℓ hL₁ (by positivity)
  have hsmall : 13 + 9 * ℓ ≤ 4 * ℓ ^ 2 := by nlinarith
  have hsmall3 : 13 + 9 * ℓ ≤ ℓ ^ 3 := by nlinarith
  have hT1 : 140 * (K + 3) * (13 + s' * L₁) ≤ 280 * ℓ * (260 * ℓ ^ 2 * u) := by
    refine mul_le_mul hm ?_ (by positivity) (by positivity)
    have : 4 * ℓ ^ 2 ≤ 4 * ℓ ^ 2 * u := le_mul_of_one_le_right (by positivity) hu1
    nlinarith
  have hT2 : 140 * (K + 3) * (Lc + 13 + s * L₂) ≤ 280 * ℓ * (Lc + 401 * (1 + a) * ℓ ^ 3) := by
    refine mul_le_mul hm ?_ (by positivity) (by positivity)
    have h1 : 13 + 9 * ℓ ≤ (1 + a) * ℓ ^ 3 := by
      have : ℓ ^ 3 ≤ (1 + a) * ℓ ^ 3 := le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    have h2 : 400 * a * ℓ ^ 3 ≤ 400 * (1 + a) * ℓ ^ 3 := by
      have : 0 ≤ ℓ ^ 3 := by positivity
      nlinarith
    nlinarith
  have h4 : 1 ≤ (1 + a) * ℓ ^ 4 := by
    have : 1 ≤ ℓ ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  nlinarith

end CommunicationComplexity.SubpolyRank.Local

/-! ### The thresholds `H_u = 4N (95/96)^u + 1/(16N)` -/

namespace CommunicationComplexity.SubpolyRank.Local

/-- The drop of the thresholds: `47/48 · H_u ≤ 99/100 · H_{u+1}`. -/
theorem thr_drop {N η : ℝ} (hN : 0 ≤ N) (hη : 0 ≤ η) (u : ℕ) :
    47 / 48 * (4 * N * (95 / 96 : ℝ) ^ u + η) ≤
      99 / 100 * (4 * N * (95 / 96 : ℝ) ^ (u + 1) + η) := by
  have h0 : 0 ≤ 4 * N * (95 / 96 : ℝ) ^ u := by positivity
  rw [pow_succ]
  nlinarith

/-- The floor of the thresholds absorbs `4r/Λ` for `Λ = 100 N²`. -/
theorem thr_floor_lam {N Y r : ℝ} (hN : 0 < N) (hrN : r ≤ N) (hY : 0 ≤ Y) :
    4 * r / (100 * N ^ 2) ≤ 99 / 100 * (Y + 1 / (16 * N)) := by
  rw [div_le_iff₀ (by positivity)]
  have h1 : 1 / (16 * N) * (100 * N ^ 2) = 100 * N / 16 := by field_simp
  have h2 : 0 ≤ Y * (100 * N ^ 2) := by positivity
  nlinarith

/-- `(1/2)^K · N ≤ 1` when `N ≤ 2^K`. -/
theorem half_pow_mul_le {N : ℝ} {K : ℕ} (hNK : N ≤ (2 : ℝ) ^ K) : (1 / 2 : ℝ) ^ K * N ≤ 1 := by
  have h : (1 / 2 : ℝ) ^ K * (2 : ℝ) ^ K = 1 := by rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ K * N ≤ (1 / 2 : ℝ) ^ K * (2 : ℝ) ^ K :=
        mul_le_mul_of_nonneg_left hNK (by positivity)
    _ = 1 := h

/-- The floor of the thresholds absorbs the tail `2 · 2^{-l} · 2N` for `l = 2K + 7`. -/
theorem thr_floor_tail {N Y : ℝ} {K : ℕ} (hN : 0 < N) (hNK : N ≤ (2 : ℝ) ^ K) (hY : 0 ≤ Y) :
    2 * (1 / 2 : ℝ) ^ (2 * K + 7) * (2 * N) ≤ 99 / 100 * (Y + 1 / (16 * N)) := by
  set q : ℝ := (1 / 2 : ℝ) ^ K with hq
  have hq0 : 0 ≤ q := by positivity
  have hqN := half_pow_mul_le hNK
  have hpow : (1 / 2 : ℝ) ^ (2 * K + 7) = q ^ 2 / 128 := by rw [hq]; ring
  have hq1 : q ≤ 1 / N := by rw [le_div_iff₀ hN]; linarith
  rw [hpow]
  calc 2 * (q ^ 2 / 128) * (2 * N) = q * (q * N) / 32 := by ring
    _ ≤ q * 1 / 32 := by gcongr
    _ ≤ 1 / N / 32 := by gcongr; linarith
    _ = 50 / 100 * (1 / (16 * N)) := by field_simp; norm_num
    _ ≤ 99 / 100 * (Y + 1 / (16 * N)) := by
        have : 0 ≤ 1 / (16 * N) := by positivity
        nlinarith

/-- The last threshold: `H_m ≤ 1/(8N)` for `m = 140(K + 3)`. -/
theorem thr_last {N : ℝ} {K : ℕ} (hN : 0 < N) (hNK : N ≤ (2 : ℝ) ^ K) :
    4 * N * (95 / 96 : ℝ) ^ (140 * (K + 3)) + 1 / (16 * N) ≤ 1 / (8 * N) := by
  set q : ℝ := (1 / 2 : ℝ) ^ K with hq
  have hq0 : 0 ≤ q := by positivity
  have hqN := half_pow_mul_le hNK
  have h140 : (95 / 96 : ℝ) ^ 140 ≤ 1 / 4 := by norm_num
  have hp : (95 / 96 : ℝ) ^ (140 * (K + 3)) ≤ q ^ 2 / 64 := by
    rw [pow_mul]
    calc ((95 / 96 : ℝ) ^ 140) ^ (K + 3) ≤ (1 / 4 : ℝ) ^ (K + 3) :=
          pow_le_pow_left₀ (by positivity) h140 _
      _ = q ^ 2 / 64 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, hq, ← pow_mul]; ring
  have hq1 : q ≤ 1 / N := by rw [le_div_iff₀ hN]; linarith
  have h1 : 4 * N * (95 / 96 : ℝ) ^ (140 * (K + 3)) ≤ 1 / (16 * N) := by
    calc 4 * N * (95 / 96 : ℝ) ^ (140 * (K + 3)) ≤ 4 * N * (q ^ 2 / 64) := by gcongr
      _ = q * (q * N) / 16 := by ring
      _ ≤ q * 1 / 16 := by gcongr
      _ ≤ 1 / N / 16 := by gcongr; linarith
      _ = 1 / (16 * N) := by field_simp
  have h2 : 1 / (16 * N) + 1 / (16 * N) = 1 / (8 * N) := by field_simp; ring
  generalize (95 / 96 : ℝ) ^ (140 * (K + 3)) = P at h1 ⊢
  linarith

/-- **Constancy, numerically**: `H_m (4r + Λ m δ²) < 4` for `Λ = 100N²`, `m = 140(K+3)`,
`δ² = 8(r+1) 16^{-d}`, `d = 2K + 5`, `r + 1 ≤ N ≤ 2^K`. -/
theorem const_arith {N r : ℝ} {K : ℕ} (hN : 0 < N) (hNK : N ≤ (2 : ℝ) ^ K) (hr0 : 0 ≤ r)
    (hrN : r + 1 ≤ N) :
    (4 * N * (95 / 96 : ℝ) ^ (140 * (K + 3)) + 1 / (16 * N)) *
      (4 * r + 100 * N ^ 2 * ((140 * (K + 3) : ℕ) : ℝ) *
        (8 * (r + 1) * (1 / 16 : ℝ) ^ (2 * K + 5))) < 4 := by
  have hH := thr_last hN hNK
  set q : ℝ := (1 / 2 : ℝ) ^ K with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hqN := half_pow_mul_le hNK
  have hqr : q * (r + 1) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hrN hq0) hqN
  have hK8 : ((K : ℝ) + 3) ≤ 8 * (2 : ℝ) ^ K := by
    have h := (K + 3).lt_two_pow_self
    have h' : ((K + 3 : ℕ) : ℝ) ≤ ((2 ^ (K + 3) : ℕ) : ℝ) := by exact_mod_cast h.le
    push_cast at h'
    rw [pow_add] at h'
    linarith
  have hqm : q * ((140 * (K + 3) : ℕ) : ℝ) ≤ 1120 := by
    push_cast
    have h2 : q * (2 : ℝ) ^ K = 1 := by rw [hq, ← mul_pow]; norm_num
    nlinarith
  have hpow : (1 / 16 : ℝ) ^ (2 * K + 5) = q ^ 8 / 1048576 := by
    rw [show (1 / 16 : ℝ) = (1 / 2) ^ 4 by norm_num, ← pow_mul, hq, ← pow_mul]; ring
  set m : ℝ := ((140 * (K + 3) : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hrest : 1 / (8 * N) * (100 * N ^ 2 * m * (8 * (r + 1) * (q ^ 8 / 1048576))) ≤ 1 := by
    have e : 1 / (8 * N) * (100 * N ^ 2 * m * (8 * (r + 1) * (q ^ 8 / 1048576))) =
        100 / 1048576 * (q * N) * (q * m) * (q * (r + 1)) * q ^ 5 := by
      field_simp
    rw [e]
    have h5 : q ^ 5 ≤ 1 := pow_le_one₀ hq0 hq1
    have hqN0 : 0 ≤ q * N := by positivity
    have hqm0 : 0 ≤ q * m := by positivity
    have hqr0 : 0 ≤ q * (r + 1) := by positivity
    calc 100 / 1048576 * (q * N) * (q * m) * (q * (r + 1)) * q ^ 5
        ≤ 100 / 1048576 * 1 * 1120 * 1 * 1 := by gcongr
      _ ≤ 1 := by norm_num
  have hfirst : 1 / (8 * N) * (4 * r) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hX0 : 0 ≤ 4 * r + 100 * N ^ 2 * m * (8 * (r + 1) * (q ^ 8 / 1048576)) := by positivity
  rw [hpow]
  calc (4 * N * (95 / 96 : ℝ) ^ (140 * (K + 3)) + 1 / (16 * N)) *
        (4 * r + 100 * N ^ 2 * m * (8 * (r + 1) * (q ^ 8 / 1048576)))
      ≤ 1 / (8 * N) * (4 * r + 100 * N ^ 2 * m * (8 * (r + 1) * (q ^ 8 / 1048576))) :=
        mul_le_mul_of_nonneg_right hH hX0
    _ = 1 / (8 * N) * (4 * r) +
        1 / (8 * N) * (100 * N ^ 2 * m * (8 * (r + 1) * (q ^ 8 / 1048576))) := by ring
    _ < 4 := by linarith

end CommunicationComplexity.SubpolyRank.Local
