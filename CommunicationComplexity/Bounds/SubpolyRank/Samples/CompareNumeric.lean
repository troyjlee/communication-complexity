import CommunicationComplexity.Bounds.SubpolyRank.Samples.Pins

/-!
# §5.5 (comparing the two experiments): the numerical conditions

The scalar inequalities behind "for κ large enough" in §5.5 of Luo's *A Subpolynomial Bound for
the Log-Rank Problem* (Hexagon 2612.02635v1), in the variable `x = ln κ`.

* `Good x`: three explicit conditions (`x ≥ 20000`, `224000 x ≤ e^{3x/128}`,
  `2 · 2002² x³ ≤ e^{31x/64}`); `eventually_good`: they hold for all large `x`.
* `conc_bound`: the concentration error (line 1093) is at most `1/4`: with
  `h = t x / 1000`, `t ≥ e^{x/16}` and `L₀ ∈ [x, 3.2·10⁻⁷ x² + x]`, the two tails of the pin
  `TailBound`, weighted by `(15/16)^{1 - δ⁻¹}` (the pin `SymmBound` at `t = 4l`), sum to at most
  `1/4`.
* `final_bound`: the final comparison of §5.5 (after (5.7)): the moment estimate (the bound of
  (5.7) after the moment step), multiplied by the factors `δ^{-l}`, `(1-ε)^{-2t}` and `e^{5h}` of
  the comparison that follows it, is smaller than `(4 J N_b²)⁻¹`. This is not (5.7) itself, which
  ends with `κ^{-0.65 l}`. The exponent of `κ` per factor of `l` is
  `1/128 + 1/50 + 1/4 + 1/32 - 1 < -0.69`.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Compare

open Real

/-- **The asymptotic conditions** on `x = ln κ`. -/
structure Good (x : ℝ) : Prop where
  x_ge : 20000 ≤ x
  conc : 224000 * x ≤ Real.exp (3 * x / 128)
  final : 2 * 2002 ^ 2 * x ^ 3 ≤ Real.exp (31 * x / 64)

/-- `Good x` holds for all large `x`. -/
theorem eventually_good : ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → Good x := by
  have h1 := (isLittleO_pow_exp_pos_mul_atTop 1 (b := 3 / 128) (by norm_num)).def
    (c := 1 / 224000) (by norm_num)
  have h2 := (isLittleO_pow_exp_pos_mul_atTop 3 (b := 31 / 64) (by norm_num)).def
    (c := 1 / (2 * 2002 ^ 2)) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp
    ((h1.and h2).and (Filter.eventually_ge_atTop (20000 : ℝ)))
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := hx₀ x hx
  have hx0 : 0 ≤ x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos (exp_pos _)] at a1 a2
  refine ⟨a3, ?_, ?_⟩
  · have e : 3 * x / 128 = 3 / 128 * x := by ring
    rw [e]
    rw [pow_one] at a1
    linarith
  · have e : 31 * x / 64 = 31 / 64 * x := by ring
    rw [e]
    linarith

theorem exp_five_ge : (48 : ℝ) ≤ Real.exp 5 := by
  have h := Real.add_one_le_exp (5 / 16)
  have h5 : Real.exp 5 = Real.exp (5 / 16) ^ 16 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h5]
  calc (48 : ℝ) ≤ (5 / 16 + 1) ^ 16 := by norm_num
    _ ≤ Real.exp (5 / 16) ^ 16 := pow_le_pow_left₀ (by norm_num) h 16

/-- `(15/16)^{1 - X} ≤ e^X` for `X ≥ 1`. -/
theorem rpow_15_16_le {X : ℝ} (hX : 1 ≤ X) : (15 / 16 : ℝ) ^ (1 - X) ≤ Real.exp X := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine Real.exp_le_exp.mpr ?_
  have h := Real.one_sub_inv_le_log_of_pos (x := 15 / 16) (by norm_num)
  norm_num at h
  nlinarith

/-- **The concentration error** (line 1093) is at most `1/4`. -/
theorem conc_bound {x L₀ X : ℝ} (hG : Good x) (hL : x ≤ L₀) (hLmax : L₀ ≤ 3.2e-7 * x ^ 2 + x)
    (hX : X = Real.exp (x / 128)) {t : ℕ} (ht : Real.exp (x / 16) ≤ t) {e1 e2 : ℝ}
    (he1 : e1 ≤ 2 * (2 * Real.exp (1 - (t * x / 1000) / 2 / (8 * L₀ * Real.sqrt t))))
    (he2 : e2 ≤ 2 * Real.exp (1 - (t * x / 1000) / (8 * L₀ * Real.sqrt ((t + t : ℕ) : ℝ))))
    (he1' : 0 ≤ e1) (he2' : 0 ≤ e2) :
    (15 / 16 : ℝ) ^ (1 - X) * (2 * e1 + 2 * e2) ≤ 1 / 4 := by
  have hx := hG.x_ge
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L₀ := by linarith
  have hX1 : 1 ≤ X := by rw [hX]; exact Real.one_le_exp (by positivity)
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (exp_pos _) ht
  set s := Real.sqrt t with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr ht0
  have hss : s * s = t := Real.mul_self_sqrt ht0.le
  have hsx : Real.exp (x / 32) ≤ s := by
    rw [hs, Real.le_sqrt (exp_pos _).le ht0.le, ← Real.exp_nat_mul]
    calc Real.exp ((2 : ℕ) * (x / 32)) = Real.exp (x / 16) := by congr 1; push_cast; ring
      _ ≤ t := ht
  set g := s * x / (16000 * L₀) with hg
  -- the two exponents are at least `g`
  have k1 : (t * x / 1000) / 2 / (8 * L₀ * s) = g := by
    rw [hg, ← hss]
    field_simp
    ring
  have hst : Real.sqrt ((t + t : ℕ) : ℝ) ≤ 2 * s := by
    have h2s : 2 * s = Real.sqrt ((2 * s) * (2 * s)) := (Real.sqrt_mul_self (by positivity)).symm
    rw [h2s]
    refine Real.sqrt_le_sqrt ?_
    push_cast
    nlinarith
  have hst0 : 0 < Real.sqrt ((t + t : ℕ) : ℝ) := Real.sqrt_pos.mpr (by push_cast; linarith)
  have k2 : g ≤ (t * x / 1000) / (8 * L₀ * Real.sqrt ((t + t : ℕ) : ℝ)) := by
    rw [← k1, div_div, div_le_div_iff_of_pos_left (div_pos (mul_pos ht0 hx0) (by norm_num))
      (by positivity) (by positivity)]
    nlinarith
  -- `g ≥ X + 6`
  have hgX : X + 6 ≤ g := by
    rw [hg, le_div_iff₀ (by positivity)]
    have hc := hG.conc
    have hsplit : Real.exp (x / 32) = Real.exp (3 * x / 128) * X := by
      rw [hX, ← Real.exp_add]
      congr 1
      ring
    have hL2 : L₀ ≤ 2 * x ^ 2 := by nlinarith
    calc (X + 6) * (16000 * L₀) ≤ 7 * X * (16000 * (2 * x ^ 2)) := by
          have : X + 6 ≤ 7 * X := by linarith
          exact mul_le_mul this (by linarith) (by positivity) (by positivity)
      _ = 224000 * x * X * x := by ring
      _ ≤ Real.exp (3 * x / 128) * X * x := by
          have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ X * x)
          linarith
      _ = Real.exp (x / 32) * x := by rw [hsplit]
      _ ≤ s * x := mul_le_mul_of_nonneg_right hsx hx0.le
  -- the errors
  have hE : 2 * e1 + 2 * e2 ≤ 12 * Real.exp (1 - g) := by
    have a1 : Real.exp (1 - (t * x / 1000) / 2 / (8 * L₀ * s)) = Real.exp (1 - g) := by rw [k1]
    have a2 : Real.exp (1 - (t * x / 1000) / (8 * L₀ * Real.sqrt ((t + t : ℕ) : ℝ))) ≤
        Real.exp (1 - g) := Real.exp_le_exp.mpr (by linarith)
    rw [a1] at he1
    linarith
  have hfin : Real.exp X * (12 * Real.exp (1 - g)) ≤ 1 / 4 := by
    have : Real.exp X * Real.exp (1 - g) ≤ Real.exp (-5) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h5 := exp_five_ge
    have h5' : Real.exp (-5) * Real.exp 5 = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [exp_pos (-5)]
  calc (15 / 16 : ℝ) ^ (1 - X) * (2 * e1 + 2 * e2) ≤ Real.exp X * (12 * Real.exp (1 - g)) :=
        mul_le_mul (rpow_15_16_le hX1) hE (by positivity) (exp_pos _).le
    _ ≤ 1 / 4 := hfin

/-- **The final comparison** of §5.5: the moment estimate behind (5.7), multiplied by the
factors `δ^{-l}` (here `X^l`), `(1-ε)^{-2t}` (here `c`) and `e^{5h}` (here `E5`) of the comparison
that follows (5.7), is below `(4 J N_b²)⁻¹`. -/
theorem final_bound {x : ℝ} (hG : Good x) {J : ℕ} (hJ1 : 1 ≤ J) (hJ : (J : ℝ) ≤ x / 8)
    {Nb : ℝ} (hNb1 : 1 ≤ Nb) (hNb : Nb ≤ 2002 * x) {l : ℕ} (hl1 : 1 ≤ l)
    (hl : (l : ℝ) ≤ Real.exp (x / 4)) {X c E5 D2 D4 K ε : ℝ} (hX : X = Real.exp (x / 128))
    (hc : c = ((1 - Real.exp (-x)) ^ (8 * l))⁻¹) (hE5 : E5 = Real.exp (l * x / 50))
    (hD2 : D2 = Real.exp (x / 64)) (hD4 : D4 = Real.exp (x / 32)) (hK : K = Real.exp x)
    (hε : ε = Real.exp (-x)) :
    X ^ l * (c * E5 * (2 * D2 * (l * (64 * D4 / K) + 2 * ε) ^ l)) < 1 / J / Nb ^ 2 / 4 := by
  subst hX hc hE5 hD2 hD4 hK hε
  have hx := hG.x_ge
  have hx0 : 0 < x := by linarith
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  set u := Real.exp (-x) with hu
  have hu0 : 0 < u := exp_pos _
  have hu16 : u ≤ 1 / 16 := by
    have h1 := Real.add_one_le_exp x
    have h2 : u * Real.exp x = 1 := by rw [hu, ← Real.exp_add]; norm_num
    nlinarith
  -- `(1 - u)^{-8} ≤ 2`
  have hq : ((1 - u) ^ 8)⁻¹ ≤ 2 := by
    have h1 := one_add_mul_le_pow (a := -u) (by linarith) 8
    rw [inv_le_comm₀ (pow_pos (by linarith) 8) (by norm_num)]
    push_cast at h1
    linarith
  -- the factor per power of `l`
  set F := Real.exp (x / 128) * ((1 - u) ^ 8)⁻¹ * Real.exp (x / 50) *
    (l * (64 * Real.exp (x / 32) / Real.exp x) + 2 * u) with hF
  have hF0 : 0 ≤ F := by
    have h1u : 0 < (1 - u) ^ 8 := pow_pos (by linarith) 8
    exact mul_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (inv_nonneg.mpr h1u.le))
      (exp_pos _).le) (add_nonneg (by positivity) (by linarith))
  have hsplit : Real.exp (x / 128) ^ l * (((1 - u) ^ (8 * l))⁻¹ * Real.exp (l * x / 50) *
      (2 * Real.exp (x / 64) * (l * (64 * Real.exp (x / 32) / Real.exp x) + 2 * u) ^ l)) =
      2 * Real.exp (x / 64) * F ^ l := by
    have e1 : Real.exp (l * x / 50) = Real.exp (x / 50) ^ l := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [e1, pow_mul, ← inv_pow, hF, mul_pow, mul_pow, mul_pow]
    ring
  have hdiv : 64 * Real.exp (x / 32) / Real.exp x = 64 * Real.exp (x / 32) * u := by
    rw [hu, Real.exp_neg, div_eq_mul_inv]
  have hFle : F ≤ Real.exp (-(x / 2)) := by
    have hin : l * (64 * Real.exp (x / 32) / Real.exp x) + 2 * u ≤
        66 * Real.exp (x / 4) * Real.exp (x / 32) * u := by
      rw [hdiv]
      have h1 : 1 ≤ Real.exp (x / 32) := Real.one_le_exp (by positivity)
      have h2 : 2 * u ≤ 2 * l * Real.exp (x / 32) * u := by
        have : 1 ≤ l * Real.exp (x / 32) := by nlinarith
        nlinarith
      have h3 : (l : ℝ) * Real.exp (x / 32) * u ≤ Real.exp (x / 4) * Real.exp (x / 32) * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (exp_pos _).le) hu0.le
      nlinarith
    have hexp : Real.exp (x / 128) * Real.exp (x / 50) * (Real.exp (x / 4) *
        Real.exp (x / 32) * u) = Real.exp (-(x / 2)) * Real.exp (-(1909375 / 10000000 * x)) := by
      simp only [hu, ← Real.exp_add]
      congr 1
      ring
    have hsmall : 132 * Real.exp (-(1909375 / 10000000 * x)) ≤ 1 := by
      have h1 := Real.add_one_le_exp (1909375 / 10000000 * x)
      have h2 : Real.exp (-(1909375 / 10000000 * x)) * Real.exp (1909375 / 10000000 * x) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [exp_pos (-(1909375 / 10000000 * x))]
    calc F ≤ Real.exp (x / 128) * 2 * Real.exp (x / 50) *
          (66 * Real.exp (x / 4) * Real.exp (x / 32) * u) := by
          rw [hF]
          have : 0 ≤ l * (64 * Real.exp (x / 32) / Real.exp x) + 2 * u :=
            add_nonneg (by positivity) (by linarith)
          gcongr
      _ = 132 * Real.exp (x / 128) * Real.exp (x / 50) *
          (Real.exp (x / 4) * Real.exp (x / 32) * u) := by ring
      _ = 132 * (Real.exp (x / 128) * Real.exp (x / 50) *
          (Real.exp (x / 4) * Real.exp (x / 32) * u)) := by ring
      _ = Real.exp (-(x / 2)) * (132 * Real.exp (-(1909375 / 10000000 * x))) := by
          rw [hexp]
          ring
      _ ≤ Real.exp (-(x / 2)) * 1 := mul_le_mul_of_nonneg_left hsmall (exp_pos _).le
      _ = Real.exp (-(x / 2)) := mul_one _
  have hFl : F ^ l ≤ Real.exp (-(x / 2)) :=
    (pow_le_pow_left₀ hF0 hFle l).trans
      (pow_le_of_le_one (exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) (by omega))
  rw [hsplit]
  -- the left side `(4 J N_b²)⁻¹`
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hfin := hG.final
  have hL : 2 * Real.exp (x / 64) * F ^ l ≤ 2 * Real.exp (-(31 * x / 64)) := by
    calc 2 * Real.exp (x / 64) * F ^ l ≤ 2 * Real.exp (x / 64) * Real.exp (-(x / 2)) :=
          mul_le_mul_of_nonneg_left hFl (by positivity)
      _ = 2 * Real.exp (-(31 * x / 64)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  refine lt_of_le_of_lt hL ?_
  rw [div_div, div_div, lt_div_iff₀ (by positivity), ← mul_assoc (J : ℝ)]
  have hNb2 : Nb ^ 2 ≤ (2002 * x) ^ 2 := pow_le_pow_left₀ (by linarith) hNb 2
  have hprod : (J : ℝ) * Nb ^ 2 * 4 ≤ x / 8 * (2002 * x) ^ 2 * 4 := by
    have : (J : ℝ) * Nb ^ 2 ≤ x / 8 * (2002 * x) ^ 2 :=
      mul_le_mul hJ hNb2 (by positivity) (by positivity)
    linarith
  have he : Real.exp (-(31 * x / 64)) * Real.exp (31 * x / 64) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (-(31 * x / 64)) := exp_pos _
  have hx3 : 0 < x ^ 3 := by positivity
  calc 2 * Real.exp (-(31 * x / 64)) * ((J : ℝ) * Nb ^ 2 * 4)
      ≤ 2 * Real.exp (-(31 * x / 64)) * (x / 8 * (2002 * x) ^ 2 * 4) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = Real.exp (-(31 * x / 64)) * (2002 ^ 2 * x ^ 3) := by ring
    _ < 1 := by nlinarith
end CommunicationComplexity.SubpolyRank.Samples.Compare
