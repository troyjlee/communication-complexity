import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins
import CommunicationComplexity.Bounds.SubpolyRank.Reduction

/-!
# Parameter facts for hypothesis (iii) (§4.2, §4.3, §4.6)

* `two_pow_mul_lL_le`: `2^m L^{10} ≤ k` for `0 < c_* ≤ 10⁻⁵` and `r ≥ kThreshold c_*`. With
  `J = ln r`, `ln k = J/E`, `m ≤ J/(E ln R)` and `ln L = D ln R = 2·10⁷ E ln(20E)`:
  `m ln 2 ≤ (J/E)/4` because `R ≥ 16`, and `10 ln L ≤ (3/4) J/E` because
  `E ≤ c_* √(J/ln J)` gives `E² ln(20E) ≤ c_*² J/2`. This is the bound `2^m/k ≤ L^{-10}` of
  line 569 ("`|θ| ≤ 2^m/k ≤ L^{-10}`").
* `theta_le`: `γ/(a t_j^E) ≤ L^{-10}` for `j ≤ m` and `a > 2^{-m}`: `γ/t_j^E = k R^{jE}/r` and
  `R^{mE} = T^E ≤ r/k²` (the definition of `m`), so `γ/(a t_j^E) ≤ 2^m/k`.
* `two_mul_le_pbu`: `2 G_{j-1} ≤ b_s` for `1 ≤ s ≤ 2D` (`G_j = D^{10} G_{j-1}`, line 830),
  `pG_succ`, `pt_eq`: `t_{j-1} = R t_j`.
* `eps_le`: with `ε = 1/(R β_s)`, `8 ε² ≤ 1` and `ε ≤ 1` for `1 ≤ s ≤ 2D` (the decay behind the
  weighted degree bound of line 603).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Third

open Heat

/-! ### The scales -/

theorem dD_cast (E : ℕ) : (dD E : ℝ) = 20 * E := by
  simp [dD]

theorem twenty_le_dD {E : ℕ} (hE : 1 ≤ E) : (20 : ℝ) ≤ dD E := by
  rw [dD_cast]
  have : (1 : ℝ) ≤ E := by exact_mod_cast hE
  linarith

theorem dD_le_rR {E : ℕ} (hE : 1 ≤ E) : (dD E : ℝ) ≤ rR E := by
  unfold rR
  exact le_self_pow₀ (by linarith [twenty_le_dD hE]) (by norm_num)

theorem rR_pos {E : ℕ} (hE : 1 ≤ E) : 0 < rR E :=
  lt_of_lt_of_le (by linarith [twenty_le_dD hE]) (dD_le_rR hE)

theorem one_le_rR {E : ℕ} (hE : 1 ≤ E) : 1 ≤ rR E :=
  le_trans (by linarith [twenty_le_dD hE]) (dD_le_rR hE)

theorem lL_pos {E : ℕ} (hE : 1 ≤ E) : 0 < lL E := by
  unfold lL
  exact pow_pos (rR_pos hE) _

/-- `ln R = 10⁶ ln D`, for `E ≥ 1` (where `D, R > 0`). -/
theorem log_rR {E : ℕ} (_hE : 1 ≤ E) : Real.log (rR E) = 10 ^ 6 * Real.log (dD E) := by
  unfold rR
  rw [Real.log_pow]
  push_cast
  ring

/-- `ln L = D ln R`, for `E ≥ 1`. -/
theorem log_lL {E : ℕ} (_hE : 1 ≤ E) : Real.log (lL E) = dD E * Real.log (rR E) := by
  unfold lL
  rw [Real.log_pow]

/-! ### `2^m L^{10} ≤ k` -/

/-- **`2^m L^{10} ≤ k`** for `0 < c_* ≤ 10⁻⁵` above the threshold of `kParam`. -/
theorem two_pow_mul_lL_le {cs : ℝ} (hcs : 0 < cs) (hcs1 : cs ≤ 1 / 100000) {r : ℕ}
    (hr : kThreshold cs ≤ r) : (2 : ℝ) ^ pm cs r * lL (pE cs r) ^ 10 ≤ pk cs r := by
  obtain ⟨he, -, hree⟩ := le_log_of_kThreshold_le hr
  have hE2 : 2 ≤ pE cs r := two_le_kFloor hcs hr
  set J := Real.log (r : ℝ) with hJ
  set E := pE cs r with hEdef
  have hJpos : 0 < J := lt_of_lt_of_le (Real.exp_pos 1) he
  have hlogJ : 1 ≤ Real.log J := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hE1 : 1 ≤ E := by omega
  have hEr : (2 : ℝ) ≤ E := by exact_mod_cast hE2
  have hE0 : (0 : ℝ) < E := by linarith
  have hk : Real.log (pk cs r) = J / E := by rw [pk_eq, Real.log_exp]
  have hk0 : 0 ≤ J / E := div_nonneg hJpos.le hE0.le
  set R := rR E with hRdef
  have hR16 : (16 : ℝ) ≤ R := le_trans (by linarith [twenty_le_dD hE1]) (dD_le_rR hE1)
  have hlogR : 4 * Real.log 2 ≤ Real.log R := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    rw [← this]
    exact Real.log_le_log (by norm_num) hR16
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogRpos : 0 < Real.log R := by linarith
  -- `m ≤ J/(E ln R)`
  have hm : (pm cs r : ℝ) ≤ J / (E * Real.log R) := by
    have hpos : 0 < (E : ℝ) * Real.log R := mul_pos hE0 hlogRpos
    unfold pm
    rw [← hJ, ← hEdef, ← hRdef]
    by_cases hx : 0 ≤ (J - 2 * Real.log (pk cs r)) / (E * Real.log R)
    · refine le_trans (Nat.floor_le hx) ?_
      rw [hk]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · rw [Nat.floor_eq_zero.2 (by linarith)]
      push_cast
      exact div_nonneg hJpos.le hpos.le
  have hm2 : (pm cs r : ℝ) * Real.log 2 ≤ J / E / 4 := by
    calc (pm cs r : ℝ) * Real.log 2 ≤ J / (E * Real.log R) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hm hlog2.le
      _ = J / E * (Real.log 2 / Real.log R) := by field_simp
      _ ≤ J / E * (1 / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ hk0
          rw [div_le_iff₀ hlogRpos]
          linarith
      _ = J / E / 4 := by ring
  -- `10 ln L ≤ (3/4) J / E`
  set y := cs * Real.sqrt (J / Real.log J) with hy
  have hy0 : 0 ≤ y := by positivity
  have hEy : (E : ℝ) ≤ y := Nat.floor_le hy0
  have hJlJ : J / Real.log J ≤ J := div_le_self hJpos.le hlogJ
  have h20E : 20 * (E : ℝ) ≤ Real.sqrt J := by
    calc 20 * (E : ℝ) ≤ 20 * y := by linarith
      _ = (20 * cs) * Real.sqrt (J / Real.log J) := by rw [hy]; ring
      _ ≤ 1 * Real.sqrt (J / Real.log J) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt J := by rw [one_mul]; exact Real.sqrt_le_sqrt hJlJ
  have hlog20E : Real.log (20 * E) ≤ Real.log J / 2 := by
    calc Real.log (20 * E) ≤ Real.log (Real.sqrt J) := Real.log_le_log (by positivity) h20E
      _ = Real.log J / 2 := by rw [Real.log_sqrt hJpos.le]
  have hlog20E0 : 0 ≤ Real.log (20 * E) := Real.log_nonneg (by linarith)
  have hE2y : (E : ℝ) ^ 2 ≤ cs ^ 2 * (J / Real.log J) := by
    calc (E : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hEy 2
      _ = cs ^ 2 * (J / Real.log J) := by
          rw [hy, mul_pow, Real.sq_sqrt (div_nonneg hJpos.le (by linarith))]
  have hcs2 : cs ^ 2 ≤ 1 / 10 ^ 10 := by
    calc cs ^ 2 ≤ (1 / 100000) ^ 2 := pow_le_pow_left₀ hcs.le hcs1 2
      _ = 1 / 10 ^ 10 := by norm_num
  have hlogL : 10 * Real.log (lL E) = 2 * 10 ^ 8 * E * Real.log (20 * E) := by
    rw [log_lL hE1, log_rR hE1, dD_cast]
    ring
  have hL : 10 * Real.log (lL E) ≤ 3 / 4 * (J / E) := by
    rw [hlogL]
    have key : 2 * 10 ^ 8 * (E : ℝ) ^ 2 * Real.log (20 * E) ≤ 3 / 4 * J := by
      calc 2 * 10 ^ 8 * (E : ℝ) ^ 2 * Real.log (20 * E)
          ≤ 2 * 10 ^ 8 * (cs ^ 2 * (J / Real.log J)) * (Real.log J / 2) := by
            apply mul_le_mul _ hlog20E hlog20E0 (by positivity)
            exact mul_le_mul_of_nonneg_left hE2y (by norm_num)
        _ = 10 ^ 8 * cs ^ 2 * J := by field_simp
        _ ≤ 10 ^ 8 * (1 / 10 ^ 10) * J :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs2 (by norm_num)) hJpos.le
        _ ≤ 3 / 4 * J := by nlinarith
    rw [show 3 / 4 * (J / E) = 3 / 4 * J / E by ring, le_div_iff₀ hE0]
    nlinarith
  -- combine
  have hpos : 0 < (2 : ℝ) ^ pm cs r * lL E ^ 10 := mul_pos (by positivity) (pow_pos (lL_pos hE1) _)
  have hlog : Real.log ((2 : ℝ) ^ pm cs r * lL E ^ 10) ≤ Real.log (pk cs r) := by
    rw [Real.log_mul (by positivity) (pow_pos (lL_pos hE1) _).ne', Real.log_pow, Real.log_pow, hk]
    push_cast
    linarith
  calc (2 : ℝ) ^ pm cs r * lL E ^ 10 = Real.exp (Real.log ((2 : ℝ) ^ pm cs r * lL E ^ 10)) :=
        (Real.exp_log hpos).symm
    _ ≤ Real.exp (Real.log (pk cs r)) := Real.exp_le_exp.2 hlog
    _ = pk cs r := Real.exp_log (by rw [pk_eq]; exact Real.exp_pos _)

/-- **`|θ| ≤ L^{-10}`** (line 569): `γ / (a t_j^E) ≤ L^{-10}` for `1 ≤ m`, `j ≤ m` and `a > 2^{-m}`. -/
theorem theta_le {cs : ℝ} (hcs : 0 < cs) (hcs1 : cs ≤ 1 / 100000) {r : ℕ}
    (hr : kThreshold cs ≤ r) {j : ℕ} (hj : j ≤ pm cs r) (hm1 : 1 ≤ pm cs r) {a : ℝ}
    (ha : ((2 : ℝ) ^ pm cs r)⁻¹ < a) :
    pγ cs r / (a * pt cs r j ^ pE cs r) ≤ (lL (pE cs r) ^ 10)⁻¹ := by
  obtain ⟨he, -, hree⟩ := le_log_of_kThreshold_le hr
  have hE2 : 2 ≤ pE cs r := two_le_kFloor hcs hr
  have hE1 : 1 ≤ pE cs r := by omega
  set J := Real.log (r : ℝ) with hJ
  set E := pE cs r with hEdef
  set m := pm cs r with hmdef
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le (Real.exp_pos _) hree
  have hE0 : (0 : ℝ) < E := by exact_mod_cast (show 0 < E by omega)
  set R := rR E with hRdef
  have hR0 : 0 < R := rR_pos hE1
  have hR1 : 1 ≤ R := one_le_rR hE1
  have hlogRpos : 0 < Real.log R := by
    have : (16 : ℝ) ≤ R := le_trans (by linarith [twenty_le_dD hE1]) (dD_le_rR hE1)
    exact Real.log_pos (by linarith)
  set k := pk cs r with hkdef
  have hk0 : 0 < k := by rw [hkdef, pk_eq]; exact Real.exp_pos _
  have hk : Real.log k = J / E := by rw [hkdef, pk_eq, Real.log_exp]
  have ha0 : 0 < a := lt_of_le_of_lt (by positivity) ha
  -- `T^E ≤ r / k²`
  have hx : (m : ℝ) ≤ (J - 2 * Real.log k) / (E * Real.log R) := by
    have h1 : 1 ≤ (J - 2 * Real.log k) / (E * Real.log R) := by
      have := Nat.floor_pos.1 (show 0 < m by omega)
      simpa [pm, hmdef, hJ, hEdef, hRdef, hkdef] using this
    exact Nat.floor_le (by linarith)
  have hTE : pT cs r ^ E ≤ r / k ^ 2 := by
    have hlog : Real.log (pT cs r ^ E) ≤ J - 2 * Real.log k := by
      rw [Real.log_pow, pT, ← hRdef, Real.log_pow]
      have := mul_le_mul_of_nonneg_right hx (le_of_lt (mul_pos hE0 hlogRpos))
      rw [div_mul_cancel₀ _ (mul_pos hE0 hlogRpos).ne'] at this
      nlinarith
    have hT0 : 0 < pT cs r ^ E := pow_pos (pow_pos hR0 _) _
    calc pT cs r ^ E = Real.exp (Real.log (pT cs r ^ E)) := (Real.exp_log hT0).symm
      _ ≤ Real.exp (J - 2 * Real.log k) := Real.exp_le_exp.2 hlog
      _ = r / k ^ 2 := by
          rw [Real.exp_sub, Real.exp_log hr0, show 2 * Real.log k = Real.log (k ^ 2) by
            rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  -- `γ / t_j^E ≤ 1 / k`
  have hγt : pγ cs r / pt cs r j ^ E ≤ 1 / k := by
    have hT0 : 0 < pT cs r := pow_pos hR0 _
    have hRj : (R ^ j) ^ E ≤ pT cs r ^ E := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      exact pow_le_pow_right₀ hR1 hj
    have heq : pγ cs r / pt cs r j ^ E = k * (R ^ j) ^ E / r := by
      unfold pγ pt
      rw [← hRdef, ← hkdef, ← hEdef, div_pow]
      field_simp
    rw [heq, div_le_div_iff₀ hr0 hk0]
    calc k * (R ^ j) ^ E * k ≤ k * pT cs r ^ E * k := by
          have := mul_le_mul_of_nonneg_left hRj hk0.le
          nlinarith
      _ ≤ k * (r / k ^ 2) * k := by
          have := mul_le_mul_of_nonneg_left hTE hk0.le
          nlinarith
      _ = 1 * r := by field_simp
  -- combine with `1/a < 2^m` and `2^m L^{10} ≤ k`
  have h2L := two_pow_mul_lL_le hcs hcs1 hr
  rw [← hEdef, ← hmdef, ← hkdef] at h2L
  have hL0 : 0 < lL E ^ 10 := pow_pos (lL_pos hE1) _
  have hainv : 1 / a ≤ 2 ^ m := by
    rw [div_le_iff₀ ha0]
    have := mul_lt_mul_of_pos_left ha (show (0 : ℝ) < 2 ^ m by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at this
    linarith
  have ht0 : 0 < pt cs r j ^ E := by
    unfold pt
    exact pow_pos (div_pos (pow_pos hR0 _) (pow_pos hR0 _)) _
  calc pγ cs r / (a * pt cs r j ^ E) = (pγ cs r / pt cs r j ^ E) * (1 / a) := by
        field_simp
    _ ≤ (1 / k) * 2 ^ m :=
        mul_le_mul hγt hainv (by positivity) (by positivity)
    _ ≤ (lL E ^ 10)⁻¹ := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hk0, inv_mul_eq_div, le_div_iff₀ hL0]
        linarith

/-! ### Grades, scales and weights -/

theorem pG_succ (cs : ℝ) (r j : ℕ) : pG cs r (j + 1) = dD (pE cs r) ^ 10 * pG cs r j := by
  unfold pG
  rw [show 10 * (j + 1) = 10 + 10 * j by ring, pow_add]
  ring

/-- `t_{j-1} = R t_j`. -/
theorem pt_eq {cs : ℝ} {r : ℕ} (hE : 1 ≤ pE cs r) (j : ℕ) :
    pt cs r j = rR (pE cs r) * pt cs r (j + 1) := by
  unfold pt
  have := rR_pos hE
  rw [pow_succ]
  field_simp

/-- `2 G_{j-1} ≤ b_s = ⌊G_j/2⌋ - 2 D s g₀` for `s ≤ 2D` (line 830; `G_j = D^{10} G_{j-1}`). -/
theorem two_mul_le_pbu {E : ℕ} (hE : 1 ≤ E) (Gp s : ℕ) (hs : s ≤ 2 * dD E) :
    2 * Gp ≤ pbu E (dD E ^ 10 * Gp) s := by
  unfold pbu
  set G := dD E ^ 10 * Gp with hG
  set D := dD E with hD
  have hD20 : 20 ≤ D := by simp only [hD, dD]; omega
  have hD10 : 100 ≤ D ^ 10 := by
    calc 100 ≤ 20 ^ 10 := by norm_num
      _ ≤ D ^ 10 := Nat.pow_le_pow_left hD20 10
  have h1 : 100 * Gp ≤ G := by rw [hG]; exact Nat.mul_le_mul_right Gp hD10
  have h2 : 100 * D ^ 2 * g0 E G ≤ G := by
    unfold g0
    rw [← hD]
    exact Nat.mul_div_le G (100 * D ^ 2)
  have h3 : 2 * D * s * g0 E G ≤ 4 * D ^ 2 * g0 E G := by
    have : 2 * D * s ≤ 4 * D ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right _ this
  have h4 : 25 * (2 * D * s * g0 E G) ≤ G := by nlinarith
  generalize 2 * D * s * g0 E G = X at h4 ⊢
  omega

/-- `ε = 1/(R β_s) = 10⁶ s²/R` satisfies `8 ε² ≤ 1` and `ε ≤ 1` for `1 ≤ s ≤ 2D`. -/
theorem eps_le {E : ℕ} (hE : 1 ≤ E) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ 2 * dD E) :
    8 * (1 / (rR E * mw s)) ^ 2 ≤ 1 ∧ 1 / (rR E * mw s) ≤ 1 := by
  have hD := twenty_le_dD hE
  set D : ℝ := (dD E : ℝ) with hDdef
  have hε : 1 / (rR E * mw s) = 10 ^ 6 * (s : ℝ) ^ 2 / rR E := by
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    unfold mw
    have := rR_pos hE
    field_simp
  have hsD : (s : ℝ) ≤ 2 * D := by rw [hDdef]; exact_mod_cast hs
  have hR : D ^ 12 ≤ rR E := by
    unfold rR
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hD12 : 4 * 10 ^ 7 * D ^ 2 ≤ D ^ 12 := by
    have h10 : (20 : ℝ) ^ 10 ≤ D ^ 10 := pow_le_pow_left₀ (by norm_num) hD 10
    have : D ^ 12 = D ^ 2 * D ^ 10 := by ring
    rw [this]
    have h0 : 0 ≤ D ^ 2 := by positivity
    nlinarith
  have hs2 : 10 ^ 6 * (s : ℝ) ^ 2 ≤ 4 * 10 ^ 6 * D ^ 2 := by
    have : (s : ℝ) ^ 2 ≤ (2 * D) ^ 2 := pow_le_pow_left₀ (by positivity) hsD 2
    nlinarith
  have hR0 := rR_pos hE
  have hεs : 10 ^ 6 * (s : ℝ) ^ 2 / rR E ≤ 1 / 10 := by
    rw [div_le_iff₀ hR0]
    nlinarith
  rw [hε]
  have h0 : 0 ≤ 10 ^ 6 * (s : ℝ) ^ 2 / rR E := by positivity
  constructor
  · nlinarith
  · linarith

end CommunicationComplexity.SubpolyRank.Construct.Third
