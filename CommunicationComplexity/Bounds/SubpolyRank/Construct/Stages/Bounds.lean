import CommunicationComplexity.Bounds.SubpolyRank.Construct.Stages.Assembly

/-!
# The parameter facts of the stage process from five master facts (§4.1, §4.7)

`MasterFacts cs r`: `r ≥ 2`, `J = ln r ≥ e`, `E ≥ 4`, `L^{200} ≤ k` and `J² ≤ L`. They give every
fact of `StageParams` (`stageParams_of_master`), with the paper's estimates:

* `m ≥ 1` and `R^m ≤ k` (from `(J - 2 ln k)/(E ln R) ≥ ln k / (2 ln R) ≥ 1`, lines 496–501);
* `N_* + 1 ≤ L⁹` (`N_* = ⌈100 D ln R L⁸⌉`), `karr ≤ 3 L^{23}`, `m ≤ J / ln R ≤ L`;
* the decay `(1 - η²)^{N_*} R^{2E} ≤ R^{2E - 100 D} ≤ 1/4` (line 571);
* the mass: `N_* m (k ln(1 + r) + ln 4) ≤ 3 N_* m k J ≤ k L^{10}` (lines 840–841);
* the radius: `N_* m karr α² ≤ 3 L^{33} k^{-1/4} ≤ 3` (lines 842–845);
* the count `(m + 1) N_* ≤ 2 L^{10} ≤ k ≤ r`;
* `ln nBound ≤ (m + 1) + (N_* + 1) + (G_m + 1) + 1 + (m + 1)(cK + 1) G_m J ≤ k⁵`, each factor being
  at most `k`; in particular `D^{20 m} ≤ R^m ≤ k` (lines 856–857).

`Regime.lean` proves the master facts in the regime.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Stages

open Heat

/-- The five master facts. -/
structure MasterFacts (cs : ℝ) (r : ℕ) : Prop where
  two_le_r : 2 ≤ r
  e_le_J : Real.exp 1 ≤ Real.log r
  four_le_E : 4 ≤ pE cs r
  L_pow_le_k : lL (pE cs r) ^ 200 ≤ pk cs r
  J_sq_le_L : Real.log r ^ 2 ≤ lL (pE cs r)

namespace MasterFacts

variable {cs : ℝ} {r : ℕ} (h : MasterFacts cs r)
include h

theorem one_le_J : 1 ≤ Real.log r := by
  have := Real.add_one_le_exp (1 : ℝ); linarith [h.e_le_J]

theorem J_pos : 0 < Real.log r := by linarith [h.one_le_J]

theorem r_pos : (0 : ℝ) < r := by have := h.two_le_r; positivity

theorem E_pos : (0 : ℝ) < pE cs r := by have := h.four_le_E; exact_mod_cast (by omega : 0 < pE cs r)

theorem four_le_E' : (4 : ℝ) ≤ pE cs r := by exact_mod_cast h.four_le_E

theorem D_ge : (80 : ℝ) ≤ dD (pE cs r) := by
  unfold dD; push_cast; linarith [h.four_le_E']

omit h in
theorem D_cast : (dD (pE cs r) : ℝ) = 20 * pE cs r := by unfold dD; push_cast; ring

theorem R_ge_D : (dD (pE cs r) : ℝ) ≤ rR (pE cs r) := by
  unfold rR
  calc (dD (pE cs r) : ℝ) = (dD (pE cs r) : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith [h.D_ge]) (by norm_num)

theorem R_ge_D_sq : (dD (pE cs r) : ℝ) ^ 2 ≤ rR (pE cs r) := by
  unfold rR
  exact pow_le_pow_right₀ (by linarith [h.D_ge]) (by norm_num)

theorem R_ge : (6400 : ℝ) ≤ rR (pE cs r) := by
  have := h.R_ge_D_sq; nlinarith [h.D_ge]

theorem R_pos : 0 < rR (pE cs r) := by linarith [h.R_ge]

theorem one_le_R : 1 ≤ rR (pE cs r) := by linarith [h.R_ge]

theorem log_R_ge : 3 ≤ Real.log (rR (pE cs r)) := by
  have h1 : Real.exp 3 ≤ rR (pE cs r) := by
    have : Real.exp 3 < 21 := by
      have := Real.exp_one_lt_d9
      calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ < 2.7182818286 ^ 3 := by gcongr
        _ < 21 := by norm_num
    linarith [h.R_ge]
  calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 3) h1

theorem R_cube_le_L : rR (pE cs r) ^ 3 ≤ lL (pE cs r) := by
  unfold lL
  exact pow_le_pow_right₀ h.one_le_R (by unfold dD; have := h.four_le_E; omega)

theorem R_le_L : rR (pE cs r) ^ 2 ≤ lL (pE cs r) := by
  refine le_trans ?_ h.R_cube_le_L
  exact pow_le_pow_right₀ h.one_le_R (by norm_num)

theorem L_ge : (6400 : ℝ) ≤ lL (pE cs r) := by
  have := h.R_le_L; nlinarith [h.R_ge]

theorem one_le_L : 1 ≤ lL (pE cs r) := by linarith [h.L_ge]

theorem L_pos : 0 < lL (pE cs r) := by linarith [h.L_ge]

omit h in
theorem k_pos : 0 < pk cs r := Real.exp_pos _

omit h in
theorem log_k : Real.log (pk cs r) = Real.log r / pE cs r := by
  rw [pk_eq, Real.log_exp]

theorem L_le_k : lL (pE cs r) ≤ pk cs r := by
  refine le_trans ?_ h.L_pow_le_k
  calc lL (pE cs r) = lL (pE cs r) ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ h.one_le_L (by norm_num)

theorem L_pow_le_k' {n : ℕ} (hn : n ≤ 200) : lL (pE cs r) ^ n ≤ pk cs r :=
  le_trans (pow_le_pow_right₀ h.one_le_L hn) h.L_pow_le_k

theorem k_le_r : pk cs r ≤ r := by
  rw [pk_eq]
  calc Real.exp (Real.log r / pE cs r) ≤ Real.exp (Real.log r) := by
        refine Real.exp_le_exp.2 (div_le_self h.J_pos.le ?_)
        linarith [h.four_le_E']
    _ = r := Real.exp_log h.r_pos

theorem J_le_L : Real.log r ≤ lL (pE cs r) := by
  have := h.J_sq_le_L
  nlinarith [h.one_le_J]

/-! #### `m` -/

theorem m_arg_ge : Real.log (pk cs r) / Real.log (rR (pE cs r)) / 2 ≤
    (Real.log r - 2 * Real.log (pk cs r)) / (pE cs r * Real.log (rR (pE cs r))) := by
  have hE := h.four_le_E'
  have hlR := h.log_R_ge
  rw [log_k]
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hJ := h.J_pos
  have : Real.log r - 2 * (Real.log r / pE cs r) ≥ Real.log r / 2 := by
    rw [ge_iff_le, ← sub_nonneg]
    have : Real.log r - 2 * (Real.log r / pE cs r) - Real.log r / 2 =
        Real.log r * (pE cs r - 4) / (2 * pE cs r) := by field_simp; ring
    rw [this]; exact div_nonneg (mul_nonneg hJ.le (by linarith)) (by positivity)
  have h2 : Real.log r / pE cs r * (pE cs r * Real.log (rR (pE cs r))) =
      Real.log r * Real.log (rR (pE cs r)) := by field_simp
  rw [h2]
  nlinarith

theorem two_log_R_le_log_k : 2 * Real.log (rR (pE cs r)) ≤ Real.log (pk cs r) := by
  have h1 : rR (pE cs r) ^ 2 ≤ pk cs r := h.R_le_L.trans h.L_le_k
  have h2 := Real.log_le_log (by have := h.R_pos; positivity) h1
  rwa [Real.log_pow] at h2

theorem one_le_m : 1 ≤ pm cs r := by
  unfold pm
  refine Nat.le_floor ?_
  refine le_trans ?_ h.m_arg_ge
  have := h.two_log_R_le_log_k
  have hlR := h.log_R_ge
  rw [Nat.cast_one, le_div_iff₀ (by norm_num), one_mul, le_div_iff₀ (by linarith)]
  linarith

theorem m_le : (pm cs r : ℝ) ≤ Real.log (pk cs r) / Real.log (rR (pE cs r)) := by
  unfold pm
  have hlR := h.log_R_ge
  have hE := h.four_le_E'
  have h0 : 0 ≤ (Real.log r - 2 * Real.log (pk cs r)) / (pE cs r * Real.log (rR (pE cs r))) :=
    le_trans (by have := h.J_pos; rw [log_k]; positivity) h.m_arg_ge
  refine (Nat.floor_le h0).trans ?_
  rw [log_k, div_le_div_iff₀ (by positivity) (by positivity)]
  have hk : 0 ≤ Real.log r / pE cs r := by have := h.J_pos; positivity
  have : Real.log r / pE cs r * (pE cs r * Real.log (rR (pE cs r))) =
      Real.log r * Real.log (rR (pE cs r)) := by field_simp
  rw [this]
  nlinarith

theorem m_le_J : (pm cs r : ℝ) * Real.log (rR (pE cs r)) ≤ Real.log r := by
  have h1 := h.m_le
  have hlR := h.log_R_ge
  rw [le_div_iff₀ (by linarith)] at h1
  refine h1.trans ?_
  rw [log_k]
  exact div_le_self h.J_pos.le (by linarith [h.four_le_E'])

theorem m_le_L : (pm cs r : ℝ) ≤ lL (pE cs r) := by
  have h1 := h.m_le_J
  have hlR := h.log_R_ge
  have : (pm cs r : ℝ) ≤ Real.log r := by
    have hm : (0 : ℝ) ≤ pm cs r := Nat.cast_nonneg _
    nlinarith
  exact this.trans h.J_le_L

theorem R_pow_m_le_k : rR (pE cs r) ^ pm cs r ≤ pk cs r := by
  rw [← Real.log_le_log_iff (pow_pos h.R_pos _) k_pos, Real.log_pow]
  have h1 := h.m_le
  have hlR := h.log_R_ge
  rw [le_div_iff₀ (by linarith)] at h1
  exact h1

/-! #### `N_*`, `karr`, `G` -/

omit h in
theorem eta_sq : eta (pE cs r) ^ 2 = (lL (pE cs r) ^ 8)⁻¹ := by
  unfold eta; rw [inv_pow, ← pow_mul]

omit h in
theorem N_arg : 100 * dD (pE cs r) * Real.log (rR (pE cs r)) / eta (pE cs r) ^ 2 =
    100 * dD (pE cs r) * Real.log (rR (pE cs r)) * lL (pE cs r) ^ 8 := by
  rw [eta_sq, div_inv_eq_mul]

theorem one_le_N : 1 ≤ nStar (pE cs r) := by
  unfold nStar
  rw [Nat.one_le_ceil_iff, N_arg]
  have := h.log_R_ge; have := h.D_ge; have := h.L_pos
  positivity

theorem N_add_one_le : (nStar (pE cs r) : ℝ) + 1 ≤ lL (pE cs r) ^ 9 := by
  unfold nStar
  rw [N_arg]
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 100 * dD (pE cs r) * Real.log (rR (pE cs r)) /
    eta (pE cs r) ^ 2 by rw [N_arg]; have := h.log_R_ge; have := h.D_ge; have := h.L_pos;
                          positivity)
  rw [N_arg] at hc
  have hlR : Real.log (rR (pE cs r)) ≤ rR (pE cs r) := by
    have := Real.log_le_sub_one_of_pos h.R_pos; linarith
  have hD := h.R_ge_D
  have hR := h.R_ge
  have hL := h.R_cube_le_L
  have h8 : (1 : ℝ) ≤ lL (pE cs r) ^ 8 := one_le_pow₀ h.one_le_L
  have h1 : 100 * (dD (pE cs r) : ℝ) * Real.log (rR (pE cs r)) + 2 ≤ lL (pE cs r) := by
    have hlR0 : 0 ≤ Real.log (rR (pE cs r)) := by linarith [h.log_R_ge]
    have : 100 * (dD (pE cs r) : ℝ) * Real.log (rR (pE cs r)) ≤ 100 * rR (pE cs r) ^ 2 := by
      have := mul_le_mul hD hlR hlR0 (by linarith)
      nlinarith
    nlinarith
  calc (⌈100 * (dD (pE cs r) : ℝ) * Real.log (rR (pE cs r)) * lL (pE cs r) ^ 8⌉₊ : ℝ) + 1 ≤
      100 * dD (pE cs r) * Real.log (rR (pE cs r)) * lL (pE cs r) ^ 8 + 2 := by linarith
    _ ≤ (100 * dD (pE cs r) * Real.log (rR (pE cs r)) + 2) * lL (pE cs r) ^ 8 := by nlinarith
    _ ≤ lL (pE cs r) * lL (pE cs r) ^ 8 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = lL (pE cs r) ^ 9 := by ring

theorem karr_le : karr (pE cs r) ≤ 3 * lL (pE cs r) ^ 23 := by
  unfold karr gridN pemax
  have hD := h.R_ge_D
  have hD2 := h.R_ge_D_sq
  have hDg := h.D_ge
  have hR := h.R_ge
  have hRL := h.R_le_L
  have hL := h.L_ge
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ lL (pE cs r) ^ 20 by positivity)
  have h2D : (2 : ℝ) ^ dD (pE cs r) ≤ lL (pE cs r) := by
    unfold lL; exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have h1 : ((4 * dD (pE cs r) + 2 : ℕ) : ℝ) ≤ rR (pE cs r) := by
    push_cast; nlinarith
  have h3 : ((⌈lL (pE cs r) ^ 20⌉₊ : ℕ) : ℝ) + 1 ≤ 3 * lL (pE cs r) ^ 20 := by
    have : (1 : ℝ) ≤ lL (pE cs r) ^ 20 := one_le_pow₀ (by linarith)
    linarith
  calc ((4 * dD (pE cs r) + 2 : ℕ) : ℝ) * (((⌈lL (pE cs r) ^ 20⌉₊ : ℕ) : ℝ) + 1) *
        (dD (pE cs r) : ℝ) * 2 ^ dD (pE cs r) ≤
      rR (pE cs r) * (3 * lL (pE cs r) ^ 20) * rR (pE cs r) * lL (pE cs r) := by
        gcongr
    _ = 3 * (rR (pE cs r) ^ 2 * lL (pE cs r) ^ 21) := by ring
    _ ≤ 3 * (lL (pE cs r) * lL (pE cs r) ^ 21) := by gcongr
    _ = 3 * lL (pE cs r) ^ 22 := by ring
    _ ≤ 3 * lL (pE cs r) ^ 23 := by gcongr; exact h.one_le_L; norm_num

theorem G_pos (j : ℕ) : 1 ≤ pG cs r j := by
  unfold pG
  refine Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero ?_ ?_)
  · exact pow_ne_zero _ (by have := h.four_le_E; unfold dD; omega)
  · rw [← Nat.pos_iff_ne_zero, Nat.ceil_pos]; have := h.J_pos; positivity

theorem G_mono {a b : ℕ} (hab : a ≤ b) : pG cs r a ≤ pG cs r b := by
  unfold pG
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ?_ (by omega))
  have := h.four_le_E; unfold dD; omega

theorem G_m_add_one_le : (pG cs r (pm cs r) : ℝ) + 1 ≤ pk cs r := by
  unfold pG
  push_cast
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.log r ^ 2 by positivity)
  have hD : (dD (pE cs r) : ℝ) ^ 20 ≤ rR (pE cs r) := by
    unfold rR; exact pow_le_pow_right₀ (by linarith [h.D_ge]) (by norm_num)
  have h1 : ((dD (pE cs r) : ℝ) ^ (10 * pm cs r)) ^ 2 ≤ pk cs r := by
    rw [← pow_mul, show 10 * pm cs r * 2 = 20 * pm cs r by ring, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hD _).trans h.R_pow_m_le_k
  have h2 : (Real.log r ^ 2 + 2) ^ 2 ≤ pk cs r := by
    have hL := h.J_sq_le_L
    have hL3 : (lL (pE cs r) + 2) ^ 2 ≤ lL (pE cs r) ^ 3 := by nlinarith [h.L_ge]
    calc (Real.log r ^ 2 + 2) ^ 2 ≤ (lL (pE cs r) + 2) ^ 2 := by gcongr
      _ ≤ lL (pE cs r) ^ 3 := hL3
      _ ≤ pk cs r := h.L_pow_le_k' (by norm_num)
  have hD1 : (1 : ℝ) ≤ (dD (pE cs r) : ℝ) ^ (10 * pm cs r) :=
    one_le_pow₀ (by linarith [h.D_ge])
  have h3 : ((dD (pE cs r) : ℝ) ^ (10 * pm cs r) * (Real.log r ^ 2 + 2)) ^ 2 ≤
      pk cs r ^ 2 := by
    rw [mul_pow, sq (pk cs r)]
    exact mul_le_mul h1 h2 (by positivity) k_pos.le
  have h4 : (dD (pE cs r) : ℝ) ^ (10 * pm cs r) * (Real.log r ^ 2 + 2) ≤ pk cs r :=
    (pow_le_pow_iff_left₀ (by positivity) k_pos.le two_ne_zero).1 h3
  have h5 : (dD (pE cs r) : ℝ) ^ (10 * pm cs r) * ((⌈Real.log r ^ 2⌉₊ : ℕ) : ℝ) + 1 ≤
      (dD (pE cs r) : ℝ) ^ (10 * pm cs r) * (Real.log r ^ 2 + 2) := by
    nlinarith
  linarith

/-! #### The facts of `StageParams` -/

theorem eta_sq_le : eta (pE cs r) ^ 2 ≤ 1 := by
  rw [eta_sq]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h.one_le_L)

theorem decay : (1 - eta (pE cs r) ^ 2) ^ nStar (pE cs r) * (rR (pE cs r) ^ pE cs r) ^ 2 ≤
    1 / 4 := by
  have hη0 : 0 < eta (pE cs r) ^ 2 := by rw [eta_sq]; have := h.L_pos; positivity
  have hη1 := h.eta_sq_le
  have hR := h.R_ge
  -- `(1 - η²)^N ≤ e^{-N η²} ≤ e^{-100 D ln R} = R^{-100 D}`
  have h1 : (1 - eta (pE cs r) ^ 2) ^ nStar (pE cs r) ≤
      Real.exp (-(eta (pE cs r) ^ 2)) ^ nStar (pE cs r) :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
  rw [← Real.exp_nat_mul] at h1
  have h2 : 100 * (dD (pE cs r) : ℝ) * Real.log (rR (pE cs r)) ≤
      eta (pE cs r) ^ 2 * nStar (pE cs r) := by
    have := Nat.le_ceil (100 * (dD (pE cs r) : ℝ) * Real.log (rR (pE cs r)) / eta (pE cs r) ^ 2)
    unfold nStar
    rw [div_le_iff₀ hη0] at this
    linarith
  have h3 : Real.exp (nStar (pE cs r) * -(eta (pE cs r) ^ 2)) ≤
      (rR (pE cs r) ^ (100 * dD (pE cs r)))⁻¹ := by
    rw [← Real.exp_log (pow_pos h.R_pos (100 * dD (pE cs r))), ← Real.exp_neg, Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  have h4 : 4 * (rR (pE cs r) ^ pE cs r) ^ 2 ≤ rR (pE cs r) ^ (100 * dD (pE cs r)) := by
    calc 4 * (rR (pE cs r) ^ pE cs r) ^ 2 ≤ rR (pE cs r) * (rR (pE cs r) ^ pE cs r) ^ 2 := by
          gcongr; linarith
      _ = rR (pE cs r) ^ (2 * pE cs r + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ h.one_le_R (by unfold dD; have := h.four_le_E; omega)
  have hRpos : 0 < rR (pE cs r) ^ (100 * dD (pE cs r)) := pow_pos h.R_pos _
  calc (1 - eta (pE cs r) ^ 2) ^ nStar (pE cs r) * (rR (pE cs r) ^ pE cs r) ^ 2 ≤
      (rR (pE cs r) ^ (100 * dD (pE cs r)))⁻¹ * (rR (pE cs r) ^ pE cs r) ^ 2 :=
        mul_le_mul_of_nonneg_right (h1.trans h3) (sq_nonneg _)
    _ ≤ 1 / 4 := by
        rw [inv_mul_le_iff₀ hRpos]
        linarith

theorem mass : Real.exp (-(pk cs r * lL (pE cs r) ^ 10)) ≤
    massF cs r ^ (nStar (pE cs r) * pm cs r) := by
  set n := nStar (pE cs r) * pm cs r with hn
  have hk := h.L_le_k
  have hL := h.L_ge
  have hJ := h.one_le_J
  -- `ln(1 + r) ≤ 2 J` and `ln 4 ≤ k J`
  have hlog1 : Real.log (1 + r) ≤ 2 * Real.log r := by
    have h2 : Real.log ((r : ℝ) ^ 2) = 2 * Real.log r := by rw [Real.log_pow]; norm_num
    rw [← h2]
    refine Real.log_le_log (by have := h.r_pos; linarith) ?_
    have : (2 : ℝ) ≤ r := by exact_mod_cast h.two_le_r
    nlinarith
  have hlog4 : Real.log 4 ≤ pk cs r * Real.log r := by
    have h4 : Real.log 4 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    nlinarith
  have hcost : pk cs r * Real.log (1 + r) + Real.log 4 ≤ 3 * pk cs r * Real.log r := by
    nlinarith [k_pos (cs := cs) (r := r)]
  -- `3 N m J ≤ L^{10}`
  have hm := h.m_le_J
  have hlR := h.log_R_ge
  have hm0 : (0 : ℝ) ≤ pm cs r := Nat.cast_nonneg _
  have h3m : 3 * (pm cs r : ℝ) ≤ Real.log r := by nlinarith
  have hN := h.N_add_one_le
  have hJL := h.J_sq_le_L
  have hnJ : 3 * (n : ℝ) * Real.log r ≤ lL (pE cs r) ^ 10 := by
    rw [hn]; push_cast
    have hN0 : (0 : ℝ) ≤ nStar (pE cs r) := Nat.cast_nonneg _
    calc 3 * ((nStar (pE cs r) : ℝ) * pm cs r) * Real.log r =
        (nStar (pE cs r) : ℝ) * ((3 * pm cs r) * Real.log r) := by ring
      _ ≤ lL (pE cs r) ^ 9 * (Real.log r * Real.log r) := by
          apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h3m (by linarith))
            (by positivity) (by positivity)
      _ ≤ lL (pE cs r) ^ 9 * lL (pE cs r) := by
          apply mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = lL (pE cs r) ^ 10 := by ring
  have hkey : (n : ℝ) * (pk cs r * Real.log (1 + r) + Real.log 4) ≤
      pk cs r * lL (pE cs r) ^ 10 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc (n : ℝ) * (pk cs r * Real.log (1 + r) + Real.log 4) ≤
        (n : ℝ) * (3 * pk cs r * Real.log r) := mul_le_mul_of_nonneg_left hcost hn0
      _ = pk cs r * (3 * n * Real.log r) := by ring
      _ ≤ pk cs r * lL (pE cs r) ^ 10 := mul_le_mul_of_nonneg_left hnJ k_pos.le
  have hρ : massF cs r = Real.exp (-(pk cs r * Real.log (1 + r)) - Real.log 4) := by
    unfold massF
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  rw [hρ, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  linarith

theorem alpha_sq_mul_le : alpha (pk cs r) ^ 2 * lL (pE cs r) ^ 33 ≤ 1 := by
  have hk := k_pos (cs := cs) (r := r)
  have h8 : alpha (pk cs r) ^ 8 = (pk cs r)⁻¹ := by
    unfold alpha
    rw [← Real.rpow_mul_natCast hk.le]
    norm_num
    exact Real.rpow_neg_one _
  have ha : 0 ≤ alpha (pk cs r) := by unfold alpha; positivity
  have h4 : (alpha (pk cs r) ^ 2 * lL (pE cs r) ^ 33) ^ 4 ≤ 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * 4 = 8 by norm_num, h8,
      show 33 * 4 = 132 by norm_num, inv_mul_le_iff₀ hk, mul_one]
    exact h.L_pow_le_k' (by norm_num)
  exact (pow_le_one_iff_of_nonneg (by have := h.L_pos; positivity) (by norm_num)).1 h4

theorem rad : 1 + ((nStar (pE cs r) * pm cs r : ℕ) : ℝ) * radF cs r ≤ 4 := by
  unfold radF
  push_cast
  have hN := h.N_add_one_le
  have hm := h.m_le_L
  have hk := h.karr_le
  have ha := h.alpha_sq_mul_le
  have hL := h.L_ge
  have hN0 : (0 : ℝ) ≤ nStar (pE cs r) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ pm cs r := Nat.cast_nonneg _
  have hka : 0 ≤ karr (pE cs r) := by unfold karr; positivity
  have hα : 0 ≤ alpha (pk cs r) ^ 2 := sq_nonneg _
  have h1 : (nStar (pE cs r) : ℝ) * pm cs r * karr (pE cs r) ≤
      lL (pE cs r) ^ 9 * lL (pE cs r) * (3 * lL (pE cs r) ^ 23) := by
    apply mul_le_mul (mul_le_mul (by linarith) hm hm0 (by positivity)) hk hka (by positivity)
  have h2 : (nStar (pE cs r) : ℝ) * pm cs r * (karr (pE cs r) * alpha (pk cs r) ^ 2) ≤
      3 * (alpha (pk cs r) ^ 2 * lL (pE cs r) ^ 33) := by
    calc (nStar (pE cs r) : ℝ) * pm cs r * (karr (pE cs r) * alpha (pk cs r) ^ 2) =
        (nStar (pE cs r) : ℝ) * pm cs r * karr (pE cs r) * alpha (pk cs r) ^ 2 := by ring
      _ ≤ lL (pE cs r) ^ 9 * lL (pE cs r) * (3 * lL (pE cs r) ^ 23) * alpha (pk cs r) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hα
      _ = 3 * (alpha (pk cs r) ^ 2 * lL (pE cs r) ^ 33) := by ring
  linarith

theorem count : (pm cs r + 1) * nStar (pE cs r) ≤ r := by
  have hN := h.N_add_one_le
  have hm := h.m_le_L
  have hL := h.L_ge
  have hN0 : (0 : ℝ) ≤ nStar (pE cs r) := Nat.cast_nonneg _
  have h1 : ((pm cs r : ℝ) + 1) * nStar (pE cs r) ≤ lL (pE cs r) ^ 11 := by
    calc ((pm cs r : ℝ) + 1) * nStar (pE cs r) ≤ (lL (pE cs r) + 1) * lL (pE cs r) ^ 9 :=
          mul_le_mul (by linarith) (by linarith) hN0 (by positivity)
      _ ≤ lL (pE cs r) ^ 2 * lL (pE cs r) ^ 9 := by
          apply mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = lL (pE cs r) ^ 11 := by ring
  have h2 := (h1.trans (h.L_pow_le_k' (by norm_num))).trans h.k_le_r
  exact_mod_cast h2

theorem cK_add_one_le : (cK (pE cs r) : ℝ) + 1 ≤ pk cs r := by
  unfold cK pemax
  push_cast
  have hD := h.D_ge
  have hD2 := h.R_ge_D_sq
  have h1 : 6 * (4 * (dD (pE cs r) : ℝ) + 2) + 1 ≤ rR (pE cs r) := by nlinarith
  exact h1.trans (le_trans (by nlinarith [h.R_ge] : rR (pE cs r) ≤ rR (pE cs r) ^ 2)
    (h.R_le_L.trans h.L_le_k))

theorem log_nBound : Real.log (nBound cs r) ≤ pk cs r ^ 5 := by
  have hk := h.L_le_k
  have hL := h.L_ge
  have hkL : (6400 : ℝ) ≤ pk cs r := by linarith
  have hm1 : (pm cs r : ℝ) + 1 ≤ pk cs r := by
    have := h.m_le_L
    have : lL (pE cs r) + 1 ≤ lL (pE cs r) ^ 2 := by nlinarith
    linarith [h.L_pow_le_k' (show 2 ≤ 200 by norm_num)]
  have hN1 : (nStar (pE cs r) : ℝ) + 1 ≤ pk cs r :=
    h.N_add_one_le.trans (h.L_pow_le_k' (by norm_num))
  have hG1 := h.G_m_add_one_le
  have hcK := h.cK_add_one_le
  have hJ : Real.log r ≤ pk cs r := h.J_le_L.trans hk
  have hJ0 := h.J_pos
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by have := h.two_le_r; omega : 1 ≤ r)
  set Q := qMax cs r with hQ
  have hrQ : (1 : ℝ) ≤ (r : ℝ) ^ Q := one_le_pow₀ hr1
  -- the logarithm of each factor
  have hl1 : Real.log ((pm cs r : ℝ) + 1) ≤ pk cs r := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (pm cs r : ℝ) + 1 by positivity)
    linarith
  have hl2 : Real.log ((nStar (pE cs r) : ℝ) + 1) ≤ pk cs r := by
    have := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (nStar (pE cs r) : ℝ) + 1 by positivity)
    linarith
  have hl3 : Real.log ((pG cs r (pm cs r) : ℝ) + 1) ≤ pk cs r := by
    have := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (pG cs r (pm cs r) : ℝ) + 1 by positivity)
    linarith
  have hl4 : Real.log ((r : ℝ) ^ Q + 1) ≤ 1 + Q * Real.log r := by
    have h1 : Real.log ((r : ℝ) ^ Q + 1) ≤ Real.log (2 * (r : ℝ) ^ Q) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  -- `Q J ≤ k⁴`
  have hQJ : (Q : ℝ) * Real.log r ≤ pk cs r ^ 4 := by
    have hQ' : (Q : ℝ) ≤ ((pm cs r : ℝ) + 1) * ((cK (pE cs r) : ℝ) + 1) *
        (pG cs r (pm cs r) : ℝ) := by
      rw [hQ]; unfold qMax cexp; push_cast
      have : (0 : ℝ) ≤ pG cs r (pm cs r) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ cK (pE cs r) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ pm cs r := Nat.cast_nonneg _
      nlinarith
    have hG : (pG cs r (pm cs r) : ℝ) ≤ pk cs r := by linarith
    have hG0 : (0 : ℝ) ≤ pG cs r (pm cs r) := Nat.cast_nonneg _
    calc (Q : ℝ) * Real.log r ≤ ((pm cs r : ℝ) + 1) * ((cK (pE cs r) : ℝ) + 1) *
        (pG cs r (pm cs r) : ℝ) * Real.log r := mul_le_mul_of_nonneg_right hQ' hJ0.le
      _ ≤ pk cs r * pk cs r * pk cs r * pk cs r := by
          apply mul_le_mul (mul_le_mul (mul_le_mul hm1 hcK (by positivity) (by positivity))
            hG hG0 (by positivity)) hJ hJ0.le (by positivity)
      _ = pk cs r ^ 4 := by ring
  unfold nBound
  rw [← hQ]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  have hk5 : 3 * pk cs r + 1 + pk cs r ^ 4 ≤ pk cs r ^ 5 := by
    have h4 : (1 : ℝ) ≤ pk cs r ^ 4 := one_le_pow₀ (by linarith)
    have hk4 : pk cs r ≤ pk cs r ^ 4 := by
      calc pk cs r = pk cs r ^ 1 := (pow_one _).symm
        _ ≤ pk cs r ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h6 : 6400 * pk cs r ^ 4 ≤ pk cs r * pk cs r ^ 4 :=
      mul_le_mul_of_nonneg_right hkL (by linarith)
    have : pk cs r ^ 5 = pk cs r * pk cs r ^ 4 := by ring
    linarith
  linarith

end MasterFacts

/-- **The parameter facts from the master facts.** -/
theorem stageParams_of_master {cs : ℝ} {r : ℕ} (h : MasterFacts cs r) : StageParams cs r where
  loop :=
    { one_le_r := by have := h.two_le_r; omega
      one_le_m := h.one_le_m
      two_le_R := by linarith [h.R_ge]
      eta_sq_le := h.eta_sq_le
      decay := h.decay
      G_mono := fun j => h.G_mono (Nat.le_succ j)
      one_le_G := h.G_pos 1
      rad_nonneg := by unfold karr alpha; positivity }
  names :=
    { one_le_r := by have := h.two_le_r; omega
      one_le_N := h.one_le_N
      G_pos := h.G_pos
      G_mono := fun _ _ hab => h.G_mono hab
      count := h.count }
  mass := h.mass
  rad := h.rad
  log_nBound := h.log_nBound

end CommunicationComplexity.SubpolyRank.Construct.Stages
