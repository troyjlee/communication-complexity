import CommunicationComplexity.Bounds.SubpolyRank.Construct.ParamScales
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins
import CommunicationComplexity.Bounds.SubpolyRank.Reduction

/-!
# The parameter estimates of §4 (`ParamBounds`)

Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), §4.1 (lines
489–505, display (4.1)), §4.6 (lines 803–806) and §4.7 (lines 858–865). This file proves the
pinned statement `ParamBounds` (`Construct/Pins.lean`): its thirteen conditions hold for
`0 < c_* ≤ 10⁻⁷` and all `r` above an explicit threshold depending on `c_*`, `E₀`, `k₀`
(`Param.rThr`). The paper's further asymptotic remarks of line 503 (`m → ∞`, `γ ≤ k⁻¹`,
`2^m = k^{o(1)}`) are not part of the pin and are not proved here.

## The proof

Write `J = ln r`, `E = ⌊c_* √(J / ln J)⌋`, `K = ln k = J / E`, `ρ = ln R = 10⁶ ln D` and
`x = ln L = 20E ρ`. The one real estimate is the paper's remark (line 491)
`ln L / ln k = 20·10⁶ E² ln D / J` made quantitative (`Param.core`): for `c_* ≤ 10⁻⁷` and `J ≥ e`,
`E² ≤ c_*² J / ln J` and `D = 20E ≤ √J`, so `ln D ≤ (ln J)/2` and
`10⁷ E x = 2·10¹⁴ E² ln D ≤ 10¹⁴ c_*² J ≤ J`; that is, `K ≥ 10⁷ x`, i.e. `k ≥ L^{10⁷}`. (The
paper's `k ≥ L^{10⁸}` would need `c_* ≤ 10^{-7.5}`, milestone-0 report, finding 8; the estimates of
this pin use only `K ≥ 1024 (51 x + 3)`, in the union bound.) Since `x ≥ 2·10⁷ E`, also
`K ≥ 2·10¹⁴ E` and `K² ≥ 2·10¹⁴ J`. The threshold
`J ≥ max(e, 4(E₀ + 2)⁴/c_*⁴, k₀²)` (`Param.jThr`) gives `E ≥ E₀ + 2` and `k ≥ K ≥ √J ≥ k₀`.

Then, with nothing evaluated numerically (every comparison is between exponents):
* the size condition of Lemma 4.1: `ln(2 + 2r) ≤ 4J ≤ 10⁻⁸ K²`;
* the union bound of §4.6: `⌈L^{20}⌉ + 1 ≤ L^{21}`, `D + 1 ≤ L`, `c₀ ≤ L`, so the left side is at
  most `L^{51} k^{-1/1024} = exp(51x - K/1024) ≤ e^{-3} ≤ 1/4`;
* `m ρ ≤ K` (from `m ≤ J/(Eρ)`), so `T = R^m ≤ k` and `D^{10m} = exp(10 m ln D) ≤ e^{K/2}`; with
  `⌈J²⌉ ≤ 2J² ≤ (K/2)⁴/4! ≤ e^{K/2}` this gives `h G_m = k² T² D^{10m} ⌈J²⌉ ≤ k⁵`;
* `J - 2K < (m + 1) E ρ` (the floor) gives `r ≤ k² R^E T^E`, so
  `2 R^E 2^{-m}/γ ≤ 2 R^E r/(k T^E) ≤ 2 R^{2E} k ≤ exp(1 + 2Eρ + K) ≤ k⁵` (`2Eρ = x/10`);
* `k L^{10} ≤ k⁵` as `10x ≤ 4K`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open Heat

namespace Param

/-! ### `E` against `√(J / ln J)` -/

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

/-- **The key estimate** (§4.1, line 491: `ln L / ln k = 20·10⁶ E² ln D / J`). For
`0 < c_* ≤ 10⁻⁷`, `J ≥ e` and `1 ≤ E ≤ c_* √(J / ln J)`: `10⁷ E ln L ≤ J`, i.e.
`ln k = J / E ≥ 10⁷ ln L`. -/
theorem core {cs J : ℝ} {E : ℕ} (hcs : 0 < cs) (hle : cs ≤ 1 / 10 ^ 7) (he : Real.exp 1 ≤ J)
    (hE : 1 ≤ E) (hEy : (E : ℝ) ≤ cs * Real.sqrt (J / Real.log J)) :
    10 ^ 7 * Real.log (lL E) * E ≤ J := by
  have hJ0 : 0 < J := lt_of_lt_of_le (Real.exp_pos 1) he
  have hlnJ : 1 ≤ Real.log J := by
    rw [Real.le_log_iff_exp_le hJ0]
    exact he
  set s := Real.sqrt (J / Real.log J) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = J / Real.log J := Real.sq_sqrt (by positivity)
  have hsJ : s ≤ Real.sqrt J := Real.sqrt_le_sqrt (div_le_self hJ0.le hlnJ)
  have hE0 : (0 : ℝ) ≤ E := by positivity
  have hE2 : (E : ℝ) ^ 2 ≤ cs ^ 2 * (J / Real.log J) := by
    calc (E : ℝ) ^ 2 ≤ (cs * s) ^ 2 := pow_le_pow_left₀ hE0 hEy 2
      _ = cs ^ 2 * (J / Real.log J) := by rw [mul_pow, hs2]
  have hDJ : (dD E : ℝ) ≤ Real.sqrt J := by
    rw [dD_cast]
    have h20 : 20 * cs ≤ 1 := by linarith
    calc 20 * (E : ℝ) ≤ 20 * (cs * s) := by linarith
      _ = (20 * cs) * s := by ring
      _ ≤ 1 * s := mul_le_mul_of_nonneg_right h20 hs0
      _ ≤ Real.sqrt J := by linarith
  have hlogD : Real.log (dD E) ≤ Real.log J / 2 := by
    rw [← Real.log_sqrt hJ0.le]
    exact Real.log_le_log (D_pos hE) hDJ
  have hlogD0 : 0 ≤ Real.log (dD E) := by linarith [one_le_logD hE]
  have hcs2 : cs ^ 2 ≤ 1 / 10 ^ 14 := by
    calc cs ^ 2 ≤ (1 / 10 ^ 7) ^ 2 := pow_le_pow_left₀ hcs.le hle 2
      _ = 1 / 10 ^ 14 := by norm_num
  have hlnJ0 : Real.log J ≠ 0 := by linarith
  calc 10 ^ 7 * Real.log (lL E) * E = 2 * 10 ^ 14 * ((E : ℝ) ^ 2 * Real.log (dD E)) := by
        rw [log_lL hE]
        ring
    _ ≤ 2 * 10 ^ 14 * ((cs ^ 2 * (J / Real.log J)) * (Real.log J / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul hE2 hlogD hlogD0 (by positivity)
    _ = 10 ^ 14 * cs ^ 2 * J := by
        field_simp
    _ ≤ 10 ^ 14 * (1 / 10 ^ 14) * J := by
        refine mul_le_mul_of_nonneg_right ?_ hJ0.le
        exact mul_le_mul_of_nonneg_left hcs2 (by norm_num)
    _ = J := by norm_num

/-! ### The threshold on `r` -/

/-- The threshold on `J = ln r`: `max(e, 4(E₀ + 2)⁴/c_*⁴, k₀²)`. -/
noncomputable def jThr (cs : ℝ) (E₀ : ℕ) (k₀ : ℝ) : ℝ :=
  max (Real.exp 1) (max (4 * ((E₀ : ℝ) + 2) ^ 4 / cs ^ 4) (k₀ ^ 2))

/-- The threshold on `r`: `⌈exp(jThr)⌉`. -/
noncomputable def rThr (cs : ℝ) (E₀ : ℕ) (k₀ : ℝ) : ℕ := ⌈Real.exp (jThr cs E₀ k₀)⌉₊

/-- The facts used by all estimates, at one `(c_*, r)`: `r > 0`, `J ≥ e`, `E ≥ 1` and the key
estimate `10⁷ E ln L ≤ J`. -/
structure Good (cs : ℝ) (r : ℕ) : Prop where
  r_pos : 0 < (r : ℝ)
  e_le : Real.exp 1 ≤ Real.log r
  one_le_E : 1 ≤ pE cs r
  core : 10 ^ 7 * Real.log (lL (pE cs r)) * pE cs r ≤ Real.log r

/-- Above the threshold, with `0 < c_* ≤ 10⁻⁷`: `Good`, `E ≥ E₀` and `k₀² ≤ J`. -/
theorem good_of_le {cs : ℝ} (hcs : 0 < cs) (hle : cs ≤ 1 / 10 ^ 7) {E₀ : ℕ} {k₀ : ℝ} {r : ℕ}
    (hr : rThr cs E₀ k₀ ≤ r) : Good cs r ∧ E₀ ≤ pE cs r ∧ k₀ ^ 2 ≤ Real.log r := by
  have hrT : Real.exp (jThr cs E₀ k₀) ≤ (r : ℝ) := Nat.ceil_le.1 hr
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hrT
  have hJ : jThr cs E₀ k₀ ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le hr0]
    exact hrT
  have he : Real.exp 1 ≤ Real.log r := (le_max_left _ _).trans hJ
  have hM : 4 * ((E₀ : ℝ) + 2) ^ 4 / cs ^ 4 ≤ Real.log r :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hJ
  have hk : k₀ ^ 2 ≤ Real.log r := ((le_max_right _ _).trans (le_max_right _ _)).trans hJ
  have hy := le_mul_sqrt_div_log hcs (by positivity) he hM
  have hJ0 : 0 < Real.log r := lt_of_lt_of_le (Real.exp_pos 1) he
  have hE : E₀ + 2 ≤ pE cs r := by
    unfold pE
    exact Nat.le_floor (by push_cast; exact hy)
  have hE1 : 1 ≤ pE cs r := by omega
  have hEy : (pE cs r : ℝ) ≤ cs * Real.sqrt (Real.log r / Real.log (Real.log r)) := by
    unfold pE
    exact Nat.floor_le (by positivity)
  exact ⟨⟨hr0, he, hE1, core hcs hle he hE1 hEy⟩, by omega, hk⟩

/-! ### Consequences for `K = ln k` and `m` -/

theorem log_pk (cs : ℝ) (r : ℕ) : Real.log (pk cs r) = Real.log r / pE cs r := by
  rw [pk_eq, Real.log_exp]

theorem pk_pos (cs : ℝ) (r : ℕ) : 0 < pk cs r := by
  rw [pk_eq]
  exact Real.exp_pos _

theorem pk_eq_exp (cs : ℝ) (r : ℕ) : pk cs r = Real.exp (Real.log (pk cs r)) :=
  (Real.exp_log (pk_pos cs r)).symm

namespace Good

variable {cs : ℝ} {r : ℕ}

theorem E_pos (h : Good cs r) : (0 : ℝ) < pE cs r := by
  have := h.one_le_E
  positivity

theorem one_le_J (h : Good cs r) : 1 ≤ Real.log r := by
  have := Real.add_one_le_exp (1 : ℝ)
  linarith [h.e_le]

/-- `ln k ≥ 10⁷ ln L`. -/
theorem K_ge (h : Good cs r) : 10 ^ 7 * Real.log (lL (pE cs r)) ≤ Real.log (pk cs r) := by
  rw [log_pk, le_div_iff₀ h.E_pos]
  exact h.core

theorem one_le_x (h : Good cs r) : 1 ≤ Real.log (lL (pE cs r)) :=
  one_le_log_lL h.one_le_E

theorem K_nonneg (h : Good cs r) : 0 ≤ Real.log (pk cs r) := by
  linarith [h.K_ge, h.one_le_x]

/-- `(ln k)² ≥ 2·10¹⁴ J`: `ln k ≥ 10⁷ ln L ≥ 2·10¹⁴ E` and `E ln k = J`. -/
theorem K_sq (h : Good cs r) : 2 * 10 ^ 14 * Real.log r ≤ Real.log (pk cs r) ^ 2 := by
  have hK := h.K_ge
  have hx := le_log_lL h.one_le_E
  have hE0 := h.E_pos
  have hKE : Real.log (pk cs r) * pE cs r = Real.log r := by
    rw [log_pk]
    field_simp
  have hK2 : 2 * 10 ^ 14 * (pE cs r : ℝ) ≤ Real.log (pk cs r) := by linarith
  have hK0 := h.K_nonneg
  calc 2 * 10 ^ 14 * Real.log r = Real.log (pk cs r) * (2 * 10 ^ 14 * (pE cs r : ℝ)) := by
        rw [← hKE]
        ring
    _ ≤ Real.log (pk cs r) * Real.log (pk cs r) := mul_le_mul_of_nonneg_left hK2 hK0
    _ = Real.log (pk cs r) ^ 2 := by ring

theorem one_le_k (h : Good cs r) : 1 ≤ pk cs r := by
  rw [pk_eq_exp]
  exact Real.one_le_exp h.K_nonneg

/-- `m E ρ ≤ J` (`m ≤ J / (E ρ)`). -/
theorem m_le (h : Good cs r) :
    (pm cs r : ℝ) * (pE cs r * Real.log (rR (pE cs r))) ≤ Real.log r := by
  have hρ : 0 < Real.log (rR (pE cs r)) := by
    rw [log_rR h.one_le_E]
    have := one_le_logD h.one_le_E
    positivity
  have hEρ : 0 < (pE cs r : ℝ) * Real.log (rR (pE cs r)) := mul_pos h.E_pos hρ
  have hJ0 : 0 ≤ Real.log r := by linarith [h.one_le_J]
  have h1 : (Real.log r - 2 * Real.log (pk cs r)) / (pE cs r * Real.log (rR (pE cs r))) ≤
      Real.log r / (pE cs r * Real.log (rR (pE cs r))) :=
    div_le_div_of_nonneg_right (by linarith [h.K_nonneg]) hEρ.le
  have h2 : (pm cs r : ℝ) ≤ Real.log r / (pE cs r * Real.log (rR (pE cs r))) := by
    unfold pm
    exact (Nat.cast_le.2 (Nat.floor_le_floor h1)).trans (Nat.floor_le (by positivity))
  rwa [le_div_iff₀ hEρ] at h2

/-- `J - 2 ln k < (m + 1) E ρ` (the floor in `m`). -/
theorem lt_m_succ (h : Good cs r) :
    Real.log r - 2 * Real.log (pk cs r) <
      ((pm cs r : ℝ) + 1) * (pE cs r * Real.log (rR (pE cs r))) := by
  have hρ : 0 < Real.log (rR (pE cs r)) := by
    rw [log_rR h.one_le_E]
    have := one_le_logD h.one_le_E
    positivity
  have hEρ : 0 < (pE cs r : ℝ) * Real.log (rR (pE cs r)) := mul_pos h.E_pos hρ
  rw [← div_lt_iff₀ hEρ]
  unfold pm
  exact Nat.lt_floor_add_one _

/-- `m ρ ≤ ln k`. -/
theorem m_rho_le (h : Good cs r) :
    (pm cs r : ℝ) * Real.log (rR (pE cs r)) ≤ Real.log (pk cs r) := by
  rw [log_pk, le_div_iff₀ h.E_pos]
  have := h.m_le
  linarith

/-! ### The estimates -/

/-- The size condition of Lemma 4.1 with `d₀ ≤ r`: `ln(2 + 2r) ≤ 10⁻⁸ (ln k)²`. -/
theorem size (h : Good cs r) : Real.log (2 + 2 * (r : ℝ)) ≤ 1e-8 * Real.log (pk cs r) ^ 2 := by
  have hr1 : (1 : ℝ) ≤ r := by
    have : 0 < r := by exact_mod_cast h.r_pos
    exact_mod_cast this
  have hJ1 := h.one_le_J
  have hK2 := h.K_sq
  have h1 : Real.log (2 + 2 * (r : ℝ)) ≤ Real.log (4 * r) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : Real.log (4 * (r : ℝ)) = Real.log 4 + Real.log r :=
    Real.log_mul (by norm_num) (by positivity)
  have h3 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  norm_num
  nlinarith

/-- The union bound of §4.6 (lines 803–806):
`(⌈L^{20}⌉ + 1)(D + 1)⁴ c₀⁴ L^{22} k^{-1/1024} ≤ 1/4`. -/
theorem union (h : Good cs r) :
    (gridN (pE cs r) + 1 : ℝ) * (dD (pE cs r) + 1) ^ 4 * c0 (pE cs r) ^ 4 *
      lL (pE cs r) ^ 22 * pk cs r ^ (-(1 / 1024 : ℝ)) ≤ 1 / 4 := by
  have hE := h.one_le_E
  have hK := h.K_ge
  have hx1 := h.one_le_x
  set E := pE cs r with hEdef
  set x := Real.log (lL E) with hxdef
  set K := Real.log (pk cs r) with hKdef
  have hL : lL E = Real.exp x := (Real.exp_log (lL_pos hE)).symm
  have hk : pk cs r = Real.exp K := pk_eq_exp cs r
  have hL0 : 0 ≤ lL E := (lL_pos hE).le
  have hc0 := c0_nonneg hE
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  calc (gridN E + 1 : ℝ) * (dD E + 1) ^ 4 * c0 E ^ 4 * lL E ^ 22 * pk cs r ^ (-(1 / 1024 : ℝ))
      ≤ lL E ^ 21 * lL E ^ 4 * lL E ^ 4 * lL E ^ 22 * pk cs r ^ (-(1 / 1024 : ℝ)) := by
        have hk0 : 0 ≤ pk cs r ^ (-(1 / 1024 : ℝ)) := Real.rpow_nonneg (pk_pos cs r).le _
        gcongr
        · exact gridN_succ_le hE
        · exact dD_succ_le hE
        · exact c0_le hE
    _ = Real.exp x ^ 51 * Real.exp K ^ (-(1 / 1024 : ℝ)) := by
        rw [← hL, ← hk]
        ring
    _ = Real.exp (51 * x + K * (-(1 / 1024))) := by
        rw [← Real.exp_mul, Real.exp_add, ← Real.exp_nat_mul]
        norm_num
    _ ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 1 / 4 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h4

/-- `1 ≤ G_m`. -/
theorem one_le_G (h : Good cs r) : 1 ≤ pG cs r (pm cs r) := by
  have hE := h.one_le_E
  have hJ1 := h.one_le_J
  unfold pG
  refine Nat.mul_pos (pow_pos ?_ _) (Nat.ceil_pos.2 (by positivity))
  simp only [dD]
  omega

theorem pT_pos (h : Good cs r) : 0 < pT cs r := by
  unfold pT
  exact pow_pos (rR_pos h.one_le_E) _

theorem one_le_pT (h : Good cs r) : 1 ≤ pT cs r := by
  unfold pT
  exact one_le_pow₀ (one_le_rR h.one_le_E)

/-- `T = R^m ≤ k`. -/
theorem pT_le (h : Good cs r) : pT cs r ≤ pk cs r := by
  have hR : rR (pE cs r) = Real.exp (Real.log (rR (pE cs r))) :=
    (Real.exp_log (rR_pos h.one_le_E)).symm
  unfold pT
  rw [hR, ← Real.exp_nat_mul, pk_eq_exp cs r]
  exact Real.exp_le_exp.2 h.m_rho_le

theorem h_pos (h : Good cs r) : 0 < ph cs r := by
  unfold ph
  exact mul_pos (pow_pos (pk_pos cs r) 2) (pow_pos h.pT_pos 2)

theorem one_le_hG (h : Good cs r) : 1 ≤ ph cs r * pG cs r (pm cs r) := by
  have hG : (1 : ℝ) ≤ pG cs r (pm cs r) := by exact_mod_cast h.one_le_G
  have hph : 1 ≤ ph cs r := by
    unfold ph
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one_le_k) (one_le_pow₀ h.one_le_pT)
  exact one_le_mul_of_one_le_of_one_le hph hG

/-- `D^{10m} ≤ e^{(ln k)/2}`: `10 m ln D = 10 m ρ / 10⁶ ≤ 10⁻⁵ ln k`. -/
theorem D_pow_le (h : Good cs r) :
    (dD (pE cs r) : ℝ) ^ (10 * pm cs r) ≤ Real.exp (Real.log (pk cs r) / 2) := by
  have hE := h.one_le_E
  have hD : (dD (pE cs r) : ℝ) = Real.exp (Real.log (dD (pE cs r))) :=
    (Real.exp_log (D_pos hE)).symm
  have hmρ := h.m_rho_le
  rw [log_rR hE] at hmρ
  have hK0 := h.K_nonneg
  have hm0 : (0 : ℝ) ≤ pm cs r := by positivity
  have hδ := one_le_logD hE
  rw [hD, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith

/-- `⌈J²⌉ ≤ e^{(ln k)/2}`: `⌈J²⌉ ≤ 2J² ≤ (ln k / 2)⁴ / 4!`. -/
theorem ceil_le (h : Good cs r) :
    (⌈Real.log r ^ 2⌉₊ : ℝ) ≤ Real.exp (Real.log (pk cs r) / 2) := by
  have hJ1 := h.one_le_J
  have hK2 := h.K_sq
  have hK0 := h.K_nonneg
  set J := Real.log r
  set K := Real.log (pk cs r)
  have h1 : (⌈J ^ 2⌉₊ : ℝ) < J ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 := Real.pow_div_factorial_le_exp (K / 2) (by positivity) 4
  have h3 : (2 * 10 ^ 14 * J) ^ 2 ≤ (K ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hK2 2
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4] at h2
  have h5 : (K / 2) ^ 4 / 24 = (K ^ 2) ^ 2 / 384 := by ring
  rw [h5] at h2
  nlinarith

/-- `h G_m ≤ k⁵` (§4.7). -/
theorem hG_le (h : Good cs r) : ph cs r * pG cs r (pm cs r) ≤ pk cs r ^ 5 := by
  have hG : ((pG cs r (pm cs r) : ℕ) : ℝ) =
      (dD (pE cs r) : ℝ) ^ (10 * pm cs r) * (⌈Real.log r ^ 2⌉₊ : ℝ) := by
    unfold pG
    push_cast
    ring
  have hT := h.pT_le
  have hT0 := h.pT_pos
  have hk0 := pk_pos cs r
  have hD := h.D_pow_le
  have hc := h.ceil_le
  have hk : pk cs r = Real.exp (Real.log (pk cs r)) := pk_eq_exp cs r
  unfold ph
  rw [hG]
  calc pk cs r ^ 2 * pT cs r ^ 2 *
        ((dD (pE cs r) : ℝ) ^ (10 * pm cs r) * (⌈Real.log r ^ 2⌉₊ : ℝ))
      ≤ pk cs r ^ 2 * pk cs r ^ 2 *
        (Real.exp (Real.log (pk cs r) / 2) * Real.exp (Real.log (pk cs r) / 2)) := by
        gcongr
    _ = pk cs r ^ 4 * Real.exp (Real.log (pk cs r)) := by
        rw [← Real.exp_add]
        ring_nf
    _ = pk cs r ^ 5 := by
        rw [← hk]
        ring

theorem γ_pos (h : Good cs r) : 0 < pγ cs r := by
  unfold pγ
  exact div_pos (mul_pos (pk_pos cs r) (pow_pos h.pT_pos _)) h.r_pos

/-- `2 R^E 2^{-m} / γ ≤ k⁵` (§4.7): `γ ≥ k^{-1} R^{-E}` and `2R^{2E} ≤ k⁴`. -/
theorem M_le (h : Good cs r) :
    2 * rR (pE cs r) ^ pE cs r / 2 ^ pm cs r / pγ cs r ≤ pk cs r ^ 5 := by
  have hE := h.one_le_E
  have hlt := h.lt_m_succ
  have hK := h.K_ge
  have hx1 := h.one_le_x
  have hxρ := log_lL_eq_mul hE
  have hρ : 0 ≤ Real.log (rR (pE cs r)) := by
    rw [log_rR hE]
    have := one_le_logD hE
    positivity
  set E := pE cs r with hEdef
  set m := pm cs r with hmdef
  set ρ := Real.log (rR E) with hρdef
  set K := Real.log (pk cs r) with hKdef
  set J := Real.log (r : ℝ) with hJdef
  have hR : rR E = Real.exp ρ := (Real.exp_log (rR_pos hE)).symm
  have hk : pk cs r = Real.exp K := pk_eq_exp cs r
  have hr : (r : ℝ) = Real.exp J := (Real.exp_log h.r_pos).symm
  have hγ : pγ cs r = Real.exp (K + E * (m * ρ) - J) := by
    unfold pγ pT
    rw [← hmdef, ← hEdef, hR, hk, hr, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_sub]
  have hγ0 : 0 < pγ cs r := h.γ_pos
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hA : 0 ≤ 2 * rR E ^ E := by
    have := rR_pos hE
    positivity
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * rR E ^ E / 2 ^ m / pγ cs r ≤ 2 * rR E ^ E / pγ cs r :=
        div_le_div_of_nonneg_right (div_le_self hA h2m) hγ0.le
    _ = 2 * Real.exp (E * ρ - (K + E * (m * ρ) - J)) := by
        rw [Real.exp_sub (E * ρ), ← hγ, hR, ← Real.exp_nat_mul]
        ring
    _ ≤ Real.exp 1 * Real.exp (E * ρ - (K + E * (m * ρ) - J)) :=
        mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
    _ = Real.exp (1 + (E * ρ - (K + E * (m * ρ) - J))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (5 * K) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith
    _ = pk cs r ^ 5 := by
        rw [hk, ← Real.exp_nat_mul]
        norm_num

/-- `k L^{10} ≤ k⁵` (§4.7, `ln(1/c) = k L^{10}`): `10 ln L ≤ 4 ln k`. -/
theorem kL_le (h : Good cs r) : pk cs r * lL (pE cs r) ^ 10 ≤ pk cs r ^ 5 := by
  have hE := h.one_le_E
  have hK := h.K_ge
  have hx1 := h.one_le_x
  have hL : lL (pE cs r) = Real.exp (Real.log (lL (pE cs r))) :=
    (Real.exp_log (lL_pos hE)).symm
  have hk : pk cs r = Real.exp (Real.log (pk cs r)) := pk_eq_exp cs r
  have h10 : lL (pE cs r) ^ 10 ≤ pk cs r ^ 4 := by
    rw [hL, hk, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  calc pk cs r * lL (pE cs r) ^ 10 ≤ pk cs r * pk cs r ^ 4 :=
        mul_le_mul_of_nonneg_left h10 (pk_pos cs r).le
    _ = pk cs r ^ 5 := by ring

end Good

end Param

/-- **Parameter estimates** (§4.1 lines 489–505, §4.6 lines 803–806, §4.7 lines 858–865), proved
with `c_* ≤ 10⁻⁷` and the threshold `ln r ≥ max(e, 4(E₀ + 2)⁴/c_*⁴, k₀²)` (`Param.rThr`). -/
theorem paramBounds : ParamBounds := by
  intro E₀ k₀
  refine ⟨1 / 10 ^ 7, by norm_num, fun cs hcs hle => ⟨Param.rThr cs E₀ k₀, fun r hr => ?_⟩⟩
  obtain ⟨h, hE₀, hk₀⟩ := Param.good_of_le hcs hle hr
  have hk : k₀ ≤ pk cs r := by
    have hJ0 : 0 ≤ Real.log r := by linarith [h.one_le_J]
    have h1 : k₀ ≤ Real.sqrt (Real.log r) := (le_abs_self k₀).trans (Real.abs_le_sqrt hk₀)
    have h2 : Real.sqrt (Real.log r) ≤ Real.log (pk cs r) := by
      rw [Real.sqrt_le_left h.K_nonneg]
      nlinarith [h.K_sq]
    have h3 : Real.log (pk cs r) ≤ pk cs r := by
      rw [Param.pk_eq_exp cs r, Real.log_exp]
      linarith [Real.add_one_le_exp (Real.log (pk cs r))]
    linarith
  exact ⟨hE₀, h.one_le_E, hk, h.one_le_k, h.size, h.union, h.one_le_G, h.h_pos, h.one_le_hG,
    h.hG_le, h.γ_pos, h.M_le, h.kL_le⟩

end CommunicationComplexity.SubpolyRank.Construct
