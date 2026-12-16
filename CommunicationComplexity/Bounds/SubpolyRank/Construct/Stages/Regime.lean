import CommunicationComplexity.Bounds.SubpolyRank.Construct.Stages.Bounds

/-!
# The master facts in the regime (§4.1, lines 489–493)

`master_regime`: for `0 < c_* ≤ 10⁻⁵` and `r` large enough (depending on `c_*`), `MasterFacts`
holds: `r ≥ 2`, `J = ln r ≥ e`, `E ≥ 4`, `L^{200} ≤ k` and `J² ≤ L`. The proof follows the paper:

* `E ≥ E₀ := ⌈16/c_*⁸⌉ + 4` once `J ≥ 4 E₀⁴/c_*⁴`, since `J / ln J ≥ √J / 2`;
* `ln L / ln k = 2·10⁷ E² ln D / J ≤ 2·10⁷ c_*² ≤ 1/200` (line 492), using `E² ≤ c_*² J / ln J`
  and `D = 20 E ≤ J`;
* `J² ≤ L` ("`J = L^{o(1)}`", line 493): `c_* √(J/ln J) < E + 1` gives `J < 4 (E+1)⁴/c_*⁴`, so
  `J² < 16 (E+1)⁸/c_*⁸ ≤ (E+1)⁸ E ≤ D⁹ ≤ D^D ≤ L`.

`stageParams_regime`: hence `StageParams` holds in the regime.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Stages

open Heat

/-- `ln x ≤ 2 √x`. -/
theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.log_rpow hs, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt hx.le]
  linarith

theorem one_le_log_of_e_le {J : ℝ} (hJ : Real.exp 1 ≤ J) : 1 ≤ Real.log J := by
  rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hJ

theorem two_le_of_e_le {J : ℝ} (hJ : Real.exp 1 ≤ J) : 2 ≤ J := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- `E₀ ≤ c √(J / ln J)` once `4 E₀⁴ / c⁴ ≤ J`. -/
theorem le_of_regime {cs J E₀ : ℝ} (hcs : 0 < cs) (hE₀ : 0 ≤ E₀) (hJ : Real.exp 1 ≤ J)
    (hJ4 : 4 * E₀ ^ 4 / cs ^ 4 ≤ J) : E₀ ≤ cs * Real.sqrt (J / Real.log J) := by
  have hJpos : 0 < J := by linarith [two_le_of_e_le hJ]
  have hlnJ := one_le_log_of_e_le hJ
  have hlnJpos : 0 < Real.log J := by linarith
  have hsJJ : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJpos.le
  have hlog2 := log_le_two_sqrt hJpos
  have hsJ : 0 < Real.sqrt J := Real.sqrt_pos.2 hJpos
  have hratio : Real.sqrt J / 2 ≤ J / Real.log J := by
    rw [le_div_iff₀ hlnJpos]
    have := mul_le_mul_of_nonneg_left hlog2 hsJ.le
    nlinarith
  have hsq : 2 * E₀ ^ 2 / cs ^ 2 ≤ Real.sqrt J := by
    rw [Real.le_sqrt (by positivity) hJpos.le]
    calc (2 * E₀ ^ 2 / cs ^ 2) ^ 2 = 4 * E₀ ^ 4 / cs ^ 4 := by ring
      _ ≤ J := hJ4
  have h1 : E₀ ^ 2 / cs ^ 2 ≤ J / Real.log J := by
    have : E₀ ^ 2 / cs ^ 2 = (2 * E₀ ^ 2 / cs ^ 2) / 2 := by ring
    linarith
  have h2 : E₀ ^ 2 ≤ (cs * Real.sqrt (J / Real.log J)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rwa [div_le_iff₀ (by positivity), mul_comm] at h1
  exact (pow_le_pow_iff_left₀ hE₀ (by positivity) two_ne_zero).1 h2

/-- `D ≤ J` when `E ≤ c √(J / ln J)` and `c ≤ 1/20`. -/
theorem dD_le_of_regime {cs J : ℝ} {E : ℕ} (hcs : 0 < cs) (hle : cs ≤ 1 / 20)
    (hJ : Real.exp 1 ≤ J) (hEy : (E : ℝ) ≤ cs * Real.sqrt (J / Real.log J)) :
    (dD E : ℝ) ≤ J := by
  have hJpos : 0 < J := by linarith [two_le_of_e_le hJ]
  have hlnJ := one_le_log_of_e_le hJ
  have hsJJ : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJpos.le
  have hD : (dD E : ℝ) = 20 * E := by unfold dD; push_cast; ring
  rw [hD]
  have h1 : Real.sqrt (J / Real.log J) ≤ Real.sqrt J :=
    Real.sqrt_le_sqrt (div_le_self hJpos.le hlnJ)
  have h2 : 20 * (cs * Real.sqrt (J / Real.log J)) ≤ Real.sqrt J := by
    have : 20 * cs ≤ 1 := by linarith
    calc 20 * (cs * Real.sqrt (J / Real.log J)) = (20 * cs) * Real.sqrt (J / Real.log J) := by
          ring
      _ ≤ 1 * Real.sqrt J := mul_le_mul this h1 (Real.sqrt_nonneg _) (by norm_num)
      _ = Real.sqrt J := one_mul _
  have h3 : Real.sqrt J ≤ J := by
    have hs1 : 1 ≤ Real.sqrt J := by
      rw [Real.le_sqrt (by norm_num) hJpos.le]; linarith [two_le_of_e_le hJ]
    nlinarith
  linarith

/-- `L^{200} ≤ e^{J/E}` (line 492). -/
theorem L_pow_le_of_regime {cs J : ℝ} {E : ℕ} (hcs : 0 < cs) (hle : cs ≤ 1 / 100000)
    (hJ : Real.exp 1 ≤ J) (hE4 : 4 ≤ E) (hEy : (E : ℝ) ≤ cs * Real.sqrt (J / Real.log J)) :
    lL E ^ 200 ≤ Real.exp (J / E) := by
  have hJpos : 0 < J := by linarith [two_le_of_e_le hJ]
  have hlnJ := one_le_log_of_e_le hJ
  have hlnJpos : 0 < Real.log J := by linarith
  have hEr0 : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have hEr4 : (4 : ℝ) ≤ E := by exact_mod_cast hE4
  have hDJ := dD_le_of_regime hcs (by linarith) hJ hEy
  have hD : (dD E : ℝ) = 20 * E := by unfold dD; push_cast; ring
  have hD1 : (1 : ℝ) ≤ dD E := by rw [hD]; linarith
  have hDpos : (0 : ℝ) < dD E := by linarith
  have hLpos : 0 < lL E := by unfold lL rR; positivity
  have hlogL : Real.log (lL E) = 20 * (E : ℝ) * (10 ^ 6 * Real.log (dD E)) := by
    unfold lL rR
    rw [Real.log_pow, Real.log_pow, ← hD]
    push_cast; ring
  have hlogD : Real.log (dD E) ≤ Real.log J := Real.log_le_log hDpos hDJ
  have hlogD0 : 0 ≤ Real.log (dD E) := Real.log_nonneg hD1
  have hE2 : (E : ℝ) ^ 2 ≤ cs ^ 2 * (J / Real.log J) := by
    have := pow_le_pow_left₀ hEr0.le hEy 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
  have hcs2 : cs ^ 2 ≤ 1 / 10000000000 := by
    have : cs ^ 2 ≤ (1 / 100000) ^ 2 := pow_le_pow_left₀ hcs.le hle 2
    norm_num at this ⊢; linarith
  have h1 : (E : ℝ) ^ 2 * Real.log (dD E) ≤ cs ^ 2 * (J / Real.log J) * Real.log J :=
    mul_le_mul hE2 hlogD hlogD0 (by positivity)
  have h2 : cs ^ 2 * (J / Real.log J) * Real.log J = cs ^ 2 * J := by
    field_simp
  have h3 : cs ^ 2 * J ≤ 1 / 10000000000 * J := mul_le_mul_of_nonneg_right hcs2 hJpos.le
  have hkey : 200 * Real.log (lL E) ≤ J / E := by
    rw [hlogL, le_div_iff₀ hEr0]
    have : 200 * (20 * (E : ℝ) * (10 ^ 6 * Real.log (dD E))) * E =
        4000000000 * ((E : ℝ) ^ 2 * Real.log (dD E)) := by ring
    rw [this]
    linarith only [h1, h2, h3, hJpos]
  rw [← Real.exp_log (pow_pos hLpos 200), Real.log_pow]
  exact Real.exp_le_exp.2 (by push_cast; linarith only [hkey])

/-- `J² ≤ L` (line 493). -/
theorem J_sq_le_of_regime {cs J : ℝ} {E : ℕ} (hcs : 0 < cs) (hJ : Real.exp 1 ≤ J)
    (hE4 : 4 ≤ E) (hyE : cs * Real.sqrt (J / Real.log J) < E + 1)
    (h6 : 16 ≤ (E : ℝ) * cs ^ 8) : J ^ 2 ≤ lL E := by
  have hJpos : 0 < J := by linarith [two_le_of_e_le hJ]
  have hlnJ := one_le_log_of_e_le hJ
  have hlnJpos : 0 < Real.log J := by linarith
  have hsJ : 0 < Real.sqrt J := Real.sqrt_pos.2 hJpos
  have hsJJ : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJpos.le
  have hlog2 := log_le_two_sqrt hJpos
  have hEr0 : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
  have hEr4 : (4 : ℝ) ≤ E := by exact_mod_cast hE4
  have hD : (dD E : ℝ) = 20 * E := by unfold dD; push_cast; ring
  have hD1 : (1 : ℝ) ≤ dD E := by rw [hD]; linarith
  -- `J < 4 (E + 1)⁴ / c_*⁴`
  have h1 : cs ^ 2 * (J / Real.log J) < ((E : ℝ) + 1) ^ 2 := by
    have := pow_lt_pow_left₀ hyE (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
  have h2 : cs ^ 2 * J < ((E : ℝ) + 1) ^ 2 * (2 * Real.sqrt J) := by
    rw [mul_div_assoc', div_lt_iff₀ hlnJpos] at h1
    calc cs ^ 2 * J < ((E : ℝ) + 1) ^ 2 * Real.log J := h1
      _ ≤ ((E : ℝ) + 1) ^ 2 * (2 * Real.sqrt J) :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have h3 : cs ^ 2 * Real.sqrt J < 2 * ((E : ℝ) + 1) ^ 2 := by
    have : cs ^ 2 * Real.sqrt J * Real.sqrt J < 2 * ((E : ℝ) + 1) ^ 2 * Real.sqrt J := by
      have e1 : cs ^ 2 * Real.sqrt J * Real.sqrt J = cs ^ 2 * J := by rw [mul_assoc, hsJJ]
      have e2 : 2 * ((E : ℝ) + 1) ^ 2 * Real.sqrt J = ((E : ℝ) + 1) ^ 2 * (2 * Real.sqrt J) := by
        ring
      rw [e1, e2]; exact h2
    exact lt_of_mul_lt_mul_right this hsJ.le
  have h4 : cs ^ 4 * J < 4 * ((E : ℝ) + 1) ^ 4 := by
    have := pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hJpos.le] at this
    have e1 : (cs ^ 2) ^ 2 = cs ^ 4 := by ring
    have e2 : (2 * ((E : ℝ) + 1) ^ 2) ^ 2 = 4 * ((E : ℝ) + 1) ^ 4 := by ring
    rwa [e1, e2] at this
  have h5 : cs ^ 8 * J ^ 2 < 16 * ((E : ℝ) + 1) ^ 8 := by
    have := pow_lt_pow_left₀ h4 (by positivity) two_ne_zero
    have e1 : (cs ^ 4 * J) ^ 2 = cs ^ 8 * J ^ 2 := by ring
    have e2 : (4 * ((E : ℝ) + 1) ^ 4) ^ 2 = 16 * ((E : ℝ) + 1) ^ 8 := by ring
    rwa [e1, e2] at this
  have h7 : J ^ 2 ≤ ((E : ℝ) + 1) ^ 8 * E := by
    have hc8 : 0 < cs ^ 8 := by positivity
    have h8 : 16 * ((E : ℝ) + 1) ^ 8 ≤ ((E : ℝ) * cs ^ 8) * ((E : ℝ) + 1) ^ 8 :=
      mul_le_mul_of_nonneg_right h6 (by positivity)
    have : cs ^ 8 * J ^ 2 ≤ cs ^ 8 * (((E : ℝ) + 1) ^ 8 * E) := by
      have e : ((E : ℝ) * cs ^ 8) * ((E : ℝ) + 1) ^ 8 = cs ^ 8 * (((E : ℝ) + 1) ^ 8 * E) := by
        ring
      linarith only [h5, h8, e]
    exact le_of_mul_le_mul_left this hc8
  -- `(E + 1)⁸ E ≤ D⁹ ≤ D^D ≤ L`
  have h8 : ((E : ℝ) + 1) ^ 8 * E ≤ (dD E : ℝ) ^ 9 := by
    have hE1 : (E : ℝ) + 1 ≤ dD E := by rw [hD]; linarith
    have hE2 : (E : ℝ) ≤ dD E := by rw [hD]; linarith
    calc ((E : ℝ) + 1) ^ 8 * E ≤ (dD E : ℝ) ^ 8 * dD E :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hE1 8) hE2 hEr0.le (by positivity)
      _ = (dD E : ℝ) ^ 9 := by ring
  have h9 : (dD E : ℝ) ^ 9 ≤ (dD E : ℝ) ^ dD E :=
    pow_le_pow_right₀ hD1 (by unfold dD; omega)
  have h10 : (dD E : ℝ) ^ dD E ≤ lL E := by
    unfold lL rR
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc (dD E : ℝ) = (dD E : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hD1 (by norm_num)
  linarith only [h7, h8, h9, h10]

/-- **The master facts in the regime.** -/
theorem master_regime : Regime MasterFacts := by
  refine ⟨1 / 100000, by norm_num, fun cs hcs hle => ?_⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℕ, E₀ = ⌈16 / cs ^ 8⌉₊ + 4 := ⟨_, rfl⟩
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℝ, J₀ = max (Real.exp 1) (4 * (E₀ : ℝ) ^ 4 / cs ^ 4) := ⟨_, rfl⟩
  refine ⟨⌈Real.exp J₀⌉₊ + 2, fun r hr => ?_⟩
  have hr2 : 2 ≤ r := by omega
  have hrJ : Real.exp J₀ ≤ r :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp J₀⌉₊ ≤ r))
  have hJ : J₀ ≤ Real.log r := by
    rw [← Real.log_exp J₀]; exact Real.log_le_log (Real.exp_pos _) hrJ
  have heJ : Real.exp 1 ≤ Real.log r := (hJ₀ ▸ le_max_left _ _).trans hJ
  have hJ4 : 4 * (E₀ : ℝ) ^ 4 / cs ^ 4 ≤ Real.log r := (hJ₀ ▸ le_max_right _ _).trans hJ
  have hy0 : 0 ≤ cs * Real.sqrt (Real.log r / Real.log (Real.log r)) := by positivity
  have hEdef : pE cs r = ⌊cs * Real.sqrt (Real.log r / Real.log (Real.log r))⌋₊ := rfl
  have hEy : (pE cs r : ℝ) ≤ cs * Real.sqrt (Real.log r / Real.log (Real.log r)) := by
    rw [hEdef]; exact Nat.floor_le hy0
  have hyE : cs * Real.sqrt (Real.log r / Real.log (Real.log r)) < pE cs r + 1 := by
    rw [hEdef]; exact Nat.lt_floor_add_one _
  have hE₀16 : 16 / cs ^ 8 ≤ (E₀ : ℝ) := by
    rw [hE₀]; push_cast; linarith [Nat.le_ceil (16 / cs ^ 8)]
  have hyE₀ := le_of_regime hcs (Nat.cast_nonneg E₀) heJ hJ4
  have hEge : E₀ ≤ pE cs r := by rw [hEdef]; exact Nat.le_floor hyE₀
  have hE4 : 4 ≤ pE cs r := by
    have : 4 ≤ E₀ := by rw [hE₀]; omega
    omega
  have h6 : 16 ≤ (pE cs r : ℝ) * cs ^ 8 := by
    have hEE₀ : (E₀ : ℝ) ≤ pE cs r := by exact_mod_cast hEge
    have := hE₀16.trans hEE₀
    rwa [div_le_iff₀ (by positivity)] at this
  refine ⟨hr2, heJ, hE4, ?_, J_sq_le_of_regime hcs heJ hE4 hyE h6⟩
  rw [pk_eq]
  exact L_pow_le_of_regime hcs hle heJ hE4 hEy

/-- **The parameter facts of the stage process hold in the regime.** -/
theorem stageParams_regime : Regime StageParams :=
  master_regime.mono fun _ _ h => stageParams_of_master h

end CommunicationComplexity.SubpolyRank.Construct.Stages
