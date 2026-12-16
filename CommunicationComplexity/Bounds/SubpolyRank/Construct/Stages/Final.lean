import CommunicationComplexity.Bounds.SubpolyRank.Construct.Stages.Step

/-!
# The first stage and the final fits (§4.1, §4.7)

* `initPts`: the initial points `p_i = (F_{i,c})_{c}/√r` on the selected columns (line 507),
  on the initial variables; `‖p_i‖ = 1`.
* `endInv_one`: stage one (no appends, line 533). The linear fit of the basis representation
  `F_{·y} = ∑_c F_{·,col c} w_{y,c}` with `|w_{y,c}| ≤ 1` (Cramer, lines 506–508) has scaled norm
  at most `γ r t_1^{1-E}/√h = R^{E-1} ≤ R^E` at stage one (line 522: `a_0 ≤ 1`, and the entry
  bound of line 523).
* `finalFits_of_layout`: given a layout on `Fin n` with `ln n ≤ k⁵`, the cycle outcomes, and the
  parameter facts of the regime (the total mass `ρ^{N_* m} ≥ e^{-k L^{10}}` and the total added
  squared radius `N_* m karr α² ≤ 3`, §4.7 lines 841–845), the final fits (4.4) exist: at
  `t_m = 1` the stage-`m` fit of every surviving pair has norm at most `2 R^E / 2^m`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Stages

open Heat
open scoped InnerProductSpace

universe u v

variable {cs : ℝ} {r : ℕ} {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] {F : X → Y → ℝ}
  {τ : Type} [Fintype τ] [DecidableEq τ] {ν : FinDist Y}

/-- The initial points: row `i` on the selected columns, divided by `√r`, on the initial
variables. -/
noncomputable def initPts (Λ : Layout cs r τ) (F : X → Y → ℝ) (col : Fin r → Y) :
    X → EuclideanSpace ℝ τ :=
  fun i => linv Λ.ι fun c => F i (col c) / Real.sqrt r

/-- The scaled norm of the linear fit at stage one: `γ √r t_1 √r / (√h t_1^E) = R^E / R`. -/
theorem linCoef_eq (hP : LoopParams cs r) :
    pγ cs r * Real.sqrt r * pt cs r 1 / (Real.sqrt (ph cs r) * pt cs r 1 ^ pE cs r) *
      Real.sqrt r = rR (pE cs r) ^ pE cs r / rR (pE cs r) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hP.one_le_r
  have hk : 0 < pk cs r := Real.exp_pos _
  have hT := hP.pT_pos
  have hR := hP.R_pos
  have hsq : Real.sqrt (ph cs r) = pk cs r * pT cs r := by
    unfold ph
    rw [show pk cs r ^ 2 * pT cs r ^ 2 = (pk cs r * pT cs r) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsq]
  unfold pγ pt
  rw [pow_one, div_pow]
  field_simp
  rw [Real.sq_sqrt hr.le]

/-- **Stage one** (lines 506–509, 522–524, 534). -/
theorem endInv_one (hP : LoopParams cs r) (Λ : Layout cs r τ)
    (hF : ∀ i y, F i y = 1 ∨ F i y = -1) {col : Fin r → Y} {wb : Y → Fin r → ℝ}
    (hwb : ∀ y c, |wb y c| ≤ 1) (hcol : ∀ i y, F i y = ∑ c, F i (col c) * wb y c) :
    EndInv cs r F ν Λ 1 (initPts Λ F col) fun _ => Set.univ := by
  classical
  have hr : (0 : ℝ) < r := by exact_mod_cast hP.one_le_r
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hmem : ∀ c, Λ.ι c ∈ Λ.old (1 + 1) 0 := fun c => (Λ.old_init _).2 ⟨c, rfl⟩
  -- the linear monomials
  let φ : Fin r → Mon Λ.gr (Λ.old (1 + 1) 0) (pG cs r 1) := fun c =>
    ⟨Pi.single (Λ.ι c) 1, single_mem_monSet (hmem c) (by rw [Λ.gr_ι]; exact hP.one_le_G)
      hP.one_le_G⟩
  have hφ : Function.Injective φ := by
    intro c c' hcc
    have h1 := congrArg (fun ν : Mon Λ.gr (Λ.old (1 + 1) 0) (pG cs r 1) => ν.1 (Λ.ι c)) hcc
    simp only [φ, Pi.single_eq_same] at h1
    by_contra hne
    rw [Pi.single_eq_of_ne (fun h => hne (Λ.ι_inj h))] at h1
    exact one_ne_zero h1
  set κ := pγ cs r * Real.sqrt r * pt cs r 1 / (Real.sqrt (ph cs r) * pt cs r 1 ^ pE cs r)
    with hκ
  have hκ0 : 0 ≤ κ := by
    have := hP.pt_pos 1
    have : 0 < pγ cs r := by
      unfold pγ; have := hP.pT_pos; have : 0 < pk cs r := Real.exp_pos _; positivity
    positivity
  let wlin : Y → EuclideanSpace ℝ (Mon Λ.gr (Λ.old (1 + 1) 0) (pG cs r 1)) :=
    fun y => linv φ fun c => κ * wb y c
  -- it fits
  have hfits : ∀ x y, Fits Λ.gr (Λ.old (1 + 1) 0) (pG cs r 1)
      (stageZ (ph cs r) (pt cs r 1) (initPts Λ F col) x)
      (stageTgt (pγ cs r) (pt cs r 1) (pE cs r) F x y) (wlin y) := by
    intro x y i
    have ht := hP.pt_pos 1
    rw [inner_linv]
    have hev : ∀ c, evalV Λ.gr (Λ.old (1 + 1) 0) (pG cs r 1)
        (stageZ (ph cs r) (pt cs r 1) (initPts Λ F col) x i) (φ c) =
        Real.sqrt (ph cs r) / pt cs r 1 * (F i (col c) / Real.sqrt r - F x (col c) / Real.sqrt r) := by
      intro c
      simp only [evalV, φ, pmon_single, stageZ, initPts]
      simp [linv_apply_self Λ.ι_inj]
    simp only [hev]
    unfold stageTgt
    rw [hcol i y, hcol x y, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hκ]
    have hh : 0 < Real.sqrt (ph cs r) := by
      unfold ph; have := hP.pT_pos; have : 0 < pk cs r := Real.exp_pos _
      exact Real.sqrt_pos.2 (by positivity)
    field_simp
  -- its norm
  have hnorm : ∀ y, ‖wlin y‖ ≤ rR (pE cs r) ^ pE cs r := by
    intro y
    have h1 : ‖wlin y‖ ^ 2 ≤ (κ * Real.sqrt r) ^ 2 := by
      rw [norm_sq_linv hφ, mul_pow, Real.sq_sqrt hr.le]
      calc ∑ c, (κ * wb y c) ^ 2 ≤ ∑ _c : Fin r, κ ^ 2 := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [mul_pow]
            have : wb y c ^ 2 ≤ 1 := by
              rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hwb y c)
            nlinarith [sq_nonneg κ]
        _ = κ ^ 2 * r := by simp [mul_comm]
    have h2 : ‖wlin y‖ ≤ κ * Real.sqrt r :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
    rw [linCoef_eq hP] at h2
    refine h2.trans (div_le_self (pow_nonneg hP.R_pos.le _) hP.one_le_R)
  refine ⟨fun i v hv => ?_, fun i => ?_, fun x y => isMinFit_mfit_of_fits (hfits x y),
    fun x y _ => ?_, fun x => ?_⟩
  · refine linv_apply_of_notMem _ fun c hc => hv ?_
    rw [← hc]; exact hmem c
  · have h1 : ‖initPts Λ F col i‖ ^ 2 = 1 := by
      unfold initPts
      rw [norm_sq_linv Λ.ι_inj]
      have : ∀ c, (F i (col c) / Real.sqrt r) ^ 2 = 1 / r := by
        intro c
        rw [div_pow, Real.sq_sqrt hr.le]
        rcases hF i (col c) with h | h <;> rw [h] <;> norm_num
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h1]
    have := hP.rad_nonneg
    unfold radF
    have : (0 : ℝ) ≤ ((nStar (pE cs r) * 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · refine (norm_mfit_le (hfits x y)).trans ((hnorm y).trans ?_)
    unfold capB
    norm_num
  · rw [FinDist.eventMass_univ]
    exact pow_le_one₀ (massF_pos cs r).le (massF_le_one cs r)

/-- **The final fits** (4.4) from a layout on `Fin n`, the cycle outcomes and the parameter facts
(§4.7). -/
theorem finalFits_of_layout (hP : LoopParams cs r) (hF : ∀ i y, F i y = 1 ∨ F i y = -1)
    (hrank : (Matrix.of F).rank ≤ r) {col : Fin r → Y} {wb : Y → Fin r → ℝ}
    (hwb : ∀ y c, |wb y c| ≤ 1) (hcol : ∀ i y, F i y = ∑ c, F i (col c) * wb y c)
    (hCO : ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r → CycleOutcome cs r jp F)
    (hmass : Real.exp (-(pk cs r * lL (pE cs r) ^ 10)) ≤
      massF cs r ^ (nStar (pE cs r) * pm cs r))
    (hrad : 1 + ((nStar (pE cs r) * pm cs r : ℕ) : ℝ) * radF cs r ≤ 4)
    {n : ℕ} (Λ : Layout cs r (Fin n)) (hn : 1 ≤ n) (hlog : Real.log n ≤ pk cs r ^ 5) :
    FinalFits cs r F ν := by
  classical
  obtain ⟨p, Sv, h⟩ := endInv_last hP hF hrank hCO (endInv_one (ν := ν) hP Λ hF hwb hcol)
  have hfin := Λ.old_final
  have hsub : monSet Λ.gr (Λ.old (pm cs r + 1) 0) (pG cs r (pm cs r)) ⊆
      monSet Λ.gr Finset.univ (pG cs r (pm cs r)) := monSet_mono (Finset.subset_univ _) le_rfl
  refine ⟨n, Λ.gr, p, hn, hlog, Λ.gr_pos, fun i => ?_, fun x => ?_⟩
  · have h1 := (h.rad i).trans hrad
    have h2 : ‖p i‖ ^ 2 ≤ 2 ^ 2 := by norm_num; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h2
  · refine ⟨Finset.univ.filter (· ∈ Sv x), ?_, fun y hy => ?_⟩
    · rw [← FinDist.eventMass_coe_finset]
      have : ((Finset.univ.filter (· ∈ Sv x) : Finset Y) : Set Y) = Sv x := by
        ext y; simp
      rw [this]
      exact hmass.trans (h.mass x)
    · rw [Finset.mem_filter] at hy
      refine ⟨transfer (fitAt cs r F Λ.gr (Λ.old (pm cs r + 1) 0) (pG cs r (pm cs r)) (pm cs r)
        p x y), ?_, fun i => ?_⟩
      · rw [norm_transfer hsub]
        exact h.bound x y hy.2
      · have hf := fits_transfer hsub (fun _ _ _ => rfl) (h.fit x y).1 i
        rw [hP.pt_m] at hf
        unfold stageTgt at hf
        rw [one_pow, div_one] at hf
        unfold stageZ at hf
        rw [div_one] at hf
        exact hf

end CommunicationComplexity.SubpolyRank.Construct.Stages
