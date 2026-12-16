import CommunicationComplexity.Bounds.SubpolyRank.Construct.ThirdMoment
import CommunicationComplexity.Bounds.SubpolyRank.Construct.ThirdParams
import CommunicationComplexity.Bounds.SubpolyRank.Construct.ThirdEval

/-!
# Hypothesis (iii) of Proposition 3.1 on a qualified column (§4.6, lines 828–835)

`thirdHyp : ThirdHyp` (pinned in `Construct/Pins.lean`): in the regime `0 < c_* ≤ 10⁻⁵`,
`r ≥ kThreshold c_*`, for a qualified column with `a = ‖wcur‖ > 2^{-m}`, condition (iii) of
Proposition 3.1 (`CondIII`) holds for the damped algebra and the limiting maps
`Φ_s = (R̄_s ⊗ I) 𝒜_s`.

Following the paper: `θ = γ F_{xy}/(a t_j^E)`, and `m_s` is `W² + 2θW` in moment coordinates
(`momV`), where `W` is the polynomial of the column (`wPoly`). Then

* `|θ| ≤ 2^m/k ≤ L^{-10}` (`theta_le`, line 569);
* `W² + 2θW` vanishes at every base difference `z_i` of the limiting points: there
  `W(z_i) = γ(F_{iy} - F_{xy})/(a t_j^E)` (`sum_wPoly_pmon` and the fit of `U_{j-1}`), so
  `W² + 2θW = (γ/(a t_j^E))² (F_{iy}² - F_{xy}²) = 0` by (4.3). It lives on base monomials, so the
  self-adjoint `R̄_s` fixes it (the last clause of `LimitRel`), and `Φ_s^* = 𝒜_s^*` on it;
* `𝒜_s^*(m_s ⊗ 1^{⊗s}) = Δ_s(W² + 2θW)` in the damped basis (`anaM_adjoint_momV`; its support has
  grade at most `2G_{j-1} ≤ b_s`), and `Δ_s(W²) = C_s(T)` (`coverSum_tensT`);
* `‖m_s‖ ≤ 4R^{2E} + 2|θ| · 2R^E ≤ B² + 2|θ|B` (`sum_sq_sqC_le`, `sum_sq_lin_le`).
-/

namespace CommunicationComplexity.SubpolyRank.Construct

namespace Third

open Finset Heat
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

omit [Fintype τ] in
theorem base_subset_loc {E : ℕ} {base room : Finset τ} {loc : ℕ → Finset τ}
    (h : LocRel E base room loc) : ∀ e, e ≤ pemax E → base ⊆ loc e := by
  intro e
  induction e with
  | zero => intro _; rw [h.1]
  | succ e ih => intro he; exact (ih (by omega)).trans (h.2.1 e (by omega))

theorem peu_le (E s : ℕ) : peu E s ≤ pemax E := by
  unfold peu pemax
  omega

theorem mw_pos {s : ℕ} (hs : 1 ≤ s) : 0 < mw s := by
  unfold mw
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  positivity

theorem sq_eq_one_of {f : ℝ} (h : f = 1 ∨ f = -1) : f ^ 2 = 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

/-- **Hypothesis (iii) on a qualified column** (§4.6, lines 828–835), for fixed parameters in the
regime `0 < c_* ≤ 10⁻⁵`, `r ≥ kThreshold c_*`. -/
theorem condIII_qualified {cs : ℝ} (hcs : 0 < cs) (hcs1 : cs ≤ 1 / 100000) {r : ℕ}
    (hr : kThreshold cs ≤ r) {jp : ℕ} (hjp : 1 ≤ jp) (hjm : jp + 1 ≤ pm cs r)
    {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → ℝ) (gr : τ → ℕ)
    (base old room : Finset τ) (C : ℕ) (p : X → EuclideanSpace ℝ τ)
    (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1))))
    (hC : CycleHyps gr base cs r jp F old room C p wprev wcur) (loc : ℕ → Finset τ)
    (q : X → EuclideanSpace ℝ τ) (hloc : LocRel (pE cs r) base room loc)
    (hq : ∀ i v, v ∉ room → q i v = 0) (x : X) (Rb : RbT gr (pE cs r) (pG cs r (jp + 1)) loc)
    (Pb : PbT gr (pE cs r) (pG cs r (jp + 1)) loc)
    (hlim : LimitRel base (ph cs r) (pt cs r (jp + 1)) (p + q) x Rb Pb) (y : Y)
    (hQ : Qualified cs r ‖wcur x y‖ ‖wprev x y‖) (ha : ((2 : ℝ) ^ pm cs r)⁻¹ < ‖wcur x y‖)
    (A : HeatAlg (nV gr base (pE cs r) (pG cs r (jp + 1))))
    (hA : A.c = dc gr base (g0 (pE cs r) (pG cs r (jp + 1)))) :
    CondIII (pE cs r) A (phiMap base Rb) (cycT gr base cs r jp (wprev x y) (wcur x y)) := by
  obtain ⟨hF, -, hgr, -, hbo, hro, -, -, -, hfit, -⟩ := hC
  have hE2 : 2 ≤ pE cs r := two_le_kFloor hcs hr
  have hE1 : 1 ≤ pE cs r := by omega
  set a := ‖wcur x y‖ with ha_def
  set W := wPoly gr base cs r jp (wprev x y) a with hWdef
  have ha0 : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hR0 : 0 < rR (pE cs r) := rR_pos hE1
  have hGG : pG cs r (jp + 1) = dD (pE cs r) ^ 10 * pG cs r jp := pG_succ cs r jp
  -- the tensors of the column
  have hT : cycT gr base cs r jp (wprev x y) (wcur x y) =
      fun s => tensT gr base (g0 (pE cs r) (pG cs r (jp + 1))) W s := by
    funext s
    unfold cycT
    rw [ite_eq_left hQ]
  rw [hT]
  -- `θ`
  have hpT : 0 < pT cs r := pow_pos hR0 _
  have hpt : 0 < pt cs r (jp + 1) := div_pos hpT (pow_pos hR0 _)
  have hγ : 0 ≤ pγ cs r := by
    unfold pγ
    have : 0 < pk cs r := by rw [pk_eq]; exact Real.exp_pos _
    positivity
  set κ := pγ cs r / (a * pt cs r (jp + 1) ^ pE cs r) with hκ
  have hκ0 : 0 ≤ κ := div_nonneg hγ (mul_nonneg ha0.le (pow_nonneg hpt.le _))
  set θ := κ * F x y with hθdef
  have hFx : |F x y| = 1 := by
    rcases hF x y with h | h <;> rw [h] <;> norm_num
  have hθ : |θ| ≤ (lL (pE cs r) ^ 10)⁻¹ := by
    rw [hθdef, abs_mul, hFx, mul_one, abs_of_nonneg hκ0]
    exact theta_le hcs hcs1 hr hjm (by omega) ha
  -- the moment vectors
  set P : (τ → ℕ) → ℝ := fun ν => sqC W ν + 2 * θ * W ν with hPdef
  refine ⟨θ, hθ, fun s => momV gr (loc (peu (pE cs r) s)) (pbu (pE cs r) (pG cs r (jp + 1)) s)
    (mw s) P, fun s hs1 hs2 => ?_⟩
  set S₁ := monSet gr base (pG cs r jp) with hS₁
  set S₂ := monSet gr base (2 * pG cs r jp) with hS₂
  set Sl := monSet gr (loc (peu (pE cs r) s)) (pbu (pE cs r) (pG cs r (jp + 1)) s) with hSl
  set mv := momV gr (loc (peu (pE cs r) s)) (pbu (pE cs r) (pG cs r (jp + 1)) s) (mw s) with hmv
  have hβ0 : 0 < mw s := mw_pos hs1
  have hWs : ∀ ν, W ν ≠ 0 → ν ∈ S₁ := wPoly_support gr base cs r jp (wprev x y) a
  have hS12 : ∀ ν ∈ S₁, ∀ μ ∈ S₁, ν + μ ∈ S₂ := fun ν hν μ hμ =>
    monSet_add_mem hgr subset_rfl le_rfl hν hμ
  have hS1S2 : S₁ ⊆ S₂ := fun ν hν => monSet_mono hgr subset_rfl (by omega) hν
  have hPs : ∀ ν, P ν ≠ 0 → ν ∈ S₂ := by
    intro ν hν
    by_cases hc : sqC W ν = 0
    · refine hS1S2 (hWs ν fun h => hν ?_)
      simp only [hPdef, hc, h, mul_zero, add_zero]
    · exact sqC_support S₁ S₂ W hWs hS12 ν hc
  have hS2l : S₂ ⊆ Sl := by
    intro ν hν
    refine monSet_mono hgr (base_subset_loc hloc _ (peu_le (pE cs r) s)) ?_ hν
    rw [hGG]
    exact two_mul_le_pbu hE1 (pG cs r jp) s hs2
  have hPl : ∀ ν, P ν ≠ 0 → ν ∈ Sl := fun ν h => hS2l (hPs ν h)
  -- `R̄_s` fixes `m_s`
  have hbase : ∀ ν : muT gr (pE cs r) (pG cs r (jp + 1)) loc s, (∃ v, v ∉ base ∧ ν.1 v ≠ 0) →
      mv P ν = 0 := by
    rintro ν ⟨v, hv, hνv⟩
    have hP0 : P ν.1 = 0 := by
      by_contra h
      exact hνv (monSet_eq_zero (hPs ν.1 h) hv)
    change P ν.1 / mw s ^ mdeg ν.1 = 0
    rw [hP0, zero_div]
  have horth : ∀ i, ⟪mv P, momEvalV gr (loc (peu (pE cs r) s)) (pbu (pE cs r) (pG cs r (jp + 1)) s)
      (mw s) (stageZ (ph cs r) (pt cs r (jp + 1)) (p + q) x i)⟫_ℝ = 0 := by
    intro i
    set z := stageZ (ph cs r) (pt cs r (jp + 1)) (p + q) x i with hz
    rw [hmv, inner_momV_momEvalV gr _ _ hβ0.ne' P z]
    have h1 : ∑ ν ∈ Sl, P ν * pmon ν z = ∑ ν ∈ S₂, P ν * pmon ν z := by
      refine (sum_subset hS2l fun ν _ hν => ?_).symm
      have : P ν = 0 := by
        by_contra h
        exact hν (hPs ν h)
      rw [this, zero_mul]
    have h2 : ∑ ν ∈ S₂, W ν * pmon ν z = ∑ ν ∈ S₁, W ν * pmon ν z := by
      refine (sum_subset hS1S2 fun ν _ hν => ?_).symm
      have : W ν = 0 := by
        by_contra h
        exact hν (hWs ν h)
      rw [this, zero_mul]
    have h3 : ∑ ν ∈ S₂, P ν * pmon ν z =
        (∑ ν ∈ S₁, W ν * pmon ν z) ^ 2 + 2 * θ * ∑ ν ∈ S₁, W ν * pmon ν z := by
      rw [← sum_sqC_pmon S₁ S₂ W hWs hS12 z, ← h2, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun ν _ => ?_
      simp only [hPdef]
      ring
    -- the value of `W` at `z`
    have hqb : ∀ v ∈ base, q i v = 0 ∧ q x v = 0 := by
      intro v hv
      have hvr : v ∉ room := fun h => Finset.disjoint_left.1 hro h (hbo hv)
      exact ⟨hq i v hvr, hq x v hvr⟩
    have hV : ∑ ν ∈ S₁, W ν * pmon ν z = κ * (F i y - F x y) := by
      rw [hz, hS₁, hWdef, sum_wPoly_pmon gr base cs r jp hE1 p q x i hqb (wprev x y) a,
        (hfit x y).1 i]
      unfold stageTgt
      rw [pt_eq hE1 jp, hκ, mul_pow]
      have : pt cs r (jp + 1) ^ pE cs r ≠ 0 := pow_ne_zero _ hpt.ne'
      have : rR (pE cs r) ^ pE cs r ≠ 0 := pow_ne_zero _ hR0.ne'
      field_simp
    rw [h1, h3, hV, hθdef]
    have hi := sq_eq_one_of (hF i y)
    have hx := sq_eq_one_of (hF x y)
    linear_combination κ ^ 2 * hi - κ ^ 2 * hx
  have hm : Rb s (mv P) = mv P := hlim.2.2.2.2 s hs1 hs2 _ hbase horth
  -- the weighted norm bounds
  obtain ⟨hε8, hε1⟩ := eps_le hE1 hs1 hs2
  have hε0 : 0 ≤ 1 / (rR (pE cs r) * mw s) := by positivity
  have hWdiv := wPoly_div gr base cs r jp hE1 (wprev x y) a (mw s) hβ0.ne'
  have hsum := sum_wh_sq_le gr base cs r jp (wprev x y) ha0 hQ.2
  have hwh := wh_support gr base cs r jp (wprev x y) a
  set K := rR (pE cs r) ^ pE cs r with hKdef
  have hK : 0 ≤ K * 2 := by positivity
  have hn2 : ‖mv (sqC W)‖ ≤ (K * 2) ^ 2 :=
    norm_momV_le gr _ _ _ _ (by positivity)
      (sum_sq_sqC_le Sl S₁ W _ hβ0.ne' _ _ 2 hε8 hWdiv hwh hsum)
  have hn1 : ‖mv W‖ ≤ K * 2 :=
    norm_momV_le gr _ _ _ _ hK (sum_sq_lin_le Sl S₁ W _ _ _ _ 2 hε0 hε1 hWdiv hwh hsum)
  have hsplit : mv P = mv (sqC W) + (2 * θ) • mv W := momV_add_smul gr _ _ _ (sqC W) W (2 * θ)
  refine ⟨?_, ?_⟩
  · -- the norm
    show ‖mv P‖ ≤ _
    rw [hsplit]
    have hB : bB (pE cs r) = 4 * K := rfl
    have hRE : 0 ≤ K := by positivity
    calc ‖mv (sqC W) + (2 * θ) • mv W‖ ≤ ‖mv (sqC W)‖ + ‖(2 * θ) • mv W‖ := norm_add_le _ _
      _ = ‖mv (sqC W)‖ + 2 * |θ| * ‖mv W‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
      _ ≤ (K * 2) ^ 2 + 2 * |θ| * (K * 2) := by
          have := mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℝ) ≤ 2 * |θ|)
          linarith
      _ ≤ bB (pE cs r) ^ 2 + 2 * |θ| * bB (pE cs r) := by
          rw [hB]
          have h1 : (K * 2) ^ 2 ≤ (4 * K) ^ 2 := by nlinarith
          have h2 : 2 * |θ| * (K * 2) ≤ 2 * |θ| * (4 * K) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
  · -- the identity
    show _ = ContinuousLinearMap.adjoint (phiMap base Rb s) (tensM (mv P) _)
    rw [phiMap_adjoint_tensM base Rb s (hlim.1 s hs1 hs2).1 _ hm, hmv,
      anaM_adjoint_momV gr base (g0 (pE cs r) (pG cs r (jp + 1))) _ _ hβ0.ne' P hPl s,
      coverSum_tensT gr base _ A hA W (wPoly_zero gr base cs r jp (wprev x y) a) s]
    exact (tensT_add_smul gr base _ (sqC W) W (2 * θ) s).symm

end Third

universe u v

/-- **Hypothesis (iii) of Proposition 3.1 on a qualified column** (§4.6, lines 828–835): with
`c_{*,0} = 10⁻⁵` and `r₀ = kThreshold c_*`, for every qualified column with `a > 2^{-m}`,
`CondIII` holds for the damped algebra and `Φ = phiMap base R̄`, with `θ = γ F_{xy}/(a t_j^E)` and
`m_s = W² + 2θW` in moment coordinates. -/
theorem thirdHyp : ThirdHyp.{u, v} := by
  rw [thirdHyp_iff]
  refine ⟨1 / 100000, by norm_num, fun cs hcs hcs1 => ⟨kThreshold cs, fun r hr => ?_⟩⟩
  intro jp hjp hjm X Y _ _ F τ _ _ gr base old room C p wprev wcur hC loc q hloc hq x Rb Pb hlim
    y hQ ha A hA
  exact Third.condIII_qualified hcs hcs1 hr hjp hjm F gr base old room C p wprev wcur hC loc q
    hloc hq x Rb Pb hlim y hQ ha A hA

end CommunicationComplexity.SubpolyRank.Construct
