import CommunicationComplexity.Bounds.SubpolyRank.Construct.Stages.Layout

/-!
# The cycles of a stage and the maximization argument (§4.2, lines 532–576)

The stage process of Luo §4.2 on a fixed variable layout (`Layout`), as invariants carried from
cycle to cycle and from stage to stage.

* `fitAt S b j p x y`: the minimal fit of the pair `(x, y)` at stage `j` (scale `t_j`), on the
  variables `S` with grade bound `b`, for the points `p`; `FitOK` says that it is the minimal fit
  (it exists).
* `EndInv jp p Sv`: the state at the end of stage `jp` (variables `old (jp + 1) 0`): points
  supported on these variables with `‖p_i‖² ≤ 1 + N_* jp · karr α²`, the minimal fits exist, every
  surviving pair has `a_{jp} ≤ 2 R^E / 2^{jp}`, and every anchor keeps mass at least
  `ρ^{N_* jp}`, `ρ = e^{-k ln(1 + r)}/4`.
* `CycInv jp c p Sv`: the state at the start of cycle `c` of stage `jp + 1`: as above, and every
  surviving pair has either `a ≤ 2 R^E / 2^{jp+1}` or `a² ≤ (1 - η²)^c (R^E)² a_{jp}²`.

The transitions:

* `cycInv_zero`: at entry to a stage, the rescaled previous fit (degree `l` gains `R^{E-l}`, here
  bounded by `R^E`) bounds the new minimum (lines 523–524);
* `cycInv_succ`: one cycle. `CycleOutcome` gives the appended coordinates, the restriction `S`
  of Lemma 4.1 and the exceptional set at every anchor. A column is *good* when its minimal fit
  moves by at most `η a`. If the good columns carry half of the restricted mass, keep the good
  columns outside the exceptional set, otherwise keep the failures (lines 555–561). Kept good
  columns have `a ≤ 2 R^E / 2^{jp+1}`: otherwise they qualify and exceed `2^{-m}`, which
  `CycleOutcome` excludes (lines 567–569, 573–576). A failure multiplies the squared minimum by
  at most `1 - η²` (Pythagoras, line 570). Every cycle keeps at least a quarter of the restricted
  mass;
* `endInv_succ`: after `N_*` cycles, `(1 - η²)^{N_*} R^{2E} ≤ 1/4` turns the second alternative
  into `a_{jp+1} ≤ a_{jp}/2 ≤ 2 R^E / 2^{jp+1}` (lines 570–573).

This is the maximization of `2^j a_j` (lines 563–576) run forward: the invariant `a_j ≤ 2R^E/2^j`
for the surviving pairs is the bound (4.4) at every stage. Unlike the paper, an anchor does not
stop early: the selection is repeated at every cycle. This keeps the argument uniform; the mass
bound `ρ^{N_*}` per stage already counts every cycle (§4.7, lines 841–842).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Stages

open Heat
open scoped InnerProductSpace

universe u v

/-! ### Parameters -/

/-- The elementary parameter facts the loop uses (all hold in the regime, `Regime.lean`). -/
structure LoopParams (cs : ℝ) (r : ℕ) : Prop where
  one_le_r : 1 ≤ r
  one_le_m : 1 ≤ pm cs r
  two_le_R : 2 ≤ rR (pE cs r)
  eta_sq_le : eta (pE cs r) ^ 2 ≤ 1
  decay : (1 - eta (pE cs r) ^ 2) ^ nStar (pE cs r) * (rR (pE cs r) ^ pE cs r) ^ 2 ≤ 1 / 4
  G_mono : ∀ j, pG cs r j ≤ pG cs r (j + 1)
  one_le_G : 1 ≤ pG cs r 1
  rad_nonneg : 0 ≤ karr (pE cs r) * alpha (pk cs r) ^ 2

/-- The mass kept by one cycle: `e^{-k ln(1 + r)} / 4`. -/
noncomputable def massF (cs : ℝ) (r : ℕ) : ℝ := Real.exp (-(pk cs r * Real.log (1 + r))) / 4

/-- The squared radius added by one cycle: `karr · α²`. -/
noncomputable def radF (cs : ℝ) (r : ℕ) : ℝ := karr (pE cs r) * alpha (pk cs r) ^ 2

/-- The bound `2 R^E / 2^j` of (4.4) at stage `j`. -/
noncomputable def capB (cs : ℝ) (r j : ℕ) : ℝ := 2 * rR (pE cs r) ^ pE cs r / 2 ^ j

theorem massF_pos (cs : ℝ) (r : ℕ) : 0 < massF cs r := by unfold massF; positivity

theorem massF_le_one (cs : ℝ) (r : ℕ) : massF cs r ≤ 1 := by
  unfold massF
  have h1 : Real.exp (-(pk cs r * Real.log (1 + r))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    refine mul_nonneg (Real.exp_pos _).le (Real.log_nonneg ?_)
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  linarith

theorem capB_succ (cs : ℝ) (r j : ℕ) : capB cs r j = 2 * capB cs r (j + 1) := by
  unfold capB; rw [pow_succ]; field_simp

namespace LoopParams

variable {cs : ℝ} {r : ℕ} (hP : LoopParams cs r)
include hP

theorem R_pos : 0 < rR (pE cs r) := by linarith [hP.two_le_R]

theorem one_le_R : 1 ≤ rR (pE cs r) := by linarith [hP.two_le_R]

theorem eta_nonneg : 0 ≤ eta (pE cs r) := by
  unfold eta lL; have := hP.R_pos; positivity

theorem pT_pos : 0 < pT cs r := pow_pos hP.R_pos _

theorem pt_pos (j : ℕ) : 0 < pt cs r j := div_pos hP.pT_pos (pow_pos hP.R_pos _)

theorem pt_succ (j : ℕ) : pt cs r j = rR (pE cs r) * pt cs r (j + 1) := by
  unfold pt
  have := hP.R_pos.ne'
  rw [pow_succ]
  field_simp

theorem pt_m : pt cs r (pm cs r) = 1 := by
  unfold pt pT
  exact div_self (pow_pos hP.R_pos _).ne'

theorem pT_inv_le : (pT cs r)⁻¹ ≤ ((2 : ℝ) ^ pm cs r)⁻¹ := by
  unfold pT
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hP.two_le_R _)

theorem capB_nonneg (j : ℕ) : 0 ≤ capB cs r j := by
  unfold capB; have := hP.R_pos; positivity

theorem le_capB {j : ℕ} (hj : j ≤ pm cs r) : ((2 : ℝ) ^ pm cs r)⁻¹ ≤ capB cs r j := by
  unfold capB
  have h1 : (1 : ℝ) ≤ rR (pE cs r) ^ pE cs r := one_le_pow₀ hP.one_le_R
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ pm cs r := pow_le_pow_right₀ (by norm_num) hj
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) j]

end LoopParams

/-! ### Fits at a stage -/

section Defs

variable (cs : ℝ) (r : ℕ) {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] (F : X → Y → ℝ)
  {τ : Type} [Fintype τ] [DecidableEq τ] (gr : τ → ℕ)

/-- The minimal fit of `(x, y)` at stage `j` on the variables `S` with grade bound `b`. -/
noncomputable def fitAt (S : Finset τ) (b j : ℕ) (p : X → EuclideanSpace ℝ τ) (x : X) (y : Y) :
    EuclideanSpace ℝ (Mon gr S b) :=
  mfit gr S b (stageZ (ph cs r) (pt cs r j) p x) (stageTgt (pγ cs r) (pt cs r j) (pE cs r) F x y)

/-- `fitAt` is the minimal fit (the minimal fit exists). -/
def FitOK (S : Finset τ) (b j : ℕ) (p : X → EuclideanSpace ℝ τ) (x : X) (y : Y) : Prop :=
  IsMinFit gr S b (stageZ (ph cs r) (pt cs r j) p x)
    (stageTgt (pγ cs r) (pt cs r j) (pE cs r) F x y) (fitAt cs r F gr S b j p x y)

variable (ν : FinDist Y) (Λ : Layout cs r τ)

/-- **The state at the end of stage `jp`.** -/
structure EndInv (jp : ℕ) (p : X → EuclideanSpace ℝ τ) (Sv : X → Set Y) : Prop where
  supp : ∀ i v, v ∉ Λ.old (jp + 1) 0 → p i v = 0
  rad : ∀ i, ‖p i‖ ^ 2 ≤ 1 + ((nStar (pE cs r) * jp : ℕ) : ℝ) * radF cs r
  fit : ∀ x y, FitOK cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y
  bound : ∀ x, ∀ y ∈ Sv x,
    ‖fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y‖ ≤ capB cs r jp
  mass : ∀ x, massF cs r ^ (nStar (pE cs r) * jp) ≤ ν.eventMass (Sv x)

/-- **The state at the start of cycle `c` of stage `jp + 1`.** -/
structure CycInv (jp c : ℕ) (p : X → EuclideanSpace ℝ τ) (Sv : X → Set Y) : Prop where
  supp : ∀ i v, v ∉ Λ.old (jp + 1) c → p i v = 0
  rad : ∀ i, ‖p i‖ ^ 2 ≤ 1 + ((nStar (pE cs r) * jp + c : ℕ) : ℝ) * radF cs r
  fitPrev : ∀ x y, FitOK cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y
  fitCur : ∀ x y, FitOK cs r F Λ.gr (Λ.old (jp + 1) c) (pG cs r (jp + 1)) (jp + 1) p x y
  boundPrev : ∀ x, ∀ y ∈ Sv x,
    ‖fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y‖ ≤ capB cs r jp
  boundCur : ∀ x, ∀ y ∈ Sv x,
    ‖fitAt cs r F Λ.gr (Λ.old (jp + 1) c) (pG cs r (jp + 1)) (jp + 1) p x y‖ ≤
        capB cs r (jp + 1) ∨
      ‖fitAt cs r F Λ.gr (Λ.old (jp + 1) c) (pG cs r (jp + 1)) (jp + 1) p x y‖ ^ 2 ≤
        (1 - eta (pE cs r) ^ 2) ^ c * (rR (pE cs r) ^ pE cs r) ^ 2 *
          ‖fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y‖ ^ 2
  mass : ∀ x, massF cs r ^ (nStar (pE cs r) * jp + c) ≤ ν.eventMass (Sv x)

end Defs

/-! ### Points that agree on a variable set -/

theorem stageZ_congr {X : Type*} {τ : Type} [Fintype τ] {S : Finset τ}
    {p p' : X → EuclideanSpace ℝ τ} (h : ∀ i, ∀ v ∈ S, p' i v = p i v) (hh t : ℝ) (x : X) :
    ∀ i, ∀ v ∈ S, stageZ hh t p' x i v = stageZ hh t p x i v := by
  intro i v hv
  simp [stageZ, h i v hv, h x v hv]

/-! ### The transitions -/

section Transitions

variable {cs : ℝ} {r : ℕ} {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] {F : X → Y → ℝ}
  {τ : Type} [Fintype τ] [DecidableEq τ] {ν : FinDist Y} {Λ : Layout cs r τ}

/-- **Entry to a stage** (lines 523–524): the end of stage `jp` starts stage `jp + 1`. -/
theorem cycInv_zero (hP : LoopParams cs r) {jp : ℕ}
    {p : X → EuclideanSpace ℝ τ} {Sv : X → Set Y} (h : EndInv cs r F ν Λ jp p Sv) :
    CycInv cs r F ν Λ jp 0 p Sv := by
  -- the rescaled previous fit is feasible at the new stage
  have hfeas : ∀ x y, Fits Λ.gr (Λ.old (jp + 1) 0) (pG cs r (jp + 1))
      (stageZ (ph cs r) (pt cs r (jp + 1)) p x)
      (stageTgt (pγ cs r) (pt cs r (jp + 1)) (pE cs r) F x y)
      (transfer (rescale (rR (pE cs r)) (pE cs r)
        (fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y))) := by
    intro x y
    have hf := (h.fit x y).1
    rw [hP.pt_succ jp] at hf
    have hr := fits_rescale hP.R_pos (hP.pt_pos (jp + 1)) (pE cs r) p F x y hf
    exact fits_transfer (monSet_mono le_rfl (hP.G_mono jp)) (fun _ _ _ => rfl) hr
  have hnorm : ∀ x y, ‖(transfer (rescale (rR (pE cs r)) (pE cs r)
      (fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y)) :
        EuclideanSpace ℝ (Mon Λ.gr (Λ.old (jp + 1) 0) (pG cs r (jp + 1))))‖ ≤
      rR (pE cs r) ^ pE cs r *
        ‖fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y‖ := by
    intro x y
    rw [norm_transfer (monSet_mono le_rfl (hP.G_mono jp))]
    exact norm_rescale_le hP.one_le_R _ _
  refine ⟨h.supp, fun i => by simpa using h.rad i, h.fit, fun x y => ?_, h.bound,
    fun x y _ => Or.inr ?_, fun x => by simpa using h.mass x⟩
  · exact isMinFit_mfit_of_fits (hfeas x y)
  · have h1 := (norm_mfit_le (hfeas x y)).trans (hnorm x y)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [pow_zero, one_mul]
    calc _ ≤ _ := h2
      _ = _ := by ring

omit [Fintype X] in
/-- **End of a stage** (lines 570–573): after `N_*` cycles of stage `jp + 1`, every surviving pair
has `a_{jp+1} ≤ 2 R^E / 2^{jp+1}`. -/
theorem endInv_succ (hP : LoopParams cs r) {jp : ℕ} (hjp : 1 ≤ jp) (hjm : jp + 1 ≤ pm cs r)
    {p : X → EuclideanSpace ℝ τ} {Sv : X → Set Y}
    (h : CycInv cs r F ν Λ jp (nStar (pE cs r)) p Sv) :
    EndInv cs r F ν Λ (jp + 1) p Sv := by
  have hnext : Λ.old (jp + 1 + 1) 0 = Λ.old (jp + 1) (nStar (pE cs r)) := Λ.old_next jp hjp hjm
  refine ⟨?_, fun i => ?_, ?_, ?_, fun x => ?_⟩
  · rw [hnext]; exact h.supp
  · have := h.rad i
    calc ‖p i‖ ^ 2 ≤ _ := this
      _ = _ := by
        rw [show nStar (pE cs r) * (jp + 1) = nStar (pE cs r) * jp + nStar (pE cs r) by ring]
  · rw [hnext]; exact h.fitCur
  · rw [hnext]
    intro x y hy
    rcases h.boundCur x y hy with h1 | h1
    · exact h1
    · have hprev := h.boundPrev x y hy
      have hd := hP.decay
      have hη : 0 ≤ (1 - eta (pE cs r) ^ 2) ^ nStar (pE cs r) :=
        pow_nonneg (by linarith [hP.eta_sq_le]) _
      have hc := capB_succ cs r jp
      have hcn := hP.capB_nonneg (jp + 1)
      have h2 : ‖fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y‖ ^ 2 ≤
          (2 * capB cs r (jp + 1)) ^ 2 := by
        rw [← hc]; exact pow_le_pow_left₀ (norm_nonneg _) hprev 2
      have h3 : ‖fitAt cs r F Λ.gr (Λ.old (jp + 1) (nStar (pE cs r))) (pG cs r (jp + 1)) (jp + 1)
          p x y‖ ^ 2 ≤ capB cs r (jp + 1) ^ 2 := by
        calc _ ≤ _ := h1
          _ ≤ 1 / 4 * (2 * capB cs r (jp + 1)) ^ 2 := by
            rw [mul_comm ((1 - eta (pE cs r) ^ 2) ^ nStar (pE cs r))
              ((rR (pE cs r) ^ pE cs r) ^ 2)] at hd
            have h4 := mul_le_mul hd h2 (sq_nonneg _) (by norm_num)
            calc _ = (rR (pE cs r) ^ pE cs r) ^ 2 * (1 - eta (pE cs r) ^ 2) ^ nStar (pE cs r) *
                  ‖fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y‖ ^ 2 := by ring
              _ ≤ _ := h4
          _ = capB cs r (jp + 1) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hcn two_ne_zero).1 h3
  · have := h.mass x
    calc massF cs r ^ (nStar (pE cs r) * (jp + 1)) = _ := by ring_nf
      _ ≤ _ := this

end Transitions

end CommunicationComplexity.SubpolyRank.Construct.Stages
