import CommunicationComplexity.Bounds.SubpolyRank.Construct.Stages.Loop

/-!
# One cycle, and all stages (§4.2, lines 532–576)

* `cycInv_succ`: one cycle of stage `jp + 1`, from `CycleOutcome` (see `Loop.lean` for the rule);
* `endInv_step`: a whole stage, `N_*` cycles;
* `endInv_last`: from the end of stage one to the end of stage `m`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Stages

open Heat
open scoped InnerProductSpace

universe u v

variable {cs : ℝ} {r : ℕ} {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] {F : X → Y → ℝ}
  {τ : Type} [Fintype τ] [DecidableEq τ] {ν : FinDist Y} {Λ : Layout cs r τ}

/-- The mass kept by one cycle: conditioning on the set `S` of Lemma 4.1 and then on a set of
conditional mass at least `1/4`. -/
theorem mass_step {μ : FinDist Y} {Sv S A : Set Y} (hSv : 0 < μ.eventMass Sv)
    (hS : 0 < (μ.cond Sv hSv).eventMass S)
    (hSm : Real.exp (-(pk cs r * Real.log (1 + r))) ≤ (μ.cond Sv hSv).eventMass S)
    (hA : 1 / 4 ≤ ((μ.cond Sv hSv).cond S hS).eventMass A) :
    massF cs r * μ.eventMass Sv ≤ μ.eventMass (A ∩ S ∩ Sv) := by
  have h1 := FinDist.eventMass_cond_mul (μ.cond Sv hSv) hS A
  have h2 := FinDist.eventMass_cond_mul μ hSv (A ∩ S)
  rw [← h2, ← h1]
  unfold massF
  have h3 := μ.eventMass_nonneg Sv
  have h4 := (Real.exp_pos (-(pk cs r * Real.log (1 + r)))).le
  have h5 : Real.exp (-(pk cs r * Real.log (1 + r))) / 4 ≤
      ((μ.cond Sv hSv).cond S hS).eventMass A * (μ.cond Sv hSv).eventMass S := by
    calc Real.exp (-(pk cs r * Real.log (1 + r))) / 4 =
        1 / 4 * Real.exp (-(pk cs r * Real.log (1 + r))) := by ring
      _ ≤ _ := mul_le_mul hA hSm h4 (by linarith)
  exact mul_le_mul_of_nonneg_right h5 h3

/-- **One cycle of stage `jp + 1`** (§4.2, lines 553–576). -/
theorem cycInv_succ (hP : LoopParams cs r) (hF : ∀ i y, F i y = 1 ∨ F i y = -1)
    (hrank : (Matrix.of F).rank ≤ r) {jp c : ℕ} (hjp : 1 ≤ jp) (hjm : jp + 1 ≤ pm cs r)
    (hc : c < nStar (pE cs r)) (hCO : CycleOutcome cs r jp F) {p : X → EuclideanSpace ℝ τ}
    {Sv : X → Set Y} (h : CycInv cs r F ν Λ jp c p Sv) :
    ∃ (p' : X → EuclideanSpace ℝ τ) (Sv' : X → Set Y), CycInv cs r F ν Λ jp (c + 1) p' Sv' := by
  classical
  -- the variable sets of this cycle
  have hsucc : Λ.old (jp + 1) (c + 1) = Λ.old (jp + 1) c ∪ Λ.room (jp + 1) c :=
    Λ.old_succ jp c hjp hjm hc
  have hdisj : Disjoint (Λ.room (jp + 1) c) (Λ.old (jp + 1) c) := Λ.room_disj jp c hjp hjm hc
  have hbase : Λ.old (jp + 1) 0 ⊆ Λ.old (jp + 1) c := Λ.old_mono hjp hjm c hc.le
  have hpos : ∀ x, 0 < ν.eventMass (Sv x) := fun x =>
    lt_of_lt_of_le (pow_pos (massF_pos cs r) _) (h.mass x)
  have hroom0 : ∀ i, ∀ v ∈ Λ.room (jp + 1) c, p i v = 0 := fun i v hv =>
    h.supp i v (Finset.disjoint_left.1 hdisj hv)
  -- the hypotheses of the cycle
  have hyps : CycleHyps Λ.gr (Λ.old (jp + 1) 0) cs r jp F (Λ.old (jp + 1) c)
      (Λ.room (jp + 1) c) (Λ.C (jp + 1)) p
      (fun x y => fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y)
      (fun x y => fitAt cs r F Λ.gr (Λ.old (jp + 1) c) (pG cs r (jp + 1)) (jp + 1) p x y) :=
    ⟨hF, hrank, Λ.gr_pos, Λ.base_grade jp hjp hjm, hbase, hdisj, hroom0,
      fun g hg => by exact_mod_cast Λ.base_card jp hjp hjm g hg,
      fun g hg hgG => by exact_mod_cast Λ.room_card jp c hjp hjm hc g hg hgG,
      h.fitPrev, h.fitCur⟩
  obtain ⟨q, hqroom, hqrad, hx⟩ := hCO τ Λ.gr (Λ.old (jp + 1) 0) (Λ.old (jp + 1) c)
    (Λ.room (jp + 1) c) (Λ.C (jp + 1)) p _ _ (fun x => ν.cond (Sv x) (hpos x)) hyps
  choose S hS Exc hSm hExc hexcl using hx
  -- the new points agree with the old ones on the old variables
  have hagree : ∀ i, ∀ v ∈ Λ.old (jp + 1) c, (p + q) i v = p i v := by
    intro i v hv
    have : q i v = 0 := hqroom i v (Finset.disjoint_right.1 hdisj hv)
    simp [this]
  have hagree0 : ∀ i, ∀ v ∈ Λ.old (jp + 1) 0, (p + q) i v = p i v :=
    fun i v hv => hagree i v (hbase hv)
  -- the fits of the next cycle
  set wcur : X → Y → EuclideanSpace ℝ (Mon Λ.gr (Λ.old (jp + 1) c) (pG cs r (jp + 1))) :=
    fun x y => fitAt cs r F Λ.gr (Λ.old (jp + 1) c) (pG cs r (jp + 1)) (jp + 1) p x y
    with hwcur
  set wnew : X → Y → EuclideanSpace ℝ (Mon Λ.gr (Λ.old (jp + 1) c ∪ Λ.room (jp + 1) c)
      (pG cs r (jp + 1))) :=
    fun x y => fitAt cs r F Λ.gr (Λ.old (jp + 1) c ∪ Λ.room (jp + 1) c) (pG cs r (jp + 1))
      (jp + 1) (p + q) x y with hwnew
  have hsub : monSet Λ.gr (Λ.old (jp + 1) c) (pG cs r (jp + 1)) ⊆
      monSet Λ.gr (Λ.old (jp + 1) c ∪ Λ.room (jp + 1) c) (pG cs r (jp + 1)) :=
    monSet_mono Finset.subset_union_left le_rfl
  have htr : ∀ x y, Fits Λ.gr (Λ.old (jp + 1) c ∪ Λ.room (jp + 1) c) (pG cs r (jp + 1))
      (stageZ (ph cs r) (pt cs r (jp + 1)) (p + q) x)
      (stageTgt (pγ cs r) (pt cs r (jp + 1)) (pE cs r) F x y) (transfer (wcur x y)) :=
    fun x y => fits_transfer hsub (stageZ_congr hagree _ _ x) (h.fitCur x y).1
  have hnewOK : ∀ x y, IsMinFit Λ.gr (Λ.old (jp + 1) c ∪ Λ.room (jp + 1) c) (pG cs r (jp + 1))
      (stageZ (ph cs r) (pt cs r (jp + 1)) (p + q) x)
      (stageTgt (pγ cs r) (pt cs r (jp + 1)) (pE cs r) F x y) (wnew x y) :=
    fun x y => isMinFit_mfit_of_fits (htr x y)
  have hpyth : ∀ x y, ‖wnew x y‖ ^ 2 + ‖transfer (wcur x y) - wnew x y‖ ^ 2 = ‖wcur x y‖ ^ 2 := by
    intro x y
    have := norm_mfit_sq_add (htr x y)
    rw [norm_transfer hsub] at this
    exact this
  have hle : ∀ x y, ‖wnew x y‖ ≤ ‖wcur x y‖ := fun x y => by
    have := norm_mfit_le (htr x y)
    rwa [norm_transfer hsub] at this
  have hprev : ∀ x y, fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp (p + q) x y =
      fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y := by
    intro x y
    exact (mfit_congr (fun i v hv => (stageZ_congr hagree0 _ _ x i v hv).symm)
      ⟨_, h.fitPrev x y⟩).symm
  -- the selection at every anchor
  set Good : X → Set Y := fun x =>
    {y | ‖transfer (wcur x y) - wnew x y‖ ≤ eta (pE cs r) * ‖wcur x y‖} with hGood
  set Sv' : X → Set Y := fun x =>
    if 1 / 2 ≤ (((ν.cond (Sv x) (hpos x)).cond (S x) (hS x)).eventMass (Good x)) then
      (Good x \ Exc x) ∩ S x ∩ Sv x else (Good x)ᶜ ∩ S x ∩ Sv x with hSv'
  have hSvsub : ∀ x, Sv' x ⊆ Sv x := by
    intro x y hy
    simp only [hSv'] at hy
    split_ifs at hy
    · exact hy.2
    · exact hy.2
  -- the bound of a kept pair
  have hcur : ∀ x, ∀ y ∈ Sv' x, ‖wnew x y‖ ≤ capB cs r (jp + 1) ∨
      ‖wnew x y‖ ^ 2 ≤ (1 - eta (pE cs r) ^ 2) ^ (c + 1) * (rR (pE cs r) ^ pE cs r) ^ 2 *
        ‖fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y‖ ^ 2 := by
    intro x y hy
    have hySv := hSvsub x hy
    simp only [hSv'] at hy
    split_ifs at hy with hb
    · -- a kept good column: `CycleOutcome` bounds it
      obtain ⟨⟨⟨hyG, hyE⟩, hyS⟩, -⟩ := hy
      have hex := hexcl x y hyS hyE (wnew x y) (hnewOK x y) hyG
      left
      refine (hle x y).trans ?_
      by_contra hlt0
      have hlt := lt_of_not_ge hlt0
      apply hex
      have h2m := hP.le_capB hjm
      have hTm := hP.pT_inv_le
      have hpr := h.boundPrev x y hySv
      have hcs := capB_succ cs r jp
      show ((pT cs r)⁻¹ ≤ ‖wcur x y‖ ∧
          ‖fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y‖ ≤ 2 * ‖wcur x y‖) ∧
        ((2 : ℝ) ^ pm cs r)⁻¹ < ‖wcur x y‖
      exact ⟨⟨by linarith only [hTm, h2m, hlt], by linarith only [hpr, hcs, hlt]⟩,
        by linarith only [h2m, hlt]⟩
    · -- a kept failure: the squared minimum drops by a factor `1 - η²`
      obtain ⟨⟨hyG, -⟩, -⟩ := hy
      have hyG' : eta (pE cs r) * ‖wcur x y‖ < ‖transfer (wcur x y) - wnew x y‖ :=
        lt_of_not_ge hyG
      have hp := hpyth x y
      have hη0 : 0 ≤ eta (pE cs r) * ‖wcur x y‖ := mul_nonneg hP.eta_nonneg (norm_nonneg _)
      have hsq : (eta (pE cs r) * ‖wcur x y‖) ^ 2 < ‖transfer (wcur x y) - wnew x y‖ ^ 2 :=
        pow_lt_pow_left₀ hyG' hη0 two_ne_zero
      rw [mul_pow] at hsq
      have hdrop : ‖wnew x y‖ ^ 2 ≤ (1 - eta (pE cs r) ^ 2) * ‖wcur x y‖ ^ 2 := by
        linarith only [hp, hsq]
      rcases h.boundCur x y hySv with h1 | h1
      · exact Or.inl ((hle x y).trans h1)
      · right
        have hη1 : 0 ≤ 1 - eta (pE cs r) ^ 2 := by linarith only [hP.eta_sq_le]
        calc ‖wnew x y‖ ^ 2 ≤ (1 - eta (pE cs r) ^ 2) * ‖wcur x y‖ ^ 2 := hdrop
          _ ≤ (1 - eta (pE cs r) ^ 2) * ((1 - eta (pE cs r) ^ 2) ^ c *
              (rR (pE cs r) ^ pE cs r) ^ 2 *
              ‖fitAt cs r F Λ.gr (Λ.old (jp + 1) 0) (pG cs r jp) jp p x y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hη1
          _ = _ := by ring
  refine ⟨p + q, Sv', ⟨?_, fun i => ?_, fun x y => ?_, fun x y => ?_, fun x y hy => ?_,
    fun x y hy => ?_, fun x => ?_⟩⟩
  · -- supports
    intro i v hv
    rw [hsucc, Finset.mem_union, not_or] at hv
    simp [h.supp i v hv.1, hqroom i v hv.2]
  · -- radius
    have hpq : ⟪p i, q i⟫_ℝ = 0 := by
      rw [inner_eq_sum]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v ∈ Λ.room (jp + 1) c
      · rw [hroom0 i v hv, zero_mul]
      · rw [hqroom i v hv, mul_zero]
    have h1 := norm_add_sq_real (p i) (q i)
    rw [hpq, mul_zero, add_zero] at h1
    have h2 := h.rad i
    have h3 := hqrad i
    show ‖p i + q i‖ ^ 2 ≤ _
    rw [h1]
    unfold radF at h2 ⊢
    push_cast at h2 ⊢
    linarith
  · -- the previous fits
    show IsMinFit _ _ _ _ _ _
    rw [hprev x y]
    exact (isMinFit_congr (fun i v hv => (stageZ_congr hagree0 _ _ x i v hv).symm)).1
      (h.fitPrev x y)
  · -- the current fits
    show IsMinFit _ _ _ _ _ _
    rw [hsucc]
    exact hnewOK x y
  · -- the previous bound
    rw [hprev x y]
    exact h.boundPrev x y (hSvsub x hy)
  · -- the current bound
    rw [hsucc, hprev x y]
    exact hcur x y hy
  · -- the mass
    have hm := h.mass x
    have hstep : massF cs r * ν.eventMass (Sv x) ≤ ν.eventMass (Sv' x) := by
      simp only [hSv']
      split_ifs with hb
      · refine mass_step (hpos x) (hS x) (hSm x) ?_
        have h1 : ((ν.cond (Sv x) (hpos x)).cond (S x) (hS x)).eventMass (Good x) ≤
            ((ν.cond (Sv x) (hpos x)).cond (S x) (hS x)).eventMass (Good x \ Exc x) +
            ((ν.cond (Sv x) (hpos x)).cond (S x) (hS x)).eventMass (Exc x) := by
          refine le_trans (FinDist.eventMass_mono _ ?_) (FinDist.eventMass_union_le _ _ _)
          intro y hy
          by_cases hyE : y ∈ Exc x
          · exact Or.inr hyE
          · exact Or.inl ⟨hy, hyE⟩
        have h2 : ((ν.cond (Sv x) (hpos x)).cond (S x) (hS x)).eventMass (Exc x) ≤ 1 / 4 :=
          hExc x
        linarith only [h1, h2, hb]
      · refine mass_step (hpos x) (hS x) (hSm x) ?_
        rw [FinDist.eventMass_compl]
        have hb' := lt_of_not_ge hb
        linarith only [hb']
    calc massF cs r ^ (nStar (pE cs r) * jp + (c + 1)) =
        massF cs r * massF cs r ^ (nStar (pE cs r) * jp + c) := by ring
      _ ≤ massF cs r * ν.eventMass (Sv x) :=
        mul_le_mul_of_nonneg_left hm (massF_pos cs r).le
      _ ≤ _ := hstep

/-- **One stage**: `N_*` cycles of stage `jp + 1`. -/
theorem endInv_step (hP : LoopParams cs r) (hF : ∀ i y, F i y = 1 ∨ F i y = -1)
    (hrank : (Matrix.of F).rank ≤ r) {jp : ℕ} (hjp : 1 ≤ jp) (hjm : jp + 1 ≤ pm cs r)
    (hCO : CycleOutcome cs r jp F) {p : X → EuclideanSpace ℝ τ} {Sv : X → Set Y}
    (h : EndInv cs r F ν Λ jp p Sv) :
    ∃ (p' : X → EuclideanSpace ℝ τ) (Sv' : X → Set Y), EndInv cs r F ν Λ (jp + 1) p' Sv' := by
  have key : ∀ c, c ≤ nStar (pE cs r) →
      ∃ (p' : X → EuclideanSpace ℝ τ) (Sv' : X → Set Y), CycInv cs r F ν Λ jp c p' Sv' := by
    intro c
    induction c with
    | zero => intro _; exact ⟨p, Sv, cycInv_zero hP h⟩
    | succ c ih =>
      intro hc
      obtain ⟨p', Sv', h'⟩ := ih (by omega)
      exact cycInv_succ hP hF hrank hjp hjm (by omega) hCO h'
  obtain ⟨p', Sv', h'⟩ := key _ le_rfl
  exact ⟨p', Sv', endInv_succ hP hjp hjm h'⟩

/-- **All stages**: from the end of stage one to the end of stage `m`. -/
theorem endInv_last (hP : LoopParams cs r) (hF : ∀ i y, F i y = 1 ∨ F i y = -1)
    (hrank : (Matrix.of F).rank ≤ r)
    (hCO : ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r → CycleOutcome cs r jp F)
    {p : X → EuclideanSpace ℝ τ} {Sv : X → Set Y} (h : EndInv cs r F ν Λ 1 p Sv) :
    ∃ (p' : X → EuclideanSpace ℝ τ) (Sv' : X → Set Y), EndInv cs r F ν Λ (pm cs r) p' Sv' := by
  have key : ∀ j, 1 ≤ j → j ≤ pm cs r →
      ∃ (p' : X → EuclideanSpace ℝ τ) (Sv' : X → Set Y), EndInv cs r F ν Λ j p' Sv' := by
    intro j
    induction j with
    | zero => intro h0; omega
    | succ j ih =>
      intro _ hj
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0; exact ⟨p, Sv, h⟩
      · obtain ⟨p', Sv', h'⟩ := ih hj0 (by omega)
        exact endInv_step hP hF hrank hj0 hj (hCO j hj0 hj) h'
  exact key _ hP.one_le_m le_rfl

end CommunicationComplexity.SubpolyRank.Construct.Stages
