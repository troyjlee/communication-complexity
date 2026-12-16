import CommunicationComplexity.Bounds.SubpolyRank.Construct.SecondBasic

/-!
# Hypothesis (ii) on a good cycle: the order-one map on damped vectors

The computations of Luo §4.6 (lines 815–827) for the map `𝒜_1` of §4.3 (line 631) and
`Φ_1 = (R̄_1 ⊗ I) 𝒜_1`.

* `dvec f ∈ V = V^{⊗1}`: the damped restriction `(d_{|ν|} f(ν))_ν` of a coefficient function `f`
  to the base monomials of grade at most `g₀` (line 815). `⟪dvec f, T_1⟫ = ∑_ν f(ν) W(ν)` for
  `T_1 = Δ_1 W = tensT W 1` (`inner_dvec_tensT`), and `‖dvec f‖² ≤ ∑_ν f(ν)²`
  (`norm_dvec_sq_le`).
* The entries of `𝒜_1 (dvec f)` (`anaM_dvec`): at the moment `ν` and external factor `ω`
  (monomial `ω'`) the entry is `cq q · f(ν + ω')` with `cq q = β^{|ν|} d_{|ω'|} mulCoef ν ω'`, and
  `0` when `ν + ω'` is not a base monomial of grade at most `g₀`.
* The same entries at the coefficients of a combination of evaluations are a combination of
  moment evaluations tensor external factors (`tensE_momEval_apply`), so `R̄_1 ⊗ I` kills them when
  `R̄_1` kills the moment evaluations. This is the extended map `𝒜̃_1` of the milestone-0 report
  (F38), written entrywise: `norm_tensIdL_anaM_le`.
* The fiber estimate (`sum_fiber_le`): every entry weight satisfies `cq² ≤ 32^{-|ν+ω'|}`
  and a monomial `μ` is `ν + ω'` for at most `2^{|μ|}` entries, so
  `∑_q cq(q)² h(ν_q + ω'_q) ≤ ∑_μ 16^{-|μ|} h(μ)` (the contraction estimate of line 822, in a crude
  form that suffices here).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Second

open Heat Finset
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

section Base

variable (gr : τ → ℕ) (base : Finset τ) (g : ℕ)

theorem bmon_mem (i : Fin (nB gr base g)) : bmon gr base g i ∈ monSet gr base g :=
  ((Fintype.equivFin (Mon gr base g)).symm i).2

theorem bmon_injective : Function.Injective (bmon gr base g) := fun _ _ h =>
  (Fintype.equivFin (Mon gr base g)).symm.injective (Subtype.ext h)

theorem omon_injective : Function.Injective (omon gr base g) := by
  intro i j h
  have hpos : ∀ k, mdeg (bmon gr base g k) ≠ 0 := fun k =>
    (mdeg_pos_of_mem (bmon_mem gr base g k)).ne'
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      exfalso
      apply hpos j
      simp only [omon] at h
      rw [← h]
      simp [mdeg]
  | some i =>
    cases j with
    | none =>
      exfalso
      apply hpos i
      simp only [omon] at h
      rw [h]
      simp [mdeg]
    | some j =>
      simp only [omon] at h
      rw [bmon_injective gr base g h]

/-- Sums over `κ : Fin 1 → Fin n` of a function of `bmon (κ 0)` are sums over the monomials. -/
theorem sum_bmon (Fn : (τ → ℕ) → ℝ) :
    ∑ κ : Fin 1 → Fin (nB gr base g), Fn (bmon gr base g (κ 0)) =
      ∑ μ ∈ monSet gr base g, Fn μ := by
  rw [← (Equiv.funUnique (Fin 1) (Fin (nB gr base g))).symm.sum_comp,
    ← (Fintype.equivFin (Mon gr base g)).sum_comp, ← Finset.sum_coe_sort (monSet gr base g)]
  refine sum_congr rfl fun m _ => ?_
  simp [bmon]

/-- The damped restriction `(d_{|ν|} f(ν))_ν` of `f` to the coordinates of `V`. -/
noncomputable def dvec (f : (τ → ℕ) → ℝ) : VT (nB gr base g) 1 :=
  WithLp.toLp 2 fun κ => damp (mdeg (bmon gr base g (κ 0))) * f (bmon gr base g (κ 0))

omit [DecidableEq τ] in
theorem splitCoef_one (ν : τ → ℕ) (κs : Fin 1 → τ → ℕ) (h : κs 0 = ν) : splitCoef ν κs = 1 := by
  unfold splitCoef
  simp only [Fin.prod_univ_one, h]
  have h1 : (0 : ℝ) < (mdeg ν).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < mfact ν := by exact_mod_cast mfact_pos ν
  rw [mul_comm ((mfact ν : ℕ) : ℝ), div_self (by positivity), Real.sqrt_one]

/-- `T_1 = Δ_1 W` in the damped basis: the entry at `κ` is `W(ν)/d_{|ν|}`, `ν = bmon (κ 0)`. -/
theorem tensT_one (W : (τ → ℕ) → ℝ) (κ : Fin 1 → Fin (nB gr base g)) :
    tensT gr base g W 1 κ = W (bmon gr base g (κ 0)) / damp (mdeg (bmon gr base g (κ 0))) := by
  simp only [tensT, PiLp.toLp_apply, Fin.sum_univ_one, Fin.prod_univ_one]
  rw [splitCoef_one (bmon gr base g (κ 0)) (fun k => bmon gr base g (κ k)) rfl, mul_one]

theorem inner_dvec_tensT (f W : (τ → ℕ) → ℝ) :
    ⟪dvec gr base g f, tensT gr base g W 1⟫_ℝ = ∑ μ ∈ monSet gr base g, f μ * W μ := by
  rw [← sum_bmon]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine sum_congr rfl fun κ _ => ?_
  rw [tensT_one]
  simp only [dvec, PiLp.toLp_apply]
  have := damp_pos (mdeg (bmon gr base g (κ 0)))
  field_simp

theorem norm_dvec_sq_le (f : (τ → ℕ) → ℝ) :
    ‖dvec gr base g f‖ ^ 2 ≤ ∑ μ ∈ monSet gr base g, f μ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← sum_bmon]
  refine sum_le_sum fun κ _ => ?_
  simp only [dvec, PiLp.toLp_apply, mul_pow]
  have h0 := damp_pos (mdeg (bmon gr base g (κ 0)))
  have h1 := damp_le_one (mdeg (bmon gr base g (κ 0)))
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h0.le h1)

/-! ### The entries of `𝒜_1` -/

/-- The monomial `ν + ω'` of an entry `q = (ν, ω)` of `𝒜_1`. -/
noncomputable def phq {S : Finset τ} {b : ℕ}
    (q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g)))) : τ → ℕ :=
  q.1.1 + omon gr base g (q.2 0)

/-- The weight `β^{|ν|} d_{|ω'|} mulCoef ν ω'` of an entry `q = (ν, ω)` of `𝒜_1`. -/
noncomputable def cq (β : ℝ) {S : Finset τ} {b : ℕ}
    (q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g)))) : ℝ :=
  β ^ mdeg q.1.1 * damp (mdeg (omon gr base g (q.2 0))) * mulCoef q.1.1 (omon gr base g (q.2 0))

theorem synthEntry_mul_dvec (β : ℝ) (f : (τ → ℕ) → ℝ) (ν : τ → ℕ) (hν : 0 < mdeg ν)
    (ω : Fin 1 → Option (Fin (nB gr base g))) (κ : Fin 1 → Fin (nB gr base g)) :
    synthEntry gr base g β ν ω κ * dvec gr base g f κ =
      if bmon gr base g (κ 0) = ν + omon gr base g (ω 0) then
        β ^ mdeg ν * damp (mdeg (omon gr base g (ω 0))) * mulCoef ν (omon gr base g (ω 0)) *
          f (ν + omon gr base g (ω 0))
      else 0 := by
  by_cases h : bmon gr base g (κ 0) = ν + omon gr base g (ω 0)
  · rw [ite_eq_left h]
    have hsub : bmon gr base g (κ 0) - omon gr base g (ω 0) = ν := by
      rw [h]
      funext i
      simp
    have hcond : (∀ k, omon gr base g (ω k) ≤ bmon gr base g (κ k) ∧
        0 < mdeg (bmon gr base g (κ k) - omon gr base g (ω k))) ∧
        ∑ k, (bmon gr base g (κ k) - omon gr base g (ω k)) = ν := by
      refine ⟨fun k => ?_, ?_⟩
      · rw [Fin.fin_one_eq_zero k, hsub, h]
        refine ⟨fun i => ?_, hν⟩
        simp
      · rw [Fin.sum_univ_one, hsub]
    unfold synthEntry
    rw [ite_eq_left hcond, splitCoef_one _ _ hsub]
    simp only [Fin.prod_univ_one, dvec, PiLp.toLp_apply]
    rw [hsub, h]
    have := damp_pos (mdeg (ν + omon gr base g (ω 0)))
    field_simp
  · rw [ite_eq_right h]
    unfold synthEntry
    rw [ite_eq_right, zero_mul]
    rintro ⟨h1, h2⟩
    apply h
    have hle := (h1 0).1
    rw [Fin.sum_univ_one] at h2
    rw [← h2]
    funext i
    have hi : omon gr base g (ω 0) i ≤ bmon gr base g (κ 0) i := hle i
    simp only [Pi.add_apply, Pi.sub_apply]
    omega

/-- **The entries of `𝒜_1` on a damped vector.** -/
theorem anaM_dvec (S : Finset τ) (b : ℕ) (β : ℝ) (f : (τ → ℕ) → ℝ)
    (q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g)))) :
    anaM gr base g S b β 1 (dvec gr base g f) q =
      cq gr base g β q *
        (if phq gr base g q ∈ monSet gr base g then f (phq gr base g q) else 0) := by
  unfold anaM
  rw [matCLM_apply]
  simp only [Matrix.of_apply]
  have hν := mdeg_pos_of_mem q.1.2
  rw [sum_congr rfl fun κ _ => synthEntry_mul_dvec gr base g β f q.1.1 hν q.2 κ]
  have hs := sum_bmon gr base g (fun μ => if μ = q.1.1 + omon gr base g (q.2 0) then
    β ^ mdeg q.1.1 * damp (mdeg (omon gr base g (q.2 0))) * mulCoef q.1.1 (omon gr base g (q.2 0)) *
      f (q.1.1 + omon gr base g (q.2 0)) else 0)
  rw [hs, sum_ite_eq']
  unfold cq phq
  split_ifs <;> ring

/-! ### Damped evaluations and the kill -/

/-- The external factor `ω ↦ d_{|ω'|} p_{ω'}(z)` of a damped evaluation. -/
noncomputable def extEv (z : EuclideanSpace ℝ τ) (ω : Fin 1 → Option (Fin (nB gr base g))) : ℝ :=
  damp (mdeg (omon gr base g (ω 0))) * pmon (omon gr base g (ω 0)) z

theorem tensE_momEval_apply (S : Finset τ) (b : ℕ) (β : ℝ) (z : EuclideanSpace ℝ τ)
    (q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g)))) :
    tensE (momEvalV gr S b β z) (extEv gr base g z) q =
      cq gr base g β q * pmon (phq gr base g q) z := by
  simp only [tensE, momEvalV, extEv, PiLp.toLp_apply, cq, phq]
  calc β ^ mdeg q.1.1 * pmon q.1.1 z *
        (damp (mdeg (omon gr base g (q.2 0))) * pmon (omon gr base g (q.2 0)) z)
      = β ^ mdeg q.1.1 * damp (mdeg (omon gr base g (q.2 0))) *
          (pmon q.1.1 z * pmon (omon gr base g (q.2 0)) z) := by ring
    _ = _ := by rw [pmon_mul]; ring

/-- **`Φ_1` on a damped vector** (§4.6, lines 821–827): if `R̄` kills the moment evaluations at
the points `z_i` and `w` is a combination of the evaluations at the `z_i`, then
`‖(R̄ ⊗ I) 𝒜_1 (dvec f)‖` is at most the norm of the entrywise difference between
`𝒜_1 (dvec f)` and the same entries computed from the coefficients of `w`. -/
theorem norm_tensIdL_anaM_le {X : Type*} [Fintype X] (S : Finset τ) (b : ℕ) (β : ℝ)
    (R : EuclideanSpace ℝ (Mon gr S b) →L[ℝ] EuclideanSpace ℝ (Mon gr S b)) (hR : ‖R‖ ≤ 1)
    (z : X → EuclideanSpace ℝ τ) (hkill : ∀ i, R (momEvalV gr S b β (z i)) = 0)
    {Z : Finset τ} {G : ℕ} (w : EuclideanSpace ℝ (Mon gr Z G))
    (hw : w ∈ Submodule.span ℝ (Set.range fun i => evalV gr Z G (z i)))
    (hmaps : ∀ q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))),
      phq gr base g q ∈ monSet gr Z G)
    (f : (τ → ℕ) → ℝ) :
    ‖tensIdL R (anaM gr base g S b β 1 (dvec gr base g f))‖ ≤
      ‖(WithLp.toLp 2 fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) =>
        cq gr base g β q *
          ((if phq gr base g q ∈ monSet gr base g then f (phq gr base g q) else 0) -
            ext0 w (phq gr base g q)) :
        EuclideanSpace ℝ (Mon gr S b × (Fin 1 → Option (Fin (nB gr base g)))))‖ := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_evalV hw
  set Yv : EuclideanSpace ℝ (Mon gr S b × (Fin 1 → Option (Fin (nB gr base g)))) :=
    ∑ i, c i • tensE (momEvalV gr S b β (z i)) (extEv gr base g (z i)) with hYv
  have hY0 : tensIdL R Yv = 0 := by
    simp only [hYv, map_sum, map_smul, tensIdL_tensE, hkill]
    refine sum_eq_zero fun i _ => ?_
    ext q
    simp [tensE]
  have hYq : ∀ q, Yv q =
      cq gr base g β q * ext0 (∑ i, c i • evalV gr Z G (z i)) (phq gr base g q) := by
    intro q
    rw [ext0_sum_evalV z c (hmaps q), mul_sum]
    simp only [hYv, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      tensE_momEval_apply]
    exact sum_congr rfl fun i _ => by ring
  have heq : tensIdL R (anaM gr base g S b β 1 (dvec gr base g f)) =
      tensIdL R (anaM gr base g S b β 1 (dvec gr base g f) - Yv) := by
    rw [map_sub, hY0, sub_zero]
  rw [heq]
  refine (norm_tensIdL_apply_le R _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hR).trans (le_of_eq ?_)
  congr 1
  ext q
  rw [PiLp.sub_apply, anaM_dvec, hYq]
  ring

/-! ### The fiber estimate -/

theorem card_fiber_le (S : Finset τ) (b : ℕ) (μ : τ → ℕ) :
    (univ.filter fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) =>
      phq gr base g q = μ).card ≤ 2 ^ mdeg μ := by
  calc _ ≤ (Fintype.piFinset fun j => range (μ j + 1)).card := by
        refine card_le_card_of_injOn (fun q => omon gr base g (q.2 0)) ?_ ?_
        · intro q hq
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
          rw [mem_coe, Fintype.mem_piFinset]
          intro j
          rw [mem_range, ← hq]
          simp only [phq, Pi.add_apply]
          omega
        · intro q hq q' hq' h
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
          have h2 : q.2 = q'.2 := by
            funext k
            rw [Fin.fin_one_eq_zero k]
            exact omon_injective gr base g h
          have h1 : q.1 = q'.1 := by
            apply Subtype.ext
            have e1 : q.1.1 + omon gr base g (q.2 0) = q'.1.1 + omon gr base g (q'.2 0) := by
              unfold phq at hq hq'
              rw [hq, hq']
            simp only at h
            rw [h] at e1
            exact add_right_cancel e1
          exact Prod.ext h1 h2
    _ = ∏ j, (μ j + 1) := by rw [Fintype.card_piFinset]; simp
    _ ≤ ∏ j, 2 ^ μ j := prod_le_prod fun j _ => Nat.succ_le_of_lt Nat.lt_two_pow_self
    _ = 2 ^ mdeg μ := by rw [prod_pow_eq_pow_sum]; rfl

/-- **The fiber estimate**: `∑_q cq(q)² h(ν_q + ω'_q) ≤ ∑_μ 16^{-|μ|} h(μ)` for `h ≥ 0`. -/
theorem sum_fiber_le (S : Finset τ) (b : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 8⁻¹)
    {T : Finset (τ → ℕ)}
    (hmaps : ∀ q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))), phq gr base g q ∈ T)
    (h : (τ → ℕ) → ℝ) (hh : ∀ μ, 0 ≤ h μ) :
    ∑ q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))),
        cq gr base g β q ^ 2 * h (phq gr base g q) ≤
      ∑ μ ∈ T, ((16 : ℝ) ^ mdeg μ)⁻¹ * h μ := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := T) (g := phq gr base g) (fun q _ => hmaps q)]
  refine sum_le_sum fun μ _ => ?_
  have e : ∑ q ∈ univ.filter (fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) =>
        phq gr base g q = μ), cq gr base g β q ^ 2 * h (phq gr base g q) =
      (∑ q ∈ univ.filter (fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) =>
        phq gr base g q = μ), cq gr base g β q ^ 2) * h μ := by
    rw [sum_mul]
    refine sum_congr rfl fun q hq => ?_
    rw [(mem_filter.mp hq).2]
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (hh μ)
  have hc := card_fiber_le gr base g S b μ
  calc ∑ q ∈ univ.filter (fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) =>
          phq gr base g q = μ), cq gr base g β q ^ 2
      ≤ ∑ q ∈ univ.filter (fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) =>
          phq gr base g q = μ), ((32 : ℝ) ^ mdeg μ)⁻¹ := by
        refine sum_le_sum fun q hq => ?_
        rw [← (mem_filter.mp hq).2]
        exact coef_sq_le hβ0 hβ _ _
    _ = ((univ.filter fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) =>
          phq gr base g q = μ).card : ℝ) * ((32 : ℝ) ^ mdeg μ)⁻¹ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ mdeg μ * ((32 : ℝ) ^ mdeg μ)⁻¹ := by
        gcongr
        exact_mod_cast hc
    _ = ((16 : ℝ) ^ mdeg μ)⁻¹ := by
        rw [show (32 : ℝ) = 2 * 16 by norm_num, mul_pow]
        field_simp

/-- The squared norm of an entrywise vector `(cq(q) k(ν_q + ω'_q))_q`. -/
theorem norm_sq_cq_le (S : Finset τ) (b : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 8⁻¹)
    {T : Finset (τ → ℕ)}
    (hmaps : ∀ q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))), phq gr base g q ∈ T)
    (k : (τ → ℕ) → ℝ) :
    ‖(WithLp.toLp 2 fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) =>
        cq gr base g β q * k (phq gr base g q) :
        EuclideanSpace ℝ (Mon gr S b × (Fin 1 → Option (Fin (nB gr base g)))))‖ ^ 2 ≤
      ∑ μ ∈ T, ((16 : ℝ) ^ mdeg μ)⁻¹ * k μ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [mul_pow]
  exact sum_fiber_le gr base g S b hβ0 hβ hmaps (fun μ => k μ ^ 2) (fun μ => sq_nonneg _)

end Base

end CommunicationComplexity.SubpolyRank.Construct.Second
