import CommunicationComplexity.Bounds.SubpolyRank.Construct.ThirdCover

/-!
# The moment vector of (iii) and its synthesis (§4.6, hypothesis (iii))

For hypothesis (iii) Luo uses "`W² + 2θW` in moment coordinates, dividing its ordinary degree `l`
coefficients by `β_s^l`" (§4.6, lines 829–830). For a coefficient function `P` this is `momV P`,
the vector `(P_ν / β^{|ν|})_ν` over the moment monomials `ν ∈ Mon gr S b`. This file proves:

* `anaM_adjoint_momV`: the synthesis with external constants is `Δ_s P` in the damped basis,
  `𝒜_s^*(momV P ⊗ 1^{⊗s}) = tensT P` ("Synthesis with external constants", line 833), when `P`
  lives on the moment monomials;
* `phiMap_adjoint_tensM`: `Φ_s^*(m ⊗ w) = 𝒜_s^*(m ⊗ w)` when the self-adjoint `R̄_s` fixes `m`
  ("the residual square root fixes it", line 832);
* `inner_momV_momEvalV`: pairing `momV P` with a moment evaluation evaluates the polynomial `P`;
* `sum_sqC_pmon`: the polynomial `sqC W` evaluates to `W(z)²`;
* `sum_sq_lin_le`, `sum_sq_sqC_le`: the weighted norm bounds behind "its norm is at most
  `B² + 2|θ|B` by the weighted degree bound and symmetric multiplication" (lines 830–831), for
  `W_ν / β^{|ν|} = K ε^{|ν|} ŵ_ν` with `8 ε² ≤ 1`. The symmetric multiplication is bounded
  crudely (`mulCoef ≤ 2^l`, at most `2^l` splittings), which the decay `ε^l` absorbs.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Third

open Finset Heat
open scoped InnerProductSpace

/-! ### Matrices and adjoints -/

section Linear

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]

theorem matCLM_apply (M : Matrix β α ℝ) (v : EuclideanSpace ℝ α) (q : β) :
    matCLM M v q = ∑ j, M q j * v j := by
  simp [matCLM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem ent_matCLM (M : Matrix β α ℝ) (q : β) (a : α) : ent (matCLM M) q a = M q a := by
  simp [ent, matCLM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `(F^* w)_a = ∑_q F_{q a} w_q`. -/
theorem adjoint_apply_ent (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (w : EuclideanSpace ℝ β) (a : α) :
    ContinuousLinearMap.adjoint F w a = ∑ q, ent F q a * w q := by
  have h := ContinuousLinearMap.adjoint_inner_right F (EuclideanSpace.single a 1) w
  rw [EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [h]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ent]
  exact sum_congr rfl fun q _ => by ring

end Linear

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-- `(R ⊗ I)^*` fixes `m ⊗ w` when `R` is self-adjoint and fixes `m`. -/
theorem adjoint_tensIdL_tensM {n : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ] {u : ℕ}
    (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ) (hR : IsSelfAdjoint R)
    (m : EuclideanSpace ℝ μ) (hm : R m = m) (w : VPT n u) :
    ContinuousLinearMap.adjoint (tensIdL R) (tensM m w) = tensM m w := by
  ext q
  rw [adjoint_apply_ent]
  simp only [tensIdL, ent_matCLM, Matrix.of_apply, tensM]
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  have h1 : ∀ x : μ, (∑ y : Fin u → Option (Fin n),
      if y = q.2 then ent R x q.1 * (m x * w y) else 0) = ent R x q.1 * (m x * w q.2) := by
    intro x
    rw [sum_ite_eq']
    simp
  simp only [h1]
  have h2 : ∑ x : μ, ent R x q.1 * (m x * w q.2) =
      (∑ x : μ, ent R x q.1 * m x) * w q.2 := by
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by ring
  rw [h2, ← adjoint_apply_ent, hR.adjoint_eq, hm]

/-! ### The synthesis at the unit external factors -/

section Synth

variable (gr : τ → ℕ) (base : Finset τ) (g : ℕ)

/-- The entry of `𝒜_s^*` with the unit in every external slot: the term of `Δ_s(β^{|ν|} p_ν)` at
the slot monomials of `κ`, in the damped basis. -/
theorem synthEntry_none (β : ℝ) {s : ℕ} (ν : τ → ℕ) (κ : Fin s → Fin (nB gr base g)) :
    synthEntry gr base g β ν (fun _ => none) κ =
      if ∑ k, bmon gr base g (κ k) = ν then
        β ^ mdeg ν * (splitCoef ν (fun k => bmon gr base g (κ k)) /
          ∏ k, damp (mdeg (bmon gr base g (κ k))))
      else 0 := by
  unfold synthEntry
  simp only [omon_none, tsub_zero, zero_le, true_and, mdeg_bmon_pos, implies_true, mdeg_zero,
    damp_zero, one_mul, mulCoef_zero_right]
  split_ifs
  · rw [prod_div_distrib, prod_const_one]
    ring
  · rfl

/-- `𝒜_s^*(m ⊗ 1^{⊗s})` at `κ`. -/
theorem anaM_adjoint_one (S : Finset τ) (b : ℕ) (β : ℝ) (s : ℕ)
    (m : EuclideanSpace ℝ (Mon gr S b)) (κ : Fin s → Fin (nB gr base g)) :
    ContinuousLinearMap.adjoint (anaM gr base g S b β s) (tensM m (oneT (nB gr base g) s)) κ =
      ∑ ν : Mon gr S b, synthEntry gr base g β ν.1 (fun _ => none) κ * m ν := by
  rw [adjoint_apply_ent]
  have hone : ∀ q : Fin s → Option (Fin (nB gr base g)),
      oneT (nB gr base g) s q = if q = (fun _ => none) then 1 else 0 := fun q => by simp [oneT]
  simp only [anaM, ent_matCLM, Matrix.of_apply, tensM, hone]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ν _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  simp

/-- The moment vector of a coefficient function: `(P_ν / β^{|ν|})_ν` over `ν ∈ Mon gr S b`. -/
noncomputable def momV (S : Finset τ) (b : ℕ) (β : ℝ) (P : (τ → ℕ) → ℝ) :
    EuclideanSpace ℝ (Mon gr S b) :=
  WithLp.toLp 2 fun ν => P ν.1 / β ^ mdeg ν.1

/-- **Synthesis with external constants**: `𝒜_s^*(momV P ⊗ 1^{⊗s}) = Δ_s P` in the damped basis,
when `P` lives on the moment monomials. -/
theorem anaM_adjoint_momV (S : Finset τ) (b : ℕ) {β : ℝ} (hβ : β ≠ 0) (P : (τ → ℕ) → ℝ)
    (hP : ∀ ν, P ν ≠ 0 → ν ∈ monSet gr S b) (s : ℕ) :
    ContinuousLinearMap.adjoint (anaM gr base g S b β s)
        (tensM (momV gr S b β P) (oneT (nB gr base g) s)) =
      tensT gr base g P s := by
  ext κ
  rw [anaM_adjoint_one, tensT_apply]
  simp only [synthEntry_none]
  unfold Xt
  set Λ := ∑ k, bmon gr base g (κ k) with hΛ
  by_cases hm : Λ ∈ monSet gr S b
  · rw [Fintype.sum_eq_single ⟨Λ, hm⟩]
    · simp only [ite_true, momV]
      have hβΛ : β ^ mdeg Λ ≠ 0 := pow_ne_zero _ hβ
      field_simp
    · intro ν hν
      rw [ite_eq_right, zero_mul]
      intro h
      exact hν (Subtype.ext h.symm)
  · have hPΛ : P Λ = 0 := by
      by_contra h
      exact hm (hP Λ h)
    rw [hPΛ, zero_mul, zero_div]
    refine sum_eq_zero fun ν _ => ?_
    rw [ite_eq_right, zero_mul]
    intro h
    exact hm (h ▸ ν.2)

/-- Pairing `momV P` with a moment evaluation evaluates `P`. -/
theorem inner_momV_momEvalV (S : Finset τ) (b : ℕ) {β : ℝ} (hβ : β ≠ 0) (P : (τ → ℕ) → ℝ)
    (z : EuclideanSpace ℝ τ) :
    ⟪momV gr S b β P, momEvalV gr S b β z⟫_ℝ = ∑ ν ∈ monSet gr S b, P ν * pmon ν z := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, momV, momEvalV]
  rw [← sum_coe_sort (monSet gr S b)]
  refine sum_congr rfl fun ν _ => ?_
  have hβν : β ^ mdeg ν.1 ≠ 0 := pow_ne_zero _ hβ
  field_simp

theorem momV_add_smul (S : Finset τ) (b : ℕ) (β : ℝ) (P Q : (τ → ℕ) → ℝ) (c : ℝ) :
    momV gr S b β (fun ν => P ν + c * Q ν) = momV gr S b β P + c • momV gr S b β Q := by
  ext ν
  simp only [momV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem tensT_add_smul (P Q : (τ → ℕ) → ℝ) (c : ℝ) (s : ℕ) :
    tensT gr base g (fun ν => P ν + c * Q ν) s = tensT gr base g P s + c • tensT gr base g Q s := by
  ext κ
  simp only [tensT, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem norm_momV_le (S : Finset τ) (b : ℕ) (β : ℝ) (P : (τ → ℕ) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∑ ν ∈ monSet gr S b, (P ν / β ^ mdeg ν) ^ 2 ≤ C ^ 2) : ‖momV gr S b β P‖ ≤ C := by
  have hn : ‖momV gr S b β P‖ ^ 2 ≤ C ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, momV]
    rw [sum_coe_sort (monSet gr S b) (fun ν => (P ν / β ^ mdeg ν) ^ 2)]
    exact h
  exact (sq_le_sq₀ (norm_nonneg _) hC).1 hn

end Synth

/-- `Φ_s^*(m ⊗ w) = 𝒜_s^*(m ⊗ w)` when `R̄_s` is self-adjoint and fixes `m`. -/
theorem phiMap_adjoint_tensM {gr : τ → ℕ} (base : Finset τ) {E G : ℕ} {loc : ℕ → Finset τ}
    (Rb : RbT gr E G loc) (s : ℕ) (hR : IsSelfAdjoint (Rb s))
    (m : EuclideanSpace ℝ (muT gr E G loc s)) (hm : Rb s m = m) (w : VPT (nV gr base E G) s) :
    ContinuousLinearMap.adjoint (phiMap base Rb s) (tensM m w) =
      ContinuousLinearMap.adjoint
        (anaM gr base (g0 E G) (loc (peu E s)) (pbu E G s) (mw s) s) (tensM m w) := by
  unfold phiMap
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    adjoint_tensIdL_tensM _ hR m hm]

/-! ### Evaluating the square -/

/-- The support of `sqC W` is in `S₁ + S₁` when that of `W` is in `S₁`. -/
theorem sqC_support (S₁ S₂ : Finset (τ → ℕ)) (W : (τ → ℕ) → ℝ) (hW : ∀ ν, W ν ≠ 0 → ν ∈ S₁)
    (hS : ∀ ν ∈ S₁, ∀ μ ∈ S₁, ν + μ ∈ S₂) (Λ : τ → ℕ) (h : sqC W Λ ≠ 0) : Λ ∈ S₂ := by
  unfold sqC at h
  obtain ⟨ν, hν, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 : W ν ≠ 0 := fun e => hne (by rw [e]; ring)
  have h2 : W (Λ - ν) ≠ 0 := fun e => hne (by rw [e]; ring)
  have := hS ν (hW ν h1) (Λ - ν) (hW _ h2)
  rwa [add_tsub_cancel_of_le (mem_boxF.1 hν)] at this

/-- `∑_Λ (W²)_Λ p_Λ(z) = W(z)²`. -/
theorem sum_sqC_pmon (S₁ SΛ : Finset (τ → ℕ)) (W : (τ → ℕ) → ℝ) (hW : ∀ ν, W ν ≠ 0 → ν ∈ S₁)
    (hS : ∀ ν ∈ S₁, ∀ μ ∈ S₁, ν + μ ∈ SΛ) (z : EuclideanSpace ℝ τ) :
    ∑ Λ ∈ SΛ, sqC W Λ * pmon Λ z = (∑ ν ∈ S₁, W ν * pmon ν z) ^ 2 := by
  have hterm : ∀ Λ ∈ SΛ, sqC W Λ * pmon Λ z =
      ∑ ν ∈ boxF Λ, (W ν * pmon ν z) * (W (Λ - ν) * pmon (Λ - ν) z) := by
    intro Λ _
    unfold sqC
    rw [sum_mul]
    refine sum_congr rfl fun ν hν => ?_
    have h := pmon_mul ν (Λ - ν) z
    rw [add_tsub_cancel_of_le (mem_boxF.1 hν)] at h
    calc W ν * W (Λ - ν) * mulCoef ν (Λ - ν) * pmon Λ z
        = W ν * W (Λ - ν) * (mulCoef ν (Λ - ν) * pmon Λ z) := by ring
      _ = W ν * W (Λ - ν) * (pmon ν z * pmon (Λ - ν) z) := by rw [h]
      _ = _ := by ring
  rw [sum_congr rfl hterm,
    sum_box_conv SΛ S₁ (fun ν μ => (W ν * pmon ν z) * (W μ * pmon μ z)) ?_ hS, sq, sum_mul_sum]
  intro ν μ h
  refine ⟨hW ν fun e => h (by rw [e]; ring), hW μ fun e => h (by rw [e]; ring)⟩

/-! ### Weighted norm bounds -/

omit [DecidableEq τ] in
/-- The linear part: `∑_{Λ ∈ T} (W_Λ / β^{|Λ|})² ≤ (K Q)²` when `W_ν / β^{|ν|} = K ε^{|ν|} ŵ_ν`,
`0 ≤ ε ≤ 1`, `ŵ` lives on `S₁` and `∑_{S₁} ŵ² ≤ Q²`. -/
theorem sum_sq_lin_le (T S₁ : Finset (τ → ℕ)) (W wh : (τ → ℕ) → ℝ) (β K ε Q : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hW : ∀ ν, W ν / β ^ mdeg ν = K * ε ^ mdeg ν * wh ν) (hwh : ∀ ν, wh ν ≠ 0 → ν ∈ S₁)
    (hsum : ∑ ν ∈ S₁, wh ν ^ 2 ≤ Q ^ 2) :
    ∑ Λ ∈ T, (W Λ / β ^ mdeg Λ) ^ 2 ≤ (K * Q) ^ 2 := by
  have h1 : ∀ Λ, (W Λ / β ^ mdeg Λ) ^ 2 ≤ K ^ 2 * wh Λ ^ 2 := by
    intro Λ
    rw [hW]
    have hε : (ε ^ mdeg Λ) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg hε0 _) (pow_le_one₀ hε0 hε1)
    have : (K * ε ^ mdeg Λ * wh Λ) ^ 2 = K ^ 2 * wh Λ ^ 2 * (ε ^ mdeg Λ) ^ 2 := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hε
  calc ∑ Λ ∈ T, (W Λ / β ^ mdeg Λ) ^ 2 ≤ ∑ Λ ∈ T, K ^ 2 * wh Λ ^ 2 := sum_le_sum fun Λ _ => h1 Λ
    _ = ∑ Λ ∈ T.filter (· ∈ S₁), K ^ 2 * wh Λ ^ 2 := by
        rw [sum_filter_of_ne]
        intro Λ _ h
        exact hwh Λ fun e => h (by rw [e]; ring)
    _ ≤ ∑ Λ ∈ S₁, K ^ 2 * wh Λ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (fun Λ h => (mem_filter.1 h).2) fun _ _ _ => by positivity
    _ = K ^ 2 * ∑ Λ ∈ S₁, wh Λ ^ 2 := by rw [mul_sum]
    _ ≤ K ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (K * Q) ^ 2 := by ring

/-- The square: `∑_{Λ ∈ T} ((W²)_Λ / β^{|Λ|})² ≤ (K Q)⁴` under the hypotheses of `sum_sq_lin_le`
with `8 ε² ≤ 1`. -/
theorem sum_sq_sqC_le (T S₁ : Finset (τ → ℕ)) (W wh : (τ → ℕ) → ℝ) {β : ℝ} (hβ : β ≠ 0)
    (K ε Q : ℝ) (hε8 : 8 * ε ^ 2 ≤ 1)
    (hW : ∀ ν, W ν / β ^ mdeg ν = K * ε ^ mdeg ν * wh ν) (hwh : ∀ ν, wh ν ≠ 0 → ν ∈ S₁)
    (hsum : ∑ ν ∈ S₁, wh ν ^ 2 ≤ Q ^ 2) :
    ∑ Λ ∈ T, (sqC W Λ / β ^ mdeg Λ) ^ 2 ≤ ((K * Q) ^ 2) ^ 2 := by
  have hterm : ∀ Λ, (sqC W Λ / β ^ mdeg Λ) ^ 2 ≤
      K ^ 4 * ∑ ν ∈ boxF Λ, wh ν ^ 2 * wh (Λ - ν) ^ 2 := by
    intro Λ
    have hexp : sqC W Λ / β ^ mdeg Λ =
        ∑ ν ∈ boxF Λ, (K ^ 2 * ε ^ mdeg Λ * (wh ν * wh (Λ - ν))) * mulCoef ν (Λ - ν) := by
      unfold sqC
      rw [sum_div]
      refine sum_congr rfl fun ν hν => ?_
      have hle := mem_boxF.1 hν
      have hd : mdeg Λ = mdeg ν + mdeg (Λ - ν) := by
        rw [mdeg_sub hle]
        have := mdeg_le_of_le hle
        omega
      have e1 := hW ν
      have e2 := hW (Λ - ν)
      rw [div_eq_iff (pow_ne_zero _ hβ)] at e1 e2
      rw [e1, e2, hd, pow_add, pow_add]
      field_simp
    rw [hexp]
    refine le_trans (sum_mul_sq_le_sq_mul_sq _ _ _) ?_
    -- the multiplication coefficients
    have hc : ∑ ν ∈ boxF Λ, mulCoef ν (Λ - ν) ^ 2 ≤ 8 ^ mdeg Λ := by
      calc ∑ ν ∈ boxF Λ, mulCoef ν (Λ - ν) ^ 2 ≤ ∑ _ν ∈ boxF Λ, ((2 : ℝ) ^ mdeg Λ) ^ 2 := by
            refine sum_le_sum fun ν hν => ?_
            have h := mulCoef_le ν (Λ - ν)
            rw [add_tsub_cancel_of_le (mem_boxF.1 hν)] at h
            have h0 : 0 ≤ mulCoef ν (Λ - ν) := Real.sqrt_nonneg _
            exact pow_le_pow_left₀ h0 h 2
        _ = (boxF Λ).card * ((2 : ℝ) ^ mdeg Λ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 ^ mdeg Λ * ((2 : ℝ) ^ mdeg Λ) ^ 2 :=
            mul_le_mul_of_nonneg_right (card_boxF_le Λ) (by positivity)
        _ = 8 ^ mdeg Λ := by
            rw [← pow_mul, ← pow_add, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
            ring_nf
    have hw : ∑ ν ∈ boxF Λ, (K ^ 2 * ε ^ mdeg Λ * (wh ν * wh (Λ - ν))) ^ 2 =
        (K ^ 4 * (ε ^ 2) ^ mdeg Λ) * ∑ ν ∈ boxF Λ, wh ν ^ 2 * wh (Λ - ν) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun ν _ => ?_
      ring
    rw [hw]
    have hs0 : 0 ≤ ∑ ν ∈ boxF Λ, wh ν ^ 2 * wh (Λ - ν) ^ 2 :=
      sum_nonneg fun ν _ => by positivity
    have h8 : (8 : ℝ) ^ mdeg Λ * (ε ^ 2) ^ mdeg Λ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) hε8
    calc K ^ 4 * (ε ^ 2) ^ mdeg Λ * (∑ ν ∈ boxF Λ, wh ν ^ 2 * wh (Λ - ν) ^ 2) *
          ∑ ν ∈ boxF Λ, mulCoef ν (Λ - ν) ^ 2
        ≤ K ^ 4 * (ε ^ 2) ^ mdeg Λ * (∑ ν ∈ boxF Λ, wh ν ^ 2 * wh (Λ - ν) ^ 2) * 8 ^ mdeg Λ :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = K ^ 4 * (∑ ν ∈ boxF Λ, wh ν ^ 2 * wh (Λ - ν) ^ 2) *
          (8 ^ mdeg Λ * (ε ^ 2) ^ mdeg Λ) := by ring
      _ ≤ K ^ 4 * (∑ ν ∈ boxF Λ, wh ν ^ 2 * wh (Λ - ν) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = K ^ 4 * ∑ ν ∈ boxF Λ, wh ν ^ 2 * wh (Λ - ν) ^ 2 := mul_one _
  calc ∑ Λ ∈ T, (sqC W Λ / β ^ mdeg Λ) ^ 2
      ≤ ∑ Λ ∈ T, K ^ 4 * ∑ ν ∈ boxF Λ, wh ν ^ 2 * wh (Λ - ν) ^ 2 := sum_le_sum fun Λ _ => hterm Λ
    _ = K ^ 4 * ∑ Λ ∈ T, ∑ ν ∈ boxF Λ, wh ν ^ 2 * wh (Λ - ν) ^ 2 := by rw [mul_sum]
    _ ≤ K ^ 4 * ∑ ν ∈ S₁, ∑ μ ∈ S₁, wh ν ^ 2 * wh μ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine sum_box_conv_le T S₁ (fun ν μ => wh ν ^ 2 * wh μ ^ 2) ?_ fun _ _ => by positivity
        intro ν μ h
        exact ⟨hwh ν fun e => h (by rw [e]; ring), hwh μ fun e => h (by rw [e]; ring)⟩
    _ = K ^ 4 * (∑ ν ∈ S₁, wh ν ^ 2) ^ 2 := by rw [sq, sum_mul_sum]
    _ ≤ K ^ 4 * (Q ^ 2) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hsum 2
    _ = ((K * Q) ^ 2) ^ 2 := by ring

end CommunicationComplexity.SubpolyRank.Construct.Third
