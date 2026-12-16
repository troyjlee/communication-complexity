import CommunicationComplexity.Bounds.SubpolyRank.Construct.Structural.Comb

/-!
# The coordinates of `V`, permutation symmetry and the module property (3.2)

Luo §4.3, lines 584–586 and 629–639, with the grade truncation of the milestone-0 report
(`sec4a-setup.md`, F34 and F37).

* The coordinates of `V = ℝⁿ` are the positive-degree base monomials of grade at most `g₀`
  (`bmon`): `bmon` is injective, and every positive-degree divisor of a coordinate monomial is a
  coordinate monomial (`exists_bmon_of_le`). `omon` (with the unit `none ↦ 0`) is injective.
* `synthEntry` is `synthVal` on its support `SynthCond` (`synthEntry_eq`): the outputs `κ` with
  `κ_k = ν_k + ω_k`, `|ν_k| ≥ 1`, `∑_k ν_k = ν`. Its moments are base-supported
  (`SynthCond.eq_zero_off`).
* **Permutation symmetry** (`anaM_permT`, `phiMap_permT`): `Δ_u` is symmetric in its arguments,
  so `𝒜_u σ = (I ⊗ σ) 𝒜_u`, and `R̄_u ⊗ I` acts only on the moment.
* **The module property (3.2)** (`anaM_module`, `phiMap_module`): for the structure constants
  `dc` of the damped, grade-truncated algebra,
  `𝒜_u^*(m ⊗ w) = 𝒜_u^*(m ⊗ 1^{⊗u}) · w` (slotwise product). The entry identity is
  `sum_synth_dc`: multiplying the slot `p_{ν_k}` (in the damped basis) by `d_{|ω_k|} p_{ω_k}`
  gives `d_{|ω_k|} mulCoef(ν_k, ω_k) p_{ν_k + ω_k}`, and a product of grade above `g₀` is
  discarded on both sides ("truncating before or after multiplying gives the same result", F34).
  For `Φ_u = (R̄_u ⊗ I) 𝒜_u`: `Φ_u^*(m ⊗ w) = 𝒜_u^*(R̄_u^* m ⊗ w)`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Structural

open Heat Finset
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base : Finset τ) (g : ℕ)

/-! ### The coordinates of `V` -/

section Coord

theorem bmon_mem (i : Fin (nB gr base g)) : bmon gr base g i ∈ monSet gr base g :=
  ((Fintype.equivFin (Mon gr base g)).symm i).2

theorem bmon_injective : Function.Injective (bmon gr base g) := by
  intro i j h
  exact (Fintype.equivFin _).symm.injective (Subtype.ext h)

theorem exists_bmon_eq {μ : τ → ℕ} (h : μ ∈ monSet gr base g) :
    ∃ i, bmon gr base g i = μ :=
  ⟨Fintype.equivFin _ ⟨μ, h⟩, by simp [bmon]⟩

theorem mdeg_bmon_pos (i : Fin (nB gr base g)) : 0 < mdeg (bmon gr base g i) :=
  pos_mdeg_of_mem_monSet (bmon_mem gr base g i)

theorem bmon_eq_zero_off (i : Fin (nB gr base g)) {v : τ} (hv : v ∉ base) :
    bmon gr base g i v = 0 :=
  eq_zero_of_mem_monSet (bmon_mem gr base g i) hv

@[simp] theorem omon_none : omon gr base g none = 0 := rfl

@[simp] theorem omon_some (i : Fin (nB gr base g)) :
    omon gr base g (some i) = bmon gr base g i := rfl

theorem omon_injective : Function.Injective (omon gr base g) := by
  intro o o' h
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some j =>
      have := mdeg_bmon_pos gr base g j
      simp only [omon_none, omon_some] at h
      rw [← h, mdeg_zero] at this
      exact absurd this (lt_irrefl 0)
  | some i =>
    cases o' with
    | none =>
      have := mdeg_bmon_pos gr base g i
      simp only [omon_none, omon_some] at h
      rw [h, mdeg_zero] at this
      exact absurd this (lt_irrefl 0)
    | some j =>
      simp only [omon_some] at h
      rw [bmon_injective gr base g h]

theorem omon_eq_zero_off (o : Option (Fin (nB gr base g))) {v : τ} (hv : v ∉ base) :
    omon gr base g o v = 0 := by
  cases o with
  | none => rfl
  | some i => exact bmon_eq_zero_off gr base g i hv

/-- A positive-degree divisor of a coordinate monomial is a coordinate monomial (grades cannot
decrease, line 586). -/
theorem exists_bmon_of_le (i : Fin (nB gr base g)) {μ : τ → ℕ} (hle : μ ≤ bmon gr base g i)
    (hpos : 0 < mdeg μ) : ∃ j, bmon gr base g j = μ :=
  exists_bmon_eq gr base g (mem_monSet_of_le (bmon_mem gr base g i) hle hpos subset_rfl le_rfl)

end Coord

/-! ### The entries of `𝒜_u^*` -/

section Synth

/-- The support of `synthEntry`: `κ_k = ν_k + ω_k` with `|ν_k| ≥ 1` and `∑_k ν_k = ν`. -/
def SynthCond {u : ℕ} (ν : τ → ℕ) (ω : Fin u → Option (Fin (nB gr base g)))
    (κ : Fin u → Fin (nB gr base g)) : Prop :=
  (∀ k, omon gr base g (ω k) ≤ bmon gr base g (κ k) ∧
      0 < mdeg (bmon gr base g (κ k) - omon gr base g (ω k))) ∧
    ∑ k, (bmon gr base g (κ k) - omon gr base g (ω k)) = ν

/-- The value of `synthEntry` on its support. -/
noncomputable def synthVal (β : ℝ) {u : ℕ} (ν : τ → ℕ) (ω : Fin u → Option (Fin (nB gr base g)))
    (κ : Fin u → Fin (nB gr base g)) : ℝ :=
  β ^ mdeg ν * splitCoef ν (fun k => bmon gr base g (κ k) - omon gr base g (ω k)) *
    ∏ k, (damp (mdeg (omon gr base g (ω k))) *
        mulCoef (bmon gr base g (κ k) - omon gr base g (ω k)) (omon gr base g (ω k)) /
      damp (mdeg (bmon gr base g (κ k))))

open Classical in
theorem synthEntry_eq (β : ℝ) {u : ℕ} (ν : τ → ℕ) (ω : Fin u → Option (Fin (nB gr base g)))
    (κ : Fin u → Fin (nB gr base g)) :
    synthEntry gr base g β ν ω κ =
      if SynthCond gr base g ν ω κ then synthVal gr base g β ν ω κ else 0 := by
  unfold synthEntry
  exact if_congr Iff.rfl rfl rfl

variable {gr base g}

theorem synthEntry_of_cond {β : ℝ} {u : ℕ} {ν : τ → ℕ} {ω : Fin u → Option (Fin (nB gr base g))}
    {κ : Fin u → Fin (nB gr base g)} (h : SynthCond gr base g ν ω κ) :
    synthEntry gr base g β ν ω κ = synthVal gr base g β ν ω κ := by
  rw [synthEntry_eq, ite_eq_left h]

theorem synthEntry_of_not {β : ℝ} {u : ℕ} {ν : τ → ℕ} {ω : Fin u → Option (Fin (nB gr base g))}
    {κ : Fin u → Fin (nB gr base g)} (h : ¬ SynthCond gr base g ν ω κ) :
    synthEntry gr base g β ν ω κ = 0 := by
  rw [synthEntry_eq, ite_eq_right h]

theorem cond_of_synthEntry_ne_zero {β : ℝ} {u : ℕ} {ν : τ → ℕ}
    {ω : Fin u → Option (Fin (nB gr base g))} {κ : Fin u → Fin (nB gr base g)}
    (h : synthEntry gr base g β ν ω κ ≠ 0) : SynthCond gr base g ν ω κ := by
  by_contra hc; exact h (synthEntry_of_not hc)

/-- The moments of the support are base-supported. -/
theorem SynthCond.eq_zero_off {u : ℕ} {ν : τ → ℕ} {ω : Fin u → Option (Fin (nB gr base g))}
    {κ : Fin u → Fin (nB gr base g)} (h : SynthCond gr base g ν ω κ) {v : τ} (hv : v ∉ base) :
    ν v = 0 := by
  rw [← h.2, Finset.sum_apply]
  exact sum_eq_zero fun k _ => by simp [bmon_eq_zero_off gr base g _ hv]

/-- `ent 𝒜_u` is `synthEntry`. -/
theorem ent_anaM (S : Finset τ) (b : ℕ) (β : ℝ) (u : ℕ)
    (q : Mon gr S b × (Fin u → Option (Fin (nB gr base g)))) (κ : Fin u → Fin (nB gr base g)) :
    ent (anaM gr base g S b β u) q κ = synthEntry gr base g β q.1.1 q.2 κ := by
  rw [anaM, ent_matCLM, Matrix.of_apply]

theorem anaM_apply (S : Finset τ) (b : ℕ) (β : ℝ) (u : ℕ) (x : VT (nB gr base g) u)
    (q : Mon gr S b × (Fin u → Option (Fin (nB gr base g)))) :
    anaM gr base g S b β u x q = ∑ κ, synthEntry gr base g β q.1.1 q.2 κ * x κ := by
  rw [anaM, matCLM_apply]
  rfl

end Synth

/-! ### Permutation symmetry -/

section Perm

variable {gr base g}

theorem synthCond_perm {u : ℕ} (σ : Equiv.Perm (Fin u)) (ν : τ → ℕ)
    (ω : Fin u → Option (Fin (nB gr base g))) (κ : Fin u → Fin (nB gr base g)) :
    SynthCond gr base g ν (fun k => ω (σ k)) (fun k => κ (σ k)) ↔ SynthCond gr base g ν ω κ := by
  unfold SynthCond
  refine and_congr ⟨fun h k => ?_, fun h k => h (σ k)⟩ ?_
  · have := h (σ.symm k)
    simpa only [Equiv.apply_symm_apply] using this
  · rw [Equiv.sum_comp σ (fun k => bmon gr base g (κ k) - omon gr base g (ω k))]

theorem synthVal_perm (β : ℝ) {u : ℕ} (σ : Equiv.Perm (Fin u)) (ν : τ → ℕ)
    (ω : Fin u → Option (Fin (nB gr base g))) (κ : Fin u → Fin (nB gr base g)) :
    synthVal gr base g β ν (fun k => ω (σ k)) (fun k => κ (σ k)) = synthVal gr base g β ν ω κ := by
  unfold synthVal
  rw [splitCoef_comp_perm ν (fun k => bmon gr base g (κ k) - omon gr base g (ω k)) σ,
    Equiv.prod_comp σ (fun k => damp (mdeg (omon gr base g (ω k))) *
        mulCoef (bmon gr base g (κ k) - omon gr base g (ω k)) (omon gr base g (ω k)) /
      damp (mdeg (bmon gr base g (κ k))))]

theorem synthEntry_perm (β : ℝ) {u : ℕ} (σ : Equiv.Perm (Fin u)) (ν : τ → ℕ)
    (ω : Fin u → Option (Fin (nB gr base g))) (κ : Fin u → Fin (nB gr base g)) :
    synthEntry gr base g β ν (fun k => ω (σ k)) (fun k => κ (σ k)) =
      synthEntry gr base g β ν ω κ := by
  by_cases h : SynthCond gr base g ν ω κ
  · rw [synthEntry_of_cond h, synthEntry_of_cond ((synthCond_perm σ ν ω κ).2 h),
      synthVal_perm]
  · rw [synthEntry_of_not h, synthEntry_of_not (fun h' => h ((synthCond_perm σ ν ω κ).1 h'))]

/-- Precomposition with a permutation of the slots. -/
def precompEquiv {α : Type*} {u : ℕ} (σ : Equiv.Perm (Fin u)) : (Fin u → α) ≃ (Fin u → α) where
  toFun κ := fun k => κ (σ k)
  invFun κ := fun k => κ (σ.symm k)
  left_inv κ := by funext k; simp
  right_inv κ := by funext k; simp

/-- **`𝒜_u` intertwines slot permutations.** -/
theorem anaM_permT (S : Finset τ) (b : ℕ) (β : ℝ) (u : ℕ) (σ : Equiv.Perm (Fin u))
    (x : VT (nB gr base g) u) :
    anaM gr base g S b β u (permT σ x) = permCod σ (anaM gr base g S b β u x) := by
  ext q
  simp only [permCod, PiLp.toLp_apply, anaM_apply, permT]
  refine Fintype.sum_equiv (precompEquiv σ) _ _ fun κ => ?_
  simp only [precompEquiv, Equiv.coe_fn_mk]
  rw [← synthEntry_perm β σ q.1.1 q.2 κ]
  rfl

end Perm

theorem tensIdL_permCod {n : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ] {u : ℕ}
    (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ) (σ : Equiv.Perm (Fin u)) (y : Cod n μ u) :
    tensIdL R (permCod σ y) = permCod σ (tensIdL R y) := by
  ext q
  simp only [tensIdL_apply, permCod, PiLp.toLp_apply]
  rfl

/-! ### The module property -/

section Module

variable {gr base g}

/-- The slot relation of `dc`: a nonzero coefficient of `e_i e_ω` at `e_k` has `κ = ν_i + ω`. -/
theorem bmon_eq_of_dc_ne_zero {i k : Fin (nB gr base g)} {o : Option (Fin (nB gr base g))}
    (h : dc gr base g (some i) o (some k) ≠ 0) :
    bmon gr base g k = bmon gr base g i + omon gr base g o := by
  cases o with
  | none =>
    simp only [dc] at h
    have : i = k := by
      by_contra hne; exact h (by simp [hne])
    rw [this, omon_none, add_zero]
  | some j =>
    simp only [dc] at h
    by_contra hne; exact h (ite_eq_right hne)

theorem dc_of_bmon_eq {i k : Fin (nB gr base g)} {o : Option (Fin (nB gr base g))}
    (h : bmon gr base g k = bmon gr base g i + omon gr base g o) :
    dc gr base g (some i) o (some k) =
      damp (mdeg (bmon gr base g i)) * damp (mdeg (omon gr base g o)) /
        damp (mdeg (bmon gr base g k)) * mulCoef (bmon gr base g i) (omon gr base g o) := by
  cases o with
  | none =>
    simp only [omon_none, add_zero] at h
    have hik := bmon_injective gr base g h
    subst hik
    have := damp_pos (mdeg (bmon gr base g k))
    simp only [dc, ite_true, omon_none, mdeg_zero, damp_zero, mul_one, mulCoef_zero_right]
    field_simp
  | some j =>
    simp only [dc, omon_some] at h ⊢
    rw [ite_eq_left h]

theorem dc_none_out (i : Fin (nB gr base g)) (o : Option (Fin (nB gr base g))) :
    dc gr base g (some i) o none = 0 := by
  cases o <;> simp [dc]

/-- **The entry identity of (3.2)**: summing the external products slotwise against the entries
with trivial external factors gives the entries with external factors `ω`. -/
theorem sum_synth_dc (β : ℝ) {u : ℕ} (ν : τ → ℕ) (ω : Fin u → Option (Fin (nB gr base g)))
    (κ : Fin u → Fin (nB gr base g)) :
    ∑ ι : Fin u → Fin (nB gr base g),
        synthEntry gr base g β ν (fun _ => none) ι *
          ∏ r, dc gr base g (some (ι r)) (ω r) (some (κ r)) =
      synthEntry gr base g β ν ω κ := by
  by_cases hC : SynthCond gr base g ν ω κ
  · have hex : ∀ k, ∃ j, bmon gr base g j = bmon gr base g (κ k) - omon gr base g (ω k) :=
      fun k => exists_bmon_of_le gr base g (κ k) (fun v => Nat.sub_le _ _) (hC.1 k).2
    choose ι₀ hι₀ using hex
    have hrel : ∀ k, bmon gr base g (κ k) = bmon gr base g (ι₀ k) + omon gr base g (ω k) := by
      intro k; rw [hι₀ k, sub_add_of_le (hC.1 k).1]
    have hC₀ : SynthCond gr base g ν (fun _ => none) ι₀ := by
      refine ⟨fun k => ?_, ?_⟩
      · simp only [omon_none, pi_sub_zero]
        exact ⟨fun v => Nat.zero_le _, mdeg_bmon_pos gr base g (ι₀ k)⟩
      · simp only [omon_none, pi_sub_zero, hι₀]
        exact hC.2
    rw [sum_eq_single ι₀]
    · rw [synthEntry_of_cond hC₀, synthEntry_of_cond hC]
      simp only [dc_of_bmon_eq (hrel _)]
      unfold synthVal
      simp only [omon_none, pi_sub_zero, mdeg_zero, damp_zero, mulCoef_zero_right, one_mul, hι₀]
      rw [mul_assoc, ← prod_mul_distrib]
      have hp : ∀ k, 1 / damp (mdeg (bmon gr base g (κ k) - omon gr base g (ω k))) *
          (damp (mdeg (bmon gr base g (κ k) - omon gr base g (ω k))) *
              damp (mdeg (omon gr base g (ω k))) / damp (mdeg (bmon gr base g (κ k))) *
            mulCoef (bmon gr base g (κ k) - omon gr base g (ω k)) (omon gr base g (ω k))) =
          damp (mdeg (omon gr base g (ω k))) *
              mulCoef (bmon gr base g (κ k) - omon gr base g (ω k)) (omon gr base g (ω k)) /
            damp (mdeg (bmon gr base g (κ k))) := by
        intro k
        have := damp_pos (mdeg (bmon gr base g (κ k) - omon gr base g (ω k)))
        field_simp
      simp only [hp]
    · intro ι _ hι
      obtain ⟨r, hr⟩ : ∃ r, ι r ≠ ι₀ r := by
        by_contra h'; push Not at h'; exact hι (funext h')
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ r) ?_)
      by_contra hne
      have h1 := bmon_eq_of_dc_ne_zero hne
      have h2 : bmon gr base g (ι r) = bmon gr base g (ι₀ r) := by
        rw [hι₀ r, h1]
        funext v; simp
      exact hr (bmon_injective gr base g h2)
    · intro h; exact absurd (mem_univ _) h
  · rw [synthEntry_of_not hC]
    refine sum_eq_zero fun ι _ => ?_
    by_contra hne
    have hs := cond_of_synthEntry_ne_zero (left_ne_zero_of_mul hne)
    have hp := right_ne_zero_of_mul hne
    have hrel : ∀ r, bmon gr base g (κ r) = bmon gr base g (ι r) + omon gr base g (ω r) :=
      fun r => bmon_eq_of_dc_ne_zero (prod_ne_zero_iff.1 hp r (mem_univ r))
    have hsub : ∀ r, bmon gr base g (κ r) - omon gr base g (ω r) = bmon gr base g (ι r) := by
      intro r; rw [hrel r]; funext v; simp
    refine hC ⟨fun k => ⟨?_, ?_⟩, ?_⟩
    · rw [hrel k]; exact le_add_self
    · rw [hsub k]; exact mdeg_bmon_pos gr base g (ι k)
    · simp only [hsub]
      have := hs.2
      simp only [omon_none, pi_sub_zero] at this
      exact this

/-! #### `incl` and `slotMul` -/

theorem incl_some {n u : ℕ} (x : VT n u) (κ : Fin u → Fin n) :
    incl x (fun r => some (κ r)) = x κ := by
  simp only [incl, PiLp.toLp_apply]
  rw [sum_eq_single κ]
  · simp
  · intro ι _ hι
    have : (fun r => some (κ r)) ≠ (fun r => some (ι r) : Fin u → Option (Fin n)) := by
      intro h; apply hι; funext r; exact (Option.some_injective _ (congrFun h r)).symm
    simp [this]
  · intro h; exact absurd (mem_univ _) h

theorem incl_of_none {n u : ℕ} (x : VT n u) (κ' : Fin u → Option (Fin n)) {r : Fin u}
    (hr : κ' r = none) : incl x κ' = 0 := by
  simp only [incl, PiLp.toLp_apply]
  refine sum_eq_zero fun ι _ => ?_
  have : κ' ≠ fun r => some (ι r) := by
    intro h; rw [h] at hr; exact Option.some_ne_none _ hr
  simp [this]

theorem sum_incl_mul {n u : ℕ} (x : VT n u) (F : (Fin u → Option (Fin n)) → ℝ) :
    ∑ ι, incl x ι * F ι = ∑ ρ, x ρ * F (fun r => some (ρ r)) := by
  simp only [incl, PiLp.toLp_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [sum_eq_single (fun r => some (ρ r))]
  · simp
  · intro ι _ hι; simp [hι]
  · intro h; exact absurd (mem_univ _) h

/-- `𝒜_u^*(m ⊗ w)` at `κ`. -/
theorem adjoint_anaM_tensM (S : Finset τ) (b : ℕ) (β : ℝ) {u : ℕ}
    (m : EuclideanSpace ℝ (Mon gr S b)) (w : VPT (nB gr base g) u)
    (κ : Fin u → Fin (nB gr base g)) :
    ContinuousLinearMap.adjoint (anaM gr base g S b β u) (tensM m w) κ =
      ∑ ν : Mon gr S b, ∑ ω, synthEntry gr base g β ν.1 ω κ * (m ν * w ω) := by
  rw [anaM, adjoint_matCLM_apply, Fintype.sum_prod_type]
  rfl

/-- `𝒜_u^*(m ⊗ 1^{⊗u})` at `κ`. -/
theorem adjoint_anaM_one (S : Finset τ) (b : ℕ) (β : ℝ) {u : ℕ}
    (m : EuclideanSpace ℝ (Mon gr S b)) (κ : Fin u → Fin (nB gr base g)) :
    ContinuousLinearMap.adjoint (anaM gr base g S b β u) (tensM m (oneT _ u)) κ =
      ∑ ν : Mon gr S b, synthEntry gr base g β ν.1 (fun _ => none) κ * m ν := by
  rw [adjoint_anaM_tensM]
  refine sum_congr rfl fun ν _ => ?_
  rw [sum_eq_single (fun _ => none)]
  · simp [oneT]
  · intro ω _ hω; simp [oneT, hω]
  · intro h; exact absurd (mem_univ _) h

/-- **The module property (3.2) for `𝒜_u`**, for the structure constants `dc`. -/
theorem anaM_module (S : Finset τ) (b : ℕ) (β : ℝ) (u : ℕ) (A : HeatAlg (nB gr base g))
    (hA : A.c = dc gr base g) (m : EuclideanSpace ℝ (Mon gr S b)) (w : VPT (nB gr base g) u) :
    incl (ContinuousLinearMap.adjoint (anaM gr base g S b β u) (tensM m w)) =
      slotMul A (incl (ContinuousLinearMap.adjoint (anaM gr base g S b β u)
        (tensM m (oneT _ u)))) w := by
  ext κ'
  have hR : slotMul A (incl (ContinuousLinearMap.adjoint (anaM gr base g S b β u)
        (tensM m (oneT _ u)))) w κ' =
      ∑ ρ, (∑ ν : Mon gr S b, synthEntry gr base g β ν.1 (fun _ => none) ρ * m ν) *
        ∑ ω, w ω * ∏ r, dc gr base g (some (ρ r)) (ω r) (κ' r) := by
    simp only [slotMul, PiLp.toLp_apply, hA]
    simp_rw [mul_assoc, ← mul_sum]
    rw [sum_incl_mul]
    simp only [adjoint_anaM_one]
  rw [hR]
  by_cases hnone : ∃ r, κ' r = none
  · obtain ⟨r, hr⟩ := hnone
    rw [incl_of_none _ _ hr]
    symm
    refine sum_eq_zero fun ρ _ => mul_eq_zero_of_right _ (sum_eq_zero fun ω _ => ?_)
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ r) ?_)
    rw [hr]; exact dc_none_out _ _
  · simp only [not_exists] at hnone
    set κ : Fin u → Fin (nB gr base g) := fun r => (κ' r).get (Option.isSome_iff_ne_none.2 (hnone r))
      with hκ
    have hκ' : κ' = fun r => some (κ r) := by
      funext r; simp [hκ]
    rw [hκ', incl_some, adjoint_anaM_tensM]
    symm
    calc ∑ ρ, (∑ ν : Mon gr S b, synthEntry gr base g β ν.1 (fun _ => none) ρ * m ν) *
          ∑ ω, w ω * ∏ r, dc gr base g (some (ρ r)) (ω r) (some (κ r))
        = ∑ ρ, ∑ ν : Mon gr S b, ∑ ω, synthEntry gr base g β ν.1 (fun _ => none) ρ *
            (∏ r, dc gr base g (some (ρ r)) (ω r) (some (κ r))) * (m ν * w ω) := by
          refine sum_congr rfl fun ρ _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun ν _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun ω _ => ?_
          ring
      _ = ∑ ν : Mon gr S b, ∑ ω, (∑ ρ, synthEntry gr base g β ν.1 (fun _ => none) ρ *
            (∏ r, dc gr base g (some (ρ r)) (ω r) (some (κ r)))) * (m ν * w ω) := by
          rw [sum_comm]
          refine sum_congr rfl fun ν _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun ω _ => ?_
          rw [sum_mul]
      _ = _ := by
          simp only [sum_synth_dc]

/-- `Φ_u^*(m ⊗ w) = 𝒜_u^*(R̄_u^* m ⊗ w)`. -/
theorem adjoint_comp_tensIdL {μ ν' : Type} [Fintype μ] [DecidableEq μ] [Fintype ν']
    [DecidableEq ν'] {n u : ℕ} (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)
    (F : EuclideanSpace ℝ ν' →L[ℝ] Cod n μ u) (m : EuclideanSpace ℝ μ) (w : VPT n u) :
    ContinuousLinearMap.adjoint (tensIdL R ∘L F) (tensM m w) =
      ContinuousLinearMap.adjoint F (tensM (ContinuousLinearMap.adjoint R m) w) := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, adjoint_tensIdL_tensM]

end Module

/-! ### For `Φ_u` -/

section Phi

variable {gr} {E G : ℕ} {loc : ℕ → Finset τ}

/-- **`Φ_u` intertwines slot permutations.** -/
theorem phiMap_permT (Rb : RbT gr E G loc) (u : ℕ) (σ : Equiv.Perm (Fin u))
    (x : VT (nV gr base E G) u) :
    phiMap base Rb u (permT σ x) = permCod σ (phiMap base Rb u x) := by
  simp only [phiMap, ContinuousLinearMap.comp_apply, anaM_permT, tensIdL_permCod]

/-- **The module property (3.2) for `Φ_u`.** -/
theorem phiMap_module (Rb : RbT gr E G loc) (u : ℕ) (A : HeatAlg (nV gr base E G))
    (hA : A.c = dc gr base (g0 E G)) (m : EuclideanSpace ℝ (muT gr E G loc u))
    (w : VPT (nV gr base E G) u) :
    incl (ContinuousLinearMap.adjoint (phiMap base Rb u) (tensM m w)) =
      slotMul A (incl (ContinuousLinearMap.adjoint (phiMap base Rb u)
        (tensM m (oneT _ u)))) w := by
  simp only [phiMap, adjoint_comp_tensIdL]
  exact anaM_module _ _ _ _ A hA _ w

end Phi

end CommunicationComplexity.SubpolyRank.Construct.Structural
