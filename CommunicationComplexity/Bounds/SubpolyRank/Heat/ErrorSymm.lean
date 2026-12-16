import CommunicationComplexity.Bounds.SubpolyRank.Heat.ErrorWords

/-!
# The heat flow preserves symmetric tensors

Luo, §3.1, line 253 of the source: "The sum preserves symmetric tensors". If the `Φ_u` intertwine
slot permutations, then the heat operator `A_s = ∑_{I ≠ ∅} λ_{|I|} Φ_{|I|,I}^* Φ_{|I|,I}` of (3.4)
commutes with every slot permutation (`heatOp_permT`), hence so does `e^{-t A_s}`, and
`Z_s(t) = e^{-t A_s} T_s` is symmetric when `T_s` is (`heatZ_permT`, `symmC_heatZ`). The
milestone-0 report records this as F6 (`sec3-heat.md`).

The proof compares matrix entries. `⟨Φ_{|I|,I} e_κ, Φ_{|I|,I} e_{κ'}⟩` is zero unless `κ` and `κ'`
agree off `I`, and is then `⟨Φ_{|I|} e_{κ|_I}, Φ_{|I|} e_{κ'|_I}⟩` (`inner_phiOn`, `Kf`). A
permutation `σ` of the slots carries the subset `I` to `σ⁻¹ I`; reading `I` in a different order
changes the restricted words by a permutation of `Fin |I|`, which intertwining absorbs
(`Gf_perm`, `Gf_range`).
-/

namespace CommunicationComplexity.SubpolyRank.Heat.ErrorEst

open Finset
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### Slot permutations -/

section Perm

variable {s : ℕ}

/-- `κ ↦ κ ∘ σ` on words. -/
def wordEquiv {α : Type*} (σ : Equiv.Perm (Fin s)) : (Fin s → α) ≃ (Fin s → α) where
  toFun κ := κ ∘ σ
  invFun κ := κ ∘ σ.symm
  left_inv κ := by funext r; simp
  right_inv κ := by funext r; simp

theorem permT_apply (σ : Equiv.Perm (Fin s)) (x : VT n s)
    (κ : Fin s → Fin n) : permT σ x κ = x (κ ∘ σ) := rfl

theorem inner_permT (σ : Equiv.Perm (Fin s)) (x y : VT n s) :
    ⟪permT σ x, permT σ y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, permT_apply]
  exact Equiv.sum_comp (wordEquiv σ) (fun κ => y κ * x κ)

theorem permT_permT (σ ρ : Equiv.Perm (Fin s)) (x : VT n s) :
    permT σ (permT ρ x) = permT (σ * ρ) x := by
  ext κ
  simp only [permT_apply, Equiv.Perm.coe_mul]
  rfl

theorem permT_one (x : VT n s) : permT 1 x = x := by
  ext κ
  simp only [permT_apply, Equiv.Perm.coe_one]
  rfl

theorem norm_permCod {μ : Type} [Fintype μ] {u : ℕ} (σ : Equiv.Perm (Fin u))
    (y : Cod n μ u) : ‖permCod σ y‖ = ‖y‖ := by
  have h : ‖permCod σ y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp ((Equiv.refl μ).prodCongr (wordEquiv σ)) (fun p => y p ^ 2)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- `permT` as a continuous linear map. -/
noncomputable def permL (σ : Equiv.Perm (Fin s)) : VT n s →L[ℝ] VT n s :=
  LinearMap.toContinuousLinearMap
    { toFun := permT σ
      map_add' := fun x y => by ext κ; simp [permT_apply]
      map_smul' := fun c x => by ext κ; simp [permT_apply] }

theorem permL_apply (σ : Equiv.Perm (Fin s)) (x : VT n s) : permL σ x = permT σ x := rfl

end Perm

/-! ### Matrix entries of `Φ_{|I|,I}^* Φ_{|I|,I}` -/

section Entries

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- `⟨Φ_u e_w, Φ_u e_{w'}⟩`. -/
noncomputable def Gf (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) (w w' : Fin u → Fin n) : ℝ :=
  ∑ q : μ u × (Fin u → Option (Fin n)), ent (Φ u) q w * ent (Φ u) q w'

theorem single_comp_perm {u : ℕ} (τ : Equiv.Perm (Fin u)) (w : Fin u → Fin n) :
    (EuclideanSpace.single (w ∘ τ) (1 : ℝ) : VT n u) = permT τ⁻¹ (EuclideanSpace.single w 1) := by
  ext κ
  simp only [permT_apply, PiLp.single_apply]
  have : (κ = w ∘ τ) ↔ (κ ∘ ⇑τ⁻¹ = w) := by
    constructor
    · rintro rfl; funext r; simp [Equiv.Perm.inv_def]
    · rintro rfl; funext r; simp [Equiv.Perm.inv_def]
  simp only [this]

/-- Intertwining makes `Gf` invariant under permuting the slots of both words. -/
theorem Gf_perm (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {u : ℕ}
    (hu : ∀ σ x, Φ u (permT σ x) = permCod σ (Φ u x)) (τ : Equiv.Perm (Fin u))
    (w w' : Fin u → Fin n) : Gf Φ u (w ∘ τ) (w' ∘ τ) = Gf Φ u w w' := by
  unfold Gf ent
  simp only [single_comp_perm, hu]
  exact Equiv.sum_comp ((Equiv.refl _).prodCongr (wordEquiv τ⁻¹))
    (fun q => Φ u (EuclideanSpace.single w 1) q * Φ u (EuclideanSpace.single w' 1) q)

/-- Two injective readings of the same set of slots give the same `Gf`. -/
theorem Gf_range (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {u u' : ℕ} (h : u = u')
    (hu : ∀ σ x, Φ u (permT σ x) = permCod σ (Φ u x)) {s : ℕ} (φ : Fin u → Fin s)
    (ψ : Fin u' → Fin s) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hr : Set.range φ = Set.range ψ) (w w' : Fin s → Fin n) :
    Gf Φ u (w ∘ φ) (w' ∘ φ) = Gf Φ u' (w ∘ ψ) (w' ∘ ψ) := by
  subst h
  set τ : Equiv.Perm (Fin u) :=
    (Equiv.ofInjective ψ hψ).trans ((Equiv.subtypeEquivProp (by rw [hr])).trans
      (Equiv.ofInjective φ hφ).symm)
  have hτ : ∀ r, φ (τ r) = ψ r := fun r => by
    simp only [τ, Equiv.trans_apply]
    rw [Equiv.apply_ofInjective_symm hφ]
    rfl
  have e1 : w ∘ ψ = (w ∘ φ) ∘ τ := by funext r; simp [hτ]
  have e2 : w' ∘ ψ = (w' ∘ φ) ∘ τ := by funext r; simp [hτ]
  rw [e1, e2, Gf_perm Φ hu]

/-- The entry `⟨Φ_{|I|,I} e_κ, Φ_{|I|,I} e_{κ'}⟩`. -/
noncomputable def Kf (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (I : Finset (Fin s))
    (κ κ' : Fin s → Fin n) : ℝ :=
  if (fun r : {r // r ∉ I} => κ r.1) = (fun r => κ' r.1) then
    Gf Φ I.card (fun j => κ (I.orderIsoOfFin rfl j)) (fun j => κ' (I.orderIsoOfFin rfl j))
  else 0

theorem phiOn_apply (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (I : Finset (Fin s))
    (x : VT n s) (q : (μ I.card × (Fin I.card → Option (Fin n))) × ({r // r ∉ I} → Fin n)) :
    phiOn Φ I x q = ∑ κ, (ent (Φ I.card) q.1 (fun j => κ (I.orderIsoOfFin rfl j)) *
      if (fun r : {r // r ∉ I} => κ r.1) = q.2 then 1 else 0) * x κ := by
  let A : Matrix ((μ I.card × (Fin I.card → Option (Fin n))) × ({r // r ∉ I} → Fin n))
      (Fin s → Fin n) ℝ := fun q κ =>
    ent (Φ I.card) q.1 (fun j => κ (I.orderIsoOfFin rfl j)) *
      if (fun r : {r // r ∉ I} => κ r.1) = q.2 then 1 else 0
  change (Matrix.mulVec A x.ofLp) q = _
  rfl

theorem inner_phiOn (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (I : Finset (Fin s))
    (y x : VT n s) :
    ⟪phiOn Φ I y, phiOn Φ I x⟫_ℝ = ∑ κ, ∑ κ', y κ * x κ' * Kf Φ I κ κ' := by
  classical
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, phiOn_apply, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun κ' _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  unfold Kf Gf
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  rw [Finset.sum_eq_single (fun r : {r // r ∉ I} => κ r.1)]
  · by_cases hA : (fun r : {r // r ∉ I} => κ' r.1) = (fun r => κ r.1)
    · simp only [hA, ↓reduceIte, mul_sum]
      exact sum_congr rfl fun q _ => by ring
    · simp [hA]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

end Entries

/-! ### `A_s` commutes with slot permutations -/

section HeatOp

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

theorem mem_map_symm {s : ℕ} (σ : Equiv.Perm (Fin s)) (I : Finset (Fin s)) (k : Fin s) :
    k ∈ I.map σ.symm.toEmbedding ↔ σ k ∈ I := by
  simp only [mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩; simpa using hi
  · intro h; exact ⟨σ k, h, by simp⟩

theorem Kf_perm (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (I : Finset (Fin s))
    (hu : ∀ σ x, Φ I.card (permT σ x) = permCod σ (Φ I.card x)) (σ : Equiv.Perm (Fin s))
    (w w' : Fin s → Fin n) :
    Kf Φ I (w ∘ σ.symm) (w' ∘ σ.symm) = Kf Φ (I.map σ.symm.toEmbedding) w w' := by
  set J := I.map σ.symm.toEmbedding
  unfold Kf
  have hcond : ((fun r : {r // r ∉ I} => (w ∘ σ.symm) r.1) = (fun r => (w' ∘ σ.symm) r.1)) ↔
      ((fun r : {r // r ∉ J} => w r.1) = (fun r => w' r.1)) := by
    simp only [funext_iff, Subtype.forall, Function.comp_apply]
    constructor
    · intro h k hk
      have := h (σ k) (fun hk' => hk ((mem_map_symm σ I k).mpr hk'))
      simpa using this
    · intro h r hr
      exact h (σ.symm r) (fun hk => hr (by simpa using (mem_map_symm σ I (σ.symm r)).mp hk))
  have hG : Gf Φ I.card (fun j => (w ∘ σ.symm) (I.orderIsoOfFin rfl j))
      (fun j => (w' ∘ σ.symm) (I.orderIsoOfFin rfl j)) =
      Gf Φ J.card (fun j => w (J.orderIsoOfFin rfl j)) (fun j => w' (J.orderIsoOfFin rfl j)) := by
    have := Gf_range Φ (card_map _).symm hu (fun j => σ.symm (I.orderIsoOfFin rfl j))
      (fun j => (J.orderIsoOfFin rfl j : Fin s))
      (fun a b hab => by simpa using hab)
      (fun a b hab => by simpa using hab)
      (by
        ext k
        simp only [Set.mem_range]
        constructor
        · rintro ⟨j, rfl⟩
          have hm : σ.symm (I.orderIsoOfFin rfl j) ∈ J :=
            mem_map_of_mem _ (I.orderIsoOfFin rfl j).2
          exact ⟨(J.orderIsoOfFin rfl).symm ⟨_, hm⟩, by simp⟩
        · rintro ⟨j, rfl⟩
          have hm : σ (J.orderIsoOfFin rfl j) ∈ I :=
            (mem_map_symm σ I _).mp (J.orderIsoOfFin rfl j).2
          exact ⟨(I.orderIsoOfFin rfl).symm ⟨_, hm⟩, by simp⟩)
      w w'
    simpa [Function.comp_def] using this
  by_cases h : (fun r : {r // r ∉ J} => w r.1) = (fun r => w' r.1)
  · simp only [hcond.mpr h, h, ↓reduceIte, hG]
  · simp only [mt hcond.mp h, h, ↓reduceIte]

/-- The entries of `A_s`. -/
noncomputable def Hk (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (s : ℕ)
    (κ κ' : Fin s → Fin n) : ℝ :=
  ∑ I ∈ (univ : Finset (Finset (Fin s))).filter (· ≠ ∅), lam E I.card * Kf Φ I κ κ'

theorem inner_heatOp (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (s : ℕ) (y x : VT n s) :
    ⟪y, heatOp E Φ s x⟫_ℝ = ∑ κ, ∑ κ', y κ * x κ' * Hk E Φ s κ κ' := by
  simp only [heatOp, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, inner_sum, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, inner_phiOn, Hk, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun κ' _ => ?_
  exact sum_congr rfl fun I _ => by ring

theorem Hk_perm (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ}
    (hI : ∀ u, 1 ≤ u → u ≤ s → ∀ σ x, Φ u (permT σ x) = permCod σ (Φ u x))
    (σ : Equiv.Perm (Fin s)) (w w' : Fin s → Fin n) :
    Hk E Φ s (w ∘ σ.symm) (w' ∘ σ.symm) = Hk E Φ s w w' := by
  unfold Hk
  rw [sum_filter, sum_filter]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.finsetCongr σ.symm)]
  refine sum_congr rfl fun I _ => ?_
  simp only [Equiv.finsetCongr_apply, ne_eq, map_eq_empty, card_map]
  split_ifs with hI0
  · rfl
  · have h1 : 1 ≤ I.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hI0)
    have h2 : I.card ≤ s := by simpa using card_le_univ I
    rw [Kf_perm Φ I (hI _ h1 h2) σ w w']

/-- **`A_s` commutes with slot permutations** (line 253: "the sum preserves symmetric
tensors"). -/
theorem heatOp_permT (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ}
    (hI : ∀ u, 1 ≤ u → u ≤ s → ∀ σ x, Φ u (permT σ x) = permCod σ (Φ u x))
    (σ : Equiv.Perm (Fin s)) (x : VT n s) :
    heatOp E Φ s (permT σ x) = permT σ (heatOp E Φ s x) := by
  refine ext_inner_left ℝ fun v => ?_
  have hv : v = permT σ (permT σ⁻¹ v) := by rw [permT_permT, mul_inv_cancel, permT_one]
  conv_rhs => rw [hv, inner_permT]
  rw [inner_heatOp, inner_heatOp]
  rw [← Equiv.sum_comp (wordEquiv σ⁻¹)]
  refine sum_congr rfl fun l _ => ?_
  rw [← Equiv.sum_comp (wordEquiv σ⁻¹)]
  refine sum_congr rfl fun l' _ => ?_
  simp only [wordEquiv, Equiv.coe_fn_mk, permT_apply]
  have e1 : l' ∘ ⇑σ⁻¹ ∘ ⇑σ = l' := by funext r; simp
  have e2 : (⇑σ⁻¹ : Fin s → Fin s) = σ.symm := rfl
  rw [Function.comp_assoc, e1, e2, Hk_perm E Φ hI σ]

/-- **The heat flow preserves symmetric tensors**: if the `Φ_u` intertwine and `T_s` is
symmetric, so is `Z_s(t) = e^{-t A_s} T_s`. -/
theorem heatZ_permT (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) {s : ℕ}
    (hI : ∀ u, 1 ≤ u → u ≤ s → ∀ σ x, Φ u (permT σ x) = permCod σ (Φ u x))
    (hT : ∀ σ, permT σ (T s) = T s) (t : ℝ) (σ : Equiv.Perm (Fin s)) :
    permT σ (heatZ E Φ T s t) = heatZ E Φ T s t := by
  have hc : Commute (permL σ) (-(t • heatOp E Φ s)) := by
    show permL σ * (-(t • heatOp E Φ s)) = (-(t • heatOp E Φ s)) * permL σ
    ext1 x
    change permL σ (-(t • heatOp E Φ s x)) = -(t • heatOp E Φ s (permL σ x))
    rw [map_neg, map_smul, permL_apply, permL_apply, heatOp_permT E Φ hI]
  have hc' : Commute (permL σ) (NormedSpace.exp (-(t • heatOp E Φ s))) := hc.exp_right
  have := congrArg (fun A : VT n s →L[ℝ] VT n s => A (T s)) hc'.eq
  change permL σ (NormedSpace.exp (-(t • heatOp E Φ s)) (T s)) =
    NormedSpace.exp (-(t • heatOp E Φ s)) (permL σ (T s)) at this
  rw [permL_apply, permL_apply, hT] at this
  exact this

/-- `Z_s(t)` is content-symmetric for `1 ≤ s ≤ 2D` under the hypotheses of `ErrorStep`. -/
theorem symmC_heatZ {E : ℕ} {Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u} (hI : Intertwines E Φ)
    {T : ∀ s, VT n s} (hT : SymmT E T) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ 2 * dD E) (t : ℝ) :
    SymmC (heatZ E Φ T s t) :=
  symmC_of_perm fun σ => heatZ_permT E Φ T
    (fun u hu1 hus => hI u hu1 (hus.trans hs)) (hT s hs1 hs) t σ

end HeatOp

end CommunicationComplexity.SubpolyRank.Heat.ErrorEst
