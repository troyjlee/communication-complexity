import CommunicationComplexity.Bounds.SubpolyRank.Construct.Structural.Norm

/-!
# The domination `V_i^* V_i ⪯ Φ_i^* Φ_i` and the factorization facts (3.3)

Luo §4.3, lines 641–662; milestone-0 report F36, F38, F39, F42.

* `anaM_col_transfer`: `𝒜_u` takes values in base-supported moments, so `𝒜_u` with moments in
  the local variables at a later index is the zero extension of `𝒜_u` at an earlier one (F36: "all
  earlier moment spaces embed by zero extension into later ones").
* `norm_dom`: if `‖(I - P̄) m‖ ≤ ‖R̄ (transfer m)‖` for all moments `m`, then
  `‖((I - P̄) ⊗ I) 𝒜_i x‖ ≤ ‖(R̄ ⊗ I) 𝒜_i' x‖`: the inequality holds column by column on the
  external factors (F38: "the inequality tensorizes with the identity on the external factors").
* `factorFacts_of`: the fields of `Heat.Factor` for the maps `fU1, fV1, fU2, fV2, fLab` of a split
  `a + b ≤ 2D` (`FactorFacts`), at the indices `f_a = e_u < e_a`, `f_b = e_u + 1 < e_b` (F39), from
  the norm bounds (`norm_anaM_le_one`, `norm_d2G_le_one`), the factorization (`anaM_split`) and the
  domination hypothesis on `R̄`, `P̄`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Structural

open Heat Finset
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ] {gr : τ → ℕ} {base : Finset τ} {g : ℕ}

/-! ### Zero extension and domination -/

/-- `𝒜_u` at a local set `S'` is the zero extension of `𝒜_u` at `S ⊇ base`, column by column on
the external factors. -/
theorem anaM_col_transfer {S S' : Finset τ} (hS : base ⊆ S) {b : ℕ} (β : ℝ) {u : ℕ}
    (x : VT (nB gr base g) u) (c : Fin u → Option (Fin (nB gr base g))) :
    ErrorEst.col c (anaM gr base g S' b β u x) =
      transfer (ErrorEst.col c (anaM gr base g S b β u x)) := by
  ext ν'
  simp only [ErrorEst.col, transfer, PiLp.toLp_apply, anaM_apply]
  split_ifs with h
  · rfl
  · refine sum_eq_zero fun κ _ => ?_
    by_contra hne
    have hC := cond_of_synthEntry_ne_zero (left_ne_zero_of_mul hne)
    exact h (mem_monSet_of_support ν'.2 hS fun v hv => hC.eq_zero_off hv)

/-- **The domination, tensorized**: `‖((I - P̄) ⊗ I) 𝒜 x‖ ≤ ‖(R̄ ⊗ I) 𝒜' x‖`. -/
theorem norm_dom {S S' : Finset τ} (hS : base ⊆ S) {b : ℕ} (β : ℝ) {u : ℕ}
    (P : EuclideanSpace ℝ (Mon gr S b) →L[ℝ] EuclideanSpace ℝ (Mon gr S b))
    (R : EuclideanSpace ℝ (Mon gr S' b) →L[ℝ] EuclideanSpace ℝ (Mon gr S' b))
    (hdom : ∀ m, ‖(1 - P) m‖ ≤ ‖R (transfer m)‖) (x : VT (nB gr base g) u) :
    ‖(anaM gr base g S b β u - tensIdL P ∘L anaM gr base g S b β u) x‖ ≤
      ‖(tensIdL R ∘L anaM gr base g S' b β u) x‖ := by
  have hV : (anaM gr base g S b β u - tensIdL P ∘L anaM gr base g S b β u) x =
      tensIdL (1 - P) (anaM gr base g S b β u x) := by
    rw [tensIdL_sub_apply, tensIdL_one_apply]
    rfl
  rw [hV, ContinuousLinearMap.comp_apply]
  have hsq : ‖tensIdL (1 - P) (anaM gr base g S b β u x)‖ ^ 2 ≤
      ‖tensIdL R (anaM gr base g S' b β u x)‖ ^ 2 := by
    rw [norm_sq_tensIdL, norm_sq_tensIdL]
    refine sum_le_sum fun c _ => ?_
    rw [anaM_col_transfer (S' := S') hS β x c]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdom _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-! ### The indices -/

omit [Fintype τ] [DecidableEq τ] in
/-- `base = loc 0 ⊆ loc e` for `e ≤ e_max`. -/
theorem base_subset_loc {E : ℕ} {loc : ℕ → Finset τ} (h0 : loc 0 = base)
    (hmono : ∀ e, e < pemax E → loc e ⊆ loc (e + 1)) : ∀ e, e ≤ pemax E → base ⊆ loc e
  | 0, _ => h0 ▸ subset_rfl
  | e + 1, he => (base_subset_loc h0 hmono e (by omega)).trans (hmono e (by omega))

theorem pbu_anti {E G a u : ℕ} (h : a ≤ u) : pbu E G u ≤ pbu E G a := by
  unfold pbu
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) _

/-! ### The factorization facts -/

section Facts

variable {E G : ℕ} {loc : ℕ → Finset τ}

theorem fU1_add_fV1 (Pb : PbT gr E G loc) (a b : ℕ) :
    fU1 base Pb a b + fV1 base Pb a b = fA1 base a b := by
  rw [fV1, add_sub_cancel]

theorem fU2_add_fV2 (Pb : PbT gr E G loc) (a b : ℕ) :
    fU2 base Pb a b + fV2 base Pb a b = fA2 base a b := by
  rw [fV2, add_sub_cancel]

/-- `‖(R ⊗ I) F‖ ≤ 1` for contractions `R`, `F`. -/
theorem norm_tensIdL_comp_le {μ ω ν' : Type} [Fintype μ] [DecidableEq μ] [Fintype ω]
    [DecidableEq ω] [Fintype ν'] [DecidableEq ν']
    (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)
    (F : EuclideanSpace ℝ ν' →L[ℝ] EuclideanSpace ℝ (μ × ω)) (hR : ‖R‖ ≤ 1) (hF : ‖F‖ ≤ 1) :
    ‖tensIdL R ∘L F‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul ((norm_tensIdL_le R).trans hR) hF (norm_nonneg _) zero_le_one).trans
      (le_of_eq (mul_one 1)))

/-- **The fields of `Heat.Factor`** for the split `a + b ≤ 2D` (3.3). -/
theorem factorFacts_of (Rb : RbT gr E G loc) (Pb : PbT gr E G loc) (h0 : loc 0 = base)
    (hmono : ∀ e, e < pemax E → loc e ⊆ loc (e + 1))
    (hRb : ∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖Rb u‖ ≤ 1)
    (hPb : ∀ i f, 1 ≤ i → i ≤ 2 * dD E → f ≤ pemax E → ‖Pb i f‖ ≤ 1 ∧ ‖1 - Pb i f‖ ≤ 1)
    (hdom : ∀ i f, 1 ≤ i → i ≤ 2 * dD E → f < peu E i →
      ∀ m, ‖(1 - Pb i f) m‖ ≤ ‖Rb i (transfer m)‖)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ 2 * dD E) :
    FactorFacts base Rb Pb a b := by
  -- the indices
  have hf₁ : peu E (a + b) ≤ pemax E := by unfold peu pemax; omega
  have hf₂ : peu E (a + b) + 1 ≤ pemax E := by unfold peu pemax; omega
  have hlt₁ : peu E (a + b) < peu E a := by unfold peu; omega
  have hlt₂ : peu E (a + b) + 1 < peu E b := by unfold peu; omega
  have hbase₁ := base_subset_loc h0 hmono _ hf₁
  have hbase₂ := base_subset_loc h0 hmono _ hf₂
  have hsub : loc (peu E (a + b)) ⊆ loc (peu E (a + b) + 1) := hmono _ (by omega)
  -- the norms of `𝒜_a`, `𝒜_b`
  have hA₁ : ‖fA1 (gr := gr) (E := E) (G := G) (loc := loc) base a b‖ ≤ 1 :=
    norm_anaM_le_one (gr := gr) (base := base) (g := g0 E G) _ _ a ha
  have hA₂ : ‖fA2 (gr := gr) (E := E) (G := G) (loc := loc) base a b‖ ≤ 1 :=
    norm_anaM_le_one (gr := gr) (base := base) (g := g0 E G) _ _ b hb
  have hPa := hPb a (peu E (a + b)) ha (by omega) hf₁
  have hPb' := hPb b (peu E (a + b) + 1) hb (by omega) hf₂
  have hV₁ : fV1 base Pb a b = tensIdL (1 - Pb a (peu E (a + b))) ∘L fA1 base a b := by
    ext1 x
    rw [ContinuousLinearMap.comp_apply, tensIdL_sub_apply, tensIdL_one_apply]
    rfl
  have hV₂ : fV2 base Pb a b = tensIdL (1 - Pb b (peu E (a + b) + 1)) ∘L fA2 base a b := by
    ext1 x
    rw [ContinuousLinearMap.comp_apply, tensIdL_sub_apply, tensIdL_one_apply]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `‖L_{a,b}‖ ≤ 1`
    rw [fLab, d2L_eq]
    exact norm_tensIdL_comp_le _ _ (hRb _ (by omega) hab) (norm_d2G_le_one ha hb)
  · exact norm_tensIdL_comp_le _ _ hPa.1 hA₁
  · exact norm_tensIdL_comp_le _ _ hPb'.1 hA₂
  · rw [hV₁]; exact norm_tensIdL_comp_le _ _ hPa.2 hA₁
  · rw [hV₂]; exact norm_tensIdL_comp_le _ _ hPb'.2 hA₂
  · rw [fU1_add_fV1 Pb]; exact hA₁
  · rw [fU2_add_fV2 Pb]; exact hA₂
  · -- (3.3): `Φ_u = L_{a,b} (𝒜_a ⊗ 𝒜_b) split`
    intro x
    rw [fU1_add_fV1 Pb, fU2_add_fV2 Pb, phiMap, fLab, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, d2L_eq]
    congr 1
    exact anaM_split (mw (a + b)) (mw a) (mw b) (mw_pos ha).ne' (mw_pos hb).ne' subset_rfl hsub
      (pbu_anti (Nat.le_add_right a b)) (pbu_anti (Nat.le_add_left b a)) ha hb x
  · -- `V_a^* V_a ⪯ Φ_a^* Φ_a`
    intro x
    exact norm_dom hbase₁ (mw a) (Pb a (peu E (a + b))) (Rb a)
      (hdom a _ ha (by omega) hlt₁) x
  · -- `V_b^* V_b ⪯ Φ_b^* Φ_b`
    intro y
    exact norm_dom hbase₂ (mw b) (Pb b (peu E (a + b) + 1)) (Rb b)
      (hdom b _ hb (by omega) hlt₂) y

end Facts

end CommunicationComplexity.SubpolyRank.Construct.Structural
