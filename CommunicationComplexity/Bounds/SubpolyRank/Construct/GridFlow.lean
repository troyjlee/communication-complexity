import CommunicationComplexity.Bounds.SubpolyRank.Construct.GridTest

/-!
# The heat flow is a contraction with a Lipschitz bound in time

Facts about `Z_s(t) = e^{-tA_s} T_s` (`Heat.heatZ`) used in §4.6 of Luo (lines 804–808 of the
source):

* `norm_expFlow_le`: for a positive operator `A` (`⟨x, Ax⟩ ≥ 0`) and `t ≥ 0`, `e^{-tA}` is a
  contraction (`‖e^{-tA} x‖²` has derivative `-2⟨Z, AZ⟩ ≤ 0`);
* `norm_expFlow_sub_le`: `‖e^{-tA} x - e^{-t₀A} x‖ ≤ ‖A‖ ‖x‖ (t - t₀)` for `0 ≤ t₀ ≤ t` (mean value
  inequality for `Ż = -AZ`);
* `norm_phiOn_le`: `‖Φ_{|I|,I}‖ ≤ ‖Φ_{|I|}‖`;
* `lam_le`: `λ_u ≤ L⁵` (`D^{40(2D-u)} ≤ D^{80D} ≤ L`);
* `norm_heatOp_le`: `‖A_s‖ ≤ 2^s L⁵` when `‖Φ_u‖ ≤ 1` for `1 ≤ u ≤ 2D` and `s ≤ 2D` (the bound
  `‖A_s‖ ≤ 2^D L⁵` of line 805 for `s ≤ D`);
* `norm_heatZ_le`, `norm_heatZ_sub_le`: the two facts for `Z_s`.

The heat operator `A_s = ∑_I λ_{|I|} Φ_{|I|,I}^* Φ_{|I|,I}` is positive for every `Φ`
(`Heat.Initial.heatOp_nonneg`), so the contraction needs no hypothesis on `Φ`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Grid

open Heat Finset
open scoped InnerProductSpace

/-! ### The semigroup of a positive operator -/

section Semigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `d/dt e^{-tA} x = -A e^{-tA} x`. -/
theorem hasDerivAt_expFlow (A : H →L[ℝ] H) (x : H) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (-(t • A)) x)
      (-(A (NormedSpace.exp (-(τ • A)) x))) τ := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) τ
  have h2 := h1.clm_apply (hasDerivAt_const τ x)
  have e : ∀ t : ℝ, -(t • A) = t • -A := fun t => (smul_neg t A).symm
  simp only [e]
  convert h2 using 1
  simp

/-- For a positive operator `A` and `t ≥ 0`, `‖e^{-tA} x‖ ≤ ‖x‖`. -/
theorem norm_expFlow_le (A : H →L[ℝ] H) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : H) : ‖NormedSpace.exp (-(t • A)) x‖ ≤ ‖x‖ := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun t : ℝ => ‖NormedSpace.exp (-(t • A)) x‖ ^ 2)
      (2 * ⟪NormedSpace.exp (-(τ • A)) x, -(A (NormedSpace.exp (-(τ • A)) x))⟫_ℝ) τ :=
    fun τ => (hasDerivAt_expFlow A x τ).norm_sq
  have hanti := antitone_of_hasDerivAt_nonpos hd fun τ => by
    have := hA (NormedSpace.exp (-(τ • A)) x)
    simp only [inner_neg_right, Pi.zero_apply]
    linarith
  have h0 : ‖NormedSpace.exp (-(t • A)) x‖ ^ 2 ≤ ‖NormedSpace.exp (-((0 : ℝ) • A)) x‖ ^ 2 :=
    hanti ht
  rw [zero_smul, neg_zero, NormedSpace.exp_zero, one_apply_eq_self] at h0
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h0

/-- For a positive operator `A` and `0 ≤ t₀ ≤ t`, `‖e^{-tA} x - e^{-t₀A} x‖ ≤ ‖A‖ ‖x‖ (t - t₀)`. -/
theorem norm_expFlow_sub_le (A : H →L[ℝ] H) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) {t₀ t : ℝ}
    (h0 : 0 ≤ t₀) (h : t₀ ≤ t) (x : H) :
    ‖NormedSpace.exp (-(t • A)) x - NormedSpace.exp (-(t₀ • A)) x‖ ≤ ‖A‖ * ‖x‖ * (t - t₀) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => NormedSpace.exp (-(t • A)) x)
    (f' := fun τ => -(A (NormedSpace.exp (-(τ • A)) x)))
    (fun τ _ => (hasDerivAt_expFlow A x τ).hasDerivWithinAt) (fun τ hτ => ?_) t ⟨h, le_rfl⟩
  rw [norm_neg]
  calc ‖A (NormedSpace.exp (-(τ • A)) x)‖ ≤ ‖A‖ * ‖NormedSpace.exp (-(τ • A)) x‖ :=
        A.le_opNorm _
    _ ≤ ‖A‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left (norm_expFlow_le A hA (h0.trans hτ.1) x) (norm_nonneg _)

end Semigroup

/-! ### The heat operator -/

section Heat

variable {n : ℕ} {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- The slices of `x` off `I` partition its entries. -/
theorem sum_norm_sq_sliceOn {s : ℕ} (I : Finset (Fin s)) (x : VT n s) :
    ∑ ρ : {r // r ∉ I} → Fin n, ‖Initial.sliceOn I x ρ‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq x, ← (Initial.splitEquiv I).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- `‖Φ_{|I|,I}‖ ≤ ‖Φ_{|I|}‖`. -/
theorem norm_phiOn_le (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (I : Finset (Fin s)) :
    ‖phiOn Φ I‖ ≤ ‖Φ I.card‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h : ‖phiOn Φ I x‖ ^ 2 ≤ (‖Φ I.card‖ * ‖x‖) ^ 2 := by
    rw [Initial.norm_sq_phiOn, mul_pow, ← sum_norm_sq_sliceOn I x, Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((Φ I.card).le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

theorem lam_nonneg' (E u : ℕ) : 0 ≤ lam E u := by
  unfold lam lL rR
  positivity

/-- `λ_u ≤ L⁵`. -/
theorem lam_le {E : ℕ} (hE : 1 ≤ E) (u : ℕ) : lam E u ≤ lL E ^ 5 := by
  rw [lam, pow_succ]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold lL rR; positivity)
  rw [Initial.lL_eq]
  refine pow_le_pow_right₀ (Initial.one_le_dD hE) ?_
  have h1 : 40 * (2 * dD E - u) ≤ 80 * dD E := by omega
  have h2 : 80 * dD E ≤ 10 ^ 6 * dD E := Nat.mul_le_mul_right _ (by norm_num)
  exact h1.trans h2

/-- **The operator norm of the heat operator** (line 805): `‖A_s‖ ≤ 2^s L⁵` when every `Φ_u`
with `1 ≤ u ≤ 2D` is a contraction and `s ≤ 2D`. -/
theorem norm_heatOp_le {E : ℕ} (hE : 1 ≤ E) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (hΦ : ∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖Φ u‖ ≤ 1) {s : ℕ} (hs : s ≤ 2 * dD E) :
    ‖heatOp E Φ s‖ ≤ 2 ^ s * lL E ^ 5 := by
  classical
  unfold heatOp
  set S := (univ : Finset (Finset (Fin s))).filter (· ≠ ∅)
  calc ‖∑ I ∈ S, lam E I.card • (ContinuousLinearMap.adjoint (phiOn Φ I) ∘L phiOn Φ I)‖
      ≤ ∑ I ∈ S, ‖lam E I.card • (ContinuousLinearMap.adjoint (phiOn Φ I) ∘L phiOn Φ I)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _I ∈ S, lL E ^ 5 := by
        refine Finset.sum_le_sum fun I hI => ?_
        have hI0 : I ≠ ∅ := (Finset.mem_filter.mp hI).2
        have hc1 : 1 ≤ I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI0)
        have hc2 : I.card ≤ 2 * dD E := by
          have := Finset.card_le_univ I
          rw [Fintype.card_fin] at this
          omega
        have hφ : ‖phiOn Φ I‖ ≤ 1 := (norm_phiOn_le Φ I).trans (hΦ _ hc1 hc2)
        rw [norm_smul, Real.norm_of_nonneg (lam_nonneg' E _)]
        calc lam E I.card * ‖ContinuousLinearMap.adjoint (phiOn Φ I) ∘L phiOn Φ I‖
            ≤ lam E I.card * (‖ContinuousLinearMap.adjoint (phiOn Φ I)‖ * ‖phiOn Φ I‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                (lam_nonneg' E _)
          _ ≤ lam E I.card * (1 * 1) := by
              rw [LinearIsometryEquiv.norm_map]
              gcongr
              exact lam_nonneg' E _
          _ ≤ lL E ^ 5 := by rw [mul_one, mul_one]; exact lam_le hE _
    _ = S.card * lL E ^ 5 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ s * lL E ^ 5 := by
        refine mul_le_mul_of_nonneg_right ?_ (by unfold lL rR; positivity)
        have h : S.card ≤ 2 ^ s := by
          refine (Finset.card_filter_le _ _).trans ?_
          rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        exact_mod_cast h

/-- `Z_s(t) = e^{-tA_s} T_s`. -/
theorem heatZ_eq (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (s : ℕ)
    (t : ℝ) : heatZ E Φ T s t = NormedSpace.exp (-(t • heatOp E Φ s)) (T s) := rfl

/-- `‖Z_s(t)‖ ≤ ‖T_s‖` for `t ≥ 0`. -/
theorem norm_heatZ_le (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (s : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : ‖heatZ E Φ T s t‖ ≤ ‖T s‖ :=
  norm_expFlow_le _ (Initial.heatOp_nonneg E Φ) ht _

/-- **The Lipschitz bound in time** (line 806): `‖Z_s(t) - Z_s(t₀)‖ ≤ 2^s L⁵ ‖T_s‖ (t - t₀)` for
`0 ≤ t₀ ≤ t` and `s ≤ 2D`, when every `Φ_u` with `1 ≤ u ≤ 2D` is a contraction. -/
theorem norm_heatZ_sub_le {E : ℕ} (hE : 1 ≤ E) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (hΦ : ∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖Φ u‖ ≤ 1) (T : ∀ s, VT n s) {s : ℕ} (hs : s ≤ 2 * dD E)
    {t₀ t : ℝ} (h0 : 0 ≤ t₀) (h : t₀ ≤ t) :
    ‖heatZ E Φ T s t - heatZ E Φ T s t₀‖ ≤ 2 ^ s * lL E ^ 5 * ‖T s‖ * (t - t₀) := by
  calc ‖heatZ E Φ T s t - heatZ E Φ T s t₀‖ ≤ ‖heatOp E Φ s‖ * ‖T s‖ * (t - t₀) :=
        norm_expFlow_sub_le _ (Initial.heatOp_nonneg E Φ) h0 h _
    _ ≤ 2 ^ s * lL E ^ 5 * ‖T s‖ * (t - t₀) := by
        have := norm_heatOp_le hE Φ hΦ hs
        have ht : 0 ≤ t - t₀ := sub_nonneg.mpr h
        gcongr

end Heat

end CommunicationComplexity.SubpolyRank.Construct.Grid
