import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Cont

/-!
# The heat generator from Gram operators (`HeatGram`)

(a) The entries of `A_s` are `∑_I λ_{|I|} ⟨Φ_{|I|,I} e_{κ'}, Φ_{|I|,I} e_κ⟩` (`inner_heatOp`), and
`⟨Φ_{|I|,I} x, Φ_{|I|,I} y⟩ = ∑_ρ ⟨Φ x_ρ, Φ y_ρ⟩` over the slices (`phiOn_apply_eq`), so
`A_s = heatOpG E (Φ^*Φ) s`. (b) The entries of `heatOpG` are finite sums of continuous
functions of the Gram operators. (c) For symmetric positive `A`, `t ↦ ‖e^{-tA} v‖²` has
derivative `-2⟨A e^{-tA}v, e^{-tA}v⟩ ≤ 0`, so it is antitone and `e^{-tA}` is a contraction for
`t ≥ 0`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open Heat Heat.Initial CubeRootRank
open scoped InnerProductSpace

namespace HeatG

variable {n : ℕ} {μ : ℕ → Type} [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]

omit [∀ u, DecidableEq (μ u)] in
theorem inner_phiOn_eq (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (I : Finset (Fin s))
    (x y : VT n s) :
    ⟪phiOn Φ I x, phiOn Φ I y⟫_ℝ =
      ∑ ρ : {r // r ∉ I} → Fin n, ⟪Φ I.card (sliceOn I x ρ), Φ I.card (sliceOn I y ρ)⟫_ℝ := by
  simp only [PiLp.inner_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [phiOn_apply_eq]

theorem ent_eq_inner {s : ℕ} (F : VT n s →L[ℝ] VT n s) (κ κ' : Fin s → Fin n) :
    ent F κ κ' = ⟪F (EuclideanSpace.single κ' 1), EuclideanSpace.single κ 1⟫_ℝ := by
  simp [ent, EuclideanSpace.inner_single_right]

omit [∀ u, DecidableEq (μ u)] in
theorem heatOp_eq_heatOpG (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (s : ℕ) :
    heatOp E Φ s = heatOpG E (fun u => ContinuousLinearMap.adjoint (Φ u) ∘L Φ u) s := by
  rw [← matCLM_ent (heatOp E Φ s)]
  unfold heatOpG
  congr 1
  ext κ κ'
  simp only [Matrix.of_apply]
  rw [ent_eq_inner, inner_heatOp]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [inner_phiOn_eq]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

theorem continuous_heatOpG (E n s : ℕ) :
    Continuous fun Γ : (∀ u, VT n u →L[ℝ] VT n u) => heatOpG E Γ s := by
  unfold heatOpG
  refine continuous_matCLM.comp ?_
  refine continuous_pi fun κ => continuous_pi fun κ' => ?_
  simp only [Matrix.of_apply]
  refine continuous_finsetSum _ fun I _ => ?_
  refine Continuous.mul continuous_const ?_
  refine continuous_finsetSum _ fun ρ _ => ?_
  have hc : Continuous fun Γ : (∀ u, VT n u →L[ℝ] VT n u) => Γ I.card := continuous_apply I.card
  exact (hc.clm_apply continuous_const).inner continuous_const

theorem norm_exp_neg_le {ι : Type} [Fintype ι] (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hpos : ∀ v, 0 ≤ ⟪A v, v⟫_ℝ) (t : ℝ)
    (ht : 0 ≤ t) : ‖NormedSpace.exp (-(t • A))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  set z : ℝ → EuclideanSpace ℝ ι := fun τ => NormedSpace.exp (τ • -A) v with hz
  have hder : ∀ τ, HasDerivAt z (-(A (z τ))) τ := by
    intro τ
    have he := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) τ).clm_apply (hasDerivAt_const τ v)
    convert he using 1
    simp only [map_zero, add_zero]
    rfl
  have hf : ∀ τ, HasDerivAt (fun τ => ‖z τ‖ ^ 2) (2 * ⟪z τ, -(A (z τ))⟫_ℝ) τ :=
    fun τ => (hder τ).norm_sq
  have hanti : Antitone fun τ => ‖z τ‖ ^ 2 := by
    refine antitone_of_hasDerivAt_nonpos hf fun τ => ?_
    rw [inner_neg_right, real_inner_comm]
    have := hpos (z τ)
    simp only [Pi.zero_apply]
    linarith
  have h0 : z 0 = v := by simp [hz]
  have h1 : ‖z t‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have := hanti ht
    simp only [h0] at this
    exact this
  have h2 : NormedSpace.exp (-(t • A)) v = z t := by simp [hz, smul_neg]
  rw [h2, one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

end HeatG

/-- **`HeatGram` holds.** -/
theorem heatGram : HeatGram :=
  ⟨fun _ _ _ _ _ Φ s => HeatG.heatOp_eq_heatOpG _ Φ s, HeatG.continuous_heatOpG,
    fun _ _ _ A _ hpos t ht => HeatG.norm_exp_neg_le A hpos t ht⟩

end CommunicationComplexity.SubpolyRank.Construct.Append
