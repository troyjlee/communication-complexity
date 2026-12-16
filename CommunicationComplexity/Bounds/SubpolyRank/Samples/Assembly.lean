import CommunicationComplexity.Bounds.SubpolyRank.Samples.Entropy
import CommunicationComplexity.Bounds.SubpolyRank.Samples.Mgf

/-!
# Lemma 4.1 (two samples) from its parts

`twoSamples_of_pins` proves the pinned statement `TwoSamples` (Luo's Lemma 4.1) from the four
parts of `Samples/Pins.lean`: `EntropyRestriction` and `MgfOfRegular` (§5.1),
`LowRankProjection` (§5.2) and `CoreFalse` (§§5.3–5.5).

The set `S` is the event of `EntropyRestriction` at `K = k`, chosen before the test. A test `Q`
into an arbitrary real inner product space enters through its Gram matrix
`M_{ab} = ⟨Q e_a, Q e_b⟩` (`gramOf`), which has `‖Q x‖² = x^T M x` (`norm_sq_eq_quad_gramOf`)
and `0 ⪯ M ⪯ I` when `‖Q‖ ≤ 1` (`isContr_gramOf`). If the repeated response exceeded
`k^{-1/1024}`, then `MgfOfRegular` and `LowRankProjection` would give `Core (k^{1/4}) N`, which
`CoreFalse` rules out, since `ln N ≤ 10⁻⁸ (ln k)² = 1.6·10⁻⁷ (ln k^{1/4})²`.

The two §5.1 parts are proved (`entropyRestriction`, `mgfOfRegular`), so `twoSamples_of_core`
and `twoSamples_of_parts` derive `TwoSamples` from the remaining parts: `LowRankProjection`
(§5.2) with `CoreFalse`, or with `SymmBound`, `TailBound` and `Comparison` (§§5.3–5.5). Those
parts are proved too (`lowRankProjection`, `symmBound`, `tailBound`, `comparison`), and
`Bounds/SubpolyRank/TwoSamples.lean` combines them into `twoSamples : TwoSamples`.
-/

namespace CommunicationComplexity.SubpolyRank.Samples

open Matrix
open scoped InnerProductSpace

section Gram

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The Gram matrix `M_{ab} = ⟨Q e_a, Q e_b⟩` of a linear map on `ℝ^ι`. -/
noncomputable def gramOf (Q : EuclideanSpace ℝ ι →L[ℝ] K) : Matrix ι ι ℝ :=
  Matrix.of fun a b => ⟪Q (EuclideanSpace.single a 1), Q (EuclideanSpace.single b 1)⟫_ℝ

omit [Fintype ι] in
theorem gramOf_apply (Q : EuclideanSpace ℝ ι →L[ℝ] K) (a b : ι) :
    gramOf Q a b = ⟪Q (EuclideanSpace.single a 1), Q (EuclideanSpace.single b 1)⟫_ℝ := rfl

/-- `‖Q x‖² = x^T M x` for the Gram matrix `M` of `Q`. -/
theorem norm_sq_eq_quad_gramOf (Q : EuclideanSpace ℝ ι →L[ℝ] K) (x : EuclideanSpace ℝ ι) :
    ‖Q x‖ ^ 2 = quad (gramOf Q) (fun i => x i) := by
  have hx : x = ∑ a, x a • EuclideanSpace.single a (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr x]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, quad, dotProduct, mulVec, gramOf_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_comm]
  ring

omit [DecidableEq ι] in
theorem dotProduct_self_eq_norm_sq (x : EuclideanSpace ℝ ι) :
    (fun i => x i) ⬝ᵥ (fun i => x i) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  simp [sq]

/-- The Gram matrix of a contraction satisfies `0 ⪯ M ⪯ I`. -/
theorem isContr_gramOf {Q : EuclideanSpace ℝ ι →L[ℝ] K} (hQ : ‖Q‖ ≤ 1) : IsContr (gramOf Q) := by
  have hsymm : (gramOf Q).IsHermitian := by
    ext a b
    simp [gramOf_apply, real_inner_comm]
  have hq : ∀ x : ι → ℝ, x ⬝ᵥ gramOf Q *ᵥ x = ‖Q (WithLp.toLp 2 x)‖ ^ 2 := fun x => by
    rw [norm_sq_eq_quad_gramOf]
    rfl
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x => ?_,
    PosSemidef.of_dotProduct_mulVec_nonneg (by
      rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hsymm.eq]) fun x => ?_⟩
  · rw [star_trivial, hq]
    positivity
  · rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, hq]
    have h1 : x ⬝ᵥ x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ ^ 2 := by
      rw [← dotProduct_self_eq_norm_sq]
    have h2 : ‖Q (WithLp.toLp 2 x)‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ :=
      (Q.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hQ)
    rw [h1, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2

end Gram

/-- The dimension of the span is the same in `EuclideanSpace ℝ ι` and in `ι → ℝ`. -/
theorem finrank_span_range_coe {Y ι : Type*} [Fintype ι] (u : Y → EuclideanSpace ℝ ι) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun y i => u y i)) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range u)) := by
  have h : (Set.range fun y i => u y i) =
      ((WithLp.linearEquiv 2 ℝ (ι → ℝ)) : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℝ)) '' Set.range u := by
    rw [← Set.range_comp]
    rfl
  rw [h, Submodule.span_image, LinearEquiv.finrank_map_eq]

/-- `κ₀ ≤ k^{1/4}` for `k ≥ (max κ₀ 1)⁴`. -/
theorem le_rpow_quarter {κ₀ k : ℝ} (hk : max κ₀ 1 ^ 4 ≤ k) : κ₀ ≤ k ^ (1 / 4 : ℝ) := by
  have h0 : (0 : ℝ) ≤ max κ₀ 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (max κ₀ 1 ^ 4) ^ (1 / 4 : ℝ) = max κ₀ 1 := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast h0 (by norm_num)
  calc κ₀ ≤ max κ₀ 1 := le_max_left _ _
    _ = (max κ₀ 1 ^ 4) ^ (1 / 4 : ℝ) := h1.symm
    _ ≤ k ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hk (by norm_num)

/-- **Lemma 4.1 from its parts.** `EntropyRestriction`, `MgfOfRegular` (§5.1),
`LowRankProjection` (§5.2) and `CoreFalse` (§§5.3–5.5) give `TwoSamples`, with the threshold
`k₀ = max k₁ (max κ₀ 1)⁴` from the thresholds `k₁` of §5.2 and `κ₀` of §§5.3–5.5. -/
theorem twoSamples_of_pins (hA : EntropyRestriction) (hB : MgfOfRegular)
    (hC : LowRankProjection) (hD : CoreFalse) : TwoSamples := by
  obtain ⟨k₁, hk₁⟩ := hC
  obtain ⟨κ₀, hκ₀⟩ := hD
  refine ⟨max k₁ (max κ₀ 1 ^ 4), fun k hk Y _ ν ι _ u hu => ?_⟩
  classical
  intro d₀ hlog
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ max κ₀ 1 ^ 4 := one_le_pow₀ (le_max_right _ _)
    exact this.trans ((le_max_right _ _).trans hk)
  have hk0 : 0 < k := lt_of_lt_of_le one_pos hk1
  set u' : Y → ι → ℝ := fun y i => u y i with hu'def
  have hu' : ∀ y, u' y ⬝ᵥ u' y ≤ 1 := fun y => by
    rw [hu'def, dotProduct_self_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (hu y)
  have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range u')) = d₀ := finrank_span_range_coe u
  obtain ⟨S, hS, hmass, hreg⟩ := hA Y ν ι u' hu' k hk0
  refine ⟨S, hS, by rwa [hd] at hmass, fun K _ _ Q hQ hprem => ?_⟩
  by_contra hcon
  push Not at hcon
  have htens : ∀ y y', ‖Q (tens (u y) (u y'))‖ ^ 2 = quad (gramOf Q) (tv (u' y) (u' y')) :=
    fun y y' => norm_sq_eq_quad_gramOf Q _
  simp only [htens] at hprem hcon
  have hmgf := hB Y (ν.cond S hS) ι u' hu' k hk0 hreg
  have hlog' : Real.log (2 + 2 * (Module.finrank ℝ (Submodule.span ℝ (Set.range u')) : ℝ)) ≤
      1e-8 * Real.log k ^ 2 := by
    rw [hd]
    exact hlog
  obtain ⟨core⟩ := hk₁ k ((le_max_left _ _).trans hk) Y (ν.cond S hS) ι u' hu' hlog' hmgf
    (gramOf Q) (isContr_gramOf hQ) hprem hcon
  refine hκ₀ (k ^ (1 / 4 : ℝ)) (le_rpow_quarter ((le_max_right _ _).trans hk)) _
    (le_add_of_nonneg_right (by positivity)) ?_ core
  rw [Real.log_rpow hk0]
  calc Real.log (2 + 2 * (Module.finrank ℝ (Submodule.span ℝ (Set.range u')) : ℝ))
      ≤ 1e-8 * Real.log k ^ 2 := hlog'
    _ = 1.6e-7 * (1 / 4 * Real.log k) ^ 2 := by ring

/-- **Lemma 4.1 from §5.2 and §§5.3–5.5.** With §5.1 proved, `LowRankProjection` (§5.2) and
`CoreFalse` (§§5.3–5.5) give `TwoSamples`. -/
theorem twoSamples_of_core (hC : LowRankProjection) (hD : CoreFalse) : TwoSamples :=
  twoSamples_of_pins entropyRestriction mgfOfRegular hC hD

/-- **Lemma 4.1 from its parts.** `LowRankProjection` (§5.2), `SymmBound` (§5.3),
`TailBound` (§5.4) and `Comparison` (§5.5) give `TwoSamples`. All four are proved;
`twoSamples` in `Bounds/SubpolyRank/TwoSamples.lean` applies this theorem to them. -/
theorem twoSamples_of_parts (hC : LowRankProjection) (h3 : SymmBound) (h4 : TailBound)
    (h5 : Comparison) : TwoSamples :=
  twoSamples_of_core hC (coreFalse_of_parts h3 h4 h5)

end CommunicationComplexity.SubpolyRank.Samples
