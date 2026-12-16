import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins
import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialPersistent
import CommunicationComplexity.Bounds.SubpolyRank.Heat.ErrorNorm

/-!
# The test of (iv) as a bilinear contraction

The test of hypothesis (iv) of Proposition 3.1 (Luo, §3, (iv); used in §4.6, lines 796–808 of the
source) is `Q_{a,b} = L_{a,b}(U_a ⊗ U_b)` applied to the first `a` slots of `Z_s` and the first `b`
slots of `Z_l`, the other slots carried along (`Heat.testT`). This file shows that it is a
bilinear contraction:

* `testFun K W`: the test as a function of a tensor `W` on the two slot sets, for any linear map
  `K` (for a factorization, `K = L_{a,b} (U_a ⊗ U_b)`, `testK`); `testLin K` is the same map as a
  continuous linear map, and `norm_testLin_le`: `‖testLin K‖ ≤ ‖K‖`;
* `testT_eq_testLin`: `testT F Zs Zl = testLin (testK F) (Zs ⊗ Zl)` (`tens2`), with
  `norm_testK_le`: `‖testK F‖ ≤ 1` (from `‖L_{a,b}‖, ‖U_a‖, ‖U_b‖ ≤ 1`);
* `norm_testT_le`: `‖testT F Zs Zl‖ ≤ ‖Zs‖ ‖Zl‖`, and the bilinearity `testT_sub_left`,
  `testT_sub_right`, `testT_smul`;
* `kronCLM F G`: `F ⊗ G` as a continuous linear map, `norm_kronCLM_le`: `‖F ⊗ G‖ ≤ ‖F‖ ‖G‖`, and
  `kron_tens2`: `(F ⊗ G)(x ⊗ y) = F x ⊗ G y`.

Nothing here uses the hypotheses of Proposition 3.1 beyond the norm fields of `Heat.Factor`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Grid

open Heat Finset
open scoped InnerProductSpace

/-! ### Tensors of two vectors -/

section Tens

variable {α β : Type*} [Fintype α] [Fintype β]

/-- `x ⊗ y ∈ ℝ^{α × β}`. -/
noncomputable def tens2 (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β) :
    EuclideanSpace ℝ (α × β) :=
  WithLp.toLp 2 fun q => x q.1 * y q.2

omit [Fintype α] [Fintype β] in
theorem tens2_apply (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β) (q : α × β) :
    tens2 x y q = x q.1 * y q.2 := rfl

theorem norm_tens2 (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β) :
    ‖tens2 x y‖ = ‖x‖ * ‖y‖ := by
  have h : ‖tens2 x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [tens2_apply, mul_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- The tensor square of Lemma 4.1 is `tens2` on equal index types. -/
theorem tens_eq_tens2 {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) : tens u v = tens2 u v :=
  rfl

end Tens

/-! ### Kronecker products of maps -/

section Kron

variable {α β γ δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] [DecidableEq γ]
  [Fintype δ]

/-- `F ⊗ G` as a continuous linear map. -/
noncomputable def kronCLM (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) :
    EuclideanSpace ℝ (α × γ) →L[ℝ] EuclideanSpace ℝ (β × δ) :=
  LinearMap.toContinuousLinearMap (ErrorEst.kronL F G)

theorem kronCLM_apply (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) (y : EuclideanSpace ℝ (α × γ)) :
    kronCLM F G y = kron F G y := rfl

/-- `‖(F ⊗ G) y‖ ≤ ‖F‖ ‖G‖ ‖y‖`. -/
theorem norm_kron_le (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) (y : EuclideanSpace ℝ (α × γ)) :
    ‖kron F G y‖ ≤ ‖F‖ * ‖G‖ * ‖y‖ := by
  have h2 : ∑ c, ‖F (ErrorEst.col c y)‖ ^ 2 ≤ ‖F‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [ErrorEst.norm_sq_prod' y, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm _) 2
  have h3 : ‖kron F G y‖ ^ 2 ≤ (‖F‖ * ‖G‖ * ‖y‖) ^ 2 :=
    calc ‖kron F G y‖ ^ 2 ≤ ‖G‖ ^ 2 * ∑ c, ‖F (ErrorEst.col c y)‖ ^ 2 :=
          ErrorEst.norm_kron_sq_le_left F G y
      _ ≤ ‖G‖ ^ 2 * (‖F‖ ^ 2 * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (‖F‖ * ‖G‖ * ‖y‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

/-- `‖F ⊗ G‖ ≤ ‖F‖ ‖G‖`. -/
theorem norm_kronCLM_le (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) : ‖kronCLM F G‖ ≤ ‖F‖ * ‖G‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => norm_kron_le F G y

/-- `(F ⊗ G)(x ⊗ y) = F x ⊗ G y`. -/
theorem kron_tens2 (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) (x : EuclideanSpace ℝ α)
    (y : EuclideanSpace ℝ γ) : kron F G (tens2 x y) = tens2 (F x) (G y) := by
  ext q
  rw [ErrorEst.kron_apply, tens2_apply, ErrorEst.clm_apply_eq_sum F x q.1,
    ErrorEst.clm_apply_eq_sum G y q.2, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [tens2_apply]
  ring

end Kron

/-! ### The test as a linear map of a tensor -/

section Test

variable {n : ℕ} {ν : Type*} [Fintype ν] {a b s' l' : ℕ}

/-- The test as a function of a tensor `W` on the two slot sets `[a + s']`, `[b + l']`: the map
`K` on the first `a` and `b` slots, the other `s'` and `l'` slots carried along. -/
noncomputable def testFun
    (K : EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n)) →L[ℝ] EuclideanSpace ℝ ν)
    (W : EuclideanSpace ℝ ((Fin (a + s') → Fin n) × (Fin (b + l') → Fin n))) :
    EuclideanSpace ℝ (ν × ((Fin s' → Fin n) × (Fin l' → Fin n))) :=
  WithLp.toLp 2 fun q => ∑ p : (Fin a → Fin n) × (Fin b → Fin n),
    K (EuclideanSpace.single p 1) q.1 * W (Fin.append p.1 q.2.1, Fin.append p.2 q.2.2)

omit [Fintype ν] in
theorem testFun_apply
    (K : EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n)) →L[ℝ] EuclideanSpace ℝ ν)
    (W : EuclideanSpace ℝ ((Fin (a + s') → Fin n) × (Fin (b + l') → Fin n)))
    (q : ν × ((Fin s' → Fin n) × (Fin l' → Fin n))) :
    testFun K W q = ∑ p : (Fin a → Fin n) × (Fin b → Fin n),
      K (EuclideanSpace.single p 1) q.1 * W (Fin.append p.1 q.2.1, Fin.append p.2 q.2.2) :=
  rfl

/-- The slice of `W` with the carried slots fixed to `r`. -/
noncomputable def sliceW (r : (Fin s' → Fin n) × (Fin l' → Fin n))
    (W : EuclideanSpace ℝ ((Fin (a + s') → Fin n) × (Fin (b + l') → Fin n))) :
    EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n)) :=
  WithLp.toLp 2 fun p => W (Fin.append p.1 r.1, Fin.append p.2 r.2)

/-- The test at `(c, r)` is `K` applied to the slice at `r`, read at `c`. -/
theorem testFun_eq
    (K : EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n)) →L[ℝ] EuclideanSpace ℝ ν)
    (W : EuclideanSpace ℝ ((Fin (a + s') → Fin n) × (Fin (b + l') → Fin n)))
    (q : ν × ((Fin s' → Fin n) × (Fin l' → Fin n))) :
    testFun K W q = K (sliceW q.2 W) q.1 := by
  rw [testFun_apply, Initial.apply_eq_sum_ent K]
  rfl

/-- The slices partition the entries of `W`: `∑_r ‖W_r‖² = ‖W‖²`. -/
theorem sum_norm_sq_sliceW
    (W : EuclideanSpace ℝ ((Fin (a + s') → Fin n) × (Fin (b + l') → Fin n))) :
    ∑ r : (Fin s' → Fin n) × (Fin l' → Fin n), ‖(sliceW r W :
      EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n)))‖ ^ 2 = ‖W‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, sliceW]
  -- `(r, p) ↦ (p.1 ++ r.1, p.2 ++ r.2)` is a bijection onto the entries of `W`
  let e : ((Fin s' → Fin n) × (Fin l' → Fin n)) × ((Fin a → Fin n) × (Fin b → Fin n)) ≃
      (Fin (a + s') → Fin n) × (Fin (b + l') → Fin n) :=
    (Equiv.prodComm _ _).trans ((Equiv.prodProdProdComm _ _ _ _).trans
      ((Fin.appendEquiv a s').prodCongr (Fin.appendEquiv b l')))
  rw [← Fintype.sum_prod_type', ← e.sum_comp]
  rfl

/-- `‖testFun K W‖ ≤ ‖K‖ ‖W‖`. -/
theorem norm_testFun_le
    (K : EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n)) →L[ℝ] EuclideanSpace ℝ ν)
    (W : EuclideanSpace ℝ ((Fin (a + s') → Fin n) × (Fin (b + l') → Fin n))) :
    ‖testFun K W‖ ≤ ‖K‖ * ‖W‖ := by
  have h : ‖testFun K W‖ ^ 2 ≤ (‖K‖ * ‖W‖) ^ 2 := by
    rw [ErrorEst.norm_sq_prod' (testFun K W), mul_pow, ← sum_norm_sq_sliceW W, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hr : (WithLp.toLp 2 fun c => testFun K W (c, r) : EuclideanSpace ℝ ν) =
        K (sliceW r W) := by
      ext c
      exact testFun_eq K W (c, r)
    rw [hr, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (K.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- The test as a continuous linear map of the tensor. -/
noncomputable def testLin
    (K : EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n)) →L[ℝ] EuclideanSpace ℝ ν) :
    EuclideanSpace ℝ ((Fin (a + s') → Fin n) × (Fin (b + l') → Fin n)) →L[ℝ]
      EuclideanSpace ℝ (ν × ((Fin s' → Fin n) × (Fin l' → Fin n))) :=
  LinearMap.toContinuousLinearMap
    { toFun := testFun K
      map_add' := fun W W' => by
        ext q
        simp only [testFun_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c W => by
        ext q
        simp only [testFun_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring }

theorem testLin_apply
    (K : EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n)) →L[ℝ] EuclideanSpace ℝ ν)
    (W : EuclideanSpace ℝ ((Fin (a + s') → Fin n) × (Fin (b + l') → Fin n))) :
    testLin K W = testFun K W := rfl

/-- `‖testLin K‖ ≤ ‖K‖`. -/
theorem norm_testLin_le
    (K : EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n)) →L[ℝ] EuclideanSpace ℝ ν) :
    ‖(testLin K : EuclideanSpace ℝ ((Fin (a + s') → Fin n) × (Fin (b + l') → Fin n)) →L[ℝ]
      EuclideanSpace ℝ (ν × ((Fin s' → Fin n) × (Fin l' → Fin n))))‖ ≤ ‖K‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun W => norm_testFun_le K W

end Test

/-! ### The test of a factorization -/

section Factor

variable {n : ℕ} {μ : ℕ → Type} [∀ u, Fintype (μ u)] {Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u}
  {a b : ℕ}

/-- `K = L_{a,b} (U_a ⊗ U_b)` for a factorization. -/
noncomputable def testK (F : Factor μ Φ a b) :
    EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n)) →L[ℝ] Cod n (μ (a + b)) (a + b) :=
  F.Lab ∘L kronCLM F.U₁ F.U₂

/-- `‖L_{a,b} (U_a ⊗ U_b)‖ ≤ 1`. -/
theorem norm_testK_le (F : Factor μ Φ a b) : ‖testK F‖ ≤ 1 :=
  calc ‖testK F‖ ≤ ‖F.Lab‖ * ‖kronCLM F.U₁ F.U₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (1 * 1) := by
        gcongr
        · exact F.norm_Lab
        · exact (norm_kronCLM_le _ _).trans
            (mul_le_mul F.norm_U₁ F.norm_U₂ (norm_nonneg _) zero_le_one)
    _ = 1 := by ring

/-- The test of (iv) is `testLin (testK F)` on `Zs ⊗ Zl`. -/
theorem testT_eq_testLin (F : Factor μ Φ a b) {s' l' : ℕ} (Zs : VT n (a + s'))
    (Zl : VT n (b + l')) : testT F Zs Zl = testLin (testK F) (tens2 Zs Zl) := by
  ext q
  rw [testLin_apply, testFun_apply]
  simp only [testT, PiLp.toLp_apply, tens2_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc]
  rfl

/-- **The test is a bilinear contraction**: `‖testT F Zs Zl‖ ≤ ‖Zs‖ ‖Zl‖`. -/
theorem norm_testT_le (F : Factor μ Φ a b) {s' l' : ℕ} (Zs : VT n (a + s'))
    (Zl : VT n (b + l')) : ‖testT F Zs Zl‖ ≤ ‖Zs‖ * ‖Zl‖ := by
  rw [testT_eq_testLin, testLin_apply]
  calc ‖testFun (testK F) (tens2 Zs Zl)‖ ≤ ‖testK F‖ * ‖tens2 Zs Zl‖ := norm_testFun_le _ _
    _ ≤ 1 * ‖tens2 Zs Zl‖ := mul_le_mul_of_nonneg_right (norm_testK_le F) (norm_nonneg _)
    _ = ‖Zs‖ * ‖Zl‖ := by rw [one_mul, norm_tens2]

theorem testT_sub_left (F : Factor μ Φ a b) {s' l' : ℕ} (Zs Zs' : VT n (a + s'))
    (Zl : VT n (b + l')) : testT F (Zs - Zs') Zl = testT F Zs Zl - testT F Zs' Zl := by
  ext q
  simp only [testT, PiLp.toLp_apply, PiLp.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem testT_sub_right (F : Factor μ Φ a b) {s' l' : ℕ} (Zs : VT n (a + s'))
    (Zl Zl' : VT n (b + l')) : testT F Zs (Zl - Zl') = testT F Zs Zl - testT F Zs Zl' := by
  ext q
  simp only [testT, PiLp.toLp_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem testT_smul (F : Factor μ Φ a b) {s' l' : ℕ} (c d : ℝ) (Zs : VT n (a + s'))
    (Zl : VT n (b + l')) : testT F (c • Zs) (d • Zl) = (c * d) • testT F Zs Zl := by
  ext q
  simp only [testT, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

end Factor

end CommunicationComplexity.SubpolyRank.Construct.Grid
