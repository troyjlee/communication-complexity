import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Linear

/-!
# The algebra of the test (`TestAlgebra`)

(a) A map composed after `L_{a,b}` acts on the first factor of `testRaw`: the test is a sum of
`L_{a,b}`-images weighted by products of entries. (b) `testRaw` is linear in each tensor; applying
the covariance identities of the two factors one at a time turns the sum over the columns of the
factors into the mean over two independent columns (§4.5, lines 789–792).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open Heat CubeRootRank
open scoped InnerProductSpace

universe v

namespace Test

variable {n a b s' l' : ℕ} {ι₁ ι₂ ν : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂] [Fintype ν] (U₁ : VT n a →L[ℝ] EuclideanSpace ℝ ι₁)
  (U₂ : VT n b →L[ℝ] EuclideanSpace ℝ ι₂)
  (Lab : EuclideanSpace ℝ (ι₁ × ι₂) →L[ℝ] EuclideanSpace ℝ ν)

/-- `testRaw` as a linear map in its first tensor. -/
noncomputable def left (Zl : VT n (b + l')) :
    VT n (a + s') →L[ℝ] EuclideanSpace ℝ (ν × ((Fin s' → Fin n) × (Fin l' → Fin n))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Zs => testRaw U₁ U₂ Lab Zs Zl
      map_add' := fun Zs Zs' => by
        ext q
        simp only [testRaw, PiLp.add_apply, PiLp.toLp_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      map_smul' := fun t Zs => by
        ext q
        simp only [testRaw, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring }

/-- `testRaw` as a linear map in its second tensor. -/
noncomputable def right (Zs : VT n (a + s')) :
    VT n (b + l') →L[ℝ] EuclideanSpace ℝ (ν × ((Fin s' → Fin n) × (Fin l' → Fin n))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Zl => testRaw U₁ U₂ Lab Zs Zl
      map_add' := fun Zl Zl' => by
        ext q
        simp only [testRaw, PiLp.add_apply, PiLp.toLp_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      map_smul' := fun t Zl => by
        ext q
        simp only [testRaw, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring }

theorem left_apply (Zs : VT n (a + s')) (Zl : VT n (b + l')) :
    left U₁ U₂ Lab Zl Zs = testRaw U₁ U₂ Lab Zs Zl := rfl

theorem right_apply (Zs : VT n (a + s')) (Zl : VT n (b + l')) :
    right U₁ U₂ Lab Zs Zl = testRaw U₁ U₂ Lab Zs Zl := rfl

end Test

/-- **`TestAlgebra` holds.** -/
theorem testAlgebra : TestAlgebra.{v} := by
  refine ⟨?_, ?_⟩
  · intro n a b s' l' ι₁ ι₂ ν ν' _ _ _ _ _ _ U₁ U₂ Lab F Zs Zl
    ext q
    have hvec : col (testRaw U₁ U₂ Lab Zs Zl) q.2 =
        ∑ p : (Fin a → Fin n) × (Fin b → Fin n),
          (Zs (Fin.append p.1 q.2.1) * Zl (Fin.append p.2 q.2.2)) •
            Lab (kron U₁ U₂ (EuclideanSpace.single p 1)) := by
      ext c
      simp only [col_apply, testRaw, WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [colMap_apply, PiLp.toLp_apply, hvec, map_sum]
    simp only [testRaw, PiLp.toLp_apply, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  · intro Y _ π n a b s' l' r₁ r₂ ι₁ ι₂ ν _ _ _ _ _ U₁ U₂ Lab v₁ v₂ c₁ c₂ hc₁ hc₂
    calc ∑ q₁, ∑ q₂, ‖testRaw U₁ U₂ Lab (col c₁ q₁) (col c₂ q₂)‖ ^ 2
        = ∑ q₂, ∑ q₁, ‖Test.left U₁ U₂ Lab (col c₂ q₂) (col c₁ q₁)‖ ^ 2 := by
          rw [Finset.sum_comm]; rfl
      _ = ∑ q₂, ∑ y, π.prob y * ‖Test.left U₁ U₂ Lab (col c₂ q₂) (v₁ y)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          exact hc₁ _ (Test.left U₁ U₂ Lab (col c₂ q₂))
      _ = ∑ y, π.prob y * ∑ q₂, ‖Test.right U₁ U₂ Lab (v₁ y) (col c₂ q₂)‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          rfl
      _ = ∑ y, π.prob y * ∑ y', π.prob y' * ‖Test.right U₁ U₂ Lab (v₁ y) (v₂ y')‖ ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hc₂ _ (Test.right U₁ U₂ Lab (v₁ y))]
      _ = _ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Test.right_apply]
          ring

end CommunicationComplexity.SubpolyRank.Construct.Append
