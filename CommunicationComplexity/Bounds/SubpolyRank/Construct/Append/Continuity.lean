import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.HeatGram

/-!
# Continuity of the map of the fixed point (`FixedPointCont`)

For `ρ > 0` the map `Geom.Ψ` is continuous (§4.4, lines 689–690; milestone-0 report F6): the
appended coordinates are linear in the arrays, the moment evaluations polynomial in the points,
`L ↦ L (L^*L + y)^{-1} L^*` is continuous for `y > 0` since `L^*L + y ≥ y` is a unit and
`Ring.inverse` is continuous at units, and `exp`, `heatOpG`, `colMap`, `onFirst` are continuous.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open Heat Heat.Initial CubeRootRank
open scoped InnerProductSpace

universe u

/-- `L^*L + s` is a unit for `s > 0`. -/
theorem isUnit_gram_add {α β : Type*} [Fintype α] [Fintype β]
    (L : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) {s : ℝ} (hs : 0 < s) :
    IsUnit (ContinuousLinearMap.adjoint L ∘L L +
      s • (1 : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)) := by
  set A := ContinuousLinearMap.adjoint L ∘L L +
    s • (1 : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α) with hA
  have hinner : ∀ v, ⟪A v, v⟫_ℝ = ‖L v‖ ^ 2 + s * ‖v‖ ^ 2 := by
    intro v
    show ⟪ContinuousLinearMap.adjoint L (L v) + s • v, v⟫_ℝ = _
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hinj : Function.Injective A := by
    intro v w hvw
    have h := hinner (v - w)
    rw [map_sub, hvw, sub_self, inner_zero_left] at h
    have h1 : ‖v - w‖ ^ 2 = 0 := by
      have := sq_nonneg ‖L (v - w)‖
      have := sq_nonneg ‖v - w‖
      nlinarith
    have : v - w = 0 := by simpa using h1
    exact sub_eq_zero.mp this
  have hu : IsUnit (A : Module.End ℝ (EuclideanSpace ℝ α)) :=
    (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr hinj)
  exact hu.map (Module.End.toContinuousLinearMap (EuclideanSpace ℝ α))

/-- The ridge projection is continuous in `L` for `s > 0`. -/
theorem continuous_ridgeP {α β : Type*} [Fintype α] [Fintype β] {s : ℝ} (hs : 0 < s) :
    Continuous fun L : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β => ridgeP L s := by
  have hadj : Continuous fun L : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β =>
      ContinuousLinearMap.adjoint L :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ α)
      (F := EuclideanSpace ℝ β)).continuous
  have hA : Continuous fun L : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β =>
      ContinuousLinearMap.adjoint L ∘L L +
        s • (1 : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α) :=
    (hadj.clm_comp continuous_id).add continuous_const
  have hinv : Continuous fun L : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β =>
      Ring.inverse (ContinuousLinearMap.adjoint L ∘L L +
        s • (1 : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)) := by
    refine continuous_iff_continuousAt.mpr fun L => ?_
    have hu := isUnit_gram_add L hs
    have h := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at h
    exact ContinuousAt.comp (f := fun L : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β =>
      ContinuousLinearMap.adjoint L ∘L L +
        s • (1 : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)) h hA.continuousAt
  exact continuous_id.clm_comp (hinv.clm_comp hadj)

theorem continuous_onFirst {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] {a s' : ℕ} :
    Continuous fun F : TPow ι a →L[ℝ] EuclideanSpace ℝ β =>
      (onFirst F : TPow ι (a + s') →L[ℝ] _) := by
  refine continuous_clm fun q κ => ?_
  show Continuous fun F : TPow ι a →L[ℝ] EuclideanSpace ℝ β =>
    F (WithLp.toLp 2 fun w : Fin a → ι =>
      (EuclideanSpace.single κ (1 : ℝ) : TPow ι (a + s')) (Fin.append w q.2)) q.1
  exact continuous_euc_apply (continuous_eval_const _) q.1

variable {X : Type u} [Fintype X] {τ : Type} [Fintype τ] [DecidableEq τ]

namespace Geom

variable (𝔤 : Geom X τ)

omit [Fintype X] in
theorem continuous_appQ_entry (i : X) (e : Fin (pemax 𝔤.E)) (κ : AKey 𝔤.E) (j : 𝔤.AI e κ) :
    Continuous fun u : 𝔤.USp => u.2 i e κ j :=
  continuous_euc_apply ((continuous_apply κ).comp ((continuous_apply e).comp
    ((continuous_apply i).comp continuous_snd))) j

omit [Fintype X] in
theorem continuous_pts : Continuous fun u : 𝔤.USp => 𝔤.pts u := by
  refine continuous_pi fun i => continuous_const.add ?_
  refine continuous_euc fun v => ?_
  show Continuous fun u : 𝔤.USp => ∑ d : NIdx 𝔤.gr 𝔤.base 𝔤.E 𝔤.G 𝔤.r 𝔤.loc,
    if 𝔤.nm d = v then 𝔤.α * u.2 i d.1 d.2.1 d.2.2 else 0
  refine continuous_finsetSum _ fun d _ => ?_
  by_cases h : 𝔤.nm d = v
  · simp only [h, ite_true]
    exact continuous_const.mul (𝔤.continuous_appQ_entry i d.1 d.2.1 d.2.2)
  · simp only [h, ite_false]
    exact continuous_const

theorem continuous_Lm (x : X) (i f : ℕ) : Continuous fun u : 𝔤.USp => 𝔤.Lm u x i f := by
  classical
  unfold Lm evMat
  refine continuous_matCLM.comp (continuous_pi fun ν => continuous_pi fun j => ?_)
  simp only [Matrix.of_apply]
  have hz : Continuous fun u : 𝔤.USp => stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x j := by
    unfold stageZ
    exact ((((continuous_apply j).comp 𝔤.continuous_pts).sub
      ((continuous_apply x).comp 𝔤.continuous_pts))).const_smul (Real.sqrt 𝔤.h / 𝔤.tj)
  exact continuous_euc_apply ((continuous_momEvalV _ _ _ _).comp hz) ν

theorem continuous_Pr {ρ : ℝ} (hρ : 0 < ρ) (x : X) (i f : ℕ) :
    Continuous fun u : 𝔤.USp => 𝔤.Pr ρ u x i f :=
  (continuous_ridgeP (pow_pos hρ _)).comp (𝔤.continuous_Lm x i f)

theorem continuous_Qr {ρ : ℝ} (hρ : 0 < ρ) (x : X) (i : ℕ) :
    Continuous fun u : 𝔤.USp => 𝔤.Qr ρ u x i :=
  continuous_const.sub ((continuous_ridgeP (pow_pos (pow_pos hρ _) 2)).comp
    (𝔤.continuous_Lm x i (peu 𝔤.E i)))

end Geom

/-- **`FixedPointCont` holds.** -/
theorem fixedPointCont : FixedPointCont.{u} := by
  intro X _ τ _ _ 𝔤 cv ρ hρ
  refine Continuous.prodMk (continuous_pi fun x => continuous_pi fun κ => ?_)
    (continuous_pi fun x => continuous_pi fun e => continuous_pi fun κ => ?_)
  · exact 𝔤.continuous_heat heatGram
      (continuous_pi fun i => 𝔤.continuous_Qr hρ x i) κ.time _ (cv x κ)
  · have hF : Continuous fun u : 𝔤.USp =>
        tensIdL (𝔤.Pr ρ u x κ.ka e) ∘L 𝔤.ana (𝔤.loc e) κ.ka :=
      (Geom.continuous_tensIdL.comp (𝔤.continuous_Pr hρ x κ.ka e)).clm_comp continuous_const
    exact (continuous_colMap.comp (continuous_onFirst.comp hF)).clm_apply
      ((continuous_apply κ).comp ((continuous_apply x).comp continuous_fst))

end CommunicationComplexity.SubpolyRank.Construct.Append
