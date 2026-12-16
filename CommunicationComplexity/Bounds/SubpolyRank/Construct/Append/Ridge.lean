import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Continuity

/-!
# The ridge relations at fixed `ρ` (`FiniteRel`)

For `L : ℝ^α → ℝ^β`, `s > 0` and `c = (L^*L + s)^{-1} L^* z` (so `P(s) z = L c`):
`⟨(I - P) z, z⟩ = ‖z - L c‖² + s ‖c‖² = min_v (‖z - L v‖² + s ‖v‖²)`. This gives the norm
bounds, `‖(I - P) z‖² ≤ ⟨(I - P) z, z⟩ ≤ ‖z‖²`, `⟨(I - P) L v, L v⟩ ≤ s ‖v‖²`, the symmetry of
`P`, and `P z = 0` when `L^* z = 0`. Restricting the rows of `L` and lowering `s` can only lower
the minimum: the domination of §4.3 (lines 641–649; milestone-0 report F10, F41).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open Heat Heat.Initial CubeRootRank
open scoped InnerProductSpace

universe u

namespace Ridge

variable {α β : Type*} [Fintype α] [Fintype β]
  (L : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) {s : ℝ}

/-- `L^*L + s`. -/
noncomputable def gram (s : ℝ) : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α :=
  ContinuousLinearMap.adjoint L ∘L L + s • (1 : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)

/-- The minimizer `c = (L^*L + s)^{-1} L^* z`. -/
noncomputable def cf (s : ℝ) (z : EuclideanSpace ℝ β) : EuclideanSpace ℝ α :=
  Ring.inverse (gram L s) (ContinuousLinearMap.adjoint L z)

theorem ridgeP_apply (z : EuclideanSpace ℝ β) : ridgeP L s z = L (cf L s z) := rfl

theorem inner_gram (v w : EuclideanSpace ℝ α) :
    ⟪gram L s v, w⟫_ℝ = ⟪L v, L w⟫_ℝ + s * ⟪v, w⟫_ℝ := by
  show ⟪ContinuousLinearMap.adjoint L (L v) + s • v, w⟫_ℝ = _
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]

theorem gram_cf (hs : 0 < s) (z : EuclideanSpace ℝ β) :
    gram L s (cf L s z) = ContinuousLinearMap.adjoint L z := by
  have h := Ring.mul_inverse_cancel (gram L s) (isUnit_gram_add L hs)
  exact congrArg (fun F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α =>
    F (ContinuousLinearMap.adjoint L z)) h

/-- `⟨L c, L w⟩ + s ⟨c, w⟩ = ⟨z, L w⟩`. -/
theorem key (hs : 0 < s) (z : EuclideanSpace ℝ β) (w : EuclideanSpace ℝ α) :
    ⟪L (cf L s z), L w⟫_ℝ + s * ⟪cf L s z, w⟫_ℝ = ⟪z, L w⟫_ℝ := by
  rw [← inner_gram, gram_cf L hs, ContinuousLinearMap.adjoint_inner_left]

theorem inner_one_sub (z : EuclideanSpace ℝ β) :
    ⟪(1 - ridgeP L s) z, z⟫_ℝ = ‖z‖ ^ 2 - ⟪L (cf L s z), z⟫_ℝ := by
  show ⟪z - ridgeP L s z, z⟫_ℝ = _
  rw [inner_sub_left, real_inner_self_eq_norm_sq, ridgeP_apply]

theorem inner_one_sub_eq (hs : 0 < s) (z : EuclideanSpace ℝ β) :
    ⟪(1 - ridgeP L s) z, z⟫_ℝ = ‖z - L (cf L s z)‖ ^ 2 + s * ‖cf L s z‖ ^ 2 := by
  have hk := key L hs z (cf L s z)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hk
  rw [inner_one_sub, norm_sub_sq_real, real_inner_comm]
  linarith

/-- The variational characterization. -/
theorem inner_one_sub_le (hs : 0 < s) (z : EuclideanSpace ℝ β) (v : EuclideanSpace ℝ α) :
    ⟪(1 - ridgeP L s) z, z⟫_ℝ ≤ ‖z - L v‖ ^ 2 + s * ‖v‖ ^ 2 := by
  have hkc := key L hs z (cf L s z)
  have hkv := key L hs z v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hkc
  have h2 := norm_sub_sq_real v (cf L s z)
  have h3 := norm_sub_sq_real (L v) (L (cf L s z))
  have h4 := sq_nonneg ‖L v - L (cf L s z)‖
  rw [real_inner_comm (L (cf L s z)) (L v)] at h3
  rw [real_inner_comm (cf L s z) v] at h2
  have h5 : 0 ≤ s * ‖v‖ ^ 2 - 2 * (s * ⟪cf L s z, v⟫_ℝ) + s * ‖cf L s z‖ ^ 2 := by
    have := mul_nonneg hs.le (sq_nonneg ‖v - cf L s z‖)
    rw [h2] at this
    linarith
  rw [inner_one_sub, norm_sub_sq_real z (L v), real_inner_comm z (L (cf L s z))]
  linarith

theorem norm_one_sub_sq_le (hs : 0 < s) (z : EuclideanSpace ℝ β) :
    ‖(1 - ridgeP L s) z‖ ^ 2 ≤ ⟪(1 - ridgeP L s) z, z⟫_ℝ := by
  rw [inner_one_sub_eq L hs]
  show ‖z - L (cf L s z)‖ ^ 2 ≤ _
  have := mul_nonneg hs.le (sq_nonneg ‖cf L s z‖)
  linarith

theorem inner_one_sub_le_norm (hs : 0 < s) (z : EuclideanSpace ℝ β) :
    ⟪(1 - ridgeP L s) z, z⟫_ℝ ≤ ‖z‖ ^ 2 := by
  have h := inner_one_sub_le L hs z 0
  simpa using h

theorem norm_ridgeP_le (hs : 0 < s) : ‖ridgeP L s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul, ridgeP_apply]
  have hk := key L hs z (cf L s z)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hk
  have h1 := real_inner_le_norm z (L (cf L s z))
  have h2 := mul_nonneg hs.le (sq_nonneg ‖cf L s z‖)
  have h3 := norm_nonneg (L (cf L s z))
  have h4 := norm_nonneg z
  nlinarith

theorem norm_one_sub_ridgeP_le (hs : 0 < s) : ‖1 - ridgeP L s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  have h := (norm_one_sub_sq_le L hs z).trans (inner_one_sub_le_norm L hs z)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem ridgeP_symm (hs : 0 < s) (z z' : EuclideanSpace ℝ β) :
    ⟪ridgeP L s z, z'⟫_ℝ = ⟪z, ridgeP L s z'⟫_ℝ := by
  have h : ∀ z z', ⟪ridgeP L s z, z'⟫_ℝ =
      ⟪L (cf L s z'), L (cf L s z)⟫_ℝ + s * ⟪cf L s z', cf L s z⟫_ℝ := by
    intro z z'
    rw [ridgeP_apply, ← ContinuousLinearMap.adjoint_inner_right, ← gram_cf L hs z',
      real_inner_comm, inner_gram]
  rw [h, real_inner_comm (ridgeP L s z') z, h, real_inner_comm (L (cf L s z)) (L (cf L s z')),
    real_inner_comm (cf L s z) (cf L s z')]

theorem one_sub_symm (hs : 0 < s) (z z' : EuclideanSpace ℝ β) :
    ⟪(1 - ridgeP L s) z, z'⟫_ℝ = ⟪z, (1 - ridgeP L s) z'⟫_ℝ := by
  show ⟪z - ridgeP L s z, z'⟫_ℝ = ⟪z, z' - ridgeP L s z'⟫_ℝ
  rw [inner_sub_left, inner_sub_right, ridgeP_symm L hs]

theorem ridgeP_eq_zero {z : EuclideanSpace ℝ β} (hz : ContinuousLinearMap.adjoint L z = 0) :
    ridgeP L s z = 0 := by
  rw [ridgeP_apply, cf, hz, map_zero, map_zero]

/-- **Domination**: fewer rows and a smaller `s` give a smaller minimum. -/
theorem dominate {β₂ : Type*} [Fintype β₂] (L₂ : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β₂)
    {s₂ : ℝ} (hs : 0 < s) (hs₂ : 0 < s₂) (hss : s ≤ s₂) (ι : β → β₂)
    (hι : Function.Injective ι) (hL : ∀ v b, L v b = L₂ v (ι b)) (m : EuclideanSpace ℝ β)
    (tm : EuclideanSpace ℝ β₂) (htm : ∀ b, tm (ι b) = m b) :
    ‖(1 - ridgeP L s) m‖ ^ 2 ≤ ⟪(1 - ridgeP L₂ s₂) tm, tm⟫_ℝ := by
  set c := cf L₂ s₂ tm
  have h1 := (norm_one_sub_sq_le L hs m).trans (inner_one_sub_le L hs m c)
  rw [inner_one_sub_eq L₂ hs₂]
  have h2 : ‖m - L c‖ ^ 2 ≤ ‖tm - L₂ c‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have he : ∑ b, (m - L c) b ^ 2 = ∑ b, ((tm - L₂ c) (ι b)) ^ 2 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [PiLp.sub_apply, htm, hL]
    have hmap : ∑ b, ((tm - L₂ c) (ι b)) ^ 2 =
        ∑ b₂ ∈ Finset.univ.map ⟨ι, hι⟩, ((tm - L₂ c) b₂) ^ 2 := by
      rw [Finset.sum_map]
      rfl
    rw [he, hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _
  have h3 : s * ‖c‖ ^ 2 ≤ s₂ * ‖c‖ ^ 2 := mul_le_mul_of_nonneg_right hss (sq_nonneg _)
  linarith

end Ridge

theorem monSet_mono {τ : Type} [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) {S S' : Finset τ}
    (h : S ⊆ S') (b : ℕ) : monSet gr S b ⊆ monSet gr S' b := by
  intro ν hν
  simp only [monSet, Finset.mem_filter, Fintype.mem_piFinset] at hν ⊢
  refine ⟨fun i => ?_, hν.2⟩
  have hi := hν.1 i
  by_cases hS : i ∈ S
  · simpa [hS, h hS] using hi
  · simp only [hS, ite_false, Finset.mem_singleton] at hi
    split_ifs <;> simp [hi]

theorem evMat_apply {τ : Type} [Fintype τ] [DecidableEq τ] {X : Type*} [Fintype X]
    (gr : τ → ℕ) (S : Finset τ) (b : ℕ) (β : ℝ) (z : X → EuclideanSpace ℝ τ)
    (v : EuclideanSpace ℝ X) (ν : Mon gr S b) :
    evMat gr S b β z v ν = ∑ j, momEvalV gr S b β (z j) ν * v j := by
  classical
  unfold evMat
  rw [matCLM_apply]
  rfl

theorem evMat_single {τ : Type} [Fintype τ] [DecidableEq τ] {X : Type*} [Fintype X]
    [DecidableEq X] (gr : τ → ℕ) (S : Finset τ) (b : ℕ) (β : ℝ) (z : X → EuclideanSpace ℝ τ)
    (j : X) : evMat gr S b β z (EuclideanSpace.single j 1) = momEvalV gr S b β (z j) := by
  ext ν
  rw [evMat_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem LocRel.mono {τ : Type} [Fintype τ] [DecidableEq τ] {E : ℕ} {base room : Finset τ}
    {loc : ℕ → Finset τ} (h : LocRel E base room loc) {f e : ℕ} (hfe : f ≤ e)
    (he : e ≤ pemax E) : loc f ⊆ loc e := by
  induction e, hfe using Nat.le_induction with
  | base => exact subset_rfl
  | succ e _ ih => exact (ih (by omega)).trans (h.2.1 e (by omega))

theorem yρ_le_sρ {E f e : ℕ} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hfe : f < e)
    (he : e ≤ pemax E) : yρ E ρ f ≤ sρ E ρ e := by
  unfold sρ yρ
  rw [← pow_mul]
  refine pow_le_pow_of_le_one h0.le h1.le ?_
  have h4 : 4 ^ (pemax E - e) * 4 ≤ 4 ^ (pemax E - f) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

variable {X : Type u} [Fintype X] {τ : Type} [Fintype τ] [DecidableEq τ]

/-- **`FiniteRel` holds.** -/
theorem finiteRel : FiniteRel.{u} := by
  intro X _ τ _ _ 𝔤 room hyp ρ hρ0 hρ1 u x
  classical
  have hy : ∀ f, 0 < yρ 𝔤.E ρ f := fun f => pow_pos hρ0 _
  have hs : ∀ e, 0 < sρ 𝔤.E ρ e := fun e => pow_pos (hy e) 2
  refine ⟨fun i f _ _ _ => ⟨Ridge.norm_ridgeP_le _ (hy f), Ridge.norm_one_sub_ridgeP_le _ (hy f)⟩,
    fun i _ _ => ⟨Ridge.one_sub_symm _ (hs _), fun m =>
      ⟨Ridge.norm_one_sub_sq_le _ (hs _) m, Ridge.inner_one_sub_le_norm _ (hs _) m⟩⟩,
    ?_, ?_, ?_⟩
  · -- domination
    intro i f hi1 hi2 hf m
    have hle : peu 𝔤.E i ≤ pemax 𝔤.E := by unfold peu pemax; omega
    have hsub : monSet 𝔤.gr (𝔤.loc f) (pbu 𝔤.E 𝔤.G i) ⊆
        monSet 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) :=
      monSet_mono _ (LocRel.mono hyp.2.1 hf.le hle) _
    refine Ridge.dominate _ _ (hy f) (hs _) (yρ_le_sρ hρ0 hρ1 hf hle)
      (fun ν => ⟨ν.1, hsub ν.2⟩) (fun ν ν' h => Subtype.ext (by
        simpa only [Subtype.mk.injEq] using h))
      (fun v ν => ?_) m (transfer m) (fun ν => ?_)
    · simp only [Geom.Lm, evMat_apply]
      rfl
    · simp only [transfer, PiLp.toLp_apply, dite_eq_left ν.2]
  · -- the evaluations
    intro i _ _ j
    have h := Ridge.inner_one_sub_le (𝔤.Lm u x i (peu 𝔤.E i)) (hs (peu 𝔤.E i))
      (𝔤.Lm u x i (peu 𝔤.E i) (EuclideanSpace.single j 1)) (EuclideanSpace.single j 1)
    rw [sub_self, norm_zero, PiLp.norm_single, norm_one] at h
    have he : 𝔤.Lm u x i (peu 𝔤.E i) (EuclideanSpace.single j 1) =
        momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
          (stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x j) := evMat_single _ _ _ _ _ j
    rw [he] at h
    have h2 : (0 : ℝ) ^ 2 + sρ 𝔤.E ρ (peu 𝔤.E i) * 1 ^ 2 = sρ 𝔤.E ρ (peu 𝔤.E i) := by ring
    rw [h2] at h
    exact h
  · -- base-supported moments orthogonal to the evaluations
    intro i _ _ m hm horth
    have hadj : ContinuousLinearMap.adjoint (𝔤.Lm u x i (peu 𝔤.E i)) m = 0 := by
      ext j
      have h1 : (ContinuousLinearMap.adjoint (𝔤.Lm u x i (peu 𝔤.E i)) m) j =
          ⟪EuclideanSpace.single j (1 : ℝ),
            ContinuousLinearMap.adjoint (𝔤.Lm u x i (peu 𝔤.E i)) m⟫_ℝ := by
        rw [EuclideanSpace.inner_single_left]
        simp
      have he : 𝔤.Lm u x i (peu 𝔤.E i) (EuclideanSpace.single j 1) =
          momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
            (stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x j) := evMat_single _ _ _ _ _ j
      rw [h1, ContinuousLinearMap.adjoint_inner_right, he, real_inner_comm, PiLp.zero_apply]
      rw [inner_momEvalV_congr (base := 𝔤.base) m hm (z' := stageZ 𝔤.h 𝔤.tj 𝔤.p x j)
        fun v hv => ?_]
      · exact horth j
      · have hv' : v ∉ room := Finset.disjoint_left.mp hyp.2.2.2.1 hv
        simp [stageZ, Geom.pts, 𝔤.appQ_eq_zero hyp.2.2.1 u.2 j hv',
          𝔤.appQ_eq_zero hyp.2.2.1 u.2 x hv']
    show m - ridgeP _ _ m = m
    rw [Ridge.ridgeP_eq_zero _ hadj, sub_zero]

end CommunicationComplexity.SubpolyRank.Construct.Append
