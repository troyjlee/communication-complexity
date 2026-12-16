import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Pins

/-!
# Positive square roots (`PsdSqrt`)

A symmetric positive operator `Q` on `ℝ^ι` is diagonal in an orthonormal eigenbasis `b`
(`LinearMap.IsSymmetric.eigenvectorBasis`) with eigenvalues `λ_i ≥ 0`; `R` acts on the
coordinates in `b` by `√λ_i`. Then `R` is symmetric and positive and `R² = Q`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open scoped InnerProductSpace

namespace Sqrt

variable {ι : Type} [Fintype ι]

/-- The operator acting on the coordinates of an orthonormal basis by `c_i`. -/
noncomputable def diagOn {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ ι))
    (c : Fin n → ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => b.repr.symm (WithLp.toLp 2 fun i => c i * b.repr v i)
      map_add' := fun v w => by
        rw [← map_add]
        congr 1
        ext i
        simp [mul_add]
      map_smul' := fun t v => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext i
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
        ring }

theorem repr_diagOn {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ ι))
    (c : Fin n → ℝ) (v : EuclideanSpace ℝ ι) (i : Fin n) :
    b.repr (diagOn b c v) i = c i * b.repr v i := by
  simp [diagOn]

theorem inner_diagOn {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ ι))
    (c : Fin n → ℝ) (v w : EuclideanSpace ℝ ι) :
    ⟪diagOn b c v, w⟫_ℝ = ∑ i, c i * b.repr v i * b.repr w i := by
  rw [← b.repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_diagOn, real_inner_eq_re_inner, RCLike.inner_apply]
  simp only [conj_trivial, RCLike.re_to_real]
  ring

end Sqrt

open Sqrt in
/-- **`PsdSqrt` holds.** -/
theorem psdSqrt : PsdSqrt := by
  intro ι _ _ Q hsym hpos
  have hT : (Q : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric := fun v w => hsym v w
  set b := hT.eigenvectorBasis rfl with hb
  set lam := hT.eigenvalues rfl with hlam_def
  have hQ : ∀ v i, b.repr (Q v) i = lam i * b.repr v i := fun v i =>
    hT.eigenvectorBasis_apply_self_apply rfl v i
  have hlam : ∀ i, 0 ≤ lam i := by
    intro i
    have h := hpos (b i)
    rw [← b.repr.inner_map_map, PiLp.inner_apply, Finset.sum_eq_single i] at h
    · have h1 := hQ (b i) i
      simp only [OrthonormalBasis.repr_self, PiLp.single_apply, ite_true] at h1 h
      rw [h1] at h
      simpa [real_inner_eq_re_inner] using h
    · intro j _ hj
      simp [OrthonormalBasis.repr_self, hj]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  refine ⟨diagOn b fun i => Real.sqrt (lam i), fun v w => ?_, fun v => ?_, ?_⟩
  · rw [inner_diagOn, real_inner_comm, inner_diagOn]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [inner_diagOn]
    exact Finset.sum_nonneg fun i _ => by
      have := Real.sqrt_nonneg (lam i)
      nlinarith [sq_nonneg (b.repr v i)]
  · ext1 v
    apply b.repr.injective
    ext i
    rw [ContinuousLinearMap.comp_apply, repr_diagOn, repr_diagOn, hQ, ← mul_assoc,
      Real.mul_self_sqrt (hlam i)]

end CommunicationComplexity.SubpolyRank.Construct.Append
