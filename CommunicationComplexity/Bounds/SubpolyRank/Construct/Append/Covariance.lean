import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Sqrt
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Linear

/-!
# Covariance factors (`CovFactor`)

For a finite law `π` and vectors `v_y ∈ ℝ^ι` spanning `S` of dimension `d ≤ r`, let
`M = ∑_y π_y v_y v_y^*` and `R = √M` (`psdSqrt`). `R` vanishes on `S^⊥` and maps into `S`; for an
orthonormal basis `e_1, …, e_d` of `S` the array `C` with columns `R e_q` (and `0` for `q ≥ d`)
has `C C^* = R Π_S R = M`. Expanding `‖Λ w‖²` in coordinates gives
`∑_q ‖Λ C e_q‖² = ∑_y π_y ‖Λ v_y‖²` for every linear map `Λ` (§4.4, lines 665–671).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open scoped InnerProductSpace

universe v

namespace Cov

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eq_sum_single (w : EuclideanSpace ℝ ι) :
    w = ∑ a, w a • EuclideanSpace.single a (1 : ℝ) := by
  ext c
  simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]

/-- `‖Λ w‖²` through the Gram matrix of `Λ`. -/
theorem norm_sq_apply_eq {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (Λ : EuclideanSpace ℝ ι →L[ℝ] K) (w : EuclideanSpace ℝ ι) :
    ‖Λ w‖ ^ 2 = ∑ a, ∑ b, w a * w b *
      ⟪Λ (EuclideanSpace.single a 1), Λ (EuclideanSpace.single b 1)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [eq_sum_single w]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_comm]
  ring

theorem sum_fin_dite {d r : ℕ} (h : d ≤ r) (F : Fin d → ℝ) :
    ∑ q : Fin r, (if hq : (q : ℕ) < d then F ⟨q, hq⟩ else 0) = ∑ q : Fin d, F q := by
  have h1 : ∑ q : Fin d, F q =
      ∑ q ∈ Finset.range d, (if hq : q < d then F ⟨q, hq⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun q => if hq : q < d then F ⟨q, hq⟩ else 0) d]
    exact Finset.sum_congr rfl fun q _ => by rw [dite_eq_left q.2]
  rw [Fin.sum_univ_eq_sum_range (fun q => if hq : q < d then F ⟨q, hq⟩ else 0) r, h1,
    ← Finset.sum_range_add_sum_Ico _ h]
  rw [Finset.sum_eq_zero (s := Finset.Ico d r) fun q hq =>
    dite_eq_right (by simp only [Finset.mem_Ico] at hq; omega), add_zero]

end Cov

open Cov in
/-- **`CovFactor` holds.** -/
theorem covFactor : CovFactor.{v} := by
  intro Y _ π ι _ _ vec r hr
  set S := Submodule.span ℝ (Set.range vec) with hS
  let M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := LinearMap.toContinuousLinearMap
    { toFun := fun w => ∑ y, (π.prob y * ⟪vec y, w⟫_ℝ) • vec y
      map_add' := fun w z => by
        simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t w => by
        simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        ring }
  have hM : ∀ w z, ⟪M w, z⟫_ℝ = ∑ y, π.prob y * (⟪vec y, w⟫_ℝ * ⟪vec y, z⟫_ℝ) := by
    intro w z
    show ⟪∑ y, (π.prob y * ⟪vec y, w⟫_ℝ) • vec y, z⟫_ℝ = _
    simp only [sum_inner, real_inner_smul_left, mul_assoc]
  have hsym : ∀ w z, ⟪M w, z⟫_ℝ = ⟪w, M z⟫_ℝ := by
    intro w z
    rw [hM, real_inner_comm, hM]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hpos : ∀ w, 0 ≤ ⟪M w, w⟫_ℝ := by
    intro w
    rw [hM]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (π.nonneg y) (mul_self_nonneg _)
  obtain ⟨R, hRsym, hRpos, hRR⟩ := psdSqrt ι M hsym hpos
  have hRM : ∀ w, R (R w) = M w := fun w => by rw [← hRR]; rfl
  -- `R` vanishes on `S^⊥` and maps into `S`
  have hRperp : ∀ z ∈ Sᗮ, R z = 0 := by
    intro z hz
    have h0 : ⟪M z, z⟫_ℝ = 0 := by
      rw [hM]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self y)) hz]
      ring
    have h1 : ‖R z‖ ^ 2 = 0 := by
      rw [norm_sq_eq_inner_sq hRsym, hRM, h0]
    simpa using h1
  have hRS : ∀ w, R w ∈ S := by
    intro w
    rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
    intro z hz
    rw [← hRsym z w, hRperp z hz, inner_zero_left]
  -- the columns
  let e := stdOrthonormalBasis ℝ S
  set d := Module.finrank ℝ S with hd
  let colv : Fin r → EuclideanSpace ℝ ι := fun q =>
    if hq : (q : ℕ) < d then R (e ⟨q, hq⟩ : EuclideanSpace ℝ ι) else 0
  refine ⟨WithLp.toLp 2 fun p : ι × Fin r => colv p.2 p.1, fun K _ _ Λ => ?_⟩
  have hcol : ∀ q, col (WithLp.toLp 2 fun p : ι × Fin r => colv p.2 p.1) q = colv q := by
    intro q; ext a; rfl
  simp only [hcol]
  have h1 : ∑ q, ‖Λ (colv q)‖ ^ 2 =
      ∑ q : Fin d, ‖Λ (R (e q : EuclideanSpace ℝ ι))‖ ^ 2 := by
    rw [← sum_fin_dite hr]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [colv]
    split_ifs <;> simp
  -- the second moments of the columns
  have h2 : ∀ a b, ∑ q : Fin d, R (e q : EuclideanSpace ℝ ι) a * R (e q : EuclideanSpace ℝ ι) b =
      ∑ y, π.prob y * (vec y a * vec y b) := by
    intro a b
    have hx := hRS (EuclideanSpace.single a 1)
    have hy := hRS (EuclideanSpace.single b 1)
    have hpar := e.sum_inner_mul_inner (⟨_, hx⟩ : S) (⟨_, hy⟩ : S)
    simp only [Submodule.coe_inner] at hpar
    have hent : ∀ (q : Fin d) c, R (e q : EuclideanSpace ℝ ι) c =
        ⟪R (EuclideanSpace.single c 1), (e q : EuclideanSpace ℝ ι)⟫_ℝ := by
      intro q c
      rw [hRsym, EuclideanSpace.inner_single_left]
      simp
    calc ∑ q : Fin d, R (e q : EuclideanSpace ℝ ι) a * R (e q : EuclideanSpace ℝ ι) b
        = ∑ q : Fin d, ⟪R (EuclideanSpace.single a 1), (e q : EuclideanSpace ℝ ι)⟫_ℝ *
            ⟪(e q : EuclideanSpace ℝ ι), R (EuclideanSpace.single b 1)⟫_ℝ := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hent q a, hent q b, real_inner_comm (R (EuclideanSpace.single b 1))]
      _ = ⟪R (EuclideanSpace.single a 1), R (EuclideanSpace.single b 1)⟫_ℝ := hpar
      _ = ⟪M (EuclideanSpace.single a 1), EuclideanSpace.single b 1⟫_ℝ := by
          rw [← hRsym, hRM]
      _ = _ := by
          rw [hM]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp [EuclideanSpace.inner_single_right]
  rw [h1]
  simp only [norm_sq_apply_eq Λ]
  calc ∑ q : Fin d, ∑ a, ∑ b, R (e q : EuclideanSpace ℝ ι) a * R (e q : EuclideanSpace ℝ ι) b *
        ⟪Λ (EuclideanSpace.single a 1), Λ (EuclideanSpace.single b 1)⟫_ℝ
      = ∑ a, ∑ b, (∑ q : Fin d, R (e q : EuclideanSpace ℝ ι) a *
          R (e q : EuclideanSpace ℝ ι) b) *
          ⟪Λ (EuclideanSpace.single a 1), Λ (EuclideanSpace.single b 1)⟫_ℝ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ a, ∑ b, (∑ y, π.prob y * (vec y a * vec y b)) *
          ⟪Λ (EuclideanSpace.single a 1), Λ (EuclideanSpace.single b 1)⟫_ℝ := by
        simp only [h2]
    _ = ∑ a, ∑ b, ∑ y, π.prob y * (vec y a * vec y b *
          ⟪Λ (EuclideanSpace.single a 1), Λ (EuclideanSpace.single b 1)⟫_ℝ) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = ∑ a, ∑ y, ∑ b, π.prob y * (vec y a * vec y b *
          ⟪Λ (EuclideanSpace.single a 1), Λ (EuclideanSpace.single b 1)⟫_ℝ) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ y, ∑ a, ∑ b, π.prob y * (vec y a * vec y b *
          ⟪Λ (EuclideanSpace.single a 1), Λ (EuclideanSpace.single b 1)⟫_ℝ) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]

end CommunicationComplexity.SubpolyRank.Construct.Append
