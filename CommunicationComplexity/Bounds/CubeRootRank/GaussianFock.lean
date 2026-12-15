import CommunicationComplexity.Bounds.CubeRootRank.Interpolation
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Gaussian interpolation maps in the paper's Hilbert space

Song–Zhang's Definition "Gaussian interpolation maps" (Definition 3.8) works in the Hilbert
direct sum of the tensor powers of `ℝ^d`, with degree zero equal to `ℝ`. The Gaussian feature
map is `ξ_a(z) = e^{-a‖z‖²} ⊕_{l ≥ 0} (2a)^{l/2} z^{⊗l} / √(l!)`, the space `H_a` is the closed
span of its values, and `J_{i,a} v ∈ H_a` is the minimum-norm solution of
`⟨ξ_a(z_h), J_{i,a} v⟩ = g_a(z_h, z_i) s_h^* v` for `h ∈ X`. The rest of the library works with
a finite realization of these maps, the matrices `interp a z S i` (`GaussianGram.lean`), whose
feature space is `ℝ^X`. This file builds the paper's objects and connects the two.

* `Fock ι` is the Hilbert direct sum `lp (fun l => (ℝ^ι)^{⊗l}) 2`, where the tensor power
  `(ℝ^ι)^{⊗l}` is `EuclideanSpace ℝ (Fin l → ι)` and `z^{⊗l}` is `tpow z l`.
* `IsGaussFeat a ξ` says that `ξ` is the paper's feature map. It exists for `a > 0`
  (`exists_isGaussFeat`: the components are square-summable) and has the Gaussian kernel,
  `⟨ξ_a(z), ξ_a(w)⟩ = g_a(z, w) = exp(-a‖z - w‖²)` (`IsGaussFeat.inner_eq`).
* `featSpan ξ` is `H_a`, and `IsMinNormInterp a ξ z S i J` says that `J v` is the minimum-norm
  solution of the interpolation equations in `H_a`, for every `v`.
* `featMap a ξ z` maps `c ∈ ℝ^X` to `∑_k (R⁻¹ c)_k ξ(z_k)`, where `R = gaussFeat a z` is the
  square root of the Gram matrix. For `a > 0` and distinct points it preserves inner products
  (`inner_featMap`) and sends column `h` of `R` to `ξ(z_h)` (`featMap_col`): it identifies the
  library's finite feature space `ℝ^X` with `span{ξ_a(z_h) : h ∈ X}`.
* `interpH a ξ z S i = featMap a ξ z ∘ interp a z S i` is the paper's `J_{i,a}`: it is the
  minimum-norm interpolant (`isMinNormInterp_interpH`), and every map with that property equals
  it (`IsMinNormInterp.eq_interpH`). So `J_{i,a}` is well defined and linear (Lemma 3.9(a)), and
  `⟨J_{i,a} v, J_{i,a} w⟩ = (interp v) · (interp w)` (`IsMinNormInterp.inner_eq`).

Through the last identity every quantity the paper builds from `J_{i,a}` (`‖J v‖²`, `J^* J`,
and what is built from them) is the same in both realizations. Lemma 3.9(b) and (d) follow in the
paper's form: `interpH_anchor_bounds` and `norm_sq_interpH_antitone`.

## Differences from the paper

* The tensor powers are modeled concretely as functions on multi-indices, with the
  Hilbert–Schmidt inner product, so that `⟨z^{⊗l}, w^{⊗l}⟩ = ⟨z, w⟩^l` (`inner_tpow`).
* The points `z_h` are any distinct points of `ℝ^ι`. The paper's points `z_h = W s_h / 2` are
  distinct because `W ⪰ I` is invertible and the `s_h` are distinct.

## Not proved

Lemma 3.9(c) in the paper's spaces `H_{b'} ⊗ H_{a-b'}`. The library proves it in the finite
realization (`interp_factor`), and the Lean proofs of part (d) and of Lemma 3.10 use that form.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped InnerProductSpace MatrixOrder

/-! ### The feature map -/

section Fock

variable {ι : Type*} [Fintype ι]

/-- The tensor power `(ℝ^ι)^{⊗l}`, as functions on multi-indices `Fin l → ι` with the
Hilbert–Schmidt inner product. In degree zero, `Fin 0 → ι` has one element, so this is `ℝ`. -/
abbrev TPow (ι : Type*) [Fintype ι] (l : ℕ) : Type _ := EuclideanSpace ℝ (Fin l → ι)

/-- The tensor power `z^{⊗l}`: its entry at the multi-index `k` is `∏_m z_{k(m)}`. -/
noncomputable def tpow (z : EuclideanSpace ℝ ι) (l : ℕ) : TPow ι l :=
  WithLp.toLp 2 (fun k => ∏ m, z (k m))

/-- The Hilbert direct sum `⊕_{l ≥ 0} (ℝ^ι)^{⊗l}`. -/
abbrev Fock (ι : Type*) [Fintype ι] : Type _ := lp (fun l : ℕ => TPow ι l) 2

/-- `ξ` is the Gaussian feature map of scale `a`:
`ξ_a(z) = e^{-a‖z‖²} ⊕_{l ≥ 0} (2a)^{l/2} z^{⊗l} / √(l!)`. -/
def IsGaussFeat (a : ℝ) (ξ : EuclideanSpace ℝ ι → Fock ι) : Prop :=
  ∀ z l, ξ z l =
    (Real.exp (-(a * ‖z‖ ^ 2)) * ((2 * a) ^ ((l : ℝ) / 2) / Real.sqrt l.factorial)) • tpow z l

/-- `⟨z^{⊗l}, w^{⊗l}⟩ = ⟨z, w⟩^l`. -/
theorem inner_tpow (z w : EuclideanSpace ℝ ι) (l : ℕ) :
    ⟪tpow z l, tpow w l⟫_ℝ = ⟪z, w⟫_ℝ ^ l := by
  classical
  rw [tpow, tpow, EuclideanSpace.inner_toLp_toLp, PiLp.inner_apply]
  simp only [dotProduct, star_trivial, RCLike.inner_apply, conj_trivial]
  have h : ∀ k : Fin l → ι, (∏ m, w (k m)) * ∏ m, z (k m) = ∏ m, (w (k m) * z (k m)) :=
    fun k => (Finset.prod_mul_distrib).symm
  simp only [h]
  rw [show (∑ x, w.ofLp x * z.ofLp x) ^ l = ∏ _m : Fin l, ∑ x, w.ofLp x * z.ofLp x by simp,
    Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The coefficient of degree `l` of `ξ_a(z)`. -/
noncomputable def gaussFeatCoef (a : ℝ) (z : EuclideanSpace ℝ ι) (l : ℕ) : ℝ :=
  Real.exp (-(a * ‖z‖ ^ 2)) * ((2 * a) ^ ((l : ℝ) / 2) / Real.sqrt l.factorial)

theorem gaussFeatCoef_mul {a : ℝ} (ha : 0 < a) (z w : EuclideanSpace ℝ ι) (l : ℕ) :
    gaussFeatCoef a z l * gaussFeatCoef a w l =
      Real.exp (-(a * ‖z‖ ^ 2)) * Real.exp (-(a * ‖w‖ ^ 2)) * ((2 * a) ^ l / l.factorial) := by
  have hr : (2 * a) ^ ((l : ℝ) / 2) * (2 * a) ^ ((l : ℝ) / 2) = (2 * a) ^ l := by
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < 2 * a), add_halves, Real.rpow_natCast]
  have hs : Real.sqrt l.factorial * Real.sqrt l.factorial = l.factorial :=
    Real.mul_self_sqrt (by positivity)
  unfold gaussFeatCoef
  rw [show ∀ p q r s t u : ℝ, p * (q / r) * (s * (t / u)) = p * s * ((q * t) / (r * u)) by
    intros; ring, hr, hs]

/-- The degree-`l` terms of `⟨ξ_a(z), ξ_a(w)⟩` sum to `e^{-a‖z‖²} e^{-a‖w‖²} e^{2a⟨z, w⟩}`. -/
theorem hasSum_inner_gaussFeatCoef {a : ℝ} (ha : 0 < a) (z w : EuclideanSpace ℝ ι) :
    HasSum (fun l : ℕ => ⟪gaussFeatCoef a z l • tpow z l, gaussFeatCoef a w l • tpow w l⟫_ℝ)
      (Real.exp (-(a * ‖z‖ ^ 2)) * Real.exp (-(a * ‖w‖ ^ 2)) *
        Real.exp (2 * a * ⟪z, w⟫_ℝ)) := by
  have e : ∀ l : ℕ, ⟪gaussFeatCoef a z l • tpow z l, gaussFeatCoef a w l • tpow w l⟫_ℝ =
      Real.exp (-(a * ‖z‖ ^ 2)) * Real.exp (-(a * ‖w‖ ^ 2)) *
        ((2 * a * ⟪z, w⟫_ℝ) ^ l / l.factorial) := by
    intro l
    rw [real_inner_smul_left, real_inner_smul_right, inner_tpow, ← mul_assoc,
      gaussFeatCoef_mul ha]
    ring
  simp only [e]
  apply HasSum.mul_left
  have := NormedSpace.expSeries_div_hasSum_exp (2 * a * ⟪z, w⟫_ℝ)
  rwa [← Real.exp_eq_exp_ℝ] at this

theorem memℓp_gaussFeat {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ ι) :
    Memℓp (fun l : ℕ => (gaussFeatCoef a z l • tpow z l : TPow ι l)) 2 := by
  refine memℓp_gen ?_
  have h : ∀ l : ℕ, ‖(gaussFeatCoef a z l • tpow z l : TPow ι l)‖ ^ (2 : ENNReal).toReal =
      ⟪gaussFeatCoef a z l • tpow z l, gaussFeatCoef a z l • tpow z l⟫_ℝ := by
    intro l
    rw [real_inner_self_eq_norm_sq]
    norm_num
  simp only [h]
  exact (hasSum_inner_gaussFeatCoef ha z z).summable

/-- **The feature map exists** for `a > 0`: the components of `ξ_a(z)` are square-summable. -/
theorem exists_isGaussFeat {a : ℝ} (ha : 0 < a) :
    ∃ ξ : EuclideanSpace ℝ ι → Fock ι, IsGaussFeat a ξ :=
  ⟨fun z => ⟨fun l => gaussFeatCoef a z l • tpow z l, memℓp_gaussFeat ha z⟩, fun _ _ => rfl⟩

/-- **The Gaussian kernel** (Definition 3.8): `⟨ξ_a(z), ξ_a(w)⟩ = g_a(z, w) = exp(-a‖z - w‖²)`. -/
theorem IsGaussFeat.inner_eq {a : ℝ} (ha : 0 < a) {ξ : EuclideanSpace ℝ ι → Fock ι}
    (hξ : IsGaussFeat a ξ) (z w : EuclideanSpace ℝ ι) :
    ⟪ξ z, ξ w⟫_ℝ = gaussKernel a z w := by
  rw [lp.inner_eq_tsum]
  have e : ∀ l, ⟪ξ z l, ξ w l⟫_ℝ =
      ⟪gaussFeatCoef a z l • tpow z l, gaussFeatCoef a w l • tpow w l⟫_ℝ := by
    intro l
    rw [hξ z l, hξ w l]
    rfl
  simp only [e]
  rw [(hasSum_inner_gaussFeatCoef ha z w).tsum_eq, ← Real.exp_add, ← Real.exp_add,
    gaussKernel_def, norm_sub_sq_real]
  congr 1
  ring

/-- `H_a`, the closed span of the values of the feature map `ξ`. -/
noncomputable def featSpan (ξ : EuclideanSpace ℝ ι → Fock ι) : Submodule ℝ (Fock ι) :=
  (Submodule.span ℝ (Set.range ξ)).topologicalClosure

end Fock

/-! ### The interpolation maps -/

section Interp

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- `J v` is, for every `v`, the minimum-norm solution in `H_a` of the interpolation equations
`⟨ξ_a(z_h), J v⟩ = g_a(z_h, z_i) s_h^* v` for `h ∈ X`, where the rows of `S` are the `s_h`. -/
def IsMinNormInterp (a : ℝ) (ξ : EuclideanSpace ℝ ι → Fock ι) (z : X → EuclideanSpace ℝ ι)
    (S : Matrix X ι ℝ) (i : X) (J : (ι → ℝ) → Fock ι) : Prop :=
  ∀ v, J v ∈ featSpan ξ ∧
    (∀ h, ⟪ξ (z h), J v⟫_ℝ = gaussKernel a (z h) (z i) * (S h ⬝ᵥ v)) ∧
    ∀ u ∈ featSpan ξ, (∀ h, ⟪ξ (z h), u⟫_ℝ = gaussKernel a (z h) (z i) * (S h ⬝ᵥ v)) →
      ‖J v‖ ≤ ‖u‖

/-- The map `ℝ^X → Fock`, `c ↦ ∑_k (R⁻¹ c)_k ξ(z_k)` with `R = gaussFeat a z`. -/
noncomputable def featMap (a : ℝ) (ξ : EuclideanSpace ℝ ι → Fock ι)
    (z : X → EuclideanSpace ℝ ι) : (X → ℝ) →ₗ[ℝ] Fock ι where
  toFun c := ∑ k, ((gaussFeat a z)⁻¹ *ᵥ c) k • ξ (z k)
  map_add' c c' := by
    simp only [mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t c := by
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
      Finset.smul_sum]

theorem featMap_apply (a : ℝ) (ξ : EuclideanSpace ℝ ι → Fock ι) (z : X → EuclideanSpace ℝ ι)
    (c : X → ℝ) : featMap a ξ z c = ∑ k, ((gaussFeat a z)⁻¹ *ᵥ c) k • ξ (z k) := rfl

theorem featMap_mem (a : ℝ) (ξ : EuclideanSpace ℝ ι → Fock ι) (z : X → EuclideanSpace ℝ ι)
    (c : X → ℝ) : featMap a ξ z c ∈ featSpan ξ :=
  Submodule.le_topologicalClosure _
    (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z k, rfl⟩))

/-- `featMap` sends column `h` of the feature matrix `R` to the feature `ξ(z_h)`. -/
theorem featMap_col {a : ℝ} (ha : 0 < a) (ξ : EuclideanSpace ℝ ι → Fock ι)
    {z : X → EuclideanSpace ℝ ι} (hz : Function.Injective z) (h : X) :
    featMap a ξ z (fun k => gaussFeat a z k h) = ξ (z h) := by
  have hc : (fun k => gaussFeat a z k h) = gaussFeat a z *ᵥ Pi.single h 1 := by
    funext k
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [featMap_apply, hc, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_gaussFeat ha hz),
    one_mulVec]
  simp [Pi.single_apply]

/-- `⟨ξ(z_h), featMap c⟩ = (R c)_h`. -/
theorem inner_featMap_right {a : ℝ} (ha : 0 < a) {ξ : EuclideanSpace ℝ ι → Fock ι}
    (hξ : IsGaussFeat a ξ) {z : X → EuclideanSpace ℝ ι} (hz : Function.Injective z)
    (c : X → ℝ) (h : X) :
    ⟪ξ (z h), featMap a ξ z c⟫_ℝ = (gaussFeat a z *ᵥ c) h := by
  rw [featMap_apply, inner_sum]
  simp only [real_inner_smul_right, hξ.inner_eq ha]
  have e : gaussFeat a z *ᵥ c = gaussGram a z *ᵥ ((gaussFeat a z)⁻¹ *ᵥ c) := by
    rw [← gaussFeat_mul_self ha.le z, mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_gaussFeat ha hz), Matrix.mul_one]
  rw [e, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [gaussGram_apply, mul_comm]

/-- A vector orthogonal to every `ξ(z_k)` is orthogonal to the range of `featMap`. -/
theorem inner_featMap_eq_zero (a : ℝ) (ξ : EuclideanSpace ℝ ι → Fock ι)
    (z : X → EuclideanSpace ℝ ι) (c : X → ℝ) {d : Fock ι} (hd : ∀ k, ⟪ξ (z k), d⟫_ℝ = 0) :
    ⟪featMap a ξ z c, d⟫_ℝ = 0 := by
  rw [featMap_apply, sum_inner]
  simp only [real_inner_smul_left, hd, mul_zero, Finset.sum_const_zero]

/-- **`featMap` preserves inner products**: `⟨featMap c, featMap c'⟩ = c · c'`. -/
theorem inner_featMap {a : ℝ} (ha : 0 < a) {ξ : EuclideanSpace ℝ ι → Fock ι}
    (hξ : IsGaussFeat a ξ) {z : X → EuclideanSpace ℝ ι} (hz : Function.Injective z)
    (c c' : X → ℝ) :
    ⟪featMap a ξ z c, featMap a ξ z c'⟫_ℝ = c ⬝ᵥ c' := by
  rw [featMap_apply a ξ z c, sum_inner]
  simp only [real_inner_smul_left, inner_featMap_right ha hξ hz]
  change ((gaussFeat a z)⁻¹ *ᵥ c) ⬝ᵥ (gaussFeat a z *ᵥ c') = c ⬝ᵥ c'
  rw [← vecMul_transpose, gaussFeat_inv_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_gaussFeat ha hz), one_mulVec]

/-- The paper's interpolation map `J_{i,a}`: the finite interpolation matrix `interp a z S i`
followed by the isometry `featMap a ξ z` of `ℝ^X` into `H_a`. -/
noncomputable def interpH (a : ℝ) (ξ : EuclideanSpace ℝ ι → Fock ι)
    (z : X → EuclideanSpace ℝ ι) (S : Matrix X ι ℝ) (i : X) : (ι → ℝ) →ₗ[ℝ] Fock ι :=
  featMap a ξ z ∘ₗ (interp a z S i).mulVecLin

theorem interpH_apply (a : ℝ) (ξ : EuclideanSpace ℝ ι → Fock ι) (z : X → EuclideanSpace ℝ ι)
    (S : Matrix X ι ℝ) (i : X) (v : ι → ℝ) :
    interpH a ξ z S i v = featMap a ξ z (interp a z S i *ᵥ v) := rfl

/-- `interpH` solves the interpolation equations. -/
theorem inner_interpH_right {a : ℝ} (ha : 0 < a) {ξ : EuclideanSpace ℝ ι → Fock ι}
    (hξ : IsGaussFeat a ξ) {z : X → EuclideanSpace ℝ ι} (hz : Function.Injective z)
    (S : Matrix X ι ℝ) (i : X) (v : ι → ℝ) (h : X) :
    ⟪ξ (z h), interpH a ξ z S i v⟫_ℝ = gaussKernel a (z h) (z i) * (S h ⬝ᵥ v) := by
  rw [interpH_apply, inner_featMap_right ha hξ hz, mulVec_mulVec, gaussFeat_mul_interp ha hz,
    ← mulVec_mulVec, mulVec_diagonal]
  rfl

/-- **`J_{i,a}` exists** (Definition 3.8): `interpH` is the minimum-norm solution of the
interpolation equations in `H_a`. -/
theorem isMinNormInterp_interpH {a : ℝ} (ha : 0 < a) {ξ : EuclideanSpace ℝ ι → Fock ι}
    (hξ : IsGaussFeat a ξ) {z : X → EuclideanSpace ℝ ι} (hz : Function.Injective z)
    (S : Matrix X ι ℝ) (i : X) : IsMinNormInterp a ξ z S i (interpH a ξ z S i) := by
  intro v
  refine ⟨featMap_mem a ξ z _, inner_interpH_right ha hξ hz S i v, fun u _ hu => ?_⟩
  have hd : ∀ k, ⟪ξ (z k), u - interpH a ξ z S i v⟫_ℝ = 0 := fun k => by
    rw [inner_sub_right, hu, inner_interpH_right ha hξ hz, sub_self]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (inner_featMap_eq_zero a ξ z (interp a z S i *ᵥ v) hd)
  rw [← interpH_apply a ξ z S i v, add_sub_cancel] at hpy
  have h2 : ‖interpH a ξ z S i v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [sq, sq, hpy]
    nlinarith [mul_self_nonneg ‖u - interpH a ξ z S i v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- **`J_{i,a}` is unique**: every map whose values are the minimum-norm solutions of the
interpolation equations is `interpH`. With `isMinNormInterp_interpH`, the paper's `J_{i,a}` is
well defined and linear (Lemma 3.9(a)). -/
theorem IsMinNormInterp.eq_interpH {a : ℝ} (ha : 0 < a) {ξ : EuclideanSpace ℝ ι → Fock ι}
    (hξ : IsGaussFeat a ξ) {z : X → EuclideanSpace ℝ ι} (hz : Function.Injective z)
    {S : Matrix X ι ℝ} {i : X} {J : (ι → ℝ) → Fock ι} (hJ : IsMinNormInterp a ξ z S i J) :
    J = interpH a ξ z S i := by
  funext v
  obtain ⟨-, hJc, hJmin⟩ := hJ v
  have hmin := hJmin _ (featMap_mem a ξ z _) (inner_interpH_right ha hξ hz S i v)
  have hd : ∀ k, ⟪ξ (z k), J v - interpH a ξ z S i v⟫_ℝ = 0 := fun k => by
    rw [inner_sub_right, hJc, inner_interpH_right ha hξ hz, sub_self]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (inner_featMap_eq_zero a ξ z (interp a z S i *ᵥ v) hd)
  rw [← interpH_apply a ξ z S i v, add_sub_cancel] at hpy
  have h2 : ‖J v‖ ^ 2 ≤ ‖interpH a ξ z S i v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmin 2
  have hd0 : ‖J v - interpH a ξ z S i v‖ = 0 := by
    nlinarith [sq_nonneg ‖J v - interpH a ξ z S i v‖, norm_nonneg (J v - interpH a ξ z S i v)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hd0)

/-- **The bridge to the finite realization**: `⟨J_{i,a} v, J_{i,a} w⟩` is the dot product of
`interp a z S i *ᵥ v` and `interp a z S i *ᵥ w`. -/
theorem inner_interpH {a : ℝ} (ha : 0 < a) {ξ : EuclideanSpace ℝ ι → Fock ι}
    (hξ : IsGaussFeat a ξ) {z : X → EuclideanSpace ℝ ι} (hz : Function.Injective z)
    (S : Matrix X ι ℝ) (i : X) (v w : ι → ℝ) :
    ⟪interpH a ξ z S i v, interpH a ξ z S i w⟫_ℝ =
      (interp a z S i *ᵥ v) ⬝ᵥ (interp a z S i *ᵥ w) :=
  inner_featMap ha hξ hz _ _

/-- **The bridge**, for any map with the defining property of `J_{i,a}`. -/
theorem IsMinNormInterp.inner_eq {a : ℝ} (ha : 0 < a) {ξ : EuclideanSpace ℝ ι → Fock ι}
    (hξ : IsGaussFeat a ξ) {z : X → EuclideanSpace ℝ ι} (hz : Function.Injective z)
    {S : Matrix X ι ℝ} {i : X} {J : (ι → ℝ) → Fock ι} (hJ : IsMinNormInterp a ξ z S i J)
    (v w : ι → ℝ) :
    ⟪J v, J w⟫_ℝ = (interp a z S i *ᵥ v) ⬝ᵥ (interp a z S i *ᵥ w) := by
  rw [hJ.eq_interpH ha hξ hz]
  exact inner_interpH ha hξ hz S i v w

theorem norm_sq_interpH {a : ℝ} (ha : 0 < a) {ξ : EuclideanSpace ℝ ι → Fock ι}
    (hξ : IsGaussFeat a ξ) {z : X → EuclideanSpace ℝ ι} (hz : Function.Injective z)
    (S : Matrix X ι ℝ) (i : X) (v : ι → ℝ) :
    ‖interpH a ξ z S i v‖ ^ 2 = (interp a z S i *ᵥ v) ⬝ᵥ (interp a z S i *ᵥ v) := by
  rw [← real_inner_self_eq_norm_sq, inner_interpH ha hξ hz]

variable [DecidableEq ι]

/-- **Lemma 3.9(b) in the paper's space**: for the points `z_h = W s_h / 2`,
`(s_i^* v)² ≤ ‖J_{i,a} v‖² ≤ (s_i^* v)² + 2‖W⁻¹ v‖² / a`. As in `interp_anchor_bounds`, `W` is
symmetric with invertible determinant and the `s_h` are distinct. -/
theorem interpH_anchor_bounds {a : ℝ} (ha : 0 < a) {ξ : EuclideanSpace ℝ ι → Fock ι}
    (hξ : IsGaussFeat a ξ) {W : Matrix ι ι ℝ} (hWt : Wᵀ = W) (hW : IsUnit W.det)
    {S : Matrix X ι ℝ} (hS : Function.Injective S) (i : X) (v : ι → ℝ) :
    (S *ᵥ v) i ^ 2 ≤ ‖interpH a ξ (anchorPts W S) S i v‖ ^ 2 ∧
      ‖interpH a ξ (anchorPts W S) S i v‖ ^ 2 ≤
        (S *ᵥ v) i ^ 2 + 2 * ((W⁻¹ *ᵥ v) ⬝ᵥ (W⁻¹ *ᵥ v)) / a := by
  rw [norm_sq_interpH ha hξ (anchorPts_injective hW hS)]
  exact interp_anchor_bounds ha hWt hW hS i v

omit [DecidableEq ι] in
/-- **Lemma 3.9(d) in the paper's space**: `J_{i,a}^* J_{i,a} ⪯ J_{i,b}^* J_{i,b}` for
`a > b > 0`, that is, `‖J_{i,a} v‖² ≤ ‖J_{i,b} v‖²` for every `v`. -/
theorem norm_sq_interpH_antitone {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {ξa ξb : EuclideanSpace ℝ ι → Fock ι} (hξa : IsGaussFeat a ξa) (hξb : IsGaussFeat b ξb)
    {z : X → EuclideanSpace ℝ ι} (hz : Function.Injective z) (S : Matrix X ι ℝ) (i : X)
    (v : ι → ℝ) :
    ‖interpH a ξa z S i v‖ ^ 2 ≤ ‖interpH b ξb z S i v‖ ^ 2 := by
  have hq : ∀ M : Matrix X ι ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ * M) *ᵥ v := fun M => by
    rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
  rw [norm_sq_interpH (hb.trans hab) hξa hz, norm_sq_interpH hb hξb hz, hq, hq]
  exact dotProduct_mulVec_le_of_le (interp_gram_antitone hb hab hz S i) v

end Interp

end CommunicationComplexity.CubeRootRank
