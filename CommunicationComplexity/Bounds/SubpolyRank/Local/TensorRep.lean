import CommunicationComplexity.Bounds.SubpolyRank.Local.Pins

/-!
# The tensor representation in the cluster bound (6.3)

`tensorRep : TensorRep`. Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon
2612.02635v1), l.1169–1177, inside the proof of (6.3): for an anchor `x`, a scale `h > 0` and an
odd degree `d`, every coordinate of `J_{x,dh} u` (a vector `e ∈ ℝ^P` of norm at most one) is a
degree-`d` tensor function of `J_{x,h} u`,
`⟨e, J_{x,dh} u⟩ = ⟨X, (J_{x,h} u)^{⊗d}⟩` with `‖X‖ ≤ 1`, for every `u` whose values `(S u)_i`
lie in `{0, ±2}` (differences of signs). This is the referee's findings 6.3a–6.3c.

## Proof

Everything happens in the library's finite realization (`CubeRootRank/GaussianGram.lean`), where
`J_{x,a}` is `interp (a/2) z S x` and the feature of `z_i` at scale `a` is row `i` of the feature
matrix `Φ_a = gaussFeat (a/2) z` (`Φ_a² = ` the Gaussian Gram matrix, `Φ_a` symmetric).

* `gaussKernel_nat_mul`: `g_{dh} = g_h^d`, so the tensor powers `φ_i^{⊗d}` of the rows `φ_i` of
  `Φ_h` have the Gram matrix `Φ_{dh}²` (`inner_tpow`).
* `inner_feat_interp`: `⟨φ_i, J_{x,h} u⟩ = g_h(z_i, z_x) (S u)_i` (`gaussFeat_mul_interp`).
* `two_div_pow_mul_pow`: `2^{1-d} t^d = t` for `t ∈ {0, ±2}` and `d` odd.

With `β = Φ_{dh}⁻¹ e`, the tensor `X = 2^{1-d} ∑_i β_i φ_i^{⊗d}` has
`⟨X, (J_{x,h} u)^{⊗d}⟩ = ∑_i β_i g_{dh}(z_i, z_x) (S u)_i = ⟨e, J_{x,dh} u⟩` and
`‖X‖² = 4^{1-d} βᵀ Φ_{dh}² β = 4^{1-d} ‖e‖² ≤ 1`. (Commentary, not used in the proof: this is
the paper's `X = 2^{1-d} U e` written in the finite realization, where the isometry `U` sends the
feature `ψ_i` of scale `dh` (row `i` of `Φ_{dh}`) to `φ_i^{⊗d}` and `e = ∑_i β_i ψ_i`.)
-/

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

namespace Cluster

/-- `g_{da} = g_a^d`: Luo's `g_{dh}(z, w) = g_h(z, w)^d`. -/
theorem gaussKernel_nat_mul {E : Type*} [NormedAddCommGroup E] (d : ℕ) (a : ℝ) (z w : E) :
    gaussKernel (d * a) z w = gaussKernel a z w ^ d := by
  rw [gaussKernel, gaussKernel, ← Real.exp_nat_mul]
  congr 1
  ring

/-- **The odd-power sign trick** (l.1173): `2^{1-d} t^d = t` for `t ∈ {0, ±2}` and `d` odd. -/
theorem two_div_pow_mul_pow {d : ℕ} (hd : Odd d) {t : ℝ} (ht : t = 0 ∨ t = 2 ∨ t = -2) :
    2 / 2 ^ d * t ^ d = t := by
  have h2 : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
  rcases ht with rfl | rfl | rfl
  · rw [zero_pow hd.pos.ne', mul_zero]
  · field_simp
  · rw [hd.neg_pow]
    field_simp

variable {P : Type*} [Fintype P] [DecidableEq P] {E : Type*} [NormedAddCommGroup E]

/-- The feature of `z_i` in the finite realization: row `i` of the feature matrix `gaussFeat a z`,
as a vector of `ℝ^P`. -/
noncomputable def feat (a : ℝ) (z : P → E) (i : P) : EuclideanSpace ℝ P :=
  WithLp.toLp 2 fun k => gaussFeat a z i k

theorem feat_def (a : ℝ) (z : P → E) (i : P) :
    feat a z i = WithLp.toLp 2 fun k => gaussFeat a z i k := rfl

/-- `⟨φ_i, w⟩ = (Φ w)_i`. -/
theorem inner_feat_toLp (a : ℝ) (z : P → E) (i : P) (w : P → ℝ) :
    ⟪feat a z i, WithLp.toLp 2 w⟫_ℝ = (gaussFeat a z *ᵥ w) i := by
  rw [feat, EuclideanSpace.inner_toLp_toLp, mulVec, dotProduct_comm]
  rfl

variable [InnerProductSpace ℝ E]

/-- The features have the Gaussian kernel: `⟨φ_i, φ_j⟩ = gaussKernel a (z_i, z_j) =
exp(-a ‖z_i - z_j‖²)`. In Luo's notation `g_a = exp(-a ‖z - w‖²/2)` this is `g_{2a}`: the library
parameter `a` is half of Luo's scale. -/
theorem inner_feat {a : ℝ} (ha : 0 ≤ a) (z : P → E) (i j : P) :
    ⟪feat a z i, feat a z j⟫_ℝ = gaussKernel a (z i) (z j) := by
  rw [feat_def a z j, inner_feat_toLp, ← sum_gaussFeat_mul ha z i j, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [gaussFeat_comm a z i k, gaussFeat_comm a z j k]

/-- The interpolation equation in vector form: `⟨φ_i, interp a z S x u⟩ =
gaussKernel a (z_i, z_x) (S u)_i`. In Luo's notation this is `⟨φ_i, J_{x,2a} u⟩ =
g_{2a}(z_i, z_x) (S u)_i` (the library parameter `a` is half of Luo's scale; `tensorRep` passes
`h/2`). -/
theorem inner_feat_interp {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) {z : P → E}
    (hz : Function.Injective z) (S : Matrix P ι ℝ) (x : P) (u : ι → ℝ) (i : P) :
    ⟪feat a z i, WithLp.toLp 2 (interp a z S x *ᵥ u)⟫_ℝ =
      gaussKernel a (z i) (z x) * (S *ᵥ u) i := by
  rw [inner_feat_toLp, mulVec_mulVec, gaussFeat_mul_interp ha hz, ← mulVec_mulVec,
    mulVec_diagonal]

/-- The tensor powers of the features at library parameter `a` have the Gram matrix at
parameter `d a`: `⟨φ_i^{⊗d}, φ_j^{⊗d}⟩ = gaussKernel (d a) (z_i, z_j)`, which is Luo's
`g_{2da}(z_i, z_j)`. -/
theorem inner_tpow_feat {a : ℝ} (ha : 0 ≤ a) (z : P → E) (d : ℕ) (i j : P) :
    ⟪tpow (feat a z i) d, tpow (feat a z j) d⟫_ℝ = gaussGram (d * a) z i j := by
  rw [inner_tpow, inner_feat ha, gaussGram_apply, gaussKernel_nat_mul]

end Cluster

open Cluster in
/-- **The tensor representation** (l.1169–1177): `TensorRep`. For distinct points, `h > 0`, `d`
odd and `‖e‖ ≤ 1`, the tensor `X = 2^{1-d} ∑_i (Φ_{dh}⁻¹ e)_i φ_i^{⊗d}` (`φ_i` the features of
scale `h`) has `‖X‖ ≤ 1` and `⟨e, J_{x,dh} u⟩ = ⟨X, (J_{x,h} u)^{⊗d}⟩` whenever `S u` takes values
in `{0, ±2}`. -/
theorem tensorRep : TensorRep := by
  intro P _ _ ι _ κ _ z hz S x h d hh hd e he
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd.pos
  have hscale : (d : ℝ) * h / 2 = d * (h / 2) := by ring
  have hdh : 0 < (d : ℝ) * h / 2 := by positivity
  have hh2 : 0 < h / 2 := by positivity
  set Φd := gaussFeat ((d : ℝ) * h / 2) z with hΦd
  set β : P → ℝ := Φd⁻¹ *ᵥ e with hβ
  set γ : ℝ := 2 / 2 ^ d with hγ
  have hΦβ : Φd *ᵥ β = e := by
    rw [hβ, mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_gaussFeat hdh hz), one_mulVec]
  refine ⟨γ • ∑ i, β i • tpow (feat (h / 2) z i) d, ?_, ?_⟩
  · -- the norm: `‖X‖² = γ² βᵀ Φ_{dh}² β = γ² ‖e‖²`
    have hgram : gram ℝ (fun i => tpow (feat (h / 2) z i) d) = Φd * Φd := by
      rw [hΦd, gaussFeat_mul_self hdh.le, hscale]
      ext i j
      rw [gram_apply, inner_tpow_feat hh2.le]
    have hsq : ‖∑ i, β i • tpow (feat (h / 2) z i) d‖ ^ 2 = e ⬝ᵥ e := by
      rw [← dotProduct_gram_mulVec, hgram, ← mulVec_mulVec, dotProduct_mulVec]
      have hT : Φdᵀ = Φd := gaussFeat_transpose _ z
      conv_lhs => rw [← hT, vecMul_transpose, hΦβ, hT, hΦβ]
    have hγ0 : 0 ≤ γ := by positivity
    have hγ1 : γ ≤ 1 := by
      rw [hγ, div_le_one (by positivity)]
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd.pos
    have hee : 0 ≤ e ⬝ᵥ e := by
      simpa [dotProduct, sq] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (e i)
    rw [← sq_le_one_iff₀ (norm_nonneg _), norm_smul, mul_pow, hsq, Real.norm_eq_abs, sq_abs]
    have : γ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · intro u hu
    -- the left side: `⟨e, J_{x,dh} u⟩ = ∑_i β_i g_{dh}(z_i, z_x) (S u)_i`
    have hL : e ⬝ᵥ (jmap (d * h) z S x *ᵥ u) =
        ∑ i, β i * (gaussKernel ((d : ℝ) * h / 2) (z i) (z x) * (S *ᵥ u) i) := by
      rw [jmap, interp_mulVec, dotProduct_mulVec, ← gaussFeat_inv_transpose, vecMul_transpose]
      rfl
    rw [hL, real_inner_smul_left, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsign := two_div_pow_mul_pow hd (hu i)
    rw [← hγ] at hsign
    rw [real_inner_smul_left, inner_tpow, jmap, inner_feat_interp hh2 hz, hscale,
      gaussKernel_nat_mul, mul_pow]
    linear_combination (-(β i * gaussKernel (h / 2) (z i) (z x) ^ d)) * hsign

end CommunicationComplexity.SubpolyRank.Local
