import CommunicationComplexity.Bounds.SubpolyRank.Interfaces

/-!
# From a fitting vector in a feature space to the Gram form (§4.7)

`HasExpFit a P x c M` is the Gram form of a fit: some `β` has `K β = c` and `βᵀ K β ≤ M²`, for
`K_{ij} = exp(a ⟨P_i - P_x, P_j - P_x⟩)`. This file proves the direction used by §4.7 (line 863:
"Taking `a = hG_m` in (2.1)"): if `K` is the Gram matrix of vectors `φ_i` of some real inner
product space and a vector `v` of norm at most `M` has `⟨v, φ_i⟩ = c_i` for every `i`, then
`HasExpFit a P x c M` (`hasExpFit_of_feature`). The vector `β` is read off from the orthogonal
projection of `v` onto the (finite-dimensional) span of the `φ_i`.

`hasExpFit_scale` divides the targets and the bound by `γ > 0`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Bridge

open Matrix
open scoped InnerProductSpace

/-- **The Gram form from a feature vector**: if `⟨φ_i, φ_j⟩ = exp(a ⟨P_i - P_x, P_j - P_x⟩)` in
some real inner product space and `‖v‖ ≤ M`, `⟨v, φ_i⟩ = c_i` for all `i`, then
`HasExpFit a P x c M`. -/
theorem hasExpFit_of_feature {X : Type*} [Fintype X] {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a : ℝ} {P : X → EuclideanSpace ℝ (Fin n)} {x : X} {φ : X → H}
    (hφ : ∀ i j, ⟪φ i, φ j⟫_ℝ = Real.exp (a * ⟪P i - P x, P j - P x⟫_ℝ))
    {c : X → ℝ} {v : H} {M : ℝ} (hv : ∀ i, ⟪v, φ i⟫_ℝ = c i) (hM : ‖v‖ ≤ M) :
    HasExpFit a P x c M := by
  classical
  let K : Submodule ℝ H := Submodule.span ℝ (Set.range φ)
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  have : CompleteSpace K := FiniteDimensional.complete ℝ K
  let v' := K.starProjection v
  have hv'K : v' ∈ K := K.starProjection_apply_mem v
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv'K
  have hin : ∀ i, ⟪φ i, v'⟫_ℝ = c i := by
    intro i
    have hφK : φ i ∈ K := Submodule.subset_span ⟨i, rfl⟩
    rw [real_inner_comm, K.inner_starProjection_left_eq_right,
      K.starProjection_eq_self_iff.2 hφK, hv]
  have hK : ∀ i, (expGram a P x *ᵥ β) i = ⟪φ i, v'⟫_ℝ := by
    intro i
    rw [← hβ, inner_sum]
    simp only [mulVec, dotProduct, expGram_apply, real_inner_smul_right, hφ]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨β, funext fun i => (hK i).trans (hin i), ?_⟩
  have hq : β ⬝ᵥ (expGram a P x *ᵥ β) = ‖v'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [← hβ]
    rw [sum_inner]
    simp only [dotProduct, real_inner_smul_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hK i, ← hβ]
  rw [hq]
  have h1 : ‖v'‖ ≤ M := (K.norm_starProjection_apply_le v).trans hM
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Dividing the targets and the bound of a Gram fit by `γ > 0`. -/
theorem hasExpFit_scale {X : Type*} [Fintype X] {n : ℕ} {a : ℝ}
    {P : X → EuclideanSpace ℝ (Fin n)} {x : X} {c : X → ℝ} {M γ : ℝ} (hγ : 0 < γ)
    (h : HasExpFit a P x (fun i => γ * c i) M) : HasExpFit a P x c (M / γ) := by
  obtain ⟨β, hβ, hq⟩ := h
  refine ⟨γ⁻¹ • β, ?_, ?_⟩
  · rw [mulVec_smul, hβ]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, div_pow,
      ← mul_assoc, ← sq, inv_pow]
    rw [inv_mul_le_iff₀ (by positivity), mul_div_cancel₀ _ (by positivity)]
    exact hq

end CommunicationComplexity.SubpolyRank.Construct.Bridge
