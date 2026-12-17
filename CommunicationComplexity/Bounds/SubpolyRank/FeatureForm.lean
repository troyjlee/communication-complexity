import CommunicationComplexity.Bounds.SubpolyRank.Construct.BridgeGram

/-!
# The paper's fits in the feature space of `q_a`

Luo's fits (2.1) ask for a vector `w` of norm at most `M` in a Hilbert space with
`⟨w, q_a(p_i - p_x)⟩ = c_i` for every row `i`, where `q_a` is the feature map of the kernel
`e^{a⟨z, w⟩}` (paper l.157–170). The library states fits in Gram form (`HasExpFit`): some `β` has
`K β = c` and `βᵀ K β ≤ M²` for `K_{ij} = e^{a⟨p_i - p_x, p_j - p_x⟩}`. This file defines the
paper's map and proves the two forms equivalent for `a > 0` and `M ≥ 0`:

* `expFeature ha z`, the paper's `q_a(z) = ⊕_{j ≥ 0} a^{j/2} (j!)^{-1/2} z^{⊗j}`, in the Hilbert
  direct sum `Fock ι` of the tensor powers of `ℝ^ι`;
* `inner_expFeature`: `⟨q_a(z), q_a(w)⟩ = e^{a⟨z, w⟩}` (paper l.160);
* `exists_feature_of_hasExpFit`: the Gram form gives `w = ∑_j β_j q_a(p_j - p_x)`, of norm at most
  `M` (paper l.162–163, "minimum norm vectors lie in finite-dimensional spans");
* `hasExpFit_iff_feature`: the equivalence. The other direction is
  `Construct.Bridge.hasExpFit_of_feature`.

Square-summability of `q_a(z)` comes from the Gaussian feature map of `CubeRootRank` at scale
`a/2`, which is `q_a(z)` multiplied by `e^{-a‖z‖²/2}`.
-/

namespace CommunicationComplexity.SubpolyRank

open CubeRootRank Matrix
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- `e^{a‖z‖²/2} ξ_{a/2}(z)` has degree-`l` part `a^{l/2} (l!)^{-1/2} z^{⊗l}`. -/
theorem exp_mul_gaussFeatCoef {a : ℝ} (z : EuclideanSpace ℝ ι) (l : ℕ) :
    Real.exp (a / 2 * ‖z‖ ^ 2) * gaussFeatCoef (a / 2) z l =
      a ^ ((l : ℝ) / 2) / Real.sqrt l.factorial := by
  rw [gaussFeatCoef, show 2 * (a / 2) = a by ring, ← mul_assoc, ← Real.exp_add]
  simp

/-- **The paper's feature map** `q_a` (l.157–160), for `a > 0`:
`q_a(z) = ⊕_{j ≥ 0} a^{j/2} (j!)^{-1/2} z^{⊗j}`. -/
noncomputable def expFeature {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ ι) : Fock ι :=
  ⟨fun l => (a ^ ((l : ℝ) / 2) / Real.sqrt l.factorial) • tpow z l, by
    have hm := (memℓp_gaussFeat (half_pos ha) z).const_smul (Real.exp (a / 2 * ‖z‖ ^ 2))
    show Memℓp _ 2
    convert hm using 1
    funext l
    simp only [Pi.smul_apply, smul_smul, exp_mul_gaussFeatCoef]⟩

/-- The degree-`l` part of `q_a(z)` is `a^{l/2} (l!)^{-1/2} z^{⊗l}`. -/
theorem expFeature_apply {a : ℝ} (ha : 0 < a) (z : EuclideanSpace ℝ ι) (l : ℕ) :
    (expFeature ha z : ∀ l, TPow ι l) l = (a ^ ((l : ℝ) / 2) / Real.sqrt l.factorial) • tpow z l :=
  rfl

/-- **The kernel of `q_a`** (l.160): `⟨q_a(z), q_a(w)⟩ = e^{a⟨z, w⟩}`. -/
theorem inner_expFeature {a : ℝ} (ha : 0 < a) (z w : EuclideanSpace ℝ ι) :
    ⟪expFeature ha z, expFeature ha w⟫_ℝ = Real.exp (a * ⟪z, w⟫_ℝ) := by
  let ξ : EuclideanSpace ℝ ι → Fock ι := fun z =>
    ⟨fun l => gaussFeatCoef (a / 2) z l • tpow z l, memℓp_gaussFeat (half_pos ha) z⟩
  have hξ : IsGaussFeat (a / 2) ξ := fun _ _ => rfl
  have e : ∀ z, expFeature ha z = Real.exp (a / 2 * ‖z‖ ^ 2) • ξ z := by
    intro z
    apply lp.ext
    funext l
    rw [lp.coeFn_smul]
    simp only [Pi.smul_apply, smul_smul, ξ, exp_mul_gaussFeatCoef, expFeature]
  rw [e z, e w, real_inner_smul_left, real_inner_smul_right, hξ.inner_eq (half_pos ha),
    gaussKernel_def, ← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
  congr 1
  ring

/-- **A Gram-form fit is a fit in the feature space of `q_a`** (l.162–163): from `β` with
`K β = c` and `βᵀ K β ≤ M²`, the vector `w = ∑_j β_j q_a(p_j - p_x)` has `‖w‖ ≤ M` and
`⟨w, q_a(p_i - p_x)⟩ = c_i` for every `i`. -/
theorem exists_feature_of_hasExpFit {X : Type*} [Fintype X] {n : ℕ} {a : ℝ} (ha : 0 < a)
    {p : X → EuclideanSpace ℝ (Fin n)} {x : X} {c : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : HasExpFit a p x c M) :
    ∃ w : Fock (Fin n), ‖w‖ ≤ M ∧ ∀ i, ⟪w, expFeature ha (p i - p x)⟫_ℝ = c i := by
  obtain ⟨β, hK, hq⟩ := h
  refine ⟨∑ j, β j • expFeature ha (p j - p x), ?_, fun i => ?_⟩
  · have hsq : ‖∑ j, β j • expFeature ha (p j - p x)‖ ^ 2 ≤ M ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      refine le_trans (le_of_eq ?_) hq
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        inner_expFeature, dotProduct, mulVec, expGram_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm]
      ring
    exact abs_le_of_sq_le_sq' hsq hM |>.2
  · rw [sum_inner, ← hK]
    simp only [real_inner_smul_left, inner_expFeature, mulVec, dotProduct, expGram_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm]
    ring

/-- **The library's fits are the paper's fits** (l.168–170): for `a > 0` and `M ≥ 0`,
`HasExpFit a p x c M` holds exactly when some `w` in the feature space of `q_a`, of norm at most
`M`, has `⟨w, q_a(p_i - p_x)⟩ = c_i` for every row `i`. -/
theorem hasExpFit_iff_feature {X : Type*} [Fintype X] {n : ℕ} {a : ℝ} (ha : 0 < a)
    (p : X → EuclideanSpace ℝ (Fin n)) (x : X) (c : X → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    HasExpFit a p x c M ↔
      ∃ w : Fock (Fin n), ‖w‖ ≤ M ∧ ∀ i, ⟪w, expFeature ha (p i - p x)⟫_ℝ = c i :=
  ⟨exists_feature_of_hasExpFit ha hM, fun ⟨_, hw, hwf⟩ =>
    Construct.Bridge.hasExpFit_of_feature (fun _ _ => inner_expFeature ha _ _) hwf hw⟩

end CommunicationComplexity.SubpolyRank
