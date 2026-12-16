import CommunicationComplexity.Bounds.SubpolyRank.Samples.CompareSpectral

/-!
# §5.5 (comparing the two experiments): the two sides of (5.7)

The two estimates that §5.5 of Luo's *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon
2612.02635v1) compares, for `B = A Π` (`bMat`, line 1092), `w_i = (ξ_i ⊗ υ_i)^{⊗2t}` and the
projections `U = uProj`, `V = vProj` of `CompareSpectral`.

* `lower_label`, the lower bound (lines 1091–1094): for a label with a witness, `q = q_i`,
  `w = w_i` and a contraction `V`, if `(1 - (l/t)²)^{1 - δ⁻¹} (2‖w - V w‖² + 2‖w - U w‖²) ≤ 1/4`
  (hypothesis `herr`), then `1/4 ≤ δ^{-l} ‖B V U w‖²`. The factor `(1 - (l/t)²)^{1 - δ⁻¹}`
  bounds `‖B^* q‖² = ‖Π q‖²` by the pin `SymmBound`. The paper (lines 1090–1093) states
  `log ‖B^* q_i‖ ≤ O(κ^{1/128})` and `‖w_i - V U w_i‖ ≤ C exp(-c h/(L₀ √t))`; we keep the explicit
  product, and the caller (`conc_bound`) shows it is at most `1/4`.
* `upper_bound`, the upper bound (lines 1095–1101):
  `E_π ‖B V U w_i‖² ≤ (1 - ε)^{-2t} θ φ⁻¹ E_{π,π} (f(i, j) + 2ε)^l`. The trace `tr(B Σ Bᵀ)` is
  computed in the Gram decomposition `Σ = E_{i,j} ∑_K g g^T` of `R_t ⊗ R_t` (`trace_V`): it
  equals `∑_{i,j} π_i π_j ∑_K ‖B (G^{(i)}_{K₁} ⊗ G^{(j)}_{K₂})‖²`.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Compare

open Matrix

section Eig

variable {Z W : Type} [Fintype Z] [Fintype W] [DecidableEq W]

theorem eig_nonneg (π : FinDist Z) (z : Z → W → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (s : ℕ)
    (k : Fin s → W) : 0 ≤ (isHermitian_mixPow π z ε s).eigenvalues k := by
  rw [eigenvalue_eq_quad]
  refine le_trans ?_ (quad_mixPow_ge_floor π z hε0 hε1 s _)
  have := dot_self_nonneg (fun x => evec (isHermitian_mixPow π z ε s) x k)
  positivity

theorem lamV_nonneg (π : FinDist Z) (z : Z → W → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : ℕ) (m : (Fin t → W) × (Fin t → W)) : 0 ≤ lamV π z ε t m :=
  mul_nonneg (eig_nonneg π z hε0 hε1 t m.1) (eig_nonneg π z hε0 hε1 t m.2)

/-- **`Σ = R_t ⊗ R_t` in the Gram decomposition**: `Σ = E_{i,j} ∑_K g_{ijK} g_{ijK}ᵀ`. -/
theorem kron_gram (π : FinDist Z) (z : Z → W → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (t : ℕ)
    (x y : (Fin t → W) × (Fin t → W)) :
    mixPow π z ε t x.1 y.1 * mixPow π z ε t x.2 y.2 =
      ∑ p : (Z × Z) × ((Fin t → Option W) × (Fin t → Option W)),
        π.prob p.1.1 * π.prob p.1.2 *
          (gpair ε (z p.1.1) (z p.1.2) p.2 x * gpair ε (z p.1.1) (z p.1.2) p.2 y) := by
  rw [mixPow_eq_gram π z hε0 hε1, mixPow_eq_gram π z hε0 hε1, Fintype.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.prodProdProdComm _ _ _ _) _ _ fun q => ?_
  simp only [Equiv.prodProdProdComm_apply, gpair_apply]
  ring

/-- **`tr(B Σ Bᵀ)` in the two decompositions of `Σ`** (line 1097). -/
theorem trace_V (π : FinDist Z) (z : Z → W → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (t : ℕ)
    (B : Matrix ((Fin t → W) × (Fin t → W)) ((Fin t → W) × (Fin t → W)) ℝ) :
    ∑ m, lamV π z ε t m * ((B *ᵥ fun x => eV π z ε t x m) ⬝ᵥ (B *ᵥ fun x => eV π z ε t x m)) =
      ∑ p : (Z × Z) × ((Fin t → Option W) × (Fin t → Option W)), π.prob p.1.1 * π.prob p.1.2 *
        ((B *ᵥ gpair ε (z p.1.1) (z p.1.2) p.2) ⬝ᵥ (B *ᵥ gpair ε (z p.1.1) (z p.1.2) p.2)) := by
  set S : (Fin t → W) × (Fin t → W) → (Fin t → W) × (Fin t → W) → ℝ :=
    fun x y => mixPow π z ε t x.1 y.1 * mixPow π z ε t x.2 y.2 with hSdef
  have hK : ∀ x y, S x y = ∑ m, lamV π z ε t m * (eV π z ε t x m * eV π z ε t y m) :=
    fun x y => kron_kernel (isHermitian_mixPow π z ε t).eigenvalues
      (evec (isHermitian_mixPow π z ε t)) (mixPow π z ε t)
      (spectral_entry (isHermitian_mixPow π z ε t)) x y
  have h1 := sum_norm_sq_of_kernel S (lamV π z ε t) (fun m x => eV π z ε t x m) hK B
  have h2 := sum_norm_sq_of_kernel S
    (fun p : (Z × Z) × ((Fin t → Option W) × (Fin t → Option W)) => π.prob p.1.1 * π.prob p.1.2)
    (fun p => gpair ε (z p.1.1) (z p.1.2) p.2) (kron_gram π z hε0 hε1 t) B
  exact h1.trans h2.symm

end Eig

section Bounds

variable {Z : Type} [Fintype Z] {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
  [DecidableEq β]

/-- The vectors `z_i = ξ_i ⊗ υ_i`. -/
def zv (ξ : Z → α → ℝ) (υ : Z → β → ℝ) : Z → α × β → ℝ := fun i => tv (ξ i) (υ i)

/-- **The matrix `B = A Π`** of line 1092. -/
noncomputable def bMat (t l : ℕ) (P : Matrix (α × β) (α × β) ℝ) :
    Matrix ((Fin t → α × β) × (Fin t → α × β)) ((Fin t → α × β) × (Fin t → α × β)) ℝ :=
  aMat l P * symmMat t

/-- **The lower bound for one label** (lines 1091–1094). -/
theorem lower_label (hS : SymmBound) {P : Matrix (α × β) (α × β) ℝ} (hs : Pᵀ = P) {δ : ℝ}
    {ξ : α → ℝ} {υ : β → ℝ} {C : Matrix α β ℝ} (hw : IsWitness δ P ξ υ C) {t l : ℕ}
    (hlt : l < t)
    (U V : Matrix ((Fin t → α × β) × (Fin t → α × β)) ((Fin t → α × β) × (Fin t → α × β)) ℝ)
    (hV : ∀ x, (V *ᵥ x) ⬝ᵥ (V *ᵥ x) ≤ x ⬝ᵥ x)
    (herr : (1 - ((l : ℝ) / t) ^ 2) ^ (1 - δ⁻¹) *
      (2 * ((wvec t (tv ξ υ) - V *ᵥ wvec t (tv ξ υ)) ⬝ᵥ (wvec t (tv ξ υ) - V *ᵥ wvec t (tv ξ υ)))
        + 2 * ((wvec t (tv ξ υ) - U *ᵥ wvec t (tv ξ υ)) ⬝ᵥ
          (wvec t (tv ξ υ) - U *ᵥ wvec t (tv ξ υ)))) ≤ 1 / 4) :
    1 / 4 ≤ δ⁻¹ ^ l * ((bMat t l P *ᵥ (V *ᵥ (U *ᵥ wvec t (tv ξ υ)))) ⬝ᵥ
      (bMat t l P *ᵥ (V *ᵥ (U *ᵥ wvec t (tv ξ υ))))) := by
  set q := qvec t l ξ υ C with hq
  set w := wvec t (tv ξ υ) with hwdef
  have hy : ∀ x, q ⬝ᵥ bMat t l P *ᵥ x = symmT t q ⬝ᵥ x := fun x => by
    rw [bMat, ← mulVec_mulVec, symmMat_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      transpose_aMat l hs, aMat_mulVec_qvec l ξ υ hw.proj, dot_symmT]
  have h1 : symmT t q ⬝ᵥ w = 1 := by
    rw [dot_symmT]
    have : symmT t w = w := symmT_wvec (tv ξ υ)
    rw [this]
    exact dot_qvec_wvec l hw.xi_unit hw.ups_unit hw.map_ups
  have hyy := hS α β ξ υ C hw.xi_unit hw.ups_unit hw.map_ups hw.map_xi hw.op_le t l hlt δ⁻¹
    hw.frob_le
  have hE : 0 ≤ 2 * ((w - V *ᵥ w) ⬝ᵥ (w - V *ᵥ w)) + 2 * ((w - U *ᵥ w) ⬝ᵥ (w - U *ᵥ w)) := by
    have := dot_self_nonneg (w - V *ᵥ w)
    have := dot_self_nonneg (w - U *ᵥ w)
    positivity
  have hchain := lower_chain (bMat t l P) U V q (symmT t q) w hy hV h1
    (le_trans (mul_le_mul_of_nonneg_right hyy hE) herr)
  have hqq := dot_qvec_le (t := t) l hlt.le hw.xi_unit hw.ups_unit hw.frob_le
  set v := bMat t l P *ᵥ (V *ᵥ (U *ᵥ w))
  have hcs := dot_sq_le q v
  have hv0 := dot_self_nonneg v
  have h2 : (q ⬝ᵥ v) ^ 2 ≤ δ⁻¹ ^ l * (v ⬝ᵥ v) :=
    hcs.trans (mul_le_mul_of_nonneg_right hqq hv0)
  nlinarith

/-- `∑_m λ_m ‖B f_m‖² ≤ E_{π,π} (f(i, j) + 2ε)^l` (lines 1097–1099). -/
theorem sum_trace_le [Nonempty (α × β)] (π : FinDist Z) {P : Matrix (α × β) (α × β) ℝ}
    (hs : Pᵀ = P) (hi : P * P = P) {ξ : Z → α → ℝ} {υ : Z → β → ℝ}
    (hunit : ∀ i, 0 < π.prob i → ξ i ⬝ᵥ ξ i = 1 ∧ υ i ⬝ᵥ υ i = 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {t l : ℕ} (hl : l ≤ t) :
    ∑ m, lamV π (zv ξ υ) ε t m * ((bMat t l P *ᵥ fun x => eV π (zv ξ υ) ε t x m) ⬝ᵥ
      (bMat t l P *ᵥ fun x => eV π (zv ξ υ) ε t x m)) ≤
      ∑ i, ∑ j, π.prob i * π.prob j * (pairResp P (ξ i) (υ j) + 2 * ε) ^ l := by
  rw [trace_V π _ hε0 hε1 t, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  rcases (π.nonneg i).lt_or_eq with hi' | hi'
  · rcases (π.nonneg j).lt_or_eq with hj' | hj'
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (π.nonneg i) (π.nonneg j))
      simp only [bMat, ← mulVec_mulVec, symmMat_mulVec]
      exact (sum_norm_symm_le _ ε _ _).trans (sum_norm_aMat_gpair_le l hl hs hi hε0 hε1
        (hunit i hi').1 (hunit i hi').2 (hunit j hj').1 (hunit j hj').2)
    · rw [← hj']
      simp
  · rw [← hi']
    simp

/-- **The upper bound** (lines 1095–1101):
`E_π ‖B V U w_i‖² ≤ (1 - ε)^{-2t} θ φ⁻¹ E_{π,π} (f(i, j) + 2ε)^l`. -/
theorem upper_bound [Nonempty (α × β)] (π : FinDist Z) {P : Matrix (α × β) (α × β) ℝ}
    (hs : Pᵀ = P) (hi : P * P = P) {ξ : Z → α → ℝ} {υ : Z → β → ℝ}
    (hunit : ∀ i, 0 < π.prob i → ξ i ⬝ᵥ ξ i = 1 ∧ υ i ⬝ᵥ υ i = 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) {t l : ℕ} (hl : l ≤ t) {θ φ : ℝ} (hθ : 0 ≤ θ) (hφ : 0 < φ) :
    ∑ i, π.prob i * ((bMat t l P *ᵥ (vProj π (zv ξ υ) ε t φ *ᵥ
        (uProj π (zv ξ υ) ε t θ *ᵥ wvec t (zv ξ υ i)))) ⬝ᵥ
      (bMat t l P *ᵥ (vProj π (zv ξ υ) ε t φ *ᵥ (uProj π (zv ξ υ) ε t θ *ᵥ wvec t (zv ξ υ i))))) ≤
      ((1 - ε) ^ (t + t))⁻¹ * θ / φ *
        ∑ i, ∑ j, π.prob i * π.prob j * (pairResp P (ξ i) (υ j) + 2 * ε) ^ l := by
  have hc : 0 ≤ ((1 - ε) ^ (t + t))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  refine (upper_chain (fun i => π.prob i) (fun i => wvec t (zv ξ υ i))
    (eU_mul_transpose π (zv ξ υ) ε t) (transpose_mul_eU π (zv ξ υ) ε t)
    (isHermitian_mixPow π (zv ξ υ) ε (t + t)).eigenvalues hc hθ
    (unmixed_U π (zv ξ υ) hε0 hε1 t) (eV_mul_transpose π (zv ξ υ) ε t)
    (transpose_mul_eV π (zv ξ υ) ε t) (lamV π (zv ξ υ) ε t)
    (lamV_nonneg π (zv ξ υ) hε0 hε1.le t) hφ (bMat t l P)).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_trace_le π hs hi hunit hε0 hε1.le hl)
    (div_nonneg (mul_nonneg hc hθ) hφ.le)

end Bounds

end CommunicationComplexity.SubpolyRank.Samples.Compare
