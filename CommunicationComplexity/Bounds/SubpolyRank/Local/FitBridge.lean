import CommunicationComplexity.Bounds.SubpolyRank.Local.Pins

/-!
# The bridge from the fits to the interpolation maps (the third claim of (6.2))

Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), §6, l.1158–1160:
at an anchor `x`, the fit of Lemma 2.1 to the targets `F_{iy} - F_{xy}` at the points `p_i`,
plus the constant `F_{xy}`, is a feasible vector for the interpolation map `J_{x,a}` at the
points `z_i = (p_i, R_i/√r)`. The paper does not spell this out; the milestone-0 referee
(`sec6-rectangle.md`, finding 6.2d, GAP-FIXABLE) supplied the step. This file proves the pinned
statement `FitBridge` (`Local/Pins.lean`):
`‖J_{x,a} v‖² ≤ ((S v)_x)² + M²` whenever the targets `(S v)_i - (S v)_x` have a fit of norm at
most `M` in Gram form (`HasExpFit`).

The proof is the Gram-form route of the pin's docstring. Write `K = K^{(p)}` for the matrix
`exp(a ⟨p_i - p_x, p_j - p_x⟩)` (`expGram a p x`) and `c = S v`.

* `vecMulVec_le_of_fit`: if `11ᵀ ⪯ K`, `1ᵀβ = 0` and `βᵀKβ ≤ M²`, then the vector
  `α1 + Kβ` has `(α1 + Kβ)(α1 + Kβ)ᵀ ⪯ (α² + M²) K`. With `N = K - 11ᵀ ⪰ 0` one has `Kβ = Nβ`,
  `βᵀNβ = βᵀKβ`, and Cauchy–Schwarz for the form `N` (`sq_dotProduct_mulVec_le`) together with
  Cauchy–Schwarz in the plane gives `(α uᵀ1 + uᵀNβ)² ≤ (α² + M²)((uᵀ1)² + uᵀNu)`.
* In `HasExpFit`, row `x` of `K` is all ones, so `(Kβ)_x = 0` forces `1ᵀβ = 0`, and
  `c = c_x 1 + Kβ`. The exponential series gives `11ᵀ ⪯ K` (`smul_hpow_le_expEnt`).
* `expGram_le_expEnt_locPts`: the Schur product theorem gives `K^{(p)} ⪯ K^{(z)}`, where
  `K^{(z)} = exp(a ⟨z_i - z_x, z_j - z_x⟩) = K^{(p)} ∘ K^{(s)}` and `11ᵀ ⪯ K^{(s)}`.
* `fitBridge`: `‖J_{x,a} v‖² = yᵀ Γ⁻¹ y` with `Γ = gaussGram (a/2) z` and
  `y_h = g(z_h, z_x) c_h` (`interp_mulVec`, `dotProduct_gaussFeat_inv`), and
  `Γ = D K^{(z)} D` for `D = diag(g(z_h, z_x))` (`vecMulVec_le_gaussGram_of_le`), so
  `dotProduct_inv_mulVec_le` and `gaussGram_posDef` finish, as in `interp_le_of_affine`.

In the referee's feature-space terms, `K^{(p)} ⪯ K^{(z)}` corresponds to the adjoint of the
embedding of the tensors of `ℝ^{n₀}` into those of `ℝ^{n₀+r}` mapping `q_a((p, s))` to `q_a(p)`;
the Lean proof works with the Gram matrices only and builds no feature space.
-/

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

namespace Basis

section Forms

variable {P : Type*} [Fintype P]

/-- **Cauchy–Schwarz for a positive semidefinite form**: `(uᵀNβ)² ≤ (uᵀNu)(βᵀNβ)`. -/
theorem sq_dotProduct_mulVec_le {N : Matrix P P ℝ} (hN : 0 ≤ N) (u β : P → ℝ) :
    (u ⬝ᵥ N *ᵥ β) ^ 2 ≤ (u ⬝ᵥ N *ᵥ u) * (β ⬝ᵥ N *ᵥ β) := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN
  have h : ∀ s t : P → ℝ, s ⬝ᵥ (star B * B) *ᵥ t = (B *ᵥ s) ⬝ᵥ (B *ᵥ t) := by
    intro s t
    rw [← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
  rw [h, h, h]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B *ᵥ u) (B *ᵥ β)
  simpa [dotProduct, sq] using this

/-- The plane inequality behind `vecMulVec_le_of_fit`: if `t² ≤ AB` with `A, B ≥ 0` and
`B ≤ M²`, then `(ασ + t)² ≤ (α² + M²)(σ² + A)`. -/
theorem sq_add_le_of_sq_le {α σ t A B M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hBM : B ≤ M ^ 2)
    (ht : t ^ 2 ≤ A * B) : (α * σ + t) ^ 2 ≤ (α ^ 2 + M ^ 2) * (σ ^ 2 + A) := by
  have h2 : (α * σ * t) ^ 2 ≤ (α ^ 2 * σ ^ 2) * (A * B) := by
    have := mul_le_mul_of_nonneg_left ht (sq_nonneg (α * σ))
    nlinarith
  have h3 : 4 * ((α ^ 2 * σ ^ 2) * (A * B)) ≤ (α ^ 2 * A + σ ^ 2 * B) ^ 2 := by
    nlinarith [sq_nonneg (α ^ 2 * A - σ ^ 2 * B)]
  have h4 : |2 * α * σ * t| ≤ α ^ 2 * A + σ ^ 2 * B :=
    abs_le_of_sq_le_sq (by nlinarith) (by positivity)
  have h5 := le_abs_self (2 * α * σ * t)
  have h6 := mul_nonneg (sub_nonneg.2 hBM) (add_nonneg (sq_nonneg σ) hA)
  nlinarith

/-- **A fit plus a constant is below the Gram matrix.** If the all-ones matrix is below `K`,
`1ᵀβ = 0` and `βᵀKβ ≤ M²`, then `(α1 + Kβ)(α1 + Kβ)ᵀ ⪯ (α² + M²) K`. -/
theorem vecMulVec_le_of_fit {K : Matrix P P ℝ}
    (hJ : vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) ≤ K) (α M : ℝ) (β : P → ℝ)
    (hβ1 : ∑ i, β i = 0) (hβM : β ⬝ᵥ K *ᵥ β ≤ M ^ 2) :
    vecMulVec (fun i => α + (K *ᵥ β) i) (fun i => α + (K *ᵥ β) i) ≤ (α ^ 2 + M ^ 2) • K := by
  set J : Matrix P P ℝ := vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) with hJdef
  set N := K - J with hNdef
  have hN : 0 ≤ N := sub_nonneg.2 hJ
  have hJ0 : 0 ≤ J := vecMulVec_self_nonneg _
  have hK0 : 0 ≤ K := hJ0.trans hJ
  have hKJN : K = J + N := by rw [hNdef]; abel
  have hJv : ∀ w : P → ℝ, J *ᵥ w = fun _ => ∑ i, w i := by
    intro w
    funext i
    simp [hJdef, mulVec, dotProduct, vecMulVec_apply]
  have hKβ : K *ᵥ β = N *ᵥ β := by
    rw [hKJN, add_mulVec, hJv, hβ1]
    funext i
    simp
  have hβN : β ⬝ᵥ N *ᵥ β ≤ M ^ 2 := by rwa [← hKβ]
  have hκ : 0 ≤ α ^ 2 + M ^ 2 := by positivity
  refine le_of_forall_dotProduct_mulVec_le (isHermitian_vecMulVec_self _)
    (Matrix.nonneg_iff_posSemidef.1 (smul_nonneg_of_nonneg hκ hK0)).1 fun u => ?_
  rw [dotProduct_vecMulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : u ⬝ᵥ (fun i => α + (K *ᵥ β) i) =
      α * (u ⬝ᵥ fun _ => (1 : ℝ)) + u ⬝ᵥ N *ᵥ β := by
    rw [hKβ]
    simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : u ⬝ᵥ K *ᵥ u = (u ⬝ᵥ fun _ => (1 : ℝ)) ^ 2 + u ⬝ᵥ N *ᵥ u := by
    rw [hKJN, add_mulVec, dotProduct_add, hJdef, dotProduct_vecMulVec_mulVec]
  rw [h1, h2]
  have hA : 0 ≤ u ⬝ᵥ N *ᵥ u := by
    simpa using (Matrix.nonneg_iff_posSemidef.1 hN).dotProduct_mulVec_nonneg u
  have hB : 0 ≤ β ⬝ᵥ N *ᵥ β := by
    simpa using (Matrix.nonneg_iff_posSemidef.1 hN).dotProduct_mulVec_nonneg β
  exact sq_add_le_of_sq_le hA hB hβN (sq_dotProduct_mulVec_le hN u β)

end Forms

/-! ### The Gram matrices at the points `p_i` and `z_i = (p_i, R_i/√r)` -/

section Points

variable {P : Type*} {n : ℕ} {κ : Type*} [Fintype κ]

omit [Fintype κ] in
/-- `K^{(p)}` is the entrywise exponential of `a` times the Gram matrix of the `p_i - p_x`. -/
theorem expGram_eq_expEnt (a : ℝ) (p : P → EuclideanSpace ℝ (Fin n)) (x : P) :
    expGram a p x = expEnt (a • gram ℝ fun h => p h - p x) := by
  ext i j
  simp [expGram_apply, expEnt_apply, gram_apply]

variable [Fintype P]

omit [Fintype κ] in
/-- The exponential series: the all-ones matrix is below `K^{(p)}` for `a ≥ 0`. -/
theorem vecMulVec_one_le_expGram {a : ℝ} (ha : 0 ≤ a) (p : P → EuclideanSpace ℝ (Fin n))
    (x : P) : vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) ≤ expGram a p x := by
  have h := smul_hpow_le_expEnt (gram_nonneg fun h => p h - p x) ha 0 (β := 1) (by simp)
  rw [one_smul] at h
  rw [expGram_eq_expEnt]
  convert h using 1
  ext i j
  simp [vecMulVec_apply, hpow_apply]

omit [Fintype κ] in
theorem expGram_nonneg {a : ℝ} (ha : 0 ≤ a) (p : P → EuclideanSpace ℝ (Fin n)) (x : P) :
    0 ≤ expGram a p x := by
  rw [expGram_eq_expEnt]
  exact expEnt_smul_nonneg (gram_nonneg _) ha

/-- The second block `R_i/√r` of the points `z_i`. -/
noncomputable def sndPts (S : Matrix P κ ℝ) (i : P) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun k => S i k / Real.sqrt (Fintype.card κ)

omit [Fintype P] in
/-- `⟨z_i - z_x, z_j - z_x⟩` splits over the two blocks of `z_i = (p_i, R_i/√r)`. -/
theorem inner_locPts_sub (p : P → EuclideanSpace ℝ (Fin n)) (S : Matrix P κ ℝ) (x i j : P) :
    ⟪locPts p S i - locPts p S x, locPts p S j - locPts p S x⟫_ℝ =
      ⟪p i - p x, p j - p x⟫_ℝ + ⟪sndPts S i - sndPts S x, sndPts S j - sndPts S x⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, PiLp.sub_apply, locPts_apply_inl,
    locPts_apply_inr, sndPts]

/-- **The Schur product comparison** `K^{(p)} ⪯ K^{(z)}`: the Gram matrix at the points
`z_i = (p_i, R_i/√r)` is `K^{(p)} ∘ K^{(s)}`, and `11ᵀ ⪯ K^{(s)}`. -/
theorem expGram_le_expEnt_locPts {a : ℝ} (ha : 0 ≤ a) (p : P → EuclideanSpace ℝ (Fin n))
    (S : Matrix P κ ℝ) (x : P) :
    expGram a p x ≤ expEnt (a • gram ℝ fun h => locPts p S h - locPts p S x) := by
  set G := gram ℝ fun h => sndPts S h - sndPts S x with hG
  have hsplit : expEnt (a • gram ℝ fun h => locPts p S h - locPts p S x) =
      expGram a p x ⊙ expEnt (a • G) := by
    ext i j
    simp only [expEnt_apply, hadamard_apply, Matrix.smul_apply, gram_apply, expGram_apply,
      smul_eq_mul, hG, inner_locPts_sub, mul_add, Real.exp_add]
  have hone : expGram a p x ⊙ hpow G 0 = expGram a p x := by
    ext i j
    simp [hpow_apply]
  have h1 := smul_hpow_le_expEnt (gram_nonneg fun h => sndPts S h - sndPts S x) ha 0 (β := 1)
    (by simp)
  rw [one_smul, ← hG] at h1
  rw [hsplit]
  calc expGram a p x = expGram a p x ⊙ hpow G 0 := hone.symm
    _ ≤ expGram a p x ⊙ expEnt (a • G) := hadamard_le_hadamard_left (expGram_nonneg ha p x) h1

end Points

end Basis

/-- **The bridge from the fits to the interpolation maps** (the third claim of (6.2),
l.1158–1160; the referee's 6.2d). For distinct points `z_i = (p_i, S_i/√r)`, `a > 0` and a fit
of norm at most `M` (in Gram form, at the points `p_i`) to the targets `(S v)_i - (S v)_x`,
`‖J_{x,a} v‖² ≤ ((S v)_x)² + M²`. The hypothesis `0 ≤ M` of the pin is not used. -/
theorem fitBridge : FitBridge := by
  intro P _ _ n κ _ p S hz a M ha _ v x hfit
  obtain ⟨β, hβ, hβM⟩ := hfit
  set z := locPts p S with hzdef
  set c := S *ᵥ v with hcdef
  set K := expGram a p x with hKdef
  have hKx : ∀ j, K x j = 1 := by
    intro j
    simp [hKdef, expGram_apply]
  have hβ1 : ∑ i, β i = 0 := by
    have h := congrFun hβ x
    simp only [sub_self] at h
    rw [← h]
    simp [mulVec, dotProduct, hKx]
  have hc : c = fun i => c x + (K *ᵥ β) i := by
    funext i
    rw [hβ]
    ring
  have hmain :=
    Basis.vecMulVec_le_of_fit (Basis.vecMulVec_one_le_expGram ha.le p x) (c x) M β hβ1 hβM
  rw [← hc] at hmain
  have hle : vecMulVec c c ≤
      (c x ^ 2 + M ^ 2) • expEnt ((2 * (a / 2)) • gram ℝ fun h => z h - z x) := by
    rw [show 2 * (a / 2) = a by ring]
    exact hmain.trans
      (smul_le_smul_of_le (by positivity) (Basis.expGram_le_expEnt_locPts ha.le p S x))
  rw [jmap_def, interp_mulVec, dotProduct_gaussFeat_inv (by positivity)]
  refine dotProduct_inv_mulVec_le (gaussGram_posDef (by positivity) hz) (by positivity) ?_
  exact vecMulVec_le_gaussGram_of_le z (z x) hle

end CommunicationComplexity.SubpolyRank.Local
