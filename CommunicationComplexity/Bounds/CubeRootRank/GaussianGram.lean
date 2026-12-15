import CommunicationComplexity.Bounds.CubeRootRank.GramExpansion
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The finite Gaussian Gram representation

The second early prototype of `docs/plans/CUBE_ROOT_RANK_PLAN.md`. Song–Zhang work in the
infinite direct sum of the tensor powers of `ℝ^d`, where the Gaussian features
`ξ_a(z) = e^{-a‖z‖²} ⊕_l (2a)^{l/2} z^{⊗l} / √(l!)` have Gram kernel
`g_a(z, w) = exp(-a ‖z - w‖²)`. This file checks that a finite realization suffices: for a
finite list of points `z : X → E` the features are the columns of the square root of the Gram
matrix, so the feature space is `ℝ^X`.

* `gaussGram a z` is positive semidefinite for `a ≥ 0` and positive definite for `a > 0` and
  distinct points (`gaussGram_posDef`). The proof picks a direction `u` on which the points have
  distinct inner products, bounds `c^T K^{∘m} c` below by `(∑ c_h ⟪z_h, u⟫^m)²` up to a factor,
  and finishes with a Vandermonde matrix.
* `gaussFeat a z = (gaussGram a z)^{1/2}`; its column `h` plays the role of `ξ_a(z_h)`.
* `interp a z S i` is the interpolation map `J_{i,a}` of the paper's "Gaussian interpolation
  maps", as an `X × ι` matrix; the rows of `S` are the vectors `s_h`. Because the features span
  `ℝ^X`, the interpolation equation `gaussFeat_mul_interp` has a unique solution, which is
  therefore the minimum-norm one. `GaussianFock.lean` builds the paper's feature map and
  `J_{i,a}` in the Hilbert direct sum of the tensor powers, and proves that `J_{i,a}` is `interp`
  followed by a linear isometry of `ℝ^X` into that space.
* The lemma "Comparison of two interpolation maps": the norm bounds `sq_le_interp` and
  `interp_le_of_affine` (part (b)), the factorization `interp_factor` (part (c)) and the
  monotonicity `interp_gram_antitone` (part (d)).
* Test vectors in a general feature space are replaced by positive semidefinite inequalities
  `y y^T ≤ κ · gaussGram a z`; `exists_mulVec_eq_of_vecMulVec_le` turns one into a vector `v`
  with `gaussFeat a z *ᵥ v = y` and `‖v‖² ≤ κ`. The degree-one test is
  `vecMulVec_le_gaussGram_affine` and the degree-two test of the lemma "Simultaneous
  conditional-variance bounds" is `vecMulVec_le_gaussGram_quadratic`.
* The truncation of that lemma: `gaussGramLow a z N` keeps the degrees below `N`; the remainder
  is positive semidefinite with diagonal at most the Poisson tail (`gaussGram_tail_diag_le`),
  which bounds the trace of the compression of `gaussGram a z` to the orthogonal complement of
  the low-degree part (`trace_compress_gaussGram_le`). The paper's matrix is the weighted
  `K = D G D` with `D = diag(√μ)`, and its projection is taken for the weighted low-degree part;
  that case is `trace_compress_weighted_le` and, for `K^{1/2}`, `sum_sq_sqrt_weighted_le`.

## The factorization

For scales `a > b > 0` put `c = ab/(a-b)`. The paper's space `H_b ⊗ H_{a-b}` becomes
`ℝ^(X × P)`, where `P = X × X ⊕ X` indexes one auxiliary list of points: `z_h - a z_i/(a-b)`
for `(h, i)` and `-b z_x/(a-b)` for `x`. With `Φ` the square root of the Gram matrix of this
list at scale `a - b`:

* `V_x u = u ⊗ Φ(·, x)` is an isometry, and it does not depend on `i`;
* `A_i^T` sends the feature at `z_h` of scale `a` to `ξ_b(z_h) ⊗ Φ(·, (h, i))`. By translation
  invariance these vectors have the Gram matrix of scale `a`, so `A_i A_i^T = 1`; `A_i` does
  not depend on `x`.

The completed square `gaussKernel_complete_square` gives
`g_c(z_i, z_x) J_{i,a} = A_i V_x J_{x,b}`. Neither `V_x` nor `A_i` depends on `S`.

## Out of scope

The rank bound for `gaussGramLow`, singular Gram matrices (repeated points) in the
conditional-variance lemma, and the first prototype of the plan.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder InnerProductSpace

variable {X : Type*} {E : Type*} [NormedAddCommGroup E]

/-! ### The kernel -/

/-- The Gaussian kernel `g_a(z, w) = exp(-a ‖z - w‖²)`. -/
noncomputable def gaussKernel (a : ℝ) (z w : E) : ℝ :=
  Real.exp (-(a * ‖z - w‖ ^ 2))

theorem gaussKernel_def (a : ℝ) (z w : E) :
    gaussKernel a z w = Real.exp (-(a * ‖z - w‖ ^ 2)) := rfl

theorem gaussKernel_self (a : ℝ) (z : E) : gaussKernel a z z = 1 := by
  simp [gaussKernel]

theorem gaussKernel_pos (a : ℝ) (z w : E) : 0 < gaussKernel a z w :=
  Real.exp_pos _

theorem gaussKernel_comm (a : ℝ) (z w : E) : gaussKernel a z w = gaussKernel a w z := by
  simp [gaussKernel, norm_sub_rev]

/-- Translation invariance. -/
theorem gaussKernel_sub_right (a : ℝ) (z w p : E) :
    gaussKernel a (z - p) (w - p) = gaussKernel a z w := by
  simp [gaussKernel]

theorem gaussKernel_add_scale (a b : ℝ) (z w : E) :
    gaussKernel (a + b) z w = gaussKernel a z w * gaussKernel b z w := by
  simp only [gaussKernel, ← Real.exp_add]
  congr 1
  ring

/-- The Gram matrix of the Gaussian features at the points `z`. -/
noncomputable def gaussGram (a : ℝ) (z : X → E) : Matrix X X ℝ :=
  of fun i j => gaussKernel a (z i) (z j)

theorem gaussGram_apply (a : ℝ) (z : X → E) (i j : X) :
    gaussGram a z i j = gaussKernel a (z i) (z j) := rfl

theorem gaussGram_isHermitian (a : ℝ) (z : X → E) : (gaussGram a z).IsHermitian := by
  ext i j
  simp [gaussGram_apply, gaussKernel_comm a (z i)]

variable [InnerProductSpace ℝ E]

/-- **Completing the square**: `b ‖z_h - z_x‖² + (a-b) ‖z_h - (a z_i - b z_x)/(a-b)‖²
= a ‖z_h - z_i‖² + c ‖z_i - z_x‖²` with `c = ab/(a-b)`, in kernel form. -/
theorem gaussKernel_complete_square {a b : ℝ} (hab : b < a) (zh zi zx : E) :
    gaussKernel b zh zx *
        gaussKernel (a - b) (zh - (a / (a - b)) • zi) ((-(b / (a - b))) • zx) =
      gaussKernel a zh zi * gaussKernel (a * b / (a - b)) zi zx := by
  have hne : a - b ≠ 0 := (sub_pos.2 hab).ne'
  have h1 : zh - zx = (zh - zi) + (zi - zx) := by abel
  have h2 : zh - (a / (a - b)) • zi - (-(b / (a - b))) • zx =
      (zh - zi) - (b / (a - b)) • (zi - zx) := by
    have : a / (a - b) = 1 + b / (a - b) := by
      field_simp
      ring
    rw [this]
    module
  simp only [gaussKernel, ← Real.exp_add]
  congr 1
  rw [h1, h2]
  generalize zh - zi = p, zi - zx = q
  rw [norm_add_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-! ### Quadratic forms and the Loewner order -/

theorem dotProduct_mulVec_le_of_le [Fintype X] {A B : Matrix X X ℝ} (h : A ≤ B) (c : X → ℝ) :
    c ⬝ᵥ A *ᵥ c ≤ c ⬝ᵥ B *ᵥ c := by
  have := (Matrix.le_iff.1 h).dotProduct_mulVec_nonneg c
  simpa [sub_mulVec, dotProduct_sub] using this

theorem le_of_forall_dotProduct_mulVec_le [Fintype X] {A B : Matrix X X ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : ∀ c : X → ℝ, c ⬝ᵥ A *ᵥ c ≤ c ⬝ᵥ B *ᵥ c) : A ≤ B := by
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub hA) fun c => ?_
  simpa [sub_mulVec, dotProduct_sub] using h c

theorem dotProduct_vecMulVec_mulVec [Fintype X] (y c : X → ℝ) :
    c ⬝ᵥ vecMulVec y y *ᵥ c = (c ⬝ᵥ y) ^ 2 := by
  rw [vecMulVec_mulVec]
  simp [dotProduct_smul, dotProduct_comm y c, sq]

theorem isHermitian_vecMulVec_self (y : X → ℝ) : (vecMulVec y y).IsHermitian := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

theorem vecMulVec_self_nonneg [Finite X] (y : X → ℝ) : 0 ≤ vecMulVec y y :=
  Matrix.nonneg_iff_posSemidef.2 (by simpa using posSemidef_vecMulVec_self_star y)

theorem dotProduct_hadamard_vecMulVec_mulVec [Fintype X] (e c : X → ℝ) (M : Matrix X X ℝ) :
    c ⬝ᵥ (vecMulVec e e ⊙ M) *ᵥ c = (c * e) ⬝ᵥ M *ᵥ (c * e) := by
  simp only [dotProduct, mulVec, hadamard_apply, vecMulVec_apply, Pi.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem hpow_smul (s : ℝ) (A : Matrix X X ℝ) (m : ℕ) : hpow (s • A) m = s ^ m • hpow A m := by
  ext i j
  simp [hpow_apply, mul_pow]

theorem hpow_vecMulVec (p q : X → ℝ) (m : ℕ) :
    hpow (vecMulVec p q) m = vecMulVec (p ^ m) (q ^ m) := by
  ext i j
  simp [hpow_apply, vecMulVec_apply, mul_pow]

theorem hpow_le_hpow [Finite X] {A B : Matrix X X ℝ} (hA : 0 ≤ A) (h : A ≤ B) (m : ℕ) :
    hpow A m ≤ hpow B m := by
  induction m with
  | zero =>
    have : hpow A 0 = hpow B 0 := by
      ext i j
      simp [hpow_apply]
    rw [this]
  | succ m ih =>
    rw [hpow_add, hpow_add, hpow_one, hpow_one]
    exact hadamard_le_hadamard (hpow_nonneg hA m) (hA.trans h) ih h

/-- The first terms of the entrywise exponential series are below the whole series. -/
theorem sum_range_le_expEnt [Finite X] {K : Matrix X X ℝ} (hK : 0 ≤ K) {s : ℝ} (hs : 0 ≤ s)
    (N : ℕ) :
    ∑ m ∈ Finset.range N, (s ^ m / (m.factorial : ℝ)) • hpow K m ≤ expEnt (s • K) :=
  sum_le_hasSum _ (fun m _ => smul_nonneg_of_nonneg (by positivity) (hpow_nonneg hK m))
    (hasSum_expEnt K s)

/-! ### The Gram matrix -/

/-- The Gram matrix in coordinates centred at `p`: a rank-one entrywise factor times the entrywise
exponential of the Gram matrix of inner products. -/
theorem gaussGram_eq_hadamard (a : ℝ) (z : X → E) (p : E) :
    gaussGram a z = vecMulVec (fun h => gaussKernel a (z h) p) (fun h => gaussKernel a (z h) p) ⊙
      expEnt ((2 * a) • gram ℝ fun h => z h - p) := by
  ext i j
  simp only [gaussGram_apply, hadamard_apply, vecMulVec_apply, expEnt_apply, Matrix.smul_apply,
    gram_apply, smul_eq_mul, gaussKernel, ← Real.exp_add]
  congr 1
  have : z i - z j = (z i - p) - (z j - p) := by abel
  rw [this, norm_sub_sq_real]
  ring

theorem gram_nonneg [Finite X] (z : X → E) : 0 ≤ gram ℝ z :=
  Matrix.nonneg_iff_posSemidef.2 (posSemidef_gram ℝ z)

theorem gaussGram_nonneg [Finite X] {a : ℝ} (ha : 0 ≤ a) (z : X → E) : 0 ≤ gaussGram a z := by
  rw [gaussGram_eq_hadamard a z 0]
  exact hadamard_nonneg (vecMulVec_self_nonneg _)
    (expEnt_smul_nonneg (gram_nonneg _) (by positivity))

theorem gaussGram_posSemidef [Finite X] {a : ℝ} (ha : 0 ≤ a) (z : X → E) :
    (gaussGram a z).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1 (gaussGram_nonneg ha z)

theorem dotProduct_gram_mulVec [Fintype X] (v : X → E) (c : X → ℝ) :
    c ⬝ᵥ gram ℝ v *ᵥ c = ‖∑ h, c h • v h‖ ^ 2 := by
  have := star_dotProduct_gram_mulVec (𝕜 := ℝ) v c c
  rw [star_trivial] at this
  rw [this, real_inner_self_eq_norm_sq]

/-- Cauchy–Schwarz: the rank-one matrix of the inner products with `u` is below `‖u‖²` times the
Gram matrix. -/
theorem vecMulVec_inner_le_gram [Fintype X] (v : X → E) (u : E) :
    vecMulVec (fun h => ⟪v h, u⟫_ℝ) (fun h => ⟪v h, u⟫_ℝ) ≤ (‖u‖ ^ 2) • gram ℝ v := by
  have hsm : 0 ≤ (‖u‖ ^ 2) • gram ℝ v := smul_nonneg_of_nonneg (sq_nonneg _) (gram_nonneg v)
  refine le_of_forall_dotProduct_mulVec_le (isHermitian_vecMulVec_self _)
    (Matrix.nonneg_iff_posSemidef.1 hsm).1 fun c => ?_
  rw [dotProduct_vecMulVec_mulVec, smul_mulVec, dotProduct_smul, dotProduct_gram_mulVec,
    smul_eq_mul]
  have h1 : c ⬝ᵥ (fun h => ⟪v h, u⟫_ℝ) = ⟪∑ h, c h • v h, u⟫_ℝ := by
    simp [dotProduct, sum_inner, inner_smul_left]
  rw [h1, mul_comm]
  have := abs_real_inner_le_norm (∑ h, c h • v h) u
  calc ⟪∑ h, c h • v h, u⟫_ℝ ^ 2 = |⟪∑ h, c h • v h, u⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖∑ h, c h • v h‖ * ‖u‖) ^ 2 := by gcongr
    _ = ‖∑ h, c h • v h‖ ^ 2 * ‖u‖ ^ 2 := by ring

/-! ### Strict positivity -/

/-- Finitely many nonzero vectors have a common direction with nonzero inner products. -/
theorem exists_inner_ne_zero (s : Finset E) (hs : ∀ v ∈ s, v ≠ 0) :
    ∃ u : E, ∀ v ∈ s, ⟪v, u⟫_ℝ ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert v s _ ih =>
    obtain ⟨u, hu⟩ := ih fun w hw => hs w (Finset.mem_insert_of_mem hw)
    have hv0 : v ≠ 0 := hs v (Finset.mem_insert_self v s)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert v s).image fun w => -⟪w, u⟫_ℝ / ⟪w, v⟫_ℝ)
    refine ⟨u + t • v, fun w hw h0 => ?_⟩
    rw [inner_add_right, inner_smul_right] at h0
    by_cases hwv : ⟪w, v⟫_ℝ = 0
    · rw [hwv, mul_zero, add_zero] at h0
      rcases Finset.mem_insert.1 hw with rfl | hws
      · exact hv0 (inner_self_eq_zero.1 hwv)
      · exact hu w hws h0
    · refine ht (Finset.mem_image.2 ⟨w, hw, ?_⟩)
      field_simp
      linarith

/-- Distinct points have distinct inner products with a suitable direction. -/
theorem exists_inner_injective [Finite X] {z : X → E} (hz : Function.Injective z) :
    ∃ u : E, Function.Injective fun h => ⟪z h, u⟫_ℝ := by
  classical
  cases nonempty_fintype X
  obtain ⟨u, hu⟩ := exists_inner_ne_zero
    ((Finset.univ.filter fun p : X × X => p.1 ≠ p.2).image fun p => z p.1 - z p.2) (by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      exact sub_ne_zero.2 fun h => (Finset.mem_filter.1 hp).2 (hz h))
  refine ⟨u, fun i j hij => ?_⟩
  by_contra hne
  refine hu (z i - z j) (Finset.mem_image.2 ⟨(i, j), by simpa using hne, rfl⟩) ?_
  rw [inner_sub_left]
  exact sub_eq_zero.2 hij

/-- **Strict positivity.** For `a > 0` and distinct points the Gaussian Gram matrix is positive
definite, so the Gaussian features at the points are linearly independent. -/
theorem gaussGram_posDef [Fintype X] {a : ℝ} (ha : 0 < a) {z : X → E}
    (hz : Function.Injective z) : (gaussGram a z).PosDef := by
  classical
  have hpsd := gaussGram_posSemidef ha.le z
  refine PosDef.of_dotProduct_mulVec_pos hpsd.1 fun x hx => ?_
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun h0 => hx ?_
  rw [star_trivial] at h0
  obtain ⟨u, hu⟩ := exists_inner_injective hz
  have hG : gaussGram a z = vecMulVec (fun h => gaussKernel a (z h) 0)
      (fun h => gaussKernel a (z h) 0) ⊙ expEnt ((2 * a) • gram ℝ z) := by
    simpa using gaussGram_eq_hadamard a z 0
  have hc0 : (x * fun h => gaussKernel a (z h) 0) ⬝ᵥ expEnt ((2 * a) • gram ℝ z) *ᵥ
      (x * fun h => gaussKernel a (z h) 0) = 0 := by
    rw [← dotProduct_hadamard_vecMulVec_mulVec, ← hG]
    exact h0.symm
  have hpow : ∀ m : ℕ, ∑ h, (x h * gaussKernel a (z h) 0) * ⟪z h, u⟫_ℝ ^ m = 0 := by
    intro m
    have h2 := dotProduct_mulVec_le_of_le
      (hpow_le_hpow (vecMulVec_self_nonneg _) (vecMulVec_inner_le_gram z u) m)
      (x * fun h => gaussKernel a (z h) 0)
    have h3 := dotProduct_mulVec_le_of_le
      (smul_hpow_le_expEnt (gram_nonneg z) (by positivity : (0 : ℝ) ≤ 2 * a) m le_rfl)
      (x * fun h => gaussKernel a (z h) 0)
    rw [hpow_vecMulVec, dotProduct_vecMulVec_mulVec, hpow_smul, smul_mulVec, dotProduct_smul,
      smul_eq_mul] at h2
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hc0] at h3
    have hq : (x * fun h => gaussKernel a (z h) 0) ⬝ᵥ hpow (gram ℝ z) m *ᵥ
        (x * fun h => gaussKernel a (z h) 0) ≤ 0 := by
      have hpos : 0 < (2 * a) ^ m / (m.factorial : ℝ) := by positivity
      by_contra hcon
      exact absurd h3 (not_le.2 (mul_pos hpos (not_le.1 hcon)))
    have h4 : ((x * fun h => gaussKernel a (z h) 0) ⬝ᵥ (fun h => ⟪z h, u⟫_ℝ) ^ m) ^ 2 ≤ 0 :=
      h2.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq)
    have h5 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (sq_nonneg _))
    simpa [dotProduct] using h5
  have hc : (fun k => x ((Fintype.equivFin X).symm k) *
      gaussKernel a (z ((Fintype.equivFin X).symm k)) 0) = 0 :=
    eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun k => ⟪z ((Fintype.equivFin X).symm k), u⟫_ℝ)
      (hu.comp (Fintype.equivFin X).symm.injective) fun i => by
        rw [← hpow i]
        exact Equiv.sum_comp (Fintype.equivFin X).symm
          fun h => (x h * gaussKernel a (z h) 0) * ⟪z h, u⟫_ℝ ^ (i : ℕ)
  funext h
  have h6 := congrFun hc (Fintype.equivFin X h)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply] at h6
  exact (mul_eq_zero.1 h6).resolve_right (gaussKernel_pos a (z h) 0).ne'

/-! ### Vectors below the Gram matrix -/

/-- If `y y^T ≤ κ G` for a positive definite `G`, then `y^T G⁻¹ y ≤ κ`. -/
theorem dotProduct_inv_mulVec_le [Fintype X] [DecidableEq X] {G : Matrix X X ℝ} (hG : G.PosDef)
    {y : X → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (h : vecMulVec y y ≤ κ • G) : y ⬝ᵥ G⁻¹ *ᵥ y ≤ κ := by
  have hu : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hG.isUnit
  have h1 := dotProduct_mulVec_le_of_le h (G⁻¹ *ᵥ y)
  rw [dotProduct_vecMulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul, mulVec_mulVec,
    Matrix.mul_nonsing_inv G hu, one_mulVec, dotProduct_comm (G⁻¹ *ᵥ y) y] at h1
  rcases (hG.inv.posSemidef.dotProduct_mulVec_nonneg y).eq_or_lt with h0 | hpos
  · rw [star_trivial] at h0
    rw [← h0]
    exact hκ
  · rw [star_trivial] at hpos
    by_contra hcon
    nlinarith [not_le.1 hcon]

/-- A test vector centred at `p`: an inequality for the entrywise exponential gives one for the
Gram matrix after multiplying by the Gaussian factors. -/
theorem vecMulVec_le_gaussGram_of_le [Finite X] {a : ℝ} (z : X → E) (p : E) {y : X → ℝ} {κ : ℝ}
    (h : vecMulVec y y ≤ κ • expEnt ((2 * a) • gram ℝ fun h => z h - p)) :
    vecMulVec (fun h => gaussKernel a (z h) p * y h) (fun h => gaussKernel a (z h) p * y h) ≤
      κ • gaussGram a z := by
  rw [gaussGram_eq_hadamard a z p]
  have h1 : vecMulVec (fun h => gaussKernel a (z h) p * y h)
      (fun h => gaussKernel a (z h) p * y h) =
      vecMulVec (fun h => gaussKernel a (z h) p) (fun h => gaussKernel a (z h) p) ⊙
        vecMulVec y y := by
    ext i j
    simp only [vecMulVec_apply, hadamard_apply]
    ring
  rw [h1, ← hadamard_smul]
  exact hadamard_le_hadamard_left (vecMulVec_self_nonneg _) h

/-- **The degree-one test vector.** The vector with entries `g_a(z_h, p) (α + ⟪z_h - p, q⟫)` is
represented in the feature space with squared norm at most `α² + ‖q‖²/(2a)`: in coordinates
centred at `p` it is the feature-space vector with components `α` and `q/√(2a)` in degrees zero
and one. -/
theorem vecMulVec_le_gaussGram_affine [Fintype X] {a : ℝ} (ha : 0 < a) (z : X → E) (p q : E)
    (α : ℝ) :
    vecMulVec (fun h => gaussKernel a (z h) p * (α + ⟪z h - p, q⟫_ℝ))
        (fun h => gaussKernel a (z h) p * (α + ⟪z h - p, q⟫_ℝ)) ≤
      (α ^ 2 + ‖q‖ ^ 2 / (2 * a)) • gaussGram a z := by
  have hκ : 0 ≤ α ^ 2 + ‖q‖ ^ 2 / (2 * a) := by positivity
  refine vecMulVec_le_gaussGram_of_le z p ?_
  set K := gram ℝ fun h => z h - p with hKdef
  have hK : 0 ≤ K := gram_nonneg _
  have hone : hpow K 0 = vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
    ext i j
    simp [hpow_apply, vecMulVec_apply]
  have hser : hpow K 0 + (2 * a) • K ≤ expEnt ((2 * a) • K) := by
    have := sum_range_le_expEnt hK (by positivity : (0 : ℝ) ≤ 2 * a) 2
    simpa [Finset.sum_range_succ, hpow_one] using this
  refine le_trans ?_ (smul_le_smul_of_le hκ hser)
  refine le_of_forall_dotProduct_mulVec_le (isHermitian_vecMulVec_self _) ?_ fun c => ?_
  · have h0 : 0 ≤ (α ^ 2 + ‖q‖ ^ 2 / (2 * a)) • (hpow K 0 + (2 * a) • K) :=
      smul_nonneg_of_nonneg hκ (add_nonneg (hpow_nonneg hK 0)
        (smul_nonneg_of_nonneg (by positivity) hK))
    exact (Matrix.nonneg_iff_posSemidef.1 h0).1
  · rw [dotProduct_vecMulVec_mulVec, smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add,
      smul_mulVec, dotProduct_smul, hone, dotProduct_vecMulVec_mulVec, hKdef,
      dotProduct_gram_mulVec, smul_eq_mul, smul_eq_mul]
    set U := ∑ h, c h • (z h - p)
    have h1 : c ⬝ᵥ (fun h => α + ⟪z h - p, q⟫_ℝ) = α * (c ⬝ᵥ fun _ => (1 : ℝ)) + ⟪U, q⟫_ℝ := by
      simp only [dotProduct, U, sum_inner, inner_smul_left, Finset.mul_sum, mul_add, mul_one,
        Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun h _ => mul_comm _ _
    rw [h1]
    generalize c ⬝ᵥ (fun _ => (1 : ℝ)) = σ
    have ht : ⟪U, q⟫_ℝ ^ 2 ≤ ‖U‖ ^ 2 * ‖q‖ ^ 2 := by
      have := abs_real_inner_le_norm U q
      calc ⟪U, q⟫_ℝ ^ 2 = |⟪U, q⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖U‖ * ‖q‖) ^ 2 := by gcongr
        _ = ‖U‖ ^ 2 * ‖q‖ ^ 2 := by ring
    have habs : |⟪U, q⟫_ℝ| ≤ ‖U‖ * ‖q‖ := abs_real_inner_le_norm U q
    generalize ⟪U, q⟫_ℝ = t at ht habs
    generalize ‖U‖ = N at ht habs
    generalize ‖q‖ = Q at ht habs
    have key : 2 * (2 * a * α * σ) * t ≤ (2 * a * α) ^ 2 * N ^ 2 + Q ^ 2 * σ ^ 2 := by
      have h2 : (2 * a * α * σ) * t ≤ |2 * a * α * σ| * (N * Q) :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      rw [abs_mul] at h2
      have h4 : 2 * (|2 * a * α| * |σ|) * (N * Q) ≤ (2 * a * α) ^ 2 * N ^ 2 + Q ^ 2 * σ ^ 2 := by
        rw [← sq_abs (2 * a * α), ← sq_abs σ]
        nlinarith [sq_nonneg (|2 * a * α| * N - |σ| * Q)]
      linarith
    rw [← sub_nonneg]
    have hid : (α ^ 2 + Q ^ 2 / (2 * a)) * (σ ^ 2 + 2 * a * N ^ 2) - (α * σ + t) ^ 2 =
        (N ^ 2 * Q ^ 2 - t ^ 2) +
          ((2 * a * α) ^ 2 * N ^ 2 + Q ^ 2 * σ ^ 2 - 2 * (2 * a * α * σ) * t) / (2 * a) := by
      field_simp
      ring
    rw [hid]
    exact add_nonneg (sub_nonneg.2 ht) (div_nonneg (sub_nonneg.2 key) (by positivity))

/-- **The degree-two test vector.** For points in `ℝ^ι` and a matrix `B`, the vector with entries
`g_a(z_h, p) ⟨B, (z_h - p)^{⊗2}⟩` is represented in the feature space with squared norm at most
`‖B‖_HS² / (2a²)`. At `a = 1/(2L)` this is `2L² ‖B‖_HS²`, the bound used for the conditional
variance. -/
theorem vecMulVec_le_gaussGram_quadratic {ι : Type*} [Fintype ι] [Fintype X] {a : ℝ} (ha : 0 < a)
    (z : X → EuclideanSpace ℝ ι) (p : EuclideanSpace ℝ ι) (B : Matrix ι ι ℝ) :
    vecMulVec (fun h => gaussKernel a (z h) p * ∑ k, ∑ l, B k l * ((z h - p) k * (z h - p) l))
        (fun h => gaussKernel a (z h) p * ∑ k, ∑ l, B k l * ((z h - p) k * (z h - p) l)) ≤
      ((∑ k, ∑ l, B k l ^ 2) / (2 * a ^ 2)) • gaussGram a z := by
  refine vecMulVec_le_gaussGram_of_le z p ?_
  set K := gram ℝ fun h => z h - p with hKdef
  have hK : 0 ≤ K := gram_nonneg _
  -- the second tensor powers, as vectors indexed by `ι × ι`
  let w : X → EuclideanSpace ℝ (ι × ι) := fun h =>
    WithLp.toLp 2 fun kl => (z h - p) kl.1 * (z h - p) kl.2
  let b : EuclideanSpace ℝ (ι × ι) := WithLp.toLp 2 fun kl => B kl.1 kl.2
  have hcs := vecMulVec_inner_le_gram w b
  have hgram : gram ℝ w = hpow K 2 := by
    ext i j
    simp only [gram_apply, hpow_apply, hKdef, w, PiLp.inner_apply, Fintype.sum_prod_type, sq,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp
    ring
  have hb : ‖b‖ ^ 2 = ∑ k, ∑ l, B k l ^ 2 := by
    simp [b, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hy : (fun h => ⟪w h, b⟫_ℝ) = fun h => ∑ k, ∑ l, B k l * ((z h - p) k * (z h - p) l) := by
    funext h
    simp [w, b, PiLp.inner_apply, Fintype.sum_prod_type]
  rw [hgram, hb, hy] at hcs
  refine hcs.trans ?_
  have h2 := smul_hpow_le_expEnt hK (by positivity : (0 : ℝ) ≤ 2 * a) 2 (β := 2 * a ^ 2)
    (by norm_num [Nat.factorial]; nlinarith [sq_nonneg a])
  have hB : 0 ≤ (∑ k, ∑ l, B k l ^ 2) / (2 * a ^ 2) := by positivity
  have h3 := smul_le_smul_of_le hB h2
  rwa [smul_smul, div_mul_cancel₀ _ (by positivity : (2 * a ^ 2 : ℝ) ≠ 0)] at h3

/-! ### The feature matrix -/

section Feat

variable [Fintype X] [DecidableEq X]

/-- The feature matrix: the positive square root of the Gram matrix. Its column `h` (equally its
row `h`) realizes the Gaussian feature `ξ_a(z_h)` in `ℝ^X`. -/
noncomputable def gaussFeat (a : ℝ) (z : X → E) : Matrix X X ℝ :=
  CFC.sqrt (gaussGram a z)

omit [InnerProductSpace ℝ E] in
theorem gaussFeat_def (a : ℝ) (z : X → E) : gaussFeat a z = CFC.sqrt (gaussGram a z) := rfl

theorem gaussFeat_mul_self {a : ℝ} (ha : 0 ≤ a) (z : X → E) :
    gaussFeat a z * gaussFeat a z = gaussGram a z :=
  CFC.sqrt_mul_sqrt_self _ (gaussGram_nonneg ha z)

omit [InnerProductSpace ℝ E] in
theorem gaussFeat_transpose (a : ℝ) (z : X → E) : (gaussFeat a z)ᵀ = gaussFeat a z := by
  have h := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (gaussGram a z))).1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

omit [InnerProductSpace ℝ E] in
theorem gaussFeat_comm (a : ℝ) (z : X → E) (i j : X) : gaussFeat a z i j = gaussFeat a z j i := by
  conv_lhs => rw [← gaussFeat_transpose a z]
  rfl

/-- The features have the Gaussian Gram kernel. -/
theorem sum_gaussFeat_mul {a : ℝ} (ha : 0 ≤ a) (z : X → E) (i j : X) :
    ∑ h, gaussFeat a z h i * gaussFeat a z h j = gaussKernel a (z i) (z j) := by
  rw [← gaussGram_apply, ← gaussFeat_mul_self ha z, mul_apply]
  exact Finset.sum_congr rfl fun h _ => by rw [gaussFeat_comm a z h i]

theorem isUnit_det_gaussFeat {a : ℝ} (ha : 0 < a) {z : X → E} (hz : Function.Injective z) :
    IsUnit (gaussFeat a z).det :=
  (Matrix.isUnit_iff_isUnit_det _).1
    ((CFC.isUnit_sqrt_iff _ (gaussGram_nonneg ha.le z)).2 (gaussGram_posDef ha hz).isUnit)

omit [InnerProductSpace ℝ E] in
theorem gaussFeat_inv_transpose (a : ℝ) (z : X → E) : ((gaussFeat a z)⁻¹)ᵀ = (gaussFeat a z)⁻¹ := by
  rw [transpose_nonsing_inv, gaussFeat_transpose]

/-- `‖R⁻¹ y‖² = y^T G⁻¹ y` for the feature matrix `R` and the Gram matrix `G = R²`. When `R` is
invertible (`a > 0` and distinct points), `R⁻¹ y` is the preimage of `y` under `R`; otherwise `⁻¹`
is Mathlib's total inverse and the identity has no such reading. -/
theorem dotProduct_gaussFeat_inv {a : ℝ} (ha : 0 ≤ a) (z : X → E) (y : X → ℝ) :
    ((gaussFeat a z)⁻¹ *ᵥ y) ⬝ᵥ ((gaussFeat a z)⁻¹ *ᵥ y) = y ⬝ᵥ (gaussGram a z)⁻¹ *ᵥ y := by
  rw [← gaussFeat_mul_self ha z, Matrix.mul_inv_rev, ← mulVec_mulVec, dotProduct_mulVec y,
    ← mulVec_transpose, gaussFeat_inv_transpose]

/-- **Test vectors in the finite feature space.** If `y y^T ≤ κ G` then `y` is the list of inner
products of the features with a vector of squared norm at most `κ`. -/
theorem exists_mulVec_eq_of_vecMulVec_le {a : ℝ} (ha : 0 < a) {z : X → E}
    (hz : Function.Injective z) {y : X → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : vecMulVec y y ≤ κ • gaussGram a z) :
    ∃ v : X → ℝ, gaussFeat a z *ᵥ v = y ∧ v ⬝ᵥ v ≤ κ := by
  refine ⟨(gaussFeat a z)⁻¹ *ᵥ y, ?_, ?_⟩
  · rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_gaussFeat ha hz), one_mulVec]
  · rw [dotProduct_gaussFeat_inv ha.le]
    exact dotProduct_inv_mulVec_le (gaussGram_posDef ha hz) hκ h

/-! ### The interpolation maps -/

variable {ι : Type*}

/-- The interpolation map `J_{i,a}` in the finite feature space `ℝ^X`. The rows of `S` are the
vectors `s_h`. -/
noncomputable def interp (a : ℝ) (z : X → E) (S : Matrix X ι ℝ) (i : X) : Matrix X ι ℝ :=
  (gaussFeat a z)⁻¹ * diagonal (fun h => gaussKernel a (z h) (z i)) * S

omit [InnerProductSpace ℝ E] in
theorem interp_def (a : ℝ) (z : X → E) (S : Matrix X ι ℝ) (i : X) :
    interp a z S i = (gaussFeat a z)⁻¹ * diagonal (fun h => gaussKernel a (z h) (z i)) * S := rfl

/-- **The interpolation equation**: `⟨ξ_a(z_h), J_{i,a} v⟩ = g_a(z_h, z_i) s_h^* v` for all `h`
and `v`, in matrix form. -/
theorem gaussFeat_mul_interp {a : ℝ} (ha : 0 < a) {z : X → E} (hz : Function.Injective z)
    (S : Matrix X ι ℝ) (i : X) :
    gaussFeat a z * interp a z S i = diagonal (fun h => gaussKernel a (z h) (z i)) * S := by
  rw [interp, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_gaussFeat ha hz), Matrix.one_mul]

/-- The interpolation equation has no other solution: the features span `ℝ^X`. -/
theorem eq_interp_of_gaussFeat_mul {a : ℝ} (ha : 0 < a) {z : X → E} (hz : Function.Injective z)
    (S : Matrix X ι ℝ) (i : X) {J : Matrix X ι ℝ}
    (h : gaussFeat a z * J = diagonal (fun h => gaussKernel a (z h) (z i)) * S) :
    J = interp a z S i := by
  rw [interp, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_gaussFeat ha hz), Matrix.one_mul]

omit [InnerProductSpace ℝ E] in
theorem interp_mulVec [Fintype ι] (a : ℝ) (z : X → E) (S : Matrix X ι ℝ) (i : X) (v : ι → ℝ) :
    interp a z S i *ᵥ v =
      (gaussFeat a z)⁻¹ *ᵥ fun h => gaussKernel a (z h) (z i) * (S *ᵥ v) h := by
  rw [interp, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext h
  rw [mulVec_diagonal]

/-- **Lower norm bound**: `(s_i^* v)² ≤ ‖J_{i,a} v‖²`. -/
theorem sq_le_interp [Fintype ι] {a : ℝ} (ha : 0 < a) {z : X → E} (hz : Function.Injective z)
    (S : Matrix X ι ℝ) (i : X) (v : ι → ℝ) :
    (S *ᵥ v) i ^ 2 ≤ (interp a z S i *ᵥ v) ⬝ᵥ (interp a z S i *ᵥ v) := by
  have h := congrFun (congrArg (· *ᵥ v) (gaussFeat_mul_interp ha hz S i)) i
  simp only [← mulVec_mulVec, mulVec_diagonal, gaussKernel_self, one_mul] at h
  rw [← h]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun h => gaussFeat a z i h)
    (interp a z S i *ᵥ v)
  have hone : ∑ h, gaussFeat a z i h ^ 2 = 1 := by
    have := sum_gaussFeat_mul ha.le z i i
    rw [gaussKernel_self] at this
    rw [← this]
    exact Finset.sum_congr rfl fun h _ => by rw [sq, gaussFeat_comm a z i h]
  rw [hone, one_mul] at hcs
  simpa [mulVec, dotProduct, sq] using hcs

/-- **Upper norm bound**, with a degree-one test vector: if `s_h^* v = α + ⟪z_h - z_i, q⟫` for all
`h`, then `‖J_{i,a} v‖² ≤ α² + ‖q‖²/(2a)`. In the paper `z_h = W s_h / 2`, so the hypothesis holds
with `α = s_i^* v` and `q = 2 W⁻¹ v`, and the bound is `(s_i^* v)² + 2 ‖W⁻¹ v‖²/a`. -/
theorem interp_le_of_affine [Fintype ι] {a : ℝ} (ha : 0 < a) {z : X → E}
    (hz : Function.Injective z) (S : Matrix X ι ℝ) (i : X) (v : ι → ℝ) (q : E) (α : ℝ)
    (h : ∀ h, (S *ᵥ v) h = α + ⟪z h - z i, q⟫_ℝ) :
    (interp a z S i *ᵥ v) ⬝ᵥ (interp a z S i *ᵥ v) ≤ α ^ 2 + ‖q‖ ^ 2 / (2 * a) := by
  rw [interp_mulVec, dotProduct_gaussFeat_inv ha.le]
  refine dotProduct_inv_mulVec_le (gaussGram_posDef ha hz) (by positivity) ?_
  simp only [h]
  exact vecMulVec_le_gaussGram_affine ha z (z i) q α

end Feat

/-! ### The factorization across scales -/

section Factor

variable [Fintype X] [DecidableEq X] {ι : Type*}

/-- The auxiliary list of points for scales `a > b`: `z_h - a z_i/(a-b)` for `(h, i)` and
`-b z_x/(a-b)` for `x`. -/
noncomputable def auxPoints (a b : ℝ) (z : X → E) : (X × X) ⊕ X → E :=
  Sum.elim (fun hi => z hi.1 - (a / (a - b)) • z hi.2) fun x => (-(b / (a - b))) • z x

/-- The isometry `V_x u = u ⊗ ξ_{a-b}(-b z_x/(a-b))`. -/
noncomputable def factorV (a b : ℝ) (z : X → E) (x : X) : Matrix (X × ((X × X) ⊕ X)) X ℝ :=
  of fun hp h' => if hp.1 = h' then gaussFeat (a - b) (auxPoints a b z) hp.2 (Sum.inr x) else 0

/-- The vectors `ξ_b(z_h) ⊗ ξ_{a-b}(z_h - a z_i/(a-b))`, as the columns of a matrix. -/
noncomputable def factorPsi (a b : ℝ) (z : X → E) (i : X) : Matrix (X × ((X × X) ⊕ X)) X ℝ :=
  of fun hp h => gaussFeat b z hp.1 h * gaussFeat (a - b) (auxPoints a b z) hp.2 (Sum.inl (h, i))

/-- The map `A_i`: its transpose sends the feature at `z_h` of scale `a` to column `h` of
`factorPsi a b z i`. -/
noncomputable def factorA (a b : ℝ) (z : X → E) (i : X) : Matrix X (X × ((X × X) ⊕ X)) ℝ :=
  (gaussFeat a z)⁻¹ * (factorPsi a b z i)ᵀ

theorem factorV_transpose_mul_self {a b : ℝ} (hab : b < a) (z : X → E) (x : X) :
    (factorV a b z x)ᵀ * factorV a b z x = 1 := by
  ext h₁ h₂
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [transpose_apply, factorV, of_apply]
  by_cases h12 : h₁ = h₂
  · subst h12
    rw [Finset.sum_eq_single h₁]
    · simp only [ite_true, one_apply_eq]
      rw [sum_gaussFeat_mul (sub_pos.2 hab).le, gaussKernel_self]
    · intro h _ hne
      simp [hne]
    · simp
  · rw [one_apply_ne h12]
    refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases h1 : h = h₁
    · have : ¬h = h₂ := fun h2 => h12 (h1.symm.trans h2)
      simp [this]
    · simp [h1]

/-- The columns of `factorPsi` have the Gram matrix of scale `a`: translation invariance and
`g_b · g_{a-b} = g_a`. -/
theorem factorPsi_transpose_mul_self {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) (z : X → E) (i : X) :
    (factorPsi a b z i)ᵀ * factorPsi a b z i = gaussGram a z := by
  ext h₁ h₂
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [transpose_apply, factorPsi, of_apply]
  have : ∀ h' q, gaussFeat b z h' h₁ * gaussFeat (a - b) (auxPoints a b z) q (Sum.inl (h₁, i)) *
      (gaussFeat b z h' h₂ * gaussFeat (a - b) (auxPoints a b z) q (Sum.inl (h₂, i))) =
      (gaussFeat b z h' h₁ * gaussFeat b z h' h₂) *
        (gaussFeat (a - b) (auxPoints a b z) q (Sum.inl (h₁, i)) *
          gaussFeat (a - b) (auxPoints a b z) q (Sum.inl (h₂, i))) := fun h' q => by ring
  simp only [this]
  rw [← Finset.sum_mul_sum, sum_gaussFeat_mul hb, sum_gaussFeat_mul (sub_pos.2 hab).le,
    gaussGram_apply]
  simp only [auxPoints, Sum.elim_inl]
  rw [gaussKernel_sub_right, ← gaussKernel_add_scale, add_sub_cancel]

theorem factorPsi_transpose_mul_factorV {a b : ℝ} (hab : b < a) (z : X → E) (i x : X) :
    (factorPsi a b z i)ᵀ * factorV a b z x =
      diagonal (fun h => gaussKernel (a - b) (z h - (a / (a - b)) • z i)
        ((-(b / (a - b))) • z x)) * gaussFeat b z := by
  ext h h''
  rw [mul_apply, Fintype.sum_prod_type, diagonal_mul]
  simp only [transpose_apply, factorPsi, factorV, of_apply]
  rw [Finset.sum_eq_single h'']
  · simp only [ite_true]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_gaussFeat_mul (sub_pos.2 hab).le, gaussFeat_comm b z h'' h, mul_comm]
    simp [auxPoints]
  · intro h' _ hne
    simp [hne]
  · simp

theorem factorA_mul_transpose_self {a b : ℝ} (hb : 0 < b) (hab : b < a) {z : X → E}
    (hz : Function.Injective z) (i : X) : factorA a b z i * (factorA a b z i)ᵀ = 1 := by
  have ha : 0 < a := hb.trans hab
  have hu := isUnit_det_gaussFeat ha hz
  rw [factorA, transpose_mul, transpose_transpose, gaussFeat_inv_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (factorPsi a b z i)ᵀ, factorPsi_transpose_mul_self hb.le hab,
    ← gaussFeat_mul_self ha.le, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
    Matrix.nonsing_inv_mul _ hu]

/-- A matrix with `A A^T = 1` is a contraction: `A^T A ≤ 1`. -/
theorem transpose_mul_self_le_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {A : Matrix m n ℝ} (h : A * Aᵀ = 1) : Aᵀ * A ≤ 1 := by
  rw [Matrix.le_iff]
  have hP : Aᵀ * A * (Aᵀ * A) = Aᵀ * A := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, h, Matrix.one_mul]
  have : (1 : Matrix n n ℝ) - Aᵀ * A = (1 - Aᵀ * A)ᴴ * (1 - Aᵀ * A) := by
    simp [conjTranspose_eq_transpose_of_trivial, transpose_mul, sub_mul, mul_sub, hP]
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

/-- **The factorization across scales.** For `a > b > 0` and `c = ab/(a-b)`,
`g_c(z_i, z_x) J_{i,a} = A_i V_x J_{x,b}` with `V_x = factorV a b z x` and
`A_i = factorA a b z i`. -/
theorem smul_interp_eq_factor {a b : ℝ} (hb : 0 < b) (hab : b < a) {z : X → E}
    (hz : Function.Injective z) (S : Matrix X ι ℝ) (i x : X) :
    gaussKernel (a * b / (a - b)) (z i) (z x) • interp a z S i =
      factorA a b z i * factorV a b z x * interp b z S x := by
  have hub := isUnit_det_gaussFeat hb hz
  symm
  calc factorA a b z i * factorV a b z x * interp b z S x
      = (gaussFeat a z)⁻¹ * ((factorPsi a b z i)ᵀ * factorV a b z x) *
          ((gaussFeat b z)⁻¹ * diagonal (fun h => gaussKernel b (z h) (z x)) * S) := by
        simp only [factorA, interp, Matrix.mul_assoc]
    _ = (gaussFeat a z)⁻¹ * (diagonal (fun h => gaussKernel (a - b) (z h - (a / (a - b)) • z i)
          ((-(b / (a - b))) • z x)) * (gaussFeat b z * (gaussFeat b z)⁻¹) *
          diagonal (fun h => gaussKernel b (z h) (z x))) * S := by
        rw [factorPsi_transpose_mul_factorV hab]
        simp only [Matrix.mul_assoc]
    _ = (gaussFeat a z)⁻¹ * (gaussKernel (a * b / (a - b)) (z i) (z x) •
          diagonal (fun h => gaussKernel a (z h) (z i))) * S := by
        rw [Matrix.mul_nonsing_inv _ hub, Matrix.mul_one, diagonal_mul_diagonal, ← diagonal_smul]
        congr 3
        funext h
        rw [mul_comm, gaussKernel_complete_square hab, Pi.smul_apply, smul_eq_mul, mul_comm]
    _ = gaussKernel (a * b / (a - b)) (z i) (z x) • interp a z S i := by
        rw [interp, Matrix.mul_smul, Matrix.smul_mul]

/-- **Comparison of two interpolation maps, part (c).** For `a > b > 0` and `c = ab/(a-b)` there
are isometries `V_x` and co-isometries `A_i` (so `A_i` is a contraction) with
`g_c(z_i, z_x) J_{i,a} = A_i V_x J_{x,b}`. `V_x` does not depend on `i`, `A_i` does not depend
on `x`, and neither depends on `S`. -/
theorem interp_factor {a b : ℝ} (hb : 0 < b) (hab : b < a) {z : X → E}
    (hz : Function.Injective z) :
    ∃ (V : X → Matrix (X × ((X × X) ⊕ X)) X ℝ) (A : X → Matrix X (X × ((X × X) ⊕ X)) ℝ),
      (∀ x, (V x)ᵀ * V x = 1) ∧ (∀ i, A i * (A i)ᵀ = 1) ∧ (∀ i, (A i)ᵀ * A i ≤ 1) ∧
        ∀ (S : Matrix X ι ℝ) (i x : X),
          gaussKernel (a * b / (a - b)) (z i) (z x) • interp a z S i = A i * V x * interp b z S x :=
  ⟨factorV a b z, factorA a b z, factorV_transpose_mul_self hab z,
    factorA_mul_transpose_self hb hab hz,
    fun i => transpose_mul_self_le_one (factorA_mul_transpose_self hb hab hz i),
    smul_interp_eq_factor hb hab hz⟩

/-- **Comparison of two interpolation maps, part (d).** `J_{i,a}^* J_{i,a} ≤ J_{i,b}^* J_{i,b}`
for `a > b > 0`. -/
theorem interp_gram_antitone [Finite ι] {a b : ℝ} (hb : 0 < b) (hab : b < a) {z : X → E}
    (hz : Function.Injective z) (S : Matrix X ι ℝ) (i : X) :
    (interp a z S i)ᵀ * interp a z S i ≤ (interp b z S i)ᵀ * interp b z S i := by
  have hf := smul_interp_eq_factor hb hab hz S i i
  rw [gaussKernel_self, one_smul] at hf
  have hV := factorV_transpose_mul_self hab z i
  have hA := transpose_mul_self_le_one (factorA_mul_transpose_self hb hab hz i)
  rw [Matrix.le_iff] at hA ⊢
  have key : (interp b z S i)ᵀ * interp b z S i - (interp a z S i)ᵀ * interp a z S i =
      (factorV a b z i * interp b z S i)ᴴ * (1 - (factorA a b z i)ᵀ * factorA a b z i) *
        (factorV a b z i * interp b z S i) := by
    rw [hf, conjTranspose_eq_transpose_of_trivial]
    simp only [transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (factorV a b z i)ᵀ (factorV a b z i), hV, Matrix.one_mul]
  rw [key]
  exact hA.conjTranspose_mul_mul_same _

end Factor

/-! ### Truncation of the feature series -/

/-- **The Poisson tail.** `e^{-t} ∑_{m > s} t^m/m! ≤ exp((e - 1) t - s)`, written without the
factor `e^{-t}`. -/
theorem exp_sub_sum_le {t : ℝ} (ht : 0 ≤ t) (s : ℕ) :
    Real.exp t - ∑ m ∈ Finset.range (s + 1), t ^ m / (m.factorial : ℝ) ≤
      Real.exp (Real.exp 1 * t - s) := by
  have hf : HasSum (fun m : ℕ => t ^ m / (m.factorial : ℝ)) (Real.exp t) := by
    have := NormedSpace.expSeries_div_hasSum_exp t
    rwa [← Real.exp_eq_exp_ℝ] at this
  have hlow : HasSum (fun m : ℕ => if m ∈ Finset.range (s + 1) then t ^ m / (m.factorial : ℝ)
      else 0) (∑ m ∈ Finset.range (s + 1), t ^ m / (m.factorial : ℝ)) := by
    have : HasSum (fun m : ℕ => if m ∈ Finset.range (s + 1) then t ^ m / (m.factorial : ℝ)
        else 0) (∑ m ∈ Finset.range (s + 1),
          if m ∈ Finset.range (s + 1) then t ^ m / (m.factorial : ℝ) else 0) :=
      hasSum_sum_of_ne_finset_zero fun m hm => by simp only [hm, ite_false]
    convert this using 1
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hm, ite_true]
  have hu : HasSum (fun m : ℕ => Real.exp (-(s : ℝ)) * ((Real.exp 1 * t) ^ m / (m.factorial : ℝ)))
      (Real.exp (-(s : ℝ)) * Real.exp (Real.exp 1 * t)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (Real.exp 1 * t)
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_left _
  have hle := hasSum_le (fun m => ?_) (hf.sub hlow) hu
  · rwa [← Real.exp_add, neg_add_eq_sub] at hle
  · by_cases hm : m ∈ Finset.range (s + 1)
    · simp only [hm, ite_true, sub_self]
      positivity
    · simp only [hm, ite_false, sub_zero]
      have hsm : (s : ℝ) ≤ m := by
        have h' : s + 1 ≤ m := not_lt.1 fun h => hm (Finset.mem_range.2 h)
        exact_mod_cast Nat.le_of_succ_le h'
      have h1 : 1 ≤ Real.exp (-(s : ℝ)) * Real.exp 1 ^ m := by
        rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc t ^ m / (m.factorial : ℝ) = 1 * (t ^ m / (m.factorial : ℝ)) := (one_mul _).symm
        _ ≤ Real.exp (-(s : ℝ)) * Real.exp 1 ^ m * (t ^ m / (m.factorial : ℝ)) := by gcongr
        _ = Real.exp (-(s : ℝ)) * ((Real.exp 1 * t) ^ m / (m.factorial : ℝ)) := by
          rw [mul_pow]
          ring

/-- The part of the Gram matrix coming from the feature components of degree below `N`. -/
noncomputable def gaussGramLow (a : ℝ) (z : X → E) (N : ℕ) : Matrix X X ℝ :=
  vecMulVec (fun h => gaussKernel a (z h) 0) (fun h => gaussKernel a (z h) 0) ⊙
    ∑ m ∈ Finset.range N, ((2 * a) ^ m / (m.factorial : ℝ)) • hpow (gram ℝ z) m

theorem gaussGramLow_nonneg [Finite X] {a : ℝ} (ha : 0 ≤ a) (z : X → E) (N : ℕ) :
    0 ≤ gaussGramLow a z N :=
  hadamard_nonneg (vecMulVec_self_nonneg _) (Finset.sum_nonneg fun m _ =>
    smul_nonneg_of_nonneg (by positivity) (hpow_nonneg (gram_nonneg z) m))

/-- The remainder of degree at least `N` is positive semidefinite. -/
theorem gaussGramLow_le [Finite X] {a : ℝ} (ha : 0 ≤ a) (z : X → E) (N : ℕ) :
    gaussGramLow a z N ≤ gaussGram a z := by
  have h := gaussGram_eq_hadamard a z 0
  simp only [sub_zero] at h
  rw [h]
  exact hadamard_le_hadamard_left (vecMulVec_self_nonneg _)
    (sum_range_le_expEnt (gram_nonneg z) (by positivity) N)

/-- **The truncation tail.** The diagonal entry at `i` of the remainder of degree above `s` is the
Poisson tail with mean `2a ‖z_i‖²`, at most `exp((e - 1) 2a ‖z_i‖² - s)`. -/
theorem gaussGram_tail_diag_le {a : ℝ} (ha : 0 ≤ a) (z : X → E) (s : ℕ) (i : X) :
    (gaussGram a z - gaussGramLow a z (s + 1)) i i ≤
      Real.exp ((Real.exp 1 - 1) * (2 * a * ‖z i‖ ^ 2) - s) := by
  have ht : 0 ≤ 2 * a * ‖z i‖ ^ 2 := by positivity
  have h1 := exp_sub_sum_le ht s
  have hlow : gaussGramLow a z (s + 1) i i = Real.exp (-(2 * a * ‖z i‖ ^ 2)) *
      ∑ m ∈ Finset.range (s + 1), (2 * a * ‖z i‖ ^ 2) ^ m / (m.factorial : ℝ) := by
    simp only [gaussGramLow, hadamard_apply, vecMulVec_apply, Matrix.sum_apply, Matrix.smul_apply,
      hpow_apply, gram_apply, real_inner_self_eq_norm_sq, smul_eq_mul, gaussKernel, sub_zero,
      ← Real.exp_add]
    congr 1
    · congr 1
      ring
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, mul_pow]
      ring
  rw [Matrix.sub_apply, gaussGram_apply, gaussKernel_self, hlow]
  have h2 : (1 : ℝ) - Real.exp (-(2 * a * ‖z i‖ ^ 2)) *
      ∑ m ∈ Finset.range (s + 1), (2 * a * ‖z i‖ ^ 2) ^ m / (m.factorial : ℝ) =
      Real.exp (-(2 * a * ‖z i‖ ^ 2)) * (Real.exp (2 * a * ‖z i‖ ^ 2) -
        ∑ m ∈ Finset.range (s + 1), (2 * a * ‖z i‖ ^ 2) ^ m / (m.factorial : ℝ)) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h2]
  calc Real.exp (-(2 * a * ‖z i‖ ^ 2)) * (Real.exp (2 * a * ‖z i‖ ^ 2) -
        ∑ m ∈ Finset.range (s + 1), (2 * a * ‖z i‖ ^ 2) ^ m / (m.factorial : ℝ))
      ≤ Real.exp (-(2 * a * ‖z i‖ ^ 2)) * Real.exp (Real.exp 1 * (2 * a * ‖z i‖ ^ 2) - s) := by
        gcongr
    _ = Real.exp ((Real.exp 1 - 1) * (2 * a * ‖z i‖ ^ 2) - s) := by
        rw [← Real.exp_add]
        congr 1
        ring

omit [NormedAddCommGroup E] in
/-- Compressing a positive semidefinite matrix by a complementary orthogonal projection does not
increase the trace. -/
theorem trace_compress_le [Fintype X] [DecidableEq X] {T P : Matrix X X ℝ} (hT : 0 ≤ T)
    (hPt : Pᵀ = P) (hP : P * P = P) : ((1 - P) * T * (1 - P)).trace ≤ T.trace := by
  have h1 : (1 - P) * (1 - P) = 1 - P := by
    simp [sub_mul, mul_sub, hP]
  have h2 : ((1 - P) * T * (1 - P)).trace = T.trace - (Pᴴ * T * P).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_sub,
      Matrix.mul_one, Matrix.trace_sub, conjTranspose_eq_transpose_of_trivial, hPt,
      Matrix.mul_assoc, Matrix.trace_mul_comm P, Matrix.mul_assoc, hP]
  rw [h2]
  have := ((Matrix.nonneg_iff_posSemidef.1 hT).conjTranspose_mul_mul_same P).trace_nonneg
  linarith

/-- **The truncation estimate.** If the orthogonal projection `P` contains the range of the
low-degree part of the Gram matrix `G`, then `tr((1-P) G (1-P)) ≤ ∑_i exp((e-1) 2a ‖z_i‖² - s)`.
The left-hand side is `‖R (1-P)‖_HS²` for the feature matrix `R`. -/
theorem trace_compress_gaussGram_le [Fintype X] [DecidableEq X] {a : ℝ} (ha : 0 ≤ a) (z : X → E)
    (s : ℕ) {P : Matrix X X ℝ} (hPt : Pᵀ = P) (hP : P * P = P)
    (hlow : gaussGramLow a z (s + 1) * (1 - P) = 0) :
    ((1 - P) * gaussGram a z * (1 - P)).trace ≤
      ∑ i, Real.exp ((Real.exp 1 - 1) * (2 * a * ‖z i‖ ^ 2) - s) := by
  have hsplit : (1 - P) * gaussGram a z * (1 - P) =
      (1 - P) * (gaussGram a z - gaussGramLow a z (s + 1)) * (1 - P) := by
    rw [Matrix.mul_sub (1 - P) (gaussGram a z) (gaussGramLow a z (s + 1)),
      Matrix.sub_mul ((1 - P) * gaussGram a z) ((1 - P) * gaussGramLow a z (s + 1)) (1 - P),
      Matrix.mul_assoc (1 - P) (gaussGramLow a z (s + 1)), hlow, Matrix.mul_zero, sub_zero]
  rw [hsplit]
  refine (trace_compress_le (sub_nonneg.2 (gaussGramLow_le ha z (s + 1))) hPt hP).trans ?_
  exact Finset.sum_le_sum fun i _ => gaussGram_tail_diag_le ha z s i

/-- The trace of the compression is the squared Hilbert–Schmidt norm of `R (1 - P)`. -/
theorem trace_compress_gaussGram_eq [Fintype X] [DecidableEq X] {a : ℝ} (ha : 0 ≤ a) (z : X → E)
    {P : Matrix X X ℝ} (hPt : Pᵀ = P) :
    ((1 - P) * gaussGram a z * (1 - P)).trace =
      ∑ i, ∑ j, (gaussFeat a z * (1 - P)) i j ^ 2 := by
  have h1 : (1 - P) * gaussGram a z * (1 - P) =
      (gaussFeat a z * (1 - P))ᵀ * (gaussFeat a z * (1 - P)) := by
    rw [transpose_mul, gaussFeat_transpose, transpose_sub, transpose_one, hPt,
      ← gaussFeat_mul_self ha z]
    simp only [Matrix.mul_assoc]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply (M := (gaussFeat a z * (1 - P))ᵀ), transpose_apply, sq]
  exact Finset.sum_comm

/-- **The weighted truncation estimate.** For weights `w` (in the paper `w_i = √μ_i`) and
`K = D G D` with `D = diag(w)`: if the orthogonal projection `P` contains the range of the
weighted low-degree part `D G_{≤s} D`, then
`tr((1-P) K (1-P)) ≤ ∑_i w_i² exp((e-1) 2a ‖z_i‖² - s)`. -/
theorem trace_compress_weighted_le [Fintype X] [DecidableEq X] {a : ℝ} (ha : 0 ≤ a) (z : X → E)
    (w : X → ℝ) (s : ℕ) {P : Matrix X X ℝ} (hPt : Pᵀ = P) (hP : P * P = P)
    (hlow : (vecMulVec w w ⊙ gaussGramLow a z (s + 1)) * (1 - P) = 0) :
    ((1 - P) * (vecMulVec w w ⊙ gaussGram a z) * (1 - P)).trace ≤
      ∑ i, w i ^ 2 * Real.exp ((Real.exp 1 - 1) * (2 * a * ‖z i‖ ^ 2) - s) := by
  have hKL : vecMulVec w w ⊙ gaussGramLow a z (s + 1) ≤ vecMulVec w w ⊙ gaussGram a z :=
    hadamard_le_hadamard_left (vecMulVec_self_nonneg _) (gaussGramLow_le ha z (s + 1))
  have hsplit : (1 - P) * (vecMulVec w w ⊙ gaussGram a z) * (1 - P) =
      (1 - P) * (vecMulVec w w ⊙ gaussGram a z - vecMulVec w w ⊙ gaussGramLow a z (s + 1)) *
        (1 - P) := by
    rw [Matrix.mul_sub (1 - P) (vecMulVec w w ⊙ gaussGram a z)
        (vecMulVec w w ⊙ gaussGramLow a z (s + 1)),
      Matrix.sub_mul ((1 - P) * (vecMulVec w w ⊙ gaussGram a z))
        ((1 - P) * (vecMulVec w w ⊙ gaussGramLow a z (s + 1))) (1 - P),
      Matrix.mul_assoc (1 - P) (vecMulVec w w ⊙ gaussGramLow a z (s + 1)), hlow, Matrix.mul_zero,
      sub_zero]
  rw [hsplit]
  refine (trace_compress_le (sub_nonneg.2 hKL) hPt hP).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (gaussGram_tail_diag_le ha z s i) (sq_nonneg (w i))
  simpa only [diag_apply, Matrix.sub_apply, hadamard_apply, vecMulVec_apply, ← sq, ← mul_sub]
    using h

/-- **The truncation estimate for the weighted square root** (the paper's
`‖R (I - P)‖_HS² ≤ exp((e-1) A - s)` with `R = K^{1/2}`): if `2a ‖z_i‖² ≤ A` for all `i` and the
squared weights sum to one, then `∑_{ij} (K^{1/2} (1-P))_{ij}² ≤ exp((e-1) A - s)`. Here `P` is
an orthogonal projection whose range contains the range of the weighted low-degree part
`vecMulVec w w ⊙ gaussGramLow a z (s + 1)` (hypothesis `hlow`). -/
theorem sum_sq_sqrt_weighted_le [Fintype X] [DecidableEq X] {a : ℝ} (ha : 0 ≤ a) (z : X → E)
    (w : X → ℝ) (hw : ∑ i, w i ^ 2 = 1) (s : ℕ) {P : Matrix X X ℝ} (hPt : Pᵀ = P)
    (hP : P * P = P) (hlow : (vecMulVec w w ⊙ gaussGramLow a z (s + 1)) * (1 - P) = 0) {A : ℝ}
    (hA : ∀ i, 2 * a * ‖z i‖ ^ 2 ≤ A) :
    ∑ i, ∑ j, (CFC.sqrt (vecMulVec w w ⊙ gaussGram a z) * (1 - P)) i j ^ 2 ≤
      Real.exp ((Real.exp 1 - 1) * A - s) := by
  have hK : 0 ≤ vecMulVec w w ⊙ gaussGram a z :=
    hadamard_nonneg (vecMulVec_self_nonneg _) (gaussGram_nonneg ha z)
  have hRt : (CFC.sqrt (vecMulVec w w ⊙ gaussGram a z))ᵀ =
      CFC.sqrt (vecMulVec w w ⊙ gaussGram a z) := by
    have h := (Matrix.nonneg_iff_posSemidef.1
      (CFC.sqrt_nonneg (vecMulVec w w ⊙ gaussGram a z))).1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hRR := CFC.sqrt_mul_sqrt_self (vecMulVec w w ⊙ gaussGram a z) hK
  have hM : (CFC.sqrt (vecMulVec w w ⊙ gaussGram a z) * (1 - P))ᵀ *
      (CFC.sqrt (vecMulVec w w ⊙ gaussGram a z) * (1 - P)) =
      (1 - P) * (vecMulVec w w ⊙ gaussGram a z) * (1 - P) := by
    rw [transpose_mul, transpose_sub, transpose_one, hPt, hRt]
    conv_rhs => rw [← hRR]
    simp only [Matrix.mul_assoc]
  have he : 0 ≤ Real.exp 1 - 1 := sub_nonneg.2 (Real.one_le_exp zero_le_one)
  calc ∑ i, ∑ j, (CFC.sqrt (vecMulVec w w ⊙ gaussGram a z) * (1 - P)) i j ^ 2
      = ((1 - P) * (vecMulVec w w ⊙ gaussGram a z) * (1 - P)).trace := by
        rw [← hM]
        simp only [Matrix.trace, Matrix.diag_apply,
          Matrix.mul_apply (M := (CFC.sqrt (vecMulVec w w ⊙ gaussGram a z) * (1 - P))ᵀ),
          transpose_apply, sq]
        exact Finset.sum_comm
    _ ≤ ∑ i, w i ^ 2 * Real.exp ((Real.exp 1 - 1) * (2 * a * ‖z i‖ ^ 2) - s) :=
        trace_compress_weighted_le ha z w s hPt hP hlow
    _ ≤ ∑ i, w i ^ 2 * Real.exp ((Real.exp 1 - 1) * A - s) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (sub_le_sub_right (mul_le_mul_of_nonneg_left (hA i) he) _))
          (sq_nonneg _)
    _ = Real.exp ((Real.exp 1 - 1) * A - s) := by rw [← Finset.sum_mul, hw, one_mul]

end CommunicationComplexity.CubeRootRank
