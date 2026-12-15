import CommunicationComplexity.Bounds.CubeRootRank.RegularMarginal

/-!
# Singular coordinates, coefficient lists and the mixed identity

This file formalizes Song–Zhang's Definition "Singular coordinates and coefficient lists" and
their Lemma "The mixed identity" (Section "Simultaneous tensor estimates for row or column
differences").

## Setting

`X`, `Y` are finite types, `S : X → Y → ℤ`, `μ : X → ℝ`, `ν : Y → ℝ` and `r : ℕ`.

* `SingularCoords S μ ν r` is the data of a weighted singular expansion: positive numbers
  `σ_k`, vectors `u_x, v_y ∈ ℝ^r` with `S(x, y) = ∑_k u_x(k) σ_k v_y(k) = u_x^T Σ v_y`,
  `E_μ[u u^T] = E_ν[v v^T] = I`, where `S` has entries `±1` and `μ`, `ν` are positive
  probability laws.
* For one margin, with vectors `w : Ω → Fin r → ℝ` (`w = u` on the rows, `w = v` on the
  columns), an anchor `x` and coefficients `c : Ω → ℝ`:
  `diffVec σ w x t = Σ (w_x - w_t) / 2` (the paper's `a_{xt}`, `b_{yz}`),
  `coefVec σ w x c = ∑_t c_t a_{xt}` (the paper's `B_{xi}`, `C_{yj}` for the `i`-th
  coefficient function of a list), `coefMat σ w x c = ∑_t c_t a_{xt} a_{xt}^T` (the paper's
  `A_{xi}`, `D_{yj}`). For a list `c : I → Ω → ℝ`, `coefRows σ w x c` is the matrix with rows
  `coefVec σ w x (c i)` (the paper's `B_x`, `C_y`). `invDiag σ` is `Σ^{-1}`.
* `SingularCoords.mixedP`, `mixedL`, `mixedQ` are the paper's matrices `P_{xy}`, `L_{xy}`,
  `Q_{xy}`, indexed by `I × J`.

## Results

* `SingularCoords.sum_sigma_mul_u_sq`, `sum_sigma_mul_v_sq`: `‖Σ u_x‖ = ‖Σ v_y‖ = 1`;
  `SingularCoords.sum_sigma_sq`: `tr Σ² = 1`; `SingularCoords.pos`: `r ≥ 1`.
* `SingularCoords.swap`: the coordinates of the transposed matrix.
* `SingularCoords.sum_mul_sign_mul_v`: `E_ν[S(x, y) v_y] = Σ u_x`, and
  `SingularCoords.u_eq_spanEval`, `v_eq_spanEval`: the vectors `u_x` (and `v_y`) are evaluation
  vectors `spanEval` of `S` (of the transposed matrix), so that Part (c) of
  `IsRegularMarginal` applies to their quadratic forms.
* `SingularCoords.mixed_identity_single`: the mixed identity for one coefficient function on
  each side, and `SingularCoords.mixed_identity`: the paper's lemma, for lists,
  `P_{ij} + S(x, y) L_{ij} + 2 Q_{ij} = 2 v_y^T A_{xi} Σ^{-1} C_{yj} + 2 u_x^T D_{yj} Σ^{-1} B_{xi}`.
* `sum_mul_dotProduct_sq`, `sum_mul_quadForm`: for `E_τ[w w^T] = I`,
  `E_τ[(g · w)²] = ‖g‖²` and `E_τ[w^T F w] = tr F`.

## Differences from the paper

* The paper obtains the coordinates from a singular value decomposition of
  `diag(√μ_X) S diag(√μ_Y)`. Here `SingularCoords` is a structure whose fields are the
  properties of the expansion; the two normalizations `tr Σ² = 1` and `‖Σ u_x‖ = ‖Σ v_y‖ = 1`
  are derived from the fields. Existence is proved in `SingularExistence.lean`
  (`exists_singularCoords`).
* The index sets `I_x`, `J_y` of the paper depend on the anchor. Here a list is given at one
  anchor at a time, as a function `c : I → Ω → ℝ` on a finite type `I`.
* The number `r` is the number of coordinates. The paper says that `S` has real rank `r`;
  this follows from the fields, but it is not proved here and is not used.

## Not proved

That the real rank of `S` equals `r`.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix

variable {X Y Ω I J : Type*} {r : ℕ}

/-! ### Isotropic families -/

/-- For `E_τ[w w^T] = I`: `E_τ[(g · w)²] = ‖g‖²`. -/
theorem sum_mul_dotProduct_sq [Fintype Ω] {τ : Ω → ℝ} {w : Ω → Fin r → ℝ}
    (h : moment τ w = 1) (g : Fin r → ℝ) : ∑ i, τ i * (g ⬝ᵥ w i) ^ 2 = g ⬝ᵥ g := by
  rw [← dotProduct_moment_mulVec, h, one_mulVec]

/-- For `E_τ[w w^T] = I`: `E_τ[w^T F w] = tr F`. -/
theorem sum_mul_quadForm [Fintype Ω] {τ : Ω → ℝ} {w : Ω → Fin r → ℝ}
    (h : moment τ w = 1) (F : Matrix (Fin r) (Fin r) ℝ) :
    ∑ i, τ i * (w i ⬝ᵥ F *ᵥ w i) = F.trace := by
  rw [← trace_mul_moment, h, mul_one]

/-! ### Singular coordinates -/

/-- **Singular coordinates** of a sign matrix `S` for the laws `μ`, `ν`: positive `σ_k` and
vectors `u_x`, `v_y` in `ℝ^r` with `S(x, y) = u_x^T Σ v_y` and
`E_μ[u u^T] = E_ν[v v^T] = I`. -/
structure SingularCoords [Fintype X] [Fintype Y] (S : X → Y → ℤ) (μ : X → ℝ) (ν : Y → ℝ)
    (r : ℕ) where
  /-- The singular values, the diagonal of `Σ`. -/
  σ : Fin r → ℝ
  /-- The row vectors. -/
  u : X → Fin r → ℝ
  /-- The column vectors. -/
  v : Y → Fin r → ℝ
  /-- `S` has entries `±1`. -/
  sign : ∀ x y, S x y = 1 ∨ S x y = -1
  /-- `μ` is a probability law. -/
  isLaw_μ : IsLaw μ
  /-- `ν` is a probability law. -/
  isLaw_ν : IsLaw ν
  /-- `μ` is positive. -/
  μ_pos : ∀ x, 0 < μ x
  /-- `ν` is positive. -/
  ν_pos : ∀ y, 0 < ν y
  /-- The singular values are positive. -/
  σ_pos : ∀ k, 0 < σ k
  /-- The expansion `S(x, y) = u_x^T Σ v_y`. -/
  expansion : ∀ x y, (S x y : ℝ) = ∑ k, u x k * σ k * v y k
  /-- `E_μ[u u^T] = I`. -/
  moment_u : moment μ u = 1
  /-- `E_ν[v v^T] = I`. -/
  moment_v : moment ν v = 1

namespace SingularCoords

variable [Fintype X] [Fintype Y] {S : X → Y → ℤ} {μ : X → ℝ} {ν : Y → ℝ}

/-- The coordinates of the transposed matrix: rows and columns exchanged. -/
def swap (sc : SingularCoords S μ ν r) : SingularCoords (fun y x => S x y) ν μ r where
  σ := sc.σ
  u := sc.v
  v := sc.u
  sign y x := sc.sign x y
  isLaw_μ := sc.isLaw_ν
  isLaw_ν := sc.isLaw_μ
  μ_pos := sc.ν_pos
  ν_pos := sc.μ_pos
  σ_pos := sc.σ_pos
  expansion y x := by
    rw [sc.expansion x y]
    exact Finset.sum_congr rfl fun k _ => by ring
  moment_u := sc.moment_v
  moment_v := sc.moment_u

@[simp] theorem swap_σ (sc : SingularCoords S μ ν r) : sc.swap.σ = sc.σ := rfl
@[simp] theorem swap_u (sc : SingularCoords S μ ν r) : sc.swap.u = sc.v := rfl
@[simp] theorem swap_v (sc : SingularCoords S μ ν r) : sc.swap.v = sc.u := rfl

theorem sq_eq_one (sc : SingularCoords S μ ν r) (x : X) (y : Y) : (S x y : ℝ) ^ 2 = 1 := by
  rcases sc.sign x y with h | h <;> simp [h]

/-- `‖Σ u_x‖² = 1` for every row `x`. -/
theorem sum_sigma_mul_u_sq (sc : SingularCoords S μ ν r) (x : X) :
    ∑ k, (sc.σ k * sc.u x k) ^ 2 = 1 := by
  have h := sum_mul_dotProduct_sq sc.moment_v fun k => sc.σ k * sc.u x k
  have e : ∀ y, (fun k => sc.σ k * sc.u x k) ⬝ᵥ sc.v y = (S x y : ℝ) := fun y => by
    rw [sc.expansion x y, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e, sc.sq_eq_one, mul_one, sc.isLaw_ν.2] at h
  rw [h, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `‖Σ v_y‖² = 1` for every column `y`. -/
theorem sum_sigma_mul_v_sq (sc : SingularCoords S μ ν r) (y : Y) :
    ∑ k, (sc.σ k * sc.v y k) ^ 2 = 1 :=
  sc.swap.sum_sigma_mul_u_sq y

/-- `tr Σ² = 1`. -/
theorem sum_sigma_sq (sc : SingularCoords S μ ν r) : ∑ k, sc.σ k ^ 2 = 1 := by
  have h := sum_mul_quadForm sc.moment_u (diagonal fun k => sc.σ k ^ 2)
  rw [trace_diagonal] at h
  rw [← h]
  have e : ∀ x, sc.u x ⬝ᵥ (diagonal fun k => sc.σ k ^ 2) *ᵥ sc.u x = 1 := fun x => by
    rw [← sc.sum_sigma_mul_u_sq x, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [mulVec_diagonal]; ring
  simp only [e, mul_one, sc.isLaw_μ.2]

/-- There is at least one coordinate. -/
theorem pos (sc : SingularCoords S μ ν r) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    have := sc.sum_sigma_sq
    simp at this
  · exact h

/-- `E_ν[S(x, y) v_y] = Σ u_x`. -/
theorem sum_mul_sign_mul_v (sc : SingularCoords S μ ν r) (x : X) (k : Fin r) :
    ∑ y, ν y * (S x y * sc.v y k) = sc.σ k * sc.u x k := by
  have hm : ∀ l, ∑ y, ν y * (sc.v y l * sc.v y k) = if l = k then 1 else 0 := by
    intro l
    have := congrFun (congrFun sc.moment_v l) k
    simpa [moment_def, Matrix.sum_apply, vecMulVec_apply, Matrix.one_apply] using this
  calc ∑ y, ν y * (S x y * sc.v y k)
      = ∑ l, sc.u x l * sc.σ l * ∑ y, ν y * (sc.v y l * sc.v y k) := by
        simp only [sc.expansion, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y _ => by ring
    _ = sc.σ k * sc.u x k := by
        simp only [hm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        ring

/-- `E_μ[S(x, y) u_x] = Σ v_y`. -/
theorem sum_mul_sign_mul_u (sc : SingularCoords S μ ν r) (y : Y) (k : Fin r) :
    ∑ x, μ x * (S x y * sc.u x k) = sc.σ k * sc.v y k :=
  sc.swap.sum_mul_sign_mul_v y k

/-- The row vectors are evaluation vectors: `u_x = C^T S_x` with `C_{yk} = ν_y v_y(k) / σ_k`.
So Part (c) of `IsRegularMarginal` applies to them. -/
theorem u_eq_spanEval [DecidableEq X] [DecidableEq Y] (sc : SingularCoords S μ ν r) :
    sc.u = spanEval S (Matrix.of fun y k => ν y * sc.v y k / sc.σ k) := by
  funext x k
  rw [spanEval_apply]
  have h := sc.sum_mul_sign_mul_v x k
  have hσ := (sc.σ_pos k).ne'
  have e : ∑ y, (Matrix.of fun y k => ν y * sc.v y k / sc.σ k) y k * (S x y : ℝ) =
      (∑ y, ν y * (S x y * sc.v y k)) / sc.σ k := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by rw [Matrix.of_apply]; ring
  rw [e, h, mul_div_cancel_left₀ _ hσ]

/-- The column vectors are evaluation vectors for the transposed matrix:
`v_y = C^T S^T_y` with `C_{xk} = μ_x u_x(k) / σ_k`. -/
theorem v_eq_spanEval [DecidableEq X] [DecidableEq Y] (sc : SingularCoords S μ ν r) :
    sc.v = spanEval (fun y x => S x y) (Matrix.of fun x k => μ x * sc.u x k / sc.σ k) :=
  sc.swap.u_eq_spanEval

end SingularCoords

/-! ### Coefficient lists on one margin -/

/-- The paper's `a_{xt} = Σ (u_x - u_t) / 2` (and `b_{yz}` on the columns). -/
noncomputable def diffVec (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x t : Ω) : Fin r → ℝ :=
  fun k => σ k * (w x k - w t k) / 2

/-- The paper's `B_{xi} = ∑_t c_t a_{xt}` for one coefficient function `c`. -/
noncomputable def coefVec [Fintype Ω] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω) (c : Ω → ℝ) :
    Fin r → ℝ :=
  ∑ t, c t • diffVec σ w x t

/-- The paper's `A_{xi} = ∑_t c_t a_{xt} a_{xt}^T` for one coefficient function `c`. -/
noncomputable def coefMat [Fintype Ω] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω) (c : Ω → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  ∑ t, c t • vecMulVec (diffVec σ w x t) (diffVec σ w x t)

/-- The paper's `B_x`: the matrix whose rows are `B_{xi}`, for a list `c` of coefficient
functions. -/
noncomputable def coefRows [Fintype Ω] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω) (c : I → Ω → ℝ) :
    Matrix I (Fin r) ℝ :=
  Matrix.of fun i => coefVec σ w x (c i)

/-- `Σ^{-1}`. -/
noncomputable def invDiag (σ : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  diagonal fun k => (σ k)⁻¹

theorem diffVec_apply (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x t : Ω) (k : Fin r) :
    diffVec σ w x t k = σ k * (w x k - w t k) / 2 := rfl

theorem coefVec_def [Fintype Ω] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω) (c : Ω → ℝ) :
    coefVec σ w x c = ∑ t, c t • diffVec σ w x t := rfl

theorem coefMat_def [Fintype Ω] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω) (c : Ω → ℝ) :
    coefMat σ w x c = ∑ t, c t • vecMulVec (diffVec σ w x t) (diffVec σ w x t) := rfl

theorem coefRows_apply [Fintype Ω] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω)
    (c : I → Ω → ℝ) (i : I) : coefRows σ w x c i = coefVec σ w x (c i) := rfl

theorem invDiag_def (σ : Fin r → ℝ) : invDiag σ = diagonal fun k => (σ k)⁻¹ := rfl

theorem coefMat_transpose [Fintype Ω] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω)
    (c : Ω → ℝ) : (coefMat σ w x c)ᵀ = coefMat σ w x c := by
  simp [coefMat, transpose_sum, transpose_smul, transpose_vecMulVec]

/-- `coefVec` is linear in the coefficients. -/
theorem coefVec_sum_smul [Fintype Ω] [Fintype I] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω)
    (g : I → ℝ) (c : I → Ω → ℝ) :
    coefVec σ w x (fun t => ∑ i, g i * c i t) = ∑ i, g i • coefVec σ w x (c i) := by
  simp only [coefVec, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- `coefMat` is linear in the coefficients. -/
theorem coefMat_sum_smul [Fintype Ω] [Fintype I] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω)
    (g : I → ℝ) (c : I → Ω → ℝ) :
    coefMat σ w x (fun t => ∑ i, g i * c i t) = ∑ i, g i • coefMat σ w x (c i) := by
  simp only [coefMat, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem coefVec_smul [Fintype Ω] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω) (s : ℝ)
    (c : Ω → ℝ) : coefVec σ w x (fun t => s * c t) = s • coefVec σ w x c := by
  simp only [coefVec, Finset.smul_sum, smul_smul]

theorem coefMat_smul [Fintype Ω] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω) (s : ℝ)
    (c : Ω → ℝ) : coefMat σ w x (fun t => s * c t) = s • coefMat σ w x c := by
  simp only [coefMat, Finset.smul_sum, smul_smul]

theorem coefRows_smul [Fintype Ω] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω) (s : ℝ)
    (c : I → Ω → ℝ) :
    coefRows σ w x (fun i t => s * c i t) = s • coefRows σ w x c := by
  ext i k
  simp [coefRows, coefVec_smul]

/-- A combination of the rows of `B_x` is `coefVec` of the combined coefficients. -/
theorem vecMul_coefRows [Fintype Ω] [Fintype I] (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω)
    (g : I → ℝ) (c : I → Ω → ℝ) :
    g ᵥ* coefRows σ w x c = coefVec σ w x (fun t => ∑ i, g i * c i t) := by
  rw [coefVec_sum_smul]
  ext k
  simp [vecMul, dotProduct, coefRows, Finset.sum_apply]

/-! ### The mixed identity -/

namespace SingularCoords

variable [Fintype X] [Fintype Y] {S : X → Y → ℤ} {μ : X → ℝ} {ν : Y → ℝ}

/-- The paper's `P_{xy} = (B_x v_y)(C_y u_x)^T`. -/
noncomputable def mixedP (sc : SingularCoords S μ ν r) (x : X) (y : Y) (c : I → X → ℝ) (d : J → Y → ℝ) :
    Matrix I J ℝ :=
  vecMulVec (coefRows sc.σ sc.u x c *ᵥ sc.v y) (coefRows sc.σ sc.v y d *ᵥ sc.u x)

/-- The paper's `L_{xy} = B_x Σ^{-1} C_y^T`. -/
noncomputable def mixedL (sc : SingularCoords S μ ν r) (x : X) (y : Y) (c : I → X → ℝ) (d : J → Y → ℝ) :
    Matrix I J ℝ :=
  coefRows sc.σ sc.u x c * invDiag sc.σ * (coefRows sc.σ sc.v y d)ᵀ

/-- The paper's `Q_{xy}`, with entries `tr[A_{xi} Σ^{-1} D_{yj} Σ^{-1}]`. -/
noncomputable def mixedQ (sc : SingularCoords S μ ν r) (x : X) (y : Y) (c : I → X → ℝ) (d : J → Y → ℝ) :
    Matrix I J ℝ :=
  Matrix.of fun i j =>
    (coefMat sc.σ sc.u x (c i) * invDiag sc.σ * coefMat sc.σ sc.v y (d j) * invDiag sc.σ).trace

theorem diffVec_u_dotProduct (sc : SingularCoords S μ ν r) (x t : X) (y : Y) :
    diffVec sc.σ sc.u x t ⬝ᵥ sc.v y = ((S x y : ℝ) - S t y) / 2 := by
  rw [sc.expansion x y, sc.expansion t y, ← Finset.sum_sub_distrib, Finset.sum_div, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [diffVec_apply]; ring

theorem diffVec_v_dotProduct (sc : SingularCoords S μ ν r) (y z : Y) (x : X) :
    diffVec sc.σ sc.v y z ⬝ᵥ sc.u x = ((S x y : ℝ) - S x z) / 2 :=
  sc.swap.diffVec_u_dotProduct y z x

theorem diffVec_dotProduct_invDiag (sc : SingularCoords S μ ν r) (x t : X) (y z : Y) :
    diffVec sc.σ sc.u x t ⬝ᵥ invDiag sc.σ *ᵥ diffVec sc.σ sc.v y z =
      ((S x y : ℝ) - S x z - S t y + S t z) / 4 := by
  rw [sc.expansion x y, sc.expansion t y, sc.expansion x z, sc.expansion t z,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [invDiag, mulVec_diagonal, diffVec_apply, diffVec_apply]
  have := (sc.σ_pos k).ne'
  field_simp
  ring

/-- The scalar identity behind the mixed identity: for the four entries at `(x, y)`, `(t, y)`,
`(x, z)`, `(t, z)`, with `h = a_{xt} · v_y`, `l = b_{yz} · u_x`, `w = a_{xt}^T Σ^{-1} b_{yz}`:
`h l + s w + 2 w² = 2 h w + 2 l w`. -/
theorem four_entry_identity (sc : SingularCoords S μ ν r) (x t : X) (y z : Y) :
    (diffVec sc.σ sc.u x t ⬝ᵥ sc.v y) * (diffVec sc.σ sc.v y z ⬝ᵥ sc.u x) +
        S x y * (diffVec sc.σ sc.u x t ⬝ᵥ invDiag sc.σ *ᵥ diffVec sc.σ sc.v y z) +
        2 * (diffVec sc.σ sc.u x t ⬝ᵥ invDiag sc.σ *ᵥ diffVec sc.σ sc.v y z) ^ 2 =
      2 * (diffVec sc.σ sc.u x t ⬝ᵥ sc.v y) *
          (diffVec sc.σ sc.u x t ⬝ᵥ invDiag sc.σ *ᵥ diffVec sc.σ sc.v y z) +
        2 * (diffVec sc.σ sc.v y z ⬝ᵥ sc.u x) *
          (diffVec sc.σ sc.u x t ⬝ᵥ invDiag sc.σ *ᵥ diffVec sc.σ sc.v y z) := by
  rw [sc.diffVec_u_dotProduct, sc.diffVec_v_dotProduct, sc.diffVec_dotProduct_invDiag]
  have h1 := sc.sq_eq_one x y
  have h2 := sc.sq_eq_one t y
  have h3 := sc.sq_eq_one x z
  have h4 := sc.sq_eq_one t z
  linear_combination (1 / 8 : ℝ) * h1 - (1 / 8 : ℝ) * h2 - (1 / 8 : ℝ) * h3 + (1 / 8 : ℝ) * h4

theorem dotProduct_invDiag_mulVec_comm (σ : Fin r → ℝ) (a b : Fin r → ℝ) :
    b ⬝ᵥ invDiag σ *ᵥ a = a ⬝ᵥ invDiag σ *ᵥ b := by
  simp only [invDiag, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem trace_vecMulVec_invDiag (σ : Fin r → ℝ) (a b : Fin r → ℝ) :
    (vecMulVec a a * invDiag σ * vecMulVec b b * invDiag σ).trace =
      (a ⬝ᵥ invDiag σ *ᵥ b) ^ 2 := by
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, smul_vecMul,
    dotProduct_smul, smul_eq_mul, ← dotProduct_mulVec, dotProduct_comm a (b ᵥ* invDiag σ),
    ← dotProduct_mulVec, dotProduct_invDiag_mulVec_comm σ a b, sq]

theorem dotProduct_vecMulVec_invDiag_mulVec (σ : Fin r → ℝ) (a b v : Fin r → ℝ) :
    v ⬝ᵥ (vecMulVec a a * invDiag σ) *ᵥ b = (a ⬝ᵥ v) * (a ⬝ᵥ invDiag σ *ᵥ b) := by
  rw [← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v a]
  ring

/-- **The mixed identity** for one coefficient function on each side: with
`B = coefVec σ u x c`, `A = coefMat σ u x c`, `C = coefVec σ v y d`, `D = coefMat σ v y d`,
`(B · v_y)(C · u_x) + S(x, y) B^T Σ^{-1} C + 2 tr[A Σ^{-1} D Σ^{-1}]
  = 2 v_y^T A Σ^{-1} C + 2 u_x^T D Σ^{-1} B`. -/
theorem mixed_identity_single (sc : SingularCoords S μ ν r) (x : X) (y : Y) (c : X → ℝ)
    (d : Y → ℝ) :
    (coefVec sc.σ sc.u x c ⬝ᵥ sc.v y) * (coefVec sc.σ sc.v y d ⬝ᵥ sc.u x) +
        S x y * (coefVec sc.σ sc.u x c ⬝ᵥ invDiag sc.σ *ᵥ coefVec sc.σ sc.v y d) +
        2 * (coefMat sc.σ sc.u x c * invDiag sc.σ * coefMat sc.σ sc.v y d *
          invDiag sc.σ).trace =
      2 * (sc.v y ⬝ᵥ (coefMat sc.σ sc.u x c * invDiag sc.σ) *ᵥ coefVec sc.σ sc.v y d) +
        2 * (sc.u x ⬝ᵥ (coefMat sc.σ sc.v y d * invDiag sc.σ) *ᵥ coefVec sc.σ sc.u x c) := by
  have e1 : coefVec sc.σ sc.u x c ⬝ᵥ sc.v y =
      ∑ t, c t * (diffVec sc.σ sc.u x t ⬝ᵥ sc.v y) := by
    simp only [coefVec, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have e2 : coefVec sc.σ sc.v y d ⬝ᵥ sc.u x =
      ∑ z, d z * (diffVec sc.σ sc.v y z ⬝ᵥ sc.u x) := by
    simp only [coefVec, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have e3 : coefVec sc.σ sc.u x c ⬝ᵥ invDiag sc.σ *ᵥ coefVec sc.σ sc.v y d =
      ∑ t, ∑ z, c t * d z *
        (diffVec sc.σ sc.u x t ⬝ᵥ invDiag sc.σ *ᵥ diffVec sc.σ sc.v y z) := by
    rw [coefVec, coefVec, sum_dotProduct]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have e4 : (coefMat sc.σ sc.u x c * invDiag sc.σ * coefMat sc.σ sc.v y d *
      invDiag sc.σ).trace = ∑ t, ∑ z, c t * d z *
        (diffVec sc.σ sc.u x t ⬝ᵥ invDiag sc.σ *ᵥ diffVec sc.σ sc.v y z) ^ 2 := by
    rw [coefMat, coefMat, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_sum, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      trace_vecMulVec_invDiag]
    ring
  have e5 : sc.v y ⬝ᵥ (coefMat sc.σ sc.u x c * invDiag sc.σ) *ᵥ coefVec sc.σ sc.v y d =
      ∑ t, ∑ z, c t * d z * ((diffVec sc.σ sc.u x t ⬝ᵥ sc.v y) *
        (diffVec sc.σ sc.u x t ⬝ᵥ invDiag sc.σ *ᵥ diffVec sc.σ sc.v y z)) := by
    rw [coefMat, coefVec, Finset.sum_mul, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Matrix.smul_mul, smul_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_vecMulVec_invDiag_mulVec]
    ring
  have e6 : sc.u x ⬝ᵥ (coefMat sc.σ sc.v y d * invDiag sc.σ) *ᵥ coefVec sc.σ sc.u x c =
      ∑ t, ∑ z, c t * d z * ((diffVec sc.σ sc.v y z ⬝ᵥ sc.u x) *
        (diffVec sc.σ sc.u x t ⬝ᵥ invDiag sc.σ *ᵥ diffVec sc.σ sc.v y z)) := by
    rw [coefMat, coefVec, Finset.sum_mul, sum_mulVec, dotProduct_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Matrix.smul_mul, smul_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_vecMulVec_invDiag_mulVec]
    rw [dotProduct_invDiag_mulVec_comm sc.σ (diffVec sc.σ sc.v y z) (diffVec sc.σ sc.u x t)]
    ring
  rw [e1, e2, e3, e4, e5, e6, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => ?_
  linear_combination c t * d z * sc.four_entry_identity x t y z

/-- **The mixed identity** (the paper's lemma), for a list `c` at the row `x` and a list `d` at
the column `y`:
`P_{ij} + S(x, y) L_{ij} + 2 Q_{ij} = 2 v_y^T A_{xi} Σ^{-1} C_{yj} + 2 u_x^T D_{yj} Σ^{-1} B_{xi}`. -/
theorem mixed_identity [Fintype I] [Fintype J] (sc : SingularCoords S μ ν r) (x : X) (y : Y)
    (c : I → X → ℝ) (d : J → Y → ℝ) (i : I) (j : J) :
    sc.mixedP x y c d i j + S x y * sc.mixedL x y c d i j + 2 * sc.mixedQ x y c d i j =
      2 * (sc.v y ⬝ᵥ (coefMat sc.σ sc.u x (c i) * invDiag sc.σ) *ᵥ
          coefVec sc.σ sc.v y (d j)) +
        2 * (sc.u x ⬝ᵥ (coefMat sc.σ sc.v y (d j) * invDiag sc.σ) *ᵥ
          coefVec sc.σ sc.u x (c i)) := by
  rw [← sc.mixed_identity_single x y (c i) (d j)]
  have hL : sc.mixedL x y c d i j =
      coefVec sc.σ sc.u x (c i) ⬝ᵥ invDiag sc.σ *ᵥ coefVec sc.σ sc.v y (d j) := by
    simp only [mixedL, Matrix.mul_apply, transpose_apply, coefRows, Matrix.of_apply, dotProduct,
      mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hL]
  rfl

end SingularCoords

end CommunicationComplexity.CubeRootRank
