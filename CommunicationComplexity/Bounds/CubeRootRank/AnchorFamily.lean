import CommunicationComplexity.Bounds.CubeRootRank.TraceSeparation

/-!
# Anchor families: the estimates on one margin

This file prepares the proof of Song–Zhang's Lemma "Simultaneous tensor estimates for row or
column differences" (`AnchorEstimate.lean`). It defines the inequality of the lemma at one
anchor, the finite mixtures of anchors with coefficient lists that the proof builds on each
margin, and proves the estimates that involve one such mixture.

## Setting

One margin: a finite type `Ω`, vectors `w : Ω → Fin r → ℝ`, positive `σ : Fin r → ℝ`, weights
`μ : Ω → ℝ` and a number `V`. (`w = u` and `μ = μ_X` on the rows, `w = v` and `μ = μ_Y` on
the columns.)

* `GoodAnchor σ w V Q x`: the paper's inequality (7) at the anchor `x` for every finite list
  of coefficients, with `L = 10^5` and `J = Σ^{-1} Q Σ^{-1}`:
  `‖B_x‖_*² ≤ 10^5 (V tr Y_x + tr[Σ^{-1} Y_x] + r ∑_i tr[A_{xi} J A_{xi}])`.
* `AnchorFamily σ w μ V`: a finite type `W` of atoms with weights `p` (a probability law), a
  point `pt a` of `Ω` for each atom, a coefficient list `c a` at that point and a matrix
  `R a`, such that the law of the points is dominated by `4 μ`,
  `R a` is a contraction on both sides, `M_a = B^T R` is positive semidefinite of trace one,
  `10^5 V tr M_a² ≤ 1` and `10^5 tr[Σ^{-1} M_a²] ≤ 1`. This is the paper's law
  `\widehat{μ}_X` together with the lists chosen at its atoms. The structure asks of `R a` only
  that it be a contraction satisfying these conditions; it need not be the polar factor (with
  `B = [2]`, `R = [1/2]` the fields hold but `M² ≠ B^T B`). The families built by
  `exists_family_of_not_good` take for `R a` the polar factor of `exists_polar`, for which also
  `M_a² = B^T B` and `tr M_a = ‖B‖_*`.
* `AnchorFamily.Joint`: the paper's (8), `E[∑_i A_i²] ⪯ Σ² / (10^5 r)`, as a quadratic form.
* `AnchorFamily.meanMat`: the mean of `Σ^{-1} (∑_i A_i²) Σ^{-1}` (the paper's `K_Q`).

## Results

For a family `E` and an isotropic family `(ν, w')` on the opposite margin
(`E_ν[w' w'^T] = I`) whose quadratic forms have variance at most `V ‖F‖_HS²`:

* `AnchorFamily.sum_quadForm_sub_one_sq_le`: `E_ν[(w'^T M_a w' - 1)²] ≤ 10^{-5}`;
* `AnchorFamily.sum_invDiag_M_sq_le`: `E_ν[‖Σ^{-1/2} M_a w'‖²] ≤ 10^{-5}`;
* `AnchorFamily.sum_M_sq_le`: `V E_ν[‖M_a w'‖²] ≤ 10^{-5}`;
* `AnchorFamily.sum_Am_sq_le`: `E_ν[‖∑_i (R_a w')_i A_{a,i} Σ^{-1}‖_HS²] ≤ Γ_a`, with
  `Γ_a = ∑_i ‖A_{a,i} Σ^{-1}‖_HS²`;
* `AnchorFamily.sum_phi_sub_gvec_sq_le`: `E_ν[‖F_a(w' w'^T) - F_a(I)‖²] ≤ V Γ_a`, the paper's
  variance step for the map `F_x`;
* `AnchorFamily.Joint.sum_Gam_le`: `E[Γ_a] ≤ 10^{-5}` under `Joint`;
* `AnchorFamily.Joint.sum_dotProduct_gvec_sq_le`: `E[(b · g_a)²] ≤ 10^{-5} ‖b‖²` for
  `g_a = F_a(I)` (the paper's (9)–(10) with `G = I`).

General tools: `variance_quadForm_le` (the variance bound for a non-symmetric coefficient
matrix), `two_mul_dotProduct_mulVec_le` (Cauchy–Schwarz for a positive semidefinite form, in
the form `2 g^T N z ≤ θ g^T N g + θ^{-1} z^T N z`), `sum_quadForm_le_of_posSemidef`.

## Differences from the paper

See `AnchorEstimate.lean`. In particular the paper centers `v v^T` at
`G = E_{\widehat{μ}_Y}[v v^T]`; here it is centered at `I`, which is what the variance
hypothesis controls directly.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

universe u

variable {Ω : Type u} [Fintype Ω] {Ω' : Type*} [Fintype Ω'] {r : ℕ}

/-! ### General tools -/

/-- For `E_τ[w w^T] = I`: `E_τ[(M w)_k²] = ∑_n M_{kn}²`. -/
theorem sum_mul_mulVec_sq {τ : Ω → ℝ} {w : Ω → Fin r → ℝ} (h : moment τ w = 1)
    (M : Matrix (Fin r) (Fin r) ℝ) (k : Fin r) :
    ∑ y, τ y * (M *ᵥ w y) k ^ 2 = ∑ n, M k n ^ 2 := by
  have := sum_mul_dotProduct_sq h (M k)
  simpa [mulVec, dotProduct, sq] using this

/-- The variance bound for a coefficient matrix `Φ` that need not be symmetric: if
`Var_τ(w^T F w) ≤ V tr F²` for symmetric `F` and `E_τ[w w^T] = I`, then
`E_τ[(w^T Φ w - tr Φ)²] ≤ V ∑_{k,n} Φ_{kn}²`. -/
theorem variance_quadForm_le {τ : Ω → ℝ} {w : Ω → Fin r → ℝ} {V : ℝ} (hV : 0 ≤ V)
    (h : moment τ w = 1)
    (hvar : ∀ F : Matrix (Fin r) (Fin r) ℝ, Fᵀ = F →
      ∑ x, τ x * (w x ⬝ᵥ F *ᵥ w x - ∑ x', τ x' * (w x' ⬝ᵥ F *ᵥ w x')) ^ 2 ≤
        V * (F * F).trace)
    (Φ : Matrix (Fin r) (Fin r) ℝ) :
    ∑ x, τ x * (w x ⬝ᵥ Φ *ᵥ w x - Φ.trace) ^ 2 ≤ V * ∑ k, ∑ n, Φ k n ^ 2 := by
  set F : Matrix (Fin r) (Fin r) ℝ := (1 / 2 : ℝ) • (Φ + Φᵀ) with hF
  have hFt : Fᵀ = F := by
    rw [hF, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hq : ∀ z : Fin r → ℝ, z ⬝ᵥ F *ᵥ z = z ⬝ᵥ Φ *ᵥ z := fun z => by
    have e : z ⬝ᵥ Φᵀ *ᵥ z = z ⬝ᵥ Φ *ᵥ z := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hF, smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, e, smul_eq_mul]
    ring
  have htr : F.trace = Φ.trace := by
    rw [hF, trace_smul, trace_add, trace_transpose, smul_eq_mul]
    ring
  have hFF : (F * F).trace ≤ ∑ k, ∑ n, Φ k n ^ 2 := by
    have e1 : (F * F).trace = ∑ k, ∑ n, ((Φ k n + Φ n k) / 2) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
      simp only [hF, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul]
      ring
    have e2 : ∑ k, ∑ n, (Φ k n ^ 2 + Φ n k ^ 2) / 2 = ∑ k, ∑ n, Φ k n ^ 2 := by
      have e3 : ∑ k, ∑ n, Φ n k ^ 2 = ∑ k, ∑ n, Φ k n ^ 2 := Finset.sum_comm
      simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [e3]
      ring
    rw [e1, ← e2]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun n _ => ?_
    nlinarith [sq_nonneg (Φ k n - Φ n k)]
  have h1 := hvar F hFt
  simp only [hq] at h1
  rw [sum_mul_quadForm h Φ] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hFF hV)

/-- Cauchy–Schwarz for a positive semidefinite form, in the weighted form
`2 g^T N z ≤ θ g^T N g + θ^{-1} z^T N z`. -/
theorem two_mul_dotProduct_mulVec_le {N : Matrix (Fin r) (Fin r) ℝ} (hN : N.PosSemidef)
    (g z : Fin r → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    2 * (g ⬝ᵥ N *ᵥ z) ≤ θ * (g ⬝ᵥ N *ᵥ g) + θ⁻¹ * (z ⬝ᵥ N *ᵥ z) := by
  have hNt : Nᵀ = N := by
    have := hN.1
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hsym : z ⬝ᵥ N *ᵥ g = g ⬝ᵥ N *ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hNt, dotProduct_comm]
  have h := hN.dotProduct_mulVec_nonneg (θ • g - z)
  rw [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, mulVec_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hsym, smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at h
  have h2 : 2 * θ * (g ⬝ᵥ N *ᵥ z) ≤ θ * θ * (g ⬝ᵥ N *ᵥ g) + z ⬝ᵥ N *ᵥ z := by nlinarith
  have h3 : θ * (2 * (g ⬝ᵥ N *ᵥ z)) ≤ θ * (θ * (g ⬝ᵥ N *ᵥ g) + θ⁻¹ * (z ⬝ᵥ N *ᵥ z)) := by
    rw [mul_add, ← mul_assoc θ θ⁻¹, mul_inv_cancel₀ hθ.ne', one_mul]
    linarith
  exact le_of_mul_le_mul_left h3 hθ

/-- If `E_p[(b · g)²] ≤ κ ‖b‖²` for every `b`, then `E_p[g^T N g] ≤ κ tr N` for positive
semidefinite `N`. -/
theorem sum_quadForm_le_of_posSemidef {W : Type*} [Fintype W] {N : Matrix (Fin r) (Fin r) ℝ}
    (hN : N.PosSemidef) (p : W → ℝ) (g : W → Fin r → ℝ) {κ : ℝ}
    (h : ∀ b : Fin r → ℝ, ∑ a, p a * (b ⬝ᵥ g a) ^ 2 ≤ κ * (b ⬝ᵥ b)) :
    ∑ a, p a * (g a ⬝ᵥ N *ᵥ g a) ≤ κ * N.trace := by
  have hN0 : (0 : Matrix (Fin r) (Fin r) ℝ) ≤ N := Matrix.nonneg_iff_posSemidef.2 hN
  set Z : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt N with hZ
  have hZZ : Z * Z = N := CFC.sqrt_mul_sqrt_self N hN0
  have hZt : Zᵀ = Z := by
    have := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg N)).1
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hq : ∀ x : Fin r → ℝ, x ⬝ᵥ N *ᵥ x = ∑ k, (Z k ⬝ᵥ x) ^ 2 := fun x => by
    rw [← hZZ, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hZt, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [sq]; rfl
  have htr : N.trace = ∑ k, Z k ⬝ᵥ Z k := by
    rw [← hZZ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    have := congrFun (congrFun hZt k) n
    rw [transpose_apply] at this
    rw [this]
  calc ∑ a, p a * (g a ⬝ᵥ N *ᵥ g a) = ∑ k, ∑ a, p a * (Z k ⬝ᵥ g a) ^ 2 := by
        simp only [hq, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ k, κ * (Z k ⬝ᵥ Z k) := Finset.sum_le_sum fun k _ => h (Z k)
    _ = κ * N.trace := by rw [htr, Finset.mul_sum]

/-! ### The inequality at one anchor -/

/-- **Inequality (7) at the anchor `x`**, for every finite list of coefficients, with the
constant `L = 10^5` and `J = Σ^{-1} Q Σ^{-1}`:
`‖B_x‖_*² ≤ 10^5 (V tr Y_x + tr[Σ^{-1} Y_x] + r ∑_i tr[A_{xi} J A_{xi}])`, `Y_x = B_x^T B_x`. -/
def GoodAnchor (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (V : ℝ) (Q : Matrix (Fin r) (Fin r) ℝ)
    (x : Ω) : Prop :=
  ∀ (m : ℕ) (c : Fin m → Ω → ℝ),
    nuclearNorm (coefRows σ w x c) ^ 2 ≤
      10 ^ 5 * (V * ((coefRows σ w x c)ᵀ * coefRows σ w x c).trace +
        (invDiag σ * ((coefRows σ w x c)ᵀ * coefRows σ w x c)).trace +
        r * ∑ i, (coefMat σ w x (c i) * (invDiag σ * Q * invDiag σ) *
          coefMat σ w x (c i)).trace)

/-- The matrix `M = B^T R` for a list `c` at `x` and a matrix `R`. -/
noncomputable def polarMat (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (x : Ω) {m : ℕ}
    (c : Fin m → Ω → ℝ) (R : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (coefRows σ w x c)ᵀ * R

/-! ### Anchor families -/

/-- A finite mixture of anchors on one margin, each with a coefficient list and a contraction
`R` (the polar factor in the families built by `exists_family_of_not_good`): the paper's law
`\widehat{μ}_X` with the data chosen at its atoms. -/
structure AnchorFamily (σ : Fin r → ℝ) (w : Ω → Fin r → ℝ) (μ : Ω → ℝ) (V : ℝ) where
  /-- The atoms. -/
  W : Type u
  /-- There are finitely many atoms. -/
  [fintypeW : Fintype W]
  /-- The weights of the atoms. -/
  p : W → ℝ
  /-- The anchor of an atom. -/
  pt : W → Ω
  /-- The length of the coefficient list of an atom. -/
  m : W → ℕ
  /-- The coefficient list of an atom. -/
  c : (a : W) → Fin (m a) → Ω → ℝ
  /-- A contraction attached to an atom, subject to the conditions below (for the families
  built by `exists_family_of_not_good` it is the polar factor of `B`; the fields alone do not
  force that). -/
  R : (a : W) → Matrix (Fin (m a)) (Fin r) ℝ
  p_nonneg : ∀ a, 0 ≤ p a
  p_sum : ∑ a, p a = 1
  /-- The law of the anchors is dominated by `4 μ`. -/
  dom : ∀ f : Ω → ℝ, (∀ x, 0 ≤ f x) → ∑ a, p a * f (pt a) ≤ 4 * ∑ x, μ x * f x
  contr : ∀ (a : W) (z : Fin r → ℝ), R a *ᵥ z ⬝ᵥ R a *ᵥ z ≤ z ⬝ᵥ z
  contr' : ∀ (a : W) (g : Fin (m a) → ℝ), g ᵥ* R a ⬝ᵥ g ᵥ* R a ≤ g ⬝ᵥ g
  psd : ∀ a, (polarMat σ w (pt a) (c a) (R a)).PosSemidef
  trace_eq : ∀ a, (polarMat σ w (pt a) (c a) (R a)).trace = 1
  trace_sq : ∀ a, 10 ^ 5 * V *
    (polarMat σ w (pt a) (c a) (R a) * polarMat σ w (pt a) (c a) (R a)).trace ≤ 1
  trace_inv : ∀ a, 10 ^ 5 * (invDiag σ *
    (polarMat σ w (pt a) (c a) (R a) * polarMat σ w (pt a) (c a) (R a))).trace ≤ 1

attribute [instance] AnchorFamily.fintypeW

namespace AnchorFamily

variable {σ : Fin r → ℝ} {w : Ω → Fin r → ℝ} {μ : Ω → ℝ} {V : ℝ}

/-- The matrix `M_a = B^T R` of an atom. -/
noncomputable def M (E : AnchorFamily σ w μ V) (a : E.W) : Matrix (Fin r) (Fin r) ℝ :=
  polarMat σ w (E.pt a) (E.c a) (E.R a)

/-- The matrix `A_{a,i}` of an atom. -/
noncomputable def A (E : AnchorFamily σ w μ V) (a : E.W) (i : Fin (E.m a)) :
    Matrix (Fin r) (Fin r) ℝ :=
  coefMat σ w (E.pt a) (E.c a i)

/-- The coefficients `∑_i (R_a z)_i c_{a,i}` combined along the attached contraction `R_a`
(the polar factor in the families built by `exists_family_of_not_good`). -/
noncomputable def comb (E : AnchorFamily σ w μ V) (a : E.W) (z : Fin r → ℝ) : Ω → ℝ :=
  fun t => ∑ i, (E.R a *ᵥ z) i * E.c a i t

/-- The matrix `∑_i (R_a z)_i A_{a,i}`. -/
noncomputable def Am (E : AnchorFamily σ w μ V) (a : E.W) (z : Fin r → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  coefMat σ w (E.pt a) (E.comb a z)

/-- The vector `g_a = F_a(I) = Σ^{-1} ∑_i A_{a,i} R_a^T e_i`. -/
noncomputable def gvec (E : AnchorFamily σ w μ V) (a : E.W) : Fin r → ℝ :=
  fun l => (σ l)⁻¹ * ∑ i, ∑ k, E.A a i k l * E.R a i k

/-- The vector `F_a(z z^T) = Σ^{-1} ∑_i (R_a z)_i A_{a,i} z`. -/
noncomputable def phi (E : AnchorFamily σ w μ V) (a : E.W) (z : Fin r → ℝ) : Fin r → ℝ :=
  fun l => (σ l)⁻¹ * ∑ k, z k * E.Am a z k l

/-- `Γ_a = ∑_i ‖A_{a,i} Σ^{-1}‖_HS²`. -/
noncomputable def Gam (E : AnchorFamily σ w μ V) (a : E.W) : ℝ :=
  ∑ k, ∑ l, ((σ l)⁻¹) ^ 2 * ∑ i, E.A a i k l ^ 2

/-- The mean of `Σ^{-1} (∑_i A_i²) Σ^{-1}` over the family. -/
noncomputable def meanMat (E : AnchorFamily σ w μ V) : Matrix (Fin r) (Fin r) ℝ :=
  ∑ a, E.p a • ∑ i, invDiag σ * (E.A a i * E.A a i) * invDiag σ

/-- The joint bound `E[∑_i A_i²] ⪯ Σ² / (10^5 r)`, as a quadratic form. -/
def Joint (E : AnchorFamily σ w μ V) : Prop :=
  ∀ b : Fin r → ℝ, ∑ a, E.p a * ∑ i, (E.A a i *ᵥ b) ⬝ᵥ (E.A a i *ᵥ b) ≤
    (∑ k, σ k ^ 2 * b k ^ 2) / (10 ^ 5 * r)

variable (E : AnchorFamily σ w μ V)

theorem M_transpose (a : E.W) : (E.M a)ᵀ = E.M a := by
  have := (E.psd a).1
  rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

theorem A_transpose (a : E.W) (i : Fin (E.m a)) : (E.A a i)ᵀ = E.A a i :=
  coefMat_transpose _ _ _ _

theorem A_apply_comm (a : E.W) (i : Fin (E.m a)) (k l : Fin r) : E.A a i l k = E.A a i k l := by
  have := congrFun (congrFun (E.A_transpose a i) k) l
  rwa [transpose_apply] at this

theorem coefVec_comb (a : E.W) (z : Fin r → ℝ) :
    coefVec σ w (E.pt a) (E.comb a z) = E.M a *ᵥ z := by
  unfold comb
  rw [← vecMul_coefRows, M, polarMat, ← mulVec_mulVec, mulVec_transpose]

theorem Am_apply (a : E.W) (z : Fin r → ℝ) (k l : Fin r) :
    E.Am a z k l = (fun i => E.A a i k l) ᵥ* E.R a ⬝ᵥ z := by
  unfold Am comb
  rw [coefMat_sum_smul, ← dotProduct_mulVec]
  simp [Matrix.sum_apply, dotProduct, A, mul_comm]

variable {ν : Ω' → ℝ} {w' : Ω' → Fin r → ℝ}

/-- `E_ν[w'^T M_a w'] = 1`. -/
theorem sum_quadForm_M (hiso : moment ν w' = 1) (a : E.W) :
    ∑ y, ν y * (w' y ⬝ᵥ E.M a *ᵥ w' y) = 1 := by
  rw [sum_mul_quadForm hiso]
  exact E.trace_eq a

/-- `E_ν[(w'^T M_a w' - 1)²] ≤ 10^{-5}`. -/
theorem sum_quadForm_sub_one_sq_le (hiso : moment ν w' = 1)
    (hvar : ∀ F : Matrix (Fin r) (Fin r) ℝ, Fᵀ = F →
      ∑ x, ν x * (w' x ⬝ᵥ F *ᵥ w' x - ∑ x', ν x' * (w' x' ⬝ᵥ F *ᵥ w' x')) ^ 2 ≤
        V * (F * F).trace) (a : E.W) :
    ∑ y, ν y * (w' y ⬝ᵥ E.M a *ᵥ w' y - 1) ^ 2 ≤ 1 / 10 ^ 5 := by
  have h := hvar (E.M a) (E.M_transpose a)
  rw [E.sum_quadForm_M hiso a] at h
  have h2 := E.trace_sq a
  rw [le_div_iff₀ (by norm_num)]
  calc (∑ y, ν y * (w' y ⬝ᵥ E.M a *ᵥ w' y - 1) ^ 2) * 10 ^ 5
      ≤ V * (E.M a * E.M a).trace * 10 ^ 5 := mul_le_mul_of_nonneg_right h (by norm_num)
    _ = 10 ^ 5 * V * (E.M a * E.M a).trace := by ring
    _ ≤ 1 := h2

theorem M_mul_M_diag (a : E.W) (k : Fin r) : (E.M a * E.M a) k k = ∑ n, E.M a k n ^ 2 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  have := congrFun (congrFun (E.M_transpose a) k) n
  rw [transpose_apply] at this
  rw [this, sq]

/-- `E_ν[‖Σ^{-1/2} M_a w'‖²] ≤ 10^{-5}`. -/
theorem sum_invDiag_M_sq_le (hiso : moment ν w' = 1) (a : E.W) :
    ∑ y, ν y * ∑ k, (σ k)⁻¹ * (E.M a *ᵥ w' y) k ^ 2 ≤ 1 / 10 ^ 5 := by
  have e : ∑ y, ν y * ∑ k, (σ k)⁻¹ * (E.M a *ᵥ w' y) k ^ 2 =
      (invDiag σ * (E.M a * E.M a)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, invDiag, diagonal_mul, E.M_mul_M_diag,
      ← sum_mul_mulVec_sq hiso (E.M a), Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e, le_div_iff₀ (by norm_num), mul_comm]
  exact E.trace_inv a

/-- `V E_ν[‖M_a w'‖²] ≤ 10^{-5}`. -/
theorem sum_M_sq_le (hiso : moment ν w' = 1) (a : E.W) :
    V * ∑ y, ν y * ∑ k, (E.M a *ᵥ w' y) k ^ 2 ≤ 1 / 10 ^ 5 := by
  have e : ∑ y, ν y * ∑ k, (E.M a *ᵥ w' y) k ^ 2 = (E.M a * E.M a).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, E.M_mul_M_diag,
      ← sum_mul_mulVec_sq hiso (E.M a), Finset.mul_sum]
    exact Finset.sum_comm
  rw [e, le_div_iff₀ (by norm_num)]
  have h : 10 ^ 5 * V * (E.M a * E.M a).trace ≤ 1 := E.trace_sq a
  linarith

/-- `E_ν[‖∑_i (R_a w')_i A_{a,i} Σ^{-1}‖_HS²] ≤ Γ_a`. -/
theorem sum_Am_sq_le (hiso : moment ν w' = 1) (a : E.W) :
    ∑ y, ν y * ∑ k, ∑ l, (E.Am a (w' y) k l * (σ l)⁻¹) ^ 2 ≤ E.Gam a := by
  have key : ∀ k l, ∑ y, ν y * E.Am a (w' y) k l ^ 2 ≤ ∑ i, E.A a i k l ^ 2 := by
    intro k l
    simp only [Am_apply]
    rw [sum_mul_dotProduct_sq hiso]
    refine (E.contr' a _).trans (le_of_eq ?_)
    simp [dotProduct, sq]
  calc ∑ y, ν y * ∑ k, ∑ l, (E.Am a (w' y) k l * (σ l)⁻¹) ^ 2
      = ∑ k, ∑ l, ((σ l)⁻¹) ^ 2 * ∑ y, ν y * E.Am a (w' y) k l ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ E.Gam a := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (key k l) (sq_nonneg _)

/-- The variance step: `E_ν[‖F_a(w' w'^T) - F_a(I)‖²] ≤ V Γ_a`. -/
theorem sum_phi_sub_gvec_sq_le (hV : 0 ≤ V) (hiso : moment ν w' = 1)
    (hvar : ∀ F : Matrix (Fin r) (Fin r) ℝ, Fᵀ = F →
      ∑ x, ν x * (w' x ⬝ᵥ F *ᵥ w' x - ∑ x', ν x' * (w' x' ⬝ᵥ F *ᵥ w' x')) ^ 2 ≤
        V * (F * F).trace) (a : E.W) :
    ∑ y, ν y * ∑ l, (E.phi a (w' y) l - E.gvec a l) ^ 2 ≤ V * E.Gam a := by
  have key : ∀ l, ∑ y, ν y * (E.phi a (w' y) l - E.gvec a l) ^ 2 ≤
      V * ∑ k, ((σ l)⁻¹) ^ 2 * ∑ i, E.A a i k l ^ 2 := by
    intro l
    set Φ : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun k n => (σ l)⁻¹ * ((fun i => E.A a i k l) ᵥ* E.R a) n with hΦ
    have hq : ∀ z : Fin r → ℝ, z ⬝ᵥ Φ *ᵥ z = E.phi a z l := by
      intro z
      simp only [phi, Am_apply, dotProduct, mulVec, hΦ, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => by ring
    have htr : Φ.trace = E.gvec a l := by
      simp only [Matrix.trace, Matrix.diag_apply, hΦ, Matrix.of_apply, vecMul, dotProduct, gvec,
        Finset.mul_sum]
      exact Finset.sum_comm
    have hsq : ∑ k, ∑ n, Φ k n ^ 2 ≤ ∑ k, ((σ l)⁻¹) ^ 2 * ∑ i, E.A a i k l ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 := E.contr' a fun i => E.A a i k l
      have e1 : ∑ n, Φ k n ^ 2 = ((σ l)⁻¹) ^ 2 *
          ((fun i => E.A a i k l) ᵥ* E.R a ⬝ᵥ (fun i => E.A a i k l) ᵥ* E.R a) := by
        simp only [hΦ, Matrix.of_apply, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      have e2 : (fun i => E.A a i k l) ⬝ᵥ (fun i => E.A a i k l) = ∑ i, E.A a i k l ^ 2 := by
        simp [dotProduct, sq]
      rw [e1, ← e2]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have h2 := variance_quadForm_le hV hiso hvar Φ
    simp only [hq, htr] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hsq hV)
  calc ∑ y, ν y * ∑ l, (E.phi a (w' y) l - E.gvec a l) ^ 2
      = ∑ l, ∑ y, ν y * (E.phi a (w' y) l - E.gvec a l) ^ 2 := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ l, V * ∑ k, ((σ l)⁻¹) ^ 2 * ∑ i, E.A a i k l ^ 2 :=
        Finset.sum_le_sum fun l _ => key l
    _ = V * E.Gam a := by
        rw [Gam, ← Finset.mul_sum, Finset.sum_comm]

variable {E}

/-- Under the joint bound, `E[Γ_a] ≤ 10^{-5}`. -/
theorem Joint.sum_Gam_le (hJ : E.Joint) (hσ : ∀ k, 0 < σ k) (hr : 0 < r) :
    ∑ a, E.p a * E.Gam a ≤ 1 / 10 ^ 5 := by
  have hG : ∀ a, E.Gam a = ∑ l, ∑ i,
      (E.A a i *ᵥ Pi.single l (σ l)⁻¹) ⬝ᵥ (E.A a i *ᵥ Pi.single l (σ l)⁻¹) := by
    intro a
    have hb : ∀ (i : Fin (E.m a)) (l k : Fin r),
        (E.A a i *ᵥ Pi.single l (σ l)⁻¹) k = E.A a i k l * (σ l)⁻¹ := by
      intro i l k
      rw [mulVec_single, op_smul_eq_smul]
      simp [mul_comm]
    simp only [dotProduct, hb, Gam, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have h1 : ∀ l : Fin r, ∑ a, E.p a * ∑ i,
      (E.A a i *ᵥ Pi.single l (σ l)⁻¹) ⬝ᵥ (E.A a i *ᵥ Pi.single l (σ l)⁻¹) ≤
      1 / (10 ^ 5 * r) := by
    intro l
    refine (hJ (Pi.single l (σ l)⁻¹)).trans (le_of_eq ?_)
    congr 1
    rw [Finset.sum_eq_single l]
    · rw [Pi.single_eq_same, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (hσ l).ne')]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk]
      simp
    · intro h; exact absurd (Finset.mem_univ l) h
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  calc ∑ a, E.p a * E.Gam a
      = ∑ l, ∑ a, E.p a * ∑ i,
          (E.A a i *ᵥ Pi.single l (σ l)⁻¹) ⬝ᵥ (E.A a i *ᵥ Pi.single l (σ l)⁻¹) := by
        simp only [hG, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ _l : Fin r, 1 / (10 ^ 5 * (r : ℝ)) := Finset.sum_le_sum fun l _ => h1 l
    _ = 1 / 10 ^ 5 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Under the joint bound, `E[(b · g_a)²] ≤ 10^{-5} ‖b‖²`. -/
theorem Joint.sum_dotProduct_gvec_sq_le (hJ : E.Joint) (hσ : ∀ k, 0 < σ k) (hr : 0 < r)
    (b : Fin r → ℝ) : ∑ a, E.p a * (b ⬝ᵥ E.gvec a) ^ 2 ≤ 1 / 10 ^ 5 * (b ⬝ᵥ b) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set b' : Fin r → ℝ := fun l => (σ l)⁻¹ * b l with hb'
  have hdot : ∀ a, b ⬝ᵥ E.gvec a = ∑ i, ∑ k, E.R a i k * (E.A a i *ᵥ b') k := by
    intro a
    simp only [dotProduct, mulVec, gvec, hb', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hcs : ∀ a, (b ⬝ᵥ E.gvec a) ^ 2 ≤
      r * ∑ i, (E.A a i *ᵥ b') ⬝ᵥ (E.A a i *ᵥ b') := by
    intro a
    rw [hdot a]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun q : Fin (E.m a) × Fin r => E.R a q.1 q.2)
      (fun q : Fin (E.m a) × Fin r => (E.A a q.1 *ᵥ b') q.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
    have h2 := sum_sq_le_of_contraction (E.contr a)
    rw [Fintype.card_fin] at h2
    have h3 : ∑ i, ∑ k, (E.A a i *ᵥ b') k ^ 2 = ∑ i, (E.A a i *ᵥ b') ⬝ᵥ (E.A a i *ᵥ b') := by
      simp [dotProduct, sq]
    rw [← h3]
    refine h1.trans (mul_le_mul_of_nonneg_right h2 ?_)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hJ' := hJ b'
  have e : ∑ k, σ k ^ 2 * b' k ^ 2 = b ⬝ᵥ b := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (hσ k).ne'
    rw [hb']
    field_simp
  rw [e] at hJ'
  calc ∑ a, E.p a * (b ⬝ᵥ E.gvec a) ^ 2
      ≤ ∑ a, E.p a * (r * ∑ i, (E.A a i *ᵥ b') ⬝ᵥ (E.A a i *ᵥ b')) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hcs a) (E.p_nonneg a)
    _ = r * ∑ a, E.p a * ∑ i, (E.A a i *ᵥ b') ⬝ᵥ (E.A a i *ᵥ b') := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ r * ((b ⬝ᵥ b) / (10 ^ 5 * r)) := mul_le_mul_of_nonneg_left hJ' hr'.le
    _ = 1 / 10 ^ 5 * (b ⬝ᵥ b) := by field_simp

end AnchorFamily

end CommunicationComplexity.CubeRootRank
