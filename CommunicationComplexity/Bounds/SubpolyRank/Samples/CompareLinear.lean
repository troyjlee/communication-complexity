import CommunicationComplexity.Bounds.SubpolyRank.Samples.Pins

/-!
# §5.5 (comparing the two experiments): the linear algebra

Finite-dimensional facts behind §5.5 of Luo's *A Subpolynomial Bound for the Log-Rank Problem*
(Hexagon 2612.02635v1, lines 1083–1101), stated for real matrices on finite index types.

* An orthogonal change of basis is a real matrix `E : Matrix I K ℝ` with `E Eᵀ = 1` and
  `Eᵀ E = 1` (`I` and `K` may differ, which lets a basis be reindexed). `specProj E S` is the
  orthogonal projection `E diag(1_S) Eᵀ` onto the basis vectors with index in `S`; the paper's
  spectral projections `U` and `V` are of this form. `dot_specProj`, `dot_sub_specProj`: the
  squared norms of `S v` and `v - S v` are the masses of `S` and of its complement in the
  coefficients `Eᵀ v`.
* `lower_chain`: the paper's lower bound `|⟨q, B V U w⟩| ≥ 1/2` (lines 1089–1094), from
  `⟨Bᵀq, w⟩ = 1` and a bound on `‖Bᵀ q‖² (2‖w - V w‖² + 2‖w - U w‖²)`, using
  `I - V U = (I - V) + V (I - U)`.
* `upper_chain`: the paper's upper bound (lines 1096–1101). If `∑ π_i ⟨w_i, y⟩² ≤ c ⟨y, R y⟩`
  for all `y`, where `R = E diag(r) Eᵀ`, then for `U = 1_{r ≤ θ}` and `V = 1_{λ ≥ φ}` (in the
  eigenbasis `F` of a positive semidefinite `Σ = F diag(λ) Fᵀ`),
  `∑ π_i ‖B V U w_i‖² ≤ c θ φ⁻¹ ∑_m λ_m ‖B f_m‖²`, the last sum being `tr(B Σ Bᵀ)`.
* `sum_norm_sq_of_kernel`: `∑_m λ_m ‖B f_m‖²` depends only on the kernel `∑_m λ_m f_m f_mᵀ`,
  so `tr(B Σ Bᵀ)` may be computed in any decomposition of `Σ`.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Compare

open Matrix

section Dot

variable {I : Type*} [Fintype I]

theorem dot_self_nonneg (v : I → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Cauchy–Schwarz for `⬝ᵥ`. -/
theorem dot_sq_le (u v : I → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa only [dotProduct, sq] using h

/-- `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
theorem dot_add_le (a b : I → ℝ) : (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - b i)]

/-- `(M v)_j = ⟨v, row_j M⟩`. -/
theorem mulVec_apply_eq {J : Type*} (M : Matrix J I ℝ) (v : I → ℝ) (j : J) :
    (M *ᵥ v) j = v ⬝ᵥ (fun x => M j x) := by
  rw [mulVec, dotProduct_comm]

/-- A symmetric idempotent matrix is a contraction. -/
theorem dot_mulVec_le_of_proj [DecidableEq I] {M : Matrix I I ℝ} (hs : Mᵀ = M) (hi : M * M = M)
    (v : I → ℝ) : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ v ⬝ᵥ v := by
  have hcross : (M *ᵥ v) ⬝ᵥ (v - M *ᵥ v) = 0 := by
    rw [dotProduct_sub, dotProduct_mulVec (M *ᵥ v) M v, ← mulVec_transpose, hs, mulVec_mulVec,
      hi, sub_self]
  have hsplit : v ⬝ᵥ v = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) + (v - M *ᵥ v) ⬝ᵥ (v - M *ᵥ v) := by
    have : v = M *ᵥ v + (v - M *ᵥ v) := by abel
    conv_lhs => rw [this]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hcross, dotProduct_comm (v - M *ᵥ v),
      hcross]
    ring
  rw [hsplit]
  linarith [dot_self_nonneg (v - M *ᵥ v)]

end Dot

section Orth

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

omit [DecidableEq K] in
/-- `‖Eᵀ v‖ = ‖v‖` when `E Eᵀ = 1`. -/
theorem dot_transpose_mulVec {E : Matrix I K ℝ} (hE : E * Eᵀ = 1) (v : I → ℝ) :
    (Eᵀ *ᵥ v) ⬝ᵥ (Eᵀ *ᵥ v) = v ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hE, one_mulVec]

/-- The orthogonal projection `E diag(1_S) Eᵀ` onto the basis vectors of `E` with index in `S`. -/
noncomputable def specProj (E : Matrix I K ℝ) (S : K → Prop) [DecidablePred S] : Matrix I I ℝ :=
  E * diagonal (fun k => if S k then (1 : ℝ) else 0) * Eᵀ

omit [Fintype I] [DecidableEq I] in
theorem specProj_def (E : Matrix I K ℝ) (S : K → Prop) [DecidablePred S] :
    specProj E S = E * diagonal (fun k => if S k then (1 : ℝ) else 0) * Eᵀ := rfl

variable {E : Matrix I K ℝ} {S : K → Prop} [DecidablePred S]

omit [Fintype I] [DecidableEq I] in
theorem transpose_specProj : (specProj E S)ᵀ = specProj E S := by
  simp [specProj, transpose_mul, Matrix.mul_assoc]

omit [DecidableEq I] in
theorem transpose_mulVec_specProj (hE2 : Eᵀ * E = 1) (v : I → ℝ) :
    Eᵀ *ᵥ (specProj E S *ᵥ v) = fun k => if S k then (Eᵀ *ᵥ v) k else 0 := by
  rw [specProj, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE2, Matrix.one_mul,
    ← mulVec_mulVec]
  ext k
  rw [mulVec_diagonal]
  split_ifs <;> simp

theorem dot_specProj (hE1 : E * Eᵀ = 1) (hE2 : Eᵀ * E = 1) (v : I → ℝ) :
    (specProj E S *ᵥ v) ⬝ᵥ (specProj E S *ᵥ v) = ∑ k, if S k then (Eᵀ *ᵥ v) k ^ 2 else 0 := by
  rw [← dot_transpose_mulVec hE1, transpose_mulVec_specProj hE2, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem dot_sub_specProj (hE1 : E * Eᵀ = 1) (hE2 : Eᵀ * E = 1) (v : I → ℝ) :
    (v - specProj E S *ᵥ v) ⬝ᵥ (v - specProj E S *ᵥ v) =
      ∑ k, if S k then 0 else (Eᵀ *ᵥ v) k ^ 2 := by
  rw [← dot_transpose_mulVec hE1, mulVec_sub, transpose_mulVec_specProj hE2, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply]
  split_ifs <;> ring

theorem dot_specProj_le (hE1 : E * Eᵀ = 1) (hE2 : Eᵀ * E = 1) (v : I → ℝ) :
    (specProj E S *ᵥ v) ⬝ᵥ (specProj E S *ᵥ v) ≤ v ⬝ᵥ v := by
  rw [dot_specProj hE1 hE2, ← dot_transpose_mulVec hE1 v, dotProduct]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · rw [sq]
  · exact mul_self_nonneg _

omit [DecidableEq I] in
/-- The quadratic form of `E diag(r) Eᵀ` in the coefficients `Eᵀ y`. -/
theorem quad_of_diag (r : K → ℝ) (y : I → ℝ) :
    y ⬝ᵥ (E * diagonal r * Eᵀ) *ᵥ y = ∑ k, r k * (Eᵀ *ᵥ y) k ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_diagonal]
  ring

end Orth

section Chains

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- **The lower bound of §5.5** (lines 1089–1094). If `⟨q, B x⟩ = ⟨y, x⟩` for all `x`,
`⟨y, w⟩ = 1`, `V` is a contraction and `‖y‖² (2‖w - V w‖² + 2‖w - U w‖²) ≤ 1/4`, then
`⟨q, B V U w⟩ ≥ 1/2`. -/
theorem lower_chain (B U V : Matrix I I ℝ) (q y w : I → ℝ)
    (hy : ∀ x, q ⬝ᵥ B *ᵥ x = y ⬝ᵥ x) (hV : ∀ x, (V *ᵥ x) ⬝ᵥ (V *ᵥ x) ≤ x ⬝ᵥ x)
    (h1 : y ⬝ᵥ w = 1)
    (herr : (y ⬝ᵥ y) * (2 * ((w - V *ᵥ w) ⬝ᵥ (w - V *ᵥ w)) +
      2 * ((w - U *ᵥ w) ⬝ᵥ (w - U *ᵥ w))) ≤ 1 / 4) :
    1 / 2 ≤ q ⬝ᵥ B *ᵥ (V *ᵥ (U *ᵥ w)) := by
  rw [hy]
  set d := (w - V *ᵥ w) + V *ᵥ (w - U *ᵥ w) with hd
  have hsplit : V *ᵥ (U *ᵥ w) = w - d := by
    rw [hd, mulVec_sub]
    abel
  have hdd : d ⬝ᵥ d ≤ 2 * ((w - V *ᵥ w) ⬝ᵥ (w - V *ᵥ w)) +
      2 * ((w - U *ᵥ w) ⬝ᵥ (w - U *ᵥ w)) := by
    refine (dot_add_le _ _).trans ?_
    have := hV (w - U *ᵥ w)
    linarith
  have hyd : (y ⬝ᵥ d) ^ 2 ≤ 1 / 4 :=
    (dot_sq_le y d).trans ((mul_le_mul_of_nonneg_left hdd (dot_self_nonneg y)).trans herr)
  have habs : y ⬝ᵥ d ≤ 1 / 2 := by nlinarith [sq_nonneg (y ⬝ᵥ d - 1 / 2)]
  rw [hsplit, dotProduct_sub, h1]
  linarith

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]

/-- **The upper bound of §5.5** (lines 1096–1101). Let `E`, `F` be orthogonal changes of basis,
`r`, `λ` real weights with `λ ≥ 0`, and suppose `∑_i π_i ⟨w_i, y⟩² ≤ c ∑_k r_k ((Eᵀ y)_k)²` for
all `y` (that is, `E_π w wᵀ ⪯ c R` with `R = E diag(r) Eᵀ`). For `U = 1_{r ≤ θ}` in the basis
`E` and `V = 1_{λ ≥ φ}` in the basis `F`, with `θ ≥ 0`, `φ > 0`:
`∑_i π_i ‖B V U w_i‖² ≤ c θ φ⁻¹ ∑_m λ_m ‖B f_m‖²`, `f_m` the columns of `F`. -/
theorem upper_chain {Z : Type*} [Fintype Z] (π : Z → ℝ) (w : Z → I → ℝ)
    {E : Matrix I K ℝ} (hE1 : E * Eᵀ = 1) (hE2 : Eᵀ * E = 1) (r : K → ℝ) {c θ : ℝ}
    (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hR : ∀ y, ∑ i, π i * (w i ⬝ᵥ y) ^ 2 ≤ c * ∑ k, r k * (Eᵀ *ᵥ y) k ^ 2)
    {F : Matrix I M ℝ} (hF1 : F * Fᵀ = 1) (hF2 : Fᵀ * F = 1) (lam : M → ℝ)
    (hlam : ∀ m, 0 ≤ lam m) {φ : ℝ} (hφ : 0 < φ) (B : Matrix I I ℝ) :
    ∑ i, π i * ((B *ᵥ (specProj F (fun m => φ ≤ lam m) *ᵥ
        (specProj E (fun k => r k ≤ θ) *ᵥ w i))) ⬝ᵥ
      (B *ᵥ (specProj F (fun m => φ ≤ lam m) *ᵥ (specProj E (fun k => r k ≤ θ) *ᵥ w i)))) ≤
      c * θ / φ * ∑ m, lam m * ((B *ᵥ fun x => F x m) ⬝ᵥ (B *ᵥ fun x => F x m)) := by
  set U := specProj E (fun k => r k ≤ θ) with hU
  set V := specProj F (fun m => φ ≤ lam m) with hV
  set T := B * V * U with hT
  have hTw : ∀ v, B *ᵥ (V *ᵥ (U *ᵥ v)) = T *ᵥ v := fun v => by
    rw [hT, ← mulVec_mulVec, ← mulVec_mulVec]
  -- the rows of `T`
  have hrow : ∀ j, (fun x => T j x) = U *ᵥ (V *ᵥ fun x => B j x) := fun j => by
    have h1 : (fun x => T j x) = (fun x => B j x) ᵥ* (V * U) := by
      ext x
      simp only [hT, Matrix.mul_assoc]
      rfl
    rw [h1, ← mulVec_transpose, transpose_mul, hU, hV, transpose_specProj, transpose_specProj,
      ← mulVec_mulVec]
  -- step 1: `E_π w wᵀ ⪯ c R`, applied to the rows of `T`
  have step1 : ∑ i, π i * ((T *ᵥ w i) ⬝ᵥ (T *ᵥ w i)) ≤
      c * ∑ j, ∑ k, r k * (Eᵀ *ᵥ fun x => T j x) k ^ 2 := by
    have : ∑ i, π i * ((T *ᵥ w i) ⬝ᵥ (T *ᵥ w i)) =
        ∑ j, ∑ i, π i * (w i ⬝ᵥ fun x => T j x) ^ 2 := by
      simp only [dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_apply_eq, sq]
      rfl
    rw [this, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hR _
  -- step 2: `U R U ⪯ θ U`
  have step2 : ∀ j, ∑ k, r k * (Eᵀ *ᵥ fun x => T j x) k ^ 2 ≤
      θ * ((V *ᵥ fun x => B j x) ⬝ᵥ (V *ᵥ fun x => B j x)) := fun j => by
    rw [hrow, hU, transpose_mulVec_specProj hE2, ← dot_transpose_mulVec hE1 (V *ᵥ _),
      dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp only
    split_ifs with hk
    · rw [sq]
      exact mul_le_mul_of_nonneg_right hk (mul_self_nonneg _)
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg hθ (mul_self_nonneg _)
  -- step 3: `V ⪯ φ⁻¹ Σ`
  have step3 : ∀ b : I → ℝ, (V *ᵥ b) ⬝ᵥ (V *ᵥ b) ≤ φ⁻¹ * ∑ m, lam m * (Fᵀ *ᵥ b) m ^ 2 :=
    fun b => by
    rw [hV, dot_specProj hF1 hF2, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    split_ifs with hm
    · rw [← mul_assoc]
      refine le_mul_of_one_le_left (sq_nonneg _) ?_
      rw [inv_mul_eq_div, le_div_iff₀ hφ, one_mul]
      exact hm
    · exact mul_nonneg (inv_nonneg.mpr hφ.le) (mul_nonneg (hlam m) (sq_nonneg _))
  -- step 4: the rows of `B` against the columns of `F`
  have step4 : ∑ j, ∑ m, lam m * (Fᵀ *ᵥ fun x => B j x) m ^ 2 =
      ∑ m, lam m * ((B *ᵥ fun x => F x m) ⬝ᵥ (B *ᵥ fun x => F x m)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq]
    congr 2 <;> simp only [mulVec, dotProduct, transpose_apply] <;>
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  calc ∑ i, π i * ((B *ᵥ (V *ᵥ (U *ᵥ w i))) ⬝ᵥ (B *ᵥ (V *ᵥ (U *ᵥ w i))))
      = ∑ i, π i * ((T *ᵥ w i) ⬝ᵥ (T *ᵥ w i)) := by simp only [hTw]
    _ ≤ c * ∑ j, ∑ k, r k * (Eᵀ *ᵥ fun x => T j x) k ^ 2 := step1
    _ ≤ c * ∑ j, θ * ((V *ᵥ fun x => B j x) ⬝ᵥ (V *ᵥ fun x => B j x)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => step2 j) hc
    _ ≤ c * ∑ j, θ * (φ⁻¹ * ∑ m, lam m * (Fᵀ *ᵥ fun x => B j x) m ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (step3 _) hθ) hc
    _ = c * θ / φ * ∑ j, ∑ m, lam m * (Fᵀ *ᵥ fun x => B j x) m ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
    _ = c * θ / φ * ∑ m, lam m * ((B *ᵥ fun x => F x m) ⬝ᵥ (B *ᵥ fun x => F x m)) := by
        rw [step4]

end Chains

section Kernel

variable {I M : Type*} [Fintype I] [Fintype M]

/-- A quadratic form in a kernel decomposition: if `S(x, y) = ∑_m λ_m f_m(x) f_m(y)`, then
`∑_{x,y} S(x, y) v_x v_y = ∑_m λ_m ⟨f_m, v⟩²`. -/
theorem quad_of_kernel (S : I → I → ℝ) (lam : M → ℝ) (f : M → I → ℝ)
    (hS : ∀ x y, S x y = ∑ m, lam m * (f m x * f m y)) (v : I → ℝ) :
    ∑ x, ∑ y, S x y * (v x * v y) = ∑ m, lam m * (f m ⬝ᵥ v) ^ 2 := by
  calc ∑ x, ∑ y, S x y * (v x * v y)
      = ∑ x, ∑ y, ∑ m, lam m * (f m x * f m y) * (v x * v y) := by
        simp only [hS, Finset.sum_mul]
    _ = ∑ x, ∑ m, ∑ y, lam m * (f m x * f m y) * (v x * v y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ m, ∑ x, ∑ y, lam m * (f m x * f m y) * (v x * v y) := Finset.sum_comm
    _ = ∑ m, lam m * (f m ⬝ᵥ v) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [dotProduct, sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring

/-- `∑_m λ_m ‖B f_m‖²` depends only on the kernel `∑_m λ_m f_m f_mᵀ`. -/
theorem sum_norm_sq_of_kernel (S : I → I → ℝ) (lam : M → ℝ) (f : M → I → ℝ)
    (hS : ∀ x y, S x y = ∑ m, lam m * (f m x * f m y)) (B : Matrix I I ℝ) :
    ∑ m, lam m * ((B *ᵥ f m) ⬝ᵥ (B *ᵥ f m)) =
      ∑ j, ∑ x, ∑ y, S x y * (B j x * B j y) := by
  have h : ∀ j, ∑ x, ∑ y, S x y * (B j x * B j y) =
      ∑ m, lam m * (f m ⬝ᵥ fun x => B j x) ^ 2 := fun j =>
    quad_of_kernel S lam f hS (fun x => B j x)
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_apply_eq, dotProduct_comm, sq]

end Kernel

end CommunicationComplexity.SubpolyRank.Samples.Compare
