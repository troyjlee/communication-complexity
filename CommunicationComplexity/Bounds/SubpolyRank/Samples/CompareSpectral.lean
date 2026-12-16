import CommunicationComplexity.Bounds.SubpolyRank.Samples.CompareTrace

/-!
# §5.5 (comparing the two experiments): the projections `U` and `V`

The spectral projections of §5.5 of Luo's *A Subpolynomial Bound for the Log-Rank Problem*
(Hexagon 2612.02635v1, lines 1083–1090), for `R_s = mixPow π z ε s` on `W`.

* `uProj π z ε t θ`: the paper's `U`, the projection onto the eigenvalues of `R_{2t}` at most
  `θ`, written on `(W^{⊗t}) ⊗ (W^{⊗t})` through `Fin.appendEquiv` (the eigenbasis `eU`).
  `unmixed_U` is the hypothesis of `upper_chain`: `E_π w_i w_iᵀ ⪯ (1 - ε)^{-2t} R_{2t}`, the
  "unmixed term" of line 1096. `tail_U`: if `a ≤ m_{2t}(i)` and `θ = e^{-a+h}`, the pin
  `TailBound` gives `‖w_i - U w_i‖² ≤ 2 exp(1 - h/(8 L₀ √(2t)))`.
* `vProj π z ε t φ`: the paper's `V`, the projection onto the eigenvalues of `Σ = R_t ⊗ R_t` at
  least `φ`, in the product eigenbasis `eV = E ⊗ E` with eigenvalues `lamV k = r_{k₁} r_{k₂}`.
  `tail_V`: if `2 m_t(i) < b + h` and `φ = e^{-b-2h}`, then
  `‖w_i - V w_i‖² ≤ 2 · 2 exp(1 - (h/2)/(8 L₀ √t))`: the paper's "threshold `h/2` separately in
  the two groups" (line 1089). The proof uses `TailBound` at threshold `h/2` with `s = t`.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Compare

open Matrix

section Reindex

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] in
theorem submatrix_mul_transpose (e : I ≃ J) {E : Matrix J J ℝ} (hE : E * Eᵀ = 1) :
    E.submatrix e id * (E.submatrix e id)ᵀ = 1 := by
  ext x y
  have h := congrFun (congrFun hE (e x)) (e y)
  simp only [mul_apply, transpose_apply, submatrix_apply, id] at h ⊢
  rw [h]
  simp only [one_apply, e.injective.eq_iff]

omit [DecidableEq I] in
theorem transpose_mul_submatrix (e : I ≃ J) {E : Matrix J J ℝ} (hE : Eᵀ * E = 1) :
    (E.submatrix e id)ᵀ * E.submatrix e id = 1 := by
  ext k k'
  have h := congrFun (congrFun hE k) k'
  simp only [mul_apply, transpose_apply, submatrix_apply, id] at h ⊢
  rw [← h]
  exact Equiv.sum_comp e (fun j => E j k * E j k')

omit [DecidableEq I] [DecidableEq J] in
theorem transpose_submatrix_mulVec (e : I ≃ J) (E : Matrix J J ℝ) (y : I → ℝ) :
    (E.submatrix e id)ᵀ *ᵥ y = Eᵀ *ᵥ (y ∘ e.symm) := by
  ext k
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun x => by simp

omit [DecidableEq I] [DecidableEq J] in
theorem dot_comp_symm (e : I ≃ J) (u v : I → ℝ) :
    (u ∘ e.symm) ⬝ᵥ (v ∘ e.symm) = u ⬝ᵥ v := by
  simp only [dotProduct, Function.comp_apply]
  exact Fintype.sum_equiv e.symm (fun j => u (e.symm j) * v (e.symm j)) (fun x => u x * v x)
    fun _ => rfl

end Reindex

section Kron

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The product basis `E ⊗ E`. -/
def kronE (E : Matrix I I ℝ) : Matrix (I × I) (I × I) ℝ :=
  Matrix.of fun x k => E x.1 k.1 * E x.2 k.2

omit [Fintype I] [DecidableEq I] in
theorem kronE_apply (E : Matrix I I ℝ) (x k : I × I) : kronE E x k = E x.1 k.1 * E x.2 k.2 :=
  rfl

omit [Fintype I] in
theorem one_apply_prod (x y : I × I) :
    (1 : Matrix I I ℝ) x.1 y.1 * (1 : Matrix I I ℝ) x.2 y.2 = (1 : Matrix (I × I) (I × I) ℝ) x y := by
  simp only [one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

theorem kronE_mul_transpose {E : Matrix I I ℝ} (hE : E * Eᵀ = 1) : kronE E * (kronE E)ᵀ = 1 := by
  ext x y
  have h1 := congrFun (congrFun hE x.1) y.1
  have h2 := congrFun (congrFun hE x.2) y.2
  simp only [mul_apply, transpose_apply] at h1 h2
  rw [← one_apply_prod, ← h1, ← h2, Fintype.sum_mul_sum]
  simp only [mul_apply, transpose_apply, kronE_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem transpose_mul_kronE {E : Matrix I I ℝ} (hE : Eᵀ * E = 1) : (kronE E)ᵀ * kronE E = 1 := by
  ext x y
  have h1 := congrFun (congrFun hE x.1) y.1
  have h2 := congrFun (congrFun hE x.2) y.2
  simp only [mul_apply, transpose_apply] at h1 h2
  rw [← one_apply_prod, ← h1, ← h2, Fintype.sum_mul_sum]
  simp only [mul_apply, transpose_apply, kronE_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq I] in
theorem transpose_kronE_mulVec (E : Matrix I I ℝ) (v : I → ℝ) :
    (kronE E)ᵀ *ᵥ (fun x => v x.1 * v x.2) = fun k => (Eᵀ *ᵥ v) k.1 * (Eᵀ *ᵥ v) k.2 := by
  ext k
  simp only [mulVec, dotProduct, transpose_apply, kronE_apply, Fintype.sum_prod_type,
    Fintype.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq I] in
theorem kron_kernel (s : I → ℝ) (E R : Matrix I I ℝ)
    (hR : ∀ x y, R x y = ∑ k, s k * (E x k * E y k)) (x y : I × I) :
    R x.1 y.1 * R x.2 y.2 = ∑ k : I × I, s k.1 * s k.2 * (kronE E x k * kronE E y k) := by
  rw [hR, hR, Fintype.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    simp only [kronE_apply]
    ring

end Kron

section Proj

variable {Z W : Type} [Fintype Z] [Fintype W] [DecidableEq W] {t : ℕ}

/-- The eigenvectors of `R_{t+t}`, indexed on the rows by the two groups of `t` slots. -/
noncomputable def eU (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (t : ℕ) :
    Matrix ((Fin t → W) × (Fin t → W)) (Fin (t + t) → W) ℝ :=
  (evec (isHermitian_mixPow π z ε (t + t))).submatrix (Fin.appendEquiv t t) id

/-- **The paper's `U`** (line 1083): the projection onto the eigenvalues of `R_{2t}` at most
`θ`. -/
noncomputable def uProj (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (t : ℕ) (θ : ℝ) :
    Matrix ((Fin t → W) × (Fin t → W)) ((Fin t → W) × (Fin t → W)) ℝ :=
  specProj (eU π z ε t) fun k => (isHermitian_mixPow π z ε (t + t)).eigenvalues k ≤ θ

/-- The eigenvectors `E ⊗ E` of `Σ = R_t ⊗ R_t`. -/
noncomputable def eV (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (t : ℕ) :
    Matrix ((Fin t → W) × (Fin t → W)) ((Fin t → W) × (Fin t → W)) ℝ :=
  kronE (evec (isHermitian_mixPow π z ε t))

/-- The eigenvalues `r_{k₁} r_{k₂}` of `Σ = R_t ⊗ R_t`. -/
noncomputable def lamV (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (t : ℕ)
    (k : (Fin t → W) × (Fin t → W)) : ℝ :=
  (isHermitian_mixPow π z ε t).eigenvalues k.1 * (isHermitian_mixPow π z ε t).eigenvalues k.2

/-- **The paper's `V`** (line 1084): the projection onto the eigenvalues of `Σ` at least `φ`. -/
noncomputable def vProj (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (t : ℕ) (φ : ℝ) :
    Matrix ((Fin t → W) × (Fin t → W)) ((Fin t → W) × (Fin t → W)) ℝ :=
  specProj (eV π z ε t) fun k => φ ≤ lamV π z ε t k

theorem eU_mul_transpose (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (t : ℕ) :
    eU π z ε t * (eU π z ε t)ᵀ = 1 :=
  submatrix_mul_transpose _ (evec_mul_transpose _)

theorem transpose_mul_eU (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (t : ℕ) :
    (eU π z ε t)ᵀ * eU π z ε t = 1 :=
  transpose_mul_submatrix _ (transpose_mul_evec _)

theorem eV_mul_transpose (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (t : ℕ) :
    eV π z ε t * (eV π z ε t)ᵀ = 1 :=
  kronE_mul_transpose (evec_mul_transpose _)

theorem transpose_mul_eV (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (t : ℕ) :
    (eV π z ε t)ᵀ * eV π z ε t = 1 :=
  transpose_mul_kronE (transpose_mul_evec _)

omit [Fintype W] [DecidableEq W] in
theorem wvec_append (y : W → ℝ) (κ : (Fin t → W) × (Fin t → W)) :
    wvec t y κ = tpowv (t + t) y (Fin.appendEquiv t t κ) := by
  simp only [wvec, tpowv_apply, Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right]

theorem transpose_eU_mulVec (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (t : ℕ)
    (y : (Fin t → W) × (Fin t → W) → ℝ) :
    (eU π z ε t)ᵀ *ᵥ y = (evec (isHermitian_mixPow π z ε (t + t)))ᵀ *ᵥ
      (y ∘ (Fin.appendEquiv t t).symm) :=
  transpose_submatrix_mulVec _ _ _

theorem transpose_eU_mulVec_wvec (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (t : ℕ) (y : W → ℝ) :
    (eU π z ε t)ᵀ *ᵥ wvec t y = tcoef π z ε (t + t) y := by
  rw [transpose_eU_mulVec, tcoef]
  congr 1
  ext x
  simp only [Function.comp_apply, wvec_append, Equiv.apply_symm_apply]

/-- **`E_π w wᵀ ⪯ (1 - ε)^{-2t} R_{2t}`** (line 1096), in the form used by `upper_chain`. -/
theorem unmixed_U (π : FinDist Z) (z : Z → W → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (t : ℕ)
    (y : (Fin t → W) × (Fin t → W) → ℝ) :
    ∑ i, π.prob i * (wvec t (z i) ⬝ᵥ y) ^ 2 ≤ ((1 - ε) ^ (t + t))⁻¹ *
      ∑ k, (isHermitian_mixPow π z ε (t + t)).eigenvalues k * ((eU π z ε t)ᵀ *ᵥ y) k ^ 2 := by
  set e := Fin.appendEquiv (α := W) t t
  set y' := y ∘ e.symm
  have hw : ∀ i, wvec t (z i) ⬝ᵥ y = tpowv (t + t) (z i) ⬝ᵥ y' := fun i => by
    rw [← dot_comp_symm e (wvec t (z i)) y]
    congr 1
    ext x
    simp only [Function.comp_apply, wvec_append, Equiv.apply_symm_apply, e]
  have h1 := quad_mixPow_ge_unmixed π z hε0 hε1.le (t + t) y'
  rw [quad_spectral] at h1
  have hpos : 0 < (1 - ε) ^ (t + t) := pow_pos (by linarith) _
  rw [transpose_eU_mulVec]
  simp only [hw]
  rw [le_inv_mul_iff₀ hpos]
  exact h1

/-- **The tail of `U`** (lines 1087–1090): `‖w - U w‖² ≤ 2 exp(1 - h/(8 L₀ √(2t)))` when
`a ≤ m_{2t}` and `θ = e^{-a+h}`. -/
theorem tail_U (hT : TailBound) [Nonempty W] (π : FinDist Z) (z : Z → W → ℝ)
    (hz : ∀ i, 0 < π.prob i → z i ⬝ᵥ z i ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL : 1 ≤ Real.log (Fintype.card W / ε)) (ht : 1 ≤ t) {y : W → ℝ} (hy : y ⬝ᵥ y = 1)
    {a h : ℝ} (hh : 0 ≤ h) (ha : a ≤ tmean π z ε (t + t) y) :
    (wvec t y - uProj π z ε t (Real.exp (-a + h)) *ᵥ wvec t y) ⬝ᵥ
      (wvec t y - uProj π z ε t (Real.exp (-a + h)) *ᵥ wvec t y) ≤
      2 * Real.exp (1 - h / (8 * Real.log (Fintype.card W / ε) * Real.sqrt ((t + t : ℕ) : ℝ))) := by
  rw [uProj, dot_sub_specProj (eU_mul_transpose π z ε t) (transpose_mul_eU π z ε t),
    transpose_eU_mulVec_wvec]
  have hTB : ∑ k, (if h < |tx π z ε (t + t) k - tmean π z ε (t + t) y| then
      tcoef π z ε (t + t) y k ^ 2 else 0) ≤
      2 * Real.exp (1 - h / (8 * Real.log (Fintype.card W / ε) * Real.sqrt ((t + t : ℕ) : ℝ))) :=
    hT Z W π z hz ε hε0 hε1 hL (t + t) (by omega) y hy h hh
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) hTB
  split_ifs with h1 h2 h2
  · positivity
  · exact le_rfl
  · exact le_rfl
  · exfalso
    apply h2
    have hpos : 0 < (isHermitian_mixPow π z ε (t + t)).eigenvalues k :=
      lt_trans (Real.exp_pos _) (not_le.mp h1)
    have hlog : -a + h < Real.log ((isHermitian_mixPow π z ε (t + t)).eigenvalues k) := by
      rw [Real.lt_log_iff_exp_lt hpos]
      exact not_le.mp h1
    rw [tx]
    rw [lt_abs]
    right
    linarith

/-- **The tail of `V`** (lines 1087–1090): `‖w - V w‖² ≤ 2 · 2 exp(1 - (h/2)/(8 L₀ √t))` when
`2 m_t < b + h` and `φ = e^{-b-2h}`. -/
theorem tail_V (hT : TailBound) [Nonempty W] (π : FinDist Z) (z : Z → W → ℝ)
    (hz : ∀ i, 0 < π.prob i → z i ⬝ᵥ z i = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL : 1 ≤ Real.log (Fintype.card W / ε)) (ht : 1 ≤ t) {y : W → ℝ} (hy : y ⬝ᵥ y = 1)
    {b h : ℝ} (hh : 0 ≤ h) (hb : 2 * tmean π z ε t y < b + h) :
    (wvec t y - vProj π z ε t (Real.exp (-b - 2 * h)) *ᵥ wvec t y) ⬝ᵥ
      (wvec t y - vProj π z ε t (Real.exp (-b - 2 * h)) *ᵥ wvec t y) ≤
      2 * (2 * Real.exp (1 - h / 2 / (8 * Real.log (Fintype.card W / ε) * Real.sqrt (t : ℝ)))) := by
  set c := tcoef π z ε t y with hc
  set x := tx π z ε t with hx
  set m := tmean π z ε t y with hm
  set A : (Fin t → W) → ℝ := fun k => if h / 2 < |x k - m| then 1 else 0 with hA
  have hTB : ∑ k, (if h / 2 < |x k - m| then c k ^ 2 else 0) ≤
      2 * Real.exp (1 - h / 2 / (8 * Real.log (Fintype.card W / ε) * Real.sqrt (t : ℝ))) :=
    hT Z W π z (fun i hi => (hz i hi).le) ε hε0 hε1 hL t ht y hy (h / 2) (by linarith)
  have hc1 : ∑ k, c k ^ 2 = 1 := sum_tcoef_sq π z ε t hy
  have hpos : ∀ k, 0 < (isHermitian_mixPow π z ε t).eigenvalues k := fun k =>
    lt_of_lt_of_le (by have := Fintype.card_pos (α := W); positivity)
      (eigen_mixPow_bounds π z hz hε0.le hε1.le t k).1
  have hwv : wvec t y = fun κ => tpowv t y κ.1 * tpowv t y κ.2 := rfl
  rw [vProj, dot_sub_specProj (eV_mul_transpose π z ε t) (transpose_mul_eV π z ε t), eV, hwv,
    transpose_kronE_mulVec]
  show ∑ k : (Fin t → W) × (Fin t → W),
      (if Real.exp (-b - 2 * h) ≤ lamV π z ε t k then 0 else (c k.1 * c k.2) ^ 2) ≤ _
  have hA0 : ∀ k, 0 ≤ A k := fun k => by simp only [hA]; split_ifs <;> norm_num
  have hpt : ∀ k : (Fin t → W) × (Fin t → W),
      (if Real.exp (-b - 2 * h) ≤ lamV π z ε t k then 0 else (c k.1 * c k.2) ^ 2) ≤
        (A k.1 * c k.1 ^ 2) * c k.2 ^ 2 + c k.1 ^ 2 * (A k.2 * c k.2 ^ 2) := by
    intro k
    split_ifs with h1
    · have := hA0 k.1
      have := hA0 k.2
      positivity
    · have hlam : Real.log (lamV π z ε t k) < -b - 2 * h := by
        rw [Real.log_lt_iff_lt_exp (show 0 < lamV π z ε t k from mul_pos (hpos _) (hpos _))]
        exact not_le.mp h1
      rw [lamV, Real.log_mul (hpos _).ne' (hpos _).ne'] at hlam
      have e1 : x k.1 = -Real.log ((isHermitian_mixPow π z ε t).eigenvalues k.1) := rfl
      have e2 : x k.2 = -Real.log ((isHermitian_mixPow π z ε t).eigenvalues k.2) := rfl
      have hn1 := mul_nonneg (sq_nonneg (c k.1)) (mul_nonneg (hA0 k.2) (sq_nonneg (c k.2)))
      have hn2 := mul_nonneg (mul_nonneg (hA0 k.1) (sq_nonneg (c k.1))) (sq_nonneg (c k.2))
      by_cases hk : h / 2 < x k.1 - m
      · have hA1 : A k.1 = 1 := ite_eq_left (lt_of_lt_of_le hk (le_abs_self _))
        rw [hA1, mul_pow, one_mul]
        linarith
      · have hA2 : A k.2 = 1 := ite_eq_left (lt_of_lt_of_le (by linarith) (le_abs_self _))
        rw [hA2, mul_pow, one_mul]
        linarith
  have hsA : ∑ k, A k * c k ^ 2 ≤
      2 * Real.exp (1 - h / 2 / (8 * Real.log (Fintype.card W / ε) * Real.sqrt (t : ℝ))) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) hTB
    simp only [hA]
    split_ifs <;> ring
  calc _ ≤ ∑ k : (Fin t → W) × (Fin t → W),
        ((A k.1 * c k.1 ^ 2) * c k.2 ^ 2 + c k.1 ^ 2 * (A k.2 * c k.2 ^ 2)) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = (∑ k, A k * c k ^ 2) * (∑ k, c k ^ 2) + (∑ k, c k ^ 2) * (∑ k, A k * c k ^ 2) := by
        rw [Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) (sum_prod_mul (fun a => A a * c a ^ 2) (fun b => c b ^ 2))
          (sum_prod_mul (fun a => c a ^ 2) (fun b => A b * c b ^ 2))
    _ ≤ _ := by rw [hc1]; linarith

end Proj

end CommunicationComplexity.SubpolyRank.Samples.Compare
