import CommunicationComplexity.Bounds.CubeRootRank.SingularCoordinates

/-!
# Existence of singular coordinates

`exists_singularCoords`: every sign matrix with positive probability laws on its rows and
columns has singular coordinates (`SingularCoords`), with at most as many coordinates as
columns. This is the weighted singular value decomposition in Song–Zhang's Definition
"Singular coordinates and coefficient lists".

## Proof

Let `G = diag(√μ) S diag(√ν)` and diagonalize `G^T G = U diag(d) U^T` with `U` orthogonal.
The coordinates are indexed by the columns `j` with `d_j > 0`: `σ_j = √d_j`,
`v_y(j) = U_{yj} / √ν_y` and `u_x(j) = (G U)_{xj} / (σ_j √μ_x)`. The columns of `G U` with
`d_j = 0` vanish, so `G = (G U) U^T` is the sum over the columns with `d_j > 0`.

## Differences from the paper

The paper takes a singular value decomposition of `G`. Here only the eigendecomposition of
`G^T G` is used; the left singular vectors are `G q_j / σ_j`. That the number of coordinates
equals the real rank of `S` is proved afterwards (`SingularCoords.eq_rank` and
`exists_singularCoords_rank` in `SingularRank.lean`).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Existence of singular coordinates.** A sign matrix with positive probability laws on
its rows and columns has singular coordinates, with at most `|Y|` coordinates. -/
theorem exists_singularCoords {S : X → Y → ℤ} (hS : ∀ x y, S x y = 1 ∨ S x y = -1)
    {μ : X → ℝ} {ν : Y → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) (hμ0 : ∀ x, 0 < μ x)
    (hν0 : ∀ y, 0 < ν y) :
    ∃ r, r ≤ Fintype.card Y ∧ Nonempty (SingularCoords S μ ν r) := by
  classical
  set G : Matrix X Y ℝ := Matrix.of fun x y => Real.sqrt (μ x) * S x y * Real.sqrt (ν y)
    with hG
  have hH : (Gᴴ * G).IsHermitian := isHermitian_conjTranspose_mul_self G
  have hpsd : (Gᴴ * G).PosSemidef := posSemidef_conjTranspose_mul_self G
  obtain ⟨U, hUtU, hUUt, hspec⟩ := exists_orthogonal_diag hH
  have hd0 : ∀ j, 0 ≤ hH.eigenvalues j := fun j => hpsd.eigenvalues_nonneg j
  obtain ⟨d, hd⟩ : ∃ d, d = hH.eigenvalues := ⟨_, rfl⟩
  rw [← hd] at hspec hd0
  rw [conjTranspose_eq_transpose_of_trivial] at hspec
  set P : Matrix X Y ℝ := G * U with hP
  have hPP : Pᵀ * P = diagonal d := by
    calc Pᵀ * P = Uᵀ * (Gᵀ * G) * U := by
          rw [hP, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Uᵀ * U) * diagonal d * (Uᵀ * U) := by rw [hspec]; simp only [Matrix.mul_assoc]
      _ = diagonal d := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hPU : P * Uᵀ = G := by rw [hP, Matrix.mul_assoc, hUUt, Matrix.mul_one]
  have hPPapp : ∀ j l, ∑ x, P x j * P x l = if j = l then d j else 0 := by
    intro j l
    have := congrFun (congrFun hPP j) l
    simpa [Matrix.mul_apply, diagonal_apply] using this
  have hUUapp : ∀ j l, ∑ y, U y j * U y l = if j = l then 1 else 0 := by
    intro j l
    have := congrFun (congrFun hUtU j) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hPcol : ∀ j, d j = 0 → ∀ x, P x j = 0 := by
    intro j hj x
    have h := hPPapp j j
    simp only [↓reduceIte, hj] at h
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_self_nonneg (P x j)).1 h x
      (Finset.mem_univ x)
    exact mul_self_eq_zero.1 h2
  set e := Fintype.equivFin {j : Y // 0 < d j} with he
  have hJsum : ∀ f : Y → ℝ, (∀ j, d j = 0 → f j = 0) →
      ∑ k : Fin (Fintype.card {j : Y // 0 < d j}), f (e.symm k).1 = ∑ j, f j := by
    intro f hf
    rw [Equiv.sum_comp e.symm fun j : {j : Y // 0 < d j} => f j.1,
      ← Fintype.sum_subtype_add_sum_subtype (fun j => 0 < d j) f]
    have h0 : ∑ j : {j : Y // ¬ 0 < d j}, f j = 0 :=
      Finset.sum_eq_zero fun j _ => hf j (le_antisymm (not_lt.1 j.2) (hd0 j))
    rw [h0, add_zero]
  have hsμ : ∀ x, 0 < Real.sqrt (μ x) := fun x => Real.sqrt_pos.2 (hμ0 x)
  have hsν : ∀ y, 0 < Real.sqrt (ν y) := fun y => Real.sqrt_pos.2 (hν0 y)
  have hsd : ∀ k : Fin (Fintype.card {j : Y // 0 < d j}), 0 < Real.sqrt (d (e.symm k).1) :=
    fun k => Real.sqrt_pos.2 (e.symm k).2
  have hinj : ∀ k l : Fin (Fintype.card {j : Y // 0 < d j}),
      (e.symm k).1 = (e.symm l).1 ↔ k = l := fun k l =>
    ⟨fun h => e.symm.injective (Subtype.ext h), fun h => by rw [h]⟩
  refine ⟨Fintype.card {j : Y // 0 < d j}, Fintype.card_subtype_le _, ⟨{
    σ := fun k => Real.sqrt (d (e.symm k).1)
    u := fun x k => P x (e.symm k).1 / (Real.sqrt (d (e.symm k).1) * Real.sqrt (μ x))
    v := fun y k => U y (e.symm k).1 / Real.sqrt (ν y)
    sign := hS
    isLaw_μ := hμ
    isLaw_ν := hν
    μ_pos := hμ0
    ν_pos := hν0
    σ_pos := hsd
    expansion := ?_
    moment_u := ?_
    moment_v := ?_ }⟩⟩
  · intro x y
    have h1 : ∀ k : Fin (Fintype.card {j : Y // 0 < d j}),
        P x (e.symm k).1 / (Real.sqrt (d (e.symm k).1) * Real.sqrt (μ x)) *
          Real.sqrt (d (e.symm k).1) * (U y (e.symm k).1 / Real.sqrt (ν y)) =
        P x (e.symm k).1 * U y (e.symm k).1 / (Real.sqrt (μ x) * Real.sqrt (ν y)) := by
      intro k
      have := (hsd k).ne'
      have := (hsμ x).ne'
      have := (hsν y).ne'
      field_simp
    simp only [h1]
    rw [← Finset.sum_div, hJsum (fun j => P x j * U y j) fun j hj => by
      rw [hPcol j hj x, zero_mul]]
    have h2 : ∑ j, P x j * U y j = G x y := by
      have := congrFun (congrFun hPU x) y
      simpa [Matrix.mul_apply] using this
    rw [h2, hG, Matrix.of_apply]
    have := (hsμ x).ne'
    have := (hsν y).ne'
    field_simp
  · ext k l
    have h1 : ∀ x, μ x * (P x (e.symm k).1 / (Real.sqrt (d (e.symm k).1) * Real.sqrt (μ x)) *
        (P x (e.symm l).1 / (Real.sqrt (d (e.symm l).1) * Real.sqrt (μ x)))) =
        P x (e.symm k).1 * P x (e.symm l).1 /
          (Real.sqrt (d (e.symm k).1) * Real.sqrt (d (e.symm l).1)) := by
      intro x
      have hk := (hsd k).ne'
      have hl := (hsd l).ne'
      have hs := (hsμ x).ne'
      have h2 : μ x = Real.sqrt (μ x) * Real.sqrt (μ x) :=
        (Real.mul_self_sqrt (hμ0 x).le).symm
      generalize Real.sqrt (μ x) = s at h2 hs ⊢
      rw [h2]
      field_simp
    simp only [moment_def, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      h1]
    rw [← Finset.sum_div, hPPapp, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
      rw [Real.mul_self_sqrt (e.symm k).2.le, div_self (e.symm k).2.ne']
    · have hne : ¬ (e.symm k).1 = (e.symm l).1 := fun h => hkl ((hinj k l).1 h)
      simp only [hkl, hne, ↓reduceIte, zero_div]
  · ext k l
    have h1 : ∀ y, ν y * (U y (e.symm k).1 / Real.sqrt (ν y) *
        (U y (e.symm l).1 / Real.sqrt (ν y))) = U y (e.symm k).1 * U y (e.symm l).1 := by
      intro y
      have hs := (hsν y).ne'
      have h2 : ν y = Real.sqrt (ν y) * Real.sqrt (ν y) :=
        (Real.mul_self_sqrt (hν0 y).le).symm
      generalize Real.sqrt (ν y) = s at h2 hs ⊢
      rw [h2]
      field_simp
    simp only [moment_def, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      h1]
    rw [hUUapp, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]
    · have hne : ¬ (e.symm k).1 = (e.symm l).1 := fun h => hkl ((hinj k l).1 h)
      simp only [hkl, hne, ↓reduceIte]

end CommunicationComplexity.CubeRootRank
