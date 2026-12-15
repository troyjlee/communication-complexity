import CommunicationComplexity.Bounds.CubeRootRank.AnchorInterpolation
import CommunicationComplexity.Bounds.CubeRootRank.SingularCoordinates
import CommunicationComplexity.Bounds.CubeRootRank.Interfaces

/-!
# The matrix `W`, the anchor selection and the constants of Lemma 3.13

Song–Zhang, proof of Lemma 3.13 (step 7 of `docs/plans/CUBE_ROOT_RANK_PLAN.md`).

* `anchorW σ Q = (I + Σ⁻¹ Q Σ⁻¹ + Σ⁻² / r)^{1/2}`, for `σ > 0` (every theorem about it assumes
  `∀ k, 0 < σ k`; two proofs, `one_le_anchorSq` and `anchorW_transpose`, do not need the sign):
  symmetric, `W ⪰ I`, `Σ⁻² ⪯ r W²`. The matrix
  `M` under the root is `⪰ I` (`one_le_anchorSq`), so `W = CFC.sqrt M` is symmetric with
  `W² = M`; `W ⪰ I` because the spectrum of `M` lies in `[1, ∞)` and `W = cfc √· M`. The
  quadratic form is `‖W z‖² = ‖z‖² + (Σ⁻¹z)ᵀ Q (Σ⁻¹z) + ‖Σ⁻¹z‖² / r`
  (`anchorW_mulVec_dotProduct`).
* Markov's inequality: `‖W s_x‖² = 1 + u_xᵀ (Q + I / r) u_x` with `s_x = Σ u_x`
  (`dotProduct_anchorW_sigma_mul_u`), so `E_μ[‖W s_x‖²] = 1 + tr Q + 1 = 3`, and
  `‖W s_x‖² > 17` has mass at most `2 / 16 = 1/8` (`sum_filter_anchorW_le`).
* One representative of each class of equal rows (`exists_reps`, by induction on `G`), the law
  of the classes (`classLaw`), and the mass of a lifted set of classes (`sum_filter_exists_eq`):
  a row lies in the class of at most one representative (`sum_sum_filter_eq_of_injOn`).
* The numerical inequalities of the assembly (`cube_reg_bounds`, `cube_trace_param_le`,
  `one_le_cubeScale`, `cubeScale_le`, `cube_final_le`), written in `x = n^{1/3}`: `k = 10⁴ x`,
  `n / k = x² / 10⁴`, `D_0 = 10⁴ x²` (`cube_div_cubeK_and_cubeD_eq`) and `x ≥ 2⁴³` for
  `n ≥ 2¹³⁰` (`two_pow_le_cube_root`).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

section W

variable {r : ℕ}

/-- `W = (I + Σ⁻¹ Q Σ⁻¹ + Σ⁻² / r)^{1/2}`, with `Σ = diag(σ)` and `Σ⁻¹ = invDiag σ`. It is used
only for `σ > 0`, where `invDiag σ` is the inverse of `diag(σ)`: every theorem about it assumes
`∀ k, 0 < σ k`, so none relies on the convention `0⁻¹ = 0`. -/
noncomputable def anchorW (σ : Fin r → ℝ) (Q : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  CFC.sqrt (1 + invDiag σ * Q * invDiag σ + (r : ℝ)⁻¹ • (invDiag σ * invDiag σ))

/-- The matrix under the square root is at least the identity:
`I ⪯ I + Σ⁻¹ Q Σ⁻¹ + Σ⁻² / r` (for `σ > 0`; the proof does not use the sign). -/
theorem one_le_anchorSq {σ : Fin r → ℝ} (_hσ : ∀ k, 0 < σ k) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.PosSemidef) :
    1 ≤ 1 + invDiag σ * Q * invDiag σ + (r : ℝ)⁻¹ • (invDiag σ * invDiag σ) := by
  have hDt : (invDiag σ)ᵀ = invDiag σ := diagonal_transpose _
  have hJ : (invDiag σ * Q * invDiag σ).PosSemidef := by
    simpa [hDt] using hQ.conjTranspose_mul_mul_same (invDiag σ)
  have hD : (invDiag σ * invDiag σ).PosSemidef := by
    simpa [hDt] using posSemidef_conjTranspose_mul_self (invDiag σ)
  have h := hJ.add (hD.smul (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) r)))
  rw [add_assoc]
  exact le_add_of_nonneg_right (nonneg_iff_posSemidef.2 h)

/-- `W` is symmetric (for `σ > 0`; the proof does not use the sign). -/
theorem anchorW_transpose {σ : Fin r → ℝ} (_hσ : ∀ k, 0 < σ k) (Q : Matrix (Fin r) (Fin r) ℝ) :
    (anchorW σ Q)ᵀ = anchorW σ Q := by
  have h := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg
    (1 + invDiag σ * Q * invDiag σ + (r : ℝ)⁻¹ • (invDiag σ * invDiag σ)))).1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

/-- `W² = I + Σ⁻¹ Q Σ⁻¹ + Σ⁻² / r`. -/
theorem anchorW_mul_self {σ : Fin r → ℝ} (hσ : ∀ k, 0 < σ k) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.PosSemidef) :
    anchorW σ Q * anchorW σ Q =
      1 + invDiag σ * Q * invDiag σ + (r : ℝ)⁻¹ • (invDiag σ * invDiag σ) :=
  CFC.sqrt_mul_sqrt_self _
    ((nonneg_iff_posSemidef.2 PosSemidef.one).trans (one_le_anchorSq hσ hQ))

/-- `W ⪰ I`. -/
theorem one_le_anchorW {σ : Fin r → ℝ} (hσ : ∀ k, 0 < σ k) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.PosSemidef) : 1 ≤ anchorW σ Q := by
  set M := 1 + invDiag σ * Q * invDiag σ + (r : ℝ)⁻¹ • (invDiag σ * invDiag σ) with hM
  have h1 : 1 ≤ M := one_le_anchorSq hσ hQ
  have h0 : 0 ≤ M := (nonneg_iff_posSemidef.2 PosSemidef.one).trans h1
  have hsa : IsSelfAdjoint M := IsSelfAdjoint.of_nonneg h0
  rw [anchorW, ← hM, CFC.sqrt_eq_real_sqrt M h0, cfcₙ_eq_cfc, one_le_cfc_iff Real.sqrt M]
  intro x hx
  exact Real.one_le_sqrt.2 ((algebraMap_le_iff_le_spectrum (r := (1 : ℝ)) (a := M)).1
    (by simpa using h1) x hx)

/-- `‖W z‖² = ‖z‖² + (Σ⁻¹z)ᵀ Q (Σ⁻¹z) + ‖Σ⁻¹ z‖² / r`. -/
theorem anchorW_mulVec_dotProduct {σ : Fin r → ℝ} (hσ : ∀ k, 0 < σ k)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.PosSemidef) (z : Fin r → ℝ) :
    anchorW σ Q *ᵥ z ⬝ᵥ anchorW σ Q *ᵥ z =
      z ⬝ᵥ z + invDiag σ *ᵥ z ⬝ᵥ Q *ᵥ (invDiag σ *ᵥ z) +
        (r : ℝ)⁻¹ * (invDiag σ *ᵥ z ⬝ᵥ invDiag σ *ᵥ z) := by
  have hD : ∀ v w : Fin r → ℝ, v ⬝ᵥ invDiag σ *ᵥ w = invDiag σ *ᵥ v ⬝ᵥ w := fun v w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, invDiag, diagonal_transpose]
  have e : anchorW σ Q *ᵥ z ⬝ᵥ anchorW σ Q *ᵥ z = z ⬝ᵥ (anchorW σ Q * anchorW σ Q) *ᵥ z := by
    rw [← mulVec_mulVec, dotProduct_mulVec z (anchorW σ Q), ← mulVec_transpose,
      anchorW_transpose hσ]
  rw [e, anchorW_mul_self hσ hQ]
  simp only [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec, hD]

/-- `Σ⁻² ⪯ r W²`, for `σ > 0`. -/
theorem sum_div_sq_le_anchorW {σ : Fin r → ℝ} (hσ : ∀ k, 0 < σ k)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.PosSemidef) (z : Fin r → ℝ) :
    ∑ α, (z α / σ α) ^ 2 ≤ r * (anchorW σ Q *ᵥ z ⬝ᵥ anchorW σ Q *ᵥ z) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have e : ∑ α, (z α / σ α) ^ 2 = invDiag σ *ᵥ z ⬝ᵥ invDiag σ *ᵥ z := by
    simp only [invDiag, mulVec_diagonal, dotProduct, div_eq_mul_inv, sq]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h1 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun α _ => mul_self_nonneg (z α)
  have h2 := hQ.dotProduct_mulVec_nonneg (invDiag σ *ᵥ z)
  rw [star_trivial] at h2
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [anchorW_mulVec_dotProduct hσ hQ z, e, mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hr',
    one_mul]
  have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [mul_nonneg this h1, mul_nonneg this h2]

/-- For singular coordinates, `‖W s_x‖² = 1 + u_xᵀ Q u_x + ‖u_x‖² / r` with `s_x = Σ u_x`. -/
theorem dotProduct_anchorW_sigma_mul_u {X Y : Type*} [Fintype X] [Fintype Y] {S : X → Y → ℤ}
    {μ : X → ℝ} {ν : Y → ℝ} (sc : SingularCoords S μ ν r) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.PosSemidef) (x : X) :
    anchorW sc.σ Q *ᵥ (fun k => sc.σ k * sc.u x k) ⬝ᵥ
        anchorW sc.σ Q *ᵥ (fun k => sc.σ k * sc.u x k) =
      1 + (sc.u x ⬝ᵥ Q *ᵥ sc.u x +
        (r : ℝ)⁻¹ * (sc.u x ⬝ᵥ (1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ sc.u x)) := by
  have hD : invDiag sc.σ *ᵥ (fun k => sc.σ k * sc.u x k) = sc.u x := by
    funext k
    rw [invDiag, mulVec_diagonal, ← mul_assoc, inv_mul_cancel₀ (sc.σ_pos k).ne', one_mul]
  have h1 : (fun k => sc.σ k * sc.u x k) ⬝ᵥ (fun k => sc.σ k * sc.u x k) = 1 := by
    rw [← sc.sum_sigma_mul_u_sq x, dotProduct]
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  rw [anchorW_mulVec_dotProduct sc.σ_pos hQ, hD, h1, one_mulVec, add_assoc]

/-- **Markov's inequality for the anchor norms.** For singular coordinates and a trace-one
positive semidefinite `Q`, the rows with `‖W s_x‖² > 17`, `s_x = Σ u_x`, have mass at most
`1/8`. -/
theorem sum_filter_anchorW_le {X Y : Type*} [Fintype X] [Fintype Y] {S : X → Y → ℤ}
    {μ : X → ℝ} {ν : Y → ℝ} (sc : SingularCoords S μ ν r) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.PosSemidef) (hQ1 : Q.trace = 1) :
    ∑ x ∈ Finset.univ.filter (fun x => 17 <
        anchorW sc.σ Q *ᵥ (fun k => sc.σ k * sc.u x k) ⬝ᵥ
          anchorW sc.σ Q *ᵥ (fun k => sc.σ k * sc.u x k)), μ x ≤ 1 / 8 := by
  set g : X → ℝ := fun x =>
    sc.u x ⬝ᵥ Q *ᵥ sc.u x + (r : ℝ)⁻¹ * (sc.u x ⬝ᵥ (1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ sc.u x)
    with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    have h1 := hQ.dotProduct_mulVec_nonneg (sc.u x)
    have h2 := PosSemidef.one.dotProduct_mulVec_nonneg (n := Fin r) (R := ℝ) (sc.u x)
    rw [star_trivial] at h1 h2
    exact add_nonneg h1 (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg r)) h2)
  have hE : ∑ x, μ x * g x = 2 := by
    have h1 := sum_mul_quadForm sc.moment_u Q
    have h2 := sum_mul_quadForm sc.moment_u (1 : Matrix (Fin r) (Fin r) ℝ)
    have hr : (r : ℝ) ≠ 0 := by exact_mod_cast sc.pos.ne'
    rw [trace_one, Fintype.card_fin] at h2
    simp only [hg, mul_add, Finset.sum_add_distrib, mul_left_comm (μ _) (r : ℝ)⁻¹,
      ← Finset.mul_sum, h1, h2, hQ1, inv_mul_cancel₀ hr]
    norm_num
  calc ∑ x ∈ Finset.univ.filter (fun x => 17 <
        anchorW sc.σ Q *ᵥ (fun k => sc.σ k * sc.u x k) ⬝ᵥ
          anchorW sc.σ Q *ᵥ (fun k => sc.σ k * sc.u x k)), μ x
      ≤ ∑ x ∈ Finset.univ.filter (fun x => 17 <
        anchorW sc.σ Q *ᵥ (fun k => sc.σ k * sc.u x k) ⬝ᵥ
          anchorW sc.σ Q *ᵥ (fun k => sc.σ k * sc.u x k)), μ x * g x / 16 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have h := (Finset.mem_filter.1 hx).2
        rw [dotProduct_anchorW_sigma_mul_u sc hQ x] at h
        have := sc.μ_pos x
        change 17 < 1 + g x at h
        nlinarith
    _ ≤ ∑ x, μ x * g x / 16 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => div_nonneg (mul_nonneg (sc.μ_pos x).le (hg0 x)) (by norm_num)
    _ = 1 / 8 := by rw [← Finset.sum_div, hE]; norm_num

end W

section Reps

variable {X E : Type*} [DecidableEq E]

/-- One representative of each class of rows with equal `s` inside `G`. -/
theorem exists_reps (s : X → E) (G : Finset X) :
    ∃ R ⊆ G, Set.InjOn s R ∧ ∀ x ∈ G, ∃ a ∈ R, s x = s a := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | insert b G _ ih =>
    obtain ⟨R, hRG, hinj, hcov⟩ := ih
    by_cases hb : ∃ a ∈ R, s b = s a
    · refine ⟨R, hRG.trans (Finset.subset_insert b G), hinj, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · exact hcov x hx
    · refine ⟨insert b R, Finset.insert_subset_insert b hRG, ?_, fun x hx => ?_⟩
      · rw [Finset.coe_insert, Set.injOn_insert fun h => hb ⟨b, h, rfl⟩]
        refine ⟨hinj, fun ⟨a, ha, he⟩ => hb ⟨a, ha, he.symm⟩⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨x, Finset.mem_insert_self x R, rfl⟩
        · obtain ⟨a, ha, he⟩ := hcov x hx
          exact ⟨a, Finset.mem_insert_of_mem ha, he⟩

/-- The law of the classes: the mass of the class of `a` inside `G`, relative to the mass of
`G`. -/
noncomputable def classLaw (μ : X → ℝ) (s : X → E) (G : Finset X) (a : X) : ℝ :=
  (∑ x ∈ G.filter (fun x => s x = s a), μ x) / ∑ x ∈ G, μ x

/-- Summing the class masses over a set `A` of representatives with distinct values of `s`:
a row lies in at most one of the classes. -/
theorem sum_sum_filter_eq_of_injOn {μ : X → ℝ} {s : X → E} {G : Finset X} {R : Finset X}
    (hinj : Set.InjOn s R) (A : Finset R) :
    ∑ a ∈ A, ∑ x ∈ G.filter (fun x => s x = s a), μ x =
      ∑ x ∈ G.filter (fun x => ∃ a ∈ A, s x = s a), μ x := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∃ a ∈ A, s x = s a
  · obtain ⟨a, ha, he⟩ := h
    rw [ite_eq_left ⟨a, ha, he⟩, Finset.sum_eq_single_of_mem a ha fun b _ hba => ?_, ite_eq_left he]
    refine ite_eq_right fun hb => hba (Subtype.ext (hinj b.2 a.2 ?_))
    rw [← hb, he]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun a ha => ite_eq_right fun he => h ⟨a, ha, he⟩

theorem isLaw_classLaw {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) {s : X → E} {G : Finset X}
    (hG : 0 < ∑ x ∈ G, μ x) {R : Finset X} (hinj : Set.InjOn s R)
    (hcov : ∀ x ∈ G, ∃ a ∈ R, s x = s a) : IsLaw (fun a : R => classLaw μ s G a) := by
  refine ⟨fun a => div_nonneg (Finset.sum_nonneg fun x _ => hμ x) hG.le, ?_⟩
  have e := sum_sum_filter_eq_of_injOn (μ := μ) (G := G) hinj Finset.univ
  have hf : G.filter (fun x => ∃ a ∈ (Finset.univ : Finset R), s x = s a) = G := by
    refine Finset.filter_true_of_mem fun x hx => ?_
    obtain ⟨a, ha, he⟩ := hcov x hx
    exact ⟨⟨a, ha⟩, Finset.mem_univ _, he⟩
  simp only [classLaw, ← Finset.sum_div, e, hf]
  exact div_self hG.ne'

/-- The rows of `G` in the classes of a set `A` of representatives carry the mass of `G` times
the class mass of `A`. -/
theorem sum_filter_exists_eq {μ : X → ℝ} {s : X → E} {G : Finset X} (hG : 0 < ∑ x ∈ G, μ x)
    {R : Finset X} (hinj : Set.InjOn s R) (A : Finset R) :
    ∑ x ∈ G.filter (fun x => ∃ a ∈ A, s x = s a), μ x =
      (∑ x ∈ G, μ x) * ∑ a ∈ A, classLaw μ s G a := by
  simp only [classLaw, ← Finset.sum_div, sum_sum_filter_eq_of_injOn hinj A]
  rw [mul_div_cancel₀ _ hG.ne']

end Reps

section Constants

/-- `(n^{1/3})³ = n`. -/
theorem cube_root_pow_three (n : ℕ) : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-- For `n ≥ 2^130`: `n^{1/3} ≥ 2^43`. -/
theorem two_pow_le_cube_root {n : ℕ} (hn : 2 ^ 130 ≤ n) :
    (2 : ℝ) ^ 43 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hx0 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hn' : (2 : ℝ) ^ 130 ≤ n := by exact_mod_cast hn
  by_contra h
  push Not at h
  have h3 := pow_lt_pow_left₀ h hx0 (by norm_num : (3 : ℕ) ≠ 0)
  rw [cube_root_pow_three] at h3
  norm_num at h3
  linarith

/-- With `x = n^{1/3} > 0`: `n / k = x² / 10⁴` and `D_0 = 10⁸ n / k = 10⁴ x²`. -/
theorem cube_div_cubeK_and_cubeD_eq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / cubeK n = ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / 10 ^ 4 ∧
      cubeD n = 10 ^ 4 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hx : 0 < (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have h3 := cube_root_pow_three n
  set x := (n : ℝ) ^ (1 / 3 : ℝ)
  have hK : cubeK n = 10 ^ 4 * x := rfl
  refine ⟨?_, ?_⟩
  · rw [hK, ← h3]
    field_simp
  · rw [cubeD, hK, ← h3]
    field_simp

/-- The scale `V = n/k` of the regularization lies in `[1, n]`. -/
theorem cube_reg_bounds {n : ℕ} (hn : 2 ^ 130 ≤ n) :
    1 ≤ (n : ℝ) / cubeK n ∧ (n : ℝ) / cubeK n ≤ n := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_two_pow) hn
  have hx := two_pow_le_cube_root hn
  have h3 := cube_root_pow_three n
  rw [(cube_div_cubeK_and_cubeD_eq hn1).1]
  set x := (n : ℝ) ^ (1 / 3 : ℝ)
  rw [← h3]
  have hx1 : (10 : ℝ) ^ 4 ≤ x := le_trans (by norm_num) hx
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_le_iff₀ (by norm_num)]
    nlinarith

/-- The bound of `anchorRec_trace_le` with `V = 4n/k` and `r ≤ n + 1` is at most
`D_0 = 10^8 n / k`. -/
theorem cube_trace_param_le {n r : ℕ} (hn : 2 ^ 130 ≤ n) (hr : r ≤ n + 1) :
    2 * 10 ^ 5 * (4 * (4 * ((n : ℝ) / cubeK n)) + 2 * Real.sqrt r + 2 + r / cubeK n) + 2 ≤
      cubeD n := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_two_pow) hn
  have hx := two_pow_le_cube_root hn
  have h3 := cube_root_pow_three n
  have hr' : (r : ℝ) ≤ n + 1 := by exact_mod_cast hr
  obtain ⟨e1, e2⟩ := cube_div_cubeK_and_cubeD_eq hn1
  have hK : cubeK n = 10 ^ 4 * (n : ℝ) ^ (1 / 3 : ℝ) := rfl
  rw [e1, e2, hK]
  rw [← h3] at hr'
  set x := (n : ℝ) ^ (1 / 3 : ℝ)
  have hx1 : (10 : ℝ) ^ 6 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 < x := by linarith
  have hrx : (r : ℝ) ≤ 2 * x ^ 3 := by nlinarith
  have hsq : Real.sqrt r ≤ x ^ 2 / 100 := by
    have h4 : (r : ℝ) ≤ (x ^ 2 / 100) ^ 2 := by nlinarith
    calc Real.sqrt r ≤ Real.sqrt ((x ^ 2 / 100) ^ 2) := Real.sqrt_le_sqrt h4
      _ = x ^ 2 / 100 := Real.sqrt_sq (by positivity)
  have hrk : (r : ℝ) / (10 ^ 4 * x) ≤ 2 * x ^ 2 / 10 ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

theorem one_le_cubeScale {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cubeScale n := by
  have hk := (cube_params hn).1
  have hh : (0 : ℝ) ≤ cubeBranch n := Nat.cast_nonneg _
  unfold cubeScale
  nlinarith

/-- `t = O(k log²(2n))`. -/
theorem cubeScale_le {n : ℕ} (hn : 2 ≤ n) :
    cubeScale n ≤ 5000 * cubeK n * Real.log (2 * n) ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk := (cube_params (by omega : 1 ≤ n)).1
  set a := Real.log n with ha
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  have hL : Real.log (2 * n) = Real.log 2 + a := Real.log_mul (by norm_num) (by positivity)
  have h2 := Real.log_two_gt_d9
  have h8 : 2 ≤ Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
    linarith
  have hl : (cubeDepth n : ℝ) ≤ a + 2 := by
    rw [cubeDepth]
    push_cast
    linarith [Nat.ceil_lt_add_one ha0]
  have h12 : Real.log ((n : ℝ) ^ 12) = 12 * a := by
    rw [Real.log_pow, ← ha]
    push_cast
    ring
  have hh : (cubeBranch n : ℝ) ≤ 12 * a ^ 2 + 30 * a + 1 := by
    rw [cubeBranch, h12]
    have hnum : 0 ≤ (2 * cubeDepth n + 1 : ℝ) * (12 * a) := by positivity
    have hc := Nat.ceil_lt_add_one (div_nonneg hnum (by linarith : (0 : ℝ) ≤ Real.log 8))
    have hd : (2 * cubeDepth n + 1 : ℝ) * (12 * a) / Real.log 8 ≤
        (2 * cubeDepth n + 1 : ℝ) * (12 * a) / 2 :=
      div_le_div_of_nonneg_left hnum (by norm_num) h8
    have hm : (2 * cubeDepth n + 1 : ℝ) * (12 * a) ≤ (2 * (a + 2) + 1) * (12 * a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hs : 64 * (2 * (cubeBranch n : ℝ) + 1) ≤ 5000 * Real.log (2 * n) ^ 2 := by
    rw [hL]
    nlinarith
  unfold cubeScale
  nlinarith

/-- **The final count.** The bound of Lemma 3.11 at `C = √17`, `t = cubeScale n` and
`b = 112 k log³(2n) + log 2`, plus `log 2` for the anchor conditioning and twice the
log-likelihood bound of the regularization, is at most `10^18 n^{1/3} log⁷(2n)`. -/
theorem cube_final_le {n : ℕ} (hn : 2 ^ 130 ≤ n) :
    504000000 * (1 + Real.sqrt 17 ^ 2) * cubeScale n * Real.log (2 * n) ^ 5 +
        560000 * (112 * cubeK n * Real.log (2 * n) ^ 3 + Real.log 2) * Real.log (2 * n) ^ 3 +
        8 + Real.log 2 +
        2 * (118 * ((n : ℝ) + 1) * Real.log (2 * (n : ℝ) + 2) / ((n : ℝ) / cubeK n)) ≤
      10 ^ 18 * rate n := by
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hk := (cube_params (by omega : 1 ≤ n)).1
  set L := Real.log (2 * (n : ℝ)) with hLdef
  have hL1 : 1 ≤ L := by
    have h4 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_gt_d9]
  have ht := cubeScale_le hn2
  have ht0 : 0 ≤ cubeScale n := le_trans zero_le_one (one_le_cubeScale (by omega))
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have hL0 : 0 ≤ L := by linarith
  have hL3 : L ^ 3 ≤ L ^ 7 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL5 : L ^ 5 ≤ L ^ 7 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL6 : L ^ 6 ≤ L ^ 7 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL7 : L ≤ L ^ 7 := le_self_pow₀ hL1 (by norm_num)
  have hP : 1 ≤ cubeK n * L ^ 7 := by
    have := one_le_pow₀ (n := 7) hL1
    nlinarith
  have hT1 : 504000000 * (1 + Real.sqrt 17 ^ 2) * cubeScale n * L ^ 5 ≤
      504000000 * 18 * 5000 * (cubeK n * L ^ 7) := by
    rw [Real.sq_sqrt (by norm_num)]
    have := mul_le_mul_of_nonneg_right ht (pow_nonneg hL0 5)
    have e : 5000 * cubeK n * L ^ 2 * L ^ 5 = 5000 * (cubeK n * L ^ 7) := by ring
    nlinarith
  have hT2 : 560000 * (112 * cubeK n * L ^ 3 + Real.log 2) * L ^ 3 ≤
      560000 * 113 * (cubeK n * L ^ 7) := by
    have hk3 : 1 ≤ cubeK n * L ^ 3 := by
      have := one_le_pow₀ (n := 3) hL1
      nlinarith
    have e : (112 * cubeK n * L ^ 3 + Real.log 2) * L ^ 3 ≤ 113 * (cubeK n * L ^ 3) * L ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL0 3)
    have e2 : cubeK n * L ^ 3 * L ^ 3 ≤ cubeK n * L ^ 7 := by
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left hL6 (by linarith)
    nlinarith
  have hT4 : 118 * ((n : ℝ) + 1) * Real.log (2 * (n : ℝ) + 2) / ((n : ℝ) / cubeK n) ≤
      472 * (cubeK n * L ^ 7) := by
    have hlog : Real.log (2 * (n : ℝ) + 2) ≤ 2 * L := by
      have h4 : Real.log (2 * (n : ℝ) + 2) ≤ Real.log (2 * (2 * (n : ℝ))) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity)] at h4
      linarith
    have hlog0 : 0 ≤ Real.log (2 * (n : ℝ) + 2) := Real.log_nonneg (by linarith)
    rw [div_le_iff₀ (by positivity)]
    have e : 472 * (cubeK n * L ^ 7) * ((n : ℝ) / cubeK n) = 472 * n * L ^ 7 := by
      field_simp
    rw [e]
    have h1 : ((n : ℝ) + 1) * Real.log (2 * (n : ℝ) + 2) ≤ (2 * n) * (2 * L) :=
      mul_le_mul (by linarith) hlog hlog0 (by linarith)
    nlinarith
  have hrate : rate n = (n : ℝ) ^ (1 / 3 : ℝ) * L ^ 7 := rfl
  have hK : cubeK n = 10 ^ 4 * (n : ℝ) ^ (1 / 3 : ℝ) := rfl
  have hfin : 5 * 10 ^ 13 * (cubeK n * L ^ 7) = 5 * 10 ^ 17 * rate n := by
    rw [hrate, hK]
    ring
  have hr0 : 0 ≤ rate n := by
    rw [hrate]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg (by linarith) 7)
  nlinarith

end Constants

end CommunicationComplexity.CubeRootRank
