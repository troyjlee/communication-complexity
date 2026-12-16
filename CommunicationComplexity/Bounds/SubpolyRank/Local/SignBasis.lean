import CommunicationComplexity.Bounds.SubpolyRank.Local.Pins

/-!
# The maximum-volume basis of a sign matrix (l.1148–1150)

Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), §6, l.1148–1150,
starts from "the maximum determinant basis": a factorization `F_{iy} = R_i^* v_y` of the sign
matrix with `R_i ∈ {±1}^r` and coefficients `|v_y[k]| ≤ 1`. The milestone-0 referee
(`sec6-rectangle.md`, note 6.0) checked that this is a property of `F` alone. This file proves
the pinned statement `SignBasis` (`Local/Pins.lean`), with `r ≤ rank F`.

## The proof

Let `k` be the largest number of linearly independent columns of `F = signMatrix f`
(`Nat.findGreatest`; `k ≤ rank F` by `rank_eq_finrank_span_cols`). Among all `k`-tuples `c` of
columns choose one maximizing the Gram determinant `D(c) = det(F_cᵀ F_c)`
(`Finite.exists_max`). An independent tuple has `D > 0`
(`det_gram_ne_zero_iff_linearIndependent`), so the maximizer is independent, and by maximality
of `k` every column lies in its span (`linearIndependent_finSnoc`): `F_y = ∑_m v_y[m] F_{c_m}`.
Replacing `c_j` by `y` gives the columns `F_c M` with `M` the identity whose column `j` is
`v_y`, so the Gram determinant becomes `det(M)² D(c) = v_y[j]² D(c)` (`gram_eq_of_sum`,
`det_updateCol_one`, from Mathlib's Cramer rule `cramer_one`), and maximality gives
`v_y[j]² ≤ 1`. The rows are `R_i = (F_{i,c_m})_m`, with entries `±1`.
-/

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix
open scoped InnerProductSpace

universe u v

namespace Basis

/-- **The Gram matrix of combinations**: if `u_l = ∑_m M_{ml} v_m` for every `l`, then
`gram u = Mᵀ (gram v) M`. -/
theorem gram_eq_of_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] (v : ι → E) (u : κ → E) (M : Matrix ι κ ℝ)
    (h : ∀ l, u l = ∑ m, M m l • v m) : gram ℝ u = Mᵀ * gram ℝ v * M := by
  ext a b
  simp only [gram_apply, h, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    mul_apply, transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- `det` of the identity with column `j` replaced by `w` is `w j` (Cramer's rule for the
identity). -/
theorem det_updateCol_one {k : ℕ} (j : Fin k) (w : Fin k → ℝ) :
    (updateCol (1 : Matrix (Fin k) (Fin k) ℝ) j w).det = w j := by
  rw [← cramer_apply, cramer_one]
  rfl

/-- Linear independence is the same for a family in `X → ℝ` and for its copy in
`EuclideanSpace ℝ X`. -/
theorem linearIndependent_toLp_iff {X ι : Type*} (g : ι → X → ℝ) :
    LinearIndependent ℝ (fun j => (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm (g j)) ↔
      LinearIndependent ℝ g :=
  LinearMap.linearIndependent_iff (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm.toLinearMap
    (LinearEquiv.ker _)

/-- The Gram determinant of the columns `c_0, …, c_{k-1}` of a matrix `F`, in
`EuclideanSpace ℝ X`. -/
noncomputable def colGramDet {X Y : Type*} [Fintype X] {k : ℕ} (F : Matrix X Y ℝ)
    (c : Fin k → Y) : ℝ :=
  (gram ℝ fun j => (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm (Fᵀ (c j))).det

theorem colGramDet_ne_zero_iff {X Y : Type*} [Fintype X] {k : ℕ} (F : Matrix X Y ℝ)
    (c : Fin k → Y) : colGramDet F c ≠ 0 ↔ LinearIndependent ℝ fun j => Fᵀ (c j) := by
  rw [colGramDet, det_gram_ne_zero_iff_linearIndependent, linearIndependent_toLp_iff]

theorem colGramDet_nonneg {X Y : Type*} [Fintype X] {k : ℕ} (F : Matrix X Y ℝ)
    (c : Fin k → Y) : 0 ≤ colGramDet F c :=
  (posSemidef_gram ℝ _).det_nonneg

/-- Independent columns of `F` number at most `rank F`. -/
theorem le_rank_of_linearIndependent {X Y : Type*} [Fintype X] [Fintype Y] {k : ℕ}
    (F : Matrix X Y ℝ) (c : Fin k → Y) (hc : LinearIndependent ℝ fun j => Fᵀ (c j)) :
    k ≤ F.rank := by
  rw [rank_eq_finrank_span_cols]
  have h1 := finrank_span_eq_card hc
  have h2 : Submodule.span ℝ (Set.range fun j => Fᵀ (c j)) ≤ Submodule.span ℝ (Set.range Fᵀ) :=
    Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨c j, rfl⟩)
  have h3 := Submodule.finrank_mono h2
  rwa [h1, Fintype.card_fin] at h3

/-- **Replacing one column.** If `F_y = ∑_m w_m F_{c_m}`, replacing `c_j` by `y` multiplies the
Gram determinant by `w_j²`. -/
theorem colGramDet_update {X Y : Type*} [Fintype X] [DecidableEq Y] {k : ℕ}
    (F : Matrix X Y ℝ) (c : Fin k → Y) (y : Y) (w : Fin k → ℝ)
    (hw : ∑ m, w m • Fᵀ (c m) = Fᵀ y) (j : Fin k) :
    colGramDet F (Function.update c j y) = w j ^ 2 * colGramDet F c := by
  set e := (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm with he
  set M : Matrix (Fin k) (Fin k) ℝ := updateCol 1 j w with hM
  have hcol : ∀ l, Fᵀ (Function.update c j y l) = ∑ m, M m l • Fᵀ (c m) := by
    intro l
    by_cases hl : l = j
    · subst hl
      simp only [Function.update_self, hM, updateCol_self]
      exact hw.symm
    · rw [Function.update_of_ne hl]
      simp only [hM, updateCol_ne hl, one_apply]
      simp
  have hcol' : ∀ l, e (Fᵀ (Function.update c j y l)) = ∑ m, M m l • e (Fᵀ (c m)) := by
    intro l
    rw [hcol l, map_sum]
    simp only [map_smul]
  rw [colGramDet, colGramDet, gram_eq_of_sum _ _ M hcol', det_mul, det_mul, det_transpose, hM,
    det_updateCol_one]
  ring

end Basis

/-- **The maximum-volume basis** (l.1148–1150; the referee's 6.0). Every sign matrix
`F = signMatrix f` factors as `F_{iy} = ∑_k R_{ik} v_{yk}` with `r ≤ rank F`, `R_{ik} = ±1` and
`|v_{yk}| ≤ 1`. -/
theorem signBasis : SignBasis.{u, v} := by
  intro X Y _ _ f
  classical
  set F := signMatrix f with hF
  let Q : ℕ → Prop := fun k => ∃ c : Fin k → Y, LinearIndependent ℝ fun j => Fᵀ (c j)
  have hQ0 : Q 0 := ⟨Fin.elim0, linearIndependent_empty_type⟩
  set k := Nat.findGreatest Q F.rank with hk
  have hQk : Q k := Nat.findGreatest_spec (Nat.zero_le _) hQ0
  have hmax : ∀ m, Q m → m ≤ k := fun m ⟨c, hc⟩ =>
    Nat.le_findGreatest (Basis.le_rank_of_linearIndependent F c hc) ⟨c, hc⟩
  obtain ⟨c₀, hc₀⟩ := hQk
  have : Nonempty (Fin k → Y) := ⟨c₀⟩
  obtain ⟨c, hc⟩ := Finite.exists_max fun c : Fin k → Y => Basis.colGramDet F c
  have hD0 : 0 < Basis.colGramDet F c₀ :=
    lt_of_le_of_ne (Basis.colGramDet_nonneg F c₀) ((Basis.colGramDet_ne_zero_iff F c₀).2 hc₀).symm
  have hD : 0 < Basis.colGramDet F c := hD0.trans_le (hc c₀)
  have hind : LinearIndependent ℝ fun j => Fᵀ (c j) := (Basis.colGramDet_ne_zero_iff F c).1 hD.ne'
  have hspan : ∀ y, Fᵀ y ∈ Submodule.span ℝ (Set.range fun j => Fᵀ (c j)) := by
    intro y
    by_contra hy
    have hQ : Q (k + 1) := by
      refine ⟨Fin.snoc c y, ?_⟩
      convert hind.finSnoc hy using 1
      funext j
      exact congrFun (Fin.comp_snoc (fun y : Y => Fᵀ y) c y) j
    exact absurd (hmax _ hQ) (by omega)
  choose w hw using fun y => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan y)
  refine ⟨k, fun i j => F i (c j), w, Basis.le_rank_of_linearIndependent F c hind, ?_, ?_, ?_⟩
  · intro i j
    simp only [hF, signMatrix_apply]
    split_ifs <;> simp
  · intro y j
    have h1 := Basis.colGramDet_update F c y (w y) (hw y) j
    have h2 := hc (Function.update c j y)
    rw [h1] at h2
    have h3 : w y j ^ 2 ≤ 1 := by
      by_contra hcon
      have : 1 * Basis.colGramDet F c < w y j ^ 2 * Basis.colGramDet F c :=
        mul_lt_mul_of_pos_right (not_le.1 hcon) hD
      linarith
    exact (sq_le_one_iff_abs_le_one _).1 h3
  · intro i y
    have h := congrFun (hw y) i
    simp only [Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end CommunicationComplexity.SubpolyRank.Local
