import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins

/-!
# The initial basis of §4.1 (lines 506–509)

Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), §4.1, lines
506–509: "Choose an `r × r` minor of maximum absolute determinant. […] Cramer's rule writes any
column in the unscaled column basis with coefficients of magnitude at most one." This file proves
the pinned statement `MaxDetBasis` (`Construct/Pins.lean`): for a `±1` matrix `F` of rank `r`,
some `r` columns `F_{c_1}, …, F_{c_r}` give every column as `F_y = ∑_m w_y[m] F_{c_m}` with
`|w_y[m]| ≤ 1`. The `±1` entries and the hypothesis `r ≥ 1` are not used: the statement holds for
every real matrix (`exists_rank_basis`).

## The proof

The selection criterion is the maximum *volume* of `r` columns, i.e. the Gram determinant
`det(F_cᵀ F_c)`, rather than the paper's maximum `r × r` minor; both give the coefficient bound
by Cramer's rule in the same way, and the Gram form needs no choice of rows. (The argument is
adapted from `Bounds/SubpolyRank/Local/SignBasis.lean` (§6, milestone 2), which proves the same
with at most `rank F` columns; here the count is shown to be exactly `rank F`.)

Let `k` be the largest number of linearly independent columns of `F` (`Nat.findGreatest`;
`k ≤ rank F` by `rank_eq_finrank_span_cols`). Among all `k`-tuples `c` of columns choose one
maximizing `D(c) = det(F_cᵀ F_c)` (`Finite.exists_max`). An independent tuple has `D > 0`
(`det_gram_ne_zero_iff_linearIndependent`), so the maximizer is independent, and by maximality
of `k` every column lies in its span (`LinearIndependent.finSnoc`):
`F_y = ∑_m w_y[m] F_{c_m}`. Hence the column space is spanned by `k` vectors and
`rank F ≤ k`, so `k = rank F` (`findGreatest_eq_rank`). Replacing `c_j` by `y` gives the
columns `F_c M` with `M` the identity whose column `j` is `w_y`, so the Gram determinant becomes
`det(M)² D(c) = w_y[j]² D(c)` (`gram_eq_of_sum`, `det_updateCol_one`, Mathlib's Cramer rule
`cramer_one`), and maximality gives `w_y[j]² ≤ 1`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open Matrix
open scoped InnerProductSpace

universe u v

namespace MaxDet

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

/-- The Gram determinant (squared volume) of the columns `c_0, …, c_{k-1}` of a matrix `F`, in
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

/-- If every column of `F` lies in the span of `k` columns, then `rank F ≤ k`. -/
theorem rank_le_of_mem_span {X Y : Type*} [Fintype X] [Fintype Y] {k : ℕ}
    (F : Matrix X Y ℝ) (c : Fin k → Y)
    (hspan : ∀ y, Fᵀ y ∈ Submodule.span ℝ (Set.range fun j => Fᵀ (c j))) :
    F.rank ≤ k := by
  rw [rank_eq_finrank_span_cols]
  have h1 : Submodule.span ℝ (Set.range F.col) ≤
      Submodule.span ℝ (Set.range fun j => Fᵀ (c j)) :=
    Submodule.span_le.2 (by rintro _ ⟨y, rfl⟩; exact hspan y)
  have h2 := Submodule.finrank_mono h1
  have h3 := finrank_range_le_card (R := ℝ) (fun j => Fᵀ (c j))
  rw [Fintype.card_fin] at h3
  exact h2.trans h3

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

/-- **The maximum-volume basis with `k` columns**: if `k` is the largest number of linearly
independent columns of `F`, some `k` columns span every column with coefficients of absolute
value at most one, and `k = rank F`. -/
theorem exists_maxVolume {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] (F : Matrix X Y ℝ) :
    ∃ (k : ℕ) (c : Fin k → Y) (w : Y → Fin k → ℝ), k = F.rank ∧ (∀ y j, |w y j| ≤ 1) ∧
      ∀ i y, F i y = ∑ j, F i (c j) * w y j := by
  classical
  let Q : ℕ → Prop := fun k => ∃ c : Fin k → Y, LinearIndependent ℝ fun j => Fᵀ (c j)
  have hQ0 : Q 0 := ⟨Fin.elim0, linearIndependent_empty_type⟩
  set k := Nat.findGreatest Q F.rank with hk
  have hQk : Q k := Nat.findGreatest_spec (Nat.zero_le _) hQ0
  have hmax : ∀ m, Q m → m ≤ k := fun m ⟨c, hc⟩ =>
    Nat.le_findGreatest (le_rank_of_linearIndependent F c hc) ⟨c, hc⟩
  obtain ⟨c₀, hc₀⟩ := hQk
  have : Nonempty (Fin k → Y) := ⟨c₀⟩
  obtain ⟨c, hc⟩ := Finite.exists_max fun c : Fin k → Y => colGramDet F c
  have hD0 : 0 < colGramDet F c₀ :=
    lt_of_le_of_ne (colGramDet_nonneg F c₀) ((colGramDet_ne_zero_iff F c₀).2 hc₀).symm
  have hD : 0 < colGramDet F c := hD0.trans_le (hc c₀)
  have hind : LinearIndependent ℝ fun j => Fᵀ (c j) := (colGramDet_ne_zero_iff F c).1 hD.ne'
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
  refine ⟨k, c, w, le_antisymm (le_rank_of_linearIndependent F c hind)
    (rank_le_of_mem_span F c hspan), ?_, ?_⟩
  · intro y j
    have h1 := colGramDet_update F c y (w y) (hw y) j
    have h2 := hc (Function.update c j y)
    rw [h1] at h2
    have h3 : w y j ^ 2 ≤ 1 := by
      by_contra hcon
      have : 1 * colGramDet F c < w y j ^ 2 * colGramDet F c :=
        mul_lt_mul_of_pos_right (not_le.1 hcon) hD
      linarith
    exact (sq_le_one_iff_abs_le_one _).1 h3
  · intro i y
    have h := congrFun (hw y) i
    simp only [Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **The rank basis**: every real matrix `F` of rank `r` has `r` columns that span every column
with coefficients of absolute value at most one. -/
theorem exists_rank_basis {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] (F : Matrix X Y ℝ) :
    ∃ (col : Fin F.rank → Y) (w : Y → Fin F.rank → ℝ), (∀ y c, |w y c| ≤ 1) ∧
      ∀ i y, F i y = ∑ c, F i (col c) * w y c := by
  obtain ⟨k, c, w, hk, hw, hF⟩ := exists_maxVolume F
  subst hk
  exact ⟨c, w, hw, hF⟩

end MaxDet

/-- **The initial basis** (§4.1, lines 506–509): for a `±1` matrix of rank `r ≥ 1`, some `r`
columns span the columns with coefficients of absolute value at most one. The columns are chosen
by maximum volume (Gram determinant) rather than by a maximum `r × r` minor; see the module
docstring. -/
theorem maxDetBasis : MaxDetBasis.{u, v} := by
  intro X Y _ _ f _
  exact MaxDet.exists_rank_basis (signMatrix f)

end CommunicationComplexity.SubpolyRank.Construct
