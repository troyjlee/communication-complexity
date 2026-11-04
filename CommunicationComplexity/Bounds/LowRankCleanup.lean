import CommunicationComplexity.LinearAlgebra.LowRankAlgebra
import CommunicationComplexity.Bounds.SqrtRankInterfaces

/-!
# Low-rank cleanup and the Stage 3 hand-offs

This module proves Lovett's Claim 4.1 (`LOVETT_RANK_PLAN.md`, §6) and discharges the three
Stage 3 statements of `CommunicationComplexity.Bounds.SqrtRankInterfaces`:

* `SqrtRank.distinctRowsBound`: `DistinctRowsBound X Y`, at most `2 ^ rank` distinct rows;
* `SqrtRank.slabRankBound`: `SlabRankBound X Y`, the slab-rank inequality
  `rank M_top + rank M_left ≤ rank M + 1` for a monochromatic rectangle;
* `SqrtRank.cleanupBound`: `CleanupBound X Y`, **almost monochromatic to monochromatic.** If the
  sign matrix of `f` has rank at most `r ≥ 1` and at most a `1/(4r)` fraction of the entries
  differ from `b`, then `f` has a monochromatic rectangle with at least `1/8` of the entries.

The first two are the linear algebra of `CommunicationComplexity.LinearAlgebra.LowRankAlgebra`.

## The cleanup argument

Let `N = |X|`, `m = |Y|`, and let `e x` count the entries of row `x` that differ from `b`. All
fractions are multiplied out, so the counting is in `ℕ`.

1. The rows `R₁ = {x | 2r · e x ≤ m}`, with error fraction at most `1/(2r)`, are at least half of
   the rows: the other rows carry more than `(N - |R₁|) · m / (2r)` errors, while there are at
   most `N m / (4r)` errors in all.
2. Some set `S ⊆ R₁` of at most `r` rows spans every row of `R₁` (no claim of exactly `r`
   independent rows).
3. Delete every column on which some row of `S` differs from `b`. These are at most
   `∑_{s ∈ S} e s ≤ |S| · m / (2r) ≤ m/2` columns, so at least half the columns `C₁` remain.
4. On `C₁` every row of `S` is the constant `b`. Every row of `R₁` is a linear combination of the
   rows of `S`, so it is constant on `C₁` (the functional `v ↦ v y - v y'` vanishes on `S`).
5. Fix `y₀ ∈ C₁` and keep the rows of `R₁` whose constant value `f x y₀` is the more frequent
   one. The resulting rectangle has at least `(N/4) · (m/2) = N m / 8` entries.

The color of the rectangle is that majority value; it need not be `b`.
-/

namespace CommunicationComplexity

open Matrix Module

section Cleanup

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The number of entries of `f` that differ from `b`, counted row by row. -/
theorem ncard_ne_eq_sum_card_filter (f : X → Y → Bool) (b : Bool) :
    {z : X × Y | f z.1 z.2 ≠ b}.ncard = ∑ x, (Finset.univ.filter fun y => f x y ≠ b).card := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter,
    Fintype.sum_prod_type]
  simp only [Finset.card_filter]

/-- **Almost monochromatic to monochromatic** (Lovett's Claim 4.1, plan §6). If the sign matrix
of `f` has rank at most `r ≥ 1` and `4r · #{f ≠ b} ≤ |X||Y|`, then `f` has a monochromatic
rectangle `A × B` (of some color `c`) with `|X||Y| ≤ 8 |A||B|`. -/
theorem exists_isMonoRect_of_rank_le_of_errors_le (f : X → Y → Bool) (r : ℕ) (b : Bool)
    (hr : 1 ≤ r) (hrank : (signMatrix f).rank ≤ r)
    (herr : 4 * r * {z : X × Y | f z.1 z.2 ≠ b}.ncard ≤ Fintype.card X * Fintype.card Y) :
    ∃ (A : Set X) (B : Set Y) (c : Bool), IsMonoRect (Problem.total f) c A B ∧
      Fintype.card X * Fintype.card Y ≤ 8 * (A.ncard * B.ncard) := by
  classical
  set N := Fintype.card X with hN
  set m := Fintype.card Y with hm
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · exact ⟨∅, ∅, b, IsMonoRect.empty_left _ _ _, by simp [hm0]⟩
  -- `e x` is the number of errors in row `x`.
  set e : X → ℕ := fun x => (Finset.univ.filter fun y => f x y ≠ b).card with he
  rw [ncard_ne_eq_sum_card_filter f b] at herr
  -- Step 1: at least half of the rows have error fraction at most `1/(2r)`.
  set R₁ := Finset.univ.filter fun x => 2 * r * e x ≤ m with hR₁
  have hR₁card : N ≤ 2 * R₁.card := by
    set R₁' := Finset.univ.filter fun x => ¬ 2 * r * e x ≤ m with hR₁'
    have hsplit : R₁.card + R₁'.card = N := Finset.card_filter_add_card_filter_not _
    have hbad : R₁'.card * m ≤ 2 * r * ∑ x, e x := by
      calc R₁'.card * m = R₁'.card • m := (smul_eq_mul _ _).symm
        _ ≤ ∑ x ∈ R₁', 2 * r * e x := Finset.card_nsmul_le_sum _ _ _ fun x hx => by
            have := (Finset.mem_filter.1 hx).2
            omega
        _ = 2 * r * ∑ x ∈ R₁', e x := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * r * ∑ x, e x :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have h2 : (2 * R₁'.card) * m ≤ N * m := by
      calc (2 * R₁'.card) * m = 2 * (R₁'.card * m) := by ring
        _ ≤ 2 * (2 * r * ∑ x, e x) := Nat.mul_le_mul_left _ hbad
        _ = 4 * r * ∑ x, e x := by ring
        _ ≤ N * m := herr
    have h3 : 2 * R₁'.card ≤ N := Nat.le_of_mul_le_mul_right h2 hmpos
    omega
  -- Step 2: a spanning set of at most `r` of the rows in `R₁`.
  obtain ⟨S, hSR₁, hScard, hSspan⟩ :=
    exists_finset_subset_card_le_finrank_span (K := ℝ) (signMatrix f).row R₁
  have hSr : S.card ≤ r := by
    refine hScard.trans (le_trans ?_ hrank)
    rw [rank_eq_finrank_span_row]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range _ _))
  -- Step 3: deleting the columns with an error in a row of `S` keeps at least half the columns.
  set C₁ := Finset.univ.filter fun y => ∀ s ∈ S, f s y = b with hC₁
  have hC₁card : m ≤ 2 * C₁.card := by
    set D := Finset.univ.filter fun y => ¬ ∀ s ∈ S, f s y = b with hD
    have hsplit : C₁.card + D.card = m := Finset.card_filter_add_card_filter_not _
    have hDsub : D ⊆ S.biUnion fun s => Finset.univ.filter fun y => f s y ≠ b := by
      intro y hy
      simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hy
      obtain ⟨s, hs, hne⟩ := hy
      exact Finset.mem_biUnion.2 ⟨s, hs, by simp [hne]⟩
    have hDe : D.card ≤ ∑ s ∈ S, e s := (Finset.card_le_card hDsub).trans Finset.card_biUnion_le
    have hDr : r * (2 * D.card) ≤ r * m := by
      calc r * (2 * D.card) = 2 * r * D.card := by ring
        _ ≤ 2 * r * ∑ s ∈ S, e s := Nat.mul_le_mul_left _ hDe
        _ = ∑ s ∈ S, 2 * r * e s := Finset.mul_sum _ _ _
        _ ≤ ∑ _s ∈ S, m := Finset.sum_le_sum fun s hs => (Finset.mem_filter.1 (hSR₁ hs)).2
        _ = S.card * m := by simp
        _ ≤ r * m := Nat.mul_le_mul_right _ hSr
    have := Nat.le_of_mul_le_mul_left hDr (by omega : 0 < r)
    omega
  -- Step 4: every row of `R₁` is constant on the columns `C₁`.
  have hconst : ∀ x ∈ R₁, ∀ y ∈ C₁, ∀ y' ∈ C₁, f x y = f x y' := by
    intro x hx y hy y' hy'
    let L : (Y → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj y : (Y → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj y' : (Y → ℝ) →ₗ[ℝ] ℝ)
    have hle : Submodule.span ℝ ((signMatrix f).row '' ↑S) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      have h1 := (Finset.mem_filter.1 hy).2 s hs
      have h2 := (Finset.mem_filter.1 hy').2 s hs
      simp [L, signMatrix_apply, h1, h2]
    have hx' := hle (hSspan x hx)
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply, Matrix.row_apply,
      sub_eq_zero, L] at hx'
    exact signMatrix_apply_eq_iff.1 hx'
  -- Step 5: keep the rows whose constant value is the more frequent one.
  obtain ⟨y₀, hy₀⟩ : C₁.Nonempty := by
    rw [← Finset.card_pos]
    omega
  have hsplit : (R₁.filter fun x => f x y₀ = true).card +
      (R₁.filter fun x => ¬ f x y₀ = true).card = R₁.card :=
    Finset.card_filter_add_card_filter_not _
  obtain ⟨c, hc⟩ : ∃ c : Bool, R₁.card ≤ 2 * (R₁.filter fun x => f x y₀ = c).card := by
    by_cases hle : (R₁.filter fun x => ¬ f x y₀ = true).card ≤
        (R₁.filter fun x => f x y₀ = true).card
    · exact ⟨true, by omega⟩
    · refine ⟨false, ?_⟩
      have hfalse : (R₁.filter fun x => f x y₀ = false) = R₁.filter fun x => ¬ f x y₀ = true := by
        ext x
        simp
      rw [hfalse]
      omega
  refine ⟨↑(R₁.filter fun x => f x y₀ = c), ↑C₁, c, ?_, ?_⟩
  · intro x hx y hy _
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Problem.total_value, hconst x hx.1 y (Finset.mem_coe.1 hy) y₀ hy₀]
    exact hx.2
  · rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    calc N * m ≤ (2 * R₁.card) * (2 * C₁.card) := Nat.mul_le_mul hR₁card hC₁card
      _ ≤ (2 * (2 * (R₁.filter fun x => f x y₀ = c).card)) * (2 * C₁.card) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
      _ = 8 * ((R₁.filter fun x => f x y₀ = c).card * C₁.card) := by ring

end Cleanup

/-! ### The Stage 3 hand-offs -/

namespace SqrtRank

/-- **Repeated rows** (plan §7): a sign matrix of rank `r` has at most `2 ^ r` distinct rows. -/
theorem distinctRowsBound (X Y : Type*) [Fintype X] [Fintype Y] : DistinctRowsBound X Y :=
  fun f => ncard_range_le_two_pow_rank_signMatrix f

/-- **The slab-rank inequality** (plan §7): for a monochromatic rectangle `A × B`,
`rank M_top + rank M_left ≤ rank M + 1`. -/
theorem slabRankBound (X Y : Type*) [Fintype X] [Fintype Y] : SlabRankBound X Y :=
  fun f A B c h => rank_signMatrix_rows_add_rank_signMatrix_cols_le f A B c h

/-- **Almost monochromatic to monochromatic** (plan §6, Lovett's Claim 4.1). -/
theorem cleanupBound (X Y : Type*) [Fintype X] [Fintype Y] : CleanupBound X Y :=
  fun f r b hr hrank herr => exists_isMonoRect_of_rank_le_of_errors_le f r b hr hrank herr

end SqrtRank

end CommunicationComplexity
