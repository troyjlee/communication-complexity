import CommunicationComplexity.LinearAlgebra.SignMatrix
import CommunicationComplexity.Rectangle.Basic

/-!
# Low-rank algebra for the square-root-rank bound

The finite-dimensional linear algebra of `LOVETT_RANK_PLAN.md`, §6 and §7 ("Algebra and
compression"), for real sign matrices `signMatrix f` of Boolean functions `f : X → Y → Bool`.
Ranks are real ranks of the `±1` sign matrix, never of the `0/1` matrix.

## Main results

* `exists_finset_subset_card_le_finrank_span`: among finitely many vectors `v i`, `i ∈ T`, at most
  `dim span {v i | i ∈ T}` of them span all the others. No claim of exactly `r` independent
  vectors is made: the spanning family is only bounded in size.
* `finrank_map_add_finrank_inf_ker`: rank–nullity for a linear map restricted to a subspace,
  `dim π(U) + dim (U ∩ ker π) = dim U`.
* `exists_finset_card_le_rank_cols_determine_rows`: a set of at most `rank M` columns
  distinguishes the rows of a matrix `M`: rows that agree on those columns are equal.
  For sign matrices, `exists_finset_card_le_rank_signMatrix_rows_determined`.
* `ncard_range_le_two_pow_rank_signMatrix`: at most `2 ^ rank` distinct rows; and
  `ncard_range_swap_le_two_pow_rank_signMatrix`: at most `2 ^ rank` distinct columns.
* `exists_rowRepresentatives`, `exists_compression`: representatives of the distinct rows and
  columns, with local maps onto them that preserve every value. The compressed function has the
  same rank and at most `2 ^ rank` rows and columns.
* `rank_signMatrix_rows_add_rank_signMatrix_cols_le`: **the slab-rank inequality.** If `A × B`
  is monochromatic, the slab of rows `A` and the slab of columns `B` satisfy
  `rank M_top + rank M_left ≤ rank M + 1`. Hence one of the two slabs has rank at most
  `⌊(rank M + 1)/2⌋` (`rank_signMatrix_rows_le_or_rank_signMatrix_cols_le`).

The proof of the slab inequality works in the row space `V ⊆ ℝ^Y` of `M`. Let `π` restrict a
row to the columns `B`, and let `V_A ⊆ V` be the span of the rows in `A`. Then
`rank M_left = dim π(V)` and `rank M_top = dim V_A`. The rows in `A` restrict to one constant
vector, so `dim π(V_A) ≤ 1`. Rank–nullity for `π` on `V_A` and on `V`, together with
`V_A ∩ ker π ⊆ V ∩ ker π`, gives the inequality. The additive `1` stays an integer; nothing is
halved.
-/

namespace CommunicationComplexity

open Matrix Module

/-! ### Spanning families and rank–nullity -/

section Spanning

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Small spanning subfamilies.** Among the finitely many vectors `v i` with `i ∈ T`, some
subfamily `S ⊆ T` of size at most `dim span {v i | i ∈ T}` spans every `v i` with `i ∈ T`. -/
theorem exists_finset_subset_card_le_finrank_span (v : ι → V) (T : Finset ι) :
    ∃ S ⊆ T, S.card ≤ finrank K (Submodule.span K (v '' ↑T)) ∧
      ∀ i ∈ T, v i ∈ Submodule.span K (v '' ↑S) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K (fun i : T => v i)
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hrange : Set.range (fun i : T => v i) = v '' ↑T := by
    ext w
    simp
  refine ⟨Finset.univ.image fun k => (a k : ι), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
    exact (a k).2
  · calc (Finset.univ.image fun k => (a k : ι)).card ≤ (Finset.univ : Finset κ).card :=
          Finset.card_image_le
      _ = Fintype.card κ := Finset.card_univ
      _ = finrank K (Submodule.span K (Set.range ((fun i : T => v i) ∘ a))) :=
          (finrank_span_eq_card hli).symm
      _ = finrank K (Submodule.span K (v '' ↑T)) := by rw [hspan, hrange]
  · intro i hi
    have h1 : v i ∈ Submodule.span K (Set.range fun i : T => v i) :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    rw [← hspan] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨k, rfl⟩
    exact ⟨a k, by simp, rfl⟩

/-- **Rank–nullity on a subspace.** For a linear map `π` and a subspace `U` of a
finite-dimensional space, `dim π(U) + dim (U ∩ ker π) = dim U`. -/
theorem finrank_map_add_finrank_inf_ker {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] (π : E →ₗ[K] F) (U : Submodule K E) :
    finrank K (U.map π) + finrank K ↥(U ⊓ LinearMap.ker π) = finrank K U := by
  rw [← LinearMap.range_domRestrict, ← Submodule.map_comap_subtype, ← LinearMap.ker_domRestrict,
    Submodule.finrank_map_subtype_eq]
  exact (π.domRestrict U).finrank_range_add_finrank_ker

end Spanning

/-! ### Few columns distinguish the rows -/

variable {X Y : Type*}

/-- **A spanning set of columns distinguishes the rows.** For a matrix `M` over a field, some set
`S` of at most `rank M` columns has the property that two rows agreeing on `S` are equal: every
column is a linear combination of the columns in `S`. -/
theorem exists_finset_card_le_rank_cols_determine_rows {K : Type*} [Field K] [Fintype Y]
    (M : Matrix X Y K) :
    ∃ S : Finset Y, S.card ≤ M.rank ∧ ∀ x x', (∀ y ∈ S, M x y = M x' y) → M x = M x' := by
  obtain ⟨S, -, hcard, hspan⟩ :=
    exists_finset_subset_card_le_finrank_span (K := K) M.col Finset.univ
  refine ⟨S, ?_, ?_⟩
  · rw [rank_eq_finrank_span_cols, ← Set.image_univ, ← Finset.coe_univ]
    exact hcard
  · intro x x' h
    funext y
    let L : (X → K) →ₗ[K] K :=
      (LinearMap.proj x : (X → K) →ₗ[K] K) - (LinearMap.proj x' : (X → K) →ₗ[K] K)
    have hle : Submodule.span K (M.col '' ↑S) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨y', hy', rfl⟩
      simp [L, h y' hy']
    have := hle (hspan y (Finset.mem_univ y))
    simpa [L, sub_eq_zero] using this

/-- Entries of sign matrices are equal exactly when the Boolean values are equal. -/
theorem signMatrix_apply_eq_iff {X' Y' : Type*} {f : X → Y → Bool} {g : X' → Y' → Bool} {x : X}
    {y : Y} {x' : X'} {y' : Y'} : signMatrix f x y = signMatrix g x' y' ↔ f x y = g x' y' := by
  rw [signMatrix_apply, signMatrix_apply]
  cases f x y <;> cases g x' y' <;> norm_num

/-- **A few columns distinguish the rows of a sign matrix.** Some set `S` of at most
`rank (signMatrix f)` columns has the property that two rows of `f` agreeing on `S` are equal. -/
theorem exists_finset_card_le_rank_signMatrix_rows_determined [Fintype Y] (f : X → Y → Bool) :
    ∃ S : Finset Y, S.card ≤ (signMatrix f).rank ∧
      ∀ x x', (∀ y ∈ S, f x y = f x' y) → f x = f x' := by
  obtain ⟨S, hcard, hdet⟩ := exists_finset_card_le_rank_cols_determine_rows (signMatrix f)
  refine ⟨S, hcard, fun x x' h => ?_⟩
  have hrow := hdet x x' fun y hy => signMatrix_apply_eq_iff.2 (h y hy)
  funext y
  exact signMatrix_apply_eq_iff.1 (congrFun hrow y)

/-! ### Distinct rows and columns -/

/-- **Distinct rows.** A sign matrix of rank `r` has at most `2 ^ r` distinct rows: the rows are
determined by their restriction to a set of at most `r` columns. -/
theorem ncard_range_le_two_pow_rank_signMatrix [Fintype Y] (f : X → Y → Bool) :
    (Set.range f).ncard ≤ 2 ^ (signMatrix f).rank := by
  classical
  obtain ⟨S, hS, hdet⟩ := exists_finset_card_le_rank_signMatrix_rows_determined f
  let g : (Y → Bool) → (S → Bool) := fun h s => h s
  have hinj : Set.InjOn g (Set.range f) := by
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ h
    exact hdet x x' fun y hy => congrFun h ⟨y, hy⟩
  rw [← hinj.ncard_image]
  calc (g '' Set.range f).ncard ≤ Nat.card (S → Bool) := Set.ncard_le_card _
    _ = 2 ^ S.card := by simp
    _ ≤ 2 ^ (signMatrix f).rank := Nat.pow_le_pow_right (by norm_num) hS

/-- **Distinct columns.** A sign matrix of rank `r` has at most `2 ^ r` distinct columns, by
transposition. -/
theorem ncard_range_swap_le_two_pow_rank_signMatrix [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    (Set.range fun y x => f x y).ncard ≤ 2 ^ (signMatrix f).rank := by
  rw [← rank_signMatrix_swap f]
  exact ncard_range_le_two_pow_rank_signMatrix _

/-! ### Compression onto representatives -/

/-- **Row representatives.** There is a set `R` of at most `2 ^ rank` rows and a map `ρ` into `R`
such that each row `x` equals the row `ρ x`. -/
theorem exists_rowRepresentatives [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    ∃ (R : Finset X) (ρ : X → X), R.card ≤ 2 ^ (signMatrix f).rank ∧ (∀ x, ρ x ∈ R) ∧
      ∀ x, f (ρ x) = f x := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, id, by simp, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  · refine ⟨Finset.univ.image fun x => Function.invFun f (f x), fun x => Function.invFun f (f x),
      ?_, fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x),
      fun x => Function.invFun_eq ⟨x, rfl⟩⟩
    calc (Finset.univ.image fun x => Function.invFun f (f x)).card
        = ((Finset.univ.image f).image (Function.invFun f)).card := by
          rw [Finset.image_image]
          rfl
      _ ≤ (Finset.univ.image f).card := Finset.card_image_le
      _ = (Set.range f).ncard := by
          rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      _ ≤ 2 ^ (signMatrix f).rank := ncard_range_le_two_pow_rank_signMatrix f

/-- **Compression of repeated rows and columns** (plan §7). There are sets `R` of rows and `C`
of columns, each of size at most `2 ^ rank`, and local maps `ρ : X → R`, `κ : Y → C` that
preserve every value: `f (ρ x) (κ y) = f x y`. The compressed function on `R × C` has the same
sign-matrix rank as `f`. -/
theorem exists_compression [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    ∃ (R : Finset X) (C : Finset Y) (ρ : X → R) (κ : Y → C),
      R.card ≤ 2 ^ (signMatrix f).rank ∧ C.card ≤ 2 ^ (signMatrix f).rank ∧
        (∀ x y, f (ρ x) (κ y) = f x y) ∧
          (signMatrix fun (x : R) (y : C) => f x y).rank = (signMatrix f).rank := by
  obtain ⟨R, ρ, hR, hρR, hρ⟩ := exists_rowRepresentatives f
  obtain ⟨C, κ, hC, hκC, hκ⟩ := exists_rowRepresentatives fun y x => f x y
  rw [rank_signMatrix_swap] at hC
  have hval : ∀ x y, f (ρ x) (κ y) = f x y := fun x y => by
    rw [hρ x]
    exact congrFun (hκ y) x
  refine ⟨R, C, fun x => ⟨ρ x, hρR x⟩, fun y => ⟨κ y, hκC y⟩, hR, hC, hval, ?_⟩
  refine le_antisymm (rank_signMatrix_comap_le f Subtype.val Subtype.val) ?_
  have hf : signMatrix f = (signMatrix fun (x : R) (y : C) => f x y).submatrix
      (fun x => ⟨ρ x, hρR x⟩) (fun y => ⟨κ y, hκC y⟩) := by
    ext x y
    exact signMatrix_apply_eq_iff.2 (hval x y).symm
  rw [hf]
  exact rank_submatrix_le _ _ _

/-! ### The slab-rank inequality -/

/-- **The slab-rank inequality** (plan §7). If `A × B` is `c`-monochromatic for `f`, then the
sign matrix `M_top` of the rows `A` and the sign matrix `M_left` of the columns `B` satisfy
`rank M_top + rank M_left ≤ rank M + 1`, where `M = signMatrix f`. -/
theorem rank_signMatrix_rows_add_rank_signMatrix_cols_le [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (c : Bool)
    (h : IsMonoRect (Problem.total f) c ↑A ↑B) :
    (signMatrix fun (x : A) (y : Y) => f x y).rank +
        (signMatrix fun (x : X) (y : B) => f x y).rank ≤
      (signMatrix f).rank + 1 := by
  classical
  set M := signMatrix f with hM
  let π : (Y → ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val : B → Y)
  let V := Submodule.span ℝ (Set.range M.row)
  let VA := Submodule.span ℝ (Set.range fun x : A => M.row x)
  have hV : M.rank = finrank ℝ V := rank_eq_finrank_span_row M
  have hVA : (signMatrix fun (x : A) (y : Y) => f x y).rank = finrank ℝ VA :=
    rank_eq_finrank_span_row _
  have hleft : (signMatrix fun (x : X) (y : B) => f x y).rank = finrank ℝ (V.map π) := by
    have hrow : (signMatrix fun (x : X) (y : B) => f x y).row = π ∘ M.row := rfl
    rw [rank_eq_finrank_span_row, hrow, Set.range_comp, ← Submodule.map_span]
  have hVA_le : VA ≤ V := Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
  have hmap : finrank ℝ (VA.map π) ≤ 1 := by
    have hsub : VA.map π ≤
        Submodule.span ℝ {fun _ : B => (if c then (1 : ℝ) else -1)} := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      apply Submodule.subset_span
      funext y
      have hxy : f x y = c := h x (Finset.mem_coe.2 x.2) y (Finset.mem_coe.2 y.2) trivial
      simp [π, hM, signMatrix_apply, hxy]
    calc finrank ℝ (VA.map π)
        ≤ finrank ℝ (Submodule.span ℝ {fun _ : B => (if c then (1 : ℝ) else -1)}) :=
          Submodule.finrank_mono hsub
      _ ≤ ({fun _ : B => (if c then (1 : ℝ) else -1)} : Set (B → ℝ)).toFinset.card :=
          finrank_span_le_card _
      _ = 1 := by simp
  have h1 := finrank_map_add_finrank_inf_ker π V
  have h2 := finrank_map_add_finrank_inf_ker π VA
  have h3 : finrank ℝ ↥(VA ⊓ LinearMap.ker π) ≤ finrank ℝ ↥(V ⊓ LinearMap.ker π) :=
    Submodule.finrank_mono (inf_le_inf_right _ hVA_le)
  rw [hVA, hleft, hV]
  omega

/-- **One slab has about half the rank** (plan §7). If `A × B` is monochromatic, then the slab of
rows `A` or the slab of columns `B` has sign-matrix rank at most `⌊(rank M + 1)/2⌋`. This is
integer division; nothing is halved exactly. -/
theorem rank_signMatrix_rows_le_or_rank_signMatrix_cols_le [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (c : Bool)
    (h : IsMonoRect (Problem.total f) c ↑A ↑B) :
    (signMatrix fun (x : A) (y : Y) => f x y).rank ≤ ((signMatrix f).rank + 1) / 2 ∨
      (signMatrix fun (x : X) (y : B) => f x y).rank ≤ ((signMatrix f).rank + 1) / 2 := by
  have := rank_signMatrix_rows_add_rank_signMatrix_cols_le f A B c h
  omega

end CommunicationComplexity
