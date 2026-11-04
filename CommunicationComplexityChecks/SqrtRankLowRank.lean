import CommunicationComplexity

/-!
# Sanity checks for the low-rank algebra (Stage 3)

Examples for `CommunicationComplexity.LinearAlgebra.LowRankAlgebra` and
`CommunicationComplexity.Bounds.LowRankCleanup` (plan §6, §7, §9):

* **the slab-rank inequality is tight:** for equality on `Fin 2` (sign rank `1`) and the
  monochromatic corner `{0} × {0}`, both slabs have rank `1`, so
  `rank M_top + rank M_left = rank M + 1`. The additive `1` cannot be dropped;
* **distinct rows:** equality on `Fin 2` has exactly `2 = 2 ^ 1` distinct rows and columns, so the
  bound `2 ^ rank` is attained;
* **compression:** the representatives of rows and columns span an area of at most `4 ^ rank`;
* **cleanup on an almost-constant matrix:** the `4 × 4` function that is `true` except in the
  last column has sign rank `1` and exactly a `1/4 = 1/(4r)` fraction of `false` entries, so the
  hypotheses of `CleanupBound` hold with `r = 1`. The theorem yields a monochromatic rectangle
  with at least `2` of the `16` entries; the hypotheses are not vacuous;
* **empty matrices:** the cleanup conclusion holds trivially.
-/

namespace CommunicationComplexityChecks.SqrtRankLowRank

open CommunicationComplexity CommunicationComplexity.SqrtRank Matrix

/-! ### Equality on `Fin 2` -/

/-- Equality on `Fin 2`. -/
def eq2 : Fin 2 → Fin 2 → Bool := fun x y => decide (x = y)

theorem rank_signMatrix_eq2 : (signMatrix eq2).rank = 1 := by
  have h : signMatrix eq2 = vecMulVec ![1, -1] ![1, -1] := by
    ext x y
    fin_cases x <;> fin_cases y <;> norm_num [signMatrix, eq2, vecMulVec_apply]
  exact le_antisymm (h ▸ rank_vecMulVec_le _ _) (one_le_rank_signMatrix _)

/-- The corner `{0} × {0}` is `true`-monochromatic. -/
theorem isMonoRect_eq2_corner :
    IsMonoRect (Problem.total eq2) true ↑({0} : Finset (Fin 2)) ↑({0} : Finset (Fin 2)) := by
  intro x hx y hy _
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  subst hx hy
  rfl

instance : Nonempty ({0} : Finset (Fin 2)) := ⟨⟨0, Finset.mem_singleton_self 0⟩⟩

-- The slab-rank inequality holds with equality: the `+ 1` is necessary.
example :
    (signMatrix fun (x : ({0} : Finset (Fin 2))) (y : Fin 2) => eq2 x y).rank +
        (signMatrix fun (x : Fin 2) (y : ({0} : Finset (Fin 2))) => eq2 x y).rank =
      (signMatrix eq2).rank + 1 := by
  refine le_antisymm (slabRankBound _ _ eq2 _ _ true isMonoRect_eq2_corner) ?_
  rw [rank_signMatrix_eq2]
  exact Nat.add_le_add (one_le_rank_signMatrix _) (one_le_rank_signMatrix _)

-- Hence one slab has rank at most `⌊(1 + 1)/2⌋ = 1`.
example :
    (signMatrix fun (x : ({0} : Finset (Fin 2))) (y : Fin 2) => eq2 x y).rank ≤ 1 ∨
      (signMatrix fun (x : Fin 2) (y : ({0} : Finset (Fin 2))) => eq2 x y).rank ≤ 1 := by
  have := rank_signMatrix_rows_le_or_rank_signMatrix_cols_le eq2 _ _ true isMonoRect_eq2_corner
  rwa [rank_signMatrix_eq2] at this

theorem range_eq2 : Set.range eq2 = {eq2 0, eq2 1} := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    fin_cases x <;> simp
  · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩

-- Equality on `Fin 2` has exactly `2 ^ rank = 2` distinct rows: the bound is attained.
example : (Set.range eq2).ncard = 2 ^ (signMatrix eq2).rank := by
  refine le_antisymm (distinctRowsBound _ _ eq2) ?_
  rw [rank_signMatrix_eq2, range_eq2,
    Set.ncard_pair fun h => absurd (congrFun h 0) (by decide), pow_one]

-- The same holds for columns, by transposition.
example : (Set.range fun y x => eq2 x y).ncard ≤ 2 := by
  have := ncard_range_swap_le_two_pow_rank_signMatrix eq2
  rwa [rank_signMatrix_eq2, pow_one] at this

/-! ### Compression -/

-- After compressing repeated rows and columns, the area is at most `4 ^ rank`.
example {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    ∃ (R : Finset X) (C : Finset Y) (ρ : X → R) (κ : Y → C),
      R.card * C.card ≤ 4 ^ (signMatrix f).rank ∧ ∀ x y, f (ρ x) (κ y) = f x y := by
  obtain ⟨R, C, ρ, κ, hR, hC, hval, -⟩ := exists_compression f
  refine ⟨R, C, ρ, κ, ?_, hval⟩
  calc R.card * C.card ≤ 2 ^ (signMatrix f).rank * 2 ^ (signMatrix f).rank :=
        Nat.mul_le_mul hR hC
    _ = 4 ^ (signMatrix f).rank := by rw [← mul_pow]; norm_num

/-! ### Cleanup on an almost-constant matrix -/

/-- `true` except in the last column. -/
def lastCol : Fin 4 → Fin 4 → Bool := fun _ y => decide (y ≠ 3)

theorem rank_signMatrix_lastCol_le : (signMatrix lastCol).rank ≤ 1 := by
  have h : signMatrix lastCol =
      vecMulVec (fun _ => 1) fun y : Fin 4 => if decide (y ≠ 3) then (1 : ℝ) else -1 := by
    ext x y
    simp [signMatrix, lastCol, vecMulVec_apply]
  rw [h]
  exact rank_vecMulVec_le _ _

theorem ncard_lastCol_ne_true : {z : Fin 4 × Fin 4 | lastCol z.1 z.2 ≠ true}.ncard = 4 := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

-- Exactly a `1/(4r)` fraction of the entries are errors, with `r = 1`.
example : 4 * 1 * {z : Fin 4 × Fin 4 | lastCol z.1 z.2 ≠ true}.ncard =
    Fintype.card (Fin 4) * Fintype.card (Fin 4) := by
  rw [ncard_lastCol_ne_true]
  simp

-- The cleanup theorem applies, giving a monochromatic rectangle with at least `16 / 8 = 2`
-- entries.
example : ∃ (A : Set (Fin 4)) (B : Set (Fin 4)) (c : Bool),
    IsMonoRect (Problem.total lastCol) c A B ∧ 2 ≤ A.ncard * B.ncard := by
  obtain ⟨A, B, c, hmono, harea⟩ := cleanupBound _ _ lastCol 1 true le_rfl
    rank_signMatrix_lastCol_le (by rw [ncard_lastCol_ne_true]; simp)
  refine ⟨A, B, c, hmono, ?_⟩
  simp only [Fintype.card_fin] at harea
  omega

-- On an empty matrix the conclusion holds with the empty rectangle.
example (f : Fin 0 → Fin 3 → Bool) (b : Bool) :
    ∃ (A : Set (Fin 0)) (B : Set (Fin 3)) (c : Bool), IsMonoRect (Problem.total f) c A B ∧
      Fintype.card (Fin 0) * Fintype.card (Fin 3) ≤ 8 * (A.ncard * B.ncard) :=
  cleanupBound _ _ f 1 b le_rfl ((rank_signMatrix_le_card_left f).trans (by simp))
    (by simp [Set.eq_empty_of_isEmpty])

end CommunicationComplexityChecks.SqrtRankLowRank
