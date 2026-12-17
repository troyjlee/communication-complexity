import CommunicationComplexity.Bounds.Rank
import CommunicationComplexity.Bounds.Discrepancy

/-!
# The sign matrix of a Boolean function

For `f : X → Y → Bool`, `signMatrix f` is the real `X × Y` matrix with entry `1` where `f` is
`true` and `-1` where it is `false`. Its entries are `sgn (f x y)`, matching the sign convention
of `Bounds/Discrepancy.lean`. This is the matrix whose ordinary real rank appears in Lovett's
bound `D(f) = O(√r log r)` (see `LOVETT_RANK_PLAN.md`, §2). It is not the sign-rank, and it is
not the `0/1` matrix `boolMatrix ℝ f` of `Bounds/Rank.lean`, whose rank can differ by one.

## Main results

* `signMatrix_eq_two_smul_boolMatrix_sub`, `boolMatrix_eq_half_smul`: the encoding bridges
  `A = 2B - J` and `B = (A + J)/2`, where `A` is the sign matrix, `B = boolMatrix ℝ f` and `J`
  is the all-ones matrix;
* `rank_signMatrix_le_rank_boolMatrix_add_one`, `rank_boolMatrix_le_rank_signMatrix_add_one`:
  the two ranks differ by at most one;
* `rank_signMatrix_not`: negating `f` (the opposite choice of which value maps to `+1`, as in
  Shraibman's paper) negates the matrix and preserves its rank;
* `rank_signMatrix_comap_le`: the sign matrix of `(x', y') ↦ f (i x') (j y')` is a submatrix,
  so its rank is at most the rank of `signMatrix f`; for equivalences it is equal
  (`rank_signMatrix_comap_equiv`);
* `rank_signMatrix_swap`: transposition (exchanging the parties) preserves the rank;
* `one_le_rank_signMatrix`: a sign matrix with a row and a column is nonzero, so its rank is at
  least `1`; `rank_signMatrix_eq_zero_iff`: the rank is `0` exactly when one of the input types
  is empty;
* `rank_signMatrix_const`: a constant function on nonempty inputs has rank exactly `1`.
-/

namespace CommunicationComplexity

open Matrix

variable {X Y X' Y' : Type*}

/-- The `±1` sign matrix of `f`: entry `1` where `f` is `true` and `-1` where it is `false`. -/
def signMatrix (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if f x y then 1 else -1

/-- The definition of `signMatrix`, stated as a theorem so that its text is protected. -/
theorem signMatrix_apply (f : X → Y → Bool) (x : X) (y : Y) :
    signMatrix f x y = if f x y then 1 else -1 :=
  rfl

/-- The entries of the sign matrix are the signs `sgn (f x y)` of `Bounds/Discrepancy.lean`. -/
theorem signMatrix_apply_eq_sgn (f : X → Y → Bool) (x : X) (y : Y) :
    signMatrix f x y = sgn (f x y) :=
  rfl

@[simp] theorem abs_signMatrix_apply (f : X → Y → Bool) (x : X) (y : Y) :
    |signMatrix f x y| = 1 :=
  abs_sgn _

theorem signMatrix_apply_ne_zero (f : X → Y → Bool) (x : X) (y : Y) : signMatrix f x y ≠ 0 := by
  intro h
  have := abs_signMatrix_apply f x y
  rw [h, abs_zero] at this
  exact zero_ne_one this

/-! ### The `0/1` encoding -/

/-- `A = 2B - J`: the sign matrix is twice the `0/1` matrix minus the all-ones matrix. -/
theorem signMatrix_eq_two_smul_boolMatrix_sub (f : X → Y → Bool) :
    signMatrix f = (2 : ℝ) • boolMatrix ℝ f - Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ) := by
  ext x y
  cases h : f x y <;> norm_num [signMatrix, boolMatrix, h]

/-- `B = (A + J)/2`: the `0/1` matrix is half the sum of the sign matrix and the all-ones
matrix. -/
theorem boolMatrix_eq_half_smul (f : X → Y → Bool) :
    boolMatrix ℝ f = (1 / 2 : ℝ) • (signMatrix f + Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ)) := by
  ext x y
  cases h : f x y <;> norm_num [signMatrix, boolMatrix, h]

/-- Negation does not change the rank of a real matrix. -/
theorem rank_neg_eq [Fintype Y] (A : Matrix X Y ℝ) : (-A).rank = A.rank := by
  rw [← neg_one_smul ℝ A]
  exact rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero (by norm_num))

/-- A nonzero multiple of a real matrix has the same rank. -/
theorem rank_smul_eq [Fintype Y] (A : Matrix X Y ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • A).rank = A.rank :=
  rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)

/-- **Sign-matrix rank versus `0/1` rank.** `rank A ≤ rank B + 1`. -/
theorem rank_signMatrix_le_rank_boolMatrix_add_one [Fintype Y] (f : X → Y → Bool) :
    (signMatrix f).rank ≤ (boolMatrix ℝ f).rank + 1 := by
  rw [signMatrix_eq_two_smul_boolMatrix_sub, sub_eq_add_neg]
  refine (rank_add_le_add _ _).trans ?_
  rw [rank_smul_eq _ (by norm_num : (2 : ℝ) ≠ 0), rank_neg_eq]
  exact Nat.add_le_add_left (rank_const_le _) _

/-- **`0/1` rank versus sign-matrix rank.** `rank B ≤ rank A + 1`. -/
theorem rank_boolMatrix_le_rank_signMatrix_add_one [Fintype Y] (f : X → Y → Bool) :
    (boolMatrix ℝ f).rank ≤ (signMatrix f).rank + 1 := by
  rw [boolMatrix_eq_half_smul, rank_smul_eq _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  exact (rank_add_le_add _ _).trans (Nat.add_le_add_left (rank_const_le _) _)

/-! ### Negation, submatrices and transposition -/

/-- Negating the function negates the sign matrix. -/
theorem signMatrix_not (f : X → Y → Bool) :
    signMatrix (fun x y => !f x y) = -signMatrix f := by
  ext x y
  cases h : f x y <;> simp [signMatrix, h]

/-- **Both Boolean conventions.** Negating the function (mapping `false`, rather than `true`,
to `+1`) preserves the rank of the sign matrix. -/
theorem rank_signMatrix_not [Fintype Y] (f : X → Y → Bool) :
    (signMatrix fun x y => !f x y).rank = (signMatrix f).rank := by
  rw [signMatrix_not, rank_neg_eq]

/-- The sign matrix of the complemented total problem. -/
theorem rank_signMatrix_compl [Fintype Y] (f : X → Y → Bool) :
    (signMatrix (Problem.total f).compl.value).rank = (signMatrix f).rank :=
  rank_signMatrix_not f

/-- Pulling `f` back along local maps takes a submatrix of the sign matrix. -/
theorem signMatrix_comap (f : X → Y → Bool) (i : X' → X) (j : Y' → Y) :
    signMatrix (fun x' y' => f (i x') (j y')) = (signMatrix f).submatrix i j :=
  rfl

/-- **Submatrices.** Restricting `f` to some rows and columns (or pulling it back along any
local maps) does not increase the rank of the sign matrix. -/
theorem rank_signMatrix_comap_le [Fintype Y] [Fintype Y'] (f : X → Y → Bool) (i : X' → X)
    (j : Y' → Y) : (signMatrix fun x' y' => f (i x') (j y')).rank ≤ (signMatrix f).rank := by
  rw [signMatrix_comap]
  exact rank_submatrix_le _ i j

/-- Relabeling the inputs by equivalences preserves the rank of the sign matrix. -/
theorem rank_signMatrix_comap_equiv [Fintype Y] [Fintype Y'] (f : X → Y → Bool) (i : X' ≃ X)
    (j : Y' ≃ Y) : (signMatrix fun x' y' => f (i x') (j y')).rank = (signMatrix f).rank := by
  rw [signMatrix_comap]
  exact rank_submatrix _ i j

/-- Exchanging the parties transposes the sign matrix. -/
theorem signMatrix_swap (f : X → Y → Bool) : signMatrix (fun y x => f x y) = (signMatrix f)ᵀ :=
  rfl

/-- **Transposition.** Exchanging the parties preserves the rank of the sign matrix. -/
theorem rank_signMatrix_swap [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    (signMatrix fun y x => f x y).rank = (signMatrix f).rank := by
  rw [signMatrix_swap, rank_transpose]

/-! ### Small ranks -/

theorem rank_signMatrix_le_card_left [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    (signMatrix f).rank ≤ Fintype.card X :=
  rank_le_card_height _

theorem rank_signMatrix_le_card_right [Fintype Y] (f : X → Y → Bool) :
    (signMatrix f).rank ≤ Fintype.card Y :=
  rank_le_card_width _

/-- **Nonempty sign matrices have positive rank.** Every entry is `±1`, so a matrix with a row
and a column is nonzero: its `1 × 1` submatrix at any entry has nonzero determinant. -/
theorem one_le_rank_signMatrix [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool) :
    1 ≤ (signMatrix f).rank := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h1 : ((signMatrix f).submatrix (fun _ : Unit => x) (fun _ : Unit => y)).rank = 1 := by
    rw [rank_of_det_ne_zero, Fintype.card_unit]
    rw [det_unique]
    exact signMatrix_apply_ne_zero f x y
  rw [← h1]
  exact rank_submatrix_le _ _ _

/-- The sign matrix has rank `0` exactly when one of the input types is empty. -/
theorem rank_signMatrix_eq_zero_iff [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    (signMatrix f).rank = 0 ↔ IsEmpty X ∨ IsEmpty Y := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨hX, hY⟩ := hne
    have := one_le_rank_signMatrix f
    omega
  · rintro (h | h)
    · have := rank_signMatrix_le_card_left f
      rw [Fintype.card_eq_zero] at this
      omega
    · have := rank_signMatrix_le_card_right f
      rw [Fintype.card_eq_zero] at this
      omega

/-- A constant function on nonempty inputs has a sign matrix of rank exactly `1`. -/
theorem rank_signMatrix_const [Fintype Y] [Nonempty X] [Nonempty Y] (b : Bool) :
    (signMatrix fun (_ : X) (_ : Y) => b).rank = 1 :=
  le_antisymm (rank_const_le _) (one_le_rank_signMatrix _)

end CommunicationComplexity
