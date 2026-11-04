import CommunicationComplexity.Protocol.Deterministic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The log-rank lower bound

For a total Boolean function `f : X → Y → Bool` on finite types and any field `F`,
`boolMatrix F f` is the `X × Y` matrix with entry `1` where `f` is `true` and `0` elsewhere.

* `rank_boolMatrix_run_le`: the matrix of the function computed by a protocol of depth `d` has
  rank at most `2 ^ d`. By induction on the tree: if Alice speaks, the matrix is
  `D₀ M₀ + D₁ M₁` with diagonal 0/1 matrices `D_β` selecting her rows, so its rank is at most
  `rank M₀ + rank M₁`. Bob's case multiplies on the right.
* `rank_boolMatrix_le_of_hasProtocol`: if the total problem `f` has a protocol of depth `c`, then
  `rank_F (M_f) ≤ 2 ^ c`.
* `clog_rank_boolMatrix_le_detComplexity`: `⌈log₂ rank_F (M_f)⌉ ≤ D(f)`.

The bound is stated with `Nat.clog`, so no real logarithm of `0` is involved. It concerns total
problems only: a promise problem has no single matrix.
-/

namespace CommunicationComplexity

open Matrix Protocol

variable {X Y : Type*} [Fintype X] [Fintype Y] (F : Type*) [Field F]

/-- The 0/1 matrix of `f` over the field `F`. -/
def boolMatrix (f : X → Y → Bool) : Matrix X Y F :=
  Matrix.of fun x y => if f x y then 1 else 0

variable {F}

omit [Fintype X] in
/-- Rank is subadditive. -/
theorem rank_add_le_add (A B : Matrix X Y F) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype X] in
/-- A constant matrix has rank at most `1`. -/
theorem rank_const_le (a : F) : (Matrix.of fun (_ : X) (_ : Y) => a).rank ≤ 1 := by
  have : (Matrix.of fun (_ : X) (_ : Y) => a) = Matrix.vecMulVec (fun _ => a) (fun _ => 1) := by
    ext x y
    simp [Matrix.vecMulVec_apply]
  rw [this]
  exact Matrix.rank_vecMulVec_le _ _

omit [Fintype X] in
/-- A constant function has a matrix of rank at most `1`. -/
theorem rank_boolMatrix_const (o : Bool) : (boolMatrix F fun (_ : X) (_ : Y) => o).rank ≤ 1 :=
  rank_const_le _

/-- The 0/1 selector of `{z | h z = β}`, as a diagonal matrix. -/
def selector {Z : Type*} [DecidableEq Z] (h : Z → Bool) (β : Bool) : Matrix Z Z F :=
  Matrix.diagonal fun z => if h z = β then 1 else 0

/-- **Rank of a protocol's matrix.** A protocol of depth `d` computes a function whose matrix has
rank at most `2 ^ d`. -/
theorem rank_boolMatrix_run_le [DecidableEq X] [DecidableEq Y] (π : Protocol X Y Bool) :
    (boolMatrix F π.run).rank ≤ 2 ^ π.depth := by
  induction π with
  | output o =>
    have hrun : (output o : Protocol X Y Bool).run = fun _ _ => o := rfl
    rw [hrun, depth, pow_zero]
    exact rank_boolMatrix_const o
  | alice f next ih =>
    have hsplit : boolMatrix F (alice f next).run =
        selector f false * boolMatrix F (next false).run +
          selector f true * boolMatrix F (next true).run := by
      ext x y
      simp only [boolMatrix, selector, run, Matrix.add_apply, Matrix.diagonal_mul, Matrix.of_apply]
      rcases Bool.eq_false_or_eq_true (f x) with h | h <;> simp [h]
    rw [hsplit, depth]
    have h0 := (Matrix.rank_mul_le_right (selector f false) (boolMatrix F (next false).run)).trans
      (ih false)
    have h1 := (Matrix.rank_mul_le_right (selector f true) (boolMatrix F (next true).run)).trans
      (ih true)
    refine (rank_add_le_add _ _).trans ?_
    have hm0 : 2 ^ (next false).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hm1 : 2 ^ (next true).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    rw [pow_succ]
    omega
  | bob g next ih =>
    have hsplit : boolMatrix F (bob g next).run =
        boolMatrix F (next false).run * selector g false +
          boolMatrix F (next true).run * selector g true := by
      ext x y
      simp only [boolMatrix, selector, run, Matrix.add_apply, Matrix.mul_diagonal, Matrix.of_apply]
      rcases Bool.eq_false_or_eq_true (g y) with h | h <;> simp [h]
    rw [hsplit, depth]
    have h0 := (Matrix.rank_mul_le_left (boolMatrix F (next false).run) (selector g false)).trans
      (ih false)
    have h1 := (Matrix.rank_mul_le_left (boolMatrix F (next true).run) (selector g true)).trans
      (ih true)
    refine (rank_add_le_add _ _).trans ?_
    have hm0 : 2 ^ (next false).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hm1 : 2 ^ (next true).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    rw [pow_succ]
    omega

/-- **Log-rank bound.** If the total problem `f` has a deterministic protocol of depth `c`, then
the rank of its 0/1 matrix over any field is at most `2 ^ c`. -/
theorem rank_boolMatrix_le_of_hasProtocol {f : X → Y → Bool} {c : ℕ}
    (h : HasProtocol (Problem.total f) c) : (boolMatrix F f).rank ≤ 2 ^ c := by
  classical
  obtain ⟨π, hd, hπ⟩ := h
  have hrun : π.run = f := funext fun x => funext fun y => hπ x y (Set.mem_univ _)
  rw [← hrun]
  exact (rank_boolMatrix_run_le π).trans (Nat.pow_le_pow_right (by norm_num) hd)

/-- **Log-rank bound**, as `⌈log₂ rank_F (M_f)⌉ ≤ D(f)`. -/
theorem clog_rank_boolMatrix_le_detComplexity (f : X → Y → Bool) :
    Nat.clog 2 (boolMatrix F f).rank ≤ detComplexity (Problem.total f) :=
  Nat.clog_le_of_le_pow (rank_boolMatrix_le_of_hasProtocol (hasProtocol_detComplexity _))

end CommunicationComplexity
