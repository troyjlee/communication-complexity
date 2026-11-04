import CommunicationComplexity

/-!
# Sanity checks for Milestone 3

These are kernel-checked computations that cross-check the general theorems on small cases:
* the full-cycle and accepting-input counts;
* a concrete instance of the shrinking operation of Lemma 4.4;
* both directions of the three-cycle surgery, including the direction (compatible order keeps
  one cycle) that the library does not prove in general.
-/

namespace CommunicationComplexityChecks.PermutationApplication

open CommunicationComplexity CommunicationComplexity.GraphConnectivity Equiv

/-! ### Counts -/

-- `(3 - 1)! = 2` full cycles in `Perm (Fin 3)`, by enumeration and by the general theorem.
example : (Finset.univ.filter fun σ : Perm (Fin 3) => IsFullCycle σ).card = 2 := by decide
example : (Finset.univ.filter fun σ : Perm (Fin 3) => IsFullCycle σ).card = 2 :=
  card_isFullCycle (n := 3) (by norm_num)
-- `T_3 = 3! · 2! = 12` accepting inputs, by enumeration and by the general theorem.
example : (Finset.univ.filter fun p : Perm (Fin 3) × Perm (Fin 3) =>
    (BConn 3).value p.1 p.2 = true).card = 12 := by decide
example : (Finset.univ.filter fun p : Perm (Fin 3) × Perm (Fin 3) =>
    (BConn 3).value p.1 p.2 = true).card = 12 :=
  card_bconn_accepting (n := 3) (by norm_num)
-- The `n = 1` boundary: one full cycle and one accepting input.
example : (Finset.univ.filter fun p : Perm (Fin 1) × Perm (Fin 1) =>
    (BConn 1).value p.1 p.2 = true).card = 1 :=
  card_bconn_accepting (n := 1) le_rfl

/-! ### Lemma 4.4 on a concrete pair -/

-- `a = (0 1 2 3)` and `b = 1` are accepted by `BConn 4`, and `a 0 = 1`. Shrinking at
-- `(u, v) = (0, 1)` gives a pair accepted by `BConn 3`.
example : (BConn 4).value (finRotate 4) 1 = true := by decide
example : (BConn 3).value (shrink 0 1 (finRotate 4)) (shrink 0 1 1) = true := by decide
-- The shortcut of `b = 1` at `(0, 1)` redirects `b⁻¹ 1 = 1` to `b 0 = 0`, then renames.
example : (spliceOut (1 : Perm (Fin 4)) 0 1 ⟨1, by decide⟩ : Fin 4) = 0 := by decide

/-! ### Three-cycle surgery on `c = (0 1 2 3 4)` with `u = 0` -/

-- Wrong order: `(u w z) = (0 2 4)` holds along `c`, and `τ⁻¹ * c` is not a full cycle.
example : InCyclicOrder (finRotate 5) 0 2 4 := by decide
example : ¬ IsFullCycle ((swap (0 : Fin 5) 4 * swap 0 2)⁻¹ * finRotate 5) := by decide
-- Compatible order: with `w = 4` and `z = 2`, `(w u z) = (4 0 2)` holds, and `τ⁻¹ * c` is still a
-- full cycle. This is the converse direction, which the library does not prove in general.
example : InCyclicOrder (finRotate 5) 4 0 2 := by decide
example : IsFullCycle ((swap (0 : Fin 5) 2 * swap 0 4)⁻¹ * finRotate 5) := by decide

end CommunicationComplexityChecks.PermutationApplication
