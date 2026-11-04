import CommunicationComplexity.GraphConnectivity.PermutationProblem
import CommunicationComplexity.Combinatorics.DeleteVertex
import CommunicationComplexity.Rectangle.Basic

/-!
# Shrinking a rectangle: Lemma 4.4

Let `A × B` be a 1-rectangle of `BConn (n + 1)`, and fix `u, v`. Section 4.1 makes two
observations:

* if `n ≥ 1`, then `b u ≠ a u` for all `a ∈ A` and `b ∈ B`: otherwise `b⁻¹ a` fixes `u`, but
  a full cycle on at least two points has no fixed point (`apply_ne_of_isMonoRect`);
* **Lemma 4.4.** Restrict every `a ∈ A` with `a u = v`, and shortcut every `b ∈ B`, to maps
  `{x ≠ u} → {y ≠ v}`. Then rename both sides to `Fin n`. The results form a 1-rectangle of
  `BConn n` (`isMonoRect_shrink`).

`shrink u v` does both. It splices with `spliceOut` and then renames by `finSuccAboveEquiv u` on
the domain and `finSuccAboveEquiv v` on the codomain. The renaming depends only on `u` and `v`,
so images of rectangles are rectangles. The relative permutation of the shrunk pair is the cycle
`b⁻¹ a` with `u` deleted, transported to `Fin n` (`shrink_inv_mul_shrink`). This argument is
algebraic and does not need the graph picture. Lemma 4.4 holds for every `n`, including the
boundary `n + 1 = 1`.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv

variable {n : ℕ}

/-- Splice `u` out of the domain and `v` out of the codomain of `p`, then rename both sides to
`Fin n`. For `a` with `a u = v` this is the paper's `a_{(u,v)}`, and for `b ∈ B` it is
`b_{(u,v)}`. -/
def shrink (u v : Fin (n + 1)) (p : Perm (Fin (n + 1))) : Perm (Fin n) :=
  ((finSuccAboveEquiv u).trans (spliceOut p u v)).trans (finSuccAboveEquiv v).symm

/-- `shrink` determines the splice. -/
theorem spliceOut_eq_of_shrink_eq {u v : Fin (n + 1)} {p q : Perm (Fin (n + 1))}
    (h : shrink u v p = shrink u v q) : spliceOut p u v = spliceOut q u v := by
  apply Equiv.ext
  intro x
  have := congrArg (fun r : Perm (Fin n) => (finSuccAboveEquiv v) (r ((finSuccAboveEquiv u).symm x)))
    h
  simpa [shrink] using this

/-- The relative permutation of a shrunk pair is the cycle `b⁻¹ a` with `u` deleted,
transported to `Fin n`. -/
theorem shrink_inv_mul_shrink {u v : Fin (n + 1)} {a : Perm (Fin (n + 1))} (b : Perm (Fin (n + 1)))
    (ha : a u = v) :
    (shrink u v b)⁻¹ * shrink u v a = (finSuccAboveEquiv u).symm.permCongr (spliceOut (b⁻¹ * a) u u) := by
  have hsplice : spliceOut (b⁻¹ * a) u u = (spliceOut a u v).trans (spliceOut b u v).symm := by
    rw [spliceOut_trans_symm ha]
    rfl
  ext x
  rw [hsplice]
  simp [shrink, Perm.mul_apply, Equiv.permCongr_apply]

/-- In a 1-rectangle of `BConn (n + 1)` with `n ≥ 1`, `b u ≠ a u` for all `a ∈ A`, `b ∈ B` and
`u`. -/
theorem apply_ne_of_isMonoRect (hn : 1 ≤ n) {A B : Set (Perm (Fin (n + 1)))}
    (hR : IsMonoRect (BConn (n + 1)) true A B) {a b : Perm (Fin (n + 1))} (ha : a ∈ A)
    (hb : b ∈ B) (u : Fin (n + 1)) : b u ≠ a u := by
  intro h
  have hfull : IsFullCycle (b⁻¹ * a) :=
    (bconn_value_eq_true_iff a b).1 (hR a ha b hb (Set.mem_univ _))
  apply hfull.apply_ne (by simp; omega) u
  rw [Perm.mul_apply, ← h]
  simp

/-- **Lemma 4.4.** If `A × B` is a 1-rectangle of `BConn (n + 1)`, then for all `u, v` the shrunk
sets `shrink u v '' {a ∈ A | a u = v}` and `shrink u v '' B` form a 1-rectangle of
`BConn n`. -/
theorem isMonoRect_shrink {A B : Set (Perm (Fin (n + 1)))}
    (hR : IsMonoRect (BConn (n + 1)) true A B) (u v : Fin (n + 1)) :
    IsMonoRect (BConn n) true (shrink u v '' {a | a ∈ A ∧ a u = v}) (shrink u v '' B) := by
  rintro _ ⟨a, ⟨ha, hau⟩, rfl⟩ _ ⟨b, hb, rfl⟩ -
  have hfull : IsFullCycle (b⁻¹ * a) :=
    (bconn_value_eq_true_iff a b).1 (hR a ha b hb (Set.mem_univ _))
  rw [bconn_value_eq_true_iff, shrink_inv_mul_shrink b hau]
  exact (hfull.spliceOut u).permCongr _

end CommunicationComplexity.GraphConnectivity
