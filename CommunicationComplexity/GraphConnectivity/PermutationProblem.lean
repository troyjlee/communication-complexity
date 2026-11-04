import CommunicationComplexity.Basic
import CommunicationComplexity.Combinatorics.FullCycle
import CommunicationComplexity.Combinatorics.CyclicOrder
import Mathlib.Data.Set.Card

/-!
# Bipartite connectivity as a problem on permutations

This is the paper's `bConn_N` (Zhang, Section 1, and Theorem 4.1). The graph is bipartite with
`n` vertices on each side, so `N = 2n`. Alice's and Bob's edge sets are perfect matchings across
the bipartition, viewed as permutations `a, b` of `Fin n`. The graph is connected iff `b⁻¹ a` is
a single `n`-cycle.

The size parameter `n` counts the vertices on one side. In Mathlib `b⁻¹ * a` is the composite
`b⁻¹ ∘ a`, which is the paper's `b⁻¹ a`. The graph-model interpretation (orbits of `b⁻¹ * a` as
components of the matching union) is Milestone 6.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv

/-- `BConn n` is the total problem on pairs of permutations of `Fin n` that accepts exactly when
`b⁻¹ * a` is a full cycle. It is the paper's `bConn_N` with `N = 2n` vertices. -/
def BConn (n : ℕ) : Problem (Perm (Fin n)) (Perm (Fin n)) :=
  Problem.total fun a b => decide (IsFullCycle (b⁻¹ * a))

@[simp] theorem bconn_domain (n : ℕ) : (BConn n).domain = Set.univ := rfl

theorem bconn_value_eq_true_iff {n : ℕ} (a b : Perm (Fin n)) :
    (BConn n).value a b = true ↔ IsFullCycle (b⁻¹ * a) := by
  simp [BConn]

/-- The paper's `𝒲_{(x,y)}(b)` (Section 4.1, before Lemma 4.5) for a set `A` of Alice's
permutations. It contains the points `w ∉ {x, y}` such that `w, x, y` follow the cyclic order
`(w x y)` along `b⁻¹ * a` for every `a ∈ A`. -/
def compatibleSet {n : ℕ} (A : Finset (Perm (Fin n))) (b : Perm (Fin n)) (x y : Fin n) :
    Set (Fin n) :=
  {w | w ≠ x ∧ w ≠ y ∧ ∀ a ∈ A, InCyclicOrder (b⁻¹ * a) w x y}

end CommunicationComplexity.GraphConnectivity
