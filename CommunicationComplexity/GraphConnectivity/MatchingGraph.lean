import CommunicationComplexity.GraphConnectivity.PermutationProblem
import CommunicationComplexity.Combinatorics.Reachability

/-!
# The matching-union graph

This file shows that `BConn` is the paper's `bConn_N`. A pair of permutations `a, b` of `Fin n`
gives two perfect matchings between `n` left and `n` right vertices: left `i` is joined to right
`a i` (Alice) and to right `b i` (Bob). Two left vertices lie in the same component of the union
exactly when they lie in the same orbit of `b⁻¹ * a` (`matchingGraph_reachable_iff`). So for
`n ≥ 1` the union is connected iff `b⁻¹ * a` is a full cycle (`matchingGraph_connected_iff`).
Edges shared by the two matchings appear once in this simple graph, which does not affect
connectivity. The disjoint-ownership model is handled by the port gadget in `Connectivity.lean`.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv

variable {n : ℕ}

/-- The union of Alice's matching `{i, a i}` and Bob's matching `{i, b i}` on `Fin n ⊕ Fin n`. -/
def matchingGraph (a b : Perm (Fin n)) : SimpleGraph (Fin n ⊕ Fin n) :=
  SimpleGraph.fromRel fun u v => ∃ i, u = Sum.inl i ∧ (v = Sum.inr (a i) ∨ v = Sum.inr (b i))

/-- The left index of a vertex: left `i` is `i`, and right `j` is `a⁻¹ j`. -/
def matchingIndex (a : Perm (Fin n)) : Fin n ⊕ Fin n → Fin n
  | Sum.inl i => i
  | Sum.inr j => a⁻¹ j

theorem matchingGraph_adj_left (a b : Perm (Fin n)) (i : Fin n) :
    (matchingGraph a b).Adj (Sum.inl i) (Sum.inr (a i)) ∧
      (matchingGraph a b).Adj (Sum.inl i) (Sum.inr (b i)) := by
  simp only [matchingGraph, SimpleGraph.fromRel_adj]
  exact ⟨⟨Sum.inl_ne_inr, Or.inl ⟨i, rfl, Or.inl rfl⟩⟩, ⟨Sum.inl_ne_inr, Or.inl ⟨i, rfl, Or.inr rfl⟩⟩⟩

/-- **Components are orbits.** Left vertices `i` and `j` are connected in the matching union iff
they lie in the same orbit of `b⁻¹ * a`. -/
theorem matchingGraph_reachable_iff (a b : Perm (Fin n)) (i j : Fin n) :
    (matchingGraph a b).Reachable (Sum.inl i) (Sum.inl j) ↔ (b⁻¹ * a).SameCycle i j := by
  constructor
  · intro h
    have hedge : ∀ u v, (∃ k, u = Sum.inl k ∧ (v = Sum.inr (a k) ∨ v = Sum.inr (b k))) →
        (b⁻¹ * a).SameCycle (matchingIndex a u) (matchingIndex a v) := by
      rintro u v ⟨k, rfl, rfl | rfl⟩
      · have e : a⁻¹ (a k) = k := by simp
        simp only [matchingIndex, e]
        exact Perm.SameCycle.refl _ _
      · refine Perm.SameCycle.symm (⟨1, ?_⟩ : (b⁻¹ * a).SameCycle (a⁻¹ (b k)) k)
        simp
    exact rel_of_reachable (r := (b⁻¹ * a).SameCycle) (fun _ => Perm.SameCycle.refl _ _)
      (fun _ _ _ h₁ h₂ => h₁.trans h₂) (matchingIndex a) (fun u v huv => by
        rw [matchingGraph, SimpleGraph.fromRel_adj] at huv
        rcases huv.2 with h' | h'
        · exact hedge u v h'
        · exact (hedge v u h').symm) h
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      set x := ((b⁻¹ * a) ^ k) i
      have h1 := (matchingGraph_adj_left a b x).1
      have h2 := (matchingGraph_adj_left a b (b⁻¹ (a x))).2
      have e : b (b⁻¹ (a x)) = a x := by simp
      rw [e] at h2
      rw [pow_succ', Perm.mul_apply]
      exact h1.reachable.trans h2.symm.reachable

/-- **The matching union is connected iff `b⁻¹ * a` is a full cycle** (for `n ≥ 1`). -/
theorem matchingGraph_connected_iff (hn : 1 ≤ n) (a b : Perm (Fin n)) :
    (matchingGraph a b).Connected ↔ IsFullCycle (b⁻¹ * a) := by
  rw [isFullCycle_iff_forall_sameCycle]
  constructor
  · intro h i j
    exact (matchingGraph_reachable_iff a b i j).1 (h.preconnected _ _)
  · intro h
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl ⟨0, hn⟩, fun w => ?_⟩
    rcases w with j | j
    · exact (matchingGraph_reachable_iff a b _ _).2 (h _ _)
    · have hj := (matchingGraph_adj_left a b (a⁻¹ j)).1
      have e : a (a⁻¹ j) = j := by simp
      rw [e] at hj
      exact ((matchingGraph_reachable_iff a b _ _).2 (h _ _)).trans hj.reachable

end CommunicationComplexity.GraphConnectivity
