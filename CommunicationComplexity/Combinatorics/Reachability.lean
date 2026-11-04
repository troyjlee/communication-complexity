import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Transporting reachability

`rel_of_reachable` is the one tool used for every graph argument in the library. Let `r` be
reflexive and transitive on `W`, and suppose `f : V → W` sends every edge of `G` into `r`. Then
`f` sends reachability in `G` into `r`. Typical choices of `r` are reachability in another graph
(comparing connectivity) and `SameCycle` of a permutation (comparing components with orbits).
-/

namespace CommunicationComplexity

/-- Reachability is mapped into any reflexive transitive relation that contains the images of
the edges. -/
theorem rel_of_reachable {V W : Type*} {G : SimpleGraph V} {r : W → W → Prop}
    (hr : ∀ x, r x x) (ht : ∀ x y z, r x y → r y z → r x z) (f : V → W)
    (h : ∀ u v, G.Adj u v → r (f u) (f v)) {u v : V} (huv : G.Reachable u v) : r (f u) (f v) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at huv
  induction huv with
  | refl => exact hr _
  | tail _ hbc ih => exact ht _ _ _ ih (h _ _ hbc)

/-- Reachability is mapped into reachability in another graph. -/
theorem reachable_of_reachable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (f : V → W)
    (h : ∀ u v, G.Adj u v → G'.Reachable (f u) (f v)) {u v : V} (huv : G.Reachable u v) :
    G'.Reachable (f u) (f v) :=
  rel_of_reachable (fun _ => SimpleGraph.Reachable.refl _) (fun _ _ _ h₁ h₂ => h₁.trans h₂) f h huv

/-- Connectivity transfers along a surjective map of vertices that sends edges to reachable
pairs. -/
theorem connected_of_surjective {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : V → W) (hf : Function.Surjective f) (h : ∀ u v, G.Adj u v → G'.Reachable (f u) (f v))
    (hG : G.Connected) : G'.Connected := by
  have : Nonempty W := ⟨f hG.nonempty.some⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨u, rfl⟩ := hf x
  obtain ⟨v, rfl⟩ := hf y
  exact reachable_of_reachable f h (hG.preconnected u v)

end CommunicationComplexity
