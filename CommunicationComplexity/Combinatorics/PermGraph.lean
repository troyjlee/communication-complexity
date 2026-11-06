import CommunicationComplexity.Combinatorics.FullCycle
import CommunicationComplexity.Combinatorics.Reachability
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.ZMod.Basic

/-!
# Graphs of permutations

A permutation `σ` of a finite set, all of whose orbits have at least three points, has a graph:
join `u` to `σ u`. It is a disjoint union of cycles, one for each orbit. This file describes the
graph properties of Theorem 6.2 of Zhang's paper (Section 6.2) in terms of the orbits of `σ`,
for the reductions of `Rounds/GraphProperties.lean`.

## The graphs

* `arcGraph D f`: the arcs `u → f u` for `u` in `D`, as a simple graph (loops are dropped). Each
  party of a reduction owns the arcs out of its own part of the vertex set, so the union of the
  two parties' graphs is `arcGraph D σ` (`arcGraph_sup`), and the two edge sets are disjoint when
  `σ` has no orbit of size `2` (`disjoint_arcGraph`).
* `sameCycle_of_reachable_arcGraph`: components lie inside orbits.

## Full cycles

* `IsFullCycle.exists_equiv_finRotate`: a full cycle of an `m`-point set is conjugate to
  `finRotate m`, through `i ↦ σ^i y`.
* `isHamiltonian_arcGraph_iff`, `hasEulerianCircuit_arcGraph_iff`: with arcs out of every point
  and at least three points, the graph of `σ` is Hamiltonian iff `σ` is a full cycle, and (if `σ`
  has no fixed point) it has an Eulerian circuit iff `σ` is a full cycle. A full cycle gives a
  bijective map from `cycleGraph m` (`cycleGraphHom`); the Hamiltonian cycle of `cycleGraph m` maps
  to a cycle of length `m`, which uses all the (at most `m`) edges. The Eulerian statement is
  phrased as `∃ a (p : Walk a a), p.IsEulerian`, which is `Rounds.HasEulerianCircuit`.
* `colorable_two_arcGraph_iff`: a 2-coloring is a function `c : V → ZMod 2` that changes along
  every arc. A full cycle on an even number of points has one (`IsFullCycle.exists_alternating`).
  `false_of_alternating` is the parity obstruction: if `c` alternates along the orbit of `y` and
  `s` alternates along it except at exactly one point, the orbit would be both even and odd.
* `isAcyclic_arcGraph_of_index`: an injective map to `Fin m` that increases by one along every arc
  embeds the graph in `pathGraph m`, which is acyclic (`isAcyclic_pathGraph`). A full cycle with
  one arc removed has such a map (`IsFullCycle.exists_index`). `not_isAcyclic_arcGraph`: an orbit
  with at least three points whose arcs are all present is a cycle.

## Inserting points

* `insertChain σ x t`: insert `t` new points after `x`, so that `x ↦ new₀ ↦ ⋯ ↦ new_{t-1} ↦ σ x`.
  In the graph this subdivides the edge `{x, σ x}` into a path. The orbits are unchanged except
  that the orbit of `x` gains the new points (`insertChain_sameCycle_inl_iff`,
  `isFullCycle_insertChain_iff`).

## The double cover

* `dcPerm a b` on `T ⊕ T`: `inl i ↦ inr (a i)` and `inr j ↦ inl (b⁻¹ j)`. Its graph is the union
  of Alice's matching `{inl i, inr (a i)}` and Bob's matching `{inl i, inr (b i)}`. Its square is
  `b⁻¹ a` on the left copy, so its orbits are the doubled orbits of `b⁻¹ a`
  (`dcPerm_sameCycle_inl_iff`, `isFullCycle_dcPerm_iff`).
-/

namespace CommunicationComplexity

open Equiv SimpleGraph

variable {V : Type*}

/-! ### Arc graphs -/

section ArcGraph

/-- The arcs `u → f u` for `u` in `D`, as a simple graph: `u` and `f u` are adjacent when `D u`
holds and `f u ≠ u`. For a permutation `σ` and `D = ⊤` this is the graph of `σ`. -/
def arcGraph (D : V → Prop) (f : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => D u ∧ v = f u

variable {D : V → Prop} {f : V → V}

theorem arcGraph_adj {u v : V} :
    (arcGraph D f).Adj u v ↔ u ≠ v ∧ ((D u ∧ v = f u) ∨ (D v ∧ u = f v)) :=
  SimpleGraph.fromRel_adj _ _ _

theorem arcGraph_adj_apply {u : V} (hu : D u) (hne : f u ≠ u) : (arcGraph D f).Adj u (f u) :=
  arcGraph_adj.2 ⟨hne.symm, Or.inl ⟨hu, rfl⟩⟩

/-- **The union of the two parties' arcs.** If Alice's arcs `fA` agree with `σ` on `DA` and Bob's
arcs `fB` agree with `σ` on `DB`, the union of their graphs is the arc graph of `σ` on
`DA ∪ DB`. -/
theorem arcGraph_sup {DA DB : V → Prop} {fA fB σ : V → V} (hD : ∀ u, D u ↔ DA u ∨ DB u)
    (hA : ∀ u, DA u → fA u = σ u) (hB : ∀ u, DB u → fB u = σ u) :
    arcGraph DA fA ⊔ arcGraph DB fB = arcGraph D σ := by
  ext u v
  simp only [SimpleGraph.sup_adj, arcGraph_adj, hD]
  constructor
  · rintro (⟨h, (⟨hu, rfl⟩ | ⟨hv, rfl⟩)⟩ | ⟨h, (⟨hu, rfl⟩ | ⟨hv, rfl⟩)⟩)
    · exact ⟨h, Or.inl ⟨Or.inl hu, hA u hu⟩⟩
    · exact ⟨h, Or.inr ⟨Or.inl hv, hA v hv⟩⟩
    · exact ⟨h, Or.inl ⟨Or.inr hu, hB u hu⟩⟩
    · exact ⟨h, Or.inr ⟨Or.inr hv, hB v hv⟩⟩
  · rintro ⟨h, (⟨hu | hu, rfl⟩ | ⟨hv | hv, rfl⟩)⟩
    · exact Or.inl ⟨h, Or.inl ⟨hu, (hA u hu).symm⟩⟩
    · exact Or.inr ⟨h, Or.inl ⟨hu, (hB u hu).symm⟩⟩
    · exact Or.inl ⟨h, Or.inr ⟨hv, (hA v hv).symm⟩⟩
    · exact Or.inr ⟨h, Or.inr ⟨hv, (hB v hv).symm⟩⟩

/-- **Disjoint ownership.** If every arc of `σ` is owned by at most one party and `σ` has no
orbit of size `2`, then an edge `{u, σ u}` comes from the arc out of `u` only, so the two
parties' graphs have disjoint edge sets. -/
theorem disjoint_arcGraph {DA DB : V → Prop} {fA fB σ : V → V} (hAB : ∀ u, DA u → ¬ DB u)
    (hA : ∀ u, DA u → fA u = σ u) (hB : ∀ u, DB u → fB u = σ u)
    (h2 : ∀ u, σ (σ u) = u → σ u = u) : Disjoint (arcGraph DA fA) (arcGraph DB fB) := by
  rw [SimpleGraph.disjoint_left]
  intro u v hAuv hBuv
  rw [arcGraph_adj] at hAuv hBuv
  obtain ⟨huv, hAuv⟩ := hAuv
  obtain ⟨-, hBuv⟩ := hBuv
  rcases hAuv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩ <;> rcases hBuv with ⟨hu', h'⟩ | ⟨hv', h'⟩
  · exact hAB u hu hu'
  · rw [hA u hu] at huv hv' h'
    rw [hB _ hv'] at h'
    exact huv (h2 u h'.symm).symm
  · rw [hA v hv] at huv hu' h'
    rw [hB _ hu'] at h'
    exact huv (h2 v h'.symm)
  · exact hAB v hv hv'

/-- Components of the arc graph of `σ` lie inside orbits of `σ`. -/
theorem sameCycle_of_reachable_arcGraph {σ : Perm V} {u v : V}
    (h : (arcGraph D σ).Reachable u v) : σ.SameCycle u v :=
  rel_of_reachable (fun _ => Perm.SameCycle.refl _ _) (fun _ _ _ h₁ h₂ => h₁.trans h₂) id
    (fun u v huv => by
      rcases (arcGraph_adj.1 huv).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (Perm.SameCycle.refl _ _).apply_right
      · exact ((Perm.SameCycle.refl _ _).apply_right).symm) h

theorem isFullCycle_of_connected_arcGraph {σ : Perm V} (h : (arcGraph D σ).Connected) :
    IsFullCycle σ :=
  isFullCycle_iff_forall_sameCycle.2 fun u v =>
    sameCycle_of_reachable_arcGraph (h.preconnected u v)

end ArcGraph

/-! ### Relabeling and orbits -/

section Orbits

theorem sameCycle_permCongr_iff {W : Type*} (e : V ≃ W) (σ : Perm V) (u v : V) :
    (e.permCongr σ).SameCycle (e u) (e v) ↔ σ.SameCycle u v := by
  have hpow : ∀ k : ℤ, e.permCongr σ ^ k = e.permCongr (σ ^ k) :=
    fun k => (map_zpow e.permCongrHom σ k).symm
  refine exists_congr fun k => ?_
  rw [hpow, Equiv.permCongr_apply, Equiv.symm_apply_apply, e.apply_eq_iff_eq]

theorem permCongr_apply_apply {W : Type*} (e : V ≃ W) (σ : Perm V) (u : V) :
    e.permCongr σ (e u) = e (σ u) := by
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- **Simulation.** If every step of `σ'` stays in one `σ`-orbit after projecting by `p`, then
`p` maps `σ'`-orbits into `σ`-orbits. -/
theorem sameCycle_of_step {V' : Type*} [Finite V'] {σ : Perm V} {σ' : Perm V'} (p : V' → V)
    (h : ∀ v, σ.SameCycle (p v) (p (σ' v))) {v w : V'} (hvw : σ'.SameCycle v w) :
    σ.SameCycle (p v) (p w) := by
  obtain ⟨k, rfl⟩ := hvw.exists_nat_pow_eq
  clear hvw
  induction k with
  | zero => exact Perm.SameCycle.refl _ _
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (h _)

/-- `sumCongr σ 1` moves the left copy by `σ` and fixes the right copy. -/
theorem sumCongr_one_pow_inl {W : Type*} (σ : Perm V) (k : ℕ) (u : V) :
    ((Perm.sumCongr σ (1 : Perm W)) ^ k) (Sum.inl u) = Sum.inl ((σ ^ k) u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; rfl

theorem sumCongr_one_sameCycle_inl {W : Type*} [Finite V] [Finite W] {σ : Perm V} {u : V}
    {w : V ⊕ W} (h : (Perm.sumCongr σ (1 : Perm W)).SameCycle (Sum.inl u) w) :
    ∃ v, w = Sum.inl v ∧ σ.SameCycle u v := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact ⟨(σ ^ k) u, sumCongr_one_pow_inl σ k u, ⟨k, by rw [zpow_natCast]⟩⟩

end Orbits

/-! ### Full cycles -/

section FullCycle

variable [Fintype V] {σ : Perm V}

/-- **A full cycle is conjugate to `finRotate`.** The map `i ↦ σ^i y` from `Fin m`, where
`m = |V|`, is a bijection that turns `finRotate m` into `σ`. -/
theorem IsFullCycle.exists_equiv_finRotate (hσ : IsFullCycle σ) {m : ℕ}
    (hm : Fintype.card V = m) (y : V) :
    ∃ e : Fin m ≃ V, (∀ i, σ (e i) = e (finRotate m i)) ∧ ∀ h : 0 < m, e ⟨0, h⟩ = y := by
  rcases m with _ | k
  · exact ⟨(Fintype.equivFinOfCardEq hm).symm, fun i => i.elim0, fun h => absurd h (by omega)⟩
  let f : Fin (k + 1) → V := fun i => (σ ^ (i : ℕ)) y
  have hinj : Function.Injective f := fun i j h =>
    Fin.ext (hσ.pow_apply_inj y (by omega) (by omega) h)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [hm]⟩
  refine ⟨Equiv.ofBijective f hbij, fun i => ?_, fun _ => by simp [f]⟩
  simp only [Equiv.ofBijective_apply, f]
  rw [coe_finRotate]
  split_ifs with hi
  · subst hi
    rw [Fin.val_last, pow_zero, Perm.one_apply, ← Perm.mul_apply, ← pow_succ', ← hm,
      hσ.pow_card_apply]
  · rw [← Perm.mul_apply, ← pow_succ']

/-- Along a full cycle with the arc out of `x` removed, the position after `x` increases by one
along every remaining arc. -/
theorem IsFullCycle.exists_index (hσ : IsFullCycle σ) {m : ℕ} (hm : Fintype.card V = m)
    (x : V) : ∃ g : V → Fin m, Function.Injective g ∧ ∀ u, u ≠ x → (g (σ u) : ℕ) = g u + 1 := by
  obtain ⟨e, he, he0⟩ := hσ.exists_equiv_finRotate hm (σ x)
  refine ⟨e.symm, e.symm.injective, fun u hu => ?_⟩
  rcases m with _ | k
  · exact (e.symm u).elim0
  have hlast : e (Fin.last k) = x := by
    apply σ.injective
    rw [he, finRotate_last, ← he0 (Nat.succ_pos k)]
    rfl
  have hne : e.symm u ≠ Fin.last k := fun h => hu (by rw [← hlast, ← h, Equiv.apply_symm_apply])
  have : σ u = e (finRotate _ (e.symm u)) := by rw [← he, Equiv.apply_symm_apply]
  rw [this, Equiv.symm_apply_apply, coe_finRotate_of_ne_last hne]

/-- A full cycle on an even number of points has a coloring by `ZMod 2` that changes at every
step: the parity of the position. -/
theorem IsFullCycle.exists_alternating (hσ : IsFullCycle σ) (hm : Even (Fintype.card V)) :
    ∃ c : V → ZMod 2, ∀ u, c (σ u) ≠ c u := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨y⟩⟩
  · exact ⟨fun _ => 0, fun u => (IsEmpty.false u).elim⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 :=
    ⟨Fintype.card V - 1, by have := Fintype.card_pos_iff.2 ⟨y⟩; omega⟩
  obtain ⟨e, he, -⟩ := hσ.exists_equiv_finRotate hk y
  refine ⟨fun v => ((e.symm v : ℕ) : ZMod 2), fun u => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective u
  simp only [he, Equiv.symm_apply_apply]
  rw [coe_finRotate]
  split_ifs with hi
  · subst hi
    have hodd : Odd k := by
      rw [hk] at hm
      exact Nat.odd_iff.2 (by obtain ⟨j, hj⟩ := hm; omega)
    rw [Fin.val_last, (ZMod.natCast_eq_one_iff_odd).2 hodd]
    decide
  · push_cast
    generalize ((i : ℕ) : ZMod 2) = a
    revert a
    decide

end FullCycle

/-! ### Hamiltonian cycles and Eulerian circuits -/

section HamiltonianEulerian

variable {D : V → Prop} {σ : Perm V}

/-- A bijection `φ` from `Fin (k + 3)` that turns `finRotate` into `σ`, along arcs that are all
present, is a graph homomorphism from the cycle graph. -/
def cycleGraphHom {k : ℕ} (φ : Fin (k + 3) → V) (hinj : Function.Injective φ)
    (hφ : ∀ i, σ (φ i) = φ (finRotate _ i)) (hD : ∀ i, D (φ i)) :
    cycleGraph (k + 3) →g arcGraph D σ where
  toFun := φ
  map_rel' {i j} h := by
    have hij : i ≠ j := (cycleGraph (k + 3)).ne_of_adj h
    rcases (cycleGraph_adj (n := k + 1)).1 h with h | h
    · rw [sub_eq_iff_eq_add] at h
      refine arcGraph_adj.2 ⟨hinj.ne hij, Or.inr ⟨hD j, ?_⟩⟩
      rw [hφ, finRotate_apply, h, add_comm]
    · rw [sub_eq_iff_eq_add] at h
      refine arcGraph_adj.2 ⟨hinj.ne hij, Or.inl ⟨hD i, ?_⟩⟩
      rw [hφ, finRotate_apply, h, add_comm]

@[simp] theorem cycleGraphHom_apply {k : ℕ} (φ : Fin (k + 3) → V) (hinj : Function.Injective φ)
    (hφ : ∀ i, σ (φ i) = φ (finRotate _ i)) (hD : ∀ i, D (φ i)) (i : Fin (k + 3)) :
    cycleGraphHom (D := D) φ hinj hφ hD i = φ i :=
  rfl

variable [Fintype V] [DecidableEq V]

/-- The graph of a full cycle on at least three points has a Hamiltonian cycle: the image of the
cycle of `cycleGraph m`. -/
theorem exists_isHamiltonianCycle_arcGraph (hD : ∀ u, D u) (hσ : IsFullCycle σ)
    (h3 : 3 ≤ Fintype.card V) : ∃ (a : V) (p : (arcGraph D σ).Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 3 := ⟨_, (Nat.sub_add_cancel h3).symm⟩
  obtain ⟨y⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨e, he, -⟩ := hσ.exists_equiv_finRotate hk y
  have hc : (cycleGraph.cycle k).IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    exact ⟨cycleGraph.isCycle_cycle, by simp [cycleGraph.length_cycle]⟩
  exact ⟨_, _, hc.map (f := cycleGraphHom (D := D) e e.injective he fun _ => hD _) e.bijective⟩

/-- **Hamiltonian graphs of permutations.** On at least three points, the graph of `σ` is
Hamiltonian iff `σ` is a full cycle. -/
theorem isHamiltonian_arcGraph_iff (hD : ∀ u, D u) (h3 : 3 ≤ Fintype.card V) :
    (arcGraph D σ).IsHamiltonian ↔ IsFullCycle σ :=
  ⟨fun h => isFullCycle_of_connected_arcGraph h.connected,
    fun hσ _ => exists_isHamiltonianCycle_arcGraph hD hσ h3⟩

/-- A cycle of length `|V|` in the graph of `σ` uses every edge: there are at most `|V|` edges
`{u, σ u}`. -/
theorem mem_edges_of_length_eq {a : V} {p : (arcGraph D σ).Walk a a} (hp : p.IsTrail)
    (hlen : p.length = Fintype.card V) (u : V) : s(u, σ u) ∈ p.edges := by
  classical
  let E : Finset (Sym2 V) := Finset.univ.image fun v => s(v, σ v)
  have hsub : p.edges.toFinset ⊆ E := by
    intro e he
    have hmem := p.edges_subset_edgeSet (List.mem_toFinset.1 he)
    induction e using Sym2.ind with
    | h a b =>
      rcases (arcGraph_adj.1 (SimpleGraph.mem_edgeSet _ |>.1 hmem)).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, Sym2.eq_swap⟩
  have hcard : E.card ≤ p.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges, hlen]
    exact Finset.card_image_le.trans (by simp)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu : s(u, σ u) ∈ E := Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩
  rw [← heq] at hu
  exact List.mem_toFinset.1 hu

/-- **Eulerian graphs of permutations.** On at least three points and with no fixed points, the
graph of `σ` has an Eulerian circuit iff `σ` is a full cycle. The Hamiltonian cycle of a full
cycle is a trail of length `|V|`, so it uses every edge. -/
theorem hasEulerianCircuit_arcGraph_iff (hD : ∀ u, D u) (hfix : ∀ u, σ u ≠ u)
    (h3 : 3 ≤ Fintype.card V) :
    (∃ (a : V) (p : (arcGraph D σ).Walk a a), p.IsEulerian) ↔ IsFullCycle σ := by
  constructor
  · rintro ⟨u, p, hp⟩
    exact isFullCycle_of_connected_arcGraph (hp.connected_of_forall_not_isIsolated fun v =>
      SimpleGraph.exists_adj_iff_not_isIsolated.1 ⟨σ v, arcGraph_adj_apply (hD v) (hfix v)⟩)
  · intro hσ
    obtain ⟨a, p, hp⟩ := exists_isHamiltonianCycle_arcGraph hD hσ h3
    have htrail : p.IsTrail := hp.isCycle.isCircuit.isTrail
    refine ⟨a, p, htrail.isEulerian_of_forall_mem fun e he => ?_⟩
    induction e using Sym2.ind with
    | h u v =>
      rcases (arcGraph_adj.1 (SimpleGraph.mem_edgeSet _ |>.1 he)).2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact mem_edges_of_length_eq htrail hp.length_eq u
      · rw [Sym2.eq_swap]
        exact mem_edges_of_length_eq htrail hp.length_eq v

end HamiltonianEulerian

/-! ### 2-colorings -/

section Coloring

variable {D : V → Prop} {σ : Perm V}

/-- A 2-coloring of the arc graph is a `ZMod 2`-valued function that changes along every arc. -/
theorem colorable_two_arcGraph_iff :
    (arcGraph D σ).Colorable 2 ↔ ∃ c : V → ZMod 2, ∀ u, D u → σ u ≠ u → c (σ u) ≠ c u := by
  constructor
  · rintro ⟨C⟩
    exact ⟨fun v => C v, fun u hu hne => (C.valid (arcGraph_adj_apply hu hne)).symm⟩
  · rintro ⟨c, hc⟩
    refine ⟨Coloring.mk (α := Fin 2) c fun {u v} h => ?_⟩
    rcases arcGraph_adj.1 h with ⟨huv, ⟨hu, rfl⟩ | ⟨hv, rfl⟩⟩
    · exact (hc u hu (Ne.symm huv)).symm
    · exact hc v hv huv

/-- Summing the increments of `f` around an orbit gives `0`. -/
theorem sum_sameCycle_sub_eq_zero [Fintype V] [DecidableEq V] (y : V) (f : V → ZMod 2) :
    ∑ v ∈ Finset.univ.filter (σ.SameCycle y), (f (σ v) - f v) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_nbij' σ (fun a => σ⁻¹ a) (fun a ha => ?_) (fun a ha => ?_) (fun a _ => by simp)
    (fun a _ => by simp) (fun a _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.apply_right
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Perm.sameCycle_symm_apply_right.2 ha

/-- **The parity obstruction** (proof of Theorem 6.2, bipartiteness). Suppose `c` changes along
every step of the orbit of `y`, while `s` changes along every step except the one out of `z`, a
point of the orbit. Then `c + s` changes exactly once around the orbit, which is impossible: the
increments of any function around an orbit sum to `0`. -/
theorem false_of_alternating [Finite V] {y z : V} {c s : V → ZMod 2}
    (hc : ∀ v, σ.SameCycle y v → c (σ v) ≠ c v) (hz : σ.SameCycle y z)
    (hs : ∀ v, σ.SameCycle y v → v ≠ z → s (σ v) ≠ s v) (hsz : s (σ z) = s z) : False := by
  classical
  have := Fintype.ofFinite V
  have hdiff : ∀ a b : ZMod 2, a ≠ b → a - b = 1 := by decide
  have hsum := sum_sameCycle_sub_eq_zero (σ := σ) y (c + s)
  have hterm : ∀ v ∈ Finset.univ.filter (σ.SameCycle y),
      ((c + s) (σ v) - (c + s) v) = if v = z then 1 else 0 := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have h1 : (c + s) (σ v) - (c + s) v = (c (σ v) - c v) + (s (σ v) - s v) := by
      simp only [Pi.add_apply]
      ring
    rw [h1, hdiff _ _ (hc v hv)]
    split_ifs with hvz
    · subst hvz
      rw [hsz, sub_self, add_zero]
    · rw [hdiff _ _ (hs v hv hvz)]
      decide
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hsum
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz, ite_true] at hsum
  exact absurd hsum (by decide)

end Coloring

/-! ### Acyclicity -/

section Acyclic

/-- The path graph is acyclic: removing the edge `{i, i + 1}` separates the points `≤ i` from the
others, so every edge is a bridge. -/
theorem isAcyclic_pathGraph (m : ℕ) : (pathGraph m).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rw [isBridge_iff]
  intro hr
  have key := rel_of_reachable (r := fun a b : Prop => (a ↔ b)) (fun _ => Iff.rfl)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂) (fun w : Fin m => (w : ℕ) ≤ min (u : ℕ) v)
    (fun a b hab => by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
      obtain ⟨hab, hne⟩ := hab
      have hne' : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hne rfl
        · exact hne Sym2.eq_swap
      rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff] at hne'
      rw [pathGraph_adj] at hab huv
      omega) hr
  rw [pathGraph_adj] at huv
  omega

/-- **Acyclicity from an index.** An injective map to `Fin m` that increases by one along every
arc is a homomorphism to the path graph, so the arc graph is acyclic. -/
theorem isAcyclic_arcGraph_of_index {D : V → Prop} {σ : Perm V} {m : ℕ} (g : V → Fin m)
    (hg : Function.Injective g) (h : ∀ u, D u → σ u ≠ u → (g (σ u) : ℕ) = g u + 1) :
    (arcGraph D σ).IsAcyclic :=
  IsAcyclic.comap ⟨g, fun {u v} huv => by
    rw [pathGraph_adj]
    rcases arcGraph_adj.1 huv with ⟨huv, ⟨hu, rfl⟩ | ⟨hv, rfl⟩⟩
    · exact Or.inl (h u hu (Ne.symm huv)).symm
    · exact Or.inr (h v hv huv).symm⟩ hg (isAcyclic_pathGraph m)

/-- **A present orbit is a cycle.** If the orbit of `y` has at least three points (`σ y ≠ y` and
`σ² y ≠ y`) and all its arcs are present, the arc graph contains a cycle. -/
theorem not_isAcyclic_arcGraph [Fintype V] [DecidableEq V] {D : V → Prop} {σ : Perm V} {y : V}
    (h1 : σ y ≠ y) (h2 : σ (σ y) ≠ y) (hD : ∀ v, σ.SameCycle y v → D v) :
    ¬(arcGraph D σ).IsAcyclic := by
  classical
  intro hac
  have hp : ∀ v, σ.SameCycle y (σ v) ↔ σ.SameCycle y v := fun v => Perm.sameCycle_apply_right
  set τ := σ.subtypePerm hp
  have hτ : IsFullCycle τ := isFullCycle_iff_forall_sameCycle.2 fun a b =>
    Perm.sameCycle_subtypePerm.2 (a.2.symm.trans b.2)
  have hy0 : σ.SameCycle y y := Perm.SameCycle.refl _ _
  have hy1 : σ.SameCycle y (σ y) := hy0.apply_right
  have hy2 : σ.SameCycle y (σ (σ y)) := hy1.apply_right
  have h3 : 3 ≤ Fintype.card {v // σ.SameCycle y v} := by
    have h12 : σ y ≠ σ (σ y) := fun h => h1 (σ.injective h).symm
    let s : Finset {v // σ.SameCycle y v} := {⟨y, hy0⟩, ⟨σ y, hy1⟩, ⟨σ (σ y), hy2⟩}
    have hs : s.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · simpa [Subtype.ext_iff] using h12
      · simpa [Subtype.ext_iff] using ⟨h1.symm, h2.symm⟩
    rw [← hs]
    exact Finset.card_le_univ s
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card {v // σ.SameCycle y v} = k + 3 :=
    ⟨_, (Nat.sub_add_cancel h3).symm⟩
  obtain ⟨e, he, -⟩ := hτ.exists_equiv_finRotate hk ⟨y, hy0⟩
  have hinj : Function.Injective fun i => (e i : V) := Subtype.val_injective.comp e.injective
  have hφ : ∀ i, σ (e i : V) = (e (finRotate _ i) : V) := fun i => by
    rw [← he]
    rfl
  exact hac.comap (cycleGraphHom (D := D) _ hinj hφ fun i => hD _ (e i).2) hinj
    (cycleGraph.cycle k) cycleGraph.isCycle_cycle

end Acyclic

/-! ### Inserting a chain of points -/

section InsertChain

variable [DecidableEq V]

/-- The arcs after inserting a chain of `t` new points after `x`: `x ↦ new₀ ↦ ⋯ ↦ new_{t-1} ↦ f x`,
and `u ↦ f u` for the other old points. -/
def insertChainFun (f : V → V) (x : V) (t : ℕ) : V ⊕ Fin t → V ⊕ Fin t
  | .inl u => if u = x then (if h : 0 < t then .inr ⟨0, h⟩ else .inl (f x)) else .inl (f u)
  | .inr j => if h : j.val + 1 < t then .inr ⟨j.val + 1, h⟩ else .inl (f x)

/-- The inverse of `insertChainFun σ x t`. -/
def insertChainInv (σ : Perm V) (x : V) (t : ℕ) : V ⊕ Fin t → V ⊕ Fin t
  | .inl u => if u = σ x then (if h : 0 < t then .inr ⟨t - 1, by omega⟩ else .inl x)
      else .inl (σ⁻¹ u)
  | .inr j => if j.val = 0 then .inl x else .inr ⟨j.val - 1, by omega⟩

/-- **Inserting `t` points after `x`**: `x ↦ new₀ ↦ ⋯ ↦ new_{t-1} ↦ σ x`. In the graph of `σ` this
subdivides the edge `{x, σ x}` into a path through the new points. -/
def insertChain (σ : Perm V) (x : V) (t : ℕ) : Perm (V ⊕ Fin t) where
  toFun := insertChainFun σ x t
  invFun := insertChainInv σ x t
  left_inv w := by
    rcases w with u | j
    · by_cases hu : u = x
      · subst hu
        by_cases ht : 0 < t
        · simp [insertChainFun, insertChainInv, ht]
        · simp [insertChainFun, insertChainInv, ht]
      · have : σ u ≠ σ x := fun h => hu (σ.injective h)
        simp [insertChainFun, insertChainInv, hu, this]
    · have hj := j.isLt
      by_cases h : j.val + 1 < t
      · simp [insertChainFun, insertChainInv, h]
      · simp only [insertChainFun, h, dite_false, insertChainInv, ite_true,
          show 0 < t by omega, dite_true, Sum.inr.injEq]
        ext
        simp only
        omega
  right_inv w := by
    rcases w with u | j
    · by_cases hu : u = σ x
      · subst hu
        by_cases ht : 0 < t
        · have h1 : t - 1 + 1 = t := by omega
          simp [insertChainFun, insertChainInv, ht, h1]
        · simp [insertChainFun, insertChainInv, ht]
      · have : σ.symm u ≠ x := fun h => hu (by rw [← h]; simp)
        simp [insertChainFun, insertChainInv, hu, this]
    · obtain ⟨j, hj⟩ := j
      by_cases h : j = 0
      · subst h
        simp [insertChainFun, insertChainInv, show 0 < t by omega]
      · simp only [insertChainInv, h, ite_false, insertChainFun,
          show j - 1 + 1 < t by omega, dite_true, Sum.inr.injEq]
        ext
        simp only
        omega

variable {σ : Perm V} {x : V} {t : ℕ}

theorem insertChain_apply (w : V ⊕ Fin t) : insertChain σ x t w = insertChainFun σ x t w :=
  rfl

theorem insertChainFun_inl_of_ne (f : V → V) {u : V} (hu : u ≠ x) :
    insertChainFun f x t (.inl u) = .inl (f u) := by
  simp [insertChainFun, hu]

theorem insertChain_inl_of_ne {u : V} (hu : u ≠ x) :
    insertChain σ x t (.inl u) = .inl (σ u) :=
  insertChainFun_inl_of_ne σ hu

theorem insertChain_inl_self (h : 0 < t) : insertChain σ x t (.inl x) = .inr ⟨0, h⟩ := by
  simp [insertChain_apply, insertChainFun, h]

theorem insertChain_inl_self_zero : insertChain σ x 0 (.inl x) = .inl (σ x) := by
  simp [insertChain_apply, insertChainFun]

theorem insertChain_inr_of_lt {j : Fin t} (h : j.val + 1 < t) :
    insertChain σ x t (.inr j) = .inr ⟨j.val + 1, h⟩ := by
  simp [insertChain_apply, insertChainFun, h]

theorem insertChain_inr_of_not_lt {j : Fin t} (h : ¬ j.val + 1 < t) :
    insertChain σ x t (.inr j) = .inl (σ x) := by
  simp [insertChain_apply, insertChainFun, h]

/-- The arcs of the inserted chain only read `f` at `x` and at the old points' own arcs: two
functions that agree on `D ∋ x` give the same arcs at the old points of `D` and at the new
points. -/
theorem insertChainFun_congr {f g : V → V} {D : V → Prop} (hfg : ∀ u, D u → f u = g u)
    (hx : D x) (w : V ⊕ Fin t) (hw : ∀ u, w = .inl u → D u) :
    insertChainFun f x t w = insertChainFun g x t w := by
  rcases w with u | j
  · have hu := hw u rfl
    by_cases hux : u = x
    · simp [insertChainFun, hux, hfg x hx]
    · simp [insertChainFun, hux, hfg u hu]
  · simp [insertChainFun, hfg x hx]

/-- The new points lie on the orbit of `x`. -/
theorem insertChain_sameCycle_inl_inr (i : ℕ) (h : i < t) :
    (insertChain σ x t).SameCycle (.inl x) (.inr ⟨i, h⟩) := by
  induction i with
  | zero => exact ⟨1, by rw [zpow_one, insertChain_inl_self h]⟩
  | succ i ih =>
    refine (ih (by omega)).trans ⟨1, ?_⟩
    rw [zpow_one, insertChain_inr_of_lt h]

theorem insertChain_sameCycle_step (u : V) :
    (insertChain σ x t).SameCycle (.inl u) (.inl (σ u)) := by
  by_cases hux : u = x
  · subst hux
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact ⟨1, by rw [zpow_one, insertChain_inl_self_zero]⟩
    · refine (insertChain_sameCycle_inl_inr (t - 1) (by omega)).trans ⟨1, ?_⟩
      rw [zpow_one, insertChain_inr_of_not_lt (by simp only; omega)]
  · exact ⟨1, by rw [zpow_one, insertChain_inl_of_ne hux]⟩

/-- The projection to the old points, sending the new points to `x`. -/
def insertChainProj (x : V) (t : ℕ) : V ⊕ Fin t → V
  | .inl u => u
  | .inr _ => x

theorem insertChain_proj_step (w : V ⊕ Fin t) :
    σ.SameCycle (insertChainProj x t w) (insertChainProj x t (insertChain σ x t w)) := by
  have hx : σ.SameCycle x (σ x) := (Perm.SameCycle.refl _ _).apply_right
  rcases w with u | j
  · by_cases hux : u = x
    · subst hux
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · rw [insertChain_inl_self_zero]
        exact hx
      · rw [insertChain_inl_self ht]
        exact Perm.SameCycle.refl _ _
    · rw [insertChain_inl_of_ne hux]
      exact (Perm.SameCycle.refl _ _).apply_right
  · by_cases h : j.val + 1 < t
    · rw [insertChain_inr_of_lt h]
      exact Perm.SameCycle.refl _ _
    · rw [insertChain_inr_of_not_lt h]
      exact hx

/-- **Orbits after inserting a chain**: two old points lie on the same orbit iff they did
before. -/
theorem insertChain_sameCycle_inl_iff [Finite V] {u v : V} :
    (insertChain σ x t).SameCycle (.inl u) (.inl v) ↔ σ.SameCycle u v := by
  constructor
  · exact fun h => sameCycle_of_step (insertChainProj x t) insertChain_proj_step h
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => exact Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (insertChain_sameCycle_step _)

/-- Inserting a chain keeps a full cycle a full cycle, and creates none. -/
theorem isFullCycle_insertChain_iff [Finite V] :
    IsFullCycle (insertChain σ x t) ↔ IsFullCycle σ := by
  rw [isFullCycle_iff_forall_sameCycle, isFullCycle_iff_forall_sameCycle]
  have hreach : ∀ w : V ⊕ Fin t, (insertChain σ x t).SameCycle (.inl (insertChainProj x t w)) w :=
    fun w => by
      rcases w with u | ⟨i, hi⟩
      · exact Perm.SameCycle.refl _ _
      · exact insertChain_sameCycle_inl_inr i hi
  constructor
  · exact fun h u v => insertChain_sameCycle_inl_iff.1 (h _ _)
  · intro h w w'
    exact (hreach w).symm.trans ((insertChain_sameCycle_inl_iff.2 (h _ _)).trans (hreach w'))

/-- Inserting a chain after a point that is not fixed creates no fixed point and no orbit of
size `2`. -/
theorem insertChain_ne (hσ : ∀ u, σ u ≠ u ∧ σ (σ u) ≠ u) (w : V ⊕ Fin t) :
    insertChain σ x t w ≠ w ∧ insertChain σ x t (insertChain σ x t w) ≠ w := by
  have hx1 := (hσ x).1
  -- the arc out of `σ x` is the old one
  have hσx : insertChain σ x t (.inl (σ x)) = .inl (σ (σ x)) := insertChain_inl_of_ne hx1
  rcases w with u | ⟨j, hj⟩
  · by_cases hux : u = x
    · subst hux
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · rw [insertChain_inl_self_zero, hσx]
        exact ⟨fun h => hx1 (Sum.inl_injective h), fun h => (hσ u).2 (Sum.inl_injective h)⟩
      · rw [insertChain_inl_self ht]
        refine ⟨Sum.inr_ne_inl, ?_⟩
        by_cases h1 : 0 + 1 < t
        · rw [insertChain_inr_of_lt h1]
          exact Sum.inr_ne_inl
        · rw [insertChain_inr_of_not_lt h1]
          exact fun h => hx1 (Sum.inl_injective h)
    · rw [insertChain_inl_of_ne hux]
      refine ⟨fun h => (hσ u).1 (Sum.inl_injective h), ?_⟩
      by_cases hσu : σ u = x
      · rcases Nat.eq_zero_or_pos t with rfl | ht
        · rw [hσu, insertChain_inl_self_zero]
          intro h
          have h' := Sum.inl_injective h
          rw [← hσu] at h'
          exact (hσ u).2 h'
        · rw [hσu, insertChain_inl_self ht]
          exact Sum.inr_ne_inl
      · rw [insertChain_inl_of_ne hσu]
        exact fun h => (hσ u).2 (Sum.inl_injective h)
  · by_cases h : j + 1 < t
    · rw [insertChain_inr_of_lt h]
      refine ⟨fun h' => by simp at h', ?_⟩
      by_cases h' : j + 1 + 1 < t
      · rw [insertChain_inr_of_lt h']
        simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]
        omega
      · rw [insertChain_inr_of_not_lt h']
        exact Sum.inl_ne_inr
    · rw [insertChain_inr_of_not_lt h, hσx]
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩

end InsertChain

/-! ### The double cover of two matchings -/

section DoubleCover

variable {T : Type*}

/-- **The union of two perfect matchings as a permutation.** On `T ⊕ T` (left and right copies),
`inl i ↦ inr (a i)` and `inr j ↦ inl (b⁻¹ j)`. Its graph joins left `i` to right `a i` (Alice's
matching) and right `j` to left `b⁻¹ j`, that is, left `i` to right `b i` (Bob's matching). -/
def dcPerm (a b : Perm T) : Perm (T ⊕ T) :=
  (Equiv.sumCongr a b⁻¹).trans (Equiv.sumComm T T)

@[simp] theorem dcPerm_inl (a b : Perm T) (i : T) : dcPerm a b (.inl i) = .inr (a i) :=
  rfl

@[simp] theorem dcPerm_inr (a b : Perm T) (j : T) : dcPerm a b (.inr j) = .inl (b⁻¹ j) :=
  rfl

/-- Alice's arcs: `inl i ↦ inr (a i)` (the value on the right copy is never used). -/
def dcFunA (a : Perm T) : T ⊕ T → T ⊕ T :=
  Sum.elim (fun i => .inr (a i)) .inr

/-- Bob's arcs: `inr j ↦ inl (b⁻¹ j)` (the value on the left copy is never used). -/
def dcFunB (b : Perm T) : T ⊕ T → T ⊕ T :=
  Sum.elim .inl fun j => .inl (b⁻¹ j)

theorem dcPerm_sq (a b : Perm T) :
    dcPerm a b * dcPerm a b = Perm.sumCongr (b⁻¹ * a) (a * b⁻¹) := by
  ext w
  rcases w with i | j <;> rfl

theorem dcPerm_pow_two_mul (a b : Perm T) (k : ℕ) :
    dcPerm a b ^ (2 * k) = Perm.sumCongr ((b⁻¹ * a) ^ k) ((a * b⁻¹) ^ k) := by
  induction k with
  | zero => ext w; rcases w with i | j <;> rfl
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ih, pow_two, dcPerm_sq, Equiv.Perm.sumCongr_mul, ← pow_succ,
      ← pow_succ]

/-- **The orbits of the double cover**: two left points lie on one orbit iff they lie on one
orbit of `b⁻¹ a`. -/
theorem dcPerm_sameCycle_inl_iff [Finite T] {a b : Perm T} {i j : T} :
    (dcPerm a b).SameCycle (.inl i) (.inl j) ↔ (b⁻¹ * a).SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · rw [dcPerm_pow_two_mul, Equiv.sumCongr_apply, Sum.map_inl] at hk
      exact ⟨q, by rw [zpow_natCast]; exact Sum.inl_injective hk⟩
    · rw [pow_succ', Perm.mul_apply, dcPerm_pow_two_mul, Equiv.sumCongr_apply, Sum.map_inl,
        dcPerm_inl] at hk
      exact absurd hk Sum.inr_ne_inl
  · intro h
    obtain ⟨q, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨(2 * q : ℕ), by rw [zpow_natCast, dcPerm_pow_two_mul]; rfl⟩

/-- The double cover is a full cycle iff `b⁻¹ a` is. -/
theorem isFullCycle_dcPerm_iff [Finite T] {a b : Perm T} :
    IsFullCycle (dcPerm a b) ↔ IsFullCycle (b⁻¹ * a) := by
  rw [isFullCycle_iff_forall_sameCycle, isFullCycle_iff_forall_sameCycle]
  have hreach : ∀ w : T ⊕ T, ∃ i, (dcPerm a b).SameCycle (.inl i) w := by
    rintro (i | j)
    · exact ⟨i, Perm.SameCycle.refl _ _⟩
    · exact ⟨b⁻¹ j, Perm.SameCycle.symm ⟨1, rfl⟩⟩
  constructor
  · exact fun h i j => dcPerm_sameCycle_inl_iff.1 (h _ _)
  · intro h w w'
    obtain ⟨i, hi⟩ := hreach w
    obtain ⟨i', hi'⟩ := hreach w'
    exact hi.symm.trans ((dcPerm_sameCycle_inl_iff.2 (h i i')).trans hi')

/-- If `b⁻¹ a` has no fixed point, the double cover has no fixed point and no orbit of size
`2`. -/
theorem dcPerm_ne {a b : Perm T} (h : ∀ i, (b⁻¹ * a) i ≠ i) (w : T ⊕ T) :
    dcPerm a b w ≠ w ∧ dcPerm a b (dcPerm a b w) ≠ w := by
  rcases w with i | j
  · refine ⟨Sum.inr_ne_inl, fun h' => h i (Sum.inl_injective h')⟩
  · refine ⟨Sum.inl_ne_inr, fun h' => ?_⟩
    have h'' : a (b⁻¹ j) = j := Sum.inr_injective h'
    apply h (a⁻¹ j)
    rw [Perm.mul_apply, show a (a⁻¹ j) = j by simp]
    calc b⁻¹ j = a⁻¹ (a (b⁻¹ j)) := by simp
      _ = a⁻¹ j := by rw [h'']

theorem dcFunA_eq (a b : Perm T) (i : T) : dcFunA a (.inl i) = dcPerm a b (.inl i) :=
  rfl

theorem dcFunB_eq (a b : Perm T) (j : T) : dcFunB b (.inr j) = dcPerm a b (.inr j) :=
  rfl

end DoubleCover

end CommunicationComplexity
