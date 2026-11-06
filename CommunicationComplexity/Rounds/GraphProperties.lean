import CommunicationComplexity.Rounds.Reduction
import CommunicationComplexity.Combinatorics.PermGraph

/-!
# Other graph properties: Theorem 6.2 (Zhang, Section 6.2)

This file is Stage 5 of `BOUNDED_ROUNDS_PLAN.md` (plan §2 item 8). It proves Theorem 6.2 of
`docs/nondeterministic.pdf` for bipartiteness (`G.Colorable 2`), cycle-freeness (`G.IsAcyclic`),
Eulerian graphs (`HasEulerianCircuit G`) and Hamiltonian graphs (`G.IsHamiltonian`), conditional
on the `IP∘PC` bound of Theorem 7.1 (`IpPcLowerBound`).

## The graph

The reduction of Section 6.1 (`Rounds/Reduction.lean`) gives Alice a permutation `a` and Bob a
permutation `b` of the layered set `T = Fin (8r + 5) × (Fin n × Fin 4)`, with `b⁻¹ a` the layered
permutation `Θ`. Here the graph is built explicitly as the union of the two perfect matchings on
`T ⊕ T`: left `i` is joined to right `a i` (Alice's edges) and to right `b i` (Bob's edges). It is
the graph of the permutation `ρ = dcPerm a b` (`inl i ↦ inr (a i)`, `inr j ↦ inl (b⁻¹ j)`), whose
square is `b⁻¹ a` on the left copy; on `Fin m ⊕ Fin m` it is `matchingGraph a b`
(`arcGraph_dcPerm_eq_matchingGraph`). Every vertex has degree `2`, the two matchings never share an
edge (`b⁻¹ a` moves the layer index), and the cycles of the graph are the orbits of `ρ`:
* if the answer of `IP∘PC` is `0`, `b⁻¹ a` is a full cycle (Lemma 6.5), and the graph is a single
  cycle on `2|T| = 8n(8r + 5)` vertices (`isFullCycle_ipPcRho_iff`);
* if the answer is `1`, the orbits of `b⁻¹ a` through layer `0`, block `0` follow the cycles
  `{0}`, `{2}`, `{1, 3}` of `π τ = (1 3)` on `Fin 4`, so the vertices `(0, (0, 0))`, `(0, (0, 2))`
  and `(0, (0, 1))` of the left copy lie on three different cycles (`ipPcRho_not_sameCycle`).

The edges `e₁`, `e₂` of the paper are the edges at the left vertices `x₁ = (0, (0, 0))` and
`x₂ = (0, (0, 2))`: here the edges out of them in Alice's matching, which are the fixed identity
edges of the product layer `0` (a layer of Bob's, so Alice's permutation is the identity there).
The paper uses the shift edges into the same two vertices, which lie on the same two cycles.

## The four reductions

All graphs live on `Fin N` after relabeling (`arcGraphReduction`). Each party owns the arcs out of
its own vertices and computes them from its own input; the edge sets are disjoint because no
orbit has size `2` (`disjoint_arcGraph`).
* **Bipartite** (`bipartiteReduction`): subdivide `e₁` and `e₂` (`insertChain` with one new point
  each), then pad with isolated vertices (fixed points). A single even cycle stays even; with three
  cycles, the cycle of `x₁` becomes odd. The parity argument is `false_of_alternating`. Isolated
  vertices keep a 2-coloring; subdivision is not used for padding, since an odd number of new
  points would make the accepting cycle odd.
* **Cycle-free** (`acyclicReduction`): delete `e₁` and `e₂`, then pad with isolated vertices. A
  single cycle becomes two paths (an index along the cycle embeds the graph in `pathGraph`); with
  three cycles, the cycle through `(0, (0, 1))` keeps all its edges.
* **Eulerian, Hamiltonian** (`chainReduction`): subdivide the edge of Bob's matching at the right
  vertex `(0, (0, 0))` into a path through the `N − 8n(8r + 5)` padding vertices. Every vertex
  keeps degree `2` and the number of cycles is unchanged, so each property holds iff the graph is
  connected, iff the answer is `0`.

The vertex counts cover every `N`, odd or even (the paper's footnote 16 treats even `N`): with
`n = ⌊N / (64r + 42)⌋`, the base graph has `n(64r + 40) ≤ N − 2` vertices.

## Theorem 6.2

`graphPropRoundLowerBound_of_reduction` turns the reductions into the conditional bounds through
`lowerBound_transfer` with `k(r) = 64r + 42 ≤ 106 r`, `d = 1`, `e = 0`. The four targets are
`bipartiteRoundLowerBound_of`, `acyclicRoundLowerBound_of`, `eulerianRoundLowerBound_of` and
`hamiltonianRoundLowerBound_of`. No division by a quantity that may vanish and no logarithm of a
number below `1` occurs here; the analytic steps are those of `lowerBound_transfer`.
-/

namespace CommunicationComplexity.Rounds

open Equiv SimpleGraph GraphConnectivity

/-! ### Reductions to arc graphs -/

section ArcReduction

variable {X Y W V : Type*}

/-- **Arc-graph reductions.** Let `σ x y` be a permutation of `W` whose arcs out of `DA` are
computed by Alice (`fA x`) and out of `DB` by Bob (`fB y`), with no orbit of size `2`. Relabel `W`
as `V` along `e`. If the property `Q` of the union of the two parties' graphs holds exactly when the
answer of `P` is `false`, this is a local reduction from `P` to the complement of `GraphProp V Q`.
The two edge sets are disjoint on every input (`disjoint_arcGraph`). -/
def arcGraphReduction (P : Problem X Y) (Q : SimpleGraph V → Prop) (e : W ≃ V)
    (DA DB : W → Prop) (fA : X → W → W) (fB : Y → W → W) (σ : X → Y → Perm W)
    (hAB : ∀ w, DA w → ¬ DB w) (hA : ∀ x y w, DA w → fA x w = σ x y w)
    (hB : ∀ x y w, DB w → fB y w = σ x y w) (h2 : ∀ x y w, σ x y (σ x y w) = w → σ x y w = w)
    (hQ : ∀ x y, (x, y) ∈ P.domain →
      (Q (arcGraph (fun u => DA (e.symm u) ∨ DB (e.symm u)) (e.permCongr (σ x y))) ↔
        P.value x y = false)) :
    P.Reduction (GraphProp V Q).compl where
  mapA x := arcGraph (fun u => DA (e.symm u)) fun u => e (fA x (e.symm u))
  mapB y := arcGraph (fun u => DB (e.symm u)) fun u => e (fB y (e.symm u))
  valid x y _ := by
    show Disjoint _ _
    refine disjoint_arcGraph (σ := e.permCongr (σ x y)) (fun u => hAB _)
      (fun u hu => by rw [Equiv.permCongr_apply, hA x y _ hu])
      (fun u hu => by rw [Equiv.permCongr_apply, hB x y _ hu]) fun u hu => ?_
    have h := h2 x y (e.symm u) (by apply e.injective; simpa [Equiv.permCongr_apply] using hu)
    rw [Equiv.permCongr_apply, h, Equiv.apply_symm_apply]
  value_eq x y hxy := by
    have hsup : (arcGraph (fun u => DA (e.symm u)) fun u => e (fA x (e.symm u))) ⊔
        (arcGraph (fun u => DB (e.symm u)) fun u => e (fB y (e.symm u))) =
          arcGraph (fun u => DA (e.symm u) ∨ DB (e.symm u)) (e.permCongr (σ x y)) :=
      arcGraph_sup (fun _ => Iff.rfl) (fun u hu => by rw [Equiv.permCongr_apply, hA x y _ hu])
        (fun u hu => by rw [Equiv.permCongr_apply, hB x y _ hu])
    rw [Problem.compl_value, Bool.not_eq_eq_eq_not, Bool.eq_iff_iff, graphProp_value_eq_true_iff,
      hsup, hQ x y hxy]
    cases P.value x y <;> simp

end ArcReduction

/-! ### Orbits of layered permutations -/

section Layered

variable {S : Type*}

/-- Two points of layer `0` lie on one orbit of the layered permutation iff they lie on one orbit
of the composite of the layers. -/
theorem sameCycle_layeredPerm_zero_iff [Finite S] {K : ℕ} (hK : 0 < K) (ψ : Fin K → Perm S)
    (u u' : S) :
    (layeredPerm ψ).SameCycle (⟨0, hK⟩, u) (⟨0, hK⟩, u') ↔ (layerComp ψ).SameCycle u u' := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have h0 : (⟨0, hK⟩ : Fin (K + 1)) = 0 := rfl
  rw [h0]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    have hmod : i % (K + 1) = 0 := by
      have hfst := congrArg (fun z => (z.1 : ℕ)) hi
      simp only [layeredPerm_pow_fst, val_finRotate_pow_zero] at hfst
      exact hfst
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    rw [layeredPerm_pow_card] at hi
    exact ⟨m, by simpa [zpow_natCast] using congrArg Prod.snd hi⟩
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    exact ⟨((K + 1) * m : ℕ), by rw [zpow_natCast, layeredPerm_pow_card, hm]⟩

/-- With at least two layers, the layered permutation moves every point to the next layer. -/
theorem layeredPerm_apply_ne {K : ℕ} (hK : 2 ≤ K) (ψ : Fin K → Perm S) (z : Fin K × S) :
    layeredPerm ψ z ≠ z := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  obtain ⟨k, v⟩ := z
  intro h
  have h1 := congrArg (fun w => (w.1 : ℕ)) h
  simp only [layeredPerm_apply] at h1
  rw [coe_finRotate] at h1
  split_ifs at h1 with hk
  · subst hk
    simp only [Fin.val_last] at h1
    omega
  · omega

end Layered

/-! ### The matching graph of Section 6.1 -/

section MatchingGraph

variable {n r : ℕ}

/-- The layered set `T = Fin (8r + 5) × (Fin n × Fin 4)` of Section 6.1. -/
abbrev IpPcPoint (n r : ℕ) : Type := Fin (ipPcLayers n r).length × (Fin n × Fin 4)

/-- The vertices of the matching graph: a left and a right copy of `T`. -/
abbrev IpPcVertex (n r : ℕ) : Type := IpPcPoint n r ⊕ IpPcPoint n r

theorem card_ipPcVertex (n r : ℕ) : Fintype.card (IpPcVertex n r) = n * (64 * r + 40) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, length_ipPcLayers]
  ring

/-- Alice's permutation of Section 6.1 (`layersAlice`), computed from her input. -/
def ipPcA (α : IpPcAlice n r) : Perm (IpPcPoint n r) :=
  layersAlice (ipPcLayers n r) α

/-- Bob's permutation of Section 6.1 (`layersBob`), computed from his input. -/
def ipPcB (β : IpPcBob n r) : Perm (IpPcPoint n r) :=
  layersBob (ipPcLayers n r) β

/-- The permutation whose graph is the union of Alice's and Bob's matchings. -/
def ipPcRho (α : IpPcAlice n r) (β : IpPcBob n r) : Perm (IpPcVertex n r) :=
  dcPerm (ipPcA α) (ipPcB β)

/-- The graph of `dcPerm a b` is the matching graph of the connectivity development
(`matchingGraph`): the union of Alice's matching `{i, a i}` and Bob's matching `{i, b i}`. -/
theorem arcGraph_dcPerm_eq_matchingGraph {m : ℕ} (a b : Perm (Fin m)) :
    arcGraph (fun _ => True) (dcPerm a b) = matchingGraph a b := by
  ext u v
  rw [arcGraph_adj, matchingGraph, SimpleGraph.fromRel_adj]
  rcases u with i | j <;> rcases v with i' | j' <;> simp [eq_comm]
  · rw [Equiv.eq_symm_apply, eq_comm (a := b i)]
  · rw [Equiv.eq_symm_apply, eq_comm (a := b i'), or_comm]

theorem length_ipPcLayers_pos : 0 < (ipPcLayers n r).length := by
  rw [length_ipPcLayers]
  omega

theorem ipPcB_inv_mul_ipPcA (α : IpPcAlice n r) (β : IpPcBob n r) :
    (ipPcB β)⁻¹ * ipPcA α = layeredPerm fun k => ((ipPcLayers n r).get k).eval α β :=
  layersBob_inv_mul_layersAlice _ _ _

/-- **Lemma 6.5, one cycle**: the matching graph is a single cycle iff the answer is `0`. -/
theorem isFullCycle_ipPcRho_iff (α : IpPcAlice n r) (β : IpPcBob n r) :
    IsFullCycle (ipPcRho α β) ↔ (ipPC n r).value α β = false := by
  rw [ipPcRho, isFullCycle_dcPerm_iff, ipPcB_inv_mul_ipPcA,
    isFullCycle_layered_iff length_ipPcLayers_pos, layerComp_eval]
  exact isFullCycle_ipPcLayers_iff α β

/-- The two matchings share no edge and the graph has no cycle of length `2`. -/
theorem ipPcRho_ne (α : IpPcAlice n r) (β : IpPcBob n r) (w : IpPcVertex n r) :
    ipPcRho α β w ≠ w ∧ ipPcRho α β (ipPcRho α β w) ≠ w :=
  dcPerm_ne (fun i => by
    rw [ipPcB_inv_mul_ipPcA]
    exact layeredPerm_apply_ne (by rw [length_ipPcLayers]; omega) _ i) w

/-- The point `(0, (0, k))`: layer `0`, block `0`, last index `k`. -/
def ipPcPt (hn : 0 < n) (k : Fin 4) : IpPcPoint n r :=
  (⟨0, length_ipPcLayers_pos⟩, (⟨0, hn⟩, k))

/-- The orbits of `b⁻¹ a` through layer `0`, block `0` follow the orbits of `π τ^O` on `Fin 4`,
where `O = ∑_j X_j Y_{C j}` (proof of Lemma 6.5). -/
theorem ipPc_sameCycle_iff (hn : 0 < n) (α : IpPcAlice n r) (β : IpPcBob n r) (k k' : Fin 4) :
    ((ipPcB β)⁻¹ * ipPcA α).SameCycle (ipPcPt hn k) (ipPcPt hn k') ↔
      (piCycle * tauPow (∑ j, Examples.dotTerm β.1 j (β.2.1 (ipPcC α β j)))).SameCycle k k' := by
  rw [ipPcB_inv_mul_ipPcA, ipPcPt, ipPcPt, sameCycle_layeredPerm_zero_iff, layerComp_eval,
    ipPcLayers_comp, sameCycle_layeredPerm_zero_iff hn, layerComp_thetaLayer α β hn]

/-- **Lemma 6.5, three cycles**: if the answer is `1`, the composite on `Fin 4` is
`π τ = (1 3)`, whose cycles are `{0}`, `{2}` and `{1, 3}`. Left vertices of layer `0`, block `0`
whose last indices lie in different cycles of `(1 3)` lie on different cycles of the graph. -/
theorem ipPcRho_not_sameCycle (hn : 0 < n) {α : IpPcAlice n r} {β : IpPcBob n r}
    (h : (ipPC n r).value α β = true) {k k' : Fin 4} (hkk : ¬ (swap (1 : Fin 4) 3).SameCycle k k') :
    ¬ (ipPcRho α β).SameCycle (.inl (ipPcPt hn k)) (.inl (ipPcPt hn k')) := by
  have hsum : ∑ j, Examples.dotTerm β.1 j (β.2.1 (ipPcC α β j)) = 1 := by
    rw [sum_dotTerm_eq_dot]
    simpa [ipPC] using h
  have h13 : piCycle * tauPow 1 = swap 1 3 := by decide
  rwa [ipPcRho, dcPerm_sameCycle_inl_iff, ipPc_sameCycle_iff, hsum, h13]

theorem not_sameCycle_swap_zero_two : ¬ (swap (1 : Fin 4) 3).SameCycle 0 2 := by decide

theorem not_sameCycle_swap_one_zero : ¬ (swap (1 : Fin 4) 3).SameCycle 1 0 := by decide

theorem not_sameCycle_swap_one_two : ¬ (swap (1 : Fin 4) 3).SameCycle 1 2 := by decide

end MatchingGraph

/-! ### Eulerian and Hamiltonian graphs: a subdivided edge as padding -/

section Chain

variable {n r : ℕ}

/-- The right vertex `(0, (0, 0))`, whose arc is Bob's edge to the left vertex `b⁻¹ (0, (0, 0))`.
The padding vertices subdivide this edge. -/
def chainPt (hn : 0 < n) : IpPcVertex n r :=
  .inr (ipPcPt hn 0)

/-- The graph for the Eulerian and Hamiltonian properties: the matching graph with Bob's edge at
the right vertex `(0, (0, 0))` subdivided by `t` new vertices. -/
def chainSigma (hn : 0 < n) (t : ℕ) (α : IpPcAlice n r) (β : IpPcBob n r) :
    Perm (IpPcVertex n r ⊕ Fin t) :=
  insertChain (ipPcRho α β) (chainPt hn) t

theorem chainSigma_ne (hn : 0 < n) (t : ℕ) (α : IpPcAlice n r) (β : IpPcBob n r)
    (w : IpPcVertex n r ⊕ Fin t) :
    chainSigma hn t α β w ≠ w ∧ chainSigma hn t α β (chainSigma hn t α β w) ≠ w :=
  insertChain_ne (ipPcRho_ne α β) w

theorem isFullCycle_chainSigma_iff (hn : 0 < n) (t : ℕ) (α : IpPcAlice n r) (β : IpPcBob n r) :
    IsFullCycle (chainSigma hn t α β) ↔ (ipPC n r).value α β = false := by
  rw [chainSigma, isFullCycle_insertChain_iff, isFullCycle_ipPcRho_iff]

theorem card_chainVertex (n r t : ℕ) :
    Fintype.card (IpPcVertex n r ⊕ Fin t) = n * (64 * r + 40) + t := by
  rw [Fintype.card_sum, card_ipPcVertex, Fintype.card_fin]

/-- **The reduction for Eulerian and Hamiltonian graphs** (proof of Theorem 6.2; the padding is
that of footnote 16, a subdivided edge). Alice owns the arcs out of the left copy (her matching),
Bob the arcs out of the right copy (his matching) and the subdivided path. Every vertex has degree
`2`, so a property `Q` that holds for the graph of a fixed-point-free permutation exactly when the
permutation is a full cycle holds exactly when the answer is `0`. -/
def chainReduction (hn : 0 < n) {t N : ℕ} (e : IpPcVertex n r ⊕ Fin t ≃ Fin N)
    (Q : SimpleGraph (Fin N) → Prop)
    (hQ : ∀ (D : Fin N → Prop) (σ : Perm (Fin N)), (∀ u, D u) → (∀ u, σ u ≠ u) →
      (Q (arcGraph D σ) ↔ IsFullCycle σ)) :
    (ipPC n r).Reduction (GraphProp (Fin N) Q).compl :=
  arcGraphReduction (ipPC n r) Q e
    (fun w => ∃ i, w = .inl (.inl i)) (fun w => ¬ ∃ i, w = .inl (.inl i))
    (fun α => insertChainFun (dcFunA (ipPcA α)) (chainPt hn) t)
    (fun β => insertChainFun (dcFunB (ipPcB β)) (chainPt hn) t)
    (chainSigma hn t) (fun _ h h' => h' h)
    (by
      rintro α β _ ⟨i, rfl⟩
      have hne : (Sum.inl i : IpPcVertex n r) ≠ chainPt hn := Sum.inl_ne_inr
      rw [chainSigma, insertChain_inl_of_ne hne, insertChainFun_inl_of_ne _ hne,
        dcFunA_eq _ (ipPcB β)]
      rfl)
    (by
      intro α β w hw
      rw [chainSigma, insertChain_apply]
      refine insertChainFun_congr (D := fun v => ∃ j, v = .inr j) ?_ ⟨_, rfl⟩ w ?_
      · rintro v ⟨j, rfl⟩
        exact dcFunB_eq (ipPcA α) _ j
      · rintro (i | j) rfl
        · exact absurd ⟨i, rfl⟩ hw
        · exact ⟨j, rfl⟩)
    (fun α β w h => absurd h (chainSigma_ne hn t α β w).2)
    (fun α β _ => by
      refine (hQ _ _ (fun u => em _) fun u => ?_).trans ?_
      · obtain ⟨w, rfl⟩ := e.surjective u
        rw [permCongr_apply_apply]
        exact fun h => (chainSigma_ne hn t α β w).1 (e.injective h)
      · rw [isFullCycle_permCongr_iff, isFullCycle_chainSigma_iff])

end Chain

/-! ### The edges `e₁` and `e₂` -/

section Edges

variable {n r : ℕ}

/-- The left vertex `x₁ = (0, (0, 0))`; the edge `e₁` is the edge out of it in Alice's
matching. -/
def ePt1 (hn : 0 < n) : IpPcVertex n r :=
  .inl (ipPcPt hn 0)

/-- The left vertex `x₂ = (0, (0, 2))`; the edge `e₂` is the edge out of it in Alice's
matching. -/
def ePt2 (hn : 0 < n) : IpPcVertex n r :=
  .inl (ipPcPt hn 2)

theorem ePt2_ne_ePt1 (hn : 0 < n) : (ePt2 hn : IpPcVertex n r) ≠ ePt1 hn := by
  simp [ePt1, ePt2, ipPcPt]

end Edges

/-! ### Bipartite graphs: subdividing `e₁` and `e₂` -/

section Bipartite

variable {n r : ℕ}

/-- The matching graph with one new vertex on each of `e₁` and `e₂`. -/
abbrev BipVertex (n r : ℕ) : Type := (IpPcVertex n r ⊕ Fin 1) ⊕ Fin 1

/-- The permutation whose graph is the matching graph with `e₁` and `e₂` subdivided. -/
def bipSigma (hn : 0 < n) (α : IpPcAlice n r) (β : IpPcBob n r) : Perm (BipVertex n r) :=
  insertChain (insertChain (ipPcRho α β) (ePt1 hn) 1) (.inl (ePt2 hn)) 1

theorem bipSigma_ne (hn : 0 < n) (α : IpPcAlice n r) (β : IpPcBob n r) (v : BipVertex n r) :
    bipSigma hn α β v ≠ v ∧ bipSigma hn α β (bipSigma hn α β v) ≠ v :=
  insertChain_ne (insertChain_ne (ipPcRho_ne α β)) v

theorem isFullCycle_bipSigma_iff (hn : 0 < n) (α : IpPcAlice n r) (β : IpPcBob n r) :
    IsFullCycle (bipSigma hn α β) ↔ (ipPC n r).value α β = false := by
  rw [bipSigma, isFullCycle_insertChain_iff, isFullCycle_insertChain_iff, isFullCycle_ipPcRho_iff]

/-- With three cycles, `x₁` and `x₂` stay on different cycles after the subdivision. -/
theorem bipSigma_not_sameCycle (hn : 0 < n) {α : IpPcAlice n r} {β : IpPcBob n r}
    (h : (ipPC n r).value α β = true) :
    ¬ (bipSigma hn α β).SameCycle (.inl (.inl (ePt1 hn))) (.inl (.inl (ePt2 hn))) := by
  rw [bipSigma, insertChain_sameCycle_inl_iff, insertChain_sameCycle_inl_iff]
  exact ipPcRho_not_sameCycle hn h not_sameCycle_swap_zero_two

theorem card_bipVertex (n r : ℕ) : Fintype.card (BipVertex n r) = n * (64 * r + 40) + 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, length_ipPcLayers]
  ring

/-- The side of a vertex: `1` on the right copy of the matching graph, `0` on the left copy and on
the two new vertices. -/
def bipSide : BipVertex n r → ZMod 2
  | .inl (.inl (.inr _)) => 1
  | _ => 0

/-- The side changes along every arc except the ones out of `x₁` and `x₂`, which now go to the
new vertices on `e₁` and `e₂`. -/
theorem bipSide_step (hn : 0 < n) (α : IpPcAlice n r) (β : IpPcBob n r) (v : BipVertex n r)
    (hv1 : v ≠ .inl (.inl (ePt1 hn))) (hv2 : v ≠ .inl (.inl (ePt2 hn))) :
    bipSide (bipSigma hn α β v) ≠ bipSide v := by
  rcases v with ((i | j) | j0) | j0
  · have h1 : (Sum.inl i : IpPcVertex n r) ≠ ePt1 hn := fun h => hv1 (by rw [h])
    have h2 : (Sum.inl (Sum.inl i) : IpPcVertex n r ⊕ Fin 1) ≠ .inl (ePt2 hn) :=
      fun h => hv2 (by rw [h])
    rw [bipSigma, insertChain_inl_of_ne h2, insertChain_inl_of_ne h1]
    simp [bipSide, ipPcRho]
  · have h1 : (Sum.inr j : IpPcVertex n r) ≠ ePt1 hn := Sum.inr_ne_inl
    have h2 : (Sum.inl (Sum.inr j) : IpPcVertex n r ⊕ Fin 1) ≠ .inl (ePt2 hn) :=
      fun h => Sum.inr_ne_inl (Sum.inl_injective h)
    rw [bipSigma, insertChain_inl_of_ne h2, insertChain_inl_of_ne h1]
    simp [bipSide, ipPcRho]
  · have h2 : (Sum.inr j0 : IpPcVertex n r ⊕ Fin 1) ≠ .inl (ePt2 hn) := Sum.inr_ne_inl
    rw [bipSigma, insertChain_inl_of_ne h2, insertChain_inr_of_not_lt (by omega)]
    simp [bipSide, ipPcRho, ePt1]
  · rw [bipSigma, insertChain_inr_of_not_lt (by omega),
      insertChain_inl_of_ne (ePt2_ne_ePt1 hn)]
    simp [bipSide, ipPcRho, ePt2]

/-- The arc out of `x₁` goes to the new vertex on `e₁`, on the same side. -/
theorem bipSide_ePt1 (hn : 0 < n) (α : IpPcAlice n r) (β : IpPcBob n r) :
    bipSide (bipSigma hn α β (.inl (.inl (ePt1 hn)))) =
      bipSide (.inl (.inl (ePt1 hn)) : BipVertex n r) := by
  have h2 : (Sum.inl (ePt1 hn) : IpPcVertex n r ⊕ Fin 1) ≠ .inl (ePt2 hn) :=
    fun h => ePt2_ne_ePt1 hn (Sum.inl_injective h).symm
  rw [bipSigma, insertChain_inl_of_ne h2, insertChain_inl_self (by omega)]
  rfl

/-- Bob's vertices of the subdivided graph: the right copy of the matching graph. -/
def bipBob (v : BipVertex n r) : Prop :=
  ∃ j, v = .inl (.inl (.inr j))

/-- **The reduction for bipartiteness** (proof of Theorem 6.2): subdivide `e₁` and `e₂` (Alice's
edges at `x₁` and `x₂`), and pad with `t` isolated vertices. Alice owns the arcs out of the left
copy and the two new vertices, Bob the arcs out of the right copy. -/
def bipartiteReduction (hn : 0 < n) {t N : ℕ} (e : BipVertex n r ⊕ Fin t ≃ Fin N) :
    (ipPC n r).Reduction (GraphProp (Fin N) fun G => G.Colorable 2).compl :=
  arcGraphReduction (ipPC n r) _ e
    (fun w => ∃ v, w = .inl v ∧ ¬ bipBob v) (fun w => ∃ v, w = .inl v ∧ bipBob v)
    (fun α => Sum.map
      (insertChainFun (insertChainFun (dcFunA (ipPcA α)) (ePt1 hn) 1) (.inl (ePt2 hn)) 1) id)
    (fun β => Sum.map
      (insertChainFun (insertChainFun (dcFunB (ipPcB β)) (ePt1 hn) 1) (.inl (ePt2 hn)) 1) id)
    (fun α β => Perm.sumCongr (bipSigma hn α β) 1)
    (by
      rintro w ⟨v, rfl, hv⟩ ⟨v', hv', hb⟩
      exact hv (Sum.inl_injective hv' ▸ hb))
    (by
      rintro α β w ⟨v, rfl, hv⟩
      simp only [Perm.sumCongr_apply, Sum.map_inl]
      congr 1
      rw [bipSigma, insertChain_apply]
      refine insertChainFun_congr (D := fun u => ¬ ∃ j, u = .inl (.inr j)) (fun u hu => ?_)
        (by rintro ⟨j, hj⟩; simp [ePt2] at hj) v (by rintro u rfl ⟨j, rfl⟩; exact hv ⟨j, rfl⟩)
      rw [insertChain_apply]
      refine insertChainFun_congr (D := fun u => ∃ i, u = .inl i) ?_ ⟨_, rfl⟩ u ?_
      · rintro _ ⟨i, rfl⟩
        exact dcFunA_eq _ (ipPcB β) i
      · rintro (i | j) rfl
        · exact ⟨i, rfl⟩
        · exact absurd ⟨j, rfl⟩ hu)
    (by
      rintro α β w ⟨v, rfl, j, rfl⟩
      have h1 : (Sum.inr j : IpPcVertex n r) ≠ ePt1 hn := Sum.inr_ne_inl
      have h2 : (Sum.inl (Sum.inr j) : IpPcVertex n r ⊕ Fin 1) ≠ .inl (ePt2 hn) :=
        fun h => Sum.inr_ne_inl (Sum.inl_injective h)
      simp only [Perm.sumCongr_apply, Sum.map_inl]
      rw [insertChainFun_inl_of_ne _ h2, insertChainFun_inl_of_ne _ h1, bipSigma,
        insertChain_inl_of_ne h2, insertChain_inl_of_ne h1, dcFunB_eq (ipPcA α)]
      rfl)
    (by
      rintro α β (v | j) h
      · simp only [Perm.sumCongr_apply, Sum.map_inl] at h
        exact absurd (Sum.inl_injective h) (bipSigma_ne hn α β v).2
      · rfl)
    (fun α β _ => by
      rw [colorable_two_arcGraph_iff]
      constructor
      · rintro ⟨c, hc⟩
        by_contra hv
        have hv' : (ipPC n r).value α β = true := by simpa using hv
        have hc' : ∀ v, c (e (.inl (bipSigma hn α β v))) ≠ c (e (.inl v)) := by
          intro v
          have h := hc (e (.inl v))
            (by
              simp only [Equiv.symm_apply_apply]
              by_cases hb : bipBob v
              · exact Or.inr ⟨v, rfl, hb⟩
              · exact Or.inl ⟨v, rfl, hb⟩)
            (by
              rw [permCongr_apply_apply]
              intro h
              exact (bipSigma_ne hn α β v).1 (Sum.inl_injective (e.injective h)))
          rwa [permCongr_apply_apply] at h
        refine false_of_alternating (c := fun v => c (e (.inl v))) (fun v _ => hc' v)
          (Perm.SameCycle.refl _ _) (fun v hv hv1 => bipSide_step hn α β v hv1 fun hv2 => ?_)
          (bipSide_ePt1 hn α β)
        exact bipSigma_not_sameCycle hn hv' (hv2 ▸ hv)
      · intro hv
        obtain ⟨c0, hc0⟩ := ((isFullCycle_bipSigma_iff hn α β).2 hv).exists_alternating
          (by rw [card_bipVertex]; exact ⟨n * (32 * r + 20) + 1, by ring⟩)
        refine ⟨fun u => Sum.elim c0 (fun _ => 0) (e.symm u), fun u hu _ => ?_⟩
        obtain ⟨w, rfl⟩ := e.surjective u
        simp only [Equiv.symm_apply_apply] at hu
        obtain ⟨v, rfl⟩ : ∃ v, w = .inl v := by
          rcases hu with ⟨v, h, -⟩ | ⟨v, h, -⟩ <;> exact ⟨v, h⟩
        simp only [permCongr_apply_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl,
          Sum.elim_inl]
        exact hc0 v)

end Bipartite

/-! ### Cycle-free graphs: deleting `e₁` and `e₂` -/

section Acyclic

variable {n r : ℕ}

/-- **The reduction for cycle-freeness** (proof of Theorem 6.2): delete `e₁` and `e₂` (Alice's
edges at `x₁` and `x₂`), and pad with `t` isolated vertices. Alice owns the other arcs out of the
left copy, Bob the arcs out of the right copy. -/
def acyclicReduction (hn : 0 < n) {t N : ℕ} (e : IpPcVertex n r ⊕ Fin t ≃ Fin N) :
    (ipPC n r).Reduction (GraphProp (Fin N) fun G => G.IsAcyclic).compl :=
  arcGraphReduction (ipPC n r) _ e
    (fun w => ∃ i, w = .inl (.inl i) ∧ Sum.inl i ≠ ePt1 hn ∧ Sum.inl i ≠ ePt2 hn)
    (fun w => ∃ j, w = .inl (.inr j))
    (fun α => Sum.map (dcFunA (ipPcA α)) id) (fun β => Sum.map (dcFunB (ipPcB β)) id)
    (fun α β => Perm.sumCongr (ipPcRho α β) 1)
    (by
      rintro w ⟨i, rfl, -⟩ ⟨j, hj⟩
      exact Sum.inl_ne_inr (Sum.inl_injective hj))
    (by rintro α β w ⟨i, rfl, -⟩; rfl)
    (by rintro α β w ⟨j, rfl⟩; rfl)
    (by
      rintro α β (v | j) h
      · simp only [Perm.sumCongr_apply, Sum.map_inl] at h
        exact absurd (Sum.inl_injective h) (ipPcRho_ne α β v).2
      · rfl)
    (fun α β _ => by
      constructor
      · intro hac
        by_contra hv
        have hv' : (ipPC n r).value α β = true := by simpa using hv
        have hy : (Perm.sumCongr (ipPcRho α β) (1 : Perm (Fin t))) (.inl (.inl (ipPcPt hn 1))) =
            .inl (ipPcRho α β (.inl (ipPcPt hn 1))) := rfl
        refine not_isAcyclic_arcGraph (y := e (.inl (.inl (ipPcPt hn 1)))) ?_ ?_ ?_ hac
        · rw [permCongr_apply_apply, hy]
          intro h
          exact (ipPcRho_ne α β _).1 (Sum.inl_injective (e.injective h))
        · rw [permCongr_apply_apply, hy, permCongr_apply_apply]
          intro h
          exact (ipPcRho_ne α β _).2 (Sum.inl_injective (e.injective h))
        · intro u hu
          obtain ⟨w, rfl⟩ := e.surjective u
          rw [sameCycle_permCongr_iff] at hu
          obtain ⟨w0, rfl, hw0⟩ := sumCongr_one_sameCycle_inl hu
          simp only [Equiv.symm_apply_apply]
          rcases w0 with i | j
          · refine Or.inl ⟨i, rfl, fun h => ?_, fun h => ?_⟩
            · rw [h] at hw0
              exact ipPcRho_not_sameCycle hn hv' not_sameCycle_swap_one_zero hw0
            · rw [h] at hw0
              exact ipPcRho_not_sameCycle hn hv' not_sameCycle_swap_one_two hw0
          · exact Or.inr ⟨j, rfl⟩
      · intro hv
        obtain ⟨g, hg, hgi⟩ :=
          ((isFullCycle_ipPcRho_iff α β).2 hv).exists_index (card_ipPcVertex n r) (ePt1 hn)
        have hinj : Function.Injective (Sum.elim (fun v => Fin.castAdd t (g v))
            (Fin.natAdd (n * (64 * r + 40)))) := by
          refine Function.Injective.sumElim ((Fin.castAdd_injective _ _).comp hg)
            (Fin.natAdd_injective _ _) fun a b h => ?_
          have h' := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
          have := (g a).isLt
          omega
        refine isAcyclic_arcGraph_of_index (fun u => Sum.elim (fun v => Fin.castAdd t (g v))
          (Fin.natAdd (n * (64 * r + 40))) (e.symm u)) (hinj.comp e.symm.injective)
          fun u hu _ => ?_
        obtain ⟨w, rfl⟩ := e.surjective u
        simp only [Equiv.symm_apply_apply] at hu
        rw [permCongr_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rcases hu with ⟨i, rfl, h1, -⟩ | ⟨j, rfl⟩
        · simp [hgi _ h1]
        · simp [hgi _ (Sum.inr_ne_inl : (Sum.inr j : IpPcVertex n r) ≠ ePt1 hn)])

end Acyclic

/-! ### Theorem 6.2 -/

section Theorem62

/-- **Theorem 6.2 from Theorem 7.1**, for any property with local reductions from `IP∘PC_{n,r}`
to the complement of the property on `N ≥ n(64r + 42)` vertices: the asymptotic transfer
`lowerBound_transfer` with `k(r) = 64r + 42 ≤ 106 r`, `d = 1` and `e = 0`. -/
theorem graphPropRoundLowerBound_of_reduction {Q : ∀ N : ℕ, SimpleGraph (Fin N) → Prop}
    (hred : ∀ n r N : ℕ, 0 < n → n * (64 * r + 42) ≤ N →
      Nonempty ((ipPC n r).Reduction (GraphProp (Fin N) (Q N)).compl))
    (h : IpPcLowerBound) : GraphPropRoundLowerBound Q := by
  intro ε hε
  obtain ⟨a, b, ha, hb, N₀, hT⟩ := lowerBound_transfer
    (H := fun n r c => HasRoundPublicCoinProtocol (ipPC n r) r ε c)
    (G := fun N r c => HasRoundPublicCoinProtocol (GraphProp (Fin N) (Q N)) r ε c)
    (fun r => 64 * r + 42) (K := 106) (by norm_num) (d := 1) (e := 0) le_rfl
    (fun r _ => by omega)
    (fun r hr => by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      push_cast
      linarith)
    (fun N r c _ hn hG => by
      obtain ⟨red⟩ := hred (N / (64 * r + 42)) r N hn (Nat.div_mul_le_self N _)
      exact hG.compl.of_reduction red)
    (by
      obtain ⟨a, b, ha, hb, n₀, h'⟩ := h ε hε
      exact ⟨a, b, ha, hb, n₀, fun n hn r hr hrn c hc => by
        rw [pow_zero, div_one]
        exact h' n hn r hr hrn c hc⟩)
  refine ⟨a, b, ha, hb, N₀, fun N hN r hr hrN c hc => ?_⟩
  have := hT N hN r hr hrN c hc
  rwa [zero_add, pow_one] at this

theorem le_of_mul_le {n r N : ℕ} (hn : 0 < n) (hN : n * (64 * r + 42) ≤ N) :
    n * (64 * r + 40) + 2 ≤ N := by
  nlinarith

/-- The bipartite reduction exists for every `N ≥ n(64r + 42)`, odd or even: the padding is
`N − n(64r + 40) − 2` isolated vertices. -/
theorem nonempty_bipartiteReduction (n r N : ℕ) (hn : 0 < n) (hN : n * (64 * r + 42) ≤ N) :
    Nonempty ((ipPC n r).Reduction (GraphProp (Fin N) fun G => G.Colorable 2).compl) := by
  have h := le_of_mul_le hn hN
  exact ⟨bipartiteReduction hn (t := N - (n * (64 * r + 40) + 2)) (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sum, card_bipVertex, Fintype.card_fin]; omega))⟩

/-- The cycle-free reduction exists for every `N ≥ n(64r + 42)`: the padding is
`N − n(64r + 40)` isolated vertices. -/
theorem nonempty_acyclicReduction (n r N : ℕ) (hn : 0 < n) (hN : n * (64 * r + 42) ≤ N) :
    Nonempty ((ipPC n r).Reduction (GraphProp (Fin N) fun G => G.IsAcyclic).compl) := by
  have h := le_of_mul_le hn hN
  exact ⟨acyclicReduction hn (t := N - n * (64 * r + 40)) (Fintype.equivFinOfCardEq
    (by rw [card_chainVertex]; omega))⟩

/-- The Eulerian reduction exists for every `N ≥ n(64r + 42)`: the padding subdivides one of
Bob's edges by `N − n(64r + 40)` vertices. -/
theorem nonempty_eulerianReduction (n r N : ℕ) (hn : 0 < n) (hN : n * (64 * r + 42) ≤ N) :
    Nonempty ((ipPC n r).Reduction (GraphProp (Fin N) fun G => HasEulerianCircuit G).compl) := by
  have h := le_of_mul_le hn hN
  have h3 : 3 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin]; nlinarith
  exact ⟨chainReduction hn (t := N - n * (64 * r + 40)) (Fintype.equivFinOfCardEq
    (by rw [card_chainVertex]; omega)) _ fun D σ hD hfix =>
      (hasEulerianCircuit_iff _).trans (hasEulerianCircuit_arcGraph_iff hD hfix h3)⟩

/-- The Hamiltonian reduction exists for every `N ≥ n(64r + 42)`: the padding subdivides one of
Bob's edges by `N − n(64r + 40)` vertices. -/
theorem nonempty_hamiltonianReduction (n r N : ℕ) (hn : 0 < n) (hN : n * (64 * r + 42) ≤ N) :
    Nonempty ((ipPC n r).Reduction (GraphProp (Fin N) fun G => G.IsHamiltonian).compl) := by
  have h := le_of_mul_le hn hN
  have h3 : 3 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin]; nlinarith
  exact ⟨chainReduction hn (t := N - n * (64 * r + 40)) (Fintype.equivFinOfCardEq
    (by rw [card_chainVertex]; omega)) _ fun D σ hD _ => isHamiltonian_arcGraph_iff hD h3⟩

/-- **Theorem 6.2 for bipartiteness**, from Theorem 7.1: every `r`-round public-coin protocol
deciding whether `G ⊔ H` on `N` vertices is bipartite costs `Ω(N log N / r)`. -/
theorem bipartiteRoundLowerBound_of (h : IpPcLowerBound) :
    GraphPropRoundLowerBound (fun _ G => G.Colorable 2) :=
  graphPropRoundLowerBound_of_reduction nonempty_bipartiteReduction h

/-- **Theorem 6.2 for cycle-freeness**, from Theorem 7.1. -/
theorem acyclicRoundLowerBound_of (h : IpPcLowerBound) :
    GraphPropRoundLowerBound (fun _ G => G.IsAcyclic) :=
  graphPropRoundLowerBound_of_reduction nonempty_acyclicReduction h

/-- **Theorem 6.2 for Eulerian graphs**, from Theorem 7.1. -/
theorem eulerianRoundLowerBound_of (h : IpPcLowerBound) :
    GraphPropRoundLowerBound (fun _ G => HasEulerianCircuit G) :=
  graphPropRoundLowerBound_of_reduction nonempty_eulerianReduction h

/-- **Theorem 6.2 for Hamiltonian graphs**, from Theorem 7.1. -/
theorem hamiltonianRoundLowerBound_of (h : IpPcLowerBound) :
    GraphPropRoundLowerBound (fun _ G => G.IsHamiltonian) :=
  graphPropRoundLowerBound_of_reduction nonempty_hamiltonianReduction h

end Theorem62

end CommunicationComplexity.Rounds
