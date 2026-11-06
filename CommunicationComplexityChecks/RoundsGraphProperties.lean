import CommunicationComplexity

/-!
# Sanity checks for Theorem 6.2 (Section 6.2)

These examples test `Combinatorics/PermGraph.lean` and `Rounds/GraphProperties.lean`:

* graphs of small permutations, each on an odd number of vertices: the 5-cycle is Hamiltonian and
  Eulerian while a 3-cycle and a 4-cycle together are neither; a 4-cycle with an isolated vertex
  is bipartite while the 5-cycle is not, and neither is a 4-cycle with one subdivided edge (which
  is why subdivision is not used to pad for bipartiteness); a 5-cycle with one arc removed is
  acyclic while a 3-cycle with two isolated vertices is not;
* the double cover of two matchings, and the shared edges that appear when `b⁻¹ a` has a fixed
  point;
* the matching graph of Section 6.1 for `n = r = 1` (`104` vertices): the cycle structure of
  Lemma 6.5 for both answers, the fixed edges `e₁, e₂`, and the subdivided graph for
  bipartiteness (the last ones by `decide +kernel`, which lets the kernel check the computation);
* the four reductions for an odd number of vertices, `N = 107`, and for `N = 106`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Rounds
  CommunicationComplexity.GraphConnectivity Equiv SimpleGraph

/-! ### Graphs of small permutations -/

/-- The 5-cycle is Hamiltonian. -/
example : (arcGraph (fun _ => True) (finRotate 5)).IsHamiltonian :=
  (isHamiltonian_arcGraph_iff (fun _ => trivial) (by simp)).2 (isFullCycle_finRotate 5)

/-- The 5-cycle has an Eulerian circuit. -/
example : HasEulerianCircuit (arcGraph (fun _ => True) (finRotate 5)) :=
  (hasEulerianCircuit_arcGraph_iff (fun _ => trivial) (by decide) (by simp)).2
    (isFullCycle_finRotate 5)

/-- A 3-cycle and a 4-cycle (`7` vertices) are neither Hamiltonian nor Eulerian. -/
example : ¬ (arcGraph (fun _ => True) (Perm.sumCongr (finRotate 3) (finRotate 4))).IsHamiltonian ∧
    ¬ HasEulerianCircuit
      (arcGraph (fun _ => True) (Perm.sumCongr (finRotate 3) (finRotate 4))) := by
  have h : ¬ IsFullCycle (Perm.sumCongr (finRotate 3) (finRotate 4)) := by decide
  exact ⟨fun h' => h ((isHamiltonian_arcGraph_iff (fun _ => trivial) (by simp)).1 h'),
    fun h' => h ((hasEulerianCircuit_arcGraph_iff (fun _ => trivial) (by decide) (by simp)).1 h')⟩

/-- Padding for the Eulerian and Hamiltonian properties: a 4-cycle with one subdivided edge is a
5-cycle, still Hamiltonian. -/
example : (arcGraph (fun _ => True) (insertChain (finRotate 4) 0 1)).IsHamiltonian :=
  (isHamiltonian_arcGraph_iff (fun _ => trivial) (by simp)).2
    (isFullCycle_insertChain_iff.2 (isFullCycle_finRotate 4))

/-- Padding for bipartiteness: a 4-cycle with an isolated vertex (`5` vertices) is bipartite. -/
example :
    (arcGraph (fun _ => True) (Perm.sumCongr (finRotate 4) (1 : Perm (Fin 1)))).Colorable 2 := by
  rw [colorable_two_arcGraph_iff]
  exact ⟨Sum.elim (fun i => ((i : ℕ) : ZMod 2)) fun _ => 0, by decide⟩

/-- The 5-cycle is not bipartite. -/
example : ¬ (arcGraph (fun _ => True) (finRotate 5)).Colorable 2 := by
  rw [colorable_two_arcGraph_iff]
  decide

/-- The 5-cycle is not bipartite, by the parity obstruction: `s = (0, 0, 1, 0, 1)` changes along
every step except `0 → 1`. -/
example : ¬ (arcGraph (fun _ => True) (finRotate 5)).Colorable 2 := by
  rw [colorable_two_arcGraph_iff]
  rintro ⟨c, hc⟩
  exact false_of_alternating (y := 0) (z := 0) (s := ![0, 0, 1, 0, 1])
    (fun v _ => hc v trivial (by revert v; decide)) (Perm.SameCycle.refl _ _)
    (fun v _ hv => by revert v; decide) (by decide)

/-- Subdividing one edge of a 4-cycle makes it odd: subdivision cannot pad for bipartiteness. -/
example : ¬ (arcGraph (fun _ => True) (insertChain (finRotate 4) 0 1)).Colorable 2 := by
  rw [colorable_two_arcGraph_iff]
  decide

/-- A 5-cycle with the arc out of `4` removed is a path, hence acyclic. -/
example : (arcGraph (fun u => u ≠ 4) (finRotate 5)).IsAcyclic :=
  isAcyclic_arcGraph_of_index id Function.injective_id (by decide)

/-- A 3-cycle with two isolated vertices (`5` vertices) is not acyclic. -/
example : ¬ (arcGraph (fun _ => True) (Perm.sumCongr (finRotate 3) (1 : Perm (Fin 2)))).IsAcyclic :=
  not_isAcyclic_arcGraph (y := .inl 0) (by decide) (by decide) fun _ _ => trivial

/-! ### The double cover -/

/-- `b⁻¹ a = (0 1 2)` is a full cycle, and so is the double cover on `6` points. -/
example : IsFullCycle (dcPerm (finRotate 3) 1) := by decide

/-- If `b⁻¹ a = 1`, the matchings coincide: every orbit of the double cover has size `2`, and
the union of the matchings has shared edges. `dcPerm_ne` excludes this. -/
example : dcPerm (1 : Perm (Fin 2)) 1 (dcPerm 1 1 (.inl 0)) = .inl 0 := by decide

/-! ### The matching graph of Section 6.1 for `n = r = 1` -/

/-- `A_1 = B_1 = 1`. -/
def gpAlice : IpPcAlice 1 1 := fun _ => (1, 1)

/-- `X = Y = 1`: the answer is `1`. -/
def gpBobOne : IpPcBob 1 1 := (![true], ![true], Fin.elim0)

/-- `X = 1`, `Y = 0`: the answer is `0`. -/
def gpBobZero : IpPcBob 1 1 := (![true], ![false], Fin.elim0)

example : (ipPC 1 1).value gpAlice gpBobOne = true := by decide
example : (ipPC 1 1).value gpAlice gpBobZero = false := by decide

example : Fintype.card (IpPcVertex 1 1) = 104 := by rw [card_ipPcVertex]

/-- Answer `0`: the graph is a single cycle. -/
example : IsFullCycle (ipPcRho gpAlice gpBobZero) :=
  (isFullCycle_ipPcRho_iff _ _).2 (by decide)

/-- Answer `0`: `x₁` and `x₂` are on the one cycle (checked by computation). -/
example : (ipPcRho gpAlice gpBobZero).SameCycle (.inl (ipPcPt Nat.one_pos 0))
    (.inl (ipPcPt Nat.one_pos 2)) := by
  decide +kernel

/-- Answer `1`: the graph is not a single cycle (checked by computation). -/
example : ¬ IsFullCycle (ipPcRho gpAlice gpBobOne) := by decide +kernel

set_option synthInstance.maxSize 1024 in
/-- Answer `1`: `x₁ = (0, (0, 0))`, `x₂ = (0, (0, 2))` and `(0, (0, 1))` are on three different
cycles, and `(0, (0, 1))`, `(0, (0, 3))` on one (the cycle `{1, 3}` of `π τ`). The decision
procedure for the conjunction is a large instance term, hence the larger `synthInstance.maxSize`. -/
example : ¬ (ipPcRho gpAlice gpBobOne).SameCycle (.inl (ipPcPt Nat.one_pos 0))
      (.inl (ipPcPt Nat.one_pos 2)) ∧
    ¬ (ipPcRho gpAlice gpBobOne).SameCycle (.inl (ipPcPt Nat.one_pos 1))
      (.inl (ipPcPt Nat.one_pos 0)) ∧
    ¬ (ipPcRho gpAlice gpBobOne).SameCycle (.inl (ipPcPt Nat.one_pos 1))
      (.inl (ipPcPt Nat.one_pos 2)) ∧
    (ipPcRho gpAlice gpBobOne).SameCycle (.inl (ipPcPt Nat.one_pos 1))
      (.inl (ipPcPt Nat.one_pos 3)) := by
  decide +kernel

/-- The edges `e₁` and `e₂` are fixed: layer `0` is Bob's product layer, so Alice's matching is the
identity there, for every input. -/
example (n r : ℕ) (hn : 0 < n) (α : IpPcAlice n r) (k : Fin 4) :
    ipPcA α (ipPcPt (r := r) hn k) = ipPcPt hn k :=
  rfl

set_option synthInstance.maxSize 1024 in
/-- Answer `1`: after subdividing `e₁` and `e₂`, `x₁` and `x₂` are still on different cycles. -/
example : ¬ (bipSigma Nat.one_pos gpAlice gpBobOne).SameCycle (.inl (.inl (ePt1 Nat.one_pos)))
    (.inl (.inl (ePt2 Nat.one_pos))) := by
  decide +kernel

/-! ### The four reductions for odd and even `N` -/

example : Nonempty ((ipPC 1 1).Reduction (GraphProp (Fin 107) fun G => G.Colorable 2).compl) :=
  nonempty_bipartiteReduction 1 1 107 Nat.one_pos (by norm_num)

example : Nonempty ((ipPC 1 1).Reduction (GraphProp (Fin 107) fun G => G.IsAcyclic).compl) :=
  nonempty_acyclicReduction 1 1 107 Nat.one_pos (by norm_num)

example : Nonempty ((ipPC 1 1).Reduction
    (GraphProp (Fin 107) fun G => HasEulerianCircuit G).compl) :=
  nonempty_eulerianReduction 1 1 107 Nat.one_pos (by norm_num)

example : Nonempty ((ipPC 1 1).Reduction (GraphProp (Fin 107) fun G => G.IsHamiltonian).compl) :=
  nonempty_hamiltonianReduction 1 1 107 Nat.one_pos (by norm_num)

example : Nonempty ((ipPC 1 1).Reduction (GraphProp (Fin 106) fun G => G.Colorable 2).compl) :=
  nonempty_bipartiteReduction 1 1 106 Nat.one_pos (by norm_num)

example : Nonempty ((ipPC 1 1).Reduction (GraphProp (Fin 106) fun G => G.IsHamiltonian).compl) :=
  nonempty_hamiltonianReduction 1 1 106 Nat.one_pos (by norm_num)

/-- Round protocols for bipartiteness on `107` vertices give round protocols for `IP∘PC_{1,1}`
with the same rounds, cost and error. -/
example {ε : ℝ} {c : ℕ}
    (h : HasRoundPublicCoinProtocol (GraphProp (Fin 107) fun G => G.Colorable 2) 1 ε c) :
    HasRoundPublicCoinProtocol (ipPC 1 1) 1 ε c := by
  obtain ⟨red⟩ := nonempty_bipartiteReduction 1 1 107 Nat.one_pos (by norm_num)
  exact h.compl.of_reduction red

end CommunicationComplexityChecks
