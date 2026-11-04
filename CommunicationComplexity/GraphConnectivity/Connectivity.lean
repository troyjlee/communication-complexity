import CommunicationComplexity.GraphConnectivity.MatchingGraph
import CommunicationComplexity.GraphConnectivity.UpperBound

/-!
# Graph connectivity: Theorem 1.1

`Conn V` is the paper's model (Zhang, Section 1). Alice and Bob hold simple graphs `G, H` on the
vertex set `V`. The promise is that their edge sets are disjoint, and the answer is whether
`G ⊔ H` is connected. This file proves **Theorem 1.1**: `N₁(Conn (Fin N)) = Θ(N log N)`.

* **Port gadget** (paper footnote 2). In `BConn n` the two matchings may share edges, so it is
  not directly an instance of the disjoint-ownership model. The gadget gives each of the `2n`
  vertices an Alice port and a Bob port, joined by a fixed edge owned by Alice. Alice's matching
  joins Alice ports and Bob's matching joins Bob ports. The two edge sets are disjoint
  (`disjoint_portGraph`), and the union is connected iff `b⁻¹ a` is a full cycle
  (`portGraph_connected_iff`). This gives a local reduction from `BConn n` to connectivity on
  `4n` vertices.
* **Padding** (`padReduction`). Extra vertices are attached as leaves to vertex `0`, with the
  edges owned by Alice. Connectivity is unchanged, so connectivity on `M` vertices reduces to
  connectivity on any `N ≥ M` vertices.
* **Upper bound** (`conn_hasProtocol`). Alice sends, for every vertex, the least vertex of its
  component in her graph, using `N ⌈log₂ N⌉` bits. That determines her reachability relation,
  which is all Bob needs (`connected_sup_congr`), and Bob announces the answer.

The statements are `conn_lowerBound`, `conn_upperBound` and `conn_certComplexity_isTheta`.
The lower bound also has explicit forms. `conn_lowerBound_explicit` is a non-asymptotic
inequality for every `N ≥ 4`. `conn_lowerBound_threshold` gives `(1/80) N log₂ N ≤ k` for every
`N ≥ 2^162`.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv Real Filter SimpleGraph

/-! ### The problem -/

open Classical in
/-- Connectivity with disjoint edge ownership on the vertex set `V`. -/
noncomputable def Conn (V : Type*) : Problem (SimpleGraph V) (SimpleGraph V) where
  domain := {p | Disjoint p.1 p.2}
  value G H := decide (G ⊔ H).Connected

theorem conn_value_eq_true_iff {V : Type*} (G H : SimpleGraph V) :
    (Conn V).value G H = true ↔ (G ⊔ H).Connected := by
  classical
  simp [Conn]

theorem conn_value_eq_iff {V W : Type*} {G H : SimpleGraph V} {G' H' : SimpleGraph W} :
    (Conn W).value G' H' = (Conn V).value G H ↔ ((G' ⊔ H').Connected ↔ (G ⊔ H).Connected) := by
  rw [Bool.eq_iff_iff, conn_value_eq_true_iff, conn_value_eq_true_iff]

/-- Connectivity of `G ⊔ H` depends on `G` only through its reachability relation. -/
theorem connected_sup_congr {V : Type*} {G G' H : SimpleGraph V}
    (h : ∀ u v, G.Reachable u v → G'.Reachable u v) (hc : (G ⊔ H).Connected) :
    (G' ⊔ H).Connected :=
  connected_of_surjective id Function.surjective_id (fun u v huv => by
    rcases (sup_adj _ _ _ _).1 huv with hG | hH
    · exact (h _ _ hG.reachable).mono le_sup_left
    · exact ((sup_adj _ _ _ _).2 (Or.inr hH)).reachable) hc

/-! ### Relabeling the vertices -/

theorem connected_comap_equiv {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    (G.comap e.symm).Connected ↔ G.Connected :=
  ⟨connected_of_surjective e.symm e.symm.surjective fun u v huv =>
      (SimpleGraph.comap_adj.1 huv).reachable,
    connected_of_surjective e e.surjective fun u v huv => by
      exact (show (G.comap e.symm).Adj (e u) (e v) by simpa using huv).reachable⟩

/-- Relabeling the vertex set along an equivalence is a local reduction. -/
def Conn.relabel {V W : Type*} (e : V ≃ W) : (Conn V).Reduction (Conn W) where
  mapA G := G.comap e.symm
  mapB H := H.comap e.symm
  valid G H h := by
    show Disjoint (G.comap e.symm) (H.comap e.symm)
    rw [disjoint_left]
    intro x y hx hy
    exact disjoint_left.1 h _ _ (by simpa using hx) (by simpa using hy)
  value_eq G H _ := by
    rw [conn_value_eq_iff]
    have : G.comap e.symm ⊔ H.comap e.symm = (G ⊔ H).comap e.symm := by
      ext
      simp
    rw [this, connected_comap_equiv]

/-! ### The port gadget -/

variable {n : ℕ}

/-- Vertices of the gadget: a vertex of `Fin n ⊕ Fin n` with a port (`false` for Alice, `true`
for Bob). There are `4n` of them. -/
abbrev PortVertex (n : ℕ) := (Fin n ⊕ Fin n) × Bool

/-- Alice's gadget graph. It has the fixed edges joining each vertex's two ports and her matching
`{(i, false), (a i, false)}` between Alice ports. -/
def portGraphA (a : Perm (Fin n)) : SimpleGraph (PortVertex n) :=
  fromRel fun u v => (u.1 = v.1 ∧ u.2 = false ∧ v.2 = true) ∨
    (u.2 = false ∧ v.2 = false ∧ ∃ i, u.1 = Sum.inl i ∧ v.1 = Sum.inr (a i))

/-- Bob's gadget graph: his matching `{(i, true), (b i, true)}` between Bob ports. -/
def portGraphB (b : Perm (Fin n)) : SimpleGraph (PortVertex n) :=
  fromRel fun u v => u.2 = true ∧ v.2 = true ∧ ∃ i, u.1 = Sum.inl i ∧ v.1 = Sum.inr (b i)

/-- Alice's and Bob's gadget graphs have disjoint edge sets. -/
theorem disjoint_portGraph (a b : Perm (Fin n)) : Disjoint (portGraphA a) (portGraphB b) := by
  rw [disjoint_left]
  rintro u v ⟨-, hA⟩ ⟨-, hB⟩
  rcases hB with ⟨hu, hv, -⟩ | ⟨hv, hu, -⟩ <;>
    rcases hA with (⟨-, h1, h2⟩ | ⟨h1, h2, -⟩) | (⟨-, h1, h2⟩ | ⟨h1, h2, -⟩) <;> simp_all

/-- The left index of a gadget vertex. Left `i` (either port) is `i`. Right `j` is `a⁻¹ j` on
Alice's port and `b⁻¹ j` on Bob's port. -/
def portIndex (a b : Perm (Fin n)) : PortVertex n → Fin n
  | (Sum.inl i, _) => i
  | (Sum.inr j, false) => a⁻¹ j
  | (Sum.inr j, true) => b⁻¹ j

/-- **The gadget is connected iff `b⁻¹ * a` is a full cycle** (for `n ≥ 1`). -/
theorem portGraph_connected_iff (hn : 1 ≤ n) (a b : Perm (Fin n)) :
    (portGraphA a ⊔ portGraphB b).Connected ↔ IsFullCycle (b⁻¹ * a) := by
  set c := b⁻¹ * a with hc
  have adjA : ∀ u v, u ≠ v → ((u.1 = v.1 ∧ u.2 = false ∧ v.2 = true) ∨
      (u.2 = false ∧ v.2 = false ∧ ∃ i, u.1 = Sum.inl i ∧ v.1 = Sum.inr (a i))) →
      (portGraphA a ⊔ portGraphB b).Adj u v := fun u v hne h =>
    (sup_adj _ _ _ _).2 (Or.inl ⟨hne, Or.inl h⟩)
  have adjB : ∀ u v, u ≠ v →
      (u.2 = true ∧ v.2 = true ∧ ∃ i, u.1 = Sum.inl i ∧ v.1 = Sum.inr (b i)) →
      (portGraphA a ⊔ portGraphB b).Adj u v := fun u v hne h =>
    (sup_adj _ _ _ _).2 (Or.inr ⟨hne, Or.inl h⟩)
  constructor
  · intro h
    -- Every edge stays inside one orbit of `c`.
    have edgeA : ∀ u v, ((u.1 = v.1 ∧ u.2 = false ∧ v.2 = true) ∨
        (u.2 = false ∧ v.2 = false ∧ ∃ i, u.1 = Sum.inl i ∧ v.1 = Sum.inr (a i))) →
        c.SameCycle (portIndex a b u) (portIndex a b v) := by
      rintro ⟨x, p⟩ ⟨y, q⟩ (⟨hxy, hp, hq⟩ | ⟨hp, hq, i, hx, hy⟩)
      · simp only at hxy hp hq
        subst hxy hp hq
        rcases x with i | j
        · exact Perm.SameCycle.refl _ _
        · exact ⟨1, by simp [portIndex, hc]⟩
      · simp only at hp hq hx hy
        subst hp hq hx hy
        have e : a⁻¹ (a i) = i := by simp
        simp only [portIndex, e]
        exact Perm.SameCycle.refl _ _
    have edgeB : ∀ u v,
        (u.2 = true ∧ v.2 = true ∧ ∃ i, u.1 = Sum.inl i ∧ v.1 = Sum.inr (b i)) →
        c.SameCycle (portIndex a b u) (portIndex a b v) := by
      rintro ⟨x, p⟩ ⟨y, q⟩ ⟨hp, hq, i, hx, hy⟩
      simp only at hp hq hx hy
      subst hp hq hx hy
      have e : b⁻¹ (b i) = i := by simp
      simp only [portIndex, e]
      exact Perm.SameCycle.refl _ _
    have hreach : ∀ u v, (portGraphA a ⊔ portGraphB b).Reachable u v →
        c.SameCycle (portIndex a b u) (portIndex a b v) := fun u v huv =>
      rel_of_reachable (r := c.SameCycle) (fun _ => Perm.SameCycle.refl _ _)
        (fun _ _ _ h₁ h₂ => h₁.trans h₂) (portIndex a b) (fun u v huv => by
          rcases (sup_adj _ _ _ _).1 huv with ⟨-, hA | hA⟩ | ⟨-, hB | hB⟩
          · exact edgeA u v hA
          · exact (edgeA v u hA).symm
          · exact edgeB u v hB
          · exact (edgeB v u hB).symm) huv
    rw [isFullCycle_iff_forall_sameCycle]
    intro i j
    exact hreach (Sum.inl i, false) (Sum.inl j, false) (h.preconnected _ _)
  · intro h
    rw [isFullCycle_iff_forall_sameCycle] at h
    -- One turn of the cycle: `(i, A) → (a i, A) → (a i, B) → (b⁻¹ (a i), B) → (c i, A)`.
    have step : ∀ x : Fin n, (portGraphA a ⊔ portGraphB b).Reachable
        (Sum.inl x, false) (Sum.inl (c x), false) := by
      intro x
      have e1 := adjA (Sum.inl x, false) (Sum.inr (a x), false) (by simp)
        (Or.inr ⟨rfl, rfl, x, rfl, rfl⟩)
      have e2 := adjA (Sum.inr (a x), false) (Sum.inr (a x), true) (by simp)
        (Or.inl ⟨rfl, rfl, rfl⟩)
      have e3 := adjB (Sum.inl (b⁻¹ (a x)), true) (Sum.inr (a x), true) (by simp)
        ⟨rfl, rfl, b⁻¹ (a x), rfl, by simp⟩
      have e4 := adjA (Sum.inl (c x), false) (Sum.inl (c x), true) (by simp)
        (Or.inl ⟨rfl, rfl, rfl⟩)
      have hcx : c x = b⁻¹ (a x) := rfl
      rw [hcx] at e4 ⊢
      exact e1.reachable.trans (e2.reachable.trans (e3.symm.reachable.trans e4.symm.reachable))
    have hleft : ∀ i j : Fin n, (portGraphA a ⊔ portGraphB b).Reachable
        (Sum.inl i, false) (Sum.inl j, false) := by
      intro i j
      obtain ⟨k, rfl⟩ := (h i j).exists_nat_pow_eq
      induction k with
      | zero => simp
      | succ k ih =>
        refine ih.trans ?_
        rw [pow_succ', Perm.mul_apply]
        exact step _
    rw [connected_iff_exists_forall_reachable]
    refine ⟨(Sum.inl ⟨0, hn⟩, false), fun w => ?_⟩
    obtain ⟨x, p⟩ := w
    rcases x with j | j <;> cases p
    · exact hleft _ _
    · exact (hleft _ j).trans (adjA (Sum.inl j, false) (Sum.inl j, true) (by simp)
        (Or.inl ⟨rfl, rfl, rfl⟩)).reachable
    · have e : a (a⁻¹ j) = j := by simp
      have hadj := adjA (Sum.inl (a⁻¹ j), false) (Sum.inr j, false) (by simp)
        (Or.inr ⟨rfl, rfl, a⁻¹ j, rfl, by rw [e]⟩)
      exact (hleft _ _).trans hadj.reachable
    · have e : a (a⁻¹ j) = j := by simp
      have hadj := adjA (Sum.inl (a⁻¹ j), false) (Sum.inr j, false) (by simp)
        (Or.inr ⟨rfl, rfl, a⁻¹ j, rfl, by rw [e]⟩)
      have hfix := adjA (Sum.inr j, false) (Sum.inr j, true) (by simp) (Or.inl ⟨rfl, rfl, rfl⟩)
      exact (hleft _ _).trans (hadj.reachable.trans hfix.reachable)

/-- The local reduction from `BConn n` to connectivity on the gadget, for `n ≥ 1`. -/
def bconnToPort (hn : 1 ≤ n) : (BConn n).Reduction (Conn (PortVertex n)) where
  mapA := portGraphA
  mapB := portGraphB
  valid a b _ := disjoint_portGraph a b
  value_eq a b _ := by
    rw [Bool.eq_iff_iff, conn_value_eq_true_iff, bconn_value_eq_true_iff]
    exact portGraph_connected_iff hn a b

/-! ### Padding -/

section Padding

variable {M N : ℕ}

/-- The leaf edges joining vertex `0` to every vertex `≥ M`. -/
def padLeaves (M N : ℕ) : SimpleGraph (Fin N) :=
  fromRel fun u v => (u : ℕ) = 0 ∧ M ≤ (v : ℕ)

/-- The projection `Fin N → Fin M` that sends every extra vertex to `0`. -/
def padProj (hM : 0 < M) (v : Fin N) : Fin M :=
  if h : (v : ℕ) < M then ⟨v, h⟩ else ⟨0, hM⟩

theorem padProj_castLE (hM : 0 < M) (hMN : M ≤ N) (x : Fin M) :
    padProj hM (Fin.castLE hMN x) = x := by
  simp [padProj, x.isLt]

theorem padProj_surjective (hM : 0 < M) (hMN : M ≤ N) :
    Function.Surjective (padProj (N := N) hM) :=
  fun x => ⟨Fin.castLE hMN x, padProj_castLE hM hMN x⟩

/-- **Padding preserves connectivity.** Mapping `G ⊔ H` into `Fin N` and attaching the extra
vertices as leaves of `0` gives a connected graph iff `G ⊔ H` is connected. -/
theorem pad_connected_iff (hM : 0 < M) (hMN : M ≤ N) (G H : SimpleGraph (Fin M)) :
    (G.map (Fin.castLEEmb hMN) ⊔ padLeaves M N ⊔ H.map (Fin.castLEEmb hMN)).Connected ↔
      (G ⊔ H).Connected := by
  set f := Fin.castLEEmb hMN with hf
  constructor
  · refine connected_of_surjective (padProj hM) (padProj_surjective hM hMN) fun u v huv => ?_
    rcases (sup_adj _ _ _ _).1 huv with huv | huv
    · rcases (sup_adj _ _ _ _).1 huv with huv | huv
      · obtain ⟨x, y, hxy, rfl, rfl⟩ := (map_adj _ _ _ _).1 huv
        simp only [hf, Fin.coe_castLEEmb, padProj_castLE]
        exact ((sup_adj _ _ _ _).2 (Or.inl hxy)).reachable
      · obtain ⟨-, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := huv
        · have h1 : padProj hM u = ⟨0, hM⟩ := by simp [padProj, hu, hM]
          have h2 : padProj hM v = ⟨0, hM⟩ := by simp [padProj, not_lt.2 hv]
          rw [h1, h2]
        · have h1 : padProj hM u = ⟨0, hM⟩ := by simp [padProj, not_lt.2 hu]
          have h2 : padProj hM v = ⟨0, hM⟩ := by simp [padProj, hv, hM]
          rw [h1, h2]
    · obtain ⟨x, y, hxy, rfl, rfl⟩ := (map_adj _ _ _ _).1 huv
      simp only [hf, Fin.coe_castLEEmb, padProj_castLE]
      exact ((sup_adj _ _ _ _).2 (Or.inr hxy)).reachable
  · intro hGH
    have hlift : ∀ x y, (G ⊔ H).Reachable x y →
        (G.map f ⊔ padLeaves M N ⊔ H.map f).Reachable (f x) (f y) := fun x y =>
      reachable_of_reachable f fun u v huv => by
        rcases (sup_adj _ _ _ _).1 huv with h | h
        · exact ((sup_adj _ _ _ _).2 (Or.inl ((sup_adj _ _ _ _).2
            (Or.inl ((map_adj _ _ _ _).2 ⟨u, v, h, rfl, rfl⟩))))).reachable
        · exact ((sup_adj _ _ _ _).2 (Or.inr ((map_adj _ _ _ _).2 ⟨u, v, h, rfl, rfl⟩))).reachable
    rw [connected_iff_exists_forall_reachable]
    refine ⟨f ⟨0, hM⟩, fun w => ?_⟩
    by_cases hw : (w : ℕ) < M
    · have hw' : w = f ⟨w, hw⟩ := by simp [hf]
      rw [hw']
      exact hlift _ _ (hGH.preconnected _ _)
    · have hne : f ⟨0, hM⟩ ≠ w := fun h => hw (by rw [← h]; simp [hf, hM])
      have hr : ((f ⟨0, hM⟩ : Fin N) : ℕ) = 0 ∧ M ≤ (w : ℕ) := ⟨by simp [hf], by omega⟩
      have hleaf : (G.map f ⊔ padLeaves M N ⊔ H.map f).Adj (f ⟨0, hM⟩) w :=
        (sup_adj _ _ _ _).2 (Or.inl ((sup_adj _ _ _ _).2 (Or.inr ⟨hne, Or.inl hr⟩)))
      exact hleaf.reachable

/-- Padding is a local reduction from connectivity on `M ≥ 1` vertices to connectivity on
`N ≥ M` vertices. The leaf edges go to Alice. -/
def padReduction (hM : 0 < M) (hMN : M ≤ N) : (Conn (Fin M)).Reduction (Conn (Fin N)) where
  mapA G := G.map (Fin.castLEEmb hMN) ⊔ padLeaves M N
  mapB H := H.map (Fin.castLEEmb hMN)
  valid G H h := by
    show Disjoint (G.map (Fin.castLEEmb hMN) ⊔ padLeaves M N) (H.map (Fin.castLEEmb hMN))
    rw [disjoint_left]
    intro u v huv hH
    obtain ⟨x', y', hxy', rfl, rfl⟩ := (map_adj _ _ _ _).1 hH
    rcases (sup_adj _ _ _ _).1 huv with hG | hL
    · obtain ⟨x, y, hxy, hx, hy⟩ := (map_adj _ _ _ _).1 hG
      have hx' : x = x' := (Fin.castLEEmb hMN).injective hx
      have hy' : y = y' := (Fin.castLEEmb hMN).injective hy
      subst hx' hy'
      exact disjoint_left.1 h _ _ hxy hxy'
    · have hx := x'.isLt
      have hy := y'.isLt
      obtain ⟨-, ⟨-, hv⟩ | ⟨-, hu⟩⟩ := hL
      · simp at hv
        omega
      · simp at hu
        omega
  value_eq G H _ := by
    rw [conn_value_eq_iff]
    exact pad_connected_iff hM hMN G H

end Padding

/-! ### The upper bound: Alice sends component labels -/

open Classical in
/-- The least vertex reachable from `v` in `G`, which labels the component of `v`. -/
noncomputable def componentLabel {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) : Fin N :=
  (Finset.univ.filter fun w => G.Reachable v w).min'
    ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩⟩

theorem reachable_componentLabel {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) :
    G.Reachable v (componentLabel G v) := by
  classical
  unfold componentLabel
  exact (Finset.mem_filter.1 (Finset.min'_mem _ _)).2

theorem componentLabel_eq_iff {N : ℕ} {G : SimpleGraph (Fin N)} {u v : Fin N} :
    componentLabel G u = componentLabel G v ↔ G.Reachable u v := by
  classical
  constructor
  · intro h
    have hu := reachable_componentLabel G u
    have hv := reachable_componentLabel G v
    rw [h] at hu
    exact hu.trans hv.symm
  · intro h
    unfold componentLabel
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hw => h.symm.trans hw, fun hw => h.trans hw⟩

/-- **Alice sends her component labels**: `D(Conn (Fin N)) ≤ N ⌈log₂ N⌉ + 1`. -/
theorem conn_hasProtocol (N : ℕ) : HasProtocol (Conn (Fin N)) (N * Nat.clog 2 N + 1) := by
  classical
  have hcard : Fintype.card (Fin N → Fin N) ≤ Fintype.card (Fin (N * Nat.clog 2 N) → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    calc N ^ N ≤ (2 ^ Nat.clog 2 N) ^ N :=
          Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two N) N
      _ = 2 ^ (N * Nat.clog 2 N) := by rw [← pow_mul, mul_comm]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine hasProtocol_of_factor _ (fun G => componentLabel G) e fun G G' H hφ _ _ => ?_
  have hφ' : componentLabel G = componentLabel G' := hφ
  have hreach : ∀ u v, G.Reachable u v ↔ G'.Reachable u v := fun u v => by
    rw [← componentLabel_eq_iff, ← componentLabel_eq_iff, hφ']
  rw [conn_value_eq_iff]
  exact ⟨connected_sup_congr fun u v => (hreach u v).1,
    connected_sup_congr fun u v => (hreach u v).2⟩

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1, upper bound.** For `N ≥ 2`, connectivity on `N` vertices has a deterministic
public-output protocol of cost at most `3 N log₂ N`. -/
theorem conn_upperBound : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ k : ℕ,
    (k : ℝ) ≤ C * N * logb 2 N ∧ HasProtocol (Conn (Fin N)) k := by
  refine ⟨3, 2, fun N hN => ⟨N * Nat.clog 2 N + 1, ?_, conn_hasProtocol N⟩⟩
  have h1 := clog_lt_logb_add_one (m := N) (by omega)
  have hlog := one_le_logb_natCast hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have a1 : (N : ℝ) * Nat.clog 2 N ≤ N * (logb 2 N + 1) :=
    mul_le_mul_of_nonneg_left h1.le (by positivity)
  have a2 : (N : ℝ) ≤ N * logb 2 N := by nlinarith
  push_cast
  nlinarith

/-- Certificates for connectivity on `N ≥ 4` vertices give certificates of the same length for
`BConn ⌊N/4⌋`. This goes through the port gadget, relabeling to `Fin (4⌊N/4⌋)`, and padding. -/
theorem hasCertificates_bconn_of_conn {N k : ℕ} (hN : 4 ≤ N)
    (hk : HasCertificates (Conn (Fin N)) true k) : HasCertificates (BConn (N / 4)) true k := by
  have hn1 : 1 ≤ N / 4 := by omega
  have h4n : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
  have hcard : Fintype.card (PortVertex (N / 4)) = 4 * (N / 4) := by
    simp only [PortVertex, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_bool]
    ring
  exact hk.of_reduction ((bconnToPort hn1).comp
    ((Conn.relabel (Fintype.equivFinOfCardEq hcard)).comp (padReduction (by omega) h4n)))

/-- `N log₂ N / 16 ≤ ⌊N/4⌋ log₂ ⌊N/4⌋` for `N ≥ 64`, using `⌊N/4⌋ ≥ N/8` and
`log₂ ⌊N/4⌋ ≥ log₂ N − 3 ≥ log₂ N / 2`. -/
theorem quarter_mul_logb_ge {N : ℕ} (hN : 64 ≤ N) :
    (N : ℝ) / 16 * logb 2 N ≤ ((N / 4 : ℕ) : ℝ) * logb 2 ((N / 4 : ℕ) : ℝ) := by
  have hN64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have hn8 : (N : ℝ) / 8 ≤ ((N / 4 : ℕ) : ℝ) := by
    have : N ≤ 4 * (N / 4) + 3 := by omega
    have : (N : ℝ) ≤ 4 * ((N / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast this
    linarith
  have hlogN : 6 ≤ logb 2 (N : ℝ) := by
    have h64 : logb 2 (64 : ℝ) = 6 := by
      rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, logb_pow, logb_self_eq_one one_lt_two]
      norm_num
    rw [← h64]
    exact logb_le_logb_of_le one_lt_two (by norm_num) hN64
  have hlogn : logb 2 (N : ℝ) - 3 ≤ logb 2 ((N / 4 : ℕ) : ℝ) := by
    have h8 : logb 2 (8 : ℝ) = 3 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, logb_pow, logb_self_eq_one one_lt_two]
      norm_num
    have := logb_le_logb_of_le one_lt_two (by positivity) hn8
    rw [logb_div (by positivity) (by norm_num), h8] at this
    exact this
  have hhalf : logb 2 (N : ℝ) / 2 ≤ logb 2 ((N / 4 : ℕ) : ℝ) := by linarith
  have hmul : (N : ℝ) / 8 * (logb 2 (N : ℝ) / 2) ≤
      ((N / 4 : ℕ) : ℝ) * logb 2 ((N / 4 : ℕ) : ℝ) :=
    mul_le_mul hn8 hhalf (by linarith) (by positivity)
  linarith

/-- **The explicit lower bound for connectivity.** For every `N ≥ 4`, every cost-`k`
1-certificate system for connectivity on `N` vertices satisfies the explicit inequality of
`bconn_lowerBound_explicit` at `n = ⌊N/4⌋`. -/
theorem conn_lowerBound_explicit {N : ℕ} (hN : 4 ≤ N) {k : ℕ}
    (hk : HasCertificates (Conn (Fin N)) true k) :
    2 / 5 * ((N / 4 : ℕ) : ℝ) * logb 2 ((N / 4 : ℕ) : ℝ) - 2 * ((N / 4 : ℕ) : ℝ) / Real.log 2 -
      logb 2 ((N / 4 : ℕ) : ℝ) - 16 / 5 * ((N / 4 : ℕ) : ℝ) * logLogError (N / 4) ≤ k :=
  bconn_lowerBound_explicit (by omega) (hasCertificates_bconn_of_conn hN hk)

/-- **The explicit-threshold lower bound for connectivity.** For every `N ≥ 2^162`, every
cost-`k` 1-certificate system for connectivity on `N` vertices has `(1/80) N log₂ N ≤ k`. -/
theorem conn_lowerBound_threshold {N : ℕ} (hN : 2 ^ 162 ≤ N) {k : ℕ}
    (hk : HasCertificates (Conn (Fin N)) true k) : 1 / 80 * N * logb 2 N ≤ k := by
  have hN4 : 4 ≤ N := le_trans (by norm_num) hN
  have hN64 : 64 ≤ N := le_trans (by norm_num) hN
  have hn : 2 ^ 160 ≤ N / 4 :=
    (Nat.le_div_iff_mul_le (by norm_num)).2 (by rw [show 2 ^ 160 * 4 = 2 ^ 162 by norm_num]; exact hN)
  have hb := bconn_lowerBound_threshold hn (hasCertificates_bconn_of_conn hN4 hk)
  have hq := quarter_mul_logb_ge hN64
  calc 1 / 80 * (N : ℝ) * logb 2 N = 1 / 5 * ((N : ℝ) / 16 * logb 2 N) := by ring
    _ ≤ 1 / 5 * (((N / 4 : ℕ) : ℝ) * logb 2 ((N / 4 : ℕ) : ℝ)) := by linarith
    _ = 1 / 5 * ((N / 4 : ℕ) : ℝ) * logb 2 ((N / 4 : ℕ) : ℝ) := by ring
    _ ≤ k := hb

/-- **Theorem 1.1, lower bound.** There are `c > 0` and `N₀` such that every 1-certificate
system for connectivity on `N ≥ N₀` vertices has length at least `c N log₂ N`. The witnesses
are `c = 1/80` and `N₀ = 2^162` (`conn_lowerBound_threshold`). -/
theorem conn_lowerBound : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ,
    HasCertificates (Conn (Fin N)) true k → c * N * logb 2 N ≤ k :=
  ⟨1 / 80, by norm_num, 2 ^ 162, fun _ hN _ hk => conn_lowerBound_threshold hN hk⟩

/-- **Theorem 1.1, asymptotic form**: `N log₂ N =Θ N₁(Conn (Fin N))`. The nondeterministic
communication complexity of `N`-vertex graph connectivity is `Θ(N log N)`. -/
theorem conn_certComplexity_isTheta :
    (fun N : ℕ => (N : ℝ) * logb 2 N) =Θ[atTop]
      fun N => (certComplexity (Conn (Fin N)) true : ℝ) := by
  obtain ⟨c, hc, N₀, hlow⟩ := conn_lowerBound
  obtain ⟨C, N₁, hup⟩ := conn_upperBound
  constructor
  · refine Asymptotics.isBigO_iff.2 ⟨c⁻¹, ?_⟩
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    have hN0 : N₀ ≤ N := le_of_max_le_left hN
    have hN1 : 1 ≤ N := le_of_max_le_right hN
    have hnn : 0 ≤ (N : ℝ) * logb 2 N := mul_nonneg (Nat.cast_nonneg _) (logb_natCast_nonneg hN1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (Nat.cast_nonneg _)]
    have h := hlow N hN0 _ (hasCertificates_certComplexity _ _)
    calc (N : ℝ) * logb 2 N = c⁻¹ * (c * N * logb 2 N) := by field_simp
      _ ≤ c⁻¹ * certComplexity (Conn (Fin N)) true :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
  · refine Asymptotics.isBigO_iff.2 ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop (max N₁ 1)] with N hN
    have hN0 : N₁ ≤ N := le_of_max_le_left hN
    have hN1 : 1 ≤ N := le_of_max_le_right hN
    obtain ⟨k, hk, hprot⟩ := hup N hN0
    have hle : certComplexity (Conn (Fin N)) true ≤ k :=
      certComplexity_le (hasCertificates_of_hasProtocol hprot true)
    have hnn : 0 ≤ (N : ℝ) * logb 2 N := mul_nonneg (Nat.cast_nonneg _) (logb_natCast_nonneg hN1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hnn]
    calc (certComplexity (Conn (Fin N)) true : ℝ) ≤ k := by exact_mod_cast hle
      _ ≤ C * N * logb 2 N := hk
      _ = C * ((N : ℝ) * logb 2 N) := by ring

end CommunicationComplexity.GraphConnectivity
