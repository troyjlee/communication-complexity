import CommunicationComplexity.Partition.Interfaces
import CommunicationComplexity.Rectangle.FoolingSet

/-!
# Lifting upper bounds for the index gadget

Stage 3 of `PARTITION_PLAN.md` (route in §2.2). For the index gadget `g(x, y) = y_x` on
`[m] × {0,1}^m` and the lifted problem `liftIndex m f = f ∘ g^ι`:

* `liftIndex_detComplexity_le`: `D(f ∘ g^ι) ≤ P^dt(f) · (⌈log₂ m⌉ + 1)`. A decision tree is
  simulated query by query (`LiftUp.simTree`): at a query of `i`, Alice sends the code of `x i`
  in `⌈log₂ m⌉` bits, Bob decodes it to `a = x i` and sends `y i a`, and the simulation continues
  in the subtree for that bit. This is the easy half of Theorem 3 of the paper.
* `liftIndex_partitionNumber_le`: `χ_b(f ∘ g^ι) ≤ (2 |ι| m + 1) ^ w` when `f` has an
  unambiguous family of `b`-certificates of width `w` (the paper's bound
  `UP^cc(f ∘ g^n) ≤ UP^dt(f) · O(log n)`, in partition form). A *lifted certificate* is a partial
  map `p : ι → Option (Bool × Fin m)`; it fixes, on its support, a position `a = x i` and a bit
  `β = y i a`. Its underlying certificate is `LiftUp.certOf p = (p ·).map Prod.fst`. The
  rectangles `LiftUp.certRect p` over the lifted certificates whose underlying certificate lies in
  the family form a `b`-partition (`LiftUp.isPartition_certRect`), and the lifted certificates of
  width `≤ w` are counted by listing their graphs in `w` slots (`LiftUp.card_width_le_le`).
* `le_liftIndex_partitionNumber`: `m ≤ χ_b(f ∘ g^ι)` for nonconstant `f` and both `b`. A
  nonconstant `f` has a sensitive `b`-input `z` with sensitive coordinate `i₀`
  (`LiftUp.exists_sensitive`), and `{(x^a, y^a) | a ∈ [m]}` is a `b`-fooling set of size `m`
  (`LiftUp.isFoolingSet_fool`), so `m ≤ C_b ≤ χ_b`.

The constructions are uniform in `m` and `ι`, and no step uses a junk value: the simulation
uses only `m ≤ 2 ^ ⌈log₂ m⌉` (`Nat.le_pow_clog`, true for every `m`) to embed `Fin m` into
codes. The degenerate cases, checked in `CommunicationComplexityChecks/PartitionLift.lean`:
* `m = 0` with `ι` nonempty: Alice's input type `ι → Fin 0` is empty, so every protocol solves
  the problem and `χ_b = 0`; the fooling set is empty.
* `m = 1`: codes have `0` bits, so Bob sends one bit per query, and `1 ≤ χ_b` for nonconstant `f`.
* empty `ι`: `f` is constant, a tree computing it is a leaf, and the bounds read `D ≤ 0` and
  `χ_b ≤ 1`; the nonconstancy hypothesis of `le_liftIndex_partitionNumber` fails.

All helpers live in the namespace `CommunicationComplexity.Partition.LiftUp`.
-/

namespace CommunicationComplexity.Partition

open CommunicationComplexity Protocol PartialAssignment

namespace LiftUp

/-! ### Simulating a decision tree -/

section Simulation

variable {ι : Type*} {m : ℕ}

/-- The protocol simulating the decision tree `T` on `liftIndex m f`. At a query of `i`, Alice
sends the `c`-bit code `enc (x i)`; Bob decodes it to `a` and sends `y i a`; the simulation
continues with the subtree for that bit. A message that is not a code ends the protocol (it
never occurs). -/
noncomputable def simTree (c : ℕ) (enc : Fin m → Fin c → Bool) :
    DTree ι Bool Bool → Protocol (ι → Fin m) (ι → Fin m → Bool) Bool
  | .leaf o => .output o
  | .query i next => aliceSends c (fun x => enc (x i)) fun w =>
      match Function.partialInv enc w with
      | some a => .bob (fun y => y i a) fun β => simTree c enc (next β)
      | none => .output false

/-- The simulation computes the lifted function when the encoding is injective. -/
theorem run_simTree (c : ℕ) {enc : Fin m → Fin c → Bool} (henc : Function.Injective enc)
    (T : DTree ι Bool Bool) (x : ι → Fin m) (y : ι → Fin m → Bool) :
    (simTree c enc T).run x y = T.eval fun i => y i (x i) := by
  induction T with
  | leaf o => rfl
  | query i next ih =>
    simp only [simTree, run_aliceSends, Function.partialInv_left henc, run, DTree.eval_query]
    exact ih _

/-- Each simulated query costs `c` bits from Alice and one from Bob. -/
theorem depth_simTree_le (c : ℕ) (enc : Fin m → Fin c → Bool) (T : DTree ι Bool Bool) :
    (simTree c enc T).depth ≤ T.depth * (c + 1) := by
  induction T with
  | leaf o => simp [simTree, depth]
  | query i next ih =>
    rw [DTree.depth_query]
    set D := Finset.univ.sup fun a => (next a).depth
    have hD : ∀ a, (next a).depth ≤ D := fun a =>
      Finset.le_sup (f := fun a => (next a).depth) (Finset.mem_univ a)
    simp only [simTree]
    refine (depth_aliceSends_le c _ _ (d := D * (c + 1) + 1) fun w => ?_).trans
      (le_of_eq (by ring))
    split
    · simp only [depth]
      have h₀ := (ih false).trans (Nat.mul_le_mul_right (c + 1) (hD false))
      have h₁ := (ih true).trans (Nat.mul_le_mul_right (c + 1) (hD true))
      omega
    · simp [depth]

end Simulation

/-! ### Counting partial assignments of small width -/

section Counting

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]

/-- The graph `{(i, v) | p i = some v}` of a partial assignment. -/
def graph (p : ι → Option β) : Finset (ι × β) :=
  Finset.univ.filter fun q => p q.1 = some q.2

theorem mem_graph {p : ι → Option β} {q : ι × β} : q ∈ graph p ↔ p q.1 = some q.2 := by
  simp [graph]

/-- The graph of `p` has one element for each fixed variable. -/
theorem card_graph_le (p : ι → Option β) : (graph p).card ≤ width p := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun q hq => ?_) (fun q hq q' hq' h => ?_)
  · rw [Finset.mem_coe, mem_graph] at hq
    simp [support, hq]
  · rw [Finset.mem_coe, mem_graph] at hq hq'
    have h' : q.2 = q'.2 := Option.some_injective _ (hq.symm.trans (h ▸ hq'))
    exact Prod.ext h h'

/-- A partial assignment is determined by its graph. -/
theorem eq_of_graph_eq {p p' : ι → Option β} (h : ∀ q, q ∈ graph p ↔ q ∈ graph p') :
    p = p' := by
  funext i
  cases hp : p i with
  | some v => exact ((mem_graph.1 ((h (i, v)).1 (mem_graph.2 hp)))).symm
  | none =>
    cases hp' : p' i with
    | none => rfl
    | some v =>
      have := mem_graph.1 ((h (i, v)).2 (mem_graph.2 hp'))
      simp [hp] at this

/-- List the graph of `p` in `w` slots, padding with `none`. -/
noncomputable def listGraph (w : ℕ) (p : ι → Option β) : Fin w → Option (ι × β) :=
  fun j => (graph p).toList[j.val]?

/-- If `p` has width at most `w`, its graph is exactly the set of entries of `listGraph w p`. -/
theorem mem_graph_iff_listGraph {w : ℕ} {p : ι → Option β} (hp : width p ≤ w) (q : ι × β) :
    q ∈ graph p ↔ ∃ j, listGraph w p j = some q := by
  rw [← Finset.mem_toList, List.mem_iff_getElem?]
  constructor
  · rintro ⟨n, hn⟩
    have hlt : n < w := by
      obtain ⟨hn', -⟩ := List.getElem?_eq_some_iff.1 hn
      rw [Finset.length_toList] at hn'
      exact hn'.trans_le ((card_graph_le p).trans hp)
    exact ⟨⟨n, hlt⟩, hn⟩
  · rintro ⟨j, hj⟩
    exact ⟨j.val, hj⟩

/-- **Partial assignments of width at most `w`** number at most `(|ι| |β| + 1) ^ w`. -/
theorem card_width_le_le [DecidableEq ι] (w : ℕ) (P : (ι → Option β) → Prop) [DecidablePred P]
    (hP : ∀ p, P p → width p ≤ w) :
    Fintype.card {p // P p} ≤ (Fintype.card ι * Fintype.card β + 1) ^ w := by
  have hinj : Function.Injective fun p : {p // P p} => listGraph w p.1 := by
    intro p p' h
    apply Subtype.ext
    apply eq_of_graph_eq
    intro q
    rw [mem_graph_iff_listGraph (hP _ p.2), mem_graph_iff_listGraph (hP _ p'.2)]
    simp only at h
    rw [h]
  simpa [Fintype.card_fun, Fintype.card_option, Fintype.card_prod] using
    Fintype.card_le_of_injective _ hinj

end Counting

/-! ### The partition of a lifted certificate family -/

section Rectangles

variable {ι : Type*} {m : ℕ}

/-- The certificate underlying a lifted certificate `p`: forget the gadget positions. -/
def certOf (p : ι → Option (Bool × Fin m)) : ι → Option Bool :=
  fun i => (p i).map Prod.fst

/-- The rectangle of a lifted certificate `p`: Alice's `x i` is the position `a` and Bob's
`y i a` is the bit `β`, whenever `p i = some (β, a)`. -/
def certRect (p : ι → Option (Bool × Fin m)) :
    Set (ι → Fin m) × Set (ι → Fin m → Bool) :=
  ({x | ∀ i β a, p i = some (β, a) → x i = a}, {y | ∀ i β a, p i = some (β, a) → y i a = β})

/-- Every input of the rectangle of `p` is mapped by the gadgets to an input consistent with the
underlying certificate. -/
theorem consistent_of_mem_certRect {p : ι → Option (Bool × Fin m)} {x : ι → Fin m}
    {y : ι → Fin m → Bool} (hx : x ∈ (certRect p).1) (hy : y ∈ (certRect p).2) :
    Consistent (certOf p) fun i => y i (x i) := by
  intro i β h
  obtain ⟨⟨β', a⟩, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  show y i (x i) = β'
  rw [hx i β' a hp]
  exact hy i β' a hp

/-- Two lifted certificates with the same underlying certificate whose rectangles share a row
`x` are equal: the positions are those of `x`. -/
theorem eq_of_certOf_eq {p p' : ι → Option (Bool × Fin m)} {x : ι → Fin m}
    (hx : x ∈ (certRect p).1) (hx' : x ∈ (certRect p').1) (h : certOf p = certOf p') :
    p = p' := by
  funext i
  have hi := congrFun h i
  simp only [certOf] at hi
  cases hp : p i with
  | none =>
    rw [hp, Option.map_none, eq_comm, Option.map_eq_none_iff] at hi
    exact hi.symm
  | some q =>
    obtain ⟨β, a⟩ := q
    rw [hp, Option.map_some, eq_comm, Option.map_eq_some_iff] at hi
    obtain ⟨⟨β', a'⟩, hp', hβ⟩ := hi
    simp only at hβ
    rw [hp', ← hx i β a hp, ← hx' i β' a' hp', hβ]

/-- A lifted certificate fixes the same variables as its underlying certificate. -/
theorem width_certOf [Fintype ι] (p : ι → Option (Bool × Fin m)) :
    width (certOf p) = width p := by
  simp [width, support, certOf]

variable [Fintype ι] {f : (ι → Bool) → Bool} {b : Bool} {C : Finset (ι → Option Bool)} {w : ℕ}

/-- The rectangles of the lifted certificates form a `b`-partition (`PARTITION_PLAN.md` §2.2):
they are monochromatic by soundness, cover since `g^ι(x, y)` is consistent with some certificate
`ρ`, and are disjoint since `ρ` is unique and the positions are read off `x`. -/
theorem isPartition_certRect (h : IsUnambCerts f b C w) :
    IsPartition (liftIndex m f) b fun p : {p : ι → Option (Bool × Fin m) // certOf p ∈ C} =>
      certRect p.1 := by
  obtain ⟨-, hsound, huniq⟩ := h
  refine ⟨⟨fun p x hx y hy _ => ?_, fun x y _ hb => ?_⟩, fun p p' hpp' => ?_⟩
  · exact hsound _ p.2 _ (consistent_of_mem_certRect hx hy)
  · obtain ⟨ρ, ⟨hρ, hc⟩, -⟩ := huniq _ hb
    let p : ι → Option (Bool × Fin m) := fun i => (ρ i).map fun β => (β, x i)
    have hp : certOf p = ρ := by
      funext i
      simp only [certOf, p]
      cases ρ i <;> rfl
    refine ⟨⟨p, hp ▸ hρ⟩, fun i β a hi => ?_, fun i β a hi => ?_⟩ <;>
      obtain ⟨β', hρi, hβ⟩ := Option.map_eq_some_iff.1 hi <;>
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hβ
    · rfl
    · exact hc i β' hρi
  · show Disjoint _ _
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨hx', hy'⟩
    have hc := consistent_of_mem_certRect hx hy
    have hc' := consistent_of_mem_certRect hx' hy'
    have hcc : certOf p.1 = certOf p'.1 :=
      (huniq _ (hsound _ p.2 _ hc)).unique ⟨p.2, hc⟩ ⟨p'.2, hc'⟩
    exact hpp' (Subtype.ext (eq_of_certOf_eq hx hx' hcc))

end Rectangles

/-! ### A fooling set of size `m` -/

section Fooling

variable {ι : Type*} [DecidableEq ι] {m : ℕ}

/-- **A nonconstant function has a sensitive `b`-input**: some `z` with `f z = b` and a
coordinate `i` such that flipping `z i` changes the value. Otherwise the `b`-inputs would be
closed under flipping single coordinates, and walking from a `b`-input to a `(!b)`-input one
coordinate at a time would never leave them. -/
theorem exists_sensitive [Fintype ι] {f : (ι → Bool) → Bool} (hf : ∃ z z', f z ≠ f z') (b : Bool) :
    ∃ z, f z = b ∧ ∃ i, f (Function.update z i (!z i)) ≠ b := by
  by_contra! hcon
  obtain ⟨u, v, hu, hv⟩ : ∃ u v, f u = b ∧ f v ≠ b := by
    obtain ⟨z, z', hzz'⟩ := hf
    by_cases h : f z = b
    · exact ⟨z, z', h, h ▸ hzz'.symm⟩
    · refine ⟨z', z, ?_, h⟩
      cases b <;> cases h1 : f z <;> cases h2 : f z' <;> simp_all
  have key : ∀ s : Finset ι, f (fun i => if i ∈ s then v i else u i) = b := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hu
    | insert j s hj ih =>
      set g : ι → Bool := fun i => if i ∈ s then v i else u i with hg
      have hfun : (fun i => if i ∈ insert j s then v i else u i) = Function.update g j (v j) := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij, hg]
      rw [hfun]
      by_cases hvj : v j = g j
      · rw [hvj, Function.update_eq_self]
        exact ih
      · have hvj' : v j = !g j := by
          cases h1 : v j <;> cases h2 : g j <;> simp_all
        rw [hvj']
        exact hcon g ih j
  exact hv (by simpa using key Finset.univ)

/-- Alice's input `x^a` of the fooling set: position `a` in every coordinate. -/
def foolX (a : Fin m) : ι → Fin m :=
  fun _ => a

/-- Bob's input `y^a` of the fooling set: `y_i ≡ z_i` for `i ≠ i₀`, and `y_{i₀}` is `z_{i₀}` at
position `a` and `¬z_{i₀}` elsewhere. -/
def foolY (z : ι → Bool) (i₀ : ι) (a : Fin m) : ι → Fin m → Bool :=
  fun i a' => if i = i₀ ∧ a' ≠ a then !z i else z i

/-- The gadgets map `(x^a, y^a)` to `z`. -/
theorem gadget_foolY_self (z : ι → Bool) (i₀ : ι) (a : Fin m) :
    (fun i => foolY z i₀ a i (foolX a i)) = z := by
  funext i
  simp [foolX, foolY]

/-- The gadgets map a cross pair `(x^a, y^{a'})`, `a ≠ a'`, to `z` with `z_{i₀}` flipped. -/
theorem gadget_foolY_of_ne (z : ι → Bool) (i₀ : ι) {a a' : Fin m} (h : a ≠ a') :
    (fun i => foolY z i₀ a' i (foolX a i)) = Function.update z i₀ (!z i₀) := by
  funext i
  by_cases hi : i = i₀
  · subst hi
    simp [foolX, foolY, h]
  · simp [foolX, foolY, hi]

/-- **The fooling set** `{(x^a, y^a) | a ∈ [m]}` (`PARTITION_PLAN.md` §2.2): each pair maps to
the sensitive input `z`, and each cross pair to `z` with the coordinate `i₀` flipped. -/
theorem isFoolingSet_fool [Fintype ι] {f : (ι → Bool) → Bool} {b : Bool} {z : ι → Bool} {i₀ : ι}
    (hz : f z = b) (hi : f (Function.update z i₀ (!z i₀)) ≠ b) :
    IsFoolingSet (liftIndex m f) b
      (Finset.univ.image fun a : Fin m => (foolX a, foolY z i₀ a)) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => Or.inl ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨Set.mem_univ _, by rw [liftIndex_value, gadget_foolY_self, hz]⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 hq
    have haa' : a ≠ a' := fun h => hpq (h ▸ rfl)
    refine ⟨Set.mem_univ _, ?_⟩
    rw [liftIndex_value, gadget_foolY_of_ne z i₀ haa']
    cases b <;> simpa using hi

end Fooling

end LiftUp

/-- **Lifting a decision tree** (the easy half of Theorem 3, `PARTITION_PLAN.md` §2.2):
`D(f ∘ g^ι) ≤ P^dt(f) · (⌈log₂ m⌉ + 1)`. Each query of an optimal tree is simulated by Alice
sending `x i` in `⌈log₂ m⌉` bits and Bob answering with the bit `y i (x i)`. -/
theorem liftIndex_detComplexity_le {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (f : (ι → Bool) → Bool) :
    detComplexity (liftIndex m f) ≤ queryComplexity f * (Nat.clog 2 m + 1) := by
  obtain ⟨T, hT, hc⟩ := hasDTree_queryComplexity f
  obtain ⟨e⟩ : Nonempty (Fin m ↪ (Fin (Nat.clog 2 m) → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.le_pow_clog Nat.one_lt_two m)
  refine detComplexity_le ⟨LiftUp.simTree _ e T, ?_, fun x y _ => ?_⟩
  · exact (LiftUp.depth_simTree_le _ e T).trans (Nat.mul_le_mul_right _ hT)
  · rw [LiftUp.run_simTree _ e.injective, hc, liftIndex_value]

/-- **Lifted certificates partition** (`PARTITION_PLAN.md` §2.2): an unambiguous family of
`b`-certificates of width `w` for `f` gives `χ_b(f ∘ g^ι) ≤ (2 |ι| m + 1) ^ w`. -/
theorem liftIndex_partitionNumber_le {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    {f : (ι → Bool) → Bool} {b : Bool} {w : ℕ} (h : HasUnambCerts f b w) :
    partitionNumber (liftIndex m f) b ≤ (2 * Fintype.card ι * m + 1) ^ w := by
  obtain ⟨C, hC⟩ := h
  refine partitionNumber_le ((LiftUp.isPartition_certRect hC).hasPartition ?_)
  calc Fintype.card {p : ι → Option (Bool × Fin m) // LiftUp.certOf p ∈ C}
      ≤ (Fintype.card ι * Fintype.card (Bool × Fin m) + 1) ^ w :=
        LiftUp.card_width_le_le w _ fun p hp => LiftUp.width_certOf p ▸ hC.1 _ hp
    _ = (2 * Fintype.card ι * m + 1) ^ w := by
        rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        ring

/-- **A nonconstant lifted function needs `m` rectangles** (`PARTITION_PLAN.md` §2.2): for
nonconstant `f` and either value `b`, `m ≤ C_b(f ∘ g^ι) ≤ χ_b(f ∘ g^ι)`, by a fooling set built
from a sensitive `b`-input. -/
theorem le_liftIndex_partitionNumber {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    {f : (ι → Bool) → Bool} (hf : ∃ z z', f z ≠ f z') (b : Bool) :
    m ≤ partitionNumber (liftIndex m f) b := by
  obtain ⟨z, hz, i₀, hi⟩ := LiftUp.exists_sensitive hf b
  obtain ⟨R, hR⟩ := hasCover_coverNumber (liftIndex m f) b
  calc m = (Finset.univ.image fun a : Fin m => (LiftUp.foolX a, LiftUp.foolY z i₀ a)).card := by
        rw [Finset.card_image_of_injective _ fun a a' h => congrFun (congrArg Prod.fst h) i₀,
          Finset.card_univ, Fintype.card_fin]
    _ ≤ coverNumber (liftIndex m f) b := (LiftUp.isFoolingSet_fool hz hi).card_le_of_isCover hR
    _ ≤ partitionNumber (liftIndex m f) b := coverNumber_le_partitionNumber _ _

end CommunicationComplexity.Partition
