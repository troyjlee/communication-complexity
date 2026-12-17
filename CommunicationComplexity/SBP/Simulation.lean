import CommunicationComplexity.SBP.Lifting
import CommunicationComplexity.Protocol.Compose

/-!
# Low-cost protocols for index lifts and binary encodings

A query asks Alice to send an address and Bob to announce the selected
bit. We keep the original seed distribution and threshold.
-/

namespace CommunicationComplexity

variable {X Y X' Y' : Type*} {P : Problem X Y} {Q : Problem X' Y'} {k k' : ℕ}

theorem HasSBPProtocol.mono (h : HasSBPProtocol P k) (hk : k ≤ k') : HasSBPProtocol P k' := by
  obtain ⟨b, c, α, hc, h⟩ := h
  exact ⟨b, c, α, hc.trans hk, h⟩

theorem HasSBPProtocol.of_reduction (r : P.Reduction Q) (h : HasSBPProtocol Q k) :
    HasSBPProtocol P k := by
  obtain ⟨b, c, α, hc, hα, n, μ, π, ht, hg⟩ := h
  refine ⟨b, c, α, hc, hα, n, μ, fun t => (π t).comap r.mapA r.mapB, fun t h => ?_, fun x y h => ?_⟩
  · simpa only [Protocol.depth_comap] using ht t h
  · simpa only [Protocol.run_comap, r.value_eq x y h] using hg _ _ (r.valid x y h)

namespace SBP

/-- Intersection on two independent inputs, with both Alice inputs held
by Alice and both Bob inputs held by Bob. -/
def copies (f : X → Y → Bool) (x : X × X) (y : Y × Y) := f x.1 y.1 && f x.2 y.2

namespace Index

variable {ι : Type} {M b c d : ℕ} {f : Bits ι → Bool}

private theorem simulate (hM : M ≤ 2 ^ c) (T : DTree ι Bool Bool) :
    HasProtocol (Problem.total (lift M T.eval)) ((c + 1) * T.depth) := by
  induction T with
  | leaf o => exact ⟨.output o, by simp [Protocol.depth], fun _ _ _ => rfl⟩
  | query i next ih =>
    obtain ⟨π, hπ, hv⟩ := hasProtocol_of_card_le
      (Problem.total fun (j : Fin M) (r : Fin M → Bool) => r j)
      (c := c) (by simpa using hM)
    choose U hu he using ih
    let R := π.comap (fun x : Addr ι M => x i) (fun y : Table ι M => y i)
    let D := (DTree.query i next).depth
    refine ⟨R.bind U, ?_, fun x y _ => ?_⟩
    · have hu' (o) : (U o).depth ≤ (c + 1) * (D - 1) :=
        (hu o).trans (Nat.mul_le_mul_left _ (by
          have h : (next o).depth < D := DTree.depth_next_lt i next o
          omega))
      have hp : 0 < D := Nat.zero_le _ |>.trans_lt (DTree.depth_next_lt i next true)
      refine (Protocol.depth_bind_le R U hu').trans ?_
      rw [show (DTree.query i next).depth = D from rfl, Protocol.depth_comap]
      refine (Nat.add_le_add_right hπ _).trans_eq ?_
      calc
        _ = (c + 1) * (D - 1 + 1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel hp]
    · have hv' : R.run x y = select x y i := (Protocol.run_comap _ _ π x y).trans (hv _ _ trivial)
      rw [Protocol.run_bind, hv']
      exact he _ _ _ trivial

/-- No loss in threshold when simulating a decision tree by communication. -/
theorem upper {α : ℝ} (h : HasSBPQueryAt (total f) α d) (hM : M ≤ 2 ^ c)
    (hα : (2 ^ b : ℝ)⁻¹ ≤ α) :
    HasSBPProtocol (Problem.total (lift M f)) (b + (c + 1) * d) := by
  obtain ⟨_, n, μ, T, ht, hg⟩ := h
  choose π hp he using fun r => simulate hM (T r)
  refine ⟨b, _, α, le_rfl, hα, n, μ, π, fun r hr => (hp r).trans (Nat.mul_le_mul_left _ (ht r hr)),
    fun x y _ => ?_⟩
  have hx (r) : (π r).run x y = (T r).eval (select x y) := he r x y trivial
  simp only [hx]
  exact hg (select x y) trivial

/-- Splitting addresses and tables locally gives the two independent copies. -/
theorem copies_cost [Fintype ι] [DecidableEq ι] {q : ℕ}
    (W : Witness (total f) d (36 / 25)) (hq : 64 ≤ q)
    (hn : 64 * Fintype.card (ι ⊕ ι) ≤ q) (hd : d ≤ Fintype.card (ι ⊕ ι))
    (h : HasSBPProtocol (Problem.total (copies (lift (width q) f))) k) :
    8 * d ≤ k + 5 := by
  refine cost W hq hn hd (k := k) (h.of_reduction ?_)
  exact ⟨fun x => (x ∘ Sum.inl, x ∘ Sum.inr), fun y => (y ∘ Sum.inl, y ∘ Sum.inr),
    fun _ _ _ => trivial, fun _ _ _ => rfl⟩

end Index

/-- Put two copies on a shared pair of binary input spaces. All bit
strings are decoded, including unused codewords. Both the conjunction
and the independent-copy problem retain the lower bound. -/
theorem binary_copies [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {N : ℕ}
    {f : X → Y → Bool} (h : HasSBPProtocol (Problem.total f) k)
    (hx : Fintype.card (X × X) ≤ 2 ^ N) (hy : Fintype.card (Y × Y) ≤ 2 ^ N) :
    ∃ F G : Bits (Fin N) → Bits (Fin N) → Bool,
      HasSBPProtocol (Problem.total F) k ∧ HasSBPProtocol (Problem.total G) k ∧
      ∀ t, (HasSBPProtocol (Problem.total (fun x y => F x y && G x y)) t ∨
        HasSBPProtocol (Problem.total (copies F)) t) →
        HasSBPProtocol (Problem.total (copies f)) t := by
  obtain ⟨e⟩ : Nonempty ((X × X) ↪ Bits (Fin N)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Bits] using hx)
  obtain ⟨g⟩ : Nonempty ((Y × Y) ↪ Bits (Fin N)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Bits] using hy)
  let A := Function.invFun e
  let B := Function.invFun g
  have ha (x) : A (e x) = x := Function.leftInverse_invFun e.injective _
  have hb (y) : B (g y) = y := Function.leftInverse_invFun g.injective _
  let F := fun x y => f (A x).1 (B y).1
  let G := fun x y => f (A x).2 (B y).2
  refine ⟨F, G,
    h.of_reduction (Q := Problem.total f) ⟨fun x => (A x).1, fun y => (B y).1,
      fun _ _ _ => trivial, fun _ _ _ => rfl⟩,
    h.of_reduction (Q := Problem.total f) ⟨fun x => (A x).2, fun y => (B y).2,
      fun _ _ _ => trivial, fun _ _ _ => rfl⟩, fun t ht => ?_⟩
  rcases ht with ht | ht
  · exact ht.of_reduction (Q := Problem.total (fun x y => F x y && G x y))
      ⟨e, g, fun _ _ _ => trivial, fun x y _ => by simp [copies, F, G, ha, hb]⟩
  exact ht.of_reduction (Q := Problem.total (copies F))
    ⟨fun x => (e x, e x.swap), fun y => (g y, g y.swap),
      fun _ _ _ => trivial, fun x y _ => by simp [copies, F, ha, hb]⟩

end SBP
end CommunicationComplexity
