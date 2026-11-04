import CommunicationComplexity.Protocol.Transcript
import CommunicationComplexity.Rectangle.FoolingSet

/-!
# Fooling sets for deterministic protocols

A `b`-fooling set `S` (`IsFoolingSet`) gives `⌈log₂ |S|⌉ ≤ N_b(P) ≤ D(P)`. For deterministic
protocols the bound improves by one bit: a protocol solving `P` also needs a leaf with output
`!b` whenever `P` has a valid input with value `!b`. This module states the fooling-set bound
directly for protocol leaves, with elements of both values allowed:

* `IsDetFoolingSet P S`: the elements of `S` are valid inputs, and two distinct elements with
  the same value have a valid cross pair whose value is the other one. Elements with different
  values need no condition.
* `IsDetFoolingSet.card_le_two_pow`: `|S| ≤ 2 ^ c` for every protocol of depth `c` solving `P`.
  Two elements of `S` with the same transcript would have the same output, and so would their
  cross pairs (`Protocol.transcript_cross`), so the transcript map is injective on `S`. A tree of
  depth `c` has at most `2 ^ c` transcripts (`Protocol.card_paths_le`).
* `IsDetFoolingSet.clog_card_le_detComplexity`: `⌈log₂ |S|⌉ ≤ D(P)`.
* `IsFoolingSet.isDetFoolingSet`, `IsFoolingSet.insert_isDetFoolingSet`: a `b`-fooling set, alone
  or together with one valid input of value `!b`, is an `IsDetFoolingSet`. Hence
  `IsFoolingSet.card_add_one_le_two_pow`: `|S| + 1 ≤ 2 ^ c`, and
  `IsFoolingSet.clog_card_add_one_le_detComplexity`: `⌈log₂ (|S| + 1)⌉ ≤ D(P)`.
-/

namespace CommunicationComplexity

open Protocol

variable {X Y : Type*} {P : Problem X Y}

/-- `S` is a fooling set for deterministic protocols solving `P`. Its elements are valid
inputs, and for distinct `p, q ∈ S` with the same value, one of the cross pairs `(p.1, q.2)`,
`(q.1, p.2)` is valid and has the other value. No leaf of a protocol solving `P` is reached by
two elements of `S`. -/
structure IsDetFoolingSet (P : Problem X Y) (S : Finset (X × Y)) : Prop where
  /-- Elements are valid inputs. -/
  mem : ∀ p ∈ S, p ∈ P.domain
  /-- Distinct elements with the same value are separated by a valid cross pair with the other
  value. -/
  fool : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → P.value p.1 p.2 = P.value q.1 q.2 →
    ((p.1, q.2) ∈ P.domain ∧ P.value p.1 q.2 = !P.value p.1 p.2) ∨
      ((q.1, p.2) ∈ P.domain ∧ P.value q.1 p.2 = !P.value p.1 p.2)

namespace IsDetFoolingSet

variable {S : Finset (X × Y)}

/-- **Leaf bound.** A protocol of depth `c` solving `P` has at least `|S|` leaves, so
`|S| ≤ 2 ^ c`. -/
theorem card_le_two_pow (hS : IsDetFoolingSet P S) {c : ℕ} (h : HasProtocol P c) :
    S.card ≤ 2 ^ c := by
  obtain ⟨π, hd, hπ⟩ := h
  have hinj : Set.InjOn (fun p : X × Y => π.transcript p.1 p.2) S := by
    intro p hp q hq htr
    by_contra hne
    have htr : π.transcript p.1 p.2 = π.transcript q.1 q.2 := htr
    have hpq : P.value p.1 p.2 = P.value q.1 q.2 := by
      rw [← hπ _ _ (hS.mem p hp), ← hπ _ _ (hS.mem q hq)]
      exact π.run_eq_of_transcript_eq htr
    rcases hS.fool p hp q hq hne hpq with ⟨hv, hb⟩ | ⟨hv, hb⟩
    · have hrun : π.run p.1 q.2 = π.run p.1 p.2 :=
        π.run_eq_of_transcript_eq (π.transcript_cross htr)
      rw [hπ _ _ hv, hπ _ _ (hS.mem p hp)] at hrun
      exact Bool.not_ne_self _ (hb.symm.trans hrun)
    · have hrun : π.run q.1 p.2 = π.run q.1 q.2 :=
        π.run_eq_of_transcript_eq (π.transcript_cross htr.symm)
      rw [hπ _ _ hv, hπ _ _ (hS.mem q hq)] at hrun
      exact Bool.not_ne_self _ (hb.symm.trans (hrun.trans hpq.symm))
  calc S.card ≤ π.paths.card :=
        Finset.card_le_card_of_injOn _ (fun p _ => π.transcript_mem_paths p.1 p.2) hinj
    _ ≤ 2 ^ π.depth := π.card_paths_le
    _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hd

/-- **Fooling-set lower bound for protocols**: `⌈log₂ |S|⌉ ≤ D(P)`. -/
theorem clog_card_le_detComplexity [Finite X] (hS : IsDetFoolingSet P S) :
    Nat.clog 2 S.card ≤ detComplexity P :=
  Nat.clog_le_of_le_pow (hS.card_le_two_pow (hasProtocol_detComplexity P))

end IsDetFoolingSet

namespace IsFoolingSet

variable {b : Bool} {S : Finset (X × Y)}

/-- A `b`-fooling set is a fooling set for protocols. -/
theorem isDetFoolingSet (hS : IsFoolingSet P b S) : IsDetFoolingSet P S where
  mem p hp := (hS.mem p hp).1
  fool p hp q hq hne _ := by
    rw [(hS.mem p hp).2]
    exact hS.fool p hp q hq hne

/-- A `b`-fooling set together with one valid input of value `!b` is a fooling set for
protocols. -/
theorem insert_isDetFoolingSet [DecidableEq (X × Y)] (hS : IsFoolingSet P b S) {z : X × Y}
    (hz : z ∈ P.domain) (hzb : P.value z.1 z.2 = !b) : IsDetFoolingSet P (insert z S) where
  mem p hp := by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hz
    · exact (hS.mem p hp).1
  fool p hp q hq hne hpq := by
    rcases Finset.mem_insert.1 hp with rfl | hp' <;> rcases Finset.mem_insert.1 hq with rfl | hq'
    · exact absurd rfl hne
    · rw [hzb, (hS.mem q hq').2] at hpq
      exact absurd hpq (Bool.not_ne_self b)
    · rw [hzb, (hS.mem p hp').2] at hpq
      exact absurd hpq.symm (Bool.not_ne_self b)
    · exact hS.isDetFoolingSet.fool p hp' q hq' hne hpq

/-- **One more leaf.** If `S` is a `b`-fooling set and some valid input has value `!b`, a
protocol of depth `c` solving `P` satisfies `|S| + 1 ≤ 2 ^ c`. -/
theorem card_add_one_le_two_pow (hS : IsFoolingSet P b S) {z : X × Y} (hz : z ∈ P.domain)
    (hzb : P.value z.1 z.2 = !b) {c : ℕ} (h : HasProtocol P c) : S.card + 1 ≤ 2 ^ c := by
  classical
  have hzS : z ∉ S := fun hzS => Bool.not_ne_self b (hzb.symm.trans (hS.mem z hzS).2)
  rw [← Finset.card_insert_of_notMem hzS]
  exact (hS.insert_isDetFoolingSet hz hzb).card_le_two_pow h

/-- `⌈log₂ (|S| + 1)⌉ ≤ D(P)` for a `b`-fooling set `S`, when some valid input has value `!b`. -/
theorem clog_card_add_one_le_detComplexity [Finite X] (hS : IsFoolingSet P b S) {z : X × Y}
    (hz : z ∈ P.domain) (hzb : P.value z.1 z.2 = !b) :
    Nat.clog 2 (S.card + 1) ≤ detComplexity P :=
  Nat.clog_le_of_le_pow (hS.card_add_one_le_two_pow hz hzb (hasProtocol_detComplexity P))

end IsFoolingSet

end CommunicationComplexity
