import CommunicationComplexity.Bounds.RectangleSize

/-!
# Fooling sets

A `b`-fooling set for a promised problem is a finite set of valid inputs with value `b`. Any two
distinct elements must have a cross pair that is **valid** and has value `!b`. A
`b`-monochromatic rectangle contains at most one element of a `b`-fooling set. By the counting
bound, every `b`-cover therefore has at least `|S|` rectangles, and `⌈log₂ |S|⌉ ≤ N_b(P)`.

## Main results

* `IsFoolingSet.card_le_one`: a `b`-rectangle meets a `b`-fooling set in at most one point;
* `IsFoolingSet.card_le_of_isCover`, `IsFoolingSet.card_le_two_pow`,
  `IsFoolingSet.clog_card_le_certComplexity`.
-/

namespace CommunicationComplexity

variable {X Y : Type*} {P : Problem X Y} {b : Bool} {S : Finset (X × Y)}

/-- `S` is a `b`-fooling set for `P`. Its elements are valid inputs with value `b`, and for
distinct `p, q ∈ S` one of the cross pairs `(p.1, q.2)`, `(q.1, p.2)` is valid with value
`!b`. -/
structure IsFoolingSet (P : Problem X Y) (b : Bool) (S : Finset (X × Y)) : Prop where
  /-- Elements are valid inputs with value `b`. -/
  mem : ∀ p ∈ S, p ∈ P.domain ∧ P.value p.1 p.2 = b
  /-- Distinct elements are separated by a valid cross pair with value `!b`. -/
  fool : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
    ((p.1, q.2) ∈ P.domain ∧ P.value p.1 q.2 = !b) ∨
      ((q.1, p.2) ∈ P.domain ∧ P.value q.1 p.2 = !b)

namespace IsFoolingSet

/-- A `b`-monochromatic rectangle contains at most one element of a `b`-fooling set. -/
theorem card_le_one (hS : IsFoolingSet P b S) {A : Set X} {B : Set Y} (hR : IsMonoRect P b A B)
    {T : Finset (X × Y)} (hTS : T ⊆ S) (hT : ∀ p ∈ T, p.1 ∈ A ∧ p.2 ∈ B) : T.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  by_contra hne
  rcases hS.fool p (hTS hp) q (hTS hq) hne with ⟨hv, hb⟩ | ⟨hv, hb⟩
  · exact Bool.not_ne_self b (hb.symm.trans (hR p.1 (hT p hp).1 q.2 (hT q hq).2 hv))
  · exact Bool.not_ne_self b (hb.symm.trans (hR q.1 (hT q hq).1 p.2 (hT p hp).2 hv))

/-- Every `b`-cover has at least `|S|` rectangles. -/
theorem card_le_of_isCover (hS : IsFoolingSet P b S) {k : ℕ} {R : Fin k → Set X × Set Y}
    (hR : IsCover P b R) : S.card ≤ k := by
  simpa using card_le_mul_of_isCover (M := 1)
    (fun _ _ hAB _ hTS hT => hS.card_le_one hAB hTS hT) hS.mem hR

theorem card_le_two_pow (hS : IsFoolingSet P b S) {c : ℕ} (h : HasCertificates P b c) :
    S.card ≤ 2 ^ c := by
  obtain ⟨R, hR⟩ := hasCertificates_iff_hasCover.1 h
  exact hS.card_le_of_isCover hR

/-- **Fooling-set lower bound**: `⌈log₂ |S|⌉ ≤ N_b(P)`. -/
theorem clog_card_le_certComplexity [Finite X] [Finite Y] (hS : IsFoolingSet P b S) :
    Nat.clog 2 S.card ≤ certComplexity P b :=
  Nat.clog_le_of_le_pow (hS.card_le_two_pow (hasCertificates_certComplexity P b))

end IsFoolingSet

end CommunicationComplexity
