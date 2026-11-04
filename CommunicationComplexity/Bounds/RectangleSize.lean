import CommunicationComplexity.Nondeterministic.Cover
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The rectangle-size (counting) lower bound

Let `S` be a finite set of valid inputs with value `b`, and suppose every `b`-monochromatic
rectangle contains at most `M` points of `S`. Then every `b`-cover needs at least `|S| / M`
rectangles, so `|S| ≤ 2 ^ N_b(P) · M`. "At most `M` points of `S`" is phrased without
decidability: every subset of `S` lying inside the rectangle has at most `M` elements.

## Main results

* `card_le_mul_of_isCover`: `|S| ≤ k * M` for every `b`-cover by `k` rectangles;
* `card_le_two_pow_mul_of_hasCertificates`: `|S| ≤ 2 ^ c * M` whenever `b`-certificates of
  length `c` exist;
* `card_le_coverNumber_mul`: `|S| ≤ C_b(P) * M` for finite input types.
-/

namespace CommunicationComplexity

variable {X Y : Type*} {P : Problem X Y} {b : Bool} {S : Finset (X × Y)} {M : ℕ}

/-- **Counting bound.** Suppose `S` is a finite set of valid `b`-inputs and every subset of `S`
inside a `b`-monochromatic rectangle has at most `M` elements. Then every `b`-cover by `k`
rectangles has `|S| ≤ k * M`. -/
theorem card_le_mul_of_isCover
    (hM : ∀ (A : Set X) (B : Set Y), IsMonoRect P b A B →
      ∀ T ⊆ S, (∀ p ∈ T, p.1 ∈ A ∧ p.2 ∈ B) → T.card ≤ M)
    (hS : ∀ p ∈ S, p ∈ P.domain ∧ P.value p.1 p.2 = b)
    {k : ℕ} {R : Fin k → Set X × Set Y} (hR : IsCover P b R) : S.card ≤ k * M := by
  classical
  let part : Fin k → Finset (X × Y) := fun i => S.filter fun p => p.1 ∈ (R i).1 ∧ p.2 ∈ (R i).2
  have hsub : S ⊆ Finset.univ.biUnion part := by
    intro p hp
    obtain ⟨hv, hb⟩ := hS p hp
    obtain ⟨i, hx, hy⟩ := hR.covers p.1 p.2 hv hb
    simp only [part, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨i, hp, hx, hy⟩
  calc S.card ≤ (Finset.univ.biUnion part).card := Finset.card_le_card hsub
    _ ≤ ∑ i, (part i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, M := Finset.sum_le_sum fun i _ =>
        hM _ _ (hR.mono i) _ (Finset.filter_subset _ _) fun p hp => (Finset.mem_filter.1 hp).2
    _ = k * M := by simp

/-- Certificate form of the counting bound: `|S| ≤ 2 ^ c * M`. -/
theorem card_le_two_pow_mul_of_hasCertificates
    (hM : ∀ (A : Set X) (B : Set Y), IsMonoRect P b A B →
      ∀ T ⊆ S, (∀ p ∈ T, p.1 ∈ A ∧ p.2 ∈ B) → T.card ≤ M)
    (hS : ∀ p ∈ S, p ∈ P.domain ∧ P.value p.1 p.2 = b)
    {c : ℕ} (h : HasCertificates P b c) : S.card ≤ 2 ^ c * M := by
  obtain ⟨R, hR⟩ := hasCertificates_iff_hasCover.1 h
  exact card_le_mul_of_isCover hM hS hR

/-- Cover-number form of the counting bound: `|S| ≤ C_b(P) * M`. -/
theorem card_le_coverNumber_mul [Finite X] [Finite Y]
    (hM : ∀ (A : Set X) (B : Set Y), IsMonoRect P b A B →
      ∀ T ⊆ S, (∀ p ∈ T, p.1 ∈ A ∧ p.2 ∈ B) → T.card ≤ M)
    (hS : ∀ p ∈ S, p ∈ P.domain ∧ P.value p.1 p.2 = b) : S.card ≤ coverNumber P b * M := by
  obtain ⟨R, hR⟩ := hasCover_coverNumber P b
  exact card_le_mul_of_isCover hM hS hR

end CommunicationComplexity
