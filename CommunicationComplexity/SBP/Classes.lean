import CommunicationComplexity.SBP.Padding
import CommunicationComplexity.ArthurMerlin.Classes

/-!
# Total SBP query complexity is not closed under intersection

The bound is measured in the actual number of variables, which is `2N`
for two copies. The two easy families each ignore one block.
-/

namespace CommunicationComplexity.SBP

open Filter

/-- Total Boolean families decidable by SBP trees of polylogarithmic depth. -/
def InQuerySBP {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (F : ∀ n, Bits (ι n) → Bool) : Prop :=
  ∃ C k : ℕ, ∀ᶠ n in atTop,
    HasSBPQuery (total (F n)) (C * Nat.clog 2 (Fintype.card (ι n)) ^ k)

/-- Two independent copies of the same total function give a separation
at every sufficiently large length, for every fixed polylogarithmic budget. -/
theorem hard_family :
    ∃ F : ∀ N, Bits (Fin N) → Bool,
      (∀ᶠ N in atTop, HasSBPQuery (total (F N)) 4) ∧
      ∀ C k : ℕ, ∀ᶠ N in atTop,
        ¬ HasSBPQuery (both (total (F N))) (C * Nat.clog 2 (N + N) ^ k) := by
  have hex (N : ℕ) : ∃ f : Bits (Fin N) → Bool, 224 * 8 ^ 11 ≤ N →
      HasSBPQuery (total f) 4 ∧
      ∀ c, HasSBPQuery (both (total f)) c → N < (64 * c) ^ 11 := by
    by_cases hN : 224 * 8 ^ 11 ≤ N
    · obtain ⟨f, α, _, h, hl⟩ := Counting.total_separation hN
      exact ⟨f, fun _ => ⟨⟨α, h⟩, hl⟩⟩
    · exact ⟨fun _ => false, fun h => (hN h).elim⟩
  choose F hf using hex
  refine ⟨F, (eventually_ge_atTop _).mono (fun N h => (hf N h).1), fun C k => ?_⟩
  obtain ⟨n₀, hs⟩ := eventually_atTop.1
    (ArthurMerlin.eventually_polylog_lt (2 * (64 * C) ^ 11) (k * 11))
  filter_upwards [eventually_ge_atTop (224 * 8 ^ 11), eventually_ge_atTop n₀] with N hN hn
  intro h
  have hh := (hf N hN).2 _ h
  have ht := hs (N + N) (by omega)
  rw [mul_assoc] at ht
  rw [← mul_assoc, mul_pow, ← pow_mul] at hh
  omega

/-- **Failure of intersection closure on total functions in the query model.**
The two families are easy on their shared domain, while their pointwise
conjunction is outside SBP query complexity. -/
theorem not_closed_under_intersection :
    ∃ F G : ∀ N, Bits (Fin N ⊕ Fin N) → Bool,
      InQuerySBP F ∧ InQuerySBP G ∧ ¬ InQuerySBP (fun N z => F N z && G N z) := by
  obtain ⟨f, heasy, hhard⟩ := hard_family
  let F := fun N (z : Bits (Fin N ⊕ Fin N)) => f N (z ∘ Sum.inl)
  let G := fun N (z : Bits (Fin N ⊕ Fin N)) => f N (z ∘ Sum.inr)
  refine ⟨F, G, ⟨4, 0, heasy.mono ?_⟩, ⟨4, 0, heasy.mono ?_⟩, ?_⟩
  · rintro N ⟨α, h⟩
    rw [pow_zero, mul_one]
    exact ⟨α, h.of_reindex Sum.inl (fun _ _ => trivial) (fun _ _ => rfl)⟩
  · rintro N ⟨α, h⟩
    rw [pow_zero, mul_one]
    exact ⟨α, h.of_reindex Sum.inr (fun _ _ => trivial) (fun _ _ => rfl)⟩
  · rintro ⟨C, k, h⟩
    obtain ⟨N, ⟨α, ht⟩, hn⟩ := (h.and (hhard C k)).exists
    rw [Fintype.card_sum, Fintype.card_fin] at ht
    exact hn ⟨α, ht.of_reindex id (fun _ _ => trivial) (fun _ _ => rfl)⟩

end CommunicationComplexity.SBP
