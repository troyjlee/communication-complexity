import CommunicationComplexity.SBP.Communication
import CommunicationComplexity.ArthurMerlin.Classes

/-!
# Total communication families in SBP

The logarithm is taken in the common input length per party. The two
functions in the intersection use the very same input spaces.
-/

namespace CommunicationComplexity.SBP

open Filter ArthurMerlin

/-- Public-coin SBP communication with polylogarithmic cost, including
the logarithm of the inverse acceptance threshold. -/
def InSBP (F : Family) : Prop :=
  ∃ C k : ℕ, ∀ᶠ N in atTop,
    HasSBPProtocol (Problem.total (F N)) (C * Nat.clog 2 N ^ k)

/-- The same total family witnesses both separations. Every fixed
polylogarithmic budget fails at all sufficiently large lengths. -/
theorem communication_hard_family :
    ∃ F G : Family, InSBP F ∧ InSBP G ∧
      (∀ C k : ℕ, ∀ᶠ N in atTop,
        ¬ HasSBPProtocol (Problem.total (fun x y => F N x y && G N x y))
          (C * Nat.clog 2 N ^ k)) ∧
      (∀ C k : ℕ, ∀ᶠ N in atTop, ∀ a c, HasMAProtocol (Problem.total (F N)) (1 / 3) a c →
        C * Nat.clog 2 N ^ k < a + c) := by
  have hex (N : ℕ) : ∃ F G : Bits (Fin N) → Bits (Fin N) → Bool, 2 ^ 465 ≤ N →
      HasSBPProtocol (Problem.total F) (6 * Nat.clog 2 N) ∧
      HasSBPProtocol (Problem.total G) (6 * Nat.clog 2 N) ∧
      ∀ t, (HasSBPProtocol (Problem.total (fun x y => F x y && G x y)) t ∨
        HasSBPProtocol (Problem.total (copies F)) t) → N < (64 * t) ^ 55 := by
    by_cases h : 2 ^ 465 ≤ N
    · obtain ⟨F, G, hh⟩ := communication_bounds h
      exact ⟨F, G, fun _ => hh⟩
    exact ⟨fun _ _ => false, fun _ _ => false, fun hn => (h hn).elim⟩
  choose F G h using hex
  refine ⟨F, G, ⟨6, 1, ?_⟩, ⟨6, 1, ?_⟩, fun C k => ?_, fun C k => ?_⟩
  · filter_upwards [eventually_ge_atTop (2 ^ 465)] with N hN
    rw [pow_one]
    exact (h N hN).1
  · filter_upwards [eventually_ge_atTop (2 ^ 465)] with N hN
    rw [pow_one]
    exact (h N hN).2.1
  · filter_upwards [eventually_ge_atTop (2 ^ 465),
      eventually_polylog_lt ((64 * C) ^ 55) (k * 55)] with N hN hsmall
    intro ht
    have hh := (h N hN).2.2 _ (.inl ht)
    rw [← mul_assoc, mul_pow, ← pow_mul] at hh
    exact (not_lt.mpr hsmall.le) hh
  · filter_upwards [eventually_ge_atTop (2 ^ 465), eventually_gt_atTop 1,
      eventually_polylog_lt ((4736 * (C + 1) ^ 2) ^ 55) (k * 2 * 55)] with N hN hn hsmall
    intro a c ha
    by_contra! hc
    have hl : 1 ≤ Nat.clog 2 N ^ k := Nat.one_le_pow _ _ (Nat.clog_pos Nat.one_lt_two hn)
    have hb : a + c + 1 ≤ (C + 1) * Nat.clog 2 N ^ k := by rw [add_mul]; omega
    have hu : 64 * (74 * (a + 1) * (c + 1)) ≤
        4736 * ((C + 1) * Nat.clog 2 N ^ k) ^ 2 := by
      refine le_trans (b := 4736 * (a + c + 1) ^ 2) (by nlinarith)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
    refine (not_le.mpr ((h N hN).2.2 _ (.inr ha.sbp_copies))) ?_
    refine le_trans (Nat.pow_le_pow_left hu _) ?_
    rw [mul_pow (C + 1), ← mul_assoc, ← pow_mul, mul_pow, ← pow_mul]
    exact hsmall.le

/-- **SBP communication is not closed under intersection on total functions.** -/
theorem communication_not_closed_under_intersection :
    ∃ F G : Family, InSBP F ∧ InSBP G ∧ ¬ InSBP (fun N x y => F N x y && G N x y) := by
  obtain ⟨F, G, hF, hG, hh, _⟩ := communication_hard_family
  refine ⟨F, G, hF, hG, ?_⟩
  rintro ⟨C, k, h⟩
  obtain ⟨_, ht, hn⟩ := (h.and (hh C k)).exists
  exact hn ht

/-- **SBP is not contained in MA, even for total communication problems.** -/
theorem exists_inSBP_not_inMA : ∃ F : Family, InSBP F ∧ ¬ InMA F := by
  obtain ⟨F, _, hF, _, _, hh⟩ := communication_hard_family
  refine ⟨F, hF, ?_⟩
  rintro ⟨C, k, h⟩
  obtain ⟨_, ⟨a, c, hac, ha⟩, hn⟩ := (h.and (hh C k)).exists
  exact (hn a c ha).not_ge hac

end CommunicationComplexity.SBP
