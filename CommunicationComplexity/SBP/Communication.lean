import CommunicationComplexity.SBP.MerlinArthur
import CommunicationComplexity.SBP.Sizes

/-!
# A total SBP communication separation at every sufficiently large length

The encoding has length at most 224 ℓ¹¹. The table for each of the two
copies uses a polynomial number of columns. The resulting input length
is at most 2⁸⁰ ℓ⁵⁵ per party, including room for both copies.
-/

namespace CommunicationComplexity.SBP

open Index

variable {N L : ℕ}

private theorem binary_lift {f : Bits (Fin L) → Bool} {α : ℝ} {d : ℕ}
    (hl : 0 < L) (hn : 2 * width (128 * L) * L ≤ N)
    (hα : 1 / (2 * (L : ℝ)) ≤ α) (hu : HasSBPQueryAt (total f) α 4)
    (W : Witness (total f) d (36 / 25)) (hd : d ≤ L) :
    ∃ F G : Bits (Fin N) → Bits (Fin N) → Bool,
      HasSBPProtocol (Problem.total F) (6 * Nat.clog 2 N) ∧
      HasSBPProtocol (Problem.total G) (6 * Nat.clog 2 N) ∧
      ∀ k, (HasSBPProtocol (Problem.total (fun x y => F x y && G x y)) k ∨
        HasSBPProtocol (Problem.total (copies F)) k) → 8 * d ≤ k + 5 := by
  let q := 128 * L
  let M := width q
  have hq : 64 ≤ q := by unfold q; omega
  have hm : 16 ≤ M := by
    have h : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ (by omega)
    unfold M width rate
    omega
  change 2 * M * L ≤ N at hn
  have hMN : M ≤ N := by nlinarith
  have hLN : 2 * L ≤ N := by nlinarith
  have hlog : 4 ≤ Nat.clog 2 N := by
    exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (show 2 ^ 3 < N by omega)
  have hM := hMN.trans (Nat.le_pow_clog Nat.one_lt_two N)
  have hα' : (2 ^ Nat.clog 2 N : ℝ)⁻¹ ≤ α := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast hLN.trans (Nat.le_pow_clog Nat.one_lt_two N))).trans hα
  have hp := (upper hu hM hα').mono (show Nat.clog 2 N + (Nat.clog 2 N + 1) * 4 ≤
    6 * Nat.clog 2 N by omega)
  let : NeZero M := ⟨by omega⟩
  have hc : 2 ^ (M * L) * 2 ^ (M * L) ≤ 2 ^ N := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by linarith)
  have hx : Fintype.card (Addr (Fin L) M × Addr (Fin L) M) ≤ 2 ^ N := by
    simp only [Addr, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have h : M ^ L ≤ 2 ^ (M * L) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    exact (Nat.mul_le_mul h h).trans hc
  have hy : Fintype.card (Table (Fin L) M × Table (Fin L) M) ≤ 2 ^ N := by
    simpa only [Table, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ← pow_mul] using hc
  obtain ⟨F, G, hF, hG, h⟩ := binary_copies hp hx hy
  exact ⟨F, G, hF, hG, fun k hk => copies_cost W hq
    (by rw [Fintype.card_sum, Fintype.card_fin]; unfold q; omega)
    (by rw [Fintype.card_sum, Fintype.card_fin]; omega) (h k hk)⟩

private theorem space {ℓ : ℕ} (hℓ : 0 < ℓ) :
    2 * width (128 * Counting.length ℓ) * Counting.length ℓ ≤ 2 ^ 80 * ℓ ^ 55 := by
  have hl := Counting.length_le hℓ
  calc
    _ = 2 ^ 40 * Counting.length ℓ ^ 5 := by unfold width rate; ring
    _ ≤ 2 ^ 40 * (224 * ℓ ^ 11) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
    _ ≤ _ := by
      rw [mul_pow, ← pow_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)

private theorem scale (hN : 2 ^ 465 ≤ N) :
    ∃ ℓ : ℕ, 128 ≤ ℓ ∧ 2 ^ 80 * ℓ ^ 55 ≤ N ∧ N < 2 ^ 135 * ℓ ^ 55 := by
  let p := (Nat.log 2 N - 80) / 55
  have hlo := Nat.le_log_of_pow_le Nat.one_lt_two hN
  have hn : N ≠ 0 := by omega
  refine ⟨2 ^ p, Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 7 ≤ p by unfold p; omega), ?_, ?_⟩
  · rw [← pow_mul, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show 80 + p * 55 ≤ Nat.log 2 N by
      unfold p; omega)).trans (Nat.pow_log_le_self 2 hn)
  · rw [← pow_mul, ← pow_add]
    exact (Nat.lt_pow_succ_log_self Nat.one_lt_two N).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold p; omega))

/-- **Total SBP communication is not closed under intersection.** At
every sufficiently large length the same pair of functions witnesses
both intersection hardness and independent-copy hardness. -/
theorem communication_bounds (hN : 2 ^ 465 ≤ N) :
    ∃ F G : Bits (Fin N) → Bits (Fin N) → Bool,
      HasSBPProtocol (Problem.total F) (6 * Nat.clog 2 N) ∧
      HasSBPProtocol (Problem.total G) (6 * Nat.clog 2 N) ∧
      ∀ k, (HasSBPProtocol (Problem.total (fun x y => F x y && G x y)) k ∨
        HasSBPProtocol (Problem.total (copies F)) k) → N < (64 * k) ^ 55 := by
  obtain ⟨ℓ, hℓ, hlo, hhi⟩ := scale hN
  have hp : 0 < ℓ := by omega
  let : NeZero ℓ := ⟨hp.ne'⟩
  have hl : ℓ ≤ Counting.length ℓ :=
    (show ℓ ≤ ℓ ^ 2 by nlinarith).trans (Counting.length_ge ℓ)
  have hα : 1 / (2 * (Counting.length ℓ : ℝ)) ≤ 1 / ((ℓ : ℝ) + Counting.checks ℓ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show ℓ + Counting.checks ℓ ≤ 2 * Counting.length ℓ by
      have := Counting.checks_le ℓ; omega)
  obtain ⟨F, G, hF, hG, h⟩ := binary_lift (hp.trans_le hl) ((space hp).trans hlo)
    hα (Counting.answer_upper ℓ) (Counting.total_witness (by omega)) (by omega)
  refine ⟨F, G, hF, hG, fun k hk => hhi.trans_le ?_⟩
  have he := h k hk
  calc
    _ ≤ 2 ^ 135 * (8 * k) ^ 55 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : ℓ ≤ 8 * k) _)
    _ ≤ _ := by
      rw [mul_pow, mul_pow 64, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)

/-- **One total function in SBP with hard intersection and hard MA
verification.** The product estimate applies to asymmetric MA budgets. -/
theorem communication_separation (hN : 2 ^ 465 ≤ N) :
    ∃ F : Bits (Fin N) → Bits (Fin N) → Bool,
      HasSBPProtocol (Problem.total F) (6 * Nat.clog 2 N) ∧
      (∀ k, HasSBPProtocol (Problem.total (copies F)) k → N < (64 * k) ^ 55) ∧
      ∀ a c, HasMAProtocol (Problem.total F) (1 / 3) a c →
        N < (4736 * (a + 1) * (c + 1)) ^ 55 := by
  obtain ⟨F, _, hF, _, h⟩ := communication_bounds hN
  refine ⟨F, hF, fun k hk => h k (.inr hk), fun a c hc => ?_⟩
  exact (h _ (.inr hc.sbp_copies)).trans_eq (congrArg (fun x : ℕ => x ^ 55) (by ring))

/-- The MA product bound also gives the usual combined cost lower bound. -/
theorem communication_total_cost (hN : 2 ^ 465 ≤ N) :
    ∃ F : Bits (Fin N) → Bits (Fin N) → Bool,
      HasSBPProtocol (Problem.total F) (6 * Nat.clog 2 N) ∧
      ∀ a c, HasMAProtocol (Problem.total F) (1 / 3) a c →
        N < (35 * (a + c + 2)) ^ 110 := by
  obtain ⟨F, hF, _, hm⟩ := communication_separation hN
  refine ⟨F, hF, fun a c h => (hm a c h).trans_le ?_⟩
  rw [show 110 = 2 * 55 by decide, pow_mul]
  apply Nat.pow_le_pow_left
  have hprod : 4 * (a + 1) * (c + 1) ≤ (a + c + 2) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - c)]
  nlinarith

end CommunicationComplexity.SBP
