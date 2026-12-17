import CommunicationComplexity.ArthurMerlin.Separation
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A family in AM outside MA

The communication classes allow arbitrary fixed polynomial bounds in the
binary logarithm of input length. The construction in fact rules out each
such MA bound at every sufficiently large length.
-/

namespace CommunicationComplexity

open Filter Topology

theorem HasAMProtocol.mono_error {X Y : Type*} {P : Problem X Y} {δ ε δ' ε' : ℝ} {c : ℕ}
    (h : HasAMProtocol P δ ε c) (hd : δ ≤ δ') (he : ε ≤ ε') : HasAMProtocol P δ' ε' c := by
  obtain ⟨n, μ, accept, hc, herr⟩ := h
  refine ⟨n, μ, accept, hc, fun x y hp => (herr x y hp).trans ?_⟩
  cases P.value x y <;> simp [hd, he]

namespace ArthurMerlin

/-- A Boolean function, total on pairs of bit strings of each length. -/
abbrev Family := (N : ℕ) → (Fin N → Bool) → (Fin N → Bool) → Bool

/-- Public-coin AM with a polylogarithmic rectangle index. -/
def InAM (F : Family) : Prop :=
  ∃ C k : ℕ, ∀ᶠ N in atTop,
    HasAMProtocol (Problem.total (F N)) (1 / 3) (1 / 3) (C * Nat.clog 2 N ^ k)

/-- MA with a polylogarithmic combined proof and verification cost. -/
def InMA (F : Family) : Prop :=
  ∃ C k : ℕ, ∀ᶠ N in atTop,
    ∃ a c, a + c ≤ C * Nat.clog 2 N ^ k ∧ HasMAProtocol (Problem.total (F N)) (1 / 3) a c

/-- Every fixed polynomial in the ceiling binary logarithm is eventually sublinear. -/
theorem eventually_polylog_lt (C k : ℕ) :
    ∀ᶠ N in atTop, C * Nat.clog 2 N ^ k < N := by
  have ht : Tendsto (fun r : ℕ => ((2 * C : ℕ) : ℝ) * ((r : ℝ) ^ k / 2 ^ r))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)).const_mul
        ((2 * C : ℕ) : ℝ)
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [eventually_gt_atTop (2 ^ r₀), eventually_gt_atTop 1] with N hN hN'
  let r := Nat.clog 2 N
  have hr : r₀ < r := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hN
  have hsmall : 2 * C * r ^ k < 2 ^ r := by
    have h := hr₀ r hr.le
    change ((2 * C : ℕ) : ℝ) * ((r : ℝ) ^ k / 2 ^ r) < 1 at h
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h
    exact_mod_cast h
  have hpow : 2 ^ r = 2 ^ (r - 1) * 2 := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ r by omega), pow_succ]
  have hlo : 2 ^ (r - 1) < N := Nat.pow_pred_clog_lt_self Nat.one_lt_two hN'
  rw [hpow, mul_assoc] at hsmall
  change C * r ^ k < N
  omega

/-- One family with logarithmic perfect-completeness AM for which every fixed
polylogarithmic MA budget fails at all sufficiently large input lengths. -/
theorem eventually_hard_family :
    ∃ F : Family,
      (∀ᶠ N in atTop, HasAMProtocol (Problem.total (F N)) 0 (1 / 4) (3 * Nat.clog 2 N)) ∧
      ∀ C k : ℕ, ∀ᶠ N in atTop, ∀ a c, HasMAProtocol (Problem.total (F N)) (1 / 3) a c →
        C * Nat.clog 2 N ^ k < a + c := by
  have hex (N : ℕ) : ∃ f : (Fin N → Bool) → (Fin N → Bool) → Bool, 2 ^ 1704 ≤ N →
      HasAMProtocol (Problem.total f) 0 (1 / 4) (3 * Nat.clog 2 N) ∧
      ∀ a c, HasMAProtocol (Problem.total f) (1 / 3) a c →
        N < (1024 * (a + c + 2)) ^ 36 := by
    by_cases hn : 2 ^ 1704 ≤ N
    · obtain ⟨f, hf⟩ := total_separation hn
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ _ => false, fun h => (hn h).elim⟩
  choose F hF using hex
  refine ⟨F, (eventually_ge_atTop _).mono (fun N hN => (hF N hN).1), fun C k => ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ 1704), eventually_gt_atTop 1,
    eventually_polylog_lt ((1024 * (C + 2)) ^ 36) (k * 36)] with N hN hN' hsmall
  intro a c h
  by_contra! hcost
  have hlog : 1 ≤ Nat.clog 2 N ^ k := Nat.one_le_pow _ _ (Nat.clog_pos Nat.one_lt_two hN')
  have hupper : a + c + 2 ≤ (C + 2) * Nat.clog 2 N ^ k := by rw [add_mul]; omega
  refine (lt_irrefl N) (((hF N hN).2 a c h).trans_le ?_)
  calc
    _ ≤ (1024 * ((C + 2) * Nat.clog 2 N ^ k)) ^ 36 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hupper) _
    _ ≤ N := by rw [← mul_assoc, mul_pow, ← pow_mul]; exact hsmall.le

/-- **AM is not contained in MA, even on total Boolean functions.** -/
theorem exists_inAM_not_inMA : ∃ F : Family, InAM F ∧ ¬ InMA F := by
  obtain ⟨F, ham, hma⟩ := eventually_hard_family
  refine ⟨F, ⟨3, 1, ham.mono (fun N h => ?_)⟩, ?_⟩
  · rw [pow_one]
    exact h.mono_error (by norm_num) (by norm_num)
  · rintro ⟨C, k, h⟩
    obtain ⟨N, ⟨a, c, hc, ha⟩, hl⟩ := (h.and (hma C k)).exists
    exact (hl a c ha).not_ge hc

end ArthurMerlin
end CommunicationComplexity
