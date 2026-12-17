import CommunicationComplexity.QMA.Lengths
import CommunicationComplexity.SBP.Weight.Scale

/-!
# Logarithmic SBP and a fourth-root QMA bound for total functions

The private weight encoding has six-bit tests and O(l² log³ l) bits.
After ordinary inner-product lifting, N = O(l² log⁴ l) bits per side
suffice. All witnesses for the encoding hypotheses are constructed here.
-/

namespace CommunicationComplexity.QMA
open Filter SBP

/-- The same encoding meets every weaker componentwise budget. -/
theorem weight_encodings {p j e : ℕ} (hp : 2 ≤ p) (hj : 3 ≤ j) :
    Encodings 16384 6 p j e := by
  refine ⟨by decide, by decide, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨f, Ω, i, ne, run, α, hL, hh, hpr, hs, hα⟩ := Weight.certificate hm
  refine ⟨Weight.length m, f, Ω, i, ne, run, α, hL, ?_, hh, hpr, ?_, hα⟩
  · exact (Weight.length_le hm).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hp))
        (Nat.pow_le_pow_right hm hj))
  · obtain ⟨ha, n, μ, T, ht, hg⟩ := hs
    have h := Nat.one_le_pow e m hm
    exact ⟨ha, n, μ, T, fun r hr => (ht r hr).trans (by omega), hg⟩

/-- **Unconditional total-function bound.** SBP cost O(log N) and
QMA cost Ω((N/log² N)^(1/4)), for all sufficiently large N. -/
theorem weight_bounds : Bounds 1 4 2 :=
  (weight_encodings (p := 2) (j := 3) (e := 0) le_rfl le_rfl).bounds (by decide) (by decide)

/-- In particular the three earlier target tradeoffs hold without
assuming the existence of packed or grid encodings. -/
theorem target_bounds : Bounds 1 6 1 ∧ Bounds 2 4 3 ∧ Bounds 1 4 4 :=
  ⟨packed (weight_encodings (by decide) le_rfl),
    field_grid (weight_encodings le_rfl (by decide)),
    boolean_grid (weight_encodings le_rfl (by decide))⟩

/-- Explicit constants for every binary input length from 2^256 on.
Here N is the number of bits held by each party. -/
theorem weight_communication_bounds {N : ℕ} (hN : 2^256 ≤ N) :
    ∃ F : Word N → Word N → Bool, HasSBPProtocol (Problem.total F) (26 * Nat.clog 2 N) ∧
      ∀ a c, HasQMAProtocol F a c → N < (2^35 * (a+c+1))^4 * Nat.clog 2 N ^ 2 := by
  let b := Nat.clog 2 N
  have hb : 256 ≤ b := (Nat.le_log_of_pow_le Nat.one_lt_two hN).trans (Nat.log_le_clog _ _)
  obtain ⟨m, hm, hmb, hbℓ, hlo, hhi⟩ := Weight.scale hN (show 4 ≤ 4 by decide)
  obtain ⟨f, Ω, i, ne, run, α, hL, hh, hp, hs, hα⟩ := Weight.certificate (show 1 ≤ m by omega)
  have hℓ : 2^30*6^2 ≤ 2^m := (show 2^30*6^2 ≤ 2^36 by decide).trans
    (Nat.pow_le_pow_right (by decide) hm)
  have hfit : (4*b+1) * Weight.length m ≤ N := by
    calc
      _ ≤ 5*b * (16384*(2^m)^2*b^3) := Nat.mul_le_mul (by omega)
        ((Weight.length_le (by omega)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmb _)))
      _ = (5*16384)*b^4*(2^m)^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (show 5*16384 ≤ 2^17 by decide))).trans hlo
  have hlen : 6 * Weight.length m ≤ 2^b :=
    (Nat.mul_le_mul_right _ (show 6 ≤ 4*b+1 by omega)).trans
      (hfit.trans (Nat.le_pow_clog Nat.one_lt_two N))
  have ha : (2^b : ℝ)⁻¹ ≤ α := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (show 2 * Weight.length m ≤ 2^b by omega))).trans hα
  obtain ⟨F, hu, hq⟩ := binary_bounds hh hp (by decide) hℓ (show 1 ≤ b by omega) hbℓ
    hlen le_rfl hfit hs ha
  refine ⟨F, hu.mono (show b + (4*b+1+1)*6 ≤ 26*b by omega), fun a c h => hhi.trans_le ?_⟩
  calc
    _ = 2^23 * (b * 2^m)^2 * b^2 := by change 2^23*b^4*(2^m)^2 = _; ring
    _ ≤ 2^23 * ((2^26*6*(a+c+1))^2)^2 * b^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hq a c h) _))
    _ ≤ _ := by
      rw [← pow_mul (2^26*6*(a+c+1)), mul_pow (2^26*6), mul_pow (2^35), ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end CommunicationComplexity.QMA
