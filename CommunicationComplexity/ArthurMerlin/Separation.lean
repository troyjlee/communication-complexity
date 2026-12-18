import CommunicationComplexity.ArthurMerlin.Sizes

/-!
# A total Boolean function separating AM from MA

For every sufficiently large input length `N` per party, public AM uses a
logarithmic certificate with perfect completeness and soundness error at most
a quarter. Every public-coin MA protocol with error at most one third has
total cost Ω(N^(1/36)). All parameters are integers and the statement is
unconditional. The numerical constants are chosen for convenient padding.
-/

namespace CommunicationComplexity

theorem HasAMProtocol.mono_cost {X Y : Type*} {P : Problem X Y} {δ ε : ℝ} {c c' : ℕ}
    (h : HasAMProtocol P δ ε c) (hc : c ≤ c') : HasAMProtocol P δ ε c' := by
  obtain ⟨n, hn⟩ := h
  exact hn.hasAMProtocol (Nat.pow_le_pow_right (by decide) hc)

namespace ArthurMerlin

open Rows.Certificate Rows.Certificate.Sizes

private theorem scale_le (p : ℕ) (hp : 13 ≤ p) : 6 * (59 + 57 * p) + 2 ≤ 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih => rw [pow_succ]; omega

private theorem rows_suffice {p : ℕ} (hp : 13 ≤ p) {b : ℕ} (he : b = 2 ^ p) :
    2 * (b ^ 6 + 2) * Nat.clog 2 (bits (rows b) (cols b) (shares b) + 1) +
      (b ^ 6 + 1) ≤ rows b := by
  have hb : 0 < b := by rw [he]; positivity
  have hs : space b = 2 ^ (58 + 57 * p) := by
    rw [space, he, ← pow_mul, mul_comm p, pow_add]
  have hlog : Nat.clog 2 (bits (rows b) (cols b) (shares b) + 1) ≤ 59 + 57 * p := by
    apply Nat.clog_le_of_le_pow
    have h := (bits_le hb).trans_eq hs
    rw [show 59 + 57 * p = (58 + 57 * p) + 1 by omega, pow_succ]
    have : 0 < (2 : ℕ) ^ (58 + 57 * p) := by positivity
    omega
  have hd := Nat.one_le_pow 6 b hb
  calc
    _ ≤ 6 * b ^ 6 * (59 + 57 * p) + 2 * b ^ 6 :=
      Nat.add_le_add (Nat.mul_le_mul (by omega) hlog) (by omega)
    _ = (6 * (59 + 57 * p) + 2) * b ^ 6 := by ring
    _ ≤ b * b ^ 6 := Nat.mul_le_mul_right _ ((scale_le p hp).trans_eq he.symm)
    _ = rows b := by rw [rows, pow_succ b 6, mul_comm]

private theorem dyadic_size {N : ℕ} (hN : 2 ^ 1524 ≤ N) :
    ∃ p : ℕ, 13 ≤ p ∧ side (2 ^ p) ≤ N ∧ N < 2 ^ 228 * (2 ^ p) ^ 108 := by
  let p := (Nat.log 2 N - 120) / 108
  have hlo := Nat.le_log_of_pow_le (by decide : 1 < 2) hN
  have hn : N ≠ 0 := by
    exact ne_of_gt (lt_of_lt_of_le (by positivity : 0 < (2 : ℕ) ^ 1524) hN)
  refine ⟨p, by unfold p; omega, ?_, ?_⟩
  · rw [side, ← pow_mul, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 120 + p * 108 ≤ Nat.log 2 N by unfold p; omega)).trans (Nat.pow_log_le_self 2 hn)
  · rw [← pow_mul, ← pow_add]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold p; omega))

/-- The same total Boolean function has logarithmic AM and discrepancy
at most `2⁻ᵈ` with `d > (N/2^228)^(1/18)`, even after binary padding. -/
theorem total_discrepancy {N : ℕ} (hN : 2 ^ 1524 ≤ N) :
    ∃ F : (Fin N → Bool) → (Fin N → Bool) → Bool,
      HasAMProtocol (Problem.total F) 0 (1 / 4) (3 * Nat.clog 2 N) ∧
      ∃ d : ℕ, N < 2 ^ 228 * d ^ 18 ∧ ∃ ν, DiscBound (Problem.total F) ν ((2 ^ d : ℝ)⁻¹) := by
  obtain ⟨p, hp, hlo, hhi⟩ := dyadic_size hN
  let b := 2 ^ p
  have hb : 0 < b := by unfold b; positivity
  have hn : width b * bits (rows b) (cols b) (shares b) ≤ N := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (bits_le hb)).trans ((space_mul_width b).le.trans hlo)
  obtain ⟨F, ham, hdisc, _⟩ := finite_bounds
    (by unfold rows; positivity : 0 < rows b)
    (by unfold cols; positivity : 0 < cols b)
    (shares_suffice hb) (by unfold width; positivity : 0 < width b)
    hn (width_suffices hb) (cols_suffice hb) (rows_suffice hp rfl)
  refine ⟨F, ham.mono_cost ?_, b ^ 6, by rwa [← pow_mul], hdisc⟩
  apply Nat.clog_le_of_le_pow
  rw [mul_comm 3, pow_mul]
  exact (rectangles_le hb).trans (Nat.pow_le_pow_left
    (hlo.trans (Nat.le_pow_clog Nat.one_lt_two N)) 3)

/-- An asymmetric MA tradeoff, useful when either the proof or verification
budget is very small. -/
theorem total_product_bound {N : ℕ} (hN : 2 ^ 1524 ≤ N) :
    ∃ F : (Fin N → Bool) → (Fin N → Bool) → Bool,
      HasAMProtocol (Problem.total F) 0 (1 / 4) (3 * Nat.clog 2 N) ∧
      ∀ a c, HasMAProtocol (Problem.total F) (1 / 3) a c →
        N < 2 ^ 228 * (13 * (a + 1) * (c + 1)) ^ 18 := by
  obtain ⟨F, ham, d, hd, ν, hν⟩ := total_discrepancy hN
  refine ⟨F, ham, fun a c h => hd.trans_le ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (h.cost_of_discrepancy (fun _ _ => trivial) hν) _)

-- The constant comparison uses powers of two through exponent 288.
set_option exponentiation.threshold 512 in
private theorem cost_bound {N d a c : ℕ}
    (hN : N < 2 ^ 228 * d ^ 18) (h : 4 * d ≤ 13 * (a + c + 2) ^ 2) :
    N < (256 * (a + c + 2)) ^ 36 := by
  have hb : d ≤ 4 * (a + c + 2) ^ 2 := by omega
  calc
    _ < 2 ^ 228 * d ^ 18 := hN
    _ ≤ 2 ^ 228 * (4 * (a + c + 2) ^ 2) ^ 18 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = (2 ^ 228 * 4 ^ 18) * (a + c + 2) ^ 36 := by rw [mul_pow, ← pow_mul, mul_assoc]
    _ ≤ _ := by
      rw [mul_pow 256]
      exact Nat.mul_le_mul_right _ (by decide)

/-- **Total AM versus MA.** For every `N ≥ 2^1524`, some total function of two
`N`-bit inputs admits perfect-completeness AM of cost at most `3 ⌈log₂ N⌉` with
soundness error at most `1/4`. Every MA proof and interactive verifier of error
at most `1/3` have combined cost greater than `N^(1/36)/256 - 2`. -/
theorem total_separation {N : ℕ} (hN : 2 ^ 1524 ≤ N) :
    ∃ F : (Fin N → Bool) → (Fin N → Bool) → Bool,
      HasAMProtocol (Problem.total F) 0 (1 / 4) (3 * Nat.clog 2 N) ∧
      ∀ a c, HasMAProtocol (Problem.total F) (1 / 3) a c →
        N < (256 * (a + c + 2)) ^ 36 := by
  obtain ⟨F, ham, d, hd, ν, hν⟩ := total_discrepancy hN
  exact ⟨F, ham, fun _ _ h => cost_bound hd
    (h.total_cost_of_discrepancy (fun _ _ => trivial) hν)⟩

/-- **All bounds for one function.** For every `N ≥ 2^1524`, a single total
function of two `N`-bit inputs has perfect-completeness AM of cost at most
`3 ⌈log₂ N⌉` with soundness error at most `1/4`, has discrepancy at most `2⁻ᵈ`
under some distribution with `N < 2^228 d^18`, and satisfies both MA bounds:
every MA protocol of error at most `1/3` with `a` proof bits and `c` bits of
verification has `N < 2^228 (13(a+1)(c+1))^18` and `N < (256(a+c+2))^36`. -/
theorem total_bounds {N : ℕ} (hN : 2 ^ 1524 ≤ N) :
    ∃ F : (Fin N → Bool) → (Fin N → Bool) → Bool,
      HasAMProtocol (Problem.total F) 0 (1 / 4) (3 * Nat.clog 2 N) ∧
      (∃ d : ℕ, N < 2 ^ 228 * d ^ 18 ∧
        ∃ ν, DiscBound (Problem.total F) ν ((2 ^ d : ℝ)⁻¹)) ∧
      ∀ a c, HasMAProtocol (Problem.total F) (1 / 3) a c →
        N < 2 ^ 228 * (13 * (a + 1) * (c + 1)) ^ 18 ∧
        N < (256 * (a + c + 2)) ^ 36 := by
  obtain ⟨F, ham, d, hd, ν, hν⟩ := total_discrepancy hN
  refine ⟨F, ham, ⟨d, hd, ν, hν⟩, fun a c h => ⟨hd.trans_le ?_, cost_bound hd
    (h.total_cost_of_discrepancy (fun _ _ => trivial) hν)⟩⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (h.cost_of_discrepancy (fun _ _ => trivial) hν) _)

end ArthurMerlin
end CommunicationComplexity
