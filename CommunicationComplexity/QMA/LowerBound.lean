import CommunicationComplexity.QMA.Hyperbola

/-!
# QMA communication lower bound for a private encoding

Here b is one quarter of the number of inner product coordinates and t
is the loss in the number of raw bits needed to simulate a marginal.
The bound uses the sum of proof length and communication.
-/

namespace CommunicationComplexity.QMA
open SBP SBP.Counting
noncomputable section

variable {ℓ L a b c t r n q : ℕ}

private theorem scale (ht : 1 ≤ t) (hℓ : 2^30 * t^2 ≤ ℓ) :
    ∃ r : ℕ, t ≤ r ∧ 2^30 * r^2 ≤ ℓ ∧ ℓ ≤ 2^32 * r^2 := by
  let r := Nat.sqrt (ℓ / 2^30)
  have hr : t ≤ r := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by decide)).mpr
    (by rw [← sq, mul_comm]; exact hℓ))
  have h₁ := (Nat.le_div_iff_mul_le (by decide : 0 < 2^30)).mp (Nat.sqrt_le (ℓ / 2^30))
  have h₂ := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^30)).mp (Nat.lt_succ_sqrt (ℓ / 2^30))
  change r * r * 2^30 ≤ ℓ at h₁
  change ℓ < (r+1) * (r+1) * 2^30 at h₂
  exact ⟨r, hr, by nlinarith, by nlinarith [Nat.mul_le_mul_left r (ht.trans hr)]⟩

private theorem cost_cases (hb : 1 ≤ b) (ht : 1 ≤ t) (hu : ℓ ≤ 2^32 * r^2)
    (hq : a + 1 ≤ q) (hn : b * n ≤ 192 * (a+1) * q)
    (hs : ℓ ≤ 64*t*n ∨ r * (a+1) ≤ 2*t*n) :
    b * ℓ ≤ (2^26 * t * q)^2 := by
  rcases hs with hs | hs
  · calc
      _ ≤ 64 * t * (b*n) := by simpa only [mul_assoc, mul_left_comm, mul_comm]
          using Nat.mul_le_mul_left b hs
      _ ≤ 64 * t * (192 * q * q) := Nat.mul_le_mul_left _ (hn.trans
        (Nat.mul_le_mul_right q (Nat.mul_le_mul_left 192 hq)))
      _ ≤ _ := by
        rw [mul_pow, mul_pow]
        have hc : 64 * 192 * t ≤ (2^26)^2 * t^2 := by nlinarith
        convert Nat.mul_le_mul_right (q^2) hc using 1
        ring
  · have hbr : b * r ≤ 384 * t * q := by
      refine Nat.le_of_mul_le_mul_left (c := a+1) ?_ (by omega)
      calc
        _ = b * (r * (a+1)) := by ring
        _ ≤ b * (2*t*n) := Nat.mul_le_mul_left _ hs
        _ = 2*t*(b*n) := by ring
        _ ≤ 2*t*(192*(a+1)*q) := Nat.mul_le_mul_left _ hn
        _ = _ := by ring
    calc
      _ ≤ b^2 * (2^32 * r^2) := Nat.mul_le_mul (by nlinarith) hu
      _ = 2^32 * (b*r)^2 := by ring
      _ ≤ 2^32 * (384*t*q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbr _)
      _ ≤ _ := by
        simp only [mul_pow, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))

/-- Any exact encoding of the counting promise whose d-bit marginals
expose at most t*d raw bits, up to t*d ≤ ℓ/32, has a hard total lift.
In particular the cost is Ω(√(bℓ)/t) for b logarithmic in the length. -/
theorem lower_bound {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {run : Word (ℓ ^ 2) → Ω → Word L} {f : Word L → Bool}
    (hh : Honest (problem ℓ) (total f) run)
    (hp : ∀ d, t * d ≤ ℓ / 32 → Private (problem ℓ) run d (t * d))
    (ht : 1 ≤ t) (hℓ : 2^30 * t^2 ≤ ℓ) (hb : 1 ≤ b) (hb' : b ≤ ℓ)
    (hL : 6 * L ≤ 2 ^ b) (h : HasQMAProtocol (lift b f) a c) :
    b * ℓ ≤ (2^26 * t * (a+c+1))^2 := by
  obtain ⟨r, hr, hl, hu⟩ := scale ht hℓ
  have hℓt : 32*t ≤ ℓ := by nlinarith
  let q := a+c+1
  let k := 32*(a+1)
  have hq : a+1 ≤ q := by unfold q; omega
  by_cases hk : k ≤ ℓ
  · let n := 6*k*q / b
    have hn : b*n ≤ 192*(a+1)*q := by
      unfold n k
      exact (Nat.mul_div_le _ _).trans (le_of_eq (by ring))
    refine cost_cases hb ht hu hq hn ?_
    by_cases hd : t * (n+1) ≤ ℓ / 32
    · have hcost : 6 * k * q ≤ b * (n+1) := (Nat.lt_mul_div_succ _ hb).le
      obtain ⟨g, hg, hg'⟩ := raw_polynomial hh (hp _ hd) (by omega) hL
        (Nat.succ_pos _) (by unfold k; omega) hcost h
      obtain ⟨P, hP, hs⟩ := smoothing hg hg' (by omega)
        (by unfold k at hk; omega) hk (by unfold k; omega)
      have hdeg := (degree_lower hs (ht.trans hr) hl).trans_le hP
      have hr' : t ≤ r * (a+1) := hr.trans (by nlinarith)
      have hn' : t ≤ t*n := Nat.le_mul_of_pos_right _ (by
        by_contra! h0
        rw [Nat.eq_zero_of_le_zero h0, zero_add, mul_one] at hdeg
        omega)
      rw [mul_add t, mul_one] at hdeg
      right
      rw [mul_assoc]
      omega
    · left
      have hn' : t ≤ t*n := Nat.le_mul_of_pos_right _ (by
        by_contra! h0
        rw [Nat.eq_zero_of_le_zero h0, zero_add, mul_one] at hd
        omega)
      rw [mul_add, mul_one] at hd
      rw [mul_assoc]
      omega
  · have hle : ℓ ≤ 2^26 * t * q := by
      have hl' : ℓ ≤ 32 * q := by unfold k at hk; omega
      exact hl'.trans (Nat.mul_le_mul_right _ (by omega))
    rw [sq]
    exact Nat.mul_le_mul (hb'.trans hle) hle

end
end CommunicationComplexity.QMA
