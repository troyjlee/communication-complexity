import CommunicationComplexity.Bounds.SubpolyRank.Heat.Reduction

/-!
# The constants (3.1) as powers of `D`

The parameters (3.1) of Luo (§3, lines 215–220 of the source) written as powers of `D = 20E`
with natural-number exponents, as the milestone-0 report recommends (`sec3-heat.md`, §4,
item 7): `R = D^{10⁶}`, `L = D^{10⁶ D}`, `B = 4 D^{10⁶ E}`, `ζ = D⁴⁰`,
`λ_u = D^{4·10⁶ D} D^{40(2D-u)}`, and the real powers of `L` that (3.9) uses. Everything here
holds for every `E ≥ 1` (so `D ≥ 20`); no "for large `D`" is needed.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Initial

theorem rR_eq (E : ℕ) : rR E = (dD E : ℝ) ^ (10 ^ 6) := rfl

theorem lL_eq (E : ℕ) : lL E = (dD E : ℝ) ^ (10 ^ 6 * dD E) := by
  unfold lL rR; rw [← pow_mul]

theorem bB_eq (E : ℕ) : bB E = 4 * (dD E : ℝ) ^ (10 ^ 6 * E) := by
  unfold bB rR; rw [← pow_mul]

theorem one_le_dD {E : ℕ} (hE : 1 ≤ E) : (1 : ℝ) ≤ dD E := by
  have := twenty_le_dD hE; linarith

theorem dD_pos {E : ℕ} (hE : 1 ≤ E) : (0 : ℝ) < dD E := by
  have := twenty_le_dD hE; linarith

theorem dD_eq (E : ℕ) : dD E = 20 * E := rfl

/-- `L^c = D^{10⁶ D c}`. -/
theorem lL_rpow (E : ℕ) (c : ℝ) :
    lL E ^ c = (dD E : ℝ) ^ (((10 ^ 6 * dD E : ℕ) : ℝ) * c) := by
  rw [lL_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]

/-- `L^{3/25} = D^{120000 D}`. -/
theorem lL_rpow_x0 (E : ℕ) : lL E ^ (3 / 25 : ℝ) = (dD E : ℝ) ^ (120000 * dD E) := by
  rw [lL_rpow, ← Real.rpow_natCast]
  congr 1
  push_cast; ring

/-- `L^{-7/10} = (D^{700000 D})⁻¹`. -/
theorem lL_rpow_p0 (E : ℕ) :
    lL E ^ (-(7 / 10) : ℝ) = ((dD E : ℝ) ^ (700000 * dD E))⁻¹ := by
  rw [lL_rpow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
  congr 1
  push_cast; ring

/-- `R^{-9D/10} = (D^{900000 D})⁻¹`. -/
theorem rR_rpow_omit (E : ℕ) :
    rR E ^ (-(9 * (dD E : ℝ) / 10)) = ((dD E : ℝ) ^ (900000 * dD E))⁻¹ := by
  rw [rR_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_neg (by positivity)]
  congr 1
  push_cast; ring

/-- For `s ≥ D` (in particular for `s > D`), `R^{-9s/10} ≤ R^{-9D/10}`. -/
theorem rR_rpow_le {E : ℕ} (hE : 1 ≤ E) {s : ℕ} (hs : dD E ≤ s) :
    rR E ^ (-(9 * (s : ℝ) / 10)) ≤ rR E ^ (-(9 * (dD E : ℝ) / 10)) := by
  have hR : 1 ≤ rR E := one_le_pow₀ (one_le_dD hE)
  apply Real.rpow_le_rpow_of_exponent_le hR
  have : (dD E : ℝ) ≤ s := by exact_mod_cast hs
  linarith

/-- `λ_u = D^{4·10⁶ D + 40(2D-u)}`. -/
theorem lam_eq (E u : ℕ) :
    lam E u = (dD E : ℝ) ^ (4 * 10 ^ 6 * dD E + 40 * (2 * dD E - u)) := by
  rw [lam, lL_eq, ← pow_mul, ← pow_add]
  congr 1
  ring

theorem lam_pos (E u : ℕ) (hE : 1 ≤ E) : 0 < lam E u := by
  rw [lam_eq]; exact pow_pos (dD_pos hE) _

/-- `L⁴ ≤ λ_u`. -/
theorem lL_four_le_lam {E : ℕ} (hE : 1 ≤ E) (u : ℕ) : lL E ^ 4 ≤ lam E u := by
  rw [lam]
  have : (1 : ℝ) ≤ (dD E : ℝ) ^ (40 * (2 * dD E - u)) := one_le_pow₀ (one_le_dD hE)
  have h4 : 0 ≤ lL E ^ 4 := by unfold lL rR; positivity
  nlinarith

/-- `x^a ≤ x^b` for `x ≥ 1`, `a ≤ b`. -/
theorem pow_le_pow_of_le {x : ℝ} (hx : 1 ≤ x) {a b : ℕ} (h : a ≤ b) : x ^ a ≤ x ^ b :=
  pow_le_pow_right₀ hx h

/-- `ζ^{s/2}/s! ≤ D^{20 k}` for `s ≤ k`. -/
theorem coef_le {E : ℕ} (hE : 1 ≤ E) {s k : ℕ} (hs : s ≤ k) :
    (dD E : ℝ) ^ (20 * s) / s.factorial ≤ (dD E : ℝ) ^ (20 * k) := by
  have h1 : (1 : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_pos s
  calc (dD E : ℝ) ^ (20 * s) / s.factorial ≤ (dD E : ℝ) ^ (20 * s) :=
        div_le_self (by positivity) h1
    _ ≤ _ := pow_le_pow_of_le (one_le_dD hE) (by omega)

theorem coef_nonneg (E s : ℕ) : 0 ≤ (dD E : ℝ) ^ (20 * s) / s.factorial := by positivity

/-- `√(k!) ≤ k! ≤ k^k ≤ D^{2k}` for `k ≤ 2D`. -/
theorem sqrt_factorial_le {E : ℕ} (hE : 1 ≤ E) {k : ℕ} (hk : k ≤ 2 * dD E) :
    √(k.factorial : ℝ) ≤ (dD E : ℝ) ^ (2 * k) := by
  have hD := twenty_le_dD hE
  have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have h2 : (k : ℝ) ≤ (dD E : ℝ) ^ 2 := by
    have : (k : ℝ) ≤ 2 * dD E := by exact_mod_cast hk
    nlinarith
  have h3 : (k : ℝ) ^ k ≤ ((dD E : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg k) h2 k
  rw [← pow_mul] at h3
  have h4 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc √(k.factorial : ℝ) ≤ k.factorial := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    _ ≤ _ := h1.trans h3

end CommunicationComplexity.SubpolyRank.Heat.Initial
