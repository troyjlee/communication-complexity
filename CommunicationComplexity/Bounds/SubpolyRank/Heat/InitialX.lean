import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialFock
import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialConst

/-!
# The first bound of (3.9): `‖X(0)‖ ≤ L^{0.12}`

Luo, §3.3, lines 423–428 of the source: `X(0) = f(0)²` with
`f(0) = ∑_{s=1}^{D} ζ^{s/2}/s! ⟨T_s, g^{⊗s}⟩`, so
`X(0) = ∑_{a,b ≤ D} ζ^{(a+b)/2}/(a! b!) ⟨T_a ⊗ T_b, g^{⊗(a+b)}⟩`, of norm at most
`∑_{a,b} ζ^{(a+b)/2}/(a! b!) √((a+b)!) B²` by (i) and `‖ev_s(Y)‖ ≤ √(s!) ‖Y‖`
(`norm_xH_zero_le`). The paper bounds this by `2D 3^{2D} ζ^D B² ≤ L^{0.12}`; here it is bounded
crudely by `D² D^{44D} B² ≤ D^{120000 D} = L^{3/25}`, for every `E ≥ 1`.

This uses only condition (i); the tensors need not be symmetric.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Initial

open MvPolynomial Finset

variable {n : ℕ} {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- `‖X(0)‖ ≤ ∑_{a,b} ζ^{a/2}/a! ζ^{b/2}/b! √((a+b)!) ‖T_a‖ ‖T_b‖`. -/
theorem norm_xH_zero_le (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) :
    ‖xH E Φ T 0‖ ≤ ∑ a ∈ Icc 1 (dD E), ∑ b ∈ Icc 1 (dD E),
      ((dD E : ℝ) ^ (20 * a) / a.factorial) * ((dD E : ℝ) ^ (20 * b) / b.factorial) *
        (√((a + b).factorial : ℝ) * (‖T a‖ * ‖T b‖)) := by
  rw [xH, xFock, fFock_zero, sq, Finset.sum_mul_sum, embH_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [embH_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [smul_mul_smul_comm, ev_mul_ev, embH_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← norm_tensT]
  exact mul_le_mul_of_nonneg_left (norm_embH_ev_le E _) (by positivity)

/-- **(3.9), first bound** (lines 427–428): under (i), `‖X(0)‖ ≤ L^{3/25}`. -/
theorem initialXStep_proof : InitialXStep := by
  intro E hE n μ _ Φ T hi
  set D := dD E with hDdef
  set x : ℝ := (D : ℝ) with hx
  have hx1 : 1 ≤ x := one_le_dD hE
  have hx20 : 20 ≤ x := twenty_le_dD hE
  have hB0 : 0 ≤ bB E := by rw [bB_eq]; positivity
  refine (norm_xH_zero_le E Φ T).trans ?_
  set K : ℝ := x ^ (20 * D) * x ^ (20 * D) * (x ^ (2 * (2 * D)) * (bB E * bB E)) with hK
  have hterm : ∀ a ∈ Icc 1 D, ∀ b ∈ Icc 1 D,
      ((D : ℝ) ^ (20 * a) / a.factorial) * ((D : ℝ) ^ (20 * b) / b.factorial) *
        (√((a + b).factorial : ℝ) * (‖T a‖ * ‖T b‖)) ≤ K := by
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
    obtain ⟨hb1, hb2⟩ := mem_Icc.mp hb
    have hTa := (hi a ha1 (by omega)).1
    have hTb := (hi b hb1 (by omega)).1
    have hca := coef_le hE ha2
    have hcb := coef_le hE hb2
    have hf : √((a + b).factorial : ℝ) ≤ x ^ (2 * (2 * D)) :=
      (sqrt_factorial_le hE (by omega)).trans (pow_le_pow_of_le hx1 (by omega))
    have hT : ‖T a‖ * ‖T b‖ ≤ bB E * bB E :=
      mul_le_mul hTa hTb (norm_nonneg _) hB0
    rw [hK]
    exact mul_le_mul (mul_le_mul hca hcb (coef_nonneg _ _) (by positivity))
      (mul_le_mul hf hT (by positivity) (by positivity)) (by positivity) (by positivity)
  calc ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D,
        ((D : ℝ) ^ (20 * a) / a.factorial) * ((D : ℝ) ^ (20 * b) / b.factorial) *
          (√((a + b).factorial : ℝ) * (‖T a‖ * ‖T b‖))
      ≤ ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D, K :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => hterm a ha b hb
    _ = x * (x * K) := by
        simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, hx]
    _ ≤ lL E ^ (3 / 25 : ℝ) := by
        rw [lL_rpow_x0, hK, bB_eq]
        have e1 : x * (x * (x ^ (20 * D) * x ^ (20 * D) * (x ^ (2 * (2 * D)) *
            (4 * x ^ (10 ^ 6 * E) * (4 * x ^ (10 ^ 6 * E)))))) =
            16 * x ^ (2 + 44 * D + 2 * 10 ^ 6 * E) := by ring
        have e2 : 16 * x ^ (2 + 44 * D + 2 * 10 ^ 6 * E) ≤
            x ^ (3 + 44 * D + 2 * 10 ^ 6 * E) := by
          rw [show 3 + 44 * D + 2 * 10 ^ 6 * E = (2 + 44 * D + 2 * 10 ^ 6 * E) + 1 by ring,
            pow_succ x]
          have h0 : 0 ≤ x ^ (2 + 44 * D + 2 * 10 ^ 6 * E) := by positivity
          have := mul_le_mul_of_nonneg_left (by linarith : (16 : ℝ) ≤ x) h0
          linarith
        have e3 : x ^ (3 + 44 * D + 2 * 10 ^ 6 * E) ≤ x ^ (120000 * D) :=
          pow_le_pow_of_le hx1 (by rw [hDdef, dD_eq]; omega)
        rw [e1]
        exact e2.trans e3

end CommunicationComplexity.SubpolyRank.Heat.Initial
