import CommunicationComplexity.Bounds.SubpolyRank.Heat.SharedBasic

/-!
# The bound on the correction `S`

`sharedSmallStep` proves the pinned step `SharedSmallStep` of `Heat/Pins.lean`: for all data,
`‖S‖ ≤ ‖X‖/100` in the normalized coordinates (Luo, §3.3, source lines 381–386, where the
constant is `o(1)`; the milestone-0 report computes it as about `5·10⁻²⁴` at `D = 20`, F22).
No hypothesis on `Φ`, `A` or `T` is used beyond the norm bound of the algebra built into
`HeatAlg`.

The proof follows the paper: `S = ∑_{h=1}^{D} ζ^{-h/2}/h! Σ_h(f, f)`, and for each `h`,
insertion (`fockSq_ins_le`, output degree at most `2D`), the bound `‖μ₀^{⊗h}‖ ≤ 4^h`
(`sqBound_mu0_pow`) and Lemma 3.2 (`lemma32`, with `deg f ≤ D`) give
`‖Σ_h(f, f)‖ ≤ ((2D)^h 16^h (D)_h²)^{1/2} ‖f²‖ ≤ D^{3h} ‖X‖`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat

open Shared

/-- **The bound on the shared correction** (source lines 383–386): `‖S‖ ≤ ‖X‖/100` for all
data. Per order `h`, insertion costs `(2D)^{h/2}`, `μ₀^{⊗h}` costs `4^h` (the norm bound of
the algebra), and Lemma 3.2 costs `(D)_h`; against `ζ^{-h/2} = D^{-20h}` each order contributes at
most `D^{-3}`, and the `D` orders at most `D^{-2} ≤ 1/400`. -/
theorem sharedSmallStep : SharedSmallStep := by
  intro E hE n A μ _ Φ T t
  set D := dD E with hDdef
  set f := fFock E Φ T t with hfdef
  have hf : f.totalDegree ≤ D := totalDegree_fFock E Φ T t
  have hD20 : 20 ≤ D := by rw [hDdef]; unfold dD; omega
  have hD : (20 : ℝ) ≤ D := by exact_mod_cast hD20
  have hX : ‖xH E Φ T t‖ ^ 2 = fockSq (f * f) := by
    rw [xH, norm_embH_sq E (totalDegree_xFock E Φ T t), xFock, sq]
  have hterm : ∀ h ∈ Finset.Icc 1 D,
      ‖embH E (sig A h f f)‖ ≤ (D : ℝ) ^ (3 * h) * ‖xH E Φ T t‖ := by
    intro h _
    have hdeg : (sig A h f f).totalDegree ≤ 2 * D :=
      (totalDegree_sig A h hf hf).trans (by omega)
    have h1 := fockSq_sig_le A h f f hdeg
    have h2 := lemma32 (fun _ : Unit => f) (fun _ : Unit => f) (fun _ => hf) (fun _ => hf) h h
    simp only [Fintype.sum_unique] at h2
    have h3 := sig_const_le hD20 h
    have h4 : ‖embH E (sig A h f f)‖ ^ 2 ≤ ((D : ℝ) ^ (3 * h) * ‖xH E Φ T t‖) ^ 2 := by
      calc ‖embH E (sig A h f f)‖ ^ 2 ≤ fockSq (sig A h f f) := norm_embH_sq_le E _
        _ ≤ ((2 * D : ℕ) : ℝ) ^ h * 16 ^ h *
              ∑ k : Fin h → Fin n, ∑ k' : Fin h → Fin n, fockSq (dw k f * dw k' f) := h1
        _ ≤ ((2 * D : ℕ) : ℝ) ^ h * 16 ^ h *
              (((D.descFactorial h : ℝ) * (D.descFactorial h : ℝ)) * fockSq (f * f)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ ((D : ℝ) ^ (3 * h)) ^ 2 * fockSq (f * f) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h3 (fockSq_nonneg _)
        _ = ((D : ℝ) ^ (3 * h) * ‖xH E Φ T t‖) ^ 2 := by rw [mul_pow, hX]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h4
  have hS : sH E A Φ T t = ∑ h ∈ Finset.Icc 1 D,
      ((D : ℝ) ^ (20 * h) * h.factorial)⁻¹ • embH E (sig A h f f) := by
    rw [sH, sFock_eq, embH_sum]
    exact Finset.sum_congr rfl fun h _ => embH_smul E _ _
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hDpos : (0 : ℝ) < D := by linarith
  calc ‖sH E A Φ T t‖ ≤ ∑ h ∈ Finset.Icc 1 D,
        ‖((D : ℝ) ^ (20 * h) * h.factorial)⁻¹ • embH E (sig A h f f)‖ := by
        rw [hS]; exact norm_sum_le _ _
    _ ≤ ∑ h ∈ Finset.Icc 1 D, ((D : ℝ) ^ (20 * h) * h.factorial)⁻¹ *
          ((D : ℝ) ^ (3 * h) * ‖xH E Φ T t‖) := by
        refine Finset.sum_le_sum fun h hh => ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hterm h hh) (by positivity)
    _ ≤ ∑ h ∈ Finset.Icc 1 D, ((D : ℝ) ^ 3)⁻¹ * ‖xH E Φ T t‖ := by
        refine Finset.sum_le_sum fun h hh => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (coeff_le hD1 (Finset.mem_Icc.mp hh).1) (norm_nonneg _)
    _ = (D : ℝ) * ((D : ℝ) ^ 3)⁻¹ * ‖xH E Φ T t‖ := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
    _ ≤ ‖xH E Φ T t‖ / 100 := by
        have : (D : ℝ) * ((D : ℝ) ^ 3)⁻¹ ≤ 1 / 100 := by
          rw [show (D : ℝ) * ((D : ℝ) ^ 3)⁻¹ = ((D : ℝ) ^ 2)⁻¹ by field_simp]
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          nlinarith
        have hx := norm_nonneg (xH E Φ T t)
        nlinarith

end CommunicationComplexity.SubpolyRank.Heat
