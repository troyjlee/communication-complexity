import CommunicationComplexity.QMA.Smoothing
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

/-!
# Chebyshev extrapolation along a hyperbola

The product at the two biases s exp(u) and s exp(-u) is a polynomial
in cosh(u). Pairing the terms (i,j) and (j,i) realizes it in the
Chebyshev basis with degree at most the original degree.
-/

namespace CommunicationComplexity.QMA
open Finset Polynomial Polynomial.Chebyshev Real
noncomputable section

variable {ℓ a k r d : ℕ}

def hyperbola (P : ℝ[X]) (s : ℝ) : ℝ[X] :=
  ∑ i ∈ range (P.natDegree + 1), ∑ j ∈ range (P.natDegree + 1),
    C (P.coeff i * s ^ i * (P.coeff j * s ^ j)) * T ℝ ((i : ℤ) - j)

theorem hyperbola_degree (P : ℝ[X]) (s : ℝ) :
    (hyperbola P s).natDegree ≤ P.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi =>
    natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_T]
  rw [mem_range] at hi hj
  omega

theorem hyperbola_eval (P : ℝ[X]) (s u : ℝ) :
    (hyperbola P s).eval (cosh u) = P.eval (s * exp u) * P.eval (s * exp (-u)) := by
  let f (i : ℕ) := P.coeff i * (s * exp u) ^ i
  let g (i : ℕ) := P.coeff i * (s * exp (-u)) ^ i
  let I := range (P.natDegree + 1)
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, (f i * g j + f j * g i) / 2 := by
      simp only [hyperbola, eval_finsetSum, eval_mul, eval_C, T_real_cosh]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [f, g, cosh_eq, Int.cast_sub, Int.cast_natCast, sub_mul, neg_sub,
        Real.exp_sub, Real.exp_nat_mul, Real.exp_neg, mul_pow, inv_pow, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [eval_eq_sum_range (s * exp u), eval_eq_sum_range (s * exp (-u))]
      simp only [← sum_div, sum_add_distrib, ← mul_sum, ← sum_mul]
      change ((∑ i ∈ I, f i) * (∑ j ∈ I, g j) +
        (∑ i ∈ I, f i) * (∑ j ∈ I, g j)) / 2 = (∑ i ∈ I, f i) * (∑ j ∈ I, g j)
      ring

private theorem cosh_upper {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp x := by
  rw [cosh_eq]
  linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]

private theorem cosh_lower (x : ℝ) (hx : 0 ≤ x) : 1 + (x/2)^2 ≤ cosh x := by
  have he := cosh_two_mul (x/2)
  rw [show 2 * (x/2) = x by ring] at he
  have hs := Real.self_le_sinh_iff.mpr (show 0 ≤ x / 2 by positivity)
  nlinarith [one_le_cosh (x/2)]

private theorem interval_image (hr : 1 ≤ r) (hℓ : 2^30 * r^2 ≤ ℓ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    131072 ≤ 1 + 2^20 * (r : ℝ)^2 * (cosh (1 / r) - x) ∧
    64 * (1 + 2^20 * (r : ℝ)^2 * (cosh (1 / r) - x)) ≤ ℓ := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hℓ' : (2 : ℝ)^30 * r^2 ≤ ℓ := by exact_mod_cast hℓ
  have hl : (1 / (r : ℝ) / 2)^2 ≤ cosh (1 / r) - x := by
    linarith [hx.2, cosh_lower (1 / r) (by positivity)]
  have hu : cosh (1 / (r : ℝ)) ≤ 3 := by
    refine (cosh_upper (by positivity)).trans ((Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le)
    exact one_div_le_one_div_of_le zero_lt_one hr' |>.trans (by norm_num)
  constructor
  · have h := mul_le_mul_of_nonneg_left hl (sq_nonneg (r : ℝ))
    rw [show (r : ℝ)^2 * (1 / r / 2)^2 = 1 / 4 by field_simp; ring] at h
    linarith
  · have h := mul_le_mul_of_nonneg_left (show cosh (1 / (r : ℝ)) - x ≤ 4 by
        linarith [hx.1]) (sq_nonneg (r : ℝ))
    nlinarith

/-- A polynomial bounded far from 1 cannot grow too much at 1. -/
theorem extrapolate (hr : 1 ≤ r) (hℓ : 2^30 * r^2 ≤ ℓ)
    {R : ℝ[X]} (hd : R.natDegree ≤ r * (a + 1)) {B : ℝ} (hb : 0 < B)
    (h : ∀ t : ℝ, 131072 ≤ t → 64 * t ≤ ℓ → |R.eval t| ≤ B) :
    R.eval 1 ≤ B * 3 ^ (a + 1) := by
  let δ : ℝ := 1 / r
  let A : ℝ[X] := C 1 + C (2^20 * (r : ℝ)^2) * (C (cosh δ) - X)
  let Q := C (1/B) * R.comp A
  have he (x : ℝ) : Q.eval x = 1/B * R.eval (1 + 2^20 * (r : ℝ)^2 * (cosh δ - x)) := by
    simp only [Q, A, eval_mul, eval_C, eval_comp, eval_add, eval_sub, eval_X]
  have hq : Q.natDegree ≤ r * (a+1) := by
    have ha : A.natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)))
      simp
    exact (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans
      ((Nat.mul_le_mul hd ha).trans (by simp)))
  have hI (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |Q.eval x| ≤ 1 := by
    obtain ⟨hl, hu⟩ := interval_image hr hℓ hx
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < 1 / B)]
    exact (mul_le_mul_of_nonneg_left (h _ hl hu) (by positivity)).trans
      (by rw [one_div, inv_mul_cancel₀ hb.ne'])
  have hc := eval_iterate_derivative_le_of_forall_abs_le_one (k := 0)
    (one_le_cosh δ) (degree_le_of_natDegree_le hq) hI
  simp only [Function.iterate_zero_apply, he, sub_self, mul_zero, add_zero,
    T_real_cosh, Int.cast_natCast] at hc
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [show (↑(r * (a+1)) : ℝ) * δ = ↑(a+1 : ℕ) by
    unfold δ; rw [Nat.cast_mul]; field_simp] at hc
  have hu : cosh ↑(a+1 : ℕ) ≤ 3 ^ (a+1) := by
    refine (cosh_upper (by positivity)).trans (le_trans ?_
      (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _))
    rw [← Real.exp_nat_mul, mul_one]
  rw [one_div, inv_mul_le_iff₀ hb] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hu hb.le)

private theorem far_product {P : ℝ[X]} (h : Smooth ℓ a k P)
    (hℓ : 32 ≤ ℓ) {t : ℝ} (hl : 131072 ≤ t) (hu : 64 * t ≤ ℓ) :
    |(hyperbola P (32 / ℓ)).eval t| ≤ 16 * (2 ^ a)^2 * 3 ^ k := by
  let u := arcosh t
  have he : cosh u = t := cosh_arcosh (by linarith)
  have hn : 0 ≤ u := arcosh_nonneg (by linarith)
  have hz : 1 ≤ exp u := one_le_exp_iff.mpr hn
  have hn' : exp (-u) ≤ 1 := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    linarith
  have hm : 131072 ≤ exp u := by linarith [cosh_eq u]
  have hM : 32 * exp u ≤ ℓ := by linarith [cosh_eq u, Real.exp_pos (-u)]
  have hℓ' : (32 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hpos : (0 : ℝ) < ℓ := by linarith
  have hh := h.2 (32 / ℓ * exp u) ⟨by positivity, by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; linarith⟩ (by
    rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne']; linarith)
  have hs := h.1 (32 / ℓ * exp (-u)) ⟨by positivity, by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; linarith⟩ (by
    rw [Real.exp_neg]
    field_simp
    linarith)
  rw [← he, hyperbola_eval, abs_mul, abs_of_nonneg (le_trans (by positivity) hh.1)]
  refine (mul_le_mul hh.2 hs (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

private theorem amplification (a : ℕ) :
    16 * ((2 : ℝ) ^ a)^2 * 3 ^ (32 * (a+1)) * 3 ^ (a+1) <
      (2 ^ (32 * (a+1)) / 2) ^ 2 := by
  have hc : (256 * (3 : ℝ)^32 * 3) ^ (a+1) < ((2^32)^2) ^ (a+1) :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have h₁ : 64 * ((2 : ℝ)^a)^2 ≤ 256^(a+1) := by
    rw [← pow_mul, mul_comm a 2, pow_mul, pow_succ (256 : ℝ) a]
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2^2)
      (show (2 : ℝ)^2 ≤ 256 by norm_num) a
    linarith [show (0 : ℝ) ≤ 256^a by positivity]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ (3^32)^(a+1) * 3^(a+1) by positivity)
  rw [mul_pow, mul_pow, ← pow_mul ((2:ℝ)^32), mul_comm 2 (a+1), pow_mul ((2:ℝ)^32)] at hc
  rw [pow_mul (3:ℝ), pow_mul (2:ℝ)]
  rw [div_pow, lt_div_iff₀ (by norm_num)]
  refine lt_of_le_of_lt ?_ hc
  convert h₂ using 1 <;> ring

/-- The two separated ranges of biases force degree larger than r(a+1). -/
theorem degree_lower {P : ℝ[X]} (h : Smooth ℓ a (32 * (a+1)) P)
    (hr : 1 ≤ r) (hℓ : 2^30 * r^2 ≤ ℓ) : r * (a+1) < P.natDegree := by
  by_contra! hd
  have h32 : 32 ≤ ℓ := by nlinarith
  have hpos : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hy := (h.2 (32 / ℓ) ⟨by positivity, (div_le_iff₀ hpos).mpr
    (by rw [one_mul]; exact_mod_cast h32)⟩ (by rw [mul_div_cancel₀ _ hpos.ne'])).1
  have he := extrapolate hr hℓ ((hyperbola_degree P (32/ℓ)).trans hd)
    (by positivity) (fun _ => far_product h h32)
  have hc := hyperbola_eval P (32/ℓ) 0
  rw [Real.cosh_zero, neg_zero, Real.exp_zero, mul_one, ← sq] at hc
  rw [hc] at he
  exact (amplification a).not_ge ((pow_le_pow_left₀ (by positivity) hy 2).trans he)

end
end CommunicationComplexity.QMA
