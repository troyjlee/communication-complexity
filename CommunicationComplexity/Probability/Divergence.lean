import CommunicationComplexity.Information.Interfaces
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Divergences between finite distributions

This file develops the distances and divergences of `INFORMATION_COMPLEXITY_PLAN.md`, Stage 2b,
for distributions `p q : FinDist α`. Below, `h²` is `FinDist.hellingerSq`, `tv` is
`FinDist.tvDist` and `D(p‖q)` is `FinDist.klDiv`, the Kullback–Leibler divergence in bits.
`I(p, q)` is the mutual information `I(B; Θ)` of the bit mixture `bitMix p q`, the
Jensen–Shannon divergence of `p` and `q`.

## Main definitions

* `FinDist.klDiv p q = ∑ₐ p a · log₂ (p a / q a)`. Its value is meaningful only when the support
  of `p` lies in that of `q`, and every theorem about it assumes this.

## Main results

* Hellinger basics: `hellingerSq_nonneg`, `hellingerSq_le_one`, `hellingerSq_self`,
  `hellingerSq_comm`, and `two_mul_hellingerSq_eq_sum_sq`: `2 h²(p, q) = ∑ₐ (√p a − √q a)²`.
* `hellinger_triangle`: `√h²(p, r) ≤ √h²(p, q) + √h²(q, r)`, and the squared form
  `hellingerSq_le_two_mul_add`: `h²(p, r) ≤ 2 (h²(p, q) + h²(q, r))`.
* `tvDist_sq_le_two_mul_hellingerSq`: `tv(p, q)² ≤ 2 h²(p, q)`, and
  `sub_le_tvDist`: `p(S) − q(S) ≤ tv(p, q)`.
* `hellingerSq_cutPaste`: for a factored family `P u v τ = a u τ · b v τ` with `a, b ≥ 0`,
  `h²(P₀₀, P₁₁) = h²(P₀₁, P₁₀)`.
* `mutualInfo_bitMix_eq`: `I(p, q) = H(m) − (H(p) + H(q)) / 2`, where `m = (p + q) / 2` is the
  law of the sample; `mutualInfo_bitMix_eq_klDiv`: `I(p, q) = (D(p‖m) + D(q‖m)) / 2`; and
  `mutualInfo_bitMix_ge_hellingerSq`: `I(p, q) ≥ h²(p, q) / 2`.
* `klDiv_nonneg` (Gibbs), `klDiv_ge_hellingerSq`: `D(p‖q) ≥ 2 h²(p, q)`, and Pinsker's
  inequality `tvDist_sq_le_klDiv`: `tv(p, q)² ≤ (ln 2 / 2) · D(p‖q)`.

## Proof ideas

* Hellinger: `√(p q) = √p √q`, so `2 h²` is the squared Euclidean distance between `√p` and
  `√q`. The triangle inequality is Minkowski's, through Cauchy–Schwarz
  (`Real.sum_mul_le_sqrt_mul_sqrt`).
* `tv² ≤ 2 h²`: Cauchy–Schwarz on `|p − q| = |√p − √q| (√p + √q)`, with
  `∑ (√p + √q)² = 4 − 2 h² ≤ 4`.
* The bit mixture: `H(B, Θ) = 1 + (H(p) + H(q)) / 2` by direct computation, `H(B) = 1`, and
  `H(B | Θ) = H(B, Θ) − H(Θ)` by the chain rule. Writing `D(p‖m)` as cross-entropy minus
  entropy gives the Jensen–Shannon form.
* `D(p‖q) ≥ 2 h²`: termwise, `p ln (p / q) ≥ 2 (p − √(p q))` by `ln x ≥ 1 − 1/x` at
  `x = √p / √q`; summing gives `ln 2 · D ≥ 2 h²`, and `ln 2 < 1`.
* Pinsker: termwise, `3 (p − q)² ≤ (2 p + 4 q) (p ln (p / q) − p + q)`. For `p, q > 0` this is
  `3 (t − 1)² ≤ (2 t + 4) (t ln t − t + 1)` at `t = p / q`, proved by the mean value theorem: the
  derivative of the difference is `4 ((t + 1) ln t − 2 (t − 1))`, which has the sign of `t − 1`
  because its own derivative `ln t + 1/t − 1` is nonnegative. Cauchy–Schwarz then gives
  `(∑ |p − q|)² ≤ (∑ (2 p + 4 q) / 3) · ln 2 · D = 2 ln 2 · D`. This replaces the two-point
  reduction of the plan and needs no case analysis on events.

No statement or proof relies on `x / 0 = 0`, `log 0 = 0` or `√` of a negative number. Ratios
`p a / q a` are only evaluated where `q a > 0`; the terms with `p a = 0` vanish by `0 · x = 0`.
-/

namespace CommunicationComplexity

namespace FinDist

open Real

variable {α T : Type*} [Fintype α] [Fintype T]

/-! ### Hellinger distance -/

/-- `2 h²(p, q) = ∑ₐ (√p a − √q a)²`: twice the squared Hellinger distance is the squared
Euclidean distance between `√p` and `√q`. -/
theorem two_mul_hellingerSq_eq_sum_sq (p q : FinDist α) :
    2 * hellingerSq p q = ∑ a, (√(p.prob a) - √(q.prob a)) ^ 2 := by
  have h : ∀ a, (√(p.prob a) - √(q.prob a)) ^ 2 =
      p.prob a + q.prob a - 2 * √(p.prob a * q.prob a) := by
    intro a
    rw [sub_sq, Real.sq_sqrt (p.nonneg a), Real.sq_sqrt (q.nonneg a),
      Real.sqrt_mul (p.nonneg a)]
    ring
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    p.sum_eq_one, q.sum_eq_one, ← Finset.mul_sum, hellingerSq]
  ring

/-- The squared Hellinger distance is nonnegative: `∑ₐ √(p a · q a) ≤ 1`. -/
theorem hellingerSq_nonneg (p q : FinDist α) : 0 ≤ hellingerSq p q := by
  have h := two_mul_hellingerSq_eq_sum_sq p q
  have : 0 ≤ ∑ a, (√(p.prob a) - √(q.prob a)) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  linarith

/-- The squared Hellinger distance is at most `1`. -/
theorem hellingerSq_le_one (p q : FinDist α) : hellingerSq p q ≤ 1 := by
  rw [hellingerSq]
  have : 0 ≤ ∑ a, √(p.prob a * q.prob a) := Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _
  linarith

/-- The squared Hellinger distance of a distribution to itself is `0`. -/
theorem hellingerSq_self (p : FinDist α) : hellingerSq p p = 0 := by
  rw [hellingerSq, Finset.sum_congr rfl fun a _ => Real.sqrt_mul_self (p.nonneg a),
    p.sum_eq_one, sub_self]

/-- The squared Hellinger distance is symmetric. -/
theorem hellingerSq_comm (p q : FinDist α) : hellingerSq p q = hellingerSq q p := by
  rw [hellingerSq, hellingerSq, Finset.sum_congr rfl fun a _ => by rw [mul_comm]]

/-- **Triangle inequality.** `h = √h²` is a metric: `√h²(p, r) ≤ √h²(p, q) + √h²(q, r)`. -/
theorem hellinger_triangle (p q r : FinDist α) :
    Real.sqrt (hellingerSq p r) ≤ Real.sqrt (hellingerSq p q) + Real.sqrt (hellingerSq q r) := by
  -- `2 h²(p, r) = 2 h²(p, q) + 2 h²(q, r) + 2 ∑ (√p − √q) (√q − √r)`.
  have hpr : 2 * hellingerSq p r = 2 * hellingerSq p q + 2 * hellingerSq q r +
      2 * ∑ a, (√(p.prob a) - √(q.prob a)) * (√(q.prob a) - √(r.prob a)) := by
    rw [two_mul_hellingerSq_eq_sum_sq, two_mul_hellingerSq_eq_sum_sq,
      two_mul_hellingerSq_eq_sum_sq, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  -- Cauchy–Schwarz for the cross term.
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun a => √(p.prob a) - √(q.prob a)) (fun a => √(q.prob a) - √(r.prob a))
  rw [← two_mul_hellingerSq_eq_sum_sq, ← two_mul_hellingerSq_eq_sum_sq,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hcs
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hx := Real.sq_sqrt (hellingerSq_nonneg p q)
  have hy := Real.sq_sqrt (hellingerSq_nonneg q r)
  have hcross : √2 * √(hellingerSq p q) * (√2 * √(hellingerSq q r)) =
      2 * (√(hellingerSq p q) * √(hellingerSq q r)) := by
    calc √2 * √(hellingerSq p q) * (√2 * √(hellingerSq q r))
        = (√2 * √2) * (√(hellingerSq p q) * √(hellingerSq q r)) := by ring
      _ = 2 * (√(hellingerSq p q) * √(hellingerSq q r)) := by rw [h2]
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith

/-- The squared form of the triangle inequality: `h²(p, r) ≤ 2 (h²(p, q) + h²(q, r))`. -/
theorem hellingerSq_le_two_mul_add (p q r : FinDist α) :
    hellingerSq p r ≤ 2 * (hellingerSq p q + hellingerSq q r) := by
  have h : ∑ a, (√(p.prob a) - √(r.prob a)) ^ 2 ≤
      ∑ a, 2 * ((√(p.prob a) - √(q.prob a)) ^ 2 + (√(q.prob a) - √(r.prob a)) ^ 2) :=
    Finset.sum_le_sum fun a _ => by
      nlinarith [sq_nonneg (√(p.prob a) - 2 * √(q.prob a) + √(r.prob a))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← two_mul_hellingerSq_eq_sum_sq,
    ← two_mul_hellingerSq_eq_sum_sq, ← two_mul_hellingerSq_eq_sum_sq] at h
  linarith

/-! ### Total variation -/

/-- **Total variation versus Hellinger.** `tv(p, q)² ≤ 2 h²(p, q)`. -/
theorem tvDist_sq_le_two_mul_hellingerSq (p q : FinDist α) :
    tvDist p q ^ 2 ≤ 2 * hellingerSq p q := by
  -- Cauchy–Schwarz on `|p − q| = |√p − √q| (√p + √q)`.
  have hcs : (∑ a, |p.prob a - q.prob a|) ^ 2 ≤
      (∑ a, (√(p.prob a) - √(q.prob a)) ^ 2) * ∑ a, (√(p.prob a) + √(q.prob a)) ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ => sq_nonneg _)
      (fun a _ => sq_nonneg _) fun a _ => le_of_eq ?_
    rw [sq_abs, ← mul_pow]
    congr 1
    linear_combination -Real.sq_sqrt (p.nonneg a) + Real.sq_sqrt (q.nonneg a)
  -- `∑ (√p + √q)² = 4 − 2 h²`.
  have hsum : ∑ a, (√(p.prob a) + √(q.prob a)) ^ 2 = 4 - 2 * hellingerSq p q := by
    have h : ∀ a, (√(p.prob a) + √(q.prob a)) ^ 2 =
        p.prob a + q.prob a + 2 * √(p.prob a * q.prob a) := by
      intro a
      rw [add_sq, Real.sq_sqrt (p.nonneg a), Real.sq_sqrt (q.nonneg a),
        Real.sqrt_mul (p.nonneg a)]
      ring
    rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, Finset.sum_add_distrib,
      p.sum_eq_one, q.sum_eq_one, ← Finset.mul_sum, hellingerSq]
    ring
  rw [← two_mul_hellingerSq_eq_sum_sq, hsum] at hcs
  have hh := hellingerSq_nonneg p q
  rw [tvDist, div_pow, div_le_iff₀ (by norm_num)]
  nlinarith

/-- An event has probability under `p` at most `tv(p, q)` more than under `q`. -/
theorem sub_le_tvDist (p q : FinDist α) (S : Set α) :
    p.eventMass S - q.eventMass S ≤ tvDist p q := by
  classical
  rw [eventMass_eq_sum_ite, eventMass_eq_sum_ite, ← Finset.sum_sub_distrib, tvDist]
  have h : ∀ a, ((if a ∈ S then p.prob a else 0) - if a ∈ S then q.prob a else 0) ≤
      (|p.prob a - q.prob a| + (p.prob a - q.prob a)) / 2 := by
    intro a
    split_ifs
    · linarith [le_abs_self (p.prob a - q.prob a)]
    · linarith [neg_abs_le (p.prob a - q.prob a)]
  calc _ ≤ ∑ a, (|p.prob a - q.prob a| + (p.prob a - q.prob a)) / 2 :=
        Finset.sum_le_sum fun a _ => h a
    _ = (∑ a, |p.prob a - q.prob a|) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, p.sum_eq_one,
          q.sum_eq_one, sub_self, add_zero]

/-! ### Cut-and-paste -/

/-- `√(x y (z w)) = √x √y (√z √w)` for `x, y, z ≥ 0`. -/
private theorem sqrt_mul_mul_mul {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (w : ℝ) :
    √(x * y * (z * w)) = √x * √y * (√z * √w) := by
  rw [Real.sqrt_mul (mul_nonneg hx hy), Real.sqrt_mul hx, Real.sqrt_mul hz]

/-- **Cut-and-paste.** In a factored family `P u v τ = a u τ · b v τ` with `a, b ≥ 0`,
`h²(P₀₀, P₁₁) = h²(P₀₁, P₁₀)`: termwise, `√(a₀ b₀ · a₁ b₁) = √(a₀ b₁ · a₁ b₀)`. -/
theorem hellingerSq_cutPaste (P : Bool → Bool → FinDist T) (a b : Bool → T → ℝ)
    (ha : ∀ u τ, 0 ≤ a u τ) (hb : ∀ v τ, 0 ≤ b v τ)
    (hP : ∀ u v τ, (P u v).prob τ = a u τ * b v τ) :
    hellingerSq (P false false) (P true true) = hellingerSq (P false true) (P true false) := by
  rw [hellingerSq, hellingerSq]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [hP]
  rw [sqrt_mul_mul_mul (ha _ _) (hb _ _) (ha _ _), sqrt_mul_mul_mul (ha _ _) (hb _ _) (ha _ _)]
  ring

/-! ### Kullback–Leibler divergence -/

/-- The Kullback–Leibler divergence `D(p‖q) = ∑ₐ p a · log₂ (p a / q a)`, in bits.

The value is meaningful only when the support of `p` lies in that of `q`
(`∀ a, q a = 0 → p a = 0`); otherwise the sum contains terms `p a · log₂ (p a / 0)`, which Lean
evaluates by its division convention. Every theorem below assumes this support hypothesis. -/
noncomputable def klDiv (p q : FinDist α) : ℝ :=
  ∑ a, p.prob a * Real.logb 2 (p.prob a / q.prob a)

theorem klDiv_eq (p q : FinDist α) :
    klDiv p q = ∑ a, p.prob a * Real.logb 2 (p.prob a / q.prob a) :=
  rfl

/-- `D(p‖q)` in nats: `D(p‖q) · ln 2 = ∑ₐ p a · ln (p a / q a)`. -/
theorem klDiv_mul_log_two {p q : FinDist α} (hpq : ∀ a, q.prob a = 0 → p.prob a = 0) :
    klDiv p q * log 2 = ∑ a, p.prob a * log (p.prob a / q.prob a) := by
  rw [klDiv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : p.prob a = 0
  · rw [hp, zero_mul, zero_mul, zero_mul]
  · have hq : q.prob a ≠ 0 := fun h => hp (hpq a h)
    have hl : log 2 ≠ 0 := (log_pos one_lt_two).ne'
    rw [Real.logb_div hp hq, Real.log_div hp hq, Real.logb, Real.logb]
    field_simp

/-- `D(p‖q)` is the cross-entropy of `p` against `q` minus the entropy of `p`. -/
theorem klDiv_eq_sum_sub_entropy {p q : FinDist α} (hpq : ∀ a, q.prob a = 0 → p.prob a = 0) :
    klDiv p q = ∑ a, p.prob a * -logb 2 (q.prob a) - p.entropy := by
  rw [klDiv, entropy_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : p.prob a = 0
  · rw [hp, zero_mul, zero_mul, zero_mul, sub_zero]
  · have hq : q.prob a ≠ 0 := fun h => hp (hpq a h)
    rw [Real.logb_div hp hq]
    ring

/-- **Gibbs' inequality.** `D(p‖q) ≥ 0` when the support of `p` lies in that of `q`. -/
theorem klDiv_nonneg {p q : FinDist α} (hpq : ∀ a, q.prob a = 0 → p.prob a = 0) :
    0 ≤ klDiv p q := by
  have h := shannon_le_crossEntropy p.nonneg p.sum_eq_one q.nonneg q.sum_eq_one.le
    fun a hp hq => hp (hpq a hq)
  rw [klDiv_eq_sum_sub_entropy hpq, entropy]
  linarith

/-- Termwise bound behind `klDiv_ge_hellingerSq`: `2 (x − √(x y)) ≤ x ln (x / y)` for
`x, y > 0`. -/
private theorem two_mul_sub_sqrt_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * (x - √(x * y)) ≤ x * log (x / y) := by
  -- Write `x = u²` and `y = v²` with `u, v > 0`.
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ x = u ^ 2 :=
    ⟨√x, Real.sqrt_pos.2 hx, (Real.sq_sqrt hx.le).symm⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 < v ∧ y = v ^ 2 :=
    ⟨√y, Real.sqrt_pos.2 hy, (Real.sq_sqrt hy.le).symm⟩
  rw [← mul_pow, Real.sqrt_sq (mul_pos hu hv).le, ← div_pow, Real.log_pow]
  -- `1 − v / u ≤ ln (u / v)`.
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hu hv)
  rw [inv_div] at h
  have hmul : u ^ 2 * (1 - v / u) = u ^ 2 - u * v := by
    field_simp
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg u)]

/-- **KL versus Hellinger.** `D(p‖q) ≥ 2 h²(p, q)` when the support of `p` lies in that of
`q`. -/
theorem klDiv_ge_hellingerSq {p q : FinDist α} (hpq : ∀ a, q.prob a = 0 → p.prob a = 0) :
    2 * hellingerSq p q ≤ klDiv p q := by
  have hterm : ∀ a, 2 * (p.prob a - √(p.prob a * q.prob a)) ≤
      p.prob a * log (p.prob a / q.prob a) := by
    intro a
    by_cases hp : p.prob a = 0
    · rw [hp, zero_mul, Real.sqrt_zero, zero_mul, sub_zero, mul_zero]
    · have hq : q.prob a ≠ 0 := fun h => hp (hpq a h)
      exact two_mul_sub_sqrt_le (lt_of_le_of_ne (p.nonneg a) (Ne.symm hp))
        (lt_of_le_of_ne (q.nonneg a) (Ne.symm hq))
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, p.sum_eq_one, ← hellingerSq_eq,
    ← klDiv_mul_log_two hpq] at hsum
  have hk := klDiv_nonneg hpq
  have hl : log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos two_pos (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  nlinarith

/-! ### Pinsker's inequality -/

/-- The mean value theorem on `(0, ∞)`. -/
private theorem exists_sub_eq_deriv_mul {h h' : ℝ → ℝ}
    (hd : ∀ t, 0 < t → HasDerivAt h (h' t) t) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ c, s < c ∧ c < t ∧ h t - h s = h' c * (t - s) := by
  obtain ⟨c, ⟨hsc, hct⟩, hc⟩ := exists_hasDerivAt_eq_slope h h' hst
    (fun x hx => (hd x (hs.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (hs.trans hx.1))
  exact ⟨c, hsc, hct, by rw [hc, div_mul_cancel₀ _ (sub_ne_zero.2 hst.ne')]⟩

/-- If `h' ≥ 0` on `(0, ∞)`, then `h t − h 1` has the sign of `t − 1`. -/
private theorem mul_sub_nonneg_of_deriv_nonneg {h h' : ℝ → ℝ}
    (hd : ∀ t, 0 < t → HasDerivAt h (h' t) t) (hs : ∀ c, 0 < c → 0 ≤ h' c) {t : ℝ}
    (ht : 0 < t) : 0 ≤ (t - 1) * (h t - h 1) := by
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  · obtain ⟨c, htc, -, hc⟩ := exists_sub_eq_deriv_mul hd ht h1
    have hc' : 0 ≤ h 1 - h t := by
      rw [hc]
      exact mul_nonneg (hs c (ht.trans htc)) (by linarith)
    nlinarith
  · simp
  · obtain ⟨c, hc1, -, hc⟩ := exists_sub_eq_deriv_mul hd one_pos h1
    have hc' : 0 ≤ h t - h 1 := by
      rw [hc]
      exact mul_nonneg (hs c (one_pos.trans hc1)) (by linarith)
    exact mul_nonneg (by linarith) hc'

/-- If `(c − 1) · h' c ≥ 0` on `(0, ∞)`, then `h` attains its minimum over `(0, ∞)` at `1`. -/
private theorem le_of_deriv_sign {h h' : ℝ → ℝ} (hd : ∀ t, 0 < t → HasDerivAt h (h' t) t)
    (hs : ∀ c, 0 < c → 0 ≤ (c - 1) * h' c) {t : ℝ} (ht : 0 < t) : h 1 ≤ h t := by
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  · obtain ⟨c, htc, hc1, hc⟩ := exists_sub_eq_deriv_mul hd ht h1
    have h2 := hs c (ht.trans htc)
    have hneg : h' c ≤ 0 := by nlinarith
    have : h 1 - h t ≤ 0 := by
      rw [hc]
      exact mul_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith
  · exact le_rfl
  · obtain ⟨c, hc1, -, hc⟩ := exists_sub_eq_deriv_mul hd one_pos h1
    have h2 := hs c (one_pos.trans hc1)
    have hpos : 0 ≤ h' c := by nlinarith
    have : 0 ≤ h t - h 1 := by
      rw [hc]
      exact mul_nonneg hpos (by linarith)
    linarith

/-- `(t + 1) ln t − 2 (t − 1)` has the sign of `t − 1` on `(0, ∞)`. -/
private theorem pinsker_aux_sign {t : ℝ} (ht : 0 < t) :
    0 ≤ (t - 1) * ((t + 1) * log t - 2 * (t - 1)) := by
  have hd : ∀ s, 0 < s → HasDerivAt (fun s => (s + 1) * log s - 2 * (s - 1))
      (1 * log s + (s + 1) * s⁻¹ - 2 * 1) s := fun s hs =>
    (((hasDerivAt_id' s).add_const 1).mul (Real.hasDerivAt_log hs.ne')).sub
      (((hasDerivAt_id' s).sub_const 1).const_mul 2)
  have hs : ∀ c, 0 < c → 0 ≤ 1 * log c + (c + 1) * c⁻¹ - 2 * 1 := by
    intro c hc
    have := Real.one_sub_inv_le_log_of_pos hc
    rw [add_mul, mul_inv_cancel₀ hc.ne']
    linarith
  have := mul_sub_nonneg_of_deriv_nonneg hd hs ht
  simpa using this

/-- The one-variable inequality behind Pinsker's inequality:
`3 (t − 1)² ≤ (2 t + 4) (t ln t − t + 1)` for `t > 0`. -/
private theorem pinsker_aux {t : ℝ} (ht : 0 < t) :
    3 * (t - 1) ^ 2 ≤ (2 * t + 4) * (t * log t - t + 1) := by
  have hd : ∀ s, 0 < s →
      HasDerivAt (fun s => (2 * s + 4) * (s * log s - s + 1) - 3 * (s - 1) ^ 2)
        (4 * ((s + 1) * log s - 2 * (s - 1))) s := by
    intro s hs
    have hA : HasDerivAt (fun s => 2 * s + 4) 2 s := by
      simpa using ((hasDerivAt_id' s).const_mul 2).add_const 4
    have hB : HasDerivAt (fun s => s * log s - s + 1) (log s) s := by
      have := (((hasDerivAt_id' s).mul (Real.hasDerivAt_log hs.ne')).sub
        (hasDerivAt_id' s)).add_const 1
      convert this using 1
      field_simp
      ring
    have hC : HasDerivAt (fun s => 3 * (s - 1) ^ 2) (6 * (s - 1)) s := by
      convert (((hasDerivAt_id' s).sub_const 1).pow 2).const_mul 3 using 1
      ring
    convert (hA.mul hB).sub hC using 1
    ring
  have hs : ∀ c, 0 < c → 0 ≤ (c - 1) * (4 * ((c + 1) * log c - 2 * (c - 1))) := by
    intro c hc
    have := pinsker_aux_sign hc
    nlinarith
  have := le_of_deriv_sign hd hs ht
  norm_num at this
  linarith

/-- The termwise inequality behind Pinsker's inequality: for `x ≥ 0` and `y > 0`,
`3 (x − y)² ≤ (2 x + 4 y) (x ln (x / y) − x + y)`. -/
private theorem pinsker_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    3 * (x - y) ^ 2 ≤ (2 * x + 4 * y) * (x * log (x / y) - x + y) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_mul]
    nlinarith
  · have hy' : y ≠ 0 := hy.ne'
    have h := pinsker_aux (div_pos hx hy)
    generalize log (x / y) = L at h ⊢
    have e1 : 3 * (x - y) ^ 2 = y ^ 2 * (3 * (x / y - 1) ^ 2) := by
      field_simp
    have e2 : (2 * x + 4 * y) * (x * L - x + y) =
        y ^ 2 * ((2 * (x / y) + 4) * (x / y * L - x / y + 1)) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg y)

/-- **Pinsker's inequality.** `tv(p, q)² ≤ (ln 2 / 2) · D(p‖q)` when the support of `p` lies in
that of `q`; with `D` in nats this is the usual `tv² ≤ D / 2`. -/
theorem tvDist_sq_le_klDiv {p q : FinDist α} (hpq : ∀ a, q.prob a = 0 → p.prob a = 0) :
    tvDist p q ^ 2 ≤ Real.log 2 / 2 * klDiv p q := by
  -- The termwise quantity `e a = p ln (p / q) − p + q`, which sums to `D(p‖q)` in nats.
  set e : α → ℝ := fun a => p.prob a * log (p.prob a / q.prob a) - p.prob a + q.prob a
    with he
  have hterm : ∀ a, 0 ≤ e a ∧ 3 * (p.prob a - q.prob a) ^ 2 ≤
      (2 * p.prob a + 4 * q.prob a) * e a := by
    intro a
    by_cases hq : q.prob a = 0
    · have hp := hpq a hq
      simp only [he, hp, hq, zero_mul, sub_zero, add_zero, mul_zero, le_refl]
      norm_num
    · have hqpos : 0 < q.prob a := lt_of_le_of_ne (q.nonneg a) (Ne.symm hq)
      have h := pinsker_term (p.nonneg a) hqpos
      refine ⟨nonneg_of_mul_nonneg_right ((by positivity : (0 : ℝ) ≤ 3 * _).trans h) ?_, h⟩
      linarith [p.nonneg a]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun a => |p.prob a - q.prob a|) (f := fun a => (2 * p.prob a + 4 * q.prob a) / 3)
    (g := e) (fun a _ => by linarith [p.nonneg a, q.nonneg a]) (fun a _ => (hterm a).1)
    fun a _ => by
      rw [sq_abs]
      linarith [(hterm a).2]
  have hf : ∑ a, (2 * p.prob a + 4 * q.prob a) / 3 = 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      p.sum_eq_one, q.sum_eq_one]
    norm_num
  have hg : ∑ a, e a = klDiv p q * log 2 := by
    rw [klDiv_mul_log_two hpq, he]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one]
    ring
  rw [hf, hg] at hcs
  rw [tvDist, div_pow, div_le_iff₀ (by norm_num)]
  linarith

/-! ### The bit mixture -/

/-- The bit of `bitMix p q` is uniform. -/
theorem bitMix_law_fst_prob (p q : FinDist α) (b : Bool) :
    ((bitMix p q).law Prod.fst).prob b = 1 / 2 := by
  rw [law_prob, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> simp [bitMix_prob, ← Finset.sum_div, p.sum_eq_one, q.sum_eq_one]

/-- A uniform bit has one bit of entropy. -/
theorem entropy_law_fst_bitMix (p q : FinDist α) :
    ((bitMix p q).law Prod.fst).entropy = 1 := by
  rw [entropy, shannon, Fintype.sum_bool, bitMix_law_fst_prob, bitMix_law_fst_prob, negMulLog,
    one_div, Real.log_inv]
  have hl : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  field_simp
  ring

/-- Halving the weights of a distribution adds half a bit to the half-entropy:
`∑ₐ η(r a / 2) / ln 2 = H(r) / 2 + 1 / 2`, where `η = negMulLog`. -/
private theorem sum_negMulLog_half (r : FinDist α) :
    ∑ a, negMulLog (r.prob a / 2) / log 2 = r.entropy / 2 + 1 / 2 := by
  have hl : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have hhalf : (1 : ℝ) / 2 = ∑ a, r.prob a / 2 := by rw [← Finset.sum_div, r.sum_eq_one]
  rw [entropy, shannon, Finset.sum_div, hhalf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [div_eq_mul_inv (r.prob a), negMulLog_mul]
  simp only [negMulLog, Real.log_inv]
  field_simp

/-- The joint entropy of the bit and the sample: `H(B, Θ) = 1 + (H(p) + H(q)) / 2`. -/
theorem entropy_bitMix (p q : FinDist α) :
    (bitMix p q).entropy = 1 + (p.entropy + q.entropy) / 2 := by
  rw [entropy, shannon, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [bitMix_prob, ite_true, Bool.false_eq_true, ite_false]
  rw [sum_negMulLog_half, sum_negMulLog_half]
  ring

variable [DecidableEq α]

/-- The sample of `bitMix p q` has law `m = (p + q) / 2`. -/
theorem bitMix_law_snd_prob (p q : FinDist α) (a : α) :
    ((bitMix p q).law Prod.snd).prob a = (p.prob a + q.prob a) / 2 := by
  rw [law_prob, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [bitMix_prob]
  ring

/-- The law of the pair of coordinates is the distribution itself. -/
theorem law_fst_snd {β : Type*} [Fintype β] [DecidableEq β] (μ : FinDist (α × β)) :
    (μ.law fun ω => (ω.1, ω.2)) = μ :=
  ext (funext fun z => by simp [law_prob])

/-- **Jensen–Shannon form.** `I(B; Θ) = H(m) − (H(p) + H(q)) / 2` for the bit mixture, where
`m = (p + q) / 2` is the law of the sample `Θ`. -/
theorem mutualInfo_bitMix_eq (p q : FinDist α) :
    mutualInfo (bitMix p q) Prod.fst Prod.snd =
      ((bitMix p q).law Prod.snd).entropy - (p.entropy + q.entropy) / 2 := by
  rw [mutualInfo, condEntropy_eq_sub, law_fst_snd, entropy_bitMix, entropy_law_fst_bitMix]
  ring

/-- The information of the bit mixture is the average divergence from the midpoint:
`I(B; Θ) = (D(p‖m) + D(q‖m)) / 2` with `m = (p + q) / 2`. -/
theorem mutualInfo_bitMix_eq_klDiv (p q : FinDist α) :
    mutualInfo (bitMix p q) Prod.fst Prod.snd =
      (klDiv p ((bitMix p q).law Prod.snd) + klDiv q ((bitMix p q).law Prod.snd)) / 2 := by
  set m := (bitMix p q).law Prod.snd with hm
  have hmp : ∀ a, m.prob a = (p.prob a + q.prob a) / 2 := bitMix_law_snd_prob p q
  have hpm : ∀ a, m.prob a = 0 → p.prob a = 0 := fun a h => by
    rw [hmp] at h
    linarith [p.nonneg a, q.nonneg a]
  have hqm : ∀ a, m.prob a = 0 → q.prob a = 0 := fun a h => by
    rw [hmp] at h
    linarith [p.nonneg a, q.nonneg a]
  rw [mutualInfo_bitMix_eq, klDiv_eq_sum_sub_entropy hpm, klDiv_eq_sum_sub_entropy hqm,
    entropy_eq_sum m]
  have h : ∑ a, m.prob a * -logb 2 (m.prob a) = (∑ a, p.prob a * -logb 2 (m.prob a) +
      ∑ a, q.prob a * -logb 2 (m.prob a)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by rw [hmp]; ring
  rw [h]
  ring

/-- **Information versus Hellinger.** The bit mixture carries at least `h²(p, q) / 2` bits of
information about the bit: `I(B; Θ) ≥ h²(p, q) / 2`. -/
theorem mutualInfo_bitMix_ge_hellingerSq (p q : FinDist α) :
    hellingerSq p q / 2 ≤ mutualInfo (bitMix p q) Prod.fst Prod.snd := by
  set m := (bitMix p q).law Prod.snd with hm
  have hmp : ∀ a, m.prob a = (p.prob a + q.prob a) / 2 := bitMix_law_snd_prob p q
  have hpm : ∀ a, m.prob a = 0 → p.prob a = 0 := fun a h => by
    rw [hmp] at h
    linarith [p.nonneg a, q.nonneg a]
  have hqm : ∀ a, m.prob a = 0 → q.prob a = 0 := fun a h => by
    rw [hmp] at h
    linarith [p.nonneg a, q.nonneg a]
  rw [mutualInfo_bitMix_eq_klDiv]
  have h1 := klDiv_ge_hellingerSq hpm
  have h2 := klDiv_ge_hellingerSq hqm
  have h3 := hellingerSq_le_two_mul_add p m q
  rw [hellingerSq_comm m q] at h3
  linarith

end FinDist

end CommunicationComplexity
