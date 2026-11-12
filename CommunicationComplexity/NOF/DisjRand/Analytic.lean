import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian

/-!
# Analytic lemmas for [She13] §4.2: Lemma 4.8 and tail bounds

Stage 6 of `NOF_DISJ_RAND_PLAN.md` (§2.2, item 2; §4, Stage 6). Pure real analysis and
combinatorics, consumed by Stage 7 (Lemmas 4.9–4.11 of [She13] A. Sherstov, *Communication lower
bounds using directional derivatives*, STOC 2013, ECCC TR13-005).

## Lemma 4.8

For `m ≥ 1`, [She13] p. 38 defines two laws on `{1, …, m + 2}`:

* `hypAlpha m j i = C(m, i − j)² / C(2m, m)` for `i ≥ j` (and `0` for `i < j`), `j ∈ {1, 2}`;
* `hypBeta m i = C(m + 2, i) C(m + 1, i − 1) / C(2m + 3, m + 1)` for `i ≥ 1`.

Both sum to `1` (Vandermonde: `sum_hypAlpha`, `sum_hypBeta`). Lemma 4.8 says that their Hellinger
distance is `O(1/√m)`. We prove it with the explicit constant `H ≤ 1.5/√m`, in the form
`Σ (√α − √β)² ≤ 9/(2m)` (`hellinger_hypAlpha_hypBeta_le`), through the `χ²` divergence
(`chiSq_hypAlpha_hypBeta_le`), as recommended by the outline of [She13] §4 (Lemma 4.8):

* `(√a − √b)² ≤ (a − b)²/b` for `a ≥ 0 < b`, so the Hellinger sum is at most `χ²(α‖β)`;
* `χ²(α‖β) = Σ α²/β − 1`, and the ratio `α/β` is a cubic: with `s = i − j`,
  `α/β = K (s + 1)(m + 1 − s)²` for `j = 1` and `K (s + 2)(s + 1)²` for `j = 2`, where
  `K = 2(2m + 1)(2m + 3)/((m + 1)³(m + 2)²)` (`An.chiTerm_one`, `An.chiTerm_two`);
* so `Σ α²/β = (K / C(2m,m)) Σ_s C(m,s)² f(s)` for a cubic `f`, and the moments
  `M_e = Σ_s C(m,s)² s^e` are `M₀ = C(2m,m)`, `2M₁ = m M₀` and
  `2M₃ = m³M₀ − 3m²M₁ + 3mM₂` (the reflection `s ↦ m − s`), and `2(2m − 1) M₂ = m³ M₀`
  (`s C(m,s) = m C(m − 1, s − 1)` and Vandermonde);
* this gives the closed forms (proved, not assumed)
  `χ²(α_{m,1}‖β_m) = (2m⁴ + 9m³ + 7m² − 4m − 2) / (2(m+1)³(m+2)(2m−1))` and
  `χ²(α_{m,2}‖β_m) = (18m⁵ + 93m⁴ + 149m³ + 62m² − 30m − 16) / (2(m+1)³(m+2)²(2m−1))`,
  and `≤ 9/(2m)` is a polynomial inequality. (For `j = 2`, `m χ² → 9/2` from below: the constant
  is tight.)

## Tail bounds

* `sum_range_choose_le_div_pow`: `Σ_{i ≤ t} C(n, i) ≤ (1 + x)^n / x^t` for `0 < x ≤ 1`;
* `sum_range_choose_le_exp`: `Σ_{i ≤ t} C(n, i) ≤ 2^n exp(−2(n/2 − t)²/n)` for `2t ≤ n`, from the
  previous bound at `x = e^{−λ}`, `λ = 4(n/2 − t)/n`, and `cosh u ≤ exp(u²/2)`;
* `sum_choose_mul_choose_le_exp`: Hoeffding's lower tail for the hypergeometric law,
  `Σ_{i ≤ t} C(K, i) C(N − K, r − i) ≤ C(N, r) exp(−2(rK/N − t)²/r)` for `t ≤ rK/N`. The route
  is Chvátal's (1979): for `y ≥ 1`, `Σ_i C(K,i) C(N−K,r−i) y^i ≤ C(N,r)(1 + (K/N)(y − 1))^r`
  (expand `y^i = Σ_e C(i,e)(y−1)^e`, use the factorial-moment identity
  `Σ_i C(K,i) C(i,e) C(N−K,r−i) = C(K,e) C(N−e,r−e)` and `C(K,e) N^e ≤ C(N,e) K^e`); applied to
  the unmarked count it gives `Σ_i C(K,i) C(N−K,r−i) y^i ≤ C(N,r)(1 − p + p y)^r` for
  `0 < y ≤ 1`, `p = K/N`. Hoeffding's lemma for a Bernoulli variable,
  `1 − p + p e^u ≤ exp(pu + u²/8)`, is Mathlib's `hasSubgaussianMGF_of_mem_Icc` applied to
  `bernoulliMeasure`.

Helpers live in the namespace `CommunicationComplexity.NOF.DisjRand.An`.
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

/-! ### The two hypergeometric laws of [She13] Lemma 4.8 -/

/-- [She13] Lemma 4.8's `α_{m,j}(i) = binom(m, i − j)² / binom(2m, m)` (and `0` for `i < j`). -/
noncomputable def hypAlpha (m j i : ℕ) : ℝ :=
  if j ≤ i then ((m.choose (i - j) : ℝ) ^ 2) / ((2 * m).choose m : ℝ) else 0

/-- Unfolding `hypAlpha`. -/
theorem hypAlpha_def (m j i : ℕ) :
    hypAlpha m j i =
      if j ≤ i then ((m.choose (i - j) : ℝ) ^ 2) / ((2 * m).choose m : ℝ) else 0 :=
  rfl

/-- [She13] Lemma 4.8's `β_m(i) = binom(m+2, i) binom(m+1, i−1) / binom(2m+3, m+1)` (`0` at
`i = 0`). -/
noncomputable def hypBeta (m i : ℕ) : ℝ :=
  if 1 ≤ i then ((m + 2).choose i * (m + 1).choose (i - 1) : ℝ) / ((2 * m + 3).choose (m + 1) : ℝ)
  else 0

/-- Unfolding `hypBeta`. -/
theorem hypBeta_def (m i : ℕ) :
    hypBeta m i =
      if 1 ≤ i then
        ((m + 2).choose i * (m + 1).choose (i - 1) : ℝ) / ((2 * m + 3).choose (m + 1) : ℝ)
      else 0 :=
  rfl

namespace An

/-- Reindex a sum over `{1, …, n}` as a sum over `{0, …, n − 1}`. -/
lemma sum_Icc_one_eq_sum_range (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 n, f i = ∑ s ∈ range n, f (s + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- Vandermonde's identity over `range`. -/
lemma vandermonde (a b n : ℕ) :
    ∑ i ∈ range (n + 1), a.choose i * b.choose (n - i) = (a + b).choose n := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma centralChoose_pos (m : ℕ) : (0 : ℝ) < ((2 * m).choose m : ℝ) := by
  exact_mod_cast Nat.choose_pos (by omega)

lemma betaDen_pos (m : ℕ) : (0 : ℝ) < ((2 * m + 3).choose (m + 1) : ℝ) := by
  exact_mod_cast Nat.choose_pos (by omega)

/-- `C(2m+3, m+1) (m+1)(m+2) = 2(2m+1)(2m+3) C(2m, m)`. -/
lemma betaDen_eq (m : ℕ) :
    ((2 * m + 3).choose (m + 1) : ℝ) * ((m + 1) * (m + 2)) =
      2 * (2 * m + 1) * (2 * m + 3) * ((2 * m).choose m : ℝ) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * m + 2) (m + 1)
  have h2 : (2 * m + 3).choose (m + 1 + 1) = (2 * m + 3).choose (m + 1) := by
    have := Nat.choose_symm_half (m + 1)
    rwa [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at this
  have h3 := Nat.succ_mul_centralBinom_succ m
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (m + 1) = 2 * m + 2 by ring] at h3
  rw [h2] at h1
  have h1' : ((2 * m + 2 + 1 : ℕ) : ℝ) * ((2 * m + 2).choose (m + 1) : ℝ) =
      ((2 * m + 3).choose (m + 1) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  have h3' : ((m + 1 : ℕ) : ℝ) * ((2 * m + 2).choose (m + 1) : ℝ) =
      2 * (2 * m + 1) * ((2 * m).choose m : ℝ) := by exact_mod_cast h3
  push_cast at h1' h3'
  linear_combination (m + 1 : ℝ) * h1'.symm + (2 * m + 3 : ℝ) * h3'

end An

/-! ### Both laws are probability distributions -/

/-- `α_{m,j}` is a probability distribution on `{1, …, m + 2}`: `Σ_s C(m, s)² = C(2m, m)`
(the term `C(m, m + 1)` for `j = 1`, resp. `i = 1 < j` for `j = 2`, vanishes). -/
theorem sum_hypAlpha {m j : ℕ} (hj : j = 1 ∨ j = 2) :
    ∑ i ∈ Icc 1 (m + 2), hypAlpha m j i = 1 := by
  have hN := An.centralChoose_pos m
  have hsq : ∑ s ∈ range (m + 1), ((m.choose s : ℝ) ^ 2) = ((2 * m).choose m : ℝ) := by
    exact_mod_cast Nat.sum_range_choose_sq m
  rw [An.sum_Icc_one_eq_sum_range]
  rcases hj with rfl | rfl
  · rw [sum_range_succ]
    have hz : hypAlpha m 1 (m + 1 + 1) = 0 := by
      simp [hypAlpha]
    rw [hz, add_zero]
    have : ∀ s ∈ range (m + 1), hypAlpha m 1 (s + 1) =
        (m.choose s : ℝ) ^ 2 / ((2 * m).choose m : ℝ) := by
      intro s _
      simp [hypAlpha]
    rw [sum_congr rfl this, ← sum_div, hsq, div_self hN.ne']
  · rw [sum_range_succ']
    have hz : hypAlpha m 2 (0 + 1) = 0 := by simp [hypAlpha]
    rw [hz, add_zero]
    have : ∀ s ∈ range (m + 1), hypAlpha m 2 (s + 1 + 1) =
        (m.choose s : ℝ) ^ 2 / ((2 * m).choose m : ℝ) := by
      intro s _
      simp [hypAlpha]
    rw [sum_congr rfl this, ← sum_div, hsq, div_self hN.ne']

/-- `β_m` is a probability distribution on `{1, …, m + 2}`, by Vandermonde:
`Σ_i C(m + 2, i) C(m + 1, m + 2 − i) = C(2m + 3, m + 2) = C(2m + 3, m + 1)`. -/
theorem sum_hypBeta (m : ℕ) : ∑ i ∈ Icc 1 (m + 2), hypBeta m i = 1 := by
  have hB := An.betaDen_pos m
  rw [An.sum_Icc_one_eq_sum_range]
  have : ∀ s ∈ range (m + 2), hypBeta m (s + 1) =
      ((m + 2).choose (s + 1) * (m + 1).choose s : ℝ) / ((2 * m + 3).choose (m + 1) : ℝ) := by
    intro s _
    simp [hypBeta]
  rw [sum_congr rfl this, ← sum_div]
  have hv : ∑ s ∈ range (m + 1 + 1), (m + 1).choose s * (m + 2).choose (m + 1 - s) =
      (2 * m + 3).choose (m + 1) := by
    rw [An.vandermonde]; congr 1; ring
  have hv' : ∑ s ∈ range (m + 2), ((m + 2).choose (s + 1) * (m + 1).choose s : ℝ) =
      ((2 * m + 3).choose (m + 1) : ℝ) := by
    rw [← hv]
    push_cast
    apply sum_congr rfl
    intro s hs
    have hs' : s ≤ m + 1 := by simp at hs; omega
    rw [Nat.choose_symm_of_eq_add (show m + 2 = (m + 1 - s) + (s + 1) by omega), mul_comm]
  rw [hv', div_self hB.ne']

/-! ### Lemma 4.8: the `χ²` divergence and the Hellinger distance -/

namespace An

/-- `K = 2(2m+1)(2m+3)/((m+1)³(m+2)²)`, the leading factor of the ratio `α_{m,j} / β_m`. -/
noncomputable def chiK (m : ℕ) : ℝ :=
  2 * (2 * m + 1) * (2 * m + 3) / (((m : ℝ) + 1) ^ 3 * ((m : ℝ) + 2) ^ 2)

/-- The moments `M_e = Σ_{s ≤ m} C(m, s)² s^e` of the (unnormalized) law of `i − j` under
`α_{m,j}`. -/
noncomputable def mom (m e : ℕ) : ℝ :=
  ∑ s ∈ range (m + 1), (m.choose s : ℝ) ^ 2 * (s : ℝ) ^ e

lemma mom_zero (m : ℕ) : mom m 0 = ((2 * m).choose m : ℝ) := by
  simp only [mom, pow_zero, mul_one]
  exact_mod_cast Nat.sum_range_choose_sq m

/-- The reflection `s ↦ m − s` preserves `C(m, s)²`. -/
lemma sum_reflect (m : ℕ) (f : ℝ → ℝ) :
    ∑ s ∈ range (m + 1), (m.choose s : ℝ) ^ 2 * f s =
      ∑ s ∈ range (m + 1), (m.choose s : ℝ) ^ 2 * f ((m : ℝ) - s) := by
  conv_lhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro s hs
  have hs' : s ≤ m := by simp at hs; omega
  rw [show m + 1 - 1 - s = m - s by omega, Nat.choose_symm hs', Nat.cast_sub hs']

/-- The sum against a cubic, in terms of the moments. -/
lemma sum_cubic (m : ℕ) (c0 c1 c2 c3 : ℝ) :
    ∑ s ∈ range (m + 1),
        (m.choose s : ℝ) ^ 2 * (c0 + c1 * s + c2 * (s : ℝ) ^ 2 + c3 * (s : ℝ) ^ 3) =
      c0 * mom m 0 + c1 * mom m 1 + c2 * mom m 2 + c3 * mom m 3 := by
  simp only [mom, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  ring

lemma mom_one (m : ℕ) : 2 * mom m 1 = m * mom m 0 := by
  have h : mom m 1 = m * mom m 0 + (-1) * mom m 1 + 0 * mom m 2 + 0 * mom m 3 := by
    rw [← sum_cubic]
    calc mom m 1 = ∑ s ∈ range (m + 1), (m.choose s : ℝ) ^ 2 * (s : ℝ) := by simp [mom]
      _ = ∑ s ∈ range (m + 1), (m.choose s : ℝ) ^ 2 * ((m : ℝ) - s) :=
          sum_reflect m (fun x => x)
      _ = _ := by
          apply sum_congr rfl
          intro s _
          ring
  linarith

lemma mom_three (m : ℕ) :
    2 * mom m 3 = (m : ℝ) ^ 3 * mom m 0 - 3 * (m : ℝ) ^ 2 * mom m 1 + 3 * m * mom m 2 := by
  have h : mom m 3 = (m : ℝ) ^ 3 * mom m 0 + (-3 * (m : ℝ) ^ 2) * mom m 1 +
      (3 * m) * mom m 2 + (-1) * mom m 3 := by
    rw [← sum_cubic]
    calc mom m 3 = ∑ s ∈ range (m + 1), (m.choose s : ℝ) ^ 2 * (s : ℝ) ^ 3 := by simp [mom]
      _ = ∑ s ∈ range (m + 1), (m.choose s : ℝ) ^ 2 * ((m : ℝ) - s) ^ 3 :=
          sum_reflect m (fun x => x ^ 3)
      _ = _ := by
          apply sum_congr rfl
          intro s _
          ring
  linarith

/-- `2(2m − 1) M₂ = m³ M₀`, from `s C(m, s) = m C(m − 1, s − 1)` and Vandermonde. -/
lemma mom_two (m : ℕ) : 2 * (2 * (m : ℝ) - 1) * mom m 2 = (m : ℝ) ^ 3 * mom m 0 := by
  rcases m with _ | n
  · simp [mom]
  · have hsum : mom (n + 1) 2 = ((n : ℝ) + 1) ^ 2 * ((2 * n).choose n : ℝ) := by
      rw [mom, sum_range_succ']
      have : ∀ s ∈ range (n + 1), ((n + 1).choose (s + 1) : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2 =
          ((n : ℝ) + 1) ^ 2 * (n.choose s : ℝ) ^ 2 := by
        intro s _
        have h' : ((n : ℝ) + 1) * (n.choose s : ℝ) =
            ((n + 1).choose (s + 1) : ℝ) * ((s : ℝ) + 1) := by
          exact_mod_cast Nat.add_one_mul_choose_eq n s
        push_cast
        rw [← mul_pow, ← h', mul_pow]
      rw [sum_congr rfl this, ← mul_sum]
      have hsq : ∑ s ∈ range (n + 1), ((n.choose s : ℝ) ^ 2) = ((2 * n).choose n : ℝ) := by
        exact_mod_cast Nat.sum_range_choose_sq n
      simp [hsq]
    rw [hsum, mom_zero]
    have h3 := Nat.succ_mul_centralBinom_succ n
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h3
    have h3' : ((n : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ) =
        2 * (2 * n + 1) * ((2 * n).choose n : ℝ) := by exact_mod_cast h3
    push_cast
    linear_combination (-((n : ℝ) + 1) ^ 2) * h3'

/-- `C(m+2, s+1) = (m+2) C(m+1, s) / (s+1)`. -/
lemma choose_succ_succ_eq (m s : ℕ) :
    ((m + 2).choose (s + 1) : ℝ) = ((m : ℝ) + 2) * ((m + 1).choose s : ℝ) / ((s : ℝ) + 1) := by
  have h : (m + 2) * (m + 1).choose s = (m + 2).choose (s + 1) * (s + 1) :=
    Nat.add_one_mul_choose_eq (m + 1) s
  have h' : ((m : ℝ) + 2) * ((m + 1).choose s : ℝ) =
      ((m + 2).choose (s + 1) : ℝ) * ((s : ℝ) + 1) := by
    exact_mod_cast h
  rw [eq_div_iff (by positivity)]
  linarith

/-- `C(m+1, s) = (m+1) C(m, s) / (m+1−s)` for `s ≤ m`. -/
lemma choose_succ_left_eq {m s : ℕ} (hs : s ≤ m) :
    ((m + 1).choose s : ℝ) = (m.choose s : ℝ) * ((m : ℝ) + 1) / ((m : ℝ) + 1 - s) := by
  have hms : (0 : ℝ) < (m : ℝ) + 1 - s := by
    have : (s : ℝ) ≤ m := by exact_mod_cast hs
    linarith
  have h' : (m.choose s : ℝ) * ((m : ℝ) + 1) =
      ((m + 1).choose s : ℝ) * (((m + 1 - s : ℕ)) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq m s
  rw [Nat.cast_sub (by omega)] at h'
  push_cast at h'
  rw [eq_div_iff hms.ne']
  linarith

lemma betaDen_eq' (m : ℕ) :
    ((2 * m + 3).choose (m + 1) : ℝ) =
      2 * (2 * m + 1) * (2 * m + 3) * ((2 * m).choose m : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  rw [eq_div_iff (by positivity)]
  exact betaDen_eq m

/-- The `χ²` summand of `α_{m,1}` against `β_m` at `i = s + 1`: `α²/β = α · K (s+1)(m+1−s)²`. -/
lemma chiTerm_one {m s : ℕ} (hs : s ≤ m) :
    hypAlpha m 1 (s + 1) ^ 2 / hypBeta m (s + 1) =
      chiK m / ((2 * m).choose m : ℝ) *
        ((m.choose s : ℝ) ^ 2 * (((s : ℝ) + 1) * ((m : ℝ) + 1 - s) ^ 2)) := by
  have hN := centralChoose_pos m
  have hc : (0 : ℝ) < m.choose s := by exact_mod_cast Nat.choose_pos hs
  have hms : (0 : ℝ) < (m : ℝ) + 1 - s := by
    have : (s : ℝ) ≤ m := by exact_mod_cast hs
    linarith
  simp only [hypAlpha, hypBeta, le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
  rw [choose_succ_succ_eq, choose_succ_left_eq hs, betaDen_eq', chiK]
  field_simp

/-- The `χ²` summand of `α_{m,2}` against `β_m` at `i = s + 2`: `α²/β = α · K (s+2)(s+1)²`. -/
lemma chiTerm_two {m s : ℕ} (hs : s ≤ m) :
    hypAlpha m 2 (s + 2) ^ 2 / hypBeta m (s + 2) =
      chiK m / ((2 * m).choose m : ℝ) *
        ((m.choose s : ℝ) ^ 2 * (((s : ℝ) + 2) * ((s : ℝ) + 1) ^ 2)) := by
  have hN := centralChoose_pos m
  have hc : (0 : ℝ) < m.choose s := by exact_mod_cast Nat.choose_pos hs
  have e1 : ((m + 2).choose (s + 2) : ℝ) = ((m : ℝ) + 2) * ((m + 1).choose (s + 1) : ℝ) /
      ((s : ℝ) + 2) := by
    have h' := choose_succ_succ_eq m (s + 1)
    push_cast at h'
    rw [h']
    ring
  have e2 : ((m + 1).choose (s + 1) : ℝ) = ((m : ℝ) + 1) * (m.choose s : ℝ) / ((s : ℝ) + 1) := by
    have h' : ((m : ℝ) + 1) * (m.choose s : ℝ) = ((m + 1).choose (s + 1) : ℝ) * ((s : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m s
    rw [eq_div_iff (by positivity)]
    linarith
  simp only [hypAlpha, hypBeta, le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel,
    show s + 2 - 1 = s + 1 by omega, show (1 : ℕ) ≤ s + 2 by omega]
  rw [e1, e2, betaDen_eq', chiK]
  field_simp

lemma hypAlpha_nonneg (m j i : ℕ) : 0 ≤ hypAlpha m j i := by
  unfold hypAlpha
  split_ifs <;> positivity

lemma hypBeta_pos {m i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m + 2) : 0 < hypBeta m i := by
  have hB := betaDen_pos m
  have hc1 : (0 : ℝ) < (m + 2).choose i := by exact_mod_cast Nat.choose_pos h2
  have hc2 : (0 : ℝ) < (m + 1).choose (i - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  simp only [hypBeta, h1, ↓reduceIte]
  positivity

/-- `Σ α²/β` for `j = 1`, as `K / C(2m,m)` times a sum against a cubic. -/
lemma sum_sq_div_one (m : ℕ) :
    ∑ i ∈ Icc 1 (m + 2), hypAlpha m 1 i ^ 2 / hypBeta m i =
      chiK m / ((2 * m).choose m : ℝ) *
        ∑ s ∈ range (m + 1), (m.choose s : ℝ) ^ 2 * (((s : ℝ) + 1) * ((m : ℝ) + 1 - s) ^ 2) := by
  rw [sum_Icc_one_eq_sum_range, sum_range_succ]
  have hz : hypAlpha m 1 (m + 1 + 1) = 0 := by simp [hypAlpha]
  rw [hz, mul_sum]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
  apply sum_congr rfl
  intro s hs
  exact chiTerm_one (by simp at hs; omega)

/-- `Σ α²/β` for `j = 2`, as `K / C(2m,m)` times a sum against a cubic. -/
lemma sum_sq_div_two (m : ℕ) :
    ∑ i ∈ Icc 1 (m + 2), hypAlpha m 2 i ^ 2 / hypBeta m i =
      chiK m / ((2 * m).choose m : ℝ) *
        ∑ s ∈ range (m + 1), (m.choose s : ℝ) ^ 2 * (((s : ℝ) + 2) * ((s : ℝ) + 1) ^ 2) := by
  rw [sum_Icc_one_eq_sum_range, sum_range_succ']
  have hz : hypAlpha m 2 (0 + 1) = 0 := by simp [hypAlpha]
  rw [hz, mul_sum]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
  apply sum_congr rfl
  intro s hs
  exact chiTerm_two (by simp at hs; omega)

/-- `χ²(α‖β) = Σ α²/β − 1`. -/
lemma chiSq_eq {m j : ℕ} (hj : j = 1 ∨ j = 2) :
    ∑ i ∈ Icc 1 (m + 2), (hypAlpha m j i - hypBeta m i) ^ 2 / hypBeta m i =
      ∑ i ∈ Icc 1 (m + 2), hypAlpha m j i ^ 2 / hypBeta m i - 1 := by
  have : ∀ i ∈ Icc 1 (m + 2), (hypAlpha m j i - hypBeta m i) ^ 2 / hypBeta m i =
      hypAlpha m j i ^ 2 / hypBeta m i - 2 * hypAlpha m j i + hypBeta m i := by
    intro i hi
    rw [mem_Icc] at hi
    have hb := hypBeta_pos (m := m) hi.1 hi.2
    field_simp
    ring
  rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_hypAlpha hj,
    sum_hypBeta]
  ring

/-- `(√a − √b)² ≤ (a − b)² / b` for `a ≥ 0` and `b > 0`. -/
lemma sqrt_sub_sqrt_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) ^ 2 / b := by
  rw [le_div_iff₀ hb]
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb.le
  have hab : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
    linear_combination -hsa + hsb
  have h1 : b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  rw [hab, mul_pow]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

end An

/-- `χ²(α_{m,j} ‖ β_m) ≤ 9 / (2m)`. -/
theorem chiSq_hypAlpha_hypBeta_le {m j : ℕ} (hm : 1 ≤ m) (hj : j = 1 ∨ j = 2) :
    ∑ i ∈ Icc 1 (m + 2), (hypAlpha m j i - hypBeta m i) ^ 2 / hypBeta m i ≤ 9 / (2 * m) := by
  rw [An.chiSq_eq hj]
  have hN := An.centralChoose_pos m
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 := An.mom_zero m
  have h1 := An.mom_one m
  have h2 := An.mom_two m
  have h3 := An.mom_three m
  set N := ((2 * m).choose m : ℝ) with hNdef
  set M : ℝ := (m : ℝ) with hMdef
  have hden : 0 < 2 * M - 1 := by linarith
  have hden' : 2 * M - 1 ≠ 0 := hden.ne'
  rw [h0] at h1 h2 h3
  have e1 : An.mom m 1 = M * N / 2 := by linarith
  have e2 : An.mom m 2 = M ^ 3 * N / (2 * (2 * M - 1)) := by
    rw [eq_div_iff (by positivity)]
    linarith
  have e3 : An.mom m 3 = M ^ 3 * (M + 1) * N / (4 * (2 * M - 1)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination (2 * (2 * M - 1)) * h3 + (-3 * M ^ 2 * (2 * M - 1)) * h1 + (3 * M) * h2
  rcases hj with rfl | rfl
  · rw [An.sum_sq_div_one]
    have hc : ∀ s ∈ range (m + 1), (m.choose s : ℝ) ^ 2 * (((s : ℝ) + 1) * (M + 1 - s) ^ 2) =
        (m.choose s : ℝ) ^ 2 * ((M + 1) ^ 2 + (M ^ 2 - 1) * s + (-(2 * M + 1)) * (s : ℝ) ^ 2 +
          1 * (s : ℝ) ^ 3) := by
      intro s _
      ring
    rw [sum_congr rfl hc, An.sum_cubic, e1, e2, e3, h0, An.chiK]
    have key : 2 * (2 * M + 1) * (2 * M + 3) / ((M + 1) ^ 3 * (M + 2) ^ 2) / N *
        ((M + 1) ^ 2 * N + (M ^ 2 - 1) * (M * N / 2) +
          -(2 * M + 1) * (M ^ 3 * N / (2 * (2 * M - 1)))
          + 1 * (M ^ 3 * (M + 1) * N / (4 * (2 * M - 1)))) - 1 =
        (2 * M ^ 4 + 9 * M ^ 3 + 7 * M ^ 2 - 4 * M - 2) /
          (2 * (M + 1) ^ 3 * (M + 2) * (2 * M - 1)) := by
      field_simp
      ring
    rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (by positivity : (0 : ℝ) < M ^ 2) hden]
  · rw [An.sum_sq_div_two]
    have hc : ∀ s ∈ range (m + 1), (m.choose s : ℝ) ^ 2 * (((s : ℝ) + 2) * ((s : ℝ) + 1) ^ 2) =
        (m.choose s : ℝ) ^ 2 * (2 + 5 * s + 4 * (s : ℝ) ^ 2 + 1 * (s : ℝ) ^ 3) := by
      intro s _
      ring
    rw [sum_congr rfl hc, An.sum_cubic, e1, e2, e3, h0, An.chiK]
    have key : 2 * (2 * M + 1) * (2 * M + 3) / ((M + 1) ^ 3 * (M + 2) ^ 2) / N *
        (2 * N + 5 * (M * N / 2) + 4 * (M ^ 3 * N / (2 * (2 * M - 1)))
          + 1 * (M ^ 3 * (M + 1) * N / (4 * (2 * M - 1)))) - 1 =
        (18 * M ^ 5 + 93 * M ^ 4 + 149 * M ^ 3 + 62 * M ^ 2 - 30 * M - 16) /
          (2 * (M + 1) ^ 3 * (M + 2) ^ 2 * (2 * M - 1)) := by
      field_simp
      ring
    rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (by positivity : (0 : ℝ) < M ^ 2) hden]

/-- [She13] Lemma 4.8: `2 H(α_{m,j}, β_m)² ≤ 9/(2m)`, i.e. `H ≤ 1.5 / √m`. -/
theorem hellinger_hypAlpha_hypBeta_le {m j : ℕ} (hm : 1 ≤ m) (hj : j = 1 ∨ j = 2) :
    ∑ i ∈ Icc 1 (m + 2), (Real.sqrt (hypAlpha m j i) - Real.sqrt (hypBeta m i)) ^ 2 ≤
      9 / (2 * m) := by
  refine le_trans (sum_le_sum fun i hi => ?_) (chiSq_hypAlpha_hypBeta_le hm hj)
  rw [mem_Icc] at hi
  exact An.sqrt_sub_sqrt_sq_le (An.hypAlpha_nonneg m j i) (An.hypBeta_pos hi.1 hi.2)

/-! ### Binomial tails -/

namespace An

/-- `(1 + x)^n = Σ_{i < R} C(n, i) x^i` for every `R > n`. -/
lemma one_add_pow_eq_sum (n R : ℕ) (hR : n + 1 ≤ R) (x : ℝ) :
    ∑ i ∈ range R, (n.choose i : ℝ) * x ^ i = (1 + x) ^ n := by
  rw [add_comm, add_pow, ← sum_subset (range_subset_range.2 hR)]
  · apply sum_congr rfl
    intro i _
    rw [one_pow, mul_one, mul_comm]
  · intro i _ hi
    rw [mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

end An

/-- The generating-function bound for binomial tails. -/
theorem sum_range_choose_le_div_pow {n t : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∑ i ∈ range (t + 1), (n.choose i : ℝ) ≤ (1 + x) ^ n / x ^ t := by
  rw [le_div_iff₀ (pow_pos hx0 t), sum_mul]
  calc ∑ i ∈ range (t + 1), (n.choose i : ℝ) * x ^ t
      ≤ ∑ i ∈ range (t + 1), (n.choose i : ℝ) * x ^ i := by
        apply sum_le_sum
        intro i hi
        have : i ≤ t := by rw [mem_range] at hi; omega
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1 this) (Nat.cast_nonneg _)
    _ ≤ ∑ i ∈ range (t + n + 1), (n.choose i : ℝ) * x ^ i :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          (fun i _ _ => by positivity)
    _ = (1 + x) ^ n := An.one_add_pow_eq_sum n _ (by omega) x

/-- Chernoff–Hoeffding for binomial sums. -/
theorem sum_range_choose_le_exp {n t : ℕ} (hn : 0 < n) (ht : 2 * t ≤ n) :
    ∑ i ∈ range (t + 1), (n.choose i : ℝ) ≤
      2 ^ n * Real.exp (-2 * ((n : ℝ) / 2 - t) ^ 2 / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have htR : (2 * t : ℝ) ≤ n := by exact_mod_cast ht
  set s : ℝ := (n : ℝ) / 2 - t with hs_def
  have hs : 0 ≤ s := by rw [hs_def]; linarith
  set l : ℝ := 4 * s / n with hl_def
  have hl : 0 ≤ l := by positivity
  have hx0 : 0 < Real.exp (-l) := Real.exp_pos _
  have hx1 : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine (sum_range_choose_le_div_pow hx0 hx1).trans ?_
  rw [div_le_iff₀ (pow_pos hx0 t)]
  have h1 : 1 + Real.exp (-l) = 2 * Real.exp (-l / 2) * Real.cosh (l / 2) := by
    have ha : Real.exp (-l / 2) * Real.exp (l / 2) = 1 := by
      rw [← Real.exp_add, show -l / 2 + l / 2 = 0 by ring, Real.exp_zero]
    have hb : Real.exp (-l / 2) * Real.exp (-(l / 2)) = Real.exp (-l) := by
      rw [← Real.exp_add]
      ring_nf
    rw [Real.cosh_eq]
    linear_combination -ha - hb
  have h2 : Real.cosh (l / 2) ≤ Real.exp (l ^ 2 / 8) := by
    have := Real.cosh_le_exp_half_sq (l / 2)
    convert this using 2
    ring
  calc (1 + Real.exp (-l)) ^ n ≤ (2 * Real.exp (-l / 2) * Real.exp (l ^ 2 / 8)) ^ n := by
        rw [h1]
        gcongr
    _ = 2 ^ n * Real.exp (-2 * s ^ 2 / n) * Real.exp (-l) ^ t := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        rw [hl_def, hs_def]
        field_simp
        ring

/-! ### Hoeffding's bound for the hypergeometric lower tail -/

namespace An

open MeasureTheory ProbabilityTheory in
/-- Hoeffding's lemma for a Bernoulli variable: `1 − p + p e^u ≤ exp(pu + u²/8)`. It is Mathlib's
`hasSubgaussianMGF_of_mem_Icc` (Hoeffding's lemma) for the law `bernoulliMeasure 1 0 p`. -/
lemma bernoulli_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    1 - p + p * Real.exp u ≤ Real.exp (p * u + u ^ 2 / 8) := by
  set P : unitInterval := ⟨p, hp0, hp1⟩
  set μ : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 P
  have hb : ∀ᵐ ω ∂μ, (id ω : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl (by simp) (by simp)
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := id) aemeasurable_id hb).mgf_le u
  simp only [mgf, μ, integral_bernoulliMeasure, id] at h
  simp only [P, smul_eq_mul, mul_one, mul_zero, add_zero, sub_zero, nnnorm_one] at h
  have key : 1 - p + p * Real.exp u =
      (p * Real.exp (u * (1 - p)) + (1 - p) * Real.exp (u * (0 - p))) * Real.exp (p * u) := by
    rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    simp only [Real.exp_zero]
    ring
  rw [key]
  calc _ ≤ Real.exp (((1 / 2 : NNReal) ^ 2 : NNReal) * u ^ 2 / 2) * Real.exp (p * u) := by
        gcongr
    _ = Real.exp (p * u + u ^ 2 / 8) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring

/-- The factorial-moment identity of the hypergeometric law:
`Σ_i C(K, i) C(i, e) C(N − K, r − i) = C(K, e) C(N − e, r − e)` for `e ≤ r` and `K ≤ N`. -/
lemma sum_choose_mul_choose_choose {N K r e : ℕ} (hKN : K ≤ N) (her : e ≤ r) :
    ∑ i ∈ range (r + 1), K.choose i * i.choose e * (N - K).choose (r - i) =
      K.choose e * (N - e).choose (r - e) := by
  rw [show r + 1 = e + (r - e + 1) by omega, sum_range_add]
  have h0' : ∑ i ∈ range e, K.choose i * i.choose e * (N - K).choose (r - i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt hi, mul_zero, zero_mul]
  rw [h0', zero_add]
  have h1 : ∀ u ∈ range (r - e + 1),
      K.choose (e + u) * (e + u).choose e * (N - K).choose (r - (e + u)) =
      K.choose e * ((K - e).choose u * (N - K).choose (r - e - u)) := by
    intro u _
    rw [Nat.choose_mul (by omega), Nat.add_sub_cancel_left, show r - (e + u) = r - e - u by omega]
    ring
  rw [sum_congr rfl h1, ← mul_sum, vandermonde]
  rcases le_or_gt e K with heK | heK
  · rw [show K - e + (N - K) = N - e by omega]
  · rw [Nat.choose_eq_zero_of_lt heK, zero_mul, zero_mul]

/-- `C(K, e) N^e ≤ C(N, e) K^e` for `K ≤ N`. -/
lemma choose_mul_pow_le {K N : ℕ} (hKN : K ≤ N) (e : ℕ) :
    K.choose e * N ^ e ≤ N.choose e * K ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    apply Nat.le_of_mul_le_mul_right (c := e + 1) _ (Nat.succ_pos e)
    have hK := Nat.choose_succ_right_eq K e
    have hN := Nat.choose_succ_right_eq N e
    have hkey : (K - e) * N ≤ (N - e) * K := by
      rw [Nat.sub_mul, Nat.sub_mul, mul_comm N K]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left e hKN) _
    calc K.choose (e + 1) * N ^ (e + 1) * (e + 1) = (K.choose e * N ^ e) * ((K - e) * N) := by
          rw [mul_right_comm, hK]; ring
      _ ≤ (N.choose e * K ^ e) * ((N - e) * K) := Nat.mul_le_mul ih hkey
      _ = N.choose (e + 1) * K ^ (e + 1) * (e + 1) := by
          rw [mul_right_comm (N.choose (e + 1)), hN]; ring

/-- `C(K, e) C(N − e, r − e) ≤ C(N, r) C(r, e) (K/N)^e`. -/
lemma choose_mul_choose_le {N K r e : ℕ} (hKN : K ≤ N) (hN : 0 < N) (her : e ≤ r) :
    (K.choose e * (N - e).choose (r - e) : ℝ) ≤
      N.choose r * r.choose e * ((K : ℝ) / N) ^ e := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N.choose r * r.choose e : ℝ) = N.choose e * (N - e).choose (r - e) := by
    exact_mod_cast Nat.choose_mul her
  have h2 : (K.choose e : ℝ) * (N : ℝ) ^ e ≤ N.choose e * (K : ℝ) ^ e := by
    exact_mod_cast choose_mul_pow_le hKN e
  have h3 : (K.choose e : ℝ) ≤ N.choose e * ((K : ℝ) / N) ^ e := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact h2
  rw [h1]
  calc (K.choose e * (N - e).choose (r - e) : ℝ) ≤
        (N.choose e * ((K : ℝ) / N) ^ e) * (N - e).choose (r - e) :=
        mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Chvátal's bound: for `z ≥ 0`,
`Σ_i C(K, i) C(N − K, r − i) (1 + z)^i ≤ C(N, r) (1 + (K/N) z)^r`. -/
lemma chvatal {N K r : ℕ} (hKN : K ≤ N) (hN : 0 < N) {z : ℝ} (hz : 0 ≤ z) :
    ∑ i ∈ range (r + 1), (K.choose i * (N - K).choose (r - i) : ℝ) * (1 + z) ^ i ≤
      N.choose r * (1 + (K : ℝ) / N * z) ^ r := by
  have hexp : ∀ i ∈ range (r + 1), (K.choose i * (N - K).choose (r - i) : ℝ) * (1 + z) ^ i =
      ∑ e ∈ range (r + 1), z ^ e * (K.choose i * i.choose e * (N - K).choose (r - i) : ℝ) := by
    intro i hi
    rw [mem_range] at hi
    rw [← one_add_pow_eq_sum i (r + 1) (by omega) z, mul_sum]
    apply sum_congr rfl
    intro e _
    ring
  rw [sum_congr rfl hexp, sum_comm]
  have hfm : ∀ e ∈ range (r + 1), ∑ i ∈ range (r + 1),
      z ^ e * (K.choose i * i.choose e * (N - K).choose (r - i) : ℝ) =
      z ^ e * (K.choose e * (N - e).choose (r - e) : ℝ) := by
    intro e he
    rw [mem_range] at he
    rw [← mul_sum]
    congr 1
    exact_mod_cast sum_choose_mul_choose_choose hKN (by omega : e ≤ r)
  rw [sum_congr rfl hfm, ← one_add_pow_eq_sum r (r + 1) le_rfl, mul_sum]
  apply sum_le_sum
  intro e he
  rw [mem_range] at he
  calc z ^ e * (K.choose e * (N - e).choose (r - e) : ℝ) ≤
        z ^ e * (N.choose r * r.choose e * ((K : ℝ) / N) ^ e) :=
        mul_le_mul_of_nonneg_left (choose_mul_choose_le hKN hN (by omega)) (by positivity)
    _ = _ := by ring

/-- The lower-tail form of Chvátal's bound: for `0 < y ≤ 1` and `p = K/N`,
`Σ_i C(K, i) C(N − K, r − i) y^i ≤ C(N, r) (1 − p + p y)^r`. It is `chvatal` for the unmarked
count `r − i` (with `N − K` marked items) and `z = 1/y − 1`. -/
lemma hyper_mgf_le {N K r : ℕ} (hKN : K ≤ N) (hN : 0 < N) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∑ i ∈ range (r + 1), (K.choose i * (N - K).choose (r - i) : ℝ) * y ^ i ≤
      N.choose r * (1 - (K : ℝ) / N + (K : ℝ) / N * y) ^ r := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hz : 0 ≤ 1 / y - 1 := by
    rw [sub_nonneg, le_div_iff₀ hy0, one_mul]
    exact hy1
  have h := chvatal (K := N - K) (r := r) (Nat.sub_le N K) hN hz
  rw [show N - (N - K) = K by omega] at h
  have hrefl : ∑ i ∈ range (r + 1), (K.choose i * (N - K).choose (r - i) : ℝ) * y ^ i =
      y ^ r * ∑ i ∈ range (r + 1),
        ((N - K).choose i * K.choose (r - i) : ℝ) * (1 + (1 / y - 1)) ^ i := by
    rw [← sum_range_reflect, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show r + 1 - 1 - i = r - i by omega, show r - (r - i) = i by omega,
      show (1 : ℝ) + (1 / y - 1) = 1 / y by ring, div_pow, one_pow,
      show y ^ r = y ^ (r - i) * y ^ i by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    field_simp
  rw [hrefl]
  have hpow : y ^ r * (N.choose r * (1 + ((N - K : ℕ) : ℝ) / N * (1 / y - 1)) ^ r) =
      N.choose r * (1 - (K : ℝ) / N + (K : ℝ) / N * y) ^ r := by
    rw [mul_left_comm, ← mul_pow]
    congr 2
    rw [Nat.cast_sub hKN]
    field_simp
    ring
  rw [← hpow]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end An

/-- Hoeffding's bound for the hypergeometric lower tail: `r` draws without replacement from `N`
items of which `K` are marked; at most `t ≤ rK/N` marked. (`i ≤ t ≤ r`, so `r − i` is exact.) -/
theorem sum_choose_mul_choose_le_exp {N K r t : ℕ} (hK : K ≤ N) (hr : 1 ≤ r) (hrN : r ≤ N)
    (ht : (t : ℝ) ≤ r * K / N) :
    ∑ i ∈ range (t + 1), (K.choose i * (N - K).choose (r - i) : ℝ) ≤
      N.choose r * Real.exp (-2 * ((r : ℝ) * K / N - t) ^ 2 / r) := by
  have hN : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hp0 : 0 ≤ (K : ℝ) / N := by positivity
  have hp1 : (K : ℝ) / N ≤ 1 := by
    rw [div_le_one hNR]
    exact_mod_cast hK
  have htr : t ≤ r := by
    have : (t : ℝ) ≤ r := by
      calc (t : ℝ) ≤ r * K / N := ht
        _ = r * ((K : ℝ) / N) := by ring
        _ ≤ r * 1 := by gcongr
        _ = r := mul_one _
    exact_mod_cast this
  set p : ℝ := (K : ℝ) / N with hp_def
  set s : ℝ := r * p - t with hs_def
  have hs : 0 ≤ s := by
    rw [hs_def, hp_def]
    have : (r : ℝ) * K / N = r * ((K : ℝ) / N) := by ring
    linarith
  set l : ℝ := 4 * s / r with hl_def
  have hl : 0 ≤ l := by positivity
  set y : ℝ := Real.exp (-l) with hy_def
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hstep : ∑ i ∈ range (t + 1), (K.choose i * (N - K).choose (r - i) : ℝ) * y ^ t ≤
      N.choose r * (1 - p + p * y) ^ r := by
    calc ∑ i ∈ range (t + 1), (K.choose i * (N - K).choose (r - i) : ℝ) * y ^ t
        ≤ ∑ i ∈ range (t + 1), (K.choose i * (N - K).choose (r - i) : ℝ) * y ^ i := by
          apply sum_le_sum
          intro i hi
          have : i ≤ t := by rw [mem_range] at hi; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy0.le hy1 this) (by positivity)
      _ ≤ ∑ i ∈ range (r + 1), (K.choose i * (N - K).choose (r - i) : ℝ) * y ^ i :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
            (fun i _ _ => by positivity)
      _ ≤ _ := An.hyper_mgf_le hK hN hy0 hy1
  rw [← sum_mul] at hstep
  have hhoef : 1 - p + p * y ≤ Real.exp (p * (-l) + (-l) ^ 2 / 8) := An.bernoulli_mgf_le hp0 hp1 _
  have hpos : 0 ≤ 1 - p + p * y := by nlinarith
  have hfin : ∑ i ∈ range (t + 1), (K.choose i * (N - K).choose (r - i) : ℝ) ≤
      N.choose r * Real.exp (p * (-l) + (-l) ^ 2 / 8) ^ r / y ^ t := by
    rw [le_div_iff₀ (pow_pos hy0 t)]
    refine hstep.trans ?_
    gcongr
  refine hfin.trans (le_of_eq ?_)
  rw [hy_def, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_div_assoc, ← Real.exp_sub]
  congr 2
  have : (r : ℝ) * K / N - t = s := by rw [hs_def, hp_def]; ring
  rw [this, hl_def, hs_def]
  field_simp
  ring

end CommunicationComplexity.NOF.DisjRand
