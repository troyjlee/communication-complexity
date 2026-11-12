import CommunicationComplexity

/-!
# Sanity checks for the analytic lemmas of the randomized disjointness bound

These examples test `NOF/DisjRand/Analytic.lean` and `NOF/DisjRand/Recurrence.lean` (Stage 6 of
`NOF_DISJ_RAND_PLAN.md`):

* **the laws of [She13] Lemma 4.8** at `m = 1, 2` by exact arithmetic: `α_{1,1} = (1/2, 1/2, 0)`,
  `α_{1,2} = (0, 1/2, 1/2)`, `β_1 = (3/10, 3/5, 1/10)`, and `α_{2,1}`, `β_2`;
* **the `χ²` sums** at `m = 1, 2, 3`, `j = 1, 2` by exact arithmetic (`1/4`, `23/12`, `61/324`,
  `857/648`, `227/1600`, `8191/8000`), against the bound `9/(2m)`; they agree with the closed
  forms of the module docstring, and they are far from `0`, so the bound is not vacuous;
* **the Hellinger bound** at `m = 1`, and the hypotheses `1 ≤ m`, `j ∈ {1, 2}` are satisfiable;
* **the binomial tails** at `n = 10`, `t = 2` (`Σ_{i ≤ 2} C(10, i) = 56`, against
  `(3/2)^{10} · 4` and `2^{10} e^{−9/5}`), and the edge cases `t = 0` and `2t = n`;
* **the hypergeometric tail** at `N = 10`, `K = 5`, `r = 4`, `t = 1` (`Σ = 55`, against
  `210 e^{−1/2}`), and the degenerate `K = 0`, where it is an equality;
* **`recurrence_bound`** on a hand-made `A` (`A(1, d, 0) = 1`, else `0`): all hypotheses hold
  (the recurrence because `M ≥ 0` follows from the bound hypothesis), and the conclusion at
  `k = 1`, `ℓ = 0` is `1 ≤ 1`; the constant `A ≡ 1` violates the base case, and indeed violates
  the conclusion for small `p, q`;
* **the estimates** at sample points: `∏_{i ≤ k} (1 − (3/4)^i) ≥ 1/100` at `k = 0, 3, 20`;
  `(2eD)^{1/D} ≤ 2e` at `D = 1` (equality) and `D = 2`; `√y e^{−y/(2C)} ≤ √(C/e)` with equality
  at `y = C`.
-/

namespace CommunicationComplexityChecks.DisjRandAnalytic

open Finset CommunicationComplexity.NOF.DisjRand

/-! ### The laws of Lemma 4.8 -/

example : hypAlpha 1 1 1 = 1 / 2 ∧ hypAlpha 1 1 2 = 1 / 2 ∧ hypAlpha 1 1 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [hypAlpha, Nat.choose]

example : hypAlpha 1 2 1 = 0 ∧ hypAlpha 1 2 2 = 1 / 2 ∧ hypAlpha 1 2 3 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [hypAlpha, Nat.choose]

example : hypBeta 1 1 = 3 / 10 ∧ hypBeta 1 2 = 3 / 5 ∧ hypBeta 1 3 = 1 / 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [hypBeta, Nat.choose]

example : hypAlpha 2 1 1 = 1 / 6 ∧ hypAlpha 2 1 2 = 2 / 3 ∧ hypAlpha 2 1 4 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [hypAlpha, Nat.choose]

example : hypBeta 2 1 = 4 / 35 ∧ hypBeta 2 2 = 18 / 35 ∧ hypBeta 2 3 = 12 / 35 ∧
    hypBeta 2 4 = 1 / 35 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [hypBeta, Nat.choose]

/-- `β_m` vanishes at `0` (its support is `{1, …, m + 2}`). -/
example (m : ℕ) : hypBeta m 0 = 0 := by simp [hypBeta]

/-- The sums at `m = 0` (allowed by `sum_hypAlpha`, `sum_hypBeta`). -/
example : ∑ i ∈ Icc 1 2, hypAlpha 0 2 i = 1 ∧ ∑ i ∈ Icc 1 2, hypBeta 0 i = 1 :=
  ⟨sum_hypAlpha (Or.inr rfl), sum_hypBeta 0⟩

/-! ### The `χ²` sums, against `9/(2m)` -/

example : ∑ i ∈ Icc 1 3, (hypAlpha 1 1 i - hypBeta 1 i) ^ 2 / hypBeta 1 i = 1 / 4 := by
  rw [show Icc 1 3 = {1, 2, 3} by rfl]
  simp [hypAlpha, hypBeta, Nat.choose]
  norm_num

example : ∑ i ∈ Icc 1 3, (hypAlpha 1 2 i - hypBeta 1 i) ^ 2 / hypBeta 1 i = 23 / 12 := by
  rw [show Icc 1 3 = {1, 2, 3} by rfl]
  simp [hypAlpha, hypBeta, Nat.choose]
  norm_num

example : ∑ i ∈ Icc 1 4, (hypAlpha 2 1 i - hypBeta 2 i) ^ 2 / hypBeta 2 i = 61 / 324 := by
  rw [show Icc 1 4 = {1, 2, 3, 4} by rfl]
  simp [hypAlpha, hypBeta, Nat.choose]
  norm_num

example : ∑ i ∈ Icc 1 4, (hypAlpha 2 2 i - hypBeta 2 i) ^ 2 / hypBeta 2 i = 857 / 648 := by
  rw [show Icc 1 4 = {1, 2, 3, 4} by rfl]
  simp [hypAlpha, hypBeta, Nat.choose]
  norm_num

example : ∑ i ∈ Icc 1 5, (hypAlpha 3 1 i - hypBeta 3 i) ^ 2 / hypBeta 3 i = 227 / 1600 := by
  rw [show Icc 1 5 = {1, 2, 3, 4, 5} by rfl]
  simp [hypAlpha, hypBeta, Nat.choose]
  norm_num

example : ∑ i ∈ Icc 1 5, (hypAlpha 3 2 i - hypBeta 3 i) ^ 2 / hypBeta 3 i = 8191 / 8000 := by
  rw [show Icc 1 5 = {1, 2, 3, 4, 5} by rfl]
  simp [hypAlpha, hypBeta, Nat.choose]
  norm_num

/-- The theorem at `m = 3`, `j = 2`: `8191/8000 ≤ 3/2`, and `3 · 8191/8000 ≈ 3.07 < 9/2`. -/
example : ∑ i ∈ Icc 1 5, (hypAlpha 3 2 i - hypBeta 3 i) ^ 2 / hypBeta 3 i ≤ 9 / (2 * 3) := by
  exact_mod_cast chiSq_hypAlpha_hypBeta_le (m := 3) (j := 2) (by norm_num) (Or.inr rfl)

/-- The closed form `χ²(α_{m,2} ‖ β_m) = (18m⁵ + 93m⁴ + 149m³ + 62m² − 30m − 16) /
(2(m+1)³(m+2)²(2m−1))` at `m = 1, 2, 3` matches the exact sums above. -/
example : (fun m : ℚ => (18 * m ^ 5 + 93 * m ^ 4 + 149 * m ^ 3 + 62 * m ^ 2 - 30 * m - 16) /
      (2 * (m + 1) ^ 3 * (m + 2) ^ 2 * (2 * m - 1))) 1 = 23 / 12 ∧
    (fun m : ℚ => (18 * m ^ 5 + 93 * m ^ 4 + 149 * m ^ 3 + 62 * m ^ 2 - 30 * m - 16) /
      (2 * (m + 1) ^ 3 * (m + 2) ^ 2 * (2 * m - 1))) 2 = 857 / 648 ∧
    (fun m : ℚ => (18 * m ^ 5 + 93 * m ^ 4 + 149 * m ^ 3 + 62 * m ^ 2 - 30 * m - 16) /
      (2 * (m + 1) ^ 3 * (m + 2) ^ 2 * (2 * m - 1))) 3 = 8191 / 8000 := by
  norm_num

/-! ### The Hellinger bound -/

example : ∑ i ∈ Icc 1 3, (Real.sqrt (hypAlpha 1 2 i) - Real.sqrt (hypBeta 1 i)) ^ 2 ≤ 9 / 2 := by
  have := hellinger_hypAlpha_hypBeta_le (m := 1) (j := 2) le_rfl (Or.inr rfl)
  norm_num at this ⊢
  exact this

/-! ### Binomial tails -/

lemma sum_choose_ten : ∑ i ∈ range (2 + 1), ((10 : ℕ).choose i : ℝ) = 56 := by
  simp [sum_range_succ, Nat.choose]
  norm_num

example : (56 : ℝ) ≤ (1 + 1 / 2) ^ 10 / (1 / 2) ^ 2 := by
  have := sum_range_choose_le_div_pow (n := 10) (t := 2) (x := 1 / 2) (by norm_num) (by norm_num)
  rwa [sum_choose_ten] at this

example : (56 : ℝ) ≤ 2 ^ 10 * Real.exp (-2 * ((10 : ℕ) / 2 - (2 : ℕ) : ℝ) ^ 2 / (10 : ℕ)) := by
  have := sum_range_choose_le_exp (n := 10) (t := 2) (by norm_num) (by norm_num)
  rwa [sum_choose_ten] at this

/-- The right-hand side at `n = 10`, `t = 2` is `2^{10} e^{−9/5} ≈ 169`, well above `56`, and
below the trivial `2^{10}`. -/
example : 2 ^ 10 * Real.exp (-2 * ((10 : ℕ) / 2 - (2 : ℕ) : ℝ) ^ 2 / (10 : ℕ)) < 2 ^ 10 := by
  have : Real.exp (-2 * ((10 : ℕ) / 2 - (2 : ℕ) : ℝ) ^ 2 / (10 : ℕ)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by norm_num)
  linarith

/-- `t = 0`: `1 ≤ 2^n e^{−n/2}`. -/
example (n : ℕ) (hn : 0 < n) :
    (1 : ℝ) ≤ 2 ^ n * Real.exp (-2 * ((n : ℝ) / 2 - (0 : ℕ)) ^ 2 / n) := by
  have := sum_range_choose_le_exp (n := n) (t := 0) hn (by omega)
  simpa using this

/-- `2t = n`: the bound is `2^n`, the full sum. -/
example (t : ℕ) (ht : 0 < t) :
    ∑ i ∈ range (t + 1), ((2 * t).choose i : ℝ) ≤ 2 ^ (2 * t) := by
  have := sum_range_choose_le_exp (n := 2 * t) (t := t) (by omega) le_rfl
  have h0 : ((2 * t : ℕ) : ℝ) / 2 - (t : ℝ) = 0 := by push_cast; ring
  rwa [h0, sq, mul_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at this

/-! ### The hypergeometric tail -/

lemma sum_hyper_ten : ∑ i ∈ range (1 + 1), ((5 : ℕ).choose i * (10 - 5 : ℕ).choose (4 - i) : ℝ) =
    55 := by
  simp [sum_range_succ, Nat.choose]
  norm_num

example : (55 : ℝ) ≤ (10 : ℕ).choose 4 *
    Real.exp (-2 * (((4 : ℕ) : ℝ) * (5 : ℕ) / (10 : ℕ) - (1 : ℕ)) ^ 2 / (4 : ℕ)) := by
  have := sum_choose_mul_choose_le_exp (N := 10) (K := 5) (r := 4) (t := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rwa [sum_hyper_ten] at this

/-- The hypotheses are satisfiable with `t` at its maximum `rK/N` (then the bound is `C(N, r)`). -/
example : ∑ i ∈ range (2 + 1), ((5 : ℕ).choose i * (10 - 5 : ℕ).choose (4 - i) : ℝ) ≤
    (10 : ℕ).choose 4 *
      Real.exp (-2 * (((4 : ℕ) : ℝ) * (5 : ℕ) / (10 : ℕ) - (2 : ℕ)) ^ 2 / (4 : ℕ)) :=
  sum_choose_mul_choose_le_exp (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `K = 0` forces `t = 0`, and the bound is the equality `C(N, r) ≤ C(N, r)`. -/
example (N r : ℕ) :
    ∑ i ∈ range (0 + 1), ((0 : ℕ).choose i * (N - 0).choose (r - i) : ℝ) = N.choose r ∧
    (N.choose r : ℝ) * Real.exp (-2 * ((r : ℝ) * (0 : ℕ) / N - (0 : ℕ)) ^ 2 / r) = N.choose r := by
  constructor
  · simp
  · simp

/-! ### Lemma 4.17 on a hand-made `A` -/

/-- `A(1, d, 0) = 1` and `A = 0` otherwise. -/
noncomputable def handA (k _d : ℕ) (ℓ : Fin 2 → ℕ) : ℝ := if k = 1 ∧ ∀ t, ℓ t = 0 then 1 else 0

lemma handA_nonneg (k d : ℕ) (ℓ : Fin 2 → ℕ) : 0 ≤ handA k d ℓ := by
  unfold handA; split_ifs <;> norm_num

lemma handA_le_one (k d : ℕ) (ℓ : Fin 2 → ℕ) : handA k d ℓ ≤ 1 := by
  unfold handA; split_ifs <;> norm_num

lemma handA_base (d : ℕ) (ℓ : Fin 2 → ℕ) (h : ∃ t, ℓ t ≠ 0) : handA 1 d ℓ = 0 := by
  obtain ⟨t, ht⟩ := h
  unfold handA
  rw [ite_eq_right_iff]
  intro h'
  exact absurd (h'.2 t) ht

lemma handA_rec (p q : ℕ → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    ∀ k, 2 ≤ k → ∀ (d : ℕ) (ℓ : Fin 2 → ℕ) (M : (Fin 2 → ℕ) → (Fin 2 → ℕ) → ℝ),
      (∀ i j ℓ' : Fin 2 → ℕ, (∀ t, 2 * (ℓ t - i t - (d + 1) * j t) ≤ ℓ' t) →
        handA (k - 1) (d + 1) ℓ' ≤ M i j) →
      handA k d ℓ ^ 2 ≤ ∑ i ∈ Fintype.piFinset fun t => range (ℓ t + 1),
        ∑ j ∈ Fintype.piFinset fun t => range (ℓ t + 1),
          (∏ t, ((ℓ t).choose (i t) * (ℓ t - i t).choose (j t) : ℝ) * p k ^ i t * q k ^ j t) *
            M i j := by
  intro k hk d ℓ M hM
  have hA : handA k d ℓ = 0 := by
    unfold handA
    rw [ite_eq_right_iff]
    intro h
    omega
  rw [hA, sq, mul_zero]
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  have hMij : 0 ≤ M i j :=
    (handA_nonneg _ _ _).trans (hM i j (fun t => 2 * (ℓ t - i t - (d + 1) * j t)) fun t => le_rfl)
  have hpk := hp k
  have hqk := hq k
  positivity

/-- All hypotheses of `recurrence_bound` hold for `handA` (with any positive `p, q`), and the
conclusion at `k = 1`, `ℓ = 0` is `1 ≤ 1`. -/
example (d : ℕ) :
    handA 1 d 0 ^ 2 ≤ (∑ _i ∈ Icc (1 : ℕ) 1, (1 : ℝ) / 100 +
      8 * ∑ i ∈ Icc (1 : ℕ) 1, ((1 : ℝ) / 100) ^ (1 / ((d : ℝ) + (1 : ℕ) - (i : ℝ) + 1))) ^
        ∑ t, (0 : Fin 2 → ℕ) t :=
  recurrence_bound handA (fun _ => 1 / 100) (fun _ => 1 / 100) (fun _ => by norm_num)
    (fun _ => by norm_num) handA_nonneg handA_le_one handA_base
    (handA_rec _ _ (fun _ => by norm_num) (fun _ => by norm_num)) le_rfl d 0

example (d : ℕ) : handA 1 d 0 = 1 := by simp [handA]

/-- At `k = 3`, `ℓ = (1, 2)`: the conclusion is nontrivial (`handA = 0`). -/
example :
    handA 3 0 ![1, 2] ^ 2 ≤ (∑ _i ∈ Icc (1 : ℕ) 3, (1 : ℝ) / 100 +
      8 * ∑ i ∈ Icc (1 : ℕ) 3, ((1 : ℝ) / 100) ^ (1 / (((0 : ℕ) : ℝ) + (3 : ℕ) - (i : ℝ) + 1))) ^
        ∑ t, (![1, 2] : Fin 2 → ℕ) t :=
  recurrence_bound handA (fun _ => 1 / 100) (fun _ => 1 / 100) (fun _ => by norm_num)
    (fun _ => by norm_num) handA_nonneg handA_le_one handA_base
    (handA_rec _ _ (fun _ => by norm_num) (fun _ => by norm_num)) (by norm_num) 0 ![1, 2]

/-- The base hypothesis matters: `A ≡ 1` violates the conclusion at `k = 1`, `d = 0`, `ℓ = (1, 0)`
for `p = q = 1/100`, since the base there is `1/100 + 8/100 < 1`. -/
example : ¬ ((1 : ℝ) ^ 2 ≤ (∑ _i ∈ Icc (1 : ℕ) 1, (1 : ℝ) / 100 +
      8 * ∑ i ∈ Icc (1 : ℕ) 1, ((1 : ℝ) / 100) ^ (1 / (((0 : ℕ) : ℝ) + (1 : ℕ) - (i : ℝ) + 1))) ^
        ∑ t, (![1, 0] : Fin 2 → ℕ) t) := by
  simp
  norm_num

/-! ### The estimates of Theorem 4.18 -/

example : (1 : ℝ) / 100 ≤ ∏ i ∈ Icc 1 0, (1 - (3 / 4 : ℝ) ^ i) := one_div_hundred_le_prod 0

example : (1 : ℝ) / 100 ≤ ∏ i ∈ Icc 1 3, (1 - (3 / 4 : ℝ) ^ i) := one_div_hundred_le_prod 3

example : (1 : ℝ) / 100 ≤ ∏ i ∈ Icc 1 20, (1 - (3 / 4 : ℝ) ^ i) := one_div_hundred_le_prod 20

/-- The product at `k = 3` is `0.0632…`, so `1/100` is not attained early. -/
example : ∏ i ∈ Icc 1 3, (1 - (3 / 4 : ℝ) ^ i) = 7 * 37 / 4 ^ 6 := by
  rw [show Icc 1 3 = {1, 2, 3} by rfl]
  norm_num

/-- At `D = 1` the bound `(2eD)^{1/D} ≤ 2e` is an equality. -/
example : (2 * Real.exp 1 * 1) ^ (1 / (1 : ℝ)) = 2 * Real.exp 1 := by simp

example : (2 * Real.exp 1 * 2) ^ (1 / (2 : ℝ)) ≤ 2 * Real.exp 1 :=
  two_exp_mul_rpow_le (by norm_num)

/-- At `y = C` the bound `√y e^{−y/(2C)} ≤ √(C/e)` is an equality. -/
example (C : ℝ) (hC : 0 < C) :
    Real.sqrt C * Real.exp (-C / (2 * C)) = Real.sqrt (C / Real.exp 1) := by
  have h : Real.exp (-C / (2 * C)) = Real.sqrt (Real.exp 1)⁻¹ := by
    rw [show -C / (2 * C) = -1 / 2 by field_simp, ← Real.exp_neg, Real.sqrt_eq_rpow,
      ← Real.exp_mul]
    ring_nf
  rw [h, ← Real.sqrt_mul hC.le, div_eq_mul_inv]

example : Real.sqrt 3 * Real.exp (-3 / (2 * 1)) ≤ Real.sqrt (1 / Real.exp 1) :=
  sqrt_mul_exp_neg_le (by norm_num) one_pos

end CommunicationComplexityChecks.DisjRandAnalytic
