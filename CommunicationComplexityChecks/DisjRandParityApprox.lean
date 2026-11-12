import CommunicationComplexity

/-!
# Sanity checks for [RY15] Theorem 3

These examples test `NOF/DisjRand/ParityApprox.lean` (Stage 2 of `NOF_DISJ_RAND_PLAN.md`):

* **`pow2Ceil`** at `0, …, 4` from the library lemmas (`pow2Ceil_two_pow`,
  `pow2Ceil_of_lt_of_le`);
* **the basis at `m = 4`**: all values `b_i(t)` for `i, t ≤ 4` (`b_1 = x/2`, `b_2 = x(x−2)/2`,
  `b_3 = (4/3) x(x−1)(x−2)`, `b_4 = (2/3) x(x−1)(x−2)(x−3)`), `natDegree b_i = i` for every
  `i ≤ m` (all `μ`), the leading coefficient of `b_2`, and `b_i((m/I) r) = 2^i binom(r, i)`;
* **[RY15] Lemma 11 at `m = 4`**: the exact value of `Corr_j(b_i)` for all `1 ≤ j ≤ 4` and
  `i ≤ 4`, computed directly from the definition, and the four cases of the lemma instantiated
  at entries of the table. The diagonal is `(−1)^j` (so `−1` at `j = 1, 3`; [RY15] write `1`),
  and the entries with `i > J` (`j = 1`: `−2, −16, −8`; `j = 2`: `8, 4`) are nonzero, so the
  bound `8^i` of the last case is needed;
* **[RY15] Lemma 10** at `m = 8`, `i = 3` (`I = 4`, `b_3 = t(t−2)(t−4)/6`): `b_3(8) = 32` and
  `b_3(3) = −1/2` (an evaluation point between two roots), both within `8^3`;
* **`parityApprox` is not vacuous**: for `f t = t` at `m = 4`, `d = 2` and `δ = 0` the hypothesis
  holds (every correlation with `j ≥ 2` vanishes) and the conclusion gives a polynomial of degree
  `≤ 1` equal to `t` at `0, …, 4`; at `d = 1` the hypothesis fails for every `δ < 2^{13}`
  (`Corr_1 = −2`); when `d > m` the conclusion holds for every `f` (here `(−1)^t` at `m = 2`,
  `d = 3`), with `δ = 0`.
-/

namespace CommunicationComplexityChecks.DisjRandParityApprox

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjRand
  Finset

/-! ### `pow2Ceil` at small arguments -/

theorem pow2Ceil_zero' : pow2Ceil 0 = 1 := by simp [pow2Ceil_def]
theorem pow2Ceil_one' : pow2Ceil 1 = 1 := by simp [pow2Ceil_def]
theorem pow2Ceil_two' : pow2Ceil 2 = 2 := PA.pow2Ceil_two_pow 1
theorem pow2Ceil_three' : pow2Ceil 3 = 4 :=
  PA.pow2Ceil_of_lt_of_le (k := 1) (by norm_num) (by norm_num)
theorem pow2Ceil_four' : pow2Ceil 4 = 4 := PA.pow2Ceil_two_pow 2

/-! ### The basis at `m = 4` -/

example : ∀ t : ℝ, (PA.basis 4 0).eval t = 1 := by
  intro t; rw [PA.basis_zero, Polynomial.eval_one]

example : (PA.basis 4 1).eval 0 = 0 ∧ (PA.basis 4 1).eval 1 = 1 / 2 ∧
    (PA.basis 4 1).eval 2 = 1 ∧ (PA.basis 4 1).eval 3 = 3 / 2 ∧ (PA.basis 4 1).eval 4 = 2 := by
  simp only [PA.basis_eval, PA.scale, pow2Ceil_one', prod_range_succ, prod_range_zero]
  norm_num

example : (PA.basis 4 2).eval 0 = 0 ∧ (PA.basis 4 2).eval 1 = -1 / 2 ∧
    (PA.basis 4 2).eval 2 = 0 ∧ (PA.basis 4 2).eval 3 = 3 / 2 ∧ (PA.basis 4 2).eval 4 = 4 := by
  simp only [PA.basis_eval, PA.scale, pow2Ceil_two', prod_range_succ, prod_range_zero]
  norm_num

example : (PA.basis 4 3).eval 0 = 0 ∧ (PA.basis 4 3).eval 1 = 0 ∧ (PA.basis 4 3).eval 2 = 0 ∧
    (PA.basis 4 3).eval 3 = 8 ∧ (PA.basis 4 3).eval 4 = 32 := by
  simp only [PA.basis_eval, PA.scale, pow2Ceil_three', prod_range_succ, prod_range_zero]
  norm_num

example : (PA.basis 4 4).eval 0 = 0 ∧ (PA.basis 4 4).eval 1 = 0 ∧ (PA.basis 4 4).eval 2 = 0 ∧
    (PA.basis 4 4).eval 3 = 0 ∧ (PA.basis 4 4).eval 4 = 16 := by
  simp only [PA.basis_eval, PA.scale, pow2Ceil_four', prod_range_succ, prod_range_zero]
  norm_num [Nat.factorial]

/-- `natDegree b_i = i` for every `i ≤ m = 2^μ`. -/
example (μ i : ℕ) (hi : i ≤ 2 ^ μ) : (PA.basis (2 ^ μ) i).natDegree = i :=
  PA.basis_natDegree (PA.scale_pos hi).ne'

example : ∀ i ≤ 4, (PA.basis (2 ^ 2) i).natDegree = i :=
  fun _ hi => PA.basis_natDegree (PA.scale_pos hi).ne'

/-- The leading coefficient of `b_2 = x(x − 2)/2` at `m = 4`. -/
example : (PA.basis 4 2).coeff 2 = 1 / 2 := by
  have hmon : (∏ s ∈ range 2, (Polynomial.X - Polynomial.C ((s : ℝ) * PA.scale 4 2))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hdeg : (∏ s ∈ range 2,
      (Polynomial.X - Polynomial.C ((s : ℝ) * PA.scale 4 2))).natDegree = 2 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  have h1 := hmon.coeff_natDegree
  rw [hdeg] at h1
  rw [PA.basis, Polynomial.coeff_C_mul, h1, PA.scale, pow2Ceil_two']
  norm_num

/-- `b_i((m/I) r) = 2^i binom(r, i)`: at `m = 4`, `i = 3` (`m / I = 1`) and `r = 4`. -/
example : (PA.basis 4 3).eval ((4 / pow2Ceil 3 * 4 : ℕ) : ℝ) = 32 := by
  rw [PA.basis_eval_mul (by rw [PA.scale, pow2Ceil_three']; norm_num)]
  norm_num [Nat.choose]

/-! ### [RY15] Lemma 11 at `m = 4`: the full table -/

example : parityCorr 4 1 (fun t => (PA.basis 4 0).eval (t : ℝ)) = 0 ∧
    parityCorr 4 1 (fun t => (PA.basis 4 1).eval (t : ℝ)) = -1 ∧
    parityCorr 4 1 (fun t => (PA.basis 4 2).eval (t : ℝ)) = -2 ∧
    parityCorr 4 1 (fun t => (PA.basis 4 3).eval (t : ℝ)) = -16 ∧
    parityCorr 4 1 (fun t => (PA.basis 4 4).eval (t : ℝ)) = -8 := by
  simp only [PA.parityCorr_eq_sum, sum_range_succ, sum_range_zero, PA.basis_eval, PA.scale,
    pow2Ceil_zero', pow2Ceil_one', pow2Ceil_two', pow2Ceil_three', pow2Ceil_four',
    prod_range_succ, prod_range_zero]
  norm_num [Nat.choose, Nat.factorial]

example : parityCorr 4 2 (fun t => (PA.basis 4 0).eval (t : ℝ)) = 0 ∧
    parityCorr 4 2 (fun t => (PA.basis 4 1).eval (t : ℝ)) = 0 ∧
    parityCorr 4 2 (fun t => (PA.basis 4 2).eval (t : ℝ)) = 1 ∧
    parityCorr 4 2 (fun t => (PA.basis 4 3).eval (t : ℝ)) = 8 ∧
    parityCorr 4 2 (fun t => (PA.basis 4 4).eval (t : ℝ)) = 4 := by
  simp only [PA.parityCorr_eq_sum, sum_range_succ, sum_range_zero, PA.basis_eval, PA.scale,
    pow2Ceil_zero', pow2Ceil_one', pow2Ceil_two', pow2Ceil_three', pow2Ceil_four',
    prod_range_succ, prod_range_zero]
  norm_num [Nat.choose, Nat.factorial]

example : parityCorr 4 3 (fun t => (PA.basis 4 0).eval (t : ℝ)) = 0 ∧
    parityCorr 4 3 (fun t => (PA.basis 4 1).eval (t : ℝ)) = 0 ∧
    parityCorr 4 3 (fun t => (PA.basis 4 2).eval (t : ℝ)) = 0 ∧
    parityCorr 4 3 (fun t => (PA.basis 4 3).eval (t : ℝ)) = -1 ∧
    parityCorr 4 3 (fun t => (PA.basis 4 4).eval (t : ℝ)) = 0 := by
  simp only [PA.parityCorr_eq_sum, sum_range_succ, sum_range_zero, PA.basis_eval, PA.scale,
    pow2Ceil_zero', pow2Ceil_one', pow2Ceil_two', pow2Ceil_three', pow2Ceil_four',
    prod_range_succ, prod_range_zero]
  norm_num [Nat.choose, Nat.factorial]

example : parityCorr 4 4 (fun t => (PA.basis 4 0).eval (t : ℝ)) = 0 ∧
    parityCorr 4 4 (fun t => (PA.basis 4 1).eval (t : ℝ)) = 0 ∧
    parityCorr 4 4 (fun t => (PA.basis 4 2).eval (t : ℝ)) = 0 ∧
    parityCorr 4 4 (fun t => (PA.basis 4 3).eval (t : ℝ)) = 0 ∧
    parityCorr 4 4 (fun t => (PA.basis 4 4).eval (t : ℝ)) = 1 := by
  simp only [PA.parityCorr_eq_sum, sum_range_succ, sum_range_zero, PA.basis_eval, PA.scale,
    pow2Ceil_zero', pow2Ceil_one', pow2Ceil_two', pow2Ceil_three', pow2Ceil_four',
    prod_range_succ, prod_range_zero]
  norm_num [Nat.choose, Nat.factorial]

/-! ### The four cases of Lemma 11, instantiated -/

/-- `i < j`: `Corr_3(b_2) = 0` (for every `m`). -/
example : parityCorr (2 ^ 2) 3 (fun t => (PA.basis (2 ^ 2) 2).eval (t : ℝ)) = 0 :=
  PA.corr_basis_of_lt (by norm_num)

/-- `i = j`: `Corr_3(b_3) = (−1)^3 = −1`. -/
example : parityCorr (2 ^ 2) 3 (fun t => (PA.basis (2 ^ 2) 3).eval (t : ℝ)) = -1 := by
  rw [PA.corr_basis_self (by norm_num)]; norm_num

/-- `j < i ≤ J`: `Corr_3(b_4) = 0`, since `J = pow2Ceil 3 = 4`. -/
example : parityCorr (2 ^ 2) 3 (fun t => (PA.basis (2 ^ 2) 4).eval (t : ℝ)) = 0 :=
  PA.corr_basis_of_lt_of_le (by norm_num) (by rw [pow2Ceil_three']) (by norm_num)

/-- `i > J`: `|Corr_1(b_3)| ≤ 8^3` (the value is `−16`). -/
example : |parityCorr (2 ^ 2) 1 (fun t => (PA.basis (2 ^ 2) 3).eval (t : ℝ))| ≤ 8 ^ 3 :=
  PA.abs_corr_basis_le (by norm_num)

/-! ### [RY15] Lemma 10 at `m = 8`, `i = 3` -/

example : (PA.basis 8 3).eval 8 = 32 ∧ (PA.basis 8 3).eval 3 = -1 / 2 := by
  simp only [PA.basis_eval, PA.scale, pow2Ceil_three', prod_range_succ, prod_range_zero]
  norm_num

example : |(PA.basis (2 ^ 3) 3).eval ((8 : ℕ) : ℝ)| ≤ 8 ^ 3 ∧
    |(PA.basis (2 ^ 3) 3).eval ((3 : ℕ) : ℝ)| ≤ 8 ^ 3 :=
  ⟨PA.abs_basis_eval_le (by norm_num) (by norm_num),
    PA.abs_basis_eval_le (by norm_num) (by norm_num)⟩

/-! ### `parityApprox` on concrete functions -/

/-- For `f t = t`, every correlation with `j ≥ 2` vanishes (a polynomial of degree `1 < j`). -/
theorem corr_id_eq_zero {j : ℕ} (hj : 2 ≤ j) (m : ℕ) : parityCorr m j (fun t => (t : ℝ)) = 0 := by
  have h := PA.parityCorr_eval_eq_zero (P := Polynomial.X) (j := j)
    (by rw [Polynomial.natDegree_X]; omega) m
  simpa only [Polynomial.eval_X] using h

/-- `parityApprox` at `f t = t`, `m = 4`, `d = 2`, `δ = 0`: the hypothesis holds, and the
conclusion is a polynomial of degree `≤ 1` that equals `t` at `t = 0, …, 4`. -/
example : ∃ g : Polynomial ℝ, g.natDegree < 2 ∧ ∀ t : ℕ, t ≤ 2 ^ 2 → g.eval (t : ℝ) = t := by
  obtain ⟨g, hg, hgt⟩ := parityApprox 2 2 (fun t => (t : ℝ)) 0 (by norm_num) le_rfl
    (fun j hj _ => by rw [corr_id_eq_zero hj, abs_zero, zero_div])
  exact ⟨g, hg, fun t ht => sub_eq_zero.1 (abs_nonpos_iff.1 (hgt t ht))⟩

/-- At `d = 1` the hypothesis fails for `f t = t` unless `δ ≥ 2 · 2^{12}`: `Corr_1 = −2`. -/
example (δ : ℝ) (hδ : δ < 2 * 2 ^ 12) :
    ¬ ∀ j, 1 ≤ j → j ≤ 2 ^ 2 →
      |parityCorr (2 ^ 2) j (fun t => (t : ℝ))| ≤ δ / 2 ^ (12 * pow2Ceil j) := by
  intro h
  have h1 := h 1 le_rfl (by norm_num)
  have hc : parityCorr (2 ^ 2) 1 (fun t => (t : ℝ)) = -2 := by
    simp only [PA.parityCorr_eq_sum, sum_range_succ, sum_range_zero, pow2Ceil_one']
    norm_num
  rw [hc, pow2Ceil_one', le_div_iff₀ (by positivity)] at h1
  norm_num at h1
  linarith

/-- `d > m`: at `m = 2` and `d = 3` the hypothesis is vacuous and `parityApprox` interpolates any
`f` exactly (here `(−1)^t`). -/
example : ∃ g : Polynomial ℝ, g.natDegree < 3 ∧
    ∀ t : ℕ, t ≤ 2 ^ 1 → |g.eval (t : ℝ) - (-1) ^ t| ≤ 0 :=
  parityApprox 1 3 (fun t => (-1 : ℝ) ^ t) 0 (by norm_num) le_rfl
    (fun j hj hj' => absurd (hj.trans hj') (by norm_num))

end CommunicationComplexityChecks.DisjRandParityApprox
