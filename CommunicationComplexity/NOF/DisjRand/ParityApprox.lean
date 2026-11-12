import CommunicationComplexity.NOF.DisjRand.Interfaces
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Lagrange

/-!
# Functions uncorrelated with parities are close to low-degree polynomials

Stage 2 of `NOF_DISJ_RAND_PLAN.md` (route §2.3.4): [RY15] Theorem 3 on the integer points,
`parityApprox : ParityApprox`. Source: [RY15] A. Rao and A. Yehudayoff, *Simplified lower bounds
on the multiparty communication complexity of disjointness*, CCC 2015 (ECCC TR14-060 rev. 1), §3,
Theorem 3 with Lemmas 10 and 11. Write `m = 2^μ`, `I = pow2Ceil i`, `J = pow2Ceil j` and
`Corr_j(h) = parityCorr m j h`. Helpers live in `CommunicationComplexity.NOF.DisjRand.PA`.

## `parityCorr`

Grouping the `2^j` vectors by weight (`PA.parityCorr_eq_sum`),
`Corr_j(h) = 2^{−j} Σ_{r ≤ j} binom(j, r) (−1)^r h((m/J) r)`. Every argument `(m/J) r` is at most
`m`, so `Corr_j` reads `h` only on `{0, …, m}` (`PA.parityCorr_congr`); it is linear
(`PA.parityCorr_sum`) and bounded by `max |h|` (`PA.abs_parityCorr_le`). A polynomial of degree
`< j` has zero alternating binomial sum (`Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`), so its
correlation with the parity of `j` bits vanishes (`PA.parityCorr_eval_eq_zero`).

## The basis

`PA.basis m i = 2^i / (i! q^i) · ∏_{s<i} (X − s q)` with `q = PA.scale m i = m / I`, so
`b_i(x) = 2^i binom(x I/m, i)` and `b_0 = 1`. For `i ≤ m`, `I` divides `m` and `q ≥ 1`; then
`natDegree b_i = i` with a nonzero leading coefficient (`PA.basis_natDegree`,
`PA.basis_coeff_ne_zero`), and `b_i(q r) = 2^i binom(r, i)` for `r : ℕ` (`PA.basis_eval_mul`).
(For `i > m` the definition divides by `0`; it is never used there.)

* **Lemma 10** (`PA.abs_basis_eval_le`): `|b_i(t)| ≤ 8^i` for integers `0 ≤ t ≤ m`. With
  `y = t / q ∈ [0, I]`, `|∏_{s<i} (y − s)| ≤ ∏_{s<i} (I − s)` (`PA.abs_prod_sub_le`): factorwise
  if `y ≥ i − 1`; otherwise, with `k = ⌊y⌋ ≤ i − 2`, the product is at most
  `(k+1)! (i−1−k)! ≤ i!`. So `|b_i(t)| ≤ 2^i binom(I, i) ≤ 2^i 2^I ≤ 8^i`, as `I ≤ 2i`. [RY15]
  prove the bound on all of `[0, m]`; only the integers are needed.
* **Lemma 11**: `Corr_j(b_i)` is `0` for `i < j` (`PA.corr_basis_of_lt`, by degree), `(−1)^j`
  for `i = j` (`PA.corr_basis_self`; [RY15] write `1`, and only `|·| = 1` is used), `0` for
  `j < i ≤ J` (`PA.corr_basis_of_lt_of_le`: then `I = J` and `b_i(q r) = 0` for `r ≤ j < i`), and
  at most `8^i` in absolute value for every `i ≤ m` (`PA.abs_corr_basis_le`, from Lemma 10; used
  for `i > J`).

## The expansion and (5)

Lagrange interpolation gives a polynomial of degree `≤ m` through the values of `f` on
`{0, …, m}` (`PA.exists_interp`), and the degree-triangular `b_i` expand it, by downward
induction on the degree (`PA.exists_expansion_poly`). So `f(t) = Σ_{i ≤ m} a_i b_i(t)` for
`t ≤ m` (`PA.exists_expansion`). Lemma 11 gives `|a_j| ≤ |Corr_j f| + Σ_{J < i ≤ m} 8^i |a_i|`
(`PA.abs_coeff_le`), and the hypothesis of `ParityApprox` with `2^{12J} = 8^{4J}` turns it into
[RY15] (5), `|a_j| ≤ δ / 8^{4J} + Σ_{J < i ≤ m} 8^i |a_i|` for `d ≤ j ≤ m` (`PA.coeff_bound`).

## The dyadic induction

The proof of (6) is reorganized around tails. `PA.tail_bound` shows
`T_k = Σ_{2^k < i ≤ m} 8^i A_i ≤ ε / 8^{4·2^k}` by downward induction on `k ≤ μ` (as long as
`d ≤ 2^k + 1`): each `i` in the block `(2^k, 2^{k+1}]` has `pow2Ceil i = 2^{k+1}`, so (5) and
`T_{k+1}` give `A_i ≤ 2ε / 8^{8·2^k}`, and
`2^k · 8^{2·2^k} · 2ε / 8^{8·2^k} + ε / 8^{8·2^k} ≤ ε / 8^{4·2^k}`. [RY15] (6),
`Σ_{t=j}^{J} A_t ≤ ε / 8^{3J}`, follows (`PA.block_bound`). `PA.final_bound` splits `[d, m]` at
`D = pow2Ceil d`: `Σ_{d ≤ i ≤ m} 8^i A_i ≤ D 8^D · 2ε / 8^{4D} + ε / 8^{4D} ≤ ε`.

## The theorem (`parityApprox`)

If `d > m`, the interpolant has degree `≤ m < d` and error `0`. Otherwise `g = Σ_{i<d} a_i b_i`
has degree `< d`, and for `t ≤ m`, `|g(t) − f(t)| = |Σ_{d ≤ i ≤ m} a_i b_i(t)| ≤ Σ 8^i |a_i| ≤ δ`.
No step evaluates `f` off `{0, …, m}`, and every division is by a quantity proved positive.
-/

namespace CommunicationComplexity.NOF

open Finset Polynomial
open scoped Nat

namespace DisjRand.PA

/-! ### `pow2Ceil` -/

/-- `pow2Ceil j` is positive. -/
theorem pow2Ceil_pos (j : ℕ) : 0 < pow2Ceil j := by
  rw [pow2Ceil_def]; positivity

/-- `j ≤ pow2Ceil j`. -/
theorem le_pow2Ceil (j : ℕ) : j ≤ pow2Ceil j :=
  Nat.le_pow_clog (by norm_num) j

/-- For `j ≤ 2^μ`, `pow2Ceil j ≤ 2^μ`. -/
theorem pow2Ceil_le_pow {j μ : ℕ} (h : j ≤ 2 ^ μ) : pow2Ceil j ≤ 2 ^ μ :=
  Nat.pow_le_pow_right (by norm_num) (Nat.clog_le_of_le_pow h)

/-- For `j ≤ 2^μ`, `pow2Ceil j` divides `2^μ`, so `2^μ / pow2Ceil j` is exact. -/
theorem pow2Ceil_dvd {j μ : ℕ} (h : j ≤ 2 ^ μ) : pow2Ceil j ∣ 2 ^ μ :=
  Nat.pow_dvd_pow 2 (Nat.clog_le_of_le_pow h)

/-- For `j ≥ 1`, `pow2Ceil j ≤ 2 j`. -/
theorem pow2Ceil_le_two_mul {j : ℕ} (hj : 1 ≤ j) : pow2Ceil j ≤ 2 * j := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hj
  · simp [pow2Ceil_def]
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hj
    have h2 := Nat.clog_pos (b := 2) (by norm_num) hj
    rw [pow2Ceil_def]
    obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 j = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h2).symm⟩
    rw [hc, Nat.pred_succ] at h1
    rw [hc, pow_succ]
    omega

/-- Every `i ∈ [j, pow2Ceil j]` has `pow2Ceil i = pow2Ceil j`. -/
theorem pow2Ceil_eq_of_le {i j : ℕ} (hji : j ≤ i) (hi : i ≤ pow2Ceil j) :
    pow2Ceil i = pow2Ceil j := by
  rw [pow2Ceil_def] at hi ⊢
  rw [pow2Ceil_def]
  congr 1
  exact le_antisymm (Nat.clog_le_of_le_pow hi) (Nat.clog_mono_right 2 hji)

/-- `pow2Ceil (2^k) = 2^k`. -/
theorem pow2Ceil_two_pow (k : ℕ) : pow2Ceil (2 ^ k) = 2 ^ k := by
  rw [pow2Ceil_def, Nat.clog_pow 2 k (by norm_num)]

/-- Every `i` in the dyadic block `(2^k, 2^{k+1}]` has `pow2Ceil i = 2^{k+1}`. -/
theorem pow2Ceil_of_lt_of_le {i k : ℕ} (h1 : 2 ^ k < i) (h2 : i ≤ 2 ^ (k + 1)) :
    pow2Ceil i = 2 ^ (k + 1) := by
  rw [pow2Ceil_def]
  congr 1
  exact le_antisymm (Nat.clog_le_of_le_pow h2) ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 h1)

/-! ### The binomial form of `parityCorr` -/

/-- A sum over `{0,1}^j` of a function of the weight: `Σ_y F(|y|) = Σ_r binom(j, r) F(r)`. -/
theorem sum_boolFun_card (j : ℕ) (F : ℕ → ℝ) :
    ∑ y : Fin j → Bool, F (univ.filter fun i => y i = true).card =
      ∑ r ∈ range (j + 1), (j.choose r : ℝ) * F r := by
  let e : (Fin j → Bool) ≃ Finset (Fin j) :=
    { toFun := fun y => univ.filter fun i => y i = true
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun y => by funext i; simp
      right_inv := fun s => by ext i; simp }
  rw [Fintype.sum_equiv e (fun y => F (univ.filter fun i => y i = true).card)
    (fun s => F s.card) (fun y => rfl), ← Finset.powerset_univ,
    Finset.sum_powerset_apply_card]
  simp [nsmul_eq_mul]

/-- The binomial form `Corr_j(h) = 2^{−j} Σ_{r ≤ j} binom(j, r) h((m/J) r) (−1)^r`. -/
theorem parityCorr_eq_sum (m j : ℕ) (h : ℕ → ℝ) :
    parityCorr m j h = (∑ r ∈ range (j + 1),
      (j.choose r : ℝ) * (h (m / pow2Ceil j * r) * (-1) ^ r)) / 2 ^ j := by
  rw [parityCorr_def]
  congr 1
  exact sum_boolFun_card j (fun r => h (m / pow2Ceil j * r) * (-1) ^ r)

/-- `Corr_j(h)` depends only on the values of `h` on `{0, …, m}`. -/
theorem parityCorr_congr {m j : ℕ} {h h' : ℕ → ℝ} (hh : ∀ t ≤ m, h t = h' t) :
    parityCorr m j h = parityCorr m j h' := by
  rw [parityCorr_eq_sum, parityCorr_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [hh]
  calc m / pow2Ceil j * r ≤ m / pow2Ceil j * pow2Ceil j :=
        Nat.mul_le_mul_left _ ((Nat.lt_succ_iff.1 (mem_range.1 hr)).trans (le_pow2Ceil j))
    _ ≤ m := Nat.div_mul_le_self m _

/-- `Corr_j` is linear. -/
theorem parityCorr_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h : ι → ℕ → ℝ) (m j : ℕ) :
    parityCorr m j (fun t => ∑ i ∈ s, a i * h i t) = ∑ i ∈ s, a i * parityCorr m j (h i) := by
  simp only [parityCorr_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- If `|h| ≤ B` on `{0, …, m}`, then `|Corr_j(h)| ≤ B`. -/
theorem abs_parityCorr_le {m j : ℕ} {h : ℕ → ℝ} {B : ℝ} (hB : ∀ t ≤ m, |h t| ≤ B) :
    |parityCorr m j h| ≤ B := by
  rw [parityCorr_eq_sum, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j),
    div_le_iff₀ (by positivity)]
  calc |∑ r ∈ range (j + 1), (j.choose r : ℝ) * (h (m / pow2Ceil j * r) * (-1) ^ r)|
      ≤ ∑ r ∈ range (j + 1), |(j.choose r : ℝ) * (h (m / pow2Ceil j * r) * (-1) ^ r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ range (j + 1), (j.choose r : ℝ) * B := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast]
        refine mul_le_mul_of_nonneg_left (hB _ ?_) (by positivity)
        calc m / pow2Ceil j * r ≤ m / pow2Ceil j * pow2Ceil j :=
              Nat.mul_le_mul_left _ ((Nat.lt_succ_iff.1 (mem_range.1 hr)).trans (le_pow2Ceil j))
          _ ≤ m := Nat.div_mul_le_self m _
    _ = B * 2 ^ j := by
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        exact_mod_cast Nat.sum_range_choose j

/-- A polynomial of degree `< j` has zero alternating binomial sum (finite differences). -/
theorem sum_choose_mul_eval_eq_zero {P : ℝ[X]} {j : ℕ} (hP : P.natDegree < j) :
    ∑ r ∈ range (j + 1), (j.choose r : ℝ) * (P.eval (r : ℝ) * (-1) ^ r) = 0 := by
  have h := congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [zero_add, nsmul_eq_mul, mul_one, Pi.zero_apply, zsmul_eq_mul] at h
  have key : ∑ r ∈ range (j + 1), (j.choose r : ℝ) * (P.eval (r : ℝ) * (-1) ^ r) =
      (-1) ^ j * ∑ r ∈ range (j + 1),
        (((-1 : ℤ) ^ (j - r) * (j.choose r : ℤ) : ℤ) : ℝ) * P.eval (r : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hr))
    rw [Nat.add_sub_cancel_left]
    push_cast
    have hu : ((-1 : ℝ) ^ u * (-1) ^ u) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [pow_add]
    linear_combination (-((((r + u).choose r : ℕ) : ℝ) * P.eval (r : ℝ) * (-1) ^ r)) * hu
  rw [key, h, mul_zero]

/-- A polynomial of degree `< j` has zero correlation with the parity of `j` bits. -/
theorem parityCorr_eval_eq_zero {P : ℝ[X]} {j : ℕ} (hP : P.natDegree < j) (m : ℕ) :
    parityCorr m j (fun t => P.eval (t : ℝ)) = 0 := by
  rw [parityCorr_eq_sum]
  have hQ : (P.comp (C ((m / pow2Ceil j : ℕ) : ℝ) * X)).natDegree < j := by
    refine lt_of_le_of_lt (Polynomial.natDegree_comp_le) ?_
    have : (C ((m / pow2Ceil j : ℕ) : ℝ) * X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    calc P.natDegree * (C ((m / pow2Ceil j : ℕ) : ℝ) * X).natDegree ≤ P.natDegree * 1 :=
          Nat.mul_le_mul_left _ this
      _ < j := by rw [mul_one]; exact hP
  have := sum_choose_mul_eval_eq_zero hQ
  simp only [eval_comp, eval_mul, eval_C, eval_X] at this
  push_cast
  rw [this, zero_div]

/-! ### The basis -/

/-- The scale `m / I` with `I = pow2Ceil i`: the spacing of the roots of `b_i`. -/
def scale (m i : ℕ) : ℕ := m / pow2Ceil i

/-- For `i ≤ m = 2^μ` the scale is positive. -/
theorem scale_pos {μ i : ℕ} (hi : i ≤ 2 ^ μ) : 0 < scale (2 ^ μ) i :=
  Nat.div_pos (pow2Ceil_le_pow hi) (pow2Ceil_pos i)

/-- For `i ≤ m = 2^μ` the scale is exact: `(m / I) I = m`. -/
theorem scale_mul_pow2Ceil {μ i : ℕ} (hi : i ≤ 2 ^ μ) : scale (2 ^ μ) i * pow2Ceil i = 2 ^ μ :=
  Nat.div_mul_cancel (pow2Ceil_dvd hi)

/-- The basis polynomial `b_i(x) = 2^i binom(x I / m, i)` of [RY15] §3. -/
noncomputable def basis (m i : ℕ) : ℝ[X] :=
  C ((2 : ℝ) ^ i / (i ! * (scale m i : ℝ) ^ i)) * ∏ s ∈ range i, (X - C ((s : ℝ) * scale m i))

/-- `b_i(x) = 2^i / (i! q^i) · ∏_{s<i} (x − s q)`. -/
theorem basis_eval (m i : ℕ) (x : ℝ) :
    (basis m i).eval x = (2 : ℝ) ^ i / (i ! * (scale m i : ℝ) ^ i) *
      ∏ s ∈ range i, (x - (s : ℝ) * scale m i) := by
  simp [basis, eval_prod]

/-- `b_0 = 1`. -/
theorem basis_zero (m : ℕ) : basis m 0 = 1 := by simp [basis]

/-- `natDegree b_i ≤ i` (for every `m`). -/
theorem basis_natDegree_le (m i : ℕ) : (basis m i).natDegree ≤ i := by
  unfold basis
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans (le_of_eq ?_))
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

/-- The coefficient of `x^i` in `b_i` is `2^i / (i! q^i) ≠ 0` when `q ≠ 0`. -/
theorem basis_coeff_ne_zero {m i : ℕ} (hq : scale m i ≠ 0) : (basis m i).coeff i ≠ 0 := by
  have hmon : (∏ s ∈ range i, (X - C ((s : ℝ) * scale m i))).Monic :=
    monic_prod_of_monic _ _ fun s _ => monic_X_sub_C _
  have hdeg : (∏ s ∈ range i, (X - C ((s : ℝ) * scale m i))).natDegree = i := by
    rw [natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  have hc1 : (∏ s ∈ range i, (X - C ((s : ℝ) * scale m i))).coeff i = 1 := by
    have := hmon.coeff_natDegree
    rwa [hdeg] at this
  unfold basis
  rw [coeff_C_mul, hc1, mul_one]
  have : (scale m i : ℝ) ≠ 0 := by exact_mod_cast hq
  positivity

/-- `natDegree b_i = i` when `q ≠ 0` (in particular for `i ≤ m = 2^μ`, `PA.scale_pos`). -/
theorem basis_natDegree {m i : ℕ} (hq : scale m i ≠ 0) : (basis m i).natDegree = i :=
  le_antisymm (basis_natDegree_le m i) (le_natDegree_of_ne_zero (basis_coeff_ne_zero hq))

/-- `∏_{s<i} (r − s) = r (r − 1) ⋯ (r − i + 1)` for `r : ℕ` (zero when `r < i`). -/
theorem prod_range_sub_eq_descFactorial (r i : ℕ) :
    ∏ s ∈ range i, ((r : ℝ) - s) = (r.descFactorial i : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ]
    rcases le_or_gt i r with h | h
    · rw [Nat.cast_mul, Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp

/-- **`b_i` at the points `(m/I) r`**: `b_i((m/I) r) = 2^i binom(r, i)` for `r : ℕ`. -/
theorem basis_eval_mul {m i : ℕ} (hq : scale m i ≠ 0) (r : ℕ) :
    (basis m i).eval ((m / pow2Ceil i * r : ℕ) : ℝ) = 2 ^ i * (r.choose i : ℝ) := by
  have hq' : (scale m i : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [basis_eval]
  have : ∏ s ∈ range i, (((m / pow2Ceil i * r : ℕ) : ℝ) - (s : ℝ) * scale m i) =
      (scale m i : ℝ) ^ i * (i ! * r.choose i) := by
    calc ∏ s ∈ range i, (((m / pow2Ceil i * r : ℕ) : ℝ) - (s : ℝ) * scale m i)
        = ∏ s ∈ range i, ((scale m i : ℝ) * ((r : ℝ) - s)) := by
          refine prod_congr rfl fun s _ => ?_
          rw [scale]; push_cast; ring
      _ = (scale m i : ℝ) ^ i * (r.descFactorial i : ℝ) := by
          rw [prod_mul_distrib, prod_const, card_range, prod_range_sub_eq_descFactorial]
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  rw [this]
  field_simp

/-! ### [RY15] Lemma 10 on integer points -/

/-- For `i ≤ N` and real `y ∈ [0, N]`, `|∏_{s<i} (y − s)| ≤ ∏_{s<i} (N − s)`. -/
theorem abs_prod_sub_le {N i : ℕ} (hi : i ≤ N) {y : ℝ} (hy0 : 0 ≤ y) (hyN : y ≤ N) :
    |∏ s ∈ range i, (y - s)| ≤ (N.descFactorial i : ℝ) := by
  rw [← prod_range_sub_eq_descFactorial, Finset.abs_prod]
  rcases le_or_gt ((i : ℝ) - 1) y with hy | hy
  · refine prod_le_prod₀ (fun s _ => abs_nonneg _) fun s hs => ?_
    have hs' : (s : ℝ) + 1 ≤ i := by exact_mod_cast mem_range.1 hs
    rw [abs_of_nonneg (by linarith)]
    linarith
  · set k := ⌊y⌋₊ with hk
    have hk1 : (k : ℝ) ≤ y := Nat.floor_le hy0
    have hk2 : y < k + 1 := Nat.lt_floor_add_one y
    have hki : k + 1 ≤ i := by
      have : (k : ℝ) + 1 < i := by linarith
      have : k + 1 < i := by exact_mod_cast this
      omega
    rw [← prod_range_mul_prod_Ico _ hki]
    calc (∏ s ∈ range (k + 1), |y - s|) * ∏ s ∈ Ico (k + 1) i, |y - s|
        ≤ (∏ s ∈ range (k + 1), (((k + 1 : ℕ) : ℝ) - s)) *
            ∏ s ∈ Ico (k + 1) i, ((s : ℝ) - k) := by
          refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => abs_nonneg _)
            (prod_nonneg fun s hs => ?_)
          · refine prod_le_prod₀ (fun s _ => abs_nonneg _) fun s hs => ?_
            have : (s : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hs)
            rw [abs_of_nonneg (by linarith)]; push_cast; linarith
          · refine prod_le_prod₀ (fun s _ => abs_nonneg _) fun s hs => ?_
            have : (k : ℝ) + 1 ≤ s := by exact_mod_cast (mem_Ico.1 hs).1
            rw [abs_of_nonpos (by linarith)]; linarith
          · have : (s : ℝ) + 1 ≤ k + 1 := by exact_mod_cast mem_range.1 hs
            push_cast; linarith
      _ = ((k + 1)! : ℝ) * ((i - (k + 1))! : ℝ) := by
          rw [prod_range_sub_eq_descFactorial, Nat.descFactorial_self]
          congr 1
          rw [prod_Ico_eq_prod_range, ← Finset.prod_range_add_one_eq_factorial]
          push_cast
          refine prod_congr rfl fun u _ => ?_
          ring
      _ ≤ (i ! : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos i)
            (Nat.factorial_mul_factorial_dvd_factorial hki)
      _ ≤ ∏ s ∈ range i, ((N : ℝ) - s) := by
          rw [prod_range_sub_eq_descFactorial, ← Nat.descFactorial_self]
          exact_mod_cast Nat.descFactorial_le i hi

/-- `binom(I, i) ≤ 4^i`, from `binom(I, i) ≤ 2^I` and `I ≤ 2i`. -/
theorem choose_pow2Ceil_le (i : ℕ) : (pow2Ceil i).choose i ≤ 4 ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · calc (pow2Ceil i).choose i ≤ 2 ^ pow2Ceil i := Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ (2 * i) := Nat.pow_le_pow_right (by norm_num) (pow2Ceil_le_two_mul hi)
      _ = 4 ^ i := by rw [pow_mul]; norm_num

/-- **[RY15] Lemma 10** on integer points: `|b_i(t)| ≤ 8^i` for `t ∈ {0, …, m}`. -/
theorem abs_basis_eval_le {μ i t : ℕ} (hi : i ≤ 2 ^ μ) (ht : t ≤ 2 ^ μ) :
    |(basis (2 ^ μ) i).eval (t : ℝ)| ≤ 8 ^ i := by
  have hq0 : 0 < scale (2 ^ μ) i := scale_pos hi
  have hqI : scale (2 ^ μ) i * pow2Ceil i = 2 ^ μ := scale_mul_pow2Ceil hi
  have hqR : (0 : ℝ) < scale (2 ^ μ) i := by exact_mod_cast hq0
  set q : ℝ := ((scale (2 ^ μ) i : ℕ) : ℝ) with hq
  set y : ℝ := t / q with hy
  have hy0 : 0 ≤ y := by positivity
  have hyI : y ≤ pow2Ceil i := by
    rw [hy, div_le_iff₀ hqR]
    have : (t : ℝ) ≤ (scale (2 ^ μ) i : ℝ) * pow2Ceil i := by exact_mod_cast hqI ▸ ht
    linarith
  have heval : (basis (2 ^ μ) i).eval (t : ℝ) = 2 ^ i / i ! * ∏ s ∈ range i, (y - s) := by
    rw [basis_eval, ← hq]
    have : ∏ s ∈ range i, ((t : ℝ) - s * q) = q ^ i * ∏ s ∈ range i, (y - s) := by
      calc ∏ s ∈ range i, ((t : ℝ) - s * q) = ∏ s ∈ range i, (q * (y - s)) := by
            refine prod_congr rfl fun s _ => ?_
            rw [hy]; field_simp
        _ = q ^ i * ∏ s ∈ range i, (y - s) := by
            rw [prod_mul_distrib, prod_const, card_range]
    rw [this]
    field_simp
  rw [heval, abs_mul, abs_of_pos (by positivity)]
  calc 2 ^ i / i ! * |∏ s ∈ range i, (y - s)|
        ≤ 2 ^ i / i ! * ((pow2Ceil i).descFactorial i : ℝ) :=
        mul_le_mul_of_nonneg_left (abs_prod_sub_le (le_pow2Ceil i) hy0 hyI) (by positivity)
    _ = 2 ^ i * ((pow2Ceil i).choose i : ℝ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp
    _ ≤ 2 ^ i * 4 ^ i := by
        gcongr
        exact_mod_cast choose_pow2Ceil_le i
    _ = 8 ^ i := by rw [← mul_pow]; norm_num

/-! ### [RY15] Lemma 11 -/

/-- [RY15] Lemma 11, `i < j`: `Corr_j(b_i) = 0`. -/
theorem corr_basis_of_lt {m i j : ℕ} (hij : i < j) :
    parityCorr m j (fun t => (basis m i).eval (t : ℝ)) = 0 :=
  parityCorr_eval_eq_zero ((basis_natDegree_le m i).trans_lt hij) m

/-- [RY15] Lemma 11, `i = j`: `Corr_j(b_j) = (−1)^j` ([RY15] write `1`). -/
theorem corr_basis_self {μ j : ℕ} (hjm : j ≤ 2 ^ μ) :
    parityCorr (2 ^ μ) j (fun t => (basis (2 ^ μ) j).eval (t : ℝ)) = (-1) ^ j := by
  have hq : scale (2 ^ μ) j ≠ 0 := (scale_pos hjm).ne'
  rw [parityCorr_eq_sum, Finset.sum_range_succ, Finset.sum_eq_zero fun r hr => by
    rw [basis_eval_mul hq, Nat.choose_eq_zero_of_lt (mem_range.1 hr)]; simp]
  rw [basis_eval_mul hq]
  simp

/-- [RY15] Lemma 11, `j < i ≤ J`: `Corr_j(b_i) = 0`. -/
theorem corr_basis_of_lt_of_le {μ i j : ℕ} (hji : j < i) (hiJ : i ≤ pow2Ceil j)
    (hjm : j ≤ 2 ^ μ) :
    parityCorr (2 ^ μ) j (fun t => (basis (2 ^ μ) i).eval (t : ℝ)) = 0 := by
  have hIJ : pow2Ceil i = pow2Ceil j := pow2Ceil_eq_of_le hji.le hiJ
  have him : i ≤ 2 ^ μ := hiJ.trans (pow2Ceil_le_pow hjm)
  have hq : scale (2 ^ μ) i ≠ 0 := (scale_pos him).ne'
  rw [parityCorr_eq_sum, ← hIJ, Finset.sum_eq_zero fun r hr => by
    rw [basis_eval_mul hq, Nat.choose_eq_zero_of_lt (show r < i by have := mem_range.1 hr; omega)]
    simp,
    zero_div]

/-- [RY15] Lemma 11, every `i ≤ m` (used for `i > J`): `|Corr_j(b_i)| ≤ 8^i`. -/
theorem abs_corr_basis_le {μ i j : ℕ} (hi : i ≤ 2 ^ μ) :
    |parityCorr (2 ^ μ) j (fun t => (basis (2 ^ μ) i).eval (t : ℝ))| ≤ 8 ^ i :=
  abs_parityCorr_le fun _ ht => abs_basis_eval_le hi ht

/-! ### The expansion -/

/-- Every polynomial of degree `≤ n ≤ m` is a combination of `b_0, …, b_n`. -/
theorem exists_expansion_poly {μ n : ℕ} (hn : n ≤ 2 ^ μ) (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    ∃ a : ℕ → ℝ, p = ∑ i ∈ range (n + 1), C (a i) * basis (2 ^ μ) i := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0, ?_⟩
    rw [sum_range_one, basis_zero, mul_one]
    exact eq_C_of_natDegree_le_zero hp
  | succ n ih =>
    have hq : scale (2 ^ μ) (n + 1) ≠ 0 := (scale_pos hn).ne'
    have hb := basis_coeff_ne_zero hq
    set c := p.coeff (n + 1) / (basis (2 ^ μ) (n + 1)).coeff (n + 1) with hc
    have hdeg : (p - C c * basis (2 ^ μ) (n + 1)).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases Nat.lt_or_ge (n + 1) N with hN' | hN'
      · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hN'),
          coeff_eq_zero_of_natDegree_lt ((basis_natDegree_le _ _).trans_lt hN')]
        simp
      · obtain rfl : N = n + 1 := by omega
        rw [coeff_sub, coeff_C_mul, hc]
        field_simp
        ring
    obtain ⟨a, ha⟩ := ih (by omega) _ hdeg
    refine ⟨Function.update a (n + 1) c, ?_⟩
    rw [sum_range_succ, Function.update_self]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (by have := mem_range.1 hi; omega)], ← ha]
    ring

/-- Lagrange interpolation: a polynomial of degree `≤ m` agrees with `f` on `{0, …, m}`. -/
theorem exists_interp (m : ℕ) (f : ℕ → ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧ ∀ t ≤ m, p.eval (t : ℝ) = f t := by
  have hinj : Set.InjOn (fun t : ℕ => (t : ℝ)) (range (m + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  refine ⟨Lagrange.interpolate (range (m + 1)) (fun t : ℕ => (t : ℝ)) f, ?_, fun t ht => ?_⟩
  · have h := Lagrange.degree_interpolate_lt (r := f) hinj
    rw [card_range] at h
    by_cases h0 : Lagrange.interpolate (range (m + 1)) (fun t : ℕ => (t : ℝ)) f = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h0).2 h)
  · exact Lagrange.eval_interpolate_at_node f hinj (mem_range.2 (Nat.lt_succ_of_le ht))

/-- **The expansion**: every `f` agrees on `{0, …, m}` with `Σ_{i ≤ m} a_i b_i`. -/
theorem exists_expansion (μ : ℕ) (f : ℕ → ℝ) :
    ∃ a : ℕ → ℝ, ∀ t ≤ 2 ^ μ,
      f t = ∑ i ∈ range (2 ^ μ + 1), a i * (basis (2 ^ μ) i).eval (t : ℝ) := by
  obtain ⟨p, hp, hpf⟩ := exists_interp (2 ^ μ) f
  obtain ⟨a, ha⟩ := exists_expansion_poly le_rfl p hp
  refine ⟨a, fun t ht => ?_⟩
  rw [← hpf t ht, ha, eval_finsetSum]
  simp [eval_mul, eval_C]

/-! ### The coefficient bound (5) -/

/-- [RY15] (5), first form: if `f = Σ_{i ≤ m} a_i b_i` on `{0, …, m}` and `j ≤ m`, then
`|a_j| ≤ |Corr_j(f)| + Σ_{J < i ≤ m} 8^i |a_i|`. -/
theorem abs_coeff_le {μ j : ℕ} {f a : ℕ → ℝ}
    (ha : ∀ t ≤ 2 ^ μ, f t = ∑ i ∈ range (2 ^ μ + 1), a i * (basis (2 ^ μ) i).eval (t : ℝ))
    (hj : j ≤ 2 ^ μ) :
    |a j| ≤ |parityCorr (2 ^ μ) j f| + ∑ i ∈ Ioc (pow2Ceil j) (2 ^ μ), 8 ^ i * |a i| := by
  set c : ℕ → ℝ := fun i => parityCorr (2 ^ μ) j (fun t => (basis (2 ^ μ) i).eval (t : ℝ))
    with hc
  have hS : parityCorr (2 ^ μ) j f = ∑ i ∈ range (2 ^ μ + 1), a i * c i := by
    rw [parityCorr_congr ha, parityCorr_sum]
  have hjr : j ∈ range (2 ^ μ + 1) := mem_range.2 (Nat.lt_succ_of_le hj)
  rw [← Finset.add_sum_erase _ _ hjr] at hS
  have hcj : c j = (-1) ^ j := corr_basis_self hj
  have hR : ∑ i ∈ (range (2 ^ μ + 1)).erase j, |a i * c i| ≤
      ∑ i ∈ Ioc (pow2Ceil j) (2 ^ μ), 8 ^ i * |a i| := by
    have hfilt : Ioc (pow2Ceil j) (2 ^ μ) =
        (range (2 ^ μ + 1)).filter (fun i => pow2Ceil j < i) := by
      ext i; simp only [mem_Ioc, mem_filter, mem_range]; omega
    rw [hfilt, Finset.sum_filter]
    calc ∑ i ∈ (range (2 ^ μ + 1)).erase j, |a i * c i|
        ≤ ∑ i ∈ (range (2 ^ μ + 1)).erase j,
            (if pow2Ceil j < i then 8 ^ i * |a i| else 0) := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨hij, him⟩ := mem_erase.1 hi
          have him' : i ≤ 2 ^ μ := Nat.lt_succ_iff.1 (mem_range.1 him)
          split_ifs with hJ
          · rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (abs_corr_basis_le him') (abs_nonneg _)
          · rcases Nat.lt_or_gt_of_ne hij with h | h
            · rw [show c i = 0 from corr_basis_of_lt h]; simp
            · rw [show c i = 0 from corr_basis_of_lt_of_le h (not_lt.1 hJ) hj]; simp
      _ ≤ ∑ i ∈ range (2 ^ μ + 1), (if pow2Ceil j < i then 8 ^ i * |a i| else 0) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => by
            split_ifs <;> positivity
  calc |a j| = |a j * c j| := by rw [hcj, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    _ = |parityCorr (2 ^ μ) j f - ∑ i ∈ (range (2 ^ μ + 1)).erase j, a i * c i| := by
        rw [hS]; ring_nf
    _ ≤ |parityCorr (2 ^ μ) j f| + |∑ i ∈ (range (2 ^ μ + 1)).erase j, a i * c i| :=
        abs_sub _ _
    _ ≤ |parityCorr (2 ^ μ) j f| + ∑ i ∈ (range (2 ^ μ + 1)).erase j, |a i * c i| := by
        gcongr; exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by gcongr

/-- `2^{12J} = 8^{4J}`. -/
theorem two_pow_twelve_mul (J : ℕ) : (2 : ℝ) ^ (12 * J) = 8 ^ (4 * J) := by
  rw [show 12 * J = 3 * (4 * J) by ring, pow_mul]; norm_num

/-! ### The dyadic induction (6) -/

/-- `2n + 1 ≤ 8^n` (Bernoulli). -/
theorem two_mul_add_one_le_eight_pow (n : ℕ) : 2 * (n : ℝ) + 1 ≤ 8 ^ n := by
  have := one_add_mul_le_pow (a := (7 : ℝ)) (by norm_num) n
  norm_num at this
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The tail bound behind (6): under (5) for every `j ∈ [d, m]`, the tail
`Σ_{2^k < i ≤ m} 8^i A_i` is at most `ε / 8^{4·2^k}` whenever every index above `2^k` is `≥ d`.
Downward induction on `k`, one dyadic block `(2^k, 2^{k+1}]` at a time. -/
theorem tail_bound {μ d : ℕ} {A : ℕ → ℝ} {ε : ℝ} (hA : ∀ i, 0 ≤ A i) (hε : 0 ≤ ε)
    (h5 : ∀ j, d ≤ j → j ≤ 2 ^ μ →
      A j ≤ ε / 8 ^ (4 * pow2Ceil j) + ∑ i ∈ Ioc (pow2Ceil j) (2 ^ μ), 8 ^ i * A i)
    {k : ℕ} (hk : k ≤ μ) (hdk : d ≤ 2 ^ k + 1) :
    ∑ i ∈ Ioc (2 ^ k) (2 ^ μ), 8 ^ i * A i ≤ ε / 8 ^ (4 * 2 ^ k) := by
  suffices H : ∀ n k, k + n = μ → d ≤ 2 ^ k + 1 →
      ∑ i ∈ Ioc (2 ^ k) (2 ^ μ), 8 ^ i * A i ≤ ε / 8 ^ (4 * 2 ^ k) from
    H (μ - k) k (by omega) hdk
  intro n
  induction n with
  | zero =>
    intro k hk _
    subst hk
    simp only [add_zero, Ioc_self, sum_empty]
    positivity
  | succ n ih =>
    intro k hkn hdk
    have h1 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (k + 1) ≤ 2 ^ μ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hK := ih (k + 1) (by omega) (by omega)
    rw [← Finset.sum_Ioc_consecutive _ h1 h2]
    set U := ∑ i ∈ Ioc (2 ^ (k + 1)) (2 ^ μ), 8 ^ i * A i with hU
    set X : ℝ := 8 ^ (2 * 2 ^ k) with hXdef
    have hX4 : (8 : ℝ) ^ (4 * 2 ^ (k + 1)) = X ^ 4 := by
      rw [hXdef, ← pow_mul, pow_succ]; ring_nf
    have hX2 : (8 : ℝ) ^ (4 * 2 ^ k) = X ^ 2 := by
      rw [hXdef, ← pow_mul]; ring_nf
    rw [hX4] at hK
    rw [hX2]
    have hXpos : 0 < X := by positivity
    have hXbig : 2 * (2 ^ k : ℝ) + 1 ≤ X := by
      have := two_mul_add_one_le_eight_pow (2 * 2 ^ k)
      push_cast at this
      have h0 : (0 : ℝ) ≤ 2 ^ k := by positivity
      linarith
    have hblock : ∑ i ∈ Ioc (2 ^ k) (2 ^ (k + 1)), 8 ^ i * A i ≤
        (2 ^ k : ℝ) * (X * (2 * ε / X ^ 4)) := by
      calc ∑ i ∈ Ioc (2 ^ k) (2 ^ (k + 1)), 8 ^ i * A i
          ≤ ∑ _i ∈ Ioc (2 ^ k) (2 ^ (k + 1)), X * (2 * ε / X ^ 4) := by
            refine sum_le_sum fun i hi => ?_
            obtain ⟨hi1, hi2⟩ := mem_Ioc.1 hi
            have hP : pow2Ceil i = 2 ^ (k + 1) := pow2Ceil_of_lt_of_le hi1 hi2
            have hAi := h5 i (by omega) (hi2.trans h2)
            rw [hP, hX4] at hAi
            have h8 : (8 : ℝ) ^ i ≤ X := by
              rw [hXdef]
              exact pow_le_pow_right₀ (by norm_num) (by rw [pow_succ] at hi2; omega)
            have hA2 : A i ≤ 2 * ε / X ^ 4 := by
              have : 2 * ε / X ^ 4 = ε / X ^ 4 + ε / X ^ 4 := by ring
              linarith
            exact mul_le_mul h8 hA2 (hA i) hXpos.le
        _ = (2 ^ k : ℝ) * (X * (2 * ε / X ^ 4)) := by
            rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, pow_succ,
              show 2 ^ k * 2 - 2 ^ k = 2 ^ k by omega]
            push_cast; ring
    have key : 2 * (2 ^ k : ℝ) * X * ε + ε ≤ ε * X ^ 2 := by
      have hK0 : (0 : ℝ) ≤ 2 ^ k := by positivity
      have e1 := mul_nonneg (mul_nonneg hε (sub_nonneg.2 hXbig)) hXpos.le
      have e2 : 0 ≤ ε * (X - 1) := mul_nonneg hε (by linarith)
      nlinarith [e1, e2]
    calc ∑ i ∈ Ioc (2 ^ k) (2 ^ (k + 1)), 8 ^ i * A i + U
        ≤ (2 ^ k : ℝ) * (X * (2 * ε / X ^ 4)) + ε / X ^ 4 := add_le_add hblock hK
      _ = (2 * (2 ^ k : ℝ) * X * ε + ε) / X ^ 4 := by field_simp
      _ ≤ (ε * X ^ 2) / X ^ 4 := by gcongr
      _ = ε / X ^ 2 := by field_simp

/-- If (5) holds at every index in `[d, m]` and `d ≤ j ≤ m`, then every `A_t` with `t ∈ [j, J]`
is at most `2 ε / 8^{4J}` (`J = pow2Ceil j`). -/
theorem coeff_le_of_mem_block {μ d : ℕ} {A : ℕ → ℝ} {ε : ℝ} (hA : ∀ i, 0 ≤ A i) (hε : 0 ≤ ε)
    (h5 : ∀ j, d ≤ j → j ≤ 2 ^ μ →
      A j ≤ ε / 8 ^ (4 * pow2Ceil j) + ∑ i ∈ Ioc (pow2Ceil j) (2 ^ μ), 8 ^ i * A i)
    {j t : ℕ} (hdj : d ≤ j) (hjm : j ≤ 2 ^ μ) (hjt : j ≤ t) (htJ : t ≤ pow2Ceil j) :
    A t ≤ 2 * ε / 8 ^ (4 * pow2Ceil j) := by
  have hP : pow2Ceil t = pow2Ceil j := pow2Ceil_eq_of_le hjt htJ
  have hJm : pow2Ceil j ≤ 2 ^ μ := pow2Ceil_le_pow hjm
  have hU := tail_bound hA hε h5 (k := Nat.clog 2 j) (Nat.clog_le_of_le_pow hjm)
    (by have := le_pow2Ceil j; rw [pow2Ceil_def] at this; omega)
  rw [← pow2Ceil_def] at hU
  have := h5 t (hdj.trans hjt) (htJ.trans hJm)
  rw [hP] at this
  have h2 : 2 * ε / 8 ^ (4 * pow2Ceil j) =
      ε / 8 ^ (4 * pow2Ceil j) + ε / 8 ^ (4 * pow2Ceil j) := by ring
  linarith

/-- **[RY15] (6)**: if (5) holds at every index in `[d, m]` (`d ≥ 1`), then
`Σ_{t=j}^{J} A_t ≤ ε / 8^{3J}` for every `j ∈ [d, m]` (`J = pow2Ceil j`). -/
theorem block_bound {μ d : ℕ} {A : ℕ → ℝ} {ε : ℝ} (hA : ∀ i, 0 ≤ A i) (hε : 0 ≤ ε)
    (h5 : ∀ j, d ≤ j → j ≤ 2 ^ μ →
      A j ≤ ε / 8 ^ (4 * pow2Ceil j) + ∑ i ∈ Ioc (pow2Ceil j) (2 ^ μ), 8 ^ i * A i)
    (hd : 1 ≤ d) {j : ℕ} (hdj : d ≤ j) (hjm : j ≤ 2 ^ μ) :
    ∑ t ∈ Icc j (pow2Ceil j), A t ≤ ε / 8 ^ (3 * pow2Ceil j) := by
  set J := pow2Ceil j with hJ
  have hJpos : 0 < J := pow2Ceil_pos j
  set Y : ℝ := 8 ^ J with hY
  have hY4 : (8 : ℝ) ^ (4 * J) = Y ^ 4 := by rw [hY, ← pow_mul, mul_comm]
  have hY3 : (8 : ℝ) ^ (3 * J) = Y ^ 3 := by rw [hY, ← pow_mul, mul_comm]
  have hYbig : 2 * (J : ℝ) + 1 ≤ Y := two_mul_add_one_le_eight_pow J
  have hYpos : 0 < Y := by positivity
  rw [hY3]
  calc ∑ t ∈ Icc j J, A t ≤ ∑ _t ∈ Icc j J, 2 * ε / Y ^ 4 := by
        refine sum_le_sum fun t ht => ?_
        rw [← hY4]
        exact coeff_le_of_mem_block hA hε h5 hdj hjm (mem_Icc.1 ht).1 (mem_Icc.1 ht).2
    _ = ((J + 1 - j : ℕ) : ℝ) * (2 * ε / Y ^ 4) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (J : ℝ) * (2 * ε / Y ^ 4) := by
        gcongr
        exact_mod_cast (show J + 1 - j ≤ J by omega)
    _ = (2 * J * ε) / Y ^ 4 := by ring
    _ ≤ (ε * Y) / Y ^ 4 :=
        div_le_div_of_nonneg_right
          (by nlinarith [mul_nonneg hε (show (0 : ℝ) ≤ Y - 2 * J by linarith)]) (by positivity)
    _ = ε / Y ^ 3 := by field_simp

/-- The final estimate of [RY15] §3: under (5) for every `j ∈ [d, m]` (`1 ≤ d ≤ m`),
`Σ_{d ≤ i ≤ m} 8^i A_i ≤ ε`. Split `[d, m]` at `D = pow2Ceil d`: the block `[d, D]` contributes
at most `D 8^D · 2ε / 8^{4D}` and the tail above `D` at most `ε / 8^{4D}`. -/
theorem final_bound {μ d : ℕ} {A : ℕ → ℝ} {ε : ℝ} (hA : ∀ i, 0 ≤ A i) (hε : 0 ≤ ε)
    (h5 : ∀ j, d ≤ j → j ≤ 2 ^ μ →
      A j ≤ ε / 8 ^ (4 * pow2Ceil j) + ∑ i ∈ Ioc (pow2Ceil j) (2 ^ μ), 8 ^ i * A i)
    (hd : 1 ≤ d) (hdm : d ≤ 2 ^ μ) :
    ∑ i ∈ Icc d (2 ^ μ), 8 ^ i * A i ≤ ε := by
  set D := pow2Ceil d with hD
  have hdD : d ≤ D := le_pow2Ceil d
  have hDm : D ≤ 2 ^ μ := pow2Ceil_le_pow hdm
  have hU := tail_bound hA hε h5 (k := Nat.clog 2 d) (Nat.clog_le_of_le_pow hdm)
    (by rw [← pow2Ceil_def]; omega)
  rw [← pow2Ceil_def] at hU
  rw [← Finset.sum_filter_add_sum_filter_not (Icc d (2 ^ μ)) (fun i => i ≤ D)]
  have hf1 : (Icc d (2 ^ μ)).filter (fun i => i ≤ D) = Icc d D := by
    ext i; simp only [mem_filter, mem_Icc]; omega
  have hf2 : (Icc d (2 ^ μ)).filter (fun i => ¬ i ≤ D) = Ioc D (2 ^ μ) := by
    ext i; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
  rw [hf1, hf2]
  set Y : ℝ := 8 ^ D with hY
  have hY4 : (8 : ℝ) ^ (4 * D) = Y ^ 4 := by rw [hY, ← pow_mul, mul_comm]
  have hYbig : 2 * (D : ℝ) + 1 ≤ Y := two_mul_add_one_le_eight_pow D
  have hYpos : 0 < Y := by positivity
  rw [hY4] at hU
  have hblock : ∑ i ∈ Icc d D, 8 ^ i * A i ≤ (D : ℝ) * (Y * (2 * ε / Y ^ 4)) := by
    calc ∑ i ∈ Icc d D, 8 ^ i * A i ≤ ∑ _i ∈ Icc d D, Y * (2 * ε / Y ^ 4) := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
          have hAi := coeff_le_of_mem_block hA hε h5 le_rfl hdm hi1 hi2
          rw [← hD, hY4] at hAi
          have h8 : (8 : ℝ) ^ i ≤ Y := pow_le_pow_right₀ (by norm_num) hi2
          exact mul_le_mul h8 hAi (hA i) hYpos.le
      _ = ((D + 1 - d : ℕ) : ℝ) * (Y * (2 * ε / Y ^ 4)) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
      _ ≤ (D : ℝ) * (Y * (2 * ε / Y ^ 4)) := by
          gcongr
          exact_mod_cast (show D + 1 - d ≤ D by omega)
  have key : 2 * (D : ℝ) * Y * ε + ε ≤ ε * Y ^ 4 := by
    have hY1 : 1 ≤ Y := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    have hY2 : Y ≤ Y ^ 4 := by
      calc Y = Y ^ 1 := (pow_one Y).symm
        _ ≤ Y ^ 4 := pow_le_pow_right₀ hY1 (by norm_num)
    have hYY : Y * Y ≤ Y ^ 4 := by
      calc Y * Y = Y ^ 2 := (sq Y).symm
        _ ≤ Y ^ 4 := pow_le_pow_right₀ hY1 (by norm_num)
    have e1 := mul_nonneg (mul_nonneg hε (sub_nonneg.2 hYbig)) hYpos.le
    have e2 : 0 ≤ ε * (Y - 1) := mul_nonneg hε (by linarith)
    have e3 := mul_le_mul_of_nonneg_left hYY hε
    nlinarith [e1, e2, e3]
  calc ∑ i ∈ Icc d D, 8 ^ i * A i + ∑ i ∈ Ioc D (2 ^ μ), 8 ^ i * A i
      ≤ (D : ℝ) * (Y * (2 * ε / Y ^ 4)) + ε / Y ^ 4 := add_le_add hblock hU
    _ = (2 * (D : ℝ) * Y * ε + ε) / Y ^ 4 := by field_simp
    _ ≤ (ε * Y ^ 4) / Y ^ 4 := div_le_div_of_nonneg_right key (by positivity)
    _ = ε := by field_simp

/-- [RY15] (5): under the hypothesis of `ParityApprox`, the coefficients of the expansion
`f = Σ_{i ≤ m} a_i b_i` satisfy `|a_j| ≤ δ / 8^{4J} + Σ_{J < i ≤ m} 8^i |a_i|` for `d ≤ j ≤ m`. -/
theorem coeff_bound {μ d : ℕ} {f a : ℕ → ℝ} {δ : ℝ}
    (ha : ∀ t ≤ 2 ^ μ, f t = ∑ i ∈ range (2 ^ μ + 1), a i * (basis (2 ^ μ) i).eval (t : ℝ))
    (hcorr : ∀ j, d ≤ j → j ≤ 2 ^ μ →
      |parityCorr (2 ^ μ) j f| ≤ δ / 2 ^ (12 * pow2Ceil j))
    {j : ℕ} (hdj : d ≤ j) (hjm : j ≤ 2 ^ μ) :
    |a j| ≤ δ / 8 ^ (4 * pow2Ceil j) + ∑ i ∈ Ioc (pow2Ceil j) (2 ^ μ), 8 ^ i * |a i| := by
  have h1 := abs_coeff_le ha hjm
  have h2 := hcorr j hdj hjm
  rw [two_pow_twelve_mul] at h2
  linarith

end DisjRand.PA

open DisjRand

/-- **[RY15] Theorem 3** on the integer points `{0, …, m}`, `m = 2^μ`: if
`|parityCorr m j f| ≤ δ / 2^{12 J}` (`J = pow2Ceil j`) for every `j ∈ [d, m]`, then a real
polynomial of degree `< d` is within `δ` of `f` at `t = 0, …, m`. For `d > m` the interpolant of
`f` works; otherwise `g = Σ_{i < d} a_i b_i`, and the error `Σ_{d ≤ i ≤ m} a_i b_i(t)` is bounded
by `PA.final_bound` with `PA.abs_basis_eval_le` and `PA.coeff_bound`. -/
theorem parityApprox : ParityApprox := by
  intro μ d f δ hd hδ hcorr
  rcases lt_or_ge (2 ^ μ) d with hdm | hdm
  · obtain ⟨p, hp, hpf⟩ := PA.exists_interp (2 ^ μ) f
    exact ⟨p, by omega, fun t ht => by rw [hpf t ht, sub_self, abs_zero]; exact hδ⟩
  · obtain ⟨a, ha⟩ := PA.exists_expansion μ f
    have hfin := PA.final_bound (A := fun i => |a i|) (fun i => abs_nonneg _) hδ
      (fun j hdj hjm => PA.coeff_bound ha hcorr hdj hjm) hd hdm
    refine ⟨∑ i ∈ range d, Polynomial.C (a i) * PA.basis (2 ^ μ) i, ?_, fun t ht => ?_⟩
    · have : (∑ i ∈ range d, Polynomial.C (a i) * PA.basis (2 ^ μ) i).natDegree ≤ d - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
          (Polynomial.natDegree_C_mul_le _ _).trans
            ((PA.basis_natDegree_le _ _).trans (by have := mem_range.1 hi; omega))
      omega
    · rw [Polynomial.eval_finsetSum, ha t ht,
        ← Finset.sum_range_add_sum_Ico _ (show d ≤ 2 ^ μ + 1 by omega)]
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      rw [show ∀ x y : ℝ, x - (x + y) = -y from fun x y => by ring, abs_neg]
      calc |∑ i ∈ Ico d (2 ^ μ + 1), a i * (PA.basis (2 ^ μ) i).eval (t : ℝ)|
          ≤ ∑ i ∈ Ico d (2 ^ μ + 1), |a i * (PA.basis (2 ^ μ) i).eval (t : ℝ)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Icc d (2 ^ μ), 8 ^ i * |a i| := by
            rw [show Ico d (2 ^ μ + 1) = Icc d (2 ^ μ) by
              ext i; simp only [mem_Ico, mem_Icc]; omega]
            refine sum_le_sum fun i hi => ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (PA.abs_basis_eval_le (mem_Icc.1 hi).2 ht) (abs_nonneg _)
        _ ≤ δ := hfin

end CommunicationComplexity.NOF
