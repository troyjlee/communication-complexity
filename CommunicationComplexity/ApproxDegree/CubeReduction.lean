import CommunicationComplexity.ApproxDegree.Bridge
import CommunicationComplexity.ApproxDegree.PropExact
import CommunicationComplexity.ApproxDegree.SharpPhase

/-!
# The reduction to the Boolean cube (`prop:cube`, `cor:cube-dual`)

The paper defines `α_d(OR_n)` over `n`-variate polynomials on `{0,1}ⁿ`; the rest of the
development works with the univariate problem on `{0,…,n}`, in the number `z` of zero bits.
This file proves that the two problems agree, by the symmetrization of Minsky and Papert,
and lifts the dual certificate of `thm:dual` to an explicit dual polynomial on the cube.

* `symmPoly`, `sum_weight_mul_evalB`, `natDegree_symmPoly_le`: for every `Φ : ℕ → ℝ`,
  `∑ₓ Φ(|x|)·p(x) = ∑ₖ Φ(k)·C(n,k)·q(k)` with `q = symmPoly p` univariate of degree at most
  the total degree of `p`.  With `Φ` the indicator of `k`, `C(n,k)·q(k)` is the sum of `p`
  over the slice `|x| = k`.
* `exists_univariate_of_cube`, `exists_cube_of_univariate` (`prop:cube`(a)): an `n`-variate
  polynomial of total degree at most `d` approximating `OR_n` on the cube within `ε`, in the ±1
  convention (`ORpm`), exists if and only if a univariate one of degree at most `d` does on
  `{0,…,n}`.
* `cube_lower_of_univariate`: every univariate lower bound of the form proved in this
  development holds on the cube; `cube_lower_bound_tail`, `cube_lower_bound_constant` and
  `cube_upper_bound_pm` are `thm:explicit` on the cube.
* `cubeCert_orth`, `cubeCert_corr` (`prop:cube`(b)): for a set `P` of `d+1` integers below `n`,
  `ψ_P(x) = v(n − |x|)/C(n,|x|)` (`cubeCert`), with `v = vFn n P` the certificate of
  `thm:dual`, is orthogonal to every polynomial of total degree at most `d` and satisfies
  `⟨ψ_P, OR⟩ = (2/(1 + B_P))·‖ψ_P‖₁`.
* `dualWitness_of_nodes`, `dualWitness_of_lower`: the same in the `DualWitness` form of
  `ApproxDegree/Basic.lean`, for the 0/1-valued `ORf`, where errors are halved.  Through the lossless
  `prop_exact`, every univariate lower bound `δ` gives a dual witness at every error below `δ/2`.
* `dualWitness_OR_tail`, `exists_dualWitness_OR_sqrt` (`cor:cube-dual`): dual witnesses from
  `thm:explicit`; for `0 < ε < 1/2` the degree is `⌊√((1 − 2ε)/2)·√n⌋`.

Labels such as `prop:cube` refer to the manuscript accompanying `approx-degree-or`.

Ported from the approximate-degree library `approx-degree-or` (version 0.2.0,
file `ApproxDegOr/CubeReduction.lean`), for the row laws of the total
AM versus MA separation (`ArthurMerlin/RowLaws.lean`).

**Changes from the source.** The namespace is `CommunicationComplexity.ApproxDegree` (was
`ApproxDegOr`); the option `linter.style.header` is no longer set.  The source's
`cubeMinimaxError` and `cubeMinimaxError_eq` (the equality of the two infima) are omitted,
since this library does not port `orMinimaxError`; the two directions
`exists_univariate_of_cube` and `exists_cube_of_univariate`, which give that equality, are
kept.  `BP_nonneg`, which the source takes from `Rounding/MainTheorem.lean`, is stated here.
Mechanical updates for the pinned Mathlib: `MvPolynomial.coeff m p` is written `p.coeff m`,
and the deprecated `if_pos` is `ite_eq_left`.  The other statements and proofs are unchanged.
-/

namespace CommunicationComplexity.ApproxDegree

open Polynomial Finset

noncomputable section

variable {n : ℕ}

/-! ## OR on the cube in the ±1 convention, and sums by Hamming weight -/

/-- `OR_n` on the cube in the ±1 convention of the paper: `+1` at the all-zero point and `−1`
(true) elsewhere.  It is the univariate `ORu` at the number `n − |x|` of zero bits. -/
def ORpm (x : Fin n → Bool) : ℝ := ORu n (n - wt x)

lemma ORf_eq_ORpm (x : Fin n → Bool) : ORf x = (1 - ORpm x) / 2 := ORf_eq x

/-- Grouping a sum over the cube by Hamming weight. -/
lemma sum_weight (F : ℕ → ℝ) :
    ∑ x : Fin n → Bool, F (wt x) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * F k := by
  rw [sum_cube (fun x => F (wt x))]
  calc ∑ T ∈ (univ : Finset (Fin n)).powerset, F (wt (cubeOf n T))
      = ∑ T ∈ (univ : Finset (Fin n)).powerset, F T.card :=
        sum_congr rfl fun T _ => by rw [wt_cubeOf]
    _ = _ := sum_powerset_card F

/-- Reflection `k ↦ n − k` of a sum over `{0,…,n}`. -/
lemma sum_range_sub_reflect (g : ℕ → ℝ) :
    ∑ k ∈ range (n + 1), g (n - k) = ∑ z ∈ range (n + 1), g z := by
  rw [← Finset.sum_range_reflect g (n + 1)]
  simp only [Nat.add_sub_cancel]

/-! ## Symmetrization -/

/-- A real polynomial on the cube is a sum over its monomials of products of coordinates: on
`{0,1}`-points every positive power of a coordinate equals the coordinate. -/
lemma evalB_eq_sum_support (p : MvPolynomial (Fin n) ℝ) (x : Fin n → Bool) :
    evalB p x = ∑ m ∈ p.support, p.coeff m * ∏ i ∈ m.support, toReal x i := by
  rw [evalB]
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
  rw [map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod]
  exact prod_congr rfl fun i hi => toReal_pow x i (Finsupp.mem_support_iff.mp hi)

lemma card_support_le_totalDegree (p : MvPolynomial (Fin n) ℝ) {m : Fin n →₀ ℕ}
    (hm : m ∈ p.support) : m.support.card ≤ p.totalDegree := by
  have h1 : m.support.card ≤ m.sum fun _ e => e := by
    rw [Finsupp.sum, card_eq_sum_ones]
    exact sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  exact h1.trans (MvPolynomial.le_totalDegree hm)

/-- The symmetrization of `p`, a polynomial in the Hamming weight `k`:
`∑ₘ coeffₘ(p)·C(k, |supp m|)/C(n, |supp m|)`, with `C(k,s)` written as `k^(s)/s!`
(`descPochhammer`). -/
def symmPoly (p : MvPolynomial (Fin n) ℝ) : ℝ[X] :=
  ∑ m ∈ p.support, C (p.coeff m /
    ((n.choose m.support.card : ℝ) * (m.support.card.factorial : ℝ)))
      * descPochhammer ℝ m.support.card

lemma symmPoly_eval (p : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    (symmPoly p).eval (k : ℝ) = ∑ m ∈ p.support,
      p.coeff m * (k.choose m.support.card : ℝ) / (n.choose m.support.card : ℝ) := by
  rw [symmPoly, eval_finsetSum]
  refine sum_congr rfl fun m _ => ?_
  have hs : m.support.card ≤ n := by simpa using card_le_univ m.support
  have h1 : (n.choose m.support.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
  have h2 : (m.support.card.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

lemma natDegree_symmPoly_le (p : MvPolynomial (Fin n) ℝ) :
    (symmPoly p).natDegree ≤ p.totalDegree := by
  rw [symmPoly]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  exact card_support_le_totalDegree p hm

/-- A weighted sum of a product of coordinates, by the superset count of `Bridge.lean`. -/
lemma sum_weight_mul_prod (Φ : ℕ → ℝ) (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, Φ (wt x) * ∏ i ∈ S, toReal x i
      = (∑ k ∈ range (n + 1), Φ k * (n.choose k : ℝ) * (k.choose S.card : ℝ))
          / (n.choose S.card : ℝ) := by
  rw [sum_cube (fun x => Φ (wt x) * ∏ i ∈ S, toReal x i)]
  have h1 : ∀ T ∈ (univ : Finset (Fin n)).powerset,
      Φ (wt (cubeOf n T)) * ∏ i ∈ S, toReal (cubeOf n T) i
        = if S ⊆ T then Φ T.card * (n.choose T.card : ℝ) / (n.choose T.card : ℝ) else 0 := by
    intro T _
    have hT : T.card ≤ n := by simpa using card_le_univ T
    rw [wt_cubeOf, prod_toReal_cubeOf]
    split_ifs
    · rw [mul_one, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hT).ne')]
    · rw [mul_zero]
  rw [sum_congr rfl h1, ← sum_filter]
  exact sum_superset_ratio S (fun k => Φ k * (n.choose k : ℝ))

/-- **Symmetrization (`prop:cube`, [MP69]).**  For every weight `Φ` on Hamming weights,
`∑ₓ Φ(|x|)·p(x) = ∑ₖ Φ(k)·C(n,k)·q(k)` with `q = symmPoly p`. -/
theorem sum_weight_mul_evalB (p : MvPolynomial (Fin n) ℝ) (Φ : ℕ → ℝ) :
    ∑ x : Fin n → Bool, Φ (wt x) * evalB p x
      = ∑ k ∈ range (n + 1), Φ k * (n.choose k : ℝ) * (symmPoly p).eval (k : ℝ) := by
  have hL : ∑ x : Fin n → Bool, Φ (wt x) * evalB p x
      = ∑ m ∈ p.support, p.coeff m
          * ∑ x : Fin n → Bool, Φ (wt x) * ∏ i ∈ m.support, toReal x i := by
    calc ∑ x : Fin n → Bool, Φ (wt x) * evalB p x
        = ∑ x : Fin n → Bool, ∑ m ∈ p.support,
            p.coeff m * (Φ (wt x) * ∏ i ∈ m.support, toReal x i) := by
          refine sum_congr rfl fun x _ => ?_
          rw [evalB_eq_sum_support, mul_sum]
          exact sum_congr rfl fun m _ => by ring
      _ = ∑ m ∈ p.support, ∑ x : Fin n → Bool,
            p.coeff m * (Φ (wt x) * ∏ i ∈ m.support, toReal x i) := sum_comm
      _ = _ := sum_congr rfl fun m _ => (mul_sum _ _ _).symm
  have hR : ∑ k ∈ range (n + 1), Φ k * (n.choose k : ℝ) * (symmPoly p).eval (k : ℝ)
      = ∑ m ∈ p.support, p.coeff m
          * ((∑ k ∈ range (n + 1), Φ k * (n.choose k : ℝ) * (k.choose m.support.card : ℝ))
            / (n.choose m.support.card : ℝ)) := by
    calc ∑ k ∈ range (n + 1), Φ k * (n.choose k : ℝ) * (symmPoly p).eval (k : ℝ)
        = ∑ k ∈ range (n + 1), ∑ m ∈ p.support, p.coeff m
            * (Φ k * (n.choose k : ℝ) * (k.choose m.support.card : ℝ)
              / (n.choose m.support.card : ℝ)) := by
          refine sum_congr rfl fun k _ => ?_
          rw [symmPoly_eval, mul_sum]
          exact sum_congr rfl fun m _ => by ring
      _ = ∑ m ∈ p.support, ∑ k ∈ range (n + 1), p.coeff m
            * (Φ k * (n.choose k : ℝ) * (k.choose m.support.card : ℝ)
              / (n.choose m.support.card : ℝ)) := sum_comm
      _ = _ := sum_congr rfl fun m _ => by rw [← mul_sum, ← sum_div]
  rw [hL, hR]
  exact sum_congr rfl fun m _ => by rw [sum_weight_mul_prod]

/-- The symmetrization in the number `z = n − |x|` of zero bits, the variable of `ORu`. -/
def zeroPoly (p : MvPolynomial (Fin n) ℝ) : ℝ[X] := (symmPoly p).comp (C (n : ℝ) - X)

lemma natDegree_zeroPoly_le (p : MvPolynomial (Fin n) ℝ) :
    (zeroPoly p).natDegree ≤ p.totalDegree := by
  have h5 : (C (n : ℝ) - X).natDegree = 1 := by
    rw [show C (n : ℝ) - X = -(X - C (n : ℝ)) by ring, natDegree_neg, natDegree_X_sub_C]
  rw [zeroPoly, natDegree_comp, h5, mul_one]
  exact natDegree_symmPoly_le p

lemma zeroPoly_eval (p : MvPolynomial (Fin n) ℝ) {z : ℕ} (hz : z ≤ n) :
    (zeroPoly p).eval (z : ℝ) = (symmPoly p).eval ((n - z : ℕ) : ℝ) := by
  rw [zeroPoly, eval_comp, eval_sub, eval_C, eval_X, Nat.cast_sub hz]

/-! ## The minimax error on the cube equals the univariate one -/

/-- **Cube to univariate.**  If `p` has total degree at most `d` and error at most `ε` on the
cube, its symmetrization in the number of zero bits has error at most `ε` on `{0,…,n}`. -/
theorem exists_univariate_of_cube {d : ℕ} {ε : ℝ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) (hε : ∀ x, |ORpm x - evalB p x| ≤ ε) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧
      ∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ ε := by
  refine ⟨zeroPoly p, (natDegree_zeroPoly_le p).trans hp, fun z hz => ?_⟩
  have hz' : z ≤ n := by have := mem_range.mp hz; omega
  have hkn : n - z ≤ n := Nat.sub_le n z
  have hzk : n - (n - z) = z := Nat.sub_sub_self hz'
  have hkmem : n - z ∈ range (n + 1) := mem_range.mpr (by omega)
  have hC : (0 : ℝ) < (n.choose (n - z) : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  let Φ : ℕ → ℝ := fun j => if j = n - z then 1 else 0
  have hΦ0 : ∀ j, 0 ≤ Φ j := fun j => by
    simp only [Φ]
    split_ifs <;> norm_num
  have h1 : ∑ x : Fin n → Bool, Φ (wt x) * evalB p x
      = (n.choose (n - z) : ℝ) * (symmPoly p).eval ((n - z : ℕ) : ℝ) := by
    rw [sum_weight_mul_evalB]
    simp only [Φ, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq', ite_eq_left hkmem]
  have h2 : ∑ x : Fin n → Bool, Φ (wt x) * ORpm x = (n.choose (n - z) : ℝ) * ORu n z := by
    refine (sum_weight (n := n) (fun j => Φ j * ORu n (n - j))).trans ?_
    simp only [Φ, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [sum_ite_eq', ite_eq_left hkmem, hzk]
  have h3 : ∑ x : Fin n → Bool, Φ (wt x) = (n.choose (n - z) : ℝ) := by
    rw [sum_weight]
    simp only [Φ, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', ite_eq_left hkmem]
  have he : (n.choose (n - z) : ℝ) * (ORu n z - (symmPoly p).eval ((n - z : ℕ) : ℝ))
      = ∑ x : Fin n → Bool, Φ (wt x) * (ORpm x - evalB p x) := by
    rw [mul_sub, ← h1, ← h2, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have hbound : (n.choose (n - z) : ℝ) * |ORu n z - (symmPoly p).eval ((n - z : ℕ) : ℝ)|
      ≤ (n.choose (n - z) : ℝ) * ε := by
    calc (n.choose (n - z) : ℝ) * |ORu n z - (symmPoly p).eval ((n - z : ℕ) : ℝ)|
        = |∑ x : Fin n → Bool, Φ (wt x) * (ORpm x - evalB p x)| := by
          rw [← he, abs_mul, abs_of_pos hC]
      _ ≤ ∑ x : Fin n → Bool, |Φ (wt x) * (ORpm x - evalB p x)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin n → Bool, Φ (wt x) * ε := by
          refine sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hΦ0 _)]
          exact mul_le_mul_of_nonneg_left (hε x) (hΦ0 _)
      _ = (n.choose (n - z) : ℝ) * ε := by rw [← sum_mul, h3]
  rw [zeroPoly_eval p hz']
  exact le_of_mul_le_mul_left hbound hC

/-- **Univariate to cube.**  A univariate polynomial with error at most `ε` on `{0,…,n}` gives
the `n`-variate polynomial `q(n − x₁ − ⋯ − xₙ)` of no larger degree and error. -/
theorem exists_cube_of_univariate {d : ℕ} {ε : ℝ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    (hε : ∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ ε) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧ ∀ x, |ORpm x - evalB p x| ≤ ε := by
  refine ⟨liftPoly n q, (totalDegree_liftPoly_le n q).trans hq, fun x => ?_⟩
  have hw := wt_le x
  rw [evalB_liftPoly, sum_toReal, ← Nat.cast_sub hw]
  exact hε (n - wt x) (mem_range.mpr (by omega))

/-- **Univariate lower bounds hold on the cube.**  If every univariate polynomial of degree at
most `d` has error at least `δ` at some point of `{0,…,n}`, then every `n`-variate polynomial
of total degree at most `d` has error at least `δ` at some point of the cube. -/
theorem cube_lower_of_univariate {d : ℕ} {δ : ℝ}
    (h : ∀ q : ℝ[X], q.natDegree ≤ d → ∃ z ∈ range (n + 1), δ ≤ |ORu n z - q.eval (z : ℝ)|)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    ∃ x : Fin n → Bool, δ ≤ |ORpm x - evalB p x| := by
  by_contra hcon
  push Not at hcon
  set ε := (univ : Finset (Fin n → Bool)).sup' univ_nonempty fun x => |ORpm x - evalB p x|
  have hε : ∀ x, |ORpm x - evalB p x| ≤ ε := fun x =>
    le_sup' (fun x => |ORpm x - evalB p x|) (mem_univ x)
  have hεδ : ε < δ := (sup'_lt_iff _).mpr fun x _ => hcon x
  obtain ⟨q, hq, hqb⟩ := exists_univariate_of_cube hp hε
  obtain ⟨z, hz, hzb⟩ := h q hq
  linarith [hqb z hz]

/-- **`thm:explicit` on the cube, lower bound.** -/
theorem cube_lower_bound_tail {d : ℕ} (hd : 1 ≤ d) (hd2 : (d : ℝ) ^ 2 ≤ ((n : ℝ) - 1) / 2)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    ∃ x : Fin n → Bool, (1 - (d : ℝ) ^ 6 / (4 * (n : ℝ) ^ 3))
        * (2 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))))
      ≤ |ORpm x - evalB p x| :=
  cube_lower_of_univariate (cheb_lower_bound_tail n d hd hd2) p hp

/-- **`thm:explicit` on the cube, the constant.** -/
theorem cube_lower_bound_constant {d : ℕ} (hn : 8 ≤ n)
    (hd : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) - 1)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    ∃ x : Fin n → Bool, 44 / (21 + 23 * Real.cosh (Real.sqrt 2)) ≤ |ORpm x - evalB p x| :=
  cube_lower_of_univariate (cheb_lower_bound_constant n d hn hd) p hp

/-- **`thm:explicit` on the cube, upper bound**, in the ±1 convention. -/
theorem cube_upper_bound_pm (n d : ℕ) (hn : (1 : ℝ) < (n : ℝ)) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧ ∀ x : Fin n → Bool,
      |ORpm x - evalB p x|
        ≤ 2 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))) := by
  obtain ⟨q, hq, hb⟩ := cheb_upper_bound n d hn
  exact exists_cube_of_univariate hq hb

/-! ## The dual certificate on the cube -/

lemma BP_nonneg (n : ℕ) (P : Finset ℕ) : 0 ≤ BP n P := by
  rw [BP]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The certificate of `thm:dual` on the cube: `ψ_P(x) = v(n − |x|)/C(n,|x|)`, where
`v = vFn n P` is the univariate certificate in the number of zero bits. -/
def cubeCert (n : ℕ) (P : Finset ℕ) (x : Fin n → Bool) : ℝ :=
  vFn n P (n - wt x) / (n.choose (wt x) : ℝ)

/-- `∑ₓ H(n − |x|)/C(n,|x|) = ∑_z H(z)`. -/
lemma sum_div_choose (H : ℕ → ℝ) :
    ∑ x : Fin n → Bool, H (n - wt x) / (n.choose (wt x) : ℝ) = ∑ z ∈ range (n + 1), H z := by
  refine (sum_weight (n := n) (fun k => H (n - k) / (n.choose k : ℝ))).trans ?_
  rw [← sum_range_sub_reflect H]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk').ne')

variable {P : Finset ℕ}

lemma sum_vFn_eq_zero (hPn : ∀ p ∈ P, p < n) (hP : P.Nonempty) :
    ∑ z ∈ range (n + 1), vFn n P z = 0 := by
  have h := sum_vFn_mul_eval hPn (1 : ℝ[X]) (by rw [natDegree_one]; exact hP.card_pos)
  simpa using h

lemma sum_abs_cubeCert (hPn : ∀ p ∈ P, p < n) :
    ∑ x : Fin n → Bool, |cubeCert n P x| = vFn n P n * (1 + BP n P) := by
  rw [← sum_abs_vFn hPn, ← sum_div_choose (n := n) (fun z => |vFn n P z|)]
  refine sum_congr rfl fun x _ => ?_
  rw [cubeCert, abs_div, Nat.abs_cast]

/-- **`prop:cube`(b), orthogonality.**  `ψ_P` is orthogonal to every polynomial of total
degree at most `d = |P| − 1` on the cube. -/
theorem cubeCert_orth {d : ℕ} (hPn : ∀ p ∈ P, p < n) (hcard : P.card = d + 1)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    ∑ x : Fin n → Bool, cubeCert n P x * evalB p x = 0 := by
  refine (sum_weight_mul_evalB p (fun k => vFn n P (n - k) / (n.choose k : ℝ))).trans ?_
  have h1 : ∀ k ∈ range (n + 1), vFn n P (n - k) / (n.choose k : ℝ) * (n.choose k : ℝ)
        * (symmPoly p).eval (k : ℝ)
      = vFn n P (n - k) * (zeroPoly p).eval ((n - k : ℕ) : ℝ) := by
    intro k hk
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    rw [zeroPoly_eval p (Nat.sub_le n k), Nat.sub_sub_self hk',
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk').ne')]
  rw [sum_congr rfl h1, sum_range_sub_reflect (fun z => vFn n P z * (zeroPoly p).eval (z : ℝ))]
  exact sum_vFn_mul_eval hPn _ (by have := natDegree_zeroPoly_le p; omega)

/-- **`prop:cube`(b), correlation.**  `⟨ψ_P, OR_n⟩ = ε_P·‖ψ_P‖₁` with `ε_P = 2/(1 + B_P)`, in
the ±1 convention. -/
theorem cubeCert_corr (hPn : ∀ p ∈ P, p < n) (hP : P.Nonempty) :
    ∑ x : Fin n → Bool, cubeCert n P x * ORpm x
      = 2 / (1 + BP n P) * ∑ x : Fin n → Bool, |cubeCert n P x| := by
  have hB : 0 < 1 + BP n P := by linarith [BP_nonneg n P]
  rw [sum_abs_cubeCert hPn]
  have h1 : ∑ x : Fin n → Bool, cubeCert n P x * ORpm x
      = ∑ x : Fin n → Bool, vFn n P (n - wt x) * ORu n (n - wt x) / (n.choose (wt x) : ℝ) :=
    sum_congr rfl fun x _ => by rw [cubeCert, ORpm, div_mul_eq_mul_div]
  rw [h1, sum_div_choose (n := n) (fun z => vFn n P z * ORu n z)]
  have h2 : ∀ z ∈ range (n + 1),
      vFn n P z * ORu n z = 2 * (if z = n then vFn n P z else 0) - vFn n P z := by
    intro z _
    unfold ORu
    split_ifs <;> ring
  rw [sum_congr rfl h2, sum_sub_distrib, ← mul_sum, sum_ite_eq',
    ite_eq_left (self_mem_range_succ n), sum_vFn_eq_zero hPn hP]
  field_simp
  ring

/-- **The certificate as a `DualWitness`** for the 0/1-valued `ORf`: if `ε(1 + B_P) < 1`, then
`−ψ_P` is a dual witness at error `ε` and degree `|P| − 1`. -/
theorem dualWitness_of_nodes {d : ℕ} (hPn : ∀ p ∈ P, p < n) (hcard : P.card = d + 1)
    {ε : ℝ} (hε : ε * (1 + BP n P) < 1) :
    Nonempty (DualWitness (ORf : (Fin n → Bool) → ℝ) ε d) := by
  have hP : P.Nonempty := card_pos.mp (by omega)
  have hB : 0 < 1 + BP n P := by linarith [BP_nonneg n P]
  have hvn : 0 < vFn n P n := vFn_pos hPn
  have hS : 0 < ∑ x : Fin n → Bool, |cubeCert n P x| := by
    rw [sum_abs_cubeCert hPn]
    positivity
  have hsum0 : ∑ x : Fin n → Bool, cubeCert n P x = 0 := by
    have h := cubeCert_orth hPn hcard (1 : MvPolynomial (Fin n) ℝ) (by simp)
    simpa [evalB] using h
  refine ⟨⟨fun x => -cubeCert n P x, fun p hp => ?_, ?_⟩⟩
  · simp only [neg_mul, sum_neg_distrib, neg_eq_zero]
    exact cubeCert_orth hPn hcard p hp
  · have hcorr : ∑ x : Fin n → Bool, -cubeCert n P x * ORf x
        = (∑ x : Fin n → Bool, |cubeCert n P x|) / (1 + BP n P) := by
      have h1 : ∀ x : Fin n → Bool, -cubeCert n P x * ORf x
          = (cubeCert n P x * ORpm x - cubeCert n P x) / 2 := by
        intro x
        rw [ORf_eq_ORpm]
        ring
      rw [sum_congr rfl fun x _ => h1 x, ← sum_div, sum_sub_distrib, hsum0,
        cubeCert_corr hPn hP]
      field_simp
      ring
    simp only [abs_neg]
    rw [hcorr, lt_div_iff₀ hB]
    nlinarith [mul_lt_mul_of_pos_left hε hS]

/-! ## Dual witnesses from univariate lower bounds -/

/-- **Lossless transfer.**  A univariate lower bound `δ` is attained by the certificate of some
set `P` of `d + 1` nodes: `δ ≤ 2/(1 + B_P)` (by `prop_exact`). -/
theorem exists_nodes_of_lower {d : ℕ} {δ : ℝ} (hdn : d < n)
    (h : ∀ q : ℝ[X], q.natDegree ≤ d → ∃ z ∈ range (n + 1), δ ≤ |ORu n z - q.eval (z : ℝ)|) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p < n) ∧ P.card = d + 1 ∧ δ ≤ 2 / (1 + BP n P) := by
  obtain ⟨P, hPn, hcard, -, q, hq, hqb⟩ := prop_exact n d hdn
  obtain ⟨z, hz, hzb⟩ := h q hq
  exact ⟨P, hPn, hcard, hzb.trans (hqb z hz)⟩

/-- **Every univariate lower bound gives a dual witness on the cube.**  If every univariate
polynomial of degree at most `d < n` has ±1-error at least `δ` somewhere on `{0,…,n}`, then
for every `ε < δ/2` there is a dual witness for the 0/1-valued `ORf` at error `ε` and degree
`d`. -/
theorem dualWitness_of_lower {d : ℕ} {δ ε : ℝ} (hdn : d < n)
    (h : ∀ q : ℝ[X], q.natDegree ≤ d → ∃ z ∈ range (n + 1), δ ≤ |ORu n z - q.eval (z : ℝ)|)
    (hε : 2 * ε < δ) :
    Nonempty (DualWitness (ORf : (Fin n → Bool) → ℝ) ε d) := by
  obtain ⟨P, hPn, hcard, hδ⟩ := exists_nodes_of_lower hdn h
  refine dualWitness_of_nodes hPn hcard ?_
  have hB0 := BP_nonneg n P
  rcases le_or_gt ε 0 with h0 | h0
  · nlinarith
  · have h1 : 2 * ε < 2 / (1 + BP n P) := lt_of_lt_of_le hε hδ
    rw [lt_div_iff₀ (by linarith)] at h1
    linarith

/-- **`cor:cube-dual`, sharp form.**  For `d ≥ 1` with `d² ≤ (n − 1)/2`, a dual witness for
`ORf` at degree `d` exists at every error `ε` with `2ε` below the bound of `thm:explicit`. -/
theorem dualWitness_OR_tail {d : ℕ} (hd : 1 ≤ d) (hd2 : (d : ℝ) ^ 2 ≤ ((n : ℝ) - 1) / 2)
    {ε : ℝ} (hε : 2 * ε < (1 - (d : ℝ) ^ 6 / (4 * (n : ℝ) ^ 3))
        * (2 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))))) :
    Nonempty (DualWitness (ORf : (Fin n → Bool) → ℝ) ε d) := by
  have hdn : d < n := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : (d : ℝ) < n := by nlinarith
    exact_mod_cast this
  exact dualWitness_of_lower hdn (cheb_lower_bound_tail n d hd hd2) hε

/-- **`cor:cube-dual`.**  For `m ≥ 1` and `0 < ε < 1/2` there is a dual witness for `ORf` on
`{0,1}ᵐ` at error `ε` and degree `⌊√((1 − 2ε)/2)·√m⌋`. -/
theorem exists_dualWitness_OR_sqrt (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Nonempty (DualWitness (ORf : (Fin m → Bool) → ℝ) ε
      ⌊Real.sqrt ((1 - 2 * ε) / 2) * Real.sqrt m⌋₊) := by
  set D := ⌊Real.sqrt ((1 - 2 * ε) / 2) * Real.sqrt m⌋₊ with hD
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc0 : 0 ≤ (1 - 2 * ε) / 2 := by linarith
  have hDle : (D : ℝ) ≤ Real.sqrt ((1 - 2 * ε) / 2) * Real.sqrt m := Nat.floor_le (by positivity)
  have hD2 : (D : ℝ) ^ 2 ≤ (1 - 2 * ε) / 2 * m := by
    have h1 : (Real.sqrt ((1 - 2 * ε) / 2) * Real.sqrt m) ^ 2 = (1 - 2 * ε) / 2 * m := by
      rw [mul_pow, Real.sq_sqrt hc0, Real.sq_sqrt (by positivity)]
    rw [← h1]
    exact pow_le_pow_left₀ (Nat.cast_nonneg D) hDle 2
  rcases Nat.eq_zero_or_pos D with hD0 | hD1
  · -- degree `0`: the single node `{0}`, with `B_P = 1`
    rw [hD0]
    refine dualWitness_of_nodes (P := {0}) (fun p hp => ?_) (by simp) ?_
    · rw [mem_singleton.mp hp]
      omega
    · have hB : BP m {0} = 1 := by simp [BP, Lval]
      rw [hB]
      linarith
  · have h1 : 2 * (D : ℝ) ^ 2 < m := by nlinarith
    have h2 : 2 * D ^ 2 < m := by exact_mod_cast h1
    have hD2one : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD1
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
    have hmpos : (0 : ℝ) < m := by linarith
    have hd2 : (D : ℝ) ^ 2 ≤ ((m : ℝ) - 1) / 2 := by
      have h4 : 2 * (D : ℝ) ^ 2 + 1 ≤ m := by exact_mod_cast h2
      linarith
    refine dualWitness_OR_tail hD1 hd2 ?_
    have hcosh := cosh_sub_one_le m D (by linarith)
    set a := Real.cosh ((D : ℝ) * Real.log ((Real.sqrt m + 1) / (Real.sqrt m - 1))) with ha
    have ha1 : 1 ≤ a := Real.one_le_cosh _
    set u : ℝ := (D : ℝ) ^ 2 / m with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ (1 - 2 * ε) / 2 := by
      rw [hu, div_le_iff₀ hmpos]
      linarith
    have hX : (D : ℝ) ^ 6 / (4 * (m : ℝ) ^ 3) = u ^ 3 / 4 := by
      rw [hu]
      field_simp
    have hA : 1 - u ≤ 2 / (1 + a) := by
      rw [le_div_iff₀ (by linarith), hu]
      have h1 : (1 - (D : ℝ) ^ 2 / m) * (1 + a) = ((m - (D : ℝ) ^ 2) * (1 + a)) / m := by
        field_simp
      rw [h1, div_le_iff₀ hmpos]
      nlinarith [hcosh]
    rw [hX]
    have hu3 : u ^ 3 ≤ u / 4 := by nlinarith [mul_nonneg hu0 hu0]
    have hfac : 0 ≤ 1 - u ^ 3 / 4 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hA hfac
    nlinarith

end

end CommunicationComplexity.ApproxDegree
