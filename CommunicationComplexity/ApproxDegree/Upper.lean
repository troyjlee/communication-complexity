import CommunicationComplexity.ApproxDegree.Chebyshev
import CommunicationComplexity.ApproxDegree.WeakDuality

/-!
# The upper bound (`thm:upper`): sandwich optimality

The Nisan–Szegedy approximation.  Univariately, `q = (2/(1+a))·T_d − 1` has
error exactly `2/(1+a)` on `{0,…,n}` against `OR_n` (±1 convention), with
`a = cosh(d·ln((√n+1)/(√n−1)))`.  Together with `cheb_lower_bound` this is the
formal sandwich: the dual certificate is optimal up to the explicit factor
`λ = (n−1)/(n−1−d²)`.

The multivariate lift `p(x) = (1 − q(n − ∑ᵢ xᵢ))/2` is an `MvPolynomial` of
total degree ≤ `d` that `(1/(1+a))`-approximates the 0/1-valued `ORf` on the
Boolean cube — the same object the headline lower bound speaks about.  (The
factor-2 between the conventions: ±1-error `2ε` ⟺ 0/1-error `ε`.)

Ported from the approximate-degree library `ApproxDegOr` (commit `22c5777`,
file `ApproxDegOr/Upper.lean`), for Stage 8 of `NOF_PLAN.md` (§2.7).
Labels such as `thm:dual` refer to `or_approx.tex`, the note accompanying `ApproxDegOr`.

Only the Hamming weight `wt` is used downstream (by `Bridge.lean`); the upper bound itself is not
needed for the dual witness, but the file is ported whole, as part of the source chain.

**Changes from the source.** The namespace is `CommunicationComplexity.ApproxDegree` (was
`ApproxDegOr`); it imports `WeakDuality.lean` in place of `Cube.lean`; the option
`linter.style.header` is no longer set. In the proofs, the deprecated `if_pos`/`if_neg` are
`ite_eq_left`/`ite_eq_right` (same statements).
-/

namespace CommunicationComplexity.ApproxDegree

open Polynomial Finset Real

/-! ## The univariate upper bound -/

lemma abs_Tch_le_one (n d : ℕ) (hpos : (0 : ℝ) < (n : ℝ) - 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1)) : |(Tch n d).eval x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  rw [Tch_eval]
  apply Polynomial.Chebyshev.abs_eval_T_real_le_one
  rw [abs_le]
  constructor
  · have h2 : (0 : ℝ) ≤ 2 * x / ((n : ℝ) - 1) := by positivity
    linarith
  · have h2 : 2 * x / ((n : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hpos]
      linarith
    linarith

/-- The upper bound with the error written via `T_d(n)` itself. -/
theorem cheb_upper_bound' (n d : ℕ) (hn : (1 : ℝ) < (n : ℝ)) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧ ∀ z ∈ range (n + 1),
      |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + (Tch n d).eval ((n : ℕ) : ℝ)) := by
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hA1 : (1 : ℝ) ≤ (Tch n d).eval ((n : ℕ) : ℝ) := by
    rw [Tch_eval_n_eq_cosh n d hn]
    exact Real.one_le_cosh _
  have hA0 : (0 : ℝ) < 1 + (Tch n d).eval ((n : ℕ) : ℝ) := by linarith
  refine ⟨C (2 / (1 + (Tch n d).eval ((n : ℕ) : ℝ))) * Tch n d - 1, ?_, ?_⟩
  · refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (natDegree_Tch_le n d)
    · simp
  · intro z hz
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    rcases eq_or_ne z n with h | hzn
    · rw [h, ORu, ite_eq_left rfl]
      have hkey : (1 : ℝ)
          - (2 / (1 + (Tch n d).eval ((n : ℕ) : ℝ)) * (Tch n d).eval ((n : ℕ) : ℝ) - 1)
          = 2 / (1 + (Tch n d).eval ((n : ℕ) : ℝ)) := by
        field_simp [ne_of_gt hA0]
        ring
      rw [hkey]
      exact le_of_eq (abs_of_pos (div_pos two_pos hA0))
    · have hzn' : z < n := by have := mem_range.mp hz; omega
      rw [ORu, ite_eq_right hzn]
      have h1 : (-1 : ℝ)
          - (2 / (1 + (Tch n d).eval ((n : ℕ) : ℝ)) * (Tch n d).eval ((z : ℕ) : ℝ) - 1)
          = -(2 / (1 + (Tch n d).eval ((n : ℕ) : ℝ)) * (Tch n d).eval ((z : ℕ) : ℝ)) := by
        ring
      rw [h1, abs_neg, abs_mul]
      have hzle : ((z : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        have h2 : ((z : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hzn'
        linarith
      have h2 : |(Tch n d).eval ((z : ℕ) : ℝ)| ≤ 1 :=
        abs_Tch_le_one n d hpos ⟨by positivity, hzle⟩
      have h3 : |2 / (1 + (Tch n d).eval ((n : ℕ) : ℝ))|
          = 2 / (1 + (Tch n d).eval ((n : ℕ) : ℝ)) := abs_of_pos (div_pos two_pos hA0)
      rw [h3]
      calc 2 / (1 + (Tch n d).eval ((n : ℕ) : ℝ)) * |(Tch n d).eval ((z : ℕ) : ℝ)|
          ≤ 2 / (1 + (Tch n d).eval ((n : ℕ) : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt (div_pos two_pos hA0))
        _ = 2 / (1 + (Tch n d).eval ((n : ℕ) : ℝ)) := mul_one _

/-- **`thm:upper` (univariate).**  A degree-`d` polynomial approximates `OR_n`
on `{0,…,n}` within `2/(1+a)`, `a = cosh(d·ln((√n+1)/(√n−1)))`.  Together with
`cheb_lower_bound` this sandwiches the optimal error between `2/(1+λa)` and
`2/(1+a)`. -/
theorem cheb_upper_bound (n d : ℕ) (hn : (1 : ℝ) < (n : ℝ)) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧ ∀ z ∈ range (n + 1),
      |ORu n z - q.eval (z : ℝ)|
        ≤ 2 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))) := by
  obtain ⟨q, hqd, hq⟩ := cheb_upper_bound' n d hn
  refine ⟨q, hqd, fun z hz => ?_⟩
  rw [← Tch_eval_n_eq_cosh n d hn]
  exact hq z hz

/-! ## The lift to the Boolean cube -/

/-- `∑ᵢ Xᵢ` as a multivariate polynomial. -/
noncomputable def sumX (n : ℕ) : MvPolynomial (Fin n) ℝ := ∑ i, MvPolynomial.X i

/-- Substitute `z := n − ∑ᵢ Xᵢ` into a univariate polynomial, written as an
explicit sum of monomials (avoiding `aeval` plumbing). -/
noncomputable def liftPoly (n : ℕ) (q : ℝ[X]) : MvPolynomial (Fin n) ℝ :=
  ∑ i ∈ range (q.natDegree + 1),
    MvPolynomial.C (q.coeff i) * (MvPolynomial.C ((n : ℕ) : ℝ) - sumX n) ^ i

lemma totalDegree_sub_sumX_le (n : ℕ) :
    (MvPolynomial.C ((n : ℕ) : ℝ) - sumX n).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]
    omega
  · rw [MvPolynomial.totalDegree_neg, sumX]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    exact Finset.sup_le fun i _ => le_of_eq (MvPolynomial.totalDegree_X _)

lemma totalDegree_liftPoly_le (n : ℕ) (q : ℝ[X]) :
    (liftPoly n q).totalDegree ≤ q.natDegree := by
  rw [liftPoly]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun i hi => ?_
  have hi' : i ≤ q.natDegree := by have := mem_range.mp hi; omega
  calc (MvPolynomial.C (q.coeff i)
        * (MvPolynomial.C ((n : ℕ) : ℝ) - sumX n) ^ i).totalDegree
      ≤ (MvPolynomial.C (q.coeff i)).totalDegree
        + ((MvPolynomial.C ((n : ℕ) : ℝ) - sumX n) ^ i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + i * 1 := by
        refine add_le_add (le_of_eq (MvPolynomial.totalDegree_C _)) ?_
        exact le_trans (MvPolynomial.totalDegree_pow _ _)
          (Nat.mul_le_mul_left i (totalDegree_sub_sumX_le n))
    _ ≤ q.natDegree := by omega

lemma eval_sub_sumX (n : ℕ) (x : Fin n → Bool) :
    MvPolynomial.eval (toReal x) (MvPolynomial.C ((n : ℕ) : ℝ) - sumX n)
      = (n : ℝ) - ∑ i, toReal x i := by
  rw [map_sub, MvPolynomial.eval_C, sumX, map_sum]
  congr 1
  exact sum_congr rfl fun i _ => MvPolynomial.eval_X _

lemma evalB_liftPoly (n : ℕ) (q : ℝ[X]) (x : Fin n → Bool) :
    evalB (liftPoly n q) x = q.eval ((n : ℝ) - ∑ i, toReal x i) := by
  rw [evalB, liftPoly, map_sum, Polynomial.eval_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, MvPolynomial.eval_C, eval_sub_sumX]

/-- Hamming weight of a Boolean point. -/
def wt {n : ℕ} (x : Fin n → Bool) : ℕ := (univ.filter fun i => x i = true).card

lemma wt_le {n : ℕ} (x : Fin n → Bool) : wt x ≤ n := by
  refine le_trans (card_filter_le _ _) ?_
  simp

lemma sum_toReal {n : ℕ} (x : Fin n → Bool) : ∑ i, toReal x i = ((wt x : ℕ) : ℝ) := by
  simp only [toReal, wt]
  rw [Finset.sum_boole]

lemma ORf_eq {n : ℕ} (x : Fin n → Bool) : ORf x = (1 - ORu n (n - wt x)) / 2 := by
  by_cases h : ∃ i, x i
  · have hw : 1 ≤ wt x := by
      obtain ⟨i, hi⟩ := h
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    have hne : n - wt x ≠ n := by have := wt_le x; omega
    rw [ORf, ite_eq_left h, ORu, ite_eq_right hne]
    norm_num
  · have hw : wt x = 0 := by
      rw [wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hx
      exact h ⟨i, hx⟩
    rw [ORf, ite_eq_right h, ORu, ite_eq_left (by omega)]
    norm_num

/-- **`thm:upper` on the Boolean cube.**  There is a multivariate polynomial of
total degree at most `d` that approximates the 0/1-valued `ORf` within
`1/(1+a)`, `a = cosh(d·ln((√n+1)/(√n−1)))`.  This is the matching upper bound
for the headline lower bound: the two determine the optimal error up to the
factor `λ = (n−1)/(n−1−d²)`. -/
theorem cube_upper_bound (n d : ℕ) (hn : (1 : ℝ) < (n : ℝ)) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧
      Approximates p ORf
        (1 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))))) := by
  obtain ⟨q, hqd, hq⟩ := cheb_upper_bound n d hn
  refine ⟨MvPolynomial.C (1 / 2) * (1 - liftPoly n q), ?_, ?_⟩
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h1 : ((1 : MvPolynomial (Fin n) ℝ) - liftPoly n q).totalDegree ≤ q.natDegree := by
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · simp [MvPolynomial.totalDegree_one]
      · rw [MvPolynomial.totalDegree_neg]
        exact totalDegree_liftPoly_le n q
    calc (MvPolynomial.C ((1 : ℝ) / 2)).totalDegree
          + ((1 : MvPolynomial (Fin n) ℝ) - liftPoly n q).totalDegree
        ≤ 0 + q.natDegree := add_le_add (le_of_eq (MvPolynomial.totalDegree_C _)) h1
      _ ≤ d := by omega
  · intro x
    have hz : n - wt x ∈ range (n + 1) := mem_range.mpr (by omega)
    have hcast : (n : ℝ) - ∑ i, toReal x i = ((n - wt x : ℕ) : ℝ) := by
      rw [sum_toReal, Nat.cast_sub (wt_le x)]
    have hebp : evalB (MvPolynomial.C ((1 : ℝ) / 2) * (1 - liftPoly n q)) x
        = (1 - q.eval (((n - wt x : ℕ)) : ℝ)) / 2 := by
      rw [evalB, map_mul, MvPolynomial.eval_C, map_sub, map_one]
      rw [show MvPolynomial.eval (toReal x) (liftPoly n q) = evalB (liftPoly n q) x from rfl]
      rw [evalB_liftPoly, hcast]
      ring
    rw [hebp, ORf_eq]
    have h1 := hq (n - wt x) hz
    have h2 : (1 - q.eval (((n - wt x : ℕ)) : ℝ)) / 2 - (1 - ORu n (n - wt x)) / 2
        = (ORu n (n - wt x) - q.eval (((n - wt x : ℕ)) : ℝ)) / 2 := by
      ring
    rw [h2, abs_div, abs_two]
    have h3 : 1 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))))
        = 2 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))) / 2 := by
      ring
    rw [h3]
    linarith

end CommunicationComplexity.ApproxDegree
