import CommunicationComplexity.ApproxDegree.RoundedNodes
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# The explicit Chebyshev lower bound (`thm:sandwich`, lower half)

Instantiates the generic node bound of `RoundedNodes.lean` with the rounded
Chebyshev extremal points:

* `Tch n d` — the scaled Chebyshev polynomial `T_d(z) = C_d(2z/(n−1) − 1)`;
* `sNode` — the extremal points `s_k = (n−1)(1 − cos(kπ/d))/2`;
* `tNode` — their roundings to natural numbers;
* `lem:distinct` — consecutive extremal points are more than 1 apart
  (via Jordan's inequality `Real.mul_le_sin`), so the roundings are strictly
  increasing;
* Markov at the nodes — `|C_d′| ≤ d²` on `[−1,1]` comes from Mathlib's
  `abs_iterate_derivative_T_real_le` (`C_d′` is maximized at the endpoint)
  together with `C_d′(1) = d²`; the mean value theorem then gives
  `(−1)^{d−k}·T_d(t_k) ≥ 1 − d²/(n−1) = 1/λ`;
* `cheb_lower_bound` — every polynomial of degree ≤ `d` (with `d² < n−1`)
  approximating `OR_n` on `{0,…,n}` has error at least `2/(1 + λa)`,
  `a = cosh(d·ln((√n+1)/(√n−1)))`, `λ = (n−1)/(n−1−d²)`.

Ported from the approximate-degree library `ApproxDegOr` (commit `22c5777`,
file `ApproxDegOr/Univariate/Chebyshev.lean`), for Stage 8 of `NOF_PLAN.md` (§2.7).
Labels such as `thm:dual` refer to `or_approx.tex`, the note accompanying `ApproxDegOr`.

**Changes from the source.** The namespace is `CommunicationComplexity.ApproxDegree` (was
`ApproxDegOr`); the option `linter.style.header` is no longer set. The unused hypothesis of
`tNode_lt` is renamed `_hpos` (the signature is unchanged). The proofs are unchanged.
-/

namespace CommunicationComplexity.ApproxDegree

open Polynomial Finset Real

noncomputable section

variable (n d : ℕ)

/-- The affine map sending `[0, n−1]` onto `[−1, 1]`, as a polynomial. -/
def affScale : ℝ[X] := C (2 / ((n : ℝ) - 1)) * X - 1

/-- The scaled Chebyshev polynomial `T_d(z) = C_d(2z/(n−1) − 1)`. -/
def Tch : ℝ[X] := (Chebyshev.T ℝ d).comp (affScale n)

/-- The Chebyshev extremal points `s_k = (n−1)(1 − cos(kπ/d))/2`. -/
def sNode (k : ℕ) : ℝ := ((n : ℝ) - 1) / 2 * (1 - Real.cos ((k : ℝ) * π / (d : ℝ)))

/-- The rounded extremal points. -/
def tNode (k : ℕ) : ℕ := (round (sNode n d k)).toNat

/-! ## Elementary evaluations -/

lemma affScale_eval (x : ℝ) : (affScale n).eval x = 2 * x / ((n : ℝ) - 1) - 1 := by
  simp [affScale]
  ring

lemma Tch_eval (x : ℝ) :
    (Tch n d).eval x = (Chebyshev.T ℝ d).eval (2 * x / ((n : ℝ) - 1) - 1) := by
  rw [Tch, eval_comp, affScale_eval]

lemma natDegree_affScale_le : (affScale n).natDegree ≤ 1 := by
  simp only [affScale]
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · exact le_trans (natDegree_C_mul_le _ _) (by simp)
  · simp

lemma natDegree_Tch_le : (Tch n d).natDegree ≤ d := by
  have hT : (Chebyshev.T ℝ (d : ℤ)).natDegree = d := by
    rw [Chebyshev.natDegree_T]
    simp
  calc (Tch n d).natDegree
      ≤ (Chebyshev.T ℝ (d : ℤ)).natDegree * (affScale n).natDegree := natDegree_comp_le
    _ ≤ d * 1 := Nat.mul_le_mul (le_of_eq hT) (natDegree_affScale_le n)
    _ = d := mul_one d

/-! ## Extremal points and their roundings -/

lemma sNode_nonneg (hpos : (0 : ℝ) < (n : ℝ) - 1) (k : ℕ) : 0 ≤ sNode n d k := by
  simp only [sNode]
  have := Real.cos_le_one ((k : ℝ) * π / (d : ℝ))
  nlinarith

lemma sNode_le (hpos : (0 : ℝ) < (n : ℝ) - 1) (k : ℕ) : sNode n d k ≤ (n : ℝ) - 1 := by
  simp only [sNode]
  have := Real.neg_one_le_cos ((k : ℝ) * π / (d : ℝ))
  nlinarith

lemma round_sNode_nonneg (k : ℕ) (h0 : 0 ≤ sNode n d k) : 0 ≤ round (sNode n d k) := by
  rw [round_eq]
  exact Int.le_floor.mpr (by push_cast; linarith)

lemma tNode_cast (k : ℕ) (h0 : 0 ≤ sNode n d k) :
    ((tNode n d k : ℕ) : ℝ) = ((round (sNode n d k) : ℤ) : ℝ) := by
  rw [tNode]
  exact_mod_cast congrArg (fun z : ℤ => (z : ℝ))
    (Int.toNat_of_nonneg (round_sNode_nonneg n d k h0))

lemma tNode_dist (k : ℕ) (h0 : 0 ≤ sNode n d k) :
    |((tNode n d k : ℕ) : ℝ) - sNode n d k| ≤ 1 / 2 := by
  rw [tNode_cast n d k h0, abs_sub_comm]
  exact abs_sub_round _

lemma tNode_lt (k : ℕ) (_hpos : (0 : ℝ) < (n : ℝ) - 1) (h0 : 0 ≤ sNode n d k)
    (h1 : sNode n d k ≤ (n : ℝ) - 1) : tNode n d k < n := by
  have hd := tNode_dist n d k h0
  have habs := abs_le.mp hd
  have h2 : ((tNode n d k : ℕ) : ℝ) < (n : ℝ) := by linarith [habs.2]
  exact_mod_cast h2

/-! ## Values at the extremal points -/

lemma Tch_eval_sNode (hd : 1 ≤ d) (hpos : (0 : ℝ) < (n : ℝ) - 1) {k : ℕ} (hk : k ≤ d) :
    (Tch n d).eval (sNode n d k) = (-1 : ℝ) ^ (d - k) := by
  have hd0 : ((d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Tch_eval]
  have h1 : 2 * sNode n d k / ((n : ℝ) - 1) - 1
      = Real.cos (((d - k : ℕ) : ℝ) * π / (d : ℝ)) := by
    rw [Nat.cast_sub hk]
    have h3 : ((d : ℝ) - k) * π / (d : ℝ) = π - (k : ℝ) * π / (d : ℝ) := by
      field_simp
    rw [h3, Real.cos_pi_sub]
    simp only [sNode]
    field_simp
    ring
  rw [h1, Polynomial.Chebyshev.T_real_cos]
  have h4 : ((d : ℤ) : ℝ) * (((d - k : ℕ) : ℝ) * π / (d : ℝ)) = ((d - k : ℕ) : ℝ) * π := by
    push_cast [Nat.cast_sub hk]
    field_simp
  rw [h4, Real.cos_nat_mul_pi]

/-! ## The derivative bound (Markov at interior points via Mathlib) -/

lemma eval_one_U : ∀ m : ℕ, (Chebyshev.U ℝ (m : ℤ)).eval 1 = (m : ℝ) + 1 := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero => simp [Chebyshev.U_zero]
  | one =>
    simp [Chebyshev.U_one]
    norm_num
  | more m ih1 ih2 =>
    have hc2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
    rw [hc2, Chebyshev.U_add_two]
    have hc1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hc1]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    rw [ih1, ih2]
    push_cast
    ring

lemma eval_one_derivative_T (d : ℕ) (hd : 1 ≤ d) :
    (Chebyshev.T ℝ (d : ℤ)).derivative.eval 1 = (d : ℝ) ^ 2 := by
  rw [Chebyshev.T_derivative_eq_U]
  rw [Polynomial.eval_mul, Polynomial.eval_intCast]
  rw [show ((d : ℤ) - 1) = ((d - 1 : ℕ) : ℤ) from by omega]
  rw [eval_one_U (d - 1)]
  have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    push_cast [Nat.cast_sub hd]
    ring
  rw [h1]
  push_cast
  ring

lemma abs_deriv_T_le (d : ℕ) (hd : 1 ≤ d) {y : ℝ} (hy : |y| ≤ 1) :
    |(Chebyshev.T ℝ (d : ℤ)).derivative.eval y| ≤ (d : ℝ) ^ 2 := by
  have h := Chebyshev.abs_iterate_derivative_T_real_le (d : ℤ) 1 hy
  rw [Function.iterate_one] at h
  rw [eval_one_derivative_T d hd] at h
  exact h

lemma Tch_deriv_eval (x : ℝ) :
    (Tch n d).derivative.eval x
      = 2 / ((n : ℝ) - 1)
        * (Chebyshev.T ℝ (d : ℤ)).derivative.eval (2 * x / ((n : ℝ) - 1) - 1) := by
  rw [Tch, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp,
    affScale_eval]
  congr 1
  simp [affScale]

lemma abs_Tch_deriv_le (hd : 1 ≤ d) (hpos : (0 : ℝ) < (n : ℝ) - 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1)) :
    |(Tch n d).derivative.eval x| ≤ 2 * (d : ℝ) ^ 2 / ((n : ℝ) - 1) := by
  obtain ⟨hx0, hx1⟩ := hx
  rw [Tch_deriv_eval, abs_mul]
  have h1 : |2 / ((n : ℝ) - 1)| = 2 / ((n : ℝ) - 1) := abs_of_pos (by positivity)
  have h2 : |2 * x / ((n : ℝ) - 1) - 1| ≤ 1 := by
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ 2 * x / ((n : ℝ) - 1) := by positivity
      linarith
    · have : 2 * x / ((n : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hpos]
        linarith
      linarith
  rw [h1]
  have h3 := abs_deriv_T_le d hd h2
  have h4 : (0 : ℝ) ≤ 2 / ((n : ℝ) - 1) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  calc 2 / ((n : ℝ) - 1) * |(Chebyshev.T ℝ (d : ℤ)).derivative.eval (2 * x / ((n : ℝ) - 1) - 1)|
      ≤ 2 / ((n : ℝ) - 1) * (d : ℝ) ^ 2 := h5
    _ = 2 * (d : ℝ) ^ 2 / ((n : ℝ) - 1) := by ring

lemma Tch_dist (hd : 1 ≤ d) (hpos : (0 : ℝ) < (n : ℝ) - 1) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1)) (hy : y ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1)) :
    |(Tch n d).eval y - (Tch n d).eval x| ≤ 2 * (d : ℝ) ^ 2 / ((n : ℝ) - 1) * |y - x| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ => (Tch n d).eval z)
    (f' := fun z : ℝ => (Tch n d).derivative.eval z)
    (s := Set.Icc (0 : ℝ) ((n : ℝ) - 1)) (C := 2 * (d : ℝ) ^ 2 / ((n : ℝ) - 1))
    (fun z _ => ((Tch n d).hasDerivAt z).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact abs_Tch_deriv_le n d hd hpos hz)
    (convex_Icc _ _) hx hy
  simpa [Real.norm_eq_abs] using hmvt

/-! ## Markov at the rounded nodes -/

lemma markov_at_node (hd : 1 ≤ d) (hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1) {k : ℕ} (hk : k ≤ d) :
    1 - (d : ℝ) ^ 2 / ((n : ℝ) - 1)
      ≤ (-1 : ℝ) ^ (d - k) * (Tch n d).eval ((tNode n d k : ℕ) : ℝ) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by nlinarith
  have hs0 := sNode_nonneg n d hpos k
  have hs1 := sNode_le n d hpos k
  have hsIcc : sNode n d k ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1) := ⟨hs0, hs1⟩
  have hdist := tNode_dist n d k hs0
  have hn1 : 1 ≤ n := by
    have h : (1 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast le_of_lt h
  have htlt : tNode n d k < n := tNode_lt n d k hpos hs0 hs1
  have htIcc : ((tNode n d k : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1) := by
    constructor
    · positivity
    · have h3 : tNode n d k ≤ n - 1 := by omega
      calc ((tNode n d k : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h3
        _ = (n : ℝ) - 1 := by push_cast [Nat.cast_sub hn1]; ring
  have hval := Tch_eval_sNode n d hd hpos hk
  have hmvt := Tch_dist n d hd hpos hsIcc htIcc
  have hbound : |(Tch n d).eval ((tNode n d k : ℕ) : ℝ) - (-1 : ℝ) ^ (d - k)|
      ≤ (d : ℝ) ^ 2 / ((n : ℝ) - 1) := by
    rw [← hval]
    calc |(Tch n d).eval ((tNode n d k : ℕ) : ℝ) - (Tch n d).eval (sNode n d k)|
        ≤ 2 * (d : ℝ) ^ 2 / ((n : ℝ) - 1) * |((tNode n d k : ℕ) : ℝ) - sNode n d k| := hmvt
      _ ≤ 2 * (d : ℝ) ^ 2 / ((n : ℝ) - 1) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (d : ℝ) ^ 2 / ((n : ℝ) - 1) := by ring
  have hσsq : (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ (d - k) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨d - k, by ring⟩
  have hσabs : |(-1 : ℝ) ^ (d - k)| = 1 := by
    rw [abs_pow, abs_neg, abs_one, one_pow]
  set A := (Tch n d).eval ((tNode n d k : ℕ) : ℝ) with hA
  have h6 : |(-1 : ℝ) ^ (d - k) * (A - (-1 : ℝ) ^ (d - k))| ≤ (d : ℝ) ^ 2 / ((n : ℝ) - 1) := by
    rw [abs_mul, hσabs, one_mul]
    exact hbound
  have h7 : -((d : ℝ) ^ 2 / ((n : ℝ) - 1)) ≤ (-1 : ℝ) ^ (d - k) * (A - (-1 : ℝ) ^ (d - k)) := by
    have := neg_abs_le ((-1 : ℝ) ^ (d - k) * (A - (-1 : ℝ) ^ (d - k)))
    linarith
  have h8 : (-1 : ℝ) ^ (d - k) * A
      = (-1 : ℝ) ^ (d - k) * (A - (-1 : ℝ) ^ (d - k)) + 1 := by
    rw [mul_sub, hσsq]
    ring
  linarith

/-! ## The node gap (`lem:distinct`) -/

lemma sin_ge_sin_of_between {β α : ℝ} (hβ : 0 < β) (hβ2 : β ≤ π / 2)
    (h1 : β ≤ α) (h2 : α ≤ π - β) : Real.sin β ≤ Real.sin α := by
  rcases le_total α (π / 2) with h | h
  · exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hβ2⟩ ⟨by linarith [Real.pi_pos], h⟩ h1
  · have hπα : Real.sin α = Real.sin (π - α) := (Real.sin_pi_sub α).symm
    rw [hπα]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], hβ2⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)

lemma sNode_gap (hd : 1 ≤ d) (hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1) {k : ℕ} (hk : k < d) :
    sNode n d k + 1 < sNode n d (k + 1) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  -- the exact product-to-sum form of the gap
  have hcc := Real.cos_sub_cos ((k : ℝ) * π / (d : ℝ)) (((k : ℝ) + 1) * π / (d : ℝ))
  have e1 : ((k : ℝ) * π / (d : ℝ) + ((k : ℝ) + 1) * π / (d : ℝ)) / 2
      = (2 * (k : ℝ) + 1) * π / (2 * (d : ℝ)) := by
    field_simp
    ring
  have e2 : ((k : ℝ) * π / (d : ℝ) - ((k : ℝ) + 1) * π / (d : ℝ)) / 2
      = -(π / (2 * (d : ℝ))) := by
    field_simp
    ring
  rw [e1, e2, Real.sin_neg] at hcc
  have hdiff : sNode n d (k + 1) - sNode n d k
      = ((n : ℝ) - 1) * (Real.sin ((2 * (k : ℝ) + 1) * π / (2 * (d : ℝ)))
          * Real.sin (π / (2 * (d : ℝ)))) := by
    simp only [sNode]
    push_cast
    linear_combination (((n : ℝ) - 1) / 2) * hcc
  -- Jordan's inequality at β = π/(2d)
  have hβpos : 0 < π / (2 * (d : ℝ)) := by positivity
  have hβle : π / (2 * (d : ℝ)) ≤ π / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hjordan : 1 / (d : ℝ) ≤ Real.sin (π / (2 * (d : ℝ))) := by
    have h := Real.mul_le_sin (le_of_lt hβpos) hβle
    have he : 2 / π * (π / (2 * (d : ℝ))) = 1 / (d : ℝ) := by
      field_simp
    rw [he] at h
    exact h
  -- the middle sine dominates the boundary one
  have hθ : Real.sin (π / (2 * (d : ℝ)))
      ≤ Real.sin ((2 * (k : ℝ) + 1) * π / (2 * (d : ℝ))) := by
    apply sin_ge_sin_of_between hβpos hβle
    · rw [div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [Real.pi_pos]
    · have hsum : (2 * (k : ℝ) + 1) * π / (2 * (d : ℝ)) + π / (2 * (d : ℝ))
          = ((k : ℝ) + 1) * π / (d : ℝ) := by
        field_simp
        ring
      have hk1 : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hk
      have hle : ((k : ℝ) + 1) * π / (d : ℝ) ≤ π := by
        rw [div_le_iff₀ hdpos]
        nlinarith [Real.pi_pos]
      linarith
  -- assemble
  have h1d : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hs1 : 1 / (d : ℝ) ≤ Real.sin ((2 * (k : ℝ) + 1) * π / (2 * (d : ℝ))) :=
    le_trans hjordan hθ
  have hnn : (0 : ℝ) ≤ (n : ℝ) - 1 := by nlinarith
  have hstep : 1 / (d : ℝ) * (1 / (d : ℝ))
      ≤ Real.sin ((2 * (k : ℝ) + 1) * π / (2 * (d : ℝ))) * Real.sin (π / (2 * (d : ℝ))) :=
    mul_le_mul hs1 hjordan (le_of_lt h1d) (le_trans (le_of_lt h1d) hs1)
  have hmul : ((n : ℝ) - 1) / (d : ℝ) ^ 2
      ≤ ((n : ℝ) - 1) * (Real.sin ((2 * (k : ℝ) + 1) * π / (2 * (d : ℝ)))
          * Real.sin (π / (2 * (d : ℝ)))) := by
    have heq : ((n : ℝ) - 1) / (d : ℝ) ^ 2 = ((n : ℝ) - 1) * (1 / (d : ℝ) * (1 / (d : ℝ))) := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left hstep hnn
  have hgap : 1 < ((n : ℝ) - 1) / (d : ℝ) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  linarith

lemma tNode_adj (hd : 1 ≤ d) (hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1) {k : ℕ} (hk : k < d) :
    tNode n d k < tNode n d (k + 1) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by nlinarith
  have h0k := sNode_nonneg n d hpos k
  have h0k1 := sNode_nonneg n d hpos (k + 1)
  have habs1 := abs_le.mp (tNode_dist n d k h0k)
  have habs2 := abs_le.mp (tNode_dist n d (k + 1) h0k1)
  have hgap := sNode_gap n d hd hdn hk
  have h : ((tNode n d k : ℕ) : ℝ) < ((tNode n d (k + 1) : ℕ) : ℝ) := by linarith
  exact_mod_cast h

/-! ## The value at `n`: the cosh formula (`lem:aformula`) -/

lemma Tch_eval_n_eq_cosh (hn1 : (1 : ℝ) < (n : ℝ)) :
    (Tch n d).eval ((n : ℕ) : ℝ)
      = Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))) := by
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hpos
  have hs1 : 1 < Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hcosh : ∀ s : ℝ, 1 < s →
      Real.cosh (Real.log ((s + 1) / (s - 1))) = (s ^ 2 + 1) / (s ^ 2 - 1) := by
    intro s hs
    have h1 : 0 < s - 1 := by linarith
    have h2 : 0 < s + 1 := by linarith
    have hρ : 0 < (s + 1) / (s - 1) := div_pos h2 h1
    rw [Real.cosh_eq, Real.exp_log hρ, Real.exp_neg, Real.exp_log hρ]
    have h3 : s ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  have h4 := hcosh (Real.sqrt n) hs1
  rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))] at h4
  rw [Tch_eval]
  have h2 : 2 * ((n : ℕ) : ℝ) / ((n : ℝ) - 1) - 1 = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
    field_simp
    ring
  rw [h2, ← h4, Polynomial.Chebyshev.T_real_cosh]
  congr 1

/-! ## The main explicit lower bound (`thm:sandwich`, lower half) -/

/-- **The explicit Chebyshev lower bound.**  For `1 ≤ d` and `d² < n − 1`,
every real polynomial of degree at most `d` misses `OR_n` by at least
`2/(1 + λa)` at some point of `{0,…,n}`, where `a = cosh(d·ln((√n+1)/(√n−1)))`
and `λ = (n−1)/(n−1−d²)`. -/
theorem cheb_lower_bound (hd : 1 ≤ d) (hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1)
    (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∃ z ∈ range (n + 1),
      2 / (1 + ((n : ℝ) - 1) / ((n : ℝ) - 1 - (d : ℝ) ^ 2)
            * Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))))
        ≤ |ORu n z - q.eval (z : ℝ)| := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by nlinarith
  have hn2 : (2 : ℝ) < (n : ℝ) := by nlinarith
  have hadj : ∀ k < d, tNode n d k < tNode n d (k + 1) := fun k hk =>
    tNode_adj n d hd hdn hk
  have htn : ∀ k ≤ d, tNode n d k < n := fun k _ =>
    tNode_lt n d k hpos (sNode_nonneg n d hpos k) (sNode_le n d hpos k)
  have hlampos : 0 < ((n : ℝ) - 1) / ((n : ℝ) - 1 - (d : ℝ) ^ 2) :=
    div_pos (by linarith) (by linarith)
  have hlaminv : 1 / (((n : ℝ) - 1) / ((n : ℝ) - 1 - (d : ℝ) ^ 2))
      = 1 - (d : ℝ) ^ 2 / ((n : ℝ) - 1) := by
    rw [one_div_div, sub_div, div_self (ne_of_gt hpos)]
  have halt : ∀ k ≤ d, 1 / (((n : ℝ) - 1) / ((n : ℝ) - 1 - (d : ℝ) ^ 2))
      ≤ (-1 : ℝ) ^ (d - k) * (Tch n d).eval ((tNode n d k : ℕ) : ℝ) := by
    intro k hk
    rw [hlaminv]
    exact markov_at_node n d hd hdn hk
  have hBP := BP_le_lam_mul hadj htn (natDegree_Tch_le n d) hlampos halt
  have hBP0 : 0 ≤ BP n (nodesP d (tNode n d)) := by
    rw [BP]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have hcard : q.natDegree < (nodesP d (tNode n d)).card := by
    rw [card_nodesP hadj]
    omega
  obtain ⟨z, hz, hzb⟩ := dual_certificate_bound (nodesP_lt htn) q hcard
  refine ⟨z, hz, le_trans ?_ hzb⟩
  rw [← Tch_eval_n_eq_cosh n d (by linarith : (1 : ℝ) < (n : ℝ))]
  have h1 : (0 : ℝ) < 1 + BP n (nodesP d (tNode n d)) := by linarith
  have h2 : 1 + BP n (nodesP d (tNode n d))
      ≤ 1 + ((n : ℝ) - 1) / ((n : ℝ) - 1 - (d : ℝ) ^ 2) * (Tch n d).eval ((n : ℕ) : ℝ) := by
    linarith
  have h3 := one_div_le_one_div_of_le h1 h2
  calc 2 / (1 + ((n : ℝ) - 1) / ((n : ℝ) - 1 - (d : ℝ) ^ 2) * (Tch n d).eval ((n : ℕ) : ℝ))
      = 2 * (1 / (1 + ((n : ℝ) - 1) / ((n : ℝ) - 1 - (d : ℝ) ^ 2)
          * (Tch n d).eval ((n : ℕ) : ℝ))) := by ring
    _ ≤ 2 * (1 / (1 + BP n (nodesP d (tNode n d)))) := by linarith
    _ = 2 / (1 + BP n (nodesP d (tNode n d))) := by ring

end

end CommunicationComplexity.ApproxDegree
