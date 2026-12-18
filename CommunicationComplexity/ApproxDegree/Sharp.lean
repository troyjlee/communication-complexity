import CommunicationComplexity.ApproxDegree.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxHeartbeats 800000

/-!
# Sharp constants (`thm:sharp`)

The factor `λ = (n−1)/(n−1−d²)` of `cheb_lower_bound` charges the full Markov
derivative bound at every node, but each rounded node sits within `1/2` of an
*extremum* of `T_d`, where `T_d′` vanishes — so the amplitude loss is second
order.  Two mean-value steps and Mathlib's endpoint bound for `T_d″` (with
`T_d″(1) = d²(d²−1)/3`) give

  `η_k = 1 − (−1)^{d−k}·T_d(t_k) ≤ η* := d²(d²−1)/(3(n−1)²)`,

and feeding `λ := 1/(1−η*)` back into the generic node bound yields
`b ≤ a/(1−η*)`, hence the ratio-tight lower bound
`α_d ≥ (1−η*)·2/(1+a)` (`cheb_lower_bound_sharp`).  This replaces the paper's
arcsin phase analysis (`lem:phase`) with a polynomial second-derivative bound
of the same order, and makes the rounding identity `lem:identity` unnecessary
(interpolation exactness already carries the sign information).

As a corollary, for `2d + 1 ≤ √n` the error is at least `3/4` in the ±1
convention (`cheb_lower_bound_three_quarters`), the analogue of
`cor:constant`.

The *printed* chain — `lem:identity`, `lem:phase` with its exact
`η* = (d²/8)/(G₁² − n/2)`, `thm:sharp`, and `cor:constant`'s `≥ 3/5` over the
full range `d ≤ √(n/2) − 1` — is formalized in `Univariate/SharpPhase.lean`.

Ported from the approximate-degree library `approx-degree-or` (version 0.1.0,
file `ApproxDegOr/Univariate/Sharp.lean`), for the dual witness of `ApproxDegree/CubeReduction.lean`.
Labels such as `thm:sharp` refer to the manuscript accompanying `approx-degree-or`.

**Changes from the source.** The namespace is `CommunicationComplexity.ApproxDegree` (was
`ApproxDegOr`); the option `linter.style.header` is no longer set.  One `simp only` call (in the
recursion for `U`) drops four arguments that the pinned Mathlib reports as unused.  The
statements and the other proofs are unchanged.
-/

namespace CommunicationComplexity.ApproxDegree

open Polynomial Finset Real

noncomputable section

variable (n d : ℕ)

/-- The second-order rounding loss `η* = d²(d²−1)/(3(n−1)²)`. -/
def etaStar : ℝ := (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) / (3 * ((n : ℝ) - 1) ^ 2)

lemma etaStar_nonneg (hd : 1 ≤ d) : 0 ≤ etaStar n d := by
  have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
  exact div_nonneg (mul_nonneg (sq_nonneg _) h2) (by positivity)

/-! ## The second derivative of Chebyshev at the endpoint -/

lemma eval_one_derivative_U : ∀ m : ℕ,
    ((Chebyshev.U ℝ (m : ℤ)).derivative).eval 1
      = (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 3 := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero => simp [Chebyshev.U_zero]
  | one =>
    simp [Chebyshev.U_one]
    norm_num
  | more m ih1 ih2 =>
    have hc2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
    have hc1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [hc2, Chebyshev.U_add_two, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_mul, Polynomial.derivative_ofNat, Polynomial.derivative_X]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, zero_mul, mul_one, zero_add]
    rw [← hc1, ih1, ih2, eval_one_U (m + 1)]
    push_cast
    ring

lemma eval_one_derivative2_T (d : ℕ) (hd : 1 ≤ d) :
    ((Chebyshev.T ℝ (d : ℤ)).derivative.derivative).eval 1
      = (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) / 3 := by
  rw [Chebyshev.T_derivative_eq_U, Polynomial.derivative_mul,
    Polynomial.derivative_intCast, zero_mul, zero_add, Polynomial.eval_mul,
    Polynomial.eval_intCast]
  rw [show ((d : ℤ) - 1) = ((d - 1 : ℕ) : ℤ) from by omega]
  rw [eval_one_derivative_U (d - 1)]
  have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    push_cast [Nat.cast_sub hd]
    ring
  rw [h1]
  push_cast
  ring

lemma abs_deriv2_T_le (d : ℕ) (hd : 1 ≤ d) {y : ℝ} (hy : |y| ≤ 1) :
    |((Chebyshev.T ℝ (d : ℤ)).derivative.derivative).eval y|
      ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) / 3 := by
  have h := Chebyshev.abs_iterate_derivative_T_real_le (d : ℤ) 2 hy
  have h2 : (⇑Polynomial.derivative)^[2] (Chebyshev.T ℝ (d : ℤ))
      = (Chebyshev.T ℝ (d : ℤ)).derivative.derivative := by
    rw [show (2 : ℕ) = Nat.succ 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_one]
  rw [h2] at h
  rw [eval_one_derivative2_T d hd] at h
  exact h

/-! ## The second derivative of the scaled Chebyshev -/

lemma Tch_deriv2_eval (x : ℝ) :
    ((Tch n d).derivative.derivative).eval x
      = (2 / ((n : ℝ) - 1)) ^ 2
        * ((Chebyshev.T ℝ (d : ℤ)).derivative.derivative).eval
            (2 * x / ((n : ℝ) - 1) - 1) := by
  have haff : Polynomial.derivative (affScale n) = Polynomial.C (2 / ((n : ℝ) - 1)) := by
    simp [affScale]
  have h1 : (Tch n d).derivative
      = Polynomial.C (2 / ((n : ℝ) - 1))
        * ((Chebyshev.T ℝ (d : ℤ)).derivative).comp (affScale n) := by
    rw [Tch, Polynomial.derivative_comp, haff]
  rw [h1, Polynomial.derivative_C_mul, Polynomial.derivative_comp, haff,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, affScale_eval]
  ring

lemma abs_Tch_deriv2_le (hd : 1 ≤ d) (hpos : (0 : ℝ) < (n : ℝ) - 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1)) :
    |((Tch n d).derivative.derivative).eval x| ≤ 4 * etaStar n d := by
  obtain ⟨hx0, hx1⟩ := hx
  rw [Tch_deriv2_eval, abs_mul]
  have h2 : |2 * x / ((n : ℝ) - 1) - 1| ≤ 1 := by
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ 2 * x / ((n : ℝ) - 1) := by positivity
      linarith
    · have : 2 * x / ((n : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hpos]
        linarith
      linarith
  have h3 := abs_deriv2_T_le d hd h2
  have h4 : |(2 / ((n : ℝ) - 1)) ^ 2| = (2 / ((n : ℝ) - 1)) ^ 2 :=
    abs_of_pos (by positivity)
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left h3
    (by positivity : (0 : ℝ) ≤ (2 / ((n : ℝ) - 1)) ^ 2)
  calc (2 / ((n : ℝ) - 1)) ^ 2
        * |((Chebyshev.T ℝ (d : ℤ)).derivative.derivative).eval
            (2 * x / ((n : ℝ) - 1) - 1)|
      ≤ (2 / ((n : ℝ) - 1)) ^ 2 * ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) / 3) := h5
    _ = 4 * etaStar n d := by
        rw [etaStar]
        field_simp
        ring

lemma Tch_deriv_dist (hd : 1 ≤ d) (hpos : (0 : ℝ) < (n : ℝ) - 1) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1)) (hy : y ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1)) :
    |((Tch n d).derivative).eval y - ((Tch n d).derivative).eval x|
      ≤ 4 * etaStar n d * |y - x| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ => ((Tch n d).derivative).eval z)
    (f' := fun z : ℝ => ((Tch n d).derivative.derivative).eval z)
    (s := Set.Icc (0 : ℝ) ((n : ℝ) - 1)) (C := 4 * etaStar n d)
    (fun z _ => (((Tch n d).derivative).hasDerivAt z).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact abs_Tch_deriv2_le n d hd hpos hz)
    (convex_Icc _ _) hx hy
  simpa [Real.norm_eq_abs] using hmvt

/-! ## The derivative vanishes at the interior extremal points -/

lemma Tch_deriv_sNode_zero (hd : 1 ≤ d) (hpos : (0 : ℝ) < (n : ℝ) - 1) {k : ℕ}
    (hk0 : 0 < k) (hkd : k < d) :
    ((Tch n d).derivative).eval (sNode n d k) = 0 := by
  have hd0 : ((d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Tch_deriv_eval]
  have h1 : 2 * sNode n d k / ((n : ℝ) - 1) - 1
      = Real.cos (((d - k : ℕ) : ℝ) * π / (d : ℝ)) := by
    rw [Nat.cast_sub (le_of_lt hkd)]
    have h3 : ((d : ℝ) - k) * π / (d : ℝ) = π - (k : ℝ) * π / (d : ℝ) := by
      field_simp
    rw [h3, Real.cos_pi_sub]
    simp only [sNode]
    field_simp
    ring
  rw [h1, Chebyshev.T_derivative_eq_U, Polynomial.eval_mul, Polynomial.eval_intCast]
  have hU := Polynomial.Chebyshev.U_real_cos (((d - k : ℕ) : ℝ) * π / (d : ℝ)) ((d : ℤ) - 1)
  have hcast : (((d : ℤ) - 1 : ℤ) : ℝ) + 1 = (d : ℝ) := by push_cast; ring
  rw [hcast] at hU
  have hsin : Real.sin ((d : ℝ) * (((d - k : ℕ) : ℝ) * π / (d : ℝ))) = 0 := by
    have h4 : (d : ℝ) * (((d - k : ℕ) : ℝ) * π / (d : ℝ)) = ((d - k : ℕ) : ℝ) * π := by
      field_simp
    rw [h4]
    exact Real.sin_nat_mul_pi (d - k)
  have hθ0 : 0 < ((d - k : ℕ) : ℝ) * π / (d : ℝ) := by
    have h5 : (0 : ℝ) < ((d - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - k)
    have h6 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hθπ : ((d - k : ℕ) : ℝ) * π / (d : ℝ) < π := by
    have h6 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h8 : ((d - k : ℕ) : ℝ) / (d : ℝ) < 1 := by
      rw [div_lt_one h6]
      exact_mod_cast (by omega : d - k < d)
    calc ((d - k : ℕ) : ℝ) * π / (d : ℝ) = ((d - k : ℕ) : ℝ) / (d : ℝ) * π := by ring
      _ < 1 * π := by nlinarith [Real.pi_pos]
      _ = π := one_mul π
  have hsinθ : 0 < Real.sin (((d - k : ℕ) : ℝ) * π / (d : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hUz : (Chebyshev.U ℝ ((d : ℤ) - 1)).eval
      (Real.cos (((d - k : ℕ) : ℝ) * π / (d : ℝ))) = 0 := by
    have h7 : (Chebyshev.U ℝ ((d : ℤ) - 1)).eval
        (Real.cos (((d - k : ℕ) : ℝ) * π / (d : ℝ)))
          * Real.sin (((d - k : ℕ) : ℝ) * π / (d : ℝ)) = 0 := by
      rw [hU, hsin]
    rcases mul_eq_zero.mp h7 with h | h
    · exact h
    · exact absurd h (ne_of_gt hsinθ)
  rw [hUz, mul_zero, mul_zero]

/-! ## Exact endpoints -/

lemma sNode_zero : sNode n d 0 = 0 := by
  simp [sNode]

lemma tNode_zero : tNode n d 0 = 0 := by
  rw [tNode, sNode_zero]
  simp

lemma sNode_last (hd : 1 ≤ d) : sNode n d d = (n : ℝ) - 1 := by
  simp only [sNode]
  have hd0 : ((d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (d : ℝ) * π / (d : ℝ) = π from by field_simp, Real.cos_pi]
  ring

lemma tNode_last (hd : 1 ≤ d) (hn : 1 ≤ n) : tNode n d d = n - 1 := by
  rw [tNode, sNode_last n d hd,
    show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) from by push_cast [Nat.cast_sub hn]; ring,
    round_natCast]
  exact Int.toNat_natCast _

/-! ## The second-order Markov estimate at the rounded nodes -/

lemma markov_at_node_sharp (hd : 1 ≤ d) (hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1) {k : ℕ}
    (hk : k ≤ d) :
    1 - etaStar n d ≤ (-1 : ℝ) ^ (d - k) * (Tch n d).eval ((tNode n d k : ℕ) : ℝ) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by nlinarith
  have hη0 := etaStar_nonneg n d hd
  have hn1 : 1 ≤ n := by
    have h : (1 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast le_of_lt h
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- k = 0 : the node is exact
    have ht0 : ((tNode n d 0 : ℕ) : ℝ) = sNode n d 0 := by
      rw [tNode_zero, sNode_zero]
      simp
    rw [ht0, Tch_eval_sNode n d hd hpos (Nat.zero_le d)]
    have hsq : (-1 : ℝ) ^ (d - 0) * (-1 : ℝ) ^ (d - 0) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨d - 0, by ring⟩
    linarith [hsq]
  by_cases hkd : k = d
  · -- k = d : the node is exact
    subst hkd
    have htd : ((tNode n k k : ℕ) : ℝ) = sNode n k k := by
      rw [tNode_last n k hd hn1, sNode_last n k hd]
      push_cast [Nat.cast_sub hn1]
      ring
    rw [htd, Tch_eval_sNode n k hd hpos (le_refl k)]
    simp only [Nat.sub_self, pow_zero, one_mul]
    linarith
  · -- interior node: second-order estimate
    have hkd' : k < d := lt_of_le_of_ne hk hkd
    have hs0 := sNode_nonneg n d hpos k
    have hs1 := sNode_le n d hpos k
    have hsIcc : sNode n d k ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1) := ⟨hs0, hs1⟩
    have hdist := tNode_dist n d k hs0
    have htlt : tNode n d k < n := tNode_lt n d k hpos hs0 hs1
    have htIcc : ((tNode n d k : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1) := by
      constructor
      · positivity
      · have h3 : tNode n d k ≤ n - 1 := by omega
        calc ((tNode n d k : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h3
          _ = (n : ℝ) - 1 := by push_cast [Nat.cast_sub hn1]; ring
    have hderiv0 := Tch_deriv_sNode_zero n d hd hpos hk0 hkd'
    set t' : ℝ := ((tNode n d k : ℕ) : ℝ) with ht'
    set s' : ℝ := sNode n d k with hs'
    have hminmax : Set.Icc (min t' s') (max t' s') ⊆ Set.Icc (0 : ℝ) ((n : ℝ) - 1) :=
      Set.Icc_subset_Icc (le_min htIcc.1 hsIcc.1) (max_le htIcc.2 hsIcc.2)
    have h4η : (0 : ℝ) ≤ 4 * etaStar n d := by linarith
    have hbound2 : |(Tch n d).eval t' - (Tch n d).eval s'|
        ≤ 4 * etaStar n d * |t' - s'| * |t' - s'| := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z : ℝ => (Tch n d).eval z)
        (f' := fun z : ℝ => ((Tch n d).derivative).eval z)
        (s := Set.Icc (min t' s') (max t' s'))
        (C := 4 * etaStar n d * |t' - s'|)
        (fun z _ => ((Tch n d).hasDerivAt z).hasDerivWithinAt)
        (fun z hz => by
          rw [Real.norm_eq_abs]
          have h5 : |((Tch n d).derivative).eval z - ((Tch n d).derivative).eval s'|
              ≤ 4 * etaStar n d * |z - s'| :=
            Tch_deriv_dist n d hd hpos hsIcc (hminmax hz)
          rw [hderiv0, sub_zero] at h5
          have hms : max t' s' - min t' s' = |s' - t'| := max_sub_min_eq_abs t' s'
          have habs' : |s' - t'| = |t' - s'| := abs_sub_comm s' t'
          have h6 : |z - s'| ≤ |t' - s'| := by
            obtain ⟨hz1, hz2⟩ := hz
            rw [abs_le]
            constructor
            · have := le_max_right t' s'
              linarith
            · have := min_le_right t' s'
              linarith
          calc |((Tch n d).derivative).eval z| ≤ 4 * etaStar n d * |z - s'| := h5
            _ ≤ 4 * etaStar n d * |t' - s'| := mul_le_mul_of_nonneg_left h6 h4η)
        (convex_Icc _ _)
        (Set.mem_Icc.mpr ⟨min_le_right t' s', le_max_right t' s'⟩)
        (Set.mem_Icc.mpr ⟨min_le_left t' s', le_max_left t' s'⟩)
      simpa [Real.norm_eq_abs] using hmvt
    have hval := Tch_eval_sNode n d hd hpos (le_of_lt hkd')
    have hb : |(Tch n d).eval t' - (-1 : ℝ) ^ (d - k)| ≤ etaStar n d := by
      rw [← hval]
      calc |(Tch n d).eval t' - (Tch n d).eval s'|
          ≤ 4 * etaStar n d * |t' - s'| * |t' - s'| := hbound2
        _ ≤ 4 * etaStar n d * (1 / 2) * (1 / 2) := by
            have h9 : (0 : ℝ) ≤ |t' - s'| := abs_nonneg _
            have h10 : 4 * etaStar n d * |t' - s'| ≤ 4 * etaStar n d * (1 / 2) :=
              mul_le_mul_of_nonneg_left hdist h4η
            have h11 : (0 : ℝ) ≤ 4 * etaStar n d * (1 / 2) := by linarith
            exact mul_le_mul h10 hdist h9 h11
        _ = etaStar n d := by ring
    have hσsq : (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ (d - k) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨d - k, by ring⟩
    have hσabs : |(-1 : ℝ) ^ (d - k)| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have h6' : |(-1 : ℝ) ^ (d - k) * ((Tch n d).eval t' - (-1 : ℝ) ^ (d - k))|
        ≤ etaStar n d := by
      rw [abs_mul, hσabs, one_mul]
      exact hb
    have h7' : -(etaStar n d)
        ≤ (-1 : ℝ) ^ (d - k) * ((Tch n d).eval t' - (-1 : ℝ) ^ (d - k)) := by
      have := neg_abs_le ((-1 : ℝ) ^ (d - k) * ((Tch n d).eval t' - (-1 : ℝ) ^ (d - k)))
      linarith
    have h8' : (-1 : ℝ) ^ (d - k) * (Tch n d).eval t'
        = (-1 : ℝ) ^ (d - k) * ((Tch n d).eval t' - (-1 : ℝ) ^ (d - k)) + 1 := by
      rw [mul_sub, hσsq]
      ring
    linarith

/-! ## The sharp lower bound (`thm:sharp`) -/

lemma log_rho_le' {n : ℕ} (hs : 1 < Real.sqrt n) :
    Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)) ≤ 2 / (Real.sqrt n - 1) := by
  have hsm : (0 : ℝ) < Real.sqrt n - 1 := by linarith
  have hρpos : (0 : ℝ) < (Real.sqrt n + 1) / (Real.sqrt n - 1) := by positivity
  have h1 := Real.log_le_sub_one_of_pos hρpos
  have h2 : (Real.sqrt n + 1) / (Real.sqrt n - 1) - 1 = 2 / (Real.sqrt n - 1) := by
    field_simp
    ring
  linarith

/-- **`thm:sharp`**: the ratio-tight lower bound
`α_d ≥ (1−η*)·2/(1+a)`, `η* = d²(d²−1)/(3(n−1)²)`. -/
theorem cheb_lower_bound_sharp (hd : 1 ≤ d) (hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1)
    (hη : etaStar n d < 1) (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∃ z ∈ range (n + 1),
      (1 - etaStar n d)
          * (2 / (1 + Real.cosh ((d : ℝ)
              * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))))
        ≤ |ORu n z - q.eval (z : ℝ)| := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by nlinarith
  have hη0 := etaStar_nonneg n d hd
  have hadj : ∀ k < d, tNode n d k < tNode n d (k + 1) := fun k hk =>
    tNode_adj n d hd hdn hk
  have htn : ∀ k ≤ d, tNode n d k < n := fun k _ =>
    tNode_lt n d k hpos (sNode_nonneg n d hpos k) (sNode_le n d hpos k)
  have h1η : (0 : ℝ) < 1 - etaStar n d := by linarith
  have hlampos : (0 : ℝ) < 1 / (1 - etaStar n d) := by positivity
  have halt : ∀ k ≤ d, 1 / (1 / (1 - etaStar n d))
      ≤ (-1 : ℝ) ^ (d - k) * (Tch n d).eval ((tNode n d k : ℕ) : ℝ) := by
    intro k hk
    rw [one_div_one_div]
    exact markov_at_node_sharp n d hd hdn hk
  have hBP := BP_le_lam_mul hadj htn (natDegree_Tch_le n d) hlampos halt
  have hPn : ∀ p ∈ nodesP d (tNode n d), p < n := nodesP_lt htn
  have hcard : q.natDegree < (nodesP d (tNode n d)).card := by
    rw [card_nodesP hadj]
    omega
  obtain ⟨z, hz, hzb⟩ := dual_certificate_bound hPn q hcard
  refine ⟨z, hz, le_trans ?_ hzb⟩
  rw [← Tch_eval_n_eq_cosh n d (by linarith)]
  have ha1 : (1 : ℝ) ≤ (Tch n d).eval ((n : ℕ) : ℝ) := by
    rw [Tch_eval_n_eq_cosh n d (by linarith)]
    exact Real.one_le_cosh _
  have hBP0 : 0 ≤ BP n (nodesP d (tNode n d)) := by
    rw [BP]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have h2 : (1 - etaStar n d) * BP n (nodesP d (tNode n d))
      ≤ (Tch n d).eval ((n : ℕ) : ℝ) := by
    have h3 := mul_le_mul_of_nonneg_left hBP (le_of_lt h1η)
    calc (1 - etaStar n d) * BP n (nodesP d (tNode n d))
        ≤ (1 - etaStar n d) * (1 / (1 - etaStar n d) * (Tch n d).eval ((n : ℕ) : ℝ)) := h3
      _ = (Tch n d).eval ((n : ℕ) : ℝ) := by
          field_simp
  have h3 : (0 : ℝ) < 1 + BP n (nodesP d (tNode n d)) := by linarith
  have h4 : (0 : ℝ) < 1 + (Tch n d).eval ((n : ℕ) : ℝ) := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ h4 h3]
  nlinarith [h2, hη0, hBP0]

/-- The `cor:constant` analogue: for `2d + 1 ≤ √n`, every polynomial of degree
at most `d` has (±1-convention) error at least `3/4` somewhere on `{0,…,n}`. -/
theorem cheb_lower_bound_three_quarters (hd : 1 ≤ d)
    (h2d : 2 * (d : ℝ) + 1 ≤ Real.sqrt n) (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∃ z ∈ range (n + 1), (3 : ℝ) / 4 ≤ |ORu n z - q.eval (z : ℝ)| := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs3 : (3 : ℝ) ≤ Real.sqrt n := by linarith
  have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hn9 : (9 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hd2 : (d : ℝ) ^ 2 ≤ ((n : ℝ) - 1) / 4 := by
    have h1 : (d : ℝ) ≤ (Real.sqrt n - 1) / 2 := by linarith
    nlinarith
  have hdn : (d : ℝ) ^ 2 < (n : ℝ) - 1 := by nlinarith
  have hη : etaStar n d ≤ 1 / 48 := by
    rw [etaStar, div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith [mul_self_le_mul_self (sq_nonneg (d : ℝ)) hd2]
  obtain ⟨z, hz, hzb⟩ := cheb_lower_bound_sharp n d hd hdn (by linarith) q hq
  refine ⟨z, hz, le_trans ?_ hzb⟩
  have hs1 : 1 < Real.sqrt n := by linarith
  have hsm : (0 : ℝ) < Real.sqrt n - 1 := by linarith
  have hL0 : 0 ≤ Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hsm]
    linarith
  have hdL : (d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)) ≤ 1 := by
    have h1 := log_rho_le' hs1
    have h2 : (d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))
        ≤ (d : ℝ) * (2 / (Real.sqrt n - 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (d : ℝ) * (2 / (Real.sqrt n - 1)) ≤ 1 := by
      rw [show (d : ℝ) * (2 / (Real.sqrt n - 1)) = 2 * (d : ℝ) / (Real.sqrt n - 1) from
        by ring, div_le_one hsm]
      linarith
    linarith
  have hcosh1 : Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))
      ≤ Real.cosh 1 := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg (by linarith) hL0), abs_one]
    exact hdL
  have hcoshval : Real.cosh 1 ≤ 1.6091409143 := by
    rw [Real.cosh_eq]
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      have h4 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      rw [inv_eq_one_div, div_le_div_iff₀ h4 (by norm_num)]
      linarith
    linarith
  have hη' : (1 : ℝ) - 1 / 48 ≤ 1 - etaStar n d := by linarith
  have hc0 : (0 : ℝ)
      < 1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))) := by
    linarith [Real.cosh_pos ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))]
  have h5 : 2 / (1 + 1.6091409143)
      ≤ 2 / (1 + Real.cosh ((d : ℝ)
          * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))) := by
    have h6 : 1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))
        ≤ 1 + 1.6091409143 := by linarith
    have h7 := one_div_le_one_div_of_le hc0 h6
    calc (2 : ℝ) / (1 + 1.6091409143) = 2 * (1 / (1 + 1.6091409143)) := by ring
      _ ≤ 2 * (1 / (1 + Real.cosh ((d : ℝ)
          * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))))) := by linarith
      _ = 2 / (1 + Real.cosh ((d : ℝ)
          * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))) := by ring
  calc (3 : ℝ) / 4 ≤ (1 - 1 / 48) * (2 / (1 + 1.6091409143)) := by norm_num
    _ ≤ (1 - etaStar n d)
        * (2 / (1 + Real.cosh ((d : ℝ)
            * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))))) :=
      mul_le_mul hη' h5 (by positivity) (by linarith)

end

end CommunicationComplexity.ApproxDegree
