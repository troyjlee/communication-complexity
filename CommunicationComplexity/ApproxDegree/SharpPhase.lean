import CommunicationComplexity.ApproxDegree.Sharp
import CommunicationComplexity.ApproxDegree.Upper

/-!
# The exact sharp chain (`lem:identity`, `lem:phase`, `thm:sharp`, `cor:constant`)

This file formalizes the printed sharp-bound chain of [Lee], replacing the
second-derivative loss of `Sharp.lean` by the paper's phase analysis with its
exact constant:

* `rounding_identity` (`lem:identity`): for any integer nodes,
  `B_P = a + ∑ η_k·|L_k(n)|` with `η_k = 1 − (−1)^{d−k}·T̃_d(t_k) ∈ [0,2]`;
  hence `B_P ≥ a` (`BP_ge_Tch`) and `b ≥ a` (`b_ge_a`).
* `etaK_le_etaPhase` (`lem:phase`): for the rounded Chebyshev nodes,
  `η_k ≤ (d²δ_k²/2)/(G_k² − n/2) ≤ η* := (d²/8)/(G₁² − n/2)` with
  `G_k = (n−1)/2·sin(kπ/d)`, and `η* ≤ d⁴/(2(n−1)(3n−4)) ≤ 1/23` once
  `d² ≤ (n−1)/2` and `n ≥ 9`.  The proof is calculus-free: instead of the
  mean value theorem for `φ(z) = 2·arcsin √(z/(n−1))`, the exact difference
  formula `x(β) − x(α) = (n−1)·sin((α+β)/2)·sin((β−α)/2)` identifies
  `δ_k = (n−1)·sin(mid)·sin(Δ_k/2)` exactly, `|sin(dΔ/2)| ≤ d·|sin(Δ/2)|`
  by induction, and `((n−1)/2·sin(mid))² = z*(n−1−z*)` for an intermediate
  point `z*` within `1/2` of `s_k`.
* `BP_sub_one_le_phase` (`thm:sharp`, first display): `(1 − η*)(b − 1) ≤ a − 1`.
  The last node is `n − 1`, so `η_d = 0` and `L_d(n) ≥ 1`; the other basis
  values therefore sum to at most `b − 1`.
* `cheb_lower_bound_phase` (`thm:sharp`, second display):
  `α_d ≥ 2(1 − η*)/(1 + a − 2η*)` on the full range `d ≥ 2`, `d² < n − 1`,
  `G₁² > n/2`, `η* < 1`, and `cheb_lower_bound_one` for `d = 1`.
* `cheb_lower_bound_tail` (`thm:sharp`, last claim):
  `α_d ≥ (1 − d⁶/(4n³))·2/(1+a)` for `1 ≤ d`, `d² ≤ (n−1)/2`.
* `cheb_lower_bound_constant` (`cor:constant`): for `n ≥ 8` and every
  `d ≤ √(n/2) − 1`, the ±1-convention error is at least
  `44/(21 + 23·cosh √2)`, which exceeds `61/100` (`sharp_constant_gt`).

Ported from the approximate-degree library `approx-degree-or` (version 0.1.0,
file `ApproxDegOr/Univariate/SharpPhase.lean`), for the dual witness of `ApproxDegree/CubeReduction.lean`.
Labels such as `thm:sharp` refer to the manuscript accompanying `approx-degree-or`.

**Changes from the source.** The namespace is `CommunicationComplexity.ApproxDegree` (was
`ApproxDegOr`); the option `linter.style.header` is no longer set.  Mechanical updates for the pinned Mathlib: in
`one_le_abs_nodeL_last`, `Finset.prod_le_prod` is now `Finset.prod_le_prod₀`, and in
`cheb_lower_bound_constant` the deprecated `if_true`/`if_neg` are `ite_true`/`ite_eq_right`.
The statements and the other proofs are unchanged.
-/

namespace CommunicationComplexity.ApproxDegree

open Polynomial Finset Real

noncomputable section

variable (n d : ℕ)

/-- The rounding penalty `η_k = 1 − (−1)^{d−k}·T̃_d(t_k)` of a node family. -/
def etaK (t : ℕ → ℕ) (k : ℕ) : ℝ :=
  1 - (-1 : ℝ) ^ (d - k) * (Tch n d).eval ((t k : ℝ))

/-- `G_k = (n−1)/2·sin(kπ/d)`, the geometric mean `√(s_k(n−1−s_k))`. -/
def Gk (k : ℕ) : ℝ := ((n : ℝ) - 1) / 2 * Real.sin ((k : ℝ) * π / (d : ℝ))

/-- The paper's phase constant `η* = (d²/8)/(G₁² − n/2)`. -/
def etaPhase : ℝ := ((d : ℝ) ^ 2 / 8) / (Gk n d 1 ^ 2 - (n : ℝ) / 2)

/-! ## `|T̃_d| ≤ 1` on the interval, and `η_k ≥ 0` -/

lemma etaK_nonneg (hn : (1 : ℝ) < (n : ℝ)) {t : ℕ → ℕ} {k : ℕ} (htk : t k < n) :
    0 ≤ etaK n d t k := by
  have htk' : ((t k : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have h1 : ((t k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast htk
    linarith
  have habs := abs_Tch_le_one n d (by linarith) ⟨Nat.cast_nonneg (t k), htk'⟩
  have h2 : (-1 : ℝ) ^ (d - k) * (Tch n d).eval ((t k : ℝ)) ≤ 1 := by
    calc (-1 : ℝ) ^ (d - k) * (Tch n d).eval ((t k : ℝ))
        ≤ |(-1 : ℝ) ^ (d - k) * (Tch n d).eval ((t k : ℝ))| := le_abs_self _
      _ = |(Tch n d).eval ((t k : ℝ))| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ 1 := habs
  rw [etaK]
  linarith

/-! ## The rounding identity (`lem:identity`) -/

/-- **`lem:identity`**: for any strictly increasing integer nodes below `n`,
`B_P = T̃_d(n) + ∑_k η_k·|L_k(n)|`. -/
theorem rounding_identity {t : ℕ → ℕ} (hadj : ∀ k < d, t k < t (k + 1))
    (htn : ∀ k ≤ d, t k < n) :
    BP n (nodesP d t)
      = (Tch n d).eval ((n : ℕ) : ℝ)
        + ∑ k ∈ range (d + 1), etaK n d t k * |nodeL n d t k| := by
  rw [BP_eq_sum_abs_nodeL hadj, eval_n_eq_interpolation hadj (natDegree_Tch_le n d),
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d := by have := mem_range.mp hk; omega
  have habs := abs_nodeL hadj htn hk'
  have hsq : (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ (d - k) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨d - k, by ring⟩
  rw [etaK, habs]
  linear_combination ((Tch n d).eval ((t k : ℝ)) * nodeL n d t k) * hsq

/-- **`B_P ≥ a` for every integer node set** (`lem:identity`, second clause):
the certificate mass of any node family dominates the exact Chebyshev value. -/
theorem BP_ge_Tch {t : ℕ → ℕ} (hadj : ∀ k < d, t k < t (k + 1))
    (htn : ∀ k ≤ d, t k < n) (hn : (1 : ℝ) < (n : ℝ)) :
    (Tch n d).eval ((n : ℕ) : ℝ) ≤ BP n (nodesP d t) := by
  rw [rounding_identity n d hadj htn]
  have h1 : 0 ≤ ∑ k ∈ range (d + 1), etaK n d t k * |nodeL n d t k| :=
    sum_nonneg fun k hk =>
      mul_nonneg (etaK_nonneg n d hn (htn k (by have := mem_range.mp hk; omega)))
        (abs_nonneg _)
  linarith

/-- **`b ≥ a`** (`lem:identity` at the rounded nodes). -/
theorem b_ge_a (hd : 1 ≤ d) (hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1) :
    (Tch n d).eval ((n : ℕ) : ℝ) ≤ BP n (nodesP d (tNode n d)) := by
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  exact BP_ge_Tch n d (fun k hk => tNode_adj n d hd hdn hk)
    (fun k _ => tNode_lt n d k hpos (sNode_nonneg n d hpos k) (sNode_le n d hpos k))
    (by linarith)

/-! ## `|sin(m·x)| ≤ m·|sin x|` -/

lemma abs_sin_nat_mul_le (m : ℕ) (x : ℝ) :
    |Real.sin ((m : ℝ) * x)| ≤ (m : ℝ) * |Real.sin x| := by
  induction m with
  | zero => simp
  | succ p ih =>
    have he : ((p + 1 : ℕ) : ℝ) * x = (p : ℝ) * x + x := by push_cast; ring
    rw [he, Real.sin_add]
    calc |Real.sin ((p : ℝ) * x) * Real.cos x + Real.cos ((p : ℝ) * x) * Real.sin x|
        ≤ |Real.sin ((p : ℝ) * x) * Real.cos x|
          + |Real.cos ((p : ℝ) * x) * Real.sin x| := abs_add_le _ _
      _ ≤ |Real.sin ((p : ℝ) * x)| + |Real.sin x| := by
          rw [abs_mul, abs_mul]
          have h1 := Real.abs_cos_le_one x
          have h2 := Real.abs_cos_le_one ((p : ℝ) * x)
          have h3 := abs_nonneg (Real.sin ((p : ℝ) * x))
          have h4 := abs_nonneg (Real.sin x)
          nlinarith
      _ ≤ (p : ℝ) * |Real.sin x| + |Real.sin x| := by linarith [ih]
      _ = ((p + 1 : ℕ) : ℝ) * |Real.sin x| := by push_cast; ring

/-! ## The phase lemma (`lem:phase`), calculus-free -/

set_option maxHeartbeats 1600000 in
-- the phase estimates run long `nlinarith`/`field_simp` certificates
/-- **`lem:phase`, first bound**: at an interior rounded node,
`η_k ≤ (d²δ_k²/2)/(G_k² − n/2)`. -/
theorem etaK_le_phase_of_pos (hd : 2 ≤ d) (hNpos : (0 : ℝ) < (n : ℝ) - 1)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) (hGk : (n : ℝ) / 2 < Gk n d k ^ 2) :
    etaK n d (tNode n d) k
      ≤ ((d : ℝ) ^ 2 * (((tNode n d k : ℕ) : ℝ) - sNode n d k) ^ 2 / 2)
          / (Gk n d k ^ 2 - (n : ℝ) / 2) := by
  have hd1 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd0 : ((d : ℕ) : ℝ) ≠ 0 := ne_of_gt hdpos
  have hncast : (n : ℝ) = ((n : ℝ) - 1) + 1 := by ring
  -- the two angles
  have hθk0 : 0 < (k : ℝ) * π / (d : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have := Real.pi_pos
    positivity
  have hθkπ : (k : ℝ) * π / (d : ℝ) < π := by
    rw [div_lt_iff₀ hdpos]
    have hkd' : (k : ℝ) < (d : ℝ) := by exact_mod_cast hkd
    nlinarith [Real.pi_pos]
  have ht0 : (0 : ℝ) ≤ ((tNode n d k : ℕ) : ℝ) := Nat.cast_nonneg _
  have htN : ((tNode n d k : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have h1 := tNode_lt n d k hNpos (sNode_nonneg n d hNpos k) (sNode_le n d hNpos k)
    have h2 : ((tNode n d k : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  set y : ℝ := Real.sqrt (((tNode n d k : ℕ) : ℝ) / ((n : ℝ) - 1)) with hydef
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy1 : y ≤ 1 := by
    rw [hydef]
    calc Real.sqrt (((tNode n d k : ℕ) : ℝ) / ((n : ℝ) - 1))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by rw [div_le_one hNpos]; exact htN)
      _ = 1 := Real.sqrt_one
  set θt : ℝ := 2 * Real.arcsin y with hθtdef
  have hθt0 : 0 ≤ θt := by
    have := Real.arcsin_nonneg.mpr hy0
    rw [hθtdef]
    linarith
  have hθtπ : θt ≤ π := by
    have := Real.arcsin_le_pi_div_two y
    rw [hθtdef]
    linarith
  -- x-recovery at the two angles
  have hsin_arcsin : Real.sin (Real.arcsin y) = y := Real.sin_arcsin (by linarith) hy1
  have hyy : y ^ 2 = ((tNode n d k : ℕ) : ℝ) / ((n : ℝ) - 1) := by
    rw [hydef]
    exact Real.sq_sqrt (div_nonneg ht0 (le_of_lt hNpos))
  have hxt : ((n : ℝ) - 1) / 2 * (1 - Real.cos θt) = ((tNode n d k : ℕ) : ℝ) := by
    have hcos : Real.cos θt = 1 - 2 * y ^ 2 := by
      rw [hθtdef, Real.cos_two_mul' (Real.arcsin y), hsin_arcsin]
      have := Real.sin_sq_add_cos_sq (Real.arcsin y)
      rw [hsin_arcsin] at this
      linarith
    rw [hcos, hyy]
    have hNne : ((n : ℝ) - 1) ≠ 0 := ne_of_gt hNpos
    field_simp
    ring
  have hxs : ((n : ℝ) - 1) / 2 * (1 - Real.cos ((k : ℝ) * π / (d : ℝ))) = sNode n d k := by
    rw [sNode]
  -- the value at the rounded node in angle form
  have hval : (-1 : ℝ) ^ (d - k) * (Tch n d).eval (((tNode n d k : ℕ) : ℝ))
      = Real.cos ((d : ℝ) * (θt - (k : ℝ) * π / (d : ℝ))) := by
    rw [← hxt, Tch_eval]
    have h1 : 2 * (((n : ℝ) - 1) / 2 * (1 - Real.cos θt)) / ((n : ℝ) - 1) - 1
        = Real.cos (π - θt) := by
      rw [Real.cos_pi_sub]
      field_simp
      ring
    rw [h1, Polynomial.Chebyshev.T_real_cos]
    have h2 : ((d : ℤ) : ℝ) * (π - θt) = (d : ℝ) * π - (d : ℝ) * θt := by
      push_cast
      ring
    rw [h2, show (d : ℝ) * π - (d : ℝ) * θt = ((d : ℤ) : ℝ) * π - (d : ℝ) * θt from by
      push_cast; ring, Real.cos_int_mul_pi_sub]
    have h3 : (d : ℝ) * (θt - (k : ℝ) * π / (d : ℝ)) = (d : ℝ) * θt - (k : ℝ) * π := by
      field_simp
    have h4 : ((-1 : ℝ) ^ (d - k)) * ((-1 : ℝ) ^ (d : ℤ)) = (-1 : ℝ) ^ (k : ℕ) := by
      rw [show ((d : ℤ)) = ((d : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_add,
        show d - k + d = k + 2 * (d - k) from by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one]
    rw [h3, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, add_zero,
      ← mul_assoc, h4]
    ring
  -- η in half-angle form
  have hηform : etaK n d (tNode n d) k
      = 2 * Real.sin ((d : ℝ) * ((θt - (k : ℝ) * π / (d : ℝ)) / 2)) ^ 2 := by
    rw [etaK, hval]
    have h1 : (d : ℝ) * (θt - (k : ℝ) * π / (d : ℝ))
        = 2 * ((d : ℝ) * ((θt - (k : ℝ) * π / (d : ℝ)) / 2)) := by ring
    rw [h1, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq ((d : ℝ) * ((θt - (k : ℝ) * π / (d : ℝ)) / 2))
    linarith
  -- the exact difference formula
  have hδ : ((tNode n d k : ℕ) : ℝ) - sNode n d k
      = ((n : ℝ) - 1) * Real.sin ((θt + (k : ℝ) * π / (d : ℝ)) / 2)
          * Real.sin ((θt - (k : ℝ) * π / (d : ℝ)) / 2) := by
    rw [← hxt, ← hxs]
    have h2 := Real.cos_sub_cos ((k : ℝ) * π / (d : ℝ)) θt
    have h3 : ((k : ℝ) * π / (d : ℝ) - θt) / 2 = -((θt - (k : ℝ) * π / (d : ℝ)) / 2) := by
      ring
    have h4 : ((k : ℝ) * π / (d : ℝ) + θt) / 2 = (θt + (k : ℝ) * π / (d : ℝ)) / 2 := by
      ring
    rw [h3, h4, Real.sin_neg] at h2
    linear_combination (((n : ℝ) - 1) / 2) * h2
  -- the midpoint and its sine
  have hmid0 : 0 < (θt + (k : ℝ) * π / (d : ℝ)) / 2 := by linarith
  have hmidπ : (θt + (k : ℝ) * π / (d : ℝ)) / 2 < π := by linarith
  have hsmid : 0 < Real.sin ((θt + (k : ℝ) * π / (d : ℝ)) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hmid0 hmidπ
  -- the intermediate node z* and its quadratic value
  set z : ℝ := ((n : ℝ) - 1) / 2 * (1 - Real.cos ((θt + (k : ℝ) * π / (d : ℝ)) / 2))
    with hzdef
  have hzz : (((n : ℝ) - 1) / 2 * Real.sin ((θt + (k : ℝ) * π / (d : ℝ)) / 2)) ^ 2
      = z * (((n : ℝ) - 1) - z) := by
    rw [hzdef]
    linear_combination (((n : ℝ) - 1) ^ 2 / 4)
      * Real.sin_sq_add_cos_sq ((θt + (k : ℝ) * π / (d : ℝ)) / 2)
  have hGkid : Gk n d k ^ 2 = sNode n d k * (((n : ℝ) - 1) - sNode n d k) := by
    rw [Gk, sNode]
    linear_combination (((n : ℝ) - 1) ^ 2 / 4)
      * Real.sin_sq_add_cos_sq ((k : ℝ) * π / (d : ℝ))
  -- z* lies within 1/2 of s_k
  have habs_ts := tNode_dist n d k (sNode_nonneg n d hNpos k)
  have e1 : z - sNode n d k
      = ((n : ℝ) - 1) / 2 * (Real.cos ((k : ℝ) * π / (d : ℝ))
          - Real.cos ((θt + (k : ℝ) * π / (d : ℝ)) / 2)) := by
    rw [hzdef, ← hxs]
    ring
  have e2 : ((tNode n d k : ℕ) : ℝ) - z
      = ((n : ℝ) - 1) / 2 * (Real.cos ((θt + (k : ℝ) * π / (d : ℝ)) / 2)
          - Real.cos θt) := by
    rw [hzdef, ← hxt]
    ring
  have hz : |z - sNode n d k| ≤ 1 / 2 := by
    have hts1 := (abs_le.mp habs_ts).1
    have hts2 := (abs_le.mp habs_ts).2
    rcases le_total ((k : ℝ) * π / (d : ℝ)) θt with hor | hor
    · -- θk ≤ mid ≤ θt: s ≤ z ≤ t
      have hc1 : Real.cos ((θt + (k : ℝ) * π / (d : ℝ)) / 2)
          ≤ Real.cos ((k : ℝ) * π / (d : ℝ)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hθk0) (le_of_lt hmidπ)
          (by linarith)
      have hc2 : Real.cos θt ≤ Real.cos ((θt + (k : ℝ) * π / (d : ℝ)) / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hmid0.le hθtπ (by linarith)
      have h5 : 0 ≤ z - sNode n d k := by
        rw [e1]
        exact mul_nonneg (by linarith) (by linarith)
      have h6 : 0 ≤ ((tNode n d k : ℕ) : ℝ) - z := by
        rw [e2]
        exact mul_nonneg (by linarith) (by linarith)
      rw [abs_le]
      constructor <;> linarith
    · -- θt ≤ mid ≤ θk: t ≤ z ≤ s
      have hc1 : Real.cos ((k : ℝ) * π / (d : ℝ))
          ≤ Real.cos ((θt + (k : ℝ) * π / (d : ℝ)) / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hmid0.le (le_of_lt hθkπ) (by linarith)
      have hc2 : Real.cos ((θt + (k : ℝ) * π / (d : ℝ)) / 2) ≤ Real.cos θt :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθt0 (le_of_lt hmidπ) (by linarith)
      have h5 : z - sNode n d k ≤ 0 := by
        rw [e1]
        exact mul_nonpos_iff.mpr (Or.inl ⟨by linarith, by linarith⟩)
      have h6 : ((tNode n d k : ℕ) : ℝ) - z ≤ 0 := by
        rw [e2]
        exact mul_nonpos_iff.mpr (Or.inl ⟨by linarith, by linarith⟩)
      rw [abs_le]
      constructor <;> linarith
  -- the denominator estimate `z(N−z) ≥ G_k² − n/2`
  have hs0 := sNode_nonneg n d hNpos k
  have hsN := sNode_le n d hNpos k
  have hden : Gk n d k ^ 2 - (n : ℝ) / 2 ≤ z * (((n : ℝ) - 1) - z) := by
    have hu1 := (abs_le.mp hz).1
    have hu2 := (abs_le.mp hz).2
    have e3 : z * (((n : ℝ) - 1) - z) - sNode n d k * (((n : ℝ) - 1) - sNode n d k)
        = (z - sNode n d k) * ((((n : ℝ) - 1) - z) - sNode n d k) := by ring
    have h4 : (((n : ℝ) - 1) - z) - sNode n d k ≤ ((n : ℝ) - 1) + 1 / 2 := by linarith
    have h5 : -(((n : ℝ) - 1) + 1 / 2) ≤ (((n : ℝ) - 1) - z) - sNode n d k := by linarith
    rcases le_total 0 (z - sNode n d k) with hu0 | hu0
    · have hA := mul_le_mul_of_nonneg_left h5 hu0
      have hB := mul_le_mul_of_nonneg_right hu2 (by linarith : (0 : ℝ) ≤ ((n : ℝ) - 1) + 1 / 2)
      linarith [hGkid, e3, hA, hB]
    · have hA := mul_le_mul_of_nonpos_left h4 hu0
      have hB := mul_le_mul_of_nonneg_right (by linarith : -(1/2 : ℝ) ≤ -(z - sNode n d k))
        (by linarith : (0 : ℝ) ≤ ((n : ℝ) - 1) + 1 / 2)
      nlinarith [hGkid, e3, hA, hB]
  -- the numerator estimate `η·z(N−z) ≤ d²δ²/2`
  have hs2 : Real.sin ((d : ℝ) * ((θt - (k : ℝ) * π / (d : ℝ)) / 2)) ^ 2
      ≤ (d : ℝ) ^ 2 * Real.sin ((θt - (k : ℝ) * π / (d : ℝ)) / 2) ^ 2 := by
    have h1 := abs_sin_nat_mul_le d ((θt - (k : ℝ) * π / (d : ℝ)) / 2)
    have h2 := abs_nonneg (Real.sin ((d : ℝ) * ((θt - (k : ℝ) * π / (d : ℝ)) / 2)))
    have h3 := abs_nonneg (Real.sin ((θt - (k : ℝ) * π / (d : ℝ)) / 2))
    nlinarith [sq_abs (Real.sin ((d : ℝ) * ((θt - (k : ℝ) * π / (d : ℝ)) / 2))),
      sq_abs (Real.sin ((θt - (k : ℝ) * π / (d : ℝ)) / 2))]
  have hnum : etaK n d (tNode n d) k * (z * (((n : ℝ) - 1) - z))
      ≤ (d : ℝ) ^ 2 * (((tNode n d k : ℕ) : ℝ) - sNode n d k) ^ 2 / 2 := by
    calc etaK n d (tNode n d) k * (z * (((n : ℝ) - 1) - z))
        = 2 * Real.sin ((d : ℝ) * ((θt - (k : ℝ) * π / (d : ℝ)) / 2)) ^ 2
            * (((n : ℝ) - 1) / 2
                * Real.sin ((θt + (k : ℝ) * π / (d : ℝ)) / 2)) ^ 2 := by
          rw [hηform, ← hzz]
      _ ≤ 2 * ((d : ℝ) ^ 2 * Real.sin ((θt - (k : ℝ) * π / (d : ℝ)) / 2) ^ 2)
            * (((n : ℝ) - 1) / 2
                * Real.sin ((θt + (k : ℝ) * π / (d : ℝ)) / 2)) ^ 2 := by
          exact mul_le_mul_of_nonneg_right (by linarith [hs2]) (sq_nonneg _)
      _ = (d : ℝ) ^ 2 * (((tNode n d k : ℕ) : ℝ) - sNode n d k) ^ 2 / 2 := by
          rw [hδ]
          ring
  -- conclude by division
  have hdenpos : (0 : ℝ) < Gk n d k ^ 2 - (n : ℝ) / 2 := by linarith [hGk]
  rw [le_div_iff₀ hdenpos]
  have hη0 : 0 ≤ etaK n d (tNode n d) k := by
    refine etaK_nonneg n d (by linarith) ?_
    exact tNode_lt n d k hNpos (sNode_nonneg n d hNpos k) (sNode_le n d hNpos k)
  have h7 : etaK n d (tNode n d) k * (Gk n d k ^ 2 - (n : ℝ) / 2)
      ≤ etaK n d (tNode n d) k * (z * (((n : ℝ) - 1) - z)) :=
    mul_le_mul_of_nonneg_left hden hη0
  linarith

/-- The phase estimate in the degree range of the finite bounds. -/
theorem etaK_le_phase (hd : 2 ≤ d) (hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) (hGk : (n : ℝ) / 2 < Gk n d k ^ 2) :
    etaK n d (tNode n d) k
      ≤ ((d : ℝ) ^ 2 * (((tNode n d k : ℕ) : ℝ) - sNode n d k) ^ 2 / 2)
          / (Gk n d k ^ 2 - (n : ℝ) / 2) := by
  exact etaK_le_phase_of_pos n d hd (by nlinarith [sq_nonneg (d : ℝ)]) hk0 hkd hGk

/-- `G₁ ≤ G_k` for interior `k` (`sin` is smallest at the ends). -/
lemma Gk_one_le (hd : 2 ≤ d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d) (hn : (1 : ℝ) ≤ (n : ℝ)) :
    Gk n d 1 ≤ Gk n d k := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hβ0 : 0 < π / (d : ℝ) := by positivity
  have hβ2 : π / (d : ℝ) ≤ π / 2 := by
    rw [div_le_div_iff₀ hdpos (by norm_num)]
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [Real.pi_pos]
  have h1 : π / (d : ℝ) ≤ (k : ℝ) * π / (d : ℝ) := by
    rw [div_le_div_iff₀ hdpos hdpos]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have h5 : 0 ≤ ((k : ℝ) - 1) * π * (d : ℝ) :=
      mul_nonneg (mul_nonneg (by linarith) (le_of_lt Real.pi_pos)) (le_of_lt hdpos)
    nlinarith [h5]
  have h2 : (k : ℝ) * π / (d : ℝ) ≤ π - π / (d : ℝ) := by
    have hkd' : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hkd
    rw [div_le_iff₀ hdpos]
    have hpd : (π - π / (d : ℝ)) * (d : ℝ) = π * (d : ℝ) - π := by
      field_simp
    rw [hpd]
    nlinarith [Real.pi_pos]
  have hsin := sin_ge_sin_of_between hβ0 hβ2 h1 h2
  rw [Gk, Gk]
  have h4 : ((1 : ℕ) : ℝ) * π / (d : ℝ) = π / (d : ℝ) := by
    rw [Nat.cast_one, one_mul]
  rw [h4]
  have hN2 : (0 : ℝ) ≤ ((n : ℝ) - 1) / 2 := by linarith
  exact mul_le_mul_of_nonneg_left hsin hN2

set_option maxHeartbeats 1600000 in
-- the phase estimates run long `nlinarith`/`field_simp` certificates
/-- **`lem:phase`**: at every interior rounded node, `η_k ≤ η*`. -/
theorem etaK_le_etaPhase (hd : 2 ≤ d) (hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1)
    (hG : (n : ℝ) / 2 < Gk n d 1 ^ 2) {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    etaK n d (tNode n d) k ≤ etaPhase n d := by
  have hd1 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hNpos : (0 : ℝ) < (n : ℝ) - 1 := by nlinarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hG1nn : 0 ≤ Gk n d 1 := by
    rw [Gk]
    have hβ0 : (0:ℝ) ≤ ((1:ℕ):ℝ) * π / (d : ℝ) := by positivity
    have hβπ : ((1:ℕ):ℝ) * π / (d : ℝ) ≤ π := by
      rw [Nat.cast_one, one_mul, div_le_iff₀ (by linarith : (0:ℝ) < (d:ℝ))]
      nlinarith [Real.pi_pos]
    exact mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi hβ0 hβπ)
  have hGk1 := Gk_one_le n d hd hk0 hkd hn1
  have hGksq : Gk n d 1 ^ 2 ≤ Gk n d k ^ 2 := by nlinarith
  have hGk : (n : ℝ) / 2 < Gk n d k ^ 2 := by linarith
  have h1 := etaK_le_phase n d hd hdn hk0 hkd hGk
  have hδ2 : (((tNode n d k : ℕ) : ℝ) - sNode n d k) ^ 2 ≤ 1 / 4 := by
    have := tNode_dist n d k (sNode_nonneg n d hNpos k)
    nlinarith [sq_abs (((tNode n d k : ℕ) : ℝ) - sNode n d k),
      abs_nonneg (((tNode n d k : ℕ) : ℝ) - sNode n d k)]
  have hden1 : (0 : ℝ) < Gk n d 1 ^ 2 - (n : ℝ) / 2 := by linarith
  have hden2 : (0 : ℝ) < Gk n d k ^ 2 - (n : ℝ) / 2 := by linarith
  refine le_trans h1 ?_
  rw [etaPhase, div_le_div_iff₀ hden2 hden1]
  have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hδ2 hd2, hGksq, hden1]

set_option maxHeartbeats 1600000 in
-- the phase estimates run long `nlinarith`/`field_simp` certificates
/-- Under `d² ≤ (n−1)/2` the phase hypotheses hold with room:
`G₁² ≥ 2(n−1) > n/2`. -/
lemma G1_sq_large (hd : 2 ≤ d) (hd2 : ((d : ℝ)) ^ 2 ≤ ((n : ℝ) - 1) / 2) :
    2 * ((n : ℝ) - 1) ≤ Gk n d 1 ^ 2 ∧ (n : ℝ) / 2 < Gk n d 1 ^ 2 := by
  have hd1 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hN8 : (8 : ℝ) ≤ (n : ℝ) - 1 := by nlinarith
  have hβ0 : (0 : ℝ) ≤ π / (d : ℝ) := by positivity
  have hβ2 : π / (d : ℝ) ≤ π / 2 := by
    rw [div_le_div_iff₀ hdpos (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsin : 2 / (d : ℝ) ≤ Real.sin (π / (d : ℝ)) := by
    have h1 := Real.mul_le_sin hβ0 hβ2
    have h2 : 2 / π * (π / (d : ℝ)) = 2 / (d : ℝ) := by
      field_simp
    rw [h2] at h1
    exact h1
  have hG1 : ((n : ℝ) - 1) / (d : ℝ) ≤ Gk n d 1 := by
    rw [Gk, Nat.cast_one, one_mul]
    calc ((n : ℝ) - 1) / (d : ℝ) = ((n : ℝ) - 1) / 2 * (2 / (d : ℝ)) := by
          field_simp
      _ ≤ ((n : ℝ) - 1) / 2 * Real.sin (π / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hsin (by linarith)
  have hG1sq : (((n : ℝ) - 1) / (d : ℝ)) ^ 2 ≤ Gk n d 1 ^ 2 := by
    have h0 : (0 : ℝ) ≤ ((n : ℝ) - 1) / (d : ℝ) := by positivity
    nlinarith
  have hkey : 2 * ((n : ℝ) - 1) ≤ (((n : ℝ) - 1) / (d : ℝ)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  constructor
  · linarith
  · nlinarith

set_option maxHeartbeats 1600000 in
-- the phase estimates run long `nlinarith`/`field_simp` certificates
/-- **`lem:phase`, tail**: `η* ≤ d⁴/(2(n−1)(3n−4))`, and `≤ 1/23` for `n ≥ 9`. -/
lemma etaPhase_le_tail (hd : 2 ≤ d) (hd2 : ((d : ℝ)) ^ 2 ≤ ((n : ℝ) - 1) / 2) :
    etaPhase n d ≤ (d : ℝ) ^ 4 / (2 * ((n : ℝ) - 1) * (3 * (n : ℝ) - 4)) := by
  have hd1 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hN8 : (8 : ℝ) ≤ (n : ℝ) - 1 := by nlinarith
  obtain ⟨hG2N, hGn2⟩ := G1_sq_large n d hd hd2
  -- `G₁² − n/2 ≥ (n−1)(3(n−1)−1)/(4d²)`, an identity-tight consequence of `d² ≤ (n−1)/2`
  have hstep : ((n : ℝ) - 1) * (3 * ((n : ℝ) - 1) - 1) / (4 * (d : ℝ) ^ 2)
      ≤ Gk n d 1 ^ 2 - (n : ℝ) / 2 := by
    have hβ0 : (0 : ℝ) ≤ π / (d : ℝ) := by positivity
    have hβ2 : π / (d : ℝ) ≤ π / 2 := by
      rw [div_le_div_iff₀ hdpos (by norm_num)]
      nlinarith [Real.pi_pos]
    have hsin : 2 / (d : ℝ) ≤ Real.sin (π / (d : ℝ)) := by
      have h1 := Real.mul_le_sin hβ0 hβ2
      have h2 : 2 / π * (π / (d : ℝ)) = 2 / (d : ℝ) := by field_simp
      rw [h2] at h1
      exact h1
    have hG1 : ((n : ℝ) - 1) / (d : ℝ) ≤ Gk n d 1 := by
      rw [Gk, Nat.cast_one, one_mul]
      calc ((n : ℝ) - 1) / (d : ℝ) = ((n : ℝ) - 1) / 2 * (2 / (d : ℝ)) := by field_simp
        _ ≤ ((n : ℝ) - 1) / 2 * Real.sin (π / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hsin (by linarith)
    have hG1sq : (((n : ℝ) - 1) / (d : ℝ)) ^ 2 ≤ Gk n d 1 ^ 2 := by
      have h0 : (0 : ℝ) ≤ ((n : ℝ) - 1) / (d : ℝ) := by positivity
      nlinarith
    -- `N²/d² − (N+1)/2 ≥ N(3N−1)/(4d²)  ⟺  N ≥ 2d²`
    have hkey : ((n : ℝ) - 1) * (3 * ((n : ℝ) - 1) - 1) / (4 * (d : ℝ) ^ 2)
        ≤ (((n : ℝ) - 1) / (d : ℝ)) ^ 2 - (n : ℝ) / 2 := by
      have hd2pos : (0 : ℝ) < (d : ℝ) ^ 2 := by nlinarith [mul_pos hdpos hdpos]
      rw [div_pow, div_sub' (ne_of_gt hd2pos),
        div_le_div_iff₀ (by nlinarith [hd2pos]) hd2pos]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (d : ℝ))
        (by linarith : (0 : ℝ) ≤ (n : ℝ)))
        (by linarith : (0 : ℝ) ≤ ((n : ℝ) - 1) - 2 * (d : ℝ) ^ 2)]
    linarith
  have hdenpos : (0 : ℝ) < Gk n d 1 ^ 2 - (n : ℝ) / 2 := by linarith
  have hstep_pos : (0 : ℝ) < ((n : ℝ) - 1) * (3 * ((n : ℝ) - 1) - 1) / (4 * (d : ℝ) ^ 2) :=
    div_pos (mul_pos (by linarith) (by linarith))
      (by nlinarith [mul_pos hdpos hdpos])
  rw [etaPhase]
  have h1 : ((d : ℝ) ^ 2 / 8) / (Gk n d 1 ^ 2 - (n : ℝ) / 2)
      ≤ ((d : ℝ) ^ 2 / 8) / (((n : ℝ) - 1) * (3 * ((n : ℝ) - 1) - 1) / (4 * (d : ℝ) ^ 2)) := by
    rw [div_le_div_iff₀ hdenpos hstep_pos]
    have h2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 / 8 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hstep h2]
  refine le_trans h1 (le_of_eq ?_)
  rw [div_div_eq_mul_div, div_eq_div_iff
    (ne_of_gt (mul_pos (by linarith : (0:ℝ) < (n : ℝ) - 1)
      (by linarith : (0:ℝ) < 3 * ((n : ℝ) - 1) - 1)))
    (ne_of_gt (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2)
      (by linarith : (0:ℝ) < (n : ℝ) - 1)) (by linarith : (0:ℝ) < 3 * (n : ℝ) - 4)))]
  ring

lemma etaPhase_le_one_div_23 (hn : 9 ≤ n) (hd : 2 ≤ d)
    (hd2 : ((d : ℝ)) ^ 2 ≤ ((n : ℝ) - 1) / 2) : etaPhase n d ≤ 1 / 23 := by
  have hn9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 := etaPhase_le_tail n d hd hd2
  have hd1 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd4 : (d : ℝ) ^ 4 ≤ ((n : ℝ) - 1) ^ 2 / 4 := by
    have h3 := mul_self_le_mul_self (sq_nonneg (d : ℝ)) hd2
    nlinarith [h3]
  have h2 : (d : ℝ) ^ 4 / (2 * ((n : ℝ) - 1) * (3 * (n : ℝ) - 4)) ≤ 1 / 23 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith [hd4, mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)
      (by linarith : (0 : ℝ) ≤ (n : ℝ) - 9)]
  linarith

/-- `η* ≥ 0` under the standing hypothesis `G₁² > n/2`. -/
lemma etaPhase_nonneg (hG : (n : ℝ) / 2 < Gk n d 1 ^ 2) : 0 ≤ etaPhase n d := by
  rw [etaPhase]
  have : (0:ℝ) < Gk n d 1 ^ 2 - (n : ℝ) / 2 := by linarith
  positivity

/-! ## `thm:sharp` -/

/-- The value at `n` of the last Lagrange basis polynomial is at least one. -/
lemma one_le_abs_nodeL_last {t : ℕ → ℕ} (hadj : ∀ k < d, t k < t (k + 1))
    (htn : ∀ k ≤ d, t k < n) : 1 ≤ |nodeL n d t d| := by
  rw [nodeL, Finset.abs_prod]
  calc (1 : ℝ) = ∏ _j ∈ (range (d + 1)).erase d, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun j hj => ?_
      have hjd : j < d := by
        have h1 := (mem_erase.mp hj).1
        have h2 := mem_range.mp (mem_erase.mp hj).2
        omega
      have h1 : ((t j : ℕ) : ℝ) < (t d : ℝ) := by
        exact_mod_cast lt_of_adj hadj hjd le_rfl
      have h2 : ((t d : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast htn d le_rfl
      rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
        le_div_iff₀ (by linarith)]
      linarith

/-- The comparison behind `thm:sharp`, for any nodes whose last penalty vanishes:
`(1 − η)(B_P − 1) ≤ a − 1` as soon as `η_k ≤ η` for `k < d`. -/
theorem BP_sub_one_le {t : ℕ → ℕ} (hadj : ∀ k < d, t k < t (k + 1))
    (htn : ∀ k ≤ d, t k < n) {η : ℝ} (hη0 : 0 ≤ η) (hlast : etaK n d t d = 0)
    (hη : ∀ k < d, etaK n d t k ≤ η) :
    (1 - η) * (BP n (nodesP d t) - 1) ≤ (Tch n d).eval ((n : ℕ) : ℝ) - 1 := by
  have hid := rounding_identity n d hadj htn
  have hsum := BP_eq_sum_abs_nodeL (n := n) hadj
  rw [sum_range_succ, hlast, zero_mul, add_zero] at hid
  rw [sum_range_succ] at hsum
  have hL := one_le_abs_nodeL_last n d hadj htn
  have h : ∑ k ∈ range d, etaK n d t k * |nodeL n d t k|
      ≤ η * ∑ k ∈ range d, |nodeL n d t k| := by
    rw [mul_sum]
    exact sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (hη k (mem_range.mp hk)) (abs_nonneg _)
  nlinarith [mul_nonneg hη0 (sub_nonneg.mpr hL)]

/-- The first rounded node is exact, so its penalty vanishes. -/
lemma etaK_zero (hd : 1 ≤ d) (hpos : (0 : ℝ) < (n : ℝ) - 1) :
    etaK n d (tNode n d) 0 = 0 := by
  rw [etaK]
  have ht0 : ((tNode n d 0 : ℕ) : ℝ) = sNode n d 0 := by
    rw [tNode_zero, sNode_zero]
    norm_num
  rw [ht0, Tch_eval_sNode n d hd hpos (Nat.zero_le d), Nat.sub_zero, ← pow_add,
    show d + d = 2 * d from by ring, pow_mul, neg_one_sq, one_pow]
  norm_num

/-- The last rounded node is exact, so its penalty vanishes. -/
lemma etaK_last (hd : 1 ≤ d) (hpos : (0 : ℝ) < (n : ℝ) - 1) :
    etaK n d (tNode n d) d = 0 := by
  have hn1 : 1 < n := by exact_mod_cast (show (1 : ℝ) < (n : ℝ) by linarith)
  rw [etaK]
  have htd : ((tNode n d d : ℕ) : ℝ) = sNode n d d := by
    rw [tNode_last n d hd (by omega : 1 ≤ n), sNode_last n d hd,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [htd, Tch_eval_sNode n d hd hpos (le_refl d)]
  simp

/-- A bound `(1 − η)(b − 1) ≤ a − 1` at the rounded nodes gives the lower bound
`2(1 − η)/(1 + a − 2η)` on the error. -/
lemma cheb_lower_bound_of_BP (hd : 1 ≤ d) (hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1)
    {η : ℝ} (hη1 : η < 1)
    (hB : (1 - η) * (BP n (nodesP d (tNode n d)) - 1) ≤ (Tch n d).eval ((n : ℕ) : ℝ) - 1)
    (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∃ z ∈ range (n + 1),
      2 * (1 - η) / (1 + Real.cosh ((d : ℝ)
          * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))) - 2 * η)
        ≤ |ORu n z - q.eval (z : ℝ)| := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by nlinarith
  have hadj : ∀ k < d, tNode n d k < tNode n d (k + 1) := fun k hk =>
    tNode_adj n d hd hdn hk
  have htn : ∀ k ≤ d, tNode n d k < n := fun k _ =>
    tNode_lt n d k hpos (sNode_nonneg n d hpos k) (sNode_le n d hpos k)
  have hcard : q.natDegree < (nodesP d (tNode n d)).card := by
    rw [card_nodesP hadj]
    omega
  obtain ⟨z, hz, hzb⟩ := dual_certificate_bound (nodesP_lt htn) q hcard
  refine ⟨z, hz, le_trans ?_ hzb⟩
  rw [← Tch_eval_n_eq_cosh n d (by linarith)]
  have ha1 : (1 : ℝ) ≤ (Tch n d).eval ((n : ℕ) : ℝ) := by
    rw [Tch_eval_n_eq_cosh n d (by linarith)]
    exact Real.one_le_cosh _
  have hBP0 : 0 ≤ BP n (nodesP d (tNode n d)) := by
    rw [BP]
    exact sum_nonneg fun _ _ => abs_nonneg _
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- **`thm:sharp`, first display**: `(1 − η*)(b − 1) ≤ a − 1`. -/
theorem BP_sub_one_le_phase (hd : 2 ≤ d) (hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1)
    (hG : (n : ℝ) / 2 < Gk n d 1 ^ 2) :
    (1 - etaPhase n d) * (BP n (nodesP d (tNode n d)) - 1)
      ≤ (Tch n d).eval ((n : ℕ) : ℝ) - 1 := by
  have hd' : 1 ≤ d := by omega
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by nlinarith [sq_nonneg (d : ℝ)]
  have hη0 := etaPhase_nonneg n d hG
  refine BP_sub_one_le n d (t := tNode n d) (fun k hk => tNode_adj n d hd' hdn hk)
    (fun k _ => tNode_lt n d k hpos (sNode_nonneg n d hpos k) (sNode_le n d hpos k))
    hη0 (etaK_last n d hd' hpos) fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [etaK_zero n d hd' hpos]
    exact hη0
  · exact etaK_le_etaPhase n d hd hdn hG hk0 hk

/-- **`thm:sharp`**, second display: on the full range `d ≥ 2`, `d² < n − 1`,
`G₁² > n/2`, `η* < 1`, every degree-`≤ d` polynomial has error at
least `2(1 − η*)/(1 + a − 2η*)` somewhere on `{0,…,n}`. -/
theorem cheb_lower_bound_phase (hd : 2 ≤ d) (hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1)
    (hG : (n : ℝ) / 2 < Gk n d 1 ^ 2) (hη : etaPhase n d < 1)
    (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∃ z ∈ range (n + 1),
      2 * (1 - etaPhase n d) / (1 + Real.cosh ((d : ℝ)
          * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))) - 2 * etaPhase n d)
        ≤ |ORu n z - q.eval (z : ℝ)| :=
  cheb_lower_bound_of_BP n d (by omega) hdn hη (BP_sub_one_le_phase n d hd hdn hG) q hq

/-- **`thm:sharp` at `d = 1`**: the nodes are exact and the error is at least
`2/(1 + a)`, the Chebyshev upper bound. -/
theorem cheb_lower_bound_one (hn : 3 ≤ n) (q : ℝ[X]) (hq : q.natDegree ≤ 1) :
    ∃ z ∈ range (n + 1),
      2 / (1 + Real.cosh (((1 : ℕ) : ℝ)
          * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))))
        ≤ |ORu n z - q.eval (z : ℝ)| := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hdn : ((1 : ℕ) : ℝ) ^ 2 < (n : ℝ) - 1 := by push_cast; linarith
  have hB : (1 - 0) * (BP n (nodesP 1 (tNode n 1)) - 1)
      ≤ (Tch n 1).eval ((n : ℕ) : ℝ) - 1 := by
    refine BP_sub_one_le n 1 (t := tNode n 1) (fun k hk => tNode_adj n 1 le_rfl hdn hk)
      (fun k _ => tNode_lt n 1 k hpos (sNode_nonneg n 1 hpos k) (sNode_le n 1 hpos k))
      le_rfl (etaK_last n 1 le_rfl hpos) fun k hk => ?_
    obtain rfl : k = 0 := by omega
    exact (etaK_zero n 1 le_rfl hpos).le
  simpa using cheb_lower_bound_of_BP n 1 le_rfl hdn zero_lt_one hB q hq

/-- `tanh(my) ≤ m·tanh y` for `y ≥ 0`, with denominators cleared. -/
lemma sinh_nat_mul_le {y u : ℝ} (hy : 0 ≤ y) (hu0 : 0 ≤ u)
    (hu : Real.sinh y = u * Real.cosh y) (m : ℕ) :
    Real.sinh ((m : ℝ) * y) ≤ (m : ℝ) * u * Real.cosh ((m : ℝ) * y) := by
  induction m with
  | zero => simp
  | succ p ih =>
    have he : ((p + 1 : ℕ) : ℝ) * y = (p : ℝ) * y + y := by push_cast; ring
    have hp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hc := Real.cosh_pos y
    have hs : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.mpr hy
    have hsp : 0 ≤ Real.sinh ((p : ℝ) * y) := Real.sinh_nonneg_iff.mpr (by positivity)
    rw [he, Real.sinh_add, Real.cosh_add]
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih hc.le
    have h2 : Real.cosh ((p : ℝ) * y) * Real.sinh y
        = u * (Real.cosh ((p : ℝ) * y) * Real.cosh y) := by rw [hu]; ring
    have h3 : 0 ≤ ((p : ℝ) + 1) * u * (Real.sinh ((p : ℝ) * y) * Real.sinh y) := by
      positivity
    linarith

/-- `(a − 1)/(a + 1) ≤ d²/n`, with denominators cleared. -/
lemma cosh_sub_one_le (hn : (1 : ℝ) < (n : ℝ)) :
    (n : ℝ) * (Real.cosh ((d : ℝ)
        * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))) - 1)
      ≤ (d : ℝ) ^ 2 * (Real.cosh ((d : ℝ)
        * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))) + 1) := by
  have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hs1 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by simpa using hn)
  have hs0 : 0 < Real.sqrt n := by linarith
  have hsm : 0 < Real.sqrt n - 1 := by linarith
  have hρ : 0 < (Real.sqrt n + 1) / (Real.sqrt n - 1) := div_pos (by linarith) hsm
  set L := Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)) with hL
  set y := L / 2 with hy
  have hy0 : 0 ≤ y := by
    have : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hsm]; linarith)
    linarith
  have hE : Real.exp y * Real.exp y = (Real.sqrt n + 1) / (Real.sqrt n - 1) := by
    rw [← Real.exp_add, show y + y = L from by rw [hy]; ring, hL, Real.exp_log hρ]
  have hu : Real.sinh y = 1 / Real.sqrt n * Real.cosh y := by
    have h1 : Real.sqrt n * Real.sinh y = Real.cosh y := by
      have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
      have h3 : Real.exp y * Real.exp y * (Real.sqrt n - 1) = Real.sqrt n + 1 := by
        rw [hE]; field_simp
      rw [Real.sinh_eq, Real.cosh_eq]
      have h4 := Real.exp_pos y
      have h5 : Real.exp y * (Real.sqrt n * ((Real.exp y - Real.exp (-y)) / 2))
          = Real.exp y * ((Real.exp y + Real.exp (-y)) / 2) := by
        linear_combination (1 / 2 : ℝ) * h3 - (Real.sqrt n + 1) / 2 * h2
      exact mul_left_cancel₀ h4.ne' h5
    field_simp
    linarith
  have hmain := sinh_nat_mul_le hy0 (by positivity) hu d
  have hcosh : Real.cosh ((d : ℝ) * L) = 2 * Real.sinh ((d : ℝ) * y) ^ 2 + 1 := by
    rw [show (d : ℝ) * L = 2 * ((d : ℝ) * y) from by rw [hy]; ring, Real.cosh_two_mul,
      Real.cosh_sq]
    ring
  have hC := Real.cosh_sq ((d : ℝ) * y)
  have hS0 : 0 ≤ Real.sinh ((d : ℝ) * y) := Real.sinh_nonneg_iff.mpr (by positivity)
  have hmain' : Real.sqrt n * Real.sinh ((d : ℝ) * y)
      ≤ (d : ℝ) * Real.cosh ((d : ℝ) * y) := by
    have h := mul_le_mul_of_nonneg_left hmain hs0.le
    have he : Real.sqrt n * ((d : ℝ) * (1 / Real.sqrt n) * Real.cosh ((d : ℝ) * y))
        = (d : ℝ) * Real.cosh ((d : ℝ) * y) := by field_simp
    linarith
  have hsqr := pow_le_pow_left₀ (mul_nonneg hs0.le hS0) hmain' 2
  rw [mul_pow, mul_pow, hsq, hC] at hsqr
  rw [hcosh]
  linarith

/-- **`thm:sharp`, last claim**: for `d ≥ 1` with `d² ≤ (n − 1)/2` the Chebyshev
upper bound `2/(1 + a)` is optimal up to the factor `1 − d⁶/(4n³)`. -/
theorem cheb_lower_bound_tail (hd : 1 ≤ d) (hd2 : ((d : ℝ)) ^ 2 ≤ ((n : ℝ) - 1) / 2)
    (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∃ z ∈ range (n + 1),
      (1 - (d : ℝ) ^ 6 / (4 * (n : ℝ) ^ 3))
          * (2 / (1 + Real.cosh ((d : ℝ)
              * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))))
        ≤ |ORu n z - q.eval (z : ℝ)| := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hratio := cosh_sub_one_le n d (by linarith)
  have ha1 := Real.one_le_cosh ((d : ℝ)
    * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))
  rcases Nat.lt_or_ge d 2 with hlt | hge
  · obtain rfl : d = 1 := by omega
    obtain ⟨z, hz, hzb⟩ := cheb_lower_bound_one n (by exact_mod_cast hn3) q hq
    refine ⟨z, hz, le_trans ?_ hzb⟩
    refine mul_le_of_le_one_left (div_nonneg (by norm_num) (by linarith)) ?_
    have : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) ^ 6 / (4 * (n : ℝ) ^ 3) := by positivity
    linarith
  · have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hge
    have hn9 : (9 : ℝ) ≤ (n : ℝ) := by nlinarith
    have hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1 := by nlinarith
    obtain ⟨-, hG⟩ := G1_sq_large n d hge hd2
    have hη0 := etaPhase_nonneg n d hG
    have hη23 := etaPhase_le_one_div_23 n d (by exact_mod_cast hn9) hge hd2
    have htail := etaPhase_le_tail n d hge hd2
    obtain ⟨z, hz, hzb⟩ := cheb_lower_bound_phase n d hge hdn hG (by linarith) q hq
    refine ⟨z, hz, le_trans ?_ hzb⟩
    set a := Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))
    set η := etaPhase n d
    -- `η* ≤ (22/23)·d⁴/(4n²)`
    have hη4 : η * (4 * (n : ℝ) ^ 2) ≤ 22 / 23 * (d : ℝ) ^ 4 := by
      have hden : (0 : ℝ) < 2 * ((n : ℝ) - 1) * (3 * (n : ℝ) - 4) :=
        mul_pos (by linarith) (by linarith)
      rw [le_div_iff₀ hden] at htail
      have hpoly : 4 * (n : ℝ) ^ 2 ≤ 22 / 23 * (2 * ((n : ℝ) - 1) * (3 * (n : ℝ) - 4)) := by
        nlinarith
      have h := mul_le_mul_of_nonneg_left hpoly hη0
      nlinarith
    -- `d⁶·(22/23) ≥ 4n³·η·(a−1)/(a+1)`
    have hloss : 4 * (n : ℝ) ^ 3 * (η * (a - 1)) ≤ 22 / 23 * (d : ℝ) ^ 6 * (a + 1) := by
      have h1 : η * (4 * (n : ℝ) ^ 2) * ((n : ℝ) * (a - 1))
          ≤ 22 / 23 * (d : ℝ) ^ 4 * ((d : ℝ) ^ 2 * (a + 1)) :=
        mul_le_mul hη4 hratio (mul_nonneg hn0.le (by linarith)) (by positivity)
      nlinarith [h1]
    have hden1 : 22 / 23 * (1 + a) ≤ 1 + a - 2 * η := by nlinarith
    have hX : (d : ℝ) ^ 6 / (4 * (n : ℝ) ^ 3) * (4 * (n : ℝ) ^ 3) = (d : ℝ) ^ 6 := by
      field_simp
    set X := (d : ℝ) ^ 6 / (4 * (n : ℝ) ^ 3)
    have hX0 : 0 ≤ X := by positivity
    -- clear `4n³`
    have hkey : η * (a - 1) ≤ X * (1 + a - 2 * η) := by
      have h1 : η * (a - 1) ≤ 22 / 23 * X * (a + 1) := by
        have hpos : (0 : ℝ) < 4 * (n : ℝ) ^ 3 := by positivity
        refine le_of_mul_le_mul_left ?_ hpos
        calc 4 * (n : ℝ) ^ 3 * (η * (a - 1)) ≤ 22 / 23 * (d : ℝ) ^ 6 * (a + 1) := hloss
          _ = 4 * (n : ℝ) ^ 3 * (22 / 23 * X * (a + 1)) := by rw [← hX]; ring
      have h2 := mul_le_mul_of_nonneg_left hden1 hX0
      linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hkey]

/-! ## `cor:constant`: numeric bound on `cosh √2` -/

lemma cosh_sqrt_two_lt : Real.cosh (Real.sqrt 2) < 2.187 := by
  have hub : Real.sqrt 2 ≤ 1.4142136 := by
    rw [show (1.4142136 : ℝ) = Real.sqrt (1.4142136 ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hlb : (1.414213 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1.414213 : ℝ) = Real.sqrt (1.414213 ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have he1_ub : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1_lb : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  -- upper bound on `exp 0.4142136` via the degree-5 Taylor remainder
  have hx : |(0.4142136 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have hexp_small := Real.exp_bound hx (by norm_num : 0 < 5)
  have hsmall_ub : Real.exp 0.4142136 < 1.5132 := by
    have h4 := hexp_small
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_sub_le_iff] at h4
    linarith [h4.1, h4.2]
  have hexp_ub : Real.exp (Real.sqrt 2) < 4.1136 := by
    have h1 : Real.exp (Real.sqrt 2) ≤ Real.exp 1.4142136 :=
      Real.exp_le_exp.mpr hub
    have h2 : Real.exp (1.4142136 : ℝ) = Real.exp 1 * Real.exp 0.4142136 := by
      rw [← Real.exp_add]
      norm_num
    have h3 : Real.exp 1 * Real.exp 0.4142136 < 2.7182818286 * 1.5132 := by
      have hp := Real.exp_pos (0.4142136 : ℝ)
      nlinarith [hsmall_ub, he1_ub, hp, he1_pos]
    calc Real.exp (Real.sqrt 2) ≤ Real.exp 1.4142136 := h1
      _ = Real.exp 1 * Real.exp 0.4142136 := h2
      _ < 2.7182818286 * 1.5132 := h3
      _ < 4.1136 := by norm_num
  -- lower bound on `exp √2` via `(1 + x/2)² ≤ exp x`
  have hq_lb : ((1 : ℝ) + 0.414213 / 2) ^ 2 ≤ Real.exp 0.414213 := by
    have h1 := Real.add_one_le_exp (0.414213 / 2 : ℝ)
    have h2 : Real.exp (0.414213 : ℝ)
        = Real.exp (0.414213 / 2) * Real.exp (0.414213 / 2) := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (0.414213 / 2 : ℝ)]
  have hexp_lb : (3.9605 : ℝ) < Real.exp (Real.sqrt 2) := by
    have h1 : Real.exp (1.414213 : ℝ) ≤ Real.exp (Real.sqrt 2) :=
      Real.exp_le_exp.mpr hlb
    have h2 : Real.exp (1.414213 : ℝ) = Real.exp 1 * Real.exp 0.414213 := by
      rw [← Real.exp_add]
      norm_num
    have h3 : (3.9605 : ℝ) < 2.7182818283 * ((1 : ℝ) + 0.414213 / 2) ^ 2 := by
      norm_num
    have h4 : 2.7182818283 * ((1 : ℝ) + 0.414213 / 2) ^ 2
        < Real.exp 1 * Real.exp 0.414213 := by
      nlinarith [hq_lb, he1_lb, Real.exp_pos (0.414213 : ℝ),
        sq_nonneg ((1 : ℝ) + 0.414213 / 2)]
    linarith
  have hexp_neg : Real.exp (-Real.sqrt 2) < 0.2525 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos _)]
    nlinarith [hexp_lb]
  rw [Real.cosh_eq]
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

/-- The printed constant of `cor:constant` exceeds `61/100`. -/
lemma sharp_constant_gt : (61 : ℝ) / 100 < 44 / (21 + 23 * Real.cosh (Real.sqrt 2)) := by
  have h := cosh_sqrt_two_lt
  have h0 := Real.cosh_pos (Real.sqrt 2)
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- **`cor:constant`**: for `n ≥ 8` and every degree `d ≤ √(n/2) − 1`, every
polynomial of degree at most `d` misses `OR` by at least `44/(21 + 23·cosh √2)`
somewhere, uniformly over the whole range. -/
theorem cheb_lower_bound_constant (hn : 8 ≤ n)
    (hd : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) - 1) (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∃ z ∈ range (n + 1),
      44 / (21 + 23 * Real.cosh (Real.sqrt 2)) ≤ |ORu n z - q.eval (z : ℝ)| := by
  have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs2 : Real.sqrt ((n : ℝ) / 2) ^ 2 = (n : ℝ) / 2 :=
    Real.sq_sqrt (by linarith)
  have hs0 : (0 : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) := Real.sqrt_nonneg _
  have hC1 := Real.one_le_cosh (Real.sqrt 2)
  -- the shared cosh bound: `d·log ρ ≤ √2`, so `a ≤ cosh √2`
  have hsn1 : 1 < Real.sqrt n := by
    have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [h1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsnm : (0 : ℝ) < Real.sqrt n - 1 := by linarith
  have hL0 : 0 ≤ Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hsnm]
    linarith
  have hcosh : Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))
      ≤ Real.cosh (Real.sqrt 2) := by
    have hm0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hdL : (d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))
        ≤ Real.sqrt 2 := by
      have h1 := log_rho_le' hsn1
      have h2 : (d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))
          ≤ (d : ℝ) * (2 / (Real.sqrt n - 1)) :=
        mul_le_mul_of_nonneg_left h1 hm0
      have h3 : (d : ℝ) * (2 / (Real.sqrt n - 1)) ≤ Real.sqrt 2 := by
        rw [show (d : ℝ) * (2 / (Real.sqrt n - 1)) = 2 * (d : ℝ) / (Real.sqrt n - 1)
          from by ring, div_le_iff₀ hsnm]
        -- `2d ≤ 2√(n/2) − 2 = √(2n) − 2 ≤ √2·(√n − 1)`
        have h4 : Real.sqrt 2 * Real.sqrt n = 2 * Real.sqrt ((n : ℝ) / 2) := by
          rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
            show (2 : ℝ) * n = 4 * ((n : ℝ) / 2) from by ring,
            show (4 : ℝ) * ((n : ℝ) / 2) = 2 ^ 2 * ((n : ℝ) / 2) from by norm_num,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        have h6 : Real.sqrt 2 ≤ 2 := by
          rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
          exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith [hd]
      linarith
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hm0 hL0),
      abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact hdL
  rcases Nat.lt_or_ge d 2 with hdlt | hdge
  · -- `d ≤ 1`: the rounded nodes are exact
    interval_cases d
    · -- d = 0: constants miss OR by 1 somewhere
      have hle1 : 44 / (21 + 23 * Real.cosh (Real.sqrt 2)) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have hq0 : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hq
      rcases le_total (q.coeff 0) 0 with hc | hc
      · refine ⟨n, mem_range.mpr (by omega), hle1.trans ?_⟩
        rw [hq0]
        simp only [Polynomial.eval_C, ORu]
        rw [ite_true, abs_of_nonneg (by linarith)]
        linarith
      · refine ⟨0, mem_range.mpr (by omega), hle1.trans ?_⟩
        rw [hq0]
        simp only [Polynomial.eval_C, ORu]
        rw [ite_eq_right (by omega : (0 : ℕ) ≠ n), abs_of_nonpos (by linarith)]
        linarith
    · -- d = 1: `b = a`
      obtain ⟨z, hz, hzb⟩ := cheb_lower_bound_one n (by omega) q hq
      refine ⟨z, hz, le_trans ?_ hzb⟩
      have ha1 := Real.one_le_cosh (((1 : ℕ) : ℝ)
        * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
  · -- `d ≥ 2`: the full phase chain
    have hd1 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdge
    have hsn3 : (3 : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) := by linarith
    have hn18 : (18 : ℝ) ≤ (n : ℝ) := by nlinarith
    have hd2 : ((d : ℝ)) ^ 2 ≤ ((n : ℝ) - 1) / 2 := by
      have h1 : ((d : ℝ) + 1) ^ 2 ≤ (n : ℝ) / 2 := by
        have h2 : (d : ℝ) + 1 ≤ Real.sqrt ((n : ℝ) / 2) := by linarith
        nlinarith
      nlinarith
    have hdn : ((d : ℝ)) ^ 2 < (n : ℝ) - 1 := by nlinarith
    obtain ⟨-, hG⟩ := G1_sq_large n d hdge hd2
    have hn18N : 18 ≤ n := by exact_mod_cast hn18
    have hη23 := etaPhase_le_one_div_23 n d (by omega) hdge hd2
    obtain ⟨z, hz, hzb⟩ := cheb_lower_bound_phase n d hdge hdn hG (by linarith) q hq
    refine ⟨z, hz, le_trans ?_ hzb⟩
    have hη0 := etaPhase_nonneg n d hG
    have ha1 := Real.one_le_cosh ((d : ℝ)
      * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    -- `22(a − 1) ≤ 23(1 − η*)(cosh √2 − 1)`
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 23 - etaPhase n d)
      (by linarith : (0 : ℝ) ≤ Real.cosh (Real.sqrt 2) - 1)]

end

end CommunicationComplexity.ApproxDegree
