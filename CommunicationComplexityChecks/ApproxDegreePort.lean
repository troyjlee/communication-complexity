import CommunicationComplexity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Sanity checks for the ported dual witness for `OR` (Stage 8 of `NOF_PLAN.md`)

These examples test `ApproxDegree/{WeakDuality,OrWitness}.lean` and `NOF/OrWitness.lean`:

* at `m = 1` the degree `⌊(1 − 2ε)/(10(1 − ε)) √m⌋₊` is `0`; the degree-`0` witness `orZeroPsi 1`
  is `±1/2` at the two points, has `ℓ¹` mass `1`, correlation `1/2` with `ORf` and correlation `1`
  with `sgn ∘ OR`, and `sum_mul_sgn_or_of_dualWitness` applies to it;
* sharpness: at `m = 1` there is no dual witness of degree `1` (the polynomial `X 0` is `ORf`),
  and for every `m` none at error `1/2` (the constant `1/2` approximates `ORf` within `1/2`), so
  the degree `0` at `m = 1` cannot be raised and `ε < 1/2` cannot be dropped;
* `chi T` as the polynomial `chiPoly T` for `T = {0, 2} ⊆ Fin 3`: it evaluates to `chi T`, takes
  both values `±1`, and has total degree exactly `2 = |T|`;
* `exists_dualWitness_OR` at `m = 10000`, `ε = 2/5`, where the degree is `⌊100/30⌋₊ = 3 ≥ 1`
  (the Chebyshev branch), and the character form of that witness: orthogonal to every `chi T`
  with `|T| ≤ 3` and correlation `> 4/5 ‖ψ‖₁` with `sgn ∘ OR`;
* `orDualWitness` applied, and `approxDegree_OR_lower_explicit` applied at `m = 10000`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.ApproxDegree
  Finset
open scoped BigOperators

/-! ### The witness at `m = 1` -/

/-- At `m = 1` the degree of `OrDualWitness` is `0`, for every `0 < ε < 1/2`. -/
example (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ⌊(1 - 2 * ε) / (10 * (1 - ε)) * Real.sqrt (1 : ℕ)⌋₊ = 0 := by
  rw [Nat.cast_one, Real.sqrt_one, mul_one, Nat.floor_eq_zero,
    div_lt_one (by linarith)]
  linarith

/-- The degree-`0` witness at `m = 1`: `1/2` at `x 0 = true`, `−1/2` at `x 0 = false`. -/
example : orZeroPsi 1 ![true] = 1 / 2 ∧ orZeroPsi 1 ![false] = -1 / 2 := by
  have h1 : (![true] : Fin 1 → Bool) = fun _ => true := by ext i; fin_cases i; rfl
  have h0 : (![false] : Fin 1 → Bool) = fun _ => false := by ext i; fin_cases i; rfl
  rw [h1, h0]
  exact ⟨orZeroPsi_one 1, orZeroPsi_zero le_rfl⟩

/-- Its `ℓ¹` mass is `1` and its correlation with `ORf` is `1/2`. -/
example : ∑ x, |orZeroPsi 1 x| = 1 ∧ ∑ x, orZeroPsi 1 x * ORf x = 1 / 2 :=
  ⟨sum_abs_orZeroPsi le_rfl, sum_orZeroPsi_mul_ORf le_rfl⟩

/-- Its correlation with `OR` in signs is `1 = ‖ψ‖₁`: it is perfectly correlated. -/
example : ∑ x : Fin 1 → Bool, orZeroPsi 1 x * sgn (decide (∃ t, x t = true)) = 1 := by
  rw [sum_orZeroPsi_mul le_rfl]
  norm_num [sgn]

/-- The character form applies to it: `2ε ‖ψ‖₁ < ∑ ψ sgn(OR)` at `ε = 2/5`, that is `4/5 < 1`. -/
example : 2 * (2 / 5) * ∑ x, |(orZeroDualWitness 1 le_rfl (2 / 5) (by norm_num)).ψ x| <
    ∑ x, (orZeroDualWitness 1 le_rfl (2 / 5) (by norm_num)).ψ x *
      sgn (decide (∃ t, x t = true)) :=
  sum_mul_sgn_or_of_dualWitness _

/-- **No dual witness of degree `1` at `m = 1`**: the polynomial `X 0` equals `ORf` on `{0,1}`.
So the degree `0` at `m = 1` cannot be raised. -/
example (ε : ℝ) (hε : 0 ≤ ε) : ¬ Nonempty (DualWitness (ORf : (Fin 1 → Bool) → ℝ) ε 1) := by
  rintro ⟨W⟩
  refine no_approx_of_dualWitness W (MvPolynomial.X 0) (by rw [MvPolynomial.totalDegree_X])
    fun x => ?_
  have hx : evalB (MvPolynomial.X 0) x = ORf x := by
    rw [evalB, MvPolynomial.eval_X, toReal, ORf]
    by_cases h : x 0 = true
    · rw [ite_eq_left h, ite_eq_left ⟨0, h⟩]
    · have h' : ¬ ∃ i, x i = true := fun ⟨i, hi⟩ => h (by rwa [Subsingleton.elim i 0] at hi)
      rw [ite_eq_right h, ite_eq_right h']
  rw [hx, sub_self, abs_zero]
  exact hε

/-- **No dual witness at error `1/2`**, in any degree: the constant `1/2` approximates `ORf`
within `1/2`. So `ε < 1/2` cannot be dropped from `OrDualWitness`. -/
example (m d : ℕ) : ¬ Nonempty (DualWitness (ORf : (Fin m → Bool) → ℝ) (1 / 2) d) := by
  rintro ⟨W⟩
  refine no_approx_of_dualWitness W (MvPolynomial.C (1 / 2))
    (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le d) fun x => ?_
  rw [evalB, MvPolynomial.eval_C, ORf]
  split_ifs <;> norm_num

/-! ### Characters as polynomials -/

/-- `chi T` is `evalB` of `chiPoly T` (here `T = {0, 2}` in `Fin 3`). -/
example (z : Fin 3 → Bool) : chi ({0, 2} : Finset (Fin 3)) z = evalB (OrWit.chiPoly {0, 2}) z :=
  OrWit.chi_eq_evalB _ z

/-- Both values `±1` occur. -/
example : chi ({0, 2} : Finset (Fin 3)) ![true, false, true] = 1 ∧
    chi ({0, 2} : Finset (Fin 3)) ![true, false, false] = -1 := by
  simp [chi, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]

/-- `chiPoly {0, 2}` has total degree exactly `2 = |{0, 2}|`: each factor `1 − 2 X_t` has degree
`1` (it is not constant: it is `1` at `0` and `−1` at `1`), and degrees add over `ℝ`. -/
example : (OrWit.chiPoly ({0, 2} : Finset (Fin 3))).totalDegree = 2 := by
  have hf : ∀ t : Fin 3, (1 - 2 • MvPolynomial.X t : MvPolynomial (Fin 3) ℝ).totalDegree = 1 := by
    intro t
    refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.mpr fun h0 => ?_)
    · have h := OrWit.totalDegree_chiPoly_le ({t} : Finset (Fin 3))
      rwa [OrWit.chiPoly, Finset.prod_singleton, Finset.card_singleton] at h
    · have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have e0 := congrArg (MvPolynomial.eval fun _ => (0 : ℝ)) hC
      have e1 := congrArg (MvPolynomial.eval fun _ => (1 : ℝ)) hC
      simp only [map_sub, map_one, map_nsmul, MvPolynomial.eval_X, MvPolynomial.eval_C] at e0 e1
      norm_num at e0 e1
      linarith
  have hne : ∀ t : Fin 3, (1 - 2 • MvPolynomial.X t : MvPolynomial (Fin 3) ℝ) ≠ 0 :=
    fun t h => by
      have h1 := hf t
      rw [h, MvPolynomial.totalDegree_zero] at h1
      exact absurd h1 zero_ne_one
  rw [OrWit.chiPoly, Finset.prod_pair (by decide),
    MvPolynomial.totalDegree_mul_of_isDomain (hne 0) (hne 2), hf, hf]

/-- `chiPoly T` has total degree at most `|T|` in general. -/
example (m : ℕ) (T : Finset (Fin m)) : (OrWit.chiPoly T).totalDegree ≤ T.card :=
  OrWit.totalDegree_chiPoly_le T

/-! ### The witness in positive degree -/

/-- `exists_dualWitness_OR` at `m = 10000`, `ε = 2/5`. -/
example : Nonempty (DualWitness (ORf : (Fin 10000 → Bool) → ℝ) (2 / 5)
    ⌊(1 - 2 * (2 / 5 : ℝ)) / (10 * (1 - 2 / 5)) * Real.sqrt (10000 : ℕ)⌋₊) :=
  exists_dualWitness_OR 10000 (by norm_num) (2 / 5) (by norm_num) (by norm_num)

/-- There the degree is `⌊√10000 / 30⌋₊ = ⌊100/30⌋₊ = 3 ≥ 1`. -/
private theorem orWitDegree_10000 :
    ⌊(1 - 2 * (2 / 5 : ℝ)) / (10 * (1 - 2 / 5)) * Real.sqrt (10000 : ℕ)⌋₊ = 3 := by
  have hs : Real.sqrt ((10000 : ℕ) : ℝ) = 100 := by
    rw [show ((10000 : ℕ) : ℝ) = 100 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hs, Nat.floor_eq_iff (by norm_num)]
  norm_num

/-- So there is a dual witness of degree `3` for `OR_10000` at error `2/5`. -/
example : Nonempty (DualWitness (ORf : (Fin 10000 → Bool) → ℝ) (2 / 5) 3) := by
  have h := exists_dualWitness_OR 10000 (by norm_num) (2 / 5) (by norm_num) (by norm_num)
  rwa [orWitDegree_10000] at h

/-- No polynomial of total degree at most `3` approximates `OR_10000` within `2/5`. -/
example (p : MvPolynomial (Fin 10000) ℝ) (hp : p.totalDegree ≤ 3) :
    ¬ Approximates p ORf (2 / 5) := by
  refine approxDegree_OR_lower_explicit 10000 (by norm_num) (2 / 5) (by norm_num) (by norm_num) p ?_
  rw [orWitDegree_10000]
  exact hp

/-! ### `orDualWitness` and the character form -/

/-- `orDualWitness` applied at `m = 4`, `ε = 1/4`. -/
example : Nonempty (DualWitness (ORf : (Fin 4 → Bool) → ℝ) (1 / 4)
    ⌊(1 - 2 * (1 / 4 : ℝ)) / (10 * (1 - 1 / 4)) * Real.sqrt (4 : ℕ)⌋₊) :=
  orDualWitness 4 (1 / 4) (by norm_num) (by norm_num) (by norm_num)

/-- **The form used by disjointness** (Stage 10), at `m = 10000`, `ε = 2/5`: a witness orthogonal
to every character of degree at most `3` with correlation `> 4/5 ‖ψ‖₁` with `sgn ∘ OR`, and total
mass `0` (the character of `∅` is `1`). -/
example : ∃ ψ : (Fin 10000 → Bool) → ℝ,
    (∀ T : Finset (Fin 10000), T.card ≤ 3 → ∑ z, ψ z * chi T z = 0) ∧
      4 / 5 * ∑ z, |ψ z| < ∑ z, ψ z * sgn (decide (∃ t, z t = true)) ∧ ∑ z, ψ z = 0 := by
  obtain ⟨W⟩ := orDualWitness 10000 (2 / 5) (by norm_num) (by norm_num) (by norm_num)
  rw [orWitDegree_10000] at W
  refine ⟨W.ψ, fun T hT => sum_mul_chi_eq_zero_of_dualWitness W T hT, ?_, ?_⟩
  · have h := sum_mul_sgn_or_of_dualWitness W
    norm_num at h ⊢
    linarith
  · simpa [chi] using sum_mul_chi_eq_zero_of_dualWitness W ∅ (Nat.zero_le 3)

end CommunicationComplexityChecks
