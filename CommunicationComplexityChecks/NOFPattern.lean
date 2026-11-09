import CommunicationComplexity.NOF.PatternTensor
import CommunicationComplexity.NOF.Cylinder
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sanity checks for the pattern-tensor bound

These examples test Stage 9 of `NOF_PLAN.md` (`NOF/Walsh.lean`, `NOF/PatternTensor.lean`):

* **the Walsh expansion at `m = 2`** on `AND`: the four coefficients are `1/4, −1/4, −1/4, 1/4`,
  computed by hand from the definition (this checks the normalization `2^{−m}`), the explicit
  expansion `AND = (1 − chi {0} − chi {1} + chi univ)/4` holds pointwise, and
  `Walsh.expansion` instantiates; `Walsh.abs_coeff_le` is attained;
* **the odd-variable identity** on entries `(0, 0, 1)` of `z : Fin 2 → Bool`: the entry `1`
  occurs once, so `𝔼 sg(z 0) sg(z 0) sg(z 1) = 0`, by `Walsh.expect_prod_sg_eq_zero` and by
  hand; when every entry occurs twice the average is `1`, so the hypothesis matters;
* **degeneracy at `p = 1`** (`m = 3`, `M = 2`): pointers `(0, 1, 1)` and `(0, 0, 1)` have
  degenerate set `{0, 2}`; the two corners read the same entry at the degenerate index `0` and
  different entries at the nondegenerate index `1`; the corners number `2^p`;
* **the right-hand side** `2^{−m} 2^{−d/2^p}` at `m = 1, d = 2, p = 1` is `1/4`, and the corner
  bound `2^{−m 2^p} 2^{−d}` there is `1/16`, its square;
* **the hypotheses of `PatternTensorBound` are satisfiable** with `v ≠ 0`: `v = chi univ / 4` at
  `m = 2` has `∑ |v| = 1` and is orthogonal to the characters of degree `≤ 1`; with `p = 1`,
  `d = 1` and `M = 44` the parameter condition `2 e p 2^{2^p} m ≤ d M` holds
  (`16 e < 44`), and `patternTensorBound_of cubeBound` applies to the cylinder intersection
  `univ`; with `M = 0` and `m ≥ 1` the parameter condition fails;
* **`m = 0`**: orthogonality to `chi ∅` forces `v = 0`; the hypotheses then hold for every
  `M`, including `M = 0`, and the theorem applies.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.NOF Finset
open scoped BigOperators

/-! ### The Walsh expansion at `m = 2` -/

/-- A sum over `{0,1}^2`, written out. -/
private theorem sum_fin_two_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ z, f z = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [finTwoArrowEquiv_symm_apply]
  ring

/-- `AND` of two bits, as a real function. -/
private noncomputable def andV (z : Fin 2 → Bool) : ℝ := if z 0 && z 1 then 1 else 0

private theorem coeff_andV_empty : Walsh.coeff andV ∅ = 1 / 4 := by
  rw [Walsh.coeff_def, sum_fin_two_bool]
  norm_num [andV, chi_def]

private theorem coeff_andV_zero : Walsh.coeff andV {0} = -1 / 4 := by
  rw [Walsh.coeff_def, sum_fin_two_bool]
  norm_num [andV, chi_def]

private theorem coeff_andV_one : Walsh.coeff andV {1} = -1 / 4 := by
  rw [Walsh.coeff_def, sum_fin_two_bool]
  norm_num [andV, chi_def]

private theorem coeff_andV_univ : Walsh.coeff andV univ = 1 / 4 := by
  rw [Walsh.coeff_def, sum_fin_two_bool]
  norm_num [andV, chi_def]

/-- The expansion with the hand-computed coefficients holds at every point. -/
example (y : Fin 2 → Bool) :
    andV y = Walsh.coeff andV ∅ * chi ∅ y + Walsh.coeff andV {0} * chi {0} y +
      Walsh.coeff andV {1} * chi {1} y + Walsh.coeff andV univ * chi univ y := by
  rw [coeff_andV_empty, coeff_andV_zero, coeff_andV_one, coeff_andV_univ]
  simp only [andV, chi_def, prod_empty, prod_singleton, Fin.prod_univ_two]
  cases y 0 <;> cases y 1 <;> norm_num

/-- `Walsh.expansion` at `m = 2`. -/
example (y : Fin 2 → Bool) : andV y = ∑ T, Walsh.coeff andV T * chi T y :=
  Walsh.expansion andV y

/-- `Walsh.abs_coeff_le` is attained by `AND`: `|v̂_T| = 1/4 = 2^{−2} ∑ |AND|`. -/
example : |Walsh.coeff andV univ| = ((2 : ℝ) ^ 2)⁻¹ * ∑ z, |andV z| := by
  rw [coeff_andV_univ, sum_fin_two_bool]
  norm_num [andV]

/-! ### The odd-variable identity -/

/-- Entries `(0, 0, 1)`: the entry `1` occurs once, so the product averages to `0`. -/
example : 𝔼 z : Fin 2 → Bool, ∏ k : Fin 3, Walsh.sg (z (![0, 0, 1] k)) = 0 :=
  Walsh.expect_prod_sg_eq_zero univ ![0, 0, 1] (k₀ := 2) (mem_univ _) (by decide)

/-- The same average by hand. -/
example : 𝔼 z : Fin 2 → Bool, Walsh.sg (z 0) * Walsh.sg (z 0) * Walsh.sg (z 1) = 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_fin_two_bool]
  norm_num [Walsh.sg]

/-- Entries `(0, 0)`: every entry occurs twice and the average is `1`. -/
example : 𝔼 z : Fin 2 → Bool, Walsh.sg (z 0) * Walsh.sg (z 0) = 1 := by
  rw [Fintype.expect_eq_sum_div_card, sum_fin_two_bool]
  norm_num [Walsh.sg]

/-! ### Degeneracy at `p = 1` -/

/-- An input with the constant-`false` table and the pointers `y` for every pointer player. -/
private def patInput {p m M : ℕ} (y : Fin m → Fin M) : ∀ i, PatIn p m M i
  | none => fun _ _ => false
  | some _ => y

private def a₀ : ∀ i, PatIn 1 3 2 i := patInput ![0, 1, 1]

private def b₀ : ∀ i, PatIn 1 3 2 i := patInput ![0, 0, 1]

/-- The pointers agree at indices `0` and `2`. -/
example : Pattern.degSet a₀ b₀ = {0, 2} := by
  decide

/-- At `p = 1` there are `2^1` corners: `∅` and `{some 0}`. -/
example : Pattern.corners 1 = {∅, {some 0}} := by
  decide

example : Fintype.card (Pattern.corners 1) = 2 :=
  Pattern.card_corners 1

private def c₀ : Pattern.corners 1 := ⟨∅, by decide⟩

private def c₁ : Pattern.corners 1 := ⟨{some 0}, by decide⟩

/-- At the degenerate index `0` both corners read the same entry. -/
example : Pattern.cornerPtrs a₀ b₀ c₀ 0 = Pattern.cornerPtrs a₀ b₀ c₁ 0 := by
  decide

/-- At the nondegenerate index `1` the corners read different entries. -/
example : Pattern.cornerPtrs a₀ b₀ c₀ 1 ≠ Pattern.cornerPtrs a₀ b₀ c₁ 1 := by
  decide

example : Function.Injective fun U : Pattern.corners 1 => Pattern.cornerPtrs a₀ b₀ U 1 :=
  Pattern.cornerPtrs_injective a₀ b₀ 1 (by decide)

/-! ### The right-hand side at small parameters -/

/-- `m = 1`, `d = 2`, `p = 1`: `2^{−1} 2^{−2/2} = 1/4`. -/
example : (2 : ℝ) ^ (-((1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((2 : ℕ) : ℝ) / 2 ^ 1) = 1 / 4 := by
  have h : -((2 : ℕ) : ℝ) / 2 ^ 1 = -((1 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

/-- The corner bound at the same parameters: `2^{−m 2^p} 2^{−d} = 1/16`, the square of `1/4`. -/
example : (((2 : ℝ) ^ 1) ^ 2 ^ 1)⁻¹ * (1 / 2) ^ 2 = (1 / 4) ^ 2 ^ 1 := by
  norm_num

/-! ### The hypotheses are satisfiable -/

/-- `v = chi univ / 4` on `{0,1}^2`. -/
private noncomputable def parV (z : Fin 2 → Bool) : ℝ := chi univ z / 4

private theorem parV_l1 : ∑ z, |parV z| = 1 := by
  rw [sum_fin_two_bool]
  norm_num [parV, chi_def]

private theorem parV_ne_zero : parV ≠ 0 := fun h => by
  have := congrFun h ![false, false]
  norm_num [parV, chi_def] at this

private theorem parV_orth (T : Finset (Fin 2)) (hT : T.card ≤ 1) :
    ∑ z, parV z * chi T z = 0 := by
  have hT' : T = ∅ ∨ T = {0} ∨ T = {1} := by
    revert T
    decide
  rw [sum_fin_two_bool]
  rcases hT' with rfl | rfl | rfl <;> norm_num [parV, chi_def]

/-- `16 e < 44`, from `e < 2.7182818286`. -/
private theorem param_ok :
    2 * Real.exp 1 * ((1 : ℕ) : ℝ) * 2 ^ 2 ^ 1 * ((2 : ℕ) : ℝ) ≤
      ((1 : ℕ) : ℝ) * ((44 : ℕ) : ℝ) := by
  have := Real.exp_one_lt_d9
  norm_num
  linarith

/-- **Satisfiability**: all hypotheses of `PatternTensorBound` hold for `p = 1`, `m = 2`,
`M = 44`, `d = 1`, `v = chi univ / 4 ≠ 0`, and the conclusion applies to `C = univ`. -/
example : |𝔼 w, (Set.univ : Set (∀ i, PatIn 1 2 44 i)).indicator (fun w => parV (select w)) w| ≤
    (2 : ℝ) ^ (-((2 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((1 : ℕ) : ℝ) / 2 ^ 1) :=
  patternTensorBound_of cubeBound 1 2 44 1 parV le_rfl le_rfl parV_l1.le parV_orth param_ok
    Set.univ isCylIntersection_univ

/-- With `M = 0` and `m ≥ 1` the parameter condition fails (here `p = m = d = 1`). -/
example : ¬ 2 * Real.exp 1 * ((1 : ℕ) : ℝ) * 2 ^ 2 ^ 1 * ((1 : ℕ) : ℝ) ≤
    ((1 : ℕ) : ℝ) * ((0 : ℕ) : ℝ) := by
  have := Real.exp_pos 1
  norm_num
  positivity

/-! ### `m = 0` -/

/-- At `m = 0`, orthogonality to `chi ∅` forces `v = 0`. -/
example (d : ℕ) (v : (Fin 0 → Bool) → ℝ)
    (horth : ∀ T : Finset (Fin 0), T.card ≤ d → ∑ z, v z * chi T z = 0) : v = 0 := by
  funext z
  have h := horth ∅ (by simp)
  simp only [chi_def, prod_empty, mul_one] at h
  rwa [Fintype.sum_subsingleton _ z] at h

/-- At `m = 0` the hypotheses hold for every `M`, including `M = 0`, and the bound reads
`|𝔼 1_C Q| ≤ 2^{−d/2^p}`. -/
example (p d M : ℕ) (hp : 1 ≤ p) (hd : 1 ≤ d) (C : Set (∀ i, PatIn p 0 M i))
    (hC : IsCylIntersection C) :
    |𝔼 w, C.indicator (fun w => (0 : (Fin 0 → Bool) → ℝ) (select w)) w| ≤
      (2 : ℝ) ^ (-((0 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(d : ℝ) / 2 ^ p) :=
  patternTensorBound_of cubeBound p 0 M d 0 hp hd (by simp) (fun _ _ => by simp)
    (by rw [Nat.cast_zero, mul_zero]; positivity) C hC

end CommunicationComplexityChecks
