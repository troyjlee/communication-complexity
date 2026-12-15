import CommunicationComplexity
import CommunicationComplexityChecks.CubeRootRankPrediction

/-!
# Sanity checks for recursive prediction at one anchor

These examples test `CommunicationComplexity.Bounds.CubeRootRank.ObservationCompose` and
`CommunicationComplexity.Bounds.CubeRootRank.RecursivePrediction`:

* the definitions: the iterated observation at step `0` is the law of `Y`; the paper's
  parameters at `r = 8` are `k = 2·10⁴`, `D = 4·10⁴`, `L = 2`; `⌈log 2⌉ = 1`; for a list that
  consists of the anchor alone (`a = 0`) in dimension one, with `W = 1` and `σ = 1`, the
  recursion `IsAnchorRec` is satisfied by `F_0 = 1`, `F_i = 1 + ρ` for `i ≥ 1`
  (the minimum is `ρ z²`);
* **the pseudoinverse convention for a diagonal with zero entries** (`pinvDiag`, `residCost`):
  in dimension one with `W = k = ρ = 1`, `a_t = 0`, the recursion forces `F_1 = 1` for `σ = 0`
  (the coordinate is not charged) and `F_1 = 2` for `σ = 1` (the paper's setting), both
  sequences being supplied by `exists_isAnchorRec`; for a positive diagonal the residual cost is
  the one with the ordinary inverse;
* refinement needs nonnegative weights: for signed weights the averaged conditional variance
  can increase;
* least squares for `V = 0`: the projection is `0`;
* **concrete instances** in which all hypotheses are proved:
  the chain rule `mutualInfo_fiberCompose` for the diagonal law on two points;
  `condVar_refineObs_next_le`, `mutualInfo_recObs_le` and `condVar_recObs_le` for the two points
  `0`, `e` of `ℝ^1` with the uniform law (the instance of `CubeRootRankPrediction`);
  `exists_isAnchorRec`, `IsAnchorRec.recObs_bounds`, `recursivePrediction` and
  `recursivePrediction_sqrt` for `r = 2`, the uniform law on two points with `v = ±1` in
  dimension one, the list consisting of the anchor `s = 1`, `W = 1`, `σ = 1`, with the matrices
  `F_i` given by `exists_isAnchorRec` and the trace hypothesis proved from `tr F_1⁻¹ ≤ d = 1`.
  This instance is degenerate (the only anchor difference is zero and the transformed point is
  constant, so a constant observation satisfies both bounds);
* **a nondegenerate instance** (`Effective.observationRequired`): `r = 8`, two points of
  probabilities `1 - p`, `p` with `p = 1/1000001` in dimension two, a non-anchor row that
  disagrees with the anchor exactly on the rarer point, `W = 1`, `σ = 1`. Every hypothesis of
  `recursivePrediction_sqrt` is proved, and for the same instance the constant observation
  violates Part (b) strictly in the direction of the test `g = F^{1/2} a`.
-/

namespace CommunicationComplexityChecks.CubeRootRankRecursivePrediction

open Matrix CommunicationComplexity.CubeRootRank
open CommunicationComplexityChecks.CubeRootRankPrediction
open scoped InnerProductSpace MatrixOrder

/-! ### The definitions -/

/-- At step `0` the observation is constant and the joint law is the law of `Y`. -/
example (μ : Fin 2 → ℝ) (w : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)) (y : Fin 2) :
    recObs 2 μ w 1 0 y PUnit.unit = μ y := rfl

/-- The paper's parameters at `r = 8`: `k = 2·10⁴`, `D = 4·10⁴`, `L = 2`. -/
example : cubeK 8 = 2 * 10 ^ 4 ∧ cubeD 8 = 4 * 10 ^ 4 ∧ cubeL 8 = 2 := by
  have h : ((8 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hK : cubeK 8 = 2 * 10 ^ 4 := by rw [cubeK, h]; ring
  have hD : cubeD 8 = 4 * 10 ^ 4 := by rw [cubeD, hK]; norm_num
  exact ⟨hK, hD, by rw [cubeL, hD, hK]; norm_num⟩

/-- For `r = 2` there is one step: `⌈log 2⌉ = 1`. -/
theorem ceil_log_two : ⌈Real.log ((2 : ℕ) : ℝ)⌉₊ = 1 := by
  rw [Nat.ceil_eq_iff one_ne_zero]
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  norm_num
  constructor <;> linarith

/-- The list consisting of the anchor alone (`a = 0`), dimension one, `W = 1`, `σ = 1`: the
minimum is `ρ z²` and the recursion gives `F_0 = 1`, `F_i = 1 + ρ` for `i ≥ 1`. -/
example (k ρ : ℝ) :
    IsAnchorRec k ρ (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1) (fun (_ : Unit) _ => 0)
      (fun i => if i = 0 then 1 else (1 + ρ) • 1) := by
  have hN : ∀ F : Matrix (Fin 1) (Fin 1) ℝ,
      anchorGram (fun (_ : Unit) (_ : Fin 1) => (0 : ℝ)) F = 0 := fun F => by
    ext t t'
    rw [anchorGram_apply]
    simp [dotProduct]
  have htc : ∀ (F : Matrix (Fin 1) (Fin 1) ℝ) (c : Unit → ℝ),
      tensorCost k (fun (_ : Unit) (_ : Fin 1) => (0 : ℝ)) F c = 0 := fun F c => by
    simp [tensorCost, hN, dotProduct, mulVec, hpow_apply]
  refine ⟨by simp, fun i => ⟨by simp, fun z => ?_⟩⟩
  have hq : z ⬝ᵥ (if i + 1 = 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else (1 + ρ) • 1) *ᵥ z =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ z ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ z +
        ρ * (z 0) ^ 2 := by
    simp [dotProduct, smul_mulVec]
    ring
  have hres : ∀ c : Unit → ℝ,
      residCost (fun _ : Fin 1 => (1 : ℝ)) (fun (_ : Unit) _ => 0) c z = z 0 ^ 2 := fun c => by
    simp [residCost, pinvDiag]
  refine ⟨fun c => ?_, ⟨fun _ => 0, ?_⟩⟩
  · rw [hq, htc, hres, zero_add]
  · rw [hq, htc, hres, zero_add]

/-! ### The pseudoinverse convention for a diagonal with zero entries -/

namespace Diagonal

/-- The guarded pseudoinverse: `0` at a zero entry, the inverse elsewhere. -/
example : pinvDiag (fun _ : Unit => (0 : ℝ)) () = 0 ∧ pinvDiag (fun _ : Unit => (4 : ℝ)) () = 1 / 4 :=
  ⟨pinvDiag_of_eq_zero rfl, by rw [pinvDiag_of_ne_zero (by norm_num)]; norm_num⟩

/-- The list `a_t = 0` in dimension one. -/
def zeroList : Unit → Unit → ℝ := fun _ _ => 0

/-- With `a_t = 0` and `z = 1` the residual `z - ∑ c_t a_t` is `1` for every `c`. For `σ = 0` it
is not charged: the cost is `0`. -/
theorem residCost_sigma_zero (c : Unit → ℝ) :
    residCost (fun _ : Unit => (0 : ℝ)) zeroList c (fun _ => 1) = 0 :=
  residCost_zero zeroList c _

/-- For `σ = 1` the same residual is charged `1`, as in the paper. -/
theorem residCost_sigma_one (c : Unit → ℝ) :
    residCost (fun _ : Unit => (1 : ℝ)) zeroList c (fun _ => 1) = 1 := by
  simp [residCost, pinvDiag, zeroList]

/-- For a positive diagonal the cost is the paper's `‖Σ⁻¹ (z - ∑ c_t a_t)‖²` with the ordinary
inverse of the matrix `Σ`; here `Σ = diag(2, 4)`. -/
example (a : Unit → Fin 2 → ℝ) (c : Unit → ℝ) (z : Fin 2 → ℝ) :
    residCost ![2, 4] a c z =
      ((diagonal ![2, 4])⁻¹ *ᵥ (z - ∑ t, c t • a t)) ⬝ᵥ
        ((diagonal ![2, 4])⁻¹ *ᵥ (z - ∑ t, c t • a t)) :=
  residCost_eq_of_pos (fun α => by fin_cases α <;> simp) a c z

/-- In dimension one with `W = k = ρ = 1` and `a_t = 0`, the recursion at `z = 1` gives
`F_1 = 1 + residCost`. -/
theorem firstEntry {σ : ℝ} {x : ℝ}
    (hx : ∀ c : Unit → ℝ, residCost (fun _ : Unit => σ) zeroList c (fun _ => 1) = x)
    {F : ℕ → Matrix Unit Unit ℝ} (hF : IsAnchorRec 1 1 1 (fun _ => σ) zeroList F) :
    F 1 () () = 1 + x := by
  obtain ⟨c, hc⟩ := ((hF.2 0).2 (fun _ => 1)).2
  have hN : anchorGram zeroList (F 0) = 0 := by
    ext i j
    simp [anchorGram_apply, zeroList, dotProduct]
  have htc : tensorCost 1 zeroList (F 0) c = 0 := by
    simp [tensorCost, hN, hpow_apply, dotProduct, mulVec]
  simpa [htc, hx, dotProduct, mulVec] using hc

/-- **The convention is visible in the recursion.** `exists_isAnchorRec` accepts every diagonal.
For `σ = 0` the coordinate is not charged and the recursion forces `F_1 = 1`; for `σ = 1` (the
paper's setting, a positive diagonal) it forces `F_1 = 2`. By `IsAnchorRec.unique` these are the
values for every sequence satisfying the recursion. -/
theorem singular_and_regular :
    (∃ F : ℕ → Matrix Unit Unit ℝ,
      IsAnchorRec 1 1 1 (fun _ => 0) zeroList F ∧ F 1 () () = 1) ∧
    (∃ F : ℕ → Matrix Unit Unit ℝ,
      IsAnchorRec 1 1 1 (fun _ => 1) zeroList F ∧ F 1 () () = 2) := by
  constructor
  · obtain ⟨F, hF⟩ := exists_isAnchorRec (k := 1) (ρ := 1) zero_le_one zero_le_one
      (W := (1 : Matrix Unit Unit ℝ)) transpose_one (fun _ => 0) zeroList
    exact ⟨F, hF, by rw [firstEntry residCost_sigma_zero hF, add_zero]⟩
  · obtain ⟨F, hF⟩ := exists_isAnchorRec (k := 1) (ρ := 1) zero_le_one zero_le_one
      (W := (1 : Matrix Unit Unit ℝ)) transpose_one (fun _ => 1) zeroList
    exact ⟨F, hF, by rw [firstEntry residCost_sigma_one hF]; norm_num⟩

end Diagonal

/-! ### Hypotheses that are needed -/

/-- Signed weights of `(Y, U)` on a single fiber: `Pr[y, u = 0] = 1/2`, and the weight `-1/2` at
`(y, u) = (0, 1)`. -/
noncomputable def ρbad : Unit → Fin 2 → Fin 2 → ℝ :=
  fun _ y u => if u = 0 then 1 / 2 else if y = 0 then -1 / 2 else 0

/-- **Refinement needs nonnegative weights**: for the signed weights `ρbad` and the indicator
of `y = 0` the averaged conditional variance given `(Z, U)` is `1/4`, and given `Z` it is `0`.
-/
example :
    ¬ condVar (fiberCompose ρbad) (fun y : Fin 2 => if y = 0 then (1 : ℝ) else 0) ≤
      condVar (fun y z => ∑ u, ρbad z y u) (fun y : Fin 2 => if y = 0 then (1 : ℝ) else 0) := by
  simp only [condVar, fiberCompose, ρbad, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton]
  norm_num

/-- Least squares for `V = 0`: `min_c ‖b - 0 c‖² = ‖b‖²`, so `b^T (1 - P) b = ‖b‖²`. -/
example (b : Fin 2 → ℝ) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, Pᵀ = P ∧ b ⬝ᵥ (1 - P) *ᵥ b = b ⬝ᵥ b := by
  obtain ⟨P, hPt, -, hP⟩ := exists_proj_leastSquares (0 : Matrix (Fin 2) (Fin 1) ℝ)
  obtain ⟨c, hc⟩ := hP b
  exact ⟨P, hPt, by rw [← hc]; simp⟩

/-! ### Concrete instances: composition of observations -/

/-- The chain rule for the diagonal law on two points over a trivial `Z`; the hypothesis
(nonnegative weights) is proved. -/
example :
    mutualInfo (fiberCompose fun (_ : Unit) (y u : Fin 2) => if y = u then (1 / 2 : ℝ) else 0) =
      mutualInfo (fun (y : Fin 2) (_ : Unit) =>
        ∑ u : Fin 2, if y = u then (1 / 2 : ℝ) else 0) +
      ∑ _z : Unit, (∑ y : Fin 2, ∑ u : Fin 2, if y = u then (1 / 2 : ℝ) else 0) *
        mutualInfo (fun y u : Fin 2 =>
          (∑ y' : Fin 2, ∑ u' : Fin 2, if y' = u' then (1 / 2 : ℝ) else 0)⁻¹ *
            if y = u then (1 / 2 : ℝ) else 0) :=
  mutualInfo_fiberCompose fun _ y u => by split_ifs <;> norm_num

/-- The joint law of `(Y, Z)` with `Z` constant, for the two points `0`, `e` of `ℝ^1`. -/
noncomputable def π2 : Fin 2 → Unit → ℝ := fun y _ => μ2 y

theorem π2_nonneg (y : Fin 2) (z : Unit) : 0 ≤ π2 y z := isLaw_μ2.1 y

/-- The averaged posterior covariance of `w2` given the constant observation is at most
`(1/4) I`. -/
theorem condVar_π2_le (u : EuclideanSpace ℝ (Fin 1)) :
    condVar π2 (fun y => ⟪u, w2 y⟫_ℝ) ≤ 1 / 4 * ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [condVar, π2, μ2, w2, euclideanSpace_inner_eq_sum, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
  norm_num
  nlinarith [sq_nonneg (u 0)]

theorem cubicNormSq_g2 : cubicNormSq (fun _ : Unit => (1 : ℝ)) g2 = 1 := by
  simp only [cubicNormSq, Finset.univ_unique, Finset.sum_singleton, euclideanSpace_inner_eq_sum,
    g2_apply]
  norm_num

/-- One step of the recursion for the conditional variance, all hypotheses proved: the test
`g = e`, `c = 1`, `E = 1/4`, `L = 1`, `f' = ⟨g, w⟩` and `δ = 0`. The bound is `8 · (1/4) · 1 = 2`.
-/
example :
    condVar (refineObs (dyadicBin 2 w2 1) π2 w2 1)
      (fun y => ⟪∑ j, (1 : ℝ) • g2 j, w2 y⟫_ℝ) ≤ 2 := by
  have h := condVar_refineObs_next_le (dyadicBin 2 w2 1) π2_nonneg w2 one_pos g2 (fun _ => 1)
    g2_binary condVar_π2_le (fun y => ⟪∑ j, (1 : ℝ) • g2 j, w2 y⟫_ℝ) (δ := 0) (by simp)
  rw [cubicNormSq_g2] at h
  refine h.trans ?_
  norm_num

/-- The information after three steps with the same points at every step, all hypotheses
proved (`r = 2`, `L = 1`, `D = 1`). -/
example :
    mutualInfo (recObs 2 μ2 (fun _ => w2) 1 3) ≤
      ((3 : ℕ) : ℝ) * (28 * (1 + 1 / 1) * Real.log (2 * ((2 : ℕ) : ℝ)) ^ 2) := by
  refine mutualInfo_recObs_le (r := 2) le_rfl isLaw_μ2 (by simp) (by simp) (fun _ => w2)
    (fun _ y => (norm_w2_le y).trans (by norm_num)) le_rfl (fun _ => ?_) 3
  calc ∑ y, μ2 y * ‖w2 y‖ ^ 2 ≤ ∑ y, μ2 y * 1 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (pow_le_one₀ (norm_nonneg _) (norm_w2_le y)) (isLaw_μ2.1 y)
    _ = 1 := by simp [μ2]

/-- The iteration of the covariance bound in a degenerate instance with all hypotheses proved:
no tests, all vectors zero, `E_0 = κ = δ = 0`. -/
example (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) :
    condVar (recObs 2 μ2 (fun _ _ => (0 : EuclideanSpace ℝ (Fin 1))) 1 n)
      (fun _ => ⟪u, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ) ≤ 0 := by
  have h := condVar_recObs_le (r := 2) (J := Empty) isLaw_μ2.1
    (fun _ _ => (0 : EuclideanSpace ℝ (Fin 1))) one_pos (fun _ j => j.elim)
    (fun _ j => j.elim) (E₀ := 0) (κ := 0) (δ := 0) le_rfl le_rfl le_rfl (by simp)
    (fun _ _ => ⟨fun j => j.elim, by simp [cubicNormSq], by simp⟩) n u
  simpa using h

/-! ### A concrete instance of the lemma -/

/-- The vectors `v = ±1` in dimension one. -/
noncomputable def v2 : Fin 2 → Fin 1 → ℝ := fun y _ => if y = 0 then 1 else -1

/-- The list consisting of the anchor `s = 1`. -/
noncomputable def s2 : Unit → Fin 1 → ℝ := fun _ _ => 1

theorem moment_v2 : moment μ2 v2 = 1 := by
  ext i j
  have hi := Subsingleton.elim i 0
  have hj := Subsingleton.elim j 0
  subst hi hj
  simp [moment, Matrix.sum_apply, vecMulVec_apply, Fin.sum_univ_two, μ2, v2]
  norm_num

theorem v2_sq_le (y : Fin 2) : v2 y ⬝ᵥ v2 y ≤ (((2 : ℕ) : ℝ) ^ 10) ^ 2 := by
  simp only [v2, dotProduct, Fin.sum_univ_one]
  split_ifs <;> norm_num

theorem s2_sign (t : Unit) (y : Fin 2) : s2 t ⬝ᵥ v2 y = 1 ∨ s2 t ⬝ᵥ v2 y = -1 := by
  simp only [s2, v2, dotProduct, Fin.sum_univ_one, one_mul]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sigma_one (α : Fin 1) : 0 < (fun _ : Fin 1 => (1 : ℝ)) α ∧
    (fun _ : Fin 1 => (1 : ℝ)) α ≤ 1 :=
  ⟨one_pos, le_rfl⟩

/-- The matrices `F_i` exist in the instance (`k`, `ρ` as in the paper for `r = 2`). -/
theorem exists_F2 : ∃ F : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
    IsAnchorRec (cubeK 2) (((2 : ℕ) : ℝ) ^ 10) 1 (fun _ => 1) (anchorVec s2 ()) F :=
  exists_isAnchorRec (le_trans zero_le_one (cube_params (r := 2) (by norm_num)).1)
    (by positivity) transpose_one _ _

/-- The trace hypothesis holds in the instance: `tr F_1⁻¹ ≤ d = 1 ≤ D`. -/
theorem trace_F2_le {F : ℕ → Matrix (Fin 1) (Fin 1) ℝ}
    (hF : IsAnchorRec (cubeK 2) (((2 : ℕ) : ℝ) ^ 10) 1 (fun _ => 1) (anchorVec s2 ()) F) :
    (F 1)⁻¹.trace ≤ cubeD 2 := by
  obtain ⟨hK, hL, hDL, -⟩ := cube_params (r := 2) (by norm_num)
  have h1 := hF.trace_inv_le_card (le_trans zero_le_one hK) (by positivity) le_rfl 1
  have h2 : cubeD 2 = cubeK 2 * cubeL 2 := by
    rw [← hDL, div_mul_cancel₀]
    linarith
  have h3 : (1 : ℝ) ≤ cubeK 2 * cubeL 2 := by nlinarith
  simp only [Fintype.card_fin, Nat.cast_one] at h1
  linarith

/-- **The lemma in the instance, all hypotheses proved**: `r = 2`, the uniform law on two points,
`v = ±1`, the anchor alone, `W = 1`, `σ = 1`, arbitrary roots `R_i` of the matrices `F_i` of the
recursion. -/
example : ∃ F : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
    IsAnchorRec (cubeK 2) (((2 : ℕ) : ℝ) ^ 10) 1 (fun _ => 1) (anchorVec s2 ()) F ∧
    ∀ R : ℕ → Matrix (Fin 1) (Fin 1) ℝ, (∀ i, (R i)ᵀ * R i = F i) →
      mutualInfo (recObs 2 μ2 (fun i => anchorPoint s2 () v2 (R (i + 1))) (cubeL 2)
          ⌈Real.log ((2 : ℕ) : ℝ)⌉₊) ≤ 112 * cubeK 2 * Real.log (2 * ((2 : ℕ) : ℝ)) ^ 3 ∧
        ∀ u : EuclideanSpace ℝ (Fin 1),
          condVar (recObs 2 μ2 (fun i => anchorPoint s2 () v2 (R (i + 1))) (cubeL 2)
              ⌈Real.log ((2 : ℕ) : ℝ)⌉₊)
              (fun y => ⟪u, anchorPoint s2 () v2 (R (⌈Real.log ((2 : ℕ) : ℝ)⌉₊ + 1)) y⟫_ℝ) ≤
            4 / ((2 : ℕ) : ℝ) ^ 10 * ‖u‖ ^ 2 := by
  obtain ⟨F, hF⟩ := exists_F2
  exact ⟨F, hF, fun R hR => recursivePrediction (r := 2) le_rfl isLaw_μ2 (by simp) (by simp)
    moment_v2 v2_sq_le s2_sign le_rfl sigma_one hF hR (trace_F2_le hF)⟩

/-- The same with the positive square roots `R_i = F_i^{1/2}`. -/
example : ∃ F : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
    IsAnchorRec (cubeK 2) (((2 : ℕ) : ℝ) ^ 10) 1 (fun _ => 1) (anchorVec s2 ()) F ∧
    ∀ u : EuclideanSpace ℝ (Fin 1),
      condVar (recObs 2 μ2 (fun i => anchorPoint s2 () v2 (CFC.sqrt (F (i + 1)))) (cubeL 2)
          ⌈Real.log ((2 : ℕ) : ℝ)⌉₊)
          (fun y => ⟪u, anchorPoint s2 () v2
            (CFC.sqrt (F (⌈Real.log ((2 : ℕ) : ℝ)⌉₊ + 1))) y⟫_ℝ) ≤
        4 / ((2 : ℕ) : ℝ) ^ 10 * ‖u‖ ^ 2 := by
  obtain ⟨F, hF⟩ := exists_F2
  exact ⟨F, hF, (recursivePrediction_sqrt (r := 2) le_rfl isLaw_μ2 (by simp) (by simp)
    moment_v2 v2_sq_le s2_sign le_rfl sigma_one hF (trace_F2_le hF)).2⟩

/-- The general-parameter form in the instance, all hypotheses proved: `k = ρ = L = D = 1` and
three steps. Here `q = 8`, so the covariance bound is `8³ + 2 (1 + 8 + 64) = 658`. -/
example : ∃ F : ℕ → Matrix (Fin 1) (Fin 1) ℝ,
    IsAnchorRec 1 1 1 (fun _ => 1) (anchorVec s2 ()) F ∧
    ∀ R : ℕ → Matrix (Fin 1) (Fin 1) ℝ, (∀ i, (R i)ᵀ * R i = F i) →
      ∀ u : EuclideanSpace ℝ (Fin 1),
        condVar (recObs 2 μ2 (fun i => anchorPoint s2 () v2 (R (i + 1))) 1 3)
            (fun y => ⟪u, anchorPoint s2 () v2 (R (3 + 1)) y⟫_ℝ) ≤ 658 * ‖u‖ ^ 2 := by
  obtain ⟨F, hF⟩ := exists_isAnchorRec (k := 1) (ρ := 1) zero_le_one zero_le_one
    (W := (1 : Matrix (Fin 1) (Fin 1) ℝ)) transpose_one (fun _ => 1) (anchorVec s2 ())
  refine ⟨F, hF, fun R hR u => ?_⟩
  have hD : (F 1)⁻¹.trace ≤ 1 := by
    have h1 := hF.trace_inv_le_card zero_le_one zero_le_one le_rfl 1
    simpa using h1
  have h := (hF.recObs_bounds (r := 2) le_rfl isLaw_μ2 (by simp) (by simp) moment_v2 v2_sq_le
    s2_sign one_pos one_pos le_rfl sigma_one hR (L := 1) le_rfl hD 3).2 u
  refine h.trans (le_of_eq ?_)
  simp [Finset.sum_range_succ]
  norm_num

/-! ### A nondegenerate instance: the observation is needed for Part (b) -/

namespace Effective

/-- The probability of the rarer point. -/
noncomputable def p : ℝ := 1 / 1000001

/-- The law: probabilities `1 - p` and `p`. -/
noncomputable def μ : Fin 2 → ℝ := ![1 - p, p]

/-- The vectors `v_y ∈ ℝ²`, normalized so that `E[v v^T] = I`. -/
noncomputable def v : Fin 2 → Fin 2 → ℝ := ![![1, -1 / 1000], ![-1, -1000]]

/-- The anchor `s_0` and a second row `s_1` which disagrees with it exactly on the rarer point
`y = 1`. -/
noncomputable def s : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1 - 2 * p, -2000 * p]]

/-- The nonzero anchor difference `a_1 = (s_0 - s_1) / 2`. -/
noncomputable def b : Fin 2 → ℝ := anchorVec s 0 1

/-- The coefficients representing `b` exactly: `∑_t c_t a_t = a_1`. -/
noncomputable def c : Fin 2 → ℝ := ![0, 1]

theorem isLaw_μ : IsLaw μ := by
  constructor
  · intro y
    fin_cases y <;> norm_num [μ, p]
  · norm_num [μ, p, Fin.sum_univ_two]

theorem moment_v : moment μ v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [moment, Matrix.sum_apply, vecMulVec_apply,
    μ, p, v, Fin.sum_univ_two, one_apply]

theorem s_sign (t y : Fin 2) : s t ⬝ᵥ v y = 1 ∨ s t ⬝ᵥ v y = -1 := by
  fin_cases t <;> fin_cases y <;> norm_num [s, v, p, dotProduct, Fin.sum_univ_two]

theorem v_sq_le (y : Fin 2) : v y ⬝ᵥ v y ≤ (((8 : ℕ) : ℝ) ^ 10) ^ 2 := by
  fin_cases y <;> norm_num [v, dotProduct, Fin.sum_univ_two]

theorem cubeK_eight : cubeK 8 = 20000 := by
  have hx : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  norm_num [cubeK, hx]

/-- The disagreement probability: `‖a_1‖² = p`. -/
theorem b_sq : b ⬝ᵥ b = p := by
  norm_num [b, anchorVec, s, p, dotProduct, Fin.sum_univ_two]

theorem tensorCost_c (A : Matrix (Fin 2) (Fin 2) ℝ) :
    tensorCost (cubeK 8) (anchorVec s 0) A c =
      20000 * (b ⬝ᵥ A *ᵥ b) ^ 2 + 20000 ^ 2 * (b ⬝ᵥ A *ᵥ b) ^ 3 := by
  simp only [tensorCost, cubeK_eight]
  have term (m : ℕ) : c ⬝ᵥ hpow (anchorGram (anchorVec s 0) A) m *ᵥ c = (b ⬝ᵥ A *ᵥ b) ^ m := by
    unfold dotProduct
    simp [c, Fin.sum_univ_two, hpow_apply, mulVec, dotProduct, anchorGram_apply, b]
  rw [term, term]

/-- The trial `c` has no residual at `z = a_1`. -/
theorem residCost_c : residCost (fun _ => 1) (anchorVec s 0) c b = 0 := by
  simp [residCost, Fin.sum_univ_two, c, b]

/-- The recursion of the instance: the paper's `k`, `ρ = r^{10}` for `r = 8`, `W = 1`, `σ = 1`. -/
def RecP (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  IsAnchorRec (cubeK 8) (((8 : ℕ) : ℝ) ^ 10) (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 1)
    (anchorVec s 0) F

/-- `a_1^T F_i a_1 ≤ 2p` at every depth: use the trial `c`, whose tensor costs stay small because
the disagreement probability `p` is small. -/
theorem gram_le {F : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hF : RecP F) (i : ℕ) :
    b ⬝ᵥ (F i) *ᵥ b ≤ 2 * p := by
  induction i with
  | zero =>
    rw [hF.1, Matrix.one_mul, one_mulVec, b_sq]
    norm_num [p]
  | succ i ih =>
    have nonneg := dotProduct_mulVec_nonneg_of_nonneg
      (hF.nonneg (by rw [cubeK_eight]; norm_num) (by positivity) transpose_one i) b
    have step := ((hF.2 i).2 b).1 c
    rw [one_mulVec, b_sq, tensorCost_c, residCost_c, mul_zero, add_zero] at step
    refine step.trans ?_
    calc p + (20000 * (b ⬝ᵥ F i *ᵥ b) ^ 2 + 20000 ^ 2 * (b ⬝ᵥ F i *ᵥ b) ^ 3) ≤
          p + (20000 * (2 * p) ^ 2 + 20000 ^ 2 * (2 * p) ^ 3) := by gcongr
      _ ≤ 2 * p := by norm_num [p]

/-- `‖g‖² = a_1^T F a_1` for the test `g = R a_1`, `R^T R = F`. -/
theorem norm_sq_anchorTest (R : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖anchorTest s 0 R 1‖ ^ 2 = b ⬝ᵥ (Rᵀ * R) *ᵥ b := by
  rw [norm_sq_eq_dotProduct, ← mulVec_mulVec, dotProduct_mulVec _ Rᵀ, vecMul_transpose]
  rfl

/-- The variance under the constant observation, at any root: `⟨g, w⟩` is the indicator of the
rarer point, a Bernoulli variable of parameter `p` and variance `p (1 - p)`. -/
theorem condVar_const {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : IsUnit R.det) :
    condVar (fun (y : Fin 2) (_ : Unit) => μ y)
      (fun y => ⟪anchorTest s 0 R 1, anchorPoint s 0 v R y⟫_ℝ) = p * (1 - p) := by
  simp only [condVar, inner_anchorTest_anchorPoint s 0 v hR]
  norm_num [μ, p, v, s, anchorVec, dotProduct, Fin.sum_univ_two]

/-- **A nondegenerate instance of the lemma.** For `r = 8` and the two-point instance above
(with a non-anchor row), every hypothesis of `recursivePrediction_sqrt` is proved, so the
observation `Z` of the lemma satisfies Parts (a) and (b). For the same instance the constant
observation violates Part (b) strictly: in the direction `g = F_{j_*}^{1/2} a_1`,
`4 r^{-10} ‖g‖² ≤ 8 r^{-10} p < p (1 - p) = Var(⟨g, w_{j_*}⟩)`. So Part (b) is not vacuous here:
the observation has to be informative. -/
theorem observationRequired :
    ∃ F : ℕ → Matrix (Fin 2) (Fin 2) ℝ, RecP F ∧
      let n := ⌈Real.log ((8 : ℕ) : ℝ)⌉₊
      let w := fun i => anchorPoint s 0 v (CFC.sqrt (F (i + 1)))
      let π := recObs 8 μ w (cubeL 8) n
      mutualInfo π ≤ 112 * cubeK 8 * Real.log (2 * ((8 : ℕ) : ℝ)) ^ 3 ∧
        (∀ h : EuclideanSpace ℝ (Fin 2),
          condVar π (fun y => ⟪h, w n y⟫_ℝ) ≤ 4 / ((8 : ℕ) : ℝ) ^ 10 * ‖h‖ ^ 2) ∧
        ∃ g : EuclideanSpace ℝ (Fin 2), 4 / ((8 : ℕ) : ℝ) ^ 10 * ‖g‖ ^ 2 <
          condVar (fun (y : Fin 2) (_ : Unit) => μ y) (fun y => ⟪g, w n y⟫_ℝ) := by
  have hk : 0 ≤ cubeK 8 := by rw [cubeK_eight]; norm_num
  have hρ : (0 : ℝ) ≤ ((8 : ℕ) : ℝ) ^ 10 := by positivity
  obtain ⟨F, hF⟩ := exists_isAnchorRec hk hρ (W := (1 : Matrix (Fin 2) (Fin 2) ℝ)) transpose_one
    (fun _ => 1) (anchorVec s 0)
  have hD : (F 1)⁻¹.trace ≤ cubeD 8 := by
    refine (hF.trace_inv_le_card hk hρ le_rfl 1).trans ?_
    norm_num [cubeD, cubeK_eight]
  have bound := recursivePrediction_sqrt (r := 8) (by decide) isLaw_μ (by decide) (by decide)
    moment_v v_sq_le s_sign le_rfl (fun _ => ⟨one_pos, le_rfl⟩) hF hD
  let j := ⌈Real.log ((8 : ℕ) : ℝ)⌉₊ + 1
  let R := CFC.sqrt (F j)
  have pd := hF.posDef hk hρ le_rfl j
  have hroot : Rᵀ * R = F j := transpose_sqrt_mul_sqrt pd.posSemidef.nonneg
  have unit := isUnit_det_of_transpose_mul_self hroot pd
  refine ⟨F, hF, bound.1, bound.2, anchorTest s 0 R 1, ?_⟩
  change 4 / ((8 : ℕ) : ℝ) ^ 10 * ‖anchorTest s 0 R 1‖ ^ 2 <
    condVar (fun (y : Fin 2) (_ : Unit) => μ y)
      (fun y => ⟪anchorTest s 0 R 1, anchorPoint s 0 v R y⟫_ℝ)
  rw [condVar_const unit, norm_sq_anchorTest, hroot]
  calc 4 / ((8 : ℕ) : ℝ) ^ 10 * (b ⬝ᵥ F j *ᵥ b) ≤ 4 / ((8 : ℕ) : ℝ) ^ 10 * (2 * p) :=
        mul_le_mul_of_nonneg_left (gram_le hF j) (by positivity)
    _ < _ := by norm_num [p]

end Effective

end CommunicationComplexityChecks.CubeRootRankRecursivePrediction
