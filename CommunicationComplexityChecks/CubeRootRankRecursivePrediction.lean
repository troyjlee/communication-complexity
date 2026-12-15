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
    simp [residCost]
  refine ⟨fun c => ?_, ⟨fun _ => 0, ?_⟩⟩
  · rw [hq, htc, hres, zero_add]
  · rw [hq, htc, hres, zero_add]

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

end CommunicationComplexityChecks.CubeRootRankRecursivePrediction
