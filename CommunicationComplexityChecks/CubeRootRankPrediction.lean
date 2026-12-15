import CommunicationComplexity

/-!
# Sanity checks for the single observation (prediction at one anchor)

These examples test `CommunicationComplexity.Bounds.CubeRootRank.Prediction` and
`CommunicationComplexity.Bounds.CubeRootRank.PredictionInformation`:

* the definitions: the conditional variance of a function of `Z` given `Z` is zero and that of
  `f(Y)` given an independent `Z` is the variance; the mutual information of a product law is
  zero and that of the diagonal law on two points is `log 2`; a vector below `κ · 0²` is zero;
* the commutator estimate needs positive semidefiniteness: `R = diag(1, -1)`, `F` the swap and
  `E = 0` satisfy the other hypotheses and violate the conclusion;
* the marginal identity needs nonnegative weights: for the weight `-1` on one point the
  coupling is zero;
* for one point of weight one the coupling is the point mass;
* **a concrete instance**: two points `0` and `e` of `ℝ^1` with the uniform law, `L = 1`, the
  single binary test `g = e`, `c = 1`, `m = 0`. All hypotheses of Part (b)
  (`condVar_obsCoupling_le`, `condVar_binCoupling_le` with the dyadic bins) and of Part (a)
  (`mutualInfo_dyadic_le` with `r = 2`) are proved, and the bounds are evaluated:
  the conditional variance is at most `2` and the information at most `42 log² 4`.
-/

namespace CommunicationComplexityChecks.CubeRootRankPrediction

open Matrix CommunicationComplexity.CubeRootRank
open scoped InnerProductSpace MatrixOrder

/-! ### The definitions -/

/-- `Z = Y` uniform on two points: the conditional variance vanishes. -/
example (f : Fin 2 → ℝ) :
    condVar (fun y z : Fin 2 => if y = z then (1 / 2 : ℝ) else 0) f = 0 := by
  simp only [condVar, Fin.sum_univ_two]
  norm_num

/-- `Z` constant, `Y` uniform on two points: the conditional variance is the variance. -/
example (f : Fin 2 → ℝ) :
    condVar (fun (_ : Fin 2) (_ : Unit) => (1 / 2 : ℝ)) f = (f 0 - f 1) ^ 2 / 4 := by
  simp only [condVar, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
  ring

/-- A product law has mutual information zero. -/
example : mutualInfo (fun (_ _ : Fin 2) => (1 / 4 : ℝ)) = 0 := by
  simp only [mutualInfo, Fin.sum_univ_two]
  norm_num

/-- The diagonal law on two points has mutual information `log 2`. -/
example : mutualInfo (fun y z : Fin 2 => if y = z then (1 / 2 : ℝ) else 0) = Real.log 2 := by
  simp only [mutualInfo, Fin.sum_univ_two]
  norm_num
  ring

/-- A vector below a multiple of the square of the zero matrix is zero. -/
example (h : Fin 2 → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hle : vecMulVec h h ≤ κ • ((0 : Matrix (Fin 2) (Fin 2) ℝ) * 0)) : h = 0 := by
  obtain ⟨e, he, -⟩ := exists_mulVec_eq_of_vecMulVec_le_sq (R := 0) isHermitian_zero hκ hle
  rw [← he, zero_mulVec]

/-! ### Hypotheses that are needed -/

/-- The indefinite matrix `diag(1, -1)`. -/
def Rm : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The swap matrix. -/
def Fm : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The commutator estimate fails for the indefinite `R = diag(1, -1)`: with `F` the swap and
`E = 0` the matrix `R² F + R E = F` is symmetric, while `‖R F - F R‖_HS² = 8 > 0`. -/
example :
    Fmᵀ = Fm ∧ (Rm * Rm * Fm + Rm * 0)ᵀ = Rm * Rm * Fm + Rm * 0 ∧
      ¬ (∑ i, ∑ j, (Rm * Fm - Fm * Rm) i j ^ 2 ≤
        2 * ∑ i, ∑ j, (0 : Matrix (Fin 2) (Fin 2) ℝ) i j ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Fm]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Rm, Fm]
  · simp only [Rm, Fm, Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
    norm_num

/-- The marginal identity fails for a negative weight: the coupling of the weight `-1` on one
point is zero. -/
example : ∑ y, obsCoupling (fun _ : Unit => (-1 : ℝ)) (fun _ => (0 : ℝ)) 1 () y ≠ -1 := by
  have hK : obsKernel (fun _ : Unit => (-1 : ℝ)) (fun _ => (0 : ℝ)) 1 = 0 := by
    ext x y
    rw [obsKernel_apply, Real.sqrt_eq_zero_of_nonpos (by norm_num)]
    simp
  simp [obsCoupling, obsRoot, hK]

/-- One point of weight one: the coupling is the point mass. -/
example (w : Unit → ℝ) : obsCoupling (fun _ : Unit => (1 : ℝ)) w 1 () () = 1 := by
  have h := sum_obsCoupling (μ := fun _ : Unit => (1 : ℝ)) w one_pos (x := ()) zero_le_one
  simpa using h

/-! ### A concrete instance -/

/-- The uniform law on two points. -/
noncomputable def μ2 : Fin 2 → ℝ := fun _ => 1 / 2

/-- The points `0` and `e` of `ℝ^1`. -/
noncomputable def w2 : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun y => WithLp.toLp 2 fun _ => if y = 1 then 1 else 0

/-- The single test vector `g = e`. -/
noncomputable def g2 : Unit → EuclideanSpace ℝ (Fin 1) := fun _ => WithLp.toLp 2 fun _ => 1

theorem g2_apply (j : Unit) (k : Fin 1) : g2 j k = 1 := rfl

theorem isLaw_μ2 : IsLaw μ2 := ⟨fun _ => by simp [μ2], by simp [μ2]⟩

theorem inner_g2_w2 (j : Unit) (y : Fin 2) : ⟪g2 j, w2 y⟫_ℝ = if y = 1 then 1 else 0 := by
  simp [euclideanSpace_inner_eq_sum, g2, w2]

/-- The test is binary on the two points. -/
theorem g2_binary (j : Unit) (y : Fin 2) : ⟪g2 j, w2 y⟫_ℝ = 0 ∨ ⟪g2 j, w2 y⟫_ℝ = 1 := by
  rw [inner_g2_w2]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem norm_w2_le (y : Fin 2) : ‖w2 y‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.2 ?_ |>.trans_eq rfl
  simp only [w2, Fin.sum_univ_one]
  split_ifs <;> simp

/-- The right-hand side of Part (b) in the instance: `4 L² E[‖X(w_Y - m, ·, ·)‖_HS²] = 2`. -/
theorem rhs_eq_two :
    4 * (1 : ℝ) ^ 2 * ∑ y, μ2 y * ∑ k, ∑ l,
      cubicContract (fun _ : Unit => (1 : ℝ)) g2 (w2 y - 0) k l ^ 2 = 2 := by
  simp only [cubicContract_apply, sub_zero, inner_g2_w2, g2_apply, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton, μ2]
  norm_num

/-- Part (b) for the auxiliary channel, all hypotheses proved. -/
example :
    condVar (obsCoupling μ2 w2 1) (fun y => ⟪∑ j, (1 : ℝ) • g2 j, w2 y⟫_ℝ) ≤ 2 := by
  have h := condVar_obsCoupling_le isLaw_μ2.1 w2 one_pos g2 (fun _ => 1) g2_binary 0
  rwa [rhs_eq_two] at h

/-- Part (b) for the observation with the dyadic bins, all hypotheses proved. -/
example :
    condVar (binCoupling (dyadicBin 2 w2 1) μ2 w2 1)
      (fun y => ⟪∑ j, (1 : ℝ) • g2 j, w2 y⟫_ℝ) ≤ 2 := by
  have h := condVar_binCoupling_le (dyadicBin 2 w2 1) isLaw_μ2.1 w2 one_pos g2 (fun _ => 1)
    g2_binary 0
  rwa [rhs_eq_two] at h

/-- Both marginals of the coupling in the instance. -/
example (x : Fin 2) : ∑ y, obsCoupling μ2 w2 1 x y = 1 / 2 :=
  sum_obsCoupling w2 one_pos (isLaw_μ2.1 x)

example (p : Fin (20 * 2 + 1) × Fin 2) :
    ∑ x, binCoupling (dyadicBin 2 w2 1) μ2 w2 1 x p =
      binWeight (dyadicBin 2 w2 1) μ2 p.1 p.2 :=
  sum_binCoupling_left _ isLaw_μ2.1 w2 one_pos p.1 p.2

/-- Part (a) with `r = 2`, all hypotheses proved: two points, dimension one, norms at most one,
`L = 1`. Here `E[‖w‖²] = 1/2`, so the bound is `28 · (3/2) · log² 4 = 42 log² 4`. -/
example :
    mutualInfo (binCoupling (dyadicBin 2 w2 1) μ2 w2 1) ≤ 42 * Real.log 4 ^ 2 := by
  have h := mutualInfo_dyadic_le (r := 2) le_rfl isLaw_μ2 (by simp) (by simp) w2
    (fun y => (norm_w2_le y).trans (by norm_num)) (L := 1) le_rfl
  have hE : ∑ y, μ2 y * ‖w2 y‖ ^ 2 = 1 / 2 := by
    have h0 : ‖w2 0‖ = 0 := by
      have : w2 0 = 0 := by
        ext i
        simp [w2]
      rw [this, norm_zero]
    have h1 : ‖w2 1‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [w2]
    simp only [Fin.sum_univ_two, h0, h1, μ2]
    norm_num
  rw [hE] at h
  norm_num at h
  linarith

/-- The exceptional mass vanishes for `P = 1` on one point of weight one (`π = 1 ≤ 4`). -/
example (w : Unit → ℝ) : excMass (fun _ : Unit => (1 : ℝ)) w 1 1 = 0 := by
  have h := sum_obsCoupling (μ := fun _ : Unit => (1 : ℝ)) w one_pos (x := ()) zero_le_one
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  simp [excMass, h]

/-! ### The coupling of the observation is the coupling of the comparison of anchors -/

/-- Across `obsCoupling_eq_coupling`, the marginal identity of the observation
(`sum_obsCoupling`) is that of the coupling of `ProjectionOverlap.lean` at `c = 1 / (2L)`. -/
example {Y : Type*} [Fintype Y] [DecidableEq Y] {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y)
    (w : Y → EuclideanSpace ℝ (Fin 2)) {L : ℝ} (hL : 0 < L) (x : Y) :
    ∑ y, coupling μ (1 / (2 * L)) w x y = μ x := by
  rw [← obsCoupling_eq_coupling]
  exact sum_obsCoupling w hL (hμ x)

/-- The same identity from the other side: `sum_coupling_right` at `c = 1 / (2L)`, read as a
statement about `obsCoupling`. -/
example {Y : Type*} [Fintype Y] [DecidableEq Y] {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y)
    (w : Y → EuclideanSpace ℝ (Fin 2)) {L : ℝ} (hL : 0 < L) (x : Y) :
    ∑ y, obsCoupling μ w L x y = μ x := by
  rw [obsCoupling_eq_coupling]
  exact sum_coupling_right hμ (by positivity) w x

end CommunicationComplexityChecks.CubeRootRankPrediction
