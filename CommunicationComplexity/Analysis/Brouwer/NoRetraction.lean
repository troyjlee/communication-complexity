import CommunicationComplexity.Analysis.Brouwer.Statements
import CommunicationComplexity.Analysis.Brouwer.DetPolynomial
import CommunicationComplexity.Analysis.Brouwer.Perturbation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# No `C¹` retraction of the ball onto the sphere

Step 3 of the analytic proof of Brouwer's fixed-point theorem (`Statements.lean`): in a
finite-dimensional real inner product space `E`, no map `F`, `C¹` on an open set containing the
closed unit ball `B`, maps `B` into the unit sphere and fixes the sphere pointwise
(`noC1Retraction`).

The proof is the volume argument. Let `A x = DF(x) - 1`.

* `det DF(x) = 0` on `B` (`det_eq_zero_of_norm_eq_one`): differentiating `‖F‖² = 1` on the open
  ball gives `⟪F x, DF(x) v⟫ = 0` for all `v`, so `F x ≠ 0` is not in the range of `DF(x)`; by
  continuity this extends to the closed ball.
* `w = F - id` is Lipschitz on `B` (bounded derivative) and vanishes on the sphere, so its
  extension `W` by zero is Lipschitz on `E`. For `0 < t ≤ t₀`, `x ↦ x + t • W x` is injective
  and maps `B` onto `B` (`Perturbation.lean`), and on `B` it is `x ↦ x + t • (F x - x)`, with
  derivative `1 + t • A x` of positive determinant. The change of variables formula gives
  `∫_B det (1 + t • A x) dx = vol B`.
* `t ↦ ∫_B det (1 + t • A x) dx` is a polynomial of degree at most `dim E`
  (`DetPolynomial.lean`), so it equals `vol B > 0` at `t = 1` too. But `1 + A x = DF(x)` has
  determinant zero on `B`.

The proof uses an additive Haar measure on `E` (with the Borel σ-algebra); the statement does
not mention measures.
-/

namespace CommunicationComplexity.Brouwer

open Metric Set MeasureTheory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **`det DF = 0` where `‖F‖ = 1`.** If `‖F y‖ = 1` for all `y` near `x` and `F` has derivative
`F'` at `x`, then `det F' = 0`: the derivative of `‖F‖²` gives `⟪F x, F' v⟫ = 0` for every `v`,
so the unit vector `F x` is not in the range of `F'`. -/
theorem det_eq_zero_of_norm_eq_one [FiniteDimensional ℝ E] {F : E → E} {F' : E →L[ℝ] E} {x : E}
    (hF : HasFDerivAt F F' x) (h1 : ∀ᶠ y in nhds x, ‖F y‖ = 1) : F'.det = 0 := by
  have hD : (2 • (innerSL ℝ (F x)).comp F' : E →L[ℝ] ℝ) = 0 := by
    have h3 : HasFDerivAt (fun y => ‖F y‖ ^ 2) (0 : E →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (h1.mono fun y hy => by simp [hy])
    exact hF.norm_sq.unique h3
  have horth : ∀ v, ⟪F x, F' v⟫_ℝ = 0 := by
    intro v
    have h := congrArg (fun L : E →L[ℝ] ℝ => L v) hD
    simpa using h
  by_contra hdet
  have hunit : IsUnit (F' : E →ₗ[ℝ] E) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
  obtain ⟨v, hv⟩ := ((Module.End.isUnit_iff _).mp hunit).2 (F x)
  have hv' : F' v = F x := hv
  have h0 : F x = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 2 [← hv']
    exact horth v
  have := h1.self_of_nhds
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- **No `C¹` retraction of the closed unit ball onto the unit sphere** (step 3), in every
finite-dimensional real inner product space. -/
theorem noC1Retraction [FiniteDimensional ℝ E] : NoC1Retraction E := by
  intro U F hU hBU hF hFS hFid
  borelize E
  set μ : Measure E := Measure.addHaar
  set B : Set E := closedBall 0 1 with hB
  have hBc : IsCompact B := isCompact_closedBall 0 1
  have hdiff : ∀ x ∈ U, HasFDerivAt F (fderiv ℝ F x) x := fun x hx =>
    ((hF.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hcont : ContinuousOn (fderiv ℝ F) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  -- `det DF = 0` on the closed ball
  have hdet0 : ∀ x ∈ B, (fderiv ℝ F x).det = 0 := by
    have hball : EqOn (fun x => (fderiv ℝ F x).det) (fun _ => (0 : ℝ)) (ball 0 1) := by
      intro x hx
      refine det_eq_zero_of_norm_eq_one (hdiff x (hBU (ball_subset_closedBall hx))) ?_
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact mem_sphere_zero_iff_norm.mp (hFS (ball_subset_closedBall hy))
    exact hball.of_subset_closure
      (ContinuousLinearMap.continuous_det.comp_continuousOn (hcont.mono hBU)) continuousOn_const
      ball_subset_closedBall (closure_ball (0 : E) one_ne_zero).ge
  -- `A x = DF(x) - 1` is bounded on the closed ball
  set A : E → E →L[ℝ] E := fun x => fderiv ℝ F x - 1
  have hAc : ContinuousOn A B := (hcont.mono hBU).sub continuousOn_const
  obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn hAc
  set K : NNReal := Real.toNNReal C
  have hCK : ∀ x ∈ B, ‖A x‖ ≤ K := fun x hx => (hC x hx).trans (Real.le_coe_toNNReal C)
  -- `w = F - id` and its extension `W` by zero
  set w : E → E := fun x => F x - x
  have hwd : ∀ x ∈ U, HasFDerivAt w (A x) x := fun x hx => (hdiff x hx).sub (hasFDerivAt_id x)
  have hwL : LipschitzOnWith K w B :=
    Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun x hx => (hwd x (hBU hx)).hasFDerivWithinAt)
      (fun x hx => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hCK x hx) (convex_closedBall 0 1)
  have hw0 : ∀ x ∈ sphere (0 : E) 1, w x = 0 := fun x hx => by simp [w, hFid x hx]
  set W : E → E := B.indicator w
  have hWL : LipschitzWith K W := lipschitzWith_indicator_closedBall hwL hw0
  have hW0 : ∀ x ∉ B, W x = 0 := fun x hx => indicator_of_notMem hx w
  -- the interval `(0, t₀]`
  set t₀ : ℝ := 1 / (K + 1)
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have ht₀ : 0 < t₀ := by positivity
  have ht₀K : t₀ * K < 1 := by
    rw [show t₀ * K = K / (K + 1) by simp only [t₀]; ring, div_lt_one (by positivity)]
    linarith
  -- the volume of the ball
  have hvB : 0 < μ.real B := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' hBc.measure_lt_top.ne
  -- the change of variables for `x ↦ x + t • W x`, `0 < t ≤ t₀`
  have hvol : ∀ t ∈ Ioc (0 : ℝ) t₀, ∫ x in B, (1 + t • A x).det ∂μ = μ.real B := by
    intro t ht
    have htK : t * K < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.2 hK0) ht₀K
    have himg := image_closedBall_add_smul hWL hW0 ht.1.le htK
    have hinj : InjOn (fun x => x + t • W x) B := (injective_add_smul hWL ht.1.le htK).injOn
    have hderiv : ∀ x ∈ B, HasFDerivWithinAt (fun x => x + t • W x) (1 + t • A x) B x := by
      intro x hx
      have h1 : HasFDerivAt (fun x => x + t • w x) (1 + t • A x) x :=
        (hasFDerivAt_id x).add ((hwd x (hBU hx)).const_smul t)
      refine h1.hasFDerivWithinAt.congr (fun y hy => ?_) ?_
      · simp [W, indicator_of_mem hy]
      · simp [W, indicator_of_mem hx]
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul μ measurableSet_closedBall hderiv
      hinj (fun _ => (1 : ℝ))
    rw [himg, setIntegral_const, smul_eq_mul, mul_one] at hcv
    rw [hcv]
    refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
    have hpos : 0 < (1 + t • A x).det := by
      refine det_one_add_pos _ ?_
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      calc t * ‖A x‖ ≤ t * K := mul_le_mul_of_nonneg_left (hCK x hx) ht.1.le
        _ < 1 := htK
    simp only [smul_eq_mul, mul_one]
    rw [abs_of_pos hpos]
  -- `t ↦ ∫_B det (1 + t • A x)` is a polynomial
  have hpoly : ∀ x, ∃ P : Polynomial ℝ, P.natDegree ≤ Module.finrank ℝ E ∧
      ∀ t : ℝ, (1 + t • A x).det = P.eval t := by
    intro x
    obtain ⟨P, hP, hPt⟩ := exists_poly_det_one_add_smul (A x : E →ₗ[ℝ] E)
    exact ⟨P, hP, fun t => (hPt t).symm⟩
  have hint : ∀ t : ℝ, Integrable (fun x => (1 + t • A x).det) (μ.restrict B) := fun t =>
    ContinuousOn.integrableOn_compact hBc
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (continuousOn_const.add (hAc.const_smul t)))
  have h1 := integral_eq_of_eq_on_Ioc (μ.restrict B) (fun x t => (1 + t • A x).det) _ hpoly hint
    ht₀ hvol 1
  have h0 : ∫ x in B, (1 + (1 : ℝ) • A x).det ∂μ = 0 := by
    calc ∫ x in B, (1 + (1 : ℝ) • A x).det ∂μ = ∫ x in B, (0 : ℝ) ∂μ :=
          setIntegral_congr_fun measurableSet_closedBall fun x hx => by
            simp only [one_smul, A, add_sub_cancel]
            exact hdet0 x hx
      _ = 0 := by simp
  exact hvB.ne' (h1.symm.trans h0)

end CommunicationComplexity.Brouwer
