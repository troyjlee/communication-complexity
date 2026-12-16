import CommunicationComplexity.Analysis.Brouwer.Statements
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The retraction along rays

Step 2 of the analytic proof of Brouwer's fixed-point theorem (`Statements.lean`). Let `h` be a
`C¹` map of a real inner product space `E` that maps the closed unit ball `B` into the open unit
ball and has no fixed point on `B`. Let `u = x - h x` and

  `F x = x + τ • u`,  `τ = (-⟪x, u⟫ + √D) / ‖u‖²`,  `D = ⟪x, u⟫² + ‖u‖² (1 - ‖x‖²)`,

the larger root of `‖x + τ • u‖² = 1`. For `x ∈ B` this root is nonnegative, and `F x` is the
point where the ray from `h x` through `x` meets the unit sphere; just outside `B` it can be
negative, but there only the formula is used, as a `C¹` extension. On `B`, `‖u‖² > 0` (no fixed point) and `D > 0`:
inside the ball `‖u‖² (1 - ‖x‖²) > 0`, and on the sphere `⟪x, u⟫ = 1 - ⟪x, h x⟫ ≥ 1 - ‖h x‖ > 0`.
So `F` is `C¹` on the open set `U = {D > 0, ‖u‖² > 0} ⊇ B`; `‖F x‖ = 1` wherever `D ≥ 0` and
`‖u‖² > 0` (`norm_add_root_smul_eq_one`), in particular on `B`; and on the sphere `√D = ⟪x, u⟫`
gives `τ = 0` and `F x = x` (`c1RetractionOfFixedPointFree`). Nothing here needs `E` to be
finite-dimensional.

`F` is defined on all of `E`, but only its values on `U` are used: there the divisor `‖u‖²` and
the argument `D` of the square root are positive.
-/

namespace CommunicationComplexity.Brouwer

open Metric Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The root `τ = (-a + √D) / q` of `q τ² + 2 a τ + (‖x‖² - 1) = 0`, for `D = a² + q (1 - ‖x‖²)`,
gives `‖x + τ • u‖ = 1` when `a = ⟪x, u⟫`, `q = ‖u‖² > 0` and `D ≥ 0`. -/
theorem norm_add_root_smul_eq_one (x u : E) (hq : 0 < ‖u‖ ^ 2)
    (hD : 0 ≤ ⟪x, u⟫_ℝ ^ 2 + ‖u‖ ^ 2 * (1 - ‖x‖ ^ 2)) :
    ‖x + ((-⟪x, u⟫_ℝ + √(⟪x, u⟫_ℝ ^ 2 + ‖u‖ ^ 2 * (1 - ‖x‖ ^ 2))) / ‖u‖ ^ 2) • u‖ = 1 := by
  set a := ⟪x, u⟫_ℝ
  set q := ‖u‖ ^ 2 with hq_def
  set s := √(a ^ 2 + q * (1 - ‖x‖ ^ 2))
  have hs : s ^ 2 = a ^ 2 + q * (1 - ‖x‖ ^ 2) := Real.sq_sqrt hD
  have hsq : ‖x + ((-a + s) / q) • u‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← hq_def]
    field_simp
    linear_combination hs
  have h0 := norm_nonneg (x + ((-a + s) / q) • u)
  nlinarith [sq_nonneg (‖x + ((-a + s) / q) • u‖ - 1)]

/-- **The retraction along rays** (step 2): a `C¹` map that sends the closed unit ball into the
open unit ball without fixed points on the closed ball gives a retraction of the closed unit ball
onto the unit sphere that is `C¹` on an open set containing the ball. -/
theorem c1RetractionOfFixedPointFree : C1RetractionOfFixedPointFree E := by
  intro h hh hB
  set u : E → E := fun x => x - h x
  set a : E → ℝ := fun x => ⟪x, u x⟫_ℝ
  set q : E → ℝ := fun x => ‖u x‖ ^ 2
  set D : E → ℝ := fun x => a x ^ 2 + q x * (1 - ‖x‖ ^ 2)
  set F : E → E := fun x => x + ((-a x + √(D x)) / q x) • u x
  have hu : ContDiff ℝ 1 u := contDiff_id.sub hh
  have ha : ContDiff ℝ 1 a := contDiff_id.inner ℝ hu
  have hq : ContDiff ℝ 1 q := hu.norm_sq ℝ
  have hD : ContDiff ℝ 1 D :=
    (ha.pow 2).add (hq.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ)))
  set U : Set E := {x | 0 < D x} ∩ {x | 0 < q x}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const hD.continuous).inter (isOpen_lt continuous_const hq.continuous)
  -- on the sphere, `⟪x, u x⟫ > 0`
  have ha_pos : ∀ x ∈ closedBall (0 : E) 1, ‖x‖ = 1 → 0 < a x := by
    intro x hx hx1
    have h1 : ⟪x, h x⟫_ℝ ≤ ‖h x‖ := by
      simpa [hx1] using real_inner_le_norm x (h x)
    have h2 : a x = 1 - ⟪x, h x⟫_ℝ := by
      simp only [a, u, inner_sub_right, real_inner_self_eq_norm_sq, hx1, one_pow]
    rw [h2]
    linarith [(hB x hx).1]
  have hBU : closedBall (0 : E) 1 ⊆ U := by
    intro x hx
    have hux : u x ≠ 0 := sub_ne_zero.mpr (hB x hx).2.symm
    have hqx : 0 < q x := pow_pos (norm_pos_iff.mpr hux) 2
    refine ⟨?_, hqx⟩
    have hx' := mem_closedBall_zero_iff.mp hx
    show 0 < a x ^ 2 + q x * (1 - ‖x‖ ^ 2)
    rcases hx'.lt_or_eq with hlt | heq
    · have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have := mul_pos hqx this
      positivity
    · rw [heq, one_pow, sub_self, mul_zero, add_zero]
      exact pow_pos (ha_pos x hx heq) 2
  refine ⟨U, F, hUo, hBU, ?_, ?_, ?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    exact contDiffAt_id.add ((((ha.contDiffAt.neg).add (hD.contDiffAt.sqrt hx.1.ne')).div
      hq.contDiffAt hx.2.ne').smul hu.contDiffAt)
  · intro x hx
    rw [mem_sphere_zero_iff_norm]
    exact norm_add_root_smul_eq_one x (u x) (hBU hx).2 (hBU hx).1.le
  · intro x hx
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hax := ha_pos x (sphere_subset_closedBall hx) hx1
    have hDx : D x = a x ^ 2 := by simp only [D, hx1, one_pow, sub_self, mul_zero, add_zero]
    simp only [F, hDx, Real.sqrt_sq hax.le, neg_add_cancel, zero_div, zero_smul, add_zero]

end CommunicationComplexity.Brouwer
