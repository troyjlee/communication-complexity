import CommunicationComplexity.Bounds.SqrtRankInterfaces
import CommunicationComplexity.LinearAlgebra.WeightedFactorization
import CommunicationComplexity.Probability.GaussianSigns

/-!
# Rank and discrepancy

This file proves the rank-discrepancy inequality (4) of `LOVETT_RANK_PLAN.md`, §5 (Lovett's
Theorem 2.1, after Linial–Mendelson–Schechtman–Shraibman and Linial–Shraibman):

`1 ≤ r → DiscAtLeast f (1 / (8 √r))`, where `r` is the rank of the sign matrix of `f`.

## Proof

Fix a distribution `σ` on `X × Y` and a bound `γ` on the absolute bias of every rectangle
(`DiscBound`); by `discAtLeast_iff_forall_discBound` it suffices to show `1/(8√r) ≤ γ`. Let `A`
be the sign matrix and `q` the column marginal of `σ`.

1. **Factorization** (`exists_weightedFactorization`): `A x y = ⟪u x, v y⟫` whenever `q y > 0`,
   with `u x, v y ∈ ℝ^k`, `k ≤ r`, `‖u x‖ = 1` and `∑_y q y ‖v y‖² ≤ k`.
2. **The bounds (5)** (`exists_factorization_bounds`): with `h x y = ‖u x‖ ‖v y‖ = ‖v y‖`,
   `h ≥ 1` on entries of positive mass (Cauchy–Schwarz, as `|A x y| = 1`), and
   `∑ σ h ≤ √r` (`sum_mul_le_sqrt`, termwise `a ≤ (a² + r)/(2√r)`) and `∑ σ/h ≥ 1/√r`
   (`sum_div_norm_ge`, termwise `1/a ≥ (3r - a²)/(2r√r)`, the tangent line of the convex
   function `t ↦ t^{-1/2}` at `t = r`; see `inv_ge_tangent`). Both use `∑_y q y ‖v y‖² ≤ r`.
3. **Gaussian rounding** (`div_le_mul_integral_signPM`): for a standard Gaussian `g ∈ ℝ^k` and
   every entry of positive mass, `A x y · E[sign⟪u x, g⟫ sign⟪v y, g⟫] ≥ (2/π) / h x y`, from the
   identity `E[sign⟪u, g⟫ sign⟪v, g⟫] = (2/π) arcsin (⟪u, v⟫/(‖u‖ ‖v‖))` and `arcsin t ≥ t`.
4. **Four rectangles** (`abs_sum_signPM_mul_le`): for each fixed `g` the two sign patterns cut
   `X × Y` into four rectangles, so `|∑_{x,y} σ(x,y) A x y s_x t_y| ≤ 4γ`. Integrating over `g`
   and combining with 2 and 3 gives `(2/π)/√r ≤ 4γ`, so `γ ≥ 1/(2π√r) ≥ 1/(8√r)`.

The Gaussian vector appears only inside this proof; the statement is about `FinDist`. No
restriction to the supports of the marginals is needed: only the column marginal enters, columns
of zero mass are harmless, and the factorization makes every row factor a unit vector.

## Main results

* `abs_sum_signPM_mul_le`: the four-rectangle bound;
* `sum_mul_le_sqrt`, `sum_div_norm_ge`: the two averaging inequalities;
* `exists_factorization_bounds`: the factorization with the bounds (5);
* `two_div_pi_div_sqrt_le`: `(2/π)/√r ≤ 4γ` for every discrepancy bound `γ`;
* `SqrtRank.rankDiscrepancyBound`: the pinned statement `RankDiscrepancyBound X Y`, for all
  finite `X`, `Y`.
-/

namespace CommunicationComplexity

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ### Four rectangles -/

/-- Summing against the signs `signPM (F x)` splits the sum at the set `{x | 0 ≤ F x}`. -/
theorem sum_signPM_mul (F h : X → ℝ) :
    ∑ x, signPM (F x) * h x =
      ∑ x ∈ Finset.univ.filter (fun x => 0 ≤ F x), h x -
        ∑ x ∈ Finset.univ.filter (fun x => ¬ 0 ≤ F x), h x := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => 0 ≤ F x), sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun x hx => by
      rw [signPM_of_nonneg (Finset.mem_filter.1 hx).2, one_mul]
  · exact Finset.sum_congr rfl fun x hx => by
      rw [signPM_of_neg (not_le.1 (Finset.mem_filter.1 hx).2)]
      ring

/-- **Four rectangles.** If every rectangle sum of `M` is at most `γ` in absolute value, then so
is a quarter of every bilinear form `∑_{x,y} M x y s_x t_y` with sign vectors `s, t`. The sign
patterns cut `X × Y` into four rectangles, and the form is a signed sum of their sums. -/
theorem abs_sum_signPM_mul_le (M : X → Y → ℝ) {γ : ℝ}
    (hγ : ∀ (A : Finset X) (B : Finset Y), |∑ x ∈ A, ∑ y ∈ B, M x y| ≤ γ) (F : X → ℝ)
    (G : Y → ℝ) :
    |∑ x, ∑ y, M x y * (signPM (F x) * signPM (G y))| ≤ 4 * γ := by
  set S := Finset.univ.filter (fun x => 0 ≤ F x)
  set S' := Finset.univ.filter (fun x => ¬ 0 ≤ F x)
  set T := Finset.univ.filter (fun y => 0 ≤ G y)
  set T' := Finset.univ.filter (fun y => ¬ 0 ≤ G y)
  have hrow : ∀ x, ∑ y, M x y * (signPM (F x) * signPM (G y)) =
      signPM (F x) * (∑ y ∈ T, M x y - ∑ y ∈ T', M x y) := by
    intro x
    rw [← sum_signPM_mul G (M x), Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hrow]
  rw [sum_signPM_mul F, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h1 := abs_le.1 (hγ S T)
  have h2 := abs_le.1 (hγ S T')
  have h3 := abs_le.1 (hγ S' T)
  have h4 := abs_le.1 (hγ S' T')
  exact abs_le.2 ⟨by linarith [h1.1, h2.2, h3.2, h4.1], by linarith [h1.2, h2.1, h3.1, h4.2]⟩

/-! ### Averaging -/

/-- **The tangent-line inequality.** For `a > 0` and `r > 0`,
`(3r - a²)/(2r√r) ≤ 1/a`: the convex function `t ↦ t^{-1/2}` lies above its tangent at
`t = r`. Equivalently `(a - √r)² (a + 2√r) ≥ 0`. -/
theorem inv_ge_tangent {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (3 * r - a ^ 2) / (2 * r * √r) ≤ 1 / a := by
  have hs : 0 < √r := sqrt_pos.2 hr
  have hss : √r ^ 2 = r := sq_sqrt hr.le
  rw [div_le_div_iff₀ (by positivity) ha]
  have key : 1 * (2 * r * √r) - (3 * r - a ^ 2) * a = (a - √r) ^ 2 * (a + 2 * √r) := by
    linear_combination (2 * √r - 3 * a) * hss.symm
  linarith [mul_nonneg (sq_nonneg (a - √r)) (by positivity : (0 : ℝ) ≤ a + 2 * √r)]

/-- **Averaging, `∑ σ/h ≥ 1/√r`.** Let `w ≥ 0` be weights on `X × Y` with total mass `1` and
column sums `q`, let `a y > 0` on every column carrying weight, and suppose
`∑_y q y (a y)² ≤ r` with `r > 0`. Then `∑_{x,y} w(x,y) / a y ≥ 1/√r`. -/
theorem sum_div_norm_ge {w : X → Y → ℝ} {a : Y → ℝ} {r : ℝ} (hr : 0 < r) (hw : ∀ x y, 0 ≤ w x y)
    (hw1 : ∑ x, ∑ y, w x y = 1) (ha : ∀ x y, 0 < w x y → 0 < a y)
    (hsq : ∑ y, (∑ x, w x y) * a y ^ 2 ≤ r) :
    1 / √r ≤ ∑ x, ∑ y, w x y * (1 / a y) := by
  have hs : 0 < √r := sqrt_pos.2 hr
  have hterm : ∀ x y, w x y * ((3 * r - a y ^ 2) / (2 * r * √r)) ≤ w x y * (1 / a y) := by
    intro x y
    rcases (hw x y).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (inv_ge_tangent (ha x y hpos) hr) (hw x y)
  have hsum : ∑ x, ∑ y, w x y * ((3 * r - a y ^ 2) / (2 * r * √r)) =
      (3 * r - ∑ y, (∑ x, w x y) * a y ^ 2) / (2 * r * √r) := by
    have e1 : ∑ x, ∑ y, w x y * (3 * r - a y ^ 2) =
        3 * r * (∑ x, ∑ y, w x y) - ∑ x, ∑ y, w x y * a y ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have e2 : ∑ x, ∑ y, w x y * a y ^ 2 = ∑ y, (∑ x, w x y) * a y ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    have : ∑ x, ∑ y, w x y * (3 * r - a y ^ 2) = 3 * r - ∑ y, (∑ x, w x y) * a y ^ 2 := by
      rw [e1, e2, hw1, mul_one]
    rw [← this, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  calc 1 / √r = (3 * r - r) / (2 * r * √r) := by field_simp; ring
    _ ≤ (3 * r - ∑ y, (∑ x, w x y) * a y ^ 2) / (2 * r * √r) := by
        gcongr
    _ = ∑ x, ∑ y, w x y * ((3 * r - a y ^ 2) / (2 * r * √r)) := hsum.symm
    _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y

/-- **Averaging, `∑ σ h ≤ √r`.** With the hypotheses of `sum_div_norm_ge` except positivity of
`a`, `∑_{x,y} w(x,y) a y ≤ √r`. Termwise `a ≤ (a² + r)/(2√r)`. -/
theorem sum_mul_le_sqrt {w : X → Y → ℝ} {a : Y → ℝ} {r : ℝ} (hr : 0 < r) (hw : ∀ x y, 0 ≤ w x y)
    (hw1 : ∑ x, ∑ y, w x y = 1) (hsq : ∑ y, (∑ x, w x y) * a y ^ 2 ≤ r) :
    ∑ x, ∑ y, w x y * a y ≤ √r := by
  have hs : 0 < √r := sqrt_pos.2 hr
  have hss : √r ^ 2 = r := sq_sqrt hr.le
  have hterm : ∀ x y, w x y * a y ≤ w x y * ((a y ^ 2 + r) / (2 * √r)) := by
    intro x y
    refine mul_le_mul_of_nonneg_left ?_ (hw x y)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a y - √r)]
  have hsum : ∑ x, ∑ y, w x y * ((a y ^ 2 + r) / (2 * √r)) =
      (∑ y, (∑ x, w x y) * a y ^ 2 + r) / (2 * √r) := by
    have e1 : ∑ x, ∑ y, w x y * (a y ^ 2 + r) =
        ∑ x, ∑ y, w x y * a y ^ 2 + r * (∑ x, ∑ y, w x y) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have e2 : ∑ x, ∑ y, w x y * a y ^ 2 = ∑ y, (∑ x, w x y) * a y ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    have e3 : ∑ y, (∑ x, w x y) * a y ^ 2 + r = ∑ x, ∑ y, w x y * (a y ^ 2 + r) := by
      rw [e1, e2, hw1, mul_one]
    rw [e3, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  calc ∑ x, ∑ y, w x y * a y
      ≤ ∑ x, ∑ y, w x y * ((a y ^ 2 + r) / (2 * √r)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
    _ = (∑ y, (∑ x, w x y) * a y ^ 2 + r) / (2 * √r) := hsum
    _ ≤ (r + r) / (2 * √r) := by gcongr
    _ = √r := by
        field_simp
        rw [hss]
        ring

/-! ### The rank-discrepancy inequality -/

/-- **The factorization bounds (5).** Let the sign matrix `A` of `f` have rank `r ≥ 1` and let
`σ` be a distribution on `X × Y`. There are vectors `u x, v y ∈ ℝ^k` such that, writing
`h x y = ‖u x‖ ‖v y‖`, on every entry of positive mass `⟪u x, v y⟫ = A x y` and `h x y ≥ 1`, and

`∑_{x,y} σ(x,y) h x y ≤ √r` and `∑_{x,y} σ(x,y) / h x y ≥ 1/√r`.

The vectors come from `exists_weightedFactorization` applied to the column marginal of `σ`. -/
theorem exists_factorization_bounds (f : X → Y → Bool) (hr : 1 ≤ (signMatrix f).rank)
    (σ : FinDist (X × Y)) :
    ∃ (k : ℕ) (u : X → EuclideanSpace ℝ (Fin k)) (v : Y → EuclideanSpace ℝ (Fin k)),
      (∀ x y, σ.prob (x, y) ≠ 0 → ⟪u x, v y⟫ = signMatrix f x y ∧ 1 ≤ ‖u x‖ * ‖v y‖) ∧
      ∑ x, ∑ y, σ.prob (x, y) * (‖u x‖ * ‖v y‖) ≤ √((signMatrix f).rank : ℝ) ∧
      1 / √((signMatrix f).rank : ℝ) ≤ ∑ x, ∑ y, σ.prob (x, y) * (1 / (‖u x‖ * ‖v y‖)) := by
  set A := signMatrix f with hAdef
  have hr0 : (0 : ℝ) < A.rank := by exact_mod_cast hr
  -- the column marginal
  set q : Y → ℝ := fun y => ∑ x, σ.prob (x, y) with hqdef
  have hq : ∀ y, 0 ≤ q y := fun y => Finset.sum_nonneg fun x _ => σ.nonneg _
  have hσ1 : ∑ x, ∑ y, σ.prob (x, y) = 1 := by
    rw [← Fintype.sum_prod_type']
    exact σ.sum_eq_one
  have hq1 : ∑ y, q y = 1 := by
    rw [hqdef, Finset.sum_comm]
    exact hσ1
  have hA : ∀ x y, A x y ^ 2 = 1 := fun x y => by
    rw [← sq_abs, hAdef, abs_signMatrix_apply, one_pow]
  obtain ⟨k, u, v, hk, hu, huv, hv⟩ := exists_weightedFactorization A q hA hq hq1
  have hsq : ∑ y, q y * ‖v y‖ ^ 2 ≤ A.rank := hv.trans (Nat.cast_le.2 hk)
  have hinner : ∀ x y, σ.prob (x, y) ≠ 0 → ⟪u x, v y⟫ = A x y := fun x y h =>
    huv x y (lt_of_lt_of_le ((σ.nonneg _).lt_of_ne' h)
      (Finset.single_le_sum (f := fun x' => σ.prob (x', y)) (fun x' _ => σ.nonneg _)
        (Finset.mem_univ x)))
  have hh : ∀ x y, σ.prob (x, y) ≠ 0 → 1 ≤ ‖u x‖ * ‖v y‖ := fun x y h => by
    have := abs_real_inner_le_norm (u x) (v y)
    rwa [hinner x y h, hAdef, abs_signMatrix_apply] at this
  refine ⟨k, u, v, fun x y h => ⟨hinner x y h, hh x y h⟩, ?_, ?_⟩
  · simp only [hu, one_mul]
    exact sum_mul_le_sqrt hr0 (fun x y => σ.nonneg _) hσ1 hsq
  · simp only [hu, one_mul]
    refine sum_div_norm_ge hr0 (fun x y => σ.nonneg _) hσ1 (fun x y h => ?_) hsq
    have := hh x y h.ne'
    rw [hu, one_mul] at this
    linarith

/-- **The key inequality.** If every rectangle has `σ`-bias at most `γ` in absolute value and
the sign matrix of `f` has rank `r ≥ 1`, then `(2/π)/√r ≤ 4γ`. -/
theorem two_div_pi_div_sqrt_le (f : X → Y → Bool) (hr : 1 ≤ (signMatrix f).rank)
    (σ : FinDist (X × Y)) {γ : ℝ} (hγ : DiscBound (Problem.total f) σ γ) :
    2 / π / √((signMatrix f).rank : ℝ) ≤ 4 * γ := by
  have hπ : 0 < π := pi_pos
  have hA1 : ∀ x y, signMatrix f x y = 1 ∨ signMatrix f x y = -1 := fun x y => by
    rw [signMatrix_apply]
    cases f x y <;> simp
  obtain ⟨k, u, v, huv, -, havg⟩ := exists_factorization_bounds f hr σ
  -- the Gaussian correlations
  set I : X → Y → ℝ := fun x y =>
    ∫ g, signPM ⟪u x, g⟫ * signPM ⟪v y, g⟫ ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) with hIdef
  set M : X → Y → ℝ := fun x y => σ.prob (x, y) * sgn (f x y) with hMdef
  -- upper bound by four rectangles
  have hupper : ∑ x, ∑ y, M x y * I x y ≤ 4 * γ := by
    have hint : ∀ x y, Integrable (fun g => M x y * (signPM ⟪u x, g⟫ * signPM ⟪v y, g⟫))
        (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
      fun x y => (integrable_signPM_mul_signPM (u x) (v y)).const_mul _
    have hexch : ∑ x, ∑ y, M x y * I x y =
        ∫ g, ∑ x, ∑ y, M x y * (signPM ⟪u x, g⟫ * signPM ⟪v y, g⟫)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
      rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint x y]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ fun y _ => hint x y]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul]
    have hrect : ∀ (S : Finset X) (T : Finset Y), |∑ x ∈ S, ∑ y ∈ T, M x y| ≤ γ :=
      fun S T => hγ S T
    rw [hexch]
    calc ∫ g, ∑ x, ∑ y, M x y * (signPM ⟪u x, g⟫ * signPM ⟪v y, g⟫)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))
        ≤ ∫ _g, 4 * γ ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) := by
          refine integral_mono (integrable_finsetSum _ fun x _ =>
            integrable_finsetSum _ fun y _ => hint x y) (integrable_const _) fun g => ?_
          exact (le_abs_self _).trans
            (abs_sum_signPM_mul_le M hrect (fun x => ⟪u x, g⟫) (fun y => ⟪v y, g⟫))
      _ = 4 * γ := by simp
  -- lower bound by rounding and averaging
  have hround : ∀ x y, σ.prob (x, y) * (2 / π * (1 / (‖u x‖ * ‖v y‖))) ≤ M x y * I x y := by
    intro x y
    rcases (σ.nonneg (x, y)).eq_or_lt with h0 | hpos
    · rw [hMdef]
      simp only
      rw [← h0, zero_mul, zero_mul, zero_mul]
    · have hround := div_le_mul_integral_signPM (hA1 x y) (huv x y hpos.ne').1
      rw [hMdef, hIdef]
      simp only
      rw [mul_assoc, ← signMatrix_apply_eq_sgn]
      refine mul_le_mul_of_nonneg_left ?_ (σ.nonneg _)
      rw [← div_eq_mul_one_div]
      exact hround
  have hlower : 2 / π / √((signMatrix f).rank : ℝ) ≤ ∑ x, ∑ y, M x y * I x y := by
    calc 2 / π / √((signMatrix f).rank : ℝ) = 2 / π * (1 / √((signMatrix f).rank : ℝ)) := by
          ring
      _ ≤ 2 / π * ∑ x, ∑ y, σ.prob (x, y) * (1 / (‖u x‖ * ‖v y‖)) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
      _ = ∑ x, ∑ y, σ.prob (x, y) * (2 / π * (1 / (‖u x‖ * ‖v y‖))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hround x y
  exact hlower.trans hupper

namespace SqrtRank

/-- **The rank-discrepancy inequality (4)** (plan §5; Lovett's Theorem 2.1). If the sign matrix
of `f` has rank `r ≥ 1`, then under every distribution some rectangle has absolute bias at least
`1/(8√r)`. The proof gives `1/(2π√r)`. -/
theorem rankDiscrepancyBound (X Y : Type*) [Fintype X] [Fintype Y] :
    RankDiscrepancyBound X Y := by
  intro f hr
  rw [discAtLeast_iff_forall_discBound]
  intro σ γ hγ
  have key := two_div_pi_div_sqrt_le f hr σ hγ
  have hr0 : (0 : ℝ) < (signMatrix f).rank := by exact_mod_cast hr
  have hs : 0 < √((signMatrix f).rank : ℝ) := sqrt_pos.2 hr0
  have hπ : 0 < π := pi_pos
  have hπ4 : π ≤ 4 := pi_le_four
  have h1 : 1 / (8 * √((signMatrix f).rank : ℝ)) ≤ 2 / π / √((signMatrix f).rank : ℝ) / 4 := by
    rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end SqrtRank

end CommunicationComplexity
