import CommunicationComplexity.Bounds.CubeRootRank.RecursivePrediction
import CommunicationComplexity.Bounds.CubeRootRank.PosteriorSelection

/-!
# Revealing the anchor sign

Song–Zhang, proof of Lemma 3.13, the refinement after (54) (step 7 of
`docs/plans/CUBE_ROOT_RANK_PLAN.md`): the observation of recursive prediction is refined by also
revealing the sign `⟨s₀, v_Y⟩ = ±1` (`signObs`). The refinement costs at most `log 2` nats of
information (`mutualInfo_signObs_le`), its averaged posterior covariance `C` of `v` kills `s₀`
(`posteriorCov_signObs_mulVec`), and the covariance bound of recursive prediction for the
transformed vector `S (R⁻¹)^T v` becomes `C ⪯ ε R^T R` (`dotProduct_posteriorCov_signObs_le`).
These two conclusions are the paper's (55).

## Main results

* `signObs_nonneg`, `sum_signObs`: `signObs π v s₀` is a joint law with the same marginal on `Y`.
* `mutualInfo_signObs_le`: `I(Y; Z, sign) ≤ I(Y; Z) + log 2` for a joint law of total mass one.
* `posteriorCov_signObs_posSemidef`: the averaged posterior covariance is positive semidefinite.
* `posteriorCov_signObs_mulVec`: `C s₀ = 0` when `⟨s₀, v_y⟩ = ±1` for all `y`.
* `dotProduct_posteriorCov_signObs_le`: `u^T C u ≤ ε u^T R^T R u`.

## Proofs

* Information: by the chain rule `mutualInfo_fiberCompose`, the extra cost is
  `∑_z Pr[Z = z] I(Y; g(Y) ∣ Z = z)` with `g(y) = [⟨s₀, v_y⟩ = 1]`. Since the Boolean is a function
  of `Y`, each conditional information is the binary entropy of the law of `g(Y)`
  (`mutualInfo_ite_le_log_two`), at most `log 2` (`mul_log_inv_add_mul_log_inv_le`, from
  `log x ≤ x - 1` through `mul_log_inv_le`); the masses `Pr[Z = z]` sum to one.
* Positive semidefiniteness: `C` is a nonnegative combination of the matrices `w w^T`.
* `C s₀ = 0`: `s₀^T C s₀ = E[Var(⟨s₀, v_Y⟩ ∣ Z, sign)]` (`condVar_dotProduct_eq`), and on the
  fiber `(z, b)` the value `⟨s₀, v_y⟩` is the constant `±1` named by `b` (`eq_ite_of_decide_eq`),
  so predicting it by that constant (`condVar_le`) gives `0`; a positive semidefinite matrix
  with `x^T C x = 0` kills `x` (`Matrix.PosSemidef.dotProduct_mulVec_zero_iff`).
* The covariance bound: with `S_y = ⟨s_{t₀}, v_y⟩ = ±1` and `m_z` the conditional mean of
  `S_Y ⟨u, v_Y⟩` given `Z = z` under `π`, predict `⟨u, v_y⟩` on the fiber `(z, b)` by
  `(±1) m_z` (`condVar_le`). On that fiber `S_y` is the sign named by `b` and `S_y² = 1`, so the
  error is `(S_y ⟨u, v_y⟩ - m_z)²`, and summing out `b` gives `E[Var(S_Y ⟨u, v_Y⟩ ∣ Z)]`. With
  `u' = R u`, `S_y ⟨u, v_y⟩ = ⟨u', w_y⟩` (`mulVec_dotProduct_inv_transpose_mulVec`, `R`
  invertible) and `‖u'‖² = u^T R^T R u`, so the hypothesis at `u'` finishes. This is the
  refinement inequality `condVar_fiberCompose_le` combined with the invariance of the conditional
  variance under the fiberwise constant sign, done in one step.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder InnerProductSpace

variable {Y Z T ι : Type*} [Fintype Y] [Fintype Z] [Fintype ι] [DecidableEq ι]

/-- The observation `π` refined by the sign `⟨s₀, v_Y⟩` (revealed as the Boolean
`⟨s₀, v_Y⟩ = 1`). -/
noncomputable def signObs (π : Y → Z → ℝ) (v : Y → ι → ℝ) (s₀ : ι → ℝ) : Y → Z × Bool → ℝ :=
  fiberCompose fun z y b => if decide (s₀ ⬝ᵥ v y = 1) = b then π y z else 0

/-- A sign is recovered from the Boolean `x = 1`: if `x = ±1` and `decide (x = 1) = b`, then
`x = if b then 1 else -1`. -/
theorem eq_ite_of_decide_eq {x : ℝ} (hx : x = 1 ∨ x = -1) {b : Bool} (h : decide (x = 1) = b) :
    x = if b then 1 else -1 := by
  subst h
  rcases hx with hx | hx <;> simp [hx]

/-- The binary entropy is at most `log 2`: for `a, b ≥ 0` with `a + b = 1`,
`a log a⁻¹ + b log b⁻¹ ≤ log 2` (from `x log x⁻¹ ≤ 1/2 - x + x log 2`, `mul_log_inv_le`). -/
theorem mul_log_inv_add_mul_log_inv_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log a⁻¹ + b * Real.log b⁻¹ ≤ Real.log 2 := by
  have key : ∀ x : ℝ, 0 ≤ x → x * Real.log x⁻¹ ≤ 1 / 2 - x + x * Real.log 2 := by
    intro x hx
    have h := mul_log_inv_le hx le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
    have e1 : Real.log (1 / x) = Real.log x⁻¹ := by rw [one_div]
    have e2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [e1, e2] at h
    linarith
  have h2 : a * Real.log 2 + b * Real.log 2 = Real.log 2 := by rw [← add_mul, hab, one_mul]
  linarith [key a ha, key b hb]

/-- A Boolean function of `Y` carries at most `log 2` nats about `Y`: for nonnegative weights `p`
of total mass one and `g : Y → Bool`, the joint law of `(Y, g(Y))` has mutual information at most
`log 2` (it is the binary entropy of the law of `g(Y)`). -/
theorem mutualInfo_ite_le_log_two {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (g : Y → Bool) : mutualInfo (fun y b => if g y = b then p y else 0) ≤ Real.log 2 := by
  set q : Bool → ℝ := fun b => ∑ y, if g y = b then p y else 0 with hq
  have h1 : mutualInfo (fun y b => if g y = b then p y else 0) =
      ∑ y, p y * Real.log (q (g y))⁻¹ := by
    rw [mutualInfo]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hrow : ∑ b', (if g y = b' then p y else 0) = p y := by simp
    have hterm : ∀ b, (if g y = b then p y else 0) *
        Real.log ((if g y = b then p y else 0) / (p y * ∑ y', if g y' = b then p y' else 0)) =
        if g y = b then p y * Real.log (q (g y))⁻¹ else 0 := by
      intro b
      split_ifs with hb
      · subst hb
        rcases eq_or_ne (p y) 0 with h0 | h0
        · simp [h0]
        · rw [div_mul_cancel_left₀ h0]
      · simp
    rw [hrow]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 : ∑ y, p y * Real.log (q (g y))⁻¹ = ∑ b, q b * Real.log (q b)⁻¹ := by
    simp only [hq, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp
  have h3 : q true + q false = 1 := by
    rw [← hp1, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases g y <;> simp
  have hq0 : ∀ b, 0 ≤ q b := fun b => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact hp y
    · exact le_rfl
  rw [h1, h2, Fintype.sum_bool]
  exact mul_log_inv_add_mul_log_inv_le (hq0 true) (hq0 false) h3

omit [Fintype Y] [Fintype Z] [DecidableEq ι] in
theorem signObs_nonneg {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) (v : Y → ι → ℝ) (s₀ : ι → ℝ)
    (y : Y) (p : Z × Bool) : 0 ≤ signObs π v s₀ y p := by
  simp only [signObs, fiberCompose]
  split_ifs
  · exact hπ _ _
  · exact le_rfl

omit [Fintype Y] [DecidableEq ι] in
theorem sum_signObs (π : Y → Z → ℝ) (v : Y → ι → ℝ) (s₀ : ι → ℝ) (y : Y) :
    ∑ p, signObs π v s₀ y p = ∑ z, π y z := by
  rw [signObs, sum_fiberCompose]
  simp

omit [DecidableEq ι] in
/-- Revealing one bit costs at most `log 2` nats, for a joint law of total mass one. -/
theorem mutualInfo_signObs_le {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z)
    (hπ1 : ∑ y, ∑ z, π y z = 1) (v : Y → ι → ℝ) (s₀ : ι → ℝ) :
    mutualInfo (signObs π v s₀) ≤ mutualInfo π + Real.log 2 := by
  have hρ : ∀ z y b, 0 ≤ (if decide (s₀ ⬝ᵥ v y = 1) = b then π y z else 0) := by
    intro z y b
    split_ifs
    · exact hπ y z
    · exact le_rfl
  have hsum : ∀ y z, ∑ b, (if decide (s₀ ⬝ᵥ v y = 1) = b then π y z else 0) = π y z := by
    intro y z
    simp
  rw [signObs, mutualInfo_fiberCompose hρ]
  simp only [hsum]
  refine add_le_add le_rfl ?_
  have hz : ∀ z, (∑ y, π y z) * mutualInfo (fun y b =>
      (∑ y', π y' z)⁻¹ * if decide (s₀ ⬝ᵥ v y = 1) = b then π y z else 0) ≤
      (∑ y, π y z) * Real.log 2 := by
    intro z
    rcases (Finset.sum_nonneg fun y _ => hπ y z : 0 ≤ ∑ y, π y z).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hpos.le
      simp only [mul_ite, mul_zero]
      refine mutualInfo_ite_le_log_two (fun y => mul_nonneg (inv_nonneg.2 hpos.le) (hπ y z)) ?_ _
      rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']
  refine (Finset.sum_le_sum fun z _ => hz z).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, Finset.sum_comm, hπ1, one_mul]

omit [DecidableEq ι] in
theorem posteriorCov_signObs_posSemidef {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z)
    (v : Y → ι → ℝ) (s₀ : ι → ℝ) : (posteriorCov (signObs π v s₀) v).PosSemidef := by
  refine posSemidef_sum _ fun p _ => posSemidef_sum _ fun y _ => ?_
  have h := posSemidef_vecMulVec_self_star (v y - posteriorMean (signObs π v s₀) v p)
  rw [star_trivial] at h
  exact h.smul (signObs_nonneg hπ v s₀ y p)

omit [DecidableEq ι] in
/-- After the sign is revealed, `⟨s₀, v⟩` has no posterior variance: `C s₀ = 0`. -/
theorem posteriorCov_signObs_mulVec {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z)
    {v : Y → ι → ℝ} {s₀ : ι → ℝ} (hs : ∀ y, s₀ ⬝ᵥ v y = 1 ∨ s₀ ⬝ᵥ v y = -1) :
    posteriorCov (signObs π v s₀) v *ᵥ s₀ = 0 := by
  refine (posteriorCov_signObs_posSemidef hπ v s₀).dotProduct_mulVec_zero_iff.1 ?_
  rw [star_trivial, ← condVar_dotProduct_eq]
  refine le_antisymm ?_ (condVar_nonneg (signObs_nonneg hπ v s₀) _)
  refine (condVar_le (signObs_nonneg hπ v s₀) _ fun p => if p.2 then 1 else -1).trans
    (le_of_eq ?_)
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun y _ => ?_
  obtain ⟨z, b⟩ := p
  simp only [signObs, fiberCompose]
  by_cases h : decide (s₀ ⬝ᵥ v y = 1) = b
  · rw [ite_eq_left h, ← eq_ite_of_decide_eq (hs y) h, sub_self]
    ring
  · rw [ite_eq_right h, zero_mul]

/-- **The covariance after the sign is revealed.** If the averaged posterior variance of every
linear test of the transformed vector `w_y = ⟨s_{t₀}, v_y⟩ (R⁻¹)^T v_y` (`anchorPoint`) is at
most `ε ‖u‖²`, then the averaged posterior covariance `C` of `v` under the refined observation
satisfies `u^T C u ≤ ε u^T R^T R u`. -/
theorem dotProduct_posteriorCov_signObs_le {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z)
    {v : Y → ι → ℝ} {s : T → ι → ℝ} {t₀ : T}
    (hs : ∀ y, s t₀ ⬝ᵥ v y = 1 ∨ s t₀ ⬝ᵥ v y = -1) {R : Matrix ι ι ℝ} (hR : IsUnit R.det)
    {ε : ℝ}
    (hvar : ∀ u : EuclideanSpace ℝ ι,
      condVar π (fun y => ⟪u, anchorPoint s t₀ v R y⟫_ℝ) ≤ ε * ‖u‖ ^ 2)
    (u : ι → ℝ) :
    u ⬝ᵥ posteriorCov (signObs π v (s t₀)) v *ᵥ u ≤ ε * (u ⬝ᵥ (Rᵀ * R) *ᵥ u) := by
  set f : Y → ℝ := fun y => (s t₀ ⬝ᵥ v y) * (u ⬝ᵥ v y) with hf
  set m : Z → ℝ := fun z => (∑ y', π y' z * f y') / ∑ y', π y' z with hm
  set u' : EuclideanSpace ℝ ι := WithLp.toLp 2 (R *ᵥ u) with hu'
  have hterm : ∀ z y b, signObs π v (s t₀) y (z, b) *
      (u ⬝ᵥ v y - (if b then 1 else -1) * m z) ^ 2 =
      if decide (s t₀ ⬝ᵥ v y = 1) = b then π y z * (f y - m z) ^ 2 else 0 := by
    intro z y b
    simp only [signObs, fiberCompose]
    by_cases h : decide (s t₀ ⬝ᵥ v y = 1) = b
    · rw [ite_eq_left h, ite_eq_left h, ← eq_ite_of_decide_eq (hs y) h]
      rcases hs y with h1 | h1 <;> simp only [hf, h1] <;> ring
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  have hfu : f = fun y => ⟪u', anchorPoint s t₀ v R y⟫_ℝ := by
    funext y
    rw [hf, anchorPoint, inner_toLp_right, hu', dotProduct_smul, smul_eq_mul,
      mulVec_dotProduct_inv_transpose_mulVec hR]
  have hnorm : ‖u'‖ ^ 2 = u ⬝ᵥ (Rᵀ * R) *ᵥ u := by
    rw [norm_sq_eq_dotProduct, hu', WithLp.ofLp_toLp, ← mulVec_mulVec, dotProduct_mulVec u Rᵀ,
      vecMul_transpose]
  rw [← condVar_dotProduct_eq, ← hnorm]
  calc condVar (signObs π v (s t₀)) (fun y => u ⬝ᵥ v y)
      ≤ ∑ p : Z × Bool, ∑ y, signObs π v (s t₀) y p *
          (u ⬝ᵥ v y - (if p.2 then 1 else -1) * m p.1) ^ 2 :=
        condVar_le (signObs_nonneg hπ v (s t₀)) _ _
    _ = condVar π f := by
        rw [Fintype.sum_prod_type, condVar]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [hm]
    _ ≤ ε * ‖u'‖ ^ 2 := hfu ▸ hvar u'

end CommunicationComplexity.CubeRootRank
