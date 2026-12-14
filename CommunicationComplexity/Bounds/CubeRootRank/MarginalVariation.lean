import CommunicationComplexity.Bounds.CubeRootRank.SupportChange
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The variational core of the preparation lemma

Part of the proof of Song–Zhang's lemma "A regular marginal law on the rows or columns of a
sign matrix". The paper minimizes `KL(λ ‖ π) + 𝒱_E(λ) / V` over supports `E ⊆ supp π` and laws
`λ` on `E`, where `𝒱_E(λ) = V_E(λ) + 2 Φ(E)` and
`V_E(λ) = log det(I + ε⁻¹ E_λ[z z^T])`. On a fixed support `Φ(E)` is a constant, so the
minimizing `λ` minimizes `objective π V ε z λ = KL(λ ‖ π) + V_E(λ) / V`. This file studies
that minimization for a finite nonempty index type `ι` (the support `E`; on an empty type there
is no probability law), weights `π_i > 0`, arbitrary
vectors `z_i ∈ ℝ^n` and `V, ε > 0`. With `B = E_λ[z z^T]`, `M = B + ε I` (`regMoment`) and the
leverage `l_i = z_i^T M⁻¹ z_i` (`lev`):

* `log_det_sub_log_det_le`: `log det N - log det M ≤ tr[M⁻¹ (N - M)]` for positive definite
  `M`, `N`; hence `V_E` is concave along laws (`regPot_sub_le`).
* `exists_isObjMin`: a minimizer exists.
* `IsObjMin.pos`: a minimizer has full support. Moving weight `t` to a missing atom `j` changes
  the entropy by at most `t log(t / π_j) - t KL` (`klSum_mixAt_le_of_eq_zero`) and the
  potential by `O(t)`; the total change of the objective is negative for sufficiently small
  positive `t`.
* `IsObjMin.log_div_add_lev_eq`: the first variation `log(λ_i / π_i) + l_i / V = c` with
  `c = KL(λ ‖ π) + E_λ[l] / V`. The proof moves weight `t` to a present atom
  (`klSum_mixAt_le_of_pos`), which gives `≥ c` at each atom; the `λ`-average of the left-hand
  side is `c`, so equality holds.
* `IsObjMin.log_div_le`: `log(λ_i / π_i) ≤ KL(λ ‖ π) + d / V`, from `l_i ≥ 0` and
  `E_λ[l] ≤ d`. This is the step of Part (a) after the bound on `KL(λ ‖ π)`.
* `IsObjMin.trace_sub_log_det_le`: for every law `ρ`,
  `tr[M⁻¹ (M_ρ - M)] - (log det M_ρ - log det M) ≤ V · KL(ρ ‖ λ)`. With
  `C_ρ = M^{-1/2} M_ρ M^{-1/2}` the left-hand side is the paper's `tr[C_ρ - I - log C_ρ]`; the
  matrix logarithm is not used here.

## Out of scope

The minimization over supports and the comparison with `π` that bounds `KL(λ ‖ π)`, the
spectral floor `B ⪰ n^{-16} I` and Part (b), the variance bound of Part (c) (the second
variation behind it is in `SecondVariation.lean`), Part (d), and every estimate that needs `n` large. So no part of the lemma is proved
here in the paper's form.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-! ### Concavity of the log determinant -/

omit [Fintype ι] in
/-- `log det C ≤ tr C - d` for a positive definite `C` (`log u ≤ u - 1` on the eigenvalues). -/
theorem log_det_le_trace_sub {C : Matrix n n ℝ} (hC : C.PosDef) :
    Real.log C.det ≤ C.trace - Fintype.card n := by
  rw [hC.1.det_eq_prod_eigenvalues, hC.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hC.eigenvalues_pos i).ne')]
  calc ∑ i, Real.log (hC.1.eigenvalues i) ≤ ∑ i, (hC.1.eigenvalues i - 1) :=
        Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hC.eigenvalues_pos i)
    _ = _ := by simp [Finset.sum_sub_distrib]

omit [Fintype ι] in
/-- For positive definite `M`, `N`: `log det N - log det M ≤ tr[M⁻¹ (N - M)]`. -/
theorem log_det_sub_log_det_le {M N : Matrix n n ℝ} (hM : M.PosDef) (hN : N.PosDef) :
    Real.log N.det - Real.log M.det ≤ (M⁻¹ * (N - M)).trace := by
  have hM0 : (0 : Matrix n n ℝ) ≤ M := Matrix.nonneg_iff_posSemidef.2 hM.posSemidef
  set R : Matrix n n ℝ := CFC.sqrt M with hR
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM0
  have hRt : Rᵀ = R := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).1
  have hdetM := hM.det_pos
  have hdetRR : R.det * R.det = M.det := by rw [← det_mul, hRR]
  have hdetR : R.det ≠ 0 := fun h => hdetM.ne' (by rw [← hdetRR, h, zero_mul])
  have hRu : IsUnit R.det := hdetR.isUnit
  have hRit : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRt]
  have hinj : Function.Injective (R⁻¹).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (Matrix.isUnit_nonsing_inv_det_iff.2 hRu))
  have hC : (R⁻¹ * N * R⁻¹).PosDef := by
    have := hN.conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial, hRit] at this
  have hMinv : M⁻¹ = R⁻¹ * R⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
  have hdet : (R⁻¹ * N * R⁻¹).det = N.det / M.det := by
    rw [det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', ← hdetRR]
    field_simp
  have htr : (R⁻¹ * N * R⁻¹).trace = (M⁻¹ * N).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hMinv]
  have h := log_det_le_trace_sub hC
  rw [hdet, htr, Real.log_div hN.det_pos.ne' hdetM.ne'] at h
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.nonsing_inv_mul _ hdetM.ne'.isUnit, Matrix.trace_one]
  exact h

/-! ### The regularized moment -/

/-- The regularized second moment `B + ε I`, `B = ∑ lam_i z_i z_i^T`. -/
noncomputable def regMoment (ε : ℝ) (lam : ι → ℝ) (z : ι → n → ℝ) : Matrix n n ℝ :=
  moment lam z + ε • 1

omit [Fintype n] in
theorem regMoment_def (ε : ℝ) (lam : ι → ℝ) (z : ι → n → ℝ) :
    regMoment ε lam z = moment lam z + ε • 1 := rfl

theorem posDef_regMoment {ε : ℝ} (hε : 0 < ε) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (z : ι → n → ℝ) : (regMoment ε lam z).PosDef := by
  have hH : (regMoment ε lam z).IsHermitian := by
    rw [regMoment]
    exact (isHermitian_moment lam z).add (by ext a b; simp [Matrix.one_apply, eq_comm])
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
  have h1 := (posSemidef_moment hlam z).dotProduct_mulVec_nonneg x
  have h2 : 0 < x ⬝ᵥ x := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_self_nonneg _) fun h => hx ?_
    exact dotProduct_self_eq_zero.1 h.symm
  simp only [star_trivial] at h1 ⊢
  rw [regMoment, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  nlinarith

omit [Fintype n] in
theorem regMoment_sub (ε : ℝ) (rho lam : ι → ℝ) (z : ι → n → ℝ) :
    regMoment ε rho z - regMoment ε lam z = moment (rho - lam) z := by
  simp [regMoment, moment, sub_smul, Finset.sum_sub_distrib]

/-- The leverage `l_i = z_i^T (B + ε I)⁻¹ z_i` of the atom `i`. -/
noncomputable def lev (ε : ℝ) (z : ι → n → ℝ) (lam : ι → ℝ) (i : ι) : ℝ :=
  z i ⬝ᵥ (regMoment ε lam z)⁻¹ *ᵥ z i

theorem lev_def (ε : ℝ) (z : ι → n → ℝ) (lam : ι → ℝ) (i : ι) :
    lev ε z lam i = z i ⬝ᵥ (regMoment ε lam z)⁻¹ *ᵥ z i := rfl

theorem lev_nonneg {ε : ℝ} (hε : 0 < ε) (z : ι → n → ℝ) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (i : ι) : 0 ≤ lev ε z lam i := by
  have := (posDef_regMoment hε hlam z).inv.posSemidef.dotProduct_mulVec_nonneg (z i)
  rw [star_trivial] at this
  exact this

/-- `E_lam[l] = tr[(B + ε I)⁻¹ B] ≤ d`. -/
theorem sum_mul_lev_le {ε : ℝ} (hε : 0 < ε) (z : ι → n → ℝ) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) : ∑ i, lam i * lev ε z lam i ≤ Fintype.card n := by
  have hM := posDef_regMoment hε hlam z
  have h1 : ∑ i, lam i * lev ε z lam i = ((regMoment ε lam z)⁻¹ * moment lam z).trace :=
    (trace_mul_moment _ lam z).symm
  have h2 : moment lam z = regMoment ε lam z - ε • 1 := by simp [regMoment]
  rw [h1, h2, Matrix.mul_sub, Matrix.trace_sub, Matrix.nonsing_inv_mul _ hM.det_pos.ne'.isUnit,
    Matrix.trace_one, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have : 0 ≤ ((regMoment ε lam z)⁻¹).trace := hM.inv.posSemidef.trace_nonneg
  nlinarith

/-! ### The objective -/

omit [Fintype n] [DecidableEq n] in
/-- The relative entropy `KL(ρ ‖ π) = ∑ ρ_i log(ρ_i / π_i)`, with `0 log 0 = 0`. -/
noncomputable def klSum (rho π : ι → ℝ) : ℝ :=
  ∑ i, rho i * Real.log (rho i / π i)

omit [Fintype n] [DecidableEq n] in
theorem klSum_def (rho π : ι → ℝ) : klSum rho π = ∑ i, rho i * Real.log (rho i / π i) := rfl

/-- The regularized potential `V_E(lam) = log det(I + ε⁻¹ E_lam[z z^T])`. -/
noncomputable def regPot (ε : ℝ) (z : ι → n → ℝ) (lam : ι → ℝ) : ℝ :=
  Real.log (1 + ε⁻¹ • moment lam z).det

theorem regPot_def (ε : ℝ) (z : ι → n → ℝ) (lam : ι → ℝ) :
    regPot ε z lam = Real.log (1 + ε⁻¹ • moment lam z).det := rfl

theorem regPot_eq {ε : ℝ} (hε : 0 < ε) (z : ι → n → ℝ) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    regPot ε z lam = Real.log (regMoment ε lam z).det - Fintype.card n * Real.log ε := by
  have h : 1 + ε⁻¹ • moment lam z = ε⁻¹ • regMoment ε lam z := by
    rw [regMoment, smul_add, smul_smul, inv_mul_cancel₀ hε.ne', one_smul, add_comm]
  rw [regPot, h, det_smul, Real.log_mul (pow_ne_zero _ (inv_pos.2 hε).ne')
    (posDef_regMoment hε hlam z).det_pos.ne', Real.log_pow, Real.log_inv]
  ring

/-- The objective `KL(lam ‖ π) + V_E(lam) / V` on a fixed support. -/
noncomputable def objective (π : ι → ℝ) (V ε : ℝ) (z : ι → n → ℝ) (lam : ι → ℝ) : ℝ :=
  klSum lam π + regPot ε z lam / V

theorem objective_def (π : ι → ℝ) (V ε : ℝ) (z : ι → n → ℝ) (lam : ι → ℝ) :
    objective π V ε z lam = klSum lam π + regPot ε z lam / V := rfl

/-- `lam` is a probability law minimizing the objective over all probability laws. -/
def IsObjMin (π : ι → ℝ) (V ε : ℝ) (z : ι → n → ℝ) (lam : ι → ℝ) : Prop :=
  IsLaw lam ∧ ∀ rho, IsLaw rho → objective π V ε z lam ≤ objective π V ε z rho

theorem mul_log_div_eq (x : ℝ) {p : ℝ} (hp : p ≠ 0) :
    x * Real.log (x / p) = x * Real.log x - x * Real.log p := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.log_div hx hp]; ring

/-- A minimizer exists: the objective is continuous on the compact set of laws. The proof does
not use `0 < V`; the hypothesis excludes `V = 0`, where division by zero would erase the
potential from the objective. -/
theorem exists_isObjMin [Nonempty ι] {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {V : ℝ} (_hV : 0 < V)
    {ε : ℝ} (hε : 0 < ε) (z : ι → n → ℝ) : ∃ lam, IsObjMin π V ε z lam := by
  classical
  have hkl : Continuous fun lam : ι → ℝ => klSum lam π := by
    refine continuous_finsetSum _ fun i _ => ?_
    simp only [mul_log_div_eq _ (hπ i).ne']
    exact (Real.continuous_mul_log.comp (continuous_apply i)).sub
      ((continuous_apply i).mul continuous_const)
  have hdet : Continuous fun lam : ι → ℝ => (regMoment ε lam z).det :=
    ((continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).add
      continuous_const).matrix_det
  have hpot : ContinuousOn (fun lam : ι → ℝ => regPot ε z lam) {lam | IsLaw lam} := by
    refine ContinuousOn.congr (f := fun lam : ι → ℝ =>
      Real.log (regMoment ε lam z).det - Fintype.card n * Real.log ε) ?_
      fun lam hlam => regPot_eq hε z hlam.1
    exact (hdet.continuousOn.log fun lam hlam =>
      (posDef_regMoment hε hlam.1 z).det_pos.ne').sub continuousOn_const
  have hobj : ContinuousOn (fun lam : ι → ℝ => objective π V ε z lam) {lam | IsLaw lam} :=
    hkl.continuousOn.add (hpot.div_const V)
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨lam, hlam, hmin⟩ := isCompact_setOf_isLaw.exists_isMinOn ⟨_, isLaw_single i⟩ hobj
  exact ⟨lam, hlam, fun rho hrho => hmin hrho⟩

/-- Concavity of the regularized potential along laws:
`V_E(ρ) - V_E(lam) ≤ ∑ (ρ_i - lam_i) l_i`. -/
theorem regPot_sub_le {ε : ℝ} (hε : 0 < ε) (z : ι → n → ℝ) {rho lam : ι → ℝ}
    (hrho : ∀ i, 0 ≤ rho i) (hlam : ∀ i, 0 ≤ lam i) :
    regPot ε z rho - regPot ε z lam ≤ ∑ i, (rho i - lam i) * lev ε z lam i := by
  have h := log_det_sub_log_det_le (posDef_regMoment hε hlam z) (posDef_regMoment hε hrho z)
  rw [regMoment_sub, trace_mul_moment] at h
  rw [regPot_eq hε z hrho, regPot_eq hε z hlam]
  simpa [lev] using h

/-! ### Moving mass to one atom -/

open Classical in
/-- The law `(1 - t) lam + t δ_j`. -/
noncomputable def mixAt (t : ℝ) (lam : ι → ℝ) (j : ι) : ι → ℝ :=
  fun i => (1 - t) * lam i + if i = j then t else 0

omit [Fintype n] [DecidableEq n] in
theorem isLaw_mixAt {lam : ι → ℝ} (hlam : IsLaw lam) (j : ι) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : IsLaw (mixAt t lam j) := by
  classical
  refine ⟨fun i => ?_, ?_⟩
  · have := hlam.1 i
    unfold mixAt
    split_ifs <;> nlinarith
  · simp [mixAt, Finset.sum_add_distrib, ← Finset.mul_sum, hlam.2]

theorem regPot_mixAt_sub_le {ε : ℝ} (hε : 0 < ε) (z : ι → n → ℝ) {lam : ι → ℝ}
    (hlam : IsLaw lam) (j : ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    regPot ε z (mixAt t lam j) - regPot ε z lam ≤
      t * (lev ε z lam j - ∑ i, lam i * lev ε z lam i) := by
  classical
  refine (regPot_sub_le hε z (isLaw_mixAt hlam j ht0 ht1).1 hlam.1).trans (le_of_eq ?_)
  have h : ∀ i, (mixAt t lam j i - lam i) * lev ε z lam i =
      t * ((if i = j then lev ε z lam i else 0) - lam i * lev ε z lam i) := by
    intro i
    unfold mixAt
    split_ifs <;> ring
  simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

omit [Fintype ι] [Fintype n] [DecidableEq n] in
theorem scale_mul_log_div (x : ℝ) {p t : ℝ} (hp : p ≠ 0) (ht : t < 1) :
    (1 - t) * x * Real.log ((1 - t) * x / p) =
      (1 - t) * x * Real.log (1 - t) + (1 - t) * (x * Real.log (x / p)) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [mul_div_assoc, Real.log_mul (by linarith : (1 - t) ≠ 0) (div_ne_zero hx hp)]
    ring

omit [Fintype n] [DecidableEq n] in
/-- A missing atom: if `lam_j = 0` then
`KL(lam_t ‖ π) ≤ (1 - t) KL(lam ‖ π) + t log(t / π_j)`. -/
theorem klSum_mixAt_le_of_eq_zero {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {lam : ι → ℝ}
    (hlam : IsLaw lam) {j : ι} (hj : lam j = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    klSum (mixAt t lam j) π ≤ (1 - t) * klSum lam π + t * Real.log (t / π j) := by
  classical
  have hterm : ∀ i, mixAt t lam j i * Real.log (mixAt t lam j i / π i) =
      (1 - t) * lam i * Real.log (1 - t) + (1 - t) * (lam i * Real.log (lam i / π i)) +
        if i = j then t * Real.log (t / π j) else 0 := by
    intro i
    unfold mixAt
    by_cases hij : i = j
    · subst hij
      simp [hj]
    · simp only [hij, ite_false, add_zero]
      exact scale_mul_log_div _ (hπ i).ne' ht1
  have hlog : Real.log (1 - t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  simp only [klSum, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hlam.2,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  nlinarith

omit [Fintype n] [DecidableEq n] in
/-- A present atom: if `lam_j > 0` then
`KL(lam_t ‖ π) ≤ (1 - t) KL(lam ‖ π) + t log(lam_j / π_j) + t² / ((1 - t) lam_j)`. -/
theorem klSum_mixAt_le_of_pos {π : ι → ℝ} (hπ : ∀ i, 0 < π i) {lam : ι → ℝ}
    (hlam : IsLaw lam) {j : ι} (hj : 0 < lam j) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    klSum (mixAt t lam j) π ≤
      (1 - t) * klSum lam π + t * Real.log (lam j / π j) + t ^ 2 / ((1 - t) * lam j) := by
  classical
  have h1t : 0 < 1 - t := by linarith
  have hden : 0 < (1 - t) * lam j := mul_pos h1t hj
  have hterm : ∀ i, mixAt t lam j i * Real.log (mixAt t lam j i / π i) ≤
      (1 - t) * lam i * Real.log (1 - t) + (1 - t) * (lam i * Real.log (lam i / π i)) +
        if i = j then t * Real.log (1 - t) + t * Real.log (lam j / π j) +
          ((1 - t) * lam j + t) * (t / ((1 - t) * lam j)) else 0 := by
    intro i
    unfold mixAt
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hy : 0 < (1 - t) * lam i + t := by positivity
      have hfac : ((1 - t) * lam i + t) / π i =
          (1 - t) * (lam i / π i) * (1 + t / ((1 - t) * lam i)) := by
        field_simp
      have hlogle : Real.log (((1 - t) * lam i + t) / π i) ≤
          Real.log (1 - t) + Real.log (lam i / π i) + t / ((1 - t) * lam i) := by
        have hpos : 0 < 1 + t / ((1 - t) * lam i) := by positivity
        rw [hfac, Real.log_mul (mul_pos h1t (div_pos hj (hπ i))).ne' hpos.ne',
          Real.log_mul h1t.ne' (div_pos hj (hπ i)).ne']
        have := Real.log_le_sub_one_of_pos hpos
        linarith
      have := mul_le_mul_of_nonneg_left hlogle hy.le
      linarith
    · simp only [hij, ite_false, add_zero]
      exact (scale_mul_log_div _ (hπ i).ne' ht1).le
  have hlog : Real.log (1 - t) ≤ -t := by
    have := Real.log_le_sub_one_of_pos h1t
    linarith
  have hfrac : ((1 - t) * lam j + t) * (t / ((1 - t) * lam j)) =
      t + t ^ 2 / ((1 - t) * lam j) := by
    field_simp
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hlam.2,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hfrac, klSum]
  nlinarith

/-! ### The minimizer -/

namespace IsObjMin

variable {π : ι → ℝ} {V ε : ℝ} {z : ι → n → ℝ} {lam : ι → ℝ}

/-- Comparing the minimizer with `(1 - t) lam + t δ_j`. The proof does not use `π_i > 0`; the
hypothesis excludes priors with a zero weight, where `klSum` is not the relative entropy. -/
theorem step (h : IsObjMin π V ε z lam) (_hπ : ∀ i, 0 < π i) (hV : 0 < V) (hε : 0 < ε) (j : ι)
    {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ klSum (mixAt t lam j) π - klSum lam π +
      t * (lev ε z lam j - ∑ i, lam i * lev ε z lam i) / V := by
  have h1 := h.2 _ (isLaw_mixAt h.1 j ht0.le ht1.le)
  have h2 := div_le_div_of_nonneg_right (regPot_mixAt_sub_le hε z h.1 j ht0.le ht1.le) hV.le
  rw [objective, objective] at h1
  rw [sub_div] at h2
  linarith

/-- A minimizer has full support: a missing atom of weight `t` would change the entropy by
`t log t + O(t)` and the potential by `O(t)`. -/
theorem pos (h : IsObjMin π V ε z lam) (hπ : ∀ i, 0 < π i) (hV : 0 < V) (hε : 0 < ε) (j : ι) :
    0 < lam j := by
  refine lt_of_le_of_ne (h.1.1 j) fun hj => ?_
  set D := lev ε z lam j - ∑ i, lam i * lev ε z lam i with hD
  set K := klSum lam π - D / V with hK
  have hpos : 0 < π j * Real.exp (K - 1) := mul_pos (hπ j) (Real.exp_pos _)
  set t := min (1 / 2) (π j * Real.exp (K - 1)) with ht
  have ht0 : 0 < t := lt_min (by norm_num) hpos
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1 := h.step hπ hV hε j ht0 ht1
  have h2 := klSum_mixAt_le_of_eq_zero hπ h.1 hj.symm ht0 ht1
  have h3 : Real.log (t / π j) ≤ K - 1 := by
    rw [← Real.log_exp (K - 1)]
    refine Real.log_le_log (div_pos ht0 (hπ j)) ?_
    rw [div_le_iff₀ (hπ j), mul_comm]
    exact min_le_right _ _
  have h4 : 0 ≤ t * (Real.log (t / π j) - K) := by
    have : t * (Real.log (t / π j) - K) =
        -t * klSum lam π + t * Real.log (t / π j) + t * D / V := by
      rw [hK]; ring
    rw [this, ← hD] at *
    linarith
  nlinarith

/-- The first variation, as an inequality:
`KL(lam ‖ π) + E_lam[l] / V ≤ log(lam_j / π_j) + l_j / V`. -/
theorem le_log_div_add_lev (h : IsObjMin π V ε z lam) (hπ : ∀ i, 0 < π i) (hV : 0 < V)
    (hε : 0 < ε) (j : ι) :
    klSum lam π + (∑ i, lam i * lev ε z lam i) / V ≤
      Real.log (lam j / π j) + lev ε z lam j / V := by
  have hj := h.pos hπ hV hε j
  set D := lev ε z lam j - ∑ i, lam i * lev ε z lam i with hD
  set Q := Real.log (lam j / π j) - klSum lam π + D / V with hQ
  suffices hQ0 : 0 ≤ Q by
    rw [hQ, hD, sub_div] at hQ0
    linarith
  by_contra hneg
  rw [not_le] at hneg
  set t := min (1 / 2) (-Q * lam j / 4) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by nlinarith)
  have hthalf : t ≤ 1 / 2 := min_le_left _ _
  have ht1 : t < 1 := hthalf.trans_lt (by norm_num)
  have ht2 : t ≤ -Q * lam j / 4 := min_le_right _ _
  have h1 := h.step hπ hV hε j ht0 ht1
  have h2 := klSum_mixAt_le_of_pos hπ h.1 hj ht0 ht1
  have hden : 0 < (1 - t) * lam j := mul_pos (by linarith) hj
  have h3 : 0 ≤ t * (Q + t / ((1 - t) * lam j)) := by
    have : t * (Q + t / ((1 - t) * lam j)) = -t * klSum lam π + t * Real.log (lam j / π j) +
        t ^ 2 / ((1 - t) * lam j) + t * D / V := by
      rw [hQ]; field_simp; ring
    rw [this, ← hD] at *
    linarith
  have h4 : 0 ≤ Q + t / ((1 - t) * lam j) := nonneg_of_mul_nonneg_right h3 ht0
  have h5 : t / ((1 - t) * lam j) ≤ -Q / 2 := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg (neg_nonneg.2 hneg.le) (mul_nonneg (sub_nonneg.2 hthalf) hj.le)]
  linarith

/-- The first variation: `log(lam_j / π_j) + l_j / V = c` at every atom, with
`c = KL(lam ‖ π) + E_lam[l] / V`. -/
theorem log_div_add_lev_eq (h : IsObjMin π V ε z lam) (hπ : ∀ i, 0 < π i) (hV : 0 < V)
    (hε : 0 < ε) (j : ι) :
    Real.log (lam j / π j) + lev ε z lam j / V =
      klSum lam π + (∑ i, lam i * lev ε z lam i) / V := by
  set c := klSum lam π + (∑ i, lam i * lev ε z lam i) / V with hc
  have hge := fun i => h.le_log_div_add_lev hπ hV hε i
  have hsum : ∑ i, lam i * (Real.log (lam i / π i) + lev ε z lam i / V - c) = 0 := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, h.1.2, one_mul]
    rw [hc, klSum, Finset.sum_div]
    have : ∀ i, lam i * (lev ε z lam i / V) = lam i * lev ε z lam i / V := fun i => by ring
    simp only [this]
    ring
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (h.1.1 i) (sub_nonneg.2 (hge i))).1 hsum j (Finset.mem_univ j)
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd h1 (h.pos hπ hV hε j).ne'
  · linarith

/-- The likelihood bound of Part (a): `log(lam_j / π_j) ≤ KL(lam ‖ π) + d / V`. -/
theorem log_div_le (h : IsObjMin π V ε z lam) (hπ : ∀ i, 0 < π i) (hV : 0 < V) (hε : 0 < ε)
    (j : ι) : Real.log (lam j / π j) ≤ klSum lam π + Fintype.card n / V := by
  have h1 := h.log_div_add_lev_eq hπ hV hε j
  have h2 : 0 ≤ lev ε z lam j / V := div_nonneg (lev_nonneg hε z h.1.1 j) hV.le
  have h3 := div_le_div_of_nonneg_right (sum_mul_lev_le hε z h.1.1) hV.le
  linarith

/-- The tangent-deficit inequality of Part (c). With `M = B + ε I` for the minimizer and
`M_ρ` for another law `ρ`: `tr[M⁻¹ (M_ρ - M)] - (log det M_ρ - log det M) ≤ V · KL(ρ ‖ lam)`.
The left-hand side is the paper's `tr[C_ρ - I - log C_ρ]`, `C_ρ = M^{-1/2} M_ρ M^{-1/2}`. -/
theorem trace_sub_log_det_le (h : IsObjMin π V ε z lam) (hπ : ∀ i, 0 < π i) (hV : 0 < V)
    (hε : 0 < ε) {rho : ι → ℝ} (hrho : IsLaw rho) :
    ((regMoment ε lam z)⁻¹ * (regMoment ε rho z - regMoment ε lam z)).trace -
        (Real.log (regMoment ε rho z).det - Real.log (regMoment ε lam z).det) ≤
      V * klSum rho lam := by
  have hmin := h.2 rho hrho
  rw [objective, objective, regPot_eq hε z hrho.1, regPot_eq hε z h.1.1] at hmin
  set c := klSum lam π + (∑ i, lam i * lev ε z lam i) / V with hc
  have ha : ∀ i, Real.log (lam i / π i) = c - lev ε z lam i / V := fun i => by
    have := h.log_div_add_lev_eq hπ hV hε i
    linarith
  have hsplit : klSum rho π = klSum rho lam + ∑ i, rho i * Real.log (lam i / π i) := by
    rw [klSum, klSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hr : rho i = 0
    · simp [hr]
    · have hl := (h.pos hπ hV hε i).ne'
      have : rho i / π i = rho i / lam i * (lam i / π i) := by field_simp
      rw [this, Real.log_mul (div_ne_zero hr hl) (div_ne_zero hl (hπ i).ne')]
      ring
  have htr : ((regMoment ε lam z)⁻¹ * (regMoment ε rho z - regMoment ε lam z)).trace =
      ∑ i, (rho i - lam i) * lev ε z lam i := by
    rw [regMoment_sub, trace_mul_moment]
    rfl
  have hdiff : klSum rho π - klSum lam π =
      klSum rho lam - (∑ i, (rho i - lam i) * lev ε z lam i) / V := by
    rw [hsplit]
    have : klSum lam π = ∑ i, lam i * Real.log (lam i / π i) := rfl
    rw [this, add_sub_assoc, ← Finset.sum_sub_distrib, Finset.sum_div]
    congr 1
    simp only [ha]
    have h1 : ∀ i, rho i * (c - lev ε z lam i / V) - lam i * (c - lev ε z lam i / V) =
        (rho i - lam i) * c - (rho i - lam i) * lev ε z lam i / V := fun i => by ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hrho.2, h.1.2, sub_self, zero_mul,
      zero_sub]
  rw [htr]
  have hX : (∑ i, (rho i - lam i) * lev ε z lam i) / V -
      (Real.log (regMoment ε rho z).det - Real.log (regMoment ε lam z).det) / V ≤
      klSum rho lam := by
    have : (Real.log (regMoment ε rho z).det - Real.log (regMoment ε lam z).det) / V =
        (Real.log (regMoment ε rho z).det - Fintype.card n * Real.log ε) / V -
          (Real.log (regMoment ε lam z).det - Fintype.card n * Real.log ε) / V := by ring
    rw [this]
    linarith
  rw [← sub_div, div_le_iff₀ hV] at hX
  linarith

end IsObjMin

end CommunicationComplexity.CubeRootRank
