import CommunicationComplexity.Bounds.CubeRootRank.MarginalVariation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The second variation in the preparation lemma

Part (c) of Song–Zhang's lemma "A regular marginal law on the rows or columns of a sign
matrix" starts from the bound

`‖M^{-1/2} E_λ[f z z^T] M^{-1/2}‖_HS² ≤ V E_λ[f²]`

for the minimizing law `λ`, `M = E_λ[z z^T] + ε I`, and every real function `f` with
`E_λ[f] = 0`. This file proves it on a fixed finite nonempty support, for a minimizer of the
objective of `MarginalVariation.lean`, as

`tr[M⁻¹ H M⁻¹ H] ≤ V ∑ λ_i f_i²`, `H = ∑ λ_i f_i z_i z_i^T`

(`IsObjMin.trace_inv_mul_moment_sq_le`). The left-hand side is the squared Hilbert–Schmidt
norm of `S = M^{-1/2} H M^{-1/2}`.

The paper applies the tangent-deficit inequality to `ρ_t = (1 + t f) λ`, divides by `t²/2`
and lets `t → 0`. Here the limit is replaced by explicit third-order remainders:

* `exists_spectral_sums`: for a real symmetric `S` there are reals `μ_j` with `tr S = ∑ μ_j`,
  `tr S² = ∑ μ_j²` and `det(1 + tS) = ∏ (1 + t μ_j)` for all `t`;
* `sub_log_one_add_ge`, `one_add_mul_log_le`: for `|x| ≤ 1/2`,
  `x - log(1 + x) ≥ x²/2 - 2|x|³` and `(1 + x) log(1 + x) ≤ x + x²/2 + 4|x|³`;
* `trace_sub_log_det_ge`: `t tr S - log det(1 + tS) ≥ t² tr(S²)/2 - 2 t³ A₃` for some
  `A₃ ≥ 0` depending on `S` (the proof takes `A₃ = ∑|μ_j|³`) and all small
  `t > 0`;
* `klSum_tilt_le`: `KL((1 + tf) λ ‖ λ) ≤ t² E_λ[f²]/2 + 4 t³ E_λ[|f|³]` for small `t > 0`.

Together they give `tr S² ≤ V E_λ[f²] + c t` for all small `t > 0`, hence the bound.

## Out of scope

The variance bound `Var_λ(e^* A e) ≤ 4V ‖A‖_HS²` of Part (c), which also needs the spectral
floor of Part (b), and Part (d).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-! ### Spectral sums -/

omit [Fintype ι] in
/-- For a real symmetric matrix `S` there are reals `μ_j` (its eigenvalues) with
`tr S = ∑ μ_j`, `tr S² = ∑ μ_j²` and `det(1 + tS) = ∏ (1 + t μ_j)`. -/
theorem exists_spectral_sums {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    ∃ μ : n → ℝ, S.trace = ∑ j, μ j ∧ (S * S).trace = ∑ j, μ j ^ 2 ∧
      ∀ t : ℝ, (1 + t • S).det = ∏ j, (1 + t * μ j) := by
  set U : Matrix n n ℝ := (hS.eigenvectorUnitary : Matrix n n ℝ) with hU
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hsp : S = U * diagonal hS.eigenvalues * star U := by
    have := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  generalize hS.eigenvalues = μ at hsp
  refine ⟨μ, ?_, ?_, fun t => ?_⟩
  · rw [congrArg Matrix.trace hsp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1,
      Matrix.one_mul, trace_diagonal]
  · have : S * S = U * (diagonal μ * diagonal μ) * star U := by
      conv_lhs => rw [hsp]
      calc U * diagonal μ * star U * (U * diagonal μ * star U)
          = U * diagonal μ * (star U * U) * diagonal μ * star U := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, diagonal_mul_diagonal,
      trace_diagonal]
    simp [sq]
  · have : 1 + t • S = U * diagonal (fun j => 1 + t * μ j) * star U := by
      have hd : diagonal (fun j => 1 + t * μ j) = 1 + t • diagonal μ := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h2, Matrix.mul_smul,
        Matrix.smul_mul, ← hsp]
    rw [this, det_mul, det_mul, det_diagonal, mul_right_comm, ← det_mul, h2, det_one, one_mul]

/-! ### Second-order bounds for the logarithm -/

theorem abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * |x| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  rw [abs_neg] at h
  have h1 : (∑ i ∈ Finset.range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -x) =
      Real.log (1 + x) - (x - x ^ 2 / 2) := by
    simp [Finset.sum_range_succ]
    ring
  rw [h1] at h
  refine h.trans ?_
  have ha := pow_nonneg (abs_nonneg x) 3
  rw [show (2 + 1 : ℕ) = 3 from rfl, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - 2 * |x|)]

theorem sub_log_one_add_ge {x : ℝ} (hx : |x| ≤ 1 / 2) :
    x ^ 2 / 2 - 2 * |x| ^ 3 ≤ x - Real.log (1 + x) := by
  have := (abs_le.1 (abs_log_one_add_sub_le hx)).2
  linarith

theorem one_add_mul_log_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (1 + x) * Real.log (1 + x) ≤ x + x ^ 2 / 2 + 4 * |x| ^ 3 := by
  have h1 := (abs_le.1 (abs_log_one_add_sub_le hx)).2
  have hxl := (abs_le.1 hx).1
  have hxu := (abs_le.1 hx).2
  have h3 : -(|x| ^ 3) ≤ x ^ 3 := by rw [← abs_pow]; exact neg_abs_le _
  have ha := pow_nonneg (abs_nonneg x) 3
  have h2 : (1 + x) * Real.log (1 + x) ≤ (1 + x) * (x - x ^ 2 / 2 + 2 * |x| ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-! ### The tangent deficit to second order -/

omit [Fintype ι] in
/-- For a real symmetric `S` there are `b, A₃ ≥ 0` such that for `t > 0` with `t b ≤ 1/2`:
`det(1 + tS) > 0` and `t² tr(S²)/2 - 2 t³ A₃ ≤ t tr S - log det(1 + tS)`. -/
theorem trace_sub_log_det_ge {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    ∃ b A₃ : ℝ, 0 ≤ b ∧ 0 ≤ A₃ ∧ ∀ t : ℝ, 0 < t → t * b ≤ 1 / 2 →
      0 < (1 + t • S).det ∧
      t ^ 2 * (S * S).trace / 2 - 2 * t ^ 3 * A₃ ≤ t * S.trace - Real.log (1 + t • S).det := by
  obtain ⟨μ, h1, h2, h3⟩ := exists_spectral_sums hS
  refine ⟨∑ j, |μ j|, ∑ j, |μ j| ^ 3, Finset.sum_nonneg fun j _ => abs_nonneg _,
    Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) 3, fun t ht hb => ?_⟩
  have hx : ∀ j, |t * μ j| ≤ 1 / 2 := fun j => by
    rw [abs_mul, abs_of_pos ht]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) hb
    exact Finset.single_le_sum (fun i _ => abs_nonneg (μ i)) (Finset.mem_univ j)
  have hpos : ∀ j, 0 < 1 + t * μ j := fun j => by
    have := (abs_le.1 (hx j)).1
    linarith
  refine ⟨by rw [h3]; exact Finset.prod_pos fun j _ => hpos j, ?_⟩
  rw [h3, Real.log_prod (fun j _ => (hpos j).ne'), h1, h2, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := sub_log_one_add_ge (hx j)
  rw [abs_mul, abs_of_pos ht] at this
  calc t ^ 2 * μ j ^ 2 / 2 - 2 * t ^ 3 * |μ j| ^ 3
      = (t * μ j) ^ 2 / 2 - 2 * (t * |μ j|) ^ 3 := by ring
    _ ≤ _ := this

omit [Fintype n] [DecidableEq n] in
/-- `KL((1 + tf) λ ‖ λ) ≤ t² E_λ[f²]/2 + 4 t³ E_λ[|f|³]` when `E_λ[f] = 0` and `t |f_i| ≤ 1/2`. -/
theorem klSum_tilt_le {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (f : ι → ℝ)
    (hf : ∑ i, lam i * f i = 0) {t : ℝ} (ht : 0 < t) (hsmall : ∀ i, t * |f i| ≤ 1 / 2) :
    klSum (fun i => lam i * (1 + t * f i)) lam ≤
      t ^ 2 * (∑ i, lam i * f i ^ 2) / 2 + 4 * t ^ 3 * ∑ i, lam i * |f i| ^ 3 := by
  have hterm : ∀ i, lam i * (1 + t * f i) * Real.log (lam i * (1 + t * f i) / lam i) ≤
      t * (lam i * f i) + t ^ 2 * (lam i * f i ^ 2) / 2 + 4 * t ^ 3 * (lam i * |f i| ^ 3) := by
    intro i
    have hx : |t * f i| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos ht]; exact hsmall i
    have h1 := one_add_mul_log_le hx
    rw [abs_mul, abs_of_pos ht] at h1
    rw [mul_div_cancel_left₀ _ (hlam i).ne', mul_assoc]
    have := mul_le_mul_of_nonneg_left h1 (hlam i).le
    calc lam i * ((1 + t * f i) * Real.log (1 + t * f i))
        ≤ lam i * (t * f i + (t * f i) ^ 2 / 2 + 4 * (t * |f i|) ^ 3) := this
      _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hf, mul_zero, zero_add,
    ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]

/-! ### The second variation -/

omit [Fintype ι] in
/-- A symmetric invertible square root of a positive definite matrix. -/
theorem exists_sqrt_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) :
    ∃ R : Matrix n n ℝ, Rᵀ = R ∧ R * R = M ∧ IsUnit R.det := by
  have hM0 : (0 : Matrix n n ℝ) ≤ M := Matrix.nonneg_iff_posSemidef.2 hM.posSemidef
  refine ⟨CFC.sqrt M, (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).1,
    CFC.sqrt_mul_sqrt_self M hM0, ?_⟩
  have h : (CFC.sqrt M).det * (CFC.sqrt M).det = M.det := by
    rw [← det_mul, CFC.sqrt_mul_sqrt_self M hM0]
  refine isUnit_iff_ne_zero.2 fun h0 => hM.det_pos.ne' ?_
  rw [← h, h0, zero_mul]

/-- **The second variation.** For a minimizer `lam` of the objective, `M = B + ε I`, a real
function `f` with `E_lam[f] = 0` and `H = ∑ lam_i f_i z_i z_i^T`:
`tr[M⁻¹ H M⁻¹ H] ≤ V ∑ lam_i f_i²`. The left-hand side is the paper's
`‖M^{-1/2} E_lam[f z z^T] M^{-1/2}‖_HS²`. -/
theorem IsObjMin.trace_inv_mul_moment_sq_le {π : ι → ℝ} {V ε : ℝ} {z : ι → n → ℝ}
    {lam : ι → ℝ} (h : IsObjMin π V ε z lam) (hπ : ∀ i, 0 < π i) (hV : 0 < V) (hε : 0 < ε)
    (f : ι → ℝ) (hf : ∑ i, lam i * f i = 0) :
    ((regMoment ε lam z)⁻¹ * moment (fun i => lam i * f i) z *
        ((regMoment ε lam z)⁻¹ * moment (fun i => lam i * f i) z)).trace ≤
      V * ∑ i, lam i * f i ^ 2 := by
  have hlam := fun i => h.pos hπ hV hε i
  set M := regMoment ε lam z with hMdef
  set H := moment (fun i => lam i * f i) z with hHdef
  have hM : M.PosDef := posDef_regMoment hε h.1.1 z
  have hMu : IsUnit M.det := hM.det_pos.ne'.isUnit
  obtain ⟨R, hRt, hRR, hRu⟩ := exists_sqrt_of_posDef hM
  have hRit : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRt]
  have hHt : Hᵀ = H := isHermitian_moment _ z
  have hMinv : M⁻¹ = R⁻¹ * R⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
  set S := R⁻¹ * H * R⁻¹ with hSdef
  have hS : S.IsHermitian := by
    change Sᴴ = S
    rw [conjTranspose_eq_transpose_of_trivial, hSdef, transpose_mul, transpose_mul, hRit, hHt,
      Matrix.mul_assoc]
  have htrS : S.trace = (M⁻¹ * H).trace := by
    rw [hSdef, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hMinv]
  have htrSS : (S * S).trace = (M⁻¹ * H * (M⁻¹ * H)).trace := by
    have : S * S = R⁻¹ * (H * M⁻¹ * H * R⁻¹) := by
      rw [hSdef, hMinv]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    have : H * M⁻¹ * H * R⁻¹ * R⁻¹ = H * (M⁻¹ * H * M⁻¹) := by
      rw [hMinv]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hdet : ∀ t : ℝ, (M + t • H).det = M.det * (1 + t • S).det := by
    intro t
    have : M + t • H = R * (1 + t • S) * R := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hRR, hSdef, Matrix.mul_smul,
        Matrix.smul_mul]
      congr 2
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRu, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRu, Matrix.mul_one]
    rw [this, det_mul, det_mul, mul_right_comm, ← det_mul, hRR]
  obtain ⟨b, A₃, hb, hA₃, hdef⟩ := trace_sub_log_det_ge hS
  set F₂ := ∑ i, lam i * f i ^ 2 with hF₂
  set F₃ := ∑ i, lam i * |f i| ^ 3 with hF₃
  have hF₃0 : 0 ≤ F₃ := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hlam i).le (pow_nonneg (abs_nonneg _) 3)
  -- the inequality at a small `t > 0`
  have key : ∀ t : ℝ, 0 < t → t * (b + ∑ i, |f i|) ≤ 1 / 2 →
      (S * S).trace ≤ V * F₂ + t * (4 * A₃ + 8 * V * F₃) := by
    intro t ht hsmall
    have hsumf : 0 ≤ ∑ i, |f i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have htb : t * b ≤ 1 / 2 := by nlinarith
    have htf : ∀ i, t * |f i| ≤ 1 / 2 := fun i => by
      have := Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)
      nlinarith
    obtain ⟨hdpos, hdef'⟩ := hdef t ht htb
    have hrho : IsLaw fun i => lam i * (1 + t * f i) := by
      refine ⟨fun i => mul_nonneg (hlam i).le ?_, ?_⟩
      · have := (abs_le.1 (show |t * f i| ≤ 1 / 2 by
          rw [abs_mul, abs_of_pos ht]; exact htf i)).1
        linarith
      · simp only [mul_add, mul_one, Finset.sum_add_distrib, h.1.2]
        have : ∀ i, lam i * (t * f i) = t * (lam i * f i) := fun i => by ring
        simp only [this, ← Finset.mul_sum, hf, mul_zero, add_zero]
    have hreg : regMoment ε (fun i => lam i * (1 + t * f i)) z = M + t • H := by
      rw [hMdef, hHdef, regMoment, regMoment, add_right_comm]
      congr 1
      simp only [moment, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_smul]
      congr 1
      ring
    have hdefc := h.trace_sub_log_det_le hπ hV hε hrho
    rw [hreg, add_sub_cancel_left, hdet t, Real.log_mul hM.det_pos.ne' hdpos.ne',
      add_sub_cancel_left, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← htrS] at hdefc
    have hkl := klSum_tilt_le hlam f hf ht htf
    have hchain : t ^ 2 * (S * S).trace / 2 - 2 * t ^ 3 * A₃ ≤
        V * (t ^ 2 * F₂ / 2 + 4 * t ^ 3 * F₃) :=
      hdef'.trans (hdefc.trans (mul_le_mul_of_nonneg_left hkl hV.le))
    have ht2 : 0 < t ^ 2 / 2 := by positivity
    have : t ^ 2 / 2 * (S * S).trace ≤ t ^ 2 / 2 * (V * F₂ + t * (4 * A₃ + 8 * V * F₃)) := by
      nlinarith
    exact le_of_mul_le_mul_left this ht2
  rw [← htrSS]
  by_contra hneg
  rw [not_le] at hneg
  set g := (S * S).trace - V * F₂ with hg
  have hg0 : 0 < g := sub_pos.2 hneg
  set c := 4 * A₃ + 8 * V * F₃ with hc
  have hc0 : 0 ≤ c := by positivity
  have hB : 0 < 2 * (1 + (b + ∑ i, |f i|)) := by
    have : 0 ≤ ∑ i, |f i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  set t := min (1 / (2 * (1 + (b + ∑ i, |f i|)))) (g / (2 * (c + 1))) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have ht1 : t * (b + ∑ i, |f i|) ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (2 * (1 + (b + ∑ i, |f i|))) := min_le_left _ _
    rw [le_div_iff₀ hB] at h1
    have : 0 ≤ ∑ i, |f i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    nlinarith
  have ht2 : t * (2 * (c + 1)) ≤ g := by
    have h1 : t ≤ g / (2 * (c + 1)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  have := key t ht0 ht1
  nlinarith

end CommunicationComplexity.CubeRootRank
