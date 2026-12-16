import CommunicationComplexity.Bounds.SubpolyRank.Samples.Pins
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# §5.4: the commutator estimate, by three lines and Cauchy

The complex-analytic step of §5.4 of Luo's *A Subpolynomial Bound for the Log-Rank Problem*
(Hexagon 2612.02635v1), written in an orthonormal eigenbasis of `R_s`. There
`R_s = diag(e^{-x_k})`, so `X_s = -log R_s = diag(x_k)`, a projection `P_j` becomes a real
symmetric contraction `Q`, and the paper's hypotheses `e^{-L₀} Y ⪯ R_s ⪯ Y`, `[Y, P_j] = 0`
enter only through their consequence `Q R_s Q ⪯ e^{L₀} R_s` (proved in
`ConcentrationTensor.lean`).

For real vectors `α`, `β` the scalar matrix element of `R_s^{-z} Q R_s^{z}` is the exponential sum
`f(z) = ⟨α, R_s^{-z} Q R_s^{z} β⟩ = ∑_{k,l} α_k Q_{kl} β_l e^{z (x_k - x_l)}` (`expSum`), an entire
function.

* `norm_expSum_le_of_re`: on the line `Re z = θ`, `|f(z)| ≤ K ‖α‖ ‖β‖` whenever `K` bounds the
  real operator norm of `R_s^{-θ} Q R_s^{θ}`. The imaginary part of `z` only multiplies `α` and
  `β` by phases (the paper's unitarity of `R_s^{iy}`).
* `norm_expSum_le`: the strip bound `|f(z)| ≤ e^{L₀ |Re z|} ‖α‖ ‖β‖` for `|Re z| ≤ 1/2`. At
  `Re z = 0` it is the contraction bound; at `Re z = -1/2` it is `Q R_s Q ⪯ e^{L₀} R_s`; in
  between it is Hadamard's three-lines theorem (Mathlib's
  `norm_le_interp_of_mem_verticalClosedStrip'`), and `Re z > 0` follows by the symmetry
  `f_{α,β}(z) = f_{β,α}(-z)`. This is the paper's argument, applied to scalar matrix elements.
* `commutator_bound`: the paper's `‖[e^{u X_s}, P_j] e^{-u X_s}‖ ≤ 8 L₀ |u|` for
  `|u| ≤ 1/(4 L₀)`, as the bilinear bound
  `|∑_{k,l} α_k Q_{kl} β_l (e^{u (x_k - x_l)} - 1)| ≤ 8 L₀ |u| ‖α‖ ‖β‖`. The Cauchy estimate
  (`norm_deriv_le_of_forall_mem_sphere_norm_le`) on circles of radius `1/(4 L₀)` gives
  `|f'| ≤ 4 √e L₀ ‖α‖ ‖β‖` on the disc `|z| ≤ 1/(4 L₀)`, and the mean value inequality gives the
  bound with `4 √e ≤ 8`.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Concentration

open Complex Matrix

variable {V : Type*} [Fintype V]

/-- The scalar matrix element `f(z) = ∑_{k,l} α_k Q_{kl} β_l e^{z (x_k - x_l)}` of
`R^{-z} Q R^{z}` with `R = diag(e^{-x})`. -/
noncomputable def expSum (x α β : V → ℝ) (Q : Matrix V V ℝ) (z : ℂ) : ℂ :=
  ∑ k, ∑ l, ((α k * Q k l * β l : ℝ) : ℂ) * cexp (z * ((x k - x l : ℝ) : ℂ))

theorem expSum_def (x α β : V → ℝ) (Q : Matrix V V ℝ) (z : ℂ) :
    expSum x α β Q z = ∑ k, ∑ l, ((α k * Q k l * β l : ℝ) : ℂ) * cexp (z * ((x k - x l : ℝ) : ℂ)) :=
  rfl

theorem differentiable_expSum (x α β : V → ℝ) (Q : Matrix V V ℝ) :
    Differentiable ℂ (expSum x α β Q) := by
  unfold expSum
  fun_prop

/-- `f_{α,β}(z) = f_{β,α}(-z)` for symmetric `Q`. -/
theorem expSum_neg {Q : Matrix V V ℝ} (hQ : Qᵀ = Q) (x α β : V → ℝ) (z : ℂ) :
    expSum x α β Q z = expSum x β α Q (-z) := by
  unfold expSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  have hlk : Q l k = Q k l := by
    conv_lhs => rw [← hQ]
    rfl
  rw [hlk]
  congr 1
  · push_cast; ring
  · congr 1; push_cast; ring

/-- A real matrix with real operator norm at most `K` has the same bound on complex vectors:
`|∑_k a_k (M b)_k| ≤ K ‖a‖ ‖b‖`. -/
theorem norm_sum_mul_mulVec_le (M : Matrix V V ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ v : V → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ K ^ 2 * (v ⬝ᵥ v)) (a b : V → ℂ) :
    ‖∑ k, a k * ∑ l, (M k l : ℂ) * b l‖ ≤
      K * (√(∑ k, ‖a k‖ ^ 2) * √(∑ l, ‖b l‖ ^ 2)) := by
  set p : V → ℝ := fun l => (b l).re
  set q : V → ℝ := fun l => (b l).im
  have hre : ∀ k, (∑ l, (M k l : ℂ) * b l).re = (M *ᵥ p) k := by
    intro k
    simp [Complex.re_sum, mulVec, dotProduct, p]
  have him : ∀ k, (∑ l, (M k l : ℂ) * b l).im = (M *ᵥ q) k := by
    intro k
    simp [Complex.im_sum, mulVec, dotProduct, q]
  have hb : ∑ l, ‖b l‖ ^ 2 = p ⬝ᵥ p + q ⬝ᵥ q := by
    simp only [dotProduct, ← Finset.sum_add_distrib, p, q]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hc : ∑ k, ‖∑ l, (M k l : ℂ) * b l‖ ^ 2 = (M *ᵥ p) ⬝ᵥ (M *ᵥ p) + (M *ᵥ q) ⬝ᵥ (M *ᵥ q) := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hcb : ∑ k, ‖∑ l, (M k l : ℂ) * b l‖ ^ 2 ≤ K ^ 2 * ∑ l, ‖b l‖ ^ 2 := by
    rw [hc, hb, mul_add]
    exact add_le_add (hM p) (hM q)
  calc ‖∑ k, a k * ∑ l, (M k l : ℂ) * b l‖
      ≤ ∑ k, ‖a k‖ * ‖∑ l, (M k l : ℂ) * b l‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ √(∑ k, ‖a k‖ ^ 2) * √(∑ k, ‖∑ l, (M k l : ℂ) * b l‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ k, ‖a k‖ ^ 2) * √(K ^ 2 * ∑ l, ‖b l‖ ^ 2) := by
        gcongr
    _ = K * (√(∑ k, ‖a k‖ ^ 2) * √(∑ l, ‖b l‖ ^ 2)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hK]
        ring

/-- The matrix `R^{-θ} Q R^{θ}` with `R = diag(e^{-x})`: entries `e^{θ x_k} Q_{kl} e^{-θ x_l}`. -/
noncomputable def conjMat (x : V → ℝ) (Q : Matrix V V ℝ) (θ : ℝ) : Matrix V V ℝ :=
  Matrix.of fun k l => Real.exp (θ * x k) * Q k l * Real.exp (-(θ * x l))

/-- On the line `Re z = θ`, `f(z)` is the bilinear form of `R^{-θ} Q R^{θ}` at `α`, `β` times
phases of modulus one. -/
theorem expSum_eq_phase (x α β : V → ℝ) (Q : Matrix V V ℝ) (z : ℂ) :
    expSum x α β Q z = ∑ k, ((α k : ℂ) * cexp (I * z.im * x k)) *
      ∑ l, (conjMat x Q z.re k l : ℂ) * ((β l : ℂ) * cexp (-(I * z.im * x l))) := by
  unfold expSum conjMat
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hz : z = (z.re : ℂ) + z.im * I := (re_add_im z).symm
  have e : z * ((x k - x l : ℝ) : ℂ) =
      ((z.re * x k : ℝ) : ℂ) + ((-(z.re * x l) : ℝ) : ℂ) + I * z.im * x k + -(I * z.im * x l) := by
    conv_lhs => rw [hz]
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  simp only [of_apply]
  push_cast
  ring

theorem norm_phase (t : ℝ) (y : ℝ) : ‖(t : ℂ) * cexp (I * y)‖ = |t| := by
  rw [norm_mul, Complex.norm_exp]
  simp

/-- The bound on a vertical line: if `K` bounds the real operator norm of `R^{-θ} Q R^{θ}`, then
`|f(z)| ≤ K ‖α‖ ‖β‖` on `Re z = θ`. -/
theorem norm_expSum_le_of_re (x α β : V → ℝ) (Q : Matrix V V ℝ) {K : ℝ} (hK : 0 ≤ K) (z : ℂ)
    (hM : ∀ v : V → ℝ, (conjMat x Q z.re *ᵥ v) ⬝ᵥ (conjMat x Q z.re *ᵥ v) ≤ K ^ 2 * (v ⬝ᵥ v)) :
    ‖expSum x α β Q z‖ ≤ K * (√(α ⬝ᵥ α) * √(β ⬝ᵥ β)) := by
  rw [expSum_eq_phase]
  refine (norm_sum_mul_mulVec_le _ hK hM _ _).trans (le_of_eq ?_)
  have ha : ∀ k, ‖(α k : ℂ) * cexp (I * z.im * x k)‖ ^ 2 = α k * α k := by
    intro k
    rw [show I * z.im * x k = I * ((z.im * x k : ℝ) : ℂ) by push_cast; ring, norm_phase, sq_abs,
      sq]
  have hb : ∀ l, ‖(β l : ℂ) * cexp (-(I * z.im * x l))‖ ^ 2 = β l * β l := by
    intro l
    rw [show -(I * z.im * x l) = I * ((-(z.im * x l) : ℝ) : ℂ) by push_cast; ring, norm_phase,
      sq_abs, sq]
  simp only [ha, hb, dotProduct]

section Strip

variable {x : V → ℝ} {Q : Matrix V V ℝ} {L : ℝ}

omit [Fintype V] in
/-- At `Re z = 0` the matrix is `Q` itself, a contraction. -/
theorem conjMat_zero (x : V → ℝ) (Q : Matrix V V ℝ) : conjMat x Q 0 = Q := by
  ext k l
  simp [conjMat]

/-- At `Re z = -1/2` the matrix is `R^{1/2} Q R^{-1/2}`, of norm at most `e^{L/2}` when
`Q R Q ⪯ e^L R`. -/
theorem conjMat_neg_half_bound
    (hQD : ∀ b : V → ℝ, ∑ k, Real.exp (-x k) * (Q *ᵥ b) k ^ 2 ≤
      Real.exp L * ∑ k, Real.exp (-x k) * b k ^ 2) (v : V → ℝ) :
    (conjMat x Q (-1 / 2) *ᵥ v) ⬝ᵥ (conjMat x Q (-1 / 2) *ᵥ v) ≤
      Real.exp (L / 2) ^ 2 * (v ⬝ᵥ v) := by
  set w : V → ℝ := fun l => Real.exp (x l / 2) * v l
  have hMv : ∀ k, (conjMat x Q (-1 / 2) *ᵥ v) k = Real.exp (-x k / 2) * (Q *ᵥ w) k := by
    intro k
    simp only [conjMat, mulVec, dotProduct, of_apply, w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : -(-1 / 2 * x l) = x l / 2 := by ring
    rw [this, show -1 / 2 * x k = -x k / 2 by ring]
    ring
  have hlhs : (conjMat x Q (-1 / 2) *ᵥ v) ⬝ᵥ (conjMat x Q (-1 / 2) *ᵥ v) =
      ∑ k, Real.exp (-x k) * (Q *ᵥ w) k ^ 2 := by
    simp only [dotProduct, hMv]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Real.exp (-x k) = Real.exp (-x k / 2) * Real.exp (-x k / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    ring
  have hw : ∑ k, Real.exp (-x k) * w k ^ 2 = v ⬝ᵥ v := by
    simp only [dotProduct, w]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Real.exp (-x k) * Real.exp (x k / 2) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc Real.exp (-x k) * (Real.exp (x k / 2) * v k) ^ 2
        = (Real.exp (-x k) * Real.exp (x k / 2) ^ 2) * (v k * v k) := by ring
      _ = v k * v k := by rw [this, one_mul]
  rw [hlhs, ← Real.exp_nat_mul, ← hw]
  have : ((2 : ℕ) : ℝ) * (L / 2) = L := by push_cast; ring
  rw [this]
  exact hQD w

open Complex.HadamardThreeLines in
/-- The strip bound on `-1/2 ≤ Re z ≤ 0`: `|f(z)| ≤ e^{-L Re z} ‖α‖ ‖β‖`, by the three-lines
theorem. -/
theorem norm_expSum_le_of_re_nonpos
    (hQc : ∀ b : V → ℝ, (Q *ᵥ b) ⬝ᵥ (Q *ᵥ b) ≤ b ⬝ᵥ b)
    (hQD : ∀ b : V → ℝ, ∑ k, Real.exp (-x k) * (Q *ᵥ b) k ^ 2 ≤
      Real.exp L * ∑ k, Real.exp (-x k) * b k ^ 2)
    (α β : V → ℝ) {z : ℂ} (hz1 : -1 / 2 ≤ z.re) (hz2 : z.re ≤ 0) :
    ‖expSum x α β Q z‖ ≤ Real.exp (-L * z.re) * (√(α ⬝ᵥ α) * √(β ⬝ᵥ β)) := by
  set N := √(α ⬝ᵥ α) * √(β ⬝ᵥ β) with hN
  have hN0 : 0 ≤ N := by positivity
  -- boundedness on the strip
  have hB : BddAbove ((norm ∘ expSum x α β Q) '' verticalClosedStrip (-1 / 2) 0) := by
    refine ⟨∑ k, ∑ l, |α k * Q k l * β l| * Real.exp |x k - x l|, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw' : |w.re| ≤ 1 := by
      have := hw.1; have := hw.2
      rw [abs_le]; constructor <;> linarith
    simp only [Function.comp_apply, expSum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    gcongr
    have : (w * ((x k - x l : ℝ) : ℂ)).re = w.re * (x k - x l) := by simp
    rw [this]
    calc w.re * (x k - x l) ≤ |w.re * (x k - x l)| := le_abs_self _
      _ = |w.re| * |x k - x l| := abs_mul _ _
      _ ≤ 1 * |x k - x l| := by gcongr
      _ = |x k - x l| := one_mul _
  have hleft : ∀ w ∈ Complex.re ⁻¹' {(-1 / 2 : ℝ)},
      ‖expSum x α β Q w‖ ≤ Real.exp (L / 2) * N := by
    intro w hw
    have hw : w.re = -1 / 2 := hw
    refine norm_expSum_le_of_re x α β Q (Real.exp_pos _).le w ?_
    rw [hw]
    exact conjMat_neg_half_bound hQD
  have hright : ∀ w ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖expSum x α β Q w‖ ≤ N := by
    intro w hw
    have hw : w.re = 0 := hw
    have := norm_expSum_le_of_re x α β Q zero_le_one w (by
      intro v; rw [hw, conjMat_zero, one_pow, one_mul]; exact hQc v)
    rwa [one_mul] at this
  have h3 := norm_le_interp_of_mem_verticalClosedStrip' (f := expSum x α β Q) (z := z)
    (by norm_num : (-1 / 2 : ℝ) < 0) ⟨hz1, hz2⟩
    (differentiable_expSum x α β Q).diffContOnCl hB hleft hright
  refine h3.trans (le_of_eq ?_)
  have ht : (z.re - -1 / 2) / (0 - -1 / 2) = 2 * z.re + 1 := by field_simp; ring
  rw [ht, show 1 - (2 * z.re + 1) = -2 * z.re by ring,
    Real.mul_rpow (Real.exp_pos _).le hN0, mul_assoc,
    ← Real.rpow_add' hN0 (by ring_nf; norm_num), show -2 * z.re + (2 * z.re + 1) = 1 by ring,
    Real.rpow_one, ← Real.exp_mul]
  congr 2
  ring

/-- **The strip bound** `|f(z)| ≤ e^{L |Re z|} ‖α‖ ‖β‖` for `|Re z| ≤ 1/2`. -/
theorem norm_expSum_le (hQs : Qᵀ = Q)
    (hQc : ∀ b : V → ℝ, (Q *ᵥ b) ⬝ᵥ (Q *ᵥ b) ≤ b ⬝ᵥ b)
    (hQD : ∀ b : V → ℝ, ∑ k, Real.exp (-x k) * (Q *ᵥ b) k ^ 2 ≤
      Real.exp L * ∑ k, Real.exp (-x k) * b k ^ 2)
    (α β : V → ℝ) {z : ℂ} (hz : |z.re| ≤ 1 / 2) :
    ‖expSum x α β Q z‖ ≤ Real.exp (L * |z.re|) * (√(α ⬝ᵥ α) * √(β ⬝ᵥ β)) := by
  rcases le_total z.re 0 with h | h
  · rw [abs_of_nonpos h, show L * -z.re = -L * z.re by ring]
    exact norm_expSum_le_of_re_nonpos hQc hQD α β (by linarith [abs_le.1 hz]) h
  · rw [expSum_neg hQs, abs_of_nonneg h, mul_comm (√(α ⬝ᵥ α))]
    have := norm_expSum_le_of_re_nonpos hQc hQD β α (z := -z) (by simp; linarith [abs_le.1 hz])
      (by simp; linarith)
    rw [Complex.neg_re, show -L * -z.re = L * z.re by ring] at this
    exact this

/-- **The commutator bound** of §5.4: `‖[e^{u X}, P_j] e^{-u X}‖ ≤ 8 L₀ |u|` for
`|u| ≤ 1/(4 L₀)`, as a bound on the bilinear form in the eigenbasis of `R = diag(e^{-x})`:
`|∑_{k,l} α_k Q_{kl} β_l (e^{u (x_k - x_l)} - 1)| ≤ 8 L₀ |u| ‖α‖ ‖β‖`, for a real symmetric
contraction `Q` with `Q R Q ⪯ e^{L₀} R` and `L₀ ≥ 1`. -/
theorem commutator_bound (hL : 1 ≤ L) (hQs : Qᵀ = Q)
    (hQc : ∀ b : V → ℝ, (Q *ᵥ b) ⬝ᵥ (Q *ᵥ b) ≤ b ⬝ᵥ b)
    (hQD : ∀ b : V → ℝ, ∑ k, Real.exp (-x k) * (Q *ᵥ b) k ^ 2 ≤
      Real.exp L * ∑ k, Real.exp (-x k) * b k ^ 2)
    (α β : V → ℝ) {u : ℝ} (hu : |u| ≤ 1 / (4 * L)) :
    |∑ k, ∑ l, α k * Q k l * β l * (Real.exp (u * (x k - x l)) - 1)| ≤
      8 * L * |u| * (√(α ⬝ᵥ α) * √(β ⬝ᵥ β)) := by
  set N := √(α ⬝ᵥ α) * √(β ⬝ᵥ β) with hN
  have hN0 : 0 ≤ N := by positivity
  have hL0 : 0 < L := by linarith
  set ρ := 1 / (4 * L) with hρ
  have hρ0 : 0 < ρ := by positivity
  set f := expSum x α β Q with hf
  have hdiff := differentiable_expSum x α β Q
  -- the Cauchy estimate on the disc `|w| ≤ ρ`
  have hderiv : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖deriv f w‖ ≤ Real.exp (1 / 2) * N / ρ := by
    intro w hw
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hdiff.diffContOnCl fun z hz => ?_
    have hw' : ‖w‖ ≤ ρ := by simpa using hw
    have hz' : ‖z - w‖ = ρ := by simpa [dist_eq_norm] using hz
    have hzn : ‖z‖ ≤ 2 * ρ := by
      calc ‖z‖ = ‖(z - w) + w‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 2 * ρ := by rw [hz']; linarith
    have hre : |z.re| ≤ 2 * ρ := (abs_re_le_norm z).trans hzn
    have h2ρ : 2 * ρ ≤ 1 / 2 := by
      rw [hρ]
      rw [show 2 * (1 / (4 * L)) = 1 / (2 * L) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    refine (norm_expSum_le hQs hQc hQD α β (hre.trans h2ρ)).trans ?_
    gcongr
    calc L * |z.re| ≤ L * (2 * ρ) := by gcongr
      _ = 1 / 2 := by rw [hρ]; field_simp; ring
  -- the mean value inequality
  have hu' : (u : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ := by
    simpa [Complex.norm_real] using hu
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun w _ => hdiff w) hderiv
    (convex_closedBall 0 ρ) (Metric.mem_closedBall_self hρ0.le) hu'
  have hval : f u - f 0 = ((∑ k, ∑ l, α k * Q k l * β l * (Real.exp (u * (x k - x l)) - 1) : ℝ) :
      ℂ) := by
    simp only [hf, expSum, zero_mul, Complex.exp_zero, mul_one, ← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, sub_zero, Complex.norm_real,
    Real.norm_eq_abs] at hmv
  refine hmv.trans ?_
  -- `4 √e ≤ 8`
  have he : Real.exp (1 / 2) ≤ 2 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  have : Real.exp (1 / 2) * N / ρ = 4 * L * Real.exp (1 / 2) * N := by
    rw [hρ]; field_simp
  rw [this]
  have := abs_nonneg u
  calc 4 * L * Real.exp (1 / 2) * N * |u| ≤ 4 * L * 2 * N * |u| := by gcongr
    _ = 8 * L * |u| * N := by ring

end Strip

end CommunicationComplexity.SubpolyRank.Samples.Concentration
