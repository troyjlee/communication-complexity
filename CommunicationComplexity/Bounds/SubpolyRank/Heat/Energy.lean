import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The energy lemma of Proposition 3.1

The last paragraph of the proof of Proposition 3.1 (Luo, §3.3, "Multiplying the energies",
lines 446–467 of the source) in the abstract form of the milestone-0 report
(`sec3-heat.md`, §4 item 3). It is independent of how the Fock-space objects are built.

* `scalar_energy`: if `x ≥ c > 0`, `y, z ≥ 0` on `[0, 1]`, `ẋ ≤ -y + 2d²x` and
  `ż ≤ -2(1-d)x + 2(1+d)√(zx) + 2d√(zy)` with `d = 1/8`, then `x(0) z(0) ≥ e^{-6} c²`. The proof
  shows `(xz)' ≤ -x² + 6xz` (`prod_deriv_le`) and that `e^{-6t} x z + e^{-6} c² t` is antitone; no
  integral is needed.
* `energy_lemma`: for finite-dimensional real inner product spaces `H`, `G`, a linear
  `𝓑 : H → G`, `A = 𝓑^*𝓑`, and curves with `Ẋ = -A X + 𝓑^* C`, `Ṗ = -A X + 𝓑^*(C + N)`,
  `‖C‖ + ‖C + N‖ ≤ (‖𝓑 X‖ + ‖X‖)/8`, `⟪P, X⟫ ≥ (7/8)‖X‖²` and `‖X‖ ≥ c` on `[0, 1]`: we get
  `‖X(0)‖² ⟪P(0), K P(0)⟫ ≥ e^{-6} c⁴`, where `K = (I + A)⁻¹`. The differential inequalities for
  `x = ‖X‖²` and `z = ⟪P, K P⟫` are derived inside the proof, with the AM–GM step that the paper
  omits (`sec3-heat.md`, F32).
* `exists_resolvent`, `resolvent_symm`: `K = (I + A)⁻¹` exists and is symmetric.
* `inner_resolvent_le`: if `P = P₁ + 𝓑^* M` then `⟪P, K P⟫ ≤ ‖P₁‖² + ‖M‖²`. This replaces the
  paper's `‖K^{1/2} P(0)‖ ≤ ‖P₁‖ + ‖M‖` in the proof of (3.9); no square root of `K` is needed.

Everything is real, so the paper's `Re⟨P, X⟩` is `⟪P, X⟫`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat

open Set
open scoped InnerProductSpace

/-! ### The scalar inequalities -/

/-- The pointwise inequality behind `(xz)' ≤ -x² + 6xz`. -/
theorem key_poly_ineq (a b w : ℝ) :
    (-b ^ 2 + a ^ 2 / 32) * w ^ 2 +
        a ^ 2 * (-(7 / 4) * a ^ 2 + 9 / 4 * a * w + 1 / 4 * b * w) ≤
      -a ^ 4 + 6 * (a ^ 2 * w ^ 2) := by
  have h1 : 1 / 4 * a ^ 2 * b * w ≤ b ^ 2 * w ^ 2 + a ^ 4 / 64 := by
    nlinarith [sq_nonneg (b * w - a ^ 2 / 8)]
  have h2 : 9 / 4 * a * w ≤ a ^ 2 / 2 + 81 / 32 * w ^ 2 := by
    nlinarith [sq_nonneg (a - 9 / 4 * w)]
  have h3 : a ^ 2 * (9 / 4 * a * w) ≤ a ^ 2 * (a ^ 2 / 2 + 81 / 32 * w ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
  nlinarith [sq_nonneg a, sq_nonneg w, mul_nonneg (sq_nonneg a) (sq_nonneg w)]

/-- `(xz)' ≤ -x² + 6xz` (§3.3, "Multiplying the energies"), from the two differential
inequalities with `d = 1/8`. -/
theorem prod_deriv_le {x y z x' z' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x' ≤ -y + x / 32)
    (hz' : z' ≤ -(7 / 4) * x + 9 / 4 * (√x * √z) + 1 / 4 * (√y * √z)) :
    x' * z + x * z' ≤ -x ^ 2 + 6 * (x * z) := by
  have h1 : x' * z ≤ (-y + x / 32) * z := mul_le_mul_of_nonneg_right hx' hz
  have h2 : x * z' ≤ x * (-(7 / 4) * x + 9 / 4 * (√x * √z) + 1 / 4 * (√y * √z)) :=
    mul_le_mul_of_nonneg_left hz' hx
  have key := key_poly_ineq (√x) (√y) (√z)
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sq_sqrt hz] at key
  have hx4 : √x ^ 4 = x ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hx]
  rw [hx4] at key
  have : x * (-(7 / 4) * x + 9 / 4 * (√x * √z) + 1 / 4 * (√y * √z)) =
      x * (-(7 / 4) * x + 9 / 4 * √x * √z + 1 / 4 * √y * √z) := by ring
  linarith

/-- **The final step of §3.3** in scalar form. Let `x, z` be differentiable on `[0, 1]` with
`x ≥ c > 0`, `y, z ≥ 0`, `ẋ ≤ -y + 2d²x` and `ż ≤ -2(1-d)x + 2(1+d)√(zx) + 2d√(zy)` for
`d = 1/8`. Then `x(0) z(0) ≥ e^{-6} c²`. The proof shows that `e^{-6t} x z + e^{-6} c² t` is
antitone on `[0, 1]`, as `(xz)' ≤ -x² + 6xz`; no integral is needed. -/
theorem scalar_energy {x y z x' z' : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hxd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (x' t) t)
    (hzd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (z' t) t)
    (hxc : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ x t) (hy : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ y t)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ z t)
    (hx' : ∀ t ∈ Icc (0 : ℝ) 1, x' t ≤ -y t + x t / 32)
    (hz' : ∀ t ∈ Icc (0 : ℝ) 1,
      z' t ≤ -(7 / 4) * x t + 9 / 4 * (√(x t) * √(z t)) + 1 / 4 * (√(y t) * √(z t))) :
    Real.exp (-6) * c ^ 2 ≤ x 0 * z 0 := by
  set G : ℝ → ℝ := fun t => Real.exp (-6 * t) * (x t * z t) + Real.exp (-6) * c ^ 2 * t
    with hG
  set G' : ℝ → ℝ := fun t =>
    (-6 * Real.exp (-6 * t)) * (x t * z t) +
      Real.exp (-6 * t) * (x' t * z t + x t * z' t) + Real.exp (-6) * c ^ 2 with hG'
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt G (G' t) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp (-6 * s)) (Real.exp (-6 * t) * (-6)) t := by
      have := ((hasDerivAt_id t).const_mul (-6)).exp
      simpa using this
    have hxz : HasDerivAt (fun s => x s * z s) (x' t * z t + x t * z' t) t :=
      (hxd t ht).mul (hzd t ht)
    have hlin : HasDerivAt (fun s => Real.exp (-6) * c ^ 2 * s) (Real.exp (-6) * c ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.exp (-6) * c ^ 2)
    have := (he.mul hxz).add hlin
    convert this using 1
    simp only [hG']
    ring
  have hcont : ContinuousOn G (Icc 0 1) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn G (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' := Ioo_subset_Icc_self ht
      have hx0 : 0 ≤ x t := hc.trans (hxc t ht')
      have hprod := prod_deriv_le hx0 (hy t ht') (hz t ht') (hx' t ht') (hz' t ht')
      have hcx : c ^ 2 ≤ x t ^ 2 := pow_le_pow_left₀ hc (hxc t ht') 2
      have hexp : Real.exp (-6) ≤ Real.exp (-6 * t) := by
        apply Real.exp_le_exp.mpr
        nlinarith [ht.2]
      have hepos : 0 < Real.exp (-6 * t) := Real.exp_pos _
      simp only [hG']
      have h1 : Real.exp (-6 * t) * (x' t * z t + x t * z' t) ≤
          Real.exp (-6 * t) * (-x t ^ 2 + 6 * (x t * z t)) :=
        mul_le_mul_of_nonneg_left hprod hepos.le
      have h2 : Real.exp (-6) * c ^ 2 ≤ Real.exp (-6 * t) * x t ^ 2 :=
        mul_le_mul hexp hcx (sq_nonneg c) hepos.le
      nlinarith
  have h01 := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [hG] at h01
  have hx1 : 0 ≤ x 1 := hc.trans (hxc 1 (right_mem_Icc.mpr zero_le_one))
  have hz1 : 0 ≤ z 1 := hz 1 (right_mem_Icc.mpr zero_le_one)
  have : 0 ≤ Real.exp (-6 * 1) * (x 1 * z 1) := by positivity
  simp only [mul_zero, Real.exp_zero, one_mul, add_zero, mul_one] at h01 this
  linarith

/-! ### The vector form -/

section Vector

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

open ContinuousLinearMap

/-- `⟪(I + 𝓑^*𝓑) y, y⟫ = ‖y‖² + ‖𝓑 y‖²`. -/
theorem inner_resolvent_self (𝓑 : H →L[ℝ] G) (y : H) :
    ⟪y + adjoint 𝓑 (𝓑 y), y⟫_ℝ = ‖y‖ ^ 2 + ‖𝓑 y‖ ^ 2 := by
  rw [inner_add_left, adjoint_inner_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- `I + 𝓑^*𝓑` is injective. -/
theorem resolvent_injective (𝓑 : H →L[ℝ] G) {y y' : H}
    (h : y + adjoint 𝓑 (𝓑 y) = y' + adjoint 𝓑 (𝓑 y')) : y = y' := by
  have h0 : (y - y') + adjoint 𝓑 (𝓑 (y - y')) = 0 := by
    rw [map_sub, map_sub]
    rw [← sub_eq_zero] at h
    rw [← h]
    abel
  have h1 := inner_resolvent_self 𝓑 (y - y')
  rw [h0, inner_zero_left] at h1
  have : ‖y - y'‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y - y'‖, sq_nonneg ‖𝓑 (y - y')‖]
  have : y - y' = 0 := by simpa using this
  exact sub_eq_zero.mp this

/-- In finite dimension `I + 𝓑^*𝓑` has an inverse `K = (I + A)⁻¹`. -/
theorem exists_resolvent (𝓑 : H →L[ℝ] G) :
    ∃ K : H →L[ℝ] H, ∀ y, K y + adjoint 𝓑 (𝓑 (K y)) = y := by
  let L : H →ₗ[ℝ] H := LinearMap.id + ((adjoint 𝓑).comp 𝓑 : H →L[ℝ] H).toLinearMap
  have hL : ∀ y, L y = y + adjoint 𝓑 (𝓑 y) := fun y => rfl
  have hinj : Function.Injective L := fun y y' h => by
    rw [hL, hL] at h
    exact resolvent_injective 𝓑 h
  let e := LinearEquiv.ofInjectiveEndo L hinj
  refine ⟨LinearMap.toContinuousLinearMap e.symm.toLinearMap, fun y => ?_⟩
  have : L (e.symm y) = y := e.apply_symm_apply y
  simpa [hL] using this

/-- `K` is symmetric: `⟪K u, v⟫ = ⟪u, K v⟫`. -/
theorem resolvent_symm (𝓑 : H →L[ℝ] G) {K : H →L[ℝ] H}
    (hK : ∀ y, K y + adjoint 𝓑 (𝓑 (K y)) = y) (u v : H) :
    ⟪K u, v⟫_ℝ = ⟪u, K v⟫_ℝ := by
  conv_lhs => rw [← hK v]
  conv_rhs => rw [← hK u]
  rw [inner_add_right, inner_add_left, adjoint_inner_right, adjoint_inner_left]

/-- The variational bound for `z(0) = ⟪P, K P⟫`: if `P = Y + 𝓑^*𝓑 Y` and `P = P₁ + 𝓑^* M`, then
`⟪P, Y⟫ ≤ ‖P₁‖² + ‖M‖²`. This replaces the paper's `‖K^{1/2} P(0)‖ ≤ ‖P₁‖ + ‖M‖` (proof of
(3.9)); no square root of `K` is needed. -/
theorem inner_resolvent_le (𝓑 : H →L[ℝ] G) {P Y P₁ : H} {M : G}
    (hY : Y + adjoint 𝓑 (𝓑 Y) = P) (hP : P = P₁ + adjoint 𝓑 M) :
    ⟪P, Y⟫_ℝ ≤ ‖P₁‖ ^ 2 + ‖M‖ ^ 2 := by
  have hz : ⟪P, Y⟫_ℝ = ‖Y‖ ^ 2 + ‖𝓑 Y‖ ^ 2 := by
    rw [← hY]; exact inner_resolvent_self 𝓑 Y
  have h2 : ⟪P, Y⟫_ℝ = ⟪P₁, Y⟫_ℝ + ⟪M, 𝓑 Y⟫_ℝ := by
    rw [hP, inner_add_left, adjoint_inner_left]
  have h3 : ⟪P₁, Y⟫_ℝ ≤ ‖P₁‖ * ‖Y‖ := real_inner_le_norm _ _
  have h4 : ⟪M, 𝓑 Y⟫_ℝ ≤ ‖M‖ * ‖𝓑 Y‖ := real_inner_le_norm _ _
  nlinarith [sq_nonneg (‖P₁‖ - ‖Y‖), sq_nonneg (‖M‖ - ‖𝓑 Y‖)]

/-- **The energy lemma** (§3.3, "Multiplying the energies"; the abstract form of the milestone-0
report, `sec3-heat.md` §4 item 3). Let `A = 𝓑^*𝓑` and let `X, P` satisfy, on `[0, 1]`,
`Ẋ = -A X + 𝓑^* C`, `Ṗ = -A X + 𝓑^*(C + N)` ((3.6) and (3.8)),
`‖C‖ + ‖C + N‖ ≤ d (‖𝓑 X‖ + ‖X‖)`, `⟪P, X⟫ ≥ (1 - d) ‖X‖²` and `‖X‖ ≥ c`, with `d = 1/8`. Then
`‖X(0)‖² ⟪P(0), K P(0)⟫ ≥ e^{-6} c⁴`, where `K P(0) = Y₀` solves `Y₀ + A Y₀ = P(0)`. -/
theorem energy_lemma (𝓑 : H →L[ℝ] G) {X P : ℝ → H} {C N : ℝ → G} {c : ℝ} (hc : 0 ≤ c)
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt X (-(adjoint 𝓑 (𝓑 (X t))) + adjoint 𝓑 (C t)) t)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt P (-(adjoint 𝓑 (𝓑 (X t))) + adjoint 𝓑 (C t + N t)) t)
    (hCN : ∀ t ∈ Icc (0 : ℝ) 1, ‖C t‖ + ‖C t + N t‖ ≤ (‖𝓑 (X t)‖ + ‖X t‖) / 8)
    (hPX : ∀ t ∈ Icc (0 : ℝ) 1, 7 / 8 * ‖X t‖ ^ 2 ≤ ⟪P t, X t⟫_ℝ)
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ ‖X t‖)
    {Y₀ : H} (hY₀ : Y₀ + adjoint 𝓑 (𝓑 Y₀) = P 0) :
    Real.exp (-6) * c ^ 4 ≤ ‖X 0‖ ^ 2 * ⟪P 0, Y₀⟫_ℝ := by
  obtain ⟨K, hK⟩ := exists_resolvent 𝓑
  have hY0 : K (P 0) = Y₀ := resolvent_injective 𝓑 ((hK (P 0)).trans hY₀.symm)
  set X' : ℝ → H := fun t => -(adjoint 𝓑 (𝓑 (X t))) + adjoint 𝓑 (C t) with hX'
  set P' : ℝ → H := fun t => -(adjoint 𝓑 (𝓑 (X t))) + adjoint 𝓑 (C t + N t) with hP'
  -- the scalar functions
  have hxd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ‖X s‖ ^ 2) (2 * ⟪X t, X' t⟫_ℝ) t :=
    fun t ht => (hX t ht).norm_sq
  have hzd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ⟪P s, K (P s)⟫_ℝ) (2 * ⟪P' t, K (P t)⟫_ℝ) t := by
    intro t ht
    have hKP : HasDerivAt (fun s => K (P s)) (K (P' t)) t :=
      K.hasFDerivAt.comp_hasDerivAt t (hP t ht)
    have := (hP t ht).inner ℝ hKP
    convert this using 1
    have e1 : ⟪P t, K (P' t)⟫_ℝ = ⟪P' t, K (P t)⟫_ℝ := by
      rw [← resolvent_symm 𝓑 hK, real_inner_comm]
    rw [e1]
    ring
  have hz_eq : ∀ t, ⟪P t, K (P t)⟫_ℝ = ‖K (P t)‖ ^ 2 + ‖𝓑 (K (P t))‖ ^ 2 := by
    intro t
    have := inner_resolvent_self 𝓑 (K (P t))
    rwa [hK] at this
  have key := scalar_energy (x := fun s => ‖X s‖ ^ 2) (y := fun s => ‖𝓑 (X s)‖ ^ 2)
    (z := fun s => ⟪P s, K (P s)⟫_ℝ) (c := c ^ 2) (sq_nonneg c) hxd hzd
    (fun t ht => pow_le_pow_left₀ hc (hXc t ht) 2) (fun t _ => sq_nonneg _)
    (fun t _ => by rw [hz_eq]; positivity) ?_ ?_
  · rw [hY0] at key
    calc Real.exp (-6) * c ^ 4 = Real.exp (-6) * (c ^ 2) ^ 2 := by ring
      _ ≤ _ := key
  · -- `ẋ ≤ -y + 2 d² x`
    intro t ht
    simp only [hX']
    have hC : ‖C t‖ ≤ (‖𝓑 (X t)‖ + ‖X t‖) / 8 := by
      have := hCN t ht; linarith [norm_nonneg (C t + N t)]
    rw [inner_add_right, inner_neg_right, adjoint_inner_right, adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    have h1 : ⟪𝓑 (X t), C t⟫_ℝ ≤ ‖𝓑 (X t)‖ * ‖C t‖ := real_inner_le_norm _ _
    have h2 : ‖𝓑 (X t)‖ * ‖C t‖ ≤ ‖𝓑 (X t)‖ * ((‖𝓑 (X t)‖ + ‖X t‖) / 8) :=
      mul_le_mul_of_nonneg_left hC (norm_nonneg _)
    nlinarith [sq_nonneg (‖X t‖ - 4 * ‖𝓑 (X t)‖)]
  · -- `ż ≤ -2(1-d) x + 2(1+d) √(zx) + 2d √(zy)`
    intro t ht
    simp only [hP']
    set Y := K (P t) with hYdef
    have hPY : P t = Y + adjoint 𝓑 (𝓑 Y) := (hK (P t)).symm
    have hz := hz_eq t
    rw [← hYdef] at hz
    have hsqY : ‖Y‖ ≤ √⟪P t, Y⟫_ℝ := by
      rw [hz]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖𝓑 Y‖])
    have hsqBY : ‖𝓑 Y‖ ≤ √⟪P t, Y⟫_ℝ := by
      rw [hz]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖Y‖])
    have hAXY : ⟪adjoint 𝓑 (𝓑 (X t)), Y⟫_ℝ = ⟪X t, P t⟫_ℝ - ⟪X t, Y⟫_ℝ := by
      rw [adjoint_inner_left, ← adjoint_inner_right, hPY, inner_add_right]
      ring
    rw [inner_add_left, inner_neg_left, hAXY, adjoint_inner_left]
    have hCN' : ‖C t + N t‖ ≤ (‖𝓑 (X t)‖ + ‖X t‖) / 8 := by
      have := hCN t ht; linarith [norm_nonneg (C t)]
    have h1 : ⟪X t, Y⟫_ℝ ≤ ‖X t‖ * ‖Y‖ := real_inner_le_norm _ _
    have h2 : ⟪C t + N t, 𝓑 Y⟫_ℝ ≤ ‖C t + N t‖ * ‖𝓑 Y‖ := real_inner_le_norm _ _
    have h3 : ‖X t‖ * ‖Y‖ ≤ ‖X t‖ * √⟪P t, Y⟫_ℝ :=
      mul_le_mul_of_nonneg_left hsqY (norm_nonneg _)
    have h4 : ‖C t + N t‖ * ‖𝓑 Y‖ ≤ ((‖𝓑 (X t)‖ + ‖X t‖) / 8) * √⟪P t, Y⟫_ℝ :=
      mul_le_mul hCN' hsqBY (norm_nonneg _) (by positivity)
    have h5 := hPX t ht
    rw [real_inner_comm] at h5
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    nlinarith

end Vector

end CommunicationComplexity.SubpolyRank.Heat
