import CommunicationComplexity.Bounds.SubpolyRank.Samples.ConcentrationMgf
import CommunicationComplexity.Bounds.SubpolyRank.Samples.ConcentrationAnalytic
import CommunicationComplexity.Bounds.SubpolyRank.Samples.ConcentrationTensor

/-!
# §5.4: concentration for one label, the tail bound (5.6)

This file proves the pin `TailBound` (§5.4 of Luo's *A Subpolynomial Bound for the Log-Rank
Problem*, Hexagon 2612.02635v1, the bound (5.6)): for `R_s = mixPow π z ε s`, the spectral law of
`X_s = -log R_s` at `v = y^{⊗s}`, `y` a unit vector, satisfies
`Pr_v{|X_s - m| > a} ≤ 2 exp(1 - a/(8 L₀ √s))`, `L₀ = ln(n/ε) ≥ 1`.

The proof follows the paper, in Mathlib's orthonormal eigenbasis `R_s = U diag(r) U^T`
(`x_k = -ln r_k`, `c = U^T v`):

* `variance_le`: the variance bound `φ(2u) - φ(u)² ≤ 64 s L₀² u² φ(2u)` for `|u| ≤ 1/(4 L₀)`,
  `φ(u) = ⟨v, e^{u X_s} v⟩`. It combines `I - v v^T ⪯ ∑_j (I - P_j)` and `P_j v = v`
  (`ConcentrationTensor.lean`) with the commutator bound `‖[e^{u X_s}, P_j] e^{-u X_s}‖ ≤ 8 L₀ |u|`
  (`commutator_bound`, `ConcentrationAnalytic.lean`).
* `eigen_tail`: the tail bound for any symmetric positive definite `R`, unit vector `v` and
  orthogonal projections `P_1, …, P_s` with `P_j v = v`, `P_j R P_j ⪯ e^{L₀} R` and
  `I - v v^T ⪯ ∑_j (I - P_j)`, from `variance_le` and `tail_of_variance` (`ConcentrationMgf.lean`),
  after moving to the eigenbasis.
* `tailBound : TailBound`, the pin, from `eigen_tail` and the facts about `R_s` of
  `ConcentrationTensor.lean`.

The hypothesis `a ≥ 0` of the pin is not needed: the bound holds for every real `a`.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Concentration

open Matrix Real

section Variance

variable {V : Type*} [Fintype V] [DecidableEq V] {s : ℕ}

/-- **The variance bound of §5.4** in an eigenbasis of `R = diag(e^{-x})`: for symmetric
idempotents `Q_j` with `Q_j c = c`, `Q_j R Q_j ⪯ e^{L} R` and `I - c c^T ⪯ ∑_j (I - Q_j)`,
`φ(2u) - φ(u)² ≤ 64 s L² u² φ(2u)` for `|u| ≤ 1/(4L)`, `φ(u) = ∑ c_k² e^{u x_k}`. -/
theorem variance_le (x c : V → ℝ) (Q : Fin s → Matrix V V ℝ) {L : ℝ} (hL : 1 ≤ L)
    (hQs : ∀ j, (Q j)ᵀ = Q j) (hQi : ∀ j, Q j * Q j = Q j) (hQc : ∀ j, Q j *ᵥ c = c)
    (hQD : ∀ j, ∀ b : V → ℝ, ∑ k, Real.exp (-x k) * (Q j *ᵥ b) k ^ 2 ≤
      Real.exp L * ∑ k, Real.exp (-x k) * b k ^ 2)
    (hproj : ∀ w : V → ℝ, w ⬝ᵥ w - (c ⬝ᵥ w) ^ 2 ≤ ∑ j, quad (1 - Q j) w)
    {u : ℝ} (hu : |u| ≤ 1 / (4 * L)) :
    mgf c x (2 * u) - mgf c x u ^ 2 ≤ 64 * s * L ^ 2 * u ^ 2 * mgf c x (2 * u) := by
  set w : V → ℝ := fun k => Real.exp (u * x k) * c k with hw
  have hm2 : mgf c x (2 * u) = w ⬝ᵥ w := by
    simp only [mgf, dotProduct, w]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show 2 * u * x k = u * x k + u * x k by ring, Real.exp_add]
    ring
  have hm1 : mgf c x u = c ⬝ᵥ w := by
    simp only [mgf, dotProduct, w]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hj : ∀ j, quad (1 - Q j) w ≤ 64 * L ^ 2 * u ^ 2 * (w ⬝ᵥ w) := by
    intro j
    have h1s : (1 - Q j)ᵀ = 1 - Q j := by rw [transpose_sub, transpose_one, hQs]
    have h1i : (1 - Q j) * (1 - Q j) = 1 - Q j := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hQi]; abel
    set α := (1 - Q j) *ᵥ w with hα
    -- `(I - Q) e^{uX} c = (e^{uX} Q e^{-uX} - Q) e^{uX} c`, entrywise
    have hαk : ∀ k, α k = ∑ l, Q j k l * w l * (Real.exp (u * (x k - x l)) - 1) := by
      intro k
      have hc' : c k = ∑ l, Q j k l * c l := by
        conv_lhs => rw [← hQc j]
        rfl
      simp only [hα, sub_mulVec, one_mulVec, Pi.sub_apply, mulVec, dotProduct, w]
      rw [hc', Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e : Real.exp (u * x l) * Real.exp (u * (x k - x l)) = Real.exp (u * x k) := by
        rw [← Real.exp_add]; ring_nf
      rw [← e]
      ring
    have hαα : α ⬝ᵥ α = ∑ k, ∑ l, α k * Q j k l * w l * (Real.exp (u * (x k - x l)) - 1) := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      calc α k * α k = α k * ∑ l, Q j k l * w l * (Real.exp (u * (x k - x l)) - 1) := by
            rw [← hαk k]
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
    have hcomm := commutator_bound hL (hQs j) (fun b => dot_mulVec_le_of_idem (hQs j) (hQi j) b)
      (hQD j) α w hu
    rw [quad_of_idem h1s h1i]
    have hle : α ⬝ᵥ α ≤ 8 * L * |u| * (√(α ⬝ᵥ α) * √(w ⬝ᵥ w)) :=
      calc α ⬝ᵥ α = _ := hαα
        _ ≤ |∑ k, ∑ l, α k * Q j k l * w l * (Real.exp (u * (x k - x l)) - 1)| := le_abs_self _
        _ ≤ _ := hcomm
    have hL0 : 0 < L := by linarith
    have hA : α ⬝ᵥ α = √(α ⬝ᵥ α) ^ 2 := (sq_sqrt (dot_self_nonneg α)).symm
    have hB : w ⬝ᵥ w = √(w ⬝ᵥ w) ^ 2 := (sq_sqrt (dot_self_nonneg w)).symm
    set A := √(α ⬝ᵥ α) with hAdef
    set B := √(w ⬝ᵥ w) with hBdef
    have hA0 : 0 ≤ A := sqrt_nonneg _
    have hB0 : 0 ≤ B := sqrt_nonneg _
    rw [hA] at hle ⊢
    rw [hB]
    rcases hA0.eq_or_lt with h | h
    · rw [← h, zero_pow two_ne_zero]
      positivity
    · have h8 : A ≤ 8 * L * |u| * B := by
        by_contra hcon
        push Not at hcon
        have := mul_lt_mul_of_pos_left hcon h
        nlinarith
      calc A ^ 2 ≤ (8 * L * |u| * B) ^ 2 := pow_le_pow_left₀ hA0 h8 2
        _ = 64 * L ^ 2 * u ^ 2 * B ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
  rw [hm2, hm1]
  calc w ⬝ᵥ w - (c ⬝ᵥ w) ^ 2 ≤ ∑ j, quad (1 - Q j) w := hproj w
    _ ≤ ∑ _j : Fin s, 64 * L ^ 2 * u ^ 2 * (w ⬝ᵥ w) := Finset.sum_le_sum fun j _ => hj j
    _ = 64 * s * L ^ 2 * u ^ 2 * (w ⬝ᵥ w) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end Variance

section Eigen

variable {V : Type*} [Fintype V] [DecidableEq V] {s : ℕ}

/-- **The tail bound in an eigenbasis.** Let `R` be symmetric with `w^T R w > 0` for `w ≠ 0`, with
Mathlib's eigendecomposition `R = U diag(r) U^T`, and let `x_k = -ln r_k` and `c = U^T v` for a
unit vector `v`. Let `P_j` (`j < s`, `s ≥ 1`) be orthogonal projections with `P_j v = v`,
`P_j R P_j ⪯ e^{L} R` (`L ≥ 1`) and `I - v v^T ⪯ ∑_j (I - P_j)`. Then for every real `a`,
`∑_{|x_k - m| > a} c_k² ≤ 2 exp(1 - a/(8 L √s))`, `m = ∑ c_k² x_k`. -/
theorem eigen_tail (hs : 1 ≤ s) (R : Matrix V V ℝ) (hR : R.IsHermitian) (v : V → ℝ)
    (hv : v ⬝ᵥ v = 1) (P : Fin s → Matrix V V ℝ) {L : ℝ} (hL : 1 ≤ L)
    (hpos : ∀ w : V → ℝ, w ≠ 0 → 0 < quad R w) (hPs : ∀ j, (P j)ᵀ = P j)
    (hPi : ∀ j, P j * P j = P j) (hPv : ∀ j, P j *ᵥ v = v)
    (hPR : ∀ j, ∀ w : V → ℝ, quad R (P j *ᵥ w) ≤ Real.exp L * quad R w)
    (hproj : ∀ w : V → ℝ, w ⬝ᵥ w - (v ⬝ᵥ w) ^ 2 ≤ ∑ j, quad (1 - P j) w)
    (c : V → ℝ) (hc : c = (hR.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ v)
    (x : V → ℝ) (hx : x = fun k => -Real.log (hR.eigenvalues k)) (a : ℝ) :
    ∑ k, (if a < |x k - ∑ l, c l ^ 2 * x l| then c k ^ 2 else 0) ≤
      2 * Real.exp (1 - a / (8 * L * √s)) := by
  set U : Matrix V V ℝ := (hR.eigenvectorUnitary : Matrix V V ℝ) with hUdef
  set r := hR.eigenvalues with hr
  have hUU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hR.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hUU' : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hR.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hdiag : Uᵀ * R * U = diagonal r := by
    have := hR.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [U, r, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id] using this
  -- quadratic forms of `diag(r)`
  have hqd : ∀ b : V → ℝ, quad (diagonal r) b = ∑ k, r k * b k ^ 2 := by
    intro b
    simp only [quad, dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hqR : ∀ b : V → ℝ, quad (diagonal r) b = quad R (U *ᵥ b) := by
    intro b; rw [← hdiag, quad_conj]
  -- the eigenvalues are positive
  have hrpos : ∀ k, 0 < r k := by
    intro k
    have e1 : quad (diagonal r) (Pi.single k 1) = r k := by
      rw [hqd]
      simp [Pi.single_apply]
    rw [← e1, hqR]
    refine hpos _ fun h0 => ?_
    have : Uᵀ *ᵥ (U *ᵥ Pi.single k 1) = Pi.single k (1 : ℝ) := by
      rw [mulVec_mulVec, hUU, one_mulVec]
    rw [h0, mulVec_zero] at this
    have := congrFun this k
    simp at this
  have hexp : ∀ k, Real.exp (-x k) = r k := by
    intro k
    rw [hx, neg_neg, exp_log (hrpos k)]
  have hqx : ∀ b : V → ℝ, ∑ k, Real.exp (-x k) * b k ^ 2 = quad R (U *ᵥ b) := by
    intro b
    rw [← hqR, hqd]
    exact Finset.sum_congr rfl fun k _ => by rw [hexp]
  -- the coordinates of `v`
  have hc1 : ∑ k, c k ^ 2 = 1 := by
    have e : ∑ k, c k ^ 2 = c ⬝ᵥ c := by simp [dotProduct, sq]
    rw [e, hc, ← quad_mul_transpose, hUU', quad_one, hv]
  -- the projections in the eigenbasis
  set Q : Fin s → Matrix V V ℝ := fun j => Uᵀ * P j * U with hQ
  have hQs : ∀ j, (Q j)ᵀ = Q j := by
    intro j
    simp only [hQ, transpose_mul, transpose_transpose, hPs, Matrix.mul_assoc]
  have hQi : ∀ j, Q j * Q j = Q j := by
    intro j
    simp only [hQ]
    calc Uᵀ * P j * U * (Uᵀ * P j * U) = Uᵀ * P j * (U * Uᵀ) * P j * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᵀ * (P j * P j) * U := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * P j * U := by rw [hPi]
  have hUQ : ∀ j (b : V → ℝ), U *ᵥ (Q j *ᵥ b) = P j *ᵥ (U *ᵥ b) := by
    intro j b
    simp only [hQ, mulVec_mulVec, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hQc : ∀ j, Q j *ᵥ c = c := by
    intro j
    rw [hc]
    simp only [hQ, mulVec_mulVec, Matrix.mul_assoc, hUU', Matrix.mul_one]
    rw [← mulVec_mulVec, hPv]
  have hQD : ∀ j, ∀ b : V → ℝ, ∑ k, Real.exp (-x k) * (Q j *ᵥ b) k ^ 2 ≤
      Real.exp L * ∑ k, Real.exp (-x k) * b k ^ 2 := by
    intro j b
    rw [hqx, hqx, hUQ]
    exact hPR j _
  have hproj' : ∀ w : V → ℝ, w ⬝ᵥ w - (c ⬝ᵥ w) ^ 2 ≤ ∑ j, quad (1 - Q j) w := by
    intro w
    have h1 : w ⬝ᵥ w = (U *ᵥ w) ⬝ᵥ (U *ᵥ w) := by
      rw [← quad_one, ← quad_one, ← quad_conj, Matrix.mul_one, hUU]
    have h2 : c ⬝ᵥ w = v ⬝ᵥ (U *ᵥ w) := by
      rw [hc, dotProduct_mulVec, mulVec_transpose]
    have h3 : ∀ j, quad (1 - Q j) w = quad (1 - P j) (U *ᵥ w) := by
      intro j
      rw [← quad_conj]
      congr 1
      simp only [hQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
    rw [h1, h2, Finset.sum_congr rfl fun j _ => h3 j]
    exact hproj _
  have hvar : ∀ u : ℝ, |u| ≤ 1 / (4 * L) →
      mgf c x (2 * u) - mgf c x u ^ 2 ≤ 64 * s * L ^ 2 * u ^ 2 * mgf c x (2 * u) :=
    fun u hu => variance_le x c Q hL hQs hQi hQc hQD hproj' hu
  exact tail_of_variance hc1 (by linarith) hs hvar a

end Eigen

section Pin

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
/-- `y^{⊗s}` is a unit vector when `y` is. -/
theorem tpowv_dot_self {y : W → ℝ} (hy : y ⬝ᵥ y = 1) (s : ℕ) : tpowv s y ⬝ᵥ tpowv s y = 1 := by
  have hy' : ∑ t, y t * y t = 1 := hy
  simp only [dotProduct, tpowv, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin s) (t : W) => y t * y t)]
  simp [hy']

end Pin

/-- **§5.4, (5.6), the tail bound for one label.** For `R_s = mixPow π z ε s` with `z_i` in the
unit ball for the labels of positive mass, `0 < ε < 1`, `L₀ = ln(n/ε) ≥ 1`, a unit vector `y`
and `s ≥ 1`, the spectral law of `X_s = -log R_s` at `y^{⊗s}` (Mathlib's orthonormal eigenbasis)
satisfies `Pr{|X_s - m| > a} ≤ 2 exp(1 - a/(8 L₀ √s))`. -/
theorem _root_.CommunicationComplexity.SubpolyRank.Samples.tailBound : TailBound := by
  intro Z W _ _ _ _ μ z hz ε hε0 hε1 hL s hs y hy a _
  have hn : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hnε : Real.exp (Real.log (Fintype.card W / ε)) = Fintype.card W / ε :=
    exp_log (by positivity)
  have hpos : ∀ w : (Fin s → W) → ℝ, w ≠ 0 → 0 < quad (mixPow μ z ε s) w := by
    intro w hw
    have h1 := quad_mixPow_ge μ z hε0 hε1 w
    have h2 : 0 < w ⬝ᵥ w := by
      rcases (dot_self_nonneg w).eq_or_lt with h | h
      · exact absurd (dotProduct_self_eq_zero.1 h.symm) hw
      · exact h
    have h3 : 0 < (ε / Fintype.card W) ^ s := by positivity
    nlinarith
  have hPR : ∀ j : Fin s, ∀ w : (Fin s → W) → ℝ,
      quad (mixPow μ z ε s) (slotProj y j *ᵥ w) ≤
        Real.exp (Real.log (Fintype.card W / ε)) * quad (mixPow μ z ε s) w := by
    intro j w
    rw [hnε]
    exact quad_proj_le (slotProj_transpose y j) (slotProj_idem hy j)
      (slotY_mul_slotProj μ z ε y j) (quad_slotY_nonneg μ z hε0 hε1 j)
      (quad_mixPow_le_slotY μ z hz hε0 hε1 j) (quad_slotY_le μ z hε0 hε1 j) w
  exact eigen_tail hs (mixPow μ z ε s) (isHermitian_mixPow μ z ε s) (tpowv s y)
    (tpowv_dot_self hy s) (slotProj y) hL hpos (slotProj_transpose y) (slotProj_idem hy)
    (slotProj_tpowv hy) hPR (sub_sq_le_sum_slotProj hy) _ rfl _ rfl a

end CommunicationComplexity.SubpolyRank.Samples.Concentration
