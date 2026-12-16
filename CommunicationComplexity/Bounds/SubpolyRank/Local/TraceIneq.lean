import CommunicationComplexity.Bounds.SubpolyRank.Local.Pins
import CommunicationComplexity.Bounds.CubeRootRank.VarianceBound

/-!
# The trace inequality (6.5)

Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), §6.2,
l.1212–1238: for positive semidefinite `B`, `H` and an orthogonal projection `P` whose range
contains that of `B`,
`(tr BH)³ ≤ ‖BH‖_*² tr(B √H P √H)`.
This file proves the pinned statement `TraceIneq` (`Local/Pins.lean`) as `traceIneq`, with the
library's `nuclearNorm` and the square root `CFC.sqrt` of the continuous functional calculus.

The proof is the paper's.

* `exists_decomp` (l.1218–1232): vectors `u_j` (the columns of a matrix `W`) with
  `∑ u_j u_jᵀ = B`, `P u_j = u_j`, `‖H u_j‖ = λ_j ‖u_j‖` and `∑ λ_j ‖u_j‖² = ‖BH‖_*`, from an
  orthonormal eigenbasis `e_j` (eigenvalues `λ_j ≥ 0`) of `T = B^{-1/2}(BH²B)^{1/2}B^{-1/2}` and
  `u_j = B^{1/2} e_j`. The paper restricts to the range of `B`; here `B^{-1/2}` is the
  pseudo-inverse (`(√b)⁻¹` on the eigenvalues `b` of `B`, with `0⁻¹ = 0` inside the proof only),
  `(BH²B)^{1/2}` is the factor `M` of `exists_polar (H B)`, and `tr (BH²B)^{1/2} = ‖HB‖_*` is
  `‖BH‖_*` by `nuclearNorm_transpose` (the paper writes `tr((BH²B)^{1/2}) = ‖BH‖_*` directly).
* `quad_cube_le` (Hölder in an eigenbasis of `H`): `(uᵀHu)³ ≤ (uᵀ√H u)² ‖Hu‖²`;
  `quad_sq_le_proj` (Cauchy–Schwarz, using `Pu = u`): `(uᵀ√H u)² ≤ ‖u‖² ‖P√H u‖²`.
* `sum_cube_le`: Hölder with exponents `(3/2, 3)` in the cubed form
  `x_k³ ≤ y_k² z_k ⇒ (∑x)³ ≤ (∑y)² ∑z`, applied once in each of the two steps above
  (with `y_j = λ_j ‖u_j‖² = ‖u_j‖ ‖Hu_j‖` and `z_j = ‖P√H u_j‖²` in the second).

Then `tr BH = ∑ u_jᵀ H u_j`, `‖BH‖_* = ∑ ‖u_j‖ ‖Hu_j‖` and `tr(B√HP√H) = ∑ ‖P√H u_j‖²`.
-/

namespace CommunicationComplexity.SubpolyRank.Local.Trace

open Matrix CubeRootRank
open scoped MatrixOrder

/-- AM-GM for `a, a, b`. -/
theorem amgm3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 27 * (a ^ 2 * b) ≤ (2 * a + b) ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (a - b)) (by linarith : 0 ≤ 8 * a + b)]

/-- **Hölder with exponents `(3/2, 3)`**, in cubed form: if `x_k³ ≤ y_k² z_k` with all terms
nonnegative, then `(∑ x)³ ≤ (∑ y)² ∑ z`. -/
theorem sum_cube_le {ι : Type*} (s : Finset ι) (x y z : ι → ℝ)
    (hx : ∀ k ∈ s, 0 ≤ x k) (hy : ∀ k ∈ s, 0 ≤ y k) (hz : ∀ k ∈ s, 0 ≤ z k)
    (h : ∀ k ∈ s, x k ^ 3 ≤ y k ^ 2 * z k) :
    (∑ k ∈ s, x k) ^ 3 ≤ (∑ k ∈ s, y k) ^ 2 * ∑ k ∈ s, z k := by
  set S := ∑ k ∈ s, x k with hSdef
  set Y := ∑ k ∈ s, y k with hYdef
  set Z := ∑ k ∈ s, z k with hZdef
  have hS : 0 ≤ S := Finset.sum_nonneg hx
  have hY : 0 ≤ Y := Finset.sum_nonneg hy
  have hZ : 0 ≤ Z := Finset.sum_nonneg hz
  rcases hY.eq_or_lt with hY0 | hYpos
  · have hy0 : ∀ k ∈ s, y k = 0 := (Finset.sum_eq_zero_iff_of_nonneg hy).1 hY0.symm
    have hx0 : ∀ k ∈ s, x k = 0 := fun k hk => by
      have h1 := h k hk
      rw [hy0 k hk] at h1
      have h2 : x k ^ 3 = 0 := le_antisymm (by simpa using h1) (pow_nonneg (hx k hk) 3)
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    have : S = 0 := Finset.sum_eq_zero hx0
    rw [this]
    norm_num
    positivity
  -- the per-term bound `3 x S² Y ≤ 2 S³ y + Y³ z`
  have key : ∀ k ∈ s, 3 * x k * S ^ 2 * Y ≤ 2 * S ^ 3 * y k + Y ^ 3 * z k := fun k hk => by
    have ha : 0 ≤ S ^ 3 * y k := mul_nonneg (pow_nonneg hS 3) (hy k hk)
    have hb : 0 ≤ Y ^ 3 * z k := mul_nonneg (pow_nonneg hY 3) (hz k hk)
    have h1 := amgm3 ha hb
    have h2 : (3 * x k * S ^ 2 * Y) ^ 3 ≤ 27 * ((S ^ 3 * y k) ^ 2 * (Y ^ 3 * z k)) := by
      have e1 : (3 * x k * S ^ 2 * Y) ^ 3 = 27 * (S ^ 6 * Y ^ 3) * x k ^ 3 := by ring
      have e2 : 27 * ((S ^ 3 * y k) ^ 2 * (Y ^ 3 * z k)) =
          27 * (S ^ 6 * Y ^ 3) * (y k ^ 2 * z k) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (h k hk) (by positivity)
    have h3 := h2.trans h1
    rw [← mul_assoc] at h3
    have hxk := hx k hk
    have hyk := hy k hk
    have hzk := hz k hk
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by norm_num : (3 : ℕ) ≠ 0)).1 h3
  have hsum := Finset.sum_le_sum key
  have e1 : ∑ k ∈ s, 3 * x k * S ^ 2 * Y = 3 * S ^ 3 * Y := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have e2 : ∑ k ∈ s, (2 * S ^ 3 * y k + Y ^ 3 * z k) = 2 * S ^ 3 * Y + Y ^ 3 * Z := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [e1, e2] at hsum
  have h4 : S ^ 3 * Y ≤ Y ^ 2 * Z * Y := by nlinarith
  exact le_of_mul_le_mul_right h4 hYpos

section Vec

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The square root of `O diag(h) Oᵀ` for an orthogonal `O` and `h ≥ 0`. -/
theorem sqrt_conj_diagonal {O : Matrix m m ℝ} (hO : Oᵀ * O = 1) {h : m → ℝ} (hh : ∀ k, 0 ≤ h k) :
    CFC.sqrt (O * diagonal h * Oᵀ) = O * diagonal (fun k => Real.sqrt (h k)) * Oᵀ := by
  apply CFC.sqrt_unique
  · rw [conj_diagonal_mul hO]
    simp only [Real.mul_self_sqrt (hh _)]
  · rw [Matrix.nonneg_iff_posSemidef]
    have := (PosSemidef.diagonal (d := fun k => Real.sqrt (h k))
      fun k => Real.sqrt_nonneg (h k)).mul_mul_conjTranspose_same O
    rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- **Hölder in an eigenbasis of `H`**: `(uᵀ H u)³ ≤ (uᵀ √H u)² · uᵀ H² u`. -/
theorem quad_cube_le {H : Matrix m m ℝ} (hH : H.PosSemidef) (u : m → ℝ) :
    (u ⬝ᵥ H *ᵥ u) ^ 3 ≤ (u ⬝ᵥ CFC.sqrt H *ᵥ u) ^ 2 * (u ⬝ᵥ (H * H) *ᵥ u) := by
  obtain ⟨O, hO1, -, hHO⟩ := exists_orthogonal_diag hH.1
  obtain ⟨d, hd⟩ : ∃ d, d = hH.1.eigenvalues := ⟨_, rfl⟩
  have hd0 : ∀ k, 0 ≤ d k := fun k => hd ▸ hH.eigenvalues_nonneg k
  rw [← hd] at hHO
  clear hd
  subst hHO
  rw [sqrt_conj_diagonal hO1 hd0, conj_diagonal_mul hO1, dotProduct_conj_diagonal_mulVec,
    dotProduct_conj_diagonal_mulVec, dotProduct_conj_diagonal_mulVec]
  set c := Oᵀ *ᵥ u
  apply sum_cube_le
  · intro k _; have := hd0 k; positivity
  · intro k _; positivity
  · intro k _; have := hd0 k; positivity
  · intro k _
    have hs : Real.sqrt (d k) ^ 2 = d k := Real.sq_sqrt (hd0 k)
    have e : (Real.sqrt (d k) * c k ^ 2) ^ 2 * (d k * d k * c k ^ 2) =
        (Real.sqrt (d k) ^ 2) * (d k * d k * c k ^ 6) := by ring
    rw [e, hs]
    exact le_of_eq (by ring)

omit [DecidableEq m] in
/-- A symmetric matrix moves across the dot product. -/
theorem mulVec_dotProduct_symm {M : Matrix m m ℝ} (hM : Mᵀ = M) (a b : m → ℝ) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM]

omit [DecidableEq m] in
/-- `uᵀ R P R u = ‖P R u‖²` for symmetric `R` and a symmetric idempotent `P`. -/
theorem quad_RPR_eq {R P : Matrix m m ℝ} (hR : Rᵀ = R) (hPt : Pᵀ = P) (hPP : P * P = P)
    (u : m → ℝ) : u ⬝ᵥ (R * P * R) *ᵥ u = (P *ᵥ (R *ᵥ u)) ⬝ᵥ (P *ᵥ (R *ᵥ u)) := by
  rw [mulVec_dotProduct_symm hPt, mulVec_mulVec _ P P, hPP, mulVec_dotProduct_symm hR,
    mulVec_mulVec, mulVec_mulVec]

omit [DecidableEq m] in
/-- Cauchy–Schwarz through the projection: if `P u = u` then
`(uᵀ R u)² ≤ ‖u‖² · uᵀ R P R u` for a symmetric `R`. -/
theorem quad_sq_le_proj {R P : Matrix m m ℝ} (hR : Rᵀ = R) (hPt : Pᵀ = P) (hPP : P * P = P)
    {u : m → ℝ} (hu : P *ᵥ u = u) :
    (u ⬝ᵥ R *ᵥ u) ^ 2 ≤ (u ⬝ᵥ u) * (u ⬝ᵥ (R * P * R) *ᵥ u) := by
  set w := P *ᵥ (R *ᵥ u)
  have e1 : u ⬝ᵥ R *ᵥ u = u ⬝ᵥ w := by
    have h1 : u ⬝ᵥ R *ᵥ u = (P *ᵥ u) ⬝ᵥ R *ᵥ u := by rw [hu]
    rw [h1, mulVec_dotProduct_symm hPt]
  have e2 : u ⬝ᵥ (R * P * R) *ᵥ u = w ⬝ᵥ w := quad_RPR_eq hR hPt hPP u
  rw [e1, e2]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  simpa only [dotProduct, sq] using this

end Vec

section Decomp

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The nuclear norm of a square matrix is that of its transpose (`AᵀA` and `AAᵀ` have the same
characteristic polynomial). -/
theorem nuclearNorm_transpose (A : Matrix m m ℝ) : nuclearNorm Aᵀ = nuclearNorm A := by
  rw [nuclearNorm_def, nuclearNorm_def]
  have h := ((isHermitian_conjTranspose_mul_self Aᵀ).eigenvalues_eq_eigenvalues_iff
    (isHermitian_conjTranspose_mul_self A)).2 (by
      rw [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
        transpose_transpose, charpoly_mul_comm])
  rw [h]

omit [DecidableEq m] in
/-- `U diag(f) Uᵀ` is symmetric. -/
theorem transpose_conj_diagonal [DecidableEq m] (U : Matrix m m ℝ) (f : m → ℝ) :
    (U * diagonal f * Uᵀ)ᵀ = U * diagonal f * Uᵀ := by
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

omit [Fintype m] [DecidableEq m] in
/-- A real positive semidefinite matrix is symmetric. -/
theorem transpose_of_posSemidef {A : Matrix m m ℝ} (hA : A.PosSemidef) : Aᵀ = A := by
  have h := hA.1
  rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

/-- The diagonal of `diag(d) M diag(d)`. -/
theorem diag_conj_diagonal (d : m → ℝ) (M : Matrix m m ℝ) (j : m) :
    (diagonal d * M * diagonal d) j j = d j ^ 2 * M j j := by
  rw [mul_diagonal, diagonal_mul]; ring

/-- **The decomposition of `B`** (the paper's l.1218–1232). For positive semidefinite `B`, `H` and
`P` with `P B = B`, there are `W` and `λ ≥ 0` such that the columns `u_j` of `W` satisfy
`∑ u_j u_jᵀ = B`, `P u_j = u_j`, `‖H u_j‖² = λ_j² ‖u_j‖²` and `∑ λ_j ‖u_j‖² = ‖BH‖_*`.

The paper's construction: `u_j = B^{1/2} e_j` for an orthonormal eigenbasis `e_j` of
`T = B^{-1/2} (B H² B)^{1/2} B^{-1/2}`, with `B^{-1/2}` the pseudo-inverse (`(√b)⁻¹` on the
eigenvalues, `0⁻¹ = 0`); `(B H² B)^{1/2}` is the factor `M` of `exists_polar (H B)`. -/
theorem exists_decomp {B H P : Matrix m m ℝ} (hB : B.PosSemidef) (hH : H.PosSemidef)
    (hPB : P * B = B) :
    ∃ (W : Matrix m m ℝ) (lam : m → ℝ), W * Wᵀ = B ∧ P * W = W ∧ (∀ j, 0 ≤ lam j) ∧
      (∀ j, (Wᵀ * (H * H) * W) j j = lam j ^ 2 * (Wᵀ * W) j j) ∧
      ∑ j, lam j * (Wᵀ * W) j j = nuclearNorm (B * H) := by
  obtain ⟨U, hU1, -, hBU⟩ := exists_orthogonal_diag hB.1
  obtain ⟨b, hb⟩ : ∃ b, b = hB.1.eigenvalues := ⟨_, rfl⟩
  have hb0 : ∀ k, 0 ≤ b k := fun k => hb ▸ hB.eigenvalues_nonneg k
  rw [← hb] at hBU
  clear hb
  have hBt : Bᵀ = B := transpose_of_posSemidef hB
  have hHt : Hᵀ = H := transpose_of_posSemidef hH
  obtain ⟨s, hss⟩ : ∃ s : m → ℝ, ∀ k, s k * s k = b k :=
    ⟨fun k => Real.sqrt (b k), fun k => Real.mul_self_sqrt (hb0 k)⟩
  obtain rfl : b = fun k => s k * s k := funext fun k => (hss k).symm
  have hsinv : ∀ k, s k * s k * (s k)⁻¹ = s k := fun k => by
    rcases eq_or_ne (s k) 0 with h | h
    · rw [h]; simp
    · field_simp
  have cd : ∀ {f g : m → ℝ}, (∀ k, f k = g k) → U * diagonal f * Uᵀ = U * diagonal g * Uᵀ :=
    fun h => by rw [funext h]
  obtain ⟨X, hX⟩ : ∃ X, X = U * diagonal s * Uᵀ := ⟨_, rfl⟩
  obtain ⟨Xp, hXp⟩ : ∃ Xp, Xp = U * diagonal (fun k => (s k)⁻¹) * Uᵀ := ⟨_, rfl⟩
  obtain ⟨Pi, hPi⟩ : ∃ Pi, Pi = U * diagonal (fun k => s k * (s k)⁻¹) * Uᵀ := ⟨_, rfl⟩
  have hXX : X * X = B := by rw [hX, conj_diagonal_mul hU1, hBU]
  have hBXp : B * Xp = X := by
    rw [hBU, hXp, conj_diagonal_mul hU1, hX]; exact cd fun k => hsinv k
  have hXpB : Xp * B = X := by
    rw [hBU, hXp, conj_diagonal_mul hU1, hX]; exact cd fun k => by rw [mul_comm, hsinv]
  have hXpBXp : Xp * B * Xp = Pi := by
    rw [hXpB, hX, hXp, conj_diagonal_mul hU1, hPi]
  have hBPi : B * Pi = B := by
    rw [hBU, hPi, conj_diagonal_mul hU1]
    exact cd fun k => by
      rw [show s k * s k * (s k * (s k)⁻¹) = s k * (s k * s k * (s k)⁻¹) by ring, hsinv]
  have hPX : P * X = X := by rw [← hBXp, ← Matrix.mul_assoc, hPB]
  have hXt : Xᵀ = X := by rw [hX]; exact transpose_conj_diagonal U s
  have hXpt : Xpᵀ = Xp := by rw [hXp]; exact transpose_conj_diagonal U _
  -- the square root `G = (B H² B)^{1/2}`
  obtain ⟨-, G, hG, -, hGG, htr, -, -⟩ := exists_polar (H * B)
  have hGG' : G * G = B * H * (H * B) := by
    rw [hGG, transpose_mul, hBt, hHt, Matrix.mul_assoc]
  have hGt : Gᵀ = G := transpose_of_posSemidef hG
  have hGPi : G * Pi = G := by
    have hB1 : B * (1 - Pi) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hBPi, sub_self]
    have h0 : G * (1 - Pi) = 0 := by
      apply conjTranspose_mul_self_eq_zero.1
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hGt,
        show (1 - Pi)ᵀ * G * (G * (1 - Pi)) = (1 - Pi)ᵀ * (G * G) * (1 - Pi) by
          simp only [Matrix.mul_assoc],
        hGG', show (1 - Pi)ᵀ * (B * H * (H * B)) * (1 - Pi) =
          (1 - Pi)ᵀ * (B * H * H) * (B * (1 - Pi)) by simp only [Matrix.mul_assoc], hB1,
        Matrix.mul_zero]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0
    exact h0.symm
  -- the matrix `T`
  set T := Xp * G * Xp with hTdef
  have hT : T.PosSemidef := by
    have := hG.conjTranspose_mul_mul_same Xp
    rwa [conjTranspose_eq_transpose_of_trivial, hXpt] at this
  have hTBT : T * B * T = X * (H * H) * X := by
    calc T * B * T = Xp * (G * (Xp * B * Xp) * G) * Xp := by
          simp only [hTdef, Matrix.mul_assoc]
      _ = Xp * (G * G) * Xp := by rw [hXpBXp, hGPi]
      _ = (Xp * B) * (H * H) * (B * Xp) := by rw [hGG']; simp only [Matrix.mul_assoc]
      _ = X * (H * H) * X := by rw [hXpB, hBXp]
  have htrT : (T * B).trace = nuclearNorm (B * H) := by
    have e1 : T * B = Xp * (G * Xp * B) := by simp only [hTdef, Matrix.mul_assoc]
    have e2 : H * B = (B * H)ᵀ := by rw [transpose_mul, hBt, hHt]
    rw [e1, trace_mul_comm, show G * Xp * B * Xp = G * (Xp * B * Xp) by
      simp only [Matrix.mul_assoc], hXpBXp, hGPi, htr, e2, nuclearNorm_transpose]
  -- an eigenbasis of `T`
  obtain ⟨V, hV1, hV2, hTV⟩ := exists_orthogonal_diag hT.1
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = hT.1.eigenvalues := ⟨_, rfl⟩
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => hlam ▸ hT.eigenvalues_nonneg k
  rw [← hlam] at hTV
  clear hlam
  refine ⟨X * V, lam, ?_, ?_, hlam0, ?_, ?_⟩
  · rw [transpose_mul, hXt, show X * V * (Vᵀ * X) = X * (V * Vᵀ) * X by
      simp only [Matrix.mul_assoc], hV2, Matrix.mul_one, hXX]
  · rw [← Matrix.mul_assoc, hPX]
  · intro j
    have e1 : (X * V)ᵀ * (H * H) * (X * V) = Vᵀ * (T * B * T) * V := by
      rw [hTBT, transpose_mul, hXt]; simp only [Matrix.mul_assoc]
    have e2 : Vᵀ * (T * B * T) * V = diagonal lam * (Vᵀ * B * V) * diagonal lam := by
      rw [hTV]
      calc Vᵀ * (V * diagonal lam * Vᵀ * B * (V * diagonal lam * Vᵀ)) * V
          = (Vᵀ * V) * diagonal lam * (Vᵀ * B * V) * diagonal lam * (Vᵀ * V) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal lam * (Vᵀ * B * V) * diagonal lam := by
            rw [hV1, Matrix.one_mul, Matrix.mul_one]
    have e3 : (X * V)ᵀ * (X * V) = Vᵀ * B * V := by
      rw [transpose_mul, hXt, ← hXX]; simp only [Matrix.mul_assoc]
    rw [e1, e2, e3, diag_conj_diagonal]
  · have e3 : (X * V)ᵀ * (X * V) = Vᵀ * B * V := by
      rw [transpose_mul, hXt, ← hXX]; simp only [Matrix.mul_assoc]
    rw [e3, ← htrT]
    have e4 : ∑ j, lam j * (Vᵀ * B * V) j j = (diagonal lam * (Vᵀ * B * V)).trace := by
      simp only [Matrix.trace, Matrix.diag, diagonal_mul]
    rw [e4, hTV, show diagonal lam * (Vᵀ * B * V) = (diagonal lam * Vᵀ * B) * V by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]

end Decomp

section Final

variable {m : Type*} [Fintype m]

omit [Fintype m] in
/-- `‖u‖² ≥ 0`. -/
theorem dotProduct_self_nonneg' [Fintype m] (u : m → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- The diagonal entries of `Wᵀ M W` are the quadratic forms of `M` at the columns of `W`. -/
theorem diag_eq_dotProduct (W M : Matrix m m ℝ) (j : m) :
    (Wᵀ * M * W) j j = Wᵀ j ⬝ᵥ (M *ᵥ Wᵀ j) := by
  simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- `∑_j u_jᵀ M u_j = tr(M W Wᵀ)` for the columns `u_j` of `W`. -/
theorem sum_diag_eq_trace (W M : Matrix m m ℝ) :
    ∑ j, (Wᵀ * M * W) j j = (M * (W * Wᵀ)).trace := by
  change (Wᵀ * M * W).trace = _
  rw [trace_mul_comm (Wᵀ * M) W, ← Matrix.mul_assoc, trace_mul_comm]

/-- If `P W = W` then `P` fixes every column of `W`. -/
theorem mulVec_col {P W : Matrix m m ℝ} (h : P * W = W) (j : m) : P *ᵥ Wᵀ j = Wᵀ j := by
  funext i
  have := congrFun (congrFun h i) j
  simpa only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply] using this

end Final

end CommunicationComplexity.SubpolyRank.Local.Trace

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix CubeRootRank Trace
open scoped MatrixOrder

/-- **The trace inequality (6.5)** (l.1212–1238): for positive semidefinite `B`, `H` and a
symmetric idempotent `P` with `P B = B`, `(tr BH)³ ≤ ‖BH‖_*² tr(B √H P √H)`. -/
theorem traceIneq : TraceIneq := by
  intro m _ _ B H P hB hH hPt hPP hPB
  obtain ⟨W, lam, hWW, hPW, hlam0, hHW, hsum⟩ := exists_decomp hB hH hPB
  have hRpsd : (CFC.sqrt H).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg H)
  have hRt : (CFC.sqrt H)ᵀ = CFC.sqrt H := transpose_of_posSemidef hRpsd
  have hHt : Hᵀ = H := transpose_of_posSemidef hH
  have hlhs : (B * H).trace = ∑ j, (Wᵀ * H * W) j j := by
    rw [sum_diag_eq_trace, hWW, trace_mul_comm]
  have hrhs : (B * CFC.sqrt H * P * CFC.sqrt H).trace =
      ∑ j, (Wᵀ * (CFC.sqrt H * P * CFC.sqrt H) * W) j j := by
    rw [sum_diag_eq_trace, hWW, show B * CFC.sqrt H * P * CFC.sqrt H =
      B * (CFC.sqrt H * P * CFC.sqrt H) by simp only [Matrix.mul_assoc], trace_mul_comm]
  rw [hlhs, hrhs, ← hsum]
  apply sum_cube_le
  · intro j _
    rw [diag_eq_dotProduct]
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (Wᵀ j)
  · intro j _
    have := diag_eq_dotProduct W 1 j
    rw [Matrix.mul_one, one_mulVec] at this
    rw [this]
    exact mul_nonneg (hlam0 j) (dotProduct_self_nonneg' _)
  · intro j _
    rw [diag_eq_dotProduct, quad_RPR_eq hRt hPt hPP]
    exact dotProduct_self_nonneg' _
  · intro j _
    have hu : P *ᵥ Wᵀ j = Wᵀ j := mulVec_col hPW j
    have h3 := hHW j
    have e1 := diag_eq_dotProduct W 1 j
    rw [Matrix.mul_one, one_mulVec] at e1
    rw [diag_eq_dotProduct, e1] at h3
    rw [diag_eq_dotProduct, diag_eq_dotProduct, e1]
    generalize Wᵀ j = u at hu h3 ⊢
    have hHH : 0 ≤ u ⬝ᵥ (H * H) *ᵥ u := by
      rw [← mulVec_mulVec, ← mulVec_dotProduct_symm hHt]
      exact dotProduct_self_nonneg' _
    have h1 := quad_cube_le hH u
    have h2 := quad_sq_le_proj hRt hPt hPP hu
    calc (u ⬝ᵥ H *ᵥ u) ^ 3 ≤ (u ⬝ᵥ CFC.sqrt H *ᵥ u) ^ 2 * (u ⬝ᵥ (H * H) *ᵥ u) := h1
      _ ≤ (u ⬝ᵥ u) * (u ⬝ᵥ (CFC.sqrt H * P * CFC.sqrt H) *ᵥ u) * (u ⬝ᵥ (H * H) *ᵥ u) :=
          mul_le_mul_of_nonneg_right h2 hHH
      _ = (lam j * (u ⬝ᵥ u)) ^ 2 * (u ⬝ᵥ (CFC.sqrt H * P * CFC.sqrt H) *ᵥ u) := by
          rw [h3]; ring

end CommunicationComplexity.SubpolyRank.Local
