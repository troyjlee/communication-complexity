import CommunicationComplexity.Bounds.CubeRootRank.AnchorEstimate
import CommunicationComplexity.Bounds.CubeRootRank.RecursivePrediction

/-!
# The trace hypothesis of recursive prediction at a good anchor

Song–Zhang, proof of Lemma 3.13, equations (48)–(54) (step 7 of
`docs/plans/CUBE_ROOT_RANK_PLAN.md`).

## Results

* `anchorRec_trace_le`: at an anchor `x₀` satisfying inequality (7) (`GoodAnchor`), with `W`
  symmetric and `W² = I + J + Σ⁻² / r`, `J = Σ⁻¹ Q Σ⁻¹`, `Q ⪰ 0`, `σ > 0`, `∑ σ² = 1`, `V ≥ 0`,
  `k > 0` and `ρ ≥ 1`, the first matrix `F_1` of the recursion `IsAnchorRec k ρ W σ a F` for the
  differences `a_t = (s_{x₀} - s_t)/2`, `s_t = Σ w_t`, has
  `tr F_1⁻¹ ≤ 2·10^5 (4V + 2√r + 2 + r/k) + 2`.
* `diffVec_eq_anchorVec`: the differences `a_{xt}` of `SingularCoordinates.lean` are the vectors
  `anchorVec` of `RecursivePrediction.lean` for the rows `s_t = Σ w_t`.
* `GoodAnchor.comp`: inequality (7) passes to a subfamily `w ∘ e` of the rows (`e` injective);
  a list on the subfamily is extended by zero (`Function.extend`, `sum_extend_smul`), the paper's
  "assign coefficient zero to every discarded row".
* Helpers: `trace_le_nuclearNorm` (`tr B ≤ ‖B‖_*`), `trace_mul_mul_eq_hadamard`
  (`tr(A X A) = c^T (N_X ∘ N_1) c` for `A = ∑_t c_t a_t a_t^T`, `N_X = (a_t^T X a_{t'})`),
  `mul_trace_le_tensorCost` (`k tr(A X A) ≤ tensorCost k a Y c` for `0 ⪯ X ⪯ Y` and `I ⪯ Y`),
  and the scalar inequalities `sq_sub_mul_le`, `inv_mul_sq_sub_mul_le`.

## Proof of `anchorRec_trace_le`

`F_1 ⪰ F_0 = W² ⪰ I` (`IsAnchorRec.nonneg_and_le`), so `Z = F_1⁻¹` exists; let `z = tr Z`. For
the column `z_i = Z e_i`, `z_i^T F_1 z_i = Z_ii`, and the recursion gives coefficients `c_i`
with `Z_ii = ‖W z_i‖² + tensorCost k a W² c_i + ρ residCost σ a c_i z_i`; the three terms are
nonnegative, so each of their sums over `i` is at most `z` (the residual one using `ρ ≥ 1`).
With `B = coefRows σ w x₀ c` (rows `b_i = ∑_t c_{it} a_t`), `A_i = coefMat σ w x₀ c_i` and
`E_{iα} = (Z_{αi} - B_{iα}) / σ_α`:

* `∑_{i,α} Z_{αi}² ≤ z` and `∑_{i,α} (Z_{αi}/σ_α)² ≤ r z` (from `W² ⪰ I` and `W² ⪰ Σ⁻² / r`),
  and `‖E‖_HS² = ∑_i residCost ≤ z`.
* Entrywise, with `B_{iα} = Z_{αi} - σ_α E_{iα}`, `σ ≤ 1` and
  `1/σ ≤ (σ⁻²/√r + √r)/2`: `tr(B^T B) ≤ 4z` and `tr(Σ⁻¹ B^T B) ≤ (2√r + 2) z`.
* Schur: `N_J ∘ N_1 ⪯ N_{W²} ∘ N_{W²}`, so `k tr(A_i J A_i) ≤ tensorCost k a W² c_i` and
  `∑_i tr(A_i J A_i) ≤ z/k`.
* Inequality (7) (`GoodAnchor` with `m = r` and the list `c`) gives `‖B‖_*² ≤ 10^5 K z`,
  `K = 4V + 2√r + 2 + r/k`.
* `z = tr B + ∑_i σ_i E_ii ≤ ‖B‖_* + ‖E‖_HS` (Cauchy–Schwarz with `∑ σ² = 1`), so
  `z² ≤ 2‖B‖_*² + 2‖E‖_HS² ≤ (2·10^5 K + 2) z`, hence `z ≤ 2·10^5 K + 2` (also when `z = 0`).

## Differences from the paper

* The paper bounds `z = ‖Z‖_* ≤ ‖B‖_* + ‖Z - B‖_*` with `‖Z - B‖_* = ‖EΣ‖_* ≤ ‖E‖_HS`. Here only
  traces are used: `z = tr B + tr(EΣ)`, `tr B ≤ ‖B‖_*` (`trace_le_nuclearNorm`, through an
  orthonormal eigenbasis of `B^T B`) and `tr(EΣ) ≤ ‖E‖_HS` (Cauchy–Schwarz). No triangle
  inequality for the nuclear norm is needed.
* The weighted bound (50) is proved entrywise from `1/σ ≤ (σ⁻²/√r + √r)/2` and
  `Σ⁻² ⪯ r W²`, in place of `Σ⁻¹ ⪯ √d W` (operator monotonicity of the square root); the term
  `2‖E‖_HS²` is absorbed at once, giving `(2√r + 2) z`.
* The chain `tr[A J A] ≤ tr[A W² A] ≤ ‖W A W‖_HS²` of (51) is replaced by the Schur product
  comparison of Gram matrices `tr(A J A) = c^T (N_J ∘ N_1) c ≤ c^T N^{∘2} c`, `N = (a_t^T W² a_{t'})`,
  the quadratic term of `tensorCost`; the identity `c^T N^{∘2} c = ‖W A W‖_HS²` is not used.
* `E` is formed from the columns `Z e_i` of `Z`; the symmetry of `Z` is not used. The dimension
  `d` is `r`, `ρ ≥ 1` stands for `n^{10}`, and `V ≥ 0`, `k > 0` are arbitrary (the choice
  `V = 4n/k` and the final `z ≤ 10^8 n/k` belong to the assembly). The normalization
  `∑ σ² = 1` forces `r ≥ 1` (for `r = 0` the sum is empty, hence `0`).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {r : ℕ} {T : Type*} [Fintype T]

omit [Fintype T] in
/-- `diffVec` is `anchorVec` of the rows `s_t = Σ w_t`. -/
theorem diffVec_eq_anchorVec (σ : Fin r → ℝ) (w : T → Fin r → ℝ) (x t : T) :
    diffVec σ w x t = anchorVec (fun t k => σ k * w t k) x t := by
  ext k
  simp only [diffVec_apply, anchorVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Sums against a list extended by zero along an injection. -/
theorem sum_extend_smul {Ω M : Type*} [Fintype Ω] [AddCommMonoid M] [Module ℝ M] {e : T → Ω}
    (he : Function.Injective e) (g : T → ℝ) (f : Ω → M) :
    ∑ ω, Function.extend e g 0 ω • f ω = ∑ t, g t • f (e t) := by
  refine (Fintype.sum_of_injective e he _ _ (fun ω hω => ?_) fun t => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hω), Pi.zero_apply, zero_smul]
  · rw [he.extend_apply]

/-- Inequality (7) restricts to a subfamily of the rows: lists on the subfamily are extended by
zero. -/
theorem GoodAnchor.comp {Ω : Type*} [Fintype Ω] {σ : Fin r → ℝ} {w : Ω → Fin r → ℝ} {V : ℝ}
    {Q : Matrix (Fin r) (Fin r) ℝ} {e : T → Ω} (he : Function.Injective e) {x : T}
    (h : GoodAnchor σ w V Q (e x)) : GoodAnchor σ (w ∘ e) V Q x := by
  intro m c
  have hv : ∀ i, coefVec σ w (e x) (Function.extend e (c i) 0) = coefVec σ (w ∘ e) x (c i) :=
    fun i => sum_extend_smul he (c i) (diffVec σ w (e x))
  have hm : ∀ i, coefMat σ w (e x) (Function.extend e (c i) 0) = coefMat σ (w ∘ e) x (c i) :=
    fun i => sum_extend_smul he (c i) fun ω => vecMulVec (diffVec σ w (e x) ω) (diffVec σ w (e x) ω)
  have hB : coefRows σ w (e x) (fun i => Function.extend e (c i) 0) = coefRows σ (w ∘ e) x c := by
    ext i k
    rw [coefRows_apply, coefRows_apply, hv]
  have h1 := h m fun i => Function.extend e (c i) 0
  simp only [hB, hm] at h1
  exact h1

/-- The trace of a square matrix is at most its nuclear norm. -/
theorem trace_le_nuclearNorm {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) :
    B.trace ≤ nuclearNorm B := by
  have hY : (Bᴴ * B).IsHermitian := isHermitian_conjTranspose_mul_self B
  obtain ⟨U, hUtU, hUUt, hspec⟩ := exists_orthogonal_diag hY
  have hnuc : nuclearNorm B = ∑ k, Real.sqrt (hY.eigenvalues k) := rfl
  obtain ⟨d, hd⟩ : ∃ d, d = hY.eigenvalues := ⟨_, rfl⟩
  rw [← hd] at hspec hnuc
  rw [conjTranspose_eq_transpose_of_trivial] at hspec
  set P := B * U with hP
  have htr : B.trace = (Uᵀ * P).trace := by
    rw [hP, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUt, Matrix.one_mul]
  have hPP : Pᵀ * P = diagonal d := by
    rw [hP, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, hspec]
    simp only [Matrix.mul_assoc]
    rw [hUtU, Matrix.mul_one, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]
  have hk : ∀ k, (Uᵀ * P) k k ≤ Real.sqrt (d k) := by
    intro k
    have hU1 : ∑ α, U α k ^ 2 = 1 := by
      have := congrFun (congrFun hUtU k) k
      simpa [Matrix.mul_apply, sq] using this
    have hPk : ∑ α, P α k ^ 2 = d k := by
      have := congrFun (congrFun hPP k) k
      simpa [Matrix.mul_apply, sq] using this
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun α => U α k) (fun α => P α k)
    rw [hU1, hPk, one_mul] at hcs
    have e : (Uᵀ * P) k k = ∑ α, U α k * P α k := by simp [Matrix.mul_apply]
    rw [e]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)
  rw [htr, hnuc]
  exact Finset.sum_le_sum fun k _ => hk k

/-- `tr(A X A) = c^T (N_X ∘ N_1) c` for `A = ∑_t c_t a_t a_t^T` and the Gram matrices
`N_X = (a_t^T X a_{t'})`, `N_1 = (a_t^T a_{t'})`. -/
theorem trace_mul_mul_eq_hadamard {ι U : Type*} [Fintype ι] [DecidableEq ι] [Fintype U]
    (a : U → ι → ℝ) (c : U → ℝ) (X : Matrix ι ι ℝ) :
    ((∑ t, c t • vecMulVec (a t) (a t)) * X * ∑ t, c t • vecMulVec (a t) (a t)).trace =
      c ⬝ᵥ (anchorGram a X ⊙ anchorGram a 1) *ᵥ c := by
  have e : ∀ u v : ι → ℝ, (vecMulVec u u * X * vecMulVec v v).trace =
      (u ⬝ᵥ X *ᵥ v) * (u ⬝ᵥ v) := fun u v => by
    rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul,
      ← dotProduct_mulVec]
  have hL : ((∑ t, c t • vecMulVec (a t) (a t)) * X * ∑ t, c t • vecMulVec (a t) (a t)).trace =
      ∑ t, ∑ t', c t * c t' * ((a t ⬝ᵥ X *ᵥ a t') * (a t ⬝ᵥ a t')) := by
    rw [Finset.sum_mul, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, e,
      smul_eq_mul, smul_eq_mul]
    ring
  have hR : ∀ M : Matrix U U ℝ, c ⬝ᵥ M *ᵥ c = ∑ t, ∑ t', c t * c t' * M t t' := fun M => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  rw [hadamard_apply, anchorGram_apply, anchorGram_apply, one_mulVec]

/-- The quadratic tensor term dominates `tr(A X A)` for `0 ⪯ X ⪯ Y` and `I ⪯ Y`:
`k tr(A X A) ≤ tensorCost k a Y c`. -/
theorem mul_trace_le_tensorCost {ι U : Type*} [Fintype ι] [DecidableEq ι] [Fintype U] {k : ℝ}
    (hk : 0 ≤ k) (a : U → ι → ℝ) (c : U → ℝ)
    {X Y : Matrix ι ι ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) (hY : 1 ≤ Y) :
    k * ((∑ t, c t • vecMulVec (a t) (a t)) * X * ∑ t, c t • vecMulVec (a t) (a t)).trace ≤
      tensorCost k a Y c := by
  have h1 : (0 : Matrix ι ι ℝ) ≤ 1 := Matrix.nonneg_iff_posSemidef.2 PosDef.one.posSemidef
  have hGX : 0 ≤ anchorGram a X := anchorGram_nonneg a hX
  have hGY : 0 ≤ anchorGram a Y := anchorGram_nonneg a (h1.trans hY)
  have hle := hadamard_le_hadamard hGX hGY (anchorGram_mono a hXY) (anchorGram_mono a hY)
  have h2 := dotProduct_mulVec_le_of_le hle c
  have hp2 : hpow (anchorGram a Y) 2 = anchorGram a Y ⊙ anchorGram a Y := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, hpow_add, hpow_one]
  have h3 := dotProduct_mulVec_nonneg_of_nonneg
    (hpow_nonneg (anchorGram_nonneg a (h1.trans hY)) 3) c
  rw [trace_mul_mul_eq_hadamard]
  unfold tensorCost
  rw [hp2]
  have := mul_le_mul_of_nonneg_left h2 hk
  have := mul_nonneg (sq_nonneg k) h3
  linarith

/-- `(x - σ y)² ≤ 2 x² + 2 y²` for `σ² ≤ 1`. -/
theorem sq_sub_mul_le {σ x y : ℝ} (hσ : σ ^ 2 ≤ 1) :
    (x - σ * y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x + σ * y), mul_nonneg (sub_nonneg.2 hσ) (sq_nonneg y)]

/-- `σ⁻¹ (x - σ y)² ≤ s⁻¹ (x / σ)² + s x² + 2 y²` for `0 < σ ≤ 1` and `s > 0`. -/
theorem inv_mul_sq_sub_mul_le {σ s x y : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hs : 0 < s) :
    σ⁻¹ * (x - σ * y) ^ 2 ≤ s⁻¹ * (x / σ) ^ 2 + s * x ^ 2 + 2 * y ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = σ * u := ⟨x / σ, by field_simp⟩
  have e1 : σ⁻¹ * (σ * u - σ * y) ^ 2 = σ * (u - y) ^ 2 := by
    field_simp
  have e2 : s⁻¹ * (σ * u / σ) ^ 2 + s * (σ * u) ^ 2 - 2 * σ * u ^ 2 =
      s⁻¹ * (u * (1 - s * σ)) ^ 2 := by
    field_simp
    ring
  have h1 : 0 ≤ s⁻¹ * (u * (1 - s * σ)) ^ 2 := by positivity
  rw [e1]
  nlinarith [mul_nonneg hσ.le (sq_nonneg (u + y)), mul_nonneg (sub_nonneg.2 hσ1) (sq_nonneg y)]

/-- **The trace bound (48)–(54).** At a good anchor `x₀`, with `W` symmetric and
`W² = I + Σ⁻¹ Q Σ⁻¹ + Σ⁻² / r`, `k > 0` and `ρ ≥ 1`, the matrix `F_1` of the recursion
`IsAnchorRec k ρ W σ a F` for the differences `a_t = (s_{x₀} - s_t)/2`, `s_t = Σ w_t`, satisfies
`tr F_1⁻¹ ≤ 2·10^5 (4V + 2√r + 2 + r/k) + 2`. -/
theorem anchorRec_trace_le {σ : Fin r → ℝ} (hσ : ∀ k, 0 < σ k) (hσ1 : ∑ k, σ k ^ 2 = 1)
    {w : T → Fin r → ℝ} {V : ℝ} (hV : 0 ≤ V) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.PosSemidef) {x₀ : T} (hgood : GoodAnchor σ w V Q x₀)
    {W : Matrix (Fin r) (Fin r) ℝ} (hWt : Wᵀ = W)
    (hW2 : W * W = 1 + invDiag σ * Q * invDiag σ + (r : ℝ)⁻¹ • (invDiag σ * invDiag σ))
    {k ρ : ℝ} (hk : 0 < k) (hρ : 1 ≤ ρ) {F : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hF : IsAnchorRec k ρ W σ (anchorVec (fun t i => σ i * w t i) x₀) F) :
    (F 1)⁻¹.trace ≤ 2 * 10 ^ 5 * (4 * V + 2 * Real.sqrt r + 2 + r / k) + 2 := by
  set a := anchorVec (fun t i => σ i * w t i) x₀
  have hda : ∀ t, diffVec σ w x₀ t = a t := fun t => diffVec_eq_anchorVec σ w x₀ t
  -- the Loewner order facts about `W² = I + J + Σ⁻² / r`
  have hJpsd : (invDiag σ * Q * invDiag σ).PosSemidef := by
    have h := hQ.conjTranspose_mul_mul_same (invDiag σ)
    rwa [conjTranspose_eq_transpose_of_trivial, invDiag, diagonal_transpose] at h
  have hDDpsd : (invDiag σ * invDiag σ).PosSemidef := by
    rw [invDiag, diagonal_mul_diagonal]
    exact PosSemidef.diagonal fun k => (mul_pos (inv_pos.2 (hσ k)) (inv_pos.2 (hσ k))).le
  have hrinv : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg r)
  have hJ0 : 0 ≤ invDiag σ * Q * invDiag σ := Matrix.nonneg_iff_posSemidef.2 hJpsd
  have h01 : (0 : Matrix (Fin r) (Fin r) ℝ) ≤ 1 :=
    Matrix.nonneg_iff_posSemidef.2 PosDef.one.posSemidef
  have h1W : 1 ≤ W * W := by
    rw [Matrix.le_iff, hW2, add_assoc, add_sub_cancel_left]
    exact hJpsd.add (hDDpsd.smul hrinv)
  have hJW : invDiag σ * Q * invDiag σ ≤ W * W := by
    rw [Matrix.le_iff, hW2]
    have e : 1 + invDiag σ * Q * invDiag σ + (r : ℝ)⁻¹ • (invDiag σ * invDiag σ) -
        invDiag σ * Q * invDiag σ = 1 + (r : ℝ)⁻¹ • (invDiag σ * invDiag σ) := by abel
    rw [e]
    exact PosSemidef.one.add (hDDpsd.smul hrinv)
  have hW0 : 0 ≤ W * W := h01.trans h1W
  -- the quadratic forms of `W²`
  have hq1 : ∀ z : Fin r → ℝ, z ⬝ᵥ z ≤ W *ᵥ z ⬝ᵥ W *ᵥ z := fun z => by
    rw [← dotProduct_mul_self_mulVec hWt]
    simpa using dotProduct_mulVec_le_of_le h1W z
  have hq2 : ∀ z : Fin r → ℝ, ∑ α, (z α / σ α) ^ 2 ≤ r * (W *ᵥ z ⬝ᵥ W *ᵥ z) := fun z => by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      simp
    have e1 : W *ᵥ z ⬝ᵥ W *ᵥ z = z ⬝ᵥ z + z ⬝ᵥ (invDiag σ * Q * invDiag σ) *ᵥ z +
        (r : ℝ)⁻¹ * ∑ α, (z α / σ α) ^ 2 := by
      rw [← dotProduct_mul_self_mulVec hWt, hW2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec,
        dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
      congr 2
      simp only [invDiag, diagonal_mul_diagonal, mulVec_diagonal, dotProduct]
      refine Finset.sum_congr rfl fun α _ => ?_
      field_simp
    have h0 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun α _ => mul_self_nonneg (z α)
    have hJz : 0 ≤ z ⬝ᵥ (invDiag σ * Q * invDiag σ) *ᵥ z := by
      simpa using hJpsd.dotProduct_mulVec_nonneg z
    have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
    rw [e1, mul_add, mul_inv_cancel_left₀ hr'.ne']
    have := mul_nonneg hr'.le (add_nonneg h0 hJz)
    linarith
  -- `F_1 ⪰ W² ⪰ I`, so `Z = F_1⁻¹` exists
  have hρ0 : 0 ≤ ρ := by linarith
  have hF01 : W * W ≤ F 1 := by
    have h := (hF.nonneg_and_le hk.le hρ0 hWt 0).2
    rwa [hF.1] at h
  have hF1 : (F 1).PosDef := by
    have h := PosDef.one.add_posSemidef (Matrix.le_iff.1 (h1W.trans hF01))
    rwa [add_sub_cancel] at h
  have hdet : IsUnit (F 1).det := (Matrix.isUnit_iff_isUnit_det _).1 hF1.isUnit
  set Z := (F 1)⁻¹
  have hFZ : F 1 * Z = 1 := Matrix.mul_nonsing_inv _ hdet
  -- the columns `z_i = Z e_i` and the minimizing coefficients `c_i`
  have hcol : ∀ i : Fin r, (fun α => Z α i) ⬝ᵥ F 1 *ᵥ (fun α => Z α i) = Z i i := fun i => by
    have h : F 1 *ᵥ (fun α => Z α i) = fun α => (1 : Matrix (Fin r) (Fin r) ℝ) α i := by
      ext α
      rw [← hFZ]
      rfl
    rw [h]
    simp [dotProduct, Matrix.one_apply]
  choose c hc using fun i : Fin r => ((hF.2 0).2 (fun α => Z α i)).2
  simp only [zero_add, hF.1, hcol] at hc
  -- the three parts of `z_i^T F_1 z_i`, summed over `i`
  set p : Fin r → ℝ := fun i => W *ᵥ (fun α => Z α i) ⬝ᵥ W *ᵥ (fun α => Z α i)
  set q : Fin r → ℝ := fun i => tensorCost k a (W * W) (c i)
  set e : Fin r → ℝ := fun i => residCost σ a (c i) (fun α => Z α i) with he
  have hZii : ∀ i, Z i i = p i + (q i + ρ * e i) := fun i => hc i
  have hp0 : ∀ i, 0 ≤ p i := fun i =>
    (Finset.sum_nonneg fun α _ => mul_self_nonneg (Z α i)).trans (hq1 _)
  have hq0 : ∀ i, 0 ≤ q i := fun i => tensorCost_nonneg hk.le a hW0 (c i)
  have he0 : ∀ i, 0 ≤ e i := fun i => residCost_nonneg _ _ _ _
  have htrZ : Z.trace = ∑ i, p i + ∑ i, q i + ρ * ∑ i, e i := by
    calc Z.trace = ∑ i, Z i i := rfl
      _ = ∑ i, (p i + (q i + ρ * e i)) := Finset.sum_congr rfl fun i _ => hZii i
      _ = ∑ i, p i + ∑ i, q i + ρ * ∑ i, e i := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
  have hP0 : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => hp0 i
  have hQ0 : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => hq0 i
  have hE0 : 0 ≤ ∑ i, e i := Finset.sum_nonneg fun i _ => he0 i
  have hρE : ∑ i, e i ≤ ρ * ∑ i, e i := le_mul_of_one_le_left hE0 hρ
  have hz0 : 0 ≤ Z.trace := by nlinarith
  have hPz : ∑ i, p i ≤ Z.trace := by nlinarith
  have hQz : ∑ i, q i ≤ Z.trace := by nlinarith
  have hEz : ∑ i, e i ≤ Z.trace := by nlinarith
  -- `‖Z‖_HS² ≤ z` and `‖Z Σ⁻¹‖_HS² ≤ r z`
  have hZ2 : ∑ i, ∑ α, Z α i ^ 2 ≤ Z.trace := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hPz
    have e1 : ∑ α, Z α i ^ 2 = (fun α => Z α i) ⬝ᵥ (fun α => Z α i) := by
      simp only [dotProduct, sq]
    rw [e1]
    exact hq1 _
  have hZσ : ∑ i, ∑ α, (Z α i / σ α) ^ 2 ≤ r * Z.trace := by
    calc ∑ i, ∑ α, (Z α i / σ α) ^ 2 ≤ ∑ i, r * p i :=
          Finset.sum_le_sum fun i _ => hq2 fun α => Z α i
      _ = r * ∑ i, p i := by rw [Finset.mul_sum]
      _ ≤ r * Z.trace := mul_le_mul_of_nonneg_left hPz (Nat.cast_nonneg r)
  -- `σ ≤ 1`
  have hσsq : ∀ α, σ α ^ 2 ≤ 1 := fun α =>
    hσ1 ▸ Finset.single_le_sum (fun k _ => sq_nonneg (σ k)) (Finset.mem_univ α)
  have hσle : ∀ α, σ α ≤ 1 := fun α => by nlinarith [hσsq α, hσ α]
  -- the rows `b_i` of `B` and the residuals `E_{iα} = (z_{iα} - b_{iα}) / σ_α`
  have hG := hgood r c
  set B := coefRows σ w x₀ c
  have hBa : ∀ i α, B i α = ∑ t, c i t * a t α := fun i α => by
    simp [B, coefRows, coefVec, Finset.sum_apply, hda]
  set E : Fin r → Fin r → ℝ := fun i α => (Z α i - B i α) / σ α with hEdef
  have heE : ∀ i, e i = ∑ α, E i α ^ 2 := fun i => by
    simp only [he, hEdef, residCost, hBa]
  have hEs : ∑ i, ∑ α, E i α ^ 2 ≤ Z.trace := by
    exact le_of_eq_of_le (Finset.sum_congr rfl fun i _ => (heE i).symm) hEz
  have hBZ : ∀ i α, B i α = Z α i - σ α * E i α := fun i α => by
    simp only [hEdef]
    rw [mul_div_cancel₀ _ (hσ α).ne']
    ring
  -- `z = tr B + ∑_i σ_i E_ii` and `(∑_i σ_i E_ii)² ≤ z`
  have htrace : Z.trace = B.trace + ∑ i, σ i * E i i := by
    calc Z.trace = ∑ i, Z i i := rfl
      _ = ∑ i, (B i i + σ i * E i i) := Finset.sum_congr rfl fun i _ => by rw [hBZ]; ring
      _ = B.trace + ∑ i, σ i * E i i := by rw [Finset.sum_add_distrib]; rfl
  have hCS : (∑ i, σ i * E i i) ^ 2 ≤ Z.trace := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ σ fun i => E i i
    rw [hσ1, one_mul] at h
    refine h.trans (le_trans (Finset.sum_le_sum fun i _ => ?_) hEs)
    exact Finset.single_le_sum (f := fun α => E i α ^ 2) (fun α _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hnuc : B.trace ≤ nuclearNorm B := trace_le_nuclearNorm B
  -- the three terms of inequality (7)
  have hT1 : (Bᵀ * B).trace ≤ 4 * Z.trace := by
    calc (Bᵀ * B).trace = ∑ i, ∑ α, (Z α i - σ α * E i α) ^ 2 := by
          simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => by
            rw [hBZ, sq]
      _ ≤ ∑ i, ∑ α, (2 * Z α i ^ 2 + 2 * E i α ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ => sq_sub_mul_le (hσsq α)
      _ = 2 * ∑ i, ∑ α, Z α i ^ 2 + 2 * ∑ i, ∑ α, E i α ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 4 * Z.trace := by linarith
  have hT2 : (invDiag σ * (Bᵀ * B)).trace ≤ (2 * Real.sqrt r + 2) * Z.trace := by
    set s := Real.sqrt r with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsr : s⁻¹ * r = s := by rw [inv_mul_eq_div, hs, Real.div_sqrt]
    calc (invDiag σ * (Bᵀ * B)).trace = ∑ i, ∑ α, (σ α)⁻¹ * (Z α i - σ α * E i α) ^ 2 := by
          have e1 : (invDiag σ * (Bᵀ * B)).trace = ∑ α, (σ α)⁻¹ * (Bᵀ * B) α α := by
            simp only [Matrix.trace, diag_apply, invDiag, diagonal_mul]
          rw [e1]
          simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => by
            rw [hBZ, sq]
      _ ≤ ∑ i, ∑ α, (s⁻¹ * (Z α i / σ α) ^ 2 + s * Z α i ^ 2 + 2 * E i α ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ =>
            inv_mul_sq_sub_mul_le (hσ α) (hσle α)
              (Real.sqrt_pos.2 (Nat.cast_pos.2 (Fin.pos α)))
      _ = s⁻¹ * ∑ i, ∑ α, (Z α i / σ α) ^ 2 + s * ∑ i, ∑ α, Z α i ^ 2 +
            2 * ∑ i, ∑ α, E i α ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ s⁻¹ * (r * Z.trace) + s * Z.trace + 2 * Z.trace := by
          have h1 := mul_le_mul_of_nonneg_left hZσ (inv_nonneg.2 hs0)
          have h2 := mul_le_mul_of_nonneg_left hZ2 hs0
          linarith
      _ = (2 * s + 2) * Z.trace := by
          rw [← mul_assoc, hsr]
          ring
  have hT3 : ∑ i, (coefMat σ w x₀ (c i) * (invDiag σ * Q * invDiag σ) *
      coefMat σ w x₀ (c i)).trace ≤ Z.trace / k := by
    rw [le_div_iff₀ hk, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hQz
    have hA : coefMat σ w x₀ (c i) = ∑ t, c i t • vecMulVec (a t) (a t) := by
      simp only [coefMat_def, hda]
    rw [hA, mul_comm]
    exact mul_trace_le_tensorCost hk.le a (c i) hJ0 hJW h1W
  -- `‖B‖_*² ≤ 10^5 K z` by inequality (7), and `z ≤ ‖B‖_* + ∑_i σ_i E_ii`
  set K := 4 * V + 2 * Real.sqrt r + 2 + r / k with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ (r : ℝ) / k := div_nonneg (Nat.cast_nonneg r) hk.le
    have := Real.sqrt_nonneg (r : ℝ)
    linarith
  have hnucK : nuclearNorm B ^ 2 ≤ 10 ^ 5 * K * Z.trace := by
    have h1 := mul_le_mul_of_nonneg_left hT1 hV
    have h3 := mul_le_mul_of_nonneg_left hT3 (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    have h4 : V * (Bᵀ * B).trace + (invDiag σ * (Bᵀ * B)).trace +
        r * ∑ i, (coefMat σ w x₀ (c i) * (invDiag σ * Q * invDiag σ) *
          coefMat σ w x₀ (c i)).trace ≤ K * Z.trace := by
      have e : K * Z.trace = V * (4 * Z.trace) + (2 * Real.sqrt r + 2) * Z.trace +
          r * (Z.trace / k) := by
        rw [hK]
        ring
      linarith
    calc nuclearNorm B ^ 2 ≤ _ := hG
      _ ≤ 10 ^ 5 * (K * Z.trace) := mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ = 10 ^ 5 * K * Z.trace := by ring
  have hzle : Z.trace ≤ nuclearNorm B + ∑ i, σ i * E i i := by linarith
  have hsq : Z.trace * Z.trace ≤
      (nuclearNorm B + ∑ i, σ i * E i i) * (nuclearNorm B + ∑ i, σ i * E i i) :=
    mul_le_mul hzle hzle hz0 (hz0.trans hzle)
  have hfin : Z.trace * Z.trace ≤ (2 * 10 ^ 5 * K + 2) * Z.trace := by
    nlinarith [sq_nonneg (nuclearNorm B - ∑ i, σ i * E i i)]
  rcases hz0.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right (by linarith) hpos

end CommunicationComplexity.CubeRootRank
