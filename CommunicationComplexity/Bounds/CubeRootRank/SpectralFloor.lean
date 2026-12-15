import CommunicationComplexity.Bounds.CubeRootRank.VarianceBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The comparison step of the spectral floor

Part (b) of Song–Zhang's lemma "A regular marginal law on the rows or columns of a sign matrix"
states `‖e(i)‖ ≤ n^{10}`. Its proof first derives the intermediate claim `B ⪰ n^{-16} I` for the
second moment `B = E_λ[z z^*]` of the minimizing pair `(E, λ)`, called the spectral floor here.
The paper argues for the floor by contradiction: if `B` has `h ≥ 1` eigenvalues below `n^{-16}`,
then for `E' = {i : ‖P z_i‖² ≤ n^{-2}}` (`P` the spectral projection onto the small
eigenvectors) and `λ' = λ(· | E')` the objective `KL(· ‖ π) + (V_E(·) + 2Φ(E)) / V` is
strictly smaller at `(E', λ')`. This file proves that strict decrease, as statements about
matrices and finite laws, with no lattices.

## Setting

* `z_i ∈ ℝ^d` (index type `n`) are the normalized vectors of `E`, `lam` a law,
  `B = moment lam z = U diag(β) U^T` with `U` orthogonal. `smallWeight U β η x` is
  `‖P x‖² = ∑_{β_j < η} ⟨u_j, x⟩²`, and `lowSupport U β η s z` is `E'`.
* `z'_i ∈ ℝ^w` (index type `m`) are the normalized vectors of `E'`: `z_i = R z'_i` on `E'` for
  an injective `R`, and `E_τ[z' z'^T] = I` for a law `τ` on `E'`. Then `R R^T = E_τ[z z^T]` is
  the paper's `C`, and `det(R^T R)` is its `det₊(C)`. With the lattice objects of
  `SupportChange.lean`, `R = A^{-1/2} T A'^{1/2}` and `det(R^T R) = det(T^T A⁻¹ T) det A'`;
  this identification is not made here.
* The potentials enter as two reals with
  `Φ - Φ' ≥ 6 l ℓ + w log(d/w) - log det(R^T R)`, the conclusion of `phi_sub_phi_ge`.

## Results

* `det_mul_det_gram_mul_pow_le`: `det X · det(T^T T) · c^(d-w) ≤ det Y` when `T X T^T ≤ Y` and
  `Y ≥ c I`. It replaces the paper's identity
  `det(B' + ε(C + P₀)) = ε^l det(T^*T) det(B₀' + ε A_{E'})` and the projection `P₀`.
* `regPot_condLaw_sub_le`:
  `V_{E'}(λ') - V_E(λ) ≤ h log K + r (q⁻¹ - 1 + d̄ ε/η) - log det(R^T R)`, the paper's
  determinant-ratio bound; `q = λ(E')`.
* `log_det_gram_le`: `log det(R^T R) ≤ w log s + r log(1 + d̄/(s r))`, `r = d - h`. The paper
  counts `(h - l)₊` positive eigenvalues of `C` below `n^{-2}`; here
  `R^T R ≤ s I + W^T W` with `W` of `r` rows, and `det(s I + W^T W) = s^w det(I + s⁻¹ W W^T)`.
  The paper bounds `D = Φ(E) - Φ(E')` below by `(6ℓ - 1) l + (2 log n - 1)(h - l)₊`. Here
  `drop_core` is a statement about `L = log det(R^T R)` alone: it bounds
  `12 l ℓ + w log(d/w) - L` below, with an additive error `s d ≤ 2/N`. Its caller
  `corrected_potential_drop_le` combines it with the hypothesis on `D`, used twice, to bound
  the quantity `2D + L` that enters the corrected objective. No lower bound of this size is
  claimed for `D` itself.
* `klSum_condLaw_le`: `KL(λ(· | E') ‖ π) ≤ (KL(λ ‖ π) - δ log δ) / (1 - δ) - log(1 - δ)`.
* `corrected_potential_drop_le`: with `N ≥ 1000`, `d ≤ N + 1`, `ε = N^{-100}`, `η = N^{-16}`,
  `s = N^{-2}`, `ℓ = log(2N + 2)`: `λ(E') ≥ 1/2` and
  `(V_{E'}(λ') + 2Φ') - (V_E(λ) + 2Φ) ≤ -h log(N)/2`.
* `floor_step_lt`: if moreover `0 < V ≤ N` and `KL(λ ‖ π) ≤ N²`, the objective strictly
  decreases.

## Differences from the paper, and what is not proved

* "`n` sufficiently large" is `N ≥ 1000`; the paper's `V = n/k` enters only through
  `0 < V ≤ N`; the paper's `KL(λ ‖ π) = O(k log 2n)` (Part (a); proved with explicit constants as
  `IsSupportMin.klSum_le` in `PotentialBounds.lean`) enters here only through the hypothesis
  `KL(λ ‖ π) ≤ N²`.
* The contradiction itself needs the minimization over supports. That, the bound
  `‖z_i‖² ≤ d` in normalized coordinates and the identification of `R`, `Φ` with the lattice
  objects are in `SupportMin.lean`, where `B ⪰ n^{-16} I` is proved for a minimizing pair
  (`IsSupportMin.posSemidef_moment_sub`), there under the hypothesis `KL(λ ‖ π) ≤ N²`, which
  `PotentialBounds.lean` removes. The bound `‖e(i)‖ ≤ n^{10}` for evaluation vectors in the
  span of the chosen coordinate functions is in `Evaluation.lean`, and the assembled lemma is
  `exists_isRegularMarginal` in `RegularMarginal.lean` (the positive-part form of Part (d) is
  not formalized).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {ι n m : Type*} [Fintype ι] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### Determinant inequalities -/

omit [Fintype ι] [Fintype m] [DecidableEq m] in
/-- The determinant is monotone on positive semidefinite matrices. -/
theorem det_le_det_of_posSemidef_sub {X Y : Matrix n n ℝ} (hX : X.PosSemidef) (hY : Y.PosDef)
    (h : (Y - X).PosSemidef) : X.det ≤ Y.det := by
  rcases eq_or_ne X.det 0 with h0 | h0
  · rw [h0]; exact hY.det_pos.le
  · have hXd : X.PosDef := hX.posDef_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h0.isUnit)
    have h1 := log_det_sub_log_det_le hY hXd
    have h2 : 0 ≤ (Y⁻¹ * (Y - X)).trace := trace_mul_nonneg_of_posSemidef hY.inv.posSemidef h
    have h3 : (Y⁻¹ * (X - Y)).trace = -(Y⁻¹ * (Y - X)).trace := by
      rw [← neg_sub Y X, Matrix.mul_neg, Matrix.trace_neg]
    have h4 : Real.log X.det ≤ Real.log Y.det := by linarith
    exact (Real.log_le_log_iff hXd.det_pos hY.det_pos).1 h4

omit [Fintype ι] [Fintype m] [DecidableEq m] in
/-- If `Y ≥ c I` with `c > 0` then `u^T Y⁻¹ u ≤ c⁻¹ ‖u‖²`. -/
theorem dotProduct_inv_mulVec_le_of_floor {Y : Matrix n n ℝ} (hY : Y.PosDef) {c : ℝ}
    (hc : 0 < c) (h : (Y - c • (1 : Matrix n n ℝ)).PosSemidef) (u : n → ℝ) :
    u ⬝ᵥ Y⁻¹ *ᵥ u ≤ c⁻¹ * (u ⬝ᵥ u) := by
  obtain ⟨v, hv⟩ : ∃ v, v = Y⁻¹ *ᵥ u := ⟨_, rfl⟩
  have hu : Y *ᵥ v = u := by
    rw [hv, mulVec_mulVec, Matrix.mul_nonsing_inv _ hY.det_pos.ne'.isUnit, one_mulVec]
  have h0 := h.dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, hu, dotProduct_comm v u] at h0
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    simpa [dotProduct, sq] using this
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← hv]
  obtain ⟨q, hq⟩ : ∃ q, q = u ⬝ᵥ v := ⟨_, rfl⟩
  rw [← hq] at h0 hcs ⊢
  have hq0 : 0 ≤ q := by nlinarith
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  rcases hq0.eq_or_lt with hz | hpos
  · rw [← hz, zero_mul]; exact huu
  · have h5 := mul_le_mul_of_nonneg_left (show c * (v ⬝ᵥ v) ≤ q by linarith) huu
    have h6 := mul_le_mul_of_nonneg_right hcs hc.le
    have h7 : q * (q * c) ≤ q * (u ⬝ᵥ u) := by nlinarith
    exact le_of_mul_le_mul_left h7 hpos

omit [Fintype ι] [DecidableEq n] in
/-- A matrix whose Gram matrix is invertible is injective. -/
theorem injective_of_det_gram_ne_zero {T : Matrix n m ℝ} (h : (Tᵀ * T).det ≠ 0) :
    Function.Injective T.mulVec := by
  intro x y hxy
  have h0 : (Tᵀ * T) *ᵥ (x - y) = 0 := by
    rw [← mulVec_mulVec, mulVec_sub, hxy, sub_self, mulVec_zero]
  exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero h h0)

omit [Fintype ι] [DecidableEq n] [DecidableEq m] in
/-- The Gram matrix of an injective matrix is positive definite. -/
theorem posDef_gram {T : Matrix n m ℝ} (hT : Function.Injective T.mulVec) :
    (Tᵀ * T).PosDef := by
  classical
  simpa using (PosDef.one (n := n) (R := ℝ)).conjTranspose_mul_mul_same hT

omit [Fintype ι] [Fintype m] [DecidableEq m] in
/-- For `Y ≥ c I`, `c > 0`, and an injective `T` with `l` fewer columns than rows:
`det(T^T T) c^l ≤ det(T^T Y⁻¹ T) det Y`. For square `T` both sides are `det(T)²`; a missing
column is supplied by a vector `u` orthogonal to the columns. This multiplies `det(T^T T)` by
`‖u‖²` and lowers `l` by one, so the left side changes by the factor `‖u‖² / c`; the right
side is multiplied by at most `u^T Y⁻¹ u ≤ ‖u‖² / c`. -/
theorem det_gram_mul_pow_le {Y : Matrix n n ℝ} (hY : Y.PosDef) {c : ℝ} (hc : 0 < c)
    (hfloor : (Y - c • (1 : Matrix n n ℝ)).PosSemidef) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Matrix n κ ℝ) (hT : Function.Injective T.mulVec) :
    (Tᵀ * T).det * c ^ (Fintype.card n - Fintype.card κ) ≤ (Tᵀ * Y⁻¹ * T).det * Y.det := by
  classical
  have hYinv : Y⁻¹.PosDef := hY.inv
  have hdetY : 0 < Y.det := hY.det_pos
  generalize hk : Fintype.card n - Fintype.card κ = k
  induction k generalizing κ with
  | zero =>
    have hle := card_le_of_mulVec_injective hT
    have hcard : Fintype.card κ = Fintype.card n := by omega
    let e : κ ≃ n := Fintype.equivOfCardEq hcard
    set T' : Matrix n n ℝ := T.submatrix id e.symm with hT'
    have hre : (Tᵀ * Y⁻¹ * T).det = (T'ᵀ * Y⁻¹ * T').det := by
      rw [← det_submatrix_equiv_self e.symm (Tᵀ * Y⁻¹ * T)]
      congr 1
    have hre1 : (Tᵀ * T).det = (T'ᵀ * T').det := by
      rw [← det_submatrix_equiv_self e.symm (Tᵀ * T)]
      congr 1
    rw [hre, hre1, det_mul, det_mul, det_mul, det_transpose, pow_zero, mul_one]
    have hinv : Y⁻¹.det * Y.det = 1 := by
      rw [← det_mul, Matrix.nonsing_inv_mul _ hdetY.ne'.isUnit, det_one]
    have : T'.det * Y⁻¹.det * T'.det * Y.det = T'.det * T'.det * (Y⁻¹.det * Y.det) := by ring
    rw [this, hinv, mul_one]
  | succ k ih =>
    have hP : (Tᵀ * T).PosDef := posDef_gram hT
    have hPY : (Tᵀ * Y⁻¹ * T).PosDef := by
      simpa using hYinv.conjTranspose_mul_mul_same hT
    obtain ⟨u, hu0, huT⟩ : ∃ u : n → ℝ, u ≠ 0 ∧ Tᵀ *ᵥ u = 0 := by
      by_contra hno
      have hinj : Function.Injective Tᵀ.mulVec := by
        intro x y hxy
        by_contra hne
        exact hno ⟨x - y, sub_ne_zero.2 hne, by rw [mulVec_sub, hxy, sub_self]⟩
      have := card_le_of_mulVec_injective hinj
      omega
    have huu : 0 < u ⬝ᵥ u := by
      have h0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      refine lt_of_le_of_ne h0 fun h => hu0 ?_
      exact dotProduct_self_eq_zero.1 h.symm
    have h12 : Tᵀ * replicateCol Unit u = 0 := by
      ext i j
      have := congrFun huT i
      simpa [Matrix.mul_apply, mulVec, dotProduct] using this
    have h21 : (replicateCol Unit u)ᵀ * T = 0 := by
      have := congrArg transpose h12
      rwa [transpose_mul, transpose_transpose, transpose_zero] at this
    have hdetplus : ((fromCols T (replicateCol Unit u))ᵀ * fromCols T (replicateCol Unit u)).det =
        (Tᵀ * T).det * (u ⬝ᵥ u) := by
      rw [transpose_fromCols, fromRows_mul_fromCols, h12, h21, det_fromBlocks_zero₂₁,
        det_unique (n := Unit)]
      congr 1
    have hinj : Function.Injective (fromCols T (replicateCol Unit u)).mulVec :=
      injective_of_det_gram_ne_zero (by rw [hdetplus]; exact (mul_pos hP.det_pos huu).ne')
    have hk' : Fintype.card n - Fintype.card (κ ⊕ Unit) = k := by
      simp only [Fintype.card_sum, Fintype.card_unit]
      omega
    have h1 := ih (fromCols T (replicateCol Unit u)) hinj hk'
    rw [hdetplus] at h1
    have h2 := det_fromCols_gram_le hYinv hT u
    have h3 := dotProduct_inv_mulVec_le_of_floor hY hc hfloor u
    have hG := hPY.det_pos
    have h4 : (Tᵀ * T).det * (u ⬝ᵥ u) * c ^ k ≤
        (Tᵀ * Y⁻¹ * T).det * (c⁻¹ * (u ⬝ᵥ u)) * Y.det :=
      calc (Tᵀ * T).det * (u ⬝ᵥ u) * c ^ k ≤ _ := h1
        _ ≤ (Tᵀ * Y⁻¹ * T).det * (u ⬝ᵥ Y⁻¹ *ᵥ u) * Y.det := by gcongr
        _ ≤ _ := by gcongr
    have h5 : (Tᵀ * T).det * c ^ (k + 1) * (u ⬝ᵥ u) ≤ (Tᵀ * Y⁻¹ * T).det * Y.det * (u ⬝ᵥ u) := by
      have := mul_le_mul_of_nonneg_left h4 hc.le
      have e : c * ((Tᵀ * Y⁻¹ * T).det * (c⁻¹ * (u ⬝ᵥ u)) * Y.det) =
          (Tᵀ * Y⁻¹ * T).det * Y.det * (u ⬝ᵥ u) := by
        field_simp
      rw [e] at this
      rw [pow_succ]
      linarith
    exact le_of_mul_le_mul_right h5 huu

omit [Fintype ι] in
/-- If `T X T^T ≤ Y` for positive definite `X`, `Y` then `det X · det(T^T Y⁻¹ T) ≤ 1`. -/
theorem det_mul_det_gram_le_one {X : Matrix m m ℝ} {Y : Matrix n n ℝ} (hX : X.PosDef)
    (hY : Y.PosDef) (T : Matrix n m ℝ) (h : (Y - T * X * Tᵀ).PosSemidef) :
    X.det * (Tᵀ * Y⁻¹ * T).det ≤ 1 := by
  obtain ⟨P, hPt, hPP, -⟩ := exists_sqrt_of_posDef hX
  obtain ⟨S, hSt, hSS, hSu⟩ := exists_sqrt_of_posDef hY
  obtain ⟨W, hW⟩ : ∃ W : Matrix n m ℝ, W = S⁻¹ * T * P := ⟨_, rfl⟩
  have hSit : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hSt]
  have hYinv : Y⁻¹ = S⁻¹ * S⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  have e1 : S⁻¹ * Y * S⁻¹ = 1 := by
    rw [← hSS, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hSu]
  have e2 : W * Wᵀ = S⁻¹ * (T * X * Tᵀ) * S⁻¹ := by
    rw [hW, transpose_mul, transpose_mul, hSit, hPt, ← hPP]
    simp only [Matrix.mul_assoc]
  have e3 : Wᵀ * W = P * (Tᵀ * Y⁻¹ * T) * P := by
    rw [hW, transpose_mul, transpose_mul, hSit, hPt, hYinv]
    simp only [Matrix.mul_assoc]
  have h1 : ((1 : ℝ) • (1 : Matrix n n ℝ) - (Wᵀ)ᵀ * Wᵀ).PosSemidef := by
    have := h.conjTranspose_mul_mul_same S⁻¹
    rw [conjTranspose_eq_transpose_of_trivial, hSit, Matrix.mul_sub, Matrix.sub_mul, e1, ← e2]
      at this
    rwa [transpose_transpose, one_smul]
  have h2 := posSemidef_smul_one_sub_mul_transpose zero_le_one h1
  rw [transpose_transpose, one_smul] at h2
  have h3 : (Wᵀ * W).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self W
  have h4 := det_le_det_of_posSemidef_sub h3 PosDef.one h2
  rw [det_one, e3, det_mul, det_mul] at h4
  have hdX : X.det = P.det * P.det := by rw [← hPP, det_mul]
  rw [hdX]
  linarith

omit [Fintype ι] in
/-- **Compression of a determinant.** For positive definite `X` (`w × w`) and `Y` (`d × d`) with
`Y ≥ c I`, `c > 0`, and an injective `T` with `T X T^T ≤ Y`:
`det X · det(T^T T) · c^(d - w) ≤ det Y`. -/
theorem det_mul_det_gram_mul_pow_le {X : Matrix m m ℝ} {Y : Matrix n n ℝ} (hX : X.PosDef)
    (hY : Y.PosDef) {c : ℝ} (hc : 0 < c) (hfloor : (Y - c • (1 : Matrix n n ℝ)).PosSemidef)
    (T : Matrix n m ℝ) (hT : Function.Injective T.mulVec) (h : (Y - T * X * Tᵀ).PosSemidef) :
    X.det * (Tᵀ * T).det * c ^ (Fintype.card n - Fintype.card m) ≤ Y.det := by
  have h1 := det_gram_mul_pow_le hY hc hfloor T hT
  have h2 := det_mul_det_gram_le_one hX hY T h
  have hX0 := hX.det_pos
  have hY0 := hY.det_pos
  calc X.det * (Tᵀ * T).det * c ^ (Fintype.card n - Fintype.card m)
      = X.det * ((Tᵀ * T).det * c ^ (Fintype.card n - Fintype.card m)) := by ring
    _ ≤ X.det * ((Tᵀ * Y⁻¹ * T).det * Y.det) := by gcongr
    _ = X.det * (Tᵀ * Y⁻¹ * T).det * Y.det := by ring
    _ ≤ 1 * Y.det := by gcongr
    _ = Y.det := one_mul _

/-! ### Gram matrices -/

omit [Fintype ι] [DecidableEq n] [DecidableEq m] in
theorem dotProduct_transpose_mul_self_mulVec (A : Matrix n m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (Aᵀ * A) *ᵥ x = ∑ j, (A *ᵥ x) j ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

omit [Fintype ι] [DecidableEq n] [DecidableEq m] in
theorem trace_gram (A : Matrix n m ℝ) : (Aᵀ * A).trace = ∑ j, ∑ k, A j k ^ 2 := by
  simp only [trace, diag_apply, mul_apply, transpose_apply, ← sq]
  exact Finset.sum_comm

omit [Fintype ι] in
/-- The inequality between the geometric and the arithmetic mean of the eigenvalues:
`det Z ≤ (tr Z / d)^d` for a positive definite `d × d` matrix. -/
theorem det_le_trace_div_card_pow [Nonempty n] {Z : Matrix n n ℝ} (hZ : Z.PosDef) :
    Z.det ≤ (Z.trace / Fintype.card n) ^ Fintype.card n := by
  have hr : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have ht : 0 < Z.trace := hZ.trace_pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Fintype.card n / Z.trace := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact div_pos hr ht
  have hP : (a • Z).PosDef := hZ.smul ha0
  have h := log_det_le_trace_sub hP
  have e : a * Z.trace = Fintype.card n := by rw [ha]; field_simp
  rw [det_smul, trace_smul, smul_eq_mul, Real.log_mul (pow_pos ha0 _).ne' hZ.det_pos.ne',
    Real.log_pow, e, sub_self] at h
  have hinv : Z.trace / Fintype.card n = a⁻¹ := by rw [ha, inv_div]
  have hpos : 0 < (Z.trace / Fintype.card n) ^ Fintype.card n := pow_pos (div_pos ht hr) _
  rw [← Real.log_le_log_iff hZ.det_pos hpos, Real.log_pow, hinv, Real.log_inv]
  linarith

omit [Fintype ι] [DecidableEq n] in
/-- **A Gram determinant with a small part.** Split the rows of `Q` into the rows `j` with
`small j` and the other `r` rows. If the squared entries of the small rows sum to at most `s`
and `tr(Q^T Q) ≤ D`, then `det(Q^T Q) ≤ s^w (1 + D / (s r))^r`, `w` the number of columns:
`Q^T Q ≤ s I + W^T W` for the matrix `W` of the other rows,
`det(s I + W^T W) = s^w det(I + s⁻¹ W W^T)`, and the last determinant is at most the `r`-th
power of the mean of its eigenvalues. For `r = 0` the bound reads `det(Q^T Q) ≤ s^w`. -/
theorem det_gram_le_of_small_part (Q : Matrix n m ℝ) (small : n → Prop) [DecidablePred small]
    {s D : ℝ} (hs : 0 < s) (hsmall : ∑ j : {j // small j}, ∑ k, Q j k ^ 2 ≤ s)
    (htr : (Qᵀ * Q).trace ≤ D) :
    (Qᵀ * Q).det ≤ s ^ Fintype.card m *
      (1 + D / (s * Fintype.card {j // ¬ small j})) ^ Fintype.card {j // ¬ small j} := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Matrix {j // ¬ small j} m ℝ, W = Q.submatrix Subtype.val id := ⟨_, rfl⟩
  have hWapp : ∀ j k, W j k = Q j k := fun j k => by rw [hW]; rfl
  have hsplit : ∀ f : n → ℝ, (∑ j : {j // small j}, f j) + ∑ j : {j // ¬ small j}, f j =
      ∑ j, f j := fun f => Fintype.sum_subtype_add_sum_subtype small f
  -- `Q^T Q ≤ s I + W^T W`
  have hYpd : (s • (1 : Matrix m m ℝ) + Wᵀ * W).PosDef := by
    have h1 : (s • (1 : Matrix m m ℝ)).PosDef := PosDef.one.smul hs
    have h2 : (Wᵀ * W).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self W
    exact h1.add_posSemidef h2
  have hQpsd : (Qᵀ * Q).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self Q
  have hsub : (s • (1 : Matrix m m ℝ) + Wᵀ * W - Qᵀ * Q).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
        transpose_add, transpose_smul, transpose_one, transpose_mul, transpose_transpose,
        transpose_mul, transpose_transpose]
    · rw [star_trivial, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, smul_mulVec,
        one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mul_self_mulVec, dotProduct_transpose_mul_self_mulVec,
        ← hsplit fun j => (Q *ᵥ x) j ^ 2]
      have hWx : ∑ j : {j // ¬ small j}, (W *ᵥ x) j ^ 2 =
          ∑ j : {j // ¬ small j}, (Q *ᵥ x) j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mulVec, dotProduct, hWapp]
      have hcs : ∑ j : {j // small j}, (Q *ᵥ x) j ^ 2 ≤ s * (x ⬝ᵥ x) := by
        have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        calc ∑ j : {j // small j}, (Q *ᵥ x) j ^ 2
            ≤ ∑ j : {j // small j}, (∑ k, Q j k ^ 2) * (x ⬝ᵥ x) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Q j k) x
              simpa [mulVec, dotProduct, sq] using this
          _ = (∑ j : {j // small j}, ∑ k, Q j k ^ 2) * (x ⬝ᵥ x) := by rw [Finset.sum_mul]
          _ ≤ s * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hsmall hxx
      rw [hWx]
      linarith
  have h1 := det_le_det_of_posSemidef_sub hQpsd hYpd hsub
  -- `det(s I + W^T W) = s^w det(I + s⁻¹ W W^T)`
  have hdet : (s • (1 : Matrix m m ℝ) + Wᵀ * W).det =
      s ^ Fintype.card m * (1 + W * (s⁻¹ • Wᵀ)).det := by
    have e : s • (1 : Matrix m m ℝ) + Wᵀ * W = s • (1 + (s⁻¹ • Wᵀ) * W) := by
      rw [smul_add, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [e, det_smul, det_one_add_mul_comm]
  rw [hdet] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (pow_pos hs _).le)
  -- the `r × r` determinant
  rcases isEmpty_or_nonempty {j // ¬ small j} with hemp | hne
  · rw [det_isEmpty, Fintype.card_eq_zero, pow_zero]
  · have hZ : (1 + W * (s⁻¹ • Wᵀ)).PosDef := by
      have h2 : (W * (s⁻¹ • Wᵀ)).PosSemidef := by
        rw [Matrix.mul_smul]
        have h3 : (W * Wᵀ).PosSemidef := by
          simpa using Matrix.posSemidef_self_mul_conjTranspose W
        exact h3.smul (inv_pos.2 hs).le
      exact PosDef.one.add_posSemidef h2
    have h3 := det_le_trace_div_card_pow hZ
    have hr : (0 : ℝ) < Fintype.card {j // ¬ small j} := by exact_mod_cast Fintype.card_pos
    have htrW : (W * Wᵀ).trace ≤ D := by
      rw [Matrix.trace_mul_comm, trace_gram]
      have h4 : ∑ j : {j // ¬ small j}, ∑ k, W j k ^ 2 =
          ∑ j : {j // ¬ small j}, ∑ k, Q j k ^ 2 := by
        simp only [hWapp]
      have h5 := hsplit fun j => ∑ k, Q j k ^ 2
      have h6 : 0 ≤ ∑ j : {j // small j}, ∑ k, Q j k ^ 2 :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
      rw [trace_gram] at htr
      rw [h4]
      linarith
    have htrZ : (1 + W * (s⁻¹ • Wᵀ)).trace / Fintype.card {j // ¬ small j} ≤
        1 + D / (s * Fintype.card {j // ¬ small j}) := by
      rw [trace_add, trace_one, Matrix.mul_smul, trace_smul, smul_eq_mul, add_div,
        div_self hr.ne']
      have : s⁻¹ * (W * Wᵀ).trace / Fintype.card {j // ¬ small j} =
          (W * Wᵀ).trace / (s * Fintype.card {j // ¬ small j}) := by
        field_simp
      rw [this]
      gcongr
    have hpos : (0 : ℝ) ≤ (1 + W * (s⁻¹ • Wᵀ)).trace / (Fintype.card {j // ¬ small j} : ℝ) :=
      div_nonneg hZ.trace_pos.le hr.le
    exact h3.trans (pow_le_pow_left₀ hpos htrZ _)

/-! ### The determinant ratio in an eigenbasis -/

omit [Fintype ι] [Fintype m] [DecidableEq m] in
/-- `det(a B + b I) = ∏ (a β_j + b)` for `B = U diag(β) U^T` with `U` orthogonal. -/
theorem det_smul_add_smul_of_diag {B U : Matrix n n ℝ} {β : n → ℝ} (hU : U * Uᵀ = 1)
    (hB : B = U * diagonal β * Uᵀ) (a b : ℝ) :
    (a • B + b • (1 : Matrix n n ℝ)).det = ∏ j, (a * β j + b) := by
  have hd : diagonal (fun j => a * β j + b) = a • diagonal β + b • (1 : Matrix n n ℝ) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have e : a • B + b • (1 : Matrix n n ℝ) = U * diagonal (fun j => a * β j + b) * Uᵀ := by
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hB,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  have hdet : U.det * Uᵀ.det = 1 := by rw [← det_mul, hU, det_one]
  rw [e, det_mul, det_mul, det_diagonal, mul_right_comm, hdet, one_mul]

omit [Fintype ι] [Fintype m] [DecidableEq m] in
/-- **The determinant ratio.** Let `B = U diag(β) U^T` with `β ≥ 0`, and let `h` eigenvalues be
below `η` and `r` at least `η`. If `a ≤ K` and `b ≤ K ε` then
`log det(a B + b I) - log det(B + ε I) ≤ h log K + r (a - 1 + b / η)`. -/
theorem log_det_ratio_le {B U : Matrix n n ℝ} {β : n → ℝ} (hU : U * Uᵀ = 1)
    (hB : B = U * diagonal β * Uᵀ) (hβ : ∀ j, 0 ≤ β j) {a b ε η K : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hε : 0 < ε) (hη : 0 < η) (haK : a ≤ K) (hbK : b ≤ K * ε) :
    Real.log (a • B + b • (1 : Matrix n n ℝ)).det - Real.log (B + ε • (1 : Matrix n n ℝ)).det ≤
      Fintype.card {j // β j < η} * Real.log K +
        Fintype.card {j // ¬ β j < η} * (a - 1 + b / η) := by
  have hK : 0 < K := ha.trans_le haK
  have h1 := det_smul_add_smul_of_diag hU hB a b
  have h2 := det_smul_add_smul_of_diag hU hB 1 ε
  rw [one_smul] at h2
  have hnum : ∀ j, 0 < a * β j + b := fun j => by have := mul_nonneg ha.le (hβ j); linarith
  have hden : ∀ j, 0 < 1 * β j + ε := fun j => by have := hβ j; linarith
  rw [h1, h2, Real.log_prod (fun j _ => (hnum j).ne'), Real.log_prod (fun j _ => (hden j).ne'),
    ← Finset.sum_sub_distrib,
    ← Fintype.sum_subtype_add_sum_subtype (fun j => β j < η)
      (fun j => Real.log (a * β j + b) - Real.log (1 * β j + ε))]
  refine add_le_add ?_ ?_
  · calc ∑ j : {j // β j < η}, (Real.log (a * β j + b) - Real.log (1 * β j + ε))
        ≤ ∑ _j : {j // β j < η}, Real.log K := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h3 : a * β j + b ≤ K * (1 * β j + ε) := by
            have := mul_le_mul_of_nonneg_right haK (hβ j)
            linarith
          have h4 := Real.log_le_log (hnum j) h3
          rw [Real.log_mul hK.ne' (hden j).ne'] at h4
          linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · calc ∑ j : {j // ¬ β j < η}, (Real.log (a * β j + b) - Real.log (1 * β j + ε))
        ≤ ∑ _j : {j // ¬ β j < η}, (a - 1 + b / η) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : η ≤ β j := not_lt.1 j.2
          have h3 : a * β j + b ≤ (a + b / η) * (1 * β j + ε) := by
            have e1 : b ≤ b / η * β j := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hη]
              exact mul_le_mul_of_nonneg_left hj hb.le
            have e2 : 0 ≤ a * ε + b / η * ε := by positivity
            nlinarith
          have h4 : (a * β j + b) / (1 * β j + ε) ≤ a + b / η := by
            rw [div_le_iff₀ (hden j)]; exact h3
          have h5 := Real.log_le_sub_one_of_pos (div_pos (hnum j) (hden j))
          rw [Real.log_div (hnum j).ne' (hden j).ne'] at h5
          linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Conditioning a law on a subset -/

open Classical in
/-- The law `lam` conditioned on the set `E`: `lam_i / lam(E)` on `E` and `0` elsewhere. -/
noncomputable def condLaw (lam : ι → ℝ) (E : Finset ι) : ι → ℝ :=
  fun i => if i ∈ E then lam i / ∑ j ∈ E, lam j else 0

omit [Fintype ι] in
theorem condLaw_of_mem (lam : ι → ℝ) {E : Finset ι} {i : ι} (hi : i ∈ E) :
    condLaw lam E i = lam i / ∑ j ∈ E, lam j := by
  simp [condLaw, hi]

omit [Fintype ι] in
theorem condLaw_of_notMem (lam : ι → ℝ) {E : Finset ι} {i : ι} (hi : i ∉ E) :
    condLaw lam E i = 0 := by
  simp [condLaw, hi]

theorem isLaw_condLaw {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {E : Finset ι}
    (hq : 0 < ∑ j ∈ E, lam j) : IsLaw (condLaw lam E) := by
  classical
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i ∈ E
    · rw [condLaw_of_mem lam hi]; exact div_nonneg (hlam i) hq.le
    · rw [condLaw_of_notMem lam hi]
  · rw [← Finset.sum_add_sum_compl E]
    have h1 : ∑ i ∈ Eᶜ, condLaw lam E i = 0 :=
      Finset.sum_eq_zero fun i hi => condLaw_of_notMem lam (Finset.mem_compl.1 hi)
    have h2 : ∑ i ∈ E, condLaw lam E i = ∑ i ∈ E, lam i / ∑ j ∈ E, lam j :=
      Finset.sum_congr rfl fun i hi => condLaw_of_mem lam hi
    rw [h1, h2, ← Finset.sum_div, div_self hq.ne', add_zero]

/-- `δ log δ ≤ ∑_{i ∈ S} lam_i log(lam_i / π_i)` for `δ = lam(S)` and a sub-probability `π`
(the removed atoms, grouped). -/
theorem mul_log_le_sum_mul_log_div {π lam : ι → ℝ} (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i ≤ 1)
    (hlam : ∀ i, 0 ≤ lam i) (S : Finset ι) :
    (∑ i ∈ S, lam i) * Real.log (∑ i ∈ S, lam i) ≤ ∑ i ∈ S, lam i * Real.log (lam i / π i) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∑ i ∈ S, lam i := ⟨_, rfl⟩
  rw [← hδ]
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact Finset.sum_nonneg fun i _ => hlam i
  have hterm : ∀ i ∈ S, lam i * Real.log δ - lam i * Real.log (lam i / π i) ≤
      δ * π i - lam i := by
    intro i hi
    rcases (hlam i).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul, sub_zero, sub_zero]
      exact mul_nonneg hδ0 (hπ i).le
    · have hle : lam i ≤ δ := by
        rw [hδ]; exact Finset.single_le_sum (fun j _ => hlam j) hi
      have hδpos : 0 < δ := hpos.trans_le hle
      have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hδpos (hπ i)) hpos)
      have h2 : Real.log (δ * π i / lam i) = Real.log δ - Real.log (lam i / π i) := by
        rw [Real.log_div (mul_pos hδpos (hπ i)).ne' hpos.ne', Real.log_mul hδpos.ne' (hπ i).ne',
          Real.log_div hpos.ne' (hπ i).ne']
        ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 hpos.le
      have h4 : lam i * (δ * π i / lam i - 1) = δ * π i - lam i := by field_simp
      rw [h4] at h3
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← hδ] at hsum
  have hπS : ∑ i ∈ S, π i ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun i => (hπ i).le).trans hπ1
  have := mul_le_mul_of_nonneg_left hπS hδ0
  linarith

/-- **Conditioning and relative entropy.** With `q = lam(E) > 0`:
`KL(lam(· | E) ‖ π) ≤ (KL(lam ‖ π) - (1 - q) log(1 - q)) / q - log q`. -/
theorem klSum_condLaw_le {π lam : ι → ℝ} (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i ≤ 1)
    (hlam : IsLaw lam) (E : Finset ι) (hq : 0 < ∑ j ∈ E, lam j) :
    klSum (condLaw lam E) π ≤
      (klSum lam π - (1 - ∑ j ∈ E, lam j) * Real.log (1 - ∑ j ∈ E, lam j)) / (∑ j ∈ E, lam j) -
        Real.log (∑ j ∈ E, lam j) := by
  classical
  obtain ⟨q, hqdef⟩ : ∃ q, q = ∑ j ∈ E, lam j := ⟨_, rfl⟩
  rw [← hqdef] at hq ⊢
  have hcompl : ∑ i ∈ Eᶜ, lam i = 1 - q := by
    have := Finset.sum_add_sum_compl E lam
    rw [hlam.2, ← hqdef] at this
    linarith
  -- the conditioned law
  have h1 : klSum (condLaw lam E) π =
      (∑ i ∈ E, lam i * Real.log (lam i / π i)) / q - Real.log q := by
    rw [klSum_def, ← Finset.sum_add_sum_compl E]
    have hz : ∑ i ∈ Eᶜ, condLaw lam E i * Real.log (condLaw lam E i / π i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [condLaw_of_notMem lam (Finset.mem_compl.1 hi), zero_mul]
    have he : ∑ i ∈ E, condLaw lam E i * Real.log (condLaw lam E i / π i) =
        ∑ i ∈ E, (lam i * Real.log (lam i / π i) / q - lam i / q * Real.log q) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [condLaw_of_mem lam hi, ← hqdef]
      rcases (hlam.1 i).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have : lam i / q / π i = lam i / π i / q := by ring
        rw [this, Real.log_div (div_pos hpos (hπ i)).ne' hq.ne']
        ring
    rw [hz, he, add_zero, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      ← Finset.sum_div, ← hqdef, div_self hq.ne', one_mul]
  -- the removed atoms
  have h2 := mul_log_le_sum_mul_log_div hπ hπ1 hlam.1 Eᶜ
  rw [hcompl] at h2
  have h3 : ∑ i ∈ E, lam i * Real.log (lam i / π i) ≤
      klSum lam π - (1 - q) * Real.log (1 - q) := by
    have := Finset.sum_add_sum_compl E fun i => lam i * Real.log (lam i / π i)
    rw [← klSum_def] at this
    linarith
  rw [h1]
  have := div_le_div_of_nonneg_right h3 hq.le
  linarith

open Classical in
/-- Markov's inequality: the `lam`-mass of `{p > s}` is at most `E_lam[p] / s`. -/
theorem sum_compl_filter_le {lam p : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hp : ∀ i, 0 ≤ p i)
    {s t : ℝ} (hs : 0 < s) (h : ∑ i, lam i * p i ≤ t) :
    ∑ i ∈ (Finset.univ.filter fun i => p i ≤ s)ᶜ, lam i ≤ t / s := by
  rw [le_div_iff₀ hs, Finset.sum_mul]
  refine le_trans ?_ h
  calc ∑ i ∈ (Finset.univ.filter fun i => p i ≤ s)ᶜ, lam i * s
      ≤ ∑ i ∈ (Finset.univ.filter fun i => p i ≤ s)ᶜ, lam i * p i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have : s < p i := by simpa using hi
        exact mul_le_mul_of_nonneg_left this.le (hlam i)
    _ ≤ ∑ i, lam i * p i :=
        Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hlam i) (hp i)

/-! ### Second moments in an eigenbasis -/

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
theorem mul_moment_mul_transpose (R : Matrix n m ℝ) (τ : ι → ℝ) (v : ι → m → ℝ) :
    R * moment τ v * Rᵀ = moment τ fun i => R *ᵥ v i := by
  rw [moment_def, moment_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

omit [Fintype n] [DecidableEq n] in
theorem moment_congr {τ : ι → ℝ} {v v' : ι → n → ℝ} (h : ∀ i, τ i ≠ 0 → v i = v' i) :
    moment τ v = moment τ v' := by
  rw [moment_def, moment_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h0 : τ i = 0
  · rw [h0, zero_smul, zero_smul]
  · rw [h i h0]

omit [Fintype n] [DecidableEq n] in
theorem moment_apply_self (τ : ι → ℝ) (v : ι → n → ℝ) (j : n) :
    moment τ v j j = ∑ i, τ i * v i j ^ 2 := by
  simp [moment_def, Matrix.sum_apply, vecMulVec_apply, sq]

/-- The weight of `x` on the eigenvectors (columns of `U`) with eigenvalue below `η`:
`∑_{β_j < η} ⟨u_j, x⟩²`, the paper's `‖P x‖²`. -/
noncomputable def smallWeight (U : Matrix n n ℝ) (β : n → ℝ) (η : ℝ) (x : n → ℝ) : ℝ :=
  ∑ j : {j // β j < η}, (Uᵀ *ᵥ x) j ^ 2

omit [Fintype ι] [DecidableEq n] in
theorem smallWeight_nonneg (U : Matrix n n ℝ) (β : n → ℝ) (η : ℝ) (x : n → ℝ) :
    0 ≤ smallWeight U β η x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype ι] in
/-- `‖P x‖² ≤ ‖x‖²` for an orthogonal `U`. -/
theorem smallWeight_le_dotProduct {U : Matrix n n ℝ} (hU : U * Uᵀ = 1) (β : n → ℝ) (η : ℝ)
    (x : n → ℝ) : smallWeight U β η x ≤ x ⬝ᵥ x := by
  have h1 := dotProduct_transpose_mul_self_mulVec Uᵀ x
  rw [transpose_transpose, hU, one_mulVec] at h1
  have h2 := Fintype.sum_subtype_add_sum_subtype (fun j => β j < η) fun j => (Uᵀ *ᵥ x) j ^ 2
  have h3 : 0 ≤ ∑ j : {j // ¬ β j < η}, (Uᵀ *ᵥ x) j ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h1, ← h2]
  exact le_add_of_nonneg_right h3

omit [DecidableEq n] in
/-- `E_τ[‖P v‖²] = ∑_{β_j < η} (U^T E_τ[v v^T] U)_{jj}`. -/
theorem sum_mul_smallWeight (U : Matrix n n ℝ) (β : n → ℝ) (η : ℝ) (τ : ι → ℝ)
    (v : ι → n → ℝ) :
    ∑ i, τ i * smallWeight U β η (v i) = ∑ j : {j // β j < η}, (Uᵀ * moment τ v * U) j j := by
  have h := mul_moment_mul_transpose Uᵀ τ v
  rw [transpose_transpose] at h
  simp only [h, moment_apply_self, smallWeight, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype ι] in
theorem transpose_mul_mul_eq_diagonal {B U : Matrix n n ℝ} {β : n → ℝ} (hU : Uᵀ * U = 1)
    (hB : B = U * diagonal β * Uᵀ) : Uᵀ * B * U = diagonal β := by
  have : Uᵀ * (U * diagonal β * Uᵀ) * U = Uᵀ * U * diagonal β * (Uᵀ * U) := by
    simp only [Matrix.mul_assoc]
  rw [hB, this, hU, Matrix.one_mul, Matrix.mul_one]

/-- The eigenvalues of a second moment with nonnegative weights are nonnegative. -/
theorem eigenvalue_nonneg_of_moment {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {z : ι → n → ℝ}
    {U : Matrix n n ℝ} {β : n → ℝ} (hU : Uᵀ * U = 1) (hB : moment lam z = U * diagonal β * Uᵀ)
    (j : n) : 0 ≤ β j := by
  have h1 := transpose_mul_mul_eq_diagonal hU hB
  have h2 := mul_moment_mul_transpose Uᵀ lam z
  rw [transpose_transpose, h1] at h2
  have h3 := congrFun (congrFun h2 j) j
  rw [diagonal_apply_eq, moment_apply_self] at h3
  rw [h3]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (sq_nonneg _)

/-- `E_lam[‖P z‖²]` is the sum of the eigenvalues below `η`. -/
theorem sum_mul_smallWeight_eq {lam : ι → ℝ} {z : ι → n → ℝ} {U : Matrix n n ℝ} {β : n → ℝ}
    (hU : Uᵀ * U = 1) (hB : moment lam z = U * diagonal β * Uᵀ) (η : ℝ) :
    ∑ i, lam i * smallWeight U β η (z i) = ∑ j : {j // β j < η}, β j := by
  rw [sum_mul_smallWeight, transpose_mul_mul_eq_diagonal hU hB]
  simp

/-! ### The subsupport in its own coordinates

From here on `E` is a set of indices, `z'_i ∈ ℝ^w` are coordinates of the vectors indexed by
`E` with `z_i = R z'_i` on `E`, and `τ` is a law on `E` with `E_τ[z' z'^T] = I`. Then
`R R^T = E_τ[z z^T]`, the paper's matrix `C`, and `det(R^T R)` is its `det₊(C)`. -/

omit [Fintype n] [DecidableEq n] in
theorem mul_transpose_eq_moment {τ : ι → ℝ} {E : Finset ι} (hτE : ∀ i, i ∉ E → τ i = 0)
    {z : ι → n → ℝ} {z' : ι → m → ℝ} {R : Matrix n m ℝ} (hz : ∀ i ∈ E, z i = R *ᵥ z' i)
    (hτ1 : moment τ z' = 1) : R * Rᵀ = moment τ z := by
  have h := mul_moment_mul_transpose R τ z'
  rw [hτ1, Matrix.mul_one] at h
  rw [h]
  refine moment_congr fun i hi => ?_
  by_cases hE : i ∈ E
  · exact (hz i hE).symm
  · exact absurd (hτE i hE) hi

omit [DecidableEq n] in
/-- `tr(R^T R) = E_τ[‖z‖²] ≤ d̄`. -/
theorem trace_transpose_mul_self_le {τ : ι → ℝ} (hτ : IsLaw τ) {E : Finset ι}
    (hτE : ∀ i, i ∉ E → τ i = 0) {z : ι → n → ℝ} {z' : ι → m → ℝ} {R : Matrix n m ℝ}
    (hz : ∀ i ∈ E, z i = R *ᵥ z' i) (hτ1 : moment τ z' = 1) {dbar : ℝ}
    (hnorm : ∀ i ∈ E, z i ⬝ᵥ z i ≤ dbar) : (Rᵀ * R).trace ≤ dbar := by
  classical
  rw [Matrix.trace_mul_comm, mul_transpose_eq_moment hτE hz hτ1]
  have h := trace_mul_moment (1 : Matrix n n ℝ) τ z
  rw [Matrix.one_mul] at h
  rw [h]
  calc ∑ i, τ i * (z i ⬝ᵥ (1 : Matrix n n ℝ) *ᵥ z i) ≤ ∑ i, τ i * dbar := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hE : i ∈ E
        · rw [one_mulVec]; exact mul_le_mul_of_nonneg_left (hnorm i hE) (hτ.1 i)
        · rw [hτE i hE, zero_mul, zero_mul]
    _ = dbar := by rw [← Finset.sum_mul, hτ.2, one_mul]

omit [DecidableEq n] in
/-- `log det(R^T R) ≤ w log(d̄ / w)`: the inequality between the geometric and the arithmetic
mean, with `tr(R^T R) ≤ d̄`. -/
theorem log_det_gram_le_card_mul_log {τ : ι → ℝ} (hτ : IsLaw τ) {E : Finset ι}
    (hτE : ∀ i, i ∉ E → τ i = 0) {z : ι → n → ℝ} {z' : ι → m → ℝ} {R : Matrix n m ℝ}
    (hR : Function.Injective R.mulVec) (hz : ∀ i ∈ E, z i = R *ᵥ z' i) (hτ1 : moment τ z' = 1)
    {dbar : ℝ} (hnorm : ∀ i ∈ E, z i ⬝ᵥ z i ≤ dbar) :
    Real.log (Rᵀ * R).det ≤ Fintype.card m * Real.log (dbar / Fintype.card m) := by
  rcases isEmpty_or_nonempty m with hemp | hne
  · rw [det_isEmpty, Real.log_one, Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
  · have hP := posDef_gram hR
    have h1 := det_le_trace_div_card_pow hP
    have h2 := trace_transpose_mul_self_le hτ hτE hz hτ1 hnorm
    have hw : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
    have htr : 0 < (Rᵀ * R).trace / Fintype.card m := div_pos hP.trace_pos hw
    have h3 := Real.log_le_log hP.det_pos h1
    rw [Real.log_pow] at h3
    have h4 : Real.log ((Rᵀ * R).trace / Fintype.card m) ≤ Real.log (dbar / Fintype.card m) :=
      Real.log_le_log htr (div_le_div_of_nonneg_right h2 hw.le)
    exact h3.trans (mul_le_mul_of_nonneg_left h4 hw.le)

/-- **The Gram determinant of the subsupport.** If every `z_i`, `i ∈ E`, has weight at most `s`
on the eigenvectors `u_j` with `β_j < η`, and `r` eigenvalues are at least `η`, then
`log det(R^T R) ≤ w log s + r log(1 + d̄ / (s r))`. This replaces the paper's count of the
positive eigenvalues of `C` that are at most `n^{-2}`. -/
theorem log_det_gram_le {τ : ι → ℝ} (hτ : IsLaw τ) {E : Finset ι}
    (hτE : ∀ i, i ∉ E → τ i = 0) {z : ι → n → ℝ} {z' : ι → m → ℝ} {R : Matrix n m ℝ}
    (hR : Function.Injective R.mulVec) (hz : ∀ i ∈ E, z i = R *ᵥ z' i) (hτ1 : moment τ z' = 1)
    {dbar : ℝ} (hd0 : 0 ≤ dbar) (hnorm : ∀ i ∈ E, z i ⬝ᵥ z i ≤ dbar) {U : Matrix n n ℝ}
    (hU2 : U * Uᵀ = 1) (β : n → ℝ) (η : ℝ) {s : ℝ} (hs : 0 < s)
    (hE : ∀ i ∈ E, smallWeight U β η (z i) ≤ s) :
    Real.log (Rᵀ * R).det ≤ Fintype.card m * Real.log s +
      Fintype.card {j // ¬ β j < η} *
        Real.log (1 + dbar / (s * Fintype.card {j // ¬ β j < η})) := by
  classical
  have hQ : (Uᵀ * R)ᵀ * (Uᵀ * R) = Rᵀ * R := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2,
      Matrix.one_mul]
  have htr : ((Uᵀ * R)ᵀ * (Uᵀ * R)).trace ≤ dbar := by
    rw [hQ]; exact trace_transpose_mul_self_le hτ hτE hz hτ1 hnorm
  have hsm : ∑ j : {j // β j < η}, ∑ k, (Uᵀ * R) j k ^ 2 ≤ s := by
    have h1 : ∀ j : n, ∑ k, (Uᵀ * R) j k ^ 2 = (Uᵀ * moment τ z * U) j j := by
      intro j
      rw [← mul_transpose_eq_moment hτE hz hτ1]
      have : Uᵀ * (R * Rᵀ) * U = (Uᵀ * R) * (Uᵀ * R)ᵀ := by
        rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
      rw [this, mul_apply]
      simp [sq]
    simp only [h1]
    rw [← sum_mul_smallWeight]
    calc ∑ i, τ i * smallWeight U β η (z i) ≤ ∑ i, τ i * s := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : i ∈ E
          · exact mul_le_mul_of_nonneg_left (hE i hi) (hτ.1 i)
          · rw [hτE i hi, zero_mul, zero_mul]
      _ = s := by rw [← Finset.sum_mul, hτ.2, one_mul]
  have h := det_gram_le_of_small_part (Uᵀ * R) (fun j => β j < η) hs hsm htr
  rw [hQ] at h
  have hG := (posDef_gram hR).det_pos
  have h2 := Real.log_le_log hG h
  have hpos : 0 < 1 + dbar / (s * Fintype.card {j // ¬ β j < η}) := by positivity
  rwa [Real.log_mul (pow_pos hs _).ne' (pow_pos hpos _).ne', Real.log_pow, Real.log_pow] at h2

/-- **The change of the regularized potential.** Let `lam' = lam(· | E)`, `q = lam(E) > 0`,
`B = E_lam[z z^T] = U diag(β) U^T` with `h` eigenvalues below `η` and `r` at least `η`,
`‖z_i‖² ≤ d̄` on `E`, `q⁻¹ ≤ K` and `d̄ ≤ K`. Then
`V_{E'}(lam') - V_E(lam) ≤ h log K + r (q⁻¹ - 1 + d̄ ε / η) - log det(R^T R)`.
The paper's coordinate-change identity and determinant-ratio bound: with
`X' = E_{lam'}[z' z'^T] + ε I` one has `R X' R^T = E_{lam'}[z z^T] + ε C ≤ q⁻¹ B + d̄ ε I`, so
`det X' · det(R^T R) · ε^(d - w) ≤ det(q⁻¹ B + d̄ ε I)` by `det_mul_det_gram_mul_pow_le`. -/
theorem regPot_condLaw_sub_le {lam τ : ι → ℝ} (hlam : IsLaw lam) (hτ : IsLaw τ) {E : Finset ι}
    (hq : 0 < ∑ j ∈ E, lam j) (hτE : ∀ i, i ∉ E → τ i = 0) {z : ι → n → ℝ} {z' : ι → m → ℝ}
    {R : Matrix n m ℝ} (hR : Function.Injective R.mulVec) (hz : ∀ i ∈ E, z i = R *ᵥ z' i)
    (hτ1 : moment τ z' = 1) {dbar : ℝ} (hd1 : 1 ≤ dbar) (hnorm : ∀ i ∈ E, z i ⬝ᵥ z i ≤ dbar)
    {U : Matrix n n ℝ} {β : n → ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hB : moment lam z = U * diagonal β * Uᵀ) {ε η K : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hqK : (∑ j ∈ E, lam j)⁻¹ ≤ K) (hdK : dbar ≤ K) :
    regPot ε z' (condLaw lam E) - regPot ε z lam ≤
      Fintype.card {j // β j < η} * Real.log K +
        Fintype.card {j // ¬ β j < η} * ((∑ j ∈ E, lam j)⁻¹ - 1 + dbar * ε / η) -
        Real.log (Rᵀ * R).det := by
  classical
  have hlam' : IsLaw (condLaw lam E) := isLaw_condLaw hlam.1 hq
  obtain ⟨q, hqdef⟩ : ∃ q, q = ∑ j ∈ E, lam j := ⟨_, rfl⟩
  rw [← hqdef] at hq hqK ⊢
  have ha : 0 < q⁻¹ := inv_pos.2 hq
  have hd0 : 0 < dbar := lt_of_lt_of_le one_pos hd1
  have hX : (regMoment ε (condLaw lam E) z').PosDef := posDef_regMoment hε hlam'.1 z'
  have hBpsd : (moment lam z).PosSemidef := posSemidef_moment hlam.1 z
  obtain ⟨Y, hYdef⟩ : ∃ Y : Matrix n n ℝ, Y = q⁻¹ • moment lam z + (dbar * ε) • 1 := ⟨_, rfl⟩
  have hY : Y.PosDef := by
    rw [hYdef, add_comm]
    exact (PosDef.one.smul (mul_pos hd0 hε)).add_posSemidef (hBpsd.smul ha.le)
  have hfloor : (Y - ε • (1 : Matrix n n ℝ)).PosSemidef := by
    have e : Y - ε • (1 : Matrix n n ℝ) = q⁻¹ • moment lam z + ((dbar - 1) * ε) • 1 := by
      rw [hYdef]; module
    rw [e]
    exact (hBpsd.smul ha.le).add (PosSemidef.one.smul (mul_nonneg (by linarith) hε.le))
  have hC : R * Rᵀ = moment τ z := mul_transpose_eq_moment hτE hz hτ1
  have hsub : (Y - R * regMoment ε (condLaw lam E) z' * Rᵀ).PosSemidef := by
    have e1 : R * regMoment ε (condLaw lam E) z' * Rᵀ =
        moment (condLaw lam E) z + ε • moment τ z := by
      rw [regMoment_def, Matrix.mul_add, Matrix.add_mul, mul_moment_mul_transpose,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hC]
      congr 1
      refine moment_congr fun i hi => ?_
      by_cases hE : i ∈ E
      · exact (hz i hE).symm
      · exact absurd (condLaw_of_notMem lam hE) hi
    have e2 : Y - (moment (condLaw lam E) z + ε • moment τ z) =
        moment (q⁻¹ • lam + (-1 : ℝ) • condLaw lam E) z +
          ε • (dbar • (1 : Matrix n n ℝ) - moment τ z) := by
      rw [hYdef, moment_add, moment_smul, moment_smul]; module
    rw [e1, e2]
    have hw : ∀ i, 0 ≤ (q⁻¹ • lam + (-1 : ℝ) • condLaw lam E) i := by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hE : i ∈ E
      · rw [condLaw_of_mem lam hE, ← hqdef]; apply le_of_eq; ring
      · rw [condLaw_of_notMem lam hE]
        have := mul_nonneg ha.le (hlam.1 i)
        linarith
    have hτpsd : (dbar • (1 : Matrix n n ℝ) - moment τ z).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
      · rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
          (isHermitian_moment τ z).eq, star_trivial]
      · rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
          smul_eq_mul, dotProduct_moment_mulVec]
        have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have : ∑ i, τ i * (x ⬝ᵥ z i) ^ 2 ≤ ∑ i, τ i * (dbar * (x ⬝ᵥ x)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hE : i ∈ E
          · refine mul_le_mul_of_nonneg_left ?_ (hτ.1 i)
            have hcs : (x ⬝ᵥ z i) ^ 2 ≤ (x ⬝ᵥ x) * (z i ⬝ᵥ z i) := by
              have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (z i)
              simpa [dotProduct, sq] using this
            have := mul_le_mul_of_nonneg_left (hnorm i hE) hxx
            linarith
          · rw [hτE i hE, zero_mul, zero_mul]
        rw [← Finset.sum_mul, hτ.2, one_mul] at this
        linarith
    exact (posSemidef_moment hw z).add (hτpsd.smul hε.le)
  have h1 := det_mul_det_gram_mul_pow_le hX hY hε hfloor R hR hsub
  have hG := (posDef_gram hR).det_pos
  have hle := card_le_of_mulVec_injective hR
  have h2 : Real.log (regMoment ε (condLaw lam E) z').det + Real.log (Rᵀ * R).det +
      ((Fintype.card n : ℝ) - Fintype.card m) * Real.log ε ≤ Real.log Y.det := by
    have := Real.log_le_log (mul_pos (mul_pos hX.det_pos hG) (pow_pos hε _)) h1
    rwa [Real.log_mul (mul_pos hX.det_pos hG).ne' (pow_pos hε _).ne',
      Real.log_mul hX.det_pos.ne' hG.ne', Real.log_pow, Nat.cast_sub hle] at this
  have hβ := eigenvalue_nonneg_of_moment hlam.1 hU1 hB
  have h3 := log_det_ratio_le hU2 hB hβ (η := η) ha (mul_pos hd0 hε) hε hη hqK
    (mul_le_mul_of_nonneg_right hdK hε.le)
  rw [← hYdef] at h3
  rw [regPot_eq hε z' hlam'.1, regPot_eq hε z hlam.1, regMoment_def ε lam z]
  linarith

/-! ### Scalar estimates -/

/-- `w log(d/w) - r log(d/r) ≥ -(w - r)` for `0 < r ≤ w ≤ d`. -/
theorem neg_sub_le_mul_log_sub_mul_log {d w r : ℝ} (hr : 0 < r) (hrw : r ≤ w) (hwd : w ≤ d) :
    -(w - r) ≤ w * Real.log (d / w) - r * Real.log (d / r) := by
  have hw : 0 < w := hr.trans_le hrw
  have hd : 0 < d := hw.trans_le hwd
  rw [Real.log_div hd.ne' hw.ne', Real.log_div hd.ne' hr.ne']
  have h1 : Real.log w ≤ Real.log d := Real.log_le_log hw hwd
  have h2 := Real.log_le_sub_one_of_pos (div_pos hw hr)
  rw [Real.log_div hw.ne' hr.ne'] at h2
  have h3 : r * (Real.log w - Real.log r) ≤ w - r := by
    have := mul_le_mul_of_nonneg_left h2 hr.le
    have e : r * (w / r - 1) = w - r := by field_simp
    rwa [e] at this
  have h4 := mul_nonneg (sub_nonneg.2 hrw) (sub_nonneg.2 h1)
  nlinarith

/-- `r log(1 + d/(s r)) ≤ r log(d/r) + s d - r log s` for `0 < r ≤ d`, `s > 0`. -/
theorem mul_log_one_add_div_le {d r s : ℝ} (hr : 0 < r) (hrd : r ≤ d) (hs : 0 < s) :
    r * Real.log (1 + d / (s * r)) ≤ r * Real.log (d / r) + s * d - r * Real.log s := by
  have hd : 0 < d := hr.trans_le hrd
  have e : 1 + d / (s * r) = d / r * s⁻¹ * (1 + s * r / d) := by field_simp; ring
  have hpos : 0 < 1 + s * r / d := by positivity
  have h1 : Real.log (1 + s * r / d) ≤ s * r / d := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have h2 : r * (s * r / d) ≤ s * d := by
    have e2 : r * (s * r / d) = s * (r * r / d) := by ring
    rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    rw [div_le_iff₀ hd]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 hr.le
  rw [e, Real.log_mul (by positivity) hpos.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_inv, mul_add, mul_add]
  linarith

/-- `-δ log δ ≤ u - δ log u` for `δ ≥ 0`, `u > 0`. -/
theorem neg_mul_log_le {δ u : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u) :
    -(δ * Real.log δ) ≤ u - δ * Real.log u := by
  rcases hδ.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul, neg_zero, sub_zero]; exact hu.le
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hu hpos)
    rw [Real.log_div hu.ne' hpos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    have e : δ * (u / δ - 1) = u - δ := by field_simp
    rw [e] at h2
    linarith

/-- `log(2N + 2) + 1 - 2 log N ≤ -(log N)/2 - 1` for `N ≥ 1000`. -/
theorem log_two_mul_add_two_le {N : ℕ} (hN : 1000 ≤ N) :
    Real.log (2 * N + 2) + 1 - 2 * Real.log N ≤ -Real.log N / 2 - 1 := by
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h4 : (4 : ℝ) ≤ Real.log 81 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
      _ = 81 := by norm_num
  have h5 : Real.log (81 * (2 * (N : ℝ) + 2) ^ 2) ≤ Real.log ((N : ℝ) ^ 3) := by
    apply Real.log_le_log (by positivity)
    have hb : (2 * (N : ℝ) + 2) ^ 2 ≤ (3 * N) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hc := mul_le_mul_of_nonneg_right hNr (sq_nonneg (N : ℝ))
    nlinarith
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h5
  push_cast at h5
  linarith

/-- The scalar core of the potential comparison: from the arithmetic–geometric bound `hAM` and
the small-part bound `hB` on `L = log det(R^T R)`,
`h (2 log N - 1) - s d ≤ 12 l ℓ + (w log(d/w) - L)`, `l = d - w`. -/
theorem drop_core {d w h r ℓ lN s L : ℝ} (hhr : h + r = d) (hw : 0 ≤ w) (hwd : w ≤ d)
    (hh : 0 ≤ h) (hr : 0 ≤ r) (hlN : 0 ≤ lN) (hℓ : lN ≤ ℓ) (hs : 0 < s)
    (hlogs : Real.log s = -(2 * lN)) (hAM : L ≤ w * Real.log (d / w))
    (hB : L ≤ w * Real.log s + r * Real.log (1 + d / (s * r))) :
    h * (2 * lN - 1) - s * d ≤ 12 * (d - w) * ℓ + (w * Real.log (d / w) - L) := by
  have hd : 0 ≤ d := by linarith
  have hsd : 0 ≤ s * d := mul_nonneg hs.le hd
  have hlℓ : 0 ≤ (d - w) * ℓ := mul_nonneg (by linarith) (hlN.trans hℓ)
  have hl2 : (d - w) * lN ≤ (d - w) * ℓ := mul_le_mul_of_nonneg_left hℓ (by linarith)
  rcases le_or_gt h (d - w) with hcase | hcase
  · have h1 : h * lN ≤ (d - w) * lN := mul_le_mul_of_nonneg_right hcase hlN
    linarith
  · have hrw : r < w := by linarith
    rcases hr.eq_or_lt with hr0 | hrpos
    · rw [← hr0, zero_mul, add_zero, hlogs] at hB
      have hwpos : 0 < w := by linarith
      have h1 : 0 ≤ w * Real.log (d / w) :=
        mul_nonneg hw (Real.log_nonneg ((one_le_div hwpos).2 hwd))
      have h2 : d * lN = (d - w) * lN + w * lN := by ring
      have h3 : h = d := by linarith
      rw [h3]
      linarith
    · have h1 := neg_sub_le_mul_log_sub_mul_log hrpos hrw.le hwd
      have h2 := mul_log_one_add_div_le hrpos (by linarith : r ≤ d) hs
      rw [hlogs] at hB h2
      have h3 : h = d - r := by linarith
      rw [h3]
      linarith

/-! ### The comparison with the paper's parameters -/

open Classical in
/-- The paper's subsupport `E' = {i : ‖P z_i‖² ≤ s}`. -/
noncomputable def lowSupport (U : Matrix n n ℝ) (β : n → ℝ) (η s : ℝ) (z : ι → n → ℝ) :
    Finset ι :=
  Finset.univ.filter fun i => smallWeight U β η (z i) ≤ s

omit [DecidableEq n] in
theorem smallWeight_le_of_mem_lowSupport {U : Matrix n n ℝ} {β : n → ℝ} {η s : ℝ}
    {z : ι → n → ℝ} {i : ι} (hi : i ∈ lowSupport U β η s z) : smallWeight U β η (z i) ≤ s := by
  classical
  exact (Finset.mem_filter.1 hi).2

/-- The removed mass: `1 - lam(E') ≤ h η / s`, by Markov's inequality and
`E_lam[‖P z‖²] = ∑_{β_j < η} β_j ≤ h η`. -/
theorem one_sub_sum_lowSupport_le {lam : ι → ℝ} (hlam : IsLaw lam) {z : ι → n → ℝ}
    {U : Matrix n n ℝ} {β : n → ℝ} (hU : Uᵀ * U = 1) (hB : moment lam z = U * diagonal β * Uᵀ)
    (η : ℝ) {s : ℝ} (hs : 0 < s) :
    1 - ∑ i ∈ lowSupport U β η s z, lam i ≤ Fintype.card {j // β j < η} * η / s := by
  classical
  have h1 : ∑ i, lam i * smallWeight U β η (z i) ≤ Fintype.card {j // β j < η} * η := by
    rw [sum_mul_smallWeight_eq hU hB]
    calc ∑ j : {j // β j < η}, β j ≤ ∑ _j : {j // β j < η}, η :=
          Finset.sum_le_sum fun j _ => j.2.le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 := sum_compl_filter_le hlam.1 (fun i => smallWeight_nonneg U β η (z i)) hs h1
  have h3 := Finset.sum_add_sum_compl (lowSupport U β η s z) lam
  rw [hlam.2] at h3
  have h4 : ∑ i ∈ (lowSupport U β η s z)ᶜ, lam i ≤ Fintype.card {j // β j < η} * η / s := h2
  linarith

/-- **The corrected potential drops.** The paper's parameters: `N ≥ 1000`, dimension
`d ≤ N + 1`, `ε = N^{-100}`, `η = N^{-16}`, `s = N^{-2}`, `ℓ = log(2N + 2)`. Let
`B = E_lam[z z^T] = U diag(β) U^T` have `h ≥ 1` eigenvalues below `η`, let `‖z_i‖² ≤ d`,
`E' = {i : ‖P z_i‖² ≤ s}` and `lam' = lam(· | E')`. Let `z'`, `R`, `τ` be coordinates of `E'`
as above, and let `Φ`, `Φ'` be reals with
`Φ - Φ' ≥ 6 l ℓ + w log(d/w) - log det(R^T R)` (the comparison of the potentials of the two
supports, `phi_sub_phi_ge`). Then `lam(E') ≥ 1/2`, `1 - lam(E') ≤ d N^{-14}` and
`(V_{E'}(lam') + 2Φ') - (V_E(lam) + 2Φ) ≤ -h log(N) / 2`. -/
theorem corrected_potential_drop_le {N : ℕ} (hN : 1000 ≤ N) (hcard : Fintype.card n ≤ N + 1)
    {ε η s ℓ : ℝ} (hε : ε = (N : ℝ)⁻¹ ^ 100) (hη : η = (N : ℝ)⁻¹ ^ 16) (hs : s = (N : ℝ)⁻¹ ^ 2)
    (hℓ : ℓ = Real.log (2 * N + 2)) {lam τ : ι → ℝ} (hlam : IsLaw lam) (hτ : IsLaw τ)
    {z : ι → n → ℝ} {z' : ι → m → ℝ} {R : Matrix n m ℝ} (hR : Function.Injective R.mulVec)
    {U : Matrix n n ℝ} {β : n → ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hB : moment lam z = U * diagonal β * Uᵀ) (hsmall : ∃ j, β j < η)
    (hnorm : ∀ i, z i ⬝ᵥ z i ≤ Fintype.card n)
    (hτE : ∀ i, i ∉ lowSupport U β η s z → τ i = 0)
    (hz : ∀ i ∈ lowSupport U β η s z, z i = R *ᵥ z' i) (hτ1 : moment τ z' = 1) {Φ Φ' : ℝ}
    (hΦ : 6 * ((Fintype.card n : ℝ) - Fintype.card m) * ℓ +
        Fintype.card m * Real.log ((Fintype.card n : ℝ) / Fintype.card m) -
        Real.log (Rᵀ * R).det ≤ Φ - Φ') :
    1 / 2 ≤ ∑ i ∈ lowSupport U β η s z, lam i ∧
      1 - ∑ i ∈ lowSupport U β η s z, lam i ≤ Fintype.card n * (N : ℝ)⁻¹ ^ 14 ∧
      regPot ε z' (condLaw lam (lowSupport U β η s z)) + 2 * Φ' - (regPot ε z lam + 2 * Φ) ≤
        -(Fintype.card {j // β j < η} * Real.log N) / 2 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (N : ℝ)⁻¹ := ⟨_, rfl⟩
  rw [← hx] at hε hη hs ⊢
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hx0 : 0 < x := by rw [hx]; exact inv_pos.2 hN0
  have hx1 : x ≤ 1 / 1000 := by
    rw [hx, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hNr
  have hxle1 : x ≤ 1 := by linarith
  have hNx : N * x = 1 := by rw [hx]; exact mul_inv_cancel₀ hN0.ne'
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hs0 : 0 < s := by rw [hs]; positivity
  -- the dimensions
  obtain ⟨j0, hj0⟩ := hsmall
  have hh1 : (1 : ℝ) ≤ Fintype.card {j // β j < η} := by
    have : 0 < Fintype.card {j // β j < η} := Fintype.card_pos_iff.2 ⟨⟨j0, hj0⟩⟩
    exact_mod_cast this
  have hr0 : (0 : ℝ) ≤ Fintype.card {j // ¬ β j < η} := Nat.cast_nonneg _
  have hhr : (Fintype.card {j // β j < η} : ℝ) + Fintype.card {j // ¬ β j < η} =
      Fintype.card n := by
    have := Fintype.sum_subtype_add_sum_subtype (fun j => β j < η) (fun _ => (1 : ℝ))
    simpa using this
  have hd1 : (1 : ℝ) ≤ Fintype.card n := by linarith
  have hdN : (Fintype.card n : ℝ) ≤ N + 1 := by exact_mod_cast hcard
  have hdx : (Fintype.card n : ℝ) * x ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hdN hx0.le
    nlinarith
  have hwd : (Fintype.card m : ℝ) ≤ Fintype.card n := by
    exact_mod_cast card_le_of_mulVec_injective hR
  have hw0 : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  -- the removed mass
  have hηs : η / s = x ^ 14 := by
    rw [hη, hs, div_eq_iff (pow_pos hx0 2).ne']; ring
  have hmass := one_sub_sum_lowSupport_le hlam hU1 hB η hs0
  rw [mul_div_assoc, hηs] at hmass
  have hx13 : x ^ 13 ≤ x := pow_le_of_le_one hx0.le hxle1 (by norm_num)
  have hδ : 1 - ∑ i ∈ lowSupport U β η s z, lam i ≤ Fintype.card n * x ^ 14 := by
    refine hmass.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_pos hx0 14).le)
  have hδ2 : (Fintype.card n : ℝ) * x ^ 14 ≤ 2 * x := by
    have e : (Fintype.card n : ℝ) * x ^ 14 = Fintype.card n * x * x ^ 13 := by ring
    rw [e]
    have := mul_le_mul hdx hx13 (pow_pos hx0 13).le (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hqhalf : 1 / 2 ≤ ∑ i ∈ lowSupport U β η s z, lam i := by linarith
  refine ⟨hqhalf, hδ, ?_⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = ∑ i ∈ lowSupport U β η s z, lam i := ⟨_, rfl⟩
  have hq : 0 < ∑ i ∈ lowSupport U β η s z, lam i := by linarith
  have hq1 : ∑ i ∈ lowSupport U β η s z, lam i ≤ 1 := by
    rw [← hlam.2]; exact Finset.sum_le_univ_sum_of_nonneg hlam.1
  have hinv2 : (∑ i ∈ lowSupport U β η s z, lam i)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hq (by norm_num)]; linarith
  have hinv : (∑ i ∈ lowSupport U β η s z, lam i)⁻¹ - 1 ≤ 2 * (Fintype.card n * x ^ 14) := by
    rw [← hqdef] at hq hq1 hinv2 hδ ⊢
    have e : q⁻¹ - 1 = (1 - q) * q⁻¹ := by field_simp
    rw [e]
    have := mul_le_mul hδ hinv2 (inv_pos.2 hq).le (by positivity)
    linarith
  -- the three bounds
  have hnormE : ∀ i ∈ lowSupport U β η s z, z i ⬝ᵥ z i ≤ (Fintype.card n : ℝ) :=
    fun i _ => hnorm i
  have hA := regPot_condLaw_sub_le hlam hτ hq hτE hR hz hτ1 hd1 hnormE hU1 hU2 hB hε0 hη0
    (K := 2 * Fintype.card n) (by linarith) (by linarith)
  have hBB := log_det_gram_le hτ hτE hR hz hτ1 (by linarith) hnormE hU2 β η hs0
    fun i hi => smallWeight_le_of_mem_lowSupport hi
  have hAM := log_det_gram_le_card_mul_log hτ hτE hR hz hτ1 hnormE
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hlogs : Real.log s = -(2 * Real.log N) := by
    rw [hs, Real.log_pow, hx, Real.log_inv]; push_cast; ring
  have hℓN : Real.log N ≤ ℓ := by
    rw [hℓ]; exact Real.log_le_log hN0 (by linarith)
  have hcore := drop_core hhr hw0 hwd (by linarith) hr0 hlogN hℓN hs0 hlogs hAM hBB
  -- the numerical estimates
  have key1 : (Fintype.card {j // β j < η} : ℝ) * Real.log (2 * Fintype.card n) ≤
      Fintype.card {j // β j < η} * Real.log (2 * N + 2) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith)
  have key2 := mul_le_mul_of_nonneg_left (log_two_mul_add_two_le hN)
    (by linarith : (0 : ℝ) ≤ Fintype.card {j // β j < η})
  have hεη : (Fintype.card n : ℝ) * ε / η = Fintype.card n * x ^ 84 := by
    rw [hε, hη, div_eq_iff (pow_pos hx0 16).ne']; ring
  have hx12 : x ^ 12 ≤ x := pow_le_of_le_one hx0.le hxle1 (by norm_num)
  have hx82 : x ^ 82 ≤ x := pow_le_of_le_one hx0.le hxle1 (by norm_num)
  have hdx2 : ((Fintype.card n : ℝ) * x) ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (by positivity) hdx 2
    linarith
  have key3 : (Fintype.card {j // ¬ β j < η} : ℝ) *
      ((∑ i ∈ lowSupport U β η s z, lam i)⁻¹ - 1 + Fintype.card n * ε / η) +
        s * Fintype.card n ≤ 1 := by
    rw [hεη]
    have h1 : (Fintype.card {j // ¬ β j < η} : ℝ) *
        ((∑ i ∈ lowSupport U β η s z, lam i)⁻¹ - 1 + Fintype.card n * x ^ 84) ≤
        Fintype.card n * (2 * (Fintype.card n * x ^ 14) + Fintype.card n * x ^ 84) := by
      refine mul_le_mul (by linarith) (by linarith) ?_ (by linarith)
      have h0 : 0 ≤ (∑ i ∈ lowSupport U β η s z, lam i)⁻¹ - 1 := by
        rw [sub_nonneg, one_le_inv₀ hq]; exact hq1
      positivity
    have e1 : (Fintype.card n : ℝ) * (2 * (Fintype.card n * x ^ 14) + Fintype.card n * x ^ 84) =
        (Fintype.card n * x) ^ 2 * (2 * x ^ 12 + x ^ 82) := by ring
    have e2 : s * (Fintype.card n : ℝ) = Fintype.card n * x * x := by rw [hs]; ring
    have h2 : ((Fintype.card n : ℝ) * x) ^ 2 * (2 * x ^ 12 + x ^ 82) ≤ 4 * (3 * x) :=
      mul_le_mul hdx2 (by linarith) (by positivity) (by norm_num)
    have h3 : (Fintype.card n : ℝ) * x * x ≤ 2 * x := mul_le_mul_of_nonneg_right hdx hx0.le
    rw [e1] at h1
    rw [e2]
    linarith
  have key4 : 0 ≤ (Fintype.card m : ℝ) * Real.log ((Fintype.card n : ℝ) / Fintype.card m) := by
    rcases hw0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · exact mul_nonneg hw0 (Real.log_nonneg ((one_le_div hpos).2 hwd))
  linarith

/-- **The comparison step of the spectral floor.** With the paper's parameters (`N ≥ 1000`,
`d ≤ N + 1`, `ε = N^{-100}`, `η = N^{-16}`, `s = N^{-2}`, `ℓ = log(2N + 2)`, `0 < V ≤ N`), a
positive prior `π` of total mass at most one, `KL(lam ‖ π) ≤ N²`, and vectors with
`‖z_i‖² ≤ d` (the conclusion can fail without this bound): if `B = E_lam[z z^T]` has
an eigenvalue below `η`, then passing to `E' = {i : ‖P z_i‖² ≤ s}` and `lam' = lam(· | E')`
strictly decreases `KL(· ‖ π) + (V_E(·) + 2Φ(E)) / V`, for any coordinates `z'`, `R`, `τ` of
`E'` and any values `Φ`, `Φ'` of the potential with
`Φ - Φ' ≥ 6 l ℓ + w log(d/w) - log det(R^T R)`. -/
theorem floor_step_lt {N : ℕ} (hN : 1000 ≤ N) (hcard : Fintype.card n ≤ N + 1)
    {ε η s ℓ : ℝ} (hε : ε = (N : ℝ)⁻¹ ^ 100) (hη : η = (N : ℝ)⁻¹ ^ 16) (hs : s = (N : ℝ)⁻¹ ^ 2)
    (hℓ : ℓ = Real.log (2 * N + 2)) {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i ≤ 1)
    {V : ℝ} (hV : 0 < V) (hVN : V ≤ N) {lam τ : ι → ℝ} (hlam : IsLaw lam)
    (hKL : klSum lam π ≤ (N : ℝ) ^ 2) (hτ : IsLaw τ)
    {z : ι → n → ℝ} {z' : ι → m → ℝ} {R : Matrix n m ℝ} (hR : Function.Injective R.mulVec)
    {U : Matrix n n ℝ} {β : n → ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hB : moment lam z = U * diagonal β * Uᵀ) (hsmall : ∃ j, β j < η)
    (hnorm : ∀ i, z i ⬝ᵥ z i ≤ Fintype.card n)
    (hτE : ∀ i, i ∉ lowSupport U β η s z → τ i = 0)
    (hz : ∀ i ∈ lowSupport U β η s z, z i = R *ᵥ z' i) (hτ1 : moment τ z' = 1) {Φ Φ' : ℝ}
    (hΦ : 6 * ((Fintype.card n : ℝ) - Fintype.card m) * ℓ +
        Fintype.card m * Real.log ((Fintype.card n : ℝ) / Fintype.card m) -
        Real.log (Rᵀ * R).det ≤ Φ - Φ') :
    klSum (condLaw lam (lowSupport U β η s z)) π +
        (regPot ε z' (condLaw lam (lowSupport U β η s z)) + 2 * Φ') / V <
      klSum lam π + (regPot ε z lam + 2 * Φ) / V := by
  classical
  obtain ⟨hqhalf, hδ, hT⟩ := corrected_potential_drop_le hN hcard hε hη hs hℓ hlam hτ hR hU1
    hU2 hB hsmall hnorm hτE hz hτ1 hΦ
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (N : ℝ)⁻¹ := ⟨_, rfl⟩
  rw [← hx] at hδ
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hx0 : 0 < x := by rw [hx]; exact inv_pos.2 hN0
  have hx1 : x ≤ 1 / 1000 := by
    rw [hx, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hNr
  have hxle1 : x ≤ 1 := by linarith
  have hNx : N * x = 1 := by rw [hx]; exact mul_inv_cancel₀ hN0.ne'
  obtain ⟨j0, hj0⟩ := hsmall
  have hh1 : (1 : ℝ) ≤ Fintype.card {j // β j < η} := by
    have : 0 < Fintype.card {j // β j < η} := Fintype.card_pos_iff.2 ⟨⟨j0, hj0⟩⟩
    exact_mod_cast this
  have hdN : (Fintype.card n : ℝ) ≤ N + 1 := by exact_mod_cast hcard
  have hdx : (Fintype.card n : ℝ) * x ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hdN hx0.le
    nlinarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_three
    linarith
  -- the potential term
  have hT2 : regPot ε z' (condLaw lam (lowSupport U β η s z)) + 2 * Φ' -
      (regPot ε z lam + 2 * Φ) ≤ -(1 / 2) := by
    have := mul_le_mul hh1 hlog1 zero_le_one (by linarith)
    linarith
  have hpot : (regPot ε z' (condLaw lam (lowSupport U β η s z)) + 2 * Φ') / V -
      (regPot ε z lam + 2 * Φ) / V ≤ -(x / 2) := by
    rw [← sub_div]
    have h1 := div_le_div_of_nonneg_right hT2 hV.le
    have h3 : x ≤ 1 / V := by
      rw [hx, inv_eq_one_div]; exact one_div_le_one_div_of_le hV hVN
    have e : (-(1 / 2 : ℝ)) / V = -(1 / V / 2) := by ring
    rw [e] at h1
    linarith
  -- the entropy term
  have hq : 0 < ∑ i ∈ lowSupport U β η s z, lam i := by linarith
  have hK := klSum_condLaw_le hπ hπ1 hlam (lowSupport U β η s z) hq
  have hq1' : ∑ i ∈ lowSupport U β η s z, lam i ≤ 1 := by
    rw [← hlam.2]; exact Finset.sum_le_univ_sum_of_nonneg hlam.1
  obtain ⟨q, hqdef⟩ : ∃ q, q = ∑ i ∈ lowSupport U β η s z, lam i := ⟨_, rfl⟩
  rw [← hqdef] at hK hq hqhalf hδ hq1'
  have hδ0 : 0 ≤ 1 - q := by linarith
  have hinv2 : q⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hq (by norm_num)]; linarith
  have hlogq : -Real.log q ≤ q⁻¹ - 1 := by
    have := Real.one_sub_inv_le_log_of_pos hq
    linarith
  have hinvδ : q⁻¹ - 1 ≤ 2 * (1 - q) := by
    have e : q⁻¹ - 1 = (1 - q) * q⁻¹ := by field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left hinv2 hδ0
    linarith
  have hu := neg_mul_log_le hδ0 (pow_pos hx0 6)
  have hlogu : Real.log (x ^ 6) = -(6 * Real.log N) := by
    rw [Real.log_pow, hx, Real.log_inv]; push_cast; ring
  rw [hlogu] at hu
  have hlogNN : Real.log N ≤ N := by
    have := Real.log_le_sub_one_of_pos hN0
    linarith
  have hlogN0 : 0 ≤ Real.log N := by linarith
  have a3 : 1 - q ≤ 2 * x ^ 13 := by
    have e : (Fintype.card n : ℝ) * x ^ 14 = Fintype.card n * x * x ^ 13 := by ring
    rw [e] at hδ
    have := mul_le_mul_of_nonneg_right hdx (pow_pos hx0 13).le
    linarith
  have a1 : (N : ℝ) ^ 2 * (1 - q) ≤ 2 * x ^ 11 := by
    have := mul_le_mul_of_nonneg_left a3 (sq_nonneg (N : ℝ))
    have e : (N : ℝ) ^ 2 * (2 * x ^ 13) = 2 * (N * x) ^ 2 * x ^ 11 := by ring
    rw [e, hNx] at this
    linarith
  have a2 : (1 - q) * Real.log N ≤ 2 * x ^ 12 := by
    have h1 : (1 - q) * Real.log N ≤ (1 - q) * N := mul_le_mul_of_nonneg_left hlogNN hδ0
    have h2 := mul_le_mul_of_nonneg_right a3 hN0.le
    have e : 2 * x ^ 13 * (N : ℝ) = 2 * (N * x) * x ^ 12 := by ring
    rw [e, hNx] at h2
    linarith
  have hG0 : 0 ≤ x ^ 6 + 6 * ((1 - q) * Real.log N) := by
    have := mul_nonneg hδ0 hlogN0
    have := (pow_pos hx0 6).le
    linarith
  have hdiv : (klSum lam π - (1 - q) * Real.log (1 - q)) / q ≤
      klSum lam π * q⁻¹ + 2 * (x ^ 6 + 6 * ((1 - q) * Real.log N)) := by
    rw [div_eq_mul_inv]
    have hnum : klSum lam π - (1 - q) * Real.log (1 - q) ≤
        klSum lam π + (x ^ 6 + 6 * ((1 - q) * Real.log N)) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hnum (inv_pos.2 hq).le
    have h2 := mul_le_mul_of_nonneg_right hinv2 hG0
    rw [add_mul] at h1
    linarith
  have hKLq : klSum lam π * q⁻¹ ≤ klSum lam π + (N : ℝ) ^ 2 * (2 * (1 - q)) := by
    have h0 : 0 ≤ q⁻¹ - 1 := by rw [sub_nonneg, one_le_inv₀ hq]; exact hq1'
    have h1 := mul_le_mul_of_nonneg_right hKL h0
    have h2 := mul_le_mul_of_nonneg_left hinvδ (sq_nonneg (N : ℝ))
    linarith
  have p11 : x ^ 11 ≤ x ^ 6 := pow_le_pow_of_le_one hx0.le hxle1 (by norm_num)
  have p12 : x ^ 12 ≤ x ^ 6 := pow_le_pow_of_le_one hx0.le hxle1 (by norm_num)
  have p13 : x ^ 13 ≤ x ^ 6 := pow_le_pow_of_le_one hx0.le hxle1 (by norm_num)
  have p6 : x ^ 6 ≤ x / 1000 := by
    have h5 : x ^ 5 ≤ 1 / 1000 := (pow_le_of_le_one hx0.le hxle1 (by norm_num)).trans hx1
    have := mul_le_mul_of_nonneg_left h5 hx0.le
    have e : x * x ^ 5 = x ^ 6 := by ring
    rw [e] at this
    linarith
  linarith

end CommunicationComplexity.CubeRootRank
