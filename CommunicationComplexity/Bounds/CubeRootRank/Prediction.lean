import CommunicationComplexity.Bounds.CubeRootRank.RegularMarginal

/-!
# One observation for all binary linear tests: the coupling and the variance bound

The construction and Part (b) of Song–Zhang's lemma "Simultaneous conditional-variance bounds"
(analytic milestone 3 of `docs/plans/CUBE_ROOT_RANK_PLAN.md`). Part (a), the information bound,
is in `PredictionInformation.lean`.

## Setting

`Y` is a finite index type, `μ : Y → ℝ` are nonnegative weights (a probability law when
`IsLaw μ`), `w : Y → E` are points of a real inner product space (of `EuclideanSpace ℝ ι` where
coordinates are needed) and `L > 0` is the scale. All probability is finite: a joint law of
`(Y, Z)` is a function `π : Y → Z → ℝ` of nonnegative weights. The readings below as
probabilities (`Pr[·]`, joint and conditional laws, conditional variance, and in
`PredictionInformation.lean` mutual information and the Shannon chain rule) need `IsLaw μ`; the
algebraic identities and Part (b) are stated and proved for nonnegative weights. Distinct labels
`x ≠ y` may carry equal points `w_x = w_y`, as in the paper, so `K` may be singular.

* `obsKernel μ w L` is `K_xy = √μ_x √μ_y exp(-‖w_x - w_y‖² / (2L))`; it is
  `vecMulVec √μ √μ ⊙ gaussGram (1/(2L)) w` in the notation of `GaussianGram.lean`.
* `obsRoot μ w L = K^{1/2}` and `obsCoupling μ w L x y = (K^{1/2})_xy²` are the paper's `R` and
  `π_xy = Pr[Y = x, Z = y]` (the auxiliary channel).
* `binCoupling bin μ w L x (b, z)` is the joint law of `Y` and the observation `(B, Z_B)` for
  a partition `bin : Y → β` into bins: the coupling of the weights `μ` restricted to the bin
  `b` (`binWeight`). By `obsCoupling_smul` this is `Pr[B = b]` times the coupling built from
  the conditional law given `B = b`, which is how the paper defines it.
* `condVar π f = ∑_z ∑_y π(y,z) (f(y) - E[f ∣ z])²` is the averaged conditional variance
  `E[Var(f(Y) ∣ Z)]`.
* `cubicContract c g u` is the matrix `X(u, ·, ·)` for `X = ∑_j c_j g_j^{⊗3}`; the sum of its
  squared entries is `‖X(u, ·, ·)‖_HS²`.

## Results

* `sum_obsCoupling`, `sum_obsCoupling_left`, `isLaw_obsCoupling`: both marginals of the
  coupling are `μ` (`∑_y R_xy² = (R²)_xx = K_xx = μ_x`).
* `sum_binCoupling`, `sum_binCoupling_left`, `binCoupling_eq_zero_of_ne`: the marginals of the
  observation with bins, and the observation determines the bin of `Y`.
* `condVar_le`: the conditional mean minimizes the mean squared error.
* `sum_obsCoupling_sq_sub_le`: for vectors `g_j` with `⟨g_j, w_y⟩ ∈ {0, 1}`, scalars `c_j`
  and any `m`, with `b = ∑ c_j g_j`:
  `∑_{xy} π_xy (⟨b, w_x⟩ - ⟨b, w_y⟩)² ≤ 4 L² ∑_y μ_y ‖X(w_y - m, ·, ·)‖_HS²`.
* `condVar_obsCoupling_le` (Part (b) for the auxiliary channel) and `condVar_binCoupling_le`
  (**Part (b)** for the observation `(B, Z_B)`, any partition into bins):
  `E[Var(⟨b, w_Y⟩ ∣ Z)] ≤ 4 L² E[‖X(w_Y - m, ·, ·)‖_HS²]`.

The proof follows the paper. The matrix with entries `K_xy ∑_j c_j P_{⟨g_j, m⟩}(⟨g_j, w_x⟩,
⟨g_j, w_y⟩)` is symmetric and equals `K F + H`, `F = diag(⟨b, w_y⟩)`,
`H_xy = K_xy ⟨B_y, (w_x - w_y)^{⊗2}⟩`. Each column of `H` satisfies `h h^T ≤ 2 L² μ_y ‖B_y‖² K`
by the degree-two test vector `vecMulVec_le_gaussGram_quadratic`, hence `H = R E` with
`‖E‖_HS² ≤ 2 L² ∑ μ_y ‖B_y‖²` (`exists_mulVec_eq_of_vecMulVec_le_sq`), and the commutator
estimate `sum_sq_commutator_le` gives `‖R F - F R‖_HS² ≤ 2 ‖E‖_HS²`.

## Differences from the paper

* Weights are nonnegative, not necessarily positive, and Part (b) does not need total mass one.
  This is used for the bins: the weights restricted to a bin vanish outside it.
* The paper's isometry argument (the isometries `J_y`, `J`) is replaced by
  `exists_mulVec_eq_of_vecMulVec_le_sq`: a vector `h` with `h h^T ≤ κ R²` is `R e` with
  `‖e‖² ≤ κ`, proved in an eigenbasis of `R` (zero eigenvalues are allowed).
* The feature space is the finite one of `GaussianGram.lean` (`ℝ^Y`), not the direct sum of
  tensor powers. The tensor `X` only appears through `cubicContract`, in coordinates of
  `EuclideanSpace ℝ ι`; the dimension of `ι` is arbitrary in Part (b).
* Part (b) is proved for `L > 0` (the paper has `L ≥ 1`), with no bound on `‖w_y‖`, on the
  number of points or on the dimension, and for every partition into finitely many bins, not
  only the dyadic one.
* The joint law of `(Y, (B, Z_B))` is written with the restricted weights instead of
  conditional laws; `obsCoupling_smul` is the link.
* The first step of the paper's chain, `E[Var(b^* w ∣ Z)] ≤ E[(b^* w_Y - b^* w_Z)²]`, is
  `condVar_le` with the predictor `z ↦ ⟨b, w_z⟩`.

## Not proved

Nothing of Part (b) is missing. The lemma "Recursive prediction at one anchor" is in
`ObservationCompose.lean` and `RecursivePrediction.lean`.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder InnerProductSpace

/-! ### Matrix lemmas -/

section MatrixLemmas

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The squared Hilbert–Schmidt norm as a trace. -/
theorem sum_sq_eq_trace (M : Matrix n n ℝ) : ∑ i, ∑ j, M i j ^ 2 = (Mᵀ * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

/-- The Hilbert–Schmidt norm is invariant under conjugation by an orthogonal matrix. -/
theorem sum_sq_conj_orthogonal {U : Matrix n n ℝ} (hUU : U * Uᵀ = 1) (M : Matrix n n ℝ) :
    ∑ i, ∑ j, (Uᵀ * M * U) i j ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [sum_sq_eq_trace, sum_sq_eq_trace]
  have h : (Uᵀ * M * U)ᵀ * (Uᵀ * M * U) = Uᵀ * (Mᵀ * (U * Uᵀ) * M * U) := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [h, hUU, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hUU,
    Matrix.mul_one]

/-- An orthogonal matrix preserves the dot product. -/
theorem mulVec_dotProduct_mulVec_of_orthogonal {U : Matrix n n ℝ} (hU : Uᵀ * U = 1)
    (a b : n → ℝ) : (U *ᵥ a) ⬝ᵥ (U *ᵥ b) = a ⬝ᵥ b := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec]

/-- **Vectors below the square of a symmetric matrix lie in its range.** If `R` is symmetric and
`h h^T ≤ κ R²`, then `h = R e` for a vector `e` with `‖e‖² ≤ κ`. No invertibility is assumed. -/
theorem exists_mulVec_eq_of_vecMulVec_le_sq {R : Matrix n n ℝ} (hR : R.IsHermitian) {h : n → ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) (hle : vecMulVec h h ≤ κ • (R * R)) :
    ∃ e : n → ℝ, R *ᵥ e = h ∧ e ⬝ᵥ e ≤ κ := by
  obtain ⟨U, hUtU, hUUt, hRU⟩ := exists_orthogonal_diag hR
  set lam := hR.eigenvalues with hlam
  have hRU' : R * U = U * diagonal lam := by
    rw [hRU, Matrix.mul_assoc, hUtU, Matrix.mul_one]
  set h' := Uᵀ *ᵥ h with hh'
  have hUh' : U *ᵥ h' = h := by rw [hh', mulVec_mulVec, hUUt, one_mulVec]
  have key : ∀ c : n → ℝ, (c ⬝ᵥ h') ^ 2 ≤ κ * ∑ i, (lam i * c i) ^ 2 := by
    intro c
    have h1 := dotProduct_mulVec_le_of_le hle (U *ᵥ c)
    rw [dotProduct_vecMulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    have h2 : (U *ᵥ c) ⬝ᵥ h = c ⬝ᵥ h' := by
      rw [← hUh', mulVec_dotProduct_mulVec_of_orthogonal hUtU]
    have h3 : (U *ᵥ c) ⬝ᵥ (R * R) *ᵥ (U *ᵥ c) = ∑ i, (lam i * c i) ^ 2 := by
      have h4 : (R * R) *ᵥ (U *ᵥ c) = U *ᵥ (diagonal lam *ᵥ (diagonal lam *ᵥ c)) := by
        simp only [mulVec_mulVec]
        rw [Matrix.mul_assoc, hRU', ← Matrix.mul_assoc, hRU', Matrix.mul_assoc]
      rw [h4, mulVec_dotProduct_mulVec_of_orthogonal hUtU]
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rwa [h2, h3] at h1
  -- the components of `h'` on the kernel of `R` vanish
  have hzero : ∀ i, lam i = 0 → h' i = 0 := by
    intro i hi
    have h1 := key (Pi.single i 1)
    rw [single_dotProduct, one_mul] at h1
    have h2 : ∑ j, (lam j * (Pi.single i 1 : n → ℝ) j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [Pi.single_eq_of_ne hj]
    rw [h2, mul_zero] at h1
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h1 (sq_nonneg _))
  set e' : n → ℝ := fun i => h' i / lam i with he'
  have hle' : diagonal lam *ᵥ e' = h' := by
    funext i
    rw [mulVec_diagonal, he']
    by_cases hi : lam i = 0
    · simp [hi, hzero i hi]
    · field_simp
  refine ⟨U *ᵥ e', ?_, ?_⟩
  · rw [mulVec_mulVec, hRU', ← mulVec_mulVec, hle', hUh']
  · rw [mulVec_dotProduct_mulVec_of_orthogonal hUtU]
    have h1 := key fun i => e' i / lam i
    have h2 : (fun i => e' i / lam i) ⬝ᵥ h' = e' ⬝ᵥ e' := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [he']
      by_cases hi : lam i = 0
      · simp [hi]
      · field_simp
    have h3 : ∑ i, (lam i * (e' i / lam i)) ^ 2 = e' ⬝ᵥ e' := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : lam i = 0
      · simp [he', hi]
      · field_simp
    rw [h2, h3] at h1
    have h0 : 0 ≤ e' ⬝ᵥ e' := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases h0.eq_or_lt with h0 | hpos
    · rw [← h0]; exact hκ
    · by_contra hcon
      nlinarith [not_le.1 hcon]

/-- **The commutator estimate.** Let `R` be positive semidefinite, `F` symmetric, and suppose
`R² F + R E` is symmetric. Then `‖R F - F R‖_HS² ≤ 2 ‖E‖_HS²`. -/
theorem sum_sq_commutator_le {R F E : Matrix n n ℝ} (hR : R.PosSemidef) (hF : Fᵀ = F)
    (hsymm : (R * R * F + R * E)ᵀ = R * R * F + R * E) :
    ∑ i, ∑ j, (R * F - F * R) i j ^ 2 ≤ 2 * ∑ i, ∑ j, E i j ^ 2 := by
  obtain ⟨U, hUtU, hUUt, hRU⟩ := exists_orthogonal_diag hR.1
  set lam := hR.1.eigenvalues with hlam
  have hlam0 : ∀ i, 0 ≤ lam i := hR.eigenvalues_nonneg
  have hRU' : R * U = U * diagonal lam := by
    rw [hRU, Matrix.mul_assoc, hUtU, Matrix.mul_one]
  have hUR : Uᵀ * R = diagonal lam * Uᵀ := by
    rw [hRU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]
  set F' := Uᵀ * F * U with hF'
  set E' := Uᵀ * E * U with hE'
  have hF't : F'ᵀ = F' := by
    rw [hF', transpose_mul, transpose_mul, transpose_transpose, hF, Matrix.mul_assoc]
  have hcomm : Uᵀ * (R * F - F * R) * U = diagonal lam * F' - F' * diagonal lam := by
    have h1 : Uᵀ * (R * F - F * R) * U = Uᵀ * R * F * U - Uᵀ * F * (R * U) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [h1, hUR, hRU', hF']
    simp only [Matrix.mul_assoc]
  have hconj : Uᵀ * (R * R * F + R * E) * U =
      diagonal lam * diagonal lam * F' + diagonal lam * E' := by
    have h1 : Uᵀ * R * R = diagonal lam * diagonal lam * Uᵀ := by
      rw [hUR, Matrix.mul_assoc, hUR, ← Matrix.mul_assoc]
    have h2 : Uᵀ * (R * R * F + R * E) * U = Uᵀ * R * R * F * U + Uᵀ * R * E * U := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [h2, h1, hUR, hF', hE']
    simp only [Matrix.mul_assoc]
  have hid : diagonal lam * diagonal lam * F' + diagonal lam * E' =
      F' * (diagonal lam * diagonal lam) + E'ᵀ * diagonal lam := by
    have h1 := congrArg (fun M => Uᵀ * M * U) hsymm
    rw [hconj] at h1
    have h2 : Uᵀ * (R * R * F + R * E)ᵀ * U = (Uᵀ * (R * R * F + R * E) * U)ᵀ := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← h1, h2, hconj, transpose_add, Matrix.transpose_mul (diagonal lam * diagonal lam) F',
      Matrix.transpose_mul (diagonal lam) E', Matrix.transpose_mul (diagonal lam) (diagonal lam),
      hF't, diagonal_transpose]
  have hent : ∀ i j, lam i * lam i * F' i j + lam i * E' i j =
      F' i j * (lam j * lam j) + E' j i * lam j := by
    intro i j
    have h := congrFun (congrFun hid i) j
    simpa [Matrix.add_apply, diagonal_mul_diagonal, diagonal_mul, mul_diagonal, Matrix.mul_assoc,
      transpose_apply] using h
  rw [← sum_sq_conj_orthogonal hUUt (R * F - F * R), ← sum_sq_conj_orthogonal hUUt E, hcomm,
    ← hE']
  have hbound : ∀ i j, (diagonal lam * F' - F' * diagonal lam) i j ^ 2 ≤
      E' j i ^ 2 + E' i j ^ 2 := by
    intro i j
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
    have hi := hlam0 i
    have hj := hlam0 j
    have he := hent i j
    set t := lam i * F' i j - F' i j * lam j with ht
    have hts : t * (lam i + lam j) = E' j i * lam j - lam i * E' i j := by
      rw [ht]; linarith
    rcases (add_nonneg hi hj).eq_or_lt with hs | hs
    · have hi0 : lam i = 0 := by linarith
      have hj0 : lam j = 0 := by linarith
      have : t = 0 := by rw [ht, hi0, hj0]; ring
      rw [this, zero_pow two_ne_zero]
      positivity
    · have h1 : (t * (lam i + lam j)) ^ 2 ≤ (lam i + lam j) ^ 2 * (E' j i ^ 2 + E' i j ^ 2) := by
        rw [hts]
        nlinarith [sq_nonneg (E' j i * lam i + lam j * E' i j), mul_nonneg hi hj,
          sq_nonneg (E' j i), sq_nonneg (E' i j)]
      have h2 : t ^ 2 * (lam i + lam j) ^ 2 ≤ (E' j i ^ 2 + E' i j ^ 2) * (lam i + lam j) ^ 2 := by
        nlinarith
      exact le_of_mul_le_mul_right h2 (by positivity)
  calc ∑ i, ∑ j, (diagonal lam * F' - F' * diagonal lam) i j ^ 2
      ≤ ∑ i, ∑ j, (E' j i ^ 2 + E' i j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbound i j
    _ = 2 * ∑ i, ∑ j, E' i j ^ 2 := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm, two_mul]

end MatrixLemmas

/-! ### Conditional variance of a finite joint law -/

section CondVar

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- The averaged conditional variance `E[Var(f(Y) ∣ Z)]` under the joint weights
`π y z = Pr[Y = y, Z = z]`: `∑_z ∑_y π(y,z) (f(y) - E[f(Y) ∣ Z = z])²`. For `z` of zero mass the
conditional mean is `0/0 = 0`; when the weights are nonnegative every `π y z` is then zero and the
value at `z` does not contribute. -/
noncomputable def condVar (π : Y → Z → ℝ) (f : Y → ℝ) : ℝ :=
  ∑ z, ∑ y, π y z * (f y - (∑ y', π y' z * f y') / ∑ y', π y' z) ^ 2

theorem condVar_nonneg {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) (f : Y → ℝ) : 0 ≤ condVar π f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hπ _ _) (sq_nonneg _)

/-- **The conditional mean minimizes the mean squared error**: for nonnegative weights and every
predictor `h` of `f(Y)` from `Z`, `E[Var(f(Y) ∣ Z)] ≤ E[(f(Y) - h(Z))²]`. -/
theorem condVar_le {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) (f : Y → ℝ) (h : Z → ℝ) :
    condVar π f ≤ ∑ z, ∑ y, π y z * (f y - h z) ^ 2 := by
  refine Finset.sum_le_sum fun z _ => ?_
  set S := ∑ y, π y z with hS
  set T := ∑ y, π y z * f y with hT
  rcases (Finset.sum_nonneg fun y _ => hπ y z : 0 ≤ S).eq_or_lt with h0 | hpos
  · have hz : ∀ y, π y z = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hπ y z).1 h0.symm y (Finset.mem_univ y)
    simp [hz]
  · have key : ∀ y, π y z * (f y - h z) ^ 2 = π y z * (f y - T / S) ^ 2 +
        (2 * (T / S - h z) * (π y z * f y - T / S * π y z) + (T / S - h z) ^ 2 * π y z) :=
      fun y => by ring
    simp only [key]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS, ← hT, div_mul_cancel₀ _ hpos.ne', sub_self,
      mul_zero, zero_add]
    have : 0 ≤ (T / S - h z) ^ 2 * S := by positivity
    linarith

end CondVar

/-! ### The coupling -/

section Coupling

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Type*} [NormedAddCommGroup E]

/-- The weighted Gaussian kernel `K_xy = √μ_x √μ_y exp(-‖w_x - w_y‖² / (2L))`. -/
noncomputable def obsKernel (μ : Y → ℝ) (w : Y → E) (L : ℝ) : Matrix Y Y ℝ :=
  vecMulVec (fun y => √(μ y)) (fun y => √(μ y)) ⊙ gaussGram (1 / (2 * L)) w

omit [Fintype Y] [DecidableEq Y] in
theorem obsKernel_apply (μ : Y → ℝ) (w : Y → E) (L : ℝ) (x y : Y) :
    obsKernel μ w L x y = √(μ x) * √(μ y) * Real.exp (-(‖w x - w y‖ ^ 2 / (2 * L))) := by
  simp only [obsKernel, hadamard_apply, vecMulVec_apply, gaussGram_apply, gaussKernel]
  congr 3
  ring

omit [Fintype Y] [DecidableEq Y] in
theorem obsKernel_comm (μ : Y → ℝ) (w : Y → E) (L : ℝ) (x y : Y) :
    obsKernel μ w L x y = obsKernel μ w L y x := by
  rw [obsKernel_apply, obsKernel_apply, norm_sub_rev, mul_comm √(μ x)]

/-- The positive square root `R = K^{1/2}` of the weighted kernel. -/
noncomputable def obsRoot (μ : Y → ℝ) (w : Y → E) (L : ℝ) : Matrix Y Y ℝ :=
  CFC.sqrt (obsKernel μ w L)

/-- The coupling `π_xy = (R_xy)²`, `R = K^{1/2}`: the joint weights of `(Y, Z)` for the auxiliary
channel of the lemma "Simultaneous conditional-variance bounds". -/
noncomputable def obsCoupling (μ : Y → ℝ) (w : Y → E) (L : ℝ) (x y : Y) : ℝ :=
  obsRoot μ w L x y ^ 2

theorem obsCoupling_nonneg (μ : Y → ℝ) (w : Y → E) (L : ℝ) (x y : Y) :
    0 ≤ obsCoupling μ w L x y :=
  sq_nonneg _

theorem obsRoot_posSemidef (μ : Y → ℝ) (w : Y → E) (L : ℝ) : (obsRoot μ w L).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)

theorem obsRoot_transpose (μ : Y → ℝ) (w : Y → E) (L : ℝ) : (obsRoot μ w L)ᵀ = obsRoot μ w L := by
  have h := (obsRoot_posSemidef μ w L).1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

theorem obsRoot_comm (μ : Y → ℝ) (w : Y → E) (L : ℝ) (x y : Y) :
    obsRoot μ w L x y = obsRoot μ w L y x := by
  conv_lhs => rw [← obsRoot_transpose μ w L]
  rfl

/-- The coupling is symmetric. -/
theorem obsCoupling_comm (μ : Y → ℝ) (w : Y → E) (L : ℝ) (x y : Y) :
    obsCoupling μ w L x y = obsCoupling μ w L y x := by
  rw [obsCoupling, obsCoupling, obsRoot_comm]

variable [InnerProductSpace ℝ E]

omit [DecidableEq Y] in
theorem obsKernel_nonneg (μ : Y → ℝ) (w : Y → E) {L : ℝ} (hL : 0 < L) : 0 ≤ obsKernel μ w L :=
  hadamard_nonneg (vecMulVec_self_nonneg _) (gaussGram_nonneg (by positivity) w)

theorem obsRoot_mul_self (μ : Y → ℝ) (w : Y → E) {L : ℝ} (hL : 0 < L) :
    obsRoot μ w L * obsRoot μ w L = obsKernel μ w L :=
  CFC.sqrt_mul_sqrt_self _ (obsKernel_nonneg μ w hL)

/-- **The marginal identity**: `∑_y π_xy = (R²)_xx = K_xx = μ_x`. -/
theorem sum_obsCoupling {μ : Y → ℝ} (w : Y → E) {L : ℝ} (hL : 0 < L) {x : Y} (hμ : 0 ≤ μ x) :
    ∑ y, obsCoupling μ w L x y = μ x := by
  have h := congrFun (congrFun (obsRoot_mul_self μ w hL) x) x
  rw [Matrix.mul_apply, obsKernel_apply, sub_self, norm_zero, Real.mul_self_sqrt hμ] at h
  simp only [obsCoupling, sq]
  rw [← (by simpa using h : ∑ y, obsRoot μ w L x y * obsRoot μ w L y x = μ x)]
  exact Finset.sum_congr rfl fun y _ => by rw [obsRoot_comm μ w L y x]

/-- The other marginal is `μ` as well. -/
theorem sum_obsCoupling_left {μ : Y → ℝ} (w : Y → E) {L : ℝ} (hL : 0 < L) {y : Y}
    (hμ : 0 ≤ μ y) : ∑ x, obsCoupling μ w L x y = μ y := by
  rw [← sum_obsCoupling w hL hμ]
  exact Finset.sum_congr rfl fun x _ => obsCoupling_comm μ w L x y

/-- For a probability law `μ` the coupling is a probability law on pairs. -/
theorem isLaw_obsCoupling {μ : Y → ℝ} (hμ : IsLaw μ) (w : Y → E) {L : ℝ} (hL : 0 < L) :
    IsLaw fun p : Y × Y => obsCoupling μ w L p.1 p.2 := by
  refine ⟨fun p => obsCoupling_nonneg μ w L p.1 p.2, ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [sum_obsCoupling w hL (hμ.1 _)]
  exact hμ.2

end Coupling

/-! ### The conditional-variance inequality -/

section Variance

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {ι J : Type*} [Fintype ι] [Fintype J]

omit [Fintype Y] [DecidableEq Y] [Fintype J] in
theorem euclideanSpace_inner_eq_sum (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫_ℝ = ∑ k, x k * y k := by
  simp [PiLp.inner_apply, mul_comm]

/-- The contraction `X(u, ·, ·)` of the tensor `X = ∑_j c_j g_j^{⊗3}`, as a matrix:
`X(u, ·, ·)_{kl} = ∑_j c_j ⟨g_j, u⟩ (g_j)_k (g_j)_l`. Its sum of squared entries is
`‖X(u, ·, ·)‖_HS²`. -/
noncomputable def cubicContract (c : J → ℝ) (g : J → EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  of fun k l => ∑ j, c j * ⟪g j, u⟫_ℝ * (g j k * g j l)

omit [Fintype Y] [DecidableEq Y] in
theorem cubicContract_apply (c : J → ℝ) (g : J → EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι)
    (k l : ι) : cubicContract c g u k l = ∑ j, c j * ⟪g j, u⟫_ℝ * (g j k * g j l) := rfl

omit [Fintype Y] [DecidableEq Y] in
theorem cubicContract_neg (c : J → ℝ) (g : J → EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι) :
    cubicContract c g (-u) = -cubicContract c g u := by
  ext k l
  simp [cubicContract_apply, inner_neg_right]

omit [Fintype Y] [DecidableEq Y] in
/-- `⟨X(v, ·, ·), u ⊗ u⟩ = ∑_j c_j ⟨g_j, v⟩ ⟨g_j, u⟩²`. -/
theorem sum_cubicContract_mul (c : J → ℝ) (g : J → EuclideanSpace ℝ ι)
    (v u : EuclideanSpace ℝ ι) :
    ∑ k, ∑ l, cubicContract c g v k l * (u k * u l) =
      ∑ j, c j * ⟪g j, v⟫_ℝ * ⟪g j, u⟫_ℝ ^ 2 := by
  simp only [cubicContract_apply, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [euclideanSpace_inner_eq_sum (g j) u, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- **The conditional-variance inequality, as a mean squared difference.** Let `μ` be nonnegative
weights, `w_y ∈ ℝ^ι`, `L > 0`, and let `g_j` be vectors with `⟨g_j, w_y⟩ ∈ {0, 1}` for all `j`
and `y`. For all scalars `c_j` and every vector `m`, with `b = ∑_j c_j g_j` and
`X = ∑_j c_j g_j^{⊗3}`,
`∑_{xy} π_xy (⟨b, w_x⟩ - ⟨b, w_y⟩)² ≤ 4 L² ∑_y μ_y ‖X(w_y - m, ·, ·)‖_HS²`. -/
theorem sum_obsCoupling_sq_sub_le {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y)
    (w : Y → EuclideanSpace ℝ ι) {L : ℝ} (hL : 0 < L) (g : J → EuclideanSpace ℝ ι) (c : J → ℝ)
    (hg : ∀ j y, ⟪g j, w y⟫_ℝ = 0 ∨ ⟪g j, w y⟫_ℝ = 1) (m : EuclideanSpace ℝ ι) :
    ∑ x, ∑ y, obsCoupling μ w L x y *
        (⟪∑ j, c j • g j, w x⟫_ℝ - ⟪∑ j, c j • g j, w y⟫_ℝ) ^ 2 ≤
      4 * L ^ 2 * ∑ y, μ y * ∑ k, ∑ l, cubicContract c g (w y - m) k l ^ 2 := by
  set a : ℝ := 1 / (2 * L) with ha
  have ha0 : 0 < a := by positivity
  set R := obsRoot μ w L with hRdef
  set K := obsKernel μ w L with hKdef
  have hR : R.PosSemidef := obsRoot_posSemidef μ w L
  have hRR : R * R = K := obsRoot_mul_self μ w hL
  set f : Y → ℝ := fun y => ⟪∑ j, c j • g j, w y⟫_ℝ with hfdef
  have hf : ∀ y, f y = ∑ j, c j * ⟪g j, w y⟫_ℝ := fun y => by
    simp [hfdef, sum_inner, inner_smul_left]
  set Bm : Y → Matrix ι ι ℝ := fun y => cubicContract c g (m - w y) with hBm
  set q : Y → Y → ℝ := fun y x => ∑ k, ∑ l, Bm y k l * ((w x - w y) k * (w x - w y) l) with hqdef
  have hq : ∀ y x, q y x =
      ∑ j, c j * ⟪g j, m - w y⟫_ℝ * (⟪g j, w x⟫_ℝ - ⟪g j, w y⟫_ℝ) ^ 2 := fun y x => by
    simp only [hqdef, hBm]
    rw [sum_cubicContract_mul]
    simp only [inner_sub_right]
  set κ : Y → ℝ := fun y => (∑ k, ∑ l, Bm y k l ^ 2) / (2 * a ^ 2) with hκ
  have hκ0 : ∀ y, 0 ≤ κ y := fun y => by positivity
  -- each column of `H` is below the kernel
  have hcol : ∀ y, vecMulVec (fun x => K x y * q y x) (fun x => K x y * q y x) ≤
      (μ y * κ y) • K := by
    intro y
    have h1 := vecMulVec_le_gaussGram_quadratic ha0 w (w y) (Bm y)
    have h2 := hadamard_le_hadamard_left (vecMulVec_self_nonneg fun x => √(μ x)) h1
    have h3 := smul_le_smul_of_le (hμ y) h2
    convert h3 using 1
    · ext x x'
      simp only [vecMulVec_apply, hadamard_apply, Matrix.smul_apply, smul_eq_mul, hKdef,
        obsKernel, gaussGram_apply, ← ha, hqdef]
      have hy := Real.mul_self_sqrt (hμ y)
      generalize √(μ y) = sy at hy ⊢
      rw [← hy]
      ring
    · rw [hKdef, obsKernel, hadamard_smul, smul_smul]
  choose e he1 he2 using fun y => exists_mulVec_eq_of_vecMulVec_le_sq hR.1
    (mul_nonneg (hμ y) (hκ0 y)) (by rw [hRR]; exact hcol y)
  set Em : Matrix Y Y ℝ := of fun x y => e y x with hEm
  have hRE : ∀ x y, (R * Em) x y = K x y * q y x := fun x y => congrFun (he1 y) x
  have hsymm : (R * R * diagonal f + R * Em)ᵀ = R * R * diagonal f + R * Em := by
    ext x y
    rw [transpose_apply, Matrix.add_apply, Matrix.add_apply, hRE, hRE, hRR, mul_diagonal,
      mul_diagonal, hKdef, obsKernel_comm μ w L y x, ← mul_add, ← mul_add]
    congr 1
    rw [hf, hf, hq, hq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [inner_sub_right]
    rcases hg j x with h | h <;> rcases hg j y with h' | h' <;> rw [h, h'] <;> ring
  have hcomm := sum_sq_commutator_le hR (diagonal_transpose f) hsymm
  have hL1 : ∀ x y, (R * diagonal f - diagonal f * R) x y ^ 2 =
      obsCoupling μ w L x y * (f x - f y) ^ 2 := fun x y => by
    rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, obsCoupling, ← hRdef]
    ring
  have hE : ∑ x, ∑ y, Em x y ^ 2 = ∑ y, e y ⬝ᵥ e y := by
    rw [Finset.sum_comm]
    simp [hEm, dotProduct, sq]
  simp only [hL1, hE] at hcomm
  refine hcomm.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  refine (mul_le_mul_of_nonneg_left (he2 y) zero_le_two).trans (le_of_eq ?_)
  have hneg : ∀ k l, Bm y k l ^ 2 = cubicContract c g (w y - m) k l ^ 2 := fun k l => by
    rw [show Bm y = cubicContract c g (m - w y) from rfl, ← neg_sub (w y) m, cubicContract_neg,
      Matrix.neg_apply, neg_sq]
  simp only [hκ, hneg, ha]
  field_simp
  ring

/-- **Simultaneous conditional-variance bounds, Part (b), for the auxiliary channel.** With the
joint weights `Pr[Y = x, Z = y] = π_xy`, for every finite family `g_j` with
`⟨g_j, w_y⟩ ∈ {0, 1}`, all scalars `c_j` and every vector `m`:
`E[Var(⟨b, w_Y⟩ ∣ Z)] ≤ 4 L² E[‖X(w_Y - m, ·, ·)‖_HS²]`, where `b = ∑_j c_j g_j` and
`X = ∑_j c_j g_j^{⊗3}`. -/
theorem condVar_obsCoupling_le {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y)
    (w : Y → EuclideanSpace ℝ ι) {L : ℝ} (hL : 0 < L) (g : J → EuclideanSpace ℝ ι) (c : J → ℝ)
    (hg : ∀ j y, ⟪g j, w y⟫_ℝ = 0 ∨ ⟪g j, w y⟫_ℝ = 1) (m : EuclideanSpace ℝ ι) :
    condVar (obsCoupling μ w L) (fun y => ⟪∑ j, c j • g j, w y⟫_ℝ) ≤
      4 * L ^ 2 * ∑ y, μ y * ∑ k, ∑ l, cubicContract c g (w y - m) k l ^ 2 := by
  refine (condVar_le (obsCoupling_nonneg μ w L) _ fun z => ⟪∑ j, c j • g j, w z⟫_ℝ).trans ?_
  rw [Finset.sum_comm]
  exact sum_obsCoupling_sq_sub_le hμ w hL g c hg m

end Variance

/-! ### Scaling, and the observation with bins -/

section Bins

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Type*} [NormedAddCommGroup E]

omit [Fintype Y] [DecidableEq Y] in
theorem obsKernel_smul {s : ℝ} (hs : 0 ≤ s) (μ : Y → ℝ) (w : Y → E) (L : ℝ) :
    obsKernel (fun y => s * μ y) w L = s • obsKernel μ w L := by
  ext x y
  simp only [obsKernel_apply, Matrix.smul_apply, smul_eq_mul, Real.sqrt_mul hs]
  have h := Real.mul_self_sqrt hs
  generalize √s = t at h ⊢
  rw [← h]
  ring

variable [InnerProductSpace ℝ E]

theorem obsRoot_smul {s : ℝ} (hs : 0 ≤ s) (μ : Y → ℝ) (w : Y → E) {L : ℝ} (hL : 0 < L) :
    obsRoot (fun y => s * μ y) w L = √s • obsRoot μ w L := by
  rw [obsRoot, obsKernel_smul hs]
  refine CFC.sqrt_unique ?_ (smul_nonneg_of_nonneg (Real.sqrt_nonneg s) (CFC.sqrt_nonneg _))
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hs, obsRoot_mul_self μ w hL]

/-- **Scaling.** Multiplying the weights by `s ≥ 0` multiplies the coupling by `s`. So the
coupling of the weights `μ` restricted to an event `B` of mass `μ(B) > 0` is `μ(B)` times the
coupling of the conditional law `μ(· ∣ B)`. -/
theorem obsCoupling_smul {s : ℝ} (hs : 0 ≤ s) (μ : Y → ℝ) (w : Y → E) {L : ℝ} (hL : 0 < L)
    (x y : Y) : obsCoupling (fun y => s * μ y) w L x y = s * obsCoupling μ w L x y := by
  rw [obsCoupling, obsRoot_smul hs μ w hL, Matrix.smul_apply, smul_eq_mul, mul_pow,
    Real.sq_sqrt hs, obsCoupling]

/-- If `μ_x = 0` then `x` carries no mass under the coupling. -/
theorem obsCoupling_eq_zero_of_eq_zero {μ : Y → ℝ} (w : Y → E) {L : ℝ} (hL : 0 < L) {x : Y}
    (hx : μ x = 0) (y : Y) : obsCoupling μ w L x y = 0 := by
  have h := sum_obsCoupling w hL hx.ge
  rw [hx] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => obsCoupling_nonneg μ w L x y).1 h y
    (Finset.mem_univ y)

variable {β : Type*} [DecidableEq β]

omit [Fintype Y] [DecidableEq Y] in
/-- The weights `μ` restricted to the bin `b` of the partition `bin`. -/
def binWeight (bin : Y → β) (μ : Y → ℝ) (b : β) (y : Y) : ℝ :=
  if bin y = b then μ y else 0

omit [Fintype Y] [DecidableEq Y] in
theorem binWeight_nonneg (bin : Y → β) {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (b : β) (y : Y) :
    0 ≤ binWeight bin μ b y := by
  unfold binWeight
  split_ifs
  · exact hμ y
  · exact le_rfl

omit [Fintype Y] [DecidableEq Y] in
theorem sum_binWeight [Fintype β] (bin : Y → β) (μ : Y → ℝ) (y : Y) :
    ∑ b, binWeight bin μ b y = μ y := by
  simp [binWeight]

/-- **The observation `(B, Z_B)`.** `bin y` is the bin of `y`; the joint weights are
`Pr[Y = x, (B, Z_B) = (b, z)] = π^{(b)}_{xz}`, the coupling of the weights `μ` restricted to the
bin `b`. By `obsCoupling_smul` this is `Pr[B = b]` times the coupling built from the conditional
law of `Y` given `B = b`. -/
noncomputable def binCoupling (bin : Y → β) (μ : Y → ℝ) (w : Y → E) (L : ℝ) (x : Y)
    (p : β × Y) : ℝ :=
  obsCoupling (binWeight bin μ p.1) w L x p.2

omit [InnerProductSpace ℝ E] in
theorem binCoupling_nonneg (bin : Y → β) (μ : Y → ℝ) (w : Y → E) (L : ℝ) (x : Y) (p : β × Y) :
    0 ≤ binCoupling bin μ w L x p :=
  obsCoupling_nonneg _ w L x p.2

/-- The observation determines the bin of `Y`: there is no mass where `bin x ≠ b`. -/
theorem binCoupling_eq_zero_of_ne (bin : Y → β) (μ : Y → ℝ) (w : Y → E) {L : ℝ} (hL : 0 < L)
    {x : Y} {b : β} (hb : bin x ≠ b) (z : Y) : binCoupling bin μ w L x (b, z) = 0 :=
  obsCoupling_eq_zero_of_eq_zero w hL (by simp [binWeight, hb]) z

/-- The first marginal of the observation with bins is `μ`. -/
theorem sum_binCoupling [Fintype β] (bin : Y → β) {μ : Y → ℝ} (w : Y → E) {L : ℝ} (hL : 0 < L)
    {x : Y} (hμ : 0 ≤ μ x) : ∑ p, binCoupling bin μ w L x p = μ x := by
  rw [Fintype.sum_prod_type]
  have h : ∀ b, ∑ z, binCoupling bin μ w L x (b, z) = binWeight bin μ b x := fun b => by
    have h0 : 0 ≤ binWeight bin μ b x := by
      unfold binWeight
      split_ifs
      · exact hμ
      · exact le_rfl
    exact sum_obsCoupling (μ := binWeight bin μ b) w hL h0
  simp only [h, sum_binWeight]

/-- The second marginal: `Pr[(B, Z_B) = (b, z)] = μ_z` if `z` lies in the bin `b`, else `0`. -/
theorem sum_binCoupling_left (bin : Y → β) {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (w : Y → E) {L : ℝ}
    (hL : 0 < L) (b : β) (z : Y) :
    ∑ x, binCoupling bin μ w L x (b, z) = binWeight bin μ b z :=
  sum_obsCoupling_left w hL (binWeight_nonneg bin hμ b z)

/-- **Simultaneous conditional-variance bounds, Part (b).** For the observation `(B, Z_B)` built
from any partition `bin` of the points into finitely many bins: for every finite family `g_j`
with `⟨g_j, w_y⟩ ∈ {0, 1}`, all scalars `c_j` and every vector `m`, with `b = ∑_j c_j g_j` and
`X = ∑_j c_j g_j^{⊗3}`,
`E[Var(⟨b, w_Y⟩ ∣ B, Z_B)] ≤ 4 L² E[‖X(w_Y - m, ·, ·)‖_HS²]`. -/
theorem condVar_binCoupling_le {ι J : Type*} [Fintype ι] [Fintype J] [Fintype β] (bin : Y → β)
    {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (w : Y → EuclideanSpace ℝ ι) {L : ℝ} (hL : 0 < L)
    (g : J → EuclideanSpace ℝ ι) (c : J → ℝ)
    (hg : ∀ j y, ⟪g j, w y⟫_ℝ = 0 ∨ ⟪g j, w y⟫_ℝ = 1) (m : EuclideanSpace ℝ ι) :
    condVar (binCoupling bin μ w L) (fun y => ⟪∑ j, c j • g j, w y⟫_ℝ) ≤
      4 * L ^ 2 * ∑ y, μ y * ∑ k, ∑ l, cubicContract c g (w y - m) k l ^ 2 := by
  refine (condVar_le (binCoupling_nonneg bin μ w L) _
    fun p => ⟪∑ j, c j • g j, w p.2⟫_ℝ).trans ?_
  rw [Fintype.sum_prod_type]
  have h : ∀ b, ∑ z, ∑ x, binCoupling bin μ w L x (b, z) *
      (⟪∑ j, c j • g j, w x⟫_ℝ - ⟪∑ j, c j • g j, w z⟫_ℝ) ^ 2 ≤
      4 * L ^ 2 * ∑ y, binWeight bin μ b y * ∑ k, ∑ l, cubicContract c g (w y - m) k l ^ 2 :=
    fun b => by
      rw [Finset.sum_comm]
      exact sum_obsCoupling_sq_sub_le (binWeight_nonneg bin hμ b) w hL g c hg m
  refine (Finset.sum_le_sum fun b _ => h b).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, sum_binWeight]

end Bins

end CommunicationComplexity.CubeRootRank
