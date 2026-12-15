import CommunicationComplexity.Bounds.CubeRootRank.PotentialBounds

/-!
# Evaluation vectors: the span representation and the bound `‖e(i)‖ ≤ n^{10}`

In Song–Zhang's lemma "A regular marginal law on the rows or columns of a sign matrix", Parts
(b)–(d) are about evaluation vectors `e(i) = (e_1(i), …, e_k(i))`, where each `e_j` is a real
function on the support `E` in the span of the functions obtained from the sign matrix by
fixing the opposite input, and `E_λ[e e^*] = I`. This file states and proves the three parts
for such vectors, for the minimizing pairs of `SupportMin.lean`.

## Setting

* `u : ι → m → ℤ` are the sign vectors in the chosen coordinates `m`. The coordinate functions
  are `i ↦ u_i(a)`, `a : m`.
* `spanEval u C i = C^T u_i` for a real `m × k` matrix `C`: its `j`-th component is
  `∑_a C_{a j} u_i(a)`, a real linear combination of the coordinate functions
  (`spanEval_apply`). Every `k`-tuple of functions in the span of the coordinate functions has
  this form.
* For a frame `F` of `E`, `F.evalMat C = S^{-T} L^T C`, with `L` the lattice basis. Then
  `e(i) = (F.evalMat C)^T z_i` on `E` (`SupportFrame.evalMat_transpose_mulVec_vec`): this is the
  paper's "choose `F` such that `e = F^* z`".

## Results

* `dotProduct_transpose_mulVec_le_of_floor`: if `η > 0`, `B ⪰ η I` and `G^T B G = I` then
  `‖G^T x‖² ≤ ‖x‖² / η`.
* For a minimizing pair `(E, lam)`, sign vectors in at most `N + 1` coordinates, `N ≥ 1000`,
  `ε = N^{-100}`, `ℓ = log(2N + 2)`, `1 ≤ V ≤ N`, a prior that is a probability law with
  positive weights, and evaluation vectors with `E_lam[e e^T] = I`:
  * `IsSupportMin.spanEval_dotProduct_le`: **Part (b)**, `‖e(i)‖² ≤ N^{20}` for `i ∈ E`;
  * `IsSupportMin.spanEval_variance_le`: **Part (c)**, `Var_lam(e^T A e) ≤ 4 V tr(A²)` for
    symmetric `A`;
  * `IsSupportMin.spanEval_trace_mul_sub_two_le`: **Part (d)**,
    `tr[Π (E_ρ[e e^T] - 2I)] ≤ 10 V KL(ρ ‖ lam)` for a law `ρ` on `E` and `0 ≤ Π ≤ I`.

## Differences from the paper, and what is not proved

* The paper's functions are obtained by fixing any opposite input. Here they are combinations
  of the coordinate functions of the chosen coordinates `m`. That the coordinates can be
  chosen, at most `n + 1` of them, so that every opposite input is covered is
  `exists_spanning_columns` in `RegularMarginal.lean`.
* Part (d) is stated with a test matrix `0 ≤ Π ≤ I` and the constant `10`; the paper's
  `tr[(E_ρ[e e^*] - 2I)₊]` is the case of the positive spectral projection, which is not
  formalized.
* "`n` sufficiently large" is `N ≥ 1000`, and `V` enters through `1 ≤ V ≤ N`; the paper's
  `V = n^{2/3} / 10^4` is at least one for `n ≥ 10^6`.
* The lemma is assembled into one existence statement in `RegularMarginal.lean`
  (`exists_isRegularMarginal`).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {ι m k : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype k]
  [DecidableEq k]

/-- The evaluation vector `e(i) = C^T u_i`: its `j`-th component is the combination
`∑_a C_{a j} u_i(a)` of the coordinate functions. -/
def spanEval (u : ι → m → ℤ) (C : Matrix m k ℝ) (i : ι) : k → ℝ :=
  Cᵀ *ᵥ castVec (u i)

omit [Fintype ι] [DecidableEq ι] [DecidableEq m] [Fintype k] [DecidableEq k] in
theorem spanEval_def (u : ι → m → ℤ) (C : Matrix m k ℝ) (i : ι) :
    spanEval u C i = Cᵀ *ᵥ castVec (u i) := rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq m] [Fintype k] [DecidableEq k] in
theorem spanEval_apply (u : ι → m → ℤ) (C : Matrix m k ℝ) (i : ι) (j : k) :
    spanEval u C i j = ∑ a, C a j * (u i a : ℝ) := by
  simp [spanEval, mulVec, dotProduct, castVec]

omit [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] in
/-- If `η > 0`, `B ⪰ η I` and `G^T B G = I` then `‖G^T x‖² ≤ ‖x‖² / η`: from `η G^T G ⪯ G^T B G = I`
and `G G^T ⪯ η⁻¹ I`. -/
theorem dotProduct_transpose_mulVec_le_of_floor {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} {η : ℝ} (hη : 0 < η)
    (hfloor : (B - η • (1 : Matrix n n ℝ)).PosSemidef) {G : Matrix n k ℝ}
    (hG : Gᵀ * B * G = 1) (x : n → ℝ) :
    (Gᵀ *ᵥ x) ⬝ᵥ (Gᵀ *ᵥ x) ≤ η⁻¹ * (x ⬝ᵥ x) := by
  have h1 := hfloor.conjTranspose_mul_mul_same G
  rw [conjTranspose_eq_transpose_of_trivial] at h1
  have e1 : Gᵀ * (B - η • (1 : Matrix n n ℝ)) * G = 1 - η • (Gᵀ * G) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hG, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [e1] at h1
  have h2 : (η⁻¹ • (1 : Matrix k k ℝ) - Gᵀ * G).PosSemidef := by
    have := h1.smul (inv_pos.2 hη).le
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hη.ne', one_smul] at this
  have h3 := (posSemidef_smul_one_sub_mul_transpose (inv_pos.2 hη).le h2).dotProduct_mulVec_nonneg x
  have e2 : x ⬝ᵥ (G * Gᵀ) *ᵥ x = (Gᵀ *ᵥ x) ⬝ᵥ (Gᵀ *ᵥ x) := by
    have := dotProduct_transpose_mul_self_mulVec Gᵀ x
    rw [transpose_transpose] at this
    rw [this]
    simp [dotProduct, sq]
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, e2] at h3
  linarith

/-! ### The span representation -/

namespace SupportFrame

variable {u : ι → m → ℤ} {E : Finset ι} (F : SupportFrame u E)

/-- The matrix `G = S^{-T} L^T C` with `e(i) = G^T z_i` on `E`, for the evaluation vectors
`e(i) = C^T u_i`. -/
noncomputable def evalMat (C : Matrix m k ℝ) : Matrix (Fin F.dim) k ℝ :=
  (F.S⁻¹)ᵀ * (castMat F.coords.basis)ᵀ * C

omit [Fintype ι] [DecidableEq m] [Fintype k] [DecidableEq k] in
/-- **The span representation.** On `E` the evaluation vector `e(i) = C^T u_i` is `G^T z_i`
for `G = F.evalMat C`. -/
theorem evalMat_transpose_mulVec_vec (C : Matrix m k ℝ) {i : ι} (hi : i ∈ E) :
    (F.evalMat C)ᵀ *ᵥ F.vec i = spanEval u C i := by
  have hSu : IsUnit F.S.det := F.det_S_ne_zero.isUnit
  have hb := F.coords.basis_mulVec_coord ⟨i, hi⟩
  rw [F.vec_of_mem hi, evalMat, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hSu, Matrix.mul_one, ← mulVec_mulVec, castMat_mulVec, hb,
    spanEval_def]

omit [Fintype ι] [DecidableEq m] [Fintype k] [DecidableEq k] in
theorem evalMat_transpose_mulVec_vec_coe (C : Matrix m k ℝ) (i : E) :
    (F.evalMat C)ᵀ *ᵥ F.vec i = spanEval u C i :=
  F.evalMat_transpose_mulVec_vec C i.2

omit [Fintype ι] [DecidableEq m] [Fintype k] [DecidableEq k] in
/-- The second moment of the evaluation vectors under weights on `E` is `G^T B G`. -/
theorem evalMat_mul_moment_mul (C : Matrix m k ℝ) (rho : E → ℝ) :
    (F.evalMat C)ᵀ * moment rho (fun i : E => F.vec i) * F.evalMat C =
      moment rho fun i : E => spanEval u C i := by
  have h := mul_moment_mul_transpose (F.evalMat C)ᵀ rho fun i : E => F.vec i
  rw [transpose_transpose] at h
  rw [h]
  simp only [evalMat_transpose_mulVec_vec_coe]

end SupportFrame

/-! ### Parts (b), (c), (d) for evaluation vectors -/

namespace IsSupportMin

variable {u : ι → m → ℤ} {Fr : ∀ E : Finset ι, E.Nonempty → SupportFrame u E} {π : ι → ℝ}
  {V ε ℓ : ℝ} {E : Finset ι} {hE : E.Nonempty} {lam : ι → ℝ}

/-- **Part (b), the evaluation bound.** Sign vectors in at most `N + 1` coordinates,
`N ≥ 1000`, `ε = N^{-100}`, `ℓ = log(2N + 2)`, `1 ≤ V ≤ N`, a prior that is a probability law
with positive weights, a minimizing pair `(E, lam)`, and evaluation vectors `e(i) = C^T u_i`
with `E_lam[e e^T] = I`. Then `‖e(i)‖² ≤ N^{20}`, that is `‖e(i)‖ ≤ N^{10}`, for `i ∈ E`. -/
theorem spanEval_dotProduct_le {N : ℕ} (hN : 1000 ≤ N) (hcard : Fintype.card m ≤ N + 1)
    (hε : ε = (N : ℝ)⁻¹ ^ 100) (hℓ : ℓ = Real.log (2 * N + 2)) (hπ : ∀ i, 0 < π i)
    (hπ1 : ∑ i, π i = 1) (hV : 1 ≤ V) (hVN : V ≤ N) (hsign : ∀ i a, |u i a| ≤ 1)
    (g : IsSupportMin Fr π V ε ℓ E hE lam) (C : Matrix m k ℝ)
    (hC : moment (fun i : E => lam i) (fun i : E => spanEval u C i) = 1) {i : ι} (hi : i ∈ E) :
    spanEval u C i ⬝ᵥ spanEval u C i ≤ (N : ℝ) ^ 20 := by
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hη : (0 : ℝ) < (N : ℝ)⁻¹ ^ 16 := by positivity
  have hfloor := g.posSemidef_moment_sub_of_sign hN hcard hε rfl hℓ hπ hπ1 hV hVN hsign
  have hG : ((Fr E hE).evalMat C)ᵀ * moment lam (Fr E hE).vec * (Fr E hE).evalMat C = 1 := by
    rw [moment_restrict g.2.1, (Fr E hE).evalMat_mul_moment_mul C, hC]
  have h := dotProduct_transpose_mulVec_le_of_floor (B := moment lam (Fr E hE).vec)
    (G := (Fr E hE).evalMat C) hη hfloor hG ((Fr E hE).vec i)
  rw [(Fr E hE).evalMat_transpose_mulVec_vec C hi] at h
  have hz := (Fr E hE).vec_dotProduct_vec_le i
  have hd : ((Fr E hE).dim : ℝ) ≤ N + 1 := by
    exact_mod_cast (Fr E hE).dim_le_card.trans hcard
  have e : ((N : ℝ)⁻¹ ^ 16)⁻¹ = (N : ℝ) ^ 16 := by rw [inv_pow, inv_inv]
  rw [e] at h
  have h16 : (0 : ℝ) ≤ (N : ℝ) ^ 16 := by positivity
  calc spanEval u C i ⬝ᵥ spanEval u C i
      ≤ (N : ℝ) ^ 16 * ((Fr E hE).vec i ⬝ᵥ (Fr E hE).vec i) := h
    _ ≤ (N : ℝ) ^ 16 * (N + 1) := mul_le_mul_of_nonneg_left (hz.trans hd) h16
    _ ≤ (N : ℝ) ^ 16 * (N : ℝ) ^ 4 := by
        refine mul_le_mul_of_nonneg_left ?_ h16
        have h2 : (N : ℝ) * 1000 ^ 3 ≤ (N : ℝ) * (N : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hNr 3) hN0.le
        nlinarith
    _ = (N : ℝ) ^ 20 := by ring

/-- **Part (c), the variance bound**, for evaluation vectors `e(i) = C^T u_i` with
`E_lam[e e^T] = I` and a symmetric `A`: `Var_lam(e^T A e) ≤ 4 V tr(A²)`. The hypotheses are
those of `spanEval_dotProduct_le`. -/
theorem spanEval_variance_le {N : ℕ} (hN : 1000 ≤ N) (hcard : Fintype.card m ≤ N + 1)
    (hε : ε = (N : ℝ)⁻¹ ^ 100) (hℓ : ℓ = Real.log (2 * N + 2)) (hπ : ∀ i, 0 < π i)
    (hπ1 : ∑ i, π i = 1) (hV : 1 ≤ V) (hVN : V ≤ N) (hsign : ∀ i a, |u i a| ≤ 1)
    (g : IsSupportMin Fr π V ε ℓ E hE lam) (C : Matrix m k ℝ)
    (hC : moment (fun i : E => lam i) (fun i : E => spanEval u C i) = 1) (A : Matrix k k ℝ)
    (hA : Aᵀ = A) :
    ∑ i : E, lam i * (spanEval u C i ⬝ᵥ A *ᵥ spanEval u C i -
        ∑ j : E, lam j * (spanEval u C j ⬝ᵥ A *ᵥ spanEval u C j)) ^ 2 ≤
      4 * V * (A * A).trace := by
  have hG : ((Fr E hE).evalMat C)ᵀ *
      moment (fun i : E => lam i) (fun i : E => (Fr E hE).vec i) * (Fr E hE).evalMat C = 1 := by
    rw [(Fr E hE).evalMat_mul_moment_mul C, hC]
  have h := g.variance_le hN hcard hε hℓ hπ hπ1.le (by linarith) hVN
    (g.klSum_le_sq hN hcard hε hℓ hπ hπ1 hV hsign) ((Fr E hE).evalMat C) hG A hA
  simpa only [evalQuad_def, SupportFrame.evalMat_transpose_mulVec_vec_coe] using h

/-- **Part (d)**, for evaluation vectors `e(i) = C^T u_i` with `E_lam[e e^T] = I`, a law `ρ`
on `E` and a matrix `0 ≤ Π ≤ I`: `tr[Π (E_ρ[e e^T] - 2I)] ≤ 10 V KL(ρ ‖ lam)`. The hypotheses
are those of `spanEval_dotProduct_le`. -/
theorem spanEval_trace_mul_sub_two_le {N : ℕ} (hN : 1000 ≤ N)
    (hcard : Fintype.card m ≤ N + 1) (hε : ε = (N : ℝ)⁻¹ ^ 100)
    (hℓ : ℓ = Real.log (2 * N + 2)) (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) (hV : 1 ≤ V)
    (hVN : V ≤ N) (hsign : ∀ i a, |u i a| ≤ 1) (g : IsSupportMin Fr π V ε ℓ E hE lam)
    (C : Matrix m k ℝ)
    (hC : moment (fun i : E => lam i) (fun i : E => spanEval u C i) = 1) {rho : E → ℝ}
    (hrho : IsLaw rho) (Pi : Matrix k k ℝ) (hP0 : Pi.PosSemidef) (hP1 : (1 - Pi).PosSemidef) :
    (Pi * (moment rho (fun i : E => spanEval u C i) - (2 : ℝ) • (1 : Matrix k k ℝ))).trace ≤
      10 * V * klSum rho (fun i : E => lam i) := by
  have hG : ((Fr E hE).evalMat C)ᵀ *
      moment (fun i : E => lam i) (fun i : E => (Fr E hE).vec i) * (Fr E hE).evalMat C = 1 := by
    rw [(Fr E hE).evalMat_mul_moment_mul C, hC]
  have h := g.trace_mul_sub_two_le hN hcard hε hℓ hπ hπ1.le (by linarith) hVN
    (g.klSum_le_sq hN hcard hε hℓ hπ hπ1 hV hsign) ((Fr E hE).evalMat C) hG hrho Pi hP0 hP1
  rwa [(Fr E hE).evalMat_mul_moment_mul C] at h

end IsSupportMin

end CommunicationComplexity.CubeRootRank
