import CommunicationComplexity.Bounds.CubeRootRank.GaussianGram
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Changing the support in the preparation lemma

The first early prototype of `docs/plans/CUBE_ROOT_RANK_PLAN.md`. In the proof of the lemma
"A regular marginal law on the rows or columns of a sign matrix", Song–Zhang attach to each
candidate support `E` a potential `Φ(E) = log det(d A_E) + 6 d ℓ`. Here `d` is the dimension
of the span of the vectors indexed by `E`, the vectors are written in coordinates `v_i` for a
basis of their integer span, and `A_E` maximizes the determinant of the second moment
`∑ τ_i v_i v_i^T` over probability laws `τ` on `E`. For `E' ⊆ E` with span of dimension
`w = d - l` the paper proves

`Φ(E) - Φ(E') ≥ 6 l ℓ + w log(d / w) - log det₊(C)`,

where `C` is the maximizing moment of `E'` in the normalized coordinates of `E`. This file
proves that inequality (`phi_sub_phi_ge`, and `LatticeCoords.phi_sub_phi_ge` in lattice
coordinates).

* `moment τ v` is the second moment; `IsDetMax v A` says that `A` is a second moment of a
  probability law and has the largest determinant among them. A maximizer exists
  (`exists_isDetMax`), is positive definite when the vectors span (`IsDetMax.posDef`), and
  satisfies the first-variation bound `v_i^T A⁻¹ v_i ≤ d` (`IsDetMax.dotProduct_inv_mulVec_le`),
  which is the paper's `‖z_i‖² ≤ d` for `z_i = A^{-1/2} v_i`.
* `one_le_det_compress_mul`: for an integer matrix `T` with independent columns and integer
  vectors `v_i` that span and satisfy the first-variation bound for a positive definite `A`,
  `det(T^T A⁻¹ T) · d^l · det A ≥ 1`. As in the paper, `T` is extended by `l` of the `v_i` to
  a square integer matrix, whose determinant is a nonzero integer. Each added column
  multiplies the Gram determinant by at most `v_i^T A⁻¹ v_i ≤ d` (a Schur complement,
  `det_fromCols_gram_le`).
* `LatticeCoords u κ` records a basis, indexed by `κ`, of the integer span of a finite family
  `u` of integer vectors, with the coordinates of each `u i`. Such coordinates exist
  (`exists_latticeCoords`), the basis is independent over `ℝ`, and `κ` has the dimension of the
  real span (`LatticeCoords.card_eq_finrank`). For a subfamily `u ∘ f` the two coordinate
  systems are related by an integer matrix `T` with independent columns
  (`LatticeCoords.exists_transition`): this is the paper's "lattice basis for `E'`, in the
  lattice coordinates of `E`".

## The determinant `det₊(C)`

In the paper `C = A^{-1/2} T A' T^T A^{-1/2}`, with `A = A_E`, `A' = A_{E'}`, and `det₊(C)` is
the product of its positive eigenvalues. Its nonzero eigenvalues are those of the `w × w`
matrix `W = A'^{1/2} T^T A⁻¹ T A'^{1/2}`, so `det₊(C) = det(T^T A⁻¹ T) det A'`, as the paper
notes. The statements here use the right-hand side; the eigenvalue identification is not
formalized. The sum `∑_{c > 0} (c - 1 - log c)` over the positive eigenvalues of `C` is
`tr W - w - log det W`, and `tr W = tr(T^T A⁻¹ T A')`; the paper's second lower bound is
`LatticeCoords.phi_sub_phi_ge_trace` in this form.

## Out of scope

The bounds `0 ≤ Φ(E) ≤ 8 d ℓ`, uniqueness of the maximizing moment, the eigenvalue form of
`det₊(C)`, the variations at the optimizing weights, the spectral floor, and parts (a)–(d) of
the lemma. Independence of `Φ` from the choice of lattice basis is not needed: the theorems
hold for every choice. The variational core on a fixed support is in `MarginalVariation.lean`.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {ι n κ : Type*}

/-! ### Second moments -/

/-- The second moment `∑ τ_i v_i v_i^T` of the vectors `v` under the weights `τ`. -/
noncomputable def moment [Fintype ι] (τ : ι → ℝ) (v : ι → n → ℝ) : Matrix n n ℝ :=
  ∑ i, τ i • vecMulVec (v i) (v i)

theorem moment_def [Fintype ι] (τ : ι → ℝ) (v : ι → n → ℝ) :
    moment τ v = ∑ i, τ i • vecMulVec (v i) (v i) := rfl

theorem dotProduct_moment_mulVec [Fintype ι] [Fintype n] (τ : ι → ℝ) (v : ι → n → ℝ)
    (x : n → ℝ) : x ⬝ᵥ moment τ v *ᵥ x = ∑ i, τ i * (x ⬝ᵥ v i) ^ 2 := by
  simp only [moment, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul,
    dotProduct_vecMulVec_mulVec, smul_eq_mul]

theorem isHermitian_moment [Fintype ι] (τ : ι → ℝ) (v : ι → n → ℝ) :
    (moment τ v).IsHermitian := by
  ext a b
  simp [moment, Matrix.sum_apply, vecMulVec_apply, mul_comm]

theorem posSemidef_moment [Fintype ι] [Fintype n] {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (v : ι → n → ℝ) : (moment τ v).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_moment τ v) fun x => ?_
  simp only [star_trivial, dotProduct_moment_mulVec]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hτ i) (sq_nonneg _)

theorem posDef_moment [Fintype ι] [Fintype n] {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {v : ι → n → ℝ} (hv : Submodule.span ℝ (Set.range v) = ⊤) : (moment τ v).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_moment τ v) fun x hx => ?_
  simp only [star_trivial, dotProduct_moment_mulVec]
  have h0 : ∀ i ∈ Finset.univ, 0 ≤ τ i * (x ⬝ᵥ v i) ^ 2 := fun i _ =>
    mul_nonneg (hτ i).le (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg h0) fun h => hx ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h.symm
  have h2 : ∀ i, x ⬝ᵥ v i = 0 := fun i => by
    have := h1 i (Finset.mem_univ i)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hτ i).ne'
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
  have h3 : ∀ y ∈ Submodule.span ℝ (Set.range v), x ⬝ᵥ y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h2 i
    | zero => simp
    | add y z _ _ hy hz => rw [dotProduct_add, hy, hz, add_zero]
    | smul c y _ hy => rw [dotProduct_smul, hy, smul_zero]
  exact dotProduct_self_eq_zero.1 (h3 x (hv ▸ Submodule.mem_top))

theorem moment_add [Fintype ι] (τ σ : ι → ℝ) (v : ι → n → ℝ) :
    moment (τ + σ) v = moment τ v + moment σ v := by
  simp [moment, add_smul, Finset.sum_add_distrib]

theorem moment_smul [Fintype ι] (c : ℝ) (τ : ι → ℝ) (v : ι → n → ℝ) :
    moment (c • τ) v = c • moment τ v := by
  simp [moment, Finset.smul_sum, smul_smul]

theorem moment_single [Fintype ι] [DecidableEq ι] (i : ι) (v : ι → n → ℝ) :
    moment (Pi.single i 1) v = vecMulVec (v i) (v i) := by
  rw [moment, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem trace_mul_moment [Fintype ι] [Fintype n] (N : Matrix n n ℝ) (τ : ι → ℝ)
    (v : ι → n → ℝ) : (N * moment τ v).trace = ∑ i, τ i * (v i ⬝ᵥ N *ᵥ v i) := by
  have h : ∀ y : n → ℝ, (N * vecMulVec y y).trace = y ⬝ᵥ N *ᵥ y := by
    intro y
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct,
      mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp [moment, Matrix.mul_sum, Matrix.trace_sum, h]

/-! ### The determinant maximizer -/

/-- `τ` is a probability law on the index set: nonnegative weights of total mass one. -/
def IsLaw [Fintype ι] (τ : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ τ i) ∧ ∑ i, τ i = 1

theorem isLaw_single [Fintype ι] [DecidableEq ι] (i : ι) : IsLaw (Pi.single i (1 : ℝ)) := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem isCompact_setOf_isLaw [Fintype ι] : IsCompact {τ : ι → ℝ | IsLaw τ} := by
  have hsub : {τ : ι → ℝ | IsLaw τ} ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
    intro τ hτ i _
    refine ⟨hτ.1 i, ?_⟩
    rw [← hτ.2]
    exact Finset.single_le_sum (fun j _ => hτ.1 j) (Finset.mem_univ i)
  refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {τ : ι → ℝ | ∀ i, 0 ≤ τ i} := by
    have : {τ : ι → ℝ | ∀ i, 0 ≤ τ i} = ⋂ i, {τ : ι → ℝ | 0 ≤ τ i} := by ext; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {τ : ι → ℝ | ∑ i, τ i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

/-- `A` is the second moment of a probability law on the index set and no probability law has
a second moment of larger determinant. -/
def IsDetMax [Fintype ι] [Fintype n] [DecidableEq n] (v : ι → n → ℝ) (A : Matrix n n ℝ) :
    Prop :=
  ∃ τ, IsLaw τ ∧ A = moment τ v ∧ ∀ σ, IsLaw σ → (moment σ v).det ≤ A.det

/-- A determinant-maximizing second moment exists (the simplex is compact). -/
theorem exists_isDetMax [Fintype ι] [Nonempty ι] [Fintype n] [DecidableEq n]
    (v : ι → n → ℝ) : ∃ A, IsDetMax v A := by
  classical
  have hc : Continuous fun τ : ι → ℝ => (moment τ v).det :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).matrix_det
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨τ, hτ, hmax⟩ := isCompact_setOf_isLaw.exists_isMaxOn
    ⟨_, isLaw_single i⟩ hc.continuousOn
  exact ⟨moment τ v, τ, hτ, rfl, fun σ hσ => hmax hσ⟩

/-- When the vectors span, a determinant maximizer is positive definite. -/
theorem IsDetMax.posDef [Fintype ι] [Fintype n] [DecidableEq n] {v : ι → n → ℝ}
    {A : Matrix n n ℝ} (h : IsDetMax v A) (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    A.PosDef := by
  obtain ⟨τ, hτ, rfl, hmax⟩ := h
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have := hτ.2
    simp at this
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hσ : IsLaw fun _ : ι => (Fintype.card ι : ℝ)⁻¹ :=
    ⟨fun _ => (inv_pos.2 hcard).le, by simp [hcard.ne']⟩
  have hpos := (posDef_moment (τ := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (fun _ => inv_pos.2 hcard) hv).det_pos
  have hdet : 0 < (moment τ v).det := hpos.trans_le (hmax _ hσ)
  exact (posSemidef_moment hτ.1 v).posDef_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 hdet.ne'.isUnit)

/-- The matrix determinant lemma for a symmetric rank-one update. -/
theorem det_add_smul_vecMulVec [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A.det) (s : ℝ) (y : n → ℝ) :
    (A + s • vecMulVec y y).det = A.det * (1 + s * (y ⬝ᵥ A⁻¹ *ᵥ y)) := by
  have h : s • vecMulVec y y = replicateCol Unit (s • y) * replicateRow Unit y := by
    ext a b
    simp [vecMulVec_apply, Matrix.mul_apply, mul_assoc]
  rw [h, det_add_replicateCol_mul_replicateRow hA, det_unique (n := Unit)]
  congr 1
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateRow_apply,
    replicateCol_apply, Pi.smul_apply, smul_eq_mul,
    dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, add_right_inj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The scalar first-variation step: if `(1 - t)^d (1 + t q / (1 - t)) ≤ 1` for all
`t ∈ (0, 1)`, then `q ≤ d`. -/
theorem le_of_forall_pow_mul_le (d : ℕ) {q : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) ^ d * (1 + t / (1 - t) * q) ≤ 1) : q ≤ d := by
  by_contra hlt
  rw [not_le] at hlt
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : 0 < q := hd.trans_lt hlt
  set t : ℝ := (q - d) / (2 * (d + 1) * q) with ht
  have hden : 0 < 2 * ((d : ℝ) + 1) * q := by positivity
  have ht0 : 0 < t := div_pos (sub_pos.2 hlt) hden
  have htq : t * (2 * ((d : ℝ) + 1) * q) = q - d := by
    rw [ht]; field_simp
  have ht1 : t * (2 * ((d : ℝ) + 1)) ≤ 1 := by
    have : t * (2 * ((d : ℝ) + 1)) * q ≤ 1 * q := by
      have : t * (2 * ((d : ℝ) + 1)) * q = q - d := by rw [← htq]; ring
      linarith
    exact le_of_mul_le_mul_right this hq
  have htlt : t < 1 := by nlinarith
  have hdt : (d : ℝ) * t < 1 := by nlinarith
  have h1 := h t ht0 htlt
  have hb : 1 - (d : ℝ) * t ≤ (1 - t) ^ d := by
    have := one_add_mul_le_pow (a := -t) (by linarith) d
    simpa [sub_eq_add_neg] using this
  have h2 : 1 + t * q ≤ 1 + t / (1 - t) * q := by
    have : t ≤ t / (1 - t) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    nlinarith
  have h3 : (1 - (d : ℝ) * t) * (1 + t * q) ≤ 1 :=
    (mul_le_mul hb h2 (by positivity) (by positivity)).trans h1
  -- `t (q - d) ≤ d q t²`, while `d q t < q - d`
  have h4 : (d : ℝ) * q * t * (2 * ((d : ℝ) + 1)) = d * (q - d) := by
    rw [← htq]; ring
  have h5 : (d : ℝ) * q * t < q - d := by
    have h6 : (d : ℝ) * (q - d) < (q - d) * (2 * ((d : ℝ) + 1)) := by nlinarith
    rw [← h4] at h6
    exact lt_of_mul_lt_mul_right h6 (by positivity)
  nlinarith

/-- The first variation at a determinant maximizer: `v_i^T A⁻¹ v_i ≤ d`. In the paper this is
`‖z_i‖² ≤ d` for `z_i = A^{-1/2} v_i`. -/
theorem IsDetMax.dotProduct_inv_mulVec_le [Fintype ι] [Fintype n] [DecidableEq n]
    {v : ι → n → ℝ} {A : Matrix n n ℝ} (h : IsDetMax v A)
    (hv : Submodule.span ℝ (Set.range v) = ⊤) (i : ι) :
    v i ⬝ᵥ A⁻¹ *ᵥ v i ≤ Fintype.card n := by
  classical
  have hA := h.posDef hv
  obtain ⟨τ, hτ, rfl, hmax⟩ := h
  have hu : IsUnit (moment τ v).det := hA.det_pos.ne'.isUnit
  refine le_of_forall_pow_mul_le _ fun t ht0 ht1 => ?_
  have hσ : IsLaw ((1 - t) • τ + t • Pi.single i 1) := by
    refine ⟨fun j => ?_, ?_⟩
    · have := (isLaw_single (ι := ι) i).1 j
      have := hτ.1 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hτ.2]
  have h1 := hmax _ hσ
  have h2 : moment ((1 - t) • τ + t • Pi.single i 1) v =
      (1 - t) • (moment τ v + (t / (1 - t)) • vecMulVec (v i) (v i)) := by
    rw [moment_add, moment_smul, moment_smul, moment_single, smul_add, smul_smul,
      mul_div_cancel₀ _ (by linarith : (1 - t) ≠ 0)]
  rw [h2, det_smul, det_add_smul_vecMulVec hu] at h1
  have hpos := hA.det_pos
  have h3 : ((1 - t) ^ Fintype.card n * (1 + t / (1 - t) * (v i ⬝ᵥ (moment τ v)⁻¹ *ᵥ v i))) *
      (moment τ v).det ≤ 1 * (moment τ v).det := by linarith
  exact le_of_mul_le_mul_right h3 hpos

/-! ### Adding one column to a Gram determinant -/

/-- Appending a column `c` to `T` multiplies the determinant of the Gram matrix `T^T M T` by at
most `c^T M c` (the Schur complement of the old block is at most the new diagonal entry). -/
theorem det_fromCols_gram_le [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    {M : Matrix n n ℝ} (hM : M.PosDef) {T : Matrix n κ ℝ} (hT : Function.Injective T.mulVec)
    (c : n → ℝ) :
    ((fromCols T (replicateCol Unit c))ᵀ * M * fromCols T (replicateCol Unit c)).det ≤
      (Tᵀ * M * T).det * (c ⬝ᵥ M *ᵥ c) := by
  have hP : (Tᵀ * M * T).PosDef := by
    simpa using hM.conjTranspose_mul_mul_same hT
  have hu : IsUnit (Tᵀ * M * T).det := hP.det_pos.ne'.isUnit
  let : Invertible (Tᵀ * M * T) := invertibleOfIsUnitDet _ hu
  have hMt : Mᵀ = M := hM.1
  have hblock : (fromCols T (replicateCol Unit c))ᵀ * M * fromCols T (replicateCol Unit c) =
      fromBlocks (Tᵀ * M * T) (Tᵀ * M * replicateCol Unit c)
        ((replicateCol Unit c)ᵀ * M * T) ((replicateCol Unit c)ᵀ * M * replicateCol Unit c) := by
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]
  rw [hblock, det_fromBlocks₁₁, det_unique (n := Unit), invOf_eq_nonsing_inv]
  have hD : ((replicateCol Unit c)ᵀ * M * replicateCol Unit c) () () = c ⬝ᵥ M *ᵥ c := by
    simp [Matrix.mul_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hS : 0 ≤ ((replicateCol Unit c)ᵀ * M * T * (Tᵀ * M * T)⁻¹ *
      (Tᵀ * M * replicateCol Unit c)) () () := by
    have h1 : ((replicateCol Unit c)ᵀ * M * T) = (Tᵀ * M * replicateCol Unit c)ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hMt, Matrix.mul_assoc]
    have h2 := hP.inv.posSemidef.conjTranspose_mul_mul_same (Tᵀ * M * replicateCol Unit c)
    rw [conjTranspose_eq_transpose_of_trivial, ← h1] at h2
    exact h2.diag_nonneg
  rw [Matrix.sub_apply, hD]
  exact mul_le_mul_of_nonneg_left (by linarith) hP.det_pos.le

/-! ### The determinant comparison -/

/-- The real vector of an integer vector. -/
def castVec (x : n → ℤ) : n → ℝ := fun a => (x a : ℝ)

theorem castVec_apply (x : n → ℤ) (a : n) : castVec x a = (x a : ℝ) := rfl

/-- The real matrix of an integer matrix. -/
def castMat (T : Matrix n κ ℤ) : Matrix n κ ℝ := T.map fun z => (z : ℝ)

theorem castMat_apply (T : Matrix n κ ℤ) (a : n) (k : κ) : castMat T a k = (T a k : ℝ) := rfl

theorem castMat_mulVec [Fintype κ] (T : Matrix n κ ℤ) (x : κ → ℤ) :
    castMat T *ᵥ castVec x = castVec (T *ᵥ x) := by
  ext a
  simp [castMat, castVec, mulVec, dotProduct]

theorem castMat_mul {μ : Type*} [Fintype κ] (T : Matrix n κ ℤ) (S : Matrix κ μ ℤ) :
    castMat (T * S) = castMat T * castMat S := by
  ext a b
  simp [castMat, Matrix.mul_apply]

theorem det_castMat [Fintype n] [DecidableEq n] (T : Matrix n n ℤ) :
    (castMat T).det = (T.det : ℝ) := by
  have := (Int.castRingHom ℝ).map_det T
  simpa [castMat, RingHom.mapMatrix_apply] using this.symm

theorem castVec_injective : Function.Injective (castVec : (n → ℤ) → n → ℝ) := by
  intro x y h
  ext a
  have := congrFun h a
  simpa [castVec] using this

theorem card_le_of_mulVec_injective [Fintype n] [Fintype κ] {T : Matrix n κ ℝ}
    (hT : Function.Injective T.mulVec) : Fintype.card κ ≤ Fintype.card n := by
  have := LinearMap.finrank_le_finrank_of_injective (f := T.mulVecLin) hT
  simpa using this

/-- For an integer matrix `T` with independent columns, integer vectors `v_i` that span, and a
positive definite `A` with `v_i^T A⁻¹ v_i ≤ d` for all `i`:
`det(T^T A⁻¹ T) · d^l · det A ≥ 1`, where `d` is the dimension and `l` the number of missing
columns. This is the paper's `det(T^*T) d^l ≥ 1 / det(A_E)` with `T` there equal to
`A^{-1/2} T` here. -/
theorem one_le_det_compress_mul [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef)
    (v : ι → n → ℤ) (hv : Submodule.span ℝ (Set.range fun i => castVec (v i)) = ⊤)
    (hq : ∀ i, castVec (v i) ⬝ᵥ A⁻¹ *ᵥ castVec (v i) ≤ Fintype.card n)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (T : Matrix n κ ℤ)
    (hT : Function.Injective (castMat T).mulVec) :
    1 ≤ ((castMat T)ᵀ * A⁻¹ * castMat T).det *
      (Fintype.card n : ℝ) ^ (Fintype.card n - Fintype.card κ) * A.det := by
  classical
  have hAinv : A⁻¹.PosDef := hA.inv
  have hdetA : 0 < A.det := hA.det_pos
  generalize hk : Fintype.card n - Fintype.card κ = k
  induction k generalizing κ with
  | zero =>
    have hle := card_le_of_mulVec_injective hT
    have hcard : Fintype.card κ = Fintype.card n := by omega
    let e : κ ≃ n := Fintype.equivOfCardEq hcard
    set T' : Matrix n n ℤ := T.submatrix id e.symm with hT'
    have hT'inj : Function.Injective (castMat T').mulVec := by
      intro x y hxy
      have h1 : ∀ z : n → ℝ, castMat T' *ᵥ z = castMat T *ᵥ (z ∘ e) := by
        intro z
        ext a
        simp only [mulVec, dotProduct, castMat_apply, hT', submatrix_apply, id_eq,
          Function.comp_apply]
        rw [← Equiv.sum_comp e.symm]
        simp
      rw [h1, h1] at hxy
      have := hT hxy
      ext a
      simpa using congrFun this (e.symm a)
    have hdet0 : (castMat T').det ≠ 0 := by
      have := (Matrix.mulVec_injective_iff_isUnit).1 hT'inj
      exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
    have hz : T'.det ≠ 0 := by
      intro h0
      exact hdet0 (by rw [det_castMat, h0, Int.cast_zero])
    have hsq : (1 : ℝ) ≤ (castMat T').det ^ 2 := by
      rw [det_castMat]
      have h1 : (1 : ℤ) ≤ T'.det ^ 2 := by
        have := Int.one_le_abs hz
        nlinarith [abs_mul_abs_self T'.det, sq_abs T'.det]
      exact_mod_cast h1
    have hre : ((castMat T)ᵀ * A⁻¹ * castMat T).det =
        ((castMat T')ᵀ * A⁻¹ * castMat T').det := by
      rw [← det_submatrix_equiv_self e.symm ((castMat T)ᵀ * A⁻¹ * castMat T)]
      congr 1
    rw [hre, det_mul, det_mul, det_transpose, pow_zero, mul_one]
    have hinv : A⁻¹.det * A.det = 1 := by
      rw [← det_mul, Matrix.nonsing_inv_mul _ hdetA.ne'.isUnit, det_one]
    calc (1 : ℝ) ≤ (castMat T').det ^ 2 := hsq
      _ = (castMat T').det * A⁻¹.det * (castMat T').det * A.det := by
          rw [show (castMat T').det * A⁻¹.det * (castMat T').det * A.det =
            (castMat T').det ^ 2 * (A⁻¹.det * A.det) by ring, hinv, mul_one]
  | succ k ih =>
    have hP : ((castMat T)ᵀ * A⁻¹ * castMat T).PosDef := by
      simpa using hAinv.conjTranspose_mul_mul_same hT
    -- some `v i` is outside the column space of `T`
    have hex : ∃ i, Function.Injective
        (fromCols (castMat T) (replicateCol Unit (castVec (v i)))).mulVec := by
      by_contra hno
      rw [not_exists] at hno
      have hmem : ∀ i, castVec (v i) ∈ LinearMap.range (castMat T).mulVecLin := by
        intro i
        have h1 := hno i
        rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero] at h1
        rw [not_forall] at h1
        obtain ⟨y, hy⟩ := h1
        rw [Classical.not_imp] at hy
        obtain ⟨hy0, hyne⟩ := hy
        rw [Matrix.mulVecLin_apply, fromCols_mulVec] at hy0
        have hcol : replicateCol Unit (castVec (v i)) *ᵥ (y ∘ Sum.inr) =
            y (Sum.inr ()) • castVec (v i) := by
          ext a
          simp [mulVec, dotProduct, mul_comm]
        rw [hcol] at hy0
        by_cases ha : y (Sum.inr ()) = 0
        · rw [ha, zero_smul, add_zero] at hy0
          have h2 : y ∘ Sum.inl = 0 := hT (by rw [hy0, mulVec_zero])
          exfalso
          apply hyne
          ext j
          rcases j with j | j
          · exact congrFun h2 j
          · exact ha
        · refine ⟨-(y (Sum.inr ()))⁻¹ • (y ∘ Sum.inl), ?_⟩
          rw [Matrix.mulVecLin_apply, mulVec_smul, eq_neg_of_add_eq_zero_left hy0, smul_neg,
            neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ ha, one_smul]
      have htop : LinearMap.range (castMat T).mulVecLin = ⊤ := by
        rw [eq_top_iff, ← hv]
        exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hmem i)
      have hbij : Function.Bijective (castMat T).mulVecLin :=
        ⟨hT, LinearMap.range_eq_top.1 htop⟩
      have := (LinearEquiv.ofBijective _ hbij).finrank_eq
      simp only [Module.finrank_fintype_fun_eq_card] at this
      omega
    obtain ⟨i, hi⟩ := hex
    have hcast : castMat (fromCols T (replicateCol Unit (v i))) =
        fromCols (castMat T) (replicateCol Unit (castVec (v i))) := by
      ext a (j | j) <;> rfl
    have hk' : Fintype.card n - Fintype.card (κ ⊕ Unit) = k := by
      simp only [Fintype.card_sum, Fintype.card_unit]
      omega
    have h1 := ih (fromCols T (replicateCol Unit (v i))) (by rw [hcast]; exact hi) hk'
    rw [hcast] at h1
    have h2 := det_fromCols_gram_le hAinv hT (castVec (v i))
    have hc : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
    have hq0 : 0 ≤ castVec (v i) ⬝ᵥ A⁻¹ *ᵥ castVec (v i) := by
      simpa using hAinv.posSemidef.dotProduct_mulVec_nonneg (castVec (v i))
    calc (1 : ℝ) ≤ _ := h1
      _ ≤ ((castMat T)ᵀ * A⁻¹ * castMat T).det * (castVec (v i) ⬝ᵥ A⁻¹ *ᵥ castVec (v i)) *
            (Fintype.card n : ℝ) ^ k * A.det := by gcongr
      _ ≤ ((castMat T)ᵀ * A⁻¹ * castMat T).det * (Fintype.card n : ℝ) *
            (Fintype.card n : ℝ) ^ k * A.det := by
          have := hP.det_pos.le
          have := hq i
          gcongr
      _ = _ := by rw [pow_succ]; ring

/-! ### Lattice coordinates -/

/-- Coordinates for the integer span of a finite family `u` of integer vectors: the columns of
`basis` are a basis of the span, indexed by `κ`. Each column is an integer combination of the
`u i` (`comb`), each `u i` has integer coordinates `coord i`, and the columns are independent
over `ℝ`. -/
structure LatticeCoords {ι m : Type*} [Fintype ι] (u : ι → m → ℤ) (κ : Type*) [Fintype κ] where
  /-- The basis vectors, as columns. -/
  basis : Matrix m κ ℤ
  /-- The coordinates of `u i` in the basis. -/
  coord : ι → κ → ℤ
  /-- Coefficients writing each basis vector as a combination of the `u i`. -/
  comb : κ → ι → ℤ
  basis_mulVec_coord : ∀ i, basis *ᵥ coord i = u i
  basis_eq : ∀ k a, basis a k = ∑ i, comb k i * u i a
  injective : Function.Injective (castMat basis).mulVec

/-- Lattice coordinates exist: a subgroup of `ℤ^m` is free, and vectors independent over `ℤ`
are independent over `ℝ`. -/
theorem exists_latticeCoords {m : Type*} [Fintype ι] [Finite m] (u : ι → m → ℤ) :
    ∃ d : ℕ, Nonempty (LatticeCoords u (Fin d)) := by
  classical
  obtain ⟨d, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ m) (Submodule.span ℤ (Set.range u))
  have hmem : ∀ i, u i ∈ Submodule.span ℤ (Set.range u) := fun i =>
    Submodule.subset_span (Set.mem_range_self i)
  have hcomb : ∀ k, ∃ c : ι → ℤ, ∑ i, c i • u i = (b k : m → ℤ) := fun k =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 (b k).2
  choose c hc using hcomb
  have hindZ : LinearIndependent ℤ fun k => (b k : m → ℤ) :=
    b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hindR : LinearIndependent ℝ fun k => algebraMap ℤ ℝ ∘ (b k : m → ℤ) :=
    linearIndependent_algebraMap_comp_iff.2 hindZ
  refine ⟨d, ⟨{
    basis := Matrix.of fun a k => (b k : m → ℤ) a
    coord := fun i => b.repr ⟨u i, hmem i⟩
    comb := c
    basis_mulVec_coord := ?_
    basis_eq := ?_
    injective := ?_ }⟩⟩
  · intro i
    have h := congrArg (Submodule.subtype _) (b.sum_repr ⟨u i, hmem i⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at h
    ext a
    refine Eq.trans ?_ (congrFun h a)
    simp [mulVec, dotProduct, mul_comm]
  · intro k a
    have h := congrFun (hc k) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa using h.symm
  · rw [Matrix.mulVec_injective_iff]
    convert hindR using 1
    ext k a
    simp [castMat]

namespace LatticeCoords

variable {m κ' ι' : Type*} [Fintype ι] [Fintype κ] {u : ι → m → ℤ}

/-- The basis matrix is injective on integer vectors. -/
theorem basis_mulVec_injective (L : LatticeCoords u κ) :
    Function.Injective L.basis.mulVec := by
  intro x y h
  apply castVec_injective
  apply L.injective
  rw [castMat_mulVec, castMat_mulVec, h]

/-- The combination coefficients invert the coordinates. -/
theorem sum_comb_smul_coord [DecidableEq κ] (L : LatticeCoords u κ) (k : κ) :
    ∑ i, L.comb k i • L.coord i = Pi.single k 1 := by
  apply L.basis_mulVec_injective
  ext a
  rw [mulVec_sum]
  simp only [mulVec_smul, L.basis_mulVec_coord, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mulVec_single_one, col_apply]
  exact (L.basis_eq k a).symm

/-- The coordinate vectors span `ℝ^κ`. -/
theorem span_coord (L : LatticeCoords u κ) :
    Submodule.span ℝ (Set.range fun i => castVec (L.coord i)) = ⊤ := by
  classical
  rw [eq_top_iff, ← (Pi.basisFun ℝ κ).span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, rfl⟩
  have h : (Pi.basisFun ℝ κ) k = ∑ i, (L.comb k i : ℝ) • castVec (L.coord i) := by
    ext a
    have := congrFun (L.sum_comb_smul_coord k) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    have h2 := congrArg (fun z : ℤ => (z : ℝ)) this
    simp only [Int.cast_sum, Int.cast_mul] at h2
    simp only [Pi.basisFun_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castVec_apply]
    rw [h2]
    by_cases hak : a = k
    · subst hak; simp
    · simp [Pi.single_eq_of_ne hak]
  rw [SetLike.mem_coe, h]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- The index type of the basis has the dimension of the real span of the vectors. -/
theorem card_eq_finrank [Fintype m] (L : LatticeCoords u κ) :
    Fintype.card κ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => castVec (u i))) := by
  have hmap : Submodule.span ℝ (Set.range fun i => castVec (u i)) =
      (⊤ : Submodule ℝ (κ → ℝ)).map (castMat L.basis).mulVecLin := by
    rw [← L.span_coord, Submodule.map_span, ← Set.range_comp]
    congr 2
    ext i : 1
    simp only [Function.comp_apply, Matrix.mulVecLin_apply, castMat_mulVec,
      L.basis_mulVec_coord]
  rw [hmap, Submodule.map_top,
    LinearMap.finrank_range_of_inj (f := (castMat L.basis).mulVecLin) L.injective]
  simp

/-- Compatible coordinates for a subfamily `u ∘ f`: the basis of the smaller span, written in
the coordinates of the larger one, is an integer matrix `T` with independent columns, and `T`
carries the coordinates of the subfamily to those in the larger system. -/
theorem exists_transition [Fintype ι'] [Fintype κ'] (L : LatticeCoords u κ) (f : ι' → ι)
    (L' : LatticeCoords (u ∘ f) κ') :
    ∃ T : Matrix κ κ' ℤ, L.basis * T = L'.basis ∧ (∀ j, T *ᵥ L'.coord j = L.coord (f j)) ∧
      Function.Injective (castMat T).mulVec := by
  let T : Matrix κ κ' ℤ := Matrix.of fun a k' => ∑ j, L'.comb k' j * L.coord (f j) a
  have h1 : L.basis * T = L'.basis := by
    ext x k'
    rw [L'.basis_eq k' x]
    simp only [Matrix.mul_apply, T, Matrix.of_apply, Finset.mul_sum, Function.comp_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (L.basis_mulVec_coord (f j)) x
    simp only [mulVec, dotProduct] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  refine ⟨T, h1, fun j => ?_, ?_⟩
  · apply L.basis_mulVec_injective
    rw [mulVec_mulVec, h1, L'.basis_mulVec_coord, L.basis_mulVec_coord]
    rfl
  · intro x y hxy
    apply L'.injective
    rw [← h1, castMat_mul, ← mulVec_mulVec, ← mulVec_mulVec, hxy]

end LatticeCoords

/-! ### The potential -/

/-- The potential `Φ = log det(d A) + 6 d ℓ` of a `d × d` moment matrix `A`. -/
noncomputable def phi [Fintype n] [DecidableEq n] (ℓ : ℝ) (A : Matrix n n ℝ) : ℝ :=
  Real.log ((Fintype.card n : ℝ) • A).det + 6 * Fintype.card n * ℓ

theorem phi_def [Fintype n] [DecidableEq n] (ℓ : ℝ) (A : Matrix n n ℝ) :
    phi ℓ A = Real.log ((Fintype.card n : ℝ) • A).det + 6 * Fintype.card n * ℓ := rfl

theorem phi_eq [Fintype n] [DecidableEq n] (ℓ : ℝ) {A : Matrix n n ℝ} (hA : 0 < A.det) :
    phi ℓ A = Fintype.card n * Real.log (Fintype.card n) + Real.log A.det +
      6 * Fintype.card n * ℓ := by
  rw [phi, det_smul]
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | hpos
  · simp [h0]
  · have : (0 : ℝ) < Fintype.card n := by exact_mod_cast hpos
    rw [Real.log_mul (pow_ne_zero _ this.ne') hA.ne', Real.log_pow]

/-- The comparison of the potentials of two supports, in matrix form. `A` is a determinant
maximizer for integer vectors `v` spanning `ℝ^n` (dimension `d`), `A'` is any matrix of
positive determinant on `κ` (dimension `w`), and `T` is an integer `n × κ` matrix with
independent columns. Then
`Φ(A) - Φ(A') ≥ 6 (d - w) ℓ + w log(d / w) - log(det(T^T A⁻¹ T) det A')`.
When `A'` is the maximizing moment of the subfamily in its own lattice coordinates, as in
`LatticeCoords.phi_sub_phi_ge`, the last determinant is the paper's `det₊(C)`; see the module
docstring. For other `A'` (for instance one that is not positive semidefinite) it need not be
a product of positive eigenvalues. At `w = 0` the term `w log(d / w)` is zero. -/
theorem phi_sub_phi_ge [Fintype ι] [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (ℓ : ℝ) {A : Matrix n n ℝ} {A' : Matrix κ κ ℝ} (v : ι → n → ℤ)
    (hv : Submodule.span ℝ (Set.range fun i => castVec (v i)) = ⊤)
    (hA : IsDetMax (fun i => castVec (v i)) A) (hA' : 0 < A'.det) (T : Matrix n κ ℤ)
    (hT : Function.Injective (castMat T).mulVec) :
    6 * ((Fintype.card n : ℝ) - Fintype.card κ) * ℓ +
        Fintype.card κ * Real.log ((Fintype.card n : ℝ) / Fintype.card κ) -
        Real.log (((castMat T)ᵀ * A⁻¹ * castMat T).det * A'.det) ≤
      phi ℓ A - phi ℓ A' := by
  have hAp := hA.posDef hv
  have hq := hA.dotProduct_inv_mulVec_le hv
  have hmain := one_le_det_compress_mul hAp v hv hq T hT
  have hle := card_le_of_mulVec_injective hT
  have hP : 0 < ((castMat T)ᵀ * A⁻¹ * castMat T).det := by
    have : ((castMat T)ᵀ * A⁻¹ * castMat T).PosDef := by
      simpa using hAp.inv.conjTranspose_mul_mul_same hT
    exact this.det_pos
  have hdA := hAp.det_pos
  rw [phi_eq ℓ hdA, phi_eq ℓ hA', Real.log_mul hP.ne' hA'.ne']
  set d := Fintype.card n with hd
  set w := Fintype.card κ with hw
  have hlog : 0 ≤ Real.log (((castMat T)ᵀ * A⁻¹ * castMat T).det * (d : ℝ) ^ (d - w) * A.det) :=
    Real.log_nonneg hmain
  have hwd : (w : ℝ) * Real.log ((d : ℝ) / w) = w * Real.log d - w * Real.log w := by
    rcases Nat.eq_zero_or_pos w with h0 | hpos
    · simp [h0]
    · have hw0 : (0 : ℝ) < w := by exact_mod_cast hpos
      have hd0 : (0 : ℝ) < d := hw0.trans_le (by exact_mod_cast hle)
      rw [Real.log_div hd0.ne' hw0.ne']; ring
  have hpow : Real.log ((d : ℝ) ^ (d - w)) = ((d : ℝ) - w) * Real.log d := by
    rw [Real.log_pow, Nat.cast_sub hle]
  have hpowne : (d : ℝ) ^ (d - w) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · have : w = 0 := by omega
      simp [h0, this]
    · exact pow_ne_zero _ (by exact_mod_cast hpos.ne')
  rw [Real.log_mul (mul_ne_zero hP.ne' hpowne) hdA.ne', Real.log_mul hP.ne' hpowne, hpow] at hlog
  rw [hwd]
  linarith

namespace LatticeCoords

variable {m κ' ι' : Type*} [Fintype ι] [Fintype κ] {u : ι → m → ℤ}

/-- The comparison of the potentials of a family and a subfamily in compatible lattice
coordinates: `Φ(E) - Φ(E') ≥ 6 l ℓ + w log(d / w) - log det₊(C)` with `d = |κ|`, `w = |κ'|`,
`l = d - w` and `det₊(C) = det(T^T A⁻¹ T) det A'` for the transition matrix `T`. -/
theorem phi_sub_phi_ge [Fintype ι'] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (ℓ : ℝ)
    (L : LatticeCoords u κ) (f : ι' → ι) (L' : LatticeCoords (u ∘ f) κ')
    {A : Matrix κ κ ℝ} {A' : Matrix κ' κ' ℝ} (hA : IsDetMax (fun i => castVec (L.coord i)) A)
    (hA' : IsDetMax (fun j => castVec (L'.coord j)) A') :
    ∃ T : Matrix κ κ' ℤ, L.basis * T = L'.basis ∧ (∀ j, T *ᵥ L'.coord j = L.coord (f j)) ∧
      Function.Injective (castMat T).mulVec ∧
      6 * ((Fintype.card κ : ℝ) - Fintype.card κ') * ℓ +
          Fintype.card κ' * Real.log ((Fintype.card κ : ℝ) / Fintype.card κ') -
          Real.log (((castMat T)ᵀ * A⁻¹ * castMat T).det * A'.det) ≤
        phi ℓ A - phi ℓ A' := by
  obtain ⟨T, h1, h2, h3⟩ := L.exists_transition f L'
  exact ⟨T, h1, h2, h3, CubeRootRank.phi_sub_phi_ge ℓ _ L.span_coord hA
    (hA'.posDef L'.span_coord).det_pos T h3⟩

/-- The paper's second lower bound: since `tr C ≤ d`, the right-hand side of the comparison is
at least `6 l ℓ - l + ∑_{c > 0} (c - 1 - log c)`. With `W` as in the module docstring the sum
is `tr(T^T A⁻¹ T A') - w - log(det(T^T A⁻¹ T) det A')`. The trace bound is the first
conjunct. -/
theorem phi_sub_phi_ge_trace [Fintype ι'] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (ℓ : ℝ) (L : LatticeCoords u κ) (f : ι' → ι) (L' : LatticeCoords (u ∘ f) κ')
    {A : Matrix κ κ ℝ} {A' : Matrix κ' κ' ℝ} (hA : IsDetMax (fun i => castVec (L.coord i)) A)
    (hA' : IsDetMax (fun j => castVec (L'.coord j)) A') :
    ∃ T : Matrix κ κ' ℤ, L.basis * T = L'.basis ∧ (∀ j, T *ᵥ L'.coord j = L.coord (f j)) ∧
      Function.Injective (castMat T).mulVec ∧
      ((castMat T)ᵀ * A⁻¹ * castMat T * A').trace ≤ Fintype.card κ ∧
      6 * ((Fintype.card κ : ℝ) - Fintype.card κ') * ℓ -
          ((Fintype.card κ : ℝ) - Fintype.card κ') +
          (((castMat T)ᵀ * A⁻¹ * castMat T * A').trace - Fintype.card κ' -
            Real.log (((castMat T)ᵀ * A⁻¹ * castMat T).det * A'.det)) ≤
        phi ℓ A - phi ℓ A' := by
  obtain ⟨T, h1, h2, h3, h4⟩ := L.phi_sub_phi_ge ℓ f L' hA hA'
  have hq := hA.dotProduct_inv_mulVec_le L.span_coord
  obtain ⟨τ, hτ, rfl, -⟩ := hA'
  have htr : ((castMat T)ᵀ * A⁻¹ * castMat T * moment τ fun j => castVec (L'.coord j)).trace ≤
      Fintype.card κ := by
    rw [trace_mul_moment]
    calc ∑ j, τ j * (castVec (L'.coord j) ⬝ᵥ
          ((castMat T)ᵀ * A⁻¹ * castMat T) *ᵥ castVec (L'.coord j))
        = ∑ j, τ j * (castVec (L.coord (f j)) ⬝ᵥ A⁻¹ *ᵥ castVec (L.coord (f j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← h2 j, ← castMat_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
            vecMul_transpose]
      _ ≤ ∑ j, τ j * (Fintype.card κ : ℝ) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hq (f j)) (hτ.1 j)
      _ = Fintype.card κ := by rw [← Finset.sum_mul, hτ.2, one_mul]
  refine ⟨T, h1, h2, h3, htr, ?_⟩
  have hle : (Fintype.card κ' : ℝ) ≤ Fintype.card κ := by
    exact_mod_cast card_le_of_mulVec_injective h3
  have hlog : 0 ≤ (Fintype.card κ' : ℝ) *
      Real.log ((Fintype.card κ : ℝ) / Fintype.card κ') := by
    rcases Nat.eq_zero_or_pos (Fintype.card κ') with h0 | hpos
    · simp [h0]
    · have hw0 : (0 : ℝ) < Fintype.card κ' := by exact_mod_cast hpos
      exact mul_nonneg hw0.le (Real.log_nonneg ((one_le_div hw0).2 hle))
  linarith

end LatticeCoords

end CommunicationComplexity.CubeRootRank
