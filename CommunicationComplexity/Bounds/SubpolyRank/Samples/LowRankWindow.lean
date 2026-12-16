import CommunicationComplexity.Bounds.SubpolyRank.Samples.LowRankAlgebra

/-!
# §5.2: the core from a window

The second half of §5.2 of the paper ("Finding a low-rank projection", lines 947–982): given
lists `a_i`, `b_i` (the two spectral windows of `u_i`) with second moments `≤ α`, `≤ β`, the mgf
bound (5.2) at `κ` on `a_i ⊗ b_i`, and a test `Q^*Q = M` with `κ α β tr M + 2δ ≤ E quad M`,
we build the data (5.3)–(5.4), i.e. a `Core κ N`:

* `exists_proj`: `P` projects onto the eigenvectors of `ρ = E[(a ⊗ b)(a ⊗ b)^T]` with
  eigenvalue `≥ κ α β`; then `E ‖P (a ⊗ b)‖² ≥ 2δ` and `κ α β tr P ≤ tr ρ ≤ 1` (lines 947–956);
* `exists_witness`: the top singular pair of `H_i = mat(P (a_i ⊗ b_i))` and `C_i = H_i / σ_i`
  satisfy (5.3) (lines 957–966);
* `lmat`, `dotProduct_lmat_tv`: `G(i, j) = tr(P (H_i H_i^T ⊗ H_j^T H_j))` is `‖L (z_i ⊗ z_j)‖²`
  for a contraction `L` (lines 973–975);
* `sum_sum_lmat_le`: `E_{ν,ν} G ≤ α β tr P ≤ 1/κ` by partial traces (lines 976–980);
* `pairResp_mulVec_le`, `moment_of_mgf`: `f ≤ δ^{-4} G` on `π` and (5.4) from the mgf bound
  (lines 981–982);
* `core_of_window`: the assembly.

The paper's `rank P` is `tr P` here.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.LowRank

open Matrix CubeRootRank
open scoped Kronecker

section Bilinear

variable {Y α β : Type*} [Fintype Y] [Fintype α] [Fintype β]

/-- `o · (x ⊗ x') = ∑_i x_i ∑_j o(i, j) x'_j`. -/
theorem dotProduct_tv (o : α × β → ℝ) (x : α → ℝ) (x' : β → ℝ) :
    o ⬝ᵥ tv x x' = ∑ i, x i * ∑ j, x' j * o (i, j) := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [tv_apply]; ring

/-- **The partial-trace bound** (lines 977–980). Let `H_y` be matrices with
`E_y ∑_j (∑_i H_y(i,j) x_i)² ≤ A ‖x‖²` and `E_y ∑_i (∑_j H_y(i,j) x'_j)² ≤ B ‖x'‖²`. Then for every
`o` on `α × β`, `E_{y,y'} ∑_{j,i} (o · (H_y e_j ⊗ H_{y'}^T e_i))² ≤ A B ‖o‖²`. -/
theorem sum_sum_bilin_le (ν : FinDist Y) (H : Y → Matrix α β ℝ) {A B : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : α → ℝ, ∑ y, ν.prob y * ∑ j, (∑ i, H y i j * x i) ^ 2 ≤ A * (x ⬝ᵥ x))
    (hB : ∀ x : β → ℝ, ∑ y, ν.prob y * ∑ i, (∑ j, H y i j * x j) ^ 2 ≤ B * (x ⬝ᵥ x))
    (o : α × β → ℝ) :
    ∑ y, ∑ y', ν.prob y * ν.prob y' *
        ∑ j, ∑ i, (o ⬝ᵥ tv (fun i' => H y i' j) (fun j' => H y' i j')) ^ 2 ≤
      A * B * (o ⬝ᵥ o) := by
  set X : Y → α → α → ℝ := fun y' i i1 => ∑ j2, H y' i j2 * o (i1, j2) with hX
  have e1 : ∀ y y' j i, o ⬝ᵥ tv (fun i' => H y i' j) (fun j' => H y' i j') =
      ∑ i1, H y i1 j * X y' i i1 := fun y y' j i => by
    rw [dotProduct_tv]
  have step1 : ∑ y, ∑ y', ν.prob y * ν.prob y' *
        ∑ j, ∑ i, (o ⬝ᵥ tv (fun i' => H y i' j) (fun j' => H y' i j')) ^ 2 =
      ∑ y', ν.prob y' * ∑ i, ∑ y, ν.prob y * ∑ j, (∑ i1, H y i1 j * X y' i i1) ^ 2 := by
    simp only [e1]
    calc ∑ y, ∑ y', ν.prob y * ν.prob y' * ∑ j, ∑ i, (∑ i1, H y i1 j * X y' i i1) ^ 2
        = ∑ y, ∑ y', ∑ j, ∑ i, ν.prob y * ν.prob y' * (∑ i1, H y i1 j * X y' i i1) ^ 2 := by
          simp only [Finset.mul_sum]
      _ = ∑ y', ∑ y, ∑ j, ∑ i, ν.prob y * ν.prob y' * (∑ i1, H y i1 j * X y' i i1) ^ 2 :=
          Finset.sum_comm
      _ = ∑ y', ∑ y, ∑ i, ∑ j, ν.prob y * ν.prob y' * (∑ i1, H y i1 j * X y' i i1) ^ 2 :=
          Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ y', ∑ i, ∑ y, ∑ j, ν.prob y * ν.prob y' * (∑ i1, H y i1 j * X y' i i1) ^ 2 :=
          Finset.sum_congr rfl fun y' _ => Finset.sum_comm
      _ = ∑ y', ν.prob y' * ∑ i, ∑ y, ν.prob y * ∑ j, (∑ i1, H y i1 j * X y' i i1) ^ 2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => by ring
  have step2 : ∀ y', ∑ i, ∑ y, ν.prob y * ∑ j, (∑ i1, H y i1 j * X y' i i1) ^ 2 ≤
      A * ∑ i1, ∑ i, (∑ j2, H y' i j2 * o (i1, j2)) ^ 2 := fun y' => by
    calc ∑ i, ∑ y, ν.prob y * ∑ j, (∑ i1, H y i1 j * X y' i i1) ^ 2
        ≤ ∑ i, A * (X y' i ⬝ᵥ X y' i) := Finset.sum_le_sum fun i _ => hA (X y' i)
      _ = A * ∑ i1, ∑ i, (∑ j2, H y' i j2 * o (i1, j2)) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dotProduct]
          exact Finset.sum_congr rfl fun i1 _ => by rw [hX, sq]
  calc ∑ y, ∑ y', ν.prob y * ν.prob y' *
        ∑ j, ∑ i, (o ⬝ᵥ tv (fun i' => H y i' j) (fun j' => H y' i j')) ^ 2
      = ∑ y', ν.prob y' * ∑ i, ∑ y, ν.prob y * ∑ j, (∑ i1, H y i1 j * X y' i i1) ^ 2 := step1
    _ ≤ ∑ y', ν.prob y' * (A * ∑ i1, ∑ i, (∑ j2, H y' i j2 * o (i1, j2)) ^ 2) :=
        Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (step2 y') (ν.nonneg y')
    _ = A * ∑ i1, ∑ y', ν.prob y' * ∑ i, (∑ j2, H y' i j2 * o (i1, j2)) ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun y' _ =>
          Finset.sum_congr rfl fun i _ => by ring
    _ ≤ A * ∑ i1, B * ((fun j2 => o (i1, j2)) ⬝ᵥ (fun j2 => o (i1, j2))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i1 _ => hB _) hA0
    _ = A * B * (o ⬝ᵥ o) := by
        rw [mul_assoc, ← Finset.mul_sum]
        congr 2
        rw [dotProduct, Fintype.sum_prod_type]
        rfl

end Bilinear

section Rearrange

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The rearrangement `((i₁, j₂), (j, i)) ↦ ((i₁, j), (i, j₂))` of `(ℝ^{α × β})^{⊗2}`. -/
def swapEquiv : (α × β) × (β × α) ≃ (α × β) × (α × β) where
  toFun s := ((s.1.1, s.2.1), (s.2.2, s.1.2))
  invFun s := ((s.1.1, s.2.2), (s.1.2, s.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The permutation matrix of `swapEquiv`. -/
def permMat : Matrix ((α × β) × (β × α)) ((α × β) × (α × β)) ℝ :=
  Matrix.of fun s s' => if swapEquiv s = s' then 1 else 0

theorem permMat_mulVec (Y : (α × β) × (α × β) → ℝ) (s : (α × β) × (β × α)) :
    (permMat *ᵥ Y) s = Y (swapEquiv s) := by
  simp [permMat, mulVec, dotProduct, ite_mul]

theorem short_permMat : Short (permMat : Matrix ((α × β) × (β × α)) ((α × β) × (α × β)) ℝ) :=
  fun Y => by
    have h : permMat *ᵥ Y = Y ∘ swapEquiv := funext (permMat_mulVec Y)
    rw [h, dotProduct, dotProduct]
    exact le_of_eq (Equiv.sum_comp swapEquiv (fun s => Y s * Y s))

/-- The operator of the paper's `G` (lines 973–976): apply `P` to each input, then `P` across the
first index of the first input and the second index of the second, keeping the two others:
`L = (P ⊗ 1)(rearrangement)(P ⊗ P)`. -/
noncomputable def lmat (P : Matrix (α × β) (α × β) ℝ) :
    Matrix ((α × β) × (β × α)) ((α × β) × (α × β)) ℝ :=
  (P ⊗ₖ (1 : Matrix (β × α) (β × α) ℝ)) * permMat * (P ⊗ₖ P)

theorem lmat_mulVec_tv (P : Matrix (α × β) (α × β) ℝ) (z z' : α × β → ℝ) (t : α × β) (j : β)
    (i : α) : (lmat P *ᵥ tv z z') (t, (j, i)) =
      (P *ᵥ tv (fun i' => (P *ᵥ z) (i', j)) (fun j' => (P *ᵥ z') (i, j'))) t := by
  rw [lmat, ← mulVec_mulVec, ← mulVec_mulVec, kron_mulVec_tv, kron_one_mulVec]
  congr 1
  funext q
  rw [permMat_mulVec]
  rfl

theorem short_lmat {P : Matrix (α × β) (α × β) ℝ} (hPt : Pᵀ = P) (hP : P * P = P) :
    Short (lmat P) :=
  ((short_proj hPt hP).kron_one.mul short_permMat).mul
    ((short_proj hPt hP).kron (short_proj hPt hP))

/-- `‖L (z ⊗ z')‖² = ∑_{j, i} ‖P (H e_j ⊗ H'^T e_i)‖²` with `H = mat(P z)`, `H' = mat(P z')`:
the paper's `G = tr(P (H H^T ⊗ H'^T H'))`. -/
theorem dotProduct_lmat_tv (P : Matrix (α × β) (α × β) ℝ) (z z' : α × β → ℝ) :
    (lmat P *ᵥ tv z z') ⬝ᵥ (lmat P *ᵥ tv z z') =
      ∑ j, ∑ i, pairResp P (fun i' => (P *ᵥ z) (i', j)) (fun j' => (P *ᵥ z') (i, j')) := by
  rw [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [pairResp_def, dotProduct]
  exact Finset.sum_congr rfl fun t _ => by rw [lmat_mulVec_tv]

end Rearrange

section CauchySchwarz

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Cauchy–Schwarz for `G`** (line 981). For matrices `H`, `H'` and vectors `x`, `x'`:
`‖P (H x ⊗ H'^T x')‖² ≤ ‖x‖² ‖x'‖² ∑_{j, i} ‖P (H e_j ⊗ H'^T e_i)‖²`. -/
theorem pairResp_mulVec_le (P : Matrix (α × β) (α × β) ℝ) (H H' : Matrix α β ℝ) (x : β → ℝ)
    (x' : α → ℝ) :
    pairResp P (H *ᵥ x) (H'ᵀ *ᵥ x') ≤
      (x ⬝ᵥ x) * (x' ⬝ᵥ x') * ∑ j, ∑ i, pairResp P (fun i' => H i' j) (fun j' => H' i j') := by
  have h1 : tv (H *ᵥ x) (H'ᵀ *ᵥ x') = ∑ q : β × α, (x q.1 * x' q.2) •
      tv (fun i' => H i' q.1) (fun j' => H' q.2 j') := by
    funext r
    simp only [tv_apply, mulVec, dotProduct, transpose_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [pairResp_def, h1, mulVec_sum]
  simp only [mulVec_smul]
  refine (dotProduct_sum_smul_le Finset.univ _ _).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  rw [dotProduct, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end CauchySchwarz

section Frame

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `tr(N O diag(d) O^T) = ∑_k d_k (O^T N O)_{kk}`. -/
theorem trace_mul_conjDiag (N O : Matrix n n ℝ) (d : n → ℝ) :
    (N * (O * diagonal d * Oᵀ)).trace = ∑ k, d k * (Oᵀ * N * O) k k := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, trace_mul_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The projection of §5.2** (lines 947–956). For `ρ ⪰ 0`, a contraction `M` and `θ > 0`,
the projection `P` onto the eigenvectors of `ρ` with eigenvalue `≥ θ` satisfies
`tr(M ρ) ≤ tr(P ρ) + θ tr M`, `θ tr P ≤ tr ρ` and `x^T ρ x ≥ (P x)^T ρ (P x)`. -/
theorem exists_proj {ρ M : Matrix n n ℝ} (hρ : ρ.PosSemidef) (hM : IsContr M) {θ : ℝ}
    (hθ : 0 < θ) : ∃ P : Matrix n n ℝ, Pᵀ = P ∧ P * P = P ∧
      (M * ρ).trace ≤ (P * ρ).trace + θ * M.trace ∧ θ * P.trace ≤ ρ.trace ∧
      (∀ x, quad ρ (P *ᵥ x) ≤ quad ρ x) ∧
      ∃ (O : Matrix n n ℝ) (e : n → ℝ), Oᵀ * O = 1 ∧ (∀ k, 0 ≤ e k) ∧
        P = O * diagonal e * Oᵀ := by
  obtain ⟨O, μ, hO1, hO2, hμ, hρO, -⟩ := exists_specProj_frame hρ
  set e : n → ℝ := fun k => if θ ≤ μ k then 1 else 0 with hedef
  have he0 : ∀ k, 0 ≤ e k := fun k => by simp only [hedef]; split_ifs <;> norm_num
  have he1 : ∀ k, e k ≤ 1 := fun k => by simp only [hedef]; split_ifs <;> norm_num
  have hee : (fun k => e k * e k) = e := funext fun k => by
    simp only [hedef]; split_ifs <;> norm_num
  refine ⟨O * diagonal e * Oᵀ, conjDiag_transpose O e, by rw [conjDiag_mul hO1, hee], ?_, ?_,
    ?_, O, e, hO1, he0, rfl⟩
  · have hMO : (Oᵀ * M * O).PosSemidef := by
      have := hM.1.conjTranspose_mul_mul_same O
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    have hMO1 : (1 - Oᵀ * M * O).PosSemidef := by
      have := hM.2.conjTranspose_mul_mul_same O
      rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, hO1] at this
    have hdiag : ∀ k, 0 ≤ (Oᵀ * M * O) k k ∧ (Oᵀ * M * O) k k ≤ 1 := fun k => by
      refine ⟨hMO.diag_nonneg, ?_⟩
      have := hMO1.diag_nonneg (i := k)
      rw [Matrix.sub_apply, one_apply_eq] at this
      linarith
    have htrM : M.trace = ∑ k, (Oᵀ * M * O) k k := by
      change M.trace = (Oᵀ * M * O).trace
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hO2, Matrix.mul_one]
    rw [hρO, trace_mul_conjDiag, conjDiag_mul hO1, trace_conjDiag hO1, htrM, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    obtain ⟨h0, h1⟩ := hdiag k
    simp only [hedef]
    split_ifs with h
    · nlinarith [hμ k]
    · have h' : μ k < θ := lt_of_not_ge h
      nlinarith [hμ k]
  · rw [trace_conjDiag hO1, hρO, trace_conjDiag hO1, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [hedef]
    split_ifs with h
    · linarith
    · linarith [hμ k]
  · intro x
    have hOP : Oᵀ *ᵥ ((O * diagonal e * Oᵀ) *ᵥ x) = fun l => e l * (Oᵀ *ᵥ x) l := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hO1, Matrix.one_mul,
        ← mulVec_mulVec]
      funext l
      rw [mulVec_diagonal]
    rw [hρO, quad_conjDiag, quad_conjDiag, hOP]
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hμ l)
    rw [mul_pow]
    have : e l ^ 2 ≤ 1 := by nlinarith [he0 l, he1 l]
    nlinarith [sq_nonneg ((Oᵀ *ᵥ x) l)]

end Frame

section Witness

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The matrix `H(a, b) = v(a, b)` of a vector on `α × β`. -/
def mat (v : α × β → ℝ) : Matrix α β ℝ := Matrix.of fun i j => v (i, j)

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem mat_apply (v : α × β → ℝ) (i : α) (j : β) : mat v i j = v (i, j) := rfl

omit [DecidableEq α] [DecidableEq β] in
theorem sq_dotProduct_le {γ : Type*} [Fintype γ] (x y : γ → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [dotProduct, ← sq]
  exact this

omit [DecidableEq α] [DecidableEq β] in
theorem dotProduct_mat_mulVec (v : α × β → ℝ) (a : α → ℝ) (b : β → ℝ) :
    a ⬝ᵥ (mat v *ᵥ b) = v ⬝ᵥ tv a b := by
  rw [dotProduct_tv, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [mat_apply, mul_comm]

omit [DecidableEq α] in
/-- **The witness of one label** (lines 957–966, (5.3)): for `p = ‖P (a ⊗ b)‖² ≥ δ > 0`, the top
singular pair `(σ, ξ, υ)` of `H = mat(P (a ⊗ b))` gives `σ ≥ δ` and the witness
`C = H / σ`. -/
theorem exists_witness [Nonempty β] {P : Matrix (α × β) (α × β) ℝ} (hPt : Pᵀ = P)
    (hP : P * P = P) (a : α → ℝ) (b : β → ℝ) (ha : a ⬝ᵥ a ≤ 1) (hb : b ⬝ᵥ b ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) (hp : δ ≤ quad P (tv a b)) :
    ∃ (σ : ℝ) (ξ : α → ℝ) (υ : β → ℝ), δ ≤ σ ∧
      IsWitness δ P ξ υ (σ⁻¹ • mat (P *ᵥ tv a b)) := by
  set w := P *ᵥ tv a b with hw
  set H := mat w with hH
  set p := quad P (tv a b) with hpdef
  obtain ⟨σ, υ, hσ0, hυ, hHH, hop⟩ := exists_top_pair H
  have hpw : p = w ⬝ᵥ w := by
    rw [hpdef, hw, dotProduct_mulVec_self, hPt, hP, quad_def]
  have hfrob : ∑ i, ∑ j, H i j ^ 2 = w ⬝ᵥ w := by
    rw [dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hH, mat_apply, sq]
  have hpab : p = a ⬝ᵥ (H *ᵥ b) := by
    rw [hH, dotProduct_mat_mulVec, hpdef, quad_def, dotProduct_comm]
  have hσp : p ≤ σ := by
    have h1 := sq_dotProduct_le a (H *ᵥ b)
    have h2 := hop b
    have hHb : 0 ≤ (H *ᵥ b) ⬝ᵥ (H *ᵥ b) := dotProduct_self_star_nonneg _
    have hbb : 0 ≤ b ⬝ᵥ b := dotProduct_self_star_nonneg _
    have h3 : p ^ 2 ≤ σ ^ 2 := by
      rw [hpab]
      calc (a ⬝ᵥ (H *ᵥ b)) ^ 2 ≤ (a ⬝ᵥ a) * ((H *ᵥ b) ⬝ᵥ (H *ᵥ b)) := h1
        _ ≤ 1 * (σ ^ 2 * (b ⬝ᵥ b)) := mul_le_mul ha h2 hHb zero_le_one
        _ ≤ σ ^ 2 := by nlinarith [sq_nonneg σ]
    nlinarith
  have hσ : 0 < σ := lt_of_lt_of_le hδ (hp.trans hσp)
  have hHυ : (H *ᵥ υ) ⬝ᵥ (H *ᵥ υ) = σ ^ 2 := by
    rw [dotProduct_mulVec_self, ← mulVec_mulVec, hHH, dotProduct_smul, hυ, smul_eq_mul, mul_one]
  refine ⟨σ, σ⁻¹ • (H *ᵥ υ), υ, hp.trans hσp, ⟨?_, hυ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [smul_dotProduct, dotProduct_smul, hHυ, smul_eq_mul, smul_eq_mul]
    field_simp
  · rw [smul_mulVec]
  · rw [transpose_smul, smul_mulVec, mulVec_smul, hHH, smul_smul, smul_smul]
    rw [show σ⁻¹ * σ⁻¹ * σ ^ 2 = 1 by field_simp, one_smul]
  · intro x
    rw [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have := hop x
    calc σ⁻¹ * (σ⁻¹ * ((H *ᵥ x) ⬝ᵥ (H *ᵥ x))) ≤ σ⁻¹ * (σ⁻¹ * (σ ^ 2 * (x ⬝ᵥ x))) := by
          gcongr
      _ = x ⬝ᵥ x := by field_simp
  · have e : ∑ i, ∑ j, (σ⁻¹ • H) i j ^ 2 = (σ⁻¹) ^ 2 * p := by
      rw [hpw, ← hfrob, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_pow]
    rw [e, inv_pow, inv_mul_le_iff₀ (by positivity), le_mul_inv_iff₀ hδ]
    have hp0 : 0 < p := lt_of_lt_of_le hδ hp
    nlinarith
  · have e : (fun q : α × β => (σ⁻¹ • H) q.1 q.2) = σ⁻¹ • w := by
      funext q
      rw [Matrix.smul_apply, Pi.smul_apply, hH, mat_apply]
    rw [e, mulVec_smul, hw, mulVec_mulVec, hP]

end Witness

section MomentBound

variable {Y : Type*} [Fintype Y]

/-- `G^l ≤ l! (64/κ)^l exp(κ G / 64)` for `G ≥ 0`, `κ > 0`. -/
theorem pow_le_factorial_mul_exp {κ G : ℝ} (hκ : 0 < κ) (hG : 0 ≤ G) (l : ℕ) :
    G ^ l ≤ l.factorial * (64 / κ) ^ l * Real.exp (κ * G / 64) := by
  have h := Real.pow_div_factorial_le_exp (κ * G / 64) (by positivity) l
  have hl : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  rw [div_le_iff₀ hl] at h
  calc G ^ l = (64 / κ) ^ l * (κ * G / 64) ^ l := by
        rw [← mul_pow]; congr 1; field_simp
    _ ≤ (64 / κ) ^ l * (Real.exp (κ * G / 64) * l.factorial) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = l.factorial * (64 / κ) ^ l * Real.exp (κ * G / 64) := by ring

/-- **(5.4) from the mgf bound** (lines 981–982): if `f ≤ c G` on `F × F`, `ν(F) ≥ δ` and
`E_{ν,ν} exp(κ G / 64) ≤ 2`, then `E_{π,π} f^l ≤ 2 δ^{-2} l! (64 c / κ)^l` for `π = ν(· | F)`. -/
theorem moment_of_mgf (ν : FinDist Y) (F : Set Y) (hF : 0 < ν.eventMass F) {δ c κ : ℝ}
    (hδ : 0 < δ) (hFδ : δ ≤ ν.eventMass F) (hc : 0 ≤ c) (hκ : 0 < κ) (f G : Y → Y → ℝ)
    (hf0 : ∀ i j, 0 ≤ f i j) (hG0 : ∀ i j, 0 ≤ G i j)
    (hfG : ∀ i ∈ F, ∀ j ∈ F, f i j ≤ c * G i j)
    (hmgf : ∑ i, ∑ j, ν.prob i * ν.prob j * Real.exp (κ * G i j / 64) ≤ 2) (l : ℕ) :
    ∑ i, ∑ j, (ν.cond F hF).prob i * (ν.cond F hF).prob j * f i j ^ l ≤
      2 * (δ ^ 2)⁻¹ * l.factorial * (64 * c / κ) ^ l := by
  set K : ℝ := (δ ^ 2)⁻¹ * (l.factorial * (64 * c / κ) ^ l) with hK
  have hK0 : 0 ≤ K := by positivity
  have hterm : ∀ i j, (ν.cond F hF).prob i * (ν.cond F hF).prob j * f i j ^ l ≤
      K * (ν.prob i * ν.prob j * Real.exp (κ * G i j / 64)) := by
    intro i j
    by_cases hi : i ∈ F
    · by_cases hj : j ∈ F
      · rw [FinDist.cond_prob_of_mem _ hF hi, FinDist.cond_prob_of_mem _ hF hj]
        set m := ν.eventMass F
        have hm : 0 < m := hF
        have h1 : ν.prob i / m * (ν.prob j / m) ≤ (δ ^ 2)⁻¹ * (ν.prob i * ν.prob j) := by
          have hpp : 0 ≤ ν.prob i * ν.prob j := mul_nonneg (ν.nonneg i) (ν.nonneg j)
          have : δ ^ 2 ≤ m * m := by nlinarith
          rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
          calc ν.prob i * ν.prob j = (δ ^ 2)⁻¹ * (ν.prob i * ν.prob j) * δ ^ 2 := by
                field_simp
            _ ≤ (δ ^ 2)⁻¹ * (ν.prob i * ν.prob j) * (m * m) :=
                mul_le_mul_of_nonneg_left this (by positivity)
        have h2 : f i j ^ l ≤ l.factorial * (64 * c / κ) ^ l * Real.exp (κ * G i j / 64) := by
          calc f i j ^ l ≤ (c * G i j) ^ l := pow_le_pow_left₀ (hf0 i j) (hfG i hi j hj) l
            _ = c ^ l * G i j ^ l := mul_pow _ _ _
            _ ≤ c ^ l * (l.factorial * (64 / κ) ^ l * Real.exp (κ * G i j / 64)) :=
                mul_le_mul_of_nonneg_left (pow_le_factorial_mul_exp hκ (hG0 i j) l)
                  (pow_nonneg hc l)
            _ = l.factorial * (64 * c / κ) ^ l * Real.exp (κ * G i j / 64) := by
                rw [show 64 * c / κ = c * (64 / κ) by ring, mul_pow]; ring
        calc ν.prob i / m * (ν.prob j / m) * f i j ^ l
            ≤ (δ ^ 2)⁻¹ * (ν.prob i * ν.prob j) *
                (l.factorial * (64 * c / κ) ^ l * Real.exp (κ * G i j / 64)) :=
              mul_le_mul h1 h2 (pow_nonneg (hf0 i j) l) (by
                have := ν.nonneg i; have := ν.nonneg j; positivity)
          _ = K * (ν.prob i * ν.prob j * Real.exp (κ * G i j / 64)) := by rw [hK]; ring
      · rw [FinDist.cond_prob_of_notMem _ hF hj, mul_zero, zero_mul]
        have := ν.nonneg i; have := ν.nonneg j; positivity
    · rw [FinDist.cond_prob_of_notMem _ hF hi, zero_mul, zero_mul]
      have := ν.nonneg i; have := ν.nonneg j; positivity
  calc ∑ i, ∑ j, (ν.cond F hF).prob i * (ν.cond F hF).prob j * f i j ^ l
      ≤ ∑ i, ∑ j, K * (ν.prob i * ν.prob j * Real.exp (κ * G i j / 64)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = K * ∑ i, ∑ j, ν.prob i * ν.prob j * Real.exp (κ * G i j / 64) := by
        rw [Finset.mul_sum]; simp only [Finset.mul_sum]
    _ ≤ K * 2 := mul_le_mul_of_nonneg_left hmgf hK0
    _ = 2 * (δ ^ 2)⁻¹ * l.factorial * (64 * c / κ) ^ l := by rw [hK]; ring

end MomentBound

section Window

variable {Y α β : Type*} [Fintype Y] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [Fintype Y] [DecidableEq α] [DecidableEq β] in
theorem tv_dotProduct_tv (x x' : α → ℝ) (y y' : β → ℝ) :
    tv x y ⬝ᵥ tv x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  rw [dotProduct_tv, dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [tv_apply]; ring

omit [Fintype Y] [DecidableEq α] in
theorem sum_mat_col (v : α × β → ℝ) (x : α → ℝ) (j : β) :
    ∑ i, mat v i j * x i = v ⬝ᵥ tv x (Pi.single j 1) := by
  rw [dotProduct_tv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.single_apply, mat_apply, mul_comm]

omit [Fintype Y] [DecidableEq β] in
theorem sum_mat_row (v : α × β → ℝ) (i : α) (x : β → ℝ) :
    ∑ j, mat v i j * x j = v ⬝ᵥ tv (Pi.single i 1) x := by
  rw [dotProduct_tv]
  simp [Pi.single_apply, mat_apply, mul_comm]

omit [Fintype Y] [DecidableEq α] [DecidableEq β] in
theorem pairResp_eq_quad {P : Matrix (α × β) (α × β) ℝ} (hPt : Pᵀ = P) (hP : P * P = P)
    (x : α → ℝ) (y : β → ℝ) : pairResp P x y = quad P (tv x y) := by
  rw [pairResp_def, dotProduct_mulVec_self, hPt, hP, quad_def]

omit [DecidableEq α] [DecidableEq β] in
/-- Since `P` is a spectral projection of `ρ = E[z z^T]`: `E ((P z) · w)² ≤ E (z · w)²`. -/
theorem sum_proj_sq_le (ν : FinDist Y) (z : Y → α × β → ℝ) {P : Matrix (α × β) (α × β) ℝ}
    (hPt : Pᵀ = P) (hρP : ∀ x, quad (moment ν.prob z) (P *ᵥ x) ≤ quad (moment ν.prob z) x)
    (w : α × β → ℝ) :
    ∑ y, ν.prob y * ((P *ᵥ z y) ⬝ᵥ w) ^ 2 ≤ ∑ y, ν.prob y * (z y ⬝ᵥ w) ^ 2 := by
  have e : ∀ y, (P *ᵥ z y) ⬝ᵥ w = (P *ᵥ w) ⬝ᵥ z y := fun y => by
    rw [dotProduct_comm, dotProduct_mulVec, ← vecMul_transpose, hPt]
  simp only [e]
  have h := hρP w
  rw [quad_def, quad_def, dotProduct_moment_mulVec, dotProduct_moment_mulVec] at h
  refine h.trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun y _ => by rw [dotProduct_comm]

omit [DecidableEq α] in
/-- The first partial-trace hypothesis of `sum_sum_bilin_le` for `H_y = mat(P (a_y ⊗ b_y))`. -/
theorem window_col_bound (ν : FinDist Y) (a : Y → α → ℝ) (b : Y → β → ℝ)
    (hb : ∀ y, b y ⬝ᵥ b y ≤ 1) {A : ℝ}
    (hA : ∀ x : α → ℝ, ∑ y, ν.prob y * (x ⬝ᵥ a y) ^ 2 ≤ A * (x ⬝ᵥ x))
    {P : Matrix (α × β) (α × β) ℝ} (hPt : Pᵀ = P)
    (hρP : ∀ x, quad (moment ν.prob fun y => tv (a y) (b y)) (P *ᵥ x) ≤
      quad (moment ν.prob fun y => tv (a y) (b y)) x) (x : α → ℝ) :
    ∑ y, ν.prob y * ∑ j, (∑ i, mat (P *ᵥ tv (a y) (b y)) i j * x i) ^ 2 ≤ A * (x ⬝ᵥ x) := by
  simp only [sum_mat_col]
  calc ∑ y, ν.prob y * ∑ j, ((P *ᵥ tv (a y) (b y)) ⬝ᵥ tv x (Pi.single j 1)) ^ 2
      = ∑ j, ∑ y, ν.prob y * ((P *ᵥ tv (a y) (b y)) ⬝ᵥ tv x (Pi.single j 1)) ^ 2 := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ j, ∑ y, ν.prob y * (tv (a y) (b y) ⬝ᵥ tv x (Pi.single j 1)) ^ 2 :=
        Finset.sum_le_sum fun j _ => sum_proj_sq_le ν (fun y => tv (a y) (b y)) hPt hρP _
    _ = ∑ y, ν.prob y * ((x ⬝ᵥ a y) ^ 2 * (b y ⬝ᵥ b y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hj : ∀ j, tv (a y) (b y) ⬝ᵥ tv x (Pi.single j 1) = (x ⬝ᵥ a y) * b y j := by
          intro j
          rw [tv_dotProduct_tv, dotProduct_comm (a y) x]
          simp [dotProduct, Pi.single_apply]
        simp only [hj]
        have hbb : b y ⬝ᵥ b y = ∑ j, b y j * b y j := rfl
        rw [hbb, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ y, ν.prob y * (x ⬝ᵥ a y) ^ 2 := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (hb y)) (ν.nonneg y)
    _ ≤ A * (x ⬝ᵥ x) := hA x

omit [DecidableEq β] in
/-- The second partial-trace hypothesis of `sum_sum_bilin_le`. -/
theorem window_row_bound (ν : FinDist Y) (a : Y → α → ℝ) (b : Y → β → ℝ)
    (ha : ∀ y, a y ⬝ᵥ a y ≤ 1) {B : ℝ}
    (hB : ∀ x : β → ℝ, ∑ y, ν.prob y * (x ⬝ᵥ b y) ^ 2 ≤ B * (x ⬝ᵥ x))
    {P : Matrix (α × β) (α × β) ℝ} (hPt : Pᵀ = P)
    (hρP : ∀ x, quad (moment ν.prob fun y => tv (a y) (b y)) (P *ᵥ x) ≤
      quad (moment ν.prob fun y => tv (a y) (b y)) x) (x : β → ℝ) :
    ∑ y, ν.prob y * ∑ i, (∑ j, mat (P *ᵥ tv (a y) (b y)) i j * x j) ^ 2 ≤ B * (x ⬝ᵥ x) := by
  simp only [sum_mat_row]
  calc ∑ y, ν.prob y * ∑ i, ((P *ᵥ tv (a y) (b y)) ⬝ᵥ tv (Pi.single i 1) x) ^ 2
      = ∑ i, ∑ y, ν.prob y * ((P *ᵥ tv (a y) (b y)) ⬝ᵥ tv (Pi.single i 1) x) ^ 2 := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ i, ∑ y, ν.prob y * (tv (a y) (b y) ⬝ᵥ tv (Pi.single i 1) x) ^ 2 :=
        Finset.sum_le_sum fun i _ => sum_proj_sq_le ν (fun y => tv (a y) (b y)) hPt hρP _
    _ = ∑ y, ν.prob y * ((x ⬝ᵥ b y) ^ 2 * (a y ⬝ᵥ a y)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hi : ∀ i, tv (a y) (b y) ⬝ᵥ tv (Pi.single i 1) x = a y i * (x ⬝ᵥ b y) := by
          intro i
          rw [tv_dotProduct_tv, dotProduct_comm (b y) x]
          simp [dotProduct, Pi.single_apply]
        simp only [hi]
        have haa : a y ⬝ᵥ a y = ∑ i, a y i * a y i := rfl
        rw [haa, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ y, ν.prob y * (x ⬝ᵥ b y) ^ 2 := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (ha y)) (ν.nonneg y)
    _ ≤ B * (x ⬝ᵥ x) := hB x

/-- **`E_{ν,ν} G ≤ A B tr P`** (lines 977–980), `G(y, y') = ‖L (z_y ⊗ z_{y'})‖²`. -/
theorem sum_sum_lmat_le (ν : FinDist Y) (a : Y → α → ℝ) (b : Y → β → ℝ)
    (ha : ∀ y, a y ⬝ᵥ a y ≤ 1) (hb : ∀ y, b y ⬝ᵥ b y ≤ 1) {A B : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x : α → ℝ, ∑ y, ν.prob y * (x ⬝ᵥ a y) ^ 2 ≤ A * (x ⬝ᵥ x))
    (hB : ∀ x : β → ℝ, ∑ y, ν.prob y * (x ⬝ᵥ b y) ^ 2 ≤ B * (x ⬝ᵥ x))
    {P : Matrix (α × β) (α × β) ℝ} (hPt : Pᵀ = P) (hP : P * P = P)
    (hρP : ∀ x, quad (moment ν.prob fun y => tv (a y) (b y)) (P *ᵥ x) ≤
      quad (moment ν.prob fun y => tv (a y) (b y)) x)
    {O : Matrix (α × β) (α × β) ℝ} {e : α × β → ℝ} (hO1 : Oᵀ * O = 1) (he0 : ∀ k, 0 ≤ e k)
    (hPO : P = O * diagonal e * Oᵀ) :
    ∑ y, ∑ y', ν.prob y * ν.prob y' *
        ((lmat P *ᵥ tv (tv (a y) (b y)) (tv (a y') (b y'))) ⬝ᵥ
          (lmat P *ᵥ tv (tv (a y) (b y)) (tv (a y') (b y')))) ≤ A * B * P.trace := by
  set H : Y → Matrix α β ℝ := fun y => mat (P *ᵥ tv (a y) (b y)) with hH
  set o : α × β → α × β → ℝ := fun k q => O q k with ho
  set X : α × β → Y → Y → ℝ := fun k y y' => ∑ j, ∑ i,
    (o k ⬝ᵥ tv (fun i' => H y i' j) (fun j' => H y' i j')) ^ 2 with hX
  have hG : ∀ y y', (lmat P *ᵥ tv (tv (a y) (b y)) (tv (a y') (b y'))) ⬝ᵥ
      (lmat P *ᵥ tv (tv (a y) (b y)) (tv (a y') (b y'))) = ∑ k, e k * X k y y' := by
    intro y y'
    have hq : ∀ v, quad P v = ∑ k, e k * (o k ⬝ᵥ v) ^ 2 := fun v => by
      rw [hPO, quad_conjDiag]; rfl
    rw [dotProduct_lmat_tv]
    simp only [pairResp_eq_quad hPt hP, hq, hX, Finset.mul_sum]
    calc ∑ j, ∑ i, ∑ k, e k * (o k ⬝ᵥ tv (fun i' => (P *ᵥ tv (a y) (b y)) (i', j))
            (fun j' => (P *ᵥ tv (a y') (b y')) (i, j'))) ^ 2
        = ∑ j, ∑ k, ∑ i, e k * (o k ⬝ᵥ tv (fun i' => (P *ᵥ tv (a y) (b y)) (i', j))
            (fun j' => (P *ᵥ tv (a y') (b y')) (i, j'))) ^ 2 :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hoo : ∀ k, o k ⬝ᵥ o k = 1 := fun k => by
    have := congrFun (congrFun hO1 k) k
    rw [Matrix.mul_apply, one_apply_eq] at this
    rw [← this]
    rfl
  have hXk : ∀ k, ∑ y, ∑ y', ν.prob y * ν.prob y' * X k y y' ≤ A * B := fun k => by
    have := sum_sum_bilin_le ν H hA0 (window_col_bound ν a b hb hA hPt hρP)
      (window_row_bound ν a b ha hB hPt hρP) (o k)
    rwa [hoo, mul_one] at this
  calc ∑ y, ∑ y', ν.prob y * ν.prob y' *
        ((lmat P *ᵥ tv (tv (a y) (b y)) (tv (a y') (b y'))) ⬝ᵥ
          (lmat P *ᵥ tv (tv (a y) (b y)) (tv (a y') (b y'))))
      = ∑ k, e k * ∑ y, ∑ y', ν.prob y * ν.prob y' * X k y y' := by
        simp only [hG, Finset.mul_sum]
        calc ∑ y, ∑ y', ∑ k, ν.prob y * ν.prob y' * (e k * X k y y')
            = ∑ y, ∑ k, ∑ y', ν.prob y * ν.prob y' * (e k * X k y y') :=
              Finset.sum_congr rfl fun y _ => Finset.sum_comm
          _ = ∑ k, ∑ y, ∑ y', ν.prob y * ν.prob y' * (e k * X k y y') := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun y' _ => by ring
    _ ≤ ∑ k, e k * (A * B) := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hXk k) (he0 k)
    _ = A * B * P.trace := by
        rw [hPO, trace_conjDiag hO1, ← Finset.sum_mul, mul_comm]

end Window

theorem isContr_one {n : Type*} [Fintype n] [DecidableEq n] : IsContr (1 : Matrix n n ℝ) :=
  isContr_of_quad isHermitian_one (fun x => by
      rw [quad_def, one_mulVec]; exact dotProduct_self_star_nonneg x)
    (fun x => by rw [quad_def, one_mulVec])

theorem dl_pos {κ : ℝ} (hκ : 0 < κ) : 0 < dl κ := by
  rw [dl_def]; exact Real.rpow_pos_of_pos hκ _

/-- **The core from a window** (§5.2, lines 947–982, data (5.3)–(5.4)). Lists `a`, `b` of
vectors of norm `≤ 1` whose second moments are `≤ A`, `≤ B`, with the mgf bound at `κ` on
`a ⊗ b`, and a contraction `M` with `κ A B tr M + 2δ ≤ E quad M (a ⊗ b)`, `δ = κ^{-1/128}`,
give a core: `P` is the spectral projection of `E[(a ⊗ b)(a ⊗ b)^T]` at `κ A B`, the labels are
conditioned on `‖P (a ⊗ b)‖² ≥ δ`, and each label carries the top singular pair of
`mat(P (a ⊗ b))`. -/
theorem core_of_window {Y : Type} [Fintype Y] (ν : FinDist Y) {α β : Type} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (a : Y → α → ℝ) (b : Y → β → ℝ)
    (ha : ∀ y, a y ⬝ᵥ a y ≤ 1) (hb : ∀ y, b y ⬝ᵥ b y ≤ 1) {κ N A B : ℝ} (hκ : 0 < κ)
    (hA0 : 0 < A) (hB0 : 0 < B)
    (hA : ∀ x : α → ℝ, ∑ y, ν.prob y * (x ⬝ᵥ a y) ^ 2 ≤ A * (x ⬝ᵥ x))
    (hB : ∀ x : β → ℝ, ∑ y, ν.prob y * (x ⬝ᵥ b y) ^ 2 ≤ B * (x ⬝ᵥ x))
    (hmgf : MgfBound ν (fun y => tv (a y) (b y)) κ)
    (hcard : (Fintype.card α * Fintype.card β : ℝ) ≤ N ^ 2) (M : Matrix (α × β) (α × β) ℝ)
    (hM : IsContr M)
    (hwin : κ * A * B * M.trace + 2 * dl κ ≤ ∑ y, ν.prob y * quad M (tv (a y) (b y))) :
    Nonempty (Core κ N) := by
  classical
  set δ := dl κ with hδdef
  have hδ : 0 < δ := dl_pos hκ
  set z : Y → α × β → ℝ := fun y => tv (a y) (b y) with hzdef
  have hz : ∀ y, z y ⬝ᵥ z y ≤ 1 := fun y => by
    show tv (a y) (b y) ⬝ᵥ tv (a y) (b y) ≤ 1
    rw [tv_dotProduct_tv]
    have h1 := ha y; have h2 := hb y
    have h3 : 0 ≤ b y ⬝ᵥ b y := dotProduct_self_star_nonneg _
    nlinarith
  set ρ := moment ν.prob z with hρdef
  have hρ : ρ.PosSemidef := posSemidef_moment ν.nonneg z
  have hθ : 0 < κ * A * B := by positivity
  obtain ⟨P, hPt, hP, htr, htrP, hρP, O, e, hO1, he0, hPO⟩ := exists_proj hρ hM hθ
  have hmean : ∀ N' : Matrix (α × β) (α × β) ℝ, (N' * ρ).trace = ∑ y, ν.prob y * quad N' (z y) :=
    fun N' => by rw [hρdef, trace_mul_moment]; rfl
  have htrρ : ρ.trace ≤ 1 := by
    have := hmean 1
    rw [Matrix.one_mul] at this
    rw [this]
    calc ∑ y, ν.prob y * quad 1 (z y) ≤ ∑ y, ν.prob y * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
            rw [quad_def, one_mulVec]; exact hz y) (ν.nonneg y)
      _ = 1 := by rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]
  -- `p_y = ‖P z_y‖² ∈ [0, 1]` and `E p ≥ 2δ`
  set p : Y → ℝ := fun y => quad P (z y) with hpdef
  have hp0 : ∀ y, 0 ≤ p y := fun y => by
    have : (P *ᵥ z y) ⬝ᵥ (P *ᵥ z y) = quad P (z y) := by
      rw [dotProduct_mulVec_self, hPt, hP, quad_def]
    rw [hpdef]; dsimp only
    rw [← this]
    exact dotProduct_self_star_nonneg _
  have hp1 : ∀ y, p y ≤ 1 := fun y => by
    have := short_proj hPt hP (z y)
    rw [dotProduct_mulVec_self, hPt, hP] at this
    exact this.trans (hz y)
  have hEp : 2 * δ ≤ ∑ y, ν.prob y * p y := by
    have h1 := hmean M
    have h2 := hmean P
    have h3 : 0 ≤ M.trace := by
      rw [Matrix.trace]; exact Finset.sum_nonneg fun i _ => hM.1.diag_nonneg
    have h4 : κ * A * B * M.trace + 2 * δ ≤ (M * ρ).trace := by rw [h1]; exact hwin
    rw [hpdef]; dsimp only
    rw [← h2]
    linarith
  -- the labels with `p_y ≥ δ`
  set F : Set Y := {y | δ ≤ p y} with hFdef
  have hFδ : δ ≤ ν.eventMass F := by
    rw [FinDist.eventMass_eq_sum_ite]
    have : ∑ y, ν.prob y * p y ≤ (∑ y, if y ∈ F then ν.prob y else 0) + δ := by
      calc ∑ y, ν.prob y * p y ≤ ∑ y, ((if y ∈ F then ν.prob y else 0) + δ * ν.prob y) :=
            Finset.sum_le_sum fun y _ => by
              have hy := ν.nonneg y
              by_cases h : y ∈ F
              · simp only [h, ite_true]
                nlinarith [hp1 y]
              · simp only [h, ite_false, zero_add]
                have : p y < δ := lt_of_not_ge h
                nlinarith
        _ = (∑ y, if y ∈ F then ν.prob y else 0) + δ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ν.sum_eq_one, mul_one]
    linarith
  have hF : 0 < ν.eventMass F := lt_of_lt_of_le hδ hFδ
  have hβ : Nonempty β := by
    rcases isEmpty_or_nonempty β with h | h
    · exfalso
      have : ∀ y, p y = 0 := fun y => by
        rw [hpdef]; dsimp only
        rw [quad_def, dotProduct]
        exact Finset.sum_of_isEmpty _
      simp only [this, mul_zero, Finset.sum_const_zero] at hEp
      linarith
    · exact h
  -- the witnesses
  have hwit : ∀ y, ∃ (σ : ℝ) (ξ : α → ℝ) (υ : β → ℝ), δ ≤ p y →
      δ ≤ σ ∧ IsWitness δ P ξ υ (σ⁻¹ • mat (P *ᵥ z y)) := fun y => by
    by_cases hy : δ ≤ p y
    · obtain ⟨σ, ξ, υ, h1, h2⟩ := exists_witness hPt hP (a y) (b y) (ha y) (hb y) hδ hy
      exact ⟨σ, ξ, υ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hy⟩
  choose σ ξ υ hσξυ using hwit
  set π := ν.cond F hF with hπdef
  refine ⟨{
      Z := Y
      π := π
      α := α
      β := β
      card_le := hcard
      P := P
      P_symm := hPt
      P_idem := hP
      ξ := ξ
      υ := υ
      C := fun y => (σ y)⁻¹ • mat (P *ᵥ z y)
      witness := fun y hy => (hσξυ y (FinDist.mem_of_cond_prob_ne_zero ν hF hy.ne')).2
      moment := ?_ }⟩
  -- the moment bound (5.4)
  set G : Y → Y → ℝ := fun y y' =>
    (lmat P *ᵥ tv (z y) (z y')) ⬝ᵥ (lmat P *ᵥ tv (z y) (z y')) with hGdef
  have hEG : ∑ y, ∑ y', ν.prob y * ν.prob y' * G y y' ≤ κ⁻¹ := by
    have h1 := sum_sum_lmat_le ν a b ha hb hA0.le hA hB hPt hP hρP hO1 he0 hPO
    have h2 : κ * A * B * P.trace ≤ 1 := htrP.trans htrρ
    have h3 : A * B * P.trace ≤ κ⁻¹ := by
      rw [show A * B * P.trace = (κ * A * B * P.trace) * κ⁻¹ by field_simp]
      exact mul_le_of_le_one_left (inv_nonneg.2 hκ.le) h2
    exact h1.trans h3
  have hmgfG : ∑ y, ∑ y', ν.prob y * ν.prob y' * Real.exp (κ * G y y' / 64) ≤ 2 := by
    have hC := isContr_conj (isContr_one (n := (α × β) × (β × α))) (short_lmat hPt hP)
    have hq : ∀ y y', quad ((lmat P)ᴴ * (1 : Matrix ((α × β) × (β × α)) ((α × β) × (β × α)) ℝ) *
        lmat P) (tv (z y) (z y')) = G y y' :=
      fun y y' => by rw [quad_conj, quad_def, one_mulVec]
    have := hmgf _ hC (by simp only [hq]; exact hEG)
    simpa only [hq] using this
  have hfG : ∀ i ∈ F, ∀ j ∈ F, pairResp P (ξ i) (υ j) ≤ (δ ^ 4)⁻¹ * G i j := by
    intro i hi j hj
    obtain ⟨hσi, Wi⟩ := hσξυ i hi
    obtain ⟨hσj, Wj⟩ := hσξυ j hj
    have hξ : ξ i = (σ i)⁻¹ • (mat (P *ᵥ z i) *ᵥ υ i) := by
      rw [← smul_mulVec, Wi.map_ups]
    have hυ : υ j = (σ j)⁻¹ • ((mat (P *ᵥ z j))ᵀ *ᵥ ξ j) := by
      rw [← smul_mulVec, ← transpose_smul, Wj.map_xi]
    have hsc : pairResp P (ξ i) (υ j) = ((σ i)⁻¹ * (σ j)⁻¹) ^ 2 *
        pairResp P (mat (P *ᵥ z i) *ᵥ υ i) ((mat (P *ᵥ z j))ᵀ *ᵥ ξ j) := by
      rw [hξ, hυ, pairResp_def, pairResp_def, tv_smul_left, tv_smul_right, mulVec_smul,
        mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul]
      ring
    have hCS := pairResp_mulVec_le P (mat (P *ᵥ z i)) (mat (P *ᵥ z j)) (υ i) (ξ j)
    rw [Wi.ups_unit, Wj.xi_unit, one_mul, one_mul] at hCS
    have hGij : ∑ j', ∑ i', pairResp P (fun i'' => mat (P *ᵥ z i) i'' j')
        (fun j'' => mat (P *ᵥ z j) i' j'') = G i j := by
      rw [hGdef]; dsimp only
      rw [dotProduct_lmat_tv]
      rfl
    rw [hGij] at hCS
    have hσ4 : ((σ i)⁻¹ * (σ j)⁻¹) ^ 2 ≤ (δ ^ 4)⁻¹ := by
      rw [← mul_inv, inv_pow, show δ ^ 4 = (δ * δ) ^ 2 by ring]
      apply inv_anti₀ (by positivity)
      have := mul_le_mul hσi hσj hδ.le (hδ.le.trans hσi)
      exact pow_le_pow_left₀ (by positivity) this 2
    have hG0 : 0 ≤ G i j := dotProduct_self_star_nonneg _
    rw [hsc]
    exact mul_le_mul hσ4 hCS (dotProduct_self_star_nonneg _) (by positivity)
  intro l _
  have := moment_of_mgf ν F hF hδ hFδ (by positivity) hκ (fun i j => pairResp P (ξ i) (υ j)) G
    (fun i j => dotProduct_self_star_nonneg _) (fun i j => dotProduct_self_star_nonneg _) hfG
    hmgfG l
  simpa only [mul_div_assoc] using this

end CommunicationComplexity.SubpolyRank.Samples.LowRank
