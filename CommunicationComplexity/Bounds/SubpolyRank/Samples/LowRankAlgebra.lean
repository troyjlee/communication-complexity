import CommunicationComplexity.Bounds.CubeRootRank.ProjectionOverlap
import CommunicationComplexity.Bounds.SubpolyRank.Samples.Mgf

/-!
# §5.2: linear algebra for the low-rank projection

Helpers for Luo's §5.2 (*A Subpolynomial Bound for the Log-Rank Problem*, Hexagon
2612.02635v1, lines 919–982), all in coordinates (`ℝ^n` as `n → ℝ`, operators as real matrices):

* `Short B`: `‖B x‖ ≤ ‖x‖` for every `x`; closed under products and Kronecker products
  (`Short.kron`), and true for isometries and orthogonal projections; `kron_mulVec_tv`:
  `(A ⊗ B)(x ⊗ y) = A x ⊗ B y`.
* `mgfBound_comp`: the exponential moment bound (5.2) passes from a list `v` to `B v` for every
  `Short B` (a test for `B v` is the conjugated test `(B ⊗ B)^T M (B ⊗ B)` for `v`).
* Quadratic forms: `quad_add_le` (`q(x + y) ≤ 2 q(x) + 2 q(y)`), `quad_sum_le`
  (`q(∑_{r ∈ s} x_r) ≤ |s| ∑ q(x_r)`), `quad_conjDiag` (the form of `O diag(d) O^T` in the frame
  `O`), and Cauchy–Schwarz for sums of vectors (`dotProduct_sum_smul_le`).
* `exp_sum_le`: Jensen's inequality for `exp` (the paper's "Jensen's inequality", line 927).
* `exists_top_pair`: a top singular pair of a real matrix, from the eigendecomposition of `H^T H`
  (line 959).
* `finrank_span_tv_le`: `dim span{u_y ⊗ u_y} ≤ (dim span{u_y})²`, which bounds the cost of the
  second entropy restriction (line 925).
-/

namespace CommunicationComplexity.SubpolyRank.Samples.LowRank

open Matrix
open scoped Kronecker

section Short

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- A matrix that does not increase Euclidean lengths: `‖B x‖ ≤ ‖x‖`. -/
def Short (B : Matrix m n ℝ) : Prop := ∀ x : n → ℝ, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ x ⬝ᵥ x

theorem short_iff (B : Matrix m n ℝ) : Short B ↔ ∀ x : n → ℝ, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ x ⬝ᵥ x :=
  Iff.rfl

theorem dotProduct_mulVec_self (B : Matrix m n ℝ) (x : n → ℝ) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (Bᵀ * B) *ᵥ x := by
  rw [← mulVec_mulVec, dotProduct_mulVec x Bᵀ, vecMul_transpose]

theorem short_of_transpose_mul_self [DecidableEq n] {B : Matrix m n ℝ} (hB : Bᵀ * B = 1) :
    Short B := fun x => by
  rw [dotProduct_mulVec_self, hB, one_mulVec]

theorem Short.mul {A : Matrix m n ℝ} {B : Matrix n p ℝ} (hA : Short A) (hB : Short B) :
    Short (A * B) := fun x => by
  rw [← mulVec_mulVec]
  exact (hA _).trans (hB x)

theorem short_one [DecidableEq n] : Short (1 : Matrix n n ℝ) := fun x => by
  rw [one_mulVec]

/-- `‖P x‖ ≤ ‖x‖` for an orthogonal projection. -/
theorem short_proj [DecidableEq n] {P : Matrix n n ℝ} (hPt : Pᵀ = P) (hP : P * P = P) :
    Short P := fun x => by
  have h1 := (CubeRootRank.one_sub_proj_posSemidef hPt hP).dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h1
  rw [dotProduct_mulVec_self, hPt, hP]
  linarith

omit [Fintype m] in
theorem kron_one_mulVec [DecidableEq q] (A : Matrix m n ℝ) (z : n × q → ℝ) (a : m) (b : q) :
    ((A ⊗ₖ (1 : Matrix q q ℝ)) *ᵥ z) (a, b) = (A *ᵥ fun j => z (j, b)) a := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Fintype m] in
theorem one_kron_mulVec [DecidableEq q] (B : Matrix m n ℝ) (z : q × n → ℝ) (a : q) (b : m) :
    (((1 : Matrix q q ℝ) ⊗ₖ B) *ᵥ z) (a, b) = (B *ᵥ fun j => z (a, j)) b := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, one_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem Short.kron_one [DecidableEq q] {A : Matrix m n ℝ} (hA : Short A) :
    Short (A ⊗ₖ (1 : Matrix q q ℝ)) := fun z => by
  have e1 : ((A ⊗ₖ (1 : Matrix q q ℝ)) *ᵥ z) ⬝ᵥ ((A ⊗ₖ (1 : Matrix q q ℝ)) *ᵥ z) =
      ∑ b, (A *ᵥ fun j => z (j, b)) ⬝ᵥ (A *ᵥ fun j => z (j, b)) := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [kron_one_mulVec, dotProduct]
  have e2 : z ⬝ᵥ z = ∑ b, (fun j => z (j, b)) ⬝ᵥ (fun j => z (j, b)) := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [dotProduct]
  rw [e1, e2]
  exact Finset.sum_le_sum fun b _ => hA _

theorem Short.one_kron [DecidableEq q] {B : Matrix m n ℝ} (hB : Short B) :
    Short ((1 : Matrix q q ℝ) ⊗ₖ B) := fun z => by
  have e1 : (((1 : Matrix q q ℝ) ⊗ₖ B) *ᵥ z) ⬝ᵥ (((1 : Matrix q q ℝ) ⊗ₖ B) *ᵥ z) =
      ∑ a, (B *ᵥ fun j => z (a, j)) ⬝ᵥ (B *ᵥ fun j => z (a, j)) := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp only [one_kron_mulVec, dotProduct]
  have e2 : z ⬝ᵥ z = ∑ a, (fun j => z (a, j)) ⬝ᵥ (fun j => z (a, j)) := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp only [dotProduct]
  rw [e1, e2]
  exact Finset.sum_le_sum fun a _ => hB _

theorem Short.kron [DecidableEq n] [DecidableEq p] {A : Matrix m n ℝ} {B : Matrix p q ℝ}
    (hA : Short A) (hB : Short B) : Short (A ⊗ₖ B) := by
  have e : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix p p ℝ)) * ((1 : Matrix n n ℝ) ⊗ₖ B) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e]
  exact hA.kron_one.mul hB.one_kron

omit [Fintype m] [Fintype p] in
/-- `(A ⊗ B)(x ⊗ y) = A x ⊗ B y`. -/
theorem kron_mulVec_tv (A : Matrix m n ℝ) (B : Matrix p q ℝ) (x : n → ℝ) (y : q → ℝ) :
    (A ⊗ₖ B) *ᵥ tv x y = tv (A *ᵥ x) (B *ᵥ y) := by
  funext ⟨r1, r2⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, tv_apply,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Short

section Transfer

variable {Y κ κ' : Type*} [Fintype Y] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- **(5.2) along a contraction.** If `B` does not increase lengths, the exponential moment bound
for the list `v` gives it for the list `B v`: a test `M` for `B v` is the test `(B ⊗ B)^T M (B ⊗ B)`
for `v`. -/
theorem mgfBound_comp {p : FinDist Y} {v : Y → κ → ℝ} {K : ℝ} (h : MgfBound p v K)
    {B : Matrix κ' κ ℝ} (hB : Short B) : MgfBound p (fun y => B *ᵥ v y) K := by
  intro M hM hmean
  have hq : ∀ y y', quad M (tv (B *ᵥ v y) (B *ᵥ v y')) =
      quad ((B ⊗ₖ B)ᴴ * M * (B ⊗ₖ B)) (tv (v y) (v y')) := fun y y' => by
    rw [quad_conj, kron_mulVec_tv]
  have hc : IsContr ((B ⊗ₖ B)ᴴ * M * (B ⊗ₖ B)) := isContr_conj hM (hB.kron hB)
  simp only [hq] at hmean ⊢
  exact h _ hc hmean

end Transfer

section Quad

variable {κ ι : Type*} [Fintype κ]

/-- The parallelogram identity for a quadratic form. -/
theorem quad_add_add_quad_sub (M : Matrix κ κ ℝ) (x y : κ → ℝ) :
    quad M (x + y) + quad M (x - y) = 2 * quad M x + 2 * quad M y := by
  simp only [quad_def, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct]
  ring

/-- `q(x + y) ≤ 2 q(x) + 2 q(y)` for a positive semidefinite form. -/
theorem quad_add_le {M : Matrix κ κ ℝ} (hM : M.PosSemidef) (x y : κ → ℝ) :
    quad M (x + y) ≤ 2 * quad M x + 2 * quad M y := by
  have h := hM.dotProduct_mulVec_nonneg (x - y)
  rw [star_trivial, ← quad_def] at h
  linarith [quad_add_add_quad_sub M x y]

/-- `2 x^T M y ≤ q(x) + q(y)` for a positive semidefinite form. -/
theorem two_mul_bilin_le {M : Matrix κ κ ℝ} (hM : M.PosSemidef) (x y : κ → ℝ) :
    2 * (x ⬝ᵥ M *ᵥ y) ≤ quad M x + quad M y := by
  have h := hM.dotProduct_mulVec_nonneg (x - y)
  rw [star_trivial] at h
  have hs : y ⬝ᵥ M *ᵥ x = x ⬝ᵥ M *ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have : Mᵀ = M := by
      have := hM.1.eq
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    rw [this]
  simp only [quad_def, mulVec_sub, dotProduct_sub, sub_dotProduct] at h ⊢
  linarith

/-- `q(∑_{r ∈ s} x_r) ≤ |s| ∑_{r ∈ s} q(x_r)` for a positive semidefinite form. -/
theorem quad_sum_le {M : Matrix κ κ ℝ} (hM : M.PosSemidef) (s : Finset ι) (x : ι → κ → ℝ) :
    quad M (∑ r ∈ s, x r) ≤ s.card * ∑ r ∈ s, quad M (x r) := by
  have e : quad M (∑ r ∈ s, x r) = ∑ r ∈ s, ∑ r' ∈ s, x r ⬝ᵥ M *ᵥ x r' := by
    rw [quad_def, mulVec_sum, sum_dotProduct]
    simp only [dotProduct_sum]
  rw [e]
  have h2 : ∀ r ∈ s, ∀ r' ∈ s, x r ⬝ᵥ M *ᵥ x r' ≤ (quad M (x r) + quad M (x r')) / 2 :=
    fun r _ r' _ => by linarith [two_mul_bilin_le hM (x r) (x r')]
  calc ∑ r ∈ s, ∑ r' ∈ s, x r ⬝ᵥ M *ᵥ x r'
      ≤ ∑ r ∈ s, ∑ r' ∈ s, (quad M (x r) + quad M (x r')) / 2 :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => h2 r hr r' hr'
    _ = s.card * ∑ r ∈ s, quad M (x r) := by
        simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_div, ← Finset.mul_sum]
        ring

/-- **Cauchy–Schwarz for a sum of vectors.** `‖∑ c_r v_r‖² ≤ (∑ c_r²)(∑ ‖v_r‖²)`. -/
theorem dotProduct_sum_smul_le (s : Finset ι) (c : ι → ℝ) (v : ι → κ → ℝ) :
    (∑ r ∈ s, c r • v r) ⬝ᵥ (∑ r ∈ s, c r • v r) ≤
      (∑ r ∈ s, c r ^ 2) * ∑ r ∈ s, v r ⬝ᵥ v r := by
  have e : ∀ a, (∑ r ∈ s, c r • v r) a = ∑ r ∈ s, c r * v r a := fun a => by
    simp [Finset.sum_apply]
  calc (∑ r ∈ s, c r • v r) ⬝ᵥ (∑ r ∈ s, c r • v r)
      = ∑ a, (∑ r ∈ s, c r * v r a) ^ 2 := by
        rw [dotProduct]
        exact Finset.sum_congr rfl fun a _ => by rw [e, sq]
    _ ≤ ∑ a, (∑ r ∈ s, c r ^ 2) * ∑ r ∈ s, v r a ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq s c fun r => v r a
    _ = (∑ r ∈ s, c r ^ 2) * ∑ r ∈ s, v r ⬝ᵥ v r := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun r _ => by simp [dotProduct, sq]

/-- The quadratic form of `O diag(d) O^T` in the frame `O`. -/
theorem quad_conjDiag [DecidableEq κ] (O : Matrix κ κ ℝ) (d x : κ → ℝ) :
    quad (O * diagonal d * Oᵀ) x = ∑ l, d l * (Oᵀ *ᵥ x) l ^ 2 := by
  rw [quad_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem trace_mul_diagonal [DecidableEq κ] (N : Matrix κ κ ℝ) (d : κ → ℝ) :
    (N * diagonal d).trace = ∑ p, N p p * d p := by
  simp [Matrix.trace, mul_diagonal]

end Quad

/-- **Jensen's inequality for `exp`.** For weights `w ≥ 0` summing to one,
`exp(∑ w X) ≤ ∑ w exp(X)` (the tangent line at the mean). -/
theorem exp_sum_le {I : Type*} [Fintype I] {w X : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) : Real.exp (∑ i, w i * X i) ≤ ∑ i, w i * Real.exp (X i) := by
  set a := ∑ i, w i * X i with ha
  clear_value a
  have h : ∀ i, Real.exp a * (X i - a + 1) ≤ Real.exp (X i) := fun i => by
    have h1 := Real.add_one_le_exp (X i - a)
    calc Real.exp a * (X i - a + 1) ≤ Real.exp a * Real.exp (X i - a) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
      _ = Real.exp (X i) := by rw [← Real.exp_add]; ring_nf
  have e1 : ∑ i, w i * (Real.exp a * (X i - a + 1)) =
      Real.exp a * ∑ i, w i * X i - Real.exp a * a * ∑ i, w i + Real.exp a * ∑ i, w i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  calc Real.exp a = ∑ i, w i * (Real.exp a * (X i - a + 1)) := by
        rw [e1, hw1, ← ha]; ring
    _ ≤ ∑ i, w i * Real.exp (X i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

section TopPair

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- **A top singular pair.** For a real matrix `H` (with `β` nonempty) there are `σ ≥ 0` and a
unit vector `υ` with `H^T H υ = σ² υ` and `‖H x‖ ≤ σ ‖x‖` for every `x`: `σ²` is the largest
eigenvalue of `H^T H`. -/
theorem exists_top_pair [Nonempty β] (H : Matrix α β ℝ) :
    ∃ (σ : ℝ) (υ : β → ℝ), 0 ≤ σ ∧ υ ⬝ᵥ υ = 1 ∧ Hᵀ *ᵥ (H *ᵥ υ) = σ ^ 2 • υ ∧
      ∀ x, (H *ᵥ x) ⬝ᵥ (H *ᵥ x) ≤ σ ^ 2 * (x ⬝ᵥ x) := by
  have hG : (Hᵀ * H).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self H
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨O, d, hO1, hO2, hd, hGd, -⟩ := CubeRootRank.exists_specProj_frame hG
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image d Finset.univ_nonempty
  have hsq : Real.sqrt (d k) ^ 2 = d k := Real.sq_sqrt (hd k)
  refine ⟨Real.sqrt (d k), O *ᵥ Pi.single k 1, Real.sqrt_nonneg _, ?_, ?_, fun x => ?_⟩
  · rw [dotProduct_mulVec_self, hO1, one_mulVec]
    simp
  · have hGO : Hᵀ * H * O = O * diagonal d := by
      rw [hGd, Matrix.mul_assoc, hO1, Matrix.mul_one]
    rw [hsq, mulVec_mulVec, mulVec_mulVec, hGO, ← mulVec_mulVec, diagonal_mulVec_single,
      ← mulVec_smul]
    congr 1
    funext j
    simp [Pi.single_apply]
  · rw [dotProduct_mulVec_self, hsq, ← quad_def, hGd, quad_conjDiag]
    have hx : ∑ l, (Oᵀ *ᵥ x) l ^ 2 = x ⬝ᵥ x := by
      have := dotProduct_mulVec_self Oᵀ x
      rw [transpose_transpose, hO2, one_mulVec] at this
      rw [← this, dotProduct]
      exact Finset.sum_congr rfl fun l _ => sq _
    calc ∑ l, d l * (Oᵀ *ᵥ x) l ^ 2 ≤ ∑ l, d k * (Oᵀ *ᵥ x) l ^ 2 :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_right (hk l (Finset.mem_univ l)) (sq_nonneg _)
      _ = d k * (x ⬝ᵥ x) := by rw [← Finset.mul_sum, hx]

end TopPair

section Tensor

variable {α β I : Type*}

theorem tv_sum_left (s : Finset I) (f : I → α → ℝ) (y : β → ℝ) :
    tv (∑ i ∈ s, f i) y = ∑ i ∈ s, tv (f i) y := by
  funext q
  simp [tv_apply, Finset.sum_apply, Finset.sum_mul]

theorem tv_sum_right (x : α → ℝ) (s : Finset I) (f : I → β → ℝ) :
    tv x (∑ i ∈ s, f i) = ∑ i ∈ s, tv x (f i) := by
  funext q
  simp [tv_apply, Finset.sum_apply, Finset.mul_sum]

theorem tv_smul_left (c : ℝ) (x : α → ℝ) (y : β → ℝ) : tv (c • x) y = c • tv x y := by
  funext q
  simp [tv_apply, mul_assoc]

theorem tv_smul_right (c : ℝ) (x : α → ℝ) (y : β → ℝ) : tv x (c • y) = c • tv x y := by
  funext q
  simp only [tv_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem tv_add_left (x x' : α → ℝ) (y : β → ℝ) : tv (x + x') y = tv x y + tv x' y := by
  funext q
  simp [tv_apply, add_mul]

theorem tv_add_right (x : α → ℝ) (y y' : β → ℝ) : tv x (y + y') = tv x y + tv x y' := by
  funext q
  simp [tv_apply, mul_add]

/-- The list `u_y ⊗ u_y` spans at most `d²` dimensions, `d = dim span{u_y}`. -/
theorem finrank_span_tv_le {Y ι : Type*} [Fintype ι] (u : Y → ι → ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun y => tv (u y) (u y))) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ^ 2 := by
  classical
  set V := Submodule.span ℝ (Set.range u) with hV
  set b := Module.finBasis ℝ V
  set e : Fin (Module.finrank ℝ V) → ι → ℝ := fun a => (b a : ι → ℝ) with he
  have hle : Submodule.span ℝ (Set.range fun y => tv (u y) (u y)) ≤
      Submodule.span ℝ (Set.range fun q : Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V) =>
        tv (e q.1) (e q.2)) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    have hy : u y ∈ V := Submodule.subset_span ⟨y, rfl⟩
    set c := b.repr ⟨u y, hy⟩
    have hrep : u y = ∑ a, c a • e a := by
      have h1 := congrArg Subtype.val (b.sum_repr ⟨u y, hy⟩)
      rw [Submodule.coe_sum] at h1
      simpa [he] using h1.symm
    simp only [SetLike.mem_coe]
    rw [hrep, tv_sum_left]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [tv_sum_right]
    refine Submodule.sum_mem _ fun a' _ => ?_
    rw [tv_smul_left, tv_smul_right]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(a, a'), rfl⟩))
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range fun y => tv (u y) (u y)))
      ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun q :
          Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V) => tv (e q.1) (e q.2))) :=
        Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V)) :=
        finrank_range_le_card _
    _ = Module.finrank ℝ V ^ 2 := by simp [sq]

end Tensor

end CommunicationComplexity.SubpolyRank.Samples.LowRank
