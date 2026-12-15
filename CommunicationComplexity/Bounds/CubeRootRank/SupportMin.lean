import CommunicationComplexity.Bounds.CubeRootRank.SpectralFloor

/-!
# Minimization over supports, and the spectral floor

Song–Zhang construct the law `λ` of the lemma "A regular marginal law on the rows or columns
of a sign matrix" by minimizing `KL(λ ‖ π) + (V_E(λ) + 2Φ(E)) / V` over nonempty subsets `E`
of the support of `π` and laws `λ` supported in `E`. This file formalizes that minimization
and derives the spectral floor `B ⪰ n^{-16} I`, an intermediate claim in the paper's proof of
Part (b), from the comparison step `floor_step_lt` of `SpectralFloor.lean`.

## Setting

* `u : ι → m → ℤ` is a finite family of integer vectors (the sign vectors in at most `n + 1`
  coordinates), and `π : ι → ℝ` a prior with every `π_i > 0`: the index type `ι` is the support
  of the paper's `π`.
* `SupportFrame u E` is the data the paper attaches to a subset `E`: lattice coordinates `v_i`
  of the vectors `u_i`, `i ∈ E` (`LatticeCoords`), of dimension `dim`; a determinant-maximizing
  second moment `A` (`IsDetMax`, the paper's `A_E`); and a matrix `S` with `S A S^T = I`. The
  normalized vectors are `vec i = S v_i` for `i ∈ E`, and `0` for `i ∉ E`; the potential is
  `pot ℓ = phi ℓ A = log det(d A) + 6 d ℓ`. The paper takes `S = A^{-1/2}`; any `S` with
  `S A S^T = I` differs from it by an orthogonal factor on the left, which changes neither
  `‖z_i‖`, nor `V_E`, nor the conclusions below.
* `supportObj π V ε ℓ F lam = KL(lam ‖ π) + (V_E(lam) + 2Φ(E)) / V` for a frame `F` of `E`.
  Laws are functions on `ι` that vanish outside `E`.
* `IsSupportMin Fr π V ε ℓ E hE lam`: for a choice `Fr` of a frame for every nonempty subset,
  `(E, lam)` minimizes the objective over all nonempty `E'` and all laws vanishing outside
  `E'`.

## Results

* `exists_supportFrame`: every nonempty subset has a frame.
* `exists_isSupportMin`: a minimizing pair exists.
* `IsSupportMin.isObjMin`: for `π_i > 0`, `V > 0`, `ε > 0`, the restriction of `lam` to `E`
  minimizes the fixed-support objective of `MarginalVariation.lean`, so the results there and in `SecondVariation.lean`,
  `VarianceBound.lean` apply to it. In particular `lam_i > 0` on `E` (`IsSupportMin.pos`), so
  `E` is the support of `lam`.
* `SupportFrame.vec_dotProduct_vec_le`: `‖z_i‖² ≤ d`. `SupportFrame.dim_le_card`: `d` is at
  most the number of coordinates.
* `IsSupportMin.posSemidef_moment_sub`: **the spectral floor**. With `N ≥ 1000`, at most
  `N + 1` coordinates, `ε = N^{-100}`, `η = N^{-16}`, `ℓ = log(2N + 2)`, `0 < V ≤ N`, a prior
  of total mass at most one, and `KL(lam ‖ π) ≤ N²`: `E_lam[z z^T] ⪰ η I`.
* `IsSupportMin.posSemidef_moment_restrict_sub`: the floor in the form `B ⪰ ε I` on the
  subtype of `E`, which is the hypothesis of Parts (c) and (d) in `VarianceBound.lean`;
  `IsSupportMin.variance_le` and `IsSupportMin.trace_mul_sub_two_le` are those two parts for a
  minimizing pair.

## The proof of the floor

If `B = U diag(β) U^T` has an eigenvalue below `η`, let `L = lowSupport U β η s z` with
`s = N^{-2}` and `E' = L ∩ E`. It is nonempty because `lam(L) > 0`. Let `F'` be the frame of
`E'` and `T` the integer transition matrix between the lattice coordinates
(`LatticeCoords.phi_sub_phi_ge`). Then `z_i = R z'_i` on `E'` with `R = S T S'⁻¹`, `R` is
injective, `det(R^T R) = det(T^T A⁻¹ T) det A'`, and the maximizing law of `E'` has second
moment `I` in the coordinates `z'`. So `floor_step_lt` applies and gives a strictly smaller
objective at `(E', lam(· | L))`, contradicting minimality.

## Differences from the paper, and what is not proved

* The hypothesis `KL(lam ‖ π) ≤ N²` stands for the paper's Part (a) bound
  `KL(λ ‖ π) = O(k log 2n)`, which needs `0 ≤ Φ(E) ≤ 8 d ℓ`. In this file the floor, and with
  it Parts (c) and (d), are proved for a minimizing pair **under this hypothesis**.
  `PotentialBounds.lean` proves the bounds on `Φ` and derives the hypothesis for sign vectors,
  a probability prior and `V ≥ 1` (`IsSupportMin.klSum_le_sq`,
  `IsSupportMin.posSemidef_moment_sub_of_sign`).
* The paper's `A_E` is the unique maximizer and `Φ(E)` does not depend on the lattice basis.
  Neither fact is formalized or needed: the theorems hold for every choice `Fr` of frames.
* "`n` sufficiently large" is `N ≥ 1000`, and the paper's `V = n/k` enters through
  `0 < V ≤ N`.
* Not proved in this file: `‖e(i)‖ ≤ n^{10}` (Part (b) as stated in the paper) and the
  representation `e = F^T z` of evaluation vectors in the span of the chosen coordinate
  functions, which are in `Evaluation.lean`; the choice of the coordinates and the assembly
  of the lemma, which are in `RegularMarginal.lean`. Not proved anywhere: the positive-part
  form of Part (d).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {ι m : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Functions on a subset and their extensions by zero -/

/-- The extension by zero of a function on the subset `E`. -/
def extendZero {α : Type*} [Zero α] (E : Finset ι) (f : E → α) : ι → α :=
  fun i => if h : i ∈ E then f ⟨i, h⟩ else 0

omit [Fintype ι] in
theorem extendZero_of_mem {α : Type*} [Zero α] {E : Finset ι} (f : E → α) {i : ι}
    (hi : i ∈ E) : extendZero E f i = f ⟨i, hi⟩ := by
  simp [extendZero, hi]

omit [Fintype ι] in
theorem extendZero_of_notMem {α : Type*} [Zero α] {E : Finset ι} (f : E → α) {i : ι}
    (hi : i ∉ E) : extendZero E f i = 0 := by
  simp [extendZero, hi]

omit [Fintype ι] in
theorem extendZero_coe {α : Type*} [Zero α] {E : Finset ι} (f : E → α) (i : E) :
    extendZero E f i = f i := by
  rw [extendZero_of_mem f i.2]

omit [DecidableEq ι] in
/-- A sum of a function vanishing outside `E` is the sum over the subtype of `E`. -/
theorem sum_eq_sum_coe {M : Type*} [AddCommMonoid M] {E : Finset ι} {g : ι → M}
    (h : ∀ i, i ∉ E → g i = 0) : ∑ i, g i = ∑ i : E, g i := by
  rw [Finset.sum_coe_sort E g]
  exact (Finset.sum_subset (Finset.subset_univ E) fun i _ hi => h i hi).symm

omit [DecidableEq ι] in
theorem klSum_restrict {E : Finset ι} {lam : ι → ℝ} (h : ∀ i, i ∉ E → lam i = 0)
    (π : ι → ℝ) : klSum lam π = klSum (fun i : E => lam i) fun i : E => π i := by
  rw [klSum_def, klSum_def]
  exact sum_eq_sum_coe (g := fun i => lam i * Real.log (lam i / π i))
    fun i hi => by simp [h i hi]

omit [DecidableEq ι] in
theorem moment_restrict {n : Type*} {E : Finset ι} {lam : ι → ℝ}
    (h : ∀ i, i ∉ E → lam i = 0) (z : ι → n → ℝ) :
    moment lam z = moment (fun i : E => lam i) fun i : E => z i := by
  rw [moment_def, moment_def]
  exact sum_eq_sum_coe (g := fun i => lam i • vecMulVec (z i) (z i))
    fun i hi => by simp [h i hi]

omit [DecidableEq ι] in
theorem isLaw_restrict {E : Finset ι} {lam : ι → ℝ} (hlam : IsLaw lam)
    (h : ∀ i, i ∉ E → lam i = 0) : IsLaw fun i : E => lam i :=
  ⟨fun i => hlam.1 i, by rw [← sum_eq_sum_coe h]; exact hlam.2⟩

theorem isLaw_extendZero {E : Finset ι} {rho : E → ℝ} (hrho : IsLaw rho) :
    IsLaw (extendZero E rho) := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i ∈ E
    · rw [extendZero_of_mem rho hi]; exact hrho.1 _
    · rw [extendZero_of_notMem rho hi]
  · rw [sum_eq_sum_coe fun i hi => extendZero_of_notMem rho hi]
    simp only [extendZero_coe]
    exact hrho.2

/-! ### Frames -/

/-- The data attached to a subset `E`: lattice coordinates of the vectors `u_i`, `i ∈ E`, a
determinant-maximizing second moment `A` of the coordinate vectors, and a matrix `S` with
`S A S^T = I`, which normalizes the coordinates. -/
structure SupportFrame (u : ι → m → ℤ) (E : Finset ι) where
  /-- The dimension of the span of the `u_i`, `i ∈ E`. -/
  dim : ℕ
  /-- Lattice coordinates for the family `u_i`, `i ∈ E`. -/
  coords : LatticeCoords (fun i : E => u i) (Fin dim)
  /-- The maximizing second moment, the paper's `A_E`. -/
  A : Matrix (Fin dim) (Fin dim) ℝ
  isDetMax : IsDetMax (fun i : E => castVec (coords.coord i)) A
  /-- The normalization, the paper's `A_E^{-1/2}` up to an orthogonal factor. -/
  S : Matrix (Fin dim) (Fin dim) ℝ
  mul_mul_transpose : S * A * Sᵀ = 1

omit [Fintype ι] [DecidableEq ι] in
/-- Every nonempty subset has a frame. -/
theorem exists_supportFrame [Finite m] (u : ι → m → ℤ) {E : Finset ι} (hE : E.Nonempty) :
    Nonempty (SupportFrame u E) := by
  have : Nonempty E := hE.to_subtype
  obtain ⟨d, ⟨L⟩⟩ := exists_latticeCoords fun i : E => u i
  obtain ⟨A, hA⟩ := exists_isDetMax fun i : E => castVec (L.coord i)
  have hApos : A.PosDef := hA.posDef L.span_coord
  obtain ⟨R, hRt, hRR, hRu⟩ := exists_sqrt_of_posDef hApos.inv
  refine ⟨⟨d, L, A, hA, R, ?_⟩⟩
  have hAu : IsUnit A.det := hApos.det_pos.ne'.isUnit
  have h1 : R * R * A = 1 := by rw [hRR]; exact Matrix.nonsing_inv_mul _ hAu
  have h2 : R * (R * A) = 1 := by rw [← Matrix.mul_assoc]; exact h1
  have h3 : R * A * R = 1 := mul_eq_one_comm.1 h2
  rw [hRt]; exact h3

namespace SupportFrame

variable {u : ι → m → ℤ} {E : Finset ι} (F : SupportFrame u E)

/-- The normalized vector `z_i = S v_i` of `i ∈ E`, and `0` for `i ∉ E`. -/
noncomputable def vec (i : ι) : Fin F.dim → ℝ :=
  if h : i ∈ E then F.S *ᵥ castVec (F.coords.coord ⟨i, h⟩) else 0

omit [Fintype ι] in
theorem vec_of_mem {i : ι} (hi : i ∈ E) :
    F.vec i = F.S *ᵥ castVec (F.coords.coord ⟨i, hi⟩) := by
  simp [vec, hi]

omit [Fintype ι] in
theorem vec_of_notMem {i : ι} (hi : i ∉ E) : F.vec i = 0 := by
  simp [vec, hi]

omit [Fintype ι] in
theorem vec_coe (i : E) : F.vec i = F.S *ᵥ castVec (F.coords.coord i) := by
  rw [F.vec_of_mem i.2]

/-- The potential `Φ(E) = log det(d A_E) + 6 d ℓ`. -/
noncomputable def pot (ℓ : ℝ) : ℝ := phi ℓ F.A

omit [Fintype ι] [DecidableEq ι] in
theorem pot_def (ℓ : ℝ) : F.pot ℓ = phi ℓ F.A := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem posDef_A : F.A.PosDef := F.isDetMax.posDef F.coords.span_coord

omit [Fintype ι] [DecidableEq ι] in
theorem det_S_mul_det_A_mul_det_S : F.S.det * F.A.det * F.S.det = 1 := by
  have := congrArg Matrix.det F.mul_mul_transpose
  rwa [det_mul, det_mul, det_transpose, det_one] at this

omit [Fintype ι] [DecidableEq ι] in
theorem det_S_ne_zero : F.S.det ≠ 0 := by
  intro h
  have := F.det_S_mul_det_A_mul_det_S
  rw [h] at this
  simp at this

omit [Fintype ι] [DecidableEq ι] in
theorem transpose_mul_S : F.Sᵀ * F.S = F.A⁻¹ := by
  have h1 : F.Sᵀ * (F.S * F.A) = 1 := mul_eq_one_comm.1 F.mul_mul_transpose
  rw [← Matrix.mul_assoc] at h1
  exact (Matrix.inv_eq_left_inv h1).symm

omit [Fintype ι] in
/-- `‖z_i‖² ≤ d`: the first variation at the determinant maximizer. -/
theorem vec_dotProduct_vec_le (i : ι) : F.vec i ⬝ᵥ F.vec i ≤ F.dim := by
  by_cases hi : i ∈ E
  · have h := F.isDetMax.dotProduct_inv_mulVec_le F.coords.span_coord ⟨i, hi⟩
    rw [← F.transpose_mul_S, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      Fintype.card_fin] at h
    rw [F.vec_of_mem hi]
    exact h
  · rw [F.vec_of_notMem hi]
    simp

omit [Fintype ι] [DecidableEq ι] in
/-- The dimension of a frame is at most the number of coordinates. -/
theorem dim_le_card [Fintype m] : F.dim ≤ Fintype.card m := by
  have h := F.coords.card_eq_finrank
  rw [Fintype.card_fin] at h
  rw [h]
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : E => castVec (u i)))
      ≤ Module.finrank ℝ (m → ℝ) := Submodule.finrank_le _
    _ = Fintype.card m := Module.finrank_fintype_fun_eq_card ℝ

/-- The second moment of the normalized vectors under a law on `E`. -/
theorem moment_extendZero_vec (τ : E → ℝ) :
    moment (extendZero E τ) F.vec =
      F.S * moment τ (fun i : E => castVec (F.coords.coord i)) * F.Sᵀ := by
  rw [moment_restrict (fun i hi => extendZero_of_notMem τ hi), mul_moment_mul_transpose]
  simp only [extendZero_coe, vec_coe]

end SupportFrame

/-! ### The objective and its minimizers -/

/-- The objective `KL(lam ‖ π) + (V_E(lam) + 2Φ(E)) / V` at a frame `F` of `E`. -/
noncomputable def supportObj {u : ι → m → ℤ} {E : Finset ι} (π : ι → ℝ) (V ε ℓ : ℝ)
    (F : SupportFrame u E) (lam : ι → ℝ) : ℝ :=
  klSum lam π + (regPot ε F.vec lam + 2 * F.pot ℓ) / V

theorem supportObj_def {u : ι → m → ℤ} {E : Finset ι} (π : ι → ℝ) (V ε ℓ : ℝ)
    (F : SupportFrame u E) (lam : ι → ℝ) :
    supportObj π V ε ℓ F lam = klSum lam π + (regPot ε F.vec lam + 2 * F.pot ℓ) / V := rfl

/-- For a law vanishing outside `E` the objective is the fixed-support objective of the
restriction to `E`, plus the constant `2Φ(E) / V`. -/
theorem supportObj_eq_objective {u : ι → m → ℤ} {E : Finset ι} (π : ι → ℝ) (V ε ℓ : ℝ)
    (F : SupportFrame u E) {lam : ι → ℝ} (h : ∀ i, i ∉ E → lam i = 0) :
    supportObj π V ε ℓ F lam =
      objective (fun i : E => π i) V ε (fun i : E => F.vec i) (fun i : E => lam i) +
        2 * F.pot ℓ / V := by
  rw [supportObj_def, objective_def, regPot_def, regPot_def, klSum_restrict h π,
    moment_restrict h F.vec, add_div]
  ring

/-- `(E, lam)` minimizes the objective over all nonempty subsets `E'` and all laws vanishing
outside `E'`, for the choice `Fr` of frames. -/
def IsSupportMin {u : ι → m → ℤ} (Fr : ∀ E : Finset ι, E.Nonempty → SupportFrame u E)
    (π : ι → ℝ) (V ε ℓ : ℝ) (E : Finset ι) (hE : E.Nonempty) (lam : ι → ℝ) : Prop :=
  IsLaw lam ∧ (∀ i, i ∉ E → lam i = 0) ∧
    ∀ (E' : Finset ι) (hE' : E'.Nonempty) (rho : ι → ℝ), IsLaw rho →
      (∀ i, i ∉ E' → rho i = 0) →
      supportObj π V ε ℓ (Fr E hE) lam ≤ supportObj π V ε ℓ (Fr E' hE') rho

/-- A minimizing pair exists: there are finitely many subsets, and on each the fixed-support
objective has a minimizer. -/
theorem exists_isSupportMin [Nonempty ι] {u : ι → m → ℤ}
    (Fr : ∀ E : Finset ι, E.Nonempty → SupportFrame u E) {π : ι → ℝ} (hπ : ∀ i, 0 < π i)
    {V : ℝ} (hV : 0 < V) {ε : ℝ} (hε : 0 < ε) (ℓ : ℝ) :
    ∃ (E : Finset ι) (hE : E.Nonempty) (lam : ι → ℝ), IsSupportMin Fr π V ε ℓ E hE lam := by
  have hmin : ∀ E : {E : Finset ι // E.Nonempty}, ∃ lamE : E.1 → ℝ,
      IsObjMin (fun i : E.1 => π i) V ε (fun i : E.1 => (Fr E.1 E.2).vec i) lamE := fun E =>
    haveI : Nonempty E.1 := E.2.to_subtype
    exists_isObjMin (ι := E.1) (π := fun i : E.1 => π i) (fun i => hπ i) hV hε
      fun i : E.1 => (Fr E.1 E.2).vec i
  choose lamE hlamE using hmin
  have : Nonempty {E : Finset ι // E.Nonempty} :=
    ⟨⟨Finset.univ, Finset.univ_nonempty⟩⟩
  obtain ⟨E₀, hE₀⟩ := Finite.exists_min fun E : {E : Finset ι // E.Nonempty} =>
    supportObj π V ε ℓ (Fr E.1 E.2) (extendZero E.1 (lamE E))
  refine ⟨E₀.1, E₀.2, extendZero E₀.1 (lamE E₀), isLaw_extendZero (hlamE E₀).1,
    fun i hi => extendZero_of_notMem _ hi, fun E' hE' rho hrho hrho0 => ?_⟩
  refine (hE₀ ⟨E', hE'⟩).trans ?_
  rw [supportObj_eq_objective π V ε ℓ _ fun i hi => extendZero_of_notMem _ hi,
    supportObj_eq_objective π V ε ℓ _ hrho0]
  have h := (hlamE ⟨E', hE'⟩).2 _ (isLaw_restrict hrho hrho0)
  simp only [extendZero_coe]
  linarith

namespace IsSupportMin

variable {u : ι → m → ℤ} {Fr : ∀ E : Finset ι, E.Nonempty → SupportFrame u E} {π : ι → ℝ}
  {V ε ℓ : ℝ} {E : Finset ι} {hE : E.Nonempty} {lam : ι → ℝ}

/-- The restriction of a minimizing law to its subset minimizes the fixed-support objective of
`MarginalVariation.lean`. The proof does not use `π_i > 0`, `V > 0` or `ε > 0`; the hypotheses
exclude zero prior weights, where `klSum` is not the relative entropy, and `V = 0` or `ε = 0`,
where division by zero changes the objective. -/
theorem isObjMin (g : IsSupportMin Fr π V ε ℓ E hE lam) (_hπ : ∀ i, 0 < π i) (_hV : 0 < V)
    (_hε : 0 < ε) :
    IsObjMin (fun i : E => π i) V ε (fun i : E => (Fr E hE).vec i) (fun i : E => lam i) := by
  refine ⟨isLaw_restrict g.1 g.2.1, fun rho hrho => ?_⟩
  have h := g.2.2 E hE (extendZero E rho) (isLaw_extendZero hrho)
    fun i hi => extendZero_of_notMem _ hi
  rw [supportObj_eq_objective π V ε ℓ _ g.2.1,
    supportObj_eq_objective π V ε ℓ _ fun i hi => extendZero_of_notMem _ hi] at h
  simp only [extendZero_coe] at h
  linarith

/-- A minimizing law is positive on its subset, which is therefore its support. -/
theorem pos (g : IsSupportMin Fr π V ε ℓ E hE lam) (hπ : ∀ i, 0 < π i) (hV : 0 < V)
    (hε : 0 < ε) {i : ι} (hi : i ∈ E) : 0 < lam i :=
  (g.isObjMin hπ hV hε).pos (fun i => hπ i) hV hε ⟨i, hi⟩

/-- **The spectral floor.** The paper's parameters: `N ≥ 1000`, at most `N + 1` coordinates,
`ε = N^{-100}`, `η = N^{-16}`, `ℓ = log(2N + 2)`, `0 < V ≤ N`; a positive prior of total mass
at most one. If `(E, lam)` minimizes the objective over supports and `KL(lam ‖ π) ≤ N²`, then
`B = E_lam[z z^T] ⪰ η I` in the normalized coordinates of `E`. -/
theorem posSemidef_moment_sub [Fintype m] {N : ℕ} (hN : 1000 ≤ N)
    (hcard : Fintype.card m ≤ N + 1) {η : ℝ} (hε : ε = (N : ℝ)⁻¹ ^ 100)
    (hη : η = (N : ℝ)⁻¹ ^ 16) (hℓ : ℓ = Real.log (2 * N + 2)) (hπ : ∀ i, 0 < π i)
    (hπ1 : ∑ i, π i ≤ 1) (hV : 0 < V) (hVN : V ≤ N)
    (g : IsSupportMin Fr π V ε ℓ E hE lam) (hKL : klSum lam π ≤ (N : ℝ) ^ 2) :
    (moment lam (Fr E hE).vec - η • (1 : Matrix _ _ ℝ)).PosSemidef := by
  set F := Fr E hE with hF
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (N : ℝ)⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact inv_pos.2 hN0
  have hx1 : x ≤ 1 / 1000 := by
    rw [hx, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hNr
  have hNx : N * x = 1 := by rw [hx]; exact mul_inv_cancel₀ hN0.ne'
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (N : ℝ)⁻¹ ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hBH : (moment lam F.vec).IsHermitian := isHermitian_moment _ _
  obtain ⟨U, hU1, hU2, hB⟩ := exists_orthogonal_diag hBH
  set β := hBH.eigenvalues with hβ
  have hall : ∀ j, η ≤ β j := by
    by_contra hcon
    push Not at hcon
    -- the subsupport is nonempty
    set L := lowSupport U β η s F.vec with hL
    have hmass := one_sub_sum_lowSupport_le g.1 hU1 hB η hs0
    have hdim : (F.dim : ℝ) ≤ N + 1 := by
      exact_mod_cast F.dim_le_card.trans hcard
    have hh : (Fintype.card {j // β j < η} : ℝ) ≤ N + 1 := by
      have : Fintype.card {j // β j < η} ≤ Fintype.card (Fin F.dim) := Fintype.card_subtype_le _
      rw [Fintype.card_fin] at this
      exact le_trans (by exact_mod_cast this) hdim
    have hratio : η / s = x ^ 14 := by
      rw [hη, hs, ← hx]
      field_simp
    have hq : 0 < ∑ i ∈ L, lam i := by
      have h1 : (Fintype.card {j // β j < η} : ℝ) * η / s ≤ (N + 1) * x ^ 14 := by
        rw [mul_div_assoc, hratio]
        exact mul_le_mul_of_nonneg_right hh (by positivity)
      have h2 : (N + 1) * x ^ 14 = x ^ 13 + x ^ 14 := by
        have : (N : ℝ) * x ^ 14 = x ^ 13 := by
          calc (N : ℝ) * x ^ 14 = N * x * x ^ 13 := by ring
            _ = x ^ 13 := by rw [hNx, one_mul]
        linarith
      have h3 : x ^ 13 ≤ 1 / 1000 :=
        (pow_le_of_le_one hx0.le (by linarith) (by norm_num)).trans hx1
      have h4 : x ^ 14 ≤ 1 / 1000 :=
        (pow_le_of_le_one hx0.le (by linarith) (by norm_num)).trans hx1
      linarith
    obtain ⟨i₀, hi₀L, hi₀⟩ : ∃ i ∈ L, 0 < lam i := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos h
      linarith
    have hi₀E : i₀ ∈ E := by
      by_contra h
      have := g.2.1 i₀ h
      linarith
    set E' : Finset ι := L.filter (· ∈ E) with hE'def
    have hE' : E'.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀L, hi₀E⟩⟩
    have hE'E : ∀ {i}, i ∈ E' → i ∈ E := fun hi => (Finset.mem_filter.1 hi).2
    set F' := Fr E' hE' with hF'
    -- the transition between the lattice coordinates
    let f : E' → E := fun i => ⟨i.1, hE'E i.2⟩
    obtain ⟨T, -, hT2, hT3, hΦ⟩ := F.coords.phi_sub_phi_ge ℓ f F'.coords F.isDetMax F'.isDetMax
    have hS'u : IsUnit F'.S.det := F'.det_S_ne_zero.isUnit
    have hSinj : Function.Injective F.S.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
        F.det_S_ne_zero.isUnit)
    have hS'inj : Function.Injective F'.S⁻¹.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
        ((Matrix.isUnit_nonsing_inv_det_iff).2 hS'u))
    set R : Matrix (Fin F.dim) (Fin F'.dim) ℝ := F.S * castMat T * F'.S⁻¹ with hR
    have hRinj : Function.Injective R.mulVec := by
      intro a b hab
      rw [hR, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at hab
      exact hS'inj (hT3 (hSinj hab))
    have hz : ∀ i ∈ L, F.vec i = R *ᵥ F'.vec i := by
      intro i hiL
      by_cases hiE : i ∈ E
      · have hiE' : i ∈ E' := Finset.mem_filter.2 ⟨hiL, hiE⟩
        rw [F.vec_of_mem hiE, F'.vec_of_mem hiE', hR, mulVec_mulVec, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hS'u, Matrix.mul_one, ← mulVec_mulVec, castMat_mulVec,
          hT2 ⟨i, hiE'⟩]
      · have hiE' : i ∉ E' := fun h => hiE (hE'E h)
        rw [F.vec_of_notMem hiE, F'.vec_of_notMem hiE', mulVec_zero]
    -- the maximizing law of `E'`
    obtain ⟨τ', hτ', hA', -⟩ := F'.isDetMax
    have hτ : IsLaw (extendZero E' τ') := isLaw_extendZero hτ'
    have hτE : ∀ i, i ∉ L → extendZero E' τ' i = 0 := fun i hi =>
      extendZero_of_notMem _ fun h => hi (Finset.mem_filter.1 h).1
    have hτ1 : moment (extendZero E' τ') F'.vec = 1 := by
      rw [F'.moment_extendZero_vec, ← hA', F'.mul_mul_transpose]
    -- the determinant of `R^T R`
    have hdet : (Rᵀ * R).det = ((castMat T)ᵀ * F.A⁻¹ * castMat T).det * F'.A.det := by
      have e : Rᵀ * R = (F'.S⁻¹)ᵀ * ((castMat T)ᵀ * F.A⁻¹ * castMat T) * F'.S⁻¹ := by
        rw [hR, ← F.transpose_mul_S]
        simp only [transpose_mul, Matrix.mul_assoc]
      have ha := F'.det_S_mul_det_A_mul_det_S
      have hne := F'.det_S_ne_zero
      rw [e, det_mul, det_mul, det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have hb : F'.A.det = (F'.S.det)⁻¹ * (F'.S.det)⁻¹ := by
        field_simp
        linarith
      rw [hb]; ring
    have hΦ' : 6 * ((Fintype.card (Fin F.dim) : ℝ) - Fintype.card (Fin F'.dim)) * ℓ +
        Fintype.card (Fin F'.dim) *
          Real.log ((Fintype.card (Fin F.dim) : ℝ) / Fintype.card (Fin F'.dim)) -
        Real.log (Rᵀ * R).det ≤ F.pot ℓ - F'.pot ℓ := by
      rw [hdet]; exact hΦ
    have hnorm : ∀ i, F.vec i ⬝ᵥ F.vec i ≤ Fintype.card (Fin F.dim) := fun i => by
      rw [Fintype.card_fin]; exact F.vec_dotProduct_vec_le i
    have hcard' : Fintype.card (Fin F.dim) ≤ N + 1 := by
      rw [Fintype.card_fin]; exact F.dim_le_card.trans hcard
    have hlt := floor_step_lt hN hcard' hε hη hs hℓ hπ hπ1 hV hVN g.1 hKL hτ hRinj hU1 hU2 hB
      hcon hnorm hτE hz hτ1 hΦ'
    have hle := g.2.2 E' hE' (condLaw lam L) (isLaw_condLaw g.1.1 hq) fun i hi => by
      by_cases hiL : i ∈ L
      · have hiE : i ∉ E := fun h => hi (Finset.mem_filter.2 ⟨hiL, h⟩)
        rw [condLaw_of_mem lam hiL, g.2.1 i hiE, zero_div]
      · exact condLaw_of_notMem lam hiL
    rw [supportObj_def, supportObj_def] at hle
    linarith
  have e : moment lam F.vec - η • (1 : Matrix _ _ ℝ) =
      U * diagonal (fun j => β j - η) * Uᴴ := by
    have hd : diagonal (fun j => β j - η) = diagonal β - η • (1 : Matrix _ _ ℝ) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [conjTranspose_eq_transpose_of_trivial, hd, Matrix.mul_sub, Matrix.sub_mul, ← hB,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU2]
  rw [e]
  exact (PosSemidef.diagonal fun j => sub_nonneg.2 (hall j)).mul_mul_conjTranspose_same U

/-- The floor in the form used by `VarianceBound.lean`: on the subtype of `E`, and with `ε`
in place of `η ≥ ε`. -/
theorem posSemidef_moment_restrict_sub [Fintype m] {N : ℕ} (hN : 1000 ≤ N)
    (hcard : Fintype.card m ≤ N + 1) (hε : ε = (N : ℝ)⁻¹ ^ 100)
    (hℓ : ℓ = Real.log (2 * N + 2)) (hπ : ∀ i, 0 < π i)
    (hπ1 : ∑ i, π i ≤ 1) (hV : 0 < V) (hVN : V ≤ N)
    (g : IsSupportMin Fr π V ε ℓ E hE lam) (hKL : klSum lam π ≤ (N : ℝ) ^ 2) :
    (moment (fun i : E => lam i) (fun i : E => (Fr E hE).vec i) -
      ε • (1 : Matrix _ _ ℝ)).PosSemidef := by
  have h := g.posSemidef_moment_sub hN hcard hε rfl hℓ hπ hπ1 hV hVN hKL
  rw [← moment_restrict g.2.1]
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hx1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hle : ε ≤ (N : ℝ)⁻¹ ^ 16 := by
    rw [hε]; exact pow_le_pow_of_le_one hx0.le hx1 (by norm_num)
  have e : moment lam (Fr E hE).vec - ε • (1 : Matrix _ _ ℝ) =
      (moment lam (Fr E hE).vec - (N : ℝ)⁻¹ ^ 16 • (1 : Matrix _ _ ℝ)) +
        ((N : ℝ)⁻¹ ^ 16 - ε) • (1 : Matrix _ _ ℝ) := by
    rw [sub_smul]; abel
  rw [e]
  exact h.add (PosSemidef.one.smul (sub_nonneg.2 hle))

/-- **Part (c) for a minimizing pair.** Evaluation vectors `e(i) = G^T z_i`, `i ∈ E`, with
`E_lam[e e^T] = G^T B G = I`, and a symmetric `A`: `Var_lam(e^T A e) ≤ 4 V tr(A²)`. -/
theorem variance_le [Fintype m] {k : Type*} [Fintype k] [DecidableEq k] {N : ℕ}
    (hN : 1000 ≤ N) (hcard : Fintype.card m ≤ N + 1) (hε : ε = (N : ℝ)⁻¹ ^ 100)
    (hℓ : ℓ = Real.log (2 * N + 2)) (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i ≤ 1) (hV : 0 < V)
    (hVN : V ≤ N) (g : IsSupportMin Fr π V ε ℓ E hE lam) (hKL : klSum lam π ≤ (N : ℝ) ^ 2)
    (G : Matrix (Fin (Fr E hE).dim) k ℝ)
    (hG : Gᵀ * moment (fun i : E => lam i) (fun i : E => (Fr E hE).vec i) * G = 1)
    (A : Matrix k k ℝ) (hA : Aᵀ = A) :
    ∑ i : E, lam i * (evalQuad G A (fun i : E => (Fr E hE).vec i) i -
        ∑ j : E, lam j * evalQuad G A (fun i : E => (Fr E hE).vec i) j) ^ 2 ≤
      4 * V * (A * A).trace := by
  have hε0 : 0 < ε := by
    rw [hε]
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  exact (g.isObjMin hπ hV hε0).variance_le (fun i => hπ i) hV hε0
    (g.posSemidef_moment_restrict_sub hN hcard hε hℓ hπ hπ1 hV hVN hKL) G hG A hA

/-- **Part (d) for a minimizing pair.** Evaluation vectors `e(i) = G^T z_i`, `i ∈ E`, with
`E_lam[e e^T] = G^T B G = I`. For a law `ρ` on `E` and `0 ≤ Π ≤ I`:
`tr[Π (E_ρ[e e^T] - 2I)] ≤ 10 V KL(ρ ‖ lam)`. -/
theorem trace_mul_sub_two_le [Fintype m] {k : Type*} [Fintype k] [DecidableEq k] {N : ℕ}
    (hN : 1000 ≤ N) (hcard : Fintype.card m ≤ N + 1) (hε : ε = (N : ℝ)⁻¹ ^ 100)
    (hℓ : ℓ = Real.log (2 * N + 2)) (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i ≤ 1) (hV : 0 < V)
    (hVN : V ≤ N) (g : IsSupportMin Fr π V ε ℓ E hE lam) (hKL : klSum lam π ≤ (N : ℝ) ^ 2)
    (G : Matrix (Fin (Fr E hE).dim) k ℝ)
    (hG : Gᵀ * moment (fun i : E => lam i) (fun i : E => (Fr E hE).vec i) * G = 1)
    {rho : E → ℝ} (hrho : IsLaw rho) (Pi : Matrix k k ℝ) (hP0 : Pi.PosSemidef)
    (hP1 : (1 - Pi).PosSemidef) :
    (Pi * (Gᵀ * moment rho (fun i : E => (Fr E hE).vec i) * G -
        (2 : ℝ) • (1 : Matrix k k ℝ))).trace ≤
      10 * V * klSum rho (fun i : E => lam i) := by
  have hε0 : 0 < ε := by
    rw [hε]
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  exact (g.isObjMin hπ hV hε0).trace_mul_sub_two_le (fun i => hπ i) hV hε0
    (g.posSemidef_moment_restrict_sub hN hcard hε hℓ hπ hπ1 hV hVN hKL) G hG hrho Pi hP0 hP1

end IsSupportMin

end CommunicationComplexity.CubeRootRank
