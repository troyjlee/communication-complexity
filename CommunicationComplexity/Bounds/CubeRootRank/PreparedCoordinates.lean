import CommunicationComplexity.Bounds.CubeRootRank.Reduction
import CommunicationComplexity.Bounds.CubeRootRank.RegularMarginal
import CommunicationComplexity.Bounds.CubeRootRank.SingularExistence

/-!
# Singular coordinates of the regularized marginals

Song–Zhang, start of the proof of Lemma 3.13 (step 7 of `docs/plans/CUBE_ROOT_RANK_PLAN.md`).
Given regular marginal laws `λ_X`, `λ_Y` (`IsRegularMarginal`) for a sign matrix of real rank
at most `n + 1`, the matrix restricted to their positive supports has singular coordinates with
`r ≤ n + 1` coordinates (`SingularCoords.le_rank`), whose row and column vectors satisfy the
variance hypothesis of `exists_goodAnchors` with `4V` and have squared norms at most `n^{20}`
(`exists_preparedCoords`). Also: a Boolean matrix with distinct rows of rank `r` has at most `2^r`
rows (`card_le_two_pow_rank`).

## Results and proofs

* `card_le_two_pow_rank`: some set `T` of at most `rank` columns determines every row
  (`exists_finset_card_le_rank_cols_determine_rows`), so `x ↦ (f x t)_{t ∈ T}` is injective
  into `T → Bool`. `card_le_two_pow_rank_swap` applies it to the transposed function
  (`Matrix.rank_transpose`).
* `SingularCoords.le_rank`: with `U`, `W` the matrices of rows `u_x`, `v_y`, `S = U Σ W^T`
  and `U^T D_μ U = W^T D_ν W = I` (the moment conditions), so
  `(U^T D_μ) S (D_ν W) = Σ`. As `σ > 0`, `Σ` has rank `r`, and multiplying does not raise
  the rank.
* `exists_preparedCoords`: the laws restricted to their positive supports are positive
  probability laws (`isLaw_subtype_pos`), so `exists_singularCoords` gives coordinates of the
  restricted matrix; `r` is at most its rank (`SingularCoords.le_rank`), which is at most the
  rank of `S` (`Matrix.rank_submatrix_le`). The bounds come from
  `IsRegularMarginal.restrict_bounds`: `u_x` is an evaluation vector of the restricted matrix
  (`SingularCoords.u_eq_spanEval`); extending its coefficients by zero gives an evaluation
  vector of `S` that agrees with `u_x` on the support, with second moment `I`, and Parts (b)
  and (c) of `IsRegularMarginal` apply; the sums over all rows reduce to sums over the support
  because the omitted terms have weight zero (`sum_subtype_pos_smul`). The columns are the same
  argument for the transposed matrix (`SingularCoords.v_eq_spanEval`).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

/-- Distinct rows: a Boolean matrix of real rank `r` with pairwise distinct rows has at most
`2^r` rows. -/
theorem card_le_two_pow_rank {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (hf : Function.Injective f) : Fintype.card X ≤ 2 ^ (boolMatrix ℝ f).rank := by
  classical
  obtain ⟨T, hT, hdet⟩ := exists_finset_card_le_rank_cols_determine_rows (boolMatrix ℝ f)
  have hrow : ∀ x x', (∀ y ∈ T, f x y = f x' y) → f x = f x' := by
    intro x x' h
    have hM := hdet x x' fun y hy => by simp [boolMatrix, h y hy]
    funext y
    have hy := congrFun hM y
    simp only [boolMatrix, Matrix.of_apply] at hy
    cases hx : f x y <;> cases hx' : f x' y <;> simp_all
  have hk : Function.Injective fun x (s : T) => f x s := fun x x' h =>
    hf (hrow x x' fun y hy => congrFun h ⟨y, hy⟩)
  calc Fintype.card X ≤ Fintype.card (T → Bool) := Fintype.card_le_of_injective _ hk
    _ = 2 ^ T.card := by simp
    _ ≤ 2 ^ (boolMatrix ℝ f).rank := Nat.pow_le_pow_right (by norm_num) hT

/-- Distinct columns: a Boolean matrix of real rank `r` with pairwise distinct columns has at
most `2^r` columns. -/
theorem card_le_two_pow_rank_swap {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (hf : Function.Injective fun y x => f x y) : Fintype.card Y ≤ 2 ^ (boolMatrix ℝ f).rank := by
  have h := card_le_two_pow_rank (fun y x => f x y) hf
  have e : boolMatrix ℝ (fun y x => f x y) = (boolMatrix ℝ f)ᵀ := by
    ext y x
    simp [boolMatrix]
  rwa [e, rank_transpose] at h

/-- The number of singular coordinates is at most the real rank of the sign matrix. -/
theorem SingularCoords.le_rank {X Y : Type*} [Fintype X] [Fintype Y] {S : X → Y → ℤ}
    {μ : X → ℝ} {ν : Y → ℝ} {r : ℕ} (sc : SingularCoords S μ ν r) :
    r ≤ (Matrix.of fun x y => (S x y : ℝ)).rank := by
  classical
  set U : Matrix X (Fin r) ℝ := Matrix.of sc.u
  set W : Matrix Y (Fin r) ℝ := Matrix.of sc.v
  set M : Matrix X Y ℝ := Matrix.of fun x y => (S x y : ℝ)
  have hM : M = U * diagonal sc.σ * Wᵀ := by
    ext x y
    rw [Matrix.mul_apply]
    simp [M, U, W, Matrix.mul_diagonal, sc.expansion]
  have hU : Uᵀ * diagonal μ * U = 1 := by
    rw [← sc.moment_u]
    ext i j
    rw [Matrix.mul_apply]
    simp [U, moment, Matrix.mul_diagonal, Matrix.sum_apply, vecMulVec_apply]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hW : Wᵀ * diagonal ν * W = 1 := by
    rw [← sc.moment_v]
    ext i j
    rw [Matrix.mul_apply]
    simp [W, moment, Matrix.mul_diagonal, Matrix.sum_apply, vecMulVec_apply]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hD : Uᵀ * diagonal μ * M * (diagonal ν * W) = diagonal sc.σ := by
    rw [hM]
    calc Uᵀ * diagonal μ * (U * diagonal sc.σ * Wᵀ) * (diagonal ν * W)
        = (Uᵀ * diagonal μ * U) * diagonal sc.σ * (Wᵀ * diagonal ν * W) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal sc.σ := by rw [hU, hW, Matrix.one_mul, Matrix.mul_one]
  have hσ : (diagonal sc.σ).rank = r := by
    rw [rank_diagonal]
    simp [fun k => (sc.σ_pos k).ne']
  calc r = (Uᵀ * diagonal μ * M * (diagonal ν * W)).rank := by rw [hD, hσ]
    _ ≤ (Uᵀ * diagonal μ * M).rank := rank_mul_le_left _ _
    _ ≤ M.rank := rank_mul_le_right _ _

/-! ### Restriction to the positive support -/

/-- A sum over the positive support `{i // 0 < w i}` equals the sum over all indices, when the
summand vanishes off the support. -/
theorem sum_subtype_pos_eq {ι β : Type*} [Fintype ι] [AddCommMonoid β] (w : ι → ℝ)
    [Fintype {i // 0 < w i}] (f : ι → β) (hf : ∀ i, ¬0 < w i → f i = 0) :
    ∑ i : {i // 0 < w i}, f i = ∑ i, f i := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => 0 < w i) (by simp) f]
  exact Finset.sum_filter_of_ne fun i _ h => by_contra fun h' => h (hf i h')

/-- For nonnegative weights `w`, a weighted sum over the positive support `{i // 0 < w i}` equals
the weighted sum over all indices. -/
theorem sum_subtype_pos_smul {ι β : Type*} [Fintype ι] [AddCommMonoid β] [Module ℝ β]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) [Fintype {i // 0 < w i}] (g : ι → β) :
    ∑ i : {i // 0 < w i}, w i • g i = ∑ i, w i • g i :=
  sum_subtype_pos_eq w (fun i => w i • g i) fun i h => by
    rw [le_antisymm (not_lt.1 h) (hw i), zero_smul]

/-- A probability law restricted to its positive support is a probability law. -/
theorem isLaw_subtype_pos {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsLaw w)
    [Fintype {i // 0 < w i}] : IsLaw fun i : {i // 0 < w i} => w i := by
  refine ⟨fun i => i.2.le, ?_⟩
  have h := sum_subtype_pos_smul hw.1 (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  rw [h, hw.2]

/-- **Restricting evaluation vectors to the positive supports.** Let `l` be a regular marginal
law of `T` and `lB` any weight on the columns. If vectors `w` on the positive support of `l`
are evaluation vectors `spanEval` of `T` restricted to the positive supports of `l` and `lB`,
with `E_l[w w^T] = I`, then they satisfy the variance bound of Part (c) and the norm bound of
Part (b). The coefficients are extended by zero off the support of `lB`. -/
theorem IsRegularMarginal.restrict_bounds {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {T : A → B → ℤ} {π : A → ℝ} {V : ℝ} {n : ℕ} {l : A → ℝ}
    (h : IsRegularMarginal T π V n l) {lB : B → ℝ} [Fintype {a // 0 < l a}]
    [Fintype {b // 0 < lB b}] {r : ℕ} (C₁ : Matrix {b // 0 < lB b} (Fin r) ℝ)
    (w : {a // 0 < l a} → Fin r → ℝ)
    (hw : w = spanEval (fun (a : {a // 0 < l a}) (b : {b // 0 < lB b}) => T a b) C₁)
    (hm : moment (fun a : {a // 0 < l a} => l a) w = 1) :
    (∀ F : Matrix (Fin r) (Fin r) ℝ, Fᵀ = F →
        ∑ a : {a // 0 < l a}, l a * (w a ⬝ᵥ F *ᵥ w a -
          ∑ a' : {a // 0 < l a}, l a' * (w a' ⬝ᵥ F *ᵥ w a')) ^ 2 ≤ 4 * V * (F * F).trace) ∧
      ∀ a : {a // 0 < l a}, w a ⬝ᵥ w a ≤ ((n : ℝ) ^ 10) ^ 2 := by
  set C : Matrix B (Fin r) ℝ := Matrix.of fun b k => if hb : 0 < lB b then C₁ ⟨b, hb⟩ k else 0
  obtain ⟨e, he_def⟩ : ∃ e, e = spanEval T C := ⟨_, rfl⟩
  have he : ∀ a : {a // 0 < l a}, w a = e a := by
    intro a
    funext k
    rw [hw, he_def, spanEval_apply, spanEval_apply]
    refine (Finset.sum_congr rfl fun b _ => ?_).trans
      (sum_subtype_pos_eq lB (fun b => C b k * (T a b : ℝ)) fun b hb => ?_)
    · simp [C, b.2]
    · simp [C, hb]
  have hl := h.isLaw.1
  have hme : moment l e = 1 := by
    rw [← hm, moment, moment, ← sum_subtype_pos_smul hl]
    exact Finset.sum_congr rfl fun a _ => by rw [he]
  have hsum : ∀ g : A → ℝ, ∑ a : {a // 0 < l a}, l a * g a = ∑ a, l a * g a := fun g =>
    sum_subtype_pos_smul hl g
  refine ⟨fun F hF => ?_, fun a => ?_⟩
  · have hv := h.variance_le r C (he_def ▸ hme) F hF
    rw [← he_def] at hv
    simp only [he]
    rw [hsum fun a => e a ⬝ᵥ F *ᵥ e a]
    rw [hsum fun a => (e a ⬝ᵥ F *ᵥ e a - ∑ a', l a' * (e a' ⬝ᵥ F *ᵥ e a')) ^ 2]
    exact hv
  · rw [he, ← pow_mul]
    exact he_def ▸ h.eval_le r C (he_def ▸ hme) a a.2

/-- **Singular coordinates of the regularized marginals.** For a sign matrix of real rank at
most `n + 1` and regular marginal laws `λ_X` of `S` and `λ_Y` of `S^T` with the same `V` and
`n`, the matrix restricted to the positive supports of `λ_X` and `λ_Y` has singular coordinates
with `r ≤ n + 1` coordinates; their row and column vectors satisfy the variance hypothesis of
`exists_goodAnchors` with `4V` (Part (c)) and have squared norms at most `n^{20}` (Part (b)). -/
theorem exists_preparedCoords {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {n : ℕ} {S : X → Y → ℤ} (hS : ∀ x y, S x y = 1 ∨ S x y = -1)
    (hrank : (Matrix.of fun x y => (S x y : ℝ)).rank ≤ n + 1)
    {πX : X → ℝ} {πY : Y → ℝ} {V : ℝ} {lX : X → ℝ} {lY : Y → ℝ}
    (hX : IsRegularMarginal S πX V n lX) (hY : IsRegularMarginal (fun y x => S x y) πY V n lY) :
    ∃ r, r ≤ n + 1 ∧
      ∃ sc : SingularCoords (fun (x : {x // 0 < lX x}) (y : {y // 0 < lY y}) => S x y)
        (fun x => lX x) (fun y => lY y) r,
      (∀ F : Matrix (Fin r) (Fin r) ℝ, Fᵀ = F →
        ∑ x : {x // 0 < lX x}, lX x * (sc.u x ⬝ᵥ F *ᵥ sc.u x -
          ∑ x' : {x // 0 < lX x}, lX x' * (sc.u x' ⬝ᵥ F *ᵥ sc.u x')) ^ 2 ≤
          4 * V * (F * F).trace) ∧
      (∀ F : Matrix (Fin r) (Fin r) ℝ, Fᵀ = F →
        ∑ y : {y // 0 < lY y}, lY y * (sc.v y ⬝ᵥ F *ᵥ sc.v y -
          ∑ y' : {y // 0 < lY y}, lY y' * (sc.v y' ⬝ᵥ F *ᵥ sc.v y')) ^ 2 ≤
          4 * V * (F * F).trace) ∧
      (∀ x : {x // 0 < lX x}, sc.u x ⬝ᵥ sc.u x ≤ ((n : ℝ) ^ 10) ^ 2) ∧
      (∀ y : {y // 0 < lY y}, sc.v y ⬝ᵥ sc.v y ≤ ((n : ℝ) ^ 10) ^ 2) := by
  obtain ⟨r, -, ⟨sc⟩⟩ := exists_singularCoords
    (S := fun (x : {x // 0 < lX x}) (y : {y // 0 < lY y}) => S x y) (fun x y => hS x y)
    (isLaw_subtype_pos hX.isLaw) (isLaw_subtype_pos hY.isLaw) (fun x => x.2) (fun y => y.2)
  refine ⟨r, ?_, sc, ?_⟩
  · calc r ≤ _ := sc.le_rank
      _ ≤ (Matrix.of fun x y => (S x y : ℝ)).rank :=
          rank_submatrix_le (Matrix.of fun x y => (S x y : ℝ)) Subtype.val Subtype.val
      _ ≤ n + 1 := hrank
  · obtain ⟨hu1, hu2⟩ := hX.restrict_bounds (lB := lY) _ sc.u sc.u_eq_spanEval sc.moment_u
    obtain ⟨hv1, hv2⟩ := hY.restrict_bounds (lB := lX) _ sc.v sc.v_eq_spanEval sc.moment_v
    exact ⟨hu1, hv1, hu2, hv2⟩

end CommunicationComplexity.CubeRootRank
