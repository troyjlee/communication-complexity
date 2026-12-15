import CommunicationComplexity

/-!
# Sanity checks for singular coordinates, the mixed identity and the anchor lemma

These examples test `SingularCoordinates`, `SingularExistence`, `NuclearNorm`,
`TraceSeparation` and `AnchorEstimate` in `CommunicationComplexity.Bounds.CubeRootRank`:

* **a concrete instance of singular coordinates**: the `2 × 2` sign matrix
  `S(x, y) = s_x s_y` with `s = (1, -1)`, uniform laws, `r = 1`, `σ = 1`, `u_x = s_x`,
  `v_y = s_y`; every field of `SingularCoords` is proved. The derived normalizations and the
  mixed identity hold for it, also for the transposed matrix; its row vectors are evaluation
  vectors; every `3 × 2` sign matrix has singular coordinates for the uniform laws
  (`exists_singularCoords`);
* **a concrete instance of the anchor lemma**: for these coordinates and `V = 1` the two
  variance hypotheses of `exists_goodAnchors` are proved (the quadratic forms are constant),
  so the lemma applies with no assumption left. Here `r = 1 ≤ 10^5 V`, the regime in which
  every anchor is good (`goodAnchor_of_le`), and this is checked separately;
* the nuclear norm of a `1 × 1` matrix `(b)` is `|b|`;
* the minimax step `exists_mem_quadForm_le` applies to the convex set `{0}`, and its
  convexity hypothesis cannot be dropped: for `𝒦 = {diag(19/10, 0), diag(0, 19/10)}` and
  `c = 1` every trace-one positive semidefinite `Q` has `tr[Q K] < 1` for some `K ∈ 𝒦`, but
  no `K ∈ 𝒦` satisfies `K ⪯ (1 - δ) I`;
* the four-entry identity behind the mixed identity uses that the entries are signs: for the
  entries `1, 1, 1, 0` it fails.

Not checked: an instance of the anchor lemma outside the trivial regime (it would need
`r > 10^5`), and the necessity of the variance hypotheses.
-/

namespace CommunicationComplexityChecks.CubeRootRankAnchors

open Matrix CommunicationComplexity.CubeRootRank

/-! ### A concrete instance -/

/-- The signs `(1, -1)`. -/
def sgn : Fin 2 → ℤ := ![1, -1]

/-- The sign matrix `S(x, y) = s_x s_y`. -/
def S2 : Fin 2 → Fin 2 → ℤ := fun x y => sgn x * sgn y

/-- The uniform law on two points. -/
noncomputable def half : Fin 2 → ℝ := fun _ => 1 / 2

/-- The vectors `u_x = (s_x)`. -/
def vec2 : Fin 2 → Fin 1 → ℝ := fun x _ => (sgn x : ℝ)

theorem isLaw_half : IsLaw half :=
  ⟨fun _ => by norm_num [half], by norm_num [half, Fin.sum_univ_two]⟩

theorem moment_half : moment half vec2 = 1 := by
  ext k l
  have hk : k = 0 := Subsingleton.elim _ _
  have hl : l = 0 := Subsingleton.elim _ _
  subst hk hl
  simp [moment_def, Fin.sum_univ_two, Matrix.add_apply, vecMulVec_apply, half, vec2, sgn]
  norm_num

/-- Singular coordinates of `S2` for the uniform laws, with `r = 1` and `σ = 1`. -/
noncomputable def sc2 : SingularCoords S2 half half 1 where
  σ := fun _ => 1
  u := vec2
  v := vec2
  sign x y := by fin_cases x <;> fin_cases y <;> simp [S2, sgn]
  isLaw_μ := isLaw_half
  isLaw_ν := isLaw_half
  μ_pos _ := by norm_num [half]
  ν_pos _ := by norm_num [half]
  σ_pos _ := one_pos
  expansion x y := by simp [S2, vec2]
  moment_u := moment_half
  moment_v := moment_half

example : ∑ k, sc2.σ k ^ 2 = 1 := sc2.sum_sigma_sq

example (x : Fin 2) : ∑ k, (sc2.σ k * sc2.u x k) ^ 2 = 1 := sc2.sum_sigma_mul_u_sq x

/-- The mixed identity for lists of lengths two and three at the pair `(0, 1)`. -/
example (c : Fin 2 → Fin 2 → ℝ) (d : Fin 3 → Fin 2 → ℝ) (i : Fin 2) (j : Fin 3) :
    sc2.mixedP 0 1 c d i j + S2 0 1 * sc2.mixedL 0 1 c d i j + 2 * sc2.mixedQ 0 1 c d i j =
      2 * (sc2.v 1 ⬝ᵥ (coefMat sc2.σ sc2.u 0 (c i) * invDiag sc2.σ) *ᵥ
          coefVec sc2.σ sc2.v 1 (d j)) +
        2 * (sc2.u 0 ⬝ᵥ (coefMat sc2.σ sc2.v 1 (d j) * invDiag sc2.σ) *ᵥ
          coefVec sc2.σ sc2.u 0 (c i)) :=
  sc2.mixed_identity 0 1 c d i j

/-- The other margin: the coordinates of the transposed matrix. -/
example (y : Fin 2) : ∑ k, (sc2.swap.σ k * sc2.swap.u y k) ^ 2 = 1 :=
  sc2.swap.sum_sigma_mul_u_sq y

/-- The difference vector `a_{01} = Σ (u_0 - u_1) / 2 = (1)` is not zero, so the coefficient
lists of this instance are not all trivial. -/
example : diffVec sc2.σ sc2.u 0 1 0 = 1 := by
  simp [diffVec_apply, sc2, vec2, sgn]

/-- The row vectors are evaluation vectors of `S2`. -/
example : sc2.u = spanEval S2 (Matrix.of fun y k => half y * sc2.v y k / sc2.σ k) :=
  sc2.u_eq_spanEval

/-- Every `3 × 2` sign matrix has singular coordinates for the uniform laws, with at most two
coordinates. -/
example (S : Fin 3 → Fin 2 → ℤ) (hS : ∀ x y, S x y = 1 ∨ S x y = -1) :
    ∃ r, r ≤ 2 ∧ Nonempty (SingularCoords S (fun _ => 1 / 3) (fun _ => 1 / 2) r) := by
  have h := exists_singularCoords hS (μ := fun _ => 1 / 3) (ν := fun _ => 1 / 2)
    ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_three]⟩
    ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩
    (fun _ => by norm_num) (fun _ => by norm_num)
  simpa using h

/-- The structure records that the matrix has entries `±1` (the field `sign`): the zero
matrix has no singular coordinates in this sense. -/
example {r : ℕ} (sc : SingularCoords (fun _ _ : Fin 2 => (0 : ℤ)) half half r) : False := by
  rcases sc.sign 0 0 with h | h <;> simp at h

/-- The quadratic forms of this instance are constant. -/
theorem quadForm_vec2 (F : Matrix (Fin 1) (Fin 1) ℝ) (x : Fin 2) :
    vec2 x ⬝ᵥ F *ᵥ vec2 x = F 0 0 := by
  fin_cases x <;> simp [vec2, sgn, dotProduct, mulVec]

/-- The variance hypothesis of the anchor lemma, with `V = 1`. -/
theorem variance_vec2 (F : Matrix (Fin 1) (Fin 1) ℝ) :
    ∑ x, half x * (vec2 x ⬝ᵥ F *ᵥ vec2 x - ∑ x', half x' * (vec2 x' ⬝ᵥ F *ᵥ vec2 x')) ^ 2 ≤
      1 * (F * F).trace := by
  have h : (F * F).trace = F 0 0 * F 0 0 := by
    simp [Matrix.trace, Matrix.mul_apply]
  simp only [quadForm_vec2, half, Fin.sum_univ_two, h]
  nlinarith [mul_self_nonneg (F 0 0)]

/-- **The anchor lemma on the concrete instance**, with every hypothesis proved. -/
example :
    ∃ Q : Matrix (Fin 1) (Fin 1) ℝ, Q.PosSemidef ∧ Q.trace = 1 ∧
      ((∃ G : Finset (Fin 2), (∀ x ∈ G, GoodAnchor sc2.σ sc2.u 1 Q x) ∧
          3 / 4 ≤ ∑ x ∈ G, half x) ∨
        ∃ G : Finset (Fin 2), (∀ y ∈ G, GoodAnchor sc2.σ sc2.v 1 Q y) ∧
          3 / 4 ≤ ∑ y ∈ G, half y) :=
  exists_goodAnchors sc2 le_rfl (fun F _ => variance_vec2 F) (fun F _ => variance_vec2 F)

/-- In this instance `r = 1 ≤ 10^5 V`, so every anchor is good for `Q = (1)`, and inequality
(7) holds for a list indexed by any finite type. -/
example (x : Fin 2) (c : Bool → Fin 2 → ℝ) :
    nuclearNorm (coefRows sc2.σ sc2.u x c) ^ 2 ≤
      10 ^ 5 * ((1 : ℝ) * ((coefRows sc2.σ sc2.u x c)ᵀ * coefRows sc2.σ sc2.u x c).trace +
        (invDiag sc2.σ * ((coefRows sc2.σ sc2.u x c)ᵀ * coefRows sc2.σ sc2.u x c)).trace +
        (1 : ℕ) * ∑ i, (coefMat sc2.σ sc2.u x (c i) * (invDiag sc2.σ * 1 * invDiag sc2.σ) *
          coefMat sc2.σ sc2.u x (c i)).trace) :=
  (goodAnchor_of_le sc2.σ_pos sc2.u (by norm_num) PosSemidef.one x).of_fintype c

/-! ### The nuclear norm -/

/-- The nuclear norm of the `1 × 1` matrix `(b)` is `|b|`. -/
example (b : ℝ) : nuclearNorm (Matrix.of fun (_ _ : Fin 1) => b) = |b| := by
  obtain ⟨R, M, hM, -, hMM, htr, -, -⟩ := exists_polar (Matrix.of fun (_ _ : Fin 1) => b)
  have h1 : M 0 0 * M 0 0 = b * b := by
    have := congrFun (congrFun hMM 0) 0
    simpa [Matrix.mul_apply] using this
  have h2 : 0 ≤ M 0 0 := by
    have := hM.dotProduct_mulVec_nonneg (fun _ => 1)
    simpa [dotProduct, mulVec] using this
  rw [← htr]
  have h3 : M.trace = M 0 0 := by simp [Matrix.trace]
  rw [h3, ← abs_of_nonneg h2]
  exact abs_eq_abs.2 (mul_self_eq_mul_self_iff.1 h1)

/-! ### The minimax step -/

/-- The minimax step applies to the convex set `{0}`. -/
example : ∃ K ∈ ({0} : Set (Matrix (Fin 2) (Fin 2) ℝ)), ∃ δ > 0, ∀ b : Fin 2 → ℝ,
    b ⬝ᵥ K *ᵥ b ≤ (1 - δ) * (b ⬝ᵥ b) :=
  exists_mem_quadForm_le one_pos (convex_singleton 0) (Set.singleton_nonempty 0)
    (fun K hK => by rw [Set.mem_singleton_iff.1 hK, transpose_zero])
    (fun Q _ _ => ⟨0, rfl, by simp⟩)

/-- `diag(19/10, 0)`. -/
noncomputable def K₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![19 / 10, 0]

/-- `diag(0, 19/10)`. -/
noncomputable def K₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 19 / 10]

/-- Convexity is needed in the minimax step: the two-element set `{K₁, K₂}` satisfies the
covering hypothesis with `c = 1` and consists of symmetric matrices, but neither element is
at most `(1 - δ) I`. -/
example :
    (∀ K ∈ ({K₁, K₂} : Set (Matrix (Fin 2) (Fin 2) ℝ)), Kᵀ = K) ∧
    (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosSemidef → Q.trace = 1 →
      ∃ K ∈ ({K₁, K₂} : Set (Matrix (Fin 2) (Fin 2) ℝ)), (Q * K).trace < 1) ∧
    ¬ ∃ K ∈ ({K₁, K₂} : Set (Matrix (Fin 2) (Fin 2) ℝ)), ∃ δ > 0, ∀ b : Fin 2 → ℝ,
      b ⬝ᵥ K *ᵥ b ≤ (1 - δ) * (b ⬝ᵥ b) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro K (rfl | rfl) <;> simp [K₁, K₂, diagonal_transpose]
  · intro Q hQ hQ1
    have h0 : 0 ≤ Q 0 0 := by
      have := hQ.dotProduct_mulVec_nonneg ![1, 0]
      simpa [dotProduct, mulVec, Fin.sum_univ_two] using this
    have h1 : 0 ≤ Q 1 1 := by
      have := hQ.dotProduct_mulVec_nonneg ![0, 1]
      simpa [dotProduct, mulVec, Fin.sum_univ_two] using this
    have htr : Q 0 0 + Q 1 1 = 1 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using hQ1
    by_cases h : Q 0 0 ≤ 1 / 2
    · refine ⟨K₁, Or.inl rfl, ?_⟩
      simp [K₁, Matrix.trace, Fin.sum_univ_two]
      linarith
    · refine ⟨K₂, Or.inr rfl, ?_⟩
      simp [K₂, Matrix.trace, Fin.sum_univ_two]
      linarith
  · rintro ⟨K, hK, δ, hδ, h⟩
    rcases hK with rfl | rfl
    · have := h ![1, 0]
      simp [K₁, dotProduct, mulVec, Fin.sum_univ_two] at this
      linarith
    · have := h ![0, 1]
      simp [K₂, dotProduct, mulVec, Fin.sum_univ_two] at this
      linarith

/-! ### The four-entry identity needs signs -/

/-- With `s = S(x, y)`, `h = (s - S(t, y)) / 2`, `l = (s - S(x, z)) / 2` and
`w = (s - S(x, z) - S(t, y) + S(t, z)) / 4`, the identity `h l + s w + 2 w² = 2 h w + 2 l w`
fails for the entries `S(x, y) = S(t, y) = S(x, z) = 1`, `S(t, z) = 0`. -/
example :
    ¬ (((1 : ℝ) - 1) / 2 * ((1 - 1) / 2) + 1 * ((1 - 1 - 1 + 0) / 4) +
        2 * ((1 - 1 - 1 + 0) / 4) ^ 2 =
      2 * ((1 - 1) / 2) * ((1 - 1 - 1 + 0) / 4) + 2 * ((1 - 1) / 2) * ((1 - 1 - 1 + 0) / 4)) := by
  norm_num

end CommunicationComplexityChecks.CubeRootRankAnchors
