import CommunicationComplexity

/-!
# Sanity checks for the finite Gaussian Gram representation

These examples test `CommunicationComplexity.Bounds.CubeRootRank.GaussianGram`:

* the kernel is `exp(-a ‖z - w‖²)`: it is `1` on the diagonal, and `e^{-1}` at distance one and
  scale one;
* strict positivity needs distinct points: for a repeated point the Gram matrix is singular;
* strict positivity needs `a > 0`: at `a = 0` the Gram matrix is the all-ones matrix;
* the scale `c = ab/(a-b)` of the factorization, at `a = 2`, `b = 1`: `c = 2`, and the completed
  square on the real line;
* the interpolation equation determines the value at the anchor: `(R J v)_i = s_i^* v`;
* the paper's form of the upper norm bound, with `z_h = W s_h / 2` and `q = 2 W⁻¹ v`, for `W = 1`;
* the Poisson tail at `s = 0` and at `t = 0`;
* the weighted truncation estimate with the weights `√μ_i` of a probability vector.
-/

namespace CommunicationComplexityChecks.CubeRootRankGaussianGram

open Matrix CommunicationComplexity.CubeRootRank
open scoped InnerProductSpace MatrixOrder

example (a x : ℝ) : gaussKernel a x x = 1 := gaussKernel_self a x

example : gaussKernel 1 (1 : ℝ) 0 = Real.exp (-1) := by
  simp [gaussKernel_def]

/-- A repeated point gives two equal rows, so the Gram matrix is not positive definite. -/
example (a x : ℝ) : ¬(gaussGram a (fun _ : Fin 2 => x)).PosDef := by
  intro h
  have h1 := h.dotProduct_mulVec_pos (x := ![1, -1]) (by
    intro h0
    simpa using congrFun h0 0)
  simp [gaussGram_apply, gaussKernel_self, dotProduct, mulVec, Fin.sum_univ_two] at h1

/-- At `a = 0` every entry is one, also for distinct points. -/
example (i j : Fin 2) : gaussGram 0 (fun k : Fin 2 => ((k : ℕ) : ℝ)) i j = 1 := by
  simp [gaussGram_apply, gaussKernel_def]

/-- Distinct points and `a > 0`: positive definite. -/
example : (gaussGram 1 (fun k : Fin 2 => ((k : ℕ) : ℝ))).PosDef :=
  gaussGram_posDef one_pos fun i j h => by
    apply Fin.ext
    exact_mod_cast h

example : (2 : ℝ) * 1 / (2 - 1) = 2 := by norm_num

/-- The completed square on the real line at `a = 2`, `b = 1`:
`(h - x)² + (h - 2i + x)² = 2 (h - i)² + 2 (i - x)²`. -/
example (h i x : ℝ) : (h - x) ^ 2 + (h - 2 * i + x) ^ 2 = 2 * (h - i) ^ 2 + 2 * (i - x) ^ 2 := by
  ring

example (h i x : ℝ) :
    gaussKernel 1 h x * gaussKernel (2 - 1) (h - (2 / (2 - 1) : ℝ) • i) ((-(1 / (2 - 1) : ℝ)) • x) =
      gaussKernel 2 h i * gaussKernel (2 * 1 / (2 - 1)) i x :=
  gaussKernel_complete_square (by norm_num) h i x

/-- The value of the interpolant at its own anchor. -/
example {X ι E : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : ℝ} (ha : 0 < a) {z : X → E} (hz : Function.Injective z)
    (S : Matrix X ι ℝ) (i : X) (v : ι → ℝ) :
    (gaussFeat a z *ᵥ (interp a z S i *ᵥ v)) i = (S *ᵥ v) i := by
  rw [mulVec_mulVec, gaussFeat_mul_interp ha hz, ← mulVec_mulVec, mulVec_diagonal,
    gaussKernel_self, one_mul]

/-- The paper's upper bound for `W = 1`: `z_h = s_h / 2`, and
`‖J_{i,a} v‖² ≤ (s_i^* v)² + 2 ‖v‖² / a`. -/
example {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] {a : ℝ} (ha : 0 < a)
    (s : X → EuclideanSpace ℝ ι) (hs : Function.Injective s) (i : X) (v : EuclideanSpace ℝ ι) :
    (interp a (fun h => (1 / 2 : ℝ) • s h) (Matrix.of fun h k => s h k) i *ᵥ v) ⬝ᵥ
        (interp a (fun h => (1 / 2 : ℝ) • s h) (Matrix.of fun h k => s h k) i *ᵥ v) ≤
      ⟪v, s i⟫_ℝ ^ 2 + 2 * ‖v‖ ^ 2 / a := by
  have hz : Function.Injective fun h => (1 / 2 : ℝ) • s h := fun h h' hh =>
    hs (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) hh)
  have hdot : ∀ h, ((Matrix.of fun h k => s h k) *ᵥ (v : ι → ℝ)) h = ⟪v, s h⟫_ℝ := fun h => by
    simp [mulVec, dotProduct, PiLp.inner_apply]
  have h := interp_le_of_affine ha hz (Matrix.of fun h k => s h k) i v ((2 : ℝ) • v) ⟪v, s i⟫_ℝ
    (fun h => by
      rw [hdot, ← smul_sub, inner_smul_left, inner_smul_right, inner_sub_left,
        real_inner_comm v (s h), real_inner_comm v (s i)]
      simp)
  refine h.trans_eq ?_
  rw [norm_smul]
  norm_num
  ring

/-- With no terms removed beyond degree zero the tail bound reads `e^t - 1 ≤ e^{e t}`. -/
example (t : ℝ) (ht : 0 ≤ t) : Real.exp t - 1 ≤ Real.exp (Real.exp 1 * t) := by
  simpa using exp_sub_sum_le ht 0

/-- At `t = 0` the tail vanishes. -/
example (s : ℕ) : Real.exp 0 - ∑ m ∈ Finset.range (s + 1), (0 : ℝ) ^ m / (m.factorial : ℝ) = 0 := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun m _ => by simp]
  simp

/-- The weighted truncation estimate with the paper's weights `w_i = √μ_i` for a probability
vector `μ`: the squared weights sum to one. -/
example {X E : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : X → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1) {a : ℝ} (ha : 0 ≤ a) (z : X → E)
    (s : ℕ) {P : Matrix X X ℝ} (hPt : Pᵀ = P) (hP : P * P = P)
    (hlow : (vecMulVec (fun i => Real.sqrt (μ i)) (fun i => Real.sqrt (μ i)) ⊙
      gaussGramLow a z (s + 1)) * (1 - P) = 0) {A : ℝ} (hA : ∀ i, 2 * a * ‖z i‖ ^ 2 ≤ A) :
    ∑ i, ∑ j, (CFC.sqrt (vecMulVec (fun i => Real.sqrt (μ i)) (fun i => Real.sqrt (μ i)) ⊙
      gaussGram a z) * (1 - P)) i j ^ 2 ≤ Real.exp ((Real.exp 1 - 1) * A - s) :=
  sum_sq_sqrt_weighted_le ha z _ (by simp [Real.sq_sqrt (hμ _), hsum]) s hPt hP hlow hA

end CommunicationComplexityChecks.CubeRootRankGaussianGram
