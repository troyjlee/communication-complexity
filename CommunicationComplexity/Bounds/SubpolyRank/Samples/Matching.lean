import CommunicationComplexity.Bounds.SubpolyRank.Samples.MatchingTensor

/-!
# §5.3: amplification by partial matchings, the last bound of (5.5)

`symmBound : SymmBound`: for a witness (5.3), that is unit vectors `ξ`, `υ` and a matrix `C`
with `C υ = ξ`, `C^T ξ = υ` and `‖C‖_op ≤ 1`, and for `l < t` and `X ≥ ‖C‖_HS²`, the
symmetrization of the vector `q` satisfies `‖Π q‖² ≤ (1 - (l/t)²)^{1 - X}`. This is the last
bound of (5.5) in §5.3 of Luo, *A Subpolynomial Bound for the Log-Rank Problem*, Hexagon
2612.02635v1 (the paper takes `l/t = 1/4` and `X = δ⁻¹`); here `l` and `t` are arbitrary with
`l < t`, including `l = 0`.

The proof does not follow the paper's count of `E x^Z` over two random partial matchings. It
follows the cycle-free closed form found in the milestone-0 referee report (§5.3, item 3.7),
`‖Π q‖² = ∑_{m ≤ l} ((l)_m/(t)_m)² h_m(λ)` with `λ` the squared singular values of
`C - ξ υ^T`, but proves only the inequality that is needed:
`‖Π q‖² ≤ ∏_k ∑_{n ≤ t} ((l/t)² λ_k)^n ≤ ∏_k (1 - (l/t)² λ_k)⁻¹ ≤ (1 - (l/t)²)^{-∑_k λ_k}`
(`Samples/MatchingTensor.lean`, `Samples/MatchingCount.lean`, then `prod_geom_le` by Bernoulli's
inequality `(1 - x)^λ ≤ 1 - x λ` for `0 ≤ λ ≤ 1`), and `∑_k λ_k = ‖C‖_HS² - 1 ≤ X - 1`.
-/

namespace CommunicationComplexity.SubpolyRank.Samples

open Finset Matrix

namespace Matching

/-- `∑_{i < n} r^i ≤ (1 - r)⁻¹` for `0 ≤ r < 1`. -/
theorem geom_partial_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ i ∈ range n, r ^ i ≤ (1 - r)⁻¹ := by
  have hpos : 0 < 1 - r := by linarith
  rw [← one_div, le_div_iff₀ hpos, geom_sum_mul_neg]
  linarith [pow_nonneg h0 n]

/-- `(1 - x λ)⁻¹ ≤ (1 - x)^{-λ}` for `x < 1` and `0 ≤ λ ≤ 1` (Bernoulli). -/
theorem inv_one_sub_mul_le_rpow {x lam : ℝ} (hx1 : x < 1) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) : (1 - x * lam)⁻¹ ≤ (1 - x) ^ (-lam) := by
  have hpos : 0 < 1 - x := by linarith
  have hb := rpow_one_add_le_one_add_mul_self (s := -x) (by linarith) h0 h1
  rw [← sub_eq_add_neg] at hb
  rw [Real.rpow_neg hpos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) (by linarith)

/-- `∏_k ∑_{i < n} (x λ_k)^i ≤ (1 - x)^{-∑_k λ_k}` for `0 ≤ x < 1` and `0 ≤ λ_k ≤ 1`. -/
theorem prod_geom_le {ι : Type*} [Fintype ι] {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (lam : ι → ℝ) (h0 : ∀ k, 0 ≤ lam k) (h1 : ∀ k, lam k ≤ 1) (n : ℕ) :
    ∏ k, ∑ i ∈ range n, (x * lam k) ^ i ≤ (1 - x) ^ (-∑ k, lam k) := by
  have hpos : 0 < 1 - x := by linarith
  rw [← sum_neg_distrib, Real.rpow_sum_of_pos hpos]
  refine prod_le_prod₀ (fun k _ => sum_nonneg fun i _ => pow_nonneg (mul_nonneg hx0 (h0 k)) _)
    fun k _ => ?_
  have hxl : x * lam k ≤ x := by nlinarith [h0 k, h1 k]
  exact (geom_partial_le (mul_nonneg hx0 (h0 k)) (by linarith) n).trans
    (inv_one_sub_mul_le_rpow hx1 (h0 k) (h1 k))

end Matching

/-- **§5.3, the last bound of (5.5).** For a witness `C υ = ξ`, `C^T ξ = υ` with unit `ξ`, `υ`
and `‖C‖_op ≤ 1`, `l < t` and `X ≥ ‖C‖_HS²`: `‖Π q‖² ≤ (1 - (l/t)²)^{1 - X}`.

The proof is the cycle-free route of the milestone-0 referee report rather than the paper's count
of cycles in a union of two partial matchings: `‖Π q‖² = (t!)^{-2} ∑_{σ,τ} ⟨q ∘ (σ, τ), q⟩`
(`symmT_dotProduct_self`); each inner product is a sum over the colorings of the positions by
`υ` and the eigenvectors of the residual `F = C^T C - υ υ^T` that are fixed by `τ σ⁻¹`
(`inner_qvec_eq_colorings`); the average over `σ, τ` is at most `∏_k ∑_n ((l/t)² λ_k)^n`
(`sum_perm_perm_le`), and Bernoulli's inequality with `∑_k λ_k = ‖C‖_HS² - 1` finishes. -/
theorem symmBound : SymmBound := by
  intro α β _ _ ξ υ C hξ hυ h1 h2 hop t l hlt X hX
  classical
  obtain ⟨U, lam, hU, hF, hperp, hl0, hl1, hsum⟩ :=
    Matching.exists_residual_eigen ξ υ C hξ hυ h1 h2 hop
  have hcol : ∀ k k', ∑ y, U y k * U y k' = if k = k' then 1 else 0 := by
    intro k k'
    have := congrFun (congrFun hU k) k'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have ht : 0 < t := by omega
  set x : ℝ := ((l : ℝ) / t) ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    have htr : (0 : ℝ) < t := by exact_mod_cast ht
    have hlt' : (l : ℝ) / t < 1 := by
      rw [div_lt_one htr]
      exact_mod_cast hlt
    have hl0' : (0 : ℝ) ≤ (l : ℝ) / t := by positivity
    rw [hx]
    nlinarith
  rw [Matching.symmT_dotProduct_self]
  simp_rw [Matching.inner_qvec_eq_colorings t l ξ υ C hξ hυ h2 U lam hcol hF hperp]
  have hcomb := Matching.sum_perm_perm_le l hlt lam hl0
  have hf : (0 : ℝ) < (t.factorial : ℝ) ^ 2 := by positivity
  calc ((t.factorial : ℝ) ^ 2)⁻¹ * ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t),
        ∑ c : Fin t → Option β,
          (if c ∘ (τ * σ⁻¹) = c then ∏ j, Matching.gw l lam σ j (c j) else 0)
      ≤ ((t.factorial : ℝ) ^ 2)⁻¹ * ((t.factorial : ℝ) ^ 2 *
          ∏ k, ∑ n ∈ range (t + 1), (x * lam k) ^ n) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = ∏ k, ∑ n ∈ range (t + 1), (x * lam k) ^ n := by
        rw [← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]
    _ ≤ (1 - x) ^ (-∑ k, lam k) := Matching.prod_geom_le hx0 hx1 lam hl0 hl1 (t + 1)
    _ ≤ (1 - x) ^ (1 - X) :=
        Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)

end CommunicationComplexity.SubpolyRank.Samples
