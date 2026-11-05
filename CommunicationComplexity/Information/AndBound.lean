import CommunicationComplexity.Probability.Divergence

/-!
# The AND estimate

This file proves `AndInfoBound`, the single-coordinate estimate of Bar-Yossef, Jayram, Kumar
and Sivakumar, following `INFORMATION_COMPLEXITY_PLAN.md`, §2 item 4, Stage 5. Below, `h²` is
`FinDist.hellingerSq`, `tv` is `FinDist.tvDist`, `Pᵤᵥ` is `P u v` with `0 = false` and
`1 = true`, and `Iᵤᵥ` is the mutual information `I(B; Θ)` of the bit mixture `bitMix P₀₀ Pᵤᵥ`.

## Main results

* `andHellingerSq_bound`: for a factored family `P` with an event `S` such that
  `P₀₀(S) ≥ 1 − ε`, `P₁₁(S) ≤ ε` and `ε ≤ 1/2`,
  `(1 − 2ε)² / 4 ≤ h²(P₀₀, P₀₁) + h²(P₀₀, P₁₀)`.
* `andInfoBound : AndInfoBound`: under the same hypotheses, `(I₀₁ + I₁₀) / 2 ≥ (1 − 2ε)² / 16`.

## The chain

Write `A = √h²(P₀₀, P₀₁)` and `B = √h²(P₀₀, P₁₀)`. Then
* `(I₀₁ + I₁₀) / 2 ≥ (A² + B²) / 4`, by `mutualInfo_bitMix_ge_hellingerSq` twice;
* `(A² + B²) / 4 ≥ (A + B)² / 8`;
* `A + B ≥ √h²(P₀₁, P₁₀)`, by the triangle inequality through `P₀₀`;
* `h²(P₀₁, P₁₀) = h²(P₀₀, P₁₁)`, by cut-and-paste (`hellingerSq_cutPaste`);
* `h²(P₀₀, P₁₁) / 8 ≥ tv(P₀₀, P₁₁)² / 16`, by `tvDist_sq_le_two_mul_hellingerSq`;
* `tv(P₀₀, P₁₁) ≥ P₀₀(S) − P₁₁(S) ≥ 1 − 2ε ≥ 0`, by `sub_le_tvDist`, so
  `tv(P₀₀, P₁₁)² ≥ (1 − 2ε)²`.

Every square root is of a squared Hellinger distance, which is nonnegative
(`hellingerSq_nonneg`). No step divides by a quantity that may vanish.
-/

namespace CommunicationComplexity

open FinDist

/-- **The AND estimate, Hellinger form.** Let `P u v τ = a u τ · b v τ` be a factored family
with `a, b ≥ 0`, and let `S` be an event with `P₀₀(S) ≥ 1 − ε` and `P₁₁(S) ≤ ε`, where
`ε ≤ 1/2`. Then `(1 − 2ε)² / 4 ≤ h²(P₀₀, P₀₁) + h²(P₀₀, P₁₀)`. -/
theorem andHellingerSq_bound {T : Type*} [Fintype T] (P : Bool → Bool → FinDist T) (ε : ℝ)
    (hfac : ∃ a b : Bool → T → ℝ, (∀ u τ, 0 ≤ a u τ) ∧ (∀ v τ, 0 ≤ b v τ) ∧
      ∀ u v τ, (P u v).prob τ = a u τ * b v τ)
    (hε : ε ≤ 1 / 2)
    (hS : ∃ S : Set T, 1 - ε ≤ (P false false).eventMass S ∧ (P true true).eventMass S ≤ ε) :
    (1 - 2 * ε) ^ 2 / 4 ≤
      hellingerSq (P false false) (P false true) + hellingerSq (P false false) (P true false) := by
  obtain ⟨a, b, ha, hb, hP⟩ := hfac
  obtain ⟨S, hS₀, hS₁⟩ := hS
  -- `tv(P₀₀, P₁₁) ≥ 1 − 2ε ≥ 0`, hence `tv(P₀₀, P₁₁)² ≥ (1 − 2ε)²`.
  have htv : 1 - 2 * ε ≤ tvDist (P false false) (P true true) := by
    linarith [sub_le_tvDist (P false false) (P true true) S]
  have hpos : 0 ≤ 1 - 2 * ε := by linarith
  have htv2 : (1 - 2 * ε) ^ 2 ≤ tvDist (P false false) (P true true) ^ 2 :=
    pow_le_pow_left₀ hpos htv 2
  -- `tv² ≤ 2 h²(P₀₀, P₁₁) = 2 h²(P₀₁, P₁₀)`.
  have hH := tvDist_sq_le_two_mul_hellingerSq (P false false) (P true true)
  rw [hellingerSq_cutPaste P a b ha hb hP] at hH
  -- `√h²(P₀₁, P₁₀) ≤ A + B`, by the triangle inequality through `P₀₀`.
  have htri := hellinger_triangle (P false true) (P false false) (P true false)
  rw [hellingerSq_comm (P false true) (P false false)] at htri
  set A := √(hellingerSq (P false false) (P false true))
  set B := √(hellingerSq (P false false) (P true false))
  have hA2 : A ^ 2 = hellingerSq (P false false) (P false true) :=
    Real.sq_sqrt (hellingerSq_nonneg _ _)
  have hB2 : B ^ 2 = hellingerSq (P false false) (P true false) :=
    Real.sq_sqrt (hellingerSq_nonneg _ _)
  have hC2 : √(hellingerSq (P false true) (P true false)) ^ 2 =
      hellingerSq (P false true) (P true false) :=
    Real.sq_sqrt (hellingerSq_nonneg _ _)
  -- `h²(P₀₁, P₁₀) ≤ (A + B)²`.
  have hsq : hellingerSq (P false true) (P true false) ≤ (A + B) ^ 2 := by
    rw [← hC2]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  -- `(A + B)² ≤ 2 (A² + B²)`.
  have hAB : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
  rw [← hA2, ← hB2]
  linarith

/-- **The AND estimate** (BJKS). For a factored family `P` with an event `S` such that
`P₀₀(S) ≥ 1 − ε`, `P₁₁(S) ≤ ε` and `ε ≤ 1/2`, the average of `I(B; P_{0,B})` and
`I(B; P_{B,0})` is at least `(1 − 2ε)² / 16`. -/
theorem andInfoBound : AndInfoBound := by
  intro T _ _ P ε hfac hε hS
  have hH := andHellingerSq_bound P ε hfac hε hS
  have h₁ := mutualInfo_bitMix_ge_hellingerSq (P false false) (P false true)
  have h₂ := mutualInfo_bitMix_ge_hellingerSq (P false false) (P true false)
  linarith

end CommunicationComplexity
