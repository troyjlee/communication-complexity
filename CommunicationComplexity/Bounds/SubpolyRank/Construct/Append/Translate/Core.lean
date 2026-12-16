import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Translate.Shift
import Mathlib.Algebra.Order.Chebyshev

/-!
# The translation argument (§4.5): the stage-free estimate

The translation argument of Luo §4.5 (lines 721–787, (4.8), (4.9)) as a stage-free lemma, in the
form suggested by the milestone-0 report (`sec4b-construction.md`, §4 item 5; F15–F25). Data:

* rows `X`, an anchor `x`, points `z : X → ℝ^τ` with `z_x = 0` (the scaled differences from `x`);
* arrays `Y_i` of order `a` at every row `i`, with columns `Y_{i,A}` (`A` the external index and
  the column position) that are combinations `Y_{i,A} = L^{(i)} c_{i,A}` of the evaluations at the
  differences `z_j - z_i` from `i`, with `∑_A ‖c_{i,A}‖² ≤ γ₁²` (F15);
* an array `Y'` of order `b` at the anchor, `Y'_B = L c'_B` (evaluations at `z_k` with the
  variables of the next index), `∑_B ‖c'_B‖² ≤ γ₂²`;
* new variables `nm A ν ∉ S` (injective in `(A, ν)`) whose coordinates record the arrays:
  `Y_{k,A,ν} - Y_{x,A,ν} = θ z_k(nm A ν)` (F20), each of grade small enough that
  `e_{nm A ν} + (μ - ν)` is a moment of order `b` at the next index (F21);
* a contraction `R` (the residual `(I - P_{u,e}(s_e))^{1/2}`) with `‖R L_u v‖ ≤ σ ‖v‖` for the
  evaluations `L_u` of order `u = a + b` at the points `z` (F16, `σ = √s_e`).

Conclusion (`core_bound`):
`∑_{A,B} ‖R Δ₂(Y_{x,A} ⊗ Y'_B)‖² ≤ (3 √n σ γ₁ γ₂ + θ β_b^{-1} ‖Y'‖)²`, `n = |X|`.

Proof (`core_eq`): by the split (`d2M_evB`), the translation (`shiftM_evA`) and the reindexing
(`shiftM_new`),
`Δ₂(Y_{x,A} ⊗ Y'_B) = L_u(∑_k c'_{B,k} c_{k,A}) - L_u(v_{A,B}) - θ K_A Y'_B - (∑_k c'_{B,k}) L_u c_{x,A}`
with `v_{A,B,k} = c'_{B,k} ∑_j c_{k,A,j}`: this is (4.8) applied with `Λ'`, the terms in `L_u` being
`∑_k c'_{B,k} Λ_k[P(z_k + ·) - P(z_k)] - ∑_k c'_{B,k} Λ_x[P]`. The external index is contracted
jointly (F18): each of the three terms in `L_u` has Frobenius norm at most `√n σ γ₁ γ₂` after `R`
(Cauchy–Schwarz over the rows), and `‖θ K Y'‖ ≤ θ β_b^{-1} ‖Y'‖` (`sum_norm_kM_sq_le`).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append.Translate

open Finset Heat CubeRootRank
open scoped InnerProductSpace

/-! ### Families of vectors -/

section Frob

variable {𝔄 𝔅 μT : Type*} [Fintype 𝔄] [Fintype 𝔅] [Fintype μT]

/-- A family of vectors as one vector (for the Frobenius norm). -/
noncomputable def frob (F : 𝔄 → 𝔅 → EuclideanSpace ℝ μT) : EuclideanSpace ℝ ((𝔄 × 𝔅) × μT) :=
  WithLp.toLp 2 fun q => F q.1.1 q.1.2 q.2

theorem norm_frob_sq (F : 𝔄 → 𝔅 → EuclideanSpace ℝ μT) :
    ‖frob F‖ ^ 2 = ∑ A, ∑ B, ‖F A B‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [frob, PiLp.toLp_apply, EuclideanSpace.real_norm_sq_eq]

omit [Fintype 𝔄] [Fintype 𝔅] [Fintype μT] in
theorem frob_sub (F G : 𝔄 → 𝔅 → EuclideanSpace ℝ μT) :
    frob (fun A B => F A B - G A B) = frob F - frob G := by
  ext q; simp [frob]

theorem norm_frob_le {F : 𝔄 → 𝔅 → EuclideanSpace ℝ μT} {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ A, ∑ B, ‖F A B‖ ^ 2 ≤ c ^ 2) : ‖frob F‖ ≤ c := by
  rw [← norm_frob_sq] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc two_ne_zero).mp h

end Frob

/-- Cauchy–Schwarz for combinations: `‖∑_k a_k v_k‖² ≤ (∑_k a_k²)(∑_k ‖v_k‖²)`. -/
theorem norm_sum_smul_sq_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → ℝ) (v : ι → E) : ‖∑ k, a k • v k‖ ^ 2 ≤ (∑ k, a k ^ 2) * ∑ k, ‖v k‖ ^ 2 := by
  have h1 : ‖∑ k, a k • v k‖ ≤ ∑ k, |a k| * ‖v k‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine sum_congr rfl fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun k => |a k|) (fun k => ‖v k‖)
  simp only [sq_abs] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- `(∑_j c_j)² ≤ n ‖c‖²`. -/
theorem sq_sum_le_card_mul_norm_sq {X : Type*} [Fintype X] (c : EuclideanSpace ℝ X) :
    (∑ j, c j) ^ 2 ≤ Fintype.card X * ‖c‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset X)) (f := fun j => c j)
  simpa [card_univ] using this

variable {τ : Type} [Fintype τ] [DecidableEq τ] {gr : τ → ℕ} {S S' : Finset τ} {bA bB bU : ℕ}
  {βa βb βu : ℝ}

/-- The evaluation matrix applied to `v` is the combination of the evaluations. -/
theorem evMat_eq_sum {X : Type*} [Fintype X] {b : ℕ} {β : ℝ} (z : X → EuclideanSpace ℝ τ)
    (v : EuclideanSpace ℝ X) : evMat gr S b β z v = ∑ j, v j • momEvalV gr S b β (z j) := by
  ext ν
  rw [evMat_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-! ### The identity (4.8) after `Λ'` -/

section Core

variable {X : Type*} [Fintype X] {𝔄 𝔅 : Type*} [Fintype 𝔄] [Fintype 𝔅]

omit [Fintype 𝔄] [Fintype 𝔅] in
/-- **The decomposition** ((4.8) with `Λ'` applied; F17–F23): with
`v_{A,B,k} = c'_{B,k} ∑_j c_{k,A,j}`,
`Δ₂(Y_{x,A} ⊗ Y'_B) = L_u(∑_k c'_{B,k} c_{k,A}) - L_u(v_{A,B}) - θ K_A Y'_B -
(∑_k c'_{B,k}) L_u c_{x,A}`. -/
theorem core_eq (hS : S ⊆ S') (hAB : bU ≤ bA) (hUB : bU ≤ bB) (hβa : βa ≠ 0) (hβb : βb ≠ 0)
    (z : X → EuclideanSpace ℝ τ) (x : X) (hzx : z x = 0)
    (c : X → 𝔄 → EuclideanSpace ℝ X) (c' : 𝔅 → EuclideanSpace ℝ X)
    (Y : X → 𝔄 → EuclideanSpace ℝ (Mon gr S bA)) (Y' : 𝔅 → EuclideanSpace ℝ (Mon gr S' bB))
    (hY : ∀ i A, Y i A = evMat gr S bA βa (fun j => z j - z i) (c i A))
    (hY' : ∀ B, Y' B = evMat gr S' bB βb z (c' B))
    (nm : 𝔄 → Mon gr S bA → τ) (hnS : ∀ A ν, nm A ν ∉ S)
    (hgr : ∀ A ν (μ : Mon gr S bU), ν.1 ≤ μ.1 →
      (Pi.single (nm A ν) 1 : τ → ℕ) + (μ.1 - ν.1) ∈ monSet gr S' bB)
    (θ : ℝ) (hnew : ∀ k A ν, Y k A ν - Y x A ν = θ * z k (nm A ν)) (A : 𝔄) (B : 𝔅) :
    d2M gr S S' bA bB bU βa βb βu (Y x A) (Y' B) =
      evMat gr S bU βu z (∑ k, c' B k • c k A) -
        evMat gr S bU βu z (WithLp.toLp 2 fun k => c' B k * ∑ j, c k A j) -
        θ • kM gr S S' bA bB bU βa βb βu (nm A) (Y' B) -
        (∑ k, c' B k) • evMat gr S bU βu z (c x A) := by
  set Lu := evMat gr S bU βu z with hLu
  set evU := fun w => momEvalV gr S bU βu w with hevU
  -- the arrays at the anchor in terms of evaluations
  have hjx : jM gr S bA bU βa βu (Y x A) = Lu (c x A) := by
    rw [hY x A, evMat_eq_sum, map_sum, hLu, evMat_eq_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, hzx, sub_zero, jM_evA hAB hβa]
  -- one column of `Y'`
  have hk : ∀ k, d2M gr S S' bA bB bU βa βb βu (Y x A) (momEvalV gr S' bB βb (z k)) =
      (Lu (c k A) - (∑ j, c k A j) • evU (z k)) -
        θ • kM gr S S' bA bB bU βa βb βu (nm A) (momEvalV gr S' bB βb (z k)) - Lu (c x A) := by
    intro k
    rw [d2M_evB hS hUB hβa hβb, hjx]
    have h1 : shiftM gr S bA bU βa βu (z k) (Y x A) =
        shiftM gr S bA bU βa βu (z k) (Y k A) -
          shiftM gr S bA bU βa βu (z k) (Y k A - Y x A) := by
      rw [map_sub]; abel
    have h2 : shiftM gr S bA bU βa βu (z k) (Y k A) = Lu (c k A) - (∑ j, c k A j) • evU (z k) := by
      rw [hY k A, evMat_eq_sum, map_sum, hLu, evMat_eq_sum, sum_smul, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul, shiftM_evA hAB hβa, sub_add_cancel, smul_sub]
    have h3 : shiftM gr S bA bU βa βu (z k) (Y k A - Y x A) =
        θ • kM gr S S' bA bB bU βa βb βu (nm A) (momEvalV gr S' bB βb (z k)) :=
      shiftM_new hβb (nm A) (hnS A) (hgr A) θ (z k) _ fun ν => by
        rw [PiLp.sub_apply, hnew]
    rw [h1, h2, h3]
  -- sum over the columns of `Y'`
  have hsum : d2M gr S S' bA bB bU βa βb βu (Y x A) (Y' B) =
      ∑ k, c' B k • d2M gr S S' bA bB bU βa βb βu (Y x A) (momEvalV gr S' bB βb (z k)) := by
    rw [hY' B, evMat_eq_sum, map_sum]
    exact sum_congr rfl fun k _ => map_smul _ _ _
  rw [hsum]
  simp only [hk, smul_sub, sum_sub_distrib]
  have e1 : ∑ k, c' B k • Lu (c k A) = Lu (∑ k, c' B k • c k A) := by
    rw [map_sum]; exact sum_congr rfl fun k _ => (map_smul _ _ _).symm
  have e2 : ∑ k, c' B k • (∑ j, c k A j) • evU (z k) =
      Lu (WithLp.toLp 2 fun k => c' B k * ∑ j, c k A j) := by
    rw [hLu, evMat_eq_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_smul]
  have e3 : ∑ k, c' B k • θ • kM gr S S' bA bB bU βa βb βu (nm A) (momEvalV gr S' bB βb (z k)) =
      θ • kM gr S S' bA bB bU βa βb βu (nm A) (Y' B) := by
    rw [hY' B, evMat_eq_sum, map_sum, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_comm]
  have e4 : ∑ k, c' B k • Lu (c x A) = (∑ k, c' B k) • Lu (c x A) := Finset.sum_smul.symm
  rw [e1, e2, e3, e4]

/-- **The translation estimate, stage-free** (§4.5, (4.8)–(4.9); F18, F24, F25): the squared
Frobenius norm of `R Δ₂(Y_x ⊗ Y')` is at most `(3 √n σ γ₁ γ₂ + θ β_b^{-1} ‖Y'‖)²`. -/
theorem core_bound (hS : S ⊆ S') (hAB : bU ≤ bA) (hUB : bU ≤ bB) (hβa : 0 < βa) (hβb : 0 < βb)
    (hβu : 0 < βu) (hβ : βu * (βa⁻¹ + βb⁻¹) ≤ 1)
    (z : X → EuclideanSpace ℝ τ) (x : X) (hzx : z x = 0)
    (c : X → 𝔄 → EuclideanSpace ℝ X) (c' : 𝔅 → EuclideanSpace ℝ X)
    (Y : X → 𝔄 → EuclideanSpace ℝ (Mon gr S bA)) (Y' : 𝔅 → EuclideanSpace ℝ (Mon gr S' bB))
    (hY : ∀ i A, Y i A = evMat gr S bA βa (fun j => z j - z i) (c i A))
    (hY' : ∀ B, Y' B = evMat gr S' bB βb z (c' B))
    (nm : 𝔄 → Mon gr S bA → τ) (hinj : ∀ A A' ν ν', nm A ν = nm A' ν' → A = A' ∧ ν = ν')
    (hnS : ∀ A ν, nm A ν ∉ S)
    (hgr : ∀ A ν (μ : Mon gr S bU), ν.1 ≤ μ.1 →
      (Pi.single (nm A ν) 1 : τ → ℕ) + (μ.1 - ν.1) ∈ monSet gr S' bB)
    (θ : ℝ) (hθ : 0 ≤ θ) (hnew : ∀ k A ν, Y k A ν - Y x A ν = θ * z k (nm A ν))
    (R : EuclideanSpace ℝ (Mon gr S bU) →L[ℝ] EuclideanSpace ℝ (Mon gr S bU))
    {σ γ₁ γ₂ : ℝ} (hσ : 0 ≤ σ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hR : ∀ w, ‖R w‖ ≤ ‖w‖)
    (hRL : ∀ v, ‖R (evMat gr S bU βu z v)‖ ≤ σ * ‖v‖)
    (hc : ∀ i, ∑ A, ‖c i A‖ ^ 2 ≤ γ₁ ^ 2) (hc' : ∑ B, ‖c' B‖ ^ 2 ≤ γ₂ ^ 2) :
    ∑ A, ∑ B, ‖R (d2M gr S S' bA bB bU βa βb βu (Y x A) (Y' B))‖ ^ 2 ≤
      (3 * (Real.sqrt (Fintype.card X) * σ * γ₁ * γ₂) +
        θ * βb⁻¹ * Real.sqrt (∑ B, ‖Y' B‖ ^ 2)) ^ 2 := by
  set n : ℝ := (Fintype.card X : ℝ) with hn
  set Lu := evMat gr S bU βu z with hLu
  set K := fun A => kM gr S S' bA bB bU βa βb βu (nm A) with hK
  set T1 := fun A B => R (Lu (∑ k, c' B k • c k A)) with hT1
  set T2 := fun A B => R (Lu (WithLp.toLp 2 fun k => c' B k * ∑ j, c k A j)) with hT2
  set T3 := fun A B => R (θ • K A (Y' B)) with hT3
  set T4 := fun A B => R ((∑ k, c' B k) • Lu (c x A)) with hT4
  set M := Real.sqrt n * σ * γ₁ * γ₂ with hM
  have hM0 : 0 ≤ M := by positivity
  have hM2 : M ^ 2 = n * σ ^ 2 * γ₁ ^ 2 * γ₂ ^ 2 := by
    rw [hM, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hRL2 : ∀ v, ‖R (Lu v)‖ ^ 2 ≤ σ ^ 2 * ‖v‖ ^ 2 := fun v => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hRL v) 2
  have hcsum : ∑ A, ∑ k, ‖c k A‖ ^ 2 ≤ n * γ₁ ^ 2 := by
    rw [sum_comm]
    refine (sum_le_sum fun k _ => hc k).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have hprod : ∀ (C : ℝ) (f : 𝔄 → ℝ) (g : 𝔅 → ℝ),
      ∑ A, ∑ B, C * f A * g B = C * ((∑ A, f A) * ∑ B, g B) := by
    intro C f g
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun B _ => by ring
  -- the identity
  have hW : ∀ A B, R (d2M gr S S' bA bB bU βa βb βu (Y x A) (Y' B)) =
      T1 A B - T2 A B - T3 A B - T4 A B := by
    intro A B
    rw [core_eq hS hAB hUB hβa.ne' hβb.ne' z x hzx c c' Y Y' hY hY' nm hnS hgr θ hnew A B]
    simp only [hT1, hT2, hT3, hT4, hK, map_sub]
    rfl
  -- the four bounds
  have b1 : ∑ A, ∑ B, ‖T1 A B‖ ^ 2 ≤ M ^ 2 := by
    calc ∑ A, ∑ B, ‖T1 A B‖ ^ 2
        ≤ ∑ A, ∑ B, σ ^ 2 * (∑ k, ‖c k A‖ ^ 2) * ‖c' B‖ ^ 2 := by
          refine sum_le_sum fun A _ => sum_le_sum fun B _ => (hRL2 _).trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
          refine (norm_sum_smul_sq_le _ _).trans (le_of_eq ?_)
          rw [EuclideanSpace.real_norm_sq_eq, mul_comm]
      _ = σ ^ 2 * ((∑ A, ∑ k, ‖c k A‖ ^ 2) * ∑ B, ‖c' B‖ ^ 2) :=
          hprod (σ ^ 2) (fun A => ∑ k, ‖c k A‖ ^ 2) (fun B => ‖c' B‖ ^ 2)
      _ ≤ σ ^ 2 * ((n * γ₁ ^ 2) * γ₂ ^ 2) := by gcongr
      _ = M ^ 2 := by rw [hM2]; ring
  have b2 : ∑ A, ∑ B, ‖T2 A B‖ ^ 2 ≤ M ^ 2 := by
    have step1 : ∀ A B, ‖T2 A B‖ ^ 2 ≤ ∑ k, σ ^ 2 * n * (c' B k ^ 2 * ‖c k A‖ ^ 2) := by
      intro A B
      refine (hRL2 _).trans ?_
      rw [EuclideanSpace.real_norm_sq_eq, mul_sum]
      refine sum_le_sum fun k _ => ?_
      have h1 := sq_sum_le_card_mul_norm_sq (c k A)
      calc σ ^ 2 * (WithLp.toLp 2 fun k => c' B k * ∑ j, c k A j) k ^ 2
          = σ ^ 2 * (c' B k ^ 2 * (∑ j, c k A j) ^ 2) := by
            rw [PiLp.toLp_apply, mul_pow]
        _ ≤ σ ^ 2 * (c' B k ^ 2 * (n * ‖c k A‖ ^ 2)) := by gcongr
        _ = _ := by ring
    calc ∑ A, ∑ B, ‖T2 A B‖ ^ 2 ≤ ∑ A, ∑ B, ∑ k, σ ^ 2 * n * (c' B k ^ 2 * ‖c k A‖ ^ 2) :=
          sum_le_sum fun A _ => sum_le_sum fun B _ => step1 A B
      _ = ∑ B, ∑ k, σ ^ 2 * n * c' B k ^ 2 * ∑ A, ‖c k A‖ ^ 2 := by
          rw [sum_comm]
          refine sum_congr rfl fun B _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun A _ => by ring
      _ ≤ ∑ B, ∑ k, σ ^ 2 * n * c' B k ^ 2 * γ₁ ^ 2 := by
          gcongr with B _ k _
          exact hc k
      _ = σ ^ 2 * n * γ₁ ^ 2 * ∑ B, ‖c' B‖ ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun B _ => ?_
          rw [EuclideanSpace.real_norm_sq_eq, mul_sum]
          exact sum_congr rfl fun k _ => by ring
      _ ≤ σ ^ 2 * n * γ₁ ^ 2 * γ₂ ^ 2 := by gcongr
      _ = M ^ 2 := by rw [hM2]; ring
  have b3 : ∑ A, ∑ B, ‖T3 A B‖ ^ 2 ≤ (θ * βb⁻¹ * Real.sqrt (∑ B, ‖Y' B‖ ^ 2)) ^ 2 := by
    calc ∑ A, ∑ B, ‖T3 A B‖ ^ 2 ≤ ∑ A, ∑ B, θ ^ 2 * ‖K A (Y' B)‖ ^ 2 := by
          refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
          refine (pow_le_pow_left₀ (norm_nonneg _) (hR _) 2).trans (le_of_eq ?_)
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      _ = θ ^ 2 * ∑ B, ∑ A, ‖K A (Y' B)‖ ^ 2 := by
          rw [sum_comm, mul_sum]
          exact sum_congr rfl fun B _ => by rw [mul_sum]
      _ ≤ θ ^ 2 * ∑ B, βb⁻¹ ^ 2 * ‖Y' B‖ ^ 2 := by
          gcongr with B _
          exact sum_norm_kM_sq_le hAB hβa hβb hβu hβ nm hinj hnS hgr (Y' B)
      _ = (θ * βb⁻¹ * Real.sqrt (∑ B, ‖Y' B‖ ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (sum_nonneg fun B _ => sq_nonneg _), ← mul_sum]
          ring
  have b4 : ∑ A, ∑ B, ‖T4 A B‖ ^ 2 ≤ M ^ 2 := by
    calc ∑ A, ∑ B, ‖T4 A B‖ ^ 2 ≤ ∑ A, ∑ B, (n * σ ^ 2) * ‖c x A‖ ^ 2 * ‖c' B‖ ^ 2 := by
          refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
          simp only [hT4, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          have h1 := sq_sum_le_card_mul_norm_sq (c' B)
          have h2 := hRL2 (c x A)
          calc (∑ k, c' B k) ^ 2 * ‖R (Lu (c x A))‖ ^ 2
              ≤ (n * ‖c' B‖ ^ 2) * (σ ^ 2 * ‖c x A‖ ^ 2) :=
                mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
            _ = _ := by ring
      _ = (n * σ ^ 2) * ((∑ A, ‖c x A‖ ^ 2) * ∑ B, ‖c' B‖ ^ 2) :=
          hprod (n * σ ^ 2) (fun A => ‖c x A‖ ^ 2) (fun B => ‖c' B‖ ^ 2)
      _ ≤ (n * σ ^ 2) * (γ₁ ^ 2 * γ₂ ^ 2) := by
          gcongr
          exact hc x
      _ = M ^ 2 := by rw [hM2]; ring
  -- the triangle inequality for the Frobenius norm
  have hfrob : frob (fun A B => R (d2M gr S S' bA bB bU βa βb βu (Y x A) (Y' B))) =
      frob T1 - frob T2 - frob T3 - frob T4 := by
    simp only [hW]
    rw [frob_sub, frob_sub, frob_sub]
  have hnorm : ‖frob (fun A B => R (d2M gr S S' bA bB bU βa βb βu (Y x A) (Y' B)))‖ ≤
      3 * M + θ * βb⁻¹ * Real.sqrt (∑ B, ‖Y' B‖ ^ 2) := by
    rw [hfrob]
    have n1 := norm_frob_le hM0 b1
    have n2 := norm_frob_le hM0 b2
    have n3 := norm_frob_le (by positivity) b3
    have n4 := norm_frob_le hM0 b4
    calc ‖frob T1 - frob T2 - frob T3 - frob T4‖
        ≤ ‖frob T1‖ + ‖frob T2‖ + ‖frob T3‖ + ‖frob T4‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ M + M + θ * βb⁻¹ * Real.sqrt (∑ B, ‖Y' B‖ ^ 2) + M := by gcongr
      _ = _ := by ring
  rw [← norm_frob_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

end Core

end CommunicationComplexity.SubpolyRank.Construct.Append.Translate
