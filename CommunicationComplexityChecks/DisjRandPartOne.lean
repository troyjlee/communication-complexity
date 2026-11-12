import CommunicationComplexity

/-!
# Sanity checks for the foundations of part 1 (Stage 5 of `NOF_DISJ_RAND_PLAN.md`)

These examples test `NOF/DisjRand/Hist.lean`, `Dists.lean`, `GammaDef.lean` and
`PartOneInterfaces.lean`:

* **histogram sizes**: `T_k`, `F_k` have `2^{k−1}` columns (all `k ≥ 1`, and `decide` at
  `k = 2, 3`), `H'_{k,m}` has `m (2^k − 1)`, `γ`'s and `B`'s histograms have `gammaLen k t` and
  `bLen k m` columns;
* **(4.6)–(4.10)** at `k = 2, 3` by `decide`, and `H̄'_2 ≠ H'_2` (the bar does not preserve `H'`);
* **`μ_{k,m}`**: `Σ μ = 1` and its first marginal is `γ = π_{k,2m}` (general, instantiated at
  `k = 2, m = 1`);
* **Proposition 4.7** at `k = 2`, `m = 4`, `α = 1/2` (`m' = 1`) on a concrete `P` (for both `i`),
  with `P_1, P_2, P_4` free of all-ones columns; and a `P` that fails (ii);
* **`Γ`**: `Γ(1, ·) = 0` for `ℓ ≠ 0` and `Γ = 1` for `ℓ = 0`; `Γ = 0` off the domain; `0 ≤ Γ ≤ 1`;
  (4.30) at `n = 1`;
* **the pinned interfaces are not vacuous**: the hypothesis on `M` in `GammaRecurrence` is
  satisfiable (`k = 2, m = 1, d = 0`, `M = 1`); the hypotheses of `LambdaDecomposition` are
  satisfiable, with a nonempty `𝒢` (the concrete `P` above); `Claim416`'s hypotheses are
  satisfiable (`χ'' = univ`, all vertices bad with `λ = 0`, `M = 1`);
* **Hellinger**: `H(μ, μ) = 0` and Fact 2.1(ii) on a two-point example.
-/

namespace CommunicationComplexityChecks.DisjRandPartOne

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjRand
  CommunicationComplexity.NOF.DisjRand.P1 Finset

/-! ### Histograms -/

example : size (tfHist 2 true) = 2 ∧ size (tfHist 2 false) = 2 ∧ size (tfHist 3 true) = 4 ∧
    size (tfHist 3 false) = 4 := by decide

example (k : ℕ) (hk : 1 ≤ k) (b : Bool) : size (tfHist k b) = 2 ^ (k - 1) := size_tfHist hk b

/-- `H'_{k,m}` has `m (2^k − 1)` columns. -/
example (k m : ℕ) : size (m • hcube' k) = m * (2 ^ k - 1) := by
  rw [size_smul, size_hcube']

example : size (3 • hcube' 2) = 9 ∧ size (2 • hcube 3) = 16 := by decide

example : size (gammaHist 2 2 true) = gammaLen 2 2 ∧ gammaLen 2 2 = 8 ∧
    size (bHist 2 1 false) = bLen 2 1 ∧ bLen 2 1 = 6 := by decide

/-- (4.6). -/
example : barH (barH (gammaHist 2 1 true)) = gammaHist 2 1 true := barH_barH _

/-- (4.8) at `k = 2, 3`. -/
example : barH (2 • hcube 2) = 2 • hcube 2 ∧ barH (3 • hcube 3) = 3 • hcube 3 := by decide

/-- (4.9)–(4.10) at `k = 2, 3`. -/
example : barH (tfHist 2 true) = tfHist 2 false ∧ barH (tfHist 2 false) = tfHist 2 true ∧
    barH (tfHist 3 true) = tfHist 3 false ∧ barH (tfHist 3 false) = tfHist 3 true := by decide

/-- The bar does not preserve `H'_k`. -/
example : barH (hcube' 2) ≠ hcube' 2 := by decide

/-- (4.7) and the general (4.9). -/
example (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (b : Bool) :
    barH (bHist k m b) = bHist k m (!b) := by
  rw [bHist, bHist, barH_add, barH_smul_hcube, barH_tfHist hk]

/-! ### `μ_{k,m}` -/

example : ∑ x, mu 2 1 x = 1 := sum_mu (by norm_num)

example (k m : ℕ) (hk : 1 ≤ k) : ∑ x, mu k m x = 1 := sum_mu hk

/-- The first marginal of `μ_{k,m}` is `π_{k,2m} = γ`. -/
example (A : Fin 2 → Fin (gammaLen 2 (2 * 1)) → Bool) : ∑ B, mu 2 1 (A, B) = gamma 2 2 A :=
  sum_mu_fst (by norm_num) A

/-! ### Proposition 4.7 at `k = 2` -/

/-- `m' = ⌈(1 − 1/2) · 4 / 2⌉ = 1`. -/
theorem mPrime_half_four : mPrime (1 / 2) 4 = 1 := by
  unfold mPrime; norm_num

/-- A concrete `P = (P_1, …, P_8)` at `k = 2` (columns of `Col 1`: `0` and `1`). -/
def P₀ : Fin 8 → Col 1 → ℕ :=
  ![fun v => if v 0 then 0 else 2, fun v => if v 0 then 0 else 2, fun _ => 2,
    fun v => if v 0 then 0 else 14, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 4]

/-- The same with `P_3` too small: (ii) fails. -/
def P₁ : Fin 8 → Col 1 → ℕ :=
  ![fun v => if v 0 then 0 else 2, fun v => if v 0 then 0 else 2, fun v => if v 0 then 3 else 1,
    fun v => if v 0 then 0 else 14, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 4]

theorem sizes_P₀ (i : Bool) : ∀ b₁ b₂, size (nuHistA 2 P₀ b₁ b₂) = gammaLen 2 (2 * 4) ∧
    size (nuHistB i 2 P₀ b₁ b₂) = bLen 2 4 := by
  revert i; decide

/-- `ν^i_{2,P₀} ∈ 𝒢^i_{2,4,1/2}` for both `i` (Proposition 4.7). -/
theorem inG_P₀ (i : Bool) : InG i 2 4 (1 / 2) P₀ := by
  rw [inG_iff le_rfl, mPrime_half_four]
  refine ⟨sizes_P₀ i, ?_⟩
  decide

/-- `P₀` has no all-ones column in `P_1, P_2, P_4`. -/
example : P₀ 0 (allOnes 1) = 0 ∧ P₀ 1 (allOnes 1) = 0 ∧ P₀ 3 (allOnes 1) = 0 := by decide

/-- `ν^i_{2,P₁} ∉ 𝒢`: `P_3 ⊒ H_{1,2}` fails at the column `0`. -/
example (i : Bool) : ¬ InG i 2 4 (1 / 2) P₁ := by
  rw [inG_iff le_rfl, mPrime_half_four]
  rintro ⟨-, -, -, h, -⟩
  have := h (fun _ => false)
  revert this
  decide

/-- `ν^i_{2,P₀}` is a probability distribution on the sample space of `λ_{2,4}`. -/
example (i : Bool) : ∑ x, nuP i 2 4 P₀ x = 1 := sum_nuP (sizes_P₀ i)

/-! ### `Γ` -/

/-- [She13] Lemma 4.15, base case: `Γ(1, m, d, ℓ) = 0` once some `ℓ_t > 0`. -/
example : Gamma 1 3 2 (fun _ : Fin 2 => 1) = 0 :=
  Gamma_one_eq_zero 3 2 ⟨0, one_ne_zero⟩

/-- `Γ = 1` on the empty list (every `ℓ_t = 0`), for every `k`; e.g. `Γ(1, ·, ·, 0) = 1`. -/
example : Gamma 1 3 2 (fun _ : Fin 2 => 0) = 1 := Gamma_zero 1 3 2

example (k m d n : ℕ) : Gamma k m d (fun _ : Fin n => 0) = 1 := Gamma_zero k m d

/-- `Γ = 0` off the domain `ℓ_t ≤ 2^d`. -/
example : Gamma 2 1 0 (fun _ : Fin 1 => 2) = 0 := Gamma_of_lt ⟨0, by norm_num⟩

example (k m d n : ℕ) (ℓ : Fin n → ℕ) : 0 ≤ Gamma k m d ℓ ∧ Gamma k m d ℓ ≤ 1 :=
  ⟨Gamma_nonneg k m d ℓ, Gamma_le_one k m d ℓ⟩

/-- (4.30) at `n = 1`: one block, any cylinder intersection. -/
example (C : Set (Fin 2 → Fin 1 × Fin (gammaLen 2 (2 * 1)) → Bool)) (hC : IsCylIntersection C) :
    |∑ x, C.indicator (fun x => (∏ i, gamma 2 (2 * 1) (block x i)) *
      ∏ i, disjSign (block x i)) x| ≤ Gamma 2 1 0 (fun _ : Fin 1 => 1) :=
  abs_sum_le_Gamma le_rfl C hC

/-! ### The pinned interfaces are not vacuous -/

/-- The hypothesis on `M` in `GammaRecurrence` holds for `M = 1` at `k = 2, m = 1, d = 0, n = 1`,
`ℓ = (1)` and any `α`. -/
example (α : ℝ) : ∀ i j ℓ' : Fin 1 → ℕ,
    (∀ t, 2 * ((fun _ => 1 : Fin 1 → ℕ) t - i t - (0 + 1) * j t) ≤ ℓ' t) →
    (∀ t, ℓ' t ≤ 2 ^ (0 + 1)) →
    Gamma (2 - 1) ⌈(1 - α) * (1 : ℕ) / 2⌉₊ (0 + 1) ℓ' ≤ (fun _ _ => (1 : ℝ)) i j :=
  fun _ _ ℓ' _ _ => Gamma_le_one _ _ _ ℓ'

/-- The domain hypothesis of `GammaRecurrence` at `ℓ = (1)`, `d = 0`. -/
example : ∀ t, (fun _ : Fin 1 => 1) t ≤ 2 ^ 0 := fun _ => le_rfl

/-- The hypotheses of `LambdaDecomposition` are satisfiable, and `𝒢^i_{k,m,α}` can be nonempty
with `P_1, P_2, P_4` free of all-ones columns (`k = 2`, `m = 4`, `α = 1/2`). -/
example : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ 2 ≤ 2 ∧ 1 ≤ 4 ∧
    ∀ i, InG i 2 4 (1 / 2) P₀ ∧ P₀ 0 (allOnes 1) = 0 ∧ P₀ 1 (allOnes 1) = 0 ∧
      P₀ 3 (allOnes 1) = 0 :=
  ⟨by norm_num, by norm_num, le_rfl, by norm_num, fun i => ⟨inG_P₀ i, by decide, by decide,
    by decide⟩⟩

/-- `Claim416`'s hypothesis on `χ''` is satisfiable: every slice of the whole space is the whole
space. -/
example (k m d n : ℕ) (Z : Fin n → Finset (Fin d → Bool)) :
    IsCylSlices (Set.univ : Set (LInp (k + 1) (encWidth k m Z))) := fun _ _ => by
  simpa using isCylIntersection_univ

/-- `Claim416`'s hypotheses on the factors are satisfiable: all vertices bad (`ι = 2`), `λ = 0`,
`s = 0`; and its hypothesis on `M` holds for `M = 1`. -/
example (α : ℝ) (k m d n : ℕ) (Z : Fin n → Finset (Fin d → Bool)) :
    (∀ a : AIdx Z, (fun _ => (2 : Fin 3)) a = 2 →
      ∑ x, |(fun (_ : AIdx Z) (_ : LamSpace k m) => (0 : ℝ)) a x| ≤ (fun _ => (0 : ℝ)) a) ∧
    ∀ ℓ' : Fin n → ℕ, Gamma (k - 1) ⌈(1 - α) * m / 2⌉₊ (d + 1) ℓ' ≤ 1 :=
  ⟨fun _ _ => by simp, fun ℓ' => Gamma_le_one _ _ _ ℓ'⟩

/-! ### Hellinger -/

/-- `H(μ, μ) = 0` for a distribution. -/
example (μ : Bool → ℝ) (hμ : IsDist μ) : hellSq μ μ = 0 := by
  have : bhatt μ μ = 1 := by
    rw [bhatt, ← hμ.2]
    exact Finset.sum_congr rfl fun x _ => Real.sqrt_mul_self (hμ.1 x)
  simp [hellSq, this]

/-- Fact 2.1(ii) on `Bool`: `‖μ − ν‖₁² ≤ 8 H²`. -/
example (μ ν : Bool → ℝ) (hμ : IsDist μ) (hν : IsDist ν) :
    (∑ x, |μ x - ν x|) ^ 2 ≤ 8 * hellSq μ ν :=
  l1_sq_le_eight_hellSq hμ hν

end CommunicationComplexityChecks.DisjRandPartOne
