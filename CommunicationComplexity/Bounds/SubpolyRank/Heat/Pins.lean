import CommunicationComplexity.Bounds.SubpolyRank.Heat.FockModel
import CommunicationComplexity.Bounds.SubpolyRank.Heat.Reduction

/-!
# The steps (3.6)–(3.9) of the proof of Proposition 3.1

The first half of the proof of Proposition 3.1 (Luo, §3.3, lines 323–444 of the source), split
into statements about the Fock model of `Heat/FockModel.lean`. Each step is pinned as a
`Prop`-valued definition with an `Iff.rfl` restatement, and each assumes only the hypotheses of
Proposition 3.1 that its proof in the paper uses. None of them assumes all of (i)–(iv), so none
is vacuous. `fockEnergySystem_of_steps` assembles them into `FockEnergySystem`, and
`heatEstimate_of_steps` gives Proposition 3.1 (`HeatEstimate`).

The steps, with `H`, `G`, `𝓑` (`bH`) and the curves `X`, `P`, `S`, `W`, `C` in the normalized
coordinates of `Heat/FockModel.lean`, and `A = 𝓑^*𝓑`:

* `SquareStep` ((3.6), lines 340–344): `Ẋ = -A X + 𝓑^* C` for all `t`, from `ḟ = -A f`
  (line 340: on order `s` the operator `A` acts as `A_s`) and the product rule. Uses that the
  `Φ_u` intertwine slot permutations.
* `ErrorStep` ((3.7), lines 345–373): on `[0, 1]`, `‖C‖ ≤ ‖W‖/100 + L⁻⁴` and
  `‖W‖ ≤ ‖𝓑 X‖ + L⁻⁴`. Uses the factorization (3.3), condition (iv), intertwining, and symmetric
  `T_s`. The paper's constant is `o(1)`; the milestone-0 report computes it as at most `8 D^{-17}`
  (`sec3-heat.md`, F21), so `1/100` is weaker than what the paper proves.
* `SharedSmallStep` (lines 377–386): `‖S‖ ≤ ‖X‖/100`, for all data (Lemma 3.2 and Gaussian
  insertion; the paper's `o(1)` is below `10⁻²³`, F22).
* `SharedStep` ((3.8), lines 388–414): `Ṡ = 𝓑^* N` with `‖N‖ ≤ ‖W‖/100`, for some `N`. Uses the
  module property (3.2) and intertwining. The paper's `o(1)` is below `10⁻²¹` (F25).
* `InitialXStep`, `InitialPStep`, `PersistentStep` ((3.9), lines 416–444): `‖X(0)‖ ≤ L^{0.12}`
  (from (i)); `P(0) = P₁ + 𝓑^* M` with `‖P₁‖ + ‖M‖ ≤ L^{-0.7}` (from (i), (iii) and symmetric
  `T_s`: `P₁` collects the omitted covers and `-2θ T_s`, and `𝓑^* M` is the term
  `Φ_s^*(m_s ⊗ 1^{⊗s})`); and `‖X(t)‖ ≥ ζ/4` on `[0, 1]` (from (i) and (ii)).

Lemma 3.2 enters the proofs of `ErrorStep`, `SharedSmallStep` and `SharedStep`; it is proved, in
the Fock model, in `Heat/ProductRule.lean` (`lemma32`).
-/

namespace CommunicationComplexity.SubpolyRank.Heat

open Set
open scoped InnerProductSpace

variable {n : ℕ}

section Hyps

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- The `Φ_u`, `1 ≤ u ≤ 2D`, intertwine slot permutations, acting trivially on `𝓜_u`. -/
def Intertwines (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) : Prop :=
  ∀ u, 1 ≤ u → u ≤ 2 * dD E → ∀ σ x, Φ u (permT σ x) = permCod σ (Φ u x)

/-- The module property (3.2) for `1 ≤ u ≤ 2D`. -/
def ModuleProp (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) : Prop :=
  ∀ u, 1 ≤ u → u ≤ 2 * dD E → ∀ m w,
    incl (ContinuousLinearMap.adjoint (Φ u) (tensM m w)) =
      slotMul A (incl (ContinuousLinearMap.adjoint (Φ u) (tensM m (oneT n u)))) w

end Hyps

/-- The `T_s`, `1 ≤ s ≤ 2D`, are symmetric. -/
def SymmT (E : ℕ) (T : ∀ s, VT n s) : Prop :=
  ∀ s, 1 ≤ s → s ≤ 2 * dD E → ∀ σ, permT σ (T s) = T s

/-! ### The steps -/

/-- **(3.6)**: `Ẋ = -A X + 𝓑^* C`, where `C = 𝓑 X - 2 W`. -/
def SquareStep : Prop :=
  ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u), Intertwines E Φ →
    ∀ (T : ∀ s, VT n s) (t : ℝ),
      HasDerivAt (xH E Φ T)
        (-(ContinuousLinearMap.adjoint (bH E Φ) (bH E Φ (xH E Φ T t))) +
          ContinuousLinearMap.adjoint (bH E Φ) (cH E Φ T t)) t

theorem squareStep_iff :
    SquareStep ↔
      ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
        (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u), Intertwines E Φ →
        ∀ (T : ∀ s, VT n s) (t : ℝ),
          HasDerivAt (xH E Φ T)
            (-(ContinuousLinearMap.adjoint (bH E Φ) (bH E Φ (xH E Φ T t))) +
              ContinuousLinearMap.adjoint (bH E Φ) (cH E Φ T t)) t :=
  Iff.rfl

/-- **(3.7)**: on `[0, 1]`, `‖C‖ ≤ ‖W‖/100 + L⁻⁴` and `‖W‖ ≤ ‖𝓑 X‖ + L⁻⁴`. -/
def ErrorStep : Prop :=
  ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u), Intertwines E Φ →
    ∀ (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b) (T : ∀ s, VT n s),
      SymmT E T → CondIV E Φ F T →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖cH E Φ T t‖ ≤ ‖wH E Φ T t‖ / 100 + (lL E ^ 4)⁻¹ ∧
        ‖wH E Φ T t‖ ≤ ‖bH E Φ (xH E Φ T t)‖ + (lL E ^ 4)⁻¹

theorem errorStep_iff :
    ErrorStep ↔
      ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
        (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u), Intertwines E Φ →
        ∀ (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b) (T : ∀ s, VT n s),
          SymmT E T → CondIV E Φ F T →
          ∀ t ∈ Icc (0 : ℝ) 1,
            ‖cH E Φ T t‖ ≤ ‖wH E Φ T t‖ / 100 + (lL E ^ 4)⁻¹ ∧
            ‖wH E Φ T t‖ ≤ ‖bH E Φ (xH E Φ T t)‖ + (lL E ^ 4)⁻¹ :=
  Iff.rfl

/-- **The bound on `S`** (lines 383–386): `‖S‖ ≤ ‖X‖/100`, for all data. -/
def SharedSmallStep : Prop :=
  ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (t : ℝ),
      ‖sH E A Φ T t‖ ≤ ‖xH E Φ T t‖ / 100

theorem sharedSmallStep_iff :
    SharedSmallStep ↔
      ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
        (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (t : ℝ),
          ‖sH E A Φ T t‖ ≤ ‖xH E Φ T t‖ / 100 :=
  Iff.rfl

/-- **(3.8)**: `Ṡ = 𝓑^* N` with `‖N‖ ≤ ‖W‖/100`, for some `N`. -/
def SharedStep : Prop :=
  ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u), Intertwines E Φ → ModuleProp E A Φ →
    ∀ T : ∀ s, VT n s, ∃ N : ℝ → EuclideanSpace ℝ (GIdx E n μ), ∀ t,
      HasDerivAt (sH E A Φ T) (ContinuousLinearMap.adjoint (bH E Φ) (N t)) t ∧
        ‖N t‖ ≤ ‖wH E Φ T t‖ / 100

theorem sharedStep_iff :
    SharedStep ↔
      ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
        (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u), Intertwines E Φ → ModuleProp E A Φ →
        ∀ T : ∀ s, VT n s, ∃ N : ℝ → EuclideanSpace ℝ (GIdx E n μ), ∀ t,
          HasDerivAt (sH E A Φ T) (ContinuousLinearMap.adjoint (bH E Φ) (N t)) t ∧
            ‖N t‖ ≤ ‖wH E Φ T t‖ / 100 :=
  Iff.rfl

/-- **(3.9), first bound**: `‖X(0)‖ ≤ L^{0.12}`, from (i). -/
def InitialXStep : Prop :=
  ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s),
    CondI E T → ‖xH E Φ T 0‖ ≤ lL E ^ (3 / 25 : ℝ)

theorem initialXStep_iff :
    InitialXStep ↔
      ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
        (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s),
        CondI E T → ‖xH E Φ T 0‖ ≤ lL E ^ (3 / 25 : ℝ) :=
  Iff.rfl

/-- **(3.9), second bound**: `P(0) = P₁ + 𝓑^* M` with `‖P₁‖ + ‖M‖ ≤ L^{-0.7}`, from (i), (iii)
and symmetric `T_s`. -/
def InitialPStep : Prop :=
  ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s),
    SymmT E T → CondI E T → CondIII E A Φ T →
    ∃ (P₁ : EuclideanSpace ℝ (HIdx E n)) (M : EuclideanSpace ℝ (GIdx E n μ)),
      pH E A Φ T 0 = P₁ + ContinuousLinearMap.adjoint (bH E Φ) M ∧
        ‖P₁‖ + ‖M‖ ≤ lL E ^ (-(7 / 10) : ℝ)

theorem initialPStep_iff :
    InitialPStep ↔
      ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
        (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s),
        SymmT E T → CondI E T → CondIII E A Φ T →
        ∃ (P₁ : EuclideanSpace ℝ (HIdx E n)) (M : EuclideanSpace ℝ (GIdx E n μ)),
          pH E A Φ T 0 = P₁ + ContinuousLinearMap.adjoint (bH E Φ) M ∧
            ‖P₁‖ + ‖M‖ ≤ lL E ^ (-(7 / 10) : ℝ) :=
  Iff.rfl

/-- **(3.9), third bound**: `‖X(t)‖ ≥ ζ/4` on `[0, 1]`, from (i) and (ii). -/
def PersistentStep : Prop :=
  ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s),
    CondI E T → CondII E Φ T → ∀ t ∈ Icc (0 : ℝ) 1, zeta E / 4 ≤ ‖xH E Φ T t‖

theorem persistentStep_iff :
    PersistentStep ↔
      ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
        (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s),
        CondI E T → CondII E Φ T → ∀ t ∈ Icc (0 : ℝ) 1, zeta E / 4 ≤ ‖xH E Φ T t‖ :=
  Iff.rfl

/-! ### Assembly -/

theorem embH_add (E : ℕ) (p q : Pol n) : embH E (p + q) = embH E p + embH E q := by
  ext α
  simp [embH, mul_add]

theorem pH_eq {μ : ℕ → Type} [∀ u, Fintype (μ u)] (E : ℕ) (A : HeatAlg n)
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) :
    pH E A Φ T = fun t => xH E Φ T t + sH E A Φ T t := by
  funext t
  exact embH_add E _ _

/-- `ζ/4 ≥ 24` for `E ≥ 1`. -/
theorem twentyfour_le_zeta {E : ℕ} (hE : 1 ≤ E) : 24 ≤ zeta E / 4 := by
  have hD := twenty_le_dD hE
  have hz : (20 : ℝ) ^ 40 ≤ zeta E := pow_le_pow_left₀ (by norm_num) hD 40
  have : (96 : ℝ) ≤ 20 ^ 40 := by norm_num
  linarith

/-- **The first half of the proof of Proposition 3.1 from the steps (3.6)–(3.9).** -/
theorem fockEnergySystem_of_steps (h36 : SquareStep) (h37 : ErrorStep)
    (hS : SharedSmallStep) (h38 : SharedStep) (hX0 : InitialXStep) (hP0 : InitialPStep)
    (hXt : PersistentStep) : FockEnergySystem := by
  intro E hE n A μ _ _ Φ hSt F T hT hi hii hiii hiv
  have hint : Intertwines E Φ := hSt.2.1
  have hmod : ModuleProp E A Φ := hSt.2.2
  obtain ⟨N, hN⟩ := h38 E hE n A μ Φ hint hmod T
  obtain ⟨P₁, M, hPM, hPMb⟩ := hP0 E hE n A μ Φ T hT hi hiii
  have hL := one_le_lL hE
  have hLinv : (lL E ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hLinv0 : 0 ≤ (lL E ^ 4)⁻¹ := by positivity
  have hz24 := twentyfour_le_zeta hE
  refine ⟨HIdx E n, GIdx E n μ, inferInstance, inferInstance, bH E Φ, xH E Φ T, pH E A Φ T,
    cH E Φ T, N, P₁, M, fun t _ => h36 E hE n μ Φ hint T t, ?_, ?_, ?_, hXt E hE n μ Φ T hi hii,
    hX0 E hE n μ Φ T hi, hPM, hPMb⟩
  · -- `Ṗ = -A X + 𝓑^*(C + N)`
    intro t _
    rw [pH_eq]
    have := (h36 E hE n μ Φ hint T t).add (hN t).1
    convert this using 1
    rw [map_add]
    abel
  · -- `‖C‖ + ‖C + N‖ ≤ (‖𝓑 X‖ + ‖X‖)/8`
    intro t ht
    obtain ⟨hC, hW⟩ := h37 E hE n μ Φ hint F T hT hiv t ht
    have hNt := (hN t).2
    have hXl := hXt E hE n μ Φ T hi hii t ht
    have htri : ‖cH E Φ T t + N t‖ ≤ ‖cH E Φ T t‖ + ‖N t‖ := norm_add_le _ _
    nlinarith [norm_nonneg (wH E Φ T t), norm_nonneg (bH E Φ (xH E Φ T t))]
  · -- `⟪P, X⟫ ≥ (7/8)‖X‖²`
    intro t _
    rw [pH_eq]
    simp only
    rw [inner_add_left, real_inner_self_eq_norm_sq]
    have h1 : -(‖sH E A Φ T t‖ * ‖xH E Φ T t‖) ≤ ⟪sH E A Φ T t, xH E Φ T t⟫_ℝ := by
      have := abs_real_inner_le_norm (sH E A Φ T t) (xH E Φ T t)
      linarith [neg_abs_le ⟪sH E A Φ T t, xH E Φ T t⟫_ℝ]
    have h2 := hS E hE n A μ Φ T t
    have h3 : ‖sH E A Φ T t‖ * ‖xH E Φ T t‖ ≤ ‖xH E Φ T t‖ / 100 * ‖xH E Φ T t‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    nlinarith [sq_nonneg ‖xH E Φ T t‖]

/-- **Proposition 3.1 from the steps (3.6)–(3.9)**, with `E₀ = 1`. -/
theorem heatEstimate_of_steps (h36 : SquareStep) (h37 : ErrorStep)
    (hS : SharedSmallStep) (h38 : SharedStep) (hX0 : InitialXStep) (hP0 : InitialPStep)
    (hXt : PersistentStep) : HeatEstimate :=
  heatEstimate_of_fockEnergySystem (fockEnergySystem_of_steps h36 h37 hS h38 hX0 hP0 hXt)

end CommunicationComplexity.SubpolyRank.Heat
