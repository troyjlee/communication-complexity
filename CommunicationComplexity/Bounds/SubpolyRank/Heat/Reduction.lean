import CommunicationComplexity.Bounds.SubpolyRank.Interfaces
import CommunicationComplexity.Bounds.SubpolyRank.Heat.Energy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proposition 3.1 from the Fock-space energy system

The proof of Proposition 3.1 (Luo, §3.3, lines 323–467 of the source) has two halves. The first
builds, from data satisfying the hypotheses and (i)–(iv), a polynomial `f(t)` in Fock space and
the objects `X = f²`, `𝓑`, `C`, `S`, `P = X + S`, `N`, and proves (3.6)–(3.9). The second
("Multiplying the energies") derives a contradiction from those facts alone. This file isolates
the interface between the halves and proves the second half.

* `StructHyp`, `CondI`, `CondII`, `CondIII`, `CondIV`: the hypotheses and conditions (i)–(iv)
  of `HeatEstimate`, verbatim, as named predicates; `heatEstimate_iff_conds` checks that
  `HeatEstimate` is the statement written with them.
* `EnergySystem c x₀ p₀`: there are finite-dimensional coordinate spaces `H`, `G`, a linear map
  `𝓑 : H → G` and curves `X, P : ℝ → H`, `C, N : ℝ → G` with, on `[0, 1]`,
  - `Ẋ = -𝓑^*𝓑 X + 𝓑^* C` ((3.6)) and `Ṗ = -𝓑^*𝓑 X + 𝓑^*(C + N)` ((3.6) with (3.8));
  - `‖C‖ + ‖C + N‖ ≤ (‖𝓑 X‖ + ‖X‖)/8` ((3.7), (3.8) and the absorption of `L⁻⁴` by `‖X‖ ≥ 1`);
  - `⟪P, X⟫ ≥ (7/8)‖X‖²` (the bound `‖S‖ = o(1)‖X‖`);
  - `‖X‖ ≥ c` (the third bound of (3.9));
  and `‖X(0)‖ ≤ x₀`, `P(0) = P₁ + 𝓑^* M` with `‖P₁‖ + ‖M‖ ≤ p₀` (the first two bounds of (3.9),
  with `P₁` the omitted covers and the `θ` term, and `𝓑^* M` the term `Φ_s^*(m_s ⊗ 1^{⊗s})`).
* `FockEnergySystem` (**pinned, not proved here**): for every `E ≥ 1`, data satisfying the
  hypotheses of Proposition 3.1 and (i)–(iv) give an `EnergySystem` with `c = ζ/4`,
  `x₀ = L^{0.12}` and `p₀ = L^{-0.7}`. This is the content of §3.3 before "Multiplying the
  energies": the Fock model, Lemma 3.2, and (3.6)–(3.9).
* `heatEstimate_of_fockEnergySystem`: `FockEnergySystem → HeatEstimate`, with `E₀ = 1`. By the
  energy lemma (`energy_lemma`) and the variational bound (`inner_resolvent_le`),
  `e^{-6} (ζ/4)⁴ ≤ ‖X(0)‖² ⟪P(0), K P(0)⟫ ≤ L^{0.24} L^{-1.4} ≤ 1`, while `ζ = D⁴⁰ ≥ 20⁴⁰`.

The paper concludes "as `D` grows"; the reduction holds for every `E ≥ 1`, as the milestone-0
report found (`sec3-heat.md`, F35).
-/

namespace CommunicationComplexity.SubpolyRank.Heat

open Set
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### The hypotheses and conditions of Proposition 3.1 as predicates -/

section Conditions

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]

/-- The structural hypotheses of `HeatEstimate` on `Φ_u`, `1 ≤ u ≤ 2D`: contractions,
intertwining slot permutations, and the module property (3.2). -/
def StructHyp (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) : Prop :=
  (∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖Φ u‖ ≤ 1) ∧
  (∀ u, 1 ≤ u → u ≤ 2 * dD E → ∀ σ x, Φ u (permT σ x) = permCod σ (Φ u x)) ∧
  (∀ u, 1 ≤ u → u ≤ 2 * dD E → ∀ m w,
    incl (ContinuousLinearMap.adjoint (Φ u) (tensM m w)) =
      slotMul A (incl (ContinuousLinearMap.adjoint (Φ u) (tensM m (oneT n u)))) w)

/-- Condition (i) of Proposition 3.1. -/
def CondI (E : ℕ) (T : ∀ s, VT n s) : Prop :=
  ∀ s, 1 ≤ s → s ≤ 2 * dD E → ‖T s‖ ≤ bB E ∧
    (dD E < s → ‖T s‖ ≤ bB E * rR E ^ (-(9 * (s : ℝ) / 10)))

/-- Condition (ii) of Proposition 3.1. -/
def CondII (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) : Prop :=
  ∃ v : VT n 1, ‖v‖ ≤ 1 ∧ ⟪v, T 1⟫_ℝ = 1 ∧ ‖Φ 1 v‖ ≤ 3 * eta E

/-- Condition (iii) of Proposition 3.1. -/
def CondIII (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) :
    Prop :=
  ∃ θ : ℝ, |θ| ≤ (lL E ^ 10)⁻¹ ∧ ∃ m : ∀ s, EuclideanSpace ℝ (μ s),
    ∀ s, 1 ≤ s → s ≤ 2 * dD E →
      ‖m s‖ ≤ bB E ^ 2 + 2 * |θ| * bB E ∧
      coverSum A T s + (2 * θ) • T s =
        ContinuousLinearMap.adjoint (Φ s) (tensM (m s) (oneT n s))

/-- Condition (iv) of Proposition 3.1. -/
def CondIV (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b) (T : ∀ s, VT n s) : Prop :=
  ∀ a s' b l' (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : a + s' ≤ dD E) (hl : b + l' ≤ dD E),
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖testT (F a b ha hb (by omega)) (heatZ E Φ T (a + s') t) (heatZ E Φ T (b + l') t)‖ ≤
        (lL E ^ 10)⁻¹

end Conditions

/-- `HeatEstimate`, written with the named hypotheses and conditions. -/
theorem heatEstimate_iff_conds :
    HeatEstimate ↔
      ∃ E₀ : ℕ, ∀ E ≥ E₀,
        ∀ (n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
          (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u), StructHyp E A Φ →
          ∀ (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b) (T : ∀ s, VT n s),
            (∀ s, 1 ≤ s → s ≤ 2 * dD E → ∀ σ, permT σ (T s) = T s) →
            ¬ (CondI E T ∧ CondII E Φ T ∧ CondIII E A Φ T ∧ CondIV E Φ F T) := by
  constructor
  · rintro ⟨E₀, h⟩
    exact ⟨E₀, fun E hE n A μ _ _ Φ hS F T hT =>
      h E hE n A μ Φ hS.1 hS.2.1 hS.2.2 F T hT⟩
  · rintro ⟨E₀, h⟩
    exact ⟨E₀, fun E hE n A μ _ _ Φ h1 h2 h3 F T hT =>
      h E hE n A μ Φ ⟨h1, h2, h3⟩ F T hT⟩

/-! ### The interface between the two halves of the proof -/

/-- The conclusions of §3.3 that "Multiplying the energies" uses, for the scales `c` (lower bound
of `‖X‖`), `x₀` (bound on `‖X(0)‖`) and `p₀` (bound on the two parts of `P(0)`). The spaces are
coordinate spaces `ℝ^{ιH}`, `ℝ^{ιG}`; in the paper `H` is the Fock space of polynomials of degree
at most `2D` and `G = ⊕_u` (polynomials of degree at most `2D - u` with values in
`𝓜_u ⊗ (V⁺)^{⊗u}`). -/
def EnergySystem (c x₀ p₀ : ℝ) : Prop :=
  ∃ (ιH ιG : Type) (_ : Fintype ιH) (_ : Fintype ιG)
    (𝓑 : EuclideanSpace ℝ ιH →L[ℝ] EuclideanSpace ℝ ιG)
    (X P : ℝ → EuclideanSpace ℝ ιH) (C N : ℝ → EuclideanSpace ℝ ιG)
    (P₁ : EuclideanSpace ℝ ιH) (M : EuclideanSpace ℝ ιG),
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt X
      (-(ContinuousLinearMap.adjoint 𝓑 (𝓑 (X t))) + ContinuousLinearMap.adjoint 𝓑 (C t)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt P
      (-(ContinuousLinearMap.adjoint 𝓑 (𝓑 (X t))) +
        ContinuousLinearMap.adjoint 𝓑 (C t + N t)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ‖C t‖ + ‖C t + N t‖ ≤ (‖𝓑 (X t)‖ + ‖X t‖) / 8) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 7 / 8 * ‖X t‖ ^ 2 ≤ ⟪P t, X t⟫_ℝ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, c ≤ ‖X t‖) ∧
    ‖X 0‖ ≤ x₀ ∧ P 0 = P₁ + ContinuousLinearMap.adjoint 𝓑 M ∧ ‖P₁‖ + ‖M‖ ≤ p₀

theorem energySystem_iff (c x₀ p₀ : ℝ) :
    EnergySystem c x₀ p₀ ↔
      ∃ (ιH ιG : Type) (_ : Fintype ιH) (_ : Fintype ιG)
        (𝓑 : EuclideanSpace ℝ ιH →L[ℝ] EuclideanSpace ℝ ιG)
        (X P : ℝ → EuclideanSpace ℝ ιH) (C N : ℝ → EuclideanSpace ℝ ιG)
        (P₁ : EuclideanSpace ℝ ιH) (M : EuclideanSpace ℝ ιG),
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt X
          (-(ContinuousLinearMap.adjoint 𝓑 (𝓑 (X t))) + ContinuousLinearMap.adjoint 𝓑 (C t)) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt P
          (-(ContinuousLinearMap.adjoint 𝓑 (𝓑 (X t))) +
            ContinuousLinearMap.adjoint 𝓑 (C t + N t)) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖C t‖ + ‖C t + N t‖ ≤ (‖𝓑 (X t)‖ + ‖X t‖) / 8) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, 7 / 8 * ‖X t‖ ^ 2 ≤ ⟪P t, X t⟫_ℝ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, c ≤ ‖X t‖) ∧
        ‖X 0‖ ≤ x₀ ∧ P 0 = P₁ + ContinuousLinearMap.adjoint 𝓑 M ∧ ‖P₁‖ + ‖M‖ ≤ p₀ :=
  Iff.rfl

/-- **The first half of the proof of Proposition 3.1** (pinned, not proved here): for every
`E ≥ 1`, data satisfying the hypotheses of Proposition 3.1 and conditions (i)–(iv) give an energy
system with `‖X‖ ≥ ζ/4`, `‖X(0)‖ ≤ L^{0.12}` and `‖P₁‖ + ‖M‖ ≤ L^{-0.7}` ((3.6)–(3.9)).

This is not a reduction in its own right: `not_energySystem` refutes its conclusion for every
`E ≥ 1`, so `FockEnergySystem` is equivalent to `HeatEstimate` with `E₀ = 1`. Its role is to
name the interface between the two halves of the proof. The real decomposition is into the
seven steps of `Pins.lean`, each of which assumes only the conditions its proof in the paper
uses, and `fockEnergySystem_of_steps` assembles them. -/
def FockEnergySystem : Prop :=
  ∀ E : ℕ, 1 ≤ E →
    ∀ (n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
      (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u), StructHyp E A Φ →
      ∀ (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b) (T : ∀ s, VT n s),
        (∀ s, 1 ≤ s → s ≤ 2 * dD E → ∀ σ, permT σ (T s) = T s) →
        CondI E T → CondII E Φ T → CondIII E A Φ T → CondIV E Φ F T →
        EnergySystem (zeta E / 4) (lL E ^ (3 / 25 : ℝ)) (lL E ^ (-(7 / 10) : ℝ))

theorem fockEnergySystem_iff :
    FockEnergySystem ↔
      ∀ E : ℕ, 1 ≤ E →
        ∀ (n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
          (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u), StructHyp E A Φ →
          ∀ (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b) (T : ∀ s, VT n s),
            (∀ s, 1 ≤ s → s ≤ 2 * dD E → ∀ σ, permT σ (T s) = T s) →
            CondI E T → CondII E Φ T → CondIII E A Φ T → CondIV E Φ F T →
            EnergySystem (zeta E / 4) (lL E ^ (3 / 25 : ℝ)) (lL E ^ (-(7 / 10) : ℝ)) :=
  Iff.rfl

/-! ### The second half: multiplying the energies -/

/-- `D = 20E ≥ 20` for `E ≥ 1`. -/
theorem twenty_le_dD {E : ℕ} (hE : 1 ≤ E) : (20 : ℝ) ≤ dD E := by
  simp only [dD]; push_cast
  have : (1 : ℝ) ≤ E := by exact_mod_cast hE
  linarith

/-- `L ≥ 1` for `E ≥ 1`. -/
theorem one_le_lL {E : ℕ} (hE : 1 ≤ E) : 1 ≤ lL E := by
  have hD := twenty_le_dD hE
  have hR : 1 ≤ rR E := one_le_pow₀ (by linarith)
  exact one_le_pow₀ hR

/-- `e^{-6} (ζ/4)⁴ > 1` for `E ≥ 1`, since `ζ = D⁴⁰ ≥ 20⁴⁰`. -/
theorem one_lt_exp_zeta {E : ℕ} (hE : 1 ≤ E) : 1 < Real.exp (-6) * (zeta E / 4) ^ 4 := by
  have hD := twenty_le_dD hE
  have hz : (20 : ℝ) ^ 40 ≤ zeta E := pow_le_pow_left₀ (by norm_num) hD 40
  have he : Real.exp 6 < 729 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 6 < 3 ^ 6 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      _ = 729 := by norm_num
  have h4 : ((20 : ℝ) ^ 40 / 4) ^ 4 ≤ (zeta E / 4) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  rw [Real.exp_neg, ← div_eq_inv_mul, lt_div_iff₀ (Real.exp_pos 6), one_mul]
  calc Real.exp 6 < 729 := he
    _ ≤ ((20 : ℝ) ^ 40 / 4) ^ 4 := by norm_num
    _ ≤ _ := h4

/-- An energy system with `c = ζ/4`, `x₀ = L^{0.12}` and `p₀ = L^{-0.7}` is impossible for
`E ≥ 1`: the energy lemma gives `e^{-6} (ζ/4)⁴ ≤ L^{0.24} L^{-1.4} ≤ 1`. -/
theorem not_energySystem {E : ℕ} (hE : 1 ≤ E) :
    ¬ EnergySystem (zeta E / 4) (lL E ^ (3 / 25 : ℝ)) (lL E ^ (-(7 / 10) : ℝ)) := by
  rintro ⟨ιH, ιG, _, _, 𝓑, X, P, C, N, P₁, M, hX, hP, hCN, hPX, hXc, hX0, hP0, hP₁M⟩
  obtain ⟨K, hK⟩ := exists_resolvent 𝓑
  have hc : 0 ≤ zeta E / 4 := by
    have : 0 ≤ zeta E := by simp only [zeta]; positivity
    positivity
  have key := energy_lemma 𝓑 hc hX hP hCN hPX hXc (hK (P 0))
  have hz := inner_resolvent_le 𝓑 (hK (P 0)) hP0
  have hL := one_le_lL hE
  have hLpos : 0 < lL E := by linarith
  have ha : 0 ≤ lL E ^ (3 / 25 : ℝ) := Real.rpow_nonneg hLpos.le _
  have hb : 0 ≤ lL E ^ (-(7 / 10) : ℝ) := Real.rpow_nonneg hLpos.le _
  have hX2 : ‖X 0‖ ^ 2 ≤ (lL E ^ (3 / 25 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX0 2
  have hz2 : ‖P₁‖ ^ 2 + ‖M‖ ^ 2 ≤ (lL E ^ (-(7 / 10) : ℝ)) ^ 2 := by
    have : (‖P₁‖ + ‖M‖) ^ 2 ≤ (lL E ^ (-(7 / 10) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hP₁M 2
    nlinarith [norm_nonneg P₁, norm_nonneg M]
  have hprod : lL E ^ (3 / 25 : ℝ) * lL E ^ (-(7 / 10) : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hLpos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hzpos : 0 ≤ ⟪P 0, K (P 0)⟫_ℝ := by
    have := inner_resolvent_self 𝓑 (K (P 0))
    rw [hK] at this
    rw [this]; positivity
  have h1 : ‖X 0‖ ^ 2 * ⟪P 0, K (P 0)⟫_ℝ ≤
      (lL E ^ (3 / 25 : ℝ)) ^ 2 * (lL E ^ (-(7 / 10) : ℝ)) ^ 2 :=
    mul_le_mul hX2 (hz.trans hz2) hzpos (by positivity)
  have h2 : (lL E ^ (3 / 25 : ℝ)) ^ 2 * (lL E ^ (-(7 / 10) : ℝ)) ^ 2 ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hprod
  have h3 := one_lt_exp_zeta hE
  linarith

/-- **Proposition 3.1 from the first half of its proof**: `FockEnergySystem` implies
`HeatEstimate`, with `E₀ = 1`. -/
theorem heatEstimate_of_fockEnergySystem (h : FockEnergySystem) : HeatEstimate := by
  rw [heatEstimate_iff_conds]
  refine ⟨1, fun E hE n A μ _ _ Φ hS F T hT ⟨hi, hii, hiii, hiv⟩ => ?_⟩
  exact not_energySystem hE (h E hE n A μ Φ hS F T hT hi hii hiii hiv)

end CommunicationComplexity.SubpolyRank.Heat
