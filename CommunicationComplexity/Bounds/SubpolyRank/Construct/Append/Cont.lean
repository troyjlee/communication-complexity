import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Fixed

/-!
# Continuity facts for the limit `ρ ↓ 0`

The quantities passed to the limit in `Append/Limit.lean` (milestone-0 report F11) are continuous
functions of the bounded data `(q, P, Q, G)`: the moment evaluations at the points (polynomial
in the appended coordinates), the bilinear test `testRaw` (in `U₁`, `U₂` and the two tensors), the
quadratic form `qform`, and the proposals `e^{-tA_s} C` through the Gram operators (`HeatGram`).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open Heat Heat.Initial CubeRootRank
open scoped InnerProductSpace

/-- `exp` is continuous on operators of `ℝ^ι`. -/
theorem continuous_exp_clm {ι : Type*} [Fintype ι] :
    Continuous (NormedSpace.exp : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) → _) := by
  have : CompleteSpace (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    FiniteDimensional.complete ℝ _
  rw [← continuousOn_univ,
    ← Metric.eball_top_eq_univ (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
    ← NormedSpace.expSeries_radius_eq_top ℝ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)]
  exact NormedSpace.continuousOn_exp

variable {Z : Type*} [TopologicalSpace Z]

theorem continuous_col {α γ : Type*} [Fintype α] [Fintype γ] {Y : Z → EuclideanSpace ℝ (α × γ)}
    (hY : Continuous Y) (c : γ) : Continuous fun z => col (Y z) c :=
  continuous_euc fun a => continuous_euc_apply hY (a, c)

theorem continuous_kron {α β γ δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
    [DecidableEq γ] [Fintype δ] {F : Z → EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β}
    {G : Z → EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ} (hF : Continuous F)
    (hG : Continuous G) (y : EuclideanSpace ℝ (α × γ)) :
    Continuous fun z => kron (F z) (G z) y := by
  refine continuous_euc fun q => ?_
  show Continuous fun z => ∑ p, ent (F z) q.1 p.1 * ent (G z) q.2 p.2 * y p
  exact continuous_finsetSum _ fun p _ =>
    (((continuous_ent q.1 p.1).comp hF).mul ((continuous_ent q.2 p.2).comp hG)).mul
      continuous_const

theorem continuous_testRaw {n a b s' l' : ℕ} {ι₁ ι₂ ν : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ν] {U₁ : Z → VT n a →L[ℝ] EuclideanSpace ℝ ι₁}
    {U₂ : Z → VT n b →L[ℝ] EuclideanSpace ℝ ι₂}
    (Lab : EuclideanSpace ℝ (ι₁ × ι₂) →L[ℝ] EuclideanSpace ℝ ν) {Zs : Z → VT n (a + s')}
    {Zl : Z → VT n (b + l')} (h₁ : Continuous U₁) (h₂ : Continuous U₂) (hs : Continuous Zs)
    (hl : Continuous Zl) : Continuous fun z => testRaw (U₁ z) (U₂ z) Lab (Zs z) (Zl z) := by
  refine continuous_euc fun q => ?_
  show Continuous fun z => ∑ p : (Fin a → Fin n) × (Fin b → Fin n),
    Lab (kron (U₁ z) (U₂ z) (EuclideanSpace.single p 1)) q.1 *
      Zs z (Fin.append p.1 q.2.1) * Zl z (Fin.append p.2 q.2.2)
  exact continuous_finsetSum _ fun p _ =>
    ((continuous_euc_apply (Lab.continuous.comp (continuous_kron h₁ h₂ _)) q.1).mul
      (continuous_euc_apply hs _)).mul (continuous_euc_apply hl _)

theorem continuous_qform {μ ω ξ : Type*} [Fintype μ] [DecidableEq μ] [Fintype ω]
    [DecidableEq ω] [Fintype ξ] [DecidableEq ξ]
    {Q : Z → EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ}
    {w : Z → EuclideanSpace ℝ ((μ × ω) × ξ)} (hQ : Continuous Q) (hw : Continuous w) :
    Continuous fun z => qform (Q z) (w z) := by
  have h1 : Continuous fun z =>
      (colMap (Q z) : EuclideanSpace ℝ (μ × ω) →L[ℝ] EuclideanSpace ℝ (μ × ω)) :=
    continuous_colMap.comp hQ
  have h2 : Continuous fun z =>
      (colMap (colMap (Q z) : EuclideanSpace ℝ (μ × ω) →L[ℝ] EuclideanSpace ℝ (μ × ω)) :
        EuclideanSpace ℝ ((μ × ω) × ξ) →L[ℝ] EuclideanSpace ℝ ((μ × ω) × ξ)) :=
    continuous_colMap.comp h1
  exact (h2.clm_apply hw).inner hw

theorem continuous_pmon {τ : Type} [Fintype τ] (ν : τ → ℕ) : Continuous (pmon ν) := by
  unfold pmon
  exact continuous_const.mul
    (continuous_finsetProd _ fun i _ => (continuous_euc_apply continuous_id i).pow _)

theorem continuous_momEvalV {τ : Type} [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (S : Finset τ)
    (b : ℕ) (β : ℝ) : Continuous (momEvalV gr S b β) :=
  continuous_euc fun ν => continuous_const.mul (continuous_pmon ν.1)

/-- The pairing of a moment supported on `base` with an evaluation depends only on the `base`
coordinates of the point. -/
theorem inner_momEvalV_congr {τ : Type} [Fintype τ] [DecidableEq τ] {gr : τ → ℕ} {S : Finset τ}
    {b : ℕ} {β : ℝ} {base : Finset τ} (m : EuclideanSpace ℝ (Mon gr S b))
    (hm : ∀ ν : Mon gr S b, (∃ v, v ∉ base ∧ ν.1 v ≠ 0) → m ν = 0) {z z' : EuclideanSpace ℝ τ}
    (hz : ∀ v ∈ base, z v = z' v) :
    ⟪m, momEvalV gr S b β z⟫_ℝ = ⟪m, momEvalV gr S b β z'⟫_ℝ := by
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases hν : ∃ v, v ∉ base ∧ ν.1 v ≠ 0
  · simp [hm ν hν]
  · push Not at hν
    have hp : pmon ν.1 z = pmon ν.1 z' := by
      unfold pmon
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ base
      · rw [hz i hi]
      · rw [hν i hi, pow_zero, pow_zero]
    simp only [momEvalV, PiLp.toLp_apply, hp]

variable {X : Type*} {τ : Type} [Fintype τ] [DecidableEq τ]

namespace Geom

variable (𝔤 : Geom X τ)

theorem continuous_tensIdL {μ ω : Type*} [Fintype μ] [DecidableEq μ] [Fintype ω]
    [DecidableEq ω] :
    Continuous fun R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ =>
      (tensIdL R : EuclideanSpace ℝ (μ × ω) →L[ℝ] _) := by
  have : (fun R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ =>
      (tensIdL R : EuclideanSpace ℝ (μ × ω) →L[ℝ] _)) = fun R => colMap R :=
    funext fun R => tensIdL_eq_colMap R
  rw [this]
  exact continuous_colMap

/-- `gramOf` reads `Q_i` only for `1 ≤ i`. -/
theorem gramOf_congr
    {Qd Qd' : ∀ i : Fin (2 * dD 𝔤.E + 1), EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i) →L[ℝ]
      EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i)}
    (h : ∀ i : Fin (2 * dD 𝔤.E + 1), 1 ≤ (i : ℕ) → Qd i = Qd' i) : 𝔤.gramOf Qd = 𝔤.gramOf Qd' := by
  funext u
  unfold gramOf
  split_ifs with hu
  · rw [h ⟨u, hu.2⟩ hu.1]
  · rfl

theorem continuous_gramOf
    {Qd : Z → ∀ i : Fin (2 * dD 𝔤.E + 1), EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i) →L[ℝ]
      EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i)} (hQ : Continuous Qd) (u : ℕ) :
    Continuous fun z => 𝔤.gramOf (Qd z) u := by
  by_cases hu : 1 ≤ u ∧ u < 2 * dD 𝔤.E + 1
  · have hc : Continuous fun z => Qd z ⟨u, hu.2⟩ := (continuous_apply _).comp hQ
    have hT : Continuous fun z =>
        (tensIdL (Qd z ⟨u, hu.2⟩) : Cod 𝔤.n (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc u) u →L[ℝ]
          Cod 𝔤.n (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc u) u) :=
      continuous_tensIdL.comp hc
    have hG : Continuous fun z => ContinuousLinearMap.adjoint (𝔤.ana (𝔤.loc (peu 𝔤.E u)) u) ∘L
        tensIdL (Qd z ⟨u, hu.2⟩) ∘L 𝔤.ana (𝔤.loc (peu 𝔤.E u)) u :=
      continuous_const.clm_comp (hT.clm_comp continuous_const)
    exact hG.congr fun z => (dite_eq_left hu : 𝔤.gramOf (Qd z) u = _).symm
  · exact continuous_const.congr fun z => (dite_eq_right hu : 𝔤.gramOf (Qd z) u = _).symm

/-- The proposals `e^{-tA_s} C` are continuous in the operators `Q`. -/
theorem continuous_heat (hH : HeatGram)
    {Qd : Z → ∀ i : Fin (2 * dD 𝔤.E + 1), EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i) →L[ℝ]
      EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i)} (hQ : Continuous Qd) (t : ℝ) (s : ℕ)
    (c : EuclideanSpace ℝ ((Fin s → Fin 𝔤.n) × Fin 𝔤.r)) :
    Continuous fun z =>
      colMap (NormedSpace.exp (-(t • heatOpG 𝔤.E (𝔤.gramOf (Qd z)) s))) c := by
  have h1 : Continuous fun z => heatOpG 𝔤.E (𝔤.gramOf (Qd z)) s :=
    (hH.2.1 𝔤.E 𝔤.n s).comp (continuous_pi fun u => 𝔤.continuous_gramOf hQ u)
  have h2 : Continuous fun z => NormedSpace.exp (-(t • heatOpG 𝔤.E (𝔤.gramOf (Qd z)) s)) :=
    continuous_exp_clm.comp (h1.const_smul t).neg
  exact (continuous_colMap.comp h2).clm_apply continuous_const

/-- The evaluations at the points `p + q` are continuous in `q`. -/
theorem continuous_evq (S : Finset τ) (b : ℕ) (β : ℝ) (x j : X) :
    Continuous fun q : X → EuclideanSpace ℝ τ =>
      momEvalV 𝔤.gr S b β (stageZ 𝔤.h 𝔤.tj (𝔤.p + q) x j) := by
  refine (continuous_momEvalV _ _ _ _).comp ?_
  show Continuous fun q : X → EuclideanSpace ℝ τ =>
    (Real.sqrt 𝔤.h / 𝔤.tj) • ((𝔤.p j + q j) - (𝔤.p x + q x))
  have h1 : Continuous fun q : X → EuclideanSpace ℝ τ => 𝔤.p j + q j :=
    continuous_const.add (continuous_apply j)
  have h2 : Continuous fun q : X → EuclideanSpace ℝ τ => 𝔤.p x + q x :=
    continuous_const.add (continuous_apply x)
  exact (h1.sub h2).const_smul (Real.sqrt 𝔤.h / 𝔤.tj)

end Geom

end CommunicationComplexity.SubpolyRank.Construct.Append
