import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Limit

/-!
# `CycleValues` from its parts (§4.4–§4.5, §4.7)

`cycleValues_of_parts` proves `CycleValues` from the ten parts pinned in `Append/Pins.lean`.
For a cycle: the names of the appended coordinates (`AppendNames`); the covariance factors
`C_{x,s}` of `T_s/c₀` under `π_x` (`CovFactor`), which are contractions since `‖T_s‖ ≤ B ≤ c₀`;
Brouwer's fixed point of `Ψ` at every `ρ_n = 1/(n+2)` and the limit `ρ ↓ 0`
(`Geom.exists_good`, `Geom.limit_of_good`); finally the bound of the test on the proposals
`e^{-tĀ_s} C` is turned into (4.7) for independent columns by the covariance identity
(`TestAlgebra` (b)), and `(10⁶ D² t_j/(α√h))² ≤ 1/k` (`AppendRegime`).
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open Heat Heat.Initial CubeRootRank
open _root_.CommunicationComplexity.SubpolyRank.Construct.Append
open scoped InnerProductSpace

universe u v

namespace Append

variable {X : Type u} [Fintype X] {τ : Type} [Fintype τ] [DecidableEq τ]

omit [Fintype X] in
/-- The covariance factors of `T_s/c₀`: arrays with `r` columns, of Frobenius norm at most one,
reproducing the second moments of `T_s/c₀` under `π_x`. -/
theorem Geom.exists_cov (𝔤 : Geom X τ) {Y : Type v} [Fintype Y] (hC : CovFactor.{v})
    (hE : 1 ≤ 𝔤.E) (π : X → FinDist Y) (T : X → Y → ∀ s, VT 𝔤.n s)
    (hTb : ∀ x y s, 1 ≤ s → s ≤ 2 * dD 𝔤.E → ‖T x y s‖ ≤ bB 𝔤.E)
    (hTr : ∀ x s, Module.finrank ℝ (Submodule.span ℝ (Set.range fun y => T x y s)) ≤ 𝔤.r) :
    ∃ cv : 𝔤.GSp, (∀ x κ, ‖cv x κ‖ ≤ 1) ∧
      ∀ x (κ : AKey 𝔤.E) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
        (Λ : VT 𝔤.n (κ.ka + κ.ks) →L[ℝ] K),
        ∑ q, ‖Λ (col (cv x κ) q)‖ ^ 2 =
          ∑ y, (π x).prob y * ‖Λ ((c0 𝔤.E)⁻¹ • T x y (κ.ka + κ.ks))‖ ^ 2 := by
  have hex : ∀ x (κ : AKey 𝔤.E), ∃ c : EuclideanSpace ℝ ((Fin (κ.ka + κ.ks) → Fin 𝔤.n) × Fin 𝔤.r),
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
        (Λ : VT 𝔤.n (κ.ka + κ.ks) →L[ℝ] K),
        ∑ q, ‖Λ (col c q)‖ ^ 2 =
          ∑ y, (π x).prob y * ‖Λ ((c0 𝔤.E)⁻¹ • T x y (κ.ka + κ.ks))‖ ^ 2 := by
    intro x κ
    refine hC Y (π x) _ (fun y => (c0 𝔤.E)⁻¹ • T x y (κ.ka + κ.ks)) 𝔤.r ?_
    have hsub : Submodule.span ℝ (Set.range fun y => (c0 𝔤.E)⁻¹ • T x y (κ.ka + κ.ks)) ≤
        Submodule.span ℝ (Set.range fun y => T x y (κ.ka + κ.ks)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨y, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
    exact (Submodule.finrank_mono hsub).trans (hTr x _)
  choose cv hcv using hex
  refine ⟨cv, fun x κ => ?_, hcv⟩
  have hD : (1 : ℝ) ≤ Real.sqrt (dD 𝔤.E) := by
    rw [Real.one_le_sqrt]
    have : 1 ≤ dD 𝔤.E := by unfold dD; omega
    exact_mod_cast this
  have hy : ∀ y, ‖(c0 𝔤.E)⁻¹ • T x y (κ.ka + κ.ks)‖ ≤ 1 := by
    intro y
    have hT := hTb x y (κ.ka + κ.ks) (by have := κ.one_le_ka; omega)
      (by have := κ.ka_add_ks_le; omega)
    have hB : 0 ≤ bB 𝔤.E := (norm_nonneg _).trans hT
    have hc : 1 + bB 𝔤.E ≤ c0 𝔤.E := by
      unfold c0
      nlinarith
    have hc0 : 0 < c0 𝔤.E := by linarith
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc0.le, inv_mul_le_iff₀ hc0]
    linarith
  have h := hcv x κ (EuclideanSpace ℝ (Fin (κ.ka + κ.ks) → Fin 𝔤.n))
    (ContinuousLinearMap.id ℝ _)
  simp only [ContinuousLinearMap.id_apply] at h
  have h2 : ‖cv x κ‖ ^ 2 ≤ 1 := by
    rw [norm_sq_eq_sum_col, h]
    calc ∑ y, (π x).prob y * ‖(c0 𝔤.E)⁻¹ • T x y (κ.ka + κ.ks)‖ ^ 2
        ≤ ∑ y, (π x).prob y * 1 := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ((π x).nonneg y)
          have := hy y
          have h0 := norm_nonneg ((c0 𝔤.E)⁻¹ • T x y (κ.ka + κ.ks))
          nlinarith
      _ = 1 := by simp [(π x).sum_eq_one]
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h2

/-- **The outcome of the appends for one geometry**: the appended coordinates `q`, and at every
anchor `R̄`, `P̄` with `LimitRel` and (4.7) for the law `π_x`. -/
theorem Geom.outcome (𝔤 : Geom X τ) {Y : Type v} [Fintype Y] (room : Finset τ)
    (hyp : 𝔤.Hyp room) (hC : CovFactor.{v}) (hS : PsdSqrt) (hH : HeatGram)
    (hF : FixedPointCont.{u}) (hRel : FiniteRel.{u}) (hT : FiniteTranslate.{u})
    (hTA : TestAlgebra.{v}) (k : ℝ)
    (hK : (10 ^ 6 * (dD 𝔤.E : ℝ) ^ 2 * (𝔤.tj / (𝔤.α * Real.sqrt 𝔤.h))) ^ 2 ≤ k⁻¹)
    (π : X → FinDist Y) (T : X → Y → ∀ s, VT 𝔤.n s)
    (hTb : ∀ x y s, 1 ≤ s → s ≤ 2 * dD 𝔤.E → ‖T x y s‖ ≤ bB 𝔤.E)
    (hTr : ∀ x s, Module.finrank ℝ (Submodule.span ℝ (Set.range fun y => T x y s)) ≤ 𝔤.r) :
    ∃ q : X → EuclideanSpace ℝ τ, (∀ i v, v ∉ room → q i v = 0) ∧
      (∀ i, ‖q i‖ ^ 2 ≤ karr 𝔤.E * 𝔤.α ^ 2) ∧
      ∀ x, ∃ (Rb : RbT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc) (Pb : PbT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc),
        LimitRel 𝔤.base 𝔤.h 𝔤.tj (𝔤.p + q) x Rb Pb ∧
        IndepRel 𝔤.base k Rb Pb (π x) (T x) := by
  obtain ⟨cv, hcv1, hcv⟩ := 𝔤.exists_cov hC hyp.1 π T hTb hTr
  obtain ⟨d, hd⟩ := 𝔤.exists_good hyp hS hH hF hRel hT cv hcv1
  obtain ⟨hq0, hqn, hx⟩ := 𝔤.limit_of_good hS hH hTA hyp.2.2.2.1 hd
  refine ⟨d.1, hq0, hqn, fun x => ?_⟩
  obtain ⟨Rb, Pb, hlim, htest⟩ := hx x
  refine ⟨Rb, Pb, hlim, ?_⟩
  intro a b s' l' ha hb has hbl g hg
  set κ₁ := AKey.mk' a s' g ha has hg with hκ₁
  set κ₂ := AKey.mk' b l' g hb hbl hg with hκ₂
  have h := htest κ₁ κ₂ (by simp [hκ₁, hκ₂])
  have hcov : ∀ (κ : AKey 𝔤.E) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
      (Λ : VT 𝔤.n (κ.ka + κ.ks) →L[ℝ] K),
      ∑ q, ‖Λ (col (colMap (NormedSpace.exp (-(κ.time •
        heatOp 𝔤.E (phiMap 𝔤.base Rb) (κ.ka + κ.ks)))) (cv x κ)) q)‖ ^ 2 =
        ∑ y, (π x).prob y * ‖Λ ((c0 𝔤.E)⁻¹ • heatZ 𝔤.E (phiMap 𝔤.base Rb) (T x y)
          (κ.ka + κ.ks) κ.time)‖ ^ 2 := by
    intro κ K _ _ Λ
    have h1 := hcv x κ K (Λ ∘L NormedSpace.exp (-(κ.time •
      heatOp 𝔤.E (phiMap 𝔤.base Rb) (κ.ka + κ.ks))))
    simp only [col_colMap, heatZ, map_smul]
    simp only [ContinuousLinearMap.comp_apply, map_smul] at h1
    exact h1
  have hTA2 := hTA.2 Y (π x) 𝔤.n a b s' l' 𝔤.r 𝔤.r _ _ _ (fU1 𝔤.base Pb a b)
    (fU2 𝔤.base Pb a b) (fLab 𝔤.base Rb a b)
    (fun y => (c0 𝔤.E)⁻¹ • heatZ 𝔤.E (phiMap 𝔤.base Rb) (T x y) (a + s') ((g : ℝ) / gridN 𝔤.E))
    (fun y => (c0 𝔤.E)⁻¹ • heatZ 𝔤.E (phiMap 𝔤.base Rb) (T x y) (b + l') ((g : ℝ) / gridN 𝔤.E))
    (colMap (NormedSpace.exp (-(κ₁.time • heatOp 𝔤.E (phiMap 𝔤.base Rb) (κ₁.ka + κ₁.ks))))
      (cv x κ₁))
    (colMap (NormedSpace.exp (-(κ₂.time • heatOp 𝔤.E (phiMap 𝔤.base Rb) (κ₂.ka + κ₂.ks))))
      (cv x κ₂)) (hcov κ₁) (hcov κ₂)
  rw [← hTA2]
  exact h.trans hK

end Append

/-- **`CycleValues` from its parts** (§4.4–§4.5, §4.7). The glue applies Brouwer's fixed-point
theorem at every `ρ_n = 1/(n+2)` (`Append.Geom.exists_fixedPoint`) and passes to the limit
`ρ ↓ 0` along a convergent subsequence (`Append.Geom.exists_good`); see `Append/Pins.lean` for
the ten parts. -/
theorem cycleValues_of_parts (hN : AppendNames) (hA : AnaNorm) (hR : AppendRegime)
    (hC : CovFactor.{v}) (hS : PsdSqrt) (hH : HeatGram) (hF : FixedPointCont.{u})
    (hRel : FiniteRel.{u}) (hT : FiniteTranslate.{u}) (hTA : TestAlgebra.{v}) :
    CycleValues.{u, v} := by
  refine (hN.and hR).mono fun cs r hcr => ?_
  obtain ⟨hNr, hE, hreg⟩ := hcr
  intro jp hjp hjm X Y _ _ F τ _ _ gr base old room C p wprev wcur hcyc π T hTb hTr
  obtain ⟨hh, ht, hk, hK⟩ := hreg jp hjp hjm
  obtain ⟨-, -, hgr, -, hbo, hro, hproom, hbc, hrc, -, -⟩ := hcyc
  obtain ⟨loc, hloc, nm, hnm⟩ := hNr jp hjp hjm τ gr base old room C hgr hbo hro hbc hrc
  have hdisj : Disjoint base room := Finset.disjoint_of_subset_left hbo hro.symm
  have hbl : ∀ e, e ≤ pemax (pE cs r) → base ⊆ loc e := by
    intro e he
    induction e with
    | zero => rw [hloc.1]
    | succ e ih => exact (ih (by omega)).trans (hloc.2.1 e (by omega))
  have hα : 0 < alpha (pk cs r) := Real.rpow_pos_of_pos hk _
  let 𝔤 : Geom X τ := ⟨gr, base, pE cs r, pG cs r (jp + 1), r, loc, nm, p, ph cs r,
    pt cs r (jp + 1), alpha (pk cs r)⟩
  have hyp : 𝔤.Hyp room := ⟨hE, hloc, hnm, hdisj, hproom, hh, ht, hα,
    fun e a he ha1 ha2 => hA (pE cs r) (pG cs r (jp + 1)) τ gr base (loc e) a hE (hbl e he)
      ha1 ha2⟩
  obtain ⟨q, hq0, hqn, hx⟩ := 𝔤.outcome room hyp hC hS hH hF hRel hT hTA (pk cs r) hK π T hTb
    hTr
  exact ⟨loc, q, hloc, hq0, hqn, hx⟩

end CommunicationComplexity.SubpolyRank.Construct
