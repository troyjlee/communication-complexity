import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Glue
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Sqrt
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Covariance
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.TestAlgebra
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Ridge

/-!
# The parameter regime, the analysis norm, and the assembly of the proved parts

* `appendRegime : AppendRegime` (§4.5, lines 792–793). With `√h = k T` and `t_j = T/R^j`,
  `t_j/(α √h) = 1/(R^j α k)` and `α² k = k^{3/4} ≥ 1` (`k ≥ 1` since `ln r ≥ 0`), so the bound
  reduces to `10¹² D⁴ ≤ R^{2j}`, true as `R = D^{10⁶}` and `D ≥ 20`. The paper's route through
  `k L¹⁰ ≤ k⁵` is not needed. `E ≥ 1` holds for `ln r ≥ 4/c_*⁴ + 3`, since then
  `ln J ≤ 2 √J` gives `J / ln J ≥ √J / 2 ≥ 1/c_*²` (`J = ln r`).
* `anaNorm_of_structuralMaps : StructuralMaps → AnaNorm`: `StructuralMaps` applied to
  `R̄ = I`, `P̄ = 0` and the local sets `base, S, S, …` gives `‖𝒜_a‖ = ‖Φ_a‖ ≤ 1`.
* `cycleValues_of_remaining`: `CycleValues` from the three parts not proved here
  (`AppendNames`, `FiniteTranslate`, and the shared pin `StructuralMaps`).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open Heat Heat.Initial CubeRootRank
open scoped InnerProductSpace

universe u v

/-! ### The parameter regime -/

theorem one_le_dD {E : ℕ} (hE : 1 ≤ E) : (20 : ℝ) ≤ dD E := by
  unfold dD
  push_cast
  have : (1 : ℝ) ≤ E := by exact_mod_cast hE
  linarith

theorem one_le_rR {E : ℕ} (hE : 1 ≤ E) : 1 ≤ rR E := by
  unfold rR
  exact one_le_pow₀ (by linarith [one_le_dD hE])

/-- `10¹² D⁴ ≤ R`. -/
theorem le_rR {E : ℕ} (hE : 1 ≤ E) : (10 ^ 6 * (dD E : ℝ) ^ 2) ^ 2 ≤ rR E := by
  have hD := one_le_dD hE
  have hD1 : (1 : ℝ) ≤ dD E := by linarith
  unfold rR
  have he : (10 ^ 6 : ℕ) = 4 + 10 + 999986 := by norm_num
  rw [he, pow_add, pow_add]
  have h10 : (20 : ℝ) ^ 10 ≤ (dD E : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hD 10
  have h1 : (1 : ℝ) ≤ (dD E : ℝ) ^ 999986 := one_le_pow₀ hD1
  have h4 : (0 : ℝ) ≤ (dD E : ℝ) ^ 4 := by positivity
  have hD10 : (0 : ℝ) ≤ (dD E : ℝ) ^ 10 := by positivity
  calc (10 ^ 6 * (dD E : ℝ) ^ 2) ^ 2 = 10 ^ 12 * (dD E : ℝ) ^ 4 := by ring
    _ ≤ (dD E : ℝ) ^ 10 * (dD E : ℝ) ^ 4 := by
        refine mul_le_mul_of_nonneg_right ?_ h4
        linarith [show (10 : ℝ) ^ 12 ≤ 20 ^ 10 by norm_num]
    _ = (dD E : ℝ) ^ 4 * (dD E : ℝ) ^ 10 * 1 := by ring
    _ ≤ (dD E : ℝ) ^ 4 * (dD E : ℝ) ^ 10 * (dD E : ℝ) ^ 999986 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg h4 hD10)

/-- `ln J ≤ 2 √J`. -/
theorem log_le_two_sqrt {J : ℝ} (hJ : 0 < J) : Real.log J ≤ 2 * Real.sqrt J := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hJ)
  rw [Real.log_sqrt hJ.le] at h
  linarith

/-- `E ≥ 1` for `ln r` large. -/
theorem one_le_pE {cs : ℝ} (hcs : 0 < cs) {r : ℕ}
    (hr : (2 / cs ^ 2) ^ 2 + 3 ≤ Real.log r) : 1 ≤ pE cs r := by
  unfold pE
  rw [Nat.one_le_floor_iff]
  set J := Real.log r with hJdef
  have hJ1 : 1 < J := by nlinarith [sq_nonneg (2 / cs ^ 2)]
  have hJ0 : 0 < J := by linarith
  have hlJ : 0 < Real.log J := Real.log_pos hJ1
  have hsJ : 0 < Real.sqrt J := Real.sqrt_pos.mpr hJ0
  have hc2 : 0 < cs ^ 2 := by positivity
  -- `√J ≥ 2 / cs²`
  have h1 : 2 / cs ^ 2 ≤ Real.sqrt J :=
    (Real.le_sqrt (by positivity) hJ0.le).mpr (by linarith)
  -- `J / ln J ≥ √J / 2`
  have h2 : Real.sqrt J / 2 ≤ J / Real.log J := by
    rw [div_le_div_iff₀ (by norm_num) hlJ]
    have h3 := log_le_two_sqrt hJ0
    have h4 : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJ0.le
    nlinarith
  have h3 : 1 / cs ^ 2 ≤ J / Real.log J := by
    have : 1 / cs ^ 2 = (2 / cs ^ 2) / 2 := by ring
    rw [this]
    linarith
  have h4 : 1 / cs ≤ Real.sqrt (J / Real.log J) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [div_pow, one_pow]
    exact h3
  calc (1 : ℝ) = cs * (1 / cs) := by field_simp
    _ ≤ cs * Real.sqrt (J / Real.log J) := mul_le_mul_of_nonneg_left h4 hcs.le

/-- `k > 1` above the threshold of `appendRegime` (where `E ≥ 1`, so the division is by a
positive number). -/
theorem one_lt_pk {cs : ℝ} {r : ℕ} (hcs : 0 < cs) (hr : (2 / cs ^ 2) ^ 2 + 3 ≤ Real.log r) :
    1 < pk cs r := by
  have he : (0 : ℝ) < pE cs r := by exact_mod_cast Nat.succ_le_iff.mp (one_le_pE hcs hr)
  rw [pk_eq, Real.one_lt_exp_iff]
  exact div_pos (by nlinarith [sq_nonneg (2 / cs ^ 2)]) he

/-- **`AppendRegime` holds.** -/
theorem appendRegime : AppendRegime := by
  refine ⟨1, one_pos, fun cs hcs _ => ?_⟩
  refine ⟨⌈Real.exp ((2 / cs ^ 2) ^ 2 + 3)⌉₊, fun r hr => ?_⟩
  have hr' : Real.exp ((2 / cs ^ 2) ^ 2 + 3) ≤ r := (Nat.ceil_le.mp hr)
  have hlog : (2 / cs ^ 2) ^ 2 + 3 ≤ Real.log r := by
    rw [← Real.log_exp ((2 / cs ^ 2) ^ 2 + 3)]
    exact Real.log_le_log (Real.exp_pos _) hr'
  have hE := one_le_pE hcs hlog
  refine ⟨hE, fun jp hjp _ => ?_⟩
  set E := pE cs r
  set k := pk cs r with hkdef
  have hk1 : 1 ≤ k := (one_lt_pk hcs hlog).le
  have hk0 : 0 < k := by linarith
  have hR1 := one_le_rR hE
  have hR0 : 0 < rR E := by linarith
  have hT : 0 < pT cs r := pow_pos hR0 _
  have hRj : 0 < rR E ^ (jp + 1) := pow_pos hR0 _
  have hh : 0 < ph cs r := by unfold ph; positivity
  have ht : 0 < pt cs r (jp + 1) := div_pos hT hRj
  refine ⟨hh, ht, hk0, ?_⟩
  have hα : 0 < alpha k := Real.rpow_pos_of_pos hk0 _
  have hsq : Real.sqrt (ph cs r) = k * pT cs r := by
    unfold ph
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have hα2 : 1 ≤ alpha k ^ 2 * k := by
    have : alpha k ^ 2 * k = k ^ (3 / 4 : ℝ) := by
      unfold alpha
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, ← Real.rpow_add_one hk0.ne']
      norm_num
    rw [this]
    exact Real.one_le_rpow hk1 (by norm_num)
  have hx : pt cs r (jp + 1) / (alpha k * Real.sqrt (ph cs r)) =
      1 / (rR E ^ (jp + 1) * alpha k * k) := by
    rw [hsq]
    unfold pt
    field_simp
    exact div_self hRj.ne'
  rw [hx, mul_one_div, div_pow, div_le_iff₀ (by positivity)]
  -- `A² ≤ R ≤ (R^{j})² ≤ k⁻¹ (R^{j} α k)²`
  have hRR : rR E ≤ (rR E ^ (jp + 1)) ^ 2 := by
    have h1 : rR E ≤ rR E ^ (jp + 1) := le_self_pow₀ hR1 (by omega)
    have h2 : rR E ^ (jp + 1) ≤ (rR E ^ (jp + 1)) ^ 2 :=
      le_self_pow₀ (one_le_pow₀ hR1) (by norm_num)
    linarith
  have hfin : (rR E ^ (jp + 1)) ^ 2 ≤ k⁻¹ * (rR E ^ (jp + 1) * alpha k * k) ^ 2 := by
    have : k⁻¹ * (rR E ^ (jp + 1) * alpha k * k) ^ 2 =
        (rR E ^ (jp + 1)) ^ 2 * (alpha k ^ 2 * k) := by
      field_simp
    rw [this]
    exact le_mul_of_one_le_right (by positivity) hα2
  exact (le_rR hE).trans (hRR.trans hfin)

/-! ### The analysis norm from `StructuralMaps` -/

/-- Zero-extension does not lower the norm. -/
theorem norm_le_norm_transfer {τ : Type} [Fintype τ] [DecidableEq τ] {gr : τ → ℕ}
    {S S' : Finset τ} {b : ℕ} (h : monSet gr S b ⊆ monSet gr S' b)
    (m : EuclideanSpace ℝ (Mon gr S b)) :
    ‖m‖ ≤ ‖(transfer m : EuclideanSpace ℝ (Mon gr S' b))‖ := by
  have hsq : ‖m‖ ^ 2 ≤ ‖(transfer m : EuclideanSpace ℝ (Mon gr S' b))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    let ι : Mon gr S b ↪ Mon gr S' b :=
      ⟨fun ν => ⟨ν.1, h ν.2⟩, fun ν ν' e => Subtype.ext (by
        simpa only [Subtype.mk.injEq] using e)⟩
    have he : ∑ ν, m ν ^ 2 = ∑ ν ∈ Finset.univ.map ι,
        (transfer m : EuclideanSpace ℝ (Mon gr S' b)) ν ^ 2 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have : (transfer m : EuclideanSpace ℝ (Mon gr S' b)) (ι ν) = m ν := by
        show (transfer m : EuclideanSpace ℝ (Mon gr S' b)) ⟨ν.1, h ν.2⟩ = m ν
        simp only [transfer, PiLp.toLp_apply, dite_eq_left ν.2]
      rw [this]
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- **`AnaNorm` from `StructuralMaps`**: take `R̄ = I`, `P̄ = 0` and the local sets
`base, S, S, …`; then `Φ_a = 𝒜_a` and `‖Φ_a‖ ≤ 1`. -/
theorem anaNorm_of_structuralMaps (hSM : StructuralMaps) : AnaNorm := by
  intro E G τ _ _ gr base S a hE hbS ha1 ha2
  let loc : ℕ → Finset τ := fun e => if e = 0 then base else S
  have hloc0 : loc 0 = base := by simp [loc]
  have hlocS : ∀ f, loc f ⊆ S := by
    intro f
    by_cases hf : f = 0
    · simp only [loc, hf, ite_true]; exact hbS
    · simp only [loc, hf, ite_false]; exact subset_rfl
  have hlocmono : ∀ e, e < pemax E → loc e ⊆ loc (e + 1) := by
    intro e _
    have : loc (e + 1) = S := by simp [loc]
    rw [this]
    exact hlocS e
  have hpeu : loc (peu E a) = S := by
    have : peu E a ≠ 0 := by unfold peu; omega
    simp [loc, this]
  let Rb : RbT gr E G loc := fun _ => 1
  let Pb : PbT gr E G loc := fun _ _ => 0
  have hR : ∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖Rb u‖ ≤ 1 := fun u _ _ =>
    ContinuousLinearMap.norm_id_le
  have hP : ∀ i f, 1 ≤ i → i ≤ 2 * dD E → f ≤ pemax E → ‖Pb i f‖ ≤ 1 ∧ ‖1 - Pb i f‖ ≤ 1 := by
    intro i f _ _ _
    refine ⟨by simp [Pb], ?_⟩
    show ‖(1 : EuclideanSpace ℝ (Mon gr (loc f) (pbu E G i)) →L[ℝ] _) - 0‖ ≤ 1
    rw [sub_zero]
    exact ContinuousLinearMap.norm_id_le
  have hD : ∀ i f, 1 ≤ i → i ≤ 2 * dD E → f < peu E i →
      ∀ m, ‖(1 - Pb i f) m‖ ≤ ‖Rb i (transfer m)‖ := by
    intro i f _ _ _ m
    show ‖((1 : EuclideanSpace ℝ (Mon gr (loc f) (pbu E G i)) →L[ℝ]
        EuclideanSpace ℝ (Mon gr (loc f) (pbu E G i))) -
        (0 : EuclideanSpace ℝ (Mon gr (loc f) (pbu E G i)) →L[ℝ]
        EuclideanSpace ℝ (Mon gr (loc f) (pbu E G i)))) m‖ ≤
      ‖(transfer m : EuclideanSpace ℝ (Mon gr (loc (peu E i)) (pbu E G i)))‖
    rw [sub_zero]
    refine norm_le_norm_transfer (monSet_mono gr ?_ _) m
    have : peu E i ≠ 0 := by unfold peu; omega
    simp only [loc, this, ite_false]
    exact hlocS f
  obtain ⟨hphi, -⟩ := hSM E G τ gr base loc Rb Pb hE hloc0 hlocmono hR hP hD
  have h1 := hphi a ha1 ha2
  have h2 : ‖anaM gr base (g0 E G) (loc (peu E a)) (pbu E G a) (mw a) a‖ ≤ 1 := by
    have he : phiMap base Rb a = anaM gr base (g0 E G) (loc (peu E a)) (pbu E G a) (mw a) a := by
      unfold phiMap
      rw [show Rb a = 1 from rfl, tensIdL_eq_colMap, colMap_one]
      exact ContinuousLinearMap.ext fun _ => rfl
    rw [← he]
    exact h1
  rw [hpeu] at h2
  exact h2

/-! ### Assembly -/

/-- **`CycleValues` from the parts not proved in this file**: the names (`AppendNames`), the
translation bound (`FiniteTranslate`), and the shared pin `StructuralMaps` (used only for
`‖𝒜_a‖ ≤ 1`). All other parts of `cycleValues_of_parts` are proved: `appendRegime` in this
file, and `covFactor`, `psdSqrt`, `heatGram`, `fixedPointCont`, `finiteRel` and `testAlgebra` in
the imported `Covariance.lean`, `Sqrt.lean`, `HeatGram.lean`, `Continuity.lean`, `Ridge.lean` and
`TestAlgebra.lean`. This is an
intermediate reduction: `AppendNames` is proved in `Names.lean`, `FiniteTranslate` in
`Translate.lean` and `StructuralMaps` in `Construct/Structural.lean`. -/
theorem cycleValues_of_remaining (hN : AppendNames) (hSM : StructuralMaps)
    (hT : FiniteTranslate.{u}) : CycleValues.{u, v} :=
  cycleValues_of_parts hN (anaNorm_of_structuralMaps hSM) appendRegime covFactor psdSqrt heatGram
    fixedPointCont finiteRel hT testAlgebra

end CommunicationComplexity.SubpolyRank.Construct.Append
