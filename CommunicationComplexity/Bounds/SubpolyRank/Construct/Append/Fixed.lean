import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Linear
import CommunicationComplexity.Analysis.Brouwer.FixedPoint

/-!
# The fixed point at `ρ > 0` (§4.4)

Proved glue for `cycleValues_of_parts`:

* `Geom.appQ_eq_zero`, `Geom.norm_sq_appQ_le`: the appended coordinates live on `room`, and each
  row has squared norm at most `karr E · α²` when every array has Frobenius norm at most one
  (line 687: each array adds at most `α²`);
* `Geom.heatOp_phiMap`: the generator of `Φ_u = (R̄_u ⊗ I)𝒜_u` is `heatOpG` of the Gram operators
  `𝒜_u^*(R̄_u² ⊗ I)𝒜_u` (`HeatGram` (a));
* `Geom.norm_exp_le`: `e^{-tA_s}` is a contraction for the generator of symmetric positive `Q_u`;
* `Geom.Ψ_mapsTo`: `Ψ` maps the closed unit ball of the unknowns into itself (F7, F8);
* `Geom.exists_fixedPoint`: **Brouwer's fixed-point theorem** gives a fixed point of `Ψ` at
  every `0 < ρ < 1` (lines 690–692).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open Heat Heat.Initial CubeRootRank
open scoped InnerProductSpace

/-- `(D + 1)² ≤ D 2^D` for `D ≥ 3`. -/
theorem sq_succ_le_mul_two_pow : ∀ D : ℕ, 3 ≤ D → (D + 1) ^ 2 ≤ D * 2 ^ D := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [h3]
    nlinarith

theorem card_AKey_le (E : ℕ) :
    Fintype.card (AKey E) ≤ (dD E + 1) * ((dD E + 1) * (gridN E + 1)) := by
  have h := Fintype.card_le_of_injective
    (fun κ : AKey E => (κ.1 : Fin (dD E + 1) × Fin (dD E + 1) × Fin (gridN E + 1)))
    Subtype.val_injective
  simpa [Fintype.card_prod] using h

/-- `e_max · #keys ≤ karr E` for `E ≥ 1`. -/
theorem pemax_mul_card_le (E : ℕ) (hE : 1 ≤ E) :
    (pemax E : ℝ) * Fintype.card (AKey E) ≤ karr E := by
  have hD : 3 ≤ dD E := by unfold dD; omega
  have h1 := sq_succ_le_mul_two_pow (dD E) hD
  have h2 : Fintype.card (AKey E) ≤ dD E * 2 ^ dD E * (gridN E + 1) := by
    refine (card_AKey_le E).trans ?_
    calc (dD E + 1) * ((dD E + 1) * (gridN E + 1)) = (dD E + 1) ^ 2 * (gridN E + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  have h3 : (Fintype.card (AKey E) : ℝ) ≤ dD E * 2 ^ dD E * (gridN E + 1) := by exact_mod_cast h2
  unfold karr
  have : (0 : ℝ) ≤ pemax E := Nat.cast_nonneg _
  nlinarith

variable {X : Type*} {τ : Type} [Fintype τ] [DecidableEq τ]

namespace Geom

variable (𝔤 : Geom X τ)

theorem appQ_apply (Yv : 𝔤.Arr) (i : X) (v : τ) :
    𝔤.appQ Yv i v = ∑ d : NIdx 𝔤.gr 𝔤.base 𝔤.E 𝔤.G 𝔤.r 𝔤.loc,
      if 𝔤.nm d = v then 𝔤.α * Yv i d.1 d.2.1 d.2.2 else 0 :=
  rfl

theorem appQ_eq_zero {room : Finset τ}
    (hnm : NameRel 𝔤.gr 𝔤.base room 𝔤.E 𝔤.G 𝔤.r 𝔤.loc 𝔤.nm) (Yv : 𝔤.Arr) (i : X) {v : τ}
    (hv : v ∉ room) : 𝔤.appQ Yv i v = 0 := by
  rw [appQ_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [ite_eq_right]
  intro h
  exact hv (h ▸ (hnm.2 d).1)

theorem norm_sq_appQ (hinj : Function.Injective 𝔤.nm) (Yv : 𝔤.Arr) (i : X) :
    ‖𝔤.appQ Yv i‖ ^ 2 = 𝔤.α ^ 2 * ∑ e, ∑ κ, ‖Yv i e κ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have key : ∀ v, (𝔤.appQ Yv i v) ^ 2 = ∑ d : NIdx 𝔤.gr 𝔤.base 𝔤.E 𝔤.G 𝔤.r 𝔤.loc,
      if 𝔤.nm d = v then (𝔤.α * Yv i d.1 d.2.1 d.2.2) ^ 2 else 0 := by
    intro v
    rw [appQ_apply]
    by_cases h : ∃ d, 𝔤.nm d = v
    · obtain ⟨d₀, hd₀⟩ := h
      have hs : ∀ (f : NIdx 𝔤.gr 𝔤.base 𝔤.E 𝔤.G 𝔤.r 𝔤.loc → ℝ),
          (∑ d, if 𝔤.nm d = v then f d else 0) = f d₀ := by
        intro f
        rw [Finset.sum_eq_single d₀]
        · rw [ite_eq_left hd₀]
        · intro d _ hd
          rw [ite_eq_right]
          intro h'
          exact hd (hinj (h'.trans hd₀.symm))
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hs (fun d => 𝔤.α * Yv i d.1 d.2.1 d.2.2),
        hs (fun d => (𝔤.α * Yv i d.1 d.2.1 d.2.2) ^ 2)]
    · push Not at h
      simp [h]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_pow]
  rw [← Finset.mul_sum, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]

theorem norm_sq_appQ_le (hE : 1 ≤ 𝔤.E) (hinj : Function.Injective 𝔤.nm) (Yv : 𝔤.Arr)
    (hY : ∀ i e κ, ‖Yv i e κ‖ ≤ 1) (i : X) :
    ‖𝔤.appQ Yv i‖ ^ 2 ≤ karr 𝔤.E * 𝔤.α ^ 2 := by
  rw [norm_sq_appQ 𝔤 hinj]
  have h1 : ∑ e : Fin (pemax 𝔤.E), ∑ κ : AKey 𝔤.E, ‖Yv i e κ‖ ^ 2 ≤
      (pemax 𝔤.E : ℝ) * Fintype.card (AKey 𝔤.E) := by
    calc _ ≤ ∑ _e : Fin (pemax 𝔤.E), ∑ _κ : AKey 𝔤.E, (1 : ℝ) := by
          refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun κ _ => ?_
          have := hY i e κ
          have h0 := norm_nonneg (Yv i e κ)
          nlinarith
      _ = _ := by simp
  have h2 := pemax_mul_card_le 𝔤.E hE
  have h3 : 0 ≤ 𝔤.α ^ 2 := sq_nonneg _
  nlinarith

/-- The Gram operators of `Φ_u = (R̄_u ⊗ I)𝒜_u` are `𝒜_u^*(Q_u ⊗ I)𝒜_u` when `R̄_u` is symmetric
with `R̄_u² = Q_u` for `1 ≤ u ≤ 2D` and `R̄_u = 0` otherwise. -/
theorem gram_phiMap
    (Qd : ∀ i : Fin (2 * dD 𝔤.E + 1), EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i) →L[ℝ]
      EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i))
    (Rb : RbT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc)
    (hR : ∀ u (h : 1 ≤ u ∧ u < 2 * dD 𝔤.E + 1),
      ContinuousLinearMap.adjoint (Rb u) = Rb u ∧ Rb u ∘L Rb u = Qd ⟨u, h.2⟩)
    (h0 : ∀ u, ¬ (1 ≤ u ∧ u < 2 * dD 𝔤.E + 1) → Rb u = 0) :
    (fun u => ContinuousLinearMap.adjoint (phiMap 𝔤.base Rb u) ∘L phiMap 𝔤.base Rb u) =
      𝔤.gramOf Qd := by
  funext u
  unfold gramOf phiMap
  split_ifs with h
  · obtain ⟨hsa, hsq⟩ := hR u h
    rw [ContinuousLinearMap.adjoint_comp, tensIdL_eq_colMap, colMap_adjoint, hsa,
      tensIdL_eq_colMap]
    have : colMap (Rb u) ∘L colMap (Rb u) =
        (colMap (Qd ⟨u, h.2⟩) : EuclideanSpace ℝ
          (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc u × (Fin u → Option (Fin 𝔤.n))) →L[ℝ] _) := by
      rw [← colMap_comp, hsq]
    calc ContinuousLinearMap.adjoint (𝔤.ana (𝔤.loc (peu 𝔤.E u)) u) ∘L colMap (Rb u) ∘L
          colMap (Rb u) ∘L 𝔤.ana (𝔤.loc (peu 𝔤.E u)) u
        = ContinuousLinearMap.adjoint (𝔤.ana (𝔤.loc (peu 𝔤.E u)) u) ∘L
          (colMap (Rb u) ∘L colMap (Rb u)) ∘L 𝔤.ana (𝔤.loc (peu 𝔤.E u)) u := rfl
      _ = _ := by rw [this]
  · rw [h0 u h, tensIdL_eq_colMap, colMap_zero]
    simp

/-- **`A_s` from the Gram operators**: with `R̄` as in `gram_phiMap`,
`heatOp E (phiMap base R̄) s = heatOpG E (gramOf Q) s`. -/
theorem heatOp_phiMap (hH : HeatGram)
    (Qd : ∀ i : Fin (2 * dD 𝔤.E + 1), EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i) →L[ℝ]
      EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i))
    (Rb : RbT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc)
    (hR : ∀ u (h : 1 ≤ u ∧ u < 2 * dD 𝔤.E + 1),
      ContinuousLinearMap.adjoint (Rb u) = Rb u ∧ Rb u ∘L Rb u = Qd ⟨u, h.2⟩)
    (h0 : ∀ u, ¬ (1 ≤ u ∧ u < 2 * dD 𝔤.E + 1) → Rb u = 0) (s : ℕ) :
    heatOp 𝔤.E (phiMap 𝔤.base Rb) s = heatOpG 𝔤.E (𝔤.gramOf Qd) s := by
  rw [hH.1, gram_phiMap 𝔤 Qd Rb hR h0]

/-- Symmetric square roots of symmetric positive `Q_i` (`1 ≤ i ≤ 2D`), and `0` otherwise. -/
theorem exists_sqrt_family (hS : PsdSqrt)
    (Qd : ∀ i : Fin (2 * dD 𝔤.E + 1), EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i) →L[ℝ]
      EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i))
    (hQ : ∀ i : Fin (2 * dD 𝔤.E + 1), 1 ≤ (i : ℕ) →
      (∀ m m', ⟪Qd i m, m'⟫_ℝ = ⟪m, Qd i m'⟫_ℝ) ∧ ∀ m, 0 ≤ ⟪Qd i m, m⟫_ℝ) :
    ∃ Rb : RbT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc,
      (∀ u (h : 1 ≤ u ∧ u < 2 * dD 𝔤.E + 1),
        (∀ v w, ⟪Rb u v, w⟫_ℝ = ⟪v, Rb u w⟫_ℝ) ∧ (∀ v, 0 ≤ ⟪Rb u v, v⟫_ℝ) ∧
        Rb u ∘L Rb u = Qd ⟨u, h.2⟩) ∧
      (∀ u, ¬ (1 ≤ u ∧ u < 2 * dD 𝔤.E + 1) → Rb u = 0) := by
  have hex : ∀ i : Fin (2 * dD 𝔤.E + 1), ∃ R : EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i) →L[ℝ]
      EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i), 1 ≤ (i : ℕ) →
      (∀ v w, ⟪R v, w⟫_ℝ = ⟪v, R w⟫_ℝ) ∧ (∀ v, 0 ≤ ⟪R v, v⟫_ℝ) ∧ R ∘L R = Qd i := by
    intro i
    by_cases hi : 1 ≤ (i : ℕ)
    · obtain ⟨R, h1, h2, h3⟩ := hS _ (Qd i) (hQ i hi).1 (hQ i hi).2
      exact ⟨R, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose R hR using hex
  refine ⟨fun u => if h : 1 ≤ u ∧ u < 2 * dD 𝔤.E + 1 then R ⟨u, h.2⟩ else 0, ?_, ?_⟩
  · intro u h
    simp only [dite_eq_left h]
    exact hR ⟨u, h.2⟩ h.1
  · intro u h
    simp only [dite_eq_right h]

theorem adjoint_eq_of_symm {ι : Type} [Fintype ι]
    {R : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (h : ∀ v w, ⟪R v, w⟫_ℝ = ⟪v, R w⟫_ℝ) : ContinuousLinearMap.adjoint R = R :=
  ((ContinuousLinearMap.eq_adjoint_iff R R).mpr h).symm

/-- **`e^{-tA_s}` is a contraction** for the generator of symmetric positive `Q_u` (F7). -/
theorem norm_exp_le (hS : PsdSqrt) (hH : HeatGram)
    (Qd : ∀ i : Fin (2 * dD 𝔤.E + 1), EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i) →L[ℝ]
      EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i))
    (hQ : ∀ i : Fin (2 * dD 𝔤.E + 1), 1 ≤ (i : ℕ) →
      (∀ m m', ⟪Qd i m, m'⟫_ℝ = ⟪m, Qd i m'⟫_ℝ) ∧ ∀ m, 0 ≤ ⟪Qd i m, m⟫_ℝ)
    (s : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖NormedSpace.exp (-(t • heatOpG 𝔤.E (𝔤.gramOf Qd) s))‖ ≤ 1 := by
  obtain ⟨Rb, hR, h0⟩ := 𝔤.exists_sqrt_family hS Qd hQ
  rw [← 𝔤.heatOp_phiMap hH Qd Rb (fun u h => ⟨adjoint_eq_of_symm (hR u h).1, (hR u h).2.2⟩) h0]
  refine hH.2.2 _ _ (fun v w => heatOp_symm _ _ v w) (fun v => ?_) t ht
  rw [heatOp_symm]
  exact heatOp_nonneg _ _ v

variable {𝔤}

/-- **`Ψ` maps the closed unit ball into itself** (F7, F8). -/
theorem Ψ_mapsTo [Fintype X] {room : Finset τ} (hyp : 𝔤.Hyp room) (hS : PsdSqrt) (hH : HeatGram)
    {ρ : ℝ}
    (hP : ∀ (u : 𝔤.USp) (x : X) i f, 1 ≤ i → i ≤ 2 * dD 𝔤.E → f ≤ pemax 𝔤.E →
      ‖𝔤.Pr ρ u x i f‖ ≤ 1)
    (hQ : ∀ (u : 𝔤.USp) (x : X) i, 1 ≤ i → i ≤ 2 * dD 𝔤.E →
      (∀ m m', ⟪𝔤.Qr ρ u x i m, m'⟫_ℝ = ⟪m, 𝔤.Qr ρ u x i m'⟫_ℝ) ∧
        ∀ m, 0 ≤ ⟪𝔤.Qr ρ u x i m, m⟫_ℝ)
    (cv : 𝔤.GSp) (hcv : ∀ x κ, ‖cv x κ‖ ≤ 1) :
    Set.MapsTo (𝔤.Ψ cv ρ) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  intro u hu
  rw [mem_closedBall_zero_iff] at hu ⊢
  have hu2 : ∀ x κ, ‖u.1 x κ‖ ≤ 1 := fun x κ =>
    ((norm_le_pi_norm (u.1 x) κ).trans (norm_le_pi_norm u.1 x)).trans
      ((norm_fst_le u).trans hu)
  refine (Prod.norm_def _).le.trans (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun κ => ?_
    refine (norm_colMap_le _ _).trans ?_
    have hexp := 𝔤.norm_exp_le hS hH (fun i => 𝔤.Qr ρ u x i)
      (fun i hi => hQ u x i hi (by omega)) (κ.ka + κ.ks) κ.time
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    calc _ ≤ (1 : ℝ) * 1 := by
          exact mul_le_mul hexp (hcv x κ) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun e =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun κ => ?_
    refine (norm_colMap_le _ _).trans ?_
    have hF : ‖tensIdL (𝔤.Pr ρ u x κ.ka e) ∘L 𝔤.ana (𝔤.loc e) κ.ka‖ ≤ 1 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [tensIdL_eq_colMap]
      have h1 := (opNorm_colMap_le (γ := Fin κ.ka → Option (Fin 𝔤.n))
        (𝔤.Pr ρ u x κ.ka e)).trans
        (hP u x κ.ka e κ.one_le_ka (by have := κ.ka_add_ks_le; omega) e.2.le)
      have h2 := hyp.2.2.2.2.2.2.2.2 e κ.ka (Nat.le_of_lt e.2) κ.one_le_ka (by have := κ.ka_add_ks_le; omega)
      calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul ((opNorm_onFirst_le _).trans hF) (hu2 x κ) (norm_nonneg _)
          zero_le_one
      _ = 1 := one_mul 1

/-- **Brouwer's fixed-point theorem** at fixed `ρ` (lines 690–692): `Ψ` has a fixed point in
the closed unit ball. -/
theorem exists_fixedPoint [Fintype X] {room : Finset τ} (hyp : 𝔤.Hyp room) (hS : PsdSqrt) (hH : HeatGram)
    {ρ : ℝ} (hc : ∀ cv : 𝔤.GSp, Continuous (𝔤.Ψ cv ρ))
    (hP : ∀ (u : 𝔤.USp) (x : X) i f, 1 ≤ i → i ≤ 2 * dD 𝔤.E → f ≤ pemax 𝔤.E →
      ‖𝔤.Pr ρ u x i f‖ ≤ 1)
    (hQ : ∀ (u : 𝔤.USp) (x : X) i, 1 ≤ i → i ≤ 2 * dD 𝔤.E →
      (∀ m m', ⟪𝔤.Qr ρ u x i m, m'⟫_ℝ = ⟪m, 𝔤.Qr ρ u x i m'⟫_ℝ) ∧
        ∀ m, 0 ≤ ⟪𝔤.Qr ρ u x i m, m⟫_ℝ)
    (cv : 𝔤.GSp) (hcv : ∀ x κ, ‖cv x κ‖ ≤ 1) :
    ∃ u ∈ Metric.closedBall (0 : 𝔤.USp) 1, 𝔤.Ψ cv ρ u = u :=
  Brouwer.exists_fixedPoint_closedBall_of_normedSpace 0 zero_le_one (𝔤.Ψ cv ρ)
    (hc cv).continuousOn (Ψ_mapsTo hyp hS hH hP hQ cv hcv)

end Geom

end CommunicationComplexity.SubpolyRank.Construct.Append
