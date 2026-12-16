import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Translate.Test

/-!
# The translation argument (§4.5): the data of the appends

The facts about `Geom` that turn the test of `FiniteTranslate` into the stage-free estimate
`core_bound` (`Core.lean`), and the assembly `translate_bound`.

* `Yv ρ u i κ f A = P_{a,f}(y_f) m_{i,A}`: the column `A = ((ω, ρ'), p)` of the array at the local index `f`
  (appended in round `f + 1`)
  and key `κ` at the row `i`, with `m_{i,A}` (`mvec`) the column `ω` of `𝒜_a` applied to the slice
  `ρ'` of the column `p` of the proposal `G_{i,κ}`. At a fixed point of `Ψ` these are the arrays
  (`fixed_entry`, (4.6)), and at the anchor they are the columns of `U₁`, `U₂` (`onFirst_fU1`,
  `onFirst_fU2`).
* `stageZ_nm`: on the name of an appended entry, the scaled difference of row `k` from the anchor
  is `(√h/t_j) α (Y_k - Y_x)` (lines 680–684 and 754–756: the appended coordinates are `α Y`; F20).
* `name_mem_monSet`: a new variable times an old monomial `e_v + (μ - ν)` is a moment of order `b`
  at the next index: its grade is at most `b_u + D g₀ ≤ b_b` (F21).
* `sqrt_bounds`: the residual `R = (I - P(y²))^{1/2}` is a contraction with `‖R L v‖ ≤ y ‖v‖`
  (F16).
* `norm_cf_sq_le`: `‖(L^*L + y)^{-1} L^* m‖² ≤ ‖m‖²/(4y)` (F15).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append.Translate

open Finset Heat Heat.Initial CubeRootRank
open scoped InnerProductSpace

/-! ### Ridge coefficients and residuals -/

/-- **The size of the ridge coefficients** (F15): `‖(L^*L + y)^{-1} L^* m‖² ≤ ‖m‖²/(4y)`. -/
theorem norm_cf_sq_le {α β : Type*} [Fintype α] [Fintype β]
    (L : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) {y : ℝ} (hy : 0 < y)
    (m : EuclideanSpace ℝ β) : ‖Ridge.cf L y m‖ ^ 2 ≤ ‖m‖ ^ 2 / (4 * y) := by
  have hk := Ridge.key L hy m (Ridge.cf L y m)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hk
  have h1 := real_inner_le_norm m (L (Ridge.cf L y m))
  have h2 : ‖m‖ * ‖L (Ridge.cf L y m)‖ ≤ ‖L (Ridge.cf L y m)‖ ^ 2 + ‖m‖ ^ 2 / 4 := by
    nlinarith [sq_nonneg (‖L (Ridge.cf L y m)‖ - ‖m‖ / 2)]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **The residual** (F16): `I - P(y²)` has a symmetric square root `R`, a contraction with
`‖R L v‖ ≤ y ‖v‖`. -/
theorem sqrt_bounds {α : Type*} {β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (L : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) {y : ℝ} (hy : 0 < y) :
    ∃ R : EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ β, (∀ v w, ⟪R v, w⟫_ℝ = ⟪v, R w⟫_ℝ) ∧
      R ∘L R = 1 - ridgeP L (y ^ 2) ∧ (∀ w, ‖R w‖ ≤ ‖w‖) ∧ ∀ v, ‖R (L v)‖ ≤ y * ‖v‖ := by
  have hs : 0 < y ^ 2 := by positivity
  obtain ⟨R, hsym, -, hRR⟩ := psdSqrt β (1 - ridgeP L (y ^ 2)) (Ridge.one_sub_symm L hs)
    (fun v => by rw [Ridge.inner_one_sub_eq L hs]; positivity)
  have hnorm : ∀ w, ‖R w‖ ^ 2 = ⟪(1 - ridgeP L (y ^ 2)) w, w⟫_ℝ := fun w => by
    rw [norm_sq_eq_inner_sq hsym, ← ContinuousLinearMap.comp_apply, hRR]
  refine ⟨R, hsym, hRR, fun w => ?_, fun v => ?_⟩
  · have h := (hnorm w).trans_le (Ridge.inner_one_sub_le_norm L hs w)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  · have h := (hnorm (L v)).trans_le (Ridge.inner_one_sub_le L hs (L v) v)
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- The columns of `F` on the slices of the columns of `W`: `∑_{ω, ρ, p} ‖(F W_{·ρ,p})_ω‖² ≤ ‖W‖²`
for a contraction `F`. -/
theorem sum_norm_col_slice_le {n a s' r : ℕ} {μ : Type} [Fintype μ]
    (F : VT n a →L[ℝ] Cod n μ a) (hF : ‖F‖ ≤ 1)
    (W : EuclideanSpace ℝ ((Fin (a + s') → Fin n) × Fin r)) :
    ∑ A : ((Fin a → Option (Fin n)) × (Fin s' → Fin n)) × Fin r,
      ‖col (F (slice (col W A.2) A.1.2)) A.1.1‖ ^ 2 ≤ ‖W‖ ^ 2 := by
  calc ∑ A : ((Fin a → Option (Fin n)) × (Fin s' → Fin n)) × Fin r,
        ‖col (F (slice (col W A.2) A.1.2)) A.1.1‖ ^ 2
      = ∑ p, ∑ ρ : Fin s' → Fin n, ‖F (slice (col W p) ρ)‖ ^ 2 := by
        rw [Fintype.sum_prod_type_right]
        refine sum_congr rfl fun p _ => ?_
        rw [Fintype.sum_prod_type_right]
        refine sum_congr rfl fun ρ _ => ?_
        rw [norm_sq_eq_sum_col (F (slice (col W p) ρ))]
    _ ≤ ∑ p, ∑ ρ : Fin s' → Fin n, ‖slice (col W p) ρ‖ ^ 2 := by
        refine sum_le_sum fun p _ => sum_le_sum fun ρ _ => ?_
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        calc ‖F (slice (col W p) ρ)‖ ≤ ‖F‖ * ‖slice (col W p) ρ‖ := F.le_opNorm _
          _ ≤ 1 * ‖slice (col W p) ρ‖ := by gcongr
          _ = _ := one_mul _
    _ = ‖W‖ ^ 2 := by
        rw [norm_sq_eq_sum_col W]
        exact sum_congr rfl fun p _ => (norm_sq_eq_sum_slice _).symm

/-! ### Parameters -/

theorem mw_pos {a : ℕ} (ha : 1 ≤ a) : 0 < mw a := by
  have : (1 : ℝ) ≤ a := by exact_mod_cast ha
  unfold mw
  positivity

/-- `β_a^{-1} = 10⁶ a²`, for orders `a ≥ 1` (the domain of the moment weight). -/
theorem inv_mw {a : ℕ} (_ha : 1 ≤ a) : (mw a)⁻¹ = 10 ^ 6 * (a : ℝ) ^ 2 := by
  unfold mw; rw [inv_inv]

/-- `β_u (β_a^{-1} + β_b^{-1}) = (a² + b²)/(a + b)² ≤ 1`. -/
theorem mw_add_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    mw (a + b) * ((mw a)⁻¹ + (mw b)⁻¹) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rw [inv_mw ha, inv_mw hb, mw]
  push_cast
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem pbu_le_pbu {E G a b : ℕ} (h : a ≤ b) : pbu E G b ≤ pbu E G a := by
  unfold pbu
  apply Nat.sub_le_sub_left
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

/-- `b_{a+b} + D g₀ ≤ b_b` when `a ≥ 1` and `b_{a+b} ≥ 1` (lines 758–759: the grade room). -/
theorem pbu_add_le {E G a b : ℕ} (ha : 1 ≤ a) (h1 : 1 ≤ pbu E G (a + b)) :
    pbu E G (a + b) + dD E * g0 E G ≤ pbu E G b := by
  unfold pbu at *
  have e1 : 2 * dD E * (a + b) * g0 E G = 2 * dD E * a * g0 E G + 2 * dD E * b * g0 E G := by
    ring
  have e2 : dD E * g0 E G ≤ 2 * dD E * a * g0 E G := by
    calc dD E * g0 E G = 1 * dD E * g0 E G := by ring
      _ ≤ 2 * a * dD E * g0 E G := by gcongr; omega
      _ = 2 * dD E * a * g0 E G := by ring
  rw [e1] at h1 ⊢
  generalize 2 * dD E * a * g0 E G = P at *
  generalize 2 * dD E * b * g0 E G = Q at *
  generalize dD E * g0 E G = T at *
  omega

theorem yρ_pos (E : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (e : ℕ) : 0 < yρ E ρ e := pow_pos hρ _

theorem yρ_le_one (E : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (e : ℕ) : yρ E ρ e ≤ 1 :=
  pow_le_one₀ hρ0.le hρ1.le

/-- `y_e = y_{e+1}⁴` (lines 624 and 767). -/
theorem yρ_eq_pow (E : ℕ) (ρ : ℝ) {e : ℕ} (he : e + 1 ≤ pemax E) :
    yρ E ρ e = yρ E ρ (e + 1) ^ 4 := by
  unfold yρ
  have : pemax E - e = (pemax E - (e + 1)) + 1 := by omega
  rw [this, pow_succ, pow_mul]

/-! ### The arrays -/

section Geom

variable {X : Type*} [Fintype X] {τ : Type} [Fintype τ] [DecidableEq τ] (𝔤 : Geom X τ)

/-- The external index of an array of key `κ`: external factors, unused slots, column. -/
abbrev Ext (κ : AKey 𝔤.E) : Type :=
  ((Fin κ.ka → Option (Fin 𝔤.n)) × (Fin κ.ks → Fin 𝔤.n)) × Fin 𝔤.r

/-- The moment column `m_{i,A}`: the column `ω` of `𝒜_a` at index `f` applied to the slice `ρ'` of
the column `p` of the proposal `G_{i,κ}`, `A = ((ω, ρ'), p)`. -/
noncomputable def mvec (u : 𝔤.USp) (i : X) (κ : AKey 𝔤.E) (f : ℕ) (A : Ext 𝔤 κ) :
    EuclideanSpace ℝ (Mon 𝔤.gr (𝔤.loc f) (pbu 𝔤.E 𝔤.G κ.ka)) :=
  col (𝔤.ana (𝔤.loc f) κ.ka (slice (col (u.1 i κ) A.2) A.1.2)) A.1.1

/-- The array column `Y_{i,A} = P_{a,f}(y_f) m_{i,A}` ((4.6)). -/
noncomputable def Yv (ρ : ℝ) (u : 𝔤.USp) (i : X) (κ : AKey 𝔤.E) (f : ℕ) (A : Ext 𝔤 κ) :
    EuclideanSpace ℝ (Mon 𝔤.gr (𝔤.loc f) (pbu 𝔤.E 𝔤.G κ.ka)) :=
  𝔤.Pr ρ u i κ.ka f (mvec 𝔤 u i κ f A)

/-- At a fixed point of `Ψ`, the arrays are `P_{a,f}(y_f) 𝒜_a G` ((4.6)). -/
theorem fixed_entry (cv : 𝔤.GSp) (ρ : ℝ) (u : 𝔤.USp) (hfix : u.2 = (𝔤.Ψ cv ρ u).2) (i : X)
    (f : Fin (pemax 𝔤.E)) (κ : AKey 𝔤.E) (A : Ext 𝔤 κ)
    (ν : Mon 𝔤.gr (𝔤.loc f) (pbu 𝔤.E 𝔤.G κ.ka)) :
    u.2 i f κ (((ν, A.1.1), A.1.2), A.2) = Yv 𝔤 ρ u i κ f A ν := by
  have h := congrArg (fun U : 𝔤.Arr => U i f κ (((ν, A.1.1), A.1.2), A.2)) hfix
  simp only at h
  rw [h]
  show colMap _ _ _ = _
  rw [colMap_apply, onFirst_apply, ContinuousLinearMap.comp_apply, tensIdL_eq_colMap,
    colMap_apply]
  rfl

/-- The columns of `U₁` on the proposal at the anchor are the arrays at the local index `e_{a+b}`,
appended in round `e_{a+b} + 1`. -/
theorem onFirst_fU1 (ρ : ℝ) (u : 𝔤.USp) (x : X) (κ₁ : AKey 𝔤.E) (b : ℕ) (A : Ext 𝔤 κ₁)
    (ν : Mon 𝔤.gr (𝔤.loc (peu 𝔤.E (κ₁.ka + b))) (pbu 𝔤.E 𝔤.G κ₁.ka)) :
    onFirst (fU1 𝔤.base (𝔤.Pr ρ u x) κ₁.ka b) (col (u.1 x κ₁) A.2) ((ν, A.1.1), A.1.2) =
      Yv 𝔤 ρ u x κ₁ (peu 𝔤.E (κ₁.ka + b)) A ν := by
  rw [onFirst_apply, fU1, ContinuousLinearMap.comp_apply, tensIdL_eq_colMap, colMap_apply]
  rfl

/-- The columns of `U₂` on the proposal at the anchor are the arrays at the local index
`e_{a+b} + 1`, appended in round `e_{a+b} + 2`. -/
theorem onFirst_fU2 (ρ : ℝ) (u : 𝔤.USp) (x : X) (a : ℕ) (κ₂ : AKey 𝔤.E) (B : Ext 𝔤 κ₂)
    (ν : Mon 𝔤.gr (𝔤.loc (peu 𝔤.E (a + κ₂.ka) + 1)) (pbu 𝔤.E 𝔤.G κ₂.ka)) :
    onFirst (fU2 𝔤.base (𝔤.Pr ρ u x) a κ₂.ka) (col (u.1 x κ₂) B.2) ((ν, B.1.1), B.1.2) =
      Yv 𝔤 ρ u x κ₂ (peu 𝔤.E (a + κ₂.ka) + 1) B ν := by
  rw [onFirst_apply, fU2, ContinuousLinearMap.comp_apply, tensIdL_eq_colMap, colMap_apply]
  rfl

omit [Fintype X] in
/-- `∑_A ‖m_{i,A}‖² ≤ ‖G_{i,κ}‖²` for `𝒜_a` a contraction. -/
theorem sum_norm_mvec_le (u : 𝔤.USp) (i : X) (κ : AKey 𝔤.E) (f : ℕ)
    (hana : ‖𝔤.ana (𝔤.loc f) κ.ka‖ ≤ 1) :
    ∑ A : Ext 𝔤 κ, ‖mvec 𝔤 u i κ f A‖ ^ 2 ≤ ‖u.1 i κ‖ ^ 2 :=
  sum_norm_col_slice_le _ hana _

/-! ### The points -/

omit [Fintype τ] [DecidableEq τ] in
theorem stageZ_sub {X' : Type*} (h t : ℝ) (p : X' → EuclideanSpace ℝ τ) (x i j : X') :
    stageZ h t p x j - stageZ h t p x i = stageZ h t p i j := by
  unfold stageZ
  rw [← smul_sub]
  congr 1
  abel

omit [Fintype τ] [DecidableEq τ] in
theorem stageZ_self {X' : Type*} (h t : ℝ) (p : X' → EuclideanSpace ℝ τ) (x : X') :
    stageZ h t p x x = 0 := by
  unfold stageZ
  rw [sub_self, smul_zero]

omit [Fintype X] in
/-- **The appended coordinates** (lines 680–684 and 754–756; F20): on the name of an appended entry `d`, the scaled
difference of the row `k` from the anchor `x` is `(√h/t_j) α (Y_{k,d} - Y_{x,d})`. -/
theorem stageZ_nm {room : Finset τ} (hnm : NameRel 𝔤.gr 𝔤.base room 𝔤.E 𝔤.G 𝔤.r 𝔤.loc 𝔤.nm)
    (hroom : ∀ i, ∀ v ∈ room, 𝔤.p i v = 0) (u : 𝔤.USp) (x k : X) (f : Fin (pemax 𝔤.E))
    (κ : AKey 𝔤.E) (q : 𝔤.AI f κ) :
    stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x k (𝔤.nm ⟨f, κ, q⟩) =
      Real.sqrt 𝔤.h / 𝔤.tj * 𝔤.α * (u.2 k f κ q - u.2 x f κ q) := by
  have happ : ∀ i, 𝔤.appQ u.2 i (𝔤.nm ⟨f, κ, q⟩) = 𝔤.α * u.2 i f κ q := by
    intro i
    rw [Geom.appQ_apply, sum_eq_single ⟨f, κ, q⟩]
    · rw [ite_eq_left rfl]
    · intro d _ hd
      rw [ite_eq_right]
      intro h
      exact absurd (hnm.1 h) hd
    · intro h; exact absurd (mem_univ _) h
  have hv := (hnm.2 ⟨f, κ, q⟩).1
  unfold stageZ Geom.pts
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, happ,
    hroom _ _ hv]
  ring

/-! ### The names -/

omit [Fintype X] in
/-- The external grades of an entry: at most `(a + s') g₀ ≤ D g₀`. -/
theorem grade_ext_le (κ : AKey 𝔤.E) (ω : Fin κ.ka → Option (Fin 𝔤.n))
    (ρ' : Fin κ.ks → Fin 𝔤.n) :
    ∑ k, mgrade 𝔤.gr (omon 𝔤.gr 𝔤.base (g0 𝔤.E 𝔤.G) (ω k)) +
        ∑ j, mgrade 𝔤.gr (bmon 𝔤.gr 𝔤.base (g0 𝔤.E 𝔤.G) (ρ' j)) ≤
      dD 𝔤.E * g0 𝔤.E 𝔤.G := by
  have h1 : ∑ k, mgrade 𝔤.gr (omon 𝔤.gr 𝔤.base (g0 𝔤.E 𝔤.G) (ω k)) ≤ κ.ka * g0 𝔤.E 𝔤.G := by
    calc _ ≤ ∑ _k : Fin κ.ka, g0 𝔤.E 𝔤.G :=
          sum_le_sum fun k _ => Second.mgrade_omon_le _ _ _ _
      _ = _ := by simp
  have h2 : ∑ j, mgrade 𝔤.gr (bmon 𝔤.gr 𝔤.base (g0 𝔤.E 𝔤.G) (ρ' j)) ≤ κ.ks * g0 𝔤.E 𝔤.G := by
    calc _ ≤ ∑ _j : Fin κ.ks, g0 𝔤.E 𝔤.G :=
          sum_le_sum fun j _ => Second.mgrade_omon_le _ _ _ (some (ρ' j))
      _ = _ := by simp
  have h3 := κ.ka_add_ks_le
  calc _ ≤ κ.ka * g0 𝔤.E 𝔤.G + κ.ks * g0 𝔤.E 𝔤.G := add_le_add h1 h2
    _ = (κ.ka + κ.ks) * g0 𝔤.E 𝔤.G := by ring
    _ ≤ dD 𝔤.E * g0 𝔤.E 𝔤.G := Nat.mul_le_mul_right _ h3

omit [Fintype X] in
/-- The names of the entries of one array are distinct. -/
theorem name_inj (hinj : Function.Injective 𝔤.nm) (f : Fin (pemax 𝔤.E)) (κ : AKey 𝔤.E)
    (A A' : Ext 𝔤 κ) (ν ν' : Mon 𝔤.gr (𝔤.loc f) (pbu 𝔤.E 𝔤.G κ.ka))
    (h : 𝔤.nm ⟨f, κ, (((ν, A.1.1), A.1.2), A.2)⟩ = 𝔤.nm ⟨f, κ, (((ν', A'.1.1), A'.1.2), A'.2)⟩) :
    A = A' ∧ ν = ν' := by
  have h1 := hinj h
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq] at h1
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := h1
  exact ⟨Prod.ext (Prod.ext h3 h4) h5, h2⟩

omit [Fintype X] in
/-- **The grades of the new monomials** (F21): for a moment `μ` of order `u` at index `f` and a
part `ν ≤ μ` of the moment of an entry of round `f + 1`, `e_v + (μ - ν)` with `v` the name of the
entry is a moment of order `b` at index `f + 1`, provided `b_u + D g₀ ≤ b_b` (when `b_u ≥ 1`). -/
theorem name_mem_monSet {room : Finset τ}
    (hnm : NameRel 𝔤.gr 𝔤.base room 𝔤.E 𝔤.G 𝔤.r 𝔤.loc 𝔤.nm) (f : Fin (pemax 𝔤.E))
    (hS : 𝔤.loc f ⊆ 𝔤.loc ((f : ℕ) + 1)) (κ : AKey 𝔤.E) {bU bB : ℕ}
    (hb : 1 ≤ bU → bU + dD 𝔤.E * g0 𝔤.E 𝔤.G ≤ bB) (A : Ext 𝔤 κ)
    (ν : Mon 𝔤.gr (𝔤.loc f) (pbu 𝔤.E 𝔤.G κ.ka)) (μ : Mon 𝔤.gr (𝔤.loc f) bU)
    (hle : ν.1 ≤ μ.1) :
    (Pi.single (𝔤.nm ⟨f, κ, (((ν, A.1.1), A.1.2), A.2)⟩) 1 : τ → ℕ) + (μ.1 - ν.1) ∈
      monSet 𝔤.gr (𝔤.loc ((f : ℕ) + 1)) bB := by
  obtain ⟨-, hvS, hvS', hgrv⟩ := hnm.2 ⟨f, κ, (((ν, A.1.1), A.1.2), A.2)⟩
  set v := 𝔤.nm ⟨f, κ, (((ν, A.1.1), A.1.2), A.2)⟩ with hv_def
  obtain ⟨hμS, hμb, hμd, hμg⟩ := Second.mem_monSet_iff.mp μ.2
  have hbU1 : 1 ≤ bU := by
    obtain ⟨i, hi⟩ : ∃ i, μ.1 i ≠ 0 := by
      by_contra h
      push Not at h
      have : mdeg μ.1 = 0 := by simp [mdeg, h]
      omega
    have := hμb i
    omega
  have hbB := hb hbU1
  have hμv : μ.1 v = 0 := hμS v hvS
  rw [Second.mem_monSet_iff]
  refine ⟨fun i hi => ?_, fun i => ?_, ?_, ?_⟩
  · have hiv : i ≠ v := fun h => hi (h ▸ hvS')
    have hiS : i ∉ 𝔤.loc f := fun h => hi (hS h)
    simp [hiv, hμS i hiS]
  · by_cases hiv : i = v
    · subst hiv
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply, hμv, Nat.zero_sub, add_zero]
      omega
    · simp only [Pi.add_apply, Pi.single_apply, hiv, ite_false, zero_add, Pi.sub_apply]
      have := hμb i
      omega
  · rw [mdeg_single_add]
    omega
  · rw [Third.mgrade_add]
    have hsingle : mgrade 𝔤.gr (Pi.single v 1 : τ → ℕ) = 𝔤.gr v := by
      simp [mgrade, Pi.single_apply]
    have hsub : mgrade 𝔤.gr (μ.1 - ν.1) + mgrade 𝔤.gr ν.1 = mgrade 𝔤.gr μ.1 := by
      rw [← Third.mgrade_add, tsub_add_cancel_of_le hle]
    have hext := grade_ext_le 𝔤 κ A.1.1 A.1.2
    have hdg : dgrade 𝔤.gr 𝔤.base 𝔤.E 𝔤.G 𝔤.r 𝔤.loc ⟨f, κ, (((ν, A.1.1), A.1.2), A.2)⟩ =
        mgrade 𝔤.gr ν.1 + ∑ k, mgrade 𝔤.gr (omon 𝔤.gr 𝔤.base (g0 𝔤.E 𝔤.G) (A.1.1 k)) +
          ∑ j, mgrade 𝔤.gr (bmon 𝔤.gr 𝔤.base (g0 𝔤.E 𝔤.G) (A.1.2 j)) := rfl
    rw [hsingle, hgrv, hdg]
    omega

/-! ### The assembly -/

/-- **The translation estimate at fixed `ρ`** (§4.5, lines 709–794, (4.8), (4.9); the body of
`FiniteTranslate`). With `e = e_{a+b}`, `y' = y_{e+1}` (so `y_e = y'⁴`), `θ = t_j/(α√h)`:
`core_bound` applies with `σ = y_e` (`sqrt_bounds`), `γ₁ = 1/(2y'²) = 1/(2√y_e)`,
`γ₂ = 1/(2y') ≥ 1/(2√y')` (`norm_cf_sq_le`, `sum_norm_mvec_le` and the unit balls), and
`‖Y'‖ ≤ 1`; then `3 √n σ γ₁ γ₂ = (3/4) √n y' ≤ n y'` and `θ β_b^{-1} ‖Y'‖ ≤ 10⁶ D² θ`. -/
theorem translate_bound {room : Finset τ} (cv : 𝔤.GSp) (hyp : 𝔤.Hyp room) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (u : 𝔤.USp) (hu : ∀ x κ, ‖u.1 x κ‖ ≤ 1)
    (hfix : u.2 = (𝔤.Ψ cv ρ u).2) (x : X) (κ₁ κ₂ : AKey 𝔤.E) :
    ∑ p₁ : Fin 𝔤.r, ∑ p₂ : Fin 𝔤.r,
        qform (𝔤.Qr ρ u x (κ₁.ka + κ₂.ka))
          (testRaw (fU1 𝔤.base (𝔤.Pr ρ u x) κ₁.ka κ₂.ka) (fU2 𝔤.base (𝔤.Pr ρ u x) κ₁.ka κ₂.ka)
            (d2L 𝔤.base κ₁.ka κ₂.ka) (col (u.1 x κ₁) p₁) (col (u.1 x κ₂) p₂)) ≤
      (10 ^ 6 * (dD 𝔤.E : ℝ) ^ 2 * (𝔤.tj / (𝔤.α * Real.sqrt 𝔤.h)) +
        Fintype.card X * yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1)) ^ 2 := by
  obtain ⟨-, hloc, hnm, -, hroom, hh, htj, hα, hana⟩ := hyp
  have ha1 : 1 ≤ κ₁.ka := κ₁.one_le_ka
  have hb1 : 1 ≤ κ₂.ka := κ₂.one_le_ka
  have haD : κ₁.ka ≤ dD 𝔤.E := by have := κ₁.ka_add_ks_le; omega
  have hbD : κ₂.ka ≤ dD 𝔤.E := by have := κ₂.ka_add_ks_le; omega
  have he1 : peu 𝔤.E (κ₁.ka + κ₂.ka) + 1 < pemax 𝔤.E := by unfold peu pemax; omega
  have he0 : peu 𝔤.E (κ₁.ka + κ₂.ka) < pemax 𝔤.E := by omega
  -- the parameters
  have hy' : 0 < yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) := yρ_pos _ hρ0 _
  have hy'1 : yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) ≤ 1 := yρ_le_one _ hρ0 hρ1 _
  have hye : yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka)) =
      yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) ^ 4 := yρ_eq_pow _ _ he1.le
  have hye0 : 0 < yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka)) := yρ_pos _ hρ0 _
  set y' := yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) with hy'_def
  set θ := 𝔤.tj / (𝔤.α * Real.sqrt 𝔤.h) with hθ_def
  have hsh : 0 < Real.sqrt 𝔤.h := Real.sqrt_pos.mpr hh
  have hθ : 0 ≤ θ := div_nonneg htj.le (mul_nonneg hα.le hsh.le)
  have hθ1 : θ * (Real.sqrt 𝔤.h / 𝔤.tj * 𝔤.α) = 1 := by
    rw [hθ_def]
    field_simp
  -- the residual and the test as a sum over the external indices
  obtain ⟨R, hRsym, hRR, hR, hRL⟩ :=
    sqrt_bounds (𝔤.Lm u x (κ₁.ka + κ₂.ka) (peu 𝔤.E (κ₁.ka + κ₂.ka))) hye0
  have hQ : 𝔤.Qr ρ u x (κ₁.ka + κ₂.ka) = R ∘L R := hRR.symm
  rw [hQ, sum_qform_test 𝔤.base R hRsym _ _ _ _
    (Yv 𝔤 ρ u x κ₁ (peu 𝔤.E (κ₁.ka + κ₂.ka))) (Yv 𝔤 ρ u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1))
    (onFirst_fU1 𝔤 ρ u x κ₁ κ₂.ka) (onFirst_fU2 𝔤 ρ u x κ₁.ka κ₂)]
  -- the norms of the arrays
  have hm1 : ∀ i, ∑ A : Ext 𝔤 κ₁, ‖mvec 𝔤 u i κ₁ (peu 𝔤.E (κ₁.ka + κ₂.ka)) A‖ ^ 2 ≤ 1 :=
    fun i => (sum_norm_mvec_le 𝔤 u i κ₁ _
      (hana _ _ (peu_le_pemax _ _) ha1 (by omega))).trans
        (pow_le_one₀ (norm_nonneg _) (hu i κ₁))
  have hm2 : ∑ B : Ext 𝔤 κ₂, ‖mvec 𝔤 u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) B‖ ^ 2 ≤ 1 :=
    (sum_norm_mvec_le 𝔤 u x κ₂ _ (hana _ _ he1.le hb1 (by omega))).trans
      (pow_le_one₀ (norm_nonneg _) (hu x κ₂))
  have hc : ∀ i, ∑ A : Ext 𝔤 κ₁, ‖Ridge.cf (𝔤.Lm u i κ₁.ka (peu 𝔤.E (κ₁.ka + κ₂.ka)))
      (yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka))) (mvec 𝔤 u i κ₁ (peu 𝔤.E (κ₁.ka + κ₂.ka)) A)‖ ^ 2 ≤
      (1 / (2 * y' ^ 2)) ^ 2 := by
    intro i
    calc _ ≤ ∑ A : Ext 𝔤 κ₁, ‖mvec 𝔤 u i κ₁ (peu 𝔤.E (κ₁.ka + κ₂.ka)) A‖ ^ 2 /
          (4 * yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka))) :=
          sum_le_sum fun A _ => norm_cf_sq_le _ hye0 _
      _ = (∑ A : Ext 𝔤 κ₁, ‖mvec 𝔤 u i κ₁ (peu 𝔤.E (κ₁.ka + κ₂.ka)) A‖ ^ 2) /
          (4 * yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka))) := (sum_div _ _ _).symm
      _ ≤ 1 / (4 * yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka))) := by gcongr; exact hm1 i
      _ = (1 / (2 * y' ^ 2)) ^ 2 := by rw [hye]; field_simp; ring
  have hc' : ∑ B : Ext 𝔤 κ₂, ‖Ridge.cf (𝔤.Lm u x κ₂.ka (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1)) y'
      (mvec 𝔤 u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) B)‖ ^ 2 ≤ (1 / (2 * y')) ^ 2 := by
    calc _ ≤ ∑ B : Ext 𝔤 κ₂, ‖mvec 𝔤 u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) B‖ ^ 2 / (4 * y') :=
          sum_le_sum fun B _ => norm_cf_sq_le _ hy' _
      _ = (∑ B : Ext 𝔤 κ₂, ‖mvec 𝔤 u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) B‖ ^ 2) / (4 * y') :=
          (sum_div _ _ _).symm
      _ ≤ 1 / (4 * y') := by gcongr
      _ ≤ 1 / (4 * y' ^ 2) := by
          gcongr
          nlinarith
      _ = (1 / (2 * y')) ^ 2 := by field_simp; ring
  have hY'1 : ∑ B : Ext 𝔤 κ₂, ‖Yv 𝔤 ρ u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) B‖ ^ 2 ≤ 1 := by
    refine le_trans (sum_le_sum fun B _ => ?_) hm2
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc _ ≤ ‖ridgeP (𝔤.Lm u x κ₂.ka (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1)) y'‖ *
          ‖mvec 𝔤 u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) B‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖mvec 𝔤 u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) B‖ := by
          gcongr
          exact Ridge.norm_ridgeP_le _ hy'
      _ = _ := one_mul _
  -- the core estimate
  have hcore := core_bound (gr := 𝔤.gr) (S := 𝔤.loc (peu 𝔤.E (κ₁.ka + κ₂.ka)))
    (S' := 𝔤.loc (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1)) (bA := pbu 𝔤.E 𝔤.G κ₁.ka)
    (bB := pbu 𝔤.E 𝔤.G κ₂.ka) (bU := pbu 𝔤.E 𝔤.G (κ₁.ka + κ₂.ka)) (βa := mw κ₁.ka)
    (βb := mw κ₂.ka) (βu := mw (κ₁.ka + κ₂.ka))
    (hloc.2.1 _ he0) (pbu_le_pbu (by omega)) (pbu_le_pbu (by omega)) (mw_pos ha1) (mw_pos hb1)
    (mw_pos (by omega)) (mw_add_mul_le ha1 hb1) (stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x) x
    (stageZ_self _ _ _ x)
    (fun i A => Ridge.cf (𝔤.Lm u i κ₁.ka (peu 𝔤.E (κ₁.ka + κ₂.ka)))
      (yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka))) (mvec 𝔤 u i κ₁ (peu 𝔤.E (κ₁.ka + κ₂.ka)) A))
    (fun B => Ridge.cf (𝔤.Lm u x κ₂.ka (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1)) y'
      (mvec 𝔤 u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) B))
    (fun i A => Yv 𝔤 ρ u i κ₁ (peu 𝔤.E (κ₁.ka + κ₂.ka)) A)
    (Yv 𝔤 ρ u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1))
    (fun i A => by
      have : (fun j => stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x j - stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x i) =
          stageZ 𝔤.h 𝔤.tj (𝔤.pts u) i := funext fun j => stageZ_sub _ _ _ x i j
      rw [this]
      rfl)
    (fun B => rfl)
    (fun A ν => 𝔤.nm ⟨⟨peu 𝔤.E (κ₁.ka + κ₂.ka), he0⟩, κ₁, (((ν, A.1.1), A.1.2), A.2)⟩)
    (fun A A' ν ν' h => name_inj 𝔤 hnm.1 ⟨peu 𝔤.E (κ₁.ka + κ₂.ka), he0⟩ κ₁ A A' ν ν' h)
    (fun A ν => (hnm.2 _).2.1)
    (fun A ν μ hle => name_mem_monSet 𝔤 hnm ⟨peu 𝔤.E (κ₁.ka + κ₂.ka), he0⟩ (hloc.2.1 _ he0) κ₁
      (fun h1 => pbu_add_le ha1 h1) A ν μ hle)
    θ hθ
    (fun k A ν => by
      have h1 := fixed_entry 𝔤 cv ρ u hfix k ⟨peu 𝔤.E (κ₁.ka + κ₂.ka), he0⟩ κ₁ A ν
      have h2 := fixed_entry 𝔤 cv ρ u hfix x ⟨peu 𝔤.E (κ₁.ka + κ₂.ka), he0⟩ κ₁ A ν
      have h3 := stageZ_nm 𝔤 hnm hroom u x k ⟨peu 𝔤.E (κ₁.ka + κ₂.ka), he0⟩ κ₁
        (((ν, A.1.1), A.1.2), A.2)
      show Yv 𝔤 ρ u k κ₁ (peu 𝔤.E (κ₁.ka + κ₂.ka)) A ν -
          Yv 𝔤 ρ u x κ₁ (peu 𝔤.E (κ₁.ka + κ₂.ka)) A ν =
        θ * stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x k
          (𝔤.nm ⟨⟨peu 𝔤.E (κ₁.ka + κ₂.ka), he0⟩, κ₁, (((ν, A.1.1), A.1.2), A.2)⟩)
      rw [h3, ← mul_assoc, hθ1, one_mul, h1, h2])
    R (hye0.le) (by positivity) (by positivity) hR hRL hc hc'
  have hpos : 0 ≤ 3 * (Real.sqrt (Fintype.card X) * yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka)) *
      (1 / (2 * y' ^ 2)) * (1 / (2 * y'))) + θ * (mw κ₂.ka)⁻¹ *
      Real.sqrt (∑ B : Ext 𝔤 κ₂, ‖Yv 𝔤 ρ u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) B‖ ^ 2) := by
    have h1 := hye0.le
    have h2 := hy'.le
    have h3 := (inv_pos.mpr (mw_pos hb1)).le
    have h4 := Real.sqrt_nonneg (Fintype.card X : ℝ)
    have h5 := Real.sqrt_nonneg
      (∑ B : Ext 𝔤 κ₂, ‖Yv 𝔤 ρ u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) B‖ ^ 2)
    have h6 : 0 ≤ 1 / (2 * y' ^ 2) := by positivity
    have h7 : 0 ≤ 1 / (2 * y') := by positivity
    have h8 := mul_nonneg (mul_nonneg (mul_nonneg h4 h1) h6) h7
    have h9 := mul_nonneg (mul_nonneg hθ h3) h5
    linarith
  refine hcore.trans (pow_le_pow_left₀ hpos ?_ 2)
  -- the final arithmetic
  have hn1 : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have hsn : Real.sqrt (Fintype.card X) ≤ Fintype.card X := by
    have h0 : 1 ≤ Real.sqrt (Fintype.card X) := Real.one_le_sqrt.mpr hn1
    have h1 := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ Fintype.card X)
    nlinarith
  have hS1 : Real.sqrt (∑ B : Ext 𝔤 κ₂, ‖Yv 𝔤 ρ u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) B‖ ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt hY'1).trans_eq Real.sqrt_one
  have hβb : (mw κ₂.ka)⁻¹ ≤ 10 ^ 6 * (dD 𝔤.E : ℝ) ^ 2 := by
    rw [inv_mw hb1]
    have : (κ₂.ka : ℝ) ≤ dD 𝔤.E := by exact_mod_cast hbD
    have : (0 : ℝ) ≤ κ₂.ka := by positivity
    nlinarith
  have t1 : 3 * (Real.sqrt (Fintype.card X) * yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka)) *
      (1 / (2 * y' ^ 2)) * (1 / (2 * y'))) ≤ Fintype.card X * y' := by
    have e1 : Real.sqrt (Fintype.card X) * yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka)) *
        (1 / (2 * y' ^ 2)) * (1 / (2 * y')) = Real.sqrt (Fintype.card X) * y' / 4 := by
      rw [hye]; field_simp; ring
    rw [e1]
    nlinarith
  have t2 : θ * (mw κ₂.ka)⁻¹ *
      Real.sqrt (∑ B : Ext 𝔤 κ₂, ‖Yv 𝔤 ρ u x κ₂ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1) B‖ ^ 2) ≤
      10 ^ 6 * (dD 𝔤.E : ℝ) ^ 2 * θ := by
    calc _ ≤ θ * (10 ^ 6 * (dD 𝔤.E : ℝ) ^ 2) * 1 := by
          gcongr
      _ = _ := by ring
  linarith

end Geom

end CommunicationComplexity.SubpolyRank.Construct.Append.Translate
