import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Cont
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The limit `ρ ↓ 0` (§4.4, lines 690–707; milestone-0 report F11)

At `ρ_n = 1/(n + 2)` Brouwer's fixed-point theorem gives a fixed point `u_n` of `Geom.Ψ`
(`Geom.exists_fixedPoint`). The data `(q, P, Q, G)` of `u_n` (appended coordinates, the operators
`P_{i,f}(y_f)` and `I - P_{i,e_i}(s_{e_i})` for `i ≤ 2D`, `f ≤ e_max`, and the proposals) lie in a
fixed ball of a finite-dimensional space, so a subsequence converges (`tendsto_subseq_of_bounded`).
Every relation used later is closed, or has a right side tending to `0`, so it holds at the limit
(`Geom.exists_good`). From the limit, `R̄_u` is a positive square root of `Q̄_u` (`PsdSqrt`), and
`LimitRel` and the limit of the translation estimate (4.7) follow (`Geom.limit_of_good`).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open Heat Heat.Initial CubeRootRank Filter Topology
open scoped InnerProductSpace

universe u v

theorem peu_le_pemax (E i : ℕ) : peu E i ≤ pemax E := by
  unfold peu pemax; omega

theorem peu_succ_le_pemax (E i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2 * dD E) :
    peu E i + 1 ≤ pemax E := by
  unfold peu pemax; omega

theorem lim_le {D : Type*} [TopologicalSpace D] {dn : ℕ → D} {d : D}
    (hd : Tendsto dn atTop (𝓝 d)) {F G : D → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ n, F (dn n) ≤ G (dn n)) : F d ≤ G d :=
  le_of_tendsto_of_tendsto' ((hF.tendsto d).comp hd) ((hG.tendsto d).comp hd) h

theorem lim_le_of_tendsto {D : Type*} [TopologicalSpace D] {dn : ℕ → D} {d : D}
    (hd : Tendsto dn atTop (𝓝 d)) {F : D → ℝ} (hF : Continuous F) {g : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop (𝓝 c)) (h : ∀ n, F (dn n) ≤ g n) : F d ≤ c :=
  le_of_tendsto_of_tendsto' ((hF.tendsto d).comp hd) hg h

theorem lim_eq {D W : Type*} [TopologicalSpace D] [TopologicalSpace W] [T2Space W]
    {dn : ℕ → D} {d : D} (hd : Tendsto dn atTop (𝓝 d)) {F G : D → W} (hF : Continuous F)
    (hG : Continuous G) (h : ∀ n, F (dn n) = G (dn n)) : F d = G d :=
  tendsto_nhds_unique ((hF.tendsto d).comp hd)
    (((hG.tendsto d).comp hd).congr fun n => (h n).symm)

/-- `‖(R ⊗ I) w‖² = ⟨(R² ⊗ I) w, w⟩` for symmetric `R`. -/
theorem norm_sq_colMap_tensIdL {μ ω ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype ω]
    [DecidableEq ω] [Fintype ξ] (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)
    (hsym : ∀ v w, ⟪R v, w⟫_ℝ = ⟪v, R w⟫_ℝ) (w : EuclideanSpace ℝ ((μ × ω) × ξ)) :
    ‖colMap (tensIdL R : EuclideanSpace ℝ (μ × ω) →L[ℝ] _) w‖ ^ 2 = qform (R ∘L R) w := by
  rw [tensIdL_eq_colMap, ← real_inner_self_eq_norm_sq, inner_colMap_left, colMap_adjoint,
    Geom.adjoint_eq_of_symm hsym]
  unfold qform
  rw [colMap_comp, colMap_comp, real_inner_comm]
  rfl

/-- The test through `L_{a,b} = (R̄ ⊗ I)Δ₂` is the quadratic form of `R̄²` on the test through
`Δ₂` (`TestAlgebra` (a)). -/
theorem norm_sq_testRaw_fLab (hTA : TestAlgebra.{v}) {τ : Type} [Fintype τ] [DecidableEq τ]
    {gr : τ → ℕ} {E G : ℕ} {loc : ℕ → Finset τ} (base : Finset τ) {Rb : RbT gr E G loc}
    {a b : ℕ} (hsym : ∀ v w, ⟪Rb (a + b) v, w⟫_ℝ = ⟪v, Rb (a + b) w⟫_ℝ) {s' l' : ℕ}
    (U₁ : VT (nV gr base E G) a →L[ℝ]
      Cod (nV gr base E G) (Mon gr (loc (peu E (a + b))) (pbu E G a)) a)
    (U₂ : VT (nV gr base E G) b →L[ℝ]
      Cod (nV gr base E G) (Mon gr (loc (peu E (a + b) + 1)) (pbu E G b)) b)
    (Zs : VT (nV gr base E G) (a + s')) (Zl : VT (nV gr base E G) (b + l')) :
    ‖testRaw U₁ U₂ (fLab base Rb a b) Zs Zl‖ ^ 2 =
      qform (Rb (a + b) ∘L Rb (a + b)) (testRaw U₁ U₂ (d2L base a b) Zs Zl) := by
  have h := hTA.1 (nV gr base E G) a b s' l' _ _ _ _ U₁ U₂ (d2L base a b)
    (tensIdL (Rb (a + b))) Zs Zl
  have hf : fLab base Rb a b = tensIdL (Rb (a + b)) ∘L d2L base a b := rfl
  rw [hf, h]
  exact norm_sq_colMap_tensIdL _ hsym _

variable {X : Type u} [Fintype X] {τ : Type} [Fintype τ] [DecidableEq τ]

namespace Geom

variable (𝔤 : Geom X τ)

/-- The operators `P_{i,f}` for `i ≤ 2D`, `f ≤ e_max`, at every anchor. -/
abbrev PD : Type _ := X → ∀ (i : Fin (2 * dD 𝔤.E + 1)) (f : Fin (pemax 𝔤.E + 1)),
  EuclideanSpace ℝ (Mon 𝔤.gr (𝔤.loc f) (pbu 𝔤.E 𝔤.G i)) →L[ℝ]
    EuclideanSpace ℝ (Mon 𝔤.gr (𝔤.loc f) (pbu 𝔤.E 𝔤.G i))

/-- The operators `Q_i` for `i ≤ 2D`, at every anchor. -/
abbrev QD : Type _ := X → ∀ i : Fin (2 * dD 𝔤.E + 1),
  EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i) →L[ℝ] EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i)

/-- The data passed to the limit: appended coordinates, `P`, `Q`, proposals. -/
abbrev Dat : Type _ := (X → EuclideanSpace ℝ τ) × 𝔤.PD × 𝔤.QD × 𝔤.GSp

/-- The data of the unknowns `u` at `ρ` (`P_{0,f}`, `Q_0` replaced by `0`). -/
noncomputable def dat (ρ : ℝ) (u : 𝔤.USp) : 𝔤.Dat :=
  (𝔤.appQ u.2, fun x i f => if 1 ≤ (i : ℕ) then 𝔤.Pr ρ u x i f else 0,
    fun x i => if 1 ≤ (i : ℕ) then 𝔤.Qr ρ u x i else 0, u.1)

/-- The operators `P̄_{i,f}` of the data, `0` outside `i ≤ 2D`, `f ≤ e_max`. -/
noncomputable def PbOf (d : 𝔤.Dat) (x : X) : PbT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc :=
  fun i f => if h : i < 2 * dD 𝔤.E + 1 ∧ f < pemax 𝔤.E + 1 then d.2.1 x ⟨i, h.1⟩ ⟨f, h.2⟩ else 0

/-- The left side of the translation estimate, as a function of the data. -/
noncomputable def tst (d : 𝔤.Dat) (x : X) (κ₁ κ₂ : AKey 𝔤.E)
    (h : κ₁.ka + κ₂.ka < 2 * dD 𝔤.E + 1) : ℝ :=
  ∑ p₁ : Fin 𝔤.r, ∑ p₂ : Fin 𝔤.r, qform (d.2.2.1 x ⟨κ₁.ka + κ₂.ka, h⟩)
    (testRaw (fU1 𝔤.base (𝔤.PbOf d x) κ₁.ka κ₂.ka) (fU2 𝔤.base (𝔤.PbOf d x) κ₁.ka κ₂.ka)
      (d2L 𝔤.base κ₁.ka κ₂.ka) (col (d.2.2.2 x κ₁) p₁) (col (d.2.2.2 x κ₂) p₂))

omit [Fintype X] in
theorem PbOf_eq (d : 𝔤.Dat) (x : X) (i f : ℕ) (hi : i < 2 * dD 𝔤.E + 1)
    (hf : f < pemax 𝔤.E + 1) : 𝔤.PbOf d x i f = d.2.1 x ⟨i, hi⟩ ⟨f, hf⟩ :=
  dite_eq_left ⟨hi, hf⟩

theorem dat_P (ρ : ℝ) (u : 𝔤.USp) (x : X) (i : Fin (2 * dD 𝔤.E + 1))
    (f : Fin (pemax 𝔤.E + 1)) (hi : 1 ≤ (i : ℕ)) : (𝔤.dat ρ u).2.1 x i f = 𝔤.Pr ρ u x i f :=
  ite_eq_left hi

theorem dat_Q (ρ : ℝ) (u : 𝔤.USp) (x : X) (i : Fin (2 * dD 𝔤.E + 1)) (hi : 1 ≤ (i : ℕ)) :
    (𝔤.dat ρ u).2.2.1 x i = 𝔤.Qr ρ u x i :=
  ite_eq_left hi

theorem PbOf_dat (ρ : ℝ) (u : 𝔤.USp) (x : X) (i f : ℕ) (hi1 : 1 ≤ i)
    (hi : i < 2 * dD 𝔤.E + 1) (hf : f < pemax 𝔤.E + 1) :
    𝔤.PbOf (𝔤.dat ρ u) x i f = 𝔤.Pr ρ u x i f := by
  rw [PbOf_eq _ _ _ _ _ hi hf]
  exact 𝔤.dat_P ρ u x ⟨i, hi⟩ ⟨f, hf⟩ hi1

theorem tst_dat (ρ : ℝ) (u : 𝔤.USp) (x : X) (κ₁ κ₂ : AKey 𝔤.E)
    (h : κ₁.ka + κ₂.ka < 2 * dD 𝔤.E + 1) :
    𝔤.tst (𝔤.dat ρ u) x κ₁ κ₂ h =
      ∑ p₁ : Fin 𝔤.r, ∑ p₂ : Fin 𝔤.r,
        qform (𝔤.Qr ρ u x (κ₁.ka + κ₂.ka))
          (testRaw (fU1 𝔤.base (𝔤.Pr ρ u x) κ₁.ka κ₂.ka) (fU2 𝔤.base (𝔤.Pr ρ u x) κ₁.ka κ₂.ka)
            (d2L 𝔤.base κ₁.ka κ₂.ka) (col (u.1 x κ₁) p₁) (col (u.1 x κ₂) p₂)) := by
  have h1 := κ₁.one_le_ka
  have h2 := κ₂.one_le_ka
  have hU1 : fU1 𝔤.base (𝔤.PbOf (𝔤.dat ρ u) x) κ₁.ka κ₂.ka =
      fU1 𝔤.base (𝔤.Pr ρ u x) κ₁.ka κ₂.ka := by
    unfold fU1
    rw [𝔤.PbOf_dat ρ u x _ _ h1 (by omega)
      (by have := peu_le_pemax 𝔤.E (κ₁.ka + κ₂.ka); omega)]
  have hU2 : fU2 𝔤.base (𝔤.PbOf (𝔤.dat ρ u) x) κ₁.ka κ₂.ka =
      fU2 𝔤.base (𝔤.Pr ρ u x) κ₁.ka κ₂.ka := by
    unfold fU2
    rw [𝔤.PbOf_dat ρ u x _ _ h2 (by omega)
      (by have := peu_succ_le_pemax 𝔤.E (κ₁.ka + κ₂.ka) (by omega) (by omega); omega)]
  unfold tst
  rw [hU1, hU2, 𝔤.dat_Q ρ u x ⟨κ₁.ka + κ₂.ka, h⟩ (by show 1 ≤ κ₁.ka + κ₂.ka; omega)]
  rfl

/-! ### Continuity in the data -/

omit [Fintype X] in
theorem cont_q (i : X) (v : τ) : Continuous fun d : 𝔤.Dat => d.1 i v :=
  continuous_euc_apply ((continuous_apply i).comp continuous_fst) v

omit [Fintype X] in
theorem cont_qv : Continuous fun d : 𝔤.Dat => d.1 := continuous_fst

omit [Fintype X] in
theorem cont_P (x : X) (i : Fin (2 * dD 𝔤.E + 1)) (f : Fin (pemax 𝔤.E + 1)) :
    Continuous fun d : 𝔤.Dat => d.2.1 x i f :=
  (continuous_apply f).comp ((continuous_apply i).comp
    ((continuous_apply x).comp (continuous_fst.comp continuous_snd)))

omit [Fintype X] in
theorem cont_Qx (x : X) : Continuous fun d : 𝔤.Dat => d.2.2.1 x :=
  (continuous_apply x).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))

omit [Fintype X] in
theorem cont_Q (x : X) (i : Fin (2 * dD 𝔤.E + 1)) : Continuous fun d : 𝔤.Dat => d.2.2.1 x i :=
  (continuous_apply i).comp (𝔤.cont_Qx x)

omit [Fintype X] in
theorem cont_G (x : X) (κ : AKey 𝔤.E) : Continuous fun d : 𝔤.Dat => d.2.2.2 x κ :=
  (continuous_apply κ).comp
    ((continuous_apply x).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))

omit [Fintype X] in
theorem cont_PbOf (x : X) (i f : ℕ) : Continuous fun d : 𝔤.Dat => 𝔤.PbOf d x i f := by
  by_cases h : i < 2 * dD 𝔤.E + 1 ∧ f < pemax 𝔤.E + 1
  · exact (𝔤.cont_P x ⟨i, h.1⟩ ⟨f, h.2⟩).congr fun d => (𝔤.PbOf_eq d x i f h.1 h.2).symm
  · exact continuous_const.congr fun d => (dite_eq_right h : 𝔤.PbOf d x i f = _).symm

omit [Fintype X] in
theorem cont_tst (x : X) (κ₁ κ₂ : AKey 𝔤.E) (h : κ₁.ka + κ₂.ka < 2 * dD 𝔤.E + 1) :
    Continuous fun d : 𝔤.Dat => 𝔤.tst d x κ₁ κ₂ h := by
  have hU1 : Continuous fun d : 𝔤.Dat => fU1 𝔤.base (𝔤.PbOf d x) κ₁.ka κ₂.ka :=
    (continuous_tensIdL.comp (𝔤.cont_PbOf x _ _)).clm_comp continuous_const
  have hU2 : Continuous fun d : 𝔤.Dat => fU2 𝔤.base (𝔤.PbOf d x) κ₁.ka κ₂.ka :=
    (continuous_tensIdL.comp (𝔤.cont_PbOf x _ _)).clm_comp continuous_const
  refine continuous_finsetSum _ fun p₁ _ => continuous_finsetSum _ fun p₂ _ => ?_
  exact continuous_qform (𝔤.cont_Q x ⟨κ₁.ka + κ₂.ka, h⟩)
    (continuous_testRaw _ hU1 hU2 (continuous_col (𝔤.cont_G x κ₁) p₁)
      (continuous_col (𝔤.cont_G x κ₂) p₂))

/-! ### The limit -/

/-- The relations of the limit data `d` (milestone-0 report F11): those of `LimitRel` in terms
of `Q̄ = lim (I - P)` (before its square root), the fixed-point equation of the proposals, and the
limit of the translation estimate. -/
def Good (room : Finset τ) (cv : 𝔤.GSp) (d : 𝔤.Dat) : Prop :=
  (∀ i v, v ∉ room → d.1 i v = 0) ∧ (∀ i, ‖d.1 i‖ ^ 2 ≤ karr 𝔤.E * 𝔤.α ^ 2) ∧
  (∀ x (i : Fin (2 * dD 𝔤.E + 1)) (f : Fin (pemax 𝔤.E + 1)), 1 ≤ (i : ℕ) →
    ‖d.2.1 x i f‖ ≤ 1 ∧ ‖1 - d.2.1 x i f‖ ≤ 1) ∧
  (∀ x (i : Fin (2 * dD 𝔤.E + 1)), 1 ≤ (i : ℕ) →
    (∀ m m', ⟪d.2.2.1 x i m, m'⟫_ℝ = ⟪m, d.2.2.1 x i m'⟫_ℝ) ∧
    ∀ m, 0 ≤ ⟪d.2.2.1 x i m, m⟫_ℝ ∧ ⟪d.2.2.1 x i m, m⟫_ℝ ≤ ‖m‖ ^ 2) ∧
  (∀ x (i : Fin (2 * dD 𝔤.E + 1)) (f : Fin (pemax 𝔤.E + 1)), 1 ≤ (i : ℕ) →
    (f : ℕ) < peu 𝔤.E i →
    ∀ m, ‖(1 - d.2.1 x i f) m‖ ^ 2 ≤ ⟪d.2.2.1 x i (transfer m), transfer m⟫_ℝ) ∧
  (∀ x (i : Fin (2 * dD 𝔤.E + 1)) (j : X), 1 ≤ (i : ℕ) →
    ⟪d.2.2.1 x i (momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
        (stageZ 𝔤.h 𝔤.tj (𝔤.p + d.1) x j)),
      momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
        (stageZ 𝔤.h 𝔤.tj (𝔤.p + d.1) x j)⟫_ℝ ≤ 0) ∧
  (∀ x (i : Fin (2 * dD 𝔤.E + 1)), 1 ≤ (i : ℕ) →
    ∀ m : EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i),
    (∀ ν : muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i, (∃ v, v ∉ 𝔤.base ∧ ν.1 v ≠ 0) → m ν = 0) →
    (∀ j, ⟪m, momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
      (stageZ 𝔤.h 𝔤.tj 𝔤.p x j)⟫_ℝ = 0) →
    d.2.2.1 x i m = m) ∧
  (∀ x κ, d.2.2.2 x κ = colMap (NormedSpace.exp
    (-(κ.time • heatOpG 𝔤.E (𝔤.gramOf (d.2.2.1 x)) (κ.ka + κ.ks)))) (cv x κ)) ∧
  (∀ x (κ₁ κ₂ : AKey 𝔤.E) (h : κ₁.ka + κ₂.ka < 2 * dD 𝔤.E + 1), κ₁.kg = κ₂.kg →
    𝔤.tst d x κ₁ κ₂ h ≤ (10 ^ 6 * (dD 𝔤.E : ℝ) ^ 2 * (𝔤.tj / (𝔤.α * Real.sqrt 𝔤.h))) ^ 2)

theorem norm_le_one_add_sq (t : ℝ) : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]

/-- The data of a fixed point lie in a fixed ball. -/
theorem norm_dat_le (ρ : ℝ) (u : 𝔤.USp) {K : ℝ} (hK : 0 ≤ K)
    (hq : ∀ i, ‖𝔤.appQ u.2 i‖ ^ 2 ≤ K)
    (hP : ∀ x (i : Fin (2 * dD 𝔤.E + 1)) (f : Fin (pemax 𝔤.E + 1)), 1 ≤ (i : ℕ) →
      ‖𝔤.Pr ρ u x i f‖ ≤ 1)
    (hQ : ∀ x (i : Fin (2 * dD 𝔤.E + 1)), 1 ≤ (i : ℕ) → ‖𝔤.Qr ρ u x i‖ ≤ 1)
    (hG : ∀ x κ, ‖u.1 x κ‖ ≤ 1) : ‖𝔤.dat ρ u‖ ≤ 1 + K := by
  have hK1 : (1 : ℝ) ≤ 1 + K := by linarith
  refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have := norm_le_one_add_sq ‖𝔤.appQ u.2 i‖
    have := hq i
    show ‖𝔤.appQ u.2 i‖ ≤ 1 + K
    linarith
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun x =>
      (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun f => ?_
    show ‖(if 1 ≤ (i : ℕ) then 𝔤.Pr ρ u x i f else 0)‖ ≤ 1 + K
    split_ifs with hi
    · exact (hP x i f hi).trans hK1
    · rw [norm_zero]; linarith
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun x =>
      (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    show ‖(if 1 ≤ (i : ℕ) then 𝔤.Qr ρ u x i else 0)‖ ≤ 1 + K
    split_ifs with hi
    · exact (hQ x i hi).trans hK1
    · rw [norm_zero]; linarith
  · exact (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun x =>
      (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun κ => (hG x κ).trans hK1

theorem norm_le_one_of_ball {u : 𝔤.USp} (hu : u ∈ Metric.closedBall (0 : 𝔤.USp) 1) :
    (∀ x κ, ‖u.1 x κ‖ ≤ 1) ∧ ∀ x e κ, ‖u.2 x e κ‖ ≤ 1 := by
  rw [mem_closedBall_zero_iff] at hu
  refine ⟨fun x κ => ?_, fun x e κ => ?_⟩
  · exact ((norm_le_pi_norm (u.1 x) κ).trans (norm_le_pi_norm u.1 x)).trans
      ((norm_fst_le u).trans hu)
  · exact (((norm_le_pi_norm (u.2 x e) κ).trans (norm_le_pi_norm (u.2 x) e)).trans
      (norm_le_pi_norm u.2 x)).trans ((norm_snd_le u).trans hu)

theorem tendsto_yρ {ρs : ℕ → ℝ} (hρ : Tendsto ρs atTop (𝓝 0)) (E e : ℕ) :
    Tendsto (fun n => yρ E (ρs n) e) atTop (𝓝 0) := by
  have hk : 4 ^ (pemax E - e) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ((continuous_pow _).tendsto' 0 0 (zero_pow hk)).comp hρ

theorem tendsto_sρ {ρs : ℕ → ℝ} (hρ : Tendsto ρs atTop (𝓝 0)) (E e : ℕ) :
    Tendsto (fun n => sρ E (ρs n) e) atTop (𝓝 0) := by
  have h := (tendsto_yρ hρ E e).pow 2
  simpa [sρ] using h

/-- **The limit `ρ ↓ 0`** (lines 690–707, F11): Brouwer's fixed point at every `ρ_n = 1/(n+2)`,
a convergent subsequence of the bounded data, and the closed relations at its limit. -/
theorem exists_good {room : Finset τ} (hyp : 𝔤.Hyp room) (hS : PsdSqrt)
    (hH : HeatGram) (hF : FixedPointCont.{u}) (hRel : FiniteRel.{u})
    (hT : FiniteTranslate.{u}) (cv : 𝔤.GSp) (hcv : ∀ x κ, ‖cv x κ‖ ≤ 1) :
    ∃ d : 𝔤.Dat, 𝔤.Good room cv d := by
  set ρs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hρs
  have hρ0 : ∀ n, 0 < ρs n := fun n => by positivity
  have hρ1 : ∀ n, ρs n < 1 := fun n => by
    rw [hρs, div_lt_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hρlim : Tendsto ρs atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, hρs]
    push_cast
    ring
  have hR := fun n u x => hRel X τ 𝔤 room hyp (ρs n) (hρ0 n) (hρ1 n) u x
  have hfix : ∀ n, ∃ u ∈ Metric.closedBall (0 : 𝔤.USp) 1, 𝔤.Ψ cv (ρs n) u = u := fun n =>
    exists_fixedPoint hyp hS hH (fun cv' => hF X τ 𝔤 cv' (ρs n) (hρ0 n))
      (fun u x i f hi hi' hf => ((hR n u x).1 i f hi hi' hf).1)
      (fun u x i hi hi' => ⟨((hR n u x).2.1 i hi hi').1,
        fun m => le_trans (sq_nonneg _) (((hR n u x).2.1 i hi hi').2 m).1⟩) cv hcv
  choose us hus hfixed using hfix
  have hb := fun n => 𝔤.norm_le_one_of_ball (hus n)
  have hE : 1 ≤ 𝔤.E := hyp.1
  have hnm := hyp.2.2.1
  have hkarr : 0 ≤ karr 𝔤.E * 𝔤.α ^ 2 := by
    have := pemax_mul_card_le 𝔤.E hE
    have h0 : (0 : ℝ) ≤ (pemax 𝔤.E : ℝ) * Fintype.card (AKey 𝔤.E) := by positivity
    have := sq_nonneg 𝔤.α
    nlinarith
  have hqb : ∀ n i, ‖𝔤.appQ (us n).2 i‖ ^ 2 ≤ karr 𝔤.E * 𝔤.α ^ 2 := fun n i =>
    𝔤.norm_sq_appQ_le hE hnm.1 _ (hb n).2 i
  have hQn : ∀ n x (i : Fin (2 * dD 𝔤.E + 1)), 1 ≤ (i : ℕ) → ‖𝔤.Qr (ρs n) (us n) x i‖ ≤ 1 := by
    intro n x i hi
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun m => ?_
    have h := ((hR n (us n) x).2.1 i hi (by omega)).2 m
    rw [one_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (h.1.trans h.2)
  have hbd : ∀ n, 𝔤.dat (ρs n) (us n) ∈
      Metric.closedBall (0 : 𝔤.Dat) (1 + karr 𝔤.E * 𝔤.α ^ 2) := fun n => by
    rw [mem_closedBall_zero_iff]
    exact 𝔤.norm_dat_le _ _ hkarr (hqb n)
      (fun x i f hi => ((hR n (us n) x).1 i f hi (by omega) (by omega)).1) (hQn n)
      (hb n).1
  have : FiniteDimensional ℝ 𝔤.PD := by unfold PD; infer_instance
  have : FiniteDimensional ℝ 𝔤.QD := by unfold QD; infer_instance
  have : FiniteDimensional ℝ 𝔤.GSp := by infer_instance
  have : FiniteDimensional ℝ (X → EuclideanSpace ℝ τ) := by infer_instance
  have : FiniteDimensional ℝ 𝔤.Dat := by infer_instance
  have : ProperSpace 𝔤.Dat := FiniteDimensional.proper_real _
  obtain ⟨d, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbd
  have hρφ : Tendsto (fun n => ρs (φ n)) atTop (𝓝 0) := hρlim.comp hφ.tendsto_atTop
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the appended coordinates live on `room`
    intro i v hv
    exact lim_eq hlim (𝔤.cont_q i v) continuous_const fun n =>
      𝔤.appQ_eq_zero hnm _ i hv
  · intro i
    exact lim_le hlim ((continuous_norm.comp ((continuous_apply i).comp continuous_fst)).pow 2)
      continuous_const fun n => hqb (φ n) i
  · intro x i f hi
    refine ⟨lim_le hlim (continuous_norm.comp (𝔤.cont_P x i f)) continuous_const fun n => ?_,
      lim_le hlim (continuous_norm.comp (continuous_const.sub (𝔤.cont_P x i f)))
        continuous_const fun n => ?_⟩
    · show ‖(𝔤.dat (ρs (φ n)) (us (φ n))).2.1 x i f‖ ≤ 1
      rw [𝔤.dat_P _ _ _ _ _ hi]
      exact ((hR (φ n) (us (φ n)) x).1 i f hi (by omega) (by omega)).1
    · show ‖1 - (𝔤.dat (ρs (φ n)) (us (φ n))).2.1 x i f‖ ≤ 1
      rw [𝔤.dat_P _ _ _ _ _ hi]
      exact ((hR (φ n) (us (φ n)) x).1 i f hi (by omega) (by omega)).2
  · intro x i hi
    have hQ := fun n => (hR (φ n) (us (φ n)) x).2.1 i hi (by omega)
    have hdQ : ∀ n, (𝔤.dat (ρs (φ n)) (us (φ n))).2.2.1 x i = 𝔤.Qr (ρs (φ n)) (us (φ n)) x i := fun n =>
      𝔤.dat_Q _ _ _ _ hi
    refine ⟨fun m m' => ?_, fun m => ⟨?_, ?_⟩⟩
    · exact lim_eq hlim (((𝔤.cont_Q x i).clm_apply continuous_const).inner continuous_const)
        (continuous_const.inner ((𝔤.cont_Q x i).clm_apply continuous_const)) fun n => by
          show ⟪(𝔤.dat (ρs (φ n)) (us (φ n))).2.2.1 x i m, m'⟫_ℝ = ⟪m, (𝔤.dat (ρs (φ n)) (us (φ n))).2.2.1 x i m'⟫_ℝ
          rw [hdQ n]
          exact (hQ n).1 m m'
    · exact lim_le hlim continuous_const
        (((𝔤.cont_Q x i).clm_apply continuous_const).inner continuous_const) fun n => by
          show 0 ≤ ⟪(𝔤.dat (ρs (φ n)) (us (φ n))).2.2.1 x i m, m⟫_ℝ
          rw [hdQ n]
          exact le_trans (sq_nonneg _) ((hQ n).2 m).1
    · exact lim_le hlim (((𝔤.cont_Q x i).clm_apply continuous_const).inner continuous_const)
        continuous_const fun n => by
          show ⟪(𝔤.dat (ρs (φ n)) (us (φ n))).2.2.1 x i m, m⟫_ℝ ≤ ‖m‖ ^ 2
          rw [hdQ n]
          exact ((hQ n).2 m).2
  · intro x i f hi hf m
    exact lim_le hlim
      ((continuous_norm.comp ((continuous_const.sub (𝔤.cont_P x i f)).clm_apply
        continuous_const)).pow 2)
      (((𝔤.cont_Q x i).clm_apply continuous_const).inner continuous_const) fun n => by
        show ‖(1 - (𝔤.dat (ρs (φ n)) (us (φ n))).2.1 x i f) m‖ ^ 2 ≤
          ⟪(𝔤.dat (ρs (φ n)) (us (φ n))).2.2.1 x i (transfer m), transfer m⟫_ℝ
        rw [𝔤.dat_Q _ _ _ _ hi, 𝔤.dat_P _ _ _ _ _ hi]
        exact (hR (φ n) (us (φ n)) x).2.2.1 i f hi (by omega) hf m
  · intro x i j hi
    have hev := 𝔤.continuous_evq (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i) x j
    exact lim_le_of_tendsto hlim
      (((𝔤.cont_Q x i).clm_apply (hev.comp (𝔤.cont_qv))).inner (hev.comp 𝔤.cont_qv))
      (tendsto_sρ hρφ 𝔤.E (peu 𝔤.E i)) fun n => by
        show ⟪(𝔤.dat (ρs (φ n)) (us (φ n))).2.2.1 x i (momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
            (stageZ 𝔤.h 𝔤.tj (𝔤.p + (𝔤.dat (ρs (φ n)) (us (φ n))).1) x j)),
          momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
            (stageZ 𝔤.h 𝔤.tj (𝔤.p + (𝔤.dat (ρs (φ n)) (us (φ n))).1) x j)⟫_ℝ ≤ sρ 𝔤.E (ρs (φ n)) (peu 𝔤.E i)
        rw [𝔤.dat_Q _ _ _ _ hi]
        exact (hR (φ n) (us (φ n)) x).2.2.2.1 i hi (by omega) j
  · intro x i hi m hm horth
    exact lim_eq hlim ((𝔤.cont_Q x i).clm_apply continuous_const) continuous_const fun n => by
      show (𝔤.dat (ρs (φ n)) (us (φ n))).2.2.1 x i m = m
      rw [𝔤.dat_Q _ _ _ _ hi]
      exact (hR (φ n) (us (φ n)) x).2.2.2.2 i hi (by omega) m hm horth
  · intro x κ
    refine lim_eq hlim (𝔤.cont_G x κ) (𝔤.continuous_heat hH (𝔤.cont_Qx x) _ _ _) fun n => ?_
    show (us (φ n)).1 x κ = colMap (NormedSpace.exp (-(κ.time •
      heatOpG 𝔤.E (𝔤.gramOf ((𝔤.dat (ρs (φ n)) (us (φ n))).2.2.1 x)) (κ.ka + κ.ks)))) (cv x κ)
    have hg : 𝔤.gramOf ((𝔤.dat (ρs (φ n)) (us (φ n))).2.2.1 x) = 𝔤.gramOf fun i => 𝔤.Qr (ρs (φ n)) (us (φ n)) x i :=
      𝔤.gramOf_congr fun i hi => 𝔤.dat_Q _ _ _ _ hi
    rw [hg]
    conv_lhs => rw [← hfixed (φ n)]
    rfl
  · intro x κ₁ κ₂ h hg
    have hK : Tendsto (fun n => (10 ^ 6 * (dD 𝔤.E : ℝ) ^ 2 * (𝔤.tj / (𝔤.α * Real.sqrt 𝔤.h)) +
        Fintype.card X * yρ 𝔤.E (ρs (φ n)) (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1)) ^ 2) atTop
        (𝓝 ((10 ^ 6 * (dD 𝔤.E : ℝ) ^ 2 * (𝔤.tj / (𝔤.α * Real.sqrt 𝔤.h))) ^ 2)) := by
      have h0 := ((tendsto_yρ hρφ 𝔤.E (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1)).const_mul
        (Fintype.card X : ℝ)).const_add (10 ^ 6 * (dD 𝔤.E : ℝ) ^ 2 *
          (𝔤.tj / (𝔤.α * Real.sqrt 𝔤.h)))
      simpa using h0.pow 2
    refine lim_le_of_tendsto hlim (𝔤.cont_tst x κ₁ κ₂ h) hK fun n => ?_
    show 𝔤.tst (𝔤.dat (ρs (φ n)) (us (φ n))) x κ₁ κ₂ h ≤ _
    rw [𝔤.tst_dat]
    have hu2 : (us (φ n)).2 = (𝔤.Ψ cv (ρs (φ n)) (us (φ n))).2 := by rw [hfixed (φ n)]
    exact hT X τ 𝔤 room cv hyp (ρs (φ n)) (hρ0 _) (hρ1 _) (us (φ n)) (hb (φ n)).1 hu2 x κ₁ κ₂ hg

omit [Fintype X] in
/-- **From the limit data to the outcome**: `q = lim q_n`; at every anchor `R̄_u = Q̄_u^{1/2}`
(`PsdSqrt`) and `P̄ = lim P`, with `LimitRel`, and the test of (4.7) on the proposals
`e^{-tĀ_s} C` (`Ā_s` the generator of `Φ̄_u = (R̄_u ⊗ I)𝒜_u`) bounded by the main term of the
translation estimate. -/
theorem limit_of_good (hS : PsdSqrt) (hH : HeatGram) (hTA : TestAlgebra.{v})
    {room : Finset τ} (hdisj : Disjoint 𝔤.base room) {cv : 𝔤.GSp} {d : 𝔤.Dat}
    (hd : 𝔤.Good room cv d) :
    (∀ i v, v ∉ room → d.1 i v = 0) ∧ (∀ i, ‖d.1 i‖ ^ 2 ≤ karr 𝔤.E * 𝔤.α ^ 2) ∧
      ∀ x, ∃ (Rb : RbT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc) (Pb : PbT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc),
        LimitRel 𝔤.base 𝔤.h 𝔤.tj (𝔤.p + d.1) x Rb Pb ∧
        ∀ κ₁ κ₂ : AKey 𝔤.E, κ₁.kg = κ₂.kg →
          ∑ p₁ : Fin 𝔤.r, ∑ p₂ : Fin 𝔤.r,
            ‖testRaw (fU1 𝔤.base Pb κ₁.ka κ₂.ka) (fU2 𝔤.base Pb κ₁.ka κ₂.ka)
              (fLab 𝔤.base Rb κ₁.ka κ₂.ka)
              (col (colMap (NormedSpace.exp (-(κ₁.time •
                heatOp 𝔤.E (phiMap 𝔤.base Rb) (κ₁.ka + κ₁.ks)))) (cv x κ₁)) p₁)
              (col (colMap (NormedSpace.exp (-(κ₂.time •
                heatOp 𝔤.E (phiMap 𝔤.base Rb) (κ₂.ka + κ₂.ks)))) (cv x κ₂)) p₂)‖ ^ 2 ≤
            (10 ^ 6 * (dD 𝔤.E : ℝ) ^ 2 * (𝔤.tj / (𝔤.α * Real.sqrt 𝔤.h))) ^ 2 := by
  obtain ⟨h0q, hqn, hP, hQ, hDom, hEv, hBase, hG, hTst⟩ := hd
  refine ⟨h0q, hqn, fun x => ?_⟩
  obtain ⟨Rb, hR, hR0⟩ := 𝔤.exists_sqrt_family hS (d.2.2.1 x)
    (fun i hi => ⟨(hQ x i hi).1, fun m => ((hQ x i hi).2 m).1⟩)
  have hRsq : ∀ (u : ℕ) (h : 1 ≤ u ∧ u < 2 * dD 𝔤.E + 1) v,
      ‖Rb u v‖ ^ 2 = ⟪d.2.2.1 x ⟨u, h.2⟩ v, v⟫_ℝ := by
    intro u h v
    rw [norm_sq_eq_inner_sq (hR u h).1, ← (hR u h).2.2]
    rfl
  refine ⟨Rb, 𝔤.PbOf d x, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u hu1 hu2
    have h : 1 ≤ u ∧ u < 2 * dD 𝔤.E + 1 := ⟨hu1, by omega⟩
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_eq_of_symm (hR u h).1), ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    have h1 := hRsq u h w
    have h2 := ((hQ x ⟨u, h.2⟩ hu1).2 w).2
    rw [one_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h1 ▸ h2)
  · intro i f hi1 hi2 hf
    rw [𝔤.PbOf_eq d x i f (by omega) (by omega)]
    exact hP x ⟨i, by omega⟩ ⟨f, by omega⟩ hi1
  · intro i f hi1 hi2 hf m
    have hf' : f < pemax 𝔤.E + 1 := by have := peu_le_pemax 𝔤.E i; omega
    rw [𝔤.PbOf_eq d x i f (by omega) hf']
    have h := hDom x ⟨i, by omega⟩ ⟨f, hf'⟩ hi1 hf m
    rw [← hRsq i ⟨hi1, by omega⟩] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  · intro u hu1 hu2 j
    have h := hEv x ⟨u, by omega⟩ j hu1
    rw [← hRsq u ⟨hu1, by omega⟩] at h
    have h' : ‖Rb u (momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E u)) (pbu 𝔤.E 𝔤.G u) (mw u)
        (stageZ 𝔤.h 𝔤.tj (𝔤.p + d.1) x j))‖ = 0 := by
      have := norm_nonneg (Rb u (momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E u)) (pbu 𝔤.E 𝔤.G u) (mw u)
        (stageZ 𝔤.h 𝔤.tj (𝔤.p + d.1) x j)))
      nlinarith
    exact norm_eq_zero.mp h'
  · intro u hu1 hu2 m hm horth
    have hh : 1 ≤ u ∧ u < 2 * dD 𝔤.E + 1 := ⟨hu1, by omega⟩
    have horth' : ∀ j, ⟪m, momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E u)) (pbu 𝔤.E 𝔤.G u) (mw u)
        (stageZ 𝔤.h 𝔤.tj 𝔤.p x j)⟫_ℝ = 0 := by
      intro j
      rw [inner_momEvalV_congr m hm (z' := stageZ 𝔤.h 𝔤.tj (𝔤.p + d.1) x j) fun v hv => ?_]
      · exact horth j
      · have hv' : v ∉ room := Finset.disjoint_left.mp hdisj hv
        simp [stageZ, h0q j v hv', h0q x v hv']
    have hm' := hBase x ⟨u, hh.2⟩ hu1 m hm horth'
    refine fix_of_sq_fix (hR u hh).2.1 ?_
    rw [← ContinuousLinearMap.comp_apply, (hR u hh).2.2]
    exact hm'
  · intro κ₁ κ₂ hg
    have hab : κ₁.ka + κ₂.ka < 2 * dD 𝔤.E + 1 := by
      have := κ₁.ka_add_ks_le; have := κ₂.ka_add_ks_le; omega
    have hab1 : 1 ≤ κ₁.ka + κ₂.ka := by have := κ₁.one_le_ka; omega
    have hheat : ∀ κ : AKey 𝔤.E, colMap (NormedSpace.exp (-(κ.time •
        heatOp 𝔤.E (phiMap 𝔤.base Rb) (κ.ka + κ.ks)))) (cv x κ) = d.2.2.2 x κ := by
      intro κ
      rw [𝔤.heatOp_phiMap hH (d.2.2.1 x) Rb
        (fun u h => ⟨adjoint_eq_of_symm (hR u h).1, (hR u h).2.2⟩) hR0, hG x κ]
    simp only [hheat]
    refine le_of_eq_of_le ?_ (hTst x κ₁ κ₂ hab hg)
    unfold tst
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    rw [norm_sq_testRaw_fLab hTA 𝔤.base (hR _ ⟨hab1, hab⟩).1, (hR _ ⟨hab1, hab⟩).2.2]

end Geom

end CommunicationComplexity.SubpolyRank.Construct.Append
