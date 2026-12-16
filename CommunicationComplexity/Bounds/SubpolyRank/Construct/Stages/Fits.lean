import CommunicationComplexity.Bounds.SubpolyRank.Construct.Cycle

/-!
# Minimal fits: existence, uniqueness, Pythagoras, zero extension and rescaling (§4.1)

The facts about the minimal fits of Luo §4.1 (lines 515–530) that the stage process uses.

* `Fits`: `w` interpolates the targets `c` at the points `z` (the first half of `IsMinFit`);
* `isMinFit_unique`, `exists_isMinFit`: the minimal fit is unique, and it exists as soon as some
  coefficient vector interpolates (it is the orthogonal projection of that vector onto the span
  of the evaluations, line 527);
* `IsMinFit.norm_sq_add`: Pythagoras, `‖w‖² + ‖w₀ - w‖² = ‖w₀‖²` for the minimal fit `w` and
  any interpolating `w₀` ("the squared change equals the drop in squared norm", line 529);
* `mfit`: the minimal fit as a function (the chosen one when it exists, `0` otherwise; it is only
  used where it exists), with `mfit_spec`, `mfit_eq`, `norm_mfit_le`, `norm_mfit_sq_add`;
* `evalV_congr`, `mfit_congr`: evaluations on a variable set `S` only see the coordinates in `S`;
* `fits_transfer`, `norm_transfer`: appending variables or raising the grade bound preserves
  every fit by zero extension (line 526);
* `rescale`, `fits_rescale`, `norm_rescale_le`: from the stage scale `t' = R t` to `t`, degree `l`
  gains the factor `R^{E-l}` (lines 523–524); here bounded by `R^E` (no constant term is needed);
* `linv`: a vector supported on the image of an injective map, used for the initial points and
  the linear fit of the first stage.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Stages

open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-! ### Inner products in coordinates -/

theorem inner_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

theorem norm_sq_eq_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

/-- A vector orthogonal to every generator is orthogonal to their span. -/
theorem inner_eq_zero_of_mem_span {X : Type*} [Fintype X] {ι : Type*} [Fintype ι]
    (e : X → EuclideanSpace ℝ ι) {d w : EuclideanSpace ℝ ι} (hd : ∀ i, ⟪d, e i⟫_ℝ = 0)
    (hw : w ∈ Submodule.span ℝ (Set.range e)) : ⟪d, w⟫_ℝ = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
  rw [inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_smul_right, hd i, mul_zero]

/-! ### Minimal fits -/

section MinFit

variable {X : Type*} (gr : τ → ℕ) (S : Finset τ) (b : ℕ)

/-- `w` interpolates the targets `c` at the points `z`. -/
def Fits (z : X → EuclideanSpace ℝ τ) (c : X → ℝ) (w : EuclideanSpace ℝ (Mon gr S b)) : Prop :=
  ∀ i, ⟪w, evalV gr S b (z i)⟫_ℝ = c i

variable {gr S b}

theorem IsMinFit.fits {z : X → EuclideanSpace ℝ τ} {c : X → ℝ}
    {w : EuclideanSpace ℝ (Mon gr S b)} (h : IsMinFit gr S b z c w) : Fits gr S b z c w := h.1

/-- **Uniqueness of the minimal fit.** -/
theorem isMinFit_unique [Fintype X] {z : X → EuclideanSpace ℝ τ} {c : X → ℝ}
    {w₁ w₂ : EuclideanSpace ℝ (Mon gr S b)} (h₁ : IsMinFit gr S b z c w₁)
    (h₂ : IsMinFit gr S b z c w₂) : w₁ = w₂ := by
  have hd : ∀ i, ⟪w₁ - w₂, evalV gr S b (z i)⟫_ℝ = 0 := fun i => by
    rw [inner_sub_left, h₁.1 i, h₂.1 i, sub_self]
  have hmem : w₁ - w₂ ∈ Submodule.span ℝ (Set.range fun i => evalV gr S b (z i)) :=
    Submodule.sub_mem _ h₁.2 h₂.2
  have h0 := inner_eq_zero_of_mem_span _ hd hmem
  rw [inner_self_eq_zero, sub_eq_zero] at h0
  exact h0

/-- **Pythagoras** for the minimal fit `w` and any interpolating `w₀` (line 529). -/
theorem IsMinFit.norm_sq_add [Fintype X] {z : X → EuclideanSpace ℝ τ} {c : X → ℝ}
    {w w₀ : EuclideanSpace ℝ (Mon gr S b)} (h : IsMinFit gr S b z c w)
    (h₀ : Fits gr S b z c w₀) : ‖w‖ ^ 2 + ‖w₀ - w‖ ^ 2 = ‖w₀‖ ^ 2 := by
  have hd : ∀ i, ⟪w₀ - w, evalV gr S b (z i)⟫_ℝ = 0 := fun i => by
    rw [inner_sub_left, h₀ i, h.1 i, sub_self]
  have h0 : ⟪w, w₀ - w⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_eq_zero_of_mem_span _ hd h.2
  have := norm_add_sq_real w (w₀ - w)
  rw [add_sub_cancel, h0, mul_zero, add_zero] at this
  exact this.symm

/-- **Existence of the minimal fit** when some vector interpolates: the orthogonal projection onto
the span of the evaluations (line 527). -/
theorem exists_isMinFit {z : X → EuclideanSpace ℝ τ} {c : X → ℝ}
    {w₀ : EuclideanSpace ℝ (Mon gr S b)} (h₀ : Fits gr S b z c w₀) :
    ∃ w, IsMinFit gr S b z c w := by
  set K := Submodule.span ℝ (Set.range fun i => evalV gr S b (z i))
  refine ⟨K.starProjection w₀, fun i => ?_, K.starProjection_apply_mem w₀⟩
  have h1 := K.starProjection_inner_eq_zero w₀ (evalV gr S b (z i))
    (Submodule.subset_span ⟨i, rfl⟩)
  rw [inner_sub_left, h₀ i] at h1
  linarith

variable (gr S b)

open Classical in
/-- The minimal fit: the chosen one when it exists, `0` otherwise (used only where it exists). -/
noncomputable def mfit (z : X → EuclideanSpace ℝ τ) (c : X → ℝ) :
    EuclideanSpace ℝ (Mon gr S b) :=
  if h : ∃ w, IsMinFit gr S b z c w then h.choose else 0

variable {gr S b}

theorem mfit_spec {z : X → EuclideanSpace ℝ τ} {c : X → ℝ} (h : ∃ w, IsMinFit gr S b z c w) :
    IsMinFit gr S b z c (mfit gr S b z c) := by
  classical
  unfold mfit
  rw [dite_eq_left h]
  exact h.choose_spec

theorem mfit_eq [Fintype X] {z : X → EuclideanSpace ℝ τ} {c : X → ℝ} {w : EuclideanSpace ℝ (Mon gr S b)}
    (h : IsMinFit gr S b z c w) : mfit gr S b z c = w :=
  isMinFit_unique (mfit_spec ⟨w, h⟩) h

theorem isMinFit_mfit_of_fits {z : X → EuclideanSpace ℝ τ} {c : X → ℝ}
    {w₀ : EuclideanSpace ℝ (Mon gr S b)} (h₀ : Fits gr S b z c w₀) :
    IsMinFit gr S b z c (mfit gr S b z c) :=
  mfit_spec (exists_isMinFit h₀)

theorem norm_mfit_sq_add [Fintype X] {z : X → EuclideanSpace ℝ τ} {c : X → ℝ}
    {w₀ : EuclideanSpace ℝ (Mon gr S b)} (h₀ : Fits gr S b z c w₀) :
    ‖mfit gr S b z c‖ ^ 2 + ‖w₀ - mfit gr S b z c‖ ^ 2 = ‖w₀‖ ^ 2 :=
  IsMinFit.norm_sq_add (isMinFit_mfit_of_fits h₀) h₀

/-- The minimal fit has the least norm among interpolating vectors. -/
theorem norm_mfit_le [Fintype X] {z : X → EuclideanSpace ℝ τ} {c : X → ℝ}
    {w₀ : EuclideanSpace ℝ (Mon gr S b)} (h₀ : Fits gr S b z c w₀) :
    ‖mfit gr S b z c‖ ≤ ‖w₀‖ := by
  have h := norm_mfit_sq_add h₀
  have h1 : ‖mfit gr S b z c‖ ^ 2 ≤ ‖w₀‖ ^ 2 := by nlinarith [sq_nonneg ‖w₀ - mfit gr S b z c‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

end MinFit

/-! ### Monomials and evaluations -/

section Mon

variable {gr : τ → ℕ} {S S' : Finset τ} {b b' : ℕ}

theorem eq_zero_of_mem_monSet {ν : τ → ℕ} (hν : ν ∈ monSet gr S b) {v : τ} (hv : v ∉ S) :
    ν v = 0 := by
  unfold monSet at hν
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hν
  have := hν.1 v
  rw [ite_eq_right hv, Finset.mem_singleton] at this
  exact this

theorem mem_of_mem_monSet {ν : τ → ℕ} (hν : ν ∈ monSet gr S b) {v : τ} (hv : ν v ≠ 0) :
    v ∈ S := by
  by_contra h
  exact hv (eq_zero_of_mem_monSet hν h)

theorem monSet_mono (hS : S ⊆ S') (hb : b ≤ b') : monSet gr S b ⊆ monSet gr S' b' := by
  intro ν hν
  unfold monSet at hν ⊢
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hν ⊢
  refine ⟨fun v => ?_, hν.2.1, hν.2.2.trans hb⟩
  have := hν.1 v
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv, Finset.mem_range] at this
    rw [ite_eq_left (hS hv), Finset.mem_range]
    omega
  · rw [ite_eq_right hv, Finset.mem_singleton] at this
    split_ifs
    · rw [Finset.mem_range]; omega
    · rw [Finset.mem_singleton]; exact this

omit [DecidableEq τ] in
theorem pmon_congr {ν : τ → ℕ} {z z' : EuclideanSpace ℝ τ} (h : ∀ v, ν v ≠ 0 → z v = z' v) :
    pmon ν z = pmon ν z' := by
  unfold pmon
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : ν v = 0
  · rw [hv, pow_zero, pow_zero]
  · rw [h v hv]

/-- Evaluations on the variable set `S` only see the coordinates in `S`. -/
theorem evalV_congr {z z' : EuclideanSpace ℝ τ} (h : ∀ v ∈ S, z v = z' v) :
    evalV gr S b z = evalV gr S b z' := by
  unfold evalV
  congr 1
  funext ν
  exact pmon_congr fun v hv => h v (mem_of_mem_monSet ν.2 hv)

omit [DecidableEq τ] in
theorem pmon_smul (a : ℝ) (ν : τ → ℕ) (z : EuclideanSpace ℝ τ) :
    pmon ν (a • z) = a ^ mdeg ν * pmon ν z := by
  unfold pmon mdeg
  have : ∏ i, (a • z) i ^ ν i = a ^ (∑ i, ν i) * ∏ i, z i ^ ν i := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  rw [this]
  ring

/-- `p_{e_v}(z) = z_v` for the linear monomial `e_v`. -/
theorem pmon_single (v : τ) (z : EuclideanSpace ℝ τ) : pmon (Pi.single v 1) z = z v := by
  have hdeg : mdeg (Pi.single v 1 : τ → ℕ) = 1 := by
    unfold mdeg; rw [Finset.sum_pi_single']; simp
  have hfact : mfact (Pi.single v 1 : τ → ℕ) = 1 := by
    unfold mfact
    refine Finset.prod_eq_one fun u _ => ?_
    by_cases hu : u = v
    · subst hu; simp
    · rw [Pi.single_eq_of_ne hu]; rfl
  unfold pmon
  rw [hdeg, hfact, Finset.prod_eq_single v]
  · simp
  · intro u _ hu; rw [Pi.single_eq_of_ne hu, pow_zero]
  · intro h; exact absurd (Finset.mem_univ v) h

/-- The linear monomial `e_v` belongs to `monSet gr S b` when `v ∈ S` and `1 ≤ gr v ≤ b`. -/
theorem single_mem_monSet {v : τ} (hv : v ∈ S) (hg : gr v ≤ b) (hb : 1 ≤ b) :
    (Pi.single v 1 : τ → ℕ) ∈ monSet gr S b := by
  unfold monSet
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun u => ?_, ?_, ?_⟩
  · by_cases hu : u = v
    · subst hu; rw [ite_eq_left hv, Finset.mem_range]; simp; omega
    · rw [Pi.single_eq_of_ne hu]
      split_ifs
      · rw [Finset.mem_range]; omega
      · exact Finset.mem_singleton_self 0
  · unfold mdeg; rw [Finset.sum_pi_single']; simp
  · unfold mgrade
    rw [Finset.sum_eq_single v]
    · simpa using hg
    · intro u _ hu; rw [Pi.single_eq_of_ne hu, mul_zero]
    · intro h; exact absurd (Finset.mem_univ v) h

end Mon

/-! ### Zero extension -/

section Transfer

variable {gr : τ → ℕ} {S S' : Finset τ} {b b' : ℕ}

theorem inner_transfer (hsub : monSet gr S b ⊆ monSet gr S' b')
    (w : EuclideanSpace ℝ (Mon gr S b)) (u : EuclideanSpace ℝ (Mon gr S' b')) :
    ⟪(transfer w : EuclideanSpace ℝ (Mon gr S' b')), u⟫_ℝ =
      ∑ ν : Mon gr S b, w ν * u ⟨ν.1, hsub ν.2⟩ := by
  rw [inner_eq_sum]
  symm
  refine Fintype.sum_of_injective (fun ν : Mon gr S b => (⟨ν.1, hsub ν.2⟩ : Mon gr S' b'))
    (fun ν μ h => Subtype.ext (by simpa using congrArg Subtype.val h)) _ _ ?_ ?_
  · intro μ hμ
    have : μ.1 ∉ monSet gr S b := fun h => hμ ⟨⟨μ.1, h⟩, rfl⟩
    simp [transfer, this]
  · intro ν
    simp [transfer, ν.2]

theorem transfer_apply_of_mem (w : EuclideanSpace ℝ (Mon gr S b)) (μ : Mon gr S' b')
    (h : μ.1 ∈ monSet gr S b) : (transfer w : EuclideanSpace ℝ (Mon gr S' b')) μ = w ⟨μ.1, h⟩ := by
  simp [transfer, h]

theorem norm_transfer (hsub : monSet gr S b ⊆ monSet gr S' b')
    (w : EuclideanSpace ℝ (Mon gr S b)) :
    ‖(transfer w : EuclideanSpace ℝ (Mon gr S' b'))‖ = ‖w‖ := by
  have h1 := inner_transfer hsub w (transfer w)
  have h2 : ∑ ν : Mon gr S b, w ν * (transfer w : EuclideanSpace ℝ (Mon gr S' b'))
      ⟨ν.1, hsub ν.2⟩ = ⟪w, w⟫_ℝ := by
    rw [inner_eq_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp [transfer, ν.2]
  rw [h2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- **Zero extension preserves fits** (line 526): to more variables or a larger grade bound, at
points that agree on the old variables. -/
theorem fits_transfer {X : Type*} [Fintype X] (hsub : monSet gr S b ⊆ monSet gr S' b')
    {z z' : X → EuclideanSpace ℝ τ} (hz : ∀ i, ∀ v ∈ S, z' i v = z i v) {c : X → ℝ}
    {w : EuclideanSpace ℝ (Mon gr S b)} (hw : Fits gr S b z c w) :
    Fits gr S' b' z' c (transfer w) := by
  intro i
  rw [inner_transfer hsub, ← hw i, inner_eq_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  simp only [evalV]
  exact pmon_congr fun v hv => hz i v (mem_of_mem_monSet ν.2 hv)

end Transfer

/-! ### Locality of minimal fits -/

section Congr

variable {X : Type*} [Fintype X] {gr : τ → ℕ} {S : Finset τ} {b : ℕ}

omit [Fintype X] in
theorem isMinFit_congr {z z' : X → EuclideanSpace ℝ τ} (h : ∀ i, ∀ v ∈ S, z i v = z' i v)
    {c : X → ℝ} {w : EuclideanSpace ℝ (Mon gr S b)} :
    IsMinFit gr S b z c w ↔ IsMinFit gr S b z' c w := by
  have he : (fun i => evalV gr S b (z i)) = fun i => evalV gr S b (z' i) :=
    funext fun i => evalV_congr (h i)
  unfold IsMinFit
  rw [he]
  simp only [evalV_congr (h _)]

/-- The minimal fit on `S` only depends on the coordinates of the points in `S`. -/
theorem mfit_congr {z z' : X → EuclideanSpace ℝ τ} (h : ∀ i, ∀ v ∈ S, z i v = z' i v)
    {c : X → ℝ} (hex : ∃ w, IsMinFit gr S b z c w) : mfit gr S b z c = mfit gr S b z' c := by
  have h1 := mfit_spec hex
  have h2 : IsMinFit gr S b z' c (mfit gr S b z c) := (isMinFit_congr h).1 h1
  exact (mfit_eq h2).symm

end Congr

/-! ### Rescaling between stages -/

section Rescale

variable {gr : τ → ℕ} {S : Finset τ} {b : ℕ}

/-- Multiply the degree-`l` coefficients by `ρ^E / ρ^l`: `U(t' z)/t'^E ↦ U(t z)/t^E` for `t' = ρ t`
(lines 523–524). -/
noncomputable def rescale (ρ : ℝ) (E : ℕ) (w : EuclideanSpace ℝ (Mon gr S b)) :
    EuclideanSpace ℝ (Mon gr S b) :=
  WithLp.toLp 2 fun ν => ρ ^ E / ρ ^ mdeg ν.1 * w ν

theorem rescale_apply (ρ : ℝ) (E : ℕ) (w : EuclideanSpace ℝ (Mon gr S b)) (ν : Mon gr S b) :
    rescale ρ E w ν = ρ ^ E / ρ ^ mdeg ν.1 * w ν := rfl

/-- **The rescaled fit** of stage scale `t' = ρ t` fits at stage scale `t`. -/
theorem fits_rescale {X Y : Type*} [Fintype X] {ρ t h γ : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (E : ℕ)
    (p : X → EuclideanSpace ℝ τ) (F : X → Y → ℝ) (x : X) (y : Y)
    {w : EuclideanSpace ℝ (Mon gr S b)}
    (hw : Fits gr S b (stageZ h (ρ * t) p x) (stageTgt γ (ρ * t) E F x y) w) :
    Fits gr S b (stageZ h t p x) (stageTgt γ t E F x y) (rescale ρ E w) := by
  intro i
  have hi := hw i
  rw [inner_eq_sum] at hi ⊢
  have key : ∀ ν : Mon gr S b, rescale ρ E w ν * evalV gr S b (stageZ h t p x i) ν =
      ρ ^ E * (w ν * evalV gr S b (stageZ h (ρ * t) p x i) ν) := by
    intro ν
    simp only [rescale_apply, evalV, stageZ, pmon_smul]
    have h1 : Real.sqrt h / t = ρ * (Real.sqrt h / (ρ * t)) := by
      field_simp
    rw [h1, mul_pow]
    have h2 : ρ ^ mdeg ν.1 ≠ 0 := pow_ne_zero _ hρ.ne'
    field_simp
  rw [Finset.sum_congr rfl fun ν _ => key ν, ← Finset.mul_sum, hi]
  unfold stageTgt
  rw [mul_pow]
  have h3 : ρ ^ E ≠ 0 := pow_ne_zero _ hρ.ne'
  have h4 : t ^ E ≠ 0 := pow_ne_zero _ ht.ne'
  field_simp

theorem norm_rescale_le {ρ : ℝ} (hρ : 1 ≤ ρ) (E : ℕ) (w : EuclideanSpace ℝ (Mon gr S b)) :
    ‖rescale ρ E w‖ ≤ ρ ^ E * ‖w‖ := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : ‖rescale ρ E w‖ ^ 2 ≤ (ρ ^ E * ‖w‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_sum, norm_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    rw [rescale_apply, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h2 : 0 < ρ ^ mdeg ν.1 := pow_pos hρ0 _
    have h3 : ρ ^ E / ρ ^ mdeg ν.1 ≤ ρ ^ E :=
      div_le_self (pow_nonneg hρ0.le _) (one_le_pow₀ hρ)
    have h4 : 0 ≤ ρ ^ E / ρ ^ mdeg ν.1 := div_nonneg (pow_nonneg hρ0.le _) h2.le
    exact pow_le_pow_left₀ h4 h3 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

end Rescale

/-! ### Vectors supported on the image of an injective map -/

section Linv

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The vector with coordinate `a i` at `φ i` and `0` off the image of `φ`. -/
noncomputable def linv (φ : ι → κ) (a : ι → ℝ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun k => ∑ i, if φ i = k then a i else 0

omit [Fintype κ] in
theorem linv_apply (φ : ι → κ) (a : ι → ℝ) (k : κ) :
    linv φ a k = ∑ i, if φ i = k then a i else 0 := rfl

theorem inner_linv (φ : ι → κ) (a : ι → ℝ) (u : EuclideanSpace ℝ κ) :
    ⟪linv φ a, u⟫_ℝ = ∑ i, a i * u (φ i) := by
  rw [inner_eq_sum]
  simp only [linv_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_mul]

omit [Fintype κ] in
theorem linv_apply_self {φ : ι → κ} (hφ : Function.Injective φ) (a : ι → ℝ) (i : ι) :
    linv φ a (φ i) = a i := by
  rw [linv_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; rw [ite_eq_right (fun h => hj (hφ h))]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Fintype κ] in
theorem linv_apply_of_notMem {φ : ι → κ} (a : ι → ℝ) {k : κ} (hk : ∀ i, φ i ≠ k) :
    linv φ a k = 0 := by
  rw [linv_apply]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (hk i)

theorem norm_sq_linv {φ : ι → κ} (hφ : Function.Injective φ) (a : ι → ℝ) :
    ‖linv φ a‖ ^ 2 = ∑ i, a i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_linv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [linv_apply_self hφ, sq]

end Linv

end CommunicationComplexity.SubpolyRank.Construct.Stages
