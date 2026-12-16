import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins

/-!
# Hypothesis (ii) on a good cycle: general facts

General facts used by the proof of `SecondHyp` (Luo §4.6, lines 815–827), in the coordinates of
`Construct/Poly.lean` and `Construct/Maps.lean`.

* `R ⊗ I` (`tensIdL`) acts column by column (`tensIdL_apply`), so it has norm at most `‖R‖`
  (`norm_tensIdL_apply_le`) and kills `m ⊗ e` when `R` kills `m` (`tensIdL_tensE`).
* The coordinates `p_ν(z) = √(|ν|!/ν!) z^ν` are homogeneous (`pmon_smul`) and multiply as
  `p_ν p_μ = mulCoef ν μ · p_{ν+μ}` (`pmon_mul`), with `mulCoef ν μ² ≤ 2^{|ν|+|μ|}`
  (`mulCoef_sq_le`).
* The damping `d_l = 8^{-l}/(1+l)` is positive and at most `8^{-l}`.
* Membership in `monSet` (`mem_monSet_iff`, `mem_monSet_of`), additivity of degree and grade.
* `ext0 w ν`: the coefficient of the monomial `ν` in `w`, zero if `ν` is not an index of `w`
  (the zero extension of line 526, as a function of the monomial). A vector in the span of
  evaluations is a combination of them (`exists_eq_sum_evalV`), so its coefficients are the same
  combinations of the values `p_ν(z_i)` (`ext0_sum_evalV`).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Second

open Heat Finset
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-! ### Matrices and `R ⊗ I` -/

theorem matCLM_apply {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (M : Matrix β α ℝ) (x : EuclideanSpace ℝ α) (b : β) :
    matCLM M x b = ∑ a, M b a * x a := rfl

theorem apply_eq_sum_ent {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) (x : EuclideanSpace ℝ α) (b : β) :
    F x b = ∑ a, ent F b a * x a := by
  conv_lhs => rw [← (EuclideanSpace.basisFun α ℝ).sum_repr x]
  simp [map_sum, ent, mul_comm]

/-- The column of `y ∈ ℝ^{μ × ω}` at `o ∈ ω`. -/
noncomputable def col {μ ω : Type*} (y : EuclideanSpace ℝ (μ × ω)) (o : ω) :
    EuclideanSpace ℝ μ :=
  WithLp.toLp 2 fun ν => y (ν, o)

/-- `m ⊗ e ∈ ℝ^{μ × ω}`. -/
noncomputable def tensE {μ ω : Type*} (m : EuclideanSpace ℝ μ) (e : ω → ℝ) :
    EuclideanSpace ℝ (μ × ω) :=
  WithLp.toLp 2 fun q => m q.1 * e q.2

section TensIdL

variable {μ ω : Type*} [Fintype μ] [DecidableEq μ] [Fintype ω] [DecidableEq ω]

/-- `R ⊗ I` acts on each column. -/
theorem tensIdL_apply (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)
    (y : EuclideanSpace ℝ (μ × ω)) (q : μ × ω) :
    tensIdL R y q = R (col y q.2) q.1 := by
  rw [apply_eq_sum_ent R]
  unfold tensIdL
  rw [matCLM_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun ν _ => ?_
  simp [col, Matrix.of_apply, mul_ite, ite_mul, eq_comm]

theorem norm_tensIdL_apply_le (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)
    (y : EuclideanSpace ℝ (μ × ω)) : ‖tensIdL R y‖ ≤ ‖R‖ * ‖y‖ := by
  have h1 : ‖tensIdL R y‖ ^ 2 = ∑ o, ‖R (col y o)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun o _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_congr rfl fun ν _ => by rw [tensIdL_apply]
  have h2 : ‖y‖ ^ 2 = ∑ o, ‖col y o‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun o _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have h3 : ‖tensIdL R y‖ ^ 2 ≤ (‖R‖ * ‖y‖) ^ 2 := by
    rw [h1, mul_pow, h2, mul_sum]
    refine sum_le_sum fun o _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

theorem tensIdL_tensE (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ)
    (m : EuclideanSpace ℝ μ) (e : ω → ℝ) : tensIdL R (tensE m e) = tensE (R m) e := by
  ext q
  rw [tensIdL_apply]
  have h : col (tensE m e) q.2 = e q.2 • m := by
    ext ν
    simp [col, tensE, mul_comm]
  rw [h, map_smul]
  simp [tensE, mul_comm]

end TensIdL

/-! ### Degree, grade and the monomial sets -/

omit [DecidableEq τ] in
theorem mdeg_add (ν μ : τ → ℕ) : mdeg (ν + μ) = mdeg ν + mdeg μ := by
  simp [mdeg, sum_add_distrib]

omit [DecidableEq τ] in
theorem mgrade_add (gr ν μ : τ → ℕ) : mgrade gr (ν + μ) = mgrade gr ν + mgrade gr μ := by
  simp [mgrade, mul_add, sum_add_distrib]

theorem mem_monSet_iff {gr : τ → ℕ} {S : Finset τ} {b : ℕ} {ν : τ → ℕ} :
    ν ∈ monSet gr S b ↔
      (∀ i, i ∉ S → ν i = 0) ∧ (∀ i, ν i ≤ b) ∧ 0 < mdeg ν ∧ mgrade gr ν ≤ b := by
  unfold monSet
  simp only [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, fun i => ?_, h2, h3⟩
    · have h := h1 i
      simpa [hi] using h
    · have h := h1 i
      split_ifs at h with hi
      · exact Nat.lt_succ_iff.mp (mem_range.mp h)
      · rw [mem_singleton] at h
        omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => ?_, h3, h4⟩
    split_ifs with hi
    · exact mem_range.mpr (Nat.lt_succ_of_le (h2 i))
    · simp [h1 i hi]

omit [DecidableEq τ] in
theorem le_mgrade {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) (ν : τ → ℕ) (i : τ) :
    ν i ≤ mgrade gr ν :=
  calc ν i ≤ gr i * ν i := Nat.le_mul_of_pos_left _ (hgr i)
    _ ≤ mgrade gr ν :=
      single_le_sum (f := fun j => gr j * ν j) (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- With grades at least one, the box condition of `monSet` follows from the grade bound. -/
theorem mem_monSet_of {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) {S : Finset τ} {b : ℕ}
    {ν : τ → ℕ} (h1 : ∀ i, i ∉ S → ν i = 0) (h2 : 0 < mdeg ν) (h3 : mgrade gr ν ≤ b) :
    ν ∈ monSet gr S b :=
  mem_monSet_iff.mpr ⟨h1, fun i => (le_mgrade hgr ν i).trans h3, h2, h3⟩

theorem monSet_mono {gr : τ → ℕ} {S S' : Finset τ} {b b' : ℕ} (hS : S ⊆ S') (hb : b ≤ b') :
    monSet gr S b ⊆ monSet gr S' b' := by
  intro ν hν
  obtain ⟨h1, h2, h3, h4⟩ := mem_monSet_iff.mp hν
  exact mem_monSet_iff.mpr ⟨fun i hi => h1 i fun h => hi (hS h), fun i => (h2 i).trans hb, h3,
    h4.trans hb⟩

theorem mdeg_pos_of_mem {gr : τ → ℕ} {S : Finset τ} {b : ℕ} {ν : τ → ℕ}
    (h : ν ∈ monSet gr S b) : 0 < mdeg ν :=
  (mem_monSet_iff.mp h).2.2.1

theorem mgrade_le_of_support {gr : τ → ℕ} {S : Finset τ} {B : ℕ} (hS : ∀ v ∈ S, gr v ≤ B)
    {ν : τ → ℕ} (h : ∀ i, i ∉ S → ν i = 0) : mgrade gr ν ≤ B * mdeg ν := by
  unfold mgrade mdeg
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · exact Nat.mul_le_mul_right _ (hS i hi)
  · simp [h i hi]

/-! ### The coordinates `p_ν` -/

omit [DecidableEq τ] in
theorem mfact_pos (ν : τ → ℕ) : 0 < mfact ν :=
  prod_pos fun _ _ => Nat.factorial_pos _

omit [DecidableEq τ] in
theorem pmon_zero (z : EuclideanSpace ℝ τ) : pmon (0 : τ → ℕ) z = 1 := by
  simp [pmon, mdeg, mfact]

omit [DecidableEq τ] in
/-- `p_ν(c z) = c^{|ν|} p_ν(z)`. -/
theorem pmon_smul (ν : τ → ℕ) (c : ℝ) (z : EuclideanSpace ℝ τ) :
    pmon ν (c • z) = c ^ mdeg ν * pmon ν z := by
  unfold pmon mdeg
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  ring

omit [DecidableEq τ] in
/-- `p_ν p_μ = mulCoef ν μ · p_{ν+μ}`. -/
theorem pmon_mul (ν μ : τ → ℕ) (z : EuclideanSpace ℝ τ) :
    pmon ν z * pmon μ z = mulCoef ν μ * pmon (ν + μ) z := by
  unfold pmon mulCoef
  have hprod : ∏ i, z i ^ (ν + μ) i = (∏ i, z i ^ ν i) * ∏ i, z i ^ μ i := by
    rw [← prod_mul_distrib]
    simp [pow_add]
  rw [hprod]
  have hfν : (0 : ℝ) < mfact ν := by exact_mod_cast mfact_pos ν
  have hfμ : (0 : ℝ) < mfact μ := by exact_mod_cast mfact_pos μ
  have hfνμ : (0 : ℝ) < mfact (ν + μ) := by exact_mod_cast mfact_pos (ν + μ)
  have hdν : (0 : ℝ) < (mdeg ν).factorial := by exact_mod_cast Nat.factorial_pos _
  have hdμ : (0 : ℝ) < (mdeg μ).factorial := by exact_mod_cast Nat.factorial_pos _
  have hdνμ : (0 : ℝ) < (mdeg (ν + μ)).factorial := by exact_mod_cast Nat.factorial_pos _
  have key : Real.sqrt ((mdeg ν).factorial / mfact ν) * Real.sqrt ((mdeg μ).factorial / mfact μ) =
      Real.sqrt ((mdeg ν).factorial * (mdeg μ).factorial * mfact (ν + μ) /
        (mfact ν * mfact μ * (mdeg (ν + μ)).factorial)) *
      Real.sqrt ((mdeg (ν + μ)).factorial / mfact (ν + μ)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  calc _ = (Real.sqrt ((mdeg ν).factorial / mfact ν) * Real.sqrt ((mdeg μ).factorial / mfact μ)) *
          ((∏ i, z i ^ ν i) * ∏ i, z i ^ μ i) := by ring
    _ = _ := by rw [key]; ring

omit [DecidableEq τ] in
theorem mulCoef_nonneg (ν μ : τ → ℕ) : 0 ≤ mulCoef ν μ := Real.sqrt_nonneg _

/-- `(a + b)! ≤ 2^{a+b} a! b!`. -/
theorem factorial_add_le (a b : ℕ) :
    (a + b).factorial ≤ 2 ^ (a + b) * (a.factorial * b.factorial) := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial a b, mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

omit [DecidableEq τ] in
theorem mfact_add_le (ν μ : τ → ℕ) :
    mfact (ν + μ) ≤ 2 ^ mdeg (ν + μ) * (mfact ν * mfact μ) := by
  unfold mfact mdeg
  calc ∏ i, ((ν + μ) i).factorial ≤ ∏ i, 2 ^ (ν + μ) i * ((ν i).factorial * (μ i).factorial) :=
        prod_le_prod fun i _ => factorial_add_le (ν i) (μ i)
    _ = 2 ^ (∑ i, (ν + μ) i) * ((∏ i, (ν i).factorial) * ∏ i, (μ i).factorial) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_mul_distrib]

omit [DecidableEq τ] in
/-- `mulCoef ν μ² ≤ 2^{|ν+μ|}`. -/
theorem mulCoef_sq_le (ν μ : τ → ℕ) : mulCoef ν μ ^ 2 ≤ 2 ^ mdeg (ν + μ) := by
  unfold mulCoef
  rw [Real.sq_sqrt (by positivity)]
  have hfν : (0 : ℝ) < mfact ν := by exact_mod_cast mfact_pos ν
  have hfμ : (0 : ℝ) < mfact μ := by exact_mod_cast mfact_pos μ
  have hdνμ : (0 : ℝ) < (mdeg (ν + μ)).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ (by positivity)]
  have h1 : (mdeg ν).factorial * (mdeg μ).factorial ≤ (mdeg (ν + μ)).factorial := by
    rw [mdeg_add]
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have h2 := mfact_add_le ν μ
  have h3 : (mdeg ν).factorial * (mdeg μ).factorial * mfact (ν + μ) ≤
      2 ^ mdeg (ν + μ) * (mfact ν * mfact μ * (mdeg (ν + μ)).factorial) := by
    calc (mdeg ν).factorial * (mdeg μ).factorial * mfact (ν + μ)
        ≤ (mdeg (ν + μ)).factorial * (2 ^ mdeg (ν + μ) * (mfact ν * mfact μ)) :=
          Nat.mul_le_mul h1 h2
      _ = 2 ^ mdeg (ν + μ) * (mfact ν * mfact μ * (mdeg (ν + μ)).factorial) := by ring
  exact_mod_cast h3

/-! ### The damping and the moment weight -/

theorem damp_pos (l : ℕ) : 0 < damp l := by
  unfold damp
  positivity

theorem damp_le (l : ℕ) : damp l ≤ ((8 : ℝ) ^ l)⁻¹ := by
  unfold damp
  exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])

theorem damp_le_one (l : ℕ) : damp l ≤ 1 :=
  (damp_le l).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

theorem mw_one_pos : 0 < mw 1 := by
  unfold mw
  norm_num

theorem mw_one_le : mw 1 ≤ 8⁻¹ := by
  unfold mw
  norm_num

omit [DecidableEq τ] in
/-- The weight of a matrix entry of the order-one map: `(β^a d_b mulCoef)² ≤ 32^{-(a+b)}`. -/
theorem coef_sq_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 8⁻¹) (ν μ : τ → ℕ) :
    (β ^ mdeg ν * damp (mdeg μ) * mulCoef ν μ) ^ 2 ≤ ((32 : ℝ) ^ mdeg (ν + μ))⁻¹ := by
  have hb : β ^ mdeg ν ≤ ((8 : ℝ) ^ mdeg ν)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ hβ0 hβ _
  have h1 : β ^ mdeg ν * damp (mdeg μ) ≤ ((8 : ℝ) ^ mdeg ν)⁻¹ * ((8 : ℝ) ^ mdeg μ)⁻¹ :=
    mul_le_mul hb (damp_le _) (damp_pos _).le (by positivity)
  have h2 : (β ^ mdeg ν * damp (mdeg μ)) ^ 2 ≤ ((64 : ℝ) ^ mdeg (ν + μ))⁻¹ := by
    calc (β ^ mdeg ν * damp (mdeg μ)) ^ 2
        ≤ (((8 : ℝ) ^ mdeg ν)⁻¹ * ((8 : ℝ) ^ mdeg μ)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg hβ0 _) (damp_pos _).le) h1 2
      _ = ((64 : ℝ) ^ mdeg (ν + μ))⁻¹ := by
          rw [mdeg_add, ← mul_inv, inv_pow, ← pow_add, ← pow_mul,
            show (64 : ℝ) = 8 ^ 2 by norm_num, ← pow_mul, mul_comm (mdeg ν + mdeg μ) 2]
  rw [mul_pow]
  calc (β ^ mdeg ν * damp (mdeg μ)) ^ 2 * mulCoef ν μ ^ 2
      ≤ ((64 : ℝ) ^ mdeg (ν + μ))⁻¹ * 2 ^ mdeg (ν + μ) :=
        mul_le_mul h2 (mulCoef_sq_le ν μ) (sq_nonneg _) (by positivity)
    _ = ((32 : ℝ) ^ mdeg (ν + μ))⁻¹ := by
        rw [show (64 : ℝ) = 32 * 2 by norm_num, mul_pow]
        field_simp

/-! ### Coefficients of a minimal fit -/

/-- The coefficient of the monomial `ν` in `w`, and `0` if `ν` is not an index of `w`. -/
noncomputable def ext0 {gr : τ → ℕ} {S : Finset τ} {b : ℕ} (w : EuclideanSpace ℝ (Mon gr S b))
    (ν : τ → ℕ) : ℝ :=
  if h : ν ∈ monSet gr S b then w ⟨ν, h⟩ else 0

variable {gr : τ → ℕ} {S : Finset τ} {b : ℕ}

theorem ext0_of_mem (w : EuclideanSpace ℝ (Mon gr S b)) (ν : Mon gr S b) : ext0 w ν.1 = w ν := by
  simp [ext0, ν.2]

theorem ext0_of_not_mem (w : EuclideanSpace ℝ (Mon gr S b)) {ν : τ → ℕ}
    (h : ν ∉ monSet gr S b) : ext0 w ν = 0 := by
  simp [ext0, h]

theorem transfer_apply {S' : Finset τ} {b' : ℕ} (w : EuclideanSpace ℝ (Mon gr S b))
    (ν : Mon gr S' b') : transfer w ν = ext0 w ν.1 := rfl

theorem ext0_smul (c : ℝ) (w : EuclideanSpace ℝ (Mon gr S b)) (ν : τ → ℕ) :
    ext0 (c • w) ν = c * ext0 w ν := by
  unfold ext0
  split_ifs <;> simp

/-- `‖w‖² = ∑_ν w_ν²`, as a sum over the monomials. -/
theorem sum_ext0_sq (w : EuclideanSpace ℝ (Mon gr S b)) :
    ∑ ν ∈ monSet gr S b, ext0 w ν ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort]
  exact sum_congr rfl fun ν _ => by rw [ext0_of_mem]

/-- The sum of `ext0 w ν ^ 2` over any finite set of monomials containing those of `w`. -/
theorem sum_ext0_sq_of_subset (w : EuclideanSpace ℝ (Mon gr S b)) {T : Finset (τ → ℕ)}
    (hT : monSet gr S b ⊆ T) : ∑ ν ∈ T, ext0 w ν ^ 2 = ‖w‖ ^ 2 := by
  rw [← sum_ext0_sq, sum_subset hT]
  intro ν _ hν
  rw [ext0_of_not_mem w hν]
  ring

/-- A vector in the span of evaluation vectors is a combination of them. -/
theorem exists_eq_sum_evalV {X : Type*} [Fintype X] {z : X → EuclideanSpace ℝ τ}
    {w : EuclideanSpace ℝ (Mon gr S b)}
    (hw : w ∈ Submodule.span ℝ (Set.range fun i => evalV gr S b (z i))) :
    ∃ c : X → ℝ, w = ∑ i, c i • evalV gr S b (z i) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  exact ⟨c, hc.symm⟩

theorem ext0_sum_evalV {X : Type*} [Fintype X] (z : X → EuclideanSpace ℝ τ) (c : X → ℝ)
    {ν : τ → ℕ} (hν : ν ∈ monSet gr S b) :
    ext0 (∑ i, c i • evalV gr S b (z i)) ν = ∑ i, c i * pmon ν (z i) := by
  simp [ext0, hν, evalV, WithLp.ofLp_sum, Finset.sum_apply]

end CommunicationComplexity.SubpolyRank.Construct.Second
