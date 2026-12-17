import CommunicationComplexity.Bounds.SubpolyRank.Construct.Poly

/-!
# Common facts about monomials, their coefficients and the damping (§4.1, §4.3)

Elementary facts about the graded monomials of `Construct/Poly.lean` (Luo §4.1, lines 510–511)
and the damping `d_l = 8^{-l}/(1 + l)` of §4.3 (line 582), shared by the files of the
construction. Each was proved more than once before the consolidation pass of milestone 6.

* Degrees and grades: `mdeg_add`, `mdeg_zero`, `mdeg_sum`, `mdeg_mono`, `mdeg_sub`,
  `mdeg_pos_of_ne_zero`, `mgrade_add`, `mgrade_mono`;
* factorials: `mfact_pos`, `mfact_zero`, `mfact_add_le` (`(ν + μ)! ≤ 2^{|ν+μ|} ν! μ!`);
* the sets `monSet`: `mdeg_pos_of_mem`, `mem_monSet_of` (with grades at least one, the box
  condition follows from the grade bound), `monSet_mono`;
* the coordinates `p_ν`: `pmon_congr`, `pmon_smul` (`p_ν(c z) = c^{|ν|} p_ν(z)`), `pmon_mul`
  (`p_ν p_μ = mulCoef ν μ · p_{ν+μ}`);
* the coefficients: `mulCoef_nonneg`, `mulCoef_zero_left`, `mulCoef_zero_right`, `splitCoef_one`;
* the damping: `damp_pos`, `damp_zero`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

variable {τ : Type} [Fintype τ]

/-! ### Degrees, grades and factorials -/

theorem mdeg_add (μ ν : τ → ℕ) : mdeg (μ + ν) = mdeg μ + mdeg ν := by
  simp only [mdeg, Pi.add_apply, Finset.sum_add_distrib]

@[simp] theorem mdeg_zero : mdeg (0 : τ → ℕ) = 0 := by simp [mdeg]

theorem mdeg_sum {ι : Type*} (s : Finset ι) (f : ι → τ → ℕ) :
    mdeg (∑ k ∈ s, f k) = ∑ k ∈ s, mdeg (f k) := by
  simp only [mdeg, Finset.sum_apply]
  exact Finset.sum_comm

theorem mdeg_mono {ν μ : τ → ℕ} (h : ν ≤ μ) : mdeg ν ≤ mdeg μ :=
  Finset.sum_le_sum fun i _ => h i

/-- `mdeg (μ - ν) = mdeg μ - mdeg ν` for `ν ≤ μ`. -/
theorem mdeg_sub {ν μ : τ → ℕ} (h : ν ≤ μ) : mdeg (μ - ν) = mdeg μ - mdeg ν := by
  have h1 : mdeg (μ - ν + ν) = mdeg μ := by
    congr 1
    funext i
    exact Nat.sub_add_cancel (h i)
  rw [mdeg_add] at h1
  omega

theorem mdeg_pos_of_ne_zero {μ : τ → ℕ} (h : μ ≠ 0) : 0 < mdeg μ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i))

theorem mgrade_add (gr ν μ : τ → ℕ) : mgrade gr (ν + μ) = mgrade gr ν + mgrade gr μ := by
  simp [mgrade, mul_add, Finset.sum_add_distrib]

theorem mgrade_mono (gr : τ → ℕ) {ν μ : τ → ℕ} (h : ν ≤ μ) : mgrade gr ν ≤ mgrade gr μ :=
  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

theorem mfact_pos (ν : τ → ℕ) : 0 < mfact ν :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

@[simp] theorem mfact_zero : mfact (0 : τ → ℕ) = 1 := by simp [mfact]

/-- `(ν + μ)! ≤ 2^{|ν+μ|} ν! μ!`. -/
theorem mfact_add_le (ν μ : τ → ℕ) : mfact (ν + μ) ≤ 2 ^ mdeg (ν + μ) * (mfact ν * mfact μ) := by
  unfold mfact mdeg
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [Pi.add_apply, ← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (ν i) (μ i)),
    Nat.add_sub_cancel_left, mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

/-! ### The sets `monSet` -/

section Dec

variable [DecidableEq τ]

theorem mdeg_pos_of_mem {gr : τ → ℕ} {S : Finset τ} {b : ℕ} {ν : τ → ℕ}
    (h : ν ∈ monSet gr S b) : 0 < mdeg ν :=
  (Finset.mem_filter.1 h).2.1

/-- With grades at least one, the box condition of `monSet` follows from the grade bound. -/
theorem mem_monSet_of {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) {S : Finset τ} {b : ℕ}
    {ν : τ → ℕ} (h1 : ∀ i, i ∉ S → ν i = 0) (h2 : 0 < mdeg ν) (h3 : mgrade gr ν ≤ b) :
    ν ∈ monSet gr S b := by
  simp only [monSet, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => ?_, h2, h3⟩
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, Finset.mem_range]
    have hle : gr i * ν i ≤ mgrade gr ν :=
      Finset.single_le_sum (f := fun j => gr j * ν j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hν : ν i ≤ gr i * ν i := Nat.le_mul_of_pos_left _ (hgr i)
    omega
  · rw [ite_eq_right hi, h1 i hi]
    exact Finset.mem_singleton_self 0

theorem monSet_mono {gr : τ → ℕ} {S S' : Finset τ} {b b' : ℕ} (hS : S ⊆ S') (hb : b ≤ b') :
    monSet gr S b ⊆ monSet gr S' b' := by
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

end Dec

/-! ### The coordinates `p_ν` and the coefficients -/

theorem pmon_congr {ν : τ → ℕ} {z z' : EuclideanSpace ℝ τ} (h : ∀ v, ν v ≠ 0 → z v = z' v) :
    pmon ν z = pmon ν z' := by
  unfold pmon
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : ν v = 0
  · rw [hv, pow_zero, pow_zero]
  · rw [h v hv]

/-- `p_ν(c z) = c^{|ν|} p_ν(z)`. -/
theorem pmon_smul (ν : τ → ℕ) (c : ℝ) (z : EuclideanSpace ℝ τ) :
    pmon ν (c • z) = c ^ mdeg ν * pmon ν z := by
  unfold pmon mdeg
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

/-- `p_ν p_μ = mulCoef ν μ · p_{ν+μ}`. -/
theorem pmon_mul (ν μ : τ → ℕ) (z : EuclideanSpace ℝ τ) :
    pmon ν z * pmon μ z = mulCoef ν μ * pmon (ν + μ) z := by
  unfold pmon mulCoef
  have hprod : ∏ i, z i ^ (ν + μ) i = (∏ i, z i ^ ν i) * ∏ i, z i ^ μ i := by
    rw [← Finset.prod_mul_distrib]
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

theorem mulCoef_nonneg (ν μ : τ → ℕ) : 0 ≤ mulCoef ν μ := Real.sqrt_nonneg _

theorem mulCoef_zero_left (μ : τ → ℕ) : mulCoef 0 μ = 1 := by
  have h1 : ((mdeg μ).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (mfact μ : ℝ) ≠ 0 := by have := mfact_pos μ; positivity
  rw [mulCoef, zero_add, mdeg_zero, mfact_zero]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [Real.sqrt_eq_one, div_eq_one_iff_eq (mul_ne_zero h2 h1), mul_comm]

@[simp] theorem mulCoef_zero_right (ν : τ → ℕ) : mulCoef ν 0 = 1 := by
  have h1 : ((mdeg ν).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (mfact ν : ℝ) ≠ 0 := by have := mfact_pos ν; positivity
  rw [mulCoef, add_zero, mdeg_zero, mfact_zero]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [Real.sqrt_eq_one, div_eq_one_iff_eq (mul_ne_zero h2 h1), mul_comm]

/-- `splitCoef ν (ν) = 1` for one slot. -/
theorem splitCoef_one (ν : τ → ℕ) (κ : Fin 1 → τ → ℕ) (h : κ 0 = ν) : splitCoef ν κ = 1 := by
  have h1 : ((mdeg ν).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (mfact ν : ℝ) ≠ 0 := by have := mfact_pos ν; positivity
  rw [splitCoef, Fin.prod_univ_one, Fin.prod_univ_one, h, Real.sqrt_eq_one,
    div_eq_one_iff_eq (mul_ne_zero h2 h1)]
  ring

/-! ### The damping -/

theorem damp_pos (l : ℕ) : 0 < damp l := by
  unfold damp
  positivity

@[simp] theorem damp_zero : damp 0 = 1 := by simp [damp]

end CommunicationComplexity.SubpolyRank.Construct
