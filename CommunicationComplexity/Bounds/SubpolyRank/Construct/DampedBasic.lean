import CommunicationComplexity.Bounds.SubpolyRank.Construct.Maps

/-!
# The damped algebra: the monomial form of its structure constants (§4.3)

Luo §4.3 (lines 584–587): "Use the positive-degree base monomials `d_l p_ν` through grade `g₀`
as an orthonormal basis of `V` and adjoin the unit. Multiply by discarding grades above `g₀`.
This is associative because grades cannot decrease." This file puts the structure constants
`dc gr base g` of `Maps.lean` in one uniform form and proves the algebraic axioms of
`Heat.HeatAlg` for them.

* `wt μ₁ μ₂ = d_{|μ₁|} d_{|μ₂|} / d_{|μ₁+μ₂|} · mulCoef μ₁ μ₂`, the coefficient of `e_{μ₁+μ₂}` in
  `e_{μ₁} e_{μ₂}`; `wt 0 μ = 1` (the unit).
* `dc_eq`: `dc a b k = [ν_k = ν_a + ν_b] wt ν_a ν_b` for all `a b k : Option (Fin n)`, where
  `ν = omon` (the unit `none` has the empty monomial `0`).
* `exists_omon_of_le`: the coordinates are closed under taking smaller monomials (grades and
  degrees only grow under addition), so a product that is not discarded has all its partial
  products present too. This is the paper's "grades cannot decrease".
* `wt_assoc`: `wt a b · wt (a+b) c = wt b c · wt a (b+c)`; both sides are
  `d_a d_b d_c / d_{a+b+c} · √(|a|!|b|!|c|!(a+b+c)! / (a!b!c!|a+b+c|!))`.
* `dc_assoc`, `dc_comm`, `dc_unit`, `dc_ideal`: the axioms `assoc`, `comm`, `unit_mul`, `ideal`.

The grade function `gr` may take any values here (no `gr ≥ 1` is needed): the box `ν_i ≤ g` in
`monSet` and the grade bound are both preserved by passing to smaller monomials.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Damped

open Heat

variable {τ : Type} [Fintype τ]

/-! ### Degrees, factorials and the weights -/

theorem mdeg_add (μ ν : τ → ℕ) : mdeg (μ + ν) = mdeg μ + mdeg ν := by
  simp only [mdeg, Pi.add_apply, Finset.sum_add_distrib]

theorem mdeg_zero : mdeg (0 : τ → ℕ) = 0 := by simp [mdeg]

theorem mfact_zero : mfact (0 : τ → ℕ) = 1 := by simp [mfact]

theorem mfact_pos (ν : τ → ℕ) : 0 < mfact ν :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

theorem mfact_cast_ne_zero (ν : τ → ℕ) : (mfact ν : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (mfact_pos ν).ne'

theorem fact_cast_ne_zero (l : ℕ) : (l.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.factorial_pos l).ne'

theorem damp_pos (l : ℕ) : 0 < damp l := by unfold damp; positivity

theorem damp_zero : damp 0 = 1 := by simp [damp]

theorem mdeg_pos_of_ne_zero {μ : τ → ℕ} (h : μ ≠ 0) : 0 < mdeg μ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i))

theorem mulCoef_comm (μ ν : τ → ℕ) : mulCoef μ ν = mulCoef ν μ := by
  unfold mulCoef
  rw [add_comm ν μ]
  congr 1
  ring

theorem mulCoef_zero_left (μ : τ → ℕ) : mulCoef 0 μ = 1 := by
  unfold mulCoef
  rw [zero_add, mdeg_zero, mfact_zero, Nat.factorial_zero]
  have h1 := fact_cast_ne_zero (mdeg μ)
  have h2 := mfact_cast_ne_zero μ
  rw [show ((1 : ℕ) : ℝ) * ((mdeg μ).factorial : ℝ) * (mfact μ : ℝ) /
      ((1 : ℕ) * (mfact μ : ℝ) * ((mdeg μ).factorial : ℝ)) = 1 by field_simp,
    Real.sqrt_one]

/-- The coefficient of `e_{μ₁+μ₂}` in the product `e_{μ₁} e_{μ₂}` in the damped basis. -/
noncomputable def wt (μ₁ μ₂ : τ → ℕ) : ℝ :=
  damp (mdeg μ₁) * damp (mdeg μ₂) / damp (mdeg (μ₁ + μ₂)) * mulCoef μ₁ μ₂

theorem wt_comm (μ ν : τ → ℕ) : wt μ ν = wt ν μ := by
  unfold wt
  rw [add_comm ν μ, mulCoef_comm]
  ring

theorem wt_zero_left (μ : τ → ℕ) : wt 0 μ = 1 := by
  have h := damp_pos (mdeg μ)
  unfold wt
  rw [zero_add, mulCoef_zero_left, mdeg_zero, damp_zero]
  field_simp

theorem wt_zero_right (μ : τ → ℕ) : wt μ 0 = 1 := by
  rw [wt_comm, wt_zero_left]

/-- The symmetric factor `|a|!|b|!|c|!(a+b+c)! / (a!b!c!|a+b+c|!)` of a triple product. -/
noncomputable def symF (a b c : τ → ℕ) : ℝ :=
  (mdeg a).factorial * (mdeg b).factorial * (mdeg c).factorial * (mfact (a + b + c) : ℝ) /
    (mfact a * mfact b * mfact c * (mdeg (a + b + c)).factorial)

theorem mulCoef_mul_mulCoef (a b c : τ → ℕ) :
    mulCoef a b * mulCoef (a + b) c = Real.sqrt (symF a b c) := by
  unfold mulCoef symF
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  have h1 := mfact_cast_ne_zero a
  have h2 := mfact_cast_ne_zero b
  have h3 := mfact_cast_ne_zero c
  have h4 := mfact_cast_ne_zero (a + b)
  have h5 := mfact_cast_ne_zero (a + b + c)
  have h6 := fact_cast_ne_zero (mdeg (a + b))
  have h7 := fact_cast_ne_zero (mdeg (a + b + c))
  field_simp

theorem symF_rotate (a b c : τ → ℕ) : symF b c a = symF a b c := by
  unfold symF
  rw [show b + c + a = a + b + c by abel]
  ring

theorem wt_assoc (a b c : τ → ℕ) : wt a b * wt (a + b) c = wt b c * wt a (b + c) := by
  have hab := damp_pos (mdeg (a + b))
  have hbc := damp_pos (mdeg (b + c))
  have habc := damp_pos (mdeg (a + b + c))
  have e1 : wt a b * wt (a + b) c = damp (mdeg a) * damp (mdeg b) * damp (mdeg c) /
      damp (mdeg (a + b + c)) * (mulCoef a b * mulCoef (a + b) c) := by
    unfold wt
    field_simp
  have e2 : wt b c * wt a (b + c) = damp (mdeg a) * damp (mdeg b) * damp (mdeg c) /
      damp (mdeg (a + b + c)) * (mulCoef b c * mulCoef (b + c) a) := by
    unfold wt
    rw [mulCoef_comm a (b + c), ← add_assoc]
    field_simp
  rw [e1, e2, mulCoef_mul_mulCoef a b c, mulCoef_mul_mulCoef b c a, symF_rotate a b c]

/-! ### The coordinates of `V⁺` as monomials -/

section Mon

variable [DecidableEq τ] (gr : τ → ℕ) (base : Finset τ) (g : ℕ)

theorem bmon_mem (i : Fin (nB gr base g)) : bmon gr base g i ∈ monSet gr base g :=
  ((Fintype.equivFin (Mon gr base g)).symm i).2

theorem bmon_injective : Function.Injective (bmon gr base g) := fun _ _ h =>
  (Fintype.equivFin (Mon gr base g)).symm.injective (Subtype.ext h)

theorem mdeg_pos_of_mem {ν : τ → ℕ} (h : ν ∈ monSet gr base g) : 0 < mdeg ν :=
  (Finset.mem_filter.1 h).2.1

theorem bmon_ne_zero (i : Fin (nB gr base g)) : bmon gr base g i ≠ 0 := fun h => by
  have := mdeg_pos_of_mem gr base g (bmon_mem gr base g i)
  rw [h, mdeg_zero] at this
  exact lt_irrefl _ this

@[simp] theorem omon_none : omon gr base g none = 0 := rfl

@[simp] theorem omon_some (i : Fin (nB gr base g)) : omon gr base g (some i) = bmon gr base g i :=
  rfl

theorem omon_injective : Function.Injective (omon gr base g) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => exact absurd h.symm (bmon_ne_zero gr base g j)
  | some i =>
    cases b with
    | none => exact absurd h (bmon_ne_zero gr base g i)
    | some j => rw [bmon_injective gr base g h]

/-- A smaller monomial of positive degree is again a coordinate: the box and the grade bound
pass to smaller monomials. -/
theorem mem_monSet_of_le {μ ν : τ → ℕ} (hν : ν ∈ monSet gr base g) (hle : μ ≤ ν)
    (hμ : 0 < mdeg μ) : μ ∈ monSet gr base g := by
  simp only [monSet, Finset.mem_filter, Fintype.mem_piFinset] at hν ⊢
  obtain ⟨hbox, -, hgr⟩ := hν
  refine ⟨fun i => ?_, hμ, le_trans ?_ hgr⟩
  · have hb := hbox i
    have hi : μ i ≤ ν i := hle i
    split_ifs at hb ⊢
    · simp only [Finset.mem_range] at hb ⊢
      omega
    · simp only [Finset.mem_singleton] at hb ⊢
      omega
  · unfold mgrade
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hle i)

/-- **Grades cannot decrease**: every monomial below a coordinate of `V⁺` is a coordinate. -/
theorem exists_omon_of_le (k : Option (Fin (nB gr base g))) {μ : τ → ℕ}
    (hle : μ ≤ omon gr base g k) : ∃ m, omon gr base g m = μ := by
  by_cases hμ : μ = 0
  · exact ⟨none, by rw [hμ]; rfl⟩
  · cases k with
    | none =>
      refine absurd (funext fun t => ?_) hμ
      have := hle t
      simp only [omon_none, Pi.zero_apply] at this ⊢
      omega
    | some l =>
      have hmem := mem_monSet_of_le gr base g (bmon_mem gr base g l) hle
        (mdeg_pos_of_ne_zero hμ)
      refine ⟨some (Fintype.equivFin (Mon gr base g) ⟨μ, hmem⟩), ?_⟩
      simp [bmon]

/-! ### The uniform form of `dc` and the algebraic axioms -/

/-- **The structure constants in monomial form**: `dc a b k = [ν_k = ν_a + ν_b] wt ν_a ν_b`. -/
theorem dc_eq (a b k : Option (Fin (nB gr base g))) :
    dc gr base g a b k =
      if omon gr base g k = omon gr base g a + omon gr base g b then
        wt (omon gr base g a) (omon gr base g b) else 0 := by
  cases a with
  | none =>
    simp only [dc, omon_none, zero_add, wt_zero_left]
    by_cases h : b = k
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (omon_injective gr base g h').symm]
  | some i =>
    cases b with
    | none =>
      simp only [dc, omon_none, add_zero, wt_zero_right]
      by_cases h : some i = k
      · simp [← h]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (omon_injective gr base g h').symm]
    | some j =>
      cases k with
      | none =>
        simp only [dc, omon_none, omon_some]
        split_ifs with h
        · have := mdeg_pos_of_mem gr base g (bmon_mem gr base g i)
          have h2 := congrArg mdeg h
          rw [mdeg_add, mdeg_zero] at h2
          omega
        · exact (ite_eq_right h).symm
      | some l =>
        simp only [dc, omon_some]
        by_cases h : bmon gr base g l = bmon gr base g i + bmon gr base g j
        · simp [h, wt]
        · simp only [h, ↓reduceIte]

theorem dc_comm (a b k : Option (Fin (nB gr base g))) :
    dc gr base g a b k = dc gr base g b a k := by
  rw [dc_eq, dc_eq, add_comm (omon gr base g a), wt_comm]

theorem sum_dc_mul_dc (i j k l : Option (Fin (nB gr base g))) :
    ∑ m, dc gr base g i j m * dc gr base g m k l =
      if omon gr base g l = omon gr base g i + omon gr base g j + omon gr base g k then
        wt (omon gr base g i) (omon gr base g j) *
          wt (omon gr base g i + omon gr base g j) (omon gr base g k)
      else 0 := by
  simp only [dc_eq]
  split_ifs with H
  · have hle : omon gr base g i + omon gr base g j ≤ omon gr base g l := by
      rw [H]
      intro t
      simp only [Pi.add_apply]
      omega
    obtain ⟨m0, hm0⟩ := exists_omon_of_le gr base g l hle
    rw [Finset.sum_eq_single m0]
    · rw [ite_eq_left hm0, hm0, ite_eq_left H]
    · intro m _ hm
      rw [ite_eq_right fun h => hm (omon_injective gr base g (h.trans hm0.symm)), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : omon gr base g m = omon gr base g i + omon gr base g j
    · have h2 : ¬omon gr base g l = omon gr base g m + omon gr base g k := by
        rw [hm]
        exact H
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right hm, zero_mul]

/-- **Associativity** of the damped, grade-truncated algebra. -/
theorem dc_assoc (i j k l : Option (Fin (nB gr base g))) :
    ∑ m, dc gr base g i j m * dc gr base g m k l =
      ∑ m, dc gr base g j k m * dc gr base g i m l := by
  simp only [dc_comm gr base g i _ l]
  rw [sum_dc_mul_dc, sum_dc_mul_dc,
    show omon gr base g j + omon gr base g k + omon gr base g i =
      omon gr base g i + omon gr base g j + omon gr base g k by abel]
  split_ifs
  · rw [wt_comm (omon gr base g j + omon gr base g k), wt_assoc]
  · rfl

theorem dc_unit (j k : Option (Fin (nB gr base g))) :
    dc gr base g none j k = if j = k then 1 else 0 := rfl

theorem dc_ideal (i : Fin (nB gr base g)) (j : Option (Fin (nB gr base g))) :
    dc gr base g (some i) j none = 0 := by
  cases j with
  | none => simp [dc]
  | some j => rfl

end Mon

end CommunicationComplexity.SubpolyRank.Construct.Damped
