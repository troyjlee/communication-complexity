import CommunicationComplexity.NOF.Disjointness
import CommunicationComplexity.NOF.PatternTensor

/-!
# Index lifting for two-party discrepancy

Alice holds one pointer per bit. Bob holds a table. The pair selects a string
coordinatewise. This is the one-pointer case of the library's pattern tensor.
A dual weight with vanishing low-degree characters may approximate the signed
input distribution in ℓ¹. The approximation error adds directly to discrepancy.
-/

namespace CommunicationComplexity.ArthurMerlin.IndexLift

open NOF NOF.Disj

variable {l M d : ℕ}

/-- A one-pointer table uses a singleton tuple as its address, matching `NOF.PatIn`. -/
abbrev Table (M : ℕ) := (Fin 1 → Fin M) → Bool

/-- Alice specifies the address of the bit in Bob's table. -/
def index (i : Fin M) (y : Table M) : Bool := y fun _ => i

/-- Apply a Boolean function to the selected bits. -/
def problem (M : ℕ) (f : (Fin l → Bool) → Bool) :
    Problem (Fin l → Fin M) (Fin l → Table M) :=
  Problem.total fun x y => f fun j => index (x j) (y j)

private abbrev Input (l M : ℕ) := ∀ i, PatIn 1 l M i

private def pair (w : Input l M) : (Fin l → Fin M) × (Fin l → Table M) :=
  (w (some 0), w none)

private theorem value_pair (f : (Fin l → Bool) → Bool) (w : Input l M) :
    (problem M f).value (pair w).1 (pair w).2 = f (select w) := by
  apply congrArg f
  funext j
  apply congrArg ((w none : Fin l → Table M) j)
  funext i
  exact congrArg (fun a => (w (some a) : Fin l → Fin M) j) (Subsingleton.elim 0 i)

private def cylinder (A : Finset (Fin l → Fin M)) (B : Finset (Fin l → Table M)) :
    Set (Input l M) := {w | (pair w).1 ∈ A ∧ (pair w).2 ∈ B}

private theorem cylinder_isCylIntersection (A : Finset (Fin l → Fin M))
    (B : Finset (Fin l → Table M)) : IsCylIntersection (cylinder A B) := by
  let S : Option (Fin 1) → Set (Input l M)
    | none => {w | (w (some 0) : Fin l → Fin M) ∈ A}
    | some _ => {w | (w none : Fin l → Table M) ∈ B}
  refine ⟨S, ?_, ?_⟩
  · rintro (_ | i) x y h
    · exact iff_of_eq (congrArg (fun v : Fin l → Fin M => v ∈ A) (h (some 0) (by simp)))
    · exact iff_of_eq (congrArg (fun v : Fin l → Table M => v ∈ B) (h none (by simp)))
  · ext w
    rw [Set.mem_iInter]
    exact ⟨fun h i => by cases i; exact h.1; exact h.2, fun h => ⟨h none, h (some 0)⟩⟩

private noncomputable def inputDist (hM : 0 < M) (μ : FinDist (Fin l → Bool)) :
    FinDist (Input l M) where
  prob := liftPsi 1 M μ.prob
  nonneg w := by
    unfold liftPsi
    have := μ.nonneg (select w)
    positivity
  sum_eq_one := (sum_select hM μ.prob).trans μ.sum_eq_one

/-- Draw a string from `μ`, then take uniform preimages under selection. -/
noncomputable def distribution (hM : 0 < M) (μ : FinDist (Fin l → Bool)) :
    FinDist ((Fin l → Fin M) × (Fin l → Table M)) :=
  (inputDist hM μ).law pair

/-- The signed weight of a Boolean function under a given distribution. -/
noncomputable def signed (f : (Fin l → Bool) → Bool) (μ : FinDist (Fin l → Bool))
    (z : Fin l → Bool) : ℝ := μ.prob z * sgn (f z)

private theorem rectBias_eq (hM : 0 < M) (f : (Fin l → Bool) → Bool)
    (μ : FinDist (Fin l → Bool)) (A : Finset (Fin l → Fin M)) (B : Finset (Fin l → Table M)) :
    rectBias (problem M f) (distribution hM μ) A B =
      cylMass (liftPsi 1 M (signed f μ)) (cylinder A B) := by
  classical
  let F := fun (p : (Fin l → Fin M) × (Fin l → Table M)) =>
    if p.1 ∈ A ∧ p.2 ∈ B then sgn ((problem M f).value p.1 p.2) else 0
  calc
    _ = ∑ p, (distribution hM μ).prob p * F p := by
      rw [Fintype.sum_prod_type]
      simp [F, ite_and, mul_ite, Finset.sum_ite_mem, rectBias]
    _ = ∑ w, (inputDist hM μ).prob w * F (pair w) := (inputDist hM μ).sum_law_mul pair F
    _ = _ := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : (pair w).1 ∈ A ∧ (pair w).2 ∈ B
      · rw [Set.indicator_of_mem (show w ∈ cylinder A B from h)]
        simp only [F, ite_eq_left h, value_pair, inputDist, liftPsi, signed]
        ring
      · rw [Set.indicator_of_notMem (show w ∉ cylinder A B from h)]
        simp [F, h]

private theorem mass_le (hM : 0 < M) (hsize : 12 * l ≤ (d + 2) * M)
    {v : (Fin l → Bool) → ℝ} (hv : ∑ z, |v z| ≤ 1)
    (horth : ∀ T : Finset (Fin l), T.card ≤ 2 * (d + 2) → ∑ z, v z * chi T z = 0)
    {C : Set (Input l M)} (hC : IsCylIntersection C) :
    |cylMass (liftPsi 1 M v) C| ≤ ((2 : ℝ) ^ (d + 2))⁻¹ := by
  let D := 2 * (d + 2)
  have hDM : 2 * Real.exp 1 * (↑(1 : ℕ) : ℝ) * 2 ^ 2 ^ (1 : ℕ) * l ≤ (D : ℝ) * M := by
    have hn : (12 : ℝ) * l ≤ (d + 2 : ℝ) * M := by exact_mod_cast hsize
    unfold D
    norm_num
    linarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Nat.cast_nonneg (α := ℝ) l)]
  have hp := patternTensorBound_of cubeBound 1 l M D v le_rfl (by unfold D; omega)
    hv horth hDM C hC
  have he : -(D : ℝ) / 2 ^ (1 : ℕ) = -((d + 2 : ℕ) : ℝ) := by
    unfold D
    push_cast
    ring
  rw [he, Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_neg (by norm_num),
    Real.rpow_natCast] at hp
  rw [cylMass_liftPsi hM, abs_mul, abs_pow, abs_two]
  exact (mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 2 ^ l)).trans_eq
    (by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul])

private theorem mass_sub_le (hM : 0 < M) (u v : (Fin l → Bool) → ℝ)
    (C : Set (Input l M)) :
    |cylMass (liftPsi 1 M u) C - cylMass (liftPsi 1 M v) C| ≤ ∑ z, |u z - v z| := by
  rw [cylMass, cylMass, ← Finset.sum_sub_distrib,
    ← sum_abs_liftPsi (p := 1) hM (fun z => u z - v z)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  by_cases h : w ∈ C
  · simp [h, liftPsi, mul_sub, sub_div]
  · simp [h]

/-- Lifting is robust under an ℓ¹ perturbation of the signed weight.
The hard distribution is the lift of `μ` itself and has total mass one. -/
theorem discBound_of_approximation (hM : 0 < M) (hsize : 12 * l ≤ (d + 2) * M)
    {f : (Fin l → Bool) → Bool} {μ : FinDist (Fin l → Bool)} {v : (Fin l → Bool) → ℝ}
    (hclose : ∑ z, |signed f μ z - v z| ≤ ((2 : ℝ) ^ (d + 1))⁻¹)
    (horth : ∀ T : Finset (Fin l), T.card ≤ 2 * (d + 2) → ∑ z, v z * chi T z = 0) :
    DiscBound (problem M f) (distribution hM μ) ((2 : ℝ) ^ d)⁻¹ := by
  let u := fun z => v z / 2
  have hv : ∑ z, |v z| ≤ 2 := by
    have hnorm : ∑ z, |signed f μ z| = 1 := by
      simp only [signed, abs_mul, abs_sgn, mul_one, abs_of_nonneg (μ.nonneg _), μ.sum_eq_one]
    have hle : ((2 : ℝ) ^ (d + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    calc
      _ ≤ ∑ z, (|signed f μ z| + |signed f μ z - v z|) := by
        refine Finset.sum_le_sum fun z _ => ?_
        simpa using abs_sub (signed f μ z) (signed f μ z - v z)
      _ ≤ _ := by rw [Finset.sum_add_distrib, hnorm]; linarith
  have hu : ∑ z, |u z| ≤ 1 := by
    simp only [u, abs_div, abs_two, ← Finset.sum_div]
    linarith
  have ho (T : Finset (Fin l)) (hT : T.card ≤ 2 * (d + 2)) :
      ∑ z, u z * chi T z = 0 := by
    simp only [u, div_mul_eq_mul_div, ← Finset.sum_div, horth T hT, zero_div]
  intro A B
  rw [rectBias_eq]
  let C := cylinder A B
  have hhalf := mass_le hM hsize hu ho (cylinder_isCylIntersection A B)
  have hdouble : cylMass (liftPsi 1 M v) C = 2 * cylMass (liftPsi 1 M u) C := by
    rw [cylMass, cylMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : w ∈ C
    · simp only [Set.indicator_of_mem h, liftPsi, u]
      ring
    · simp [h]
  calc
    _ ≤ |cylMass (liftPsi 1 M (signed f μ)) C - cylMass (liftPsi 1 M v) C| +
        |cylMass (liftPsi 1 M v) C| := by
      simpa only [sub_add_cancel] using
        abs_add_le (cylMass (liftPsi 1 M (signed f μ)) C - cylMass (liftPsi 1 M v) C)
          (cylMass (liftPsi 1 M v) C)
    _ ≤ ((2 : ℝ) ^ (d + 1))⁻¹ + 2 * ((2 : ℝ) ^ (d + 2))⁻¹ := by
      refine add_le_add ((mass_sub_le hM _ _ C).trans hclose) ?_
      rw [hdouble, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left hhalf (by norm_num)
    _ = _ := by rw [pow_succ, pow_add]; field_simp; ring

end CommunicationComplexity.ArthurMerlin.IndexLift
