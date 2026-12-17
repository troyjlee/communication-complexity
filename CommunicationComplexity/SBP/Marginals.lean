import CommunicationComplexity.SBP.Witness

/-!
# Marginal comparison on two copies

Let Y be the one-block yes distribution, L a low-weight distribution
and H a high-weight distribution. Suppose each small assignment has
probabilities satisfying `(5/6 · Y)² ≤ L · H`. Multiplying the two
inequalities and taking an arithmetic mean gives a factor `36/25`
against the equal mixture of L × H and H × L.
-/

namespace CommunicationComplexity.SBP

noncomputable section

variable {X ι : Type*} [Fintype X]

/-- An equiprobable choice of two finite laws. -/
def half (μ ν : FinDist X) : FinDist X where
  prob x := (μ.prob x + ν.prob x) / 2
  nonneg x := div_nonneg (add_nonneg (μ.nonneg x) (ν.nonneg x)) (by norm_num)
  sum_eq_one := by rw [← Finset.sum_div, Finset.sum_add_distrib, μ.sum_eq_one, ν.sum_eq_one]; norm_num

theorem mean_half (μ ν : FinDist X) (g : X → ℝ) :
    mean (half μ ν) g = (mean μ g + mean ν g) / 2 := by
  simp only [mean, half, div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib]

variable [Fintype ι] [DecidableEq ι]

/-- The probability of matching the assignment `a` at every coordinate in `s`. -/
def mass (μ : FinDist (Bits ι)) (s : Finset ι) (a : Bits ι) : ℝ :=
  μ.eventMass {x | ∀ i ∈ s, x i = a i}

theorem mass_nonneg (μ : FinDist (Bits ι)) (s : Finset ι) (a : Bits ι) : 0 ≤ mass μ s a :=
  μ.eventMass_nonneg _

@[simp] theorem mass_empty (μ : FinDist (Bits ι)) (a : Bits ι) : mass μ ∅ a = 1 := by
  simp [mass, FinDist.eventMass_univ]

/-- One-block hypothesis, allowing assignments of probability zero. -/
def Marginals (Y L H : FinDist (Bits ι)) (d : ℕ) : Prop :=
  ∀ s : Finset ι, s.card ≤ d → ∀ a : Bits ι,
    (5 / 6 * mass Y s a) ^ 2 ≤ mass L s a * mass H s a

private theorem two_block {y l h y' l' h' : ℝ}
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hl' : 0 ≤ l') (hh' : 0 ≤ h')
    (ha : (5 / 6 * y) ^ 2 ≤ l * h) (hb : (5 / 6 * y') ^ 2 ≤ l' * h') :
    y * y' ≤ 36 / 25 * ((l * h' + h * l') / 2) := by
  have hprod := mul_le_mul ha hb (sq_nonneg _) (mul_nonneg hl hh)
  have hs : (25 / 36 * (y * y')) ^ 2 ≤ ((l * h' + h * l') / 2) ^ 2 := by
    linarith only [hprod, sq_nonneg (l * h' - h * l')]
  have hright := add_nonneg (mul_nonneg hl hh') (mul_nonneg hh hl')
  have ht : 25 / 36 * (y * y') ≤ (l * h' + h * l') / 2 := by nlinarith
  linarith only [ht]

private def extend (s : Finset ι) (a : s → Bool) : Bits ι :=
  fun i => if hi : i ∈ s then a ⟨i, hi⟩ else false

private theorem mass_eq (μ : FinDist (Bits ι)) (s : Finset ι) (a : s → Bool) :
    mass μ s (extend s a) =
      ∑ x, if (fun i : s => x i.val) = a then μ.prob x else 0 := by
  classical
  rw [mass, FinDist.eventMass_eq_sum_ite]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (∀ i ∈ s, x i = extend s a i) ↔ (fun i : s => x i.val) = a := by
    constructor
    · intro hx
      exact funext fun i => by simpa [extend, i.property] using hx i i.property
    · intro hx i hi
      simpa [extend, hi] using congrFun hx ⟨i, hi⟩
  simp only [Set.mem_ofPred_eq, h]

private def view (s t : Finset ι) (x : Pair ι) : (s → Bool) × (t → Bool) :=
  (fun i => x.1 i, fun i => x.2 i)

private theorem view_prob (μ ν : FinDist (Bits ι)) (s t : Finset ι)
    (z : (s → Bool) × (t → Bool)) :
    ((μ.prod ν).law (view s t)).prob z =
      mass μ s (extend s z.1) * mass ν t (extend t z.2) := by
  rw [mass_eq, mass_eq, FinDist.law_prob, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rcases z with ⟨a, b⟩
  by_cases ha : (fun i : s => x i.val) = a <;>
    by_cases hb : (fun j : t => y j.val) = b <;> simp [view, ha, hb, FinDist.prod_prob]

/-- The bound is relative for all nonnegative observables of the selected
bits. This form can be applied after averaging over private transcripts. -/
theorem Marginals.compare {Y L H : FinDist (Bits ι)} {d : ℕ} (h : Marginals Y L H d)
    (g : Pair ι → ℝ) (hg : ∀ x, 0 ≤ g x) (hl : Local d g) :
    mean (Y.prod Y) g ≤ 36 / 25 * mean (half (L.prod H) (H.prod L)) g := by
  obtain ⟨s, t, hs, ht, he⟩ := hl
  let f := fun z : (s → Bool) × (t → Bool) => g (extend s z.1, extend t z.2)
  have hmean (μ ν : FinDist (Bits ι)) :
      mean (μ.prod ν) g = mean ((μ.prod ν).law (view s t)) f := by
    rw [mean, mean, FinDist.sum_law_mul]
    refine Finset.sum_congr rfl fun x _ => congrArg (fun a => (μ.prod ν).prob x * a) ?_
    exact he x _ (fun i hi => by simp [view, extend, hi]) (fun i hi => by simp [view, extend, hi])
  rw [mean_half, hmean, hmean, hmean, mean, mean, mean, ← Finset.sum_add_distrib,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [view_prob, view_prob, view_prob, ← add_mul, ← div_mul_eq_mul_div, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (two_block (mass_nonneg _ _ _) (mass_nonneg _ _ _)
    (mass_nonneg _ _ _) (mass_nonneg _ _ _) (h s hs _) (h t ht _)) (hg _)

end
end CommunicationComplexity.SBP
