import CommunicationComplexity.ArthurMerlin.RowLaws

/-!
# Independent rows

Taking products preserves the matched marginals. Even revealing every row in
the columns touched by a set of at most `D` positions gives identical laws.
An exponential moment bounds the probability of too many hit rows.
-/

namespace CommunicationComplexity.ArthurMerlin.Rows

variable {m k D : ℕ}

private theorem law_pi_prob {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (ρ : FinDist X) (f : X → Y) (y : Fin m → Y) :
    ((ρ.pi m).law (fun u i => f (u i))).prob y = ∏ i, (ρ.law f).prob (y i) := by
  simp only [FinDist.law_prob, FinDist.pi_prob]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Fintype.prod_ite_zero, funext_iff]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∀ i, f (x i) = y i <;> simp [h]

namespace RowLaws

variable (R : RowLaws k D)

/-- Every row sampled from the yes law contains a one. -/
theorem full_yes (u : Data m k) (hu : (R.yes.pi m).prob u ≠ 0) : full u = true := by
  apply decide_eq_true
  intro i
  apply decide_eq_true
  apply (row_nonempty_iff _).mpr
  intro hi
  exact R.yes.pi_prob_ne_zero hu i (hi.symm ▸ R.yes_blank)

/-- Matching on at most `D` data bits, even if they are spread across rows. -/
theorem matchOn (m : ℕ) : MatchOn (R.yes.pi m) (R.no.pi m) D := by
  intro S hS h hr
  let J := S.image Prod.snd
  have hJ : J.card ≤ D := Finset.card_image_le.trans hS
  let obs := fun (u : Data m k) i => observe J (u i)
  let fill := fun (y : Fin m → J → Bool) i (j : Fin k) =>
    if hj : j ∈ J then y i ⟨j, hj⟩ else false
  let g := fun y => h (fill y)
  have he : ∀ u, h u = g (obs u) := by
    intro u
    apply hr
    intro p hp
    have hj : p.2 ∈ J := Finset.mem_image_of_mem _ hp
    simp [fill, obs, observe, hj]
  have hlaw (y) : ((R.yes.pi m).law obs).prob y = ((R.no.pi m).law obs).prob y := by
    rw [law_pi_prob R.yes (observe J), law_pi_prob R.no (observe J)]
    exact Finset.prod_congr rfl fun _ _ => R.same J hJ _
  simp_rw [he]
  rw [← (R.yes.pi m).sum_law_mul obs g, ← (R.no.pi m).sum_law_mul obs g]
  simp_rw [hlaw]

private def weight (z : Fin k → Bool) : ℝ := if z = blank k then 1 else 256

private theorem weight_nonneg (z : Fin k → Bool) : 0 ≤ weight z := by
  unfold weight
  split_ifs <;> norm_num

private theorem moment_le : ∑ z, R.no.prob z * weight z ≤ 2 := by
  calc
    _ = ∑ z, (R.no.prob z * 256 - if z = blank k then 255 * R.no.prob z else 0) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold weight
      split_ifs <;> ring
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, R.no.sum_eq_one]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [R.no_blank]

private theorem prod_weight (u : Data m k) :
    ∏ i, weight (u i) = (256 : ℝ) ^ count u := by
  have he (i) : weight (u i) = if hit u i then 256 else 1 := by
    by_cases hz : u i = blank k <;> simp [weight, hit, row_nonempty_iff, hz]
  simp only [he, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, count]

/-- Under the no law the probability that over a quarter of all rows are
nonempty is at most `2⁻ᵐ`. -/
theorem tail (m : ℕ) [NeZero m] :
    (R.no.pi m).eventMass (exceptional m k) ≤ ((2 : ℝ) ^ m)⁻¹ := by
  classical
  have htwo : (0 : ℝ) < 2 ^ m := by positivity
  have hb : (2 : ℝ) ^ m * 2 ^ m * (R.no.pi m).eventMass (exceptional m k) ≤ 2 ^ m := by
    calc
      _ ≤ ∑ u, (R.no.pi m).prob u * ∏ i, weight (u i) := by
        rw [FinDist.eventMass_eq_sum_ite, Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        split_ifs with hu
        · rw [prod_weight, mul_comm _ ((R.no.pi m).prob u)]
          refine mul_le_mul_of_nonneg_left ?_ ((R.no.pi m).nonneg u)
          rw [← pow_add, show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
          have hc := (mem_exceptional_iff u).mp hu
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        · rw [mul_zero]
          exact mul_nonneg ((R.no.pi m).nonneg u)
            (Finset.prod_nonneg fun _ _ => weight_nonneg _)
      _ = (∑ z, R.no.prob z * weight z) ^ m := R.no.sum_pi_mul_prod m weight
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun z _ =>
        mul_nonneg (R.no.nonneg z) (weight_nonneg z)) R.moment_le m
  rw [mul_assoc] at hb
  rw [← one_div, le_div_iff₀ htwo, mul_comm]
  exact (mul_le_mul_iff_right₀ htwo).mp (by simpa only [mul_one] using hb)

end RowLaws

end CommunicationComplexity.ArthurMerlin.Rows
