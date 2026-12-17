import CommunicationComplexity.SBP.Cells

/-!
# Lifting the SBP witness to rectangles

Apply the query witness on each spread cell. The small additive term
is proportional to the number of addresses in that cell. Summing over
the disjoint cells therefore incurs no loss in the number of cells.
-/

namespace CommunicationComplexity.SBP.Index

open Finset
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : QueryProblem ι} {d q M : ℕ}

private theorem local_approx {T : Finset (ι ⊕ ι)} (ht : T.card ≤ d)
    (a : Addr (ι ⊕ ι) M) (B : Finset (Table (ι ⊕ ι) M)) :
    Local d (fun p => approx T a B (join p)) := by
  let L := univ.filter fun i : ι => Sum.inl i ∈ T
  let R := univ.filter fun i : ι => Sum.inr i ∈ T
  have hl : L.card ≤ T.card := card_le_card_of_injOn Sum.inl
    (fun _ h => (mem_filter.mp h).2) Sum.inl_injective.injOn
  have hr : R.card ≤ T.card := card_le_card_of_injOn Sum.inr
    (fun _ h => (mem_filter.mp h).2) Sum.inr_injective.injOn
  refine ⟨L, R, hl.trans ht, hr.trans ht, fun p p' hp hp' => ?_⟩
  have he (i) (hi : i ∈ T) : join p i = join p' i := by
    cases i with
    | inl j => exact hp j (mem_filter.mpr ⟨mem_univ _, hi⟩)
    | inr j => exact hp' j (mem_filter.mpr ⟨mem_univ _, hi⟩)
  unfold approx
  refine expect_congr rfl fun y _ => ?_
  split
  · exact prod_congr rfl fun i hi => by rw [he i hi]
  · rfl

private theorem mean_affine {X : Type} [Fintype X] (μ : FinDist X) (f : X → ℝ)
    (b c t : ℝ) :
    mean μ (fun x => (b * f x + c) * t) = (b * mean μ f + c) * t := by
  simp only [mean, ← mul_assoc, ← sum_mul, mul_add, sum_add_distrib]
  simp only [mul_assoc, mul_left_comm _ b, ← mul_sum, μ.sum_eq_one, one_mul]

variable (W : Witness P d (36 / 25))
include W

private theorem cell_compare (hq : 64 ≤ q) (hn : 64 * Fintype.card (ι ⊕ ι) ≤ q)
    {D : Finset (Addr (ι ⊕ ι) (width q))} {T : Finset (ι ⊕ ι)} {a : Addr (ι ⊕ ι) (width q)}
    (ht : T.card ≤ d) (ha : D.Nonempty) (hs : Spread q D (univ \ T))
    (hf : ∀ x ∈ D, ∀ i ∈ T, x i = a i) (B : Finset (Table (ι ⊕ ι) (width q))) :
    mean W.yes (fun p => rect D B (join p)) ≤
      7 / 4 * mean W.no (fun p => rect D B (join p)) +
      3 * (1 / 256 ^ Fintype.card (ι ⊕ ι)) * D.card := by
  let f := fun p => approx T a B (join p)
  let ε : ℝ := 1 / 256 ^ Fintype.card (ι ⊕ ι)
  have hl : (63 / 64 * mean W.no f + -ε) * D.card ≤ mean W.no (fun p => rect D B (join p)) := by
    rw [← mean_affine]
    exact mean_mono fun p _ => (cell_bounds hq hn ha hs hf B (join p)).1
  have hu : mean W.yes (fun p => rect D B (join p)) ≤ (65 / 64 * mean W.yes f + ε) * D.card := by
    rw [← mean_affine]
    exact mean_mono fun p _ => (cell_bounds hq hn ha hs hf B (join p)).2
  have hc := W.compare f (fun _ => approx_nonneg _ _ _ _) (local_approx ht a B)
  have hn' : 0 ≤ mean W.no f := sum_nonneg fun p _ =>
    mul_nonneg (W.no.nonneg p) (approx_nonneg _ _ _ _)
  have hD : 0 ≤ (D.card : ℝ) := by positivity
  change _ ≤ _ + 3 * ε * D.card
  have he : 0 ≤ ε := by unfold ε; positivity
  linarith only [hl, hu, mul_le_mul_of_nonneg_right hc hD, mul_nonneg hn' hD, mul_nonneg he hD]

private theorem pieces (hq : 64 ≤ q) (hn : 64 * Fintype.card (ι ⊕ ι) ≤ q)
    (A : Finset (Addr (ι ⊕ ι) (width q))) (B : Finset (Table (ι ⊕ ι) (width q))) :
    mean W.yes (fun p => rect A B (join p)) ≤
      7 / 4 * mean W.no (fun p => rect A B (join p)) +
      3 * (1 / 256 ^ Fintype.card (ι ⊕ ι)) * A.card +
        Fintype.card (Addr (ι ⊕ ι) (width q)) / 256 ^ d := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : Fintype.card (Addr (ι ⊕ ι) (width q)) < 256 ^ d * A.card
    · obtain ⟨T, a, ht, ha, hs⟩ := cell (by omega) hA
      let D := fiber A T a
      have hD : D ⊆ A := fun _ hx => (mem_fiber.mp hx).1
      have hc := cell_compare W hq hn ht.le ha hs (a := a)
        (fun _ hx => (mem_fiber.mp hx).2) B
      have hh := ih (A \ D) (sdiff_ssubset hD ha)
      have he (z) : rect A B z = rect (A \ D) B z + rect D B z := (sum_sdiff hD).symm
      have hcard : ((A \ D).card : ℝ) + D.card = A.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hD
      simp only [he, mean_add, ← hcard]
      unfold D at *
      linarith only [hc, hh]
    · have hu : mean W.yes (fun p => rect A B (join p)) ≤ A.card := by
        rw [← mean_const W.yes (A.card : ℝ)]
        apply mean_mono
        intro p _
        refine le_trans (b := ∑ _x ∈ A, (1 : ℝ)) (sum_le_sum fun x _ => ?_) (by simp)
        rw [← score_mean (join p) x]
        exact expect_le_expect fun y _ => by split; exact le_rfl; exact score_nonneg _ _ _ _
      have hl : 0 ≤ mean W.no (fun p => rect A B (join p)) :=
        sum_nonneg fun _ _ => mul_nonneg (W.no.nonneg _) (sum_nonneg fun _ _ =>
          expect_nonneg fun _ _ => by split; exact score_nonneg _ _ _ _; exact le_rfl)
      refine le_add_of_nonneg_of_le (by positivity) (hu.trans ?_)
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact_mod_cast not_lt.mp hA

/-- A relative comparison for every rectangle, plus an error exponentially
small in the number of queries handled by the witness. -/
theorem rectangle (hq : 64 ≤ q) (hn : 64 * Fintype.card (ι ⊕ ι) ≤ q)
    (hd : d ≤ Fintype.card (ι ⊕ ι))
    (A : Finset (Addr (ι ⊕ ι) (width q))) (B : Finset (Table (ι ⊕ ι) (width q))) :
    mean W.yes (fun p => rect A B (join p)) ≤
      7 / 4 * mean W.no (fun p => rect A B (join p)) +
        4 * (Fintype.card (Addr (ι ⊕ ι) (width q)) / 256 ^ d) := by
  have hh : (1 / 256 ^ Fintype.card (ι ⊕ ι) : ℝ) * A.card ≤
      Fintype.card (Addr (ι ⊕ ι) (width q)) / 256 ^ d := by
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div₀ (by positivity) (by exact_mod_cast card_le_univ A) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hd)
  linarith only [pieces W hq hn A B, hh]

end
end CommunicationComplexity.SBP.Index
