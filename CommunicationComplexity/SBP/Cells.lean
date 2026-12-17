import CommunicationComplexity.SBP.Table

/-!
# Finding a spread cell in a rectangle

Maximize the size of a fiber times the rate raised to the number of
fixed coordinates. A larger density on any remaining pattern would
contradict maximality. The alphabet has 256 times the rate, so a
large set cannot fix many coordinates this way.
-/

namespace CommunicationComplexity.SBP.Index

open Finset
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q d M : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem mem_fiber {A : Finset (Addr ι M)} {T : Finset ι} {a x : Addr ι M} :
    x ∈ fiber A T a ↔ x ∈ A ∧ ∀ i ∈ T, x i = a i := mem_filter

private theorem fiber_card (A : Finset (Addr ι M)) (T : Finset ι) (a : Addr ι M) :
    (fiber A T a).card * M ^ T.card ≤ Fintype.card (Addr ι M) := by
  let U := univ \ T
  have h : (fiber A T a).card ≤ Fintype.card (↥U → Fin M) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun x (i : U) => x i.val) (fun _ _ => mem_univ _) ?_
    intro x hx y hy hxy
    funext i
    by_cases hi : i ∈ T
    · exact ((mem_fiber.mp hx).2 i hi).trans ((mem_fiber.mp hy).2 i hi).symm
    exact congrFun hxy ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩
  refine (Nat.mul_le_mul_right _ h).trans_eq ?_
  simp only [Addr, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ← pow_add]
  rw [show U.card + T.card = Fintype.card ι by
    rw [← card_univ]; exact card_sdiff_add_card_eq_card (subset_univ T)]

theorem cell {A : Finset (Addr ι (width q))} (hq : 0 < q)
    (hA : Fintype.card (Addr ι (width q)) < 256 ^ d * A.card) :
    ∃ (T : Finset ι) (a : Addr ι (width q)), T.card < d ∧
      (fiber A T a).Nonempty ∧ Spread q (fiber A T a) (univ \ T) := by
  have hr : 0 < rate q := by unfold rate; positivity
  have ha : 0 < A.card := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hA)
  obtain ⟨u, hu⟩ := card_pos.mp ha
  let val := fun p : Finset ι × Addr ι (width q) =>
    rate q ^ p.1.card * (fiber A p.1 p.2).card
  obtain ⟨⟨T, a⟩, _, hmax⟩ := exists_max_image univ val ⟨(∅, u), mem_univ _⟩
  have hl : A.card ≤ rate q ^ T.card * (fiber A T a).card := by
    simpa [val] using hmax (∅, u) (mem_univ _)
  refine ⟨T, a, ?_, card_pos.mp (Nat.pos_of_mul_pos_left (ha.trans_le hl)), ?_⟩
  · by_contra! h
    refine (not_le.mpr hA) ?_
    calc
      _ ≤ 256 ^ T.card * (rate q ^ T.card * (fiber A T a).card) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) hl
      _ = (fiber A T a).card * width q ^ T.card := by
        rw [show width q ^ T.card = 256 ^ T.card * rate q ^ T.card from mul_pow _ _ _]
        ring
      _ ≤ _ := fiber_card A T a
  intro S hS b
  have hd : Disjoint T S := disjoint_sdiff.mono_right hS
  let c : Addr ι (width q) := fun i => if i ∈ T then a i else b i
  have he : fiber (fiber A T a) S b ⊆ fiber A (T ∪ S) c := by
    intro x hx
    obtain ⟨hxt, hxs⟩ := mem_fiber.mp hx
    obtain ⟨hxA, hxt⟩ := mem_fiber.mp hxt
    refine mem_fiber.mpr ⟨hxA, fun i hi => ?_⟩
    unfold c
    split
    next h => exact hxt i h
    next h => exact hxs i ((mem_union.mp hi).resolve_left h)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hr T.card)
  rw [← mul_assoc, ← pow_add, ← card_union_of_disjoint hd]
  exact (Nat.mul_le_mul_left _ (card_le_card he)).trans (hmax (T ∪ S, c) (mem_univ _))

/-- Conditioning on the selected output is normalized separately for each address. -/
theorem score_mean (z : Bits ι) (x : Addr ι M) :
    (𝔼 y, score univ z x y) = 1 := by
  unfold score
  rw [NOF.GIP.expect_pi_prod (fun i (r : Fin M → Bool) =>
    if r (x i) = z i then (2 : ℝ) else 0)]
  refine prod_eq_one fun i _ => ?_
  rw [NOF.Cube.expect_comp_eval (X := fun _ => Bool) (x i)
    (fun u => if u = z i then (2 : ℝ) else 0), Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  cases z i <;> norm_num

omit [DecidableEq ι] in
theorem selected {z : Bits ι} {x : Addr ι M} {y : Table ι M}
    (h : score univ z x y ≠ 0) : select x y = z := by
  funext i
  by_contra hn
  exact h (prod_eq_zero (mem_univ i) (ite_eq_right hn))

/-- The mass of a rectangle over uniform preimages, summed over Alice's addresses. -/
def rect (A : Finset (Addr ι M)) (B : Finset (Table ι M)) (z : Bits ι) : ℝ :=
  ∑ x ∈ A, 𝔼 y, if y ∈ B then score univ z x y else 0

def approx (T : Finset ι) (a : Addr ι M) (B : Finset (Table ι M)) (z : Bits ι) : ℝ :=
  𝔼 y, if y ∈ B then score T z a y else 0

theorem approx_nonneg (T : Finset ι) (a : Addr ι M) (B : Finset (Table ι M)) (z : Bits ι) :
    0 ≤ approx T a B z :=
  expect_nonneg fun _ _ => by split; exact score_nonneg _ _ _ _; exact le_rfl

/-- The dependence on the target word in a spread cell is concentrated on
the fixed coordinates. The error bound is uniform in Bob's set. -/
theorem cell_bounds (hq : 64 ≤ q) (hn : 64 * Fintype.card ι ≤ q)
    {D : Finset (Addr ι (width q))} {T : Finset ι} {a : Addr ι (width q)}
    (ha : D.Nonempty) (hs : Spread q D (univ \ T))
    (hf : ∀ x ∈ D, ∀ i ∈ T, x i = a i) (B : Finset (Table ι (width q))) (z : Bits ι) :
    (63 / 64 * approx T a B z - 1 / 256 ^ Fintype.card ι) * D.card ≤ rect D B z ∧
    rect D B z ≤ (65 / 64 * approx T a B z + 1 / 256 ^ Fintype.card ι) * D.card := by
  obtain ⟨e, he, he', h⟩ := table_concentration hq hn ha hs z
  let g (y) := if y ∈ B then score T z a y else 0
  let f (y) := ∑ x ∈ D, if y ∈ B then score univ z x y else 0
  let E (y) := 2 ^ Fintype.card ι * e y
  have hE : (𝔼 y, E y) ≤ 1 / 256 ^ Fintype.card ι := by
    unfold E
    rw [← mul_expect]
    exact he'
  have heq (y) : f y = (∑ x ∈ D, score (univ \ T) z x y) * g y := by
    unfold g f
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have ht : score T z a y = score T z x y :=
      prod_congr rfl fun i hi => by rw [hf x hx i hi]
    rw [ht]
    split
    · exact (prod_sdiff (f := fun i => if y i (x i) = z i then (2 : ℝ) else 0)
        (subset_univ T)).symm
    · exact (mul_zero _).symm
  have hp (y) : (63 / 64 * g y - E y) * D.card ≤ f y ∧
      f y ≤ (65 / 64 * g y + E y) * D.card := by
    have hg : 0 ≤ g y := by unfold g; split; exact score_nonneg _ _ _ _; exact le_rfl
    have hg' : g y ≤ 2 ^ Fintype.card ι := by
      unfold g
      split
      · exact (score_le _ _ _ _).trans (pow_le_pow_right₀ (by norm_num) (card_le_univ T))
      · positivity
    have hl : e y * g y ≤ E y := (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hg' (he y))
    rw [heq]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (h y).1 hg)
      linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) D.card)]
    · refine le_trans (mul_le_mul_of_nonneg_right (h y).2 hg) ?_
      linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) D.card)]
  have hl := expect_le_expect (s := univ) fun y _ => (hp y).1
  have hu := expect_le_expect (s := univ) fun y _ => (hp y).2
  rw [← expect_mul, expect_sub_distrib, ← mul_expect] at hl
  rw [← expect_mul, expect_add_distrib, ← mul_expect] at hu
  have hr : rect D B z = 𝔼 y, f y := by unfold f; rw [expect_sum_comm]; rfl
  rw [hr]
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hE _) (by positivity)) hl,
    hu.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hE) (by positivity))⟩

end
end CommunicationComplexity.SBP.Index
