import CommunicationComplexity.SBP.RowTail
import CommunicationComplexity.SBP.Witness
import CommunicationComplexity.NOF.CubeBound

/-!
# Random tables against a spread set of addresses

Reveal one row at a time. We control the relative count of matches on
the exposed rows even after fixing a pattern of addresses on other rows.
Each step uses the estimates for one more fixed address to bound the
largest weight in the fresh row.
-/

namespace CommunicationComplexity.SBP.Index

open Finset
open scoped BigOperators
noncomputable section

abbrev Addr (ι : Type) (M : ℕ) := ι → Fin M
abbrev Table (ι : Type) (M : ℕ) := ι → Fin M → Bool

def rate (q : ℕ) := 8 * q ^ 4
def width (q : ℕ) := 256 * rate q

variable {ι : Type} {M q : ℕ}

def select (x : Addr ι M) (y : Table ι M) : Bits ι := fun i => y i (x i)

/-- Likelihood ratio for conditioning the selected bits in S to equal z. -/
def score (S : Finset ι) (z : Bits ι) (x : Addr ι M) (y : Table ι M) : ℝ :=
  ∏ i ∈ S, if y i (x i) = z i then (2 : ℝ) else 0

theorem score_nonneg (S : Finset ι) (z : Bits ι) (x : Addr ι M) (y : Table ι M) :
    0 ≤ score S z x y := prod_nonneg fun _ _ => by split <;> norm_num

theorem score_le (S : Finset ι) (z : Bits ι) (x : Addr ι M) (y : Table ι M) :
    score S z x y ≤ 2 ^ S.card := by
  simpa only [score, prod_const] using (prod_le_prod₀ (s := S)
    (f := fun i => if y i (x i) = z i then (2 : ℝ) else 0) (g := fun _ => 2)
    (fun _ _ => by split <;> norm_num) (fun _ _ => by split <;> norm_num))

def fiber (A : Finset (Addr ι M)) (T : Finset ι) (a : Addr ι M) :=
  A.filter fun x => ∀ i ∈ T, x i = a i

@[simp] theorem fiber_empty (A : Finset (Addr ι M)) (a : Addr ι M) :
    fiber A ∅ a = A := by simp [fiber]

/-- Every pattern on t free coordinates has probability at most rate⁻ᵗ. -/
def Spread (q : ℕ) (A : Finset (Addr ι M)) (U : Finset ι) : Prop :=
  ∀ T ⊆ U, ∀ a, rate q ^ T.card * (fiber A T a).card ≤ A.card

variable [DecidableEq ι] {A : Finset (Addr ι M)} {U S T : Finset ι}

/-- Normalize by the capacity of the fiber, which may exceed its actual size. -/
private def mass (q : ℕ) (A : Finset (Addr ι M)) (T : Finset ι) (a : Addr ι M)
    (S : Finset ι) (z : Bits ι) (y : Table ι M) : ℝ :=
  ((rate q : ℝ) ^ T.card / A.card) * ∑ x ∈ fiber A T a, score S z x y

private def base (q : ℕ) (A : Finset (Addr ι M)) (T : Finset ι) (a : Addr ι M) : ℝ :=
  ((rate q : ℝ) ^ T.card / A.card) * (fiber A T a).card

private def bad (q : ℕ) (A : Finset (Addr ι M)) (T : Finset ι) (a : Addr ι M)
    (S : Finset ι) (z : Bits ι) (y : Table ι M) : ℝ :=
  if (S.card : ℝ) / q < |mass q A T a S z y - base q A T a| then 1 else 0

variable (q A T) (a : Addr ι M) (S) (z : Bits ι) (y : Table ι M) (i : ι)

private def wt (j : Fin M) : ℝ :=
  ((rate q : ℝ) ^ T.card / A.card) *
    ∑ x ∈ fiber A T a with x i = j, score S z x y

omit [DecidableEq ι] in
private theorem wt_sum : ∑ j, wt q A S T a z y i j = mass q A T a S z y := by
  unfold wt mass
  rw [← Finset.mul_sum, sum_fiberwise (fiber A T a) (fun x => x i)]

private theorem wt_mul (hi : i ∉ T) (j : Fin M) :
    8 * (q : ℝ) ^ 4 * wt q A S T a z y i j =
      mass q A (insert i T) (Function.update a i j) S z y := by
  have he : fiber A (insert i T) (Function.update a i j) =
      (fiber A T a).filter fun x => x i = j := by
    ext x
    simp only [fiber, mem_filter, forall_mem_insert, Function.update_self]
    have h (k) (hk : k ∈ T) : Function.update a i j k = a k :=
      Function.update_of_ne (show k ≠ i by rintro rfl; contradiction) j a
    constructor
    · rintro ⟨hx, hj, ht⟩
      exact ⟨⟨hx, fun k hk => (ht k hk).trans (h k hk)⟩, hj⟩
    · rintro ⟨⟨hx, ht⟩, hj⟩
      exact ⟨hx, hj, fun k hk => (ht k hk).trans (h k hk).symm⟩
  rw [mass, he, card_insert_of_notMem hi, pow_succ, wt]
  unfold rate
  push_cast
  ring

private theorem mass_step (hi : i ∉ S) (r : Fin M → Bool) :
    mass q A T a (insert i S) z (Function.update y i r) =
      mass q A T a S z y + ∑ j, wt q A S T a z y i j * sign (z i) (r j) := by
  have he (x : Addr ι M) : score (insert i S) z x (Function.update y i r) =
      score S z x y + score S z x y * sign (z i) (r (x i)) := by
    have h : score S z x (Function.update y i r) = score S z x y := by
      refine prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (show k ≠ i by rintro rfl; contradiction)]
    unfold score at *
    rw [prod_insert hi, Function.update_self, h]
    unfold sign
    split <;> ring
  unfold mass wt
  simp only [he, Finset.sum_add_distrib, mul_add, mul_assoc]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  rw [← sum_fiberwise (fiber A T a) (fun x => x i)
    (fun x => score S z x y * sign (z i) (r (x i)))]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

variable {q A T a S z y i} [Fintype ι]

/-- Condition on all the old rows. Either a previous estimate already failed
or the successively refined fibers give small enough weights for `row_tail`. -/
private theorem row_step (hq : 0 < q) (hsize : Fintype.card ι ≤ q)
    (ha : A.Nonempty) (hs : Spread q A U) (ht : T ⊆ U)
    (hi : i ∈ U) (his : i ∉ S) (hit : i ∉ T) (a : Addr ι M) (z : Bits ι) (y : Table ι M) :
    (𝔼 r, bad q A T a (insert i S) z (Function.update y i r)) ≤
      bad q A T a S z y + (∑ j, bad q A (insert i T) (Function.update a i j) S z y)
        + 2 / 2 ^ (q ^ 2) := by
  let B (j : Fin M) := bad q A (insert i T) (Function.update a i j) S z y
  have hB (j) : 0 ≤ B j := by unfold B bad; split <;> norm_num
  have hsum := sum_nonneg (s := univ) fun j _ => hB j
  have trivialBound : (𝔼 r, bad q A T a (insert i S) z (Function.update y i r)) ≤ 1 := by
    refine le_trans (b := 𝔼 _r : Fin M → Bool, (1 : ℝ)) (expect_le_expect fun _ _ => ?_)
      (Fintype.expect_const _).le
    unfold bad
    split <;> norm_num
  have hp : (0 : ℝ) ≤ 2 / 2 ^ (q ^ 2) := by positivity
  change _ ≤ _ + ∑ j, B j + _
  by_cases h : (S.card : ℝ) / q < |mass q A T a S z y - base q A T a|
  · rw [bad, ite_eq_left h]
    linarith
  rw [show bad q A T a S z y = 0 by rw [bad, ite_eq_right h], zero_add]
  by_cases hh : ∃ j, 1 ≤ B j
  · obtain ⟨j, hj⟩ := hh
    exact trivialBound.trans (le_add_of_le_of_nonneg
      (hj.trans (single_le_sum (fun k _ => hB k) (mem_univ j))) hp)
  have bound {V : Finset ι} {u : Addr ι M} (hv : V ⊆ U)
      (hgood : ¬ (S.card : ℝ) / q < |mass q A V u S z y - base q A V u|) :
      mass q A V u S z y ≤ 2 := by
    have hbase : base q A V u ≤ 1 := by
      rw [base, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast card_pos.mpr ha), one_mul]
      exact_mod_cast hs V hv u
    have hu : (S.card : ℝ) / q ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast (card_le_univ S).trans hsize
    linarith [(abs_le.mp (not_lt.mp hgood)).2]
  let w := wt q A S T a z y i
  have hw (j) : 0 ≤ w j := mul_nonneg (by positivity)
    (sum_nonneg fun x _ => score_nonneg S z x y)
  have hw' : ∑ j, w j ≤ 2 := (wt_sum q A S T a z y i).trans_le (bound ht h)
  have hw'' (j) : 8 * (q : ℝ) ^ 4 * w j ≤ 2 := by
    unfold w
    rw [wt_mul _ _ _ _ _ _ _ _ hit]
    apply bound (insert_subset hi ht)
    exact fun hj => hh ⟨j, by unfold B; rw [bad, ite_eq_left hj]⟩
  refine le_add_of_nonneg_of_le hsum (le_trans (expect_le_expect ?_)
    (row_tail hq (z i) w hw hw' hw''))
  intro r _
  rw [bad, mass_step _ _ _ _ _ _ _ _ his]
  by_cases hb : 1 / (q : ℝ) < |∑ j, w j * sign (z i) (r j)|
  · rw [ite_eq_left hb]
    split <;> norm_num
  rw [ite_eq_right hb, ite_eq_right]
  push Not
  rw [add_sub_right_comm, card_insert_of_notMem his, Nat.cast_add, Nat.cast_one, add_div]
  exact (abs_add_le _ _).trans (add_le_add (not_lt.mp h) (not_lt.mp hb))

/-- This bound is for each fixed pattern separately. At each step we
account for the parent fiber and its M extensions on the fresh row. -/
private theorem bad_prob (hq : 0 < q) (hsize : Fintype.card ι ≤ q)
    (ha : A.Nonempty) (hs : Spread q A U) (hS : S ⊆ U) (ht : T ⊆ U)
    (hd : Disjoint S T) (a : Addr ι M) (z : Bits ι) :
    (𝔼 y, bad q A T a S z y) ≤ ((M : ℝ) + 3) ^ S.card / 2 ^ (q ^ 2) := by
  induction S using Finset.induction_on generalizing T a with
  | empty =>
    simp [bad, mass, base, score]
  | @insert i S hi ih =>
    obtain ⟨hiU, hSU⟩ := insert_subset_iff.mp hS
    obtain ⟨hit, hst⟩ := disjoint_insert_left.mp hd
    rw [NOF.Cube.expect_update (X := fun _ => Fin M → Bool) i]
    refine le_trans (expect_le_expect fun y _ => row_step hq hsize ha hs ht hiU hi hit a z y) ?_
    rw [expect_add_distrib, expect_add_distrib, expect_sum_comm, Fintype.expect_const]
    let e := ((M : ℝ) + 3) ^ S.card / 2 ^ (q ^ 2)
    have hj (j : Fin M) : (𝔼 y, bad q A (insert i T) (Function.update a i j) S z y) ≤ e :=
      ih hSU (insert_subset hiU ht) (disjoint_insert_right.mpr ⟨hi, hst⟩) _
    refine le_trans (add_le_add_left (add_le_add (ih hSU ht hst a)
      (sum_le_sum fun j _ => hj j)) _) ?_
    rw [card_insert_of_notMem hi, pow_succ ((M : ℝ) + 3), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold e
    have h1 : (1 : ℝ) ≤ ((M : ℝ) + 3) ^ S.card :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])
    rw [← mul_div_assoc, ← add_div, ← add_div, div_le_div_iff_of_pos_right (by positivity)]
    linarith

private theorem tail_small {n s : ℕ} (hq : 64 ≤ q) (hn : 64 * n ≤ q) (hs : s ≤ n) :
    (2 : ℝ) ^ n * (2 ^ n * (((width q : ℝ) + 3) ^ s / 2 ^ (q ^ 2))) ≤ 1 / 256 ^ n := by
  have hw : width q + 3 ≤ 2 ^ (5 * q) := by
    have hp : 1 ≤ q ^ 4 := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 2 ^ 12 * q ^ 4 := by unfold width rate; omega
      _ ≤ 2 ^ 12 * (2 ^ q) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        Nat.lt_two_pow_self.le _)
      _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hw' : (width q : ℝ) + 3 ≤ 2 ^ (5 * q) := by exact_mod_cast hw
  have hh : n + (n + 5 * q * s) + 8 * n ≤ q ^ 2 := by
    nlinarith [Nat.mul_le_mul_left q hn, Nat.mul_le_mul_left q hs]
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw' s) (by positivity))
    (by positivity)) (by positivity)) ?_
  rw [show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hh

/-- For a fixed output pattern the match count is within a factor of
`1 ± 1/64` of its mean, with a residual whose average is tiny even
after multiplying by the maximum likelihood on all the fixed rows. -/
theorem table_concentration (hq : 64 ≤ q) (hn : 64 * Fintype.card ι ≤ q)
    {D : Finset (Addr ι (width q))} (ha : D.Nonempty) (hs : Spread q D U) (z : Bits ι) :
    ∃ e : Table ι (width q) → ℝ, (∀ y, 0 ≤ e y) ∧
      (2 : ℝ) ^ Fintype.card ι * (𝔼 y, e y) ≤ 1 / 256 ^ Fintype.card ι ∧
      ∀ y, ((63 / 64 - e y) * D.card ≤ ∑ x ∈ D, score U z x y) ∧
        (∑ x ∈ D, score U z x y) ≤ (65 / 64 + e y) * D.card := by
  have hD : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr ha
  obtain ⟨a, hda⟩ := ha
  have hp := bad_prob (by omega : 0 < q) (by omega) ⟨a, hda⟩ hs (Subset.refl U)
    (empty_subset U) (disjoint_empty_right _) a z
  let n := Fintype.card ι
  refine ⟨fun y => 2 ^ n * bad q D ∅ a U z y, fun y => ?_, ?_, fun y => ?_⟩
  · simp only [bad]
    split <;> positivity
  · rw [← mul_expect]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity))
      (by positivity)).trans (tail_small hq hn (card_le_univ U))
  · have hm : mass q D ∅ a U z y * D.card = ∑ x ∈ D, score U z x y := by
      simp only [mass, card_empty, pow_zero, fiber_empty]
      field_simp
    have hb : base q D ∅ a = 1 := by simp [base, hD.ne']
    have hu := card_le_univ U
    have hl : (U.card : ℝ) / q ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
      exact_mod_cast (show 64 * U.card ≤ q by omega)
    simp only [bad, hb]
    split
    next =>
      have hh : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hsum : (∑ x ∈ D, score U z x y) ≤ 2 ^ n * D.card := by
        refine (sum_le_sum (s := D) fun x _ => (score_le U z x y).trans
          (pow_le_pow_right₀ (by norm_num) hu)).trans_eq ?_
        rw [sum_const, nsmul_eq_mul, mul_comm]
      exact ⟨le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hD.le)
        (sum_nonneg fun x _ => score_nonneg _ _ _ _),
        hsum.trans (mul_le_mul_of_nonneg_right (by linarith) hD.le)⟩
    next h =>
      obtain ⟨h₁, h₂⟩ := abs_le.mp ((not_lt.mp h).trans hl)
      rw [← hm]
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) hD.le,
        mul_le_mul_of_nonneg_right (by linarith) hD.le⟩

end
end CommunicationComplexity.SBP.Index
