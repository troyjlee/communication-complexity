import CommunicationComplexity.Disjointness.Distribution
import Mathlib.Tactic.LinearCombination

/-!
# Sampling identities for the hard distribution

A *partition* is a pair `p = (T, i)` with `|T| = 2k - 1` and `i ∉ T` (`parts k`). It splits the
ground set `Fin (4k - 1)` into Bob's side `T₂ = T`, the distinguished coordinate `i`, and Alice's
side `T₁ = (insert i T)ᶜ`, also of size `2k - 1`. `flip (T, i) = ((insert i T)ᶜ, i)` exchanges
the two sides.

For a row family `A` and a column family `B` (sets of subsets, with decidable membership):

* `row k s A (T, i)` counts the `k`-sets `x ∈ A` with `x ⊆ Tᶜ` and `i ∈ x ↔ s`. Divided by
  `D = C(2k-1, k)` it is the plan's `p_s`: the density of `A` among the `k`-subsets of `T₁`
  (`s = false`), or among the sets `{i} ∪` a `(k-1)`-subset of `T₁` (`s = true`).
* `col k t B p = row k t B (flip p)` counts the `k`-sets `y ∈ B` with `y ⊆ insert i T` and
  `i ∈ y ↔ t`. Divided by `D` it is `q_t`.

## Main results

* `card_compat`: a pair of `k`-sets in the slice `S_{s ∧ t}` is compatible with exactly
  `compatCount k s t` partitions in mode `(s, t)`, and a pair outside it with none. The count is
  computed coordinate by coordinate from the forced-in, forced-out count
  `card_powersetCard_filter_subset_disjoint`.
* `sum_row_mul_col`: swapping the sums,
  `∑_p row_s(A) col_t(B) = compatCount k s t · |(A × B) ∩ S_{s ∧ t}|`.
* `compatCount_mul_card_slice`: the normalization `compatCount · |S_{s ∧ t}| = |parts| · D²`,
  from the case where `A` and `B` are all sets (`row_univ`: every count is then `D`).
* `expect_row_mul_col`, the four identities (3): `E[p_s q_t] = μ_{s ∧ t}(A × B)` for the uniform
  partition. So `E[p₀q₀] = E[p₁q₀] = E[p₀q₁] = μ_0(A × B)` and `E[p₁q₁] = μ_1(A × B)`.
* Iterated averaging: `sum_parts` (fix `T₂ = T`, then `i ∈ Tᶜ`), `sum_parts_side1` (fix `T₁`,
  then `i ∈ T₁ᶜ`), and `sum_parts_flip`. With `famSet A T` the members of `A` among the `k`-subsets
  of `Tᶜ`, `sum_row_false` and `sum_row_true` give `∑_{i ∈ Tᶜ} row_s(A)(T, i) = k |famSet A T|`
  for `|T| = 2k - 1`: the average of `p₀` over `i` is the density of `A` in `Tᶜ`.
  `col_false_eq`: Bob's mode-`0` count does not depend on `i`.

The identities are equalities of finite sums. They replace the plan's sampling laws: the
uniform partition is the normalized sum over `parts k`, and the constant fibers are counted
directly.
-/

namespace CommunicationComplexity.Disjointness

open Finset

section Count

variable {α : Type*} [DecidableEq α]

/-- **Forced-in, forced-out count.** If `P ⊆ V` is disjoint from `Q` and `|P| ≤ m`, the
`m`-subsets of `V` containing `P` and avoiding `Q` number `C(|V \ (P ∪ Q)|, m - |P|)`. -/
theorem card_powersetCard_filter_subset_disjoint (V P Q : Finset α) (hP : P ⊆ V)
    (hPQ : Disjoint P Q) {m : ℕ} (hm : P.card ≤ m) :
    ((V.powersetCard m).filter fun T => P ⊆ T ∧ Disjoint T Q).card =
      (V \ (P ∪ Q)).card.choose (m - P.card) := by
  rw [← card_powersetCard]
  refine card_nbij' (fun T => T \ P) (fun S => S ∪ P) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨hTV, hTc⟩, hPT, hTQ⟩ := hT
    simp only [mem_coe, mem_powersetCard]
    refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨haT, haP⟩ := mem_sdiff.1 ha
      refine mem_sdiff.2 ⟨hTV haT, fun h => ?_⟩
      rcases mem_union.1 h with h | h
      · exact haP h
      · exact disjoint_left.1 hTQ haT h
    · rw [card_sdiff_of_subset hPT, hTc]
  · intro S hS
    simp only [mem_coe, mem_powersetCard] at hS
    obtain ⟨hSV, hSc⟩ := hS
    have hSP : Disjoint S P := disjoint_left.2 fun a ha haP =>
      (mem_sdiff.1 (hSV ha)).2 (mem_union_left _ haP)
    simp only [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨union_subset (fun a ha => (mem_sdiff.1 (hSV ha)).1) hP, ?_⟩, subset_union_right,
      ?_⟩
    · rw [card_union_of_disjoint hSP, hSc]
      omega
    · refine disjoint_left.2 fun a ha haQ => ?_
      rcases mem_union.1 ha with h | h
      · exact (mem_sdiff.1 (hSV h)).2 (mem_union_right _ haQ)
      · exact disjoint_left.1 hPQ h haQ
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard] at hT
    exact sdiff_union_of_subset hT.2.1
  · intro S hS
    simp only [mem_coe, mem_powersetCard] at hS
    have hSP : Disjoint S P := disjoint_left.2 fun a ha haP =>
      (mem_sdiff.1 (hS.1 ha)).2 (mem_union_left _ haP)
    exact union_sdiff_cancel_right hSP

end Count

variable {k : ℕ}

/-- The partitions `(T, i)`: `|T| = 2k - 1` and `i ∉ T`. Bob's side is `T₂ = T`, Alice's side
is `T₁ = (insert i T)ᶜ`, and `i` is the distinguished coordinate. -/
def parts (k : ℕ) : Finset (Finset (Pt k) × Pt k) :=
  (univ.powersetCard (2 * k - 1) ×ˢ univ).filter fun p => p.2 ∉ p.1

/-- `(x, y)` is compatible with `p = (T, i)` in mode `(s, t)`: `x ⊆ Tᶜ` with `i ∈ x ↔ s`, and
`y ⊆ insert i T` with `i ∈ y ↔ t`. -/
abbrev Compat (s t : Bool) (p : Finset (Pt k) × Pt k) (xy : Finset (Pt k) × Finset (Pt k)) :
    Prop :=
  (xy.1 ⊆ p.1ᶜ ∧ (p.2 ∈ xy.1 ↔ s = true)) ∧ (xy.2 ⊆ insert p.2 p.1 ∧ (p.2 ∈ xy.2 ↔ t = true))

/-- A compatible pair meets in `{i}` or nothing, according to the mode. -/
theorem inter_eq_of_compat {s t : Bool} {p : Finset (Pt k) × Pt k}
    {xy : Finset (Pt k) × Finset (Pt k)} (h : Compat s t p xy) :
    (xy.1 ∩ xy.2).card = sliceIndex (s && t) := by
  obtain ⟨⟨hx, hxs⟩, hy, hyt⟩ := h
  have hsub : xy.1 ∩ xy.2 ⊆ {p.2} := fun a ha => by
    obtain ⟨hax, hay⟩ := mem_inter.1 ha
    rcases mem_insert.1 (hy hay) with h | h
    · exact mem_singleton.2 h
    · exact absurd h (mem_compl.1 (hx hax))
  unfold sliceIndex
  cases s <;> cases t <;> simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true,
    iff_false, iff_true, Bool.and_self, ite_false, ite_true] at hxs hyt ⊢
  · exact card_eq_zero.2 (subset_singleton_iff.1 hsub |>.resolve_right fun h =>
      hxs (mem_of_mem_inter_left (h ▸ mem_singleton_self p.2 : p.2 ∈ xy.1 ∩ xy.2)))
  · exact card_eq_zero.2 (subset_singleton_iff.1 hsub |>.resolve_right fun h =>
      hxs (mem_of_mem_inter_left (h ▸ mem_singleton_self p.2 : p.2 ∈ xy.1 ∩ xy.2)))
  · exact card_eq_zero.2 (subset_singleton_iff.1 hsub |>.resolve_right fun h =>
      hyt (mem_of_mem_inter_right (h ▸ mem_singleton_self p.2 : p.2 ∈ xy.1 ∩ xy.2)))
  · rw [(subset_singleton_iff.1 hsub).resolve_left (nonempty_iff_ne_empty.1
      ⟨p.2, mem_inter.2 ⟨hxs, hyt⟩⟩), card_singleton]

/-- The fiber of the compatible partitions over a coordinate `i`. -/
theorem compat_iff {s t : Bool} {T : Finset (Pt k)} {i : Pt k} {x y : Finset (Pt k)} :
    (i ∉ T ∧ Compat s t (T, i) (x, y)) ↔
      ((i ∈ x ↔ s = true) ∧ (i ∈ y ↔ t = true)) ∧ (y.erase i ⊆ T ∧ Disjoint T (insert i x)) := by
  constructor
  · rintro ⟨hiT, ⟨hx, hxs⟩, hy, hyt⟩
    refine ⟨⟨hxs, hyt⟩, fun a ha => ?_, disjoint_left.2 fun a haT ha => ?_⟩
    · obtain ⟨hai, hay⟩ := mem_erase.1 ha
      exact (mem_insert.1 (hy hay)).resolve_left hai
    · rcases mem_insert.1 ha with rfl | hax
      · exact hiT haT
      · exact mem_compl.1 (hx hax) haT
  · rintro ⟨⟨hxs, hyt⟩, hyT, hTx⟩
    refine ⟨fun hiT => disjoint_left.1 hTx hiT (mem_insert_self i x),
      ⟨fun a hax => mem_compl.2 fun haT => disjoint_left.1 hTx haT (mem_insert_of_mem hax), hxs⟩,
      fun a hay => ?_, hyt⟩
    by_cases hai : a = i
    · exact hai ▸ mem_insert_self i T
    · exact mem_insert_of_mem (hyT (mem_erase.2 ⟨hai, hay⟩))

/-- Count the compatible partitions coordinate by coordinate. -/
theorem card_compat_eq_sum (s t : Bool) (x y : Finset (Pt k)) :
    ((parts k).filter fun p => Compat s t p (x, y)).card =
      ∑ i, ((univ.powersetCard (2 * k - 1)).filter fun T =>
        ((i ∈ x ↔ s = true) ∧ (i ∈ y ↔ t = true)) ∧
          (y.erase i ⊆ T ∧ Disjoint T (insert i x))).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun i _ => ?_
  refine card_nbij' (fun p => p.1) (fun T => (T, i)) ?_ ?_ ?_ ?_
  · rintro ⟨T, i'⟩ h
    simp only [mem_coe, mem_filter, parts, mem_product, mem_powersetCard, mem_univ,
      and_true, subset_univ, true_and] at h ⊢
    obtain ⟨⟨⟨hT, hi'T⟩, hc⟩, rfl⟩ := h
    exact ⟨hT, compat_iff.1 ⟨hi'T, hc⟩⟩
  · intro T h
    simp only [mem_coe, mem_filter, parts, mem_product, mem_powersetCard, mem_univ,
      and_true, subset_univ, true_and] at h ⊢
    have := compat_iff.2 h.2
    exact ⟨⟨h.1, this.1⟩, this.2⟩
  · rintro ⟨T, i'⟩ h
    simp only [mem_coe, mem_filter] at h
    simp [h.2]
  · intro T _
    rfl

/-- The number of `T` for one coordinate in the right pattern. -/
def fiberCount (k : ℕ) (s t : Bool) : ℕ :=
  (4 * k - 1 - (if t then k - 1 else k) - (if s then k else k + 1)).choose
    (2 * k - 1 - (if t then k - 1 else k))

/-- The number of coordinates in the right pattern. -/
def patternCount (k : ℕ) (s t : Bool) : ℕ :=
  match s, t with
  | false, false => 2 * k - 1
  | true, false => k
  | false, true => k
  | true, true => 1

/-- The number of partitions compatible with a pair in the slice of mode `(s, t)`. -/
def compatCount (k : ℕ) (s t : Bool) : ℕ := patternCount k s t * fiberCount k s t

theorem inter_subset_singleton {s t : Bool} {x y : Finset (Pt k)} {i : Pt k}
    (hxy : (x ∩ y).card = sliceIndex (s && t)) (hxs : i ∈ x ↔ s = true) (hyt : i ∈ y ↔ t = true) :
    x ∩ y ⊆ {i} := by
  unfold sliceIndex at hxy
  cases s <;> cases t <;> simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true,
    Bool.and_self, ite_false, ite_true, iff_true, iff_false] at hxy hxs hyt
  · rw [card_eq_zero.1 hxy]; exact empty_subset _
  · rw [card_eq_zero.1 hxy]; exact empty_subset _
  · rw [card_eq_zero.1 hxy]; exact empty_subset _
  · obtain ⟨a, ha⟩ := card_eq_one.1 hxy
    have : i ∈ x ∩ y := mem_inter.2 ⟨hxs, hyt⟩
    rw [ha] at this ⊢
    rw [mem_singleton.1 this]

theorem card_fiber (hk : 1 ≤ k) {s t : Bool} {x y : Finset (Pt k)} (hx : x.card = k)
    (hy : y.card = k) (hxy : (x ∩ y).card = sliceIndex (s && t)) (i : Pt k) :
    ((univ.powersetCard (2 * k - 1)).filter fun T =>
        ((i ∈ x ↔ s = true) ∧ (i ∈ y ↔ t = true)) ∧
          (y.erase i ⊆ T ∧ Disjoint T (insert i x))).card =
      if (i ∈ x ↔ s = true) ∧ (i ∈ y ↔ t = true) then fiberCount k s t else 0 := by
  split_ifs with hpat
  · obtain ⟨hxs, hyt⟩ := hpat
    have hsub := inter_subset_singleton hxy hxs hyt
    have hdisj : Disjoint (y.erase i) (insert i x) := disjoint_left.2 fun a ha hax => by
      obtain ⟨hai, hay⟩ := mem_erase.1 ha
      rcases mem_insert.1 hax with h | h
      · exact hai h
      · exact hai (mem_singleton.1 (hsub (mem_inter.2 ⟨h, hay⟩)))
    have hP : (y.erase i).card = if t then k - 1 else k := by
      cases t
      · rw [erase_eq_of_notMem (by simpa using hyt), hy]; rfl
      · rw [card_erase_of_mem (by simpa using hyt), hy]; rfl
    have hQ : (insert i x).card = if s then k else k + 1 := by
      cases s
      · rw [card_insert_of_notMem (by simpa using hxs), hx]; rfl
      · rw [insert_eq_of_mem (by simpa using hxs), hx]; rfl
    rw [filter_congr (q := fun T => y.erase i ⊆ T ∧ Disjoint T (insert i x))
      (fun T _ => and_iff_right ⟨hxs, hyt⟩)]
    rw [card_powersetCard_filter_subset_disjoint univ _ _ (subset_univ _) hdisj (by
      rw [hP]; split_ifs <;> omega)]
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hdisj, card_univ_pt, hP, hQ,
      fiberCount]
    congr 1
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun T _ h => hpat h.1

theorem card_pattern {s t : Bool} {x y : Finset (Pt k)} (hk : 1 ≤ k) (hx : x.card = k)
    (hy : y.card = k) (hxy : (x ∩ y).card = sliceIndex (s && t)) :
    (univ.filter fun i : Pt k => (i ∈ x ↔ s = true) ∧ (i ∈ y ↔ t = true)).card =
      patternCount k s t := by
  unfold sliceIndex at hxy
  cases s <;> cases t <;> simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true,
    Bool.and_self, ite_false, ite_true, iff_true, iff_false] at hxy ⊢
  · have : (univ.filter fun i : Pt k => i ∉ x ∧ i ∉ y) = (x ∪ y)ᶜ := by
      ext i; simp
    rw [this, card_compl, Fintype.card_fin, card_union_of_disjoint
      (disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 hxy)), hx, hy, patternCount]
    omega
  · have : (univ.filter fun i : Pt k => i ∉ x ∧ i ∈ y) = y \ x := by
      ext i; simp [and_comm]
    rw [this, card_sdiff, hxy, hy, patternCount]
    simp
  · have : (univ.filter fun i : Pt k => i ∈ x ∧ i ∉ y) = x \ y := by
      ext i; simp
    rw [this, card_sdiff, inter_comm y x, hxy, hx, patternCount]
    simp
  · have : (univ.filter fun i : Pt k => i ∈ x ∧ i ∈ y) = x ∩ y := by
      ext i; simp
    rw [this, hxy, patternCount]

/-- **Constant fibers.** A pair in the slice of mode `(s, t)` is compatible with exactly
`compatCount k s t` partitions; a pair of `k`-sets outside it with none. -/
theorem card_compat (hk : 1 ≤ k) (s t : Bool) {xy : Finset (Pt k) × Finset (Pt k)}
    (hxy : xy ∈ ksets k ×ˢ ksets k) :
    ((parts k).filter fun p => Compat s t p xy).card =
      if xy ∈ slice k (sliceIndex (s && t)) then compatCount k s t else 0 := by
  obtain ⟨x, y⟩ := xy
  simp only [mem_product, ksets, mem_powersetCard, subset_univ, true_and] at hxy
  split_ifs with hs
  · simp only [slice, mem_filter] at hs
    rw [card_compat_eq_sum]
    simp only [card_fiber hk hxy.1 hxy.2 hs.2]
    rw [← sum_filter, sum_const, smul_eq_mul,
      card_pattern hk hxy.1 hxy.2 hs.2, compatCount]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hc
    apply hs
    simp only [slice, mem_filter, mem_product, ksets, mem_powersetCard, subset_univ, true_and]
    exact ⟨hxy, inter_eq_of_compat hc⟩

/-- Alice's count at `p = (T, i)` in mode `s`: the `k`-sets `x ∈ A` with `x ⊆ Tᶜ` and
`i ∈ x ↔ s`. Its density among the `C(2k-1, k)` candidates is `p_s` in the plan. -/
def row (k : ℕ) (s : Bool) (A : Set (Finset (Pt k))) [DecidablePred (· ∈ A)]
    (p : Finset (Pt k) × Pt k) : ℕ :=
  ((ksets k).filter fun x => x ∈ A ∧ x ⊆ p.1ᶜ ∧ (p.2 ∈ x ↔ s = true)).card

/-- Exchange the two sides of a partition: `(T, i) ↦ ((insert i T)ᶜ, i)`. -/
def flip (p : Finset (Pt k) × Pt k) : Finset (Pt k) × Pt k := ((insert p.2 p.1)ᶜ, p.2)

/-- Bob's count at `p = (T, i)` in mode `t`: the `k`-sets `y ∈ B` with `y ⊆ insert i T` and
`i ∈ y ↔ t`. It is Alice's count at the flipped partition. -/
def col (k : ℕ) (t : Bool) (B : Set (Finset (Pt k))) [DecidablePred (· ∈ B)]
    (p : Finset (Pt k) × Pt k) : ℕ :=
  row k t B (flip p)

variable (A B : Set (Finset (Pt k))) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]

theorem col_eq (t : Bool) (p : Finset (Pt k) × Pt k) :
    col k t B p =
      ((ksets k).filter fun y => y ∈ B ∧ y ⊆ insert p.2 p.1 ∧ (p.2 ∈ y ↔ t = true)).card := by
  simp only [col, row, flip, compl_compl]

/-- **Swapping the sums.** `∑_p row_s(A) · col_t(B)` counts the pairs `(x, y) ∈ A × B` in the
slice of mode `(s, t)`, each with its `compatCount k s t` compatible partitions. -/
theorem sum_row_mul_col (hk : 1 ≤ k) (s t : Bool) :
    ∑ p ∈ parts k, row k s A p * col k t B p =
      compatCount k s t *
        ((slice k (sliceIndex (s && t))).filter fun xy => xy.1 ∈ A ∧ xy.2 ∈ B).card := by
  have h1 : ∀ p, row k s A p * col k t B p = ∑ xy ∈ ksets k ×ˢ ksets k,
      if (xy.1 ∈ A ∧ xy.2 ∈ B) ∧ Compat s t p xy then 1 else 0 := by
    intro p
    rw [col_eq, row, ← card_product, ← filter_product, card_filter]
    refine sum_congr rfl fun xy _ => ?_
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [sum_congr rfl fun p _ => h1 p, sum_comm]
  have h2 : ∀ xy ∈ ksets k ×ˢ ksets k,
      (∑ p ∈ parts k, if (xy.1 ∈ A ∧ xy.2 ∈ B) ∧ Compat s t p xy then 1 else 0) =
        if xy ∈ slice k (sliceIndex (s && t)) ∧ (xy.1 ∈ A ∧ xy.2 ∈ B) then compatCount k s t
        else 0 := by
    intro xy hxy
    by_cases hC : xy.1 ∈ A ∧ xy.2 ∈ B
    · simp only [hC, true_and, and_true]
      rw [← card_filter, card_compat hk s t hxy]
    · simp [hC]
  rw [sum_congr rfl h2, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have : ((ksets k ×ˢ ksets k).filter fun xy =>
      xy ∈ slice k (sliceIndex (s && t)) ∧ (xy.1 ∈ A ∧ xy.2 ∈ B)) =
      (slice k (sliceIndex (s && t))).filter fun xy => xy.1 ∈ A ∧ xy.2 ∈ B := by
    ext xy
    simp only [slice, mem_filter]
    tauto
  rw [this]

/-- There are `C(2k - 1, k)` candidates for each count. -/
theorem row_univ (hk : 1 ≤ k) (s : Bool) {p : Finset (Pt k) × Pt k} (hp : p ∈ parts k) :
    row k s Set.univ p = (2 * k - 1).choose k := by
  obtain ⟨T, i⟩ := p
  simp only [parts, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and,
    mem_univ, and_true] at hp
  obtain ⟨hT, hiT⟩ := hp
  unfold row ksets
  cases s
  · rw [filter_congr (q := fun x => ∅ ⊆ x ∧ Disjoint x (insert i T)) (fun x _ => by
      simp only [Set.mem_univ, true_and, Bool.false_eq_true, iff_false, empty_subset]
      constructor
      · rintro ⟨hx, hix⟩
        refine disjoint_left.2 fun a hax ha => ?_
        rcases mem_insert.1 ha with rfl | haT
        · exact hix hax
        · exact mem_compl.1 (hx hax) haT
      · intro h
        exact ⟨fun a hax => mem_compl.2 fun haT => disjoint_left.1 h hax (mem_insert_of_mem haT),
          fun hix => disjoint_left.1 h hix (mem_insert_self i T)⟩)]
    rw [card_powersetCard_filter_subset_disjoint univ ∅ _ (empty_subset _) (disjoint_empty_left _)
      (by simp), card_sdiff_of_subset (subset_univ _), empty_union, card_univ_pt,
      card_insert_of_notMem hiT, hT, card_empty, Nat.sub_zero]
    congr 1
    omega
  · rw [filter_congr (q := fun x => {i} ⊆ x ∧ Disjoint x T) (fun x _ => by
      simp only [Set.mem_univ, true_and, iff_true, singleton_subset_iff]
      constructor
      · rintro ⟨hx, hix⟩
        exact ⟨hix, disjoint_left.2 fun a hax haT => mem_compl.1 (hx hax) haT⟩
      · rintro ⟨hix, h⟩
        exact ⟨fun a hax => mem_compl.2 fun haT => disjoint_left.1 h hax haT, hix⟩)]
    rw [card_powersetCard_filter_subset_disjoint univ {i} _ (subset_univ _)
      (disjoint_singleton_left.2 hiT) (by simp; omega), card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint (disjoint_singleton_left.2 hiT), card_univ_pt, hT, card_singleton]
    rw [show 4 * k - 1 - (1 + (2 * k - 1)) = 2 * (k - 1) + 1 by omega,
      show k - 1 = k - 1 from rfl, show 2 * k - 1 = 2 * (k - 1) + 1 by omega,
      show k = (k - 1) + 1 by omega]
    simp only [Nat.add_sub_cancel]
    exact (Nat.choose_symm_half (k - 1)).symm

theorem parts_nonempty (hk : 1 ≤ k) : (parts k).Nonempty := by
  have hn : 0 < 4 * k - 1 := by omega
  obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq (s := (univ : Finset (Pt k)).erase ⟨0, hn⟩)
    (n := 2 * k - 1) (by rw [card_erase_of_mem (mem_univ _), card_univ_pt]; omega)
  refine ⟨(T, ⟨0, hn⟩), ?_⟩
  simp only [parts, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, mem_univ,
    and_true]
  exact ⟨hTc, fun h => (mem_erase.1 (hTsub h)).1 rfl⟩

theorem flip_mem_parts (hk : 1 ≤ k) {p : Finset (Pt k) × Pt k} (hp : p ∈ parts k) :
    flip p ∈ parts k := by
  obtain ⟨T, i⟩ := p
  simp only [parts, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and,
    mem_univ, and_true, flip] at hp ⊢
  refine ⟨?_, fun h => mem_compl.1 h (mem_insert_self i T)⟩
  rw [card_compl, Fintype.card_fin, card_insert_of_notMem hp.2, hp.1]
  omega

theorem flip_flip {p : Finset (Pt k) × Pt k} (hp : p ∈ parts k) : flip (flip p) = p := by
  obtain ⟨T, i⟩ := p
  simp only [parts, mem_filter] at hp
  simp only [flip, Prod.mk.injEq, and_true]
  ext a
  simp only [mem_compl, mem_insert]
  constructor
  · intro h
    by_contra haT
    exact h (Or.inr fun h' => h'.elim (fun hai => h (Or.inl hai)) haT)
  · intro haT h
    rcases h with rfl | h
    · exact hp.2 haT
    · exact h (Or.inr haT)

/-- **Normalization.** `compatCount k s t · |S_j| = |parts| · C(2k-1, k)²`, obtained from the
swapped sum with `A` and `B` all sets. -/
theorem compatCount_mul_card_slice (hk : 1 ≤ k) (s t : Bool) :
    compatCount k s t * (slice k (sliceIndex (s && t))).card =
      (parts k).card * ((2 * k - 1).choose k) ^ 2 := by
  have := sum_row_mul_col Set.univ Set.univ hk s t
  simp only [Set.mem_univ, and_self, filter_true_of_mem fun _ _ => trivial] at this
  rw [← this, sum_congr rfl fun p hp => by rw [col, row_univ hk s hp,
    row_univ hk t (flip_mem_parts hk hp)], sum_const, smul_eq_mul, sq]

/-! ### Iterated averaging -/

/-- A sum over partitions is a sum over `T` and then over `i ∉ T`. -/
theorem sum_parts {M : Type*} [AddCommMonoid M] (f : Finset (Pt k) × Pt k → M) :
    ∑ p ∈ parts k, f p = ∑ T ∈ univ.powersetCard (2 * k - 1), ∑ i ∈ Tᶜ, f (T, i) := by
  rw [parts, sum_filter, sum_product]
  refine sum_congr rfl fun T _ => ?_
  rw [← sum_filter]
  congr 1
  ext i
  simp

theorem card_parts (hk : 1 ≤ k) :
    (parts k).card = (4 * k - 1).choose (2 * k - 1) * (2 * k) := by
  rw [card_eq_sum_ones, sum_parts]
  simp only [sum_const, smul_eq_mul, mul_one]
  rw [sum_congr rfl fun T hT => by
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.1 hT).2]]
  rw [sum_const, card_powersetCard, card_univ_pt, smul_eq_mul]
  congr 1
  omega

/-- Flipping is a bijection of the partitions. -/
theorem sum_parts_flip {M : Type*} [AddCommMonoid M] (hk : 1 ≤ k)
    (f : Finset (Pt k) × Pt k → M) : ∑ p ∈ parts k, f (flip p) = ∑ p ∈ parts k, f p :=
  sum_nbij' flip flip (fun _ hp => flip_mem_parts hk hp) (fun _ hp => flip_mem_parts hk hp)
    (fun _ hp => flip_flip hp) (fun _ hp => flip_flip hp) fun _ _ => rfl

/-- **Iterated averaging with `T₁` fixed.** A sum over partitions is a sum over Alice's side `T₁`
and then over `i ∉ T₁`. -/
theorem sum_parts_side1 {M : Type*} [AddCommMonoid M] (hk : 1 ≤ k)
    (f : Finset (Pt k) × Pt k → M) :
    ∑ p ∈ parts k, f p = ∑ T ∈ univ.powersetCard (2 * k - 1), ∑ i ∈ Tᶜ, f (flip (T, i)) := by
  rw [← sum_parts_flip hk, sum_parts]

/-- The members of `A` among the `k`-subsets of `Tᶜ`. -/
def famSet (T : Finset (Pt k)) : Finset (Finset (Pt k)) :=
  (ksets k).filter fun x => x ∈ A ∧ x ⊆ Tᶜ

theorem row_eq_filter (s : Bool) (T : Finset (Pt k)) (i : Pt k) :
    row k s A (T, i) = ((famSet A T).filter fun x => (i ∈ x ↔ s = true)).card := by
  rw [row, famSet, filter_filter]
  simp only [and_assoc]

theorem row_false_add_row_true (T : Finset (Pt k)) (i : Pt k) :
    row k false A (T, i) + row k true A (T, i) = (famSet A T).card := by
  rw [row_eq_filter, row_eq_filter, add_comm]
  simp only [Bool.false_eq_true, iff_false, iff_true]
  exact card_filter_add_card_filter_not _

/-- Each member of `famSet A T` has its `k` elements in `Tᶜ`: summing `row_true` over `i ∈ Tᶜ`
gives `k · |famSet A T|`. -/
theorem sum_row_true (T : Finset (Pt k)) :
    ∑ i ∈ Tᶜ, row k true A (T, i) = k * (famSet A T).card := by
  simp only [row_eq_filter, iff_true, card_filter]
  rw [sum_comm, card_eq_sum_ones, mul_sum, mul_one]
  refine sum_congr rfl fun x hx => ?_
  simp only [famSet, ksets, mem_filter, mem_powersetCard, subset_univ, true_and] at hx
  rw [← card_filter, show (Tᶜ.filter fun i => i ∈ x) = x from ?_, hx.1]
  ext i
  simp only [mem_filter, and_iff_right_iff_imp]
  exact fun h => hx.2.2 h

/-- **Averaging over `i` with `T` fixed**: `∑_{i ∈ Tᶜ} row_false = k · |famSet A T|`, i.e. the
average of `p₀` over `i` is the density of `A` among the `k`-subsets of `Tᶜ`. -/
theorem sum_row_false {T : Finset (Pt k)} (hT : T.card = 2 * k - 1) (hk : 1 ≤ k) :
    ∑ i ∈ Tᶜ, row k false A (T, i) = k * (famSet A T).card := by
  have h := sum_congr rfl fun i (_ : i ∈ Tᶜ) => row_false_add_row_true A T i
  rw [sum_add_distrib, sum_row_true, sum_const, card_compl, Fintype.card_fin, hT,
    smul_eq_mul] at h
  have : 4 * k - 1 - (2 * k - 1) = 2 * k := by omega
  rw [this] at h
  have h2 : 2 * k * (famSet A T).card = k * (famSet A T).card + k * (famSet A T).card := by ring
  omega

/-- Bob's mode-`0` count at `(T, i)` does not depend on `i`. -/
theorem col_false_eq {T : Finset (Pt k)} {i : Pt k} (hiT : i ∉ T) :
    col k false B (T, i) = ((ksets k).filter fun y => y ∈ B ∧ y ⊆ T).card := by
  rw [col_eq]
  congr 1
  refine filter_congr fun y _ => ?_
  simp only [Bool.false_eq_true, iff_false]
  constructor
  · rintro ⟨hB, hy, hiy⟩
    refine ⟨hB, fun a ha => (mem_insert.1 (hy ha)).resolve_left fun h => hiy (h ▸ ha)⟩
  · rintro ⟨hB, hy⟩
    exact ⟨hB, hy.trans (subset_insert _ _), fun h => hiT (hy h)⟩

theorem row_le (s : Bool) (p : Finset (Pt k) × Pt k) : row k s A p ≤ row k s Set.univ p :=
  card_le_card (monotone_filter_right _ fun _ _ h => ⟨Set.mem_univ _, h.2⟩)

/-- **The sampling identities (3).** With `D = C(2k-1, k)`, `p_s = row_s / D` and
`q_t = col_t / D`, the average of `p_s q_t` over the uniform partition is `μ_{s ∧ t}(A × B)`. -/
theorem expect_row_mul_col (hk : 1 ≤ k) (s t : Bool) :
    (∑ p ∈ parts k, ((row k s A p : ℝ) / (2 * k - 1).choose k) *
        ((col k t B p : ℝ) / (2 * k - 1).choose k)) / (parts k).card =
      (sliceDist hk (s && t)).eventMass (A ×ˢ B) := by
  have hD : (0 : ℝ) < (2 * k - 1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hP : (0 : ℝ) < (parts k).card := by exact_mod_cast (parts_nonempty hk).card_pos
  have hsum : (∑ p ∈ parts k, ((row k s A p : ℝ) / (2 * k - 1).choose k) *
        ((col k t B p : ℝ) / (2 * k - 1).choose k)) =
      (∑ p ∈ parts k, (row k s A p * col k t B p : ℕ)) / ((2 * k - 1).choose k) ^ 2 := by
    rw [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun p _ => ?_
    push_cast
    ring
  have hnorm : (compatCount k s t : ℝ) * (slice k (sliceIndex (s && t))).card =
      (parts k).card * ((2 * k - 1).choose k) ^ 2 := by
    exact_mod_cast compatCount_mul_card_slice hk s t
  have hslice : (0 : ℝ) < (slice k (sliceIndex (s && t))).card := by
    exact_mod_cast (slice_nonempty hk (s && t)).card_pos
  have hc : (0 : ℝ) < compatCount k s t := by
    by_contra h0
    have : (compatCount k s t : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hnorm
    have : (0 : ℝ) < (parts k).card * ((2 * k - 1).choose k) ^ 2 := by positivity
    linarith
  rw [hsum, sum_row_mul_col A B hk s t, sliceDist, FinDist.eventMass_uniform]
  push_cast
  have hfilter : ((slice k (sliceIndex (s && t))).filter fun xy => xy ∈ A ×ˢ B) =
      (slice k (sliceIndex (s && t))).filter fun xy => xy.1 ∈ A ∧ xy.2 ∈ B := rfl
  rw [hfilter, div_div, div_eq_div_iff (by positivity) hslice.ne']
  linear_combination (((slice k (sliceIndex (s && t))).filter fun xy => xy.1 ∈ A ∧ xy.2 ∈ B).card : ℝ) *
    hnorm

end CommunicationComplexity.Disjointness
