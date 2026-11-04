import CommunicationComplexity.Probability.Events
import CommunicationComplexity.Examples.Disjointness

/-!
# The hard distribution for Disjointness

Fix `k ≥ 1` and the ground set `Fin (4k - 1)` (`Pt k`). The slice `S_j` (`slice k j`) consists of
the pairs `(x, y)` of `k`-subsets with `|x ∩ y| = j`.

* `slice_zero_nonempty`, `slice_one_nonempty`: `S_0` and `S_1` are nonempty for `k ≥ 1`. These
  are proved before the uniform distributions are built.
* `sliceDist hk b`: `μ_0` (`b = false`) and `μ_1` (`b = true`), uniform on `S_0` and `S_1`.
* `hardDist hk`: `ν = (μ_0 + μ_1) / 2`, a `FinDist.mix` with fair weights.
* `eventMass_hardDist`: `ν(S) = (μ_0(S) + μ_1(S)) / 2`.
* `hardDist_disjoint`: `ν(DISJ = true) = 1/2`, since `S_0` consists of disjoint pairs and
  `S_1` of intersecting ones. `true` means disjoint, as in `Examples.disjointness`.
* `hardDist_inter_intersecting`: `ν(S ∩ {DISJ ≠ true}) = μ_1(S) / 2`.

Every set `S`, including every rectangle, is allowed; inputs outside `S_0 ∪ S_1` have mass `0`.
-/

namespace CommunicationComplexity.Disjointness

open Finset

/-- The ground set `Fin (4k - 1)`. -/
abbrev Pt (k : ℕ) := Fin (4 * k - 1)

variable {k : ℕ}

/-- The `k`-subsets of the ground set. -/
def ksets (k : ℕ) : Finset (Finset (Pt k)) := univ.powersetCard k

/-- Pairs of `k`-subsets meeting in exactly `j` elements. -/
def slice (k j : ℕ) : Finset (Finset (Pt k) × Finset (Pt k)) :=
  (ksets k ×ˢ ksets k).filter fun xy => (xy.1 ∩ xy.2).card = j

theorem card_univ_pt (k : ℕ) : (univ : Finset (Pt k)).card = 4 * k - 1 := by
  rw [card_univ, Fintype.card_fin]

theorem slice_zero_nonempty (hk : 1 ≤ k) : (slice k 0).Nonempty := by
  obtain ⟨x, -, hx⟩ := exists_subset_card_eq (s := (univ : Finset (Pt k))) (n := k)
    (by rw [card_univ_pt]; omega)
  obtain ⟨y, hy, hyc⟩ := exists_subset_card_eq (s := xᶜ) (n := k)
    (by rw [card_compl, Fintype.card_fin, hx]; omega)
  refine ⟨(x, y), ?_⟩
  simp only [slice, mem_filter, mem_product, ksets, mem_powersetCard, subset_univ, true_and]
  refine ⟨⟨hx, hyc⟩, card_eq_zero.2 (disjoint_iff_inter_eq_empty.1
    (disjoint_left.2 fun a hax hay => mem_compl.1 (hy hay) hax))⟩

theorem slice_one_nonempty (hk : 1 ≤ k) : (slice k 1).Nonempty := by
  obtain ⟨x, -, hx⟩ := exists_subset_card_eq (s := (univ : Finset (Pt k))) (n := k)
    (by rw [card_univ_pt]; omega)
  obtain ⟨c, hc⟩ : x.Nonempty := card_pos.1 (by omega)
  obtain ⟨y, hy, hyc⟩ := exists_subset_card_eq (s := xᶜ) (n := k - 1)
    (by rw [card_compl, Fintype.card_fin, hx]; omega)
  have hcy : c ∉ y := fun h => mem_compl.1 (hy h) hc
  refine ⟨(x, insert c y), ?_⟩
  simp only [slice, mem_filter, mem_product, ksets, mem_powersetCard, subset_univ, true_and]
  refine ⟨⟨hx, by rw [card_insert_of_notMem hcy, hyc]; omega⟩, ?_⟩
  have : x ∩ insert c y = {c} := by
    ext a
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hax, rfl | hay⟩
      · rfl
      · exact absurd hax (mem_compl.1 (hy hay))
    · rintro rfl
      exact ⟨hc, Or.inl rfl⟩
  rw [this, card_singleton]

/-- The slice index of `μ_b`: `S_0` for `b = false`, `S_1` for `b = true`. -/
def sliceIndex (b : Bool) : ℕ := if b then 1 else 0

theorem slice_nonempty (hk : 1 ≤ k) (b : Bool) : (slice k (sliceIndex b)).Nonempty := by
  cases b
  · exact slice_zero_nonempty hk
  · exact slice_one_nonempty hk

/-- `μ_0` (`b = false`) and `μ_1` (`b = true`): uniform on the slices `S_0` and `S_1`. -/
noncomputable def sliceDist (hk : 1 ≤ k) (b : Bool) : FinDist (Finset (Pt k) × Finset (Pt k)) :=
  FinDist.uniform (slice k (sliceIndex b)) (slice_nonempty hk b)

/-- The hard distribution `ν = (μ_0 + μ_1) / 2`. -/
noncomputable def hardDist (hk : 1 ≤ k) : FinDist (Finset (Pt k) × Finset (Pt k)) :=
  FinDist.mix (FinDist.uniform (univ : Finset Bool) univ_nonempty) (sliceDist hk)

theorem eventMass_hardDist (hk : 1 ≤ k) (S : Set (Finset (Pt k) × Finset (Pt k))) :
    (hardDist hk).eventMass S =
      ((sliceDist hk false).eventMass S + (sliceDist hk true).eventMass S) / 2 := by
  rw [hardDist, FinDist.eventMass_mix, Fintype.sum_bool]
  simp only [FinDist.uniform_prob, mem_univ, ite_true, card_univ, Fintype.card_bool]
  ring

theorem disjoint_of_mem_slice_zero {xy : Finset (Pt k) × Finset (Pt k)} (h : xy ∈ slice k 0) :
    Disjoint xy.1 xy.2 :=
  disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 (mem_filter.1 h).2)

theorem not_disjoint_of_mem_slice_one {xy : Finset (Pt k) × Finset (Pt k)} (h : xy ∈ slice k 1) :
    ¬ Disjoint xy.1 xy.2 := fun hd => by
  have := (mem_filter.1 h).2
  rw [disjoint_iff_inter_eq_empty.1 hd, card_empty] at this
  exact zero_ne_one this

theorem sliceDist_support (hk : 1 ≤ k) (b : Bool) {xy : Finset (Pt k) × Finset (Pt k)}
    (h : (sliceDist hk b).prob xy ≠ 0) : xy ∈ slice k (sliceIndex b) :=
  FinDist.mem_of_uniform_prob_ne_zero h

/-- Half of `ν` is on disjoint pairs: `ν(DISJ = true) = 1/2`. -/
theorem hardDist_disjoint (hk : 1 ≤ k) :
    (hardDist hk).eventMass
      {p | (Examples.disjointness (4 * k - 1)).value p.1 p.2 = true} = 1 / 2 := by
  rw [eventMass_hardDist]
  rw [FinDist.eventMass_eq_one_of_support _ fun xy h => by
      simpa using disjoint_of_mem_slice_zero (sliceDist_support hk false h),
    FinDist.eventMass_eq_zero_of_support _ fun xy h => by
      simpa using not_disjoint_of_mem_slice_one (sliceDist_support hk true h)]
  norm_num

/-- The intersecting mass of a set under `ν` is half its `μ_1`-mass. -/
theorem hardDist_inter_intersecting (hk : 1 ≤ k) (S : Set (Finset (Pt k) × Finset (Pt k))) :
    (hardDist hk).eventMass
      (S ∩ {p | (Examples.disjointness (4 * k - 1)).value p.1 p.2 ≠ true}) =
        (sliceDist hk true).eventMass S / 2 := by
  rw [eventMass_hardDist]
  rw [FinDist.eventMass_eq_zero_of_support _ fun xy h hxy => hxy.2 (by
      simpa using disjoint_of_mem_slice_zero (sliceDist_support hk false h)),
    FinDist.eventMass_inter_of_support _ fun xy h => by
      simpa using not_disjoint_of_mem_slice_one (sliceDist_support hk true h)]
  ring

end CommunicationComplexity.Disjointness
