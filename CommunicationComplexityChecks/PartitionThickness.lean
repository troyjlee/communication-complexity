import CommunicationComplexity

/-!
# Sanity checks for the Thickness Lemma

These examples test `thicknessLemma` (Stage 4 of `PARTITION_PLAN.md`, `Partition/Thickness.lean`):

* **a product set**: the full set `[2]^2` with `I = ι = Fin 2` satisfies the hypotheses with
  `d = 2`, and the lemma yields a nonempty `1/2`-thick `A' ⊆ A` with `|A'_I| ≥ 2`;
* **a set that is not thick**: the `5 × 5` grid plus the point `(5, 5)` in `[6]^2` has average
  degree `26 / 6 = 13 / 3 =: d` in both coordinates, but the right node `x₀ = 5` of `Graph_1` has
  one neighbour, fewer than `τ = d / 4 = 13 / 12`. So `A' = A` is not an answer, and the lemma
  still produces a thick `A' ⊊ A` with `|A'_I| ≥ 13`. One deletion step of the proof
  (`Thick.deleteNode`) is computed: it removes one point and lowers the potential from `12` to
  `10`;
* **`I = ∅`**: the hypotheses are vacuous, and the lemma applies to every `A` and `d > 0`;
* **`|I| = 1`**: for `I = {i}` and nonempty `A`, `A` itself is thick at the full average degree
  (so the case `n = 1` is trivial, as `PARTITION_PLAN.md` §1.3 says); a concrete instance with
  `A = [3]^2`, `I = {0}`, `d = 3`;
* **the conclusion is not vacuous**: whenever the hypotheses hold and `A` is nonempty, the
  produced `A'` is nonempty with `0 < |A_I| ≤ 2 |A'_I|`; the examples above show that the
  hypotheses are satisfiable with `A` nonempty.

The named helpers live in `CommunicationComplexityChecks.PartitionThickness`, to avoid clashes
with the checks of other stages.
-/

namespace CommunicationComplexityChecks.PartitionThickness

open CommunicationComplexity CommunicationComplexity.Partition

/-! ### Non-vacuity -/

/-- **The conclusion is not vacuous**: for nonempty `A`, the lemma's `A'` is nonempty and
`0 < |A_I| ≤ 2 |A'_I|`. -/
theorem thicknessLemma_nonempty {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (I : Finset ι) (A : Finset (ι → β)) (d : ℝ) (hd : 0 < d) (hdeg : ∀ i ∈ I, d ≤ avgDeg I i A)
    (hA : A.Nonempty) :
    ∃ A' ⊆ A, A'.Nonempty ∧ IsThick (d / (2 * I.card)) I A' ∧ 0 < (proj I A).card ∧
      (proj I A).card ≤ 2 * (proj I A').card := by
  obtain ⟨A', hsub, hthick, hcard⟩ := thicknessLemma I A d hd hdeg
  have h1 : 0 < (proj I A).card := Finset.card_pos.2 (hA.image _)
  have h2 : 0 < (proj I A').card := by omega
  exact ⟨A', hsub, Finset.image_nonempty.1 (Finset.card_pos.1 h2), hthick, h1, hcard⟩

/-! ### A product set -/

/-- The full set `[2]^2` with `I = ι = Fin 2` has `avgDeg = 4 / 2 = 2` in both coordinates. -/
theorem avgDeg_univ_fin2 (i : Fin 2) :
    avgDeg Finset.univ i (Finset.univ : Finset (Fin 2 → Fin 2)) = 2 := by
  have h1 : (proj Finset.univ (Finset.univ : Finset (Fin 2 → Fin 2))).card = 4 := by decide
  have h2 : ∀ j : Fin 2,
      (proj (Finset.univ.erase j) (Finset.univ : Finset (Fin 2 → Fin 2))).card = 2 := by decide
  rw [avgDeg, h1, h2]
  norm_num

/-- **The hypotheses are satisfiable** with `A` nonempty, and the lemma gives a nonempty
`1/2`-thick `A'` with `4 ≤ 2 |A'_I|`. -/
example : ∃ A' ⊆ (Finset.univ : Finset (Fin 2 → Fin 2)), A'.Nonempty ∧
    IsThick (1 / 2) Finset.univ A' ∧ 2 ≤ (proj Finset.univ A').card := by
  obtain ⟨A', hsub, hne, hthick, -, hcard⟩ := thicknessLemma_nonempty Finset.univ
    (Finset.univ : Finset (Fin 2 → Fin 2)) 2 two_pos (fun i _ => (avgDeg_univ_fin2 i).ge)
    Finset.univ_nonempty
  have h1 : (proj Finset.univ (Finset.univ : Finset (Fin 2 → Fin 2))).card = 4 := by decide
  refine ⟨A', hsub, hne, ?_, by omega⟩
  have h2 : (2 : ℝ) / (2 * (Finset.univ : Finset (Fin 2)).card) = 1 / 2 := by
    rw [Finset.card_univ, Fintype.card_fin]
    norm_num
  rwa [h2] at hthick

/-! ### A set that is not thick -/

/-- The `5 × 5` grid `[5]^2` plus the point `(5, 5)`, in `[6]^2`. -/
def gridPlus : Finset (Fin 2 → Fin 6) :=
  Finset.univ.filter fun x => (x 0 < 5 ∧ x 1 < 5) ∨ (x 0 = 5 ∧ x 1 = 5)

theorem card_proj_gridPlus : (proj Finset.univ gridPlus).card = 26 := by decide

/-- Both graphs `Graph_i`, `i ∈ {0, 1}`, have `26` edges and `6` right nodes. -/
theorem avgDeg_gridPlus (i : Fin 2) : avgDeg Finset.univ i gridPlus = 13 / 3 := by
  have h2 : ∀ j : Fin 2, (proj (Finset.univ.erase j) gridPlus).card = 6 := by decide
  rw [avgDeg, card_proj_gridPlus, h2]
  norm_num

theorem tau_gridPlus : (13 / 3 : ℝ) / (2 * (Finset.univ : Finset (Fin 2)).card) = 13 / 12 := by
  rw [Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The right node `x₀ = 5` of `Graph_1` has the single neighbour `5`. -/
theorem card_fiberVals_gridPlus :
    (fiberVals Finset.univ 1 gridPlus (fun _ => 5)).card = 1 := by decide

/-- **`gridPlus` is not thick** at the lemma's `τ = d / (2|I|) = 13 / 12`, so `A' = A` is not an
answer. -/
theorem not_isThick_gridPlus :
    ¬ IsThick ((13 / 3 : ℝ) / (2 * (Finset.univ : Finset (Fin 2)).card)) Finset.univ gridPlus := by
  intro h
  have h1 := h 1 (Finset.mem_univ 1) (fun _ => 5) (by decide)
  rw [tau_gridPlus, card_fiberVals_gridPlus] at h1
  norm_num at h1

/-- One deletion step of the proof: deleting the right node `x₀ = 5` of `Graph_1` removes only the
point `(5, 5)` (one edge, as `fiberVals` has one element) and lowers the potential
`S = |A_{1}| + |A_{0}|` from `12` to `10`. -/
example : Thick.potential Finset.univ gridPlus = 12 ∧
    Thick.potential Finset.univ (Thick.deleteNode Finset.univ 1 gridPlus (fun _ => 5)) = 10 ∧
    (proj Finset.univ (Thick.deleteNode Finset.univ 1 gridPlus (fun _ => 5))).card = 25 := by
  decide

/-- **The lemma on a set that is not thick**: it produces a `13/12`-thick `A' ⊊ gridPlus` with
`26 ≤ 2 |A'_I|`. -/
example : ∃ A' ⊆ gridPlus, A' ≠ gridPlus ∧
    IsThick ((13 / 3 : ℝ) / (2 * (Finset.univ : Finset (Fin 2)).card)) Finset.univ A' ∧
    13 ≤ (proj Finset.univ A').card := by
  obtain ⟨A', hsub, hthick, hcard⟩ := thicknessLemma Finset.univ gridPlus (13 / 3) (by norm_num)
    (fun i _ => (avgDeg_gridPlus i).ge)
  refine ⟨A', hsub, ?_, hthick, by rw [card_proj_gridPlus] at hcard; omega⟩
  rintro rfl
  exact not_isThick_gridPlus hthick

/-! ### `I = ∅` -/

/-- **`I = ∅`**: the hypotheses are vacuous, so the lemma applies to every `A` and `d > 0`. -/
example {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β] (A : Finset (ι → β)) (d : ℝ)
    (hd : 0 < d) : ∃ A' ⊆ A, IsThick (d / (2 * (∅ : Finset ι).card)) ∅ A' ∧
      (proj ∅ A).card ≤ 2 * (proj ∅ A').card :=
  thicknessLemma ∅ A d hd fun i hi => absurd hi (Finset.notMem_empty i)

/-- A concrete instance of the case `I = ∅` with `A` nonempty: the conclusion is nonempty. -/
example : ∃ A' ⊆ (Finset.univ : Finset (Fin 2 → Fin 2)), A'.Nonempty :=
  let ⟨A', hsub, hne, _⟩ := thicknessLemma_nonempty ∅ (Finset.univ : Finset (Fin 2 → Fin 2)) 1
    one_pos (fun i hi => absurd hi (Finset.notMem_empty i)) Finset.univ_nonempty
  ⟨A', hsub, hne⟩

/-! ### `|I| = 1` -/

/-- **`|I| = 1`**: for `I = {i}` and nonempty `A`, `Graph_i(A_I)` has a single right node (the
empty assignment), so its degree is `avgDeg {i} i A`, and `A` is thick at the full average degree.
Hence `A' = A` answers the lemma for `n = 1`, with twice the required thickness. -/
theorem isThick_singleton {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β] (i : ι)
    (A : Finset (ι → β)) (hA : A.Nonempty) : IsThick (avgDeg {i} i A) {i} A := by
  intro j hj x _
  rw [Finset.mem_singleton] at hj
  subst hj
  have h1 : (proj (({j} : Finset ι).erase j) A).card = 1 := by
    rw [Finset.erase_singleton, Finset.card_eq_one]
    refine ⟨fun _ => none, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · obtain ⟨y, hy⟩ := hA
      exact Finset.mem_image.2 ⟨y, hy, funext fun k => by simp [restrictTo]⟩
    · intro p hp
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hp
      funext k
      simp [restrictTo]
  have h2 : (proj {j} A).card = (fiberVals {j} j A x).card := by
    rw [← Thick.card_proj_filter_eq_card_fiberVals (Finset.mem_singleton_self j)]
    congr 2
    refine (Finset.filter_true_of_mem fun x' _ => ?_).symm
    funext k
    simp [restrictTo]
  rw [avgDeg, h1, h2, Nat.cast_one, div_one]

/-- A concrete instance with `|I| = 1`: `A = [3]^2`, `I = {0}`, `d = avgDeg = 3 / 1`. The lemma
gives a nonempty `3/2`-thick `A'` with `3 ≤ 2 |A'_I|`. -/
example : ∃ A' ⊆ (Finset.univ : Finset (Fin 2 → Fin 3)), A'.Nonempty ∧
    IsThick ((3 : ℝ) / (2 * ({0} : Finset (Fin 2)).card)) {0} A' ∧
    2 ≤ (proj {0} A').card := by
  have h1 : (proj {0} (Finset.univ : Finset (Fin 2 → Fin 3))).card = 3 := by decide
  have h2 : (proj (({0} : Finset (Fin 2)).erase 0) (Finset.univ : Finset (Fin 2 → Fin 3))).card =
      1 := by decide
  have hdeg : ∀ i ∈ ({0} : Finset (Fin 2)),
      (3 : ℝ) ≤ avgDeg {0} i (Finset.univ : Finset (Fin 2 → Fin 3)) := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [avgDeg, h1, h2]
    norm_num
  obtain ⟨A', hsub, hne, hthick, -, hcard⟩ :=
    thicknessLemma_nonempty {0} Finset.univ 3 (by norm_num) hdeg Finset.univ_nonempty
  exact ⟨A', hsub, hne, hthick, by omega⟩

end CommunicationComplexityChecks.PartitionThickness
