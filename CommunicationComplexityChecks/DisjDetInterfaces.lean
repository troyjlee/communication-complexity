import CommunicationComplexity

/-!
# Sanity checks for the deterministic disjointness targets

These examples test the definitions and targets of Stage 1 of `NOF_DISJ_DET_PLAN.md`
(`NOF/DisjDet/Interfaces.lean`):

* **valid inputs**: one block of size `2` with one constrained player has `|validSet| = 8` (two
  choices of the singleton, four free sets), and a block of size `5` has `5 · 32 = 160`; an empty
  block admits no valid input;
* **the sign**: on one block of size `2`, half of the valid inputs are disjoint, so
  `Σ_V blockSign = 0`;
* **the hypothesis `IsCylIntersection C` matters**, twice:
  - at `p = 0` (one player), one block of size `1`, and `C = {x | x none 0 = true}`: the sum is
    `1` while the right side has the factor `2^0 − 1 = 0`;
  - at `p = 1`, one block of size `5`, and `C` the set of disjoint inputs: `80` of the `160`
    valid inputs are disjoint, so the left side is `80² · 5 = 32000`, more than
    `160² · 1² = 25600`;
* **no division by zero in `BlockPairEstimate`**: on valid configurations, player `some 0`'s own
  set lies in `firstChoices`, so `|firstChoices x B| ≥ 1`; and in the second case of `pairFactor`
  both `Q` and `Q'` are nonempty. At `p = 0` and a block of size `2`, `firstChoices` has the two
  singletons;
* **`NofDisjDetLowerBound` at `k = 2, n = 16`** reads `16/64 ≤ c`; the trivial protocol of cost
  `17` satisfies its hypothesis.
-/

namespace CommunicationComplexityChecks.DisjDetInterfaces

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjDet
  Finset
open scoped BigOperators

/-! ### Valid inputs -/

/-- One block of size `2`, one constrained player: `2 · 4 = 8` valid inputs. -/
example : (validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 2)))
    (fun _ _ => false)).card = 8 := by
  decide

/-- One block of size `5`, one constrained player: `5 · 32 = 160` valid inputs. -/
theorem card_validSet_five : (validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 5)))
    (fun _ _ => false)).card = 160 := by
  set_option maxRecDepth 100000 in decide

/-- An empty block admits no valid input. -/
example : (validSet (p := 1) (fun _ : Unit => (∅ : Finset (Fin 2)))
    (fun _ _ => false)).card = 0 := by
  decide

/-! ### The sign -/

/-- On one block, `blockSign` is `1` when some element is in every set and `−1` otherwise. -/
theorem blockSign_unit {p : ℕ} {U : Type} (B : Finset U) (x : Inp p U) :
    blockSign (fun _ : Unit => B) x = if ∃ u ∈ B, ∀ j, x j u = true then 1 else -1 := by
  simp [blockSign]

/-- Half of the `8` valid inputs on one block of size `2` are disjoint. -/
example : ((validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 2))) (fun _ _ => false)).filter
    fun x => ∃ u ∈ (univ : Finset (Fin 2)), ∀ j, x j u = true).card = 4 := by
  decide

/-- So the sign sums to `0`. -/
example : ∑ x ∈ validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 2))) (fun _ _ => false),
    blockSign (fun _ : Unit => (univ : Finset (Fin 2))) x = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun x : Inp 1 (Fin 2) => ∃ u ∈ (univ : Finset (Fin 2)), ∀ j, x j u = true)]
  have h1 : ∀ x ∈ (validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 2)))
      (fun _ _ => false)).filter (fun x => ∃ u ∈ (univ : Finset (Fin 2)), ∀ j, x j u = true),
      blockSign (fun _ : Unit => (univ : Finset (Fin 2))) x = 1 := fun x hx => by
    rw [Finset.mem_filter] at hx; rw [blockSign_unit, ite_eq_left hx.2]
  have h2 : ∀ x ∈ (validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 2)))
      (fun _ _ => false)).filter (fun x => ¬ ∃ u ∈ (univ : Finset (Fin 2)), ∀ j, x j u = true),
      blockSign (fun _ : Unit => (univ : Finset (Fin 2))) x = -1 := fun x hx => by
    rw [Finset.mem_filter] at hx; rw [blockSign_unit, ite_eq_right hx.2]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const]
  have c1 : ((validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 2))) (fun _ _ => false)).filter
      fun x => ∃ u ∈ (univ : Finset (Fin 2)), ∀ j, x j u = true).card = 4 := by decide
  have c2 : ((validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 2))) (fun _ _ => false)).filter
      fun x => ¬ ∃ u ∈ (univ : Finset (Fin 2)), ∀ j, x j u = true).card = 4 := by decide
  rw [c1, c2]
  norm_num

/-! ### The hypothesis `IsCylIntersection C` matters -/

/-- At `p = 0`, one block of size `1`: the set `{x | x none 0 = true}` (not a cylinder
intersection) has sum `1`, while the right side is `0`. -/
example : ¬ ((∑ x ∈ validSet (p := 0) (fun _ : Unit => (univ : Finset (Fin 1))) (fun _ _ => false),
      ({x | x none 0 = true} : Set (Inp 0 (Fin 1))).indicator
        (blockSign (fun _ : Unit => (univ : Finset (Fin 1)))) x) ^ 2 *
        ∏ _i : Unit, ((univ : Finset (Fin 1)).card : ℝ) ≤
      ((validSet (p := 0) (fun _ : Unit => (univ : Finset (Fin 1)))
        (fun _ _ => false)).card : ℝ) ^ 2 * ((2 : ℝ) ^ 0 - 1) ^ (2 * Fintype.card Unit)) := by
  have hf : (validSet (p := 0) (fun _ : Unit => (univ : Finset (Fin 1))) (fun _ _ => false)).filter
      (fun x => x ∈ ({x | x none 0 = true} : Set (Inp 0 (Fin 1)))) = {fun _ _ => true} := by
    decide
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun x => x ∈ ({x | x none 0 = true} : Set (Inp 0 (Fin 1)))), hf]
  rw [Finset.sum_eq_zero (s := Finset.filter _ _) fun x hx => by
    rw [Finset.mem_filter] at hx; exact Set.indicator_of_notMem hx.2 _]
  simp [Set.indicator_of_mem, blockSign_unit]

/-- At `p = 1`, one block of size `5`: `80` of the `160` valid inputs are disjoint. -/
theorem card_disjoint_five :
    ((validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 5))) (fun _ _ => false)).filter
      fun x => ¬ ∃ u ∈ (univ : Finset (Fin 5)), ∀ j, x j u = true).card = 80 := by
  set_option maxRecDepth 100000 in decide

/-- So the set of disjoint inputs (not a cylinder intersection) violates the bound at `p = 1`:
`80² · 5 > 160²`. -/
example : ¬ ((∑ x ∈ validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 5))) (fun _ _ => false),
      ({x | ¬ ∃ u ∈ (univ : Finset (Fin 5)), ∀ j, x j u = true} : Set (Inp 1 (Fin 5))).indicator
        (blockSign (fun _ : Unit => (univ : Finset (Fin 5)))) x) ^ 2 *
        ∏ _i : Unit, ((univ : Finset (Fin 5)).card : ℝ) ≤
      ((validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 5)))
        (fun _ _ => false)).card : ℝ) ^ 2 * ((2 : ℝ) ^ 1 - 1) ^ (2 * Fintype.card Unit)) := by
  have hsum : ∑ x ∈ validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 5))) (fun _ _ => false),
      ({x | ¬ ∃ u ∈ (univ : Finset (Fin 5)), ∀ j, x j u = true} : Set (Inp 1 (Fin 5))).indicator
        (blockSign (fun _ : Unit => (univ : Finset (Fin 5)))) x = -80 := by
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun x => x ∈ ({x | ¬ ∃ u ∈ (univ : Finset (Fin 5)), ∀ j, x j u = true} :
        Set (Inp 1 (Fin 5))))]
    rw [Finset.sum_eq_zero (s := Finset.filter (fun x => ¬ _) _) fun x hx => by
      rw [Finset.mem_filter] at hx; exact Set.indicator_of_notMem hx.2 _, add_zero]
    have h1 : ∀ x ∈ (validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 5)))
        (fun _ _ => false)).filter (fun x => x ∈ ({x | ¬ ∃ u ∈ (univ : Finset (Fin 5)),
          ∀ j, x j u = true} : Set (Inp 1 (Fin 5)))),
        ({x | ¬ ∃ u ∈ (univ : Finset (Fin 5)), ∀ j, x j u = true} : Set (Inp 1 (Fin 5))).indicator
          (blockSign (fun _ : Unit => (univ : Finset (Fin 5)))) x = -1 := fun x hx => by
      rw [Finset.mem_filter] at hx
      rw [Set.indicator_of_mem hx.2, blockSign_unit, ite_eq_right hx.2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const]
    have hc := card_disjoint_five
    have he : (validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 5)))
        (fun _ _ => false)).filter (fun x => x ∈ ({x | ¬ ∃ u ∈ (univ : Finset (Fin 5)),
          ∀ j, x j u = true} : Set (Inp 1 (Fin 5)))) =
        (validSet (p := 1) (fun _ : Unit => (univ : Finset (Fin 5))) (fun _ _ => false)).filter
          (fun x => ¬ ∃ u ∈ (univ : Finset (Fin 5)), ∀ j, x j u = true) := rfl
    rw [he, hc]
    norm_num
  rw [hsum, card_validSet_five]
  norm_num

/-! ### No division by zero in `BlockPairEstimate` -/

/-- On a valid configuration, player `some 0`'s own set is a valid replacement, so
`firstChoices x B` is nonempty. -/
theorem self_mem_firstChoices {p : ℕ} {U : Type} [Fintype U] [DecidableEq U] (B : Finset U)
    (x : Inp (p + 1) U) (hx : x ∈ (blockValid B : Finset (Inp (p + 1) U))) :
    x (some 0) ∈ firstChoices x B := by
  rw [blockValid_def, mem_validSet] at hx
  rw [mem_firstChoices, withFirst_def, Function.update_eq_self]
  exact ⟨fun u hu => hx.1 u (fun _ => hu) (some 0), hx.2 ()⟩

/-- In the second case of `pairFactor` (different common elements), both `Q` and `Q'` are
nonempty: `Q` contains the common element of `x`, and `Q'` that of `withFirst x s`. -/
theorem pairFactor_sets_nonempty {p : ℕ} {U : Type} [Fintype U] [DecidableEq U] (B : Finset U)
    (x : Inp (p + 1) U) (hx : x ∈ (blockValid B : Finset (Inp (p + 1) U))) (s : U → Bool)
    (hs : s ∈ firstChoices x B) (hZ : common x B ≠ common (withFirst x s) B) :
    (B.filter fun u => x (some 0) u = true ∧ s u = false).Nonempty ∧
      (B.filter fun u => s u = true ∧ x (some 0) u = false).Nonempty := by
  rw [blockValid_def, mem_validSet] at hx
  rw [mem_firstChoices] at hs
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hx.2 ())
  obtain ⟨c', hc'⟩ := Finset.card_eq_one.mp hs.2
  have hcm : c ∈ common x B := by rw [hc]; exact Finset.mem_singleton_self c
  have hcm' : c' ∈ common (withFirst x s) B := by rw [hc']; exact Finset.mem_singleton_self c'
  rw [common_def, Finset.mem_filter] at hcm hcm'
  have hw0 : withFirst x s (some 0) = s := by rw [withFirst_def, Function.update_self]
  have hws : ∀ j : Fin p, withFirst x s (some j.succ) = x (some j.succ) := fun j => by
    rw [withFirst_def, Function.update_of_ne (by simp [Fin.succ_ne_zero])]
  have hne : c ≠ c' := fun h => hZ (by rw [hc, hc', h])
  refine ⟨⟨c, Finset.mem_filter.mpr ⟨hcm.1, hcm.2 0, ?_⟩⟩,
    ⟨c', Finset.mem_filter.mpr ⟨hcm'.1, by rw [← hw0]; exact hcm'.2 0, ?_⟩⟩⟩
  · -- if `s c` held, `c` would be a common element of `withFirst x s`
    by_contra h
    have hmem : c ∈ common (withFirst x s) B := by
      rw [common_def, Finset.mem_filter]
      refine ⟨hcm.1, fun j => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [hw0]; simpa using h
      · rw [hws]; exact hcm.2 j.succ
    rw [hc', Finset.mem_singleton] at hmem
    exact hne hmem
  · -- if `x (some 0) c'` held, `c'` would be a common element of `x`
    by_contra h
    have hmem : c' ∈ common x B := by
      rw [common_def, Finset.mem_filter]
      refine ⟨hcm'.1, fun j => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using h
      · rw [← hws]; exact hcm'.2 j.succ
    rw [hc, Finset.mem_singleton] at hmem
    exact hne hmem.symm

/-- At `p = 0` and a block of size `2`, with player `some 0` holding `{0}`, the replacements are
the two singletons. -/
example : (firstChoices (p := 0) (fun j u => decide (j = some 0 ∧ u = (0 : Fin 2)))
    (univ : Finset (Fin 2))).card = 2 := by
  decide

/-! ### The lower bound target -/

/-- At `k = 2, n = 16` the conclusion reads `16/64 ≤ c`, and the trivial protocol of cost `17`
satisfies the hypothesis. -/
example : HasNOFProtocol (nofDisj 2 16) (16 + 1) ∧
    (16 : ℝ) / 4 ^ (2 + 1) ≤ ((16 + 1 : ℕ) : ℝ) :=
  ⟨hasNOFProtocol_of_card_le (nofDisj 2 16) (i := 0) (j := 1) (by decide)
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]), by norm_num⟩

end CommunicationComplexityChecks.DisjDetInterfaces
