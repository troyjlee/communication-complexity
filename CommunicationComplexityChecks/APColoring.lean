import CommunicationComplexity

/-!
# Sanity checks for colorings without monochromatic 3-term progressions

These examples test Stage 5 of `NOF_PLAN.md` (`Combinatorics/APFreeColoring.lean`):

* `L = 1`: `rothNumberNat 1 = 1`, the bound evaluates to `2`, one color suffices, and the theorem
  yields `1 ≤ K ≤ 2`; for every `L ≥ 1` the theorem forces `K ≥ 1`, so the color type is
  inhabited and the conclusion is not vacuous;
* `L = 3`: `rothNumberNat 3 = 2` (`{0, 1}` is progression-free, `{0, 1, 2}` is not), and the
  bound gives `K ≤ 6`;
* translates: `{0, 1, 3, 4}` is progression-free and so is its translate `{5, 6, 8, 9}`, obtained
  from `APColoring.threeAPFree_shift`, and its translate by `−3` in `ℤ`; the property itself is
  not trivial (`{0, 1, 2}` fails it);
* the right side of the Behrend corollary is a positive real for every `L ≥ 1`, equal to `3` at
  `L = 1`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity Finset Real
open scoped Pointwise

/-! ### `L = 1` -/

/-- `rothNumberNat 1 = 1`. -/
private theorem rothNumberNat_one : rothNumberNat 1 = 1 :=
  le_antisymm (rothNumberNat_le 1)
    (ThreeAPFree.le_rothNumberNat {0} (by decide) (by simp) rfl)

/-- At `L = 1` the bound of `exists_threeAPFree_coloring` is `2`. -/
example : (2 * ((1 : ℕ) : ℝ) - 1) / (rothNumberNat 1 : ℝ) * (Real.log (1 : ℕ) + 1) + 1 = 2 := by
  rw [rothNumberNat_one]
  norm_num

/-- One color suffices at `L = 1`: every class within `{0}` is a subsingleton. -/
example : ∃ χ : ℕ → Fin 1, ∀ j, ThreeAPFree {z : ℕ | z < 1 ∧ χ z = j} :=
  ⟨fun _ => 0, fun _ => Set.Subsingleton.threeAPFree fun x hx y hy => by
    have := hx.1
    have := hy.1
    omega⟩

/-- At `L = 1` the theorem gives between one and two colors. -/
example : ∃ (K : ℕ) (χ : ℕ → Fin K), 1 ≤ K ∧ K ≤ 2 ∧
    ∀ j : Fin K, ThreeAPFree {z : ℕ | z < 1 ∧ χ z = j} := by
  obtain ⟨K, χ, hK, hχ⟩ := exists_threeAPFree_coloring 1 le_rfl
  rw [rothNumberNat_one] at hK
  norm_num at hK
  exact ⟨K, χ, (χ 0).pos, by exact_mod_cast hK, hχ⟩

/-- For every `L ≥ 1` the coloring has at least one color. -/
example (L : ℕ) (hL : 1 ≤ L) : ∃ (K : ℕ) (_ : ℕ → Fin K), 1 ≤ K := by
  obtain ⟨K, χ, -, -⟩ := exists_threeAPFree_coloring L hL
  exact ⟨K, χ, (χ 0).pos⟩

/-! ### `L = 3` -/

/-- `rothNumberNat 3 = 2`: `{0, 1}` is progression-free, and the only three-element subset of
`range 3`, `{0, 1, 2}`, is not. -/
private theorem rothNumberNat_three : rothNumberNat 3 = 2 := by
  refine le_antisymm ?_ (ThreeAPFree.le_rothNumberNat {0, 1} (by decide) (by simp) rfl)
  obtain ⟨t, hts, htc, ht⟩ := rothNumberNat_spec 3
  rw [← htc]
  by_contra h
  have h3 : #(range 3) ≤ #t := by
    have := card_le_card hts
    simp only [card_range] at this ⊢
    omega
  rw [eq_of_subset_of_card_le hts h3] at ht
  exact absurd ht (by decide)

/-- At `L = 3` the theorem gives at most `6` colors: the bound is `(5/2)(ln 3 + 1) + 1`, and
`ln 3 < ln 4 = 2 ln 2 < 1.3863`. -/
example : ∃ (K : ℕ) (χ : ℕ → Fin K), K ≤ 6 ∧
    ∀ j : Fin K, ThreeAPFree {z : ℕ | z < 3 ∧ χ z = j} := by
  obtain ⟨K, χ, hK, hχ⟩ := exists_threeAPFree_coloring 3 (by norm_num)
  rw [rothNumberNat_three] at hK
  have hlog3 : Real.log 3 < 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlog2 := Real.log_two_lt_d9
  push_cast at hK
  have hK7 : (K : ℝ) < 7 := by linarith
  exact ⟨K, χ, by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast hK7), hχ⟩

/-! ### Translates -/

/-- `{0, 1, 3, 4}` is progression-free. -/
private theorem threeAPFree_0134 : ThreeAPFree ((({0, 1, 3, 4} : Finset ℕ)) : Set ℕ) := by
  decide

/-- The progression-free property is not trivial: `0 + 2 = 1 + 1`. -/
example : ¬ ThreeAPFree ((({0, 1, 2} : Finset ℕ)) : Set ℕ) := by
  decide

/-- The shifted set of `APColoring.threeAPFree_shift` with `c = 7`, `n = 2` is the translate
`{0, 1, 3, 4} + 5 = {5, 6, 8, 9}`, and it is progression-free. -/
example : {z : ℕ | ∃ a ∈ ((({0, 1, 3, 4} : Finset ℕ)) : Set ℕ), z + 2 = 7 + a} =
      ((({5, 6, 8, 9} : Finset ℕ)) : Set ℕ) ∧
    ThreeAPFree {z : ℕ | ∃ a ∈ ((({0, 1, 3, 4} : Finset ℕ)) : Set ℕ), z + 2 = 7 + a} := by
  refine ⟨?_, APColoring.threeAPFree_shift threeAPFree_0134 7 2⟩
  ext z
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, Set.mem_ofPred_eq]
  omega

/-- Cross-check by evaluation: `{5, 6, 8, 9}` is progression-free. -/
example : ThreeAPFree ((({5, 6, 8, 9} : Finset ℕ)) : Set ℕ) := by
  decide

/-- Translating by `−3` in `ℤ` (Mathlib's `ThreeAPFree.vadd_set`). -/
example : ThreeAPFree ((-3 : ℤ) +ᵥ ((({0, 1, 3, 4} : Finset ℤ)) : Set ℤ)) :=
  ThreeAPFree.vadd_set (by decide)

/-! ### The Behrend corollary -/

/-- The right side of `exists_threeAPFree_coloring_behrend` is a positive real for `L ≥ 1`. -/
example (L : ℕ) (hL : 1 ≤ L) :
    0 < 2 * Real.exp (4 * Real.sqrt (Real.log L)) * (Real.log L + 1) + 1 := by
  have : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  positivity

/-- At `L = 1` the right side of the Behrend corollary is `3`. -/
example : 2 * Real.exp (4 * Real.sqrt (Real.log (1 : ℕ))) * (Real.log (1 : ℕ) + 1) + 1 = 3 := by
  norm_num

end CommunicationComplexityChecks
