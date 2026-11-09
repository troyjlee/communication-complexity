import CommunicationComplexity

/-!
# Sanity checks for the per-block estimate

These examples test Stage 3 of `NOF_DISJ_DET_PLAN.md` (`NOF/DisjDet/BlockPair.lean`). Here `p`
is the parameter of `BlockPairEstimate`, so there are `p + 1` constrained players
(`Inp (p + 1) U`), and `ℓ = |B|`.

* **Counts** at `p = 1, ℓ = 2`: `|blockValid| = 24`, `|noCommon| = 36`, so
  `ℓ |noCommon| = 72 = (2^2 − 1) · 24` (`card_mul_card_noCommon`); at `p = 2, ℓ = 2`:
  `|blockValid| = 56` and `|noCommon| = 196`. The membership-vector counts behind `transport`:
  `|fullVec| = 2`, `|restVec ∖ fullVec| = 2`, `|firstVec ∖ fullVec| = 2^p · 2 − 2`.
* **The two weighted sums** at `p = 1, ℓ = 2`: `16` valid configurations have `|w| = 1` and `8`
  have `|w| = 2`, so `Σ 1/|w| = 20 ≤ 36 = |noCommon|` (`sum_inv_card_restCommon_le`; `20` is
  `W₀` of the test table); the same split holds for `|S₀ ∩ B|` (`sum_inv_card_first_le`).
* **One configuration** at `p = 1, ℓ = 3`: `S₀ = {0, 2}`, `S₁ = {0, 1}`, free set empty. Its
  common element is `0`, `w = {0, 1}`, `|firstChoices| = 4 = |w| 2^{|B ∖ w|}`
  (`card_firstChoices`), `2 = 2^{|B ∖ w|}` replacements keep the common element
  (`sum_firstChoices_same`), and the per-configuration bounds `sum_same_div` and
  `sum_diff_div_le` apply (the second reads `≤ 2/|S₀ ∩ B| = 1`). Replacing player `some 0`'s set
  by a valid replacement gives a valid configuration (`withFirst_mem_blockValid`), as the
  symmetry needs.
* **`blockPairEstimate`** at `p = 1, ℓ = 2`, at `p = 0`, and at `B = ∅` (no valid
  configuration: both sides are `0`). At `p = 0, ℓ = 1` the estimate is an equality, both sides
  being `2`, so the conclusion is not vacuous and the constant cannot be lowered there.
-/

namespace CommunicationComplexityChecks.DisjDetBlockPair

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjDet
  Finset
open scoped BigOperators

/-! ### Counts -/

/-- `p = 1, ℓ = 2`: `|𝒱| = ℓ (2^{p+1} − 1)^{ℓ−1} 2^ℓ = 2 · 3 · 4 = 24`. -/
example : (blockValid (univ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))).card = 24 := by
  decide

/-- `p = 1, ℓ = 2`: `|noCommon| = (2 (2^{p+1} − 1))^ℓ = 36`. -/
example : (BlockPair.noCommon (univ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))).card =
    36 := by
  decide

/-- `card_mul_card_noCommon` at `p = 1, ℓ = 2`: `2 · 36 = 3 · 24`. -/
example : ((univ : Finset (Fin 2)).card : ℝ) *
    ((BlockPair.noCommon (univ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))).card : ℝ) =
      ((2 : ℝ) ^ (1 + 1) - 1) *
        ((blockValid (univ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))).card : ℝ) ∧
    ((univ : Finset (Fin 2)).card : ℝ) * 36 = ((2 : ℝ) ^ (1 + 1) - 1) * 24 :=
  ⟨BlockPair.card_mul_card_noCommon 1 _, by norm_num⟩

/-- `p = 2, ℓ = 2`: `|𝒱| = 2 · 7 · 4 = 56` and `|noCommon| = 14² = 196`. -/
example : (blockValid (univ : Finset (Fin 2)) : Finset (Inp (2 + 1) (Fin 2))).card = 56 ∧
    (BlockPair.noCommon (univ : Finset (Fin 2)) : Finset (Inp (2 + 1) (Fin 2))).card = 196 := by
  set_option maxRecDepth 10000 in decide

/-- The membership-vector counts used with `transport`, at `p = 1` and `p = 2`. -/
example : (BlockPair.fullVec 2).card = 2 ∧ (BlockPair.restVec 1 \ BlockPair.fullVec 2).card = 2 ∧
    (BlockPair.firstVec 1 \ BlockPair.fullVec 2).card = 2 ∧
    (BlockPair.firstVec 2 \ BlockPair.fullVec 3).card = 6 := by
  decide

/-- At `p = 1`: `|firstVec ∖ fullVec| = (2^p − 1) |fullVec|`, from the general lemma. -/
example : ((BlockPair.firstVec 1 \ BlockPair.fullVec (1 + 1)).card : ℝ) = 2 := by
  rw [BlockPair.card_firstVec_sdiff, BlockPair.card_fullVec]
  norm_num

/-! ### The two weighted sums at `p = 1, ℓ = 2` -/

/-- `16` valid configurations have `|w| = 1` and `8` have `|w| = 2`: `Σ 1/|w| = 16 + 8/2 = 20`,
which is `W₀` of the test table, and `20 ≤ 36`. -/
example : ((blockValid (univ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))).filter
      fun x => (restCommon x univ).card = 1).card = 16 ∧
    ((blockValid (univ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))).filter
      fun x => (restCommon x univ).card = 2).card = 8 := by
  decide

/-- The same split for `|S₀ ∩ B|`: `Σ 1/|S₀ ∩ B| = 20`, and `(2^1 − 1) · 20 ≤ 36`. -/
example : ((blockValid (univ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))).filter
      fun x => ((univ : Finset (Fin 2)).filter fun u => x (some 0) u = true).card = 1).card =
        16 ∧
    ((blockValid (univ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))).filter
      fun x => ((univ : Finset (Fin 2)).filter fun u => x (some 0) u = true).card = 2).card =
        8 := by
  decide

/-! ### One configuration at `p = 1, ℓ = 3` -/

/-- `S₀ = {0, 2}`, `S₁ = {0, 1}`, free set empty. -/
def x₁ : Inp (1 + 1) (Fin 3) := fun j u =>
  decide ((j = some 0 ∧ (u = 0 ∨ u = 2)) ∨ (j = some 1 ∧ (u = 0 ∨ u = 1)))

example : x₁ ∈ (blockValid (univ : Finset (Fin 3)) : Finset (Inp (1 + 1) (Fin 3))) := by
  decide

theorem common_x₁ : common x₁ (univ : Finset (Fin 3)) = {0} := by
  decide

example : restCommon x₁ (univ : Finset (Fin 3)) = {0, 1} := by
  decide

/-- `|A(x₁)| = |w| 2^{|B ∖ w|} = 2 · 2 = 4`, by enumeration and by `card_firstChoices`. -/
example : (firstChoices x₁ (univ : Finset (Fin 3))).card = 4 ∧
    ((firstChoices x₁ (univ : Finset (Fin 3))).card : ℝ) = 2 * 2 ^ 1 := by
  refine ⟨by decide, ?_⟩
  rw [BlockPair.card_firstChoices]
  have hw : restCommon x₁ (univ : Finset (Fin 3)) = {0, 1} := by decide
  have hd : (univ : Finset (Fin 3)) \ {0, 1} = {2} := by decide
  rw [hw, hd]
  norm_num

/-- `2 = 2^{|B ∖ w|}` replacements keep the common element `0`. -/
example : ((firstChoices x₁ (univ : Finset (Fin 3))).filter
    fun s => common x₁ univ = common (withFirst x₁ s) univ).card = 2 := by
  decide

/-- The per-configuration identity for `W₀`: the `Z = 0` weight of `x₁` is `1/|w| = 1/2`. -/
example : ∑ s ∈ firstChoices x₁ (univ : Finset (Fin 3)),
    (if common x₁ univ = common (withFirst x₁ s) univ then (1 : ℝ) else 0) /
      ((firstChoices x₁ univ).card : ℝ) = 1 / 2 := by
  rw [BlockPair.sum_same_div common_x₁]
  have hw : restCommon x₁ (univ : Finset (Fin 3)) = {0, 1} := by decide
  rw [hw]
  norm_num

/-- The per-configuration bound for `W₁`: the `Z = 1` weight of `x₁` is at most
`2/|S₀ ∩ B| = 1` (its exact value is `(1/2 + 1)/4 = 3/8`). -/
example : ∑ s ∈ firstChoices x₁ (univ : Finset (Fin 3)),
    (if common x₁ univ = common (withFirst x₁ s) univ then 0 else
      1 / (((univ : Finset (Fin 3)).filter fun u => x₁ (some 0) u = true ∧ s u = false).card :
        ℝ)) / ((firstChoices x₁ univ).card : ℝ) ≤ 1 := by
  have h := BlockPair.sum_diff_div_le common_x₁
  have hS : ((univ : Finset (Fin 3)).filter fun u => x₁ (some 0) u = true) = {0, 2} := by
    decide
  rw [hS, card_pair (by decide)] at h
  refine h.trans ?_
  norm_num

/-- Replacing player `some 0`'s set by the replacement `{1, 2}` gives a valid configuration. -/
example : BlockPair.ind {1, 2} ∈ firstChoices x₁ (univ : Finset (Fin 3)) ∧
    withFirst x₁ (BlockPair.ind {1, 2}) ∈
      (blockValid (univ : Finset (Fin 3)) : Finset (Inp (1 + 1) (Fin 3))) := by
  decide

/-! ### The estimate -/

/-- `p = 1, ℓ = 2`: `2 W ≤ 9 · 24` (the exact value is `2 W = 48`). -/
example : ((univ : Finset (Fin 2)).card : ℝ) *
    ∑ x ∈ (blockValid (univ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))),
      ∑ s ∈ firstChoices x univ, pairFactor 1 univ x s / ((firstChoices x univ).card : ℝ) ≤
    ((2 : ℝ) ^ (1 + 1) - 1) ^ 2 * 24 := by
  have h := blockPairEstimate 1 (univ : Finset (Fin 2))
  have hV : (blockValid (univ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))).card = 24 := by
    decide
  rw [hV] at h
  exact_mod_cast h

/-- An empty block has no valid configuration, so both sides are `0`. -/
example : ((∅ : Finset (Fin 2)).card : ℝ) *
    ∑ x ∈ (blockValid (∅ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))),
      ∑ s ∈ firstChoices x ∅, pairFactor 1 ∅ x s / ((firstChoices x ∅).card : ℝ) = 0 ∧
    ((2 : ℝ) ^ (1 + 1) - 1) ^ 2 *
      ((blockValid (∅ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))).card : ℝ) = 0 := by
  have hV : (blockValid (∅ : Finset (Fin 2)) : Finset (Inp (1 + 1) (Fin 2))) = ∅ := by decide
  rw [hV]
  simp

/-- `p = 0` (one constrained player), `ℓ = 1`: the estimate holds with equality, both sides
being `2`. There are two valid configurations (the free bit), each with the single replacement
`{0}` and factor `1`. -/
example : ((univ : Finset (Fin 1)).card : ℝ) *
    ∑ x ∈ (blockValid (univ : Finset (Fin 1)) : Finset (Inp (0 + 1) (Fin 1))),
      ∑ s ∈ firstChoices x univ, pairFactor 0 univ x s / ((firstChoices x univ).card : ℝ) = 2 ∧
    ((2 : ℝ) ^ (0 + 1) - 1) ^ 2 *
      ((blockValid (univ : Finset (Fin 1)) : Finset (Inp (0 + 1) (Fin 1))).card : ℝ) = 2 := by
  have hV : (blockValid (univ : Finset (Fin 1)) : Finset (Inp (0 + 1) (Fin 1))) =
      {fun j _ => j.elim false fun _ => true, fun _ _ => true} := by
    decide
  have hne : (fun j _ => j.elim false fun _ => true : Inp (0 + 1) (Fin 1)) ≠ fun _ _ => true := by
    decide
  have hA₁ : firstChoices (fun j _ => j.elim false fun _ => true : Inp (0 + 1) (Fin 1))
      (univ : Finset (Fin 1)) = {fun _ => true} := by
    decide
  have hA₂ : firstChoices (fun _ _ => true : Inp (0 + 1) (Fin 1)) (univ : Finset (Fin 1)) =
      {fun _ => true} := by
    decide
  have hZ₁ : common (fun j _ => j.elim false fun _ => true : Inp (0 + 1) (Fin 1))
      (univ : Finset (Fin 1)) =
      common (withFirst (fun j _ => j.elim false fun _ => true : Inp (0 + 1) (Fin 1))
        fun _ => true) univ := by
    decide
  have hZ₂ : common (fun _ _ => true : Inp (0 + 1) (Fin 1)) (univ : Finset (Fin 1)) =
      common (withFirst (fun _ _ => true : Inp (0 + 1) (Fin 1)) fun _ => true) univ := by
    decide
  rw [hV, sum_pair hne, card_pair hne, hA₁, hA₂, sum_singleton, sum_singleton, pairFactor_def,
    pairFactor_def, ite_eq_left hZ₁, ite_eq_left hZ₂]
  norm_num

/-- The instance behind the previous example. -/
example : ((univ : Finset (Fin 1)).card : ℝ) *
    ∑ x ∈ (blockValid (univ : Finset (Fin 1)) : Finset (Inp (0 + 1) (Fin 1))),
      ∑ s ∈ firstChoices x univ, pairFactor 0 univ x s / ((firstChoices x univ).card : ℝ) ≤
    ((2 : ℝ) ^ (0 + 1) - 1) ^ 2 *
      ((blockValid (univ : Finset (Fin 1)) : Finset (Inp (0 + 1) (Fin 1))).card : ℝ) :=
  blockPairEstimate 0 univ

end CommunicationComplexityChecks.DisjDetBlockPair
