import CommunicationComplexity

/-!
# Sanity checks for the deterministic disjointness lower bound

These examples test Stage 5 of `NOF_DISJ_DET_PLAN.md` (`NOF/DisjDet/LowerBound.lean`):

* **the block length** `ℓ = 16 (2^{k−1} − 1)²` is `16` at `k = 2` and `144` at `k = 3`, both in
  the form of `nofDisjDet_lowerBound_explicit_of` and as `Lower.blockLen`; `ℓ < 4^{k+1}`;
* **the blocks at `n = 33`, `k = 2`**: `m = ⌊33 / 16⌋ = 2`; the blocks are `{0, …, 15}` and
  `{16, …, 31}` (`decide` on the actual `Finset`s, and `card_block`), and column `32` is the one
  padding column, in no block (`decide`, and `notMem_block_of_le`);
* **the valid inputs**: `card_valid` against `decide` for blocks of size `1` (`p = 1`, `n = 3`,
  `m = 2`: `|V| = 4`, with a padding column), and with no block (`m = 0`: `|V| = 1`, only the
  default); `card_valid_pos` at the real layout `n = 33`;
* **the answer on valid inputs**: the relabeled problem `relDisj` is disjointness of the sets
  (`decide` at concrete inputs), and on `V` a padding column never decides it
  (`exists_allOnes_iff`, with a concrete input of `V`);
* **the correlation** `δ = 2^{1−m}`: `1` at `m = 1` and `1/2` at `m = 2`
  (`sum_witness_mul_sgn`), with blocks of size `16` and of size `1`; `Σ |ψ| = 1`;
* **the mass bound**: given `DisjBlockDiscBound`, `|cylMass ψ C| ≤ 1/16` at `m = 2`, here for
  `C = univ`;
* **`n = 0`**: `NofDisjDetLowerBound` reads `0 ≤ c`; the explicit form needs `n ≥ 1`, since
  `nofDisj 2 0` has a protocol of cost `0` (always `true`) while `0 / 16 + 1 ≤ 0` fails;
* **`n < ℓ`** (`m = 0`): without any hypothesis, `nofDisj 2 15` has no protocol of cost `0`
  (`one_le_of_hasNOFProtocol`), which is what the explicit form gives there;
* **satisfiable hypotheses**: the trivial protocol of cost `n + 1` for `nofDisj 2 32`, which the
  explicit bound (`3 ≤ 33`) and `NofDisjDetLowerBound` (`32 / 64 ≤ 33`) allow;
* **non-vacuous conclusion**: given `DisjBlockDiscBound`, `nofDisj 2 32` has no deterministic
  protocol of cost `2` (the explicit bound is `⌊32 / 16⌋ + 1 = 3`), and `nofDisj 3 288` none of
  cost `2` either (`ℓ = 144`, `m = 2`).
-/

namespace CommunicationComplexityChecks.DisjDetLowerBound

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjDet
  CommunicationComplexity.NOF.DisjDet.Lower Finset
open scoped BigOperators

/-! ### The block length -/

/-- `ℓ = 16` at `k = 2` and `ℓ = 144` at `k = 3`, in the form of the explicit bound. -/
example : 16 * (2 ^ (2 - 1) - 1) ^ 2 = 16 ∧ 16 * (2 ^ (3 - 1) - 1) ^ 2 = 144 := by
  decide

example : blockLen 1 = 16 ∧ blockLen 2 = 144 := by
  decide

/-- `ℓ < 4^{k+1}` at `k = 2, 3` (`16 < 64`, `144 < 256`). -/
example : blockLen 1 < 4 ^ (1 + 2) ∧ blockLen 2 < 4 ^ (2 + 2) :=
  ⟨blockLen_lt 1, blockLen_lt 2⟩

/-! ### The blocks at `n = 33`, `k = 2` -/

/-- `m = ⌊33 / 16⌋ = 2`. -/
example : 33 / blockLen 1 = 2 := by
  decide

/-- The two blocks are `{0, …, 15}` and `{16, …, 31}`. -/
example : block 33 16 2 0 = univ.filter fun u : Fin 33 => (u : ℕ) < 16 := by
  decide

example : block 33 16 2 1 = univ.filter fun u : Fin 33 => 16 ≤ (u : ℕ) ∧ (u : ℕ) < 32 := by
  decide

/-- Each block has `16` elements, by `decide` and by `card_block`. -/
example : (block 33 16 2 1).card = 16 := by
  decide

example (t : Fin 2) : (block 33 16 2 t).card = 16 :=
  card_block (by norm_num) t

/-- Column `32` is the one padding column: it lies in no block, and every other column does. -/
example : ∀ t : Fin 2, (32 : Fin 33) ∉ block 33 16 2 t := by
  decide

example (t : Fin 2) : (32 : Fin 33) ∉ block 33 16 2 t :=
  notMem_block_of_le (by norm_num) t

example : ∀ u : Fin 33, (u : ℕ) ≠ 32 → ∃ t : Fin 2, u ∈ block 33 16 2 t := by
  decide

/-- The blocks are pairwise disjoint. -/
example : Disjoint (block 33 16 2 0) (block 33 16 2 1) :=
  pairwise_disjoint_block 33 16 2 (by decide)

/-! ### The valid inputs -/

/-- Blocks of size `1` (`p = 1`, `n = 3`, `m = 2`, column `2` padding): `|V| = (1 · 1 · 2)² = 4`,
by `decide` on the actual `Finset` and by `card_valid`. -/
example : (valid 1 3 1 2).card = 4 := by
  decide

example : (valid 1 3 1 2).card = 4 := by
  rw [card_valid (by norm_num)]
  norm_num

/-- No block (`m = 0`): only the default is valid. -/
example : (valid 1 2 16 0).card = 1 := by
  decide

example : (valid 1 2 16 0).card = 1 := by
  rw [card_valid (by norm_num)]
  rfl

/-- At the real layout `n = 33`, `ℓ = 16`, `m = 2`, `V` is nonempty. -/
example : 0 < (valid 1 33 (blockLen 1) 2).card :=
  card_valid_pos le_rfl (by decide) (by decide)

/-! ### The answer on valid inputs -/

/-- `relDisj` is disjointness: `false` when every set is `univ`, `true` when the free player's set
is empty. -/
example : (relDisj 1 2).value (fun _ _ => true) = false := by
  rw [relDisj_value]
  decide

example : (relDisj 1 2).value (fun j _ => decide (j ≠ none)) = true := by
  rw [relDisj_value]
  decide

/-- An input of `V` (`p = 1`, `n = 3`, blocks `{0}` and `{1}`, padding column `2`): the
constrained player holds `{0, 1}` and the free player `{1}`, so block `1` is not disjoint. -/
example : (fun j (u : Fin 3) => decide (j = none ∧ (u : ℕ) = 1 ∨ j ≠ none ∧ (u : ℕ) < 2) :
    Inp 1 (Fin 3)) ∈ valid 1 3 1 2 := by
  decide

example : (relDisj 1 3).value (fun j (u : Fin 3) =>
    decide (j = none ∧ (u : ℕ) = 1 ∨ j ≠ none ∧ (u : ℕ) < 2)) = false := by
  rw [relDisj_value]
  decide

/-- On `V`, a column that is all ones lies in a block. -/
example (x : Inp 1 (Fin 3)) (hx : x ∈ valid 1 3 1 2) :
    (∃ u, ∀ j, x j u = true) ↔ ∃ t, ∃ u ∈ block 3 1 2 t, ∀ j, x j u = true :=
  exists_allOnes_iff hx

/-! ### The correlation and the witness -/

/-- `δ = 2^{1−1} = 1` at `m = 1` (`n = 16`, `ℓ = 16`). -/
example : ∑ x, witness 1 16 16 1 x * sgn ((relDisj 1 16).value x) = 1 := by
  rw [sum_witness_mul_sgn le_rfl (by norm_num) le_rfl (by norm_num)]
  norm_num

/-- `δ = 2^{1−2} = 1/2` at `m = 2` (`n = 33`, `ℓ = 16`, one padding column). -/
example : ∑ x, witness 1 33 16 2 x * sgn ((relDisj 1 33).value x) = 1 / 2 := by
  rw [sum_witness_mul_sgn le_rfl (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- `δ = 1/2` at `m = 2` with blocks of size `1` (`n = 3`). -/
example : ∑ x, witness 1 3 1 2 x * sgn ((relDisj 1 3).value x) = 1 / 2 := by
  rw [sum_witness_mul_sgn le_rfl le_rfl (by norm_num) (by norm_num)]
  norm_num

/-- The correlation for general blocks at two blocks (`I = Fin 2`). -/
example : 2 ^ 2 * ∑ x ∈ valid 1 3 1 2, blockSign (block 3 1 2) x *
      sgn (decide (∀ i, ¬ ∃ u ∈ block 3 1 2 i, ∀ j, x j u = true)) =
    2 * (-1) ^ 2 * ((valid 1 3 1 2).card : ℝ) := by
  have := two_pow_mul_sum_blockSign_mul_sgn (pairwise_disjoint_block 3 1 2)
    (fun _ _ => false : Inp 1 (Fin 3))
  rwa [Fintype.card_fin] at this

/-- `Σ |ψ| = 1` at `n = 33`, `m = 2`. -/
example : ∑ x, |witness 1 33 16 2 x| = 1 :=
  sum_abs_witness le_rfl (by norm_num) (by norm_num)

/-- **The mass bound** at `n = 32`, `k = 2`, `m = 2`: `|cylMass ψ univ| ≤ 1/16`. -/
example (h : DisjBlockDiscBound) :
    |cylMass (witness 1 32 (blockLen 1) 2) (Set.univ : Set (Inp 1 (Fin 32)))| ≤ 1 / 16 := by
  have := abs_cylMass_witness_le h le_rfl (m := 2) (n := 32) (by decide) Set.univ
    isCylIntersection_univ
  norm_num at this
  exact this

/-! ### `n = 0` and `n < ℓ` -/

/-- At `n = 0` the target reads `0 ≤ c`. -/
example (h : DisjBlockDiscBound) (c : ℕ) (hc : HasNOFProtocol (nofDisj 2 0) c) :
    ((0 : ℕ) : ℝ) / 4 ^ (2 + 1) ≤ c :=
  nofDisjDet_lowerBound_of h 2 0 c le_rfl hc

/-- The explicit form needs `n ≥ 1`: `nofDisj 2 0` is always `true`, so it has a protocol of cost
`0`, while `0 / 16 + 1 ≤ 0` fails. -/
example : HasNOFProtocol (nofDisj 2 0) 0 ∧ ¬ (0 / (16 * (2 ^ (2 - 1) - 1) ^ 2) + 1 ≤ 0) := by
  refine ⟨⟨NOFProtocol.output true, le_rfl, fun x _ => ?_⟩, by decide⟩
  rw [NOFProtocol.run_output, nofDisj_value]
  exact (decide_eq_true fun ⟨j, _⟩ => j.elim0).symm

/-- `n < ℓ` (`m = 0`): `nofDisj 2 15` has no protocol of cost `0`, with no hypothesis. -/
example : ¬ HasNOFProtocol (nofDisj 2 15) 0 := fun hc =>
  absurd (one_le_of_hasNOFProtocol (by norm_num) (by norm_num) hc) (by norm_num)

/-- With `n < ℓ`, the explicit bound is `1 ≤ c`. -/
example (h : DisjBlockDiscBound) (c : ℕ) (hc : HasNOFProtocol (nofDisj 2 15) c) : 1 ≤ c := by
  have := nofDisjDet_lowerBound_explicit_of h le_rfl (by norm_num) hc
  norm_num at this
  exact this

/-! ### Satisfiable hypotheses and non-vacuous conclusions -/

/-- The trivial protocol of cost `32 + 1` for `nofDisj 2 32`, which the explicit bound (`3 ≤ 33`)
and `NofDisjDetLowerBound` (`32 / 64 ≤ 33`) allow. -/
example : HasNOFProtocol (nofDisj 2 32) (32 + 1) ∧
    32 / (16 * (2 ^ (2 - 1) - 1) ^ 2) + 1 ≤ 32 + 1 ∧
    (32 : ℝ) / 4 ^ (2 + 1) ≤ ((32 + 1 : ℕ) : ℝ) :=
  ⟨hasNOFProtocol_of_card_le (nofDisj 2 32) (i := 0) (j := 1) (by decide)
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]), by decide, by norm_num⟩

/-- **No protocol of cost `2`** for `nofDisj 2 32`, given the discrepancy bound: the explicit
bound is `⌊32 / 16⌋ + 1 = 3`. -/
example (h : DisjBlockDiscBound) : ¬ HasNOFProtocol (nofDisj 2 32) 2 := fun hc => by
  have := nofDisjDet_lowerBound_explicit_of h le_rfl (by norm_num) hc
  norm_num at this

/-- Three players: `ℓ = 144`, so `nofDisj 3 288` has no protocol of cost `2` (`m = 2`). -/
example (h : DisjBlockDiscBound) : ¬ HasNOFProtocol (nofDisj 3 288) 2 := fun hc => by
  have := nofDisjDet_lowerBound_explicit_of h (by norm_num) (by norm_num) hc
  norm_num at this

end CommunicationComplexityChecks.DisjDetLowerBound
