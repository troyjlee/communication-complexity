import CommunicationComplexity

/-!
# Sanity checks for Grolmusz's protocol

These examples test Stage 6 of `NOF_PLAN.md` (`NOF/Grolmusz.lean`). The protocol
`Grolmusz.protocol` is noncomputable (player `0` chooses its missing strings classically, and
`NOFProtocol.sendVal` decodes with `Function.invFun`), so its `run` is not evaluated; its pieces
are checked instead. The chain bits are computable and are evaluated by `decide`.

* **the cost**: `4` at `k = 3, n = 3` (one block of `3` columns: `2 · 1` bits from player `0`,
  then `2` bits), `n + 1` at `k = 2` for every `n`, and `k − 1` at `n = 0`; the protocol's
  depth bound is the pinned count;
* **blocks** at `k = 3`: width `3`; `n = 3` gives one block and `n = 4` two, with column `3` in
  the second; every block has at most `3` columns;
* **the chain in one block at `k = 3`** on a concrete `3 × 3` matrix with one all-ones column,
  and missing string `r = (0, 0)` (both rows in `Z`): player `1`'s chain bit is `0` (two columns
  agree with `(1, ·, 1)`), player `2`'s is `1` (one column agrees with `(1, 0, ·)`), and their sum
  is the parity `1` of the number of all-ones columns, as `sum_chainBit` says; with `r = (1, 0)`
  (only row `2` in `Z`) player `1`'s bit is `0` because row `1` is not in `Z`; the per-column
  identity at the all-ones column; and the hypothesis of `sum_chainBit` matters: with the string
  `(1, 1)`, which is present in the block, the chain bits sum to `0`, not `1`;
* **`n = 0`**: there are no blocks, the answer is `false`, and the protocol costs `k − 1`;
* **`gipUpperBound`** at `k = 3, n = 3` (cost `4`), at `k = 2` (cost `n + 1`), and at `k = 4,
  n = 14` (cost `3 · 3 = 9`, below the trivial `15`);
* **outputs**: through the correctness theorem `run_protocol`, the protocol's output on concrete
  inputs at `k = 3, n = 3` (one, two and three all-ones columns) and at `k = 2`, with the answer
  computed by `decide`.
-/

namespace CommunicationComplexityChecks.NOFGrolmusz

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.Grolmusz
  Finset
open scoped BigOperators

/-! ### The cost -/

/-- The pinned cost at `k = 3, n = 3` is `4`. -/
example : (3 - 1) * ((3 + 2 ^ (3 - 1) - 2) / (2 ^ (3 - 1) - 1) + 1) = 4 := by
  norm_num

/-- The pinned cost at `k = 2` is `n + 1`, the trivial bound. -/
example (n : ℕ) : (2 - 1) * ((n + 2 ^ (2 - 1) - 2) / (2 ^ (2 - 1) - 1) + 1) = n + 1 := by
  simp

/-- The pinned cost at `n = 0` is `k − 1`: there are no blocks. -/
example (k : ℕ) (hk : 2 ≤ k) :
    (k - 1) * ((0 + 2 ^ (k - 1) - 2) / (2 ^ (k - 1) - 1) + 1) = k - 1 := by
  have h2 : 2 ≤ 2 ^ (k - 1) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k - 1))
  rw [Nat.div_eq_of_lt (by omega)]
  simp

/-- The protocol's depth bound is the pinned count, at `k = 3, n = 3`. -/
example : (protocol 1 3).depth ≤ 4 :=
  depth_protocol_le

/-! ### Blocks at `k = 3` -/

example : width 1 = 3 ∧ numBlocks 1 3 = 1 ∧ numBlocks 1 4 = 2 ∧ numBlocks 1 6 = 2 ∧
    numBlocks 1 7 = 3 := by
  decide

/-- Column `3` of `4` lies in the second block, column `2` in the first. -/
example : (block 1 (3 : Fin 4) : ℕ) = 1 ∧ (block 1 (2 : Fin 4) : ℕ) = 0 := by
  decide

example (β : Fin (numBlocks 1 7)) : (blockCols 1 β).card ≤ 3 :=
  card_blockCols_le β

/-! ### The chain in one block at `k = 3` -/

/-- Rows `0, 1, 2` of a `3 × 3` block; its columns are `(1, 1, 1)`, `(1, 0, 1)` and `(0, 1, 1)`,
so exactly one column is all ones. On rows `1, 2` the columns are `(1, 1)`, `(0, 1)`, `(1, 1)`:
the strings `(0, 0)` and `(1, 0)` are missing. -/
def x₀ : Fin 3 → Fin 3 → Bool :=
  ![![true, true, false], ![true, false, true], ![true, true, true]]

example : (univ.filter fun j => ∀ l, x₀ l j = true).card = 1 := by
  decide

/-- `r = (0, 0)`: player `1`'s chain bit counts the columns agreeing with `(1, ·, 1)`: two. -/
example : chainBit univ ![false, false] 0 x₀ = 0 := by
  decide

/-- `r = (0, 0)`: player `2`'s chain bit counts the columns agreeing with `(1, 0, ·)`: one. -/
example : chainBit univ ![false, false] 1 x₀ = 1 := by
  decide

/-- `r = (1, 0)`: row `1` is not in `Z`, so player `1`'s bit is `0`; player `2` counts the
columns agreeing with `(1, 1, ·)`: one. -/
example : chainBit univ ![true, false] 0 x₀ = 0 ∧ chainBit univ ![true, false] 1 x₀ = 1 := by
  decide

/-- The per-block identity on this block, for both missing strings. -/
example : ∑ i, chainBit univ ![false, false] i x₀ =
    ((univ.filter fun j => ∀ l, x₀ l j = true).card : ZMod 2) :=
  sum_chainBit univ _ x₀ (by decide)

example : ∑ i, chainBit univ ![true, false] i x₀ =
    ((univ.filter fun j => ∀ l, x₀ l j = true).card : ZMod 2) :=
  sum_chainBit univ _ x₀ (by decide)

example : ∑ i, chainBit univ ![false, false] i x₀ = 1 := by
  decide

/-- The per-column identity at the all-ones column. -/
example : ∑ i, chainTerm ![false, false] i (fun l => x₀ l 0) = 1 := by
  decide

/-- The missing-string hypothesis matters: `(1, 1)` occurs in the block, and the chain bits sum
to `0`, not to the parity `1`. -/
example : ∑ i, chainBit univ ![true, true] i x₀ = 0 := by
  decide

/-! ### `n = 0` -/

example (m : ℕ) : numBlocks m 0 = 0 := by
  have h2 : 2 ≤ 2 ^ (m + 1) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ m + 1))
  exact Nat.div_eq_of_lt (by omega)

example (k : ℕ) (x : Fin k → Fin 0 → Bool) : (gip k 0).value x = false := by
  simp

example (k : ℕ) (hk : 2 ≤ k) : HasNOFProtocol (gip k 0) (k - 1) := by
  have h := gipUpperBound k 0 hk
  have h2 : 2 ≤ 2 ^ (k - 1) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k - 1))
  rwa [Nat.div_eq_of_lt (by omega), zero_add, mul_one] at h

/-! ### `gipUpperBound` at concrete parameters -/

example : HasNOFProtocol (gip 3 3) 4 := by
  simpa using gipUpperBound 3 3 (by norm_num)

example (n : ℕ) : HasNOFProtocol (gip 2 n) (n + 1) := by
  simpa using gipUpperBound 2 n le_rfl

/-- Four players and `14` columns: two blocks of `7`, cost `3 · (2 + 1) = 9 < 15`. -/
example : HasNOFProtocol (gip 4 14) 9 := by
  simpa using gipUpperBound 4 14 (by norm_num)

/-! ### The protocol's output on concrete inputs

`run_protocol` reduces the run to the answer, which `decide` evaluates. -/

/-- `x₀` has one all-ones column: the output is `true`. -/
example : (protocol 1 3).run x₀ = true := by
  rw [run_protocol]
  decide

/-- Two all-ones columns: the output is `false`. -/
example : (protocol 1 3).run ![![true, true, false], ![true, true, true], ![true, true, true]] =
    false := by
  rw [run_protocol]
  decide

/-- The all-ones `3 × 3` matrix: three all-ones columns, the output is `true`. -/
example : (protocol 1 3).run (fun _ _ => true) = true := by
  rw [run_protocol]
  decide

/-- Two players (`protocol 0 n` is for `gip 2 n`): inner product mod 2 of `(1, 1)` and
`(1, 0)` is `1`. -/
example : (protocol 0 2).run ![![true, true], ![true, false]] = true := by
  rw [run_protocol]
  decide

end CommunicationComplexityChecks.NOFGrolmusz
