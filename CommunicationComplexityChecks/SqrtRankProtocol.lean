import CommunicationComplexity

/-!
# Sanity checks for the nested-rectangle protocol (Stage 6)

These examples supplement the general proofs in `CommunicationComplexity.Protocol.NestedRectangles`
and `CommunicationComplexity.Bounds.NisanWigderson` (plan §9).

* **A chain with alternating row and column deletions** on `Fin 3 × Fin 3`, ending with an
  empty continuation:
  `S₀ = all`, `S₁` deletes row `0`, `S₂` deletes column `0`, `S₃` deletes row `1`, `S₄` deletes
  column `1` (leaving the single entry `(2, 2)`), and `S₅` deletes row `2`, so `S₅ = ∅`. The input
  `(x, y)` exits at `min (2x) (2y + 1)`.
  - With Boolean tests, the binary search is evaluated by `decide` on all nine inputs; its depth
    is `6 = 2 ⌈log₂ 5⌉`, and its root is an Alice node.
  - With set rectangles, the general theorem `chainExit_eq_of_antitone` identifies the exit.
  - The composed protocol `hasProtocol_restrict_of_exits` solves every function on
    `Fin 3 × Fin 3`: a row exit is a single row, where Bob announces the answer, and a column exit
    is a single column, where Alice does. The public output bit is counted.
* The protocol theorem `nisanWigdersonBound_of` has the pinned type `NisanWigdersonBound`.
-/

namespace CommunicationComplexityChecks.SqrtRankProtocol

open CommunicationComplexity CommunicationComplexity.SqrtRank Protocol

/-! ### Boolean tests, evaluated by `decide` -/

/-- Row test of the chain: `x ∈ A t` iff `⌈t/2⌉ ≤ x`. Rows are deleted at the odd steps
`t + 1 = 1, 3, 5`. -/
def rowTest : ℕ → Fin 3 → Bool := fun t x => decide ((t + 1) / 2 ≤ x.val)

/-- Column test of the chain: `y ∈ B t` iff `⌊t/2⌋ ≤ y`. Columns are deleted at the even steps
`t + 1 = 2, 4`. -/
def colTest : ℕ → Fin 3 → Bool := fun t y => decide (t / 2 ≤ y.val)

-- The final continuation `S₅` is empty, and `S₄` is the single entry `(2, 2)`.
example : ∀ x y : Fin 3, (rowTest 5 x && colTest 5 y) = false := by decide
example : ∀ x y : Fin 3, (rowTest 4 x && colTest 4 y) = decide (x = 2 ∧ y = 2) := by decide

-- The deletions alternate: rows at steps `1, 3, 5`, columns at steps `2, 4`.
example : ∀ t < 5, ∀ y : Fin 3, colTest (t + 1) y = colTest t y ↔ t % 2 = 0 ∨ y ≠ t / 2 := by
  decide
example : ∀ t < 5, ∀ x : Fin 3, rowTest (t + 1) x = rowTest t x ↔ t % 2 = 1 ∨ x ≠ t / 2 := by
  decide

-- The exit protocol outputs the exit index `min (2x) (2y + 1)` on every input.
example : ∀ x y : Fin 3,
    (exitProtocol rowTest colTest 5).run x y = min (2 * x.val) (2 * y.val + 1) := by
  decide

-- Its depth is `2 ⌈log₂ 5⌉ = 6`, matching `depth_exitProtocol_le`.
example : (exitProtocol rowTest colTest 5).depth = 6 := by decide
example : 2 * Nat.clog 2 5 = 6 := by decide

-- Each probe starts with an Alice node.
example : ∃ f next, exitProtocol rowTest colTest 5 = Protocol.alice f next := ⟨_, _, rfl⟩

/-! ### Set rectangles and the general theorems -/

/-- The row sets of the chain. -/
def rowSet (t : ℕ) : Set (Fin 3) := {x | (t + 1) / 2 ≤ x.val}

/-- The column sets of the chain. -/
def colSet (t : ℕ) : Set (Fin 3) := {y | t / 2 ≤ y.val}

theorem chain_empty : rowSet 5 ×ˢ colSet 5 = ∅ := by
  have : rowSet 5 = ∅ := by
    ext x
    simp only [rowSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  rw [this, Set.empty_prod]

theorem chain_nested : ∀ i j, i ≤ j → rowSet j ×ˢ colSet j ⊆ rowSet i ×ˢ colSet i := by
  intro i j hij p hp
  have h1 : (j + 1) / 2 ≤ p.1.val := hp.1
  have h2 : j / 2 ≤ p.2.val := hp.2
  exact ⟨show (i + 1) / 2 ≤ p.1.val by omega, show i / 2 ≤ p.2.val by omega⟩

theorem mem_chain {t : ℕ} {x y : Fin 3} :
    (x, y) ∈ rowSet t ×ˢ colSet t ↔ (t + 1) / 2 ≤ x.val ∧ t / 2 ≤ y.val :=
  Iff.rfl

theorem mem_exit {t : ℕ} {p : Fin 3 × Fin 3} :
    p ∈ rowSet t ×ˢ colSet t \ rowSet (t + 1) ×ˢ colSet (t + 1) ↔
      ((t + 1) / 2 ≤ p.1.val ∧ t / 2 ≤ p.2.val) ∧
        ¬((t + 1 + 1) / 2 ≤ p.1.val ∧ (t + 1) / 2 ≤ p.2.val) :=
  Iff.rfl

-- `(1, 0)` survives the row deletion `S₁` but not the column deletion `S₂`: it exits at `1`.
example : (chainExit rowSet colSet 5).run 1 0 = 1 :=
  chainExit_eq_of_antitone rowSet colSet chain_nested chain_empty (mem_chain.2 (by decide))
    ⟨mem_chain.2 (by decide), fun h => absurd (mem_chain.1 h) (by decide)⟩

-- `(2, 2)` is the last nonempty continuation `S₄`; it exits into the empty `S₅` at `4`.
example : (chainExit rowSet colSet 5).run 2 2 = 4 :=
  chainExit_eq_of_antitone rowSet colSet chain_nested chain_empty (mem_chain.2 (by decide))
    ⟨mem_chain.2 (by decide), fun h => absurd (mem_chain.1 h) (by decide)⟩

/-- On a single row `c`, Bob announces the answer: one bit, the public output. -/
theorem hasProtocol_row (f : Fin 3 → Fin 3 → Bool) (c : Fin 3) (D : Set (Fin 3 × Fin 3))
    (hD : ∀ p ∈ D, p.1 = c) : HasProtocol ((Problem.total f).restrict D) 1 :=
  ⟨Protocol.bob (f c) Protocol.output, by simp [Protocol.depth], fun x y hv => by
    obtain rfl : x = c := hD (x, y) hv.2
    rfl⟩

/-- On a single column `c`, Alice announces the answer: one bit, the public output. -/
theorem hasProtocol_col (f : Fin 3 → Fin 3 → Bool) (c : Fin 3) (D : Set (Fin 3 × Fin 3))
    (hD : ∀ p ∈ D, p.2 = c) : HasProtocol ((Problem.total f).restrict D) 1 :=
  ⟨Protocol.alice (fun x => f x c) Protocol.output, by simp [Protocol.depth], fun x y hv => by
    obtain rfl : y = c := hD (x, y) hv.2
    rfl⟩

/-- **The composed protocol on the alternating chain.** Every function on `Fin 3 × Fin 3` is
solved by locating the exit (`2 ⌈log₂ 5⌉ = 6` bits) and announcing the answer on the exit's row
or column (`1` bit). -/
theorem hasProtocol_via_chain (f : Fin 3 → Fin 3 → Bool) : HasProtocol (Problem.total f) 7 := by
  have h := hasProtocol_restrict_of_exits (Problem.total f) rowSet colSet (d := 1) chain_empty
    (fun t ht => by
      interval_cases t
      · exact hasProtocol_row f 0 _ fun p hp =>
          Fin.ext (show p.1.val = 0 by have := mem_exit.1 hp; omega)
      · exact hasProtocol_col f 0 _ fun p hp =>
          Fin.ext (show p.2.val = 0 by have := mem_exit.1 hp; omega)
      · exact hasProtocol_row f 1 _ fun p hp =>
          Fin.ext (show p.1.val = 1 by have := mem_exit.1 hp; omega)
      · exact hasProtocol_col f 1 _ fun p hp =>
          Fin.ext (show p.2.val = 1 by have := mem_exit.1 hp; omega)
      · exact hasProtocol_row f 2 _ fun p hp =>
          Fin.ext (show p.1.val = 2 by have := mem_exit.1 hp; omega))
  have h7 : 2 * Nat.clog 2 5 + 1 = 7 := by decide
  rw [h7] at h
  exact HasProtocol.of_reduction (P := Problem.total f)
    (Q := (Problem.total f).restrict (rowSet 0 ×ˢ colSet 0))
    { mapA := id
      mapB := id
      valid := fun x y _ =>
        Set.mem_inter (Set.mem_univ _) (mem_chain.2 ⟨Nat.zero_le _, Nat.zero_le _⟩)
      value_eq := fun _ _ _ => rfl } h

/-! ### The protocol theorem -/

-- `nisanWigdersonBound_of` discharges the pinned statement from the Stage 3 hand-offs.
example
    (hslab : ∀ (X : Type) (Y : Type) [Fintype X] [Fintype Y], SlabRankBound X Y)
    (hrows : ∀ (X : Type) (Y : Type) [Fintype X] [Fintype Y], DistinctRowsBound X Y) :
    NisanWigdersonBound.{0, 0} :=
  nisanWigdersonBound_of hslab hrows hrows

end CommunicationComplexityChecks.SqrtRankProtocol
