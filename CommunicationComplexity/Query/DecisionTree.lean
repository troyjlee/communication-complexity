import CommunicationComplexity.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Decision trees and query complexity

A deterministic decision tree over variables `ι` with alphabet `α` queries one variable at each
internal node and branches on its value; each leaf carries an output. Its cost is its depth, the
worst-case number of queries. For an alphabet larger than `Bool`, one query reveals a whole
symbol, as in Section 2 of Göös, Pitassi and Watson, *Deterministic Communication vs. Partition
Number*.

## Main definitions

* `DTree ι α O`, `DTree.eval`, `DTree.depth`;
* `DTree.Computes T f`: `T` outputs `f z` on every input `z`;
* `HasDTree f d`: some tree of depth at most `d` computes `f`;
* `queryComplexity f`: the deterministic query complexity `P^dt(f)` of `f : (ι → α) → Bool`, for
  finite `ι` and `α`.

## Main results

* `DTree.eval_queryAll`: querying every variable in turn and then outputting `g` of the answers
  computes `g`. So `queryComplexity f ≤ |ι|` (`queryComplexity_le_card`).
-/

namespace CommunicationComplexity

universe u v w

/-- A deterministic decision tree over variables `ι` with alphabet `α` and outputs in `O`. -/
inductive DTree (ι : Type u) (α : Type v) (O : Type w) : Type (max u v w) where
  /-- Stop with output `o`. -/
  | leaf (o : O)
  /-- Query the variable `i` and continue with `next a`, where `a` is its value. -/
  | query (i : ι) (next : α → DTree ι α O)

namespace DTree

variable {ι : Type u} {α : Type v} {O : Type w}

/-- The output of the tree on the input `z`. -/
def eval : DTree ι α O → (ι → α) → O
  | leaf o, _ => o
  | query i next, z => (next (z i)).eval z

/-- The depth of the tree: the worst-case number of queries. -/
def depth [Fintype α] : DTree ι α O → ℕ
  | leaf _ => 0
  | query _ next => (Finset.univ.sup fun a => (next a).depth) + 1

/-- `T` computes `f`: it outputs `f z` on every input `z`. -/
def Computes (T : DTree ι α O) (f : (ι → α) → O) : Prop :=
  ∀ z, T.eval z = f z

theorem computes_iff {T : DTree ι α O} {f : (ι → α) → O} : T.Computes f ↔ ∀ z, T.eval z = f z :=
  Iff.rfl

@[simp] theorem eval_leaf (o : O) (z : ι → α) : (leaf o : DTree ι α O).eval z = o :=
  rfl

@[simp] theorem eval_query (i : ι) (next : α → DTree ι α O) (z : ι → α) :
    (query i next).eval z = (next (z i)).eval z :=
  rfl

section depth

variable [Fintype α]

@[simp] theorem depth_leaf (o : O) : (leaf o : DTree ι α O).depth = 0 :=
  rfl

theorem depth_query (i : ι) (next : α → DTree ι α O) :
    (query i next).depth = (Finset.univ.sup fun a => (next a).depth) + 1 :=
  rfl

/-- Every child is shallower than its parent. -/
theorem depth_next_lt (i : ι) (next : α → DTree ι α O) (a : α) :
    (next a).depth < (query i next).depth := by
  rw [depth_query, Nat.lt_succ_iff]
  exact Finset.le_sup (f := fun a => (next a).depth) (Finset.mem_univ a)

/-- A query node whose children have depth at most `d` has depth at most `d + 1`. -/
theorem depth_query_le {i : ι} {next : α → DTree ι α O} {d : ℕ} (h : ∀ a, (next a).depth ≤ d) :
    (query i next).depth ≤ d + 1 := by
  rw [depth_query]
  exact Nat.succ_le_succ (Finset.sup_le fun a _ => h a)

end depth

/-- Query the variables of `l` in order, record the answers in `z`, and output `g` of the final
assignment. -/
def queryAll [DecidableEq ι] (g : (ι → α) → O) : List ι → (ι → α) → DTree ι α O
  | [], z => leaf (g z)
  | i :: l, z => query i fun a => queryAll g l (Function.update z i a)

theorem eval_queryAll [DecidableEq ι] (g : (ι → α) → O) (l : List ι) (z z' : ι → α) :
    (queryAll g l z).eval z' = g fun j => if j ∈ l then z' j else z j := by
  induction l generalizing z with
  | nil => simp [queryAll]
  | cons i l ih =>
    simp only [queryAll, eval_query, ih]
    congr 1
    funext j
    by_cases hjl : j ∈ l
    · simp [hjl]
    · by_cases hji : j = i
      · subst hji
        simp [hjl]
      · simp [hjl, hji]

theorem depth_queryAll_le [DecidableEq ι] [Fintype α] (g : (ι → α) → O) (l : List ι)
    (z : ι → α) : (queryAll g l z).depth ≤ l.length := by
  induction l generalizing z with
  | nil => simp [queryAll]
  | cons i l ih => exact depth_query_le fun a => ih _

end DTree

open DTree

variable {ι : Type u} {α : Type v}

/-- `f` has a decision tree of depth at most `d`. -/
def HasDTree [Fintype α] (f : (ι → α) → Bool) (d : ℕ) : Prop :=
  ∃ T : DTree ι α Bool, T.depth ≤ d ∧ T.Computes f

theorem HasDTree.mono [Fintype α] {f : (ι → α) → Bool} {d d' : ℕ} (h : d ≤ d')
    (hd : HasDTree f d) : HasDTree f d' := by
  obtain ⟨T, hT, hc⟩ := hd
  exact ⟨T, hT.trans h, hc⟩

/-- Querying every variable computes any function: `P^dt(f) ≤ |ι|`. -/
theorem hasDTree_card [Fintype ι] [Fintype α] (f : (ι → α) → Bool) :
    HasDTree f (Fintype.card ι) := by
  classical
  by_cases h : Nonempty (ι → α)
  · obtain ⟨z₀⟩ := h
    refine ⟨queryAll f Finset.univ.toList z₀, ?_, fun z => ?_⟩
    · simpa using depth_queryAll_le f Finset.univ.toList z₀
    · rw [eval_queryAll]
      congr 1
      funext j
      simp
  · exact ⟨leaf true, by simp, fun z => (h ⟨z⟩).elim⟩

open Classical in
/-- The deterministic query complexity `P^dt(f)`: the least depth of a decision tree computing
`f`. Defined for finite `ι` and `α`, where `hasDTree_card` provides a tree. -/
noncomputable def queryComplexity [Fintype ι] [Fintype α] (f : (ι → α) → Bool) : ℕ :=
  Nat.find ⟨_, hasDTree_card f⟩

section queryComplexity

variable [Fintype ι] [Fintype α] {f : (ι → α) → Bool}

theorem hasDTree_queryComplexity (f : (ι → α) → Bool) : HasDTree f (queryComplexity f) := by
  classical
  exact Nat.find_spec (⟨_, hasDTree_card f⟩ : ∃ d, HasDTree f d)

theorem queryComplexity_le {d : ℕ} (h : HasDTree f d) : queryComplexity f ≤ d := by
  classical
  exact Nat.find_min' (⟨_, hasDTree_card f⟩ : ∃ d, HasDTree f d) h

theorem hasDTree_iff_queryComplexity_le {d : ℕ} : HasDTree f d ↔ queryComplexity f ≤ d :=
  ⟨queryComplexity_le, fun h => (hasDTree_queryComplexity f).mono h⟩

theorem queryComplexity_le_card (f : (ι → α) → Bool) : queryComplexity f ≤ Fintype.card ι :=
  queryComplexity_le (hasDTree_card f)

end queryComplexity

end CommunicationComplexity
