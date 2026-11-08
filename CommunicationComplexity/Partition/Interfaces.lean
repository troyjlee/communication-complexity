import CommunicationComplexity.Query.Certificate
import CommunicationComplexity.Rectangle.Partition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Target statements for deterministic communication vs. partition number

This file states, but does not prove, the results of `PARTITION_PLAN.md` on Göös, Pitassi and
Watson, *Deterministic Communication vs. Partition Number* (FOCS 2015). Their Theorems 1 and 2
say that deterministic communication complexity can be superlogarithmic in the partition number:

* **Theorem 1:** some total `F` has `D(F) ≥ Ω̃(log^{1.5} χ(F))`;
* **Theorem 2:** some total `F` has `D(F) ≥ Ω̃(log² χ₁(F))`.

Here `χ_b(F)` is the least number of rectangles partitioning `F⁻¹(b)` (`partitionNumber`) and
`χ = χ₀ + χ₁` (`fullPartitionNumber`).

## Definitions

* `liftIndex m f`: the composed problem `f ∘ g^ι` for the index gadget
  `g : [m] × {0,1}^m → {0,1}`, `g(x, y) = y_x`. Alice holds `x : ι → Fin m`, Bob holds
  `y : ι → Fin m → Bool`.
* The pointer function of Section 2.1: `PtrSym k` is the alphabet
  `Σ = {0,1} × ([k] × [k] ∪ {⊥})`, `ptrWalk` follows pointers, `PtrAccepts M j` is the check of the
  paper's unambiguous decision tree for the column `j`, and `pointerFn k M` is `1` iff some column
  passes. `andPointer q k` is `AND_q ∘ pointerFn k` on `q` disjoint blocks (Section 2.2).
* The vocabulary of the simulation (Section 3.2), for sets of points `A ⊆ β^ι`:
  `restrictTo I x` is the restriction of `x` to the coordinates in `I` as a partial assignment;
  `proj I A` is the projection `A_I`; `fiberVals I i A x` is the set of neighbours in
  `Graph_i(A_I)` of the right node `x|_{I ∖ {i}}`; `avgDeg I i A = |A_I| / |A_{I ∖ {i}}|`;
  `MinDegGe τ I i A` says that every right node of `Graph_i(A_I)` with a neighbour has at least `τ`
  of them; `IsThick τ I A` says this for every `i ∈ I`.

## The targets

* `ThicknessLemma` (Lemma 6), `ProjectionLemma` (Lemma 7): in cardinality form. The paper's
  density deficiencies `α(A) = log₂ (|[m]^n| / |A|)` and `β(B) = log₂ (|({0,1}^m)^n| / |B|)` are
  replaced by the equivalent statements about cardinalities, so that no statement relies on
  `log₂ 0`, and an empty set cannot satisfy their conclusions when `A` is nonempty. The
  hypotheses force `A` (and `B`) to be nonempty except in one case: at `I = ∅` the Thickness
  Lemma allows `A = ∅`, and then `A' = ∅` satisfies it.
* `SimulationTheorem` (Theorem 3, Raz–McKenzie): with `m = N^20` for `N` variables,
  `D(f ∘ g^N) = P^dt(f) · Θ(log N)`, for every `f` and every large `N`.
* `PointerBounds` (Theorem 5, explicitly): `P^dt(pointerFn k) = k²` and
  `UP^dt(pointerFn k) ≤ 2k − 1`.
* `AndPointerBounds` (Theorem 4, explicitly): `P^dt(andPointer q k) = q k²`,
  `UP^dt ≤ q (2k − 1)` and `coUP^dt ≤ (q − 1)(2k − 1) + k²`.
* `GpwTheorem1`, `GpwTheorem2`: Theorems 1 and 2, with the polylogarithmic factors hidden by `Ω̃`
  made explicit. For one constant `c > 0` there are total functions with arbitrarily large
  `log₂ χ` (resp. `log₂ χ₁`) such that
  `c (log₂ χ)^{3/2} ≤ D · (log₂ log₂ χ)²` (resp. `c (log₂ χ₁)² ≤ D · (log₂ log₂ χ₁)³`).
  By `fullPartitionNumber_le_two_pow`, `log₂ χ ≤ D + 1` always; these targets ask for more.

Each target is a `Prop`-valued definition, so nothing here is assumed; the `*_iff` theorems
restate the definitions by `Iff.rfl` so that `lean-loop` protects their texts. The unfolding
theorems `pointerFn_eq_true_iff`, `andPointer_eq_true_iff`, `liftIndex_value`, `restrictTo_apply`,
`proj_def`, `mem_fiberVals`, `avgDeg_def`, `minDegGe_iff` and `isThick_iff` protect the definitions
the targets depend on.
-/

namespace CommunicationComplexity.Partition

open CommunicationComplexity Real

/-! ### The index gadget -/

/-- **The lifted problem** `f ∘ g^ι` for the index gadget `g : [m] × {0,1}^m → {0,1}`,
`g(x, y) = y_x`. Alice holds `x : ι → Fin m`, Bob holds `y : ι → Fin m → Bool`, and the value is
`f (i ↦ y i (x i))`. -/
def liftIndex {ι : Type*} (m : ℕ) (f : (ι → Bool) → Bool) :
    Problem (ι → Fin m) (ι → Fin m → Bool) :=
  Problem.total fun x y => f fun i => y i (x i)

@[simp] theorem liftIndex_domain {ι : Type*} (m : ℕ) (f : (ι → Bool) → Bool) :
    (liftIndex m f).domain = Set.univ :=
  rfl

@[simp] theorem liftIndex_value {ι : Type*} (m : ℕ) (f : (ι → Bool) → Bool) (x : ι → Fin m)
    (y : ι → Fin m → Bool) : (liftIndex m f).value x y = f fun i => y i (x i) :=
  rfl

/-! ### The pointer function -/

/-- The alphabet `Σ = {0,1} × ([k] × [k] ∪ {⊥})` of the pointer function. An entry `(b, p)`
carries a bit `b` and a pointer `p`, either to a cell `(row, column)` or null (`none`). -/
abbrev PtrSym (k : ℕ) := Bool × Option (Fin k × Fin k)

/-- Following pointers from the cell `c` of the matrix `M`: `ptrWalk M c s` is the cell reached
after `s` steps, or `none` once a null pointer has been met. -/
def ptrWalk {k : ℕ} (M : Fin k × Fin k → PtrSym k) (c : Fin k × Fin k) :
    ℕ → Option (Fin k × Fin k)
  | 0 => some c
  | s + 1 => (ptrWalk M c s).bind fun d => (M d).2

/-- The check of the paper's unambiguous decision tree for the column `j` (Section 2.1). The
cells are `M (row, column)`.
* Every entry of column `j` has bit `1`.
* Some entry of column `j` has a non-null pointer. The first such entry, in row `i₀`, points to
  the cell `c = (i₁, j₁)`.
* Following pointers from `c` for `k − 1` steps visits the cells `c = c₁, c₂, …, c_{k−1}`: the
  pointer of `c_s` is non-null for `s ≤ k − 2`, so every `c_s` exists. Each `c_s` has bit `0`.
* The columns of `c₁, …, c_{k−1}` are exactly the columns other than `j`. -/
def PtrAccepts {k : ℕ} (M : Fin k × Fin k → PtrSym k) (j : Fin k) : Prop :=
  (∀ i, (M (i, j)).1 = true) ∧
    ∃ (i₀ : Fin k) (c : Fin k × Fin k), (M (i₀, j)).2 = some c ∧
      (∀ i, i < i₀ → (M (i, j)).2 = none) ∧
      (∀ s, s < k - 1 → ∃ d, ptrWalk M c s = some d ∧ (M d).1 = false) ∧
      (Finset.range (k - 1)).image (fun s => (ptrWalk M c s).map Prod.snd) =
        (Finset.univ.erase j).image some

instance {k : ℕ} (M : Fin k × Fin k → PtrSym k) (j : Fin k) : Decidable (PtrAccepts M j) := by
  unfold PtrAccepts
  infer_instance

/-- **The pointer function** `f : Σ^{k×k} → {0,1}` of Section 2.1: `f(M) = 1` iff some column
passes the check `PtrAccepts`. -/
def pointerFn (k : ℕ) (M : Fin k × Fin k → PtrSym k) : Bool :=
  decide (∃ j, PtrAccepts M j)

theorem pointerFn_eq_true_iff {k : ℕ} (M : Fin k × Fin k → PtrSym k) :
    pointerFn k M = true ↔ ∃ j : Fin k, (∀ i, (M (i, j)).1 = true) ∧
      ∃ (i₀ : Fin k) (c : Fin k × Fin k), (M (i₀, j)).2 = some c ∧
        (∀ i, i < i₀ → (M (i, j)).2 = none) ∧
        (∀ s, s < k - 1 → ∃ d, ptrWalk M c s = some d ∧ (M d).1 = false) ∧
        (Finset.range (k - 1)).image (fun s => (ptrWalk M c s).map Prod.snd) =
          (Finset.univ.erase j).image some := by
  unfold pointerFn PtrAccepts
  exact decide_eq_true_iff

/-- **`AND_q ∘ f^q`** for the pointer function `f` (Section 2.2): the input is `q` blocks of
`k × k` matrices, and the value is `1` iff every block has value `1`. -/
def andPointer (q k : ℕ) (M : Fin q × (Fin k × Fin k) → PtrSym k) : Bool :=
  decide (∀ b, pointerFn k (fun c => M (b, c)) = true)

theorem andPointer_eq_true_iff {q k : ℕ} (M : Fin q × (Fin k × Fin k) → PtrSym k) :
    andPointer q k M = true ↔ ∀ b : Fin q, pointerFn k (fun c => M (b, c)) = true := by
  unfold andPointer
  exact decide_eq_true_iff

/-! ### The vocabulary of the simulation -/

section Vocabulary

variable {ι β : Type*}

/-- The restriction of `x` to the coordinates in `I`, as a partial assignment. -/
def restrictTo [DecidableEq ι] (I : Finset ι) (x : ι → β) : ι → Option β :=
  fun i => if i ∈ I then some (x i) else none

theorem restrictTo_apply [DecidableEq ι] (I : Finset ι) (x : ι → β) (i : ι) :
    restrictTo I x i = if i ∈ I then some (x i) else none :=
  rfl

/-- The projection `A_I` of `A` onto the coordinates in `I`. Its elements are partial
assignments defined exactly on `I`, i.e. elements of `β^I`. -/
def proj [Fintype ι] [DecidableEq ι] [DecidableEq β] (I : Finset ι) (A : Finset (ι → β)) : Finset (ι → Option β) :=
  A.image (restrictTo I)

theorem proj_def [Fintype ι] [DecidableEq ι] [DecidableEq β] (I : Finset ι) (A : Finset (ι → β)) : proj I A = A.image (restrictTo I) :=
  rfl

/-- The values at `i` of the elements of `A` that agree with `x` on `I ∖ {i}`. For `i ∈ I` and
`x ∈ A`, these are the neighbours of the right node `x|_{I ∖ {i}}` in the auxiliary graph
`Graph_i(A_I)` of Section 3.2, whose left nodes are `β` and whose edges are the elements of
`A_I`. -/
def fiberVals [Fintype ι] [DecidableEq ι] [DecidableEq β] (I : Finset ι) (i : ι) (A : Finset (ι → β)) (x : ι → β) : Finset β :=
  (A.filter fun x' => restrictTo (I.erase i) x' = restrictTo (I.erase i) x).image fun x' => x' i

theorem mem_fiberVals [Fintype ι] [DecidableEq ι] [DecidableEq β] {I : Finset ι} {i : ι} {A : Finset (ι → β)} {x : ι → β} {a : β} :
    a ∈ fiberVals I i A x ↔
      ∃ x' ∈ A, restrictTo (I.erase i) x' = restrictTo (I.erase i) x ∧ x' i = a := by
  simp [fiberVals, and_assoc]

/-- `AvgDeg_i(A_I) = |A_I| / |A_{I ∖ {i}}|`: the average degree of the right nodes of
`Graph_i(A_I)` that have a neighbour. -/
noncomputable def avgDeg [Fintype ι] [DecidableEq ι] [DecidableEq β] (I : Finset ι) (i : ι) (A : Finset (ι → β)) : ℝ :=
  (proj I A).card / (proj (I.erase i) A).card

theorem avgDeg_def [Fintype ι] [DecidableEq ι] [DecidableEq β] (I : Finset ι) (i : ι) (A : Finset (ι → β)) :
    avgDeg I i A = (proj I A).card / (proj (I.erase i) A).card :=
  rfl

/-- `MinDeg_i(A_I) ≥ τ`: every right node of `Graph_i(A_I)` with a neighbour has at least `τ`
neighbours. -/
def MinDegGe [Fintype ι] [DecidableEq ι] [DecidableEq β] (τ : ℝ) (I : Finset ι) (i : ι) (A : Finset (ι → β)) : Prop :=
  ∀ x ∈ A, τ ≤ (fiberVals I i A x).card

theorem minDegGe_iff [Fintype ι] [DecidableEq ι] [DecidableEq β] {τ : ℝ} {I : Finset ι} {i : ι} {A : Finset (ι → β)} :
    MinDegGe τ I i A ↔ ∀ x ∈ A, τ ≤ (fiberVals I i A x).card :=
  Iff.rfl

/-- `A_I` is `τ`-thick: `MinDeg_i(A_I) ≥ τ` for every `i ∈ I`. The paper's thickness is
`τ = m^{17/20}`. -/
def IsThick [Fintype ι] [DecidableEq ι] [DecidableEq β] (τ : ℝ) (I : Finset ι) (A : Finset (ι → β)) : Prop :=
  ∀ i ∈ I, MinDegGe τ I i A

theorem isThick_iff [Fintype ι] [DecidableEq ι] [DecidableEq β] {τ : ℝ} {I : Finset ι} {A : Finset (ι → β)} :
    IsThick τ I A ↔ ∀ i ∈ I, MinDegGe τ I i A :=
  Iff.rfl

end Vocabulary

/-! ### The simulation theorem and its lemmas -/

/-- **Lemma 6 (Thickness Lemma)**, in cardinality form. If `AvgDeg_i(A_I) ≥ d > 0` for every
`i ∈ I`, then some `A' ⊆ A` has `MinDeg_i(A'_I) ≥ d / (2 |I|)` for every `i ∈ I` and
`|A'_I| ≥ |A_I| / 2`, i.e. `α(A'_I) ≤ α(A_I) + 1`. The paper's `n ≥ 2` is not needed. -/
def ThicknessLemma : Prop :=
  ∀ {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β] (I : Finset ι) (A : Finset (ι → β))
    (d : ℝ),
    0 < d → (∀ i ∈ I, d ≤ avgDeg I i A) →
      ∃ A' ⊆ A, IsThick (d / (2 * I.card)) I A' ∧ (proj I A).card ≤ 2 * (proj I A').card

theorem thicknessLemma_iff :
    ThicknessLemma ↔ ∀ {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β] (I : Finset ι)
      (A : Finset (ι → β)) (d : ℝ), 0 < d → (∀ i ∈ I, d ≤ avgDeg I i A) →
        ∃ A' ⊆ A, IsThick (d / (2 * I.card)) I A' ∧ (proj I A).card ≤ 2 * (proj I A').card :=
  Iff.rfl

/-- **Lemma 7 (Projection Lemma)**, in cardinality form, for the index gadget on `m = N^20`
values and every large `N`. Let `|I| ≤ N`, let `A ⊆ [m]^ι` be nonempty with `A_I` thick
(`MinDeg ≥ m^{17/20} = N^17`), and let `β(B_I) ≤ m^{2/20} = N²`, i.e.
`|({0,1}^m)^I| ≤ 2^{N²} |B_I|`. Then for every `i ∈ I` and `b` there is a `b`-monochromatic
rectangle `U × V` of the gadget (`w a = b` for `a ∈ U`, `w ∈ V`) such that, writing
`A^{i,U} = {x ∈ A | x i ∈ U}` and `B^{i,V} = {y ∈ B | y i ∈ V}`:
* `A^{i,U}_{I ∖ {i}} = A_{I ∖ {i}}` (the paper's property (0), which gives Lemma 7 (2) with
  equality: `α(A^{i,U}_{I∖{i}}) = α(A_I) − log m + log AvgDeg_i(A_I)`);
* `A^{i,U}_{I ∖ {i}}` is thick (Lemma 7 (1));
* `|B_I| ≤ 2 · 2^m · |B^{i,V}_{I ∖ {i}}|`, i.e. `β(B^{i,V}_{I∖{i}}) ≤ β(B_I) + 1` (Lemma 7 (3)).
The paper's `n ≥ 2` is not needed: for `I = {i}` the conclusion says that `U` meets the values
of `A` at `i` and that some `y ∈ B` has `y i ∈ V`. -/
def ProjectionLemma : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (I : Finset ι),
    I.card ≤ N →
    ∀ (A : Finset (ι → Fin (N ^ 20))) (B : Finset (ι → Fin (N ^ 20) → Bool)),
      A.Nonempty → IsThick ((N : ℝ) ^ 17) I A →
      (2 ^ N ^ 20) ^ I.card ≤ 2 ^ N ^ 2 * (proj I B).card →
      ∀ i ∈ I, ∀ b : Bool, ∃ (U : Finset (Fin (N ^ 20))) (V : Finset (Fin (N ^ 20) → Bool)),
        (∀ a ∈ U, ∀ w ∈ V, w a = b) ∧
        proj (I.erase i) (A.filter fun x => x i ∈ U) = proj (I.erase i) A ∧
        IsThick ((N : ℝ) ^ 17) (I.erase i) (A.filter fun x => x i ∈ U) ∧
        (proj I B).card ≤ 2 * 2 ^ N ^ 20 * (proj (I.erase i) (B.filter fun y => y i ∈ V)).card

theorem projectionLemma_iff :
    ProjectionLemma ↔ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (I : Finset ι),
      I.card ≤ N → ∀ (A : Finset (ι → Fin (N ^ 20))) (B : Finset (ι → Fin (N ^ 20) → Bool)),
        A.Nonempty → IsThick ((N : ℝ) ^ 17) I A →
        (2 ^ N ^ 20) ^ I.card ≤ 2 ^ N ^ 2 * (proj I B).card →
        ∀ i ∈ I, ∀ b : Bool, ∃ (U : Finset (Fin (N ^ 20))) (V : Finset (Fin (N ^ 20) → Bool)),
          (∀ a ∈ U, ∀ w ∈ V, w a = b) ∧
          proj (I.erase i) (A.filter fun x => x i ∈ U) = proj (I.erase i) A ∧
          IsThick ((N : ℝ) ^ 17) (I.erase i) (A.filter fun x => x i ∈ U) ∧
          (proj I B).card ≤ 2 * 2 ^ N ^ 20 * (proj (I.erase i) (B.filter fun y => y i ∈ V)).card :=
  Iff.rfl

/-- **Theorem 3 (Simulation Theorem, Raz–McKenzie)**: for the index gadget on `m = N^20` values,
`D(f ∘ g^N) = P^dt(f) · Θ(log N)`. There are `N₀` and `c > 0` such that for every set `ι` of
`N ≥ N₀` variables and every `f : {0,1}^ι → {0,1}`,
`c · P^dt(f) · log₂ N ≤ D(f ∘ g^N) ≤ P^dt(f) · (⌈log₂ m⌉ + 1)`. -/
def SimulationTheorem : Prop :=
  ∃ (N₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι], N₀ ≤ Fintype.card ι →
    ∀ f : (ι → Bool) → Bool,
      c * queryComplexity f * logb 2 (Fintype.card ι) ≤
          detComplexity (liftIndex (Fintype.card ι ^ 20) f) ∧
        detComplexity (liftIndex (Fintype.card ι ^ 20) f) ≤
          queryComplexity f * (Nat.clog 2 (Fintype.card ι ^ 20) + 1)

theorem simulationTheorem_iff :
    SimulationTheorem ↔ ∃ (N₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
      N₀ ≤ Fintype.card ι → ∀ f : (ι → Bool) → Bool,
        c * queryComplexity f * logb 2 (Fintype.card ι) ≤
            detComplexity (liftIndex (Fintype.card ι ^ 20) f) ∧
          detComplexity (liftIndex (Fintype.card ι ^ 20) f) ≤
            queryComplexity f * (Nat.clog 2 (Fintype.card ι ^ 20) + 1) :=
  Iff.rfl

/-! ### The query separations -/

/-- **Theorem 5, explicitly**: the pointer function on `Σ^{k×k}` has `P^dt = k²` (the adversary
argument of Section 2.1) and `UP^dt ≤ 2k − 1` (its unambiguous decision tree reads one column
and `k − 1` further cells). -/
def PointerBounds : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    queryComplexity (pointerFn k) = k ^ 2 ∧ unambCertWidth (pointerFn k) true ≤ 2 * k - 1

theorem pointerBounds_iff :
    PointerBounds ↔ ∀ k : ℕ, 1 ≤ k →
      queryComplexity (pointerFn k) = k ^ 2 ∧ unambCertWidth (pointerFn k) true ≤ 2 * k - 1 :=
  Iff.rfl

/-- **Theorem 4, explicitly**: `AND_q ∘ f^q` for the pointer function `f` on `Σ^{k×k}` has
`P^dt = q k²`, `UP^dt ≤ q (2k − 1)`, and `coUP^dt ≤ (q − 1)(2k − 1) + k²` (certify the blocks
before the first block of value `0`, and read that block completely). -/
def AndPointerBounds : Prop :=
  ∀ q k : ℕ, 1 ≤ q → 1 ≤ k →
    queryComplexity (andPointer q k) = q * k ^ 2 ∧
      unambCertWidth (andPointer q k) true ≤ q * (2 * k - 1) ∧
      unambCertWidth (andPointer q k) false ≤ (q - 1) * (2 * k - 1) + k ^ 2

theorem andPointerBounds_iff :
    AndPointerBounds ↔ ∀ q k : ℕ, 1 ≤ q → 1 ≤ k →
      queryComplexity (andPointer q k) = q * k ^ 2 ∧
        unambCertWidth (andPointer q k) true ≤ q * (2 * k - 1) ∧
        unambCertWidth (andPointer q k) false ≤ (q - 1) * (2 * k - 1) + k ^ 2 :=
  Iff.rfl

/-! ### Theorems 1 and 2 -/

/-- **Theorem 1**: deterministic communication complexity `Ω̃(log^{1.5} χ(F))`. For one constant
`c > 0` there are total functions `F` with arbitrarily large `log₂ χ(F)` and
`c (log₂ χ(F))^{3/2} ≤ D(F) · (log₂ log₂ χ(F))²`. -/
def GpwTheorem1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool),
    K ≤ logb 2 (fullPartitionNumber (Problem.total F)) ∧
      c * logb 2 (fullPartitionNumber (Problem.total F)) ^ (3 / 2 : ℝ) ≤
        detComplexity (Problem.total F) *
          logb 2 (logb 2 (fullPartitionNumber (Problem.total F))) ^ 2

theorem gpwTheorem1_iff :
    GpwTheorem1 ↔ ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (F : X → Y → Bool), K ≤ logb 2 (fullPartitionNumber (Problem.total F)) ∧
        c * logb 2 (fullPartitionNumber (Problem.total F)) ^ (3 / 2 : ℝ) ≤
          detComplexity (Problem.total F) *
            logb 2 (logb 2 (fullPartitionNumber (Problem.total F))) ^ 2 :=
  Iff.rfl

/-- **Theorem 2**: deterministic communication complexity `Ω̃(log² χ₁(F))`. For one constant
`c > 0` there are total functions `F` with arbitrarily large `log₂ χ₁(F)` and
`c (log₂ χ₁(F))² ≤ D(F) · (log₂ log₂ χ₁(F))³`. -/
def GpwTheorem2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool),
    K ≤ logb 2 (partitionNumber (Problem.total F) true) ∧
      c * logb 2 (partitionNumber (Problem.total F) true) ^ 2 ≤
        detComplexity (Problem.total F) *
          logb 2 (logb 2 (partitionNumber (Problem.total F) true)) ^ 3

theorem gpwTheorem2_iff :
    GpwTheorem2 ↔ ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (F : X → Y → Bool), K ≤ logb 2 (partitionNumber (Problem.total F) true) ∧
        c * logb 2 (partitionNumber (Problem.total F) true) ^ 2 ≤
          detComplexity (Problem.total F) *
            logb 2 (logb 2 (partitionNumber (Problem.total F) true)) ^ 3 :=
  Iff.rfl

end CommunicationComplexity.Partition
