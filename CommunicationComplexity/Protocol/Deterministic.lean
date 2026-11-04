import CommunicationComplexity.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log

/-!
# Deterministic protocols with public output

A deterministic protocol is a finite binary tree. At an Alice node labelled `f : X → Bool`,
Alice sends the bit `f x` and the protocol continues in the subtree `next (f x)`. Bob nodes are
the same with `g : Y → Bool`. A leaf carries the output, so the output is a function of the
transcript and both parties know it ("public output"). Output by one party, or by the receiver
of the last message, is a separate model (`LProtocol` in `Protocol/Output.lean`). The cost is the depth of the tree, which
bounds the number of bits sent on every input.

## Main definitions

* `Protocol X Y O`, `Protocol.run`, `Protocol.depth`;
* `Protocol.Solves π P`: `π` computes `P.value` on every valid input;
* `HasProtocol P c`: some protocol of depth at most `c` solves `P`;
* `detComplexity P`: the deterministic complexity `D(P)` for finite input types.

## Main results

* monotonicity along local reductions, and invariance under swapping the parties and
  complementing the answer;
* `hasProtocol_of_card_le`: Alice sends her input and Bob announces the answer, so
  `D(P) ≤ ⌈log₂ |X|⌉ + 1` (`detComplexity_le_clog_card_add_one`);
* `hasProtocol_total_const`: constant problems need no communication.
-/

namespace CommunicationComplexity

universe u v w

/-- A deterministic two-party protocol tree with public output in `O`. -/
inductive Protocol (X : Type u) (Y : Type v) (O : Type w) : Type (max u v w) where
  /-- Stop with output `o`. -/
  | output (o : O)
  /-- Alice sends the bit `f x`; the protocol continues with `next (f x)`. -/
  | alice (f : X → Bool) (next : Bool → Protocol X Y O)
  /-- Bob sends the bit `g y`; the protocol continues with `next (g y)`. -/
  | bob (g : Y → Bool) (next : Bool → Protocol X Y O)

namespace Protocol

variable {X : Type u} {Y : Type v} {O : Type w} {X' Y' O' : Type*}

/-- The output of the protocol on input `(x, y)`. -/
def run : Protocol X Y O → X → Y → O
  | output o, _, _ => o
  | alice f next, x, y => (next (f x)).run x y
  | bob g next, x, y => (next (g y)).run x y

/-- The depth of the tree: the worst-case number of bits sent. -/
def depth : Protocol X Y O → ℕ
  | output _ => 0
  | alice _ next => max (next false).depth (next true).depth + 1
  | bob _ next => max (next false).depth (next true).depth + 1

/-- Precompose with local maps: Alice applies `f` and Bob applies `g` before running `π`. -/
def comap (f : X' → X) (g : Y' → Y) : Protocol X Y O → Protocol X' Y' O
  | output o => output o
  | alice h next => alice (h ∘ f) fun β => (next β).comap f g
  | bob h next => bob (h ∘ g) fun β => (next β).comap f g

/-- Postcompose the output with `h`. -/
def map (h : O → O') : Protocol X Y O → Protocol X Y O'
  | output o => output (h o)
  | alice f next => alice f fun β => (next β).map h
  | bob g next => bob g fun β => (next β).map h

/-- Exchange the roles of Alice and Bob. -/
def swap : Protocol X Y O → Protocol Y X O
  | output o => output o
  | alice f next => bob f fun β => (next β).swap
  | bob g next => alice g fun β => (next β).swap

@[simp] theorem run_comap (f : X' → X) (g : Y' → Y) (π : Protocol X Y O) (x : X') (y : Y') :
    (π.comap f g).run x y = π.run (f x) (g y) := by
  induction π with
  | output o => rfl
  | alice h next ih => exact ih _
  | bob h next ih => exact ih _

@[simp] theorem depth_comap (f : X' → X) (g : Y' → Y) (π : Protocol X Y O) :
    (π.comap f g).depth = π.depth := by
  induction π with
  | output o => rfl
  | alice h next ih => simp [comap, depth, ih]
  | bob h next ih => simp [comap, depth, ih]

@[simp] theorem run_map (h : O → O') (π : Protocol X Y O) (x : X) (y : Y) :
    (π.map h).run x y = h (π.run x y) := by
  induction π with
  | output o => rfl
  | alice f next ih => exact ih _
  | bob g next ih => exact ih _

@[simp] theorem depth_map (h : O → O') (π : Protocol X Y O) : (π.map h).depth = π.depth := by
  induction π with
  | output o => rfl
  | alice f next ih => simp [map, depth, ih]
  | bob g next ih => simp [map, depth, ih]

@[simp] theorem run_swap (π : Protocol X Y O) (x : X) (y : Y) : π.swap.run y x = π.run x y := by
  induction π with
  | output o => rfl
  | alice f next ih => exact ih _
  | bob g next ih => exact ih _

@[simp] theorem depth_swap (π : Protocol X Y O) : π.swap.depth = π.depth := by
  induction π with
  | output o => rfl
  | alice f next ih => simp [swap, depth, ih]
  | bob g next ih => simp [swap, depth, ih]

/-- `π` solves `P`: it outputs `P.value x y` on every valid input. -/
def Solves (π : Protocol X Y Bool) (P : Problem X Y) : Prop :=
  ∀ x y, (x, y) ∈ P.domain → π.run x y = P.value x y

/-- Alice announces the `c` bits `enc x 0, …, enc x (c - 1)`, one per node. Then `cont w` runs,
where `w` is the announced string. -/
def aliceSends :
    (c : ℕ) → (X → Fin c → Bool) → ((Fin c → Bool) → Protocol X Y O) → Protocol X Y O
  | 0, _, cont => cont Fin.elim0
  | c + 1, enc, cont => alice (fun x => enc x 0) fun β =>
      aliceSends c (fun x i => enc x i.succ) fun w => cont (Fin.cons β w)

theorem run_aliceSends (c : ℕ) (enc : X → Fin c → Bool) (cont : (Fin c → Bool) → Protocol X Y O)
    (x : X) (y : Y) : (aliceSends c enc cont).run x y = (cont (enc x)).run x y := by
  induction c with
  | zero => simp only [aliceSends]; congr 2; exact Subsingleton.elim _ _
  | succ c ih =>
    simp only [aliceSends, run]
    rw [ih]
    congr 2
    exact Fin.cons_self_tail (enc x)

theorem depth_aliceSends_le (c : ℕ) (enc : X → Fin c → Bool)
    (cont : (Fin c → Bool) → Protocol X Y O) {d : ℕ} (h : ∀ w, (cont w).depth ≤ d) :
    (aliceSends c enc cont).depth ≤ c + d := by
  induction c generalizing d with
  | zero => simpa [aliceSends] using h _
  | succ c ih =>
    simp only [aliceSends, depth]
    have h₀ := ih (fun x i => enc x i.succ) (fun w => cont (Fin.cons false w)) (fun w => h _)
    have h₁ := ih (fun x i => enc x i.succ) (fun w => cont (Fin.cons true w)) (fun w => h _)
    omega

end Protocol

open Protocol

/-- `P` has a deterministic protocol of depth at most `c` (public output). -/
def HasProtocol {X Y : Type*} (P : Problem X Y) (c : ℕ) : Prop :=
  ∃ π : Protocol X Y Bool, π.depth ≤ c ∧ π.Solves P

variable {X Y X' Y' : Type*} {P : Problem X Y}

theorem HasProtocol.mono {c c' : ℕ} (h : c ≤ c') (hc : HasProtocol P c) : HasProtocol P c' := by
  obtain ⟨π, hd, hπ⟩ := hc
  exact ⟨π, hd.trans h, hπ⟩

/-- Protocols pull back along local reductions. -/
theorem HasProtocol.of_reduction {Q : Problem X' Y'} (r : P.Reduction Q) {c : ℕ}
    (h : HasProtocol Q c) : HasProtocol P c := by
  obtain ⟨π, hd, hπ⟩ := h
  refine ⟨π.comap r.mapA r.mapB, by simpa using hd, fun x y hv => ?_⟩
  rw [run_comap, hπ _ _ (r.valid x y hv), r.value_eq x y hv]

theorem hasProtocol_swap_iff {c : ℕ} : HasProtocol P.swap c ↔ HasProtocol P c := by
  constructor <;> rintro ⟨π, hd, hπ⟩
  · exact ⟨π.swap, by simpa using hd, fun x y hv => by simpa using hπ y x hv⟩
  · exact ⟨π.swap, by simpa using hd, fun y x hv => by simpa using hπ x y hv⟩

theorem hasProtocol_compl_iff {c : ℕ} : HasProtocol P.compl c ↔ HasProtocol P c := by
  constructor <;> rintro ⟨π, hd, hπ⟩
  · exact ⟨π.map (!·), by simpa using hd, fun x y hv => by simpa using congrArg (!·) (hπ x y hv)⟩
  · exact ⟨π.map (!·), by simpa using hd, fun x y hv => by simpa using congrArg (!·) (hπ x y hv)⟩

/-- A constant total problem needs no communication. -/
theorem hasProtocol_total_const (b : Bool) : HasProtocol (Problem.total fun (_ : X) (_ : Y) => b) 0 :=
  ⟨output b, le_rfl, fun _ _ _ => rfl⟩

/-- **Alice sends her input.** If `X` embeds into `c`-bit strings, Alice sends the code of her
input, and Bob, who now knows `x`, announces `P.value x y`. This takes `c + 1` bits. -/
theorem hasProtocol_of_embedding (P : Problem X Y) {c : ℕ} (e : X ↪ (Fin c → Bool)) :
    HasProtocol P (c + 1) := by
  classical
  let answer : (Fin c → Bool) → Y → Bool := fun w y =>
    if h : ∃ x, e x = w then P.value h.choose y else false
  let π : Protocol X Y Bool :=
    aliceSends c e fun w => bob (answer w) fun β => output β
  refine ⟨π, ?_, fun x y _ => ?_⟩
  · have := depth_aliceSends_le (Y := Y) c e (fun w => bob (answer w) fun β => output β)
      (d := 1) fun w => by simp [depth]
    exact this
  · have h : ∃ x', e x' = e x := ⟨x, rfl⟩
    have hx : h.choose = x := e.injective h.choose_spec
    simp only [π, run_aliceSends, run, answer, dite_eq_left h, hx]

/-- **Alice sends a sufficient statistic.** Suppose that on valid inputs the answer depends on
Alice's input only through `φ x`, and that the values of `φ` embed into `c`-bit strings. Then
`c + 1` bits suffice: Alice sends `φ x`, and Bob announces the answer. -/
theorem hasProtocol_of_factor {Z : Type*} (P : Problem X Y) (φ : X → Z) {c : ℕ}
    (e : Z ↪ (Fin c → Bool))
    (hφ : ∀ x x' y, φ x = φ x' → (x, y) ∈ P.domain → (x', y) ∈ P.domain →
      P.value x y = P.value x' y) :
    HasProtocol P (c + 1) := by
  classical
  let answer : (Fin c → Bool) → Y → Bool := fun w y =>
    if h : ∃ x, e (φ x) = w ∧ (x, y) ∈ P.domain then P.value h.choose y else false
  let π : Protocol X Y Bool :=
    aliceSends c (fun x => e (φ x)) fun w => bob (answer w) fun β => output β
  refine ⟨π, ?_, fun x y hv => ?_⟩
  · exact depth_aliceSends_le (Y := Y) c (fun x => e (φ x))
      (fun w => bob (answer w) fun β => output β) (d := 1) fun w => by simp [depth]
  · have h : ∃ x', e (φ x') = e (φ x) ∧ (x', y) ∈ P.domain := ⟨x, rfl, hv⟩
    have hspec := h.choose_spec
    simp only [π, run_aliceSends, run, answer, dite_eq_left h]
    exact hφ _ _ _ (e.injective hspec.1) hspec.2 hv

/-- Finite-input form: `D(P) ≤ c + 1` whenever `|X| ≤ 2 ^ c`. -/
theorem hasProtocol_of_card_le [Fintype X] (P : Problem X Y) {c : ℕ}
    (h : Fintype.card X ≤ 2 ^ c) : HasProtocol P (c + 1) := by
  obtain ⟨e⟩ : Nonempty (X ↪ (Fin c → Bool)) :=
    Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; exact h)
  exact hasProtocol_of_embedding P e

theorem exists_hasProtocol [Finite X] (P : Problem X Y) : ∃ c, HasProtocol P c := by
  have := Fintype.ofFinite X
  exact ⟨_, hasProtocol_of_card_le P Nat.lt_two_pow_self.le⟩

open Classical in
/-- The deterministic communication complexity `D(P)` (public output): the least depth of a
protocol solving `P`. Defined for finite `X`, where `exists_hasProtocol` provides a protocol. -/
noncomputable def detComplexity [Finite X] (P : Problem X Y) : ℕ :=
  Nat.find (exists_hasProtocol P)

section detComplexity

variable [Finite X]

theorem hasProtocol_detComplexity (P : Problem X Y) : HasProtocol P (detComplexity P) := by
  classical
  exact Nat.find_spec (exists_hasProtocol P)

theorem detComplexity_le {c : ℕ} (h : HasProtocol P c) : detComplexity P ≤ c := by
  classical
  exact Nat.find_min' (exists_hasProtocol P) h

theorem hasProtocol_iff_detComplexity_le {c : ℕ} : HasProtocol P c ↔ detComplexity P ≤ c :=
  ⟨detComplexity_le, fun h => (hasProtocol_detComplexity P).mono h⟩

theorem detComplexity_le_of_reduction [Finite X'] {Q : Problem X' Y'} (r : P.Reduction Q) :
    detComplexity P ≤ detComplexity Q :=
  detComplexity_le ((hasProtocol_detComplexity Q).of_reduction r)

theorem detComplexity_compl : detComplexity P.compl = detComplexity P :=
  le_antisymm (detComplexity_le (hasProtocol_compl_iff.2 (hasProtocol_detComplexity P)))
    (detComplexity_le (hasProtocol_compl_iff.1 (hasProtocol_detComplexity P.compl)))

theorem detComplexity_swap [Finite Y] : detComplexity P.swap = detComplexity P :=
  le_antisymm (detComplexity_le (hasProtocol_swap_iff.2 (hasProtocol_detComplexity P)))
    (detComplexity_le (hasProtocol_swap_iff.1 (hasProtocol_detComplexity P.swap)))

/-- `D(P) ≤ ⌈log₂ |X|⌉ + 1`. -/
theorem detComplexity_le_clog_card_add_one [Fintype X] (P : Problem X Y) :
    detComplexity P ≤ Nat.clog 2 (Fintype.card X) + 1 :=
  detComplexity_le (hasProtocol_of_card_le P (Nat.le_pow_clog Nat.one_lt_two _))

end detComplexity

end CommunicationComplexity
