import CommunicationComplexity.ArthurMerlin.Terminals
import Mathlib.Data.Fin.VecNotation

/-!
# A four-bit layout for the shared equations

Index every stored bit by its role, then enumerate the roles by a finite ordinal.
There is one bit for each raw input, each witness share, each directed edge, and
each prefix at each vertex. The three kinds of tests implement `Parity.Checks`.
-/

namespace CommunicationComplexity.ArthurMerlin.Rows.Certificate

open Parity

/-- A graph location stores an outgoing edge or a prefix at the same vertex. -/
abbrev Location (m k t : ℕ) (W J : Type) (n : ℕ) :=
  (Fin m × Fin k) ⊕ (W × Fin t) ⊕ (J × Fin n × (Fin n ⊕ Fin (n + 1)))

/-- The last component selects the initial condition, final condition or scan step. -/
abbrev Test (J : Type) (n : ℕ) := J × Fin n × Option (Option (Fin n))

variable {m k t n : ℕ} {W J : Type}

abbrev length (m k t : ℕ) (W J : Type) [Fintype W] [Fintype J] (n : ℕ) :=
  Fintype.card (Location m k t W J n)

abbrev tests (J : Type) [Fintype J] (n : ℕ) := Fintype.card (Test J n)

def toBit (b : Bool) : Bit := if b then 1 else 0
def fromBit (x : Bit) : Bool := decide (x = 1)

@[simp] theorem bit_roundtrip (x : Bit) : toBit (fromBit x) = x := by
  revert x
  decide

abbrev Word (m k t : ℕ) (W J : Type) (n : ℕ) := Location m k t W J n → Bool

def input (z : Word m k t W J n) : Data m k := fun i j => z (.inl (i, j))

def wires (z : Word m k t W J n) (w : W) (r : Fin t) : Bit :=
  toBit (z (.inr (.inl (w, r))))

def graph (z : Word m k t W J n) (j : J) : Tape (Fin n) Bit :=
  fun i b => toBit (z (.inr (.inr (j, i, .inl b))))

def partialSum (z : Word m k t W J n) (j : J) (i : Fin n) (b : Fin (n + 1)) : Bit :=
  toBit (z (.inr (.inr (j, i, .inr b))))

/-- Store the data, the shares, and the flow plus its partial sums. -/
def write (u : Data m k) (x : W → Fin t → Bit) (r : J → Tape (Fin n) Bit) :
    Word m k t W J n
  | .inl p => u p.1 p.2
  | .inr (.inl p) => fromBit (x p.1 p.2)
  | .inr (.inr (j, i, .inl b)) => fromBit (r j i b)
  | .inr (.inr (j, i, .inr b)) => fromBit (scan (r j) i b)

variable (A : J → Fin n → Atom m k t W)

private def readAt : Test J n → Fin 4 → Location m k t W J n
  | (j, i, none) => fun _ => .inr (.inr (j, i, .inr 0))
  | (j, i, some none) =>
    ![.inr (.inr (j, i, .inr (Fin.last n))), .inl (A j i).raw,
      .inr (.inl (A j i).left), .inr (.inl (A j i).right)]
  | (j, i, some (some b)) =>
    ![.inr (.inr (j, i, .inr b.succ)), .inr (.inr (j, i, .inr b.castSucc)),
      .inr (.inr (j, i, .inl b)), .inr (.inr (j, b, .inl i))]

private def failAt : Test J n → (Fin 4 → Bool) → Bool
  | (_, _, none), z => decide (toBit (z 0) ≠ 0)
  | (j, i, some none), z =>
    decide (toBit (z 0) ≠ (A j i).op (z 1) (toBit (z 2)) (toBit (z 3)))
  | (_, _, some (some _)), z =>
    decide (toBit (z 0) ≠ toBit (z 1) + (toBit (z 2) - toBit (z 3)))

private theorem tests_iff (z : Word m k t W J n) :
    (∀ c, failAt A c (z ∘ readAt A c) = false) ↔
      ∀ j, Checks (terms A (input z) (wires z) j) (graph z j) (partialSum z j) := by
  have eq {x y : Bit} : decide (x ≠ y) = false ↔ x = y := by simp
  constructor
  · intro h j
    exact ⟨fun i => eq.mp (h (j, i, none)), fun i b => eq.mp (h (j, i, some (some b))),
      fun i => eq.mp (h (j, i, some none))⟩
  · rintro h ⟨j, i, _ | _ | b⟩
    · exact eq.mpr ((h j).1 i)
    · exact eq.mpr ((h j).2.2 i)
    · exact eq.mpr ((h j).2.1 i b)

variable [Fintype W] [Fintype J]

abbrev StringBits (m k t : ℕ) (W J : Type) [Fintype W] [Fintype J] (n : ℕ) :=
  Fin (length m k t W J n) → Bool

noncomputable def pack (z : Word m k t W J n) : StringBits m k t W J n :=
  z ∘ (Fintype.equivFin _).symm

noncomputable def unpack (z : StringBits m k t W J n) : Word m k t W J n :=
  z ∘ Fintype.equivFin _

@[simp] theorem unpack_pack (z : Word m k t W J n) : unpack (pack z) = z := by
  funext p
  simp [unpack, pack]

/-- The four probes of every check are fixed by its index. -/
noncomputable def layout : Layout (Fin (length m k t W J n)) m k (tests J n) 4 where
  cell i j := Fintype.equivFin (Location m k t W J n) (.inl (i, j))
  read i := Fintype.equivFin _ ∘ readAt A ((Fintype.equivFin (Test J n)).symm i)
  fails i := failAt A ((Fintype.equivFin (Test J n)).symm i)

theorem data_eq (z : StringBits m k t W J n) : (layout A).data z = input (unpack z) := rfl

/-- Correctness of the four-bit tests on every string, including malformed ones. -/
theorem passes_iff (z : StringBits m k t W J n) :
    (layout A).bad z = false ↔ ∀ j,
      Checks (terms A (input (unpack z)) (wires (unpack z)) j)
        (graph (unpack z) j) (partialSum (unpack z) j) := by
  rw [← tests_iff, Layout.bad, decide_eq_false_iff_not, not_exists]
  simp only [Bool.not_eq_true]
  exact (Equiv.forall_congr_left (Fintype.equivFin (Test J n))
    (p := fun c => failAt A c (unpack z ∘ readAt A c) = false)).symm

/-- Passing all tests forces the row promise without requiring randomness
or any other property of the claimed shares. -/
theorem sound [NeZero m] [NeZero k] [NeZero t] :
    (layout (system m k t)).Sound := by
  intro z hz
  rw [data_eq]
  exact ((zero_iff _ (wires (unpack z))).mp
    (fun j => ((passes_iff _ _).mp hz j).sum_eq_zero)).promise_of

end CommunicationComplexity.ArthurMerlin.Rows.Certificate
