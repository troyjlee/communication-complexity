import CommunicationComplexity.ArthurMerlin.PromiseWitness

/-!
# Expanding the witness equations into local terms

Each term reads at most one data bit and two shares, so its equality to the
last prefix value is a four-bit check. The terminal set is padded uniformly
across equations. Its cardinality is independent of the input and witness.
-/

namespace CommunicationComplexity.ArthurMerlin.Rows.Certificate

open Parity

/-- A local expression for one vertex in a sum constraint. Unused arguments
are filled with fixed positions, allowing all expressions to have one type. -/
structure Atom (m k t : ℕ) (W : Type) where
  raw : Fin m × Fin k
  left : W × Fin t
  right : W × Fin t
  op : Bool → Bit → Bit → Bit

variable {m k t : ℕ} {W J : Type} {n : ℕ}

def Atom.eval (a : Atom m k t W) (u : Data m k) (x : W → Fin t → Bit) : Bit :=
  a.op (u a.raw.1 a.raw.2) (x a.left.1 a.left.2) (x a.right.1 a.right.2)

/-- The network used by the parity encoder. -/
def terms (A : J → Fin n → Atom m k t W) (u : Data m k) :
    Terminals W J (Fin t) Bit n :=
  fun x j i => (A j i).eval u x

/-- Index one equation per row, per cell, and per pair of rows and slot. -/
abbrev Equation (m k : ℕ) :=
  Fin m ⊕ (Fin m × Fin k) ⊕ (Fin m × Fin m × Fin (m / 4))

/-- A common set of vertices for the flag, the row selector, the slot vector,
the cross products of shares, and one constant term. -/
abbrev Vertex (m k t : ℕ) :=
  Fin t ⊕ (Fin k × Fin t) ⊕ (Fin (m / 4) × Fin t) ⊕ (Fin t × Fin t) ⊕ Unit

abbrev vertices (m k t : ℕ) := Fintype.card (Vertex m k t)

theorem vertices_eq (m k t : ℕ) : vertices m k t = t + (k * t + (m / 4 * t + (t * t + 1))) := by
  simp [vertices, Vertex]

theorem vertices_pos (m k t : ℕ) : 0 < vertices m k t := by
  rw [vertices_eq]
  omega

variable [NeZero m] [NeZero k] [NeZero t]

private def zeroAtom : Atom m k t (Wire m k) :=
  ⟨(0, 0), (flag, 0), (flag, 0), fun _ _ _ => 0⟩

private def rowAtom (i : Fin m) : Vertex m k t → Atom m k t (Wire m k)
  | .inl r => ⟨(0, 0), (flag, r), (flag, r), fun _ x _ => -x⟩
  | .inr (.inl (j, r)) => ⟨(i, j), (pick i j, r), (flag, r), fun b x _ => if b then x else 0⟩
  | _ => zeroAtom

private def cellAtom (i : Fin m) (j : Fin k) : Vertex m k t → Atom m k t (Wire m k)
  | .inl r => ⟨(i, j), (flag, r), (flag, r), fun b x _ => if b then x else 0⟩
  | .inr (.inr (.inl (b, r))) =>
    ⟨(i, j), (slot i b, r), (flag, r), fun h x _ => if h then x else 0⟩
  | .inr (.inr (.inr (.inr _))) =>
    ⟨(i, j), (flag, 0), (flag, 0), fun h _ _ => if h then -1 else 0⟩
  | _ => zeroAtom

private def clashAtom (i j : Fin m) (b : Fin (m / 4)) :
    Vertex m k t → Atom m k t (Wire m k)
  | .inr (.inr (.inr (.inl (r, s)))) =>
    ⟨(0, 0), (slot i b, r), (slot j b, s), fun _ x y => if i = j then 0 else x * y⟩
  | _ => zeroAtom

private def atom : Equation m k → Vertex m k t → Atom m k t (Wire m k)
  | .inl i => rowAtom i
  | .inr (.inl (i, j)) => cellAtom i j
  | .inr (.inr (i, j, b)) => clashAtom i j b

/-- The actual finite list of expressions used by the encoder and the checker. -/
noncomputable def system (m k t : ℕ) [NeZero m] [NeZero k] [NeZero t] :
    Equation m k → Fin (vertices m k t) → Atom m k t (Wire m k) :=
  fun j i => atom j ((Fintype.equivFin (Vertex m k t)).symm i)

private theorem sum_terms (u : Data m k) (x : Wire m k → Fin t → Bit) (j : Equation m k) :
    ∑ i, terms (system m k t) u x j i = ∑ v, (atom j v).eval u x :=
  Equiv.sum_comp (Fintype.equivFin (Vertex m k t)).symm (fun v => (atom j v).eval u x)

private theorem row_eq (u : Data m k) (x : Wire m k → Fin t → Bit) (i : Fin m) :
    ∑ v, (rowAtom i v).eval u x = 0 ↔
      (∑ j, if u i j then ∑ r, x (pick i j) r else 0) = ∑ r, x flag r := by
  simp only [Vertex, Fintype.sum_sum_type, Fintype.sum_prod_type, rowAtom, Atom.eval, zeroAtom,
    Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero]
  rw [neg_add_eq_zero]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact eq_comm

private theorem cell_eq (u : Data m k) (x : Wire m k → Fin t → Bit) (i : Fin m) (j : Fin k) :
    ∑ v, (cellAtom i j v).eval u x = 0 ↔
      (u i j = true → (∑ b, ∑ r, x (slot i b) r) = 1 - ∑ r, x flag r) := by
  cases h : u i j <;>
    simp [Vertex, Fintype.sum_sum_type, Fintype.sum_prod_type, cellAtom, Atom.eval, zeroAtom, h]
  constructor <;> intro he <;> linear_combination (norm := abel) he

private theorem clash_eq (u : Data m k) (x : Wire m k → Fin t → Bit) (i j : Fin m)
    (b : Fin (m / 4)) :
    ∑ v, (clashAtom i j b v).eval u x = 0 ↔
      (i ≠ j → (∑ r, x (slot i b) r) * (∑ r, x (slot j b) r) = 0) := by
  by_cases hij : i = j <;>
    simp [Vertex, Fintype.sum_sum_type, Fintype.sum_prod_type, clashAtom, Atom.eval, zeroAtom,
      hij, Finset.sum_mul_sum]

/-- Passing all the sum constraints is exactly satisfiability by the reconstructed
wires. This statement applies to arbitrary shares. -/
theorem zero_iff (u : Data m k) (x : Wire m k → Fin t → Bit) :
    (∀ j, ∑ i, terms (system m k t) u x j i = 0) ↔ Satisfies u (fun w => ∑ r, x w r) := by
  simp_rw [sum_terms]
  constructor
  · intro h
    exact ⟨fun i => (row_eq u x i).mp (h (.inl i)),
      fun i j => (cell_eq u x i j).mp (h (.inr (.inl (i, j)))),
      fun i j b => (clash_eq u x i j b).mp (h (.inr (.inr (i, j, b))))⟩
  · rintro ha (i | ⟨i,j⟩ | ⟨i,j,b⟩)
    · exact (row_eq u x i).mpr (ha.row i)
    · exact (cell_eq u x i j).mpr (ha.uses i j)
    · exact (clash_eq u x i j b).mpr (ha.disjoint i j b)

theorem valid {u : Data m k} (hu : promise u) :
    Valid (witness u) (terms (system m k t) u) := by
  intro x hx
  exact (zero_iff u x).mpr ((funext hx).symm ▸ witness_spec hu)

end CommunicationComplexity.ArthurMerlin.Rows.Certificate
