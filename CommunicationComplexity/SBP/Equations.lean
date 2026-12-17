import CommunicationComplexity.SBP.Allocation
import CommunicationComplexity.ArthurMerlin.Encoding

/-!
# Local equations for the two injections

Expand each wire as the sum of `ℓ` shares. Both disjointness tests use
the same pairwise product expansion. These lists are inputs to the
four-bit checker from the Arthur–Merlin development.
-/

namespace CommunicationComplexity.SBP.Counting.Allocation
open ArthurMerlin.Rows
open ArthurMerlin.Rows.Certificate (Atom terms)

abbrev Equation (ℓ : ℕ) := Fin ℓ ⊕ Index ℓ ⊕ (Fin ℓ × Fin ℓ × Index ℓ) ⊕
  (Index ℓ × Index ℓ × Fin (ℓ / 2))
abbrev Vertex (ℓ : ℕ) := Fin ℓ ⊕ (Index ℓ × Fin ℓ) ⊕ (Fin (ℓ / 2) × Fin ℓ) ⊕
  (Fin ℓ × Fin ℓ) ⊕ Unit
abbrev vertices (ℓ : ℕ) := Fintype.card (Vertex ℓ)

variable {ℓ : ℕ}

def readRaw (u : Data (ℓ ^ 2) 1) : Bits (Index ℓ) := fun i => u i 0

theorem vertices_pos (ℓ : ℕ) : 0 < vertices ℓ := by
  simp [vertices, Vertex, Index]

variable [NeZero ℓ]

private def zero : Atom (ℓ ^ 2) 1 ℓ (Wire ℓ) :=
  ⟨(0, 0), (flag, 0), (flag, 0), fun _ _ _ => 0⟩

private def request (a : Fin ℓ) : Vertex ℓ → Atom (ℓ ^ 2) 1 ℓ (Wire ℓ)
  | .inl r => ⟨(0, 0), (flag, r), (flag, r), fun _ x _ => -x⟩
  | .inr (.inl (i, r)) => ⟨(i, 0), (pick a i, r), (flag, r), fun b x _ => if b then x else 0⟩
  | _ => zero

private def assign (i : Index ℓ) : Vertex ℓ → Atom (ℓ ^ 2) 1 ℓ (Wire ℓ)
  | .inl r => ⟨(i, 0), (flag, r), (flag, r), fun b x _ => if b then x else 0⟩
  | .inr (.inr (.inl (b, r))) =>
    ⟨(i, 0), (slot i b, r), (flag, r), fun h x _ => if h then x else 0⟩
  | .inr (.inr (.inr (.inr _))) =>
    ⟨(i, 0), (flag, 0), (flag, 0), fun h _ _ => if h then -1 else 0⟩
  | _ => zero

private def clash (w v : Wire ℓ) (different : Bool) : Vertex ℓ → Atom (ℓ ^ 2) 1 ℓ (Wire ℓ)
  | .inr (.inr (.inr (.inl (r, s)))) =>
    ⟨(0, 0), (w, r), (v, s), fun _ x y => if different then x * y else 0⟩
  | _ => zero

private def atom : Equation ℓ → Vertex ℓ → Atom (ℓ ^ 2) 1 ℓ (Wire ℓ)
  | .inl a => request a
  | .inr (.inl i) => assign i
  | .inr (.inr (.inl (a, b, i))) => clash (pick a i) (pick b i) (decide (a ≠ b))
  | .inr (.inr (.inr (i, j, b))) => clash (slot i b) (slot j b) (decide (i ≠ j))

noncomputable def system (ℓ : ℕ) [NeZero ℓ] :
    Equation ℓ → Fin (vertices ℓ) → Atom (ℓ ^ 2) 1 ℓ (Wire ℓ) :=
  fun j i => atom j ((Fintype.equivFin (Vertex ℓ)).symm i)

variable (u : Data (ℓ ^ 2) 1) (x : Wire ℓ → Fin ℓ → Bit)

private theorem sum_terms (j : Equation ℓ) :
    ∑ i, terms (system ℓ) u x j i = ∑ v, (atom j v).eval u x :=
  Equiv.sum_comp (Fintype.equivFin (Vertex ℓ)).symm (fun v => (atom j v).eval u x)

private theorem request_sum (a : Fin ℓ) :
    ∑ v, (request a v).eval u x = 0 ↔
      (∑ i, if u i 0 then ∑ r, x (pick a i) r else 0) = ∑ r, x flag r := by
  simp only [Vertex, Fintype.sum_sum_type, Fintype.sum_prod_type, request, Atom.eval, zero,
    Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero]
  rw [neg_add_eq_zero]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact eq_comm

private theorem assign_sum (i : Index ℓ) :
    ∑ v, (assign i v).eval u x = 0 ↔
      (u i 0 = true → (∑ b, ∑ r, x (slot i b) r) = 1 - ∑ r, x flag r) := by
  cases h : u i 0 <;>
    simp [Vertex, Fintype.sum_sum_type, Fintype.sum_prod_type, assign, Atom.eval, zero, h]
  constructor <;> intro he <;> linear_combination (norm := abel) he

private theorem clash_sum (w v : Wire ℓ) (D : Prop) [Decidable D] :
    ∑ i, (clash w v (decide D) i).eval u x = 0 ↔
      (D → (∑ r, x w r) * (∑ r, x v r) = 0) := by
  by_cases h : D <;>
    simp [Vertex, Fintype.sum_sum_type, Fintype.sum_prod_type, clash, Atom.eval, zero,
      h, Finset.sum_mul_sum]

/-- Every passing transcript reconstructs actual injective choices, regardless
of whether its shares and auxiliary graph were generated honestly. -/
theorem zero_iff :
    (∀ j, ∑ i, terms (system ℓ) u x j i = 0) ↔
      Valid (readRaw u) (fun w => ∑ r, x w r) := by
  simp_rw [sum_terms]
  constructor
  · intro h
    exact ⟨fun a => (request_sum u x a).mp (h (.inl a)),
      fun a b i => (clash_sum u x _ _ (a ≠ b)).mp (h (.inr (.inr (.inl (a,b,i))))),
      fun i => (assign_sum u x i).mp (h (.inr (.inl i))),
      fun i j b => (clash_sum u x _ _ (i ≠ j)).mp (h (.inr (.inr (.inr (i,j,b)))))⟩
  · rintro hw (a | i | ⟨a,b,i⟩ | ⟨i,j,b⟩)
    · exact (request_sum u x a).mpr (hw.request a)
    · exact (assign_sum u x i).mpr (hw.assign i)
    · exact (clash_sum u x _ _ (a ≠ b)).mpr (hw.separate a b i)
    · exact (clash_sum u x _ _ (i ≠ j)).mpr (hw.disjoint i j b)

theorem valid_terms (hu : readRaw u ∈ (problem ℓ).domain) :
    ArthurMerlin.Parity.Valid (assignment (readRaw u)) (terms (system ℓ) u) := by
  intro z hz
  exact (zero_iff u z).mpr ((funext hz).symm ▸ assigned hu)

end CommunicationComplexity.SBP.Counting.Allocation
