import CommunicationComplexity.ArthurMerlin.Packing

/-!
# Honest encoding and privacy of the four-bit layout

Every probe is either a data bit, a share, or part of a vertex view. In the
last case, charge the raw bit and two share indices of that vertex's atom.
This verifies the hypotheses of the network coupling for the actual encoding.
-/

namespace CommunicationComplexity.ArthurMerlin.Rows.Certificate

open Parity

variable {m k t n : ℕ} {W J : Type} [Fintype W] [Fintype J]
    (A : J → Fin n → Atom m k t W) (a : Data m k → W → Bit) (h : Fin t) (v : Fin n)

/-- Encode the honest shares and the corrected graphs, retaining the raw input. -/
noncomputable def generate (u : Data m k) (r : Coins W J (Fin t) Bit n) :
    StringBits m k t W J n :=
  pack (write u (shares h (a u) r.1) (edges h v (a u) (terms A u) r))

theorem generate_correct (u : Data m k) (r : Coins W J (Fin t) Bit n)
    (hv : Valid (a u) (terms A u)) :
    (layout A).bad (generate A a h v u r) = false ∧
    (layout A).data (generate A a h v u r) = u := by
  rw [passes_iff, data_eq, generate, unpack_pack]
  refine ⟨fun j => ?_, rfl⟩
  let x := shares h (a u) r.1
  let g := edges h v (a u) (terms A u) r
  have hw : wires (write u x g) = x := by
    funext w i
    simp [wires, write]
  have hg : graph (write u x g) j = g j := by
    funext i b
    simp [graph, write]
  have hp : partialSum (write u x g) j = scan (g j) := by
    funext i b
    simp [partialSum, write]
  rw [hw, hg, hp]
  exact hv.checks h v r j

private theorem at_location (u : Data m k) (r : Coins W J (Fin t) Bit n)
    (p : Location m k t W J n) :
    generate A a h v u r (Fintype.equivFin _ p) =
      write u (shares h (a u) r.1) (edges h v (a u) (terms A u) r) p := by
  simp [generate, pack]

private noncomputable def probeAt (p : Location m k t W J n) :
    Probe h v a (terms A) (generate A a h v) (Fintype.equivFin _ p) := by
  classical
  rcases p with ij | ⟨w, b⟩ | ⟨j, i, tag⟩
  · refine ⟨{ij}, fun _ => ∅, fun _ => ∅, by simp, by simp,
      fun _ _ _ _ _ _ _ _ hi => (Finset.notMem_empty _ hi).elim,
      fun u u' hu r r' _ _ => ?_⟩
    rw [at_location, at_location]
    exact hu ij (Finset.mem_singleton_self ij)
  · refine ⟨∅, fun _ => {b}, fun _ => ∅, by simp, by simp,
      fun _ _ _ _ _ _ _ _ hi => (Finset.notMem_empty _ hi).elim,
      fun u u' _ r r' hx _ => ?_⟩
    rw [at_location, at_location]
    exact congrArg fromBit (hx w b (Finset.mem_singleton_self b))
  · let B := A j i
    let sel := fun j' => if j' = j then ({i} : Finset (Fin n)) else ∅
    have mem (j' i') : i' ∈ sel j' ↔ j' = j ∧ i' = i := by
      by_cases he : j' = j <;> simp [sel, he]
    refine ⟨{B.raw}, fun _ => {B.left.2, B.right.2}, sel, by simp,
      fun _ => (Finset.card_insert_le _ _).trans (by simp), ?_, ?_⟩
    · intro u u' hu x y hx j' i' hi
      obtain ⟨rfl, rfl⟩ := (mem _ _).mp hi
      have hraw := hu B.raw (Finset.mem_singleton_self _)
      have hl := hx B.left.1 B.left.2 (by simp)
      have hr := hx B.right.1 B.right.2 (by simp)
      change B.eval u x = B.eval u' y
      rw [Atom.eval, Atom.eval, hraw, hl, hr]
    · intro u u' _ r r' _ he
      have heq := he j i ((mem _ _).mpr ⟨rfl, rfl⟩)
      rw [at_location, at_location]
      cases tag with
      | inl b => exact congrArg fromBit (congrFun (congrArg Prod.fst heq) b)
      | inr b => exact congrArg fromBit (congrFun (congrArg (fun x => x.2.2) heq) b)

/-- Every enumerated position has the required local dependence. -/
noncomputable def probes (p : Fin (length m k t W J n)) :
    Probe h v a (terms A) (generate A a h v) p := by
  let e := Fintype.equivFin (Location m k t W J n)
  exact (e.apply_symm_apply p) ▸ probeAt A a h v (e.symm p)

end CommunicationComplexity.ArthurMerlin.Rows.Certificate
