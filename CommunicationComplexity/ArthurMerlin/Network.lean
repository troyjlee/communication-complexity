import CommunicationComplexity.ArthurMerlin.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Prod

/-!
# Coupling a network of local sum checks

Each wire has its own additive shares, reused by all gates that read it.
Each gate has its own graph tape. First permute all share tapes, then permute
the graph tapes conditional on the first tapes. A single permutation thus
preserves the selected shares and complete vertex views simultaneously.
-/

namespace CommunicationComplexity.ArthurMerlin.Parity

variable {W J I G : Type*} [AddCommGroup G] [Fintype I] [DecidableEq I] {n : ℕ}

/-- Draw one independent tape per wire, with `I` indexing the shares of each. -/
def shares (h : I) (a : W → G) (r : W → I → G) (w : W) : I → G := share h (a w) (r w)

/-- Random tapes of the wire sharings and of the gate graphs. -/
abbrev Coins (W J I G : Type*) (n : ℕ) := (W → I → G) × (J → Tape (Fin n) G)

/-- The terminal values at each gate, as functions of the shared wires.
The raw input can be a parameter of this function. -/
abbrev Terminals (W J I G : Type*) (n : ℕ) := (W → I → G) → J → Fin n → G

/-- All gate sums vanish on every sharing of the correct wire values. -/
def Valid (a : W → G) (f : Terminals W J I G n) : Prop :=
  ∀ z, (∀ w, ∑ i, z w i = a w) → ∀ j, ∑ i, f z j i = 0

variable (h : I) (k : Fin n)

/-- Edges supplied by the honest encoder. -/
def edges (a : W → G) (f : Terminals W J I G n) (r : Coins W J I G n) (j : J) :=
  flow k (f (shares h a r.1) j) (r.2 j)

theorem Valid.checks {a : W → G} {f : Terminals W J I G n} (ha : Valid a f)
    (r : Coins W J I G n) (j : J) :
    Checks (f (shares h a r.1) j) (edges h k a f r j) (scan (edges h k a f r j)) :=
  checks_flow k (ha _ (fun w => sum_share h (a w) (r.1 w)) j) _

/-- Suppose the probed terminal values are determined by the selected shares and
the fixed raw inputs. One simultaneous coupling works for *all* the shared wires
and gates. The two assignments may differ on arbitrarily many unprobed wires. -/
theorem network_coupling {a b : W → G} {f g : Terminals W J I G n}
    (ha : Valid a f) (hb : Valid b g)
    (S : W → Finset I) (T : J → Finset (Fin n))
    (hs : ∀ w, (S w).card < Fintype.card I)
    (ht : ∀ x y, (∀ w i, i ∈ S w → x w i = y w i) →
      ∀ j i, i ∈ T j → f x j i = g y j i) :
    ∃ e : Coins W J I G n ≃ Coins W J I G n, ∀ r,
      (∀ w i, i ∈ S w → shares h a r.1 w i = shares h b (e r).1 w i) ∧
      (∀ j i, i ∈ T j → view (edges h k a f r j) i = view (edges h k b g (e r) j) i) := by
  choose p hp using fun w => share_coupling h (a w) (b w) (S w) (hs w)
  let P : (W → I → G) ≃ (W → I → G) := Equiv.piCongrRight p
  have he (r : W → I → G) (w i) (hi : i ∈ S w) :
      shares h a r w i = shares h b (P r) w i := hp w (r w) i hi
  have heq (r : W → I → G) (j : J) :=
    view_coupling k
      (ha (shares h a r) (fun _ => sum_share _ _ _) j)
      (hb (shares h b (P r)) (fun _ => sum_share _ _ _) j)
      (T j) (ht _ _ (he r) j)
  choose q hq using heq
  let Q (r) : (J → Tape (Fin n) G) ≃ (J → Tape (Fin n) G) := Equiv.piCongrRight (q r)
  exact ⟨Equiv.prodShear P Q, fun r => ⟨he r.1, fun j => hq r.1 j (r.2 j)⟩⟩

section Product

variable {R : Type*} [Ring R]

/-- To check a multiplication gate, list all pairwise products of input shares
and the negatives of the output shares. Over ℤ/2 this implements AND. -/
def mulTerms (x y z : I → R) : (I × I) ⊕ I → R :=
  Sum.elim (fun p => x p.1 * y p.2) (fun i => -z i)

omit [DecidableEq I] in
theorem sum_mulTerms_eq_zero_iff (x y z : I → R) :
    ∑ j, mulTerms x y z j = 0 ↔ (∑ i, x i) * (∑ i, y i) = ∑ i, z i := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [mulTerms, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, ← sub_eq_add_neg,
    sub_eq_zero, Finset.sum_mul_sum]

end Product

end CommunicationComplexity.ArthurMerlin.Parity
