import CommunicationComplexity.SBP.Weight.Program
import CommunicationComplexity.ArthurMerlin.Network

/-!
# Simultaneous private certificates for signed sums of products

Every equation uses the same source numbering and routing geometry,
with a separate random flow. Only the two endpoints of a route refer
to the equation. Interior checks are additions.
-/

namespace CommunicationComplexity.SBP.Weight
open Finset ArthurMerlin.Parity
open scoped Fin.NatCast
noncomputable section

abbrev Share (W : Type) (l : ℕ) := W × Fin l
abbrev Var (W J : Type) (l k n : ℕ) :=
  Share W l ⊕ J × Option Bool × Fin (k+1) × Fin n
abbrev Internal (J : Type) (k n : ℕ) := J × Bool × Fin k × Fin n
abbrev Key (J : Type) (k n : ℕ) := (J × Fin n) ⊕ Internal J k n

structure Term (M r : ℕ) (V : Type) where
  neg : Bool
  b : Arg M r V
  c : Arg M r V

variable {M r k n l : ℕ} {W J V U : Type}

def Term.eval (t : Term M r V) (u : Word M) (v : V → R r) :=
  let p := get u v t.b * get u v t.c
  if t.neg then -p else p

def extend : Arg M r V → Arg M r (V ⊕ U)
  | .inl a => .inl a
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr j) => .inr (.inr (.inl j))

theorem get_extend (u : Word M) (v : V ⊕ U → R r) (p : Arg M r V) :
    get u v (extend p) = get u (v ∘ Sum.inl) p := by
  rcases p with a | i | j <;> rfl

def Term.gate (t : Term M r V) (start finish : Arg M r (V ⊕ U)) : Gate M r (V ⊕ U) :=
  if t.neg then ⟨finish, start, extend t.b, extend t.c⟩
  else ⟨start, finish, extend t.b, extend t.c⟩

theorem Term.gate_valid (t : Term M r V) (start finish : Arg M r (V ⊕ U))
    (u : Word M) (v : V ⊕ U → R r) :
    (t.gate start finish).Valid u v ↔
    get u v start - get u v finish = t.eval u (v ∘ Sum.inl) := by
  unfold gate eval
  split <;> simp only [Gate.Valid, get_extend, sub_eq_iff_eq_add']
  constructor <;> intro h <;> rw [h] <;> abel

abbrev System (W J : Type) (M r l n : ℕ) :=
  J → Fin n → Term M r (Share W l)

variable [NeZero n] (P : System W J M r l n)

def node (j : J) (t : Option Bool) (i : Fin (k+1)) (x : Fin n) :
    Arg M r (Var W J l k n) := .inr (.inr (.inr (j,t,i,x)))

def network (k : ℕ) : Key J k n → Gate M r (Var W J l k n)
  | .inl (j,x) => (P j x).gate (node j none 0 x) (node j none (Fin.last k) x)
  | .inr (j,false,i,x) =>
      ⟨node j none i.castSucc x, node j (some false) i.castSucc x,
        node j (some true) i.castSucc x, .inl 1⟩
  | .inr (j,true,i,x) =>
      ⟨node j none i.succ x, node j (some false) i.castSucc x,
        node j (some true) i.castSucc (x - ↑(2^i.val : ℕ)), .inl 1⟩

theorem network_simple (k : ℕ) : Simple (network P k) := by
  rintro ⟨j,(_|_),i,x⟩ <;> rfl

def Balanced (u : Word M) (v : Share W l → R r) : Prop :=
  ∀ j, ∑ x, (P j x).eval u v = 0

theorem network_sound (u : Word M) (v : Var W J l k n → R r)
    (h : ∀ i, (network P k i).Valid u v) : Balanced P u (v ∘ Sum.inl) := by
  intro j
  let a (t : Option Bool) (i : Fin (k+1)) (x : Fin n) := v (.inr (j,t,i,x))
  have he (x : Fin n) : (P j x).eval u (v ∘ Sum.inl) =
      a none 0 x - a none (Fin.last k) x :=
    ((Term.gate_valid _ _ _ _ _).mp (h (.inl (j, x)))).symm
  have hs (i : Fin k) (x : Fin n) :
      a none i.castSucc x = a (some false) i.castSucc x + a (some true) i.castSucc x := by
    simpa only [network, Gate.Valid, node, get, mul_one, a] using h (.inr (j,false,i,x))
  have hj (i : Fin k) (x : Fin n) : a none i.succ x = a (some false) i.castSucc x +
      a (some true) i.castSucc (x - ↑(2^i.val : ℕ)) := by
    simpa only [network, Gate.Valid, node, get, mul_one, a] using h (.inr (j,true,i,x))
  have hc (i : Fin (k+1)) : ∑ x, a none i x = ∑ x, a none 0 x := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      simp only [hj, hs, sum_add_distrib]
      exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.subRight (↑(2^i.val : ℕ) : Fin n))
        (a (some true) i.castSucc))
  simp only [he, sum_sub_distrib, hc (Fin.last k), sub_self]

abbrev RandomFlows (J : Type) (n r : ℕ) := J → Tape (Fin n) (R r)

def routed (t : Tape (Fin n) (R r)) : Option Bool → ℕ → Fin n → R r
  | none => mass t
  | some false => stay t
  | some true => move t

def fill (k : ℕ) (u : Word M) (v : Share W l → R r) (t : RandomFlows J n r) :
    Var W J l k n → R r
  | .inl w => v w
  | .inr (j,s,i,x) =>
      routed (flow 0 (fun y => (P j y).eval u v) (t j)) s i.val x

theorem network_complete (hk : n ≤ 2^k) (u : Word M) (v : Share W l → R r)
    (t : RandomFlows J n r) (h : Balanced P u v) :
    ∀ i, (network P k i).Valid u (fill P k u v t) := by
  intro q
  rcases q with ⟨j,x⟩ | ⟨j,s,i,x⟩
  · let f := fun y => (P j y).eval u v
    let w := flow 0 f (t j)
    rw [network, Term.gate_valid]
    change mass w 0 x - mass w k x = f x
    rw [ends_mass w hk, show ArthurMerlin.Parity.div w = f from div_flow 0 (h j) _]
  · let w := flow 0 (fun y => (P j y).eval u v) (t j)
    cases s
    · simp only [network, Gate.Valid, node, get, mul_one]
      exact split_mass w i.val x
    · simp only [network, Gate.Valid, node, get, mul_one]
      exact join_mass w i.val x

end
end CommunicationComplexity.SBP.Weight
