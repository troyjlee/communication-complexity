import CommunicationComplexity.SBP.Weight.Tests
import CommunicationComplexity.SBP.Privacy

/-!
# Compiling systems of modular equations into locally testable words

An operand is a constant, a raw bit, or an auxiliary residue. Honest
instruction traces are functions of the operands alone.
-/

namespace CommunicationComplexity.SBP.Weight
open Finset
noncomputable section

variable {M r : ℕ} {V J K : Type}

abbrev Arg (M r : ℕ) (V : Type) := R r ⊕ Fin M ⊕ V
abbrev Loc (M r : ℕ) (V J K : Type) := Fin M ⊕ (V × Fin r) ⊕ (J × Aux r) ⊕ (K × Fin (r+1))

structure Gate (M r : ℕ) (V : Type) where
  y : Arg M r V
  x : Arg M r V
  b : Arg M r V
  c : Arg M r V

def get (u : Word M) (v : V → R r) : Arg M r V → R r
  | .inl k => k
  | .inr (.inl i) => ↑(u i).toNat
  | .inr (.inr j) => v j

def Gate.Valid (g : Gate M r V) (u : Word M) (v : V → R r) : Prop :=
  get u v g.y = get u v g.x + get u v g.b * get u v g.c

def Gate.extra (g : Gate M r V) (u : Word M) (v : V → R r) :=
  trace (bits (get u v g.x)) (bits (get u v g.b)) (bits (get u v g.c))

def write (P : J ⊕ K → Gate M r V) (u : Word M) (v : V → R r) : Bits (Loc M r V J K)
  | .inl i => u i
  | .inr (.inl (j,i)) => bits (v j) i
  | .inr (.inr (.inl (j,t))) => (P (.inl j)).extra u v t
  | .inr (.inr (.inr (j,t))) =>
      carry (bits (get u v (P (.inr j)).x)) (bits (get u v (P (.inr j)).b)) t

def input (z : Bits (Loc M r V J K)) : Word M := fun i => z (.inl i)
def assignment (z : Bits (Loc M r V J K)) : V → R r :=
  fun j => value fun i => z (.inr (.inl (j,i)))
def record (z : Bits (Loc M r V J K)) (j : J) : Trace r :=
  fun t => z (.inr (.inr (.inl (j,t))))

def load (z : Bits (Loc M r V J K)) (p : Arg M r V) : Word r :=
  bits (get (input z) (assignment z) p)

abbrev Checks (J K : Type) (r : ℕ) := (J × Test r) ⊕ (K × Option (Fin r))

def Simple (P : J ⊕ K → Gate M r V) := ∀ j, (P (.inr j)).c = .inl 1

def cin (z : Bits (Loc M r V J K)) (j : K) : Word (r+1) :=
  fun i => z (.inr (.inr (.inr (j,i))))

def test (P : J ⊕ K → Gate M r V) (z : Bits (Loc M r V J K)) : Checks J K r → Prop
  | .inl (j,t) =>
      let g := P (.inl j)
      passes (load z g.y) (load z g.x) (load z g.b) (load z g.c) (record z j) t
  | .inr (j,none) => cin z j 0 = false
  | .inr (j,some i) =>
      let g := P (.inr j)
      Cell (load z g.x i) (load z g.b i) (cin z j i.castSucc) (load z g.y i) (cin z j i.succ)

theorem write_passes (P : J ⊕ K → Gate M r V) (hp : Simple P) (u : Word M) (v : V → R r)
    (hv : ∀ j, (P j).Valid u v) (q : Checks J K r) : test P (write P u v) q := by
  have he : assignment (write P u v) = v := funext fun j => value_bits (v j)
  have hu : input (write P u v) = u := rfl
  rcases q with ⟨j,t⟩ | ⟨j,_ | i⟩
  · simp only [test, load, he, hu]
    apply (passes_iff _ _ _ _ _).mpr _ t
    apply works_trace
    simp only [value_bits]
    exact hv _
  · rfl
  · have h := hv (.inr j)
    rw [Gate.Valid, hp, get, mul_one] at h
    simp only [test, load, he, hu, h]
    have ht := (add_ok (bits (get u v (P (.inr j)).x)) (bits (get u v (P (.inr j)).b))).2 i
    simp only [value_bits] at ht
    exact ht

theorem test_sound (P : J ⊕ K → Gate M r V) (hp : Simple P) (z : Bits (Loc M r V J K))
    (h : ∀ q, test P z q) (p : J ⊕ K) : (P p).Valid (input z) (assignment z) := by
  rcases p with j | j
  · let g := P (.inl j)
    have hv : Works (load z g.y) (load z g.x) (load z g.b) (load z g.c)
        (record z j) := (passes_iff _ _ _ _ _).mp fun t => h (.inl (j,t))
    simpa only [load, value_bits, Gate.Valid, g] using hv.sound
  · let g := P (.inr j)
    have hv : AddOK (load z g.x) (load z g.b) (load z g.y) (cin z j) :=
      ⟨h (.inr (j,none)), fun i => h (.inr (j,some i))⟩
    rw [Gate.Valid, hp, get, mul_one]
    simpa only [load, value_bits, g] using hv.sound

theorem load_reads (p : Arg M r V) (i : Fin r) :
    Reads (fun z : Bits (Loc M r V J K) => load z p i) 1 := by
  rcases p with k | j | v
  · exact read_const (bits k i)
  · exact (read_one (I := Loc M r V J K) (.inl j)).map
      (fun b => bits (r := r) (↑b.toNat) i)
  · simp only [load, get, assignment, bits_value]
    exact read_one _

theorem test_reads (P : J ⊕ K → Gate M r V) (q : Checks J K r) :
    Reads (fun z => test P z q) 6 := by
  rcases q with ⟨j,t⟩ | ⟨j,_ | i⟩
  · let g := P (.inl j)
    exact local_test (I := Loc M r V J K) (y := fun z => load z g.y)
      (x := fun z => load z g.x) (b := fun z => load z g.b)
      (c := fun z => load z g.c) (a := fun z => record z j)
      (load_reads _) (load_reads _) (load_reads _) (load_reads _)
      (fun t => read_one (I := Loc M r V J K) (.inr (.inr (.inl (j,t))))) t
  · exact ((read_one (I := Loc M r V J K) (.inr (.inr (.inr (j,0))))).map
      (· = false)).mono (by decide)
  · let g := P (.inr j)
    have h (p) := load_reads (J := J) (K := K) (M := M) (r := r) (V := V) p i
    have hc (k) : Reads (fun z : Bits (Loc M r V J K) => cin z j k) 1 := read_one _
    exact (((((h g.x).join (h g.b) Cell).join (hc i.castSucc) (fun f v => f v)).join
      (h g.y) (fun f v => f v)).join (hc i.succ) (fun f v => f v)).mono (by decide)

/-- The raw bits and residues on which a set of transcript bits depends. -/
def deps (P : J ⊕ K → Gate M r V) : Loc M r V J K → List (Arg M r V)
  | .inl i => [.inr (.inl i)]
  | .inr (.inl (j,_)) => [.inr (.inr j)]
  | .inr (.inr (.inl (j,_))) => [(P (.inl j)).x, (P (.inl j)).b, (P (.inl j)).c]
  | .inr (.inr (.inr (j,_))) => [(P (.inr j)).x, (P (.inr j)).b]

theorem deps_length (P : J ⊕ K → Gate M r V) (i : Loc M r V J K) : (deps P i).length ≤ 3 := by
  rcases i with i | ⟨j,k⟩ | ⟨j,t⟩ | ⟨j,t⟩ <;> simp [deps]

theorem write_eq (P : J ⊕ K → Gate M r V) (hr : 0 < r) {u u' : Word M} {v v' : V → R r}
    (i : Loc M r V J K) (h : ∀ p ∈ deps P i, get u v p = get u' v' p) :
    write P u v i = write P u' v' i := by
  rcases i with i | ⟨j,k⟩ | ⟨j,t⟩ | ⟨j,t⟩
  · have he : ((u i).toNat : R r) = ↑(u' i).toNat := h _ (List.mem_cons_self ..)
    have hu (b : Bool) : b.toNat < 2^r :=
      b.toNat_le.trans_lt (one_lt_pow₀ (by decide) hr.ne')
    have hx := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (hu _), ZMod.val_natCast_of_lt (hu _)] at hx
    change u i = u' i
    revert hx
    cases u i <;> cases u' i <;> decide
  · have he : v j = v' j := h _ (List.mem_cons_self ..)
    simp only [write, he]
  · simp only [write, Gate.extra]
    rw [h (P (.inl j)).x (by simp [deps]), h (P (.inl j)).b (by simp [deps]),
      h (P (.inl j)).c (by simp [deps])]
  · simp only [write]
    rw [h (P (.inr j)).x (by simp [deps]), h (P (.inr j)).b (by simp [deps])]

end
end CommunicationComplexity.SBP.Weight
