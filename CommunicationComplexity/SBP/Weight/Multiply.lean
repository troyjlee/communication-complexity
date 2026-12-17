import CommunicationComplexity.SBP.Weight.Word

/-!
# A constant-query test for y = x + b c

The first register accumulates the answer. The second doubles at each
step. Both updates are ripple additions with one check per bit.
-/

namespace CommunicationComplexity.SBP.Weight
open Finset
noncomputable section
variable {r : ℕ}

abbrev Aux (r : ℕ) := Bool × Bool × Fin (r+1) × Fin (r+1)
abbrev Trace (r : ℕ) := Aux r → Bool

def reg (a : Trace r) (s : Bool) (i : Fin (r+1)) : Word r :=
  fun j => a (false,s,i,j.castSucc)

def addend (s b : Bool) (v : Word r) : Word r :=
  fun j => (s || b) && v j

def Works (y x b c : Word r) (a : Trace r) : Prop :=
  reg a false 0 = x ∧ reg a true 0 = c ∧ reg a false (Fin.last r) = y ∧
  ∀ (s : Bool) (i : Fin r), AddOK (reg a s i.castSucc)
    (addend s (b i) (reg a true i.castSucc)) (reg a s i.succ)
    (fun j => a (true,s,i.castSucc,j))

private theorem addend_value (s b : Bool) (v : Word r) :
    value (addend s b v) = if s || b then value v else 0 := by
  cases s <;> cases b <;> simp [addend, value, number]

theorem Works.sound {y x b c : Word r} {a : Trace r} (h : Works y x b c a) :
    value y = value x + value b * value c := by
  obtain ⟨hx, hc, hy, ha⟩ := h
  have hd (i : Fin (r+1)) : value (reg a true i) = 2^i.val * value c := by
    induction i using Fin.induction with
    | zero => simp [hc]
    | succ i ih =>
      rw [(ha true i).sound, addend_value, Bool.true_or, ite_eq_left (rfl : true = true),
        ih, Fin.val_succ, Fin.val_castSucc, pow_succ]
      ring
  have hs (i : Fin r) :
      value (reg a false i.succ) - value (reg a false i.castSucc) =
        (2^i.val * (b i).toNat : R r) * value c := by
    rw [(ha false i).sound, add_sub_cancel_left, addend_value, hd]
    cases b i <;> simp
  have he := telescope (fun i => value (reg a false i))
  simp only [hs, ← Finset.sum_mul, ← value_sum, hy, hx] at he
  exact (sub_eq_iff_eq_add'.mp he.symm)

/-- Honest registers depend just on three input words of the instruction. -/
def registers (x b c : Word r) (s : Bool) (i : Fin (r+1)) : Word r :=
  if s then bits (2^i.val * value c) else
    Fin.induction (motive := fun _ => Word r) x
      (fun j v => bits (value v + value (addend false (b j) (bits (2^j.val * value c))))) i

def trace (x b c : Word r) : Trace r := fun (k,s,i,j) =>
  if k then
    if hi : i.val < r then carry (registers x b c s i)
      (addend s (b ⟨i, hi⟩) (registers x b c true i)) j else false
  else if hj : j.val < r then registers x b c s i ⟨j,hj⟩ else false

theorem reg_trace (x b c : Word r) (s : Bool) (i : Fin (r+1)) :
    reg (trace x b c) s i = registers x b c s i := by
  funext j
  simp [reg, trace]

theorem works_trace (x b c : Word r) {y : Word r} (hy : value y = value x + value b * value c) :
    Works y x b c (trace x b c) := by
  let a := trace x b c
  have h : Works (reg a false (Fin.last r)) x b c a := by
    refine ⟨by unfold a; rw [reg_trace]; rfl, ?_, rfl, fun s i => ?_⟩
    · simp [a, reg_trace, registers, bits_value]
    have he : (fun j => a (true,s,i.castSucc,j)) =
        carry (registers x b c s i.castSucc)
          (addend s (b i) (registers x b c true i.castSucc)) := by
      funext j
      simp [a, trace]
    rw [he]
    simp only [a, reg_trace]
    cases s
    · simp only [registers, Bool.false_eq_true, ite_false, Fin.induction_succ, ite_true,
        Fin.val_castSucc]
      exact add_ok _ _
    · have hi : registers x b c true i.succ =
          bits (value (registers x b c true i.castSucc) +
            value (addend true (b i) (registers x b c true i.castSucc))) := by
        simp only [addend_value, Bool.true_or, ite_true, registers, value_bits, Fin.val_succ,
          Fin.val_castSucc, pow_succ]
        congr 1
        ring
      rw [hi]
      exact add_ok _ _
  exact (value_injective (h.sound.trans hy.symm)) ▸ h

end
end CommunicationComplexity.SBP.Weight
