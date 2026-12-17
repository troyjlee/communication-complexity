import CommunicationComplexity.SBP.Weight.Routes
import CommunicationComplexity.SBP.LocalChecks
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Parity

/-!
# Binary words and locally checked modular addition

An r-bit word denotes a residue modulo 2^r. The final carry of
an addition is deliberately unconstrained by the output word.
-/

namespace CommunicationComplexity.SBP.Weight
open Finset
noncomputable section

abbrev R (r : ℕ) := ZMod (2^r)
abbrev Word (r : ℕ) := Fin r → Bool
variable {r : ℕ}

def number (x : Word r) := ∑ i, 2^i.val * (x i).toNat

theorem number_lt (x : Word r) : number x < 2^r := by
  induction r with
  | zero => simp [number]
  | succ r ih =>
    have h := ih (x ∘ Fin.castSucc)
    unfold number at h ⊢
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_last] at h ⊢
    have hu := Nat.mul_le_mul_left (2^r) (x (Fin.last r)).toNat_le
    omega

def digits (r n : ℕ) : Word r := fun i => n.testBit i.val

theorem number_digits (r n : ℕ) : number (digits r n) = n % 2^r := by
  induction r with
  | zero => simp [number, Nat.mod_one]
  | succ r ih =>
    unfold number at ih ⊢
    rw [Fin.sum_univ_castSucc, mod_step]
    simp only [digits, Fin.val_castSucc, Fin.val_last] at ih ⊢
    rw [ih, Nat.testBit_eq_decide_div_mod_eq]
    split <;> simp_all

def value (x : Word r) : R r := ↑(number x)

def bits (x : R r) := digits r x.val

theorem value_bits (x : R r) : value (bits x) = x := by
  rw [value, bits, number_digits, Nat.mod_eq_of_lt x.val_lt, ZMod.natCast_zmod_val]

theorem value_injective : Function.Injective (value (r := r)) := by
  refine ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun x => ⟨bits x, value_bits x⟩, ?_⟩).1
  simp [R, Word, ZMod.card]

theorem bits_value (x : Word r) : bits (value x) = x := value_injective (value_bits _)

theorem value_sum (x : Word r) :
    value x = ∑ i, (2 : R r)^i.val * (x i).toNat := by simp [value, number]

theorem pow_zero (r : ℕ) : (2 : R r)^r = 0 := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^r)

theorem idempotent {x : R r} (hx : x*x = x) : x = 0 ∨ x = 1 := by
  by_cases ho : Odd x.val
  · have hu : IsUnit x := by
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_iff_coprime x.val (2^r)).mpr ((Nat.coprime_two_right.mpr ho).pow_right r)
    exact .inr (hu.mul_left_cancel (hx.trans (mul_one x).symm))
  have heven : ∃ y : R r, x = 2 * y := by
    refine ⟨↑(x.val/2), ?_⟩
    have hz : x.val = 2 * (x.val/2) := by rw [Nat.odd_iff] at ho; omega
    exact (ZMod.natCast_zmod_val x).symm.trans (by conv => lhs; rw [hz, Nat.cast_mul, Nat.cast_ofNat])
  obtain ⟨y, hy⟩ := heven
  left
  have hp (i : ℕ) : x^(i+1) = x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ih, hx]
  calc
    _ = x^(r+1) := (hp r).symm
    _ = 0 := by rw [hy, pow_succ, mul_pow, pow_zero, zero_mul, zero_mul]

theorem telescope {G : Type} [AddCommGroup G] (z : Fin (r+1) → G) :
    (∑ i : Fin r, (z i.succ - z i.castSucc)) = z (Fin.last r) - z 0 := by
  have he := (Fin.sum_univ_succ z).symm.trans (Fin.sum_univ_castSucc z)
  rw [sum_sub_distrib]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, he, add_comm])

def Cell (x y c z d : Bool) : Prop :=
  z.toNat + 2 * d.toNat = x.toNat + y.toNat + c.toNat

def AddOK (x y z : Word r) (c : Word (r+1)) : Prop :=
  c 0 = false ∧ ∀ i, Cell (x i) (y i) (c i.castSucc) (z i) (c i.succ)

theorem AddOK.sound {x y z : Word r} {c : Word (r+1)} (h : AddOK x y z c) :
    value z = value x + value y := by
  let w (i : Fin (r+1)) : R r := 2^i.val * (c i).toNat
  have he (i : Fin r) :
      w i.succ - w i.castSucc = 2^i.val * (x i).toNat + 2^i.val * (y i).toNat -
        2^i.val * (z i).toNat := by
    have hi := congrArg (Nat.cast : ℕ → R r) (h.2 i : (z i).toNat + 2 * (c i.succ).toNat =
      (x i).toNat + (y i).toNat + (c i.castSucc).toNat)
    push_cast at hi
    unfold w
    rw [Fin.val_succ, Fin.val_castSucc, pow_succ]
    linear_combination (2^i.val : R r) * hi
  have ht := telescope w
  simp only [he, sum_sub_distrib, sum_add_distrib, ← value_sum] at ht
  have ha : w 0 = 0 := by simp [w, h.1]
  have hb : w (Fin.last r) = 0 := by simp [w, pow_zero]
  rw [ha, hb, sub_zero] at ht
  exact (sub_eq_zero.mp ht).symm

def digitSum (x y c : Bool) := x.toNat + y.toNat + c.toNat

def carry (x y : Word r) : Word (r+1) :=
  Fin.induction (motive := fun _ => Bool) false
    (fun i c => decide (2 ≤ digitSum (x i) (y i) c))

theorem add_ok (x y : Word r) : AddOK x y (bits (value x + value y)) (carry x y) := by
  let z (i : Fin r) := decide (digitSum (x i) (y i) (carry x y i.castSucc) % 2 = 1)
  have h : AddOK x y z (carry x y) := by
    refine ⟨rfl, fun i => ?_⟩
    have ha (a b c : Bool) : Cell a b c (decide (digitSum a b c % 2 = 1))
        (decide (2 ≤ digitSum a b c)) := by
      unfold Cell
      cases a <;> cases b <;> cases c <;> decide
    unfold carry
    rw [Fin.induction_succ]
    exact ha _ _ _
  rw [← h.sound, bits_value]
  exact h

end
end CommunicationComplexity.SBP.Weight
