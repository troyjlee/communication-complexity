import CommunicationComplexity.SBP.Weight.System

/-!
# A short arithmetic description of the counting promise

Let l = 2^m. Write the weight as l f + e + L + H, with two bits f,e,
an (m-1)-bit number L and a 2m-bit number H. Require each bit of H
to vanish when f is zero. All arithmetic fits in 2m+3 bits.
-/

namespace CommunicationComplexity.SBP.Weight
open Finset Counting
noncomputable section

abbrev Wire (m : ℕ) := Unit ⊕ Unit ⊕ Fin (m-1) ⊕ Fin (2*m)
abbrev Eqn (m : ℕ) := Wire m ⊕ Fin (2*m)
def width (m : ℕ) := 2*m + 3

variable {m : ℕ}

def flag : Wire m := .inl ()
def extra : Wire m := .inr (.inl ())
def low (i : Fin (m-1)) : Wire m := .inr (.inr (.inl i))
def high (i : Fin (2*m)) : Wire m := .inr (.inr (.inr i))

def spec (m : ℕ) : Spec (Wire m) (Eqn m) (width m) where
  coeff := Sum.elim (fun _ => 2^m)
    (Sum.elim (fun _ => 1) (Sum.elim (fun i => 2^i.val) (fun i => 2^i.val)))
  left := Sum.elim id (fun _ => flag)
  right := Sum.elim id high

def amount (b : Wire m → Bool) : ℕ :=
  2^m * (b flag).toNat + ((b extra).toNat + (number (b ∘ low) + number (b ∘ high)))

def castBits (b : Wire m → Bool) (w : Wire m) : R (width m) := ↑(b w).toNat

theorem amount_eq (b : Wire m → Bool) :
    ∑ w, (spec m).coeff w * castBits b w = (amount b : R (width m)) := by
  simp [amount, castBits, number, spec, flag, extra, low, high, Fintype.sum_sum_type]

theorem half (hm : 1 ≤ m) : 2^m = 2^(m-1)*2 := by
  conv => lhs; rw [← Nat.sub_add_cancel hm, pow_succ]

theorem square (m : ℕ) : (2^m)^2 = 2^(2*m) := by rw [← pow_mul, mul_comm m]

theorem amount_lt (b : Wire m → Bool) : amount b < 2^(width m) := by
  have h₀ := Nat.mul_le_mul_left (2^m) (b flag).toNat_le
  have h₁ := (b extra).toNat_le
  have h₂ := number_lt (b ∘ low)
  have h₃ := number_lt (b ∘ high)
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show m-1 ≤ m by omega)
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 2*m by omega)
  unfold amount width
  rw [pow_add]
  omega

private theorem weight_le (u : Word ((2^m)^2)) : weight u ≤ 2^(2*m) := by
  simpa only [weight, card_univ, Fintype.card_fin, square] using
    card_filter_le (s := univ) (fun i => u i = true)

private theorem accepts_bits (u : Word ((2^m)^2)) (b : Wire m → Bool) :
    (spec m).Accepts (2^m) u (castBits b) ↔
      weight u = amount b ∧ (b flag = false → ∀ i, b (high i) = false) := by
  have hw : weight u < 2^(width m) := (weight_le u).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by unfold width; omega))
  rw [Spec.Accepts, amount_eq]
  constructor
  · rintro ⟨he,hm⟩
    have ha := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hw, ZMod.val_natCast_of_lt (amount_lt b)] at ha
    refine ⟨ha, fun hf i => ?_⟩
    have h : castBits b flag * castBits b (high i) = castBits b (high i) := hm (.inr i)
    have hp : 1 < 2^(width m) := one_lt_pow₀ (by decide) (by unfold width; omega)
    have hn : (0 : R (width m)) ≠ 1 := by
      intro hh
      have hx : ((0 : ℕ) : R (width m)) = ↑(1 : ℕ) := by simpa using hh
      have hy := congrArg ZMod.val hx
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hp] at hy
      omega
    cases hi : b (high i)
    · rfl
    · simp [castBits, hf, hi, hn] at h
  · rintro ⟨he,h⟩
    refine ⟨congrArg Nat.cast he, ?_⟩
    rintro (w | i)
    · change castBits b w * castBits b w = castBits b w
      cases hw' : b w <;> simp [castBits, hw']
    · change castBits b flag * castBits b (high i) = castBits b (high i)
      cases hf : b flag
      · simp [castBits, hf, h hf]
      · simp [castBits, hf]

theorem sound (hm : 1 ≤ m) (u : Word ((2^m)^2)) (x : Wire m → R (width m))
    (h : (spec m).Accepts (2^m) u x) : u ∈ (problem (2^m)).domain := by
  have hd (w : Wire m) : ∃ b : Bool, x w = ↑b.toNat := by
    have hh : x w * x w = x w := h.2 (.inl w)
    rcases idempotent hh with he | he
    · exact ⟨false, by simpa using he⟩
    · exact ⟨true, by simpa using he⟩
  choose b hb using hd
  have hx : x = castBits b := funext hb
  rw [hx] at h
  obtain ⟨he,hf⟩ := (accepts_bits u b).mp h
  unfold amount at he
  cases hv : b flag
  · have hz : number (b ∘ high) = 0 := by simp [number, hf hv]
    right
    simp only [hv, Bool.toNat_false, mul_zero, hz] at he
    have hi := number_lt (b ∘ low)
    have hu := (b extra).toNat_le
    have := half hm
    omega
  · left
    simp only [hv, Bool.toNat_true, mul_one] at he
    omega

theorem complete (hm : 1 ≤ m) (u : Word ((2^m)^2)) (hu : u ∈ (problem (2^m)).domain) :
    ∃ x, (spec m).Accepts (2^m) u x := by
  rcases hu with hy | hn
  · let b : Wire m → Bool := Sum.elim (fun _ => true)
      (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (digits (2*m) (weight u - 2^m))))
    refine ⟨castBits b, (accepts_bits u b).mpr ⟨?_, by simp [b, flag]⟩⟩
    have hl : number (b ∘ low) = 0 := by simp [number, b, low]
    have hh : number (b ∘ high) = weight u - 2^m := by
      change number (digits _ _) = _
      rw [number_digits, Nat.mod_eq_of_lt (by
        have := weight_le u
        have : 0 < 2^m := by positivity
        omega)]
    rw [amount, hl, hh, show b flag = true from rfl, show b extra = false from rfl]
    simp only [Bool.toNat_true, Bool.toNat_false, mul_one]
    omega
  · let b : Wire m → Bool := Sum.elim (fun _ => false)
      (Sum.elim (fun _ => decide (0 < weight u))
        (Sum.elim (digits (m-1) (weight u - 1)) (fun _ => false)))
    refine ⟨castBits b, (accepts_bits u b).mpr ⟨?_, fun _ _ => rfl⟩⟩
    have hh : number (b ∘ high) = 0 := by simp [number, b, high]
    have hl : number (b ∘ low) = weight u - 1 := by
      change number (digits _ _) = _
      rw [number_digits, Nat.mod_eq_of_lt (by
        have := half hm
        have : 0 < 2^(m-1) := by positivity
        omega)]
    rw [amount, hl, hh, show b flag = false from rfl,
      show b extra = decide (0 < weight u) from rfl]
    by_cases h : 0 < weight u
    · simp only [decide_eq_true h, Bool.toNat_true, Bool.toNat_false, mul_zero]
      omega
    · simp [Nat.eq_zero_of_le_zero (le_of_not_gt h)]

theorem domain_iff (hm : 1 ≤ m) (u : Word ((2^m)^2)) :
    u ∈ (problem (2^m)).domain ↔ ∃ x, (spec m).Accepts (2^m) u x :=
  ⟨complete hm u, fun ⟨x,h⟩ => sound hm u x h⟩

end
end CommunicationComplexity.SBP.Weight
