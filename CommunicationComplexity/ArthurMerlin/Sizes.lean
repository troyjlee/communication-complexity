import CommunicationComplexity.ArthurMerlin.Construction

/-!
# Polynomial size bounds for the four-bit construction

For an integer scale `b` use log inverse discrepancy `b^6`, `b^7` rows, and
quadratically many columns in the discrepancy exponent. The graph construction
uses at most a constant times `b^57` bits. Width a constant times `b^51`
therefore suffices for the index lifting theorem.
-/

namespace CommunicationComplexity.ArthurMerlin.Rows.Certificate.Sizes

def rows (b : ℕ) := b ^ 7
def cols (b : ℕ) := 2 ^ 15 * b ^ 12
def shares (b : ℕ) := 16 * b ^ 6
def space (b : ℕ) := 2 ^ 58 * b ^ 57
def width (b : ℕ) := 2 ^ 62 * b ^ 51
def side (b : ℕ) := 2 ^ 120 * b ^ 108

variable {b : ℕ}

private theorem counts (hb : 0 < b) :
    wireCount (rows b) (cols b) ≤ 2 ^ 16 * b ^ 21 ∧
    equationCount (rows b) (cols b) ≤ 2 ^ 16 * b ^ 21 ∧
    vertexCount (rows b) (cols b) (shares b) ≤ 2 ^ 20 * b ^ 18 := by
  have h (i j : ℕ) (hij : i ≤ j) : b ^ i ≤ b ^ j := Nat.pow_le_pow_right hb hij
  have h1 (i : ℕ) : 1 ≤ b ^ i := Nat.one_le_pow _ _ hb
  have hd := Nat.div_le_self (b ^ 7) 4
  unfold wireCount rows cols equationCount vertexCount shares
  refine ⟨?_, ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_left (b ^ 7) hd
    linarith only [hmul, h 19 21 (by decide), h 14 21 (by decide), h1 21]
  · have hmul := Nat.mul_le_mul_left (b ^ 7) (Nat.mul_le_mul_left (b ^ 7) hd)
    linarith only [hmul, h 19 21 (by decide), h 7 21 (by decide), h1 21]
  · have hmul := Nat.mul_le_mul_right (16 * b ^ 6) hd
    linarith only [hmul, h 6 18 (by decide), h 13 18 (by decide), h 12 18 (by decide), h1 18]

theorem bits_le (hb : 0 < b) :
    bits (rows b) (cols b) (shares b) ≤ space b := by
  obtain ⟨hw, he, hv⟩ := counts hb
  unfold bits
  dsimp only
  calc
    _ ≤ rows b * cols b + (2 ^ 16 * b ^ 21 * shares b +
        2 ^ 16 * b ^ 21 * (2 ^ 20 * b ^ 18 * (2 ^ 20 * b ^ 18 + (2 ^ 20 * b ^ 18 + 1)))) := by
      gcongr
    _ ≤ _ := by
      unfold rows cols shares space
      linarith only [Nat.pow_le_pow_right hb (by decide : 19 ≤ 57),
        Nat.pow_le_pow_right hb (by decide : 27 ≤ 57),
        Nat.pow_le_pow_right hb (by decide : 39 ≤ 57), Nat.one_le_pow 57 b hb]

theorem checks_le (hb : 0 < b) :
    checks (rows b) (cols b) (shares b) ≤ space b := by
  obtain ⟨_, he, hv⟩ := counts hb
  unfold checks
  dsimp only
  calc
    _ ≤ 2 ^ 16 * b ^ 21 * (2 ^ 20 * b ^ 18 * (2 ^ 20 * b ^ 18 + 1 + 1)) := by gcongr
    _ ≤ _ := by
      unfold space
      linarith only [Nat.pow_le_pow_right hb (by decide : 39 ≤ 57), Nat.one_le_pow 57 b hb]

theorem width_suffices (hb : 0 < b) :
    12 * bits (rows b) (cols b) (shares b) ≤ (b ^ 6 + 2) * width b := by
  refine (Nat.mul_le_mul_left _ (bits_le hb)).trans ?_
  unfold space width
  linarith only [Nat.one_le_pow 57 b hb, Nat.one_le_pow 51 b hb]

theorem space_mul_width (b : ℕ) : space b * width b = side b := by
  unfold space width side
  ring

theorem cols_suffice (hb : 0 < b) :
    512 * (2 * (b ^ 6 + 2)) ^ 2 ≤ cols b := by
  calc
    _ ≤ 512 * (6 * b ^ 6) ^ 2 := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      linarith only [Nat.one_le_pow 6 b hb]
    _ = 18432 * b ^ 12 := by ring
    _ ≤ _ := by unfold cols; exact Nat.mul_le_mul_right _ (by norm_num)

theorem shares_suffice (hb : 0 < b) : 2 * (2 * (b ^ 6 + 2)) < shares b := by
  unfold shares
  linarith only [Nat.one_le_pow 6 b hb]

/-- Even the padded four-query rectangle budget is at most cubic in the side. -/
theorem rectangles_le (hb : 0 < b) :
    checks (rows b) (cols b) (shares b) * width b ^ 4 + cols b * width b ≤ side b ^ 3 := by
  calc
    _ ≤ space b * width b ^ 4 + cols b * width b :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (checks_le hb)) _
    _ ≤ _ := by
      unfold space width cols side
      linarith only [Nat.pow_le_pow_right hb (by decide : 261 ≤ 324),
        Nat.pow_le_pow_right hb (by decide : 63 ≤ 324), Nat.one_le_pow 324 b hb]

end CommunicationComplexity.ArthurMerlin.Rows.Certificate.Sizes
