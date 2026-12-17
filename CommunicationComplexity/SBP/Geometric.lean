import CommunicationComplexity.SBP.Slices
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp

/-!
# Three uniform slices for approximate counting

For strings of length `ℓ²`, use weights `ℓ`, `⌊ℓ/2⌋`, and `4ℓ`.
On extending an assignment by a one, the geometric mean of the
two extreme extension counts dominates the middle count. For a zero
we lose at most a factor `1 - 5/ℓ` on the middle side. After up to
`⌊ℓ/32⌋` steps the retained factor still exceeds `5/6`.
-/

namespace CommunicationComplexity.SBP.Counting
noncomputable section

variable {ℓ : ℕ}

theorem fits (hℓ : 8 ≤ ℓ) : 4 * ℓ ≤ ℓ ^ 2 := by nlinarith

def middle (hℓ : 8 ≤ ℓ) := slice (show ℓ ≤ ℓ ^ 2 by have := fits hℓ; omega)
def low (hℓ : 8 ≤ ℓ) := slice (show ℓ / 2 ≤ ℓ ^ 2 by have := fits hℓ; omega)
def high (hℓ : 8 ≤ ℓ) := slice (fits hℓ)

private def ρ (ℓ : ℕ) : ℝ := 1 - 5 / (ℓ : ℝ)

private theorem scale (hℓ : 8 ≤ ℓ) : 0 ≤ ρ ℓ ∧ ρ ℓ ≤ 1 := by
  have h : (8 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hp : (0 : ℝ) < ℓ := by linarith
  have hq : 5 / (ℓ : ℝ) ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  unfold ρ
  exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 5 / ℓ by positivity]⟩

private theorem scale_pow (hℓ : 8 ≤ ℓ) {s : ℕ} (hs : s ≤ ℓ / 32) :
    5 / 6 ≤ ρ ℓ ^ s := by
  have hp : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have h : 32 * (s : ℝ) ≤ ℓ := by exact_mod_cast (show 32 * s ≤ ℓ by omega)
  have h₀ := (scale hℓ).1
  unfold ρ at *
  rw [sub_eq_add_neg]
  apply le_trans _ (one_add_mul_le_pow (by linarith : -(2 : ℝ) ≤ -(5 / ℓ)) s)
  field_simp
  linarith

/-- Compare the numbers of available positions of the prescribed bit.
The bounds deliberately discard all information about the previous bits
except how many coordinates have been fixed. -/
private theorem counts (hℓ : 8 ≤ ℓ) {s : ℕ} (hs : s ≤ ℓ / 32) (b : Bool) :
    0 ≤ count (ℓ ^ 2) (ℓ / 2) b - s ∧ 0 ≤ count (ℓ ^ 2) (4 * ℓ) b - s ∧
      (ρ ℓ * count (ℓ ^ 2) ℓ b) ^ 2 ≤
        (count (ℓ ^ 2) (ℓ / 2) b - s) * (count (ℓ ^ 2) (4 * ℓ) b - s) := by
  have ht : (8 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hp : (0 : ℝ) < ℓ := by linarith
  have hu : ((ℓ / 2 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast (show ℓ / 2 ≤ ℓ by omega)
  have hlo : (ℓ : ℝ) / 3 ≤ ((ℓ / 2 : ℕ) : ℝ) - s := by
    have hh : (ℓ : ℝ) + 3 * s ≤ 3 * ((ℓ / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show ℓ + 3 * s ≤ 3 * (ℓ / 2) by omega)
    linarith
  have hsmall : (s : ℝ) ≤ ℓ := by exact_mod_cast (show s ≤ ℓ by omega)
  obtain ⟨hp₀, hp₁⟩ := scale hℓ
  cases b
  · simp only [count, Bool.false_eq_true, ite_false, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    have hsq : 0 ≤ (ℓ : ℝ) ^ 2 - ℓ := by nlinarith
    have hzero : (ρ ℓ) * ((ℓ : ℝ) ^ 2 - ℓ) ≤ (ℓ : ℝ) ^ 2 - 5 * ℓ := by
      calc
        _ ≤ ρ ℓ * (ℓ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hp₀
        _ = _ := by unfold ρ; field_simp
    have hn := mul_nonneg hp₀ hsq
    refine ⟨by linarith, by linarith, ?_⟩
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) hn (by linarith)
  · simp only [count, ite_true, Nat.cast_mul, Nat.cast_ofNat]
    refine ⟨by linarith, by linarith, ?_⟩
    calc
      _ ≤ (ℓ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left hp.le hp₁) _
      _ = (ℓ : ℝ) / 3 * (3 * ℓ) := by ring
      _ ≤ _ := mul_le_mul hlo (by linarith) (by positivity) (by linarith)

private theorem step {f r p a b c y l h y' l' h' : ℝ}
    (hf : 0 < f) (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hy' : 0 ≤ y') (hh : 0 ≤ h) (hl' : 0 ≤ l')
    (hfactor : (p * a) ^ 2 ≤ b * c)
    (hy : f * y' ≤ a * y) (hl : b * l ≤ f * l') (he : c * h ≤ f * h')
    (ih : (r * y) ^ 2 ≤ l * h) : (r * p * y') ^ 2 ≤ l' * h' := by
  apply le_of_mul_le_mul_left _ (show 0 < f ^ 2 by positivity)
  calc
    _ = (r * p * (f * y')) ^ 2 := by ring
    _ ≤ (r * p * (a * y)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hy (by positivity)) _
    _ = (p * a) ^ 2 * (r * y) ^ 2 := by ring
    _ ≤ (b * c) * (l * h) := mul_le_mul hfactor ih (sq_nonneg _) (mul_nonneg hb hc)
    _ = b * l * (c * h) := by ring
    _ ≤ f * l' * (f * h') := mul_le_mul hl he (mul_nonneg hc hh) (by positivity)
    _ = _ := by ring

private theorem compare_assignment (hℓ : 8 ≤ ℓ) (s : Finset (Fin (ℓ ^ 2)))
    (hs : s.card ≤ ℓ / 32) (a : Bits (Fin (ℓ ^ 2))) :
    (ρ ℓ ^ s.card * mass (middle hℓ) s a) ^ 2 ≤
      mass (low hℓ) s a * mass (high hℓ) s a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hs ⊢
    have hs' : s.card ≤ ℓ / 32 := by omega
    have hf : (0 : ℝ) < sᶜ.card := by
      exact_mod_cast Finset.card_pos.mpr (show sᶜ.Nonempty from ⟨i, Finset.mem_compl.mpr hi⟩)
    obtain ⟨hl, hh, h⟩ := counts hℓ hs' (a i)
    rw [pow_succ]
    have hρ := (scale hℓ).1
    exact step hf (pow_nonneg hρ _) hρ hl hh (mass_nonneg _ _ _) (mass_nonneg _ _ _)
      (mass_nonneg _ _ _) h (extend_bounds _ s a hi).2 (extend_bounds _ s a hi).1
      (extend_bounds _ s a hi).1 (ih hs')

/-- One-block estimate, uniform over every small set of coordinates and
every assignment, for all integer scales `ℓ ≥ 8`. -/
theorem marginal_bound (hℓ : 8 ≤ ℓ) :
    Marginals (middle hℓ) (low hℓ) (high hℓ) (ℓ / 32) := by
  intro s hs a
  exact (pow_le_pow_left₀ (mul_nonneg (by norm_num) (mass_nonneg _ _ _))
    (mul_le_mul_of_nonneg_right (scale_pow hℓ hs) (mass_nonneg _ _ _)) 2).trans
    (compare_assignment hℓ s hs a)

end
end CommunicationComplexity.SBP.Counting
