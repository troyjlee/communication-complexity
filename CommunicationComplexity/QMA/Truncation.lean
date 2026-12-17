import Mathlib.Analysis.Complex.ExponentialBounds
import CommunicationComplexity.QMA.Gadget
import CommunicationComplexity.QMA.Degree
import CommunicationComplexity.SBP.Privacy

/-!
# Fourier truncation and the private transcript

One factor of 2^b per selected block absorbs the number of supports.
The other factor pays for the trace norm bound. Each retained character
has a local simulation on promised raw words with an arbitrary extension.
-/

namespace CommunicationComplexity.QMA
open Finset NOF SBP SBP.Counting
open scoped BigOperators
noncomputable section

variable {b L a c k d ℓ m : ℕ}

def supports (L d : ℕ) := (univ : Finset (Finset (Fin L))).filter fun S => S.card ≤ d

theorem truncation {A : (Fin L → Left b) → (Fin L → Right b) → ℝ}
    (h : Factors (fun x y => (A x y : ℂ)) (2 ^ (b * d)))
    (hL : 6 * L ≤ 2 ^ b) (hd : 0 < d) (z : Word L) :
    |(∑ S, coeff A S * chi S z) - ∑ S : ↥(supports L d), coeff A S * chi S z| ≤ 1 := by
  let r : ℝ := 1 / 2 ^ b
  have hr : 0 ≤ r := by unfold r; positivity
  have hm : 2 * Real.exp 1 * L * r ≤ (d : ℝ) := by
    have hl : 6 * (L : ℝ) ≤ 2 ^ b := by exact_mod_cast hL
    refine le_trans (b := 1) ?_ (by exact_mod_cast hd)
    unfold r
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    linarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Nat.cast_nonneg (α := ℝ) L)]
  let f := fun S => coeff A S * chi S z
  have hsum : (∑ S : ↥(supports L d), coeff A S * chi S z) = ∑ S ∈ supports L d, f S :=
    sum_attach (supports L d) f
  rw [hsum]
  change |(∑ S, f S) - ∑ S ∈ supports L d, f S| ≤ 1
  have he := sum_filter_add_sum_filter_not univ (fun S : Finset (Fin L) => d < S.card) f
  simp only [not_lt] at he
  unfold supports
  rw [← he, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    ((Pattern.sum_card_gt_le hr hm).trans (pow_le_one₀ (by norm_num) (by norm_num))))
  intro S hs
  have hS := (mem_filter.mp hs).2
  unfold f
  rw [abs_mul, Walsh.abs_chi, mul_one]
  refine (kernel_decay h S).trans ?_
  unfold r
  rw [div_pow, one_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {run : Word m → Ω → Word L}

omit [Nonempty Ω] in
private theorem simulate {P : QueryProblem (Fin m)} {e : ℕ} (hp : Private P run d e)
    (g : Finset (Fin L) → ℝ) :
    ∃ f : Word m → ℝ, Low e f ∧ ∀ u ∈ P.domain,
      f u = 𝔼 r, ∑ S : ↥(supports L d), g S * chi S (run u r) := by
  let J := ↥(supports L d)
  let w (S : J) (u : Word m) := 𝔼 r, g S * chi S (run u r)
  have aux (S : J) : ∃ h : Word m → ℝ,
      (∃ T : Finset (Fin m), T.card ≤ e ∧
        ∀ u v : Word m, (∀ i ∈ T, u i = v i) → h u = h v) ∧
      ∀ u ∈ P.domain, h u = w S u := by
    obtain ⟨T, ht, hc⟩ := hp S (mem_filter.mp S.property).2
    obtain ⟨rep, he, hr⟩ := Encoding.representative P T
    refine ⟨w S ∘ rep, ⟨T, ht, fun u v h => congrArg (w S) (he u v h)⟩, fun u hu => ?_⟩
    obtain ⟨hv, heq⟩ := hr u hu
    obtain ⟨σ, hσ⟩ := hc u (rep u) hu hv heq
    symm
    refine Fintype.expect_equiv σ _ _ fun r => ?_
    exact congrArg (g S * ·) (prod_congr rfl fun i hi => congrArg Walsh.sg (hσ r i hi))
  choose h hl he using aux
  refine ⟨fun u => ∑ S, h S u, ⟨J, inferInstance, h, hl, fun _ => rfl⟩, fun u hu => ?_⟩
  rw [expect_sum_comm]
  exact sum_congr rfl fun S _ => he S u hu

/-- The polynomial is constrained only on the two promised weight ranges. -/
def RawGap (ℓ a k : ℕ) (f : Word (ℓ ^ 2) → ℝ) : Prop :=
  (∀ u, weight u ≤ ℓ / 2 → |f u| ≤ 2 ^ a + 1) ∧
  (∀ u, ℓ ≤ weight u → 2 ^ k - 1 ≤ f u ∧ f u ≤ 2 ^ a * 3 ^ k + 1)

theorem raw_polynomial {run : Word (ℓ ^ 2) → Ω → Word L} {f : Word L → Bool} {e : ℕ}
    (hh : Honest (problem ℓ) (total f) run) (hp : Private (problem ℓ) run d e)
    (hℓ : 0 < ℓ) (hL : 6 * L ≤ 2 ^ b) (hd : 0 < d) (hk : 0 < k)
    (hcost : 6 * k * (a + c + 1) ≤ b * d) (h : HasQMAProtocol (lift b f) a c) :
    ∃ g, Low e g ∧ RawGap ℓ a k g := by
  obtain ⟨A, hg, hA⟩ := trace_matrix h k hk
  have ht := truncation (hA.mono (pow_le_pow_right₀ (by norm_num) hcost)) hL hd
  obtain ⟨g, hl, he⟩ := simulate hp (coeff A)
  refine ⟨g, hl, fun u hu => ?_, fun u hu => ?_⟩
  · have hv : u ∈ (problem ℓ).domain := Or.inr hu
    rw [he u hv]
    have hpt (r : Ω) : |∑ S : ↥(supports L d), coeff A S * chi S (run u r)| ≤ 2 ^ a + 1 := by
      have hb : f (run u r) = false := (hh u hv r).2.trans (decide_eq_false (by omega))
      obtain ⟨h₁, _, _, h₂⟩ := fiber_gap hg (run u r)
      exact abs_le.mpr (by constructor <;> linarith [h₂ hb, (abs_le.mp (ht (run u r))).1,
        (abs_le.mp (ht (run u r))).2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) a])
    exact abs_le.mpr ⟨le_expect univ_nonempty fun r _ => (abs_le.mp (hpt r)).1,
      expect_le univ_nonempty fun r _ => (abs_le.mp (hpt r)).2⟩
  · have hv : u ∈ (problem ℓ).domain := Or.inl hu
    rw [he u hv]
    have hpt (r : Ω) :
        2 ^ k - 1 ≤ (∑ S : ↥(supports L d), coeff A S * chi S (run u r)) ∧
        (∑ S : ↥(supports L d), coeff A S * chi S (run u r)) ≤ 2 ^ a * 3 ^ k + 1 := by
      have hb : f (run u r) = true := (hh u hv r).2.trans (decide_eq_true hu)
      obtain ⟨_, h₁, h₂, _⟩ := fiber_gap hg (run u r)
      constructor <;> linarith [h₂ hb, (abs_le.mp (ht (run u r))).1, (abs_le.mp (ht (run u r))).2]
    exact ⟨le_expect univ_nonempty fun r _ => (hpt r).1, expect_le univ_nonempty fun r _ => (hpt r).2⟩

end
end CommunicationComplexity.QMA
