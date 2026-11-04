import CommunicationComplexity.Probability.Finite
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Shannon entropy in bits

`shannon w = ∑ₐ -w a · log₂ (w a)` is defined for any real weight function. The entropy of a
finite distribution is `FinDist.entropy μ = shannon μ.prob`, and the entropy of a random variable
`X` under `μ` is `(μ.law X).entropy`. Logarithms are in base two: the natural-log quantity
`Real.negMulLog` is divided by `Real.log 2`.

Allowing arbitrary weights lets conditional distributions be written as `p(x, y) / P(Y = y)`
without a positivity proof. When `P(Y = y) = 0` the weights vanish and contribute nothing (see
`FinDist.condEntropy`).

## Main results

* `FinDist.entropy_uniform`: the uniform distribution on `s` has entropy `log₂ |s|`;
* `shannon_le_logb_card`: a probability vector supported in `s` has entropy at most `log₂ |s|`
  (Jensen's inequality for the concave logarithm);
* `FinDist.entropy_law_comp_of_injective`: entropy is invariant under injective maps;
* `FinDist.entropy_nonneg`.
-/

namespace CommunicationComplexity

open Real

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]

/-- Shannon entropy in bits of a real weight function: `∑ₐ -w a · log₂ (w a)`. -/
noncomputable def shannon (w : α → ℝ) : ℝ :=
  ∑ a, negMulLog (w a) / log 2

/-- **Support bound.** A probability vector whose support lies in `s` has entropy at most
`log₂ |s|`. -/
theorem shannon_le_logb_card {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1)
    {s : Finset α} (hs : ∀ a, w a ≠ 0 → a ∈ s) : shannon w ≤ logb 2 s.card := by
  classical
  set t := Finset.univ.filter fun a => w a ≠ 0 with ht
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  -- Only the support contributes, and there `negMulLog (w a) = w a * log (w a)⁻¹`.
  have hshannon : shannon w = (∑ a ∈ t, w a * log (w a)⁻¹) / log 2 := by
    rw [shannon, ← Finset.sum_div]
    congr 1
    rw [ht, Finset.sum_filter_of_ne fun a _ h => ?_]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [negMulLog, log_inv]
      ring
    · intro ha
      simp [ha] at h
  have htsum : ∑ a ∈ t, w a = 1 := by
    rw [ht, Finset.sum_filter_of_ne fun a _ h => h, hsum]
  have htne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at htsum
    exact zero_ne_one htsum
  -- Jensen's inequality for `log` on the support.
  have hjensen : ∑ a ∈ t, w a * log (w a)⁻¹ ≤ log t.card := by
    have := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := t) (w := w) (p := fun a => (w a)⁻¹)
      (fun a _ => hw a) htsum fun a ha => by
        have hpos : 0 < w a := lt_of_le_of_ne (hw a) (Finset.mem_filter.1 ha).2.symm
        exact Set.mem_Ioi.2 (inv_pos.2 hpos)
    simp only [smul_eq_mul] at this
    convert this using 2
    rw [Finset.sum_congr rfl fun a ha => mul_inv_cancel₀ (Finset.mem_filter.1 ha).2,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hts : t.card ≤ s.card := Finset.card_le_card fun a ha => hs a (Finset.mem_filter.1 ha).2
  have hlog : log t.card ≤ log s.card :=
    log_le_log (by exact_mod_cast htne.card_pos) (by exact_mod_cast hts)
  rw [hshannon, logb]
  exact div_le_div_of_nonneg_right (hjensen.trans hlog) hlog2.le

namespace FinDist

/-- The entropy, in bits, of a finite distribution. -/
noncomputable def entropy (μ : FinDist α) : ℝ :=
  shannon μ.prob

theorem entropy_nonneg (μ : FinDist α) : 0 ≤ μ.entropy :=
  Finset.sum_nonneg fun a _ =>
    div_nonneg (negMulLog_nonneg (μ.nonneg a) (μ.prob_le_one a)) (log_pos one_lt_two).le

/-- The entropy of a distribution supported in `s` is at most `log₂ |s|`. -/
theorem entropy_le_logb_card (μ : FinDist α) {s : Finset α} (hs : ∀ a, μ.prob a ≠ 0 → a ∈ s) :
    μ.entropy ≤ logb 2 s.card :=
  shannon_le_logb_card μ.nonneg μ.sum_eq_one hs

/-- **Uniform entropy.** The uniform distribution on a nonempty finset `s` has entropy
`log₂ |s|`. -/
theorem entropy_uniform [DecidableEq α] (s : Finset α) (hs : s.Nonempty) :
    (uniform s hs).entropy = logb 2 s.card := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hterm : ∀ a, negMulLog ((uniform s hs).prob a) / log 2 =
      if a ∈ s then negMulLog (s.card : ℝ)⁻¹ / log 2 else 0 := by
    intro a
    rw [uniform_prob]
    split_ifs <;> simp
  rw [entropy, shannon, Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, negMulLog, log_inv, logb]
  field_simp

/-- **Injective invariance.** Applying an injective map to a random variable does not change
its entropy. -/
theorem entropy_law_comp_of_injective [DecidableEq α] [DecidableEq β] (μ : FinDist Ω)
    (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    (μ.law (f ∘ X)).entropy = (μ.law X).entropy := by
  rw [entropy, entropy, shannon, shannon]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨f, hf⟩)) fun b _ hb => ?_]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a _ => by
      simp [law_comp_apply_of_injective μ X hf a]
  · have : b ∉ Set.range f := by
      rintro ⟨a, rfl⟩
      exact hb (Finset.mem_map_of_mem _ (Finset.mem_univ a))
    simp [law_comp_apply_of_not_mem_range μ X this]

end FinDist

end CommunicationComplexity
