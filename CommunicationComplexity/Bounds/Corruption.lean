import CommunicationComplexity.Probability.Events
import CommunicationComplexity.Randomized.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The corruption bound

Fix an input distribution `ν` on finite `X × Y`, an output `b`, a corruption parameter `δ > 0`,
and a mass bound `M`. A rectangle `R = A × B` is `δ`-almost `b`-monochromatic when the inputs of
`R` on which `b` is the wrong answer have mass at most `δ · ν(R)`.
`CorruptionBound P ν b δ M` says every such rectangle has mass at most `M`. Here `M` is a
probability, not a number of bits.

* `corruptionBound_iff_maxAlmostMonoMass_le`: the predicate is equivalent to
  `maxAlmostMonoMass P ν b δ ≤ M`, where `maxAlmostMonoMass` is the largest mass of a
  `δ`-almost `b`-monochromatic rectangle (the textbook `δ-mono_ν(f)`). The maximum is a finite
  maximum over pairs of finsets.
* `HasDistributionalProtocol.corruption_le`: a deterministic protocol of depth `c` with
  `ν`-error `≤ ε` gives `ν(f = b) - ε - ε/δ ≤ 2 ^ c · M`.
* `HasPublicCoinProtocol.corruption_le`, `HasPrivateCoinProtocol.corruption_le`: the same for
  randomized protocols with worst-case error `ε`, for every `ν` supported on valid inputs, by
  coin fixing.
* `HasDistributionalProtocol.logb_le_of_corruption`, `HasPublicCoinProtocol.logb_le_of_corruption`:
  when `q = ν(f = b) - ε - ε/δ > 0`, also `log₂ (q / M) ≤ c`. Positivity of `M` follows from the
  bound, so the logarithm is of a positive number.

## Proof

The corruption weight of a set `S` of inputs is `W(S) = ν(S) - ν(S ∩ {f ≠ b}) / δ`. It is
additive on disjoint sets. A rectangle has `W ≤ M`: if it is almost monochromatic its mass is at
most `M`, and otherwise `W < 0 ≤ M`. By induction on the protocol tree, the inputs of a rectangle
on which a protocol of depth `d` outputs `b` have total weight at most `2 ^ d · M`
(`corrWeight_accept_le`): a node splits one side of the rectangle, a leaf with output `b` is a
rectangle, and a leaf with output `!b` has weight `0`. On the whole input space, the accepted
mass is at least `ν(f = b) - ε` and the wrongly accepted mass is at most `ε`.

The bound (1) of Lee–Shraibman, Theorem 4.12, is stated here in the form its proof gives.

For promise problems the theorems require `ν` to be supported on valid inputs. Rectangles are
still arbitrary products `A × B`; inputs outside the promise have mass `0`.
-/

namespace CommunicationComplexity

open Protocol

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Every `δ`-almost `b`-monochromatic rectangle has `ν`-mass at most `M`: if the inputs of
`A × B` on which `b` is wrong have mass at most `δ · ν(A × B)`, then `ν(A × B) ≤ M`. -/
def CorruptionBound (P : Problem X Y) (ν : FinDist (X × Y)) (b : Bool) (δ M : ℝ) : Prop :=
  ∀ (A : Set X) (B : Set Y),
    ν.eventMass ((A ×ˢ B) ∩ {p | P.value p.1 p.2 ≠ b}) ≤ δ * ν.eventMass (A ×ˢ B) →
      ν.eventMass (A ×ˢ B) ≤ M

open Classical in
/-- The largest `ν`-mass of a `δ`-almost `b`-monochromatic rectangle, the textbook
`δ-mono_ν(f)`. Other rectangles contribute `0`; the empty rectangle has mass `0` and is almost
monochromatic, so this does not change the maximum. -/
noncomputable def maxAlmostMonoMass (P : Problem X Y) (ν : FinDist (X × Y)) (b : Bool) (δ : ℝ) :
    ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun R : Finset X × Finset Y =>
    if ν.eventMass (((R.1 : Set X) ×ˢ (R.2 : Set Y)) ∩ {p | P.value p.1 p.2 ≠ b}) ≤
        δ * ν.eventMass ((R.1 : Set X) ×ˢ (R.2 : Set Y))
    then ν.eventMass ((R.1 : Set X) ×ˢ (R.2 : Set Y)) else 0

/-- The corruption weight of a set of inputs: its mass minus `1/δ` times the mass of its inputs
on which `b` is wrong. -/
noncomputable def corrWeight (P : Problem X Y) (ν : FinDist (X × Y)) (b : Bool) (δ : ℝ)
    (S : Set (X × Y)) : ℝ :=
  ν.eventMass S - ν.eventMass (S ∩ {p | P.value p.1 p.2 ≠ b}) / δ

variable {P : Problem X Y} {ν : FinDist (X × Y)} {b : Bool} {δ M : ℝ}

namespace CorruptionBound

/-- The empty rectangle forces `0 ≤ M`. -/
theorem nonneg (hM : CorruptionBound P ν b δ M) : 0 ≤ M := by
  have := hM ∅ ∅ (by simp)
  simpa using this

theorem mono {M' : ℝ} (hM : CorruptionBound P ν b δ M) (h : M ≤ M') :
    CorruptionBound P ν b δ M' :=
  fun A B hAB => (hM A B hAB).trans h

/-- A smaller corruption parameter gives a weaker hypothesis on rectangles. -/
theorem anti {δ' : ℝ} (hM : CorruptionBound P ν b δ M) (h : δ' ≤ δ) :
    CorruptionBound P ν b δ' M :=
  fun A B hAB => hM A B (hAB.trans (mul_le_mul_of_nonneg_right h (ν.eventMass_nonneg _)))

end CorruptionBound

/-- **The finite maximum.** `CorruptionBound P ν b δ M` holds iff `δ-mono_ν(f) ≤ M`. -/
theorem corruptionBound_iff_maxAlmostMonoMass_le :
    CorruptionBound P ν b δ M ↔ maxAlmostMonoMass P ν b δ ≤ M := by
  constructor
  · intro hM
    refine Finset.sup'_le _ _ fun R _ => ?_
    split_ifs with h
    · exact hM _ _ h
    · exact hM.nonneg
  · intro hmax A B hAB
    refine le_trans ?_ hmax
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ ((Set.toFinite A).toFinset,
      (Set.toFinite B).toFinset)))
    simp only [Set.Finite.coe_toFinset]
    rw [ite_eq_left hAB]

/-- Exchanging the output and complementing the problem leave the bound unchanged. -/
theorem corruptionBound_compl_iff :
    CorruptionBound P.compl ν b δ M ↔ CorruptionBound P ν (!b) δ M := by
  have hset : {p : X × Y | P.compl.value p.1 p.2 ≠ b} = {p | P.value p.1 p.2 ≠ !b} := by
    ext p
    cases P.value p.1 p.2 <;> cases b <;> simp
  unfold CorruptionBound
  rw [hset]

theorem corrWeight_empty : corrWeight P ν b δ ∅ = 0 := by
  simp [corrWeight]

theorem corrWeight_union {S T : Set (X × Y)} (h : Disjoint S T) :
    corrWeight P ν b δ (S ∪ T) = corrWeight P ν b δ S + corrWeight P ν b δ T := by
  unfold corrWeight
  rw [ν.eventMass_union h, Set.union_inter_distrib_right,
    ν.eventMass_union (h.mono Set.inter_subset_left Set.inter_subset_left)]
  ring

/-- Every rectangle has corruption weight at most `M`. -/
theorem CorruptionBound.corrWeight_le (hM : CorruptionBound P ν b δ M) (hδ : 0 < δ) (A : Set X)
    (B : Set Y) : corrWeight P ν b δ (A ×ˢ B) ≤ M := by
  unfold corrWeight
  by_cases hmono :
      ν.eventMass ((A ×ˢ B) ∩ {p | P.value p.1 p.2 ≠ b}) ≤ δ * ν.eventMass (A ×ˢ B)
  · have h1 := hM A B hmono
    have h2 : 0 ≤ ν.eventMass ((A ×ˢ B) ∩ {p | P.value p.1 p.2 ≠ b}) / δ :=
      div_nonneg (ν.eventMass_nonneg _) hδ.le
    linarith
  · have h1 : ν.eventMass (A ×ˢ B) < ν.eventMass ((A ×ˢ B) ∩ {p | P.value p.1 p.2 ≠ b}) / δ := by
      rw [lt_div_iff₀ hδ, mul_comm]
      exact lt_of_not_ge hmono
    linarith [hM.nonneg]

/-- **Leaf induction.** The inputs of `A × B` on which a protocol outputs `b` have corruption
weight at most `2 ^ depth · M`. -/
theorem corrWeight_accept_le (hM : CorruptionBound P ν b δ M) (hδ : 0 < δ)
    (π : Protocol X Y Bool) (A : Set X) (B : Set Y) :
    corrWeight P ν b δ ((A ×ˢ B) ∩ {p | π.run p.1 p.2 = b}) ≤ 2 ^ π.depth * M := by
  have hM0 := hM.nonneg
  induction π generalizing A B with
  | output o =>
    rw [depth, pow_zero, one_mul]
    by_cases ho : o = b
    · have hset : (A ×ˢ B) ∩ {p : X × Y | (output o : Protocol X Y Bool).run p.1 p.2 = b} =
          A ×ˢ B := by
        ext p
        simp [run, ho]
      rw [hset]
      exact hM.corrWeight_le hδ A B
    · have hset : (A ×ˢ B) ∩ {p : X × Y | (output o : Protocol X Y Bool).run p.1 p.2 = b} = ∅ := by
        ext p
        simp [run, ho]
      rw [hset, corrWeight_empty]
      exact hM0
  | alice f next ih =>
    have hsplit : (A ×ˢ B) ∩ {p : X × Y | (alice f next).run p.1 p.2 = b} =
        ((A ∩ {x | f x = false}) ×ˢ B ∩ {p | (next false).run p.1 p.2 = b}) ∪
          ((A ∩ {x | f x = true}) ×ˢ B ∩ {p | (next true).run p.1 p.2 = b}) := by
      ext ⟨x, y⟩
      rcases Bool.eq_false_or_eq_true (f x) with h | h <;> simp [run, h]
    have hdisj : Disjoint ((A ∩ {x | f x = false}) ×ˢ B ∩ {p | (next false).run p.1 p.2 = b})
        ((A ∩ {x | f x = true}) ×ˢ B ∩ {p | (next true).run p.1 p.2 = b}) := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨⟨⟨-, h1⟩, -⟩, -⟩ ⟨⟨⟨-, h2⟩, -⟩, -⟩
      exact Bool.false_ne_true ((show f x = false from h1).symm.trans h2)
    rw [hsplit, corrWeight_union hdisj, depth, pow_succ]
    have h0 := ih false (A ∩ {x | f x = false}) B
    have h1 := ih true (A ∩ {x | f x = true}) B
    have hm0 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (le_max_left (next false).depth (next true).depth)) hM0
    have hm1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (le_max_right (next false).depth (next true).depth)) hM0
    linarith
  | bob g next ih =>
    have hsplit : (A ×ˢ B) ∩ {p : X × Y | (bob g next).run p.1 p.2 = b} =
        (A ×ˢ (B ∩ {y | g y = false}) ∩ {p | (next false).run p.1 p.2 = b}) ∪
          (A ×ˢ (B ∩ {y | g y = true}) ∩ {p | (next true).run p.1 p.2 = b}) := by
      ext ⟨x, y⟩
      rcases Bool.eq_false_or_eq_true (g y) with h | h <;> simp [run, h]
    have hdisj : Disjoint (A ×ˢ (B ∩ {y | g y = false}) ∩ {p | (next false).run p.1 p.2 = b})
        (A ×ˢ (B ∩ {y | g y = true}) ∩ {p | (next true).run p.1 p.2 = b}) := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨⟨-, -, h1⟩, -⟩ ⟨⟨-, -, h2⟩, -⟩
      exact Bool.false_ne_true ((show g y = false from h1).symm.trans h2)
    rw [hsplit, corrWeight_union hdisj, depth, pow_succ]
    have h0 := ih false A (B ∩ {y | g y = false})
    have h1 := ih true A (B ∩ {y | g y = true})
    have hm0 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (le_max_left (next false).depth (next true).depth)) hM0
    have hm1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (le_max_right (next false).depth (next true).depth)) hM0
    linarith

/-- The distributional error is the mass of the inputs where the protocol is wrong. -/
theorem distErr_eq_eventMass (π : Protocol X Y Bool) :
    distErr P ν π = ν.eventMass {p | π.run p.1 p.2 ≠ P.value p.1 p.2} := by
  classical
  rw [FinDist.eventMass_eq_sum_ite]
  unfold distErr wrong
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : π.run p.1 p.2 = P.value p.1 p.2 <;> simp [h]

/-- **Corruption bound, distributional form.** A depth-`c` protocol with `ν`-error `≤ ε` gives
`ν(f = b) - ε - ε/δ ≤ 2 ^ c · M`. -/
theorem HasDistributionalProtocol.corruption_le {ε : ℝ} {c : ℕ}
    (h : HasDistributionalProtocol P ν ε c) (hδ : 0 < δ) (hM : CorruptionBound P ν b δ M) :
    ν.eventMass {p | P.value p.1 p.2 = b} - ε - ε / δ ≤ 2 ^ c * M := by
  obtain ⟨-, π, hd, herr⟩ := h
  have hE : ν.eventMass {p | π.run p.1 p.2 ≠ P.value p.1 p.2} ≤ ε :=
    (distErr_eq_eventMass π).symm.trans_le herr
  have h1 : ν.eventMass {p | P.value p.1 p.2 = b} ≤
      ν.eventMass {p | π.run p.1 p.2 = b} + ν.eventMass {p | π.run p.1 p.2 ≠ P.value p.1 p.2} := by
    refine (ν.eventMass_mono ?_).trans (ν.eventMass_union_le _ _)
    intro p (hp : P.value p.1 p.2 = b)
    by_cases hacc : π.run p.1 p.2 = b
    · exact Or.inl hacc
    · exact Or.inr fun heq => hacc (heq.trans hp)
  have h2 : ν.eventMass ({p : X × Y | π.run p.1 p.2 = b} ∩ {p | P.value p.1 p.2 ≠ b}) ≤
      ν.eventMass {p | π.run p.1 p.2 ≠ P.value p.1 p.2} := by
    refine ν.eventMass_mono ?_
    rintro p ⟨hacc, hwr⟩ heq
    exact hwr (heq.symm.trans hacc)
  have hW := corrWeight_accept_le hM hδ π Set.univ Set.univ
  rw [Set.univ_prod_univ, Set.univ_inter] at hW
  unfold corrWeight at hW
  have h3 : ν.eventMass ({p : X × Y | π.run p.1 p.2 = b} ∩ {p | P.value p.1 p.2 ≠ b}) / δ ≤
      ε / δ := div_le_div_of_nonneg_right (h2.trans hE) hδ.le
  have h4 : (2 : ℝ) ^ π.depth * M ≤ 2 ^ c * M :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) hM.nonneg
  linarith

/-- **Corruption bound for public coins.** A public-coin protocol of cost `c` and worst-case
error `ε` gives `ν(f = b) - ε - ε/δ ≤ 2 ^ c · M` for every `ν` supported on valid inputs. -/
theorem HasPublicCoinProtocol.corruption_le {ε : ℝ} {c : ℕ} (h : HasPublicCoinProtocol P ε c)
    (hν : ∀ p, ν.prob p ≠ 0 → p ∈ P.domain) (hδ : 0 < δ) (hM : CorruptionBound P ν b δ M) :
    ν.eventMass {p | P.value p.1 p.2 = b} - ε - ε / δ ≤ 2 ^ c * M :=
  (h.hasDistributional ν hν).corruption_le hδ hM

/-- **Corruption bound for private coins**, through the public-coin simulation. -/
theorem HasPrivateCoinProtocol.corruption_le {ε : ℝ} {c : ℕ} (h : HasPrivateCoinProtocol P ε c)
    (hν : ∀ p, ν.prob p ≠ 0 → p ∈ P.domain) (hδ : 0 < δ) (hM : CorruptionBound P ν b δ M) :
    ν.eventMass {p | P.value p.1 p.2 = b} - ε - ε / δ ≤ 2 ^ c * M :=
  h.hasPublicCoin.corruption_le hν hδ hM

/-- If `0 < q ≤ 2 ^ c · M`, then `M > 0` and `log₂ (q / M) ≤ c`. -/
theorem logb_div_le_of_le_two_pow_mul {q : ℝ} {c : ℕ} (hq : 0 < q) (h : q ≤ 2 ^ c * M) :
    0 < M ∧ Real.logb 2 (q / M) ≤ c := by
  have hMpos : 0 < M := by
    by_contra hM0
    have : (2 : ℝ) ^ c * M ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hM0)
    linarith
  refine ⟨hMpos, ?_⟩
  have hle : q / M ≤ 2 ^ c := by
    rw [div_le_iff₀ hMpos]
    exact h
  calc Real.logb 2 (q / M) ≤ Real.logb 2 (2 ^ c) :=
        Real.logb_le_logb_of_le (by norm_num) (div_pos hq hMpos) hle
    _ = c := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **Logarithmic corruption bound, distributional form.** If `q = ν(f = b) - ε - ε/δ > 0`, then
`log₂ (q / M) ≤ c`. -/
theorem HasDistributionalProtocol.logb_le_of_corruption {ε : ℝ} {c : ℕ}
    (h : HasDistributionalProtocol P ν ε c) (hδ : 0 < δ) (hM : CorruptionBound P ν b δ M)
    (hq : 0 < ν.eventMass {p | P.value p.1 p.2 = b} - ε - ε / δ) :
    Real.logb 2 ((ν.eventMass {p | P.value p.1 p.2 = b} - ε - ε / δ) / M) ≤ c :=
  (logb_div_le_of_le_two_pow_mul hq (h.corruption_le hδ hM)).2

/-- **Logarithmic corruption bound for public coins.** If `q = ν(f = b) - ε - ε/δ > 0`, then
`log₂ (q / M) ≤ c`. -/
theorem HasPublicCoinProtocol.logb_le_of_corruption {ε : ℝ} {c : ℕ}
    (h : HasPublicCoinProtocol P ε c) (hν : ∀ p, ν.prob p ≠ 0 → p ∈ P.domain) (hδ : 0 < δ)
    (hM : CorruptionBound P ν b δ M)
    (hq : 0 < ν.eventMass {p | P.value p.1 p.2 = b} - ε - ε / δ) :
    Real.logb 2 ((ν.eventMass {p | P.value p.1 p.2 = b} - ε - ε / δ) / M) ≤ c :=
  (h.hasDistributional ν hν).logb_le_of_corruption hδ hM hq

end CommunicationComplexity
