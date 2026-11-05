import CommunicationComplexity

/-!
# Sanity checks for Disjointness by information complexity

These examples test the definitions and the conditional results of
`Information/DisjointnessInfo.lean`:

* `hardCoord` is the intended distribution on `(d, x, y)`;
* every input pair in the support of `hardDistInfo n` is disjoint;
* `disjBits` values on small inputs, and the reduction to `Examples.disjointness`;
* the conditional statements compose: if `TranscriptRectangle`, `InfoLeCommunication` and
  `AndInfoBound` hold, then a protocol for Disjointness with error `1/3` costs at least
  `n / 144` bits, and with error `0` at least `n / 16`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity

/-! ### The hard distribution -/

example : hardCoord.prob (false, false, true) = 1 / 4 := by
  rw [hardCoord_prob]
  norm_num

example : hardCoord.prob (true, true, false) = 1 / 4 := by
  rw [hardCoord_prob]
  norm_num

/-- `x` is `false` when `d` is `false`. -/
example : hardCoord.prob (false, true, false) = 0 := by
  rw [hardCoord_prob]
  norm_num

/-- The pair `(true, true)` never occurs. -/
example (b : Bool) : hardCoord.prob (b, true, true) = 0 := by
  rw [hardCoord_prob]
  cases b <;> norm_num

example : ∑ z, hardCoord.prob z = 1 :=
  hardCoord.sum_eq_one

/-- The inputs drawn from the hard distribution are always disjoint. -/
theorem disjBits_value_of_hardDistInfo_prob_ne_zero {n : ℕ}
    {d x y : Fin n → Bool} (h : (hardDistInfo n).prob (d, x, y) ≠ 0) :
    (disjBits n).value x y = true := by
  rw [hardDistInfo_eq] at h
  obtain ⟨w, hw, hw0⟩ := FinDist.exists_of_law_prob_ne_zero _ _ h
  simp only [Prod.mk.injEq] at hw
  obtain ⟨-, rfl, rfl⟩ := hw
  simp only [disjBits_eq, Problem.total_value, decide_eq_true_eq]
  intro j hj
  have hj0 := FinDist.pi_prob_ne_zero hardCoord hw0 j
  rw [hardCoord_prob] at hj0
  obtain ⟨h₁, h₂⟩ := hj
  simp [h₁, h₂] at hj0

/-! ### Bit-vector Disjointness -/

example : (disjBits 3).value ![true, false, true] ![false, true, false] = true := by
  decide

example : (disjBits 3).value ![true, false, true] ![false, false, true] = false := by
  decide

example (n : ℕ) (x : Fin n → Bool) :
    (disjBitsReduction n).mapA x = Finset.univ.filter (x · = true) :=
  rfl

/-! ### The conditional statements compose -/

/-- At error `1/3`, the conditional bound is `n / 144 ≤ c`. -/
example (hR : TranscriptRectangle) (hI : InfoLeCommunication) (hA : AndInfoBound) {n c : ℕ}
    (h : HasPublicCoinProtocol (Examples.disjointness n) (1 / 3) c) : (n : ℝ) / 144 ≤ c := by
  have := disjInformationLowerBound_of hR hI hA n (1 / 3) c (by norm_num) h
  norm_num at this
  linarith

/-- At error `0`, the conditional bound is `n / 16 ≤ c`. -/
example (hR : TranscriptRectangle) (hI : InfoLeCommunication) (hA : AndInfoBound) {n c : ℕ}
    (h : HasPublicCoinProtocol (Examples.disjointness n) 0 c) : (n : ℝ) / 16 ≤ c := by
  have := disjInformationLowerBound_of hR hI hA n 0 c (by norm_num) h
  norm_num at this
  linarith

/-- The information-cost bound has exactly the shape of `InfoLeCommunication`, so the two
combine directly. -/
example (hR : TranscriptRectangle) (hI : InfoLeCommunication) (hA : AndInfoBound) {n m c : ℕ}
    (μ : FinDist (Fin m)) (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool)
    (hdepth : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c)
    (herr : ∀ x y, errProb (disjBits n) μ π x y ≤ 1 / 3) : (n : ℝ) / 144 ≤ c := by
  have h₁ := disj_infoCost_ge_of hR hA (by norm_num) μ π hdepth herr
  have h₂ := hI m c μ π hdepth (hardDistInfo n)
  norm_num at h₁
  linarith

end CommunicationComplexityChecks
