import CommunicationComplexity

/-!
# Sanity checks for the unconditional NOF theorems

These examples test Stage 11 of `NOF_PLAN.md` (`NOF/Main.lean`):

* **the targets**: the components of `nofTargets`, in order, have the types of the thirteen
  targets, and the three targets proved here are closed terms;
* **generalized inner product, deterministic**: no protocol of cost `1` for `gip 2 8`
  (`8 / 4 = 2`), nor of cost `3` for `gip 3 64` (`64 / 16 = 4`); and the bound applies to
  Grolmusz's protocol at `k = 2` (`n / 4 ≤ n + 1`);
* **generalized inner product at error `1/3`**: `log₂ 3 < 2`, so no public-coin protocol of cost
  `2` and error `1/3` for `gip 2 16` (`16 / 4 − log₂ 3 > 2`);
* **both bounds** at `k = 3, n = 6`: Grolmusz's protocol costs `6`, and at error `1/3` every
  protocol costs more than `6 / 16 − 2`;
* **disjointness, without hypotheses**: at `k = 2` and `n = 10²⁷` the explicit bound is
  `10⁹ / (5 · 10⁶ · 16) − 4 = 8.5`, so no public-coin protocol of cost `8` and error `1/3`
  exists; at `n = 0` the bound reads `−4 ≤ c`; and the theorem applies to the trivial protocol
  of cost `n + 1` for `nofDisj 2 n` (error `0`), so its hypotheses are satisfiable;
* **the pattern-tensor bound, without hypotheses**, at `p = 1`, `m = 0` and `v = 0`.
-/

namespace CommunicationComplexityChecks.NOFMain

open CommunicationComplexity CommunicationComplexity.NOF
open scoped BigOperators

/-! ### The targets -/

/-- The components of `nofTargets`, in order, are the thirteen targets. -/
example : NofTwoParty := nofTargets.1
example : NofPartitionBound := nofTargets.2.1
example : NofDiscrepancyMethod := nofTargets.2.2.1
example : NofGeneralizedDiscrepancy := nofTargets.2.2.2.1
example : CubeBound := nofTargets.2.2.2.2.1
example : NofEquality := nofTargets.2.2.2.2.2.1
example : GipLowerBound := nofTargets.2.2.2.2.2.2.1
example : GipUpperBound := nofTargets.2.2.2.2.2.2.2.1
example : OrDualWitness := nofTargets.2.2.2.2.2.2.2.2.1
example : PatternTensorBound := nofTargets.2.2.2.2.2.2.2.2.2.1
example : NofDisjLowerBound := nofTargets.2.2.2.2.2.2.2.2.2.2.1
example : ExactNLowerBound := nofTargets.2.2.2.2.2.2.2.2.2.2.2.1
example : ExactNUpperBound := nofTargets.2.2.2.2.2.2.2.2.2.2.2.2

/-- The three targets proved in `NOF/Main.lean`, as closed terms. -/
example : GipLowerBound ∧ PatternTensorBound ∧ NofDisjLowerBound :=
  ⟨gipLowerBound, patternTensorBound, nofDisjLowerBound⟩

/-! ### Generalized inner product, deterministic -/

/-- No protocol of cost `1` for `gip 2 8`: the bound is `8 / 4 = 2`. -/
example : ¬ HasNOFProtocol (gip 2 8) 1 := by
  intro h
  have := gip_deterministic_lowerBound (le_refl 2) h
  norm_num at this

/-- No protocol of cost `3` for `gip 3 64`: the bound is `64 / 16 = 4`. -/
example : ¬ HasNOFProtocol (gip 3 64) 3 := by
  intro h
  have := gip_deterministic_lowerBound (by norm_num) h
  norm_num at this

/-- At `k = 2`, the lower bound `n / 4` sits below Grolmusz's `n + 1`. -/
example (n : ℕ) : (n : ℝ) / 4 ≤ ((n + 1 : ℕ) : ℝ) := by
  have h := (gip_bounds 2 n le_rfl).1
  have hc : (2 - 1) * ((n + 2 ^ (2 - 1) - 2) / (2 ^ (2 - 1) - 1) + 1) = n + 1 := by simp
  rw [hc] at h
  simpa using gip_deterministic_lowerBound le_rfl h

/-! ### Generalized inner product at error `1/3` -/

theorem logb_two_three_lt_two : Real.logb 2 3 < 2 := by
  rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
  norm_num

/-- No public-coin protocol of cost `2` and error `1/3` for `gip 2 16`:
`16 / 4 − log₂ 3 > 2`. -/
example : ¬ HasNOFPublicCoinProtocol (gip 2 16) (1 / 3) 2 := by
  intro h
  have := gip_publicCoin_oneThird (le_refl 2) h
  have := logb_two_three_lt_two
  norm_num at *
  linarith

/-- Both bounds at `k = 3, n = 6`: Grolmusz's protocol costs `6`, and at error `1/3` every
protocol costs more than `6 / 16 − 2`. -/
example : HasNOFProtocol (gip 3 6) 6 ∧
    ∀ c : ℕ, HasNOFPublicCoinProtocol (gip 3 6) (1 / 3) c → (6 : ℝ) / 16 - 2 < c := by
  obtain ⟨hU, hL⟩ := gip_bounds 3 6 (by norm_num)
  refine ⟨by simpa using hU, fun c h => ?_⟩
  have := hL c h
  have := logb_two_three_lt_two
  norm_num at *
  linarith

/-! ### Disjointness -/

/-- At `n = 10²⁷` the explicit bound is `8.5`: no protocol of cost `8` and error `1/3`, with no
hypotheses. -/
example : ¬ HasNOFPublicCoinProtocol (nofDisj 2 (10 ^ 27)) (1 / 3) 8 := by
  intro h
  have := nofDisj_lowerBound_explicit (le_refl 2) (le_refl _) h
  have hroot : ((10 ^ 27 : ℕ) : ℝ) ^ (1 / ((2 : ℕ) + 1 : ℝ)) = 10 ^ 9 := by
    rw [show ((10 ^ 27 : ℕ) : ℝ) = ((10 : ℝ) ^ 9) ^ 3 by norm_num,
      show (1 / ((2 : ℕ) + 1 : ℝ)) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  rw [hroot] at this
  norm_num at this

/-- At `n = 0` the explicit bound reads `−4 ≤ c`. -/
example {k c : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : ε ≤ 1 / 3)
    (h : HasNOFPublicCoinProtocol (nofDisj k 0) ε c) : (-4 : ℝ) ≤ c := by
  have := nofDisj_lowerBound_explicit hk hε h
  have h0 : ((0 : ℕ) : ℝ) ^ (1 / ((k : ℝ) + 1)) = 0 :=
    by rw [Nat.cast_zero, Real.zero_rpow (by positivity)]
  rw [h0] at this
  simpa using this

/-- The hypotheses are satisfiable: the trivial protocol (player `0` writes row `1`, then player
`1` answers) solves `nofDisj 2 n` with error `0` at cost `n + 1`, and the theorem applies to it. -/
example (n : ℕ) :
    1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((2 : ℕ) + 1 : ℝ)) / 2 ^ 2 ^ 2 - 4 ≤ ((n + 1 : ℕ) : ℝ) :=
  nofDisj_lowerBound_explicit (le_refl 2) (by norm_num)
    ((hasNOFProtocol_of_card_le (nofDisj 2 n) (i := 0) (j := 1) (by decide)
      (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).hasNOFPublicCoin le_rfl)

/-! ### The pattern-tensor bound -/

/-- At `p = 1`, `m = 0`, `M = 1`, `d = 1` and `v = 0`, the hypotheses hold and the bound gives
`0 ≤ 2^{−1/2}` for the full cylinder intersection. -/
example : |𝔼 w, (Set.univ : Set (∀ i, PatIn 1 0 1 i)).indicator
      (fun w => (fun _ => (0 : ℝ)) (select w)) w| ≤
    (2 : ℝ) ^ (-((0 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((1 : ℕ) : ℝ) / 2 ^ 1) := by
  refine patternTensorBound 1 0 1 1 (fun _ => 0) le_rfl le_rfl (by simp) (fun _ _ => by simp)
    (by simp) _ ?_
  exact ⟨fun _ => Set.univ, fun _ _ _ _ => Iff.rfl, by simp⟩

end CommunicationComplexityChecks.NOFMain
