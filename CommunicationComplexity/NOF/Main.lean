import CommunicationComplexity.NOF.TwoParty
import CommunicationComplexity.NOF.Equality
import CommunicationComplexity.NOF.GIP
import CommunicationComplexity.NOF.Grolmusz
import CommunicationComplexity.NOF.PatternTensor
import CommunicationComplexity.NOF.Disjointness
import CommunicationComplexity.NOF.ExactN

/-!
# The number-on-the-forehead model: the unconditional theorems

Stage 11 of `NOF_PLAN.md`. This file discharges the last three targets of `NOF/Interfaces.lean`
and collects all thirteen. The other ten are proved in their own files:

* `nofTwoParty` (`NOF/TwoParty.lean`), `nofPartitionBound` (`NOF/Cylinder.lean`),
  `nofDiscrepancyMethod` and `nofGeneralizedDiscrepancy` (`NOF/Randomized.lean`), and
  `nofEquality` (`NOF/Equality.lean`), Stage 2;
* `cubeBound` (`NOF/CubeBound.lean`), Stage 3;
* `gipUpperBound` (`NOF/Grolmusz.lean`), Stage 6;
* `exactNLowerBound` and `exactNUpperBound` (`NOF/ExactN.lean`), Stage 7;
* `orDualWitness` (`NOF/OrWitness.lean`), Stage 8.

Three stages proved their results from other targets, taken as hypotheses:
`gip_lowerBound_of` (Stage 4, from `NofDiscrepancyMethod` and `CubeBound`),
`patternTensorBound_of` (Stage 9, from `CubeBound`) and `nofDisj_lowerBound_of` (Stage 10, from
`NofGeneralizedDiscrepancy`, `OrDualWitness` and `PatternTensorBound`). Here the hypotheses are
supplied.

## Main results

* `gipLowerBound : GipLowerBound`: **generalized inner product is hard** ([BNS92]). For `k ≥ 2`
  players and error `ε < 1/2`, a public-coin protocol costs at least
  `n / 4^{k−1} + log₂ (1 − 2ε)`.
* `patternTensorBound : PatternTensorBound`: the pattern-tensor bound ([LS09] Lemma 8.2).
* `nofDisjLowerBound : NofDisjLowerBound`: **disjointness is hard** ([LS09] Theorem 8.9):
  `R_{1/3}(DISJ_{k,n}) ≥ Ω(n^{1/(k+1)} / 2^{2^k})`, with explicit constants in
  `nofDisj_lowerBound_explicit`: `n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4 ≤ c`.
* `nofTargets`: all thirteen targets of `NOF/Interfaces.lean`, without hypotheses.
* `gip_deterministic_lowerBound`: a deterministic protocol for `gip k n` costs at least
  `n / 4^{k−1}`.
* `gip_publicCoin_oneThird`: at error `1/3`, a public-coin protocol for `gip k n` costs at least
  `n / 4^{k−1} − log₂ 3`.
* `gip_bounds`: Grolmusz's protocol of cost `(k − 1)(⌈n / (2^{k−1} − 1)⌉ + 1)` next to the lower
  bound at error `1/3`. For fixed `k` both are `Θ(n)`; the gap is a factor of about `k 2^{k−1}`.

No statement here assumes a target: every theorem is proved from the library alone.
-/

namespace CommunicationComplexity.NOF

/-! ### The targets -/

/-- **The generalized inner product lower bound** ([BNS92]), the target statement of
`NOF/Interfaces.lean`: for `k ≥ 2` players and `ε ≤ 1/2`, a public-coin protocol of cost `c` and
error `ε` satisfies `(1 − 2ε)^{2^{k−1}} ≤ 2^{c 2^{k−1}} (1 − 2^{1−k})^n`, and
`n / 4^{k−1} + log₂ (1 − 2ε) ≤ c` when `ε < 1/2`. -/
theorem gipLowerBound : GipLowerBound :=
  gip_lowerBound_of nofDiscrepancyMethod cubeBound

/-- **The pattern-tensor bound** ([LS09] Lemma 8.2), the target statement of
`NOF/Interfaces.lean`, from the cube bound. -/
theorem patternTensorBound : PatternTensorBound :=
  patternTensorBound_of cubeBound

/-- **Disjointness is hard in the NOF model** ([LS09] Theorem 8.9), the target statement of
`NOF/Interfaces.lean`: `R_{1/3}(DISJ_{k,n}) ≥ c₀ n^{1/(k+1)} / 2^{2^k} − C₀` with
`c₀ = 1 / (5 · 10⁶)` and `C₀ = 4`, for every `k ≥ 2` and `n`. -/
theorem nofDisjLowerBound : NofDisjLowerBound :=
  nofDisj_lowerBound_of nofGeneralizedDiscrepancy orDualWitness patternTensorBound

/-- **Disjointness with explicit constants**: for `k ≥ 2` and error `ε ≤ 1/3`, a public-coin
protocol for `nofDisj k n` of cost `c` has `n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4 ≤ c`. -/
theorem nofDisj_lowerBound_explicit {k n : ℕ} {ε : ℝ} {c : ℕ} (hk : 2 ≤ k) (hε : ε ≤ 1 / 3)
    (h : HasNOFPublicCoinProtocol (nofDisj k n) ε c) :
    1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k - 4 ≤ c :=
  Disj.nofDisj_lowerBound_explicit nofGeneralizedDiscrepancy orDualWitness patternTensorBound hk
    hε h

/-- Every target of `NOF/Interfaces.lean`, without hypotheses. -/
theorem nofTargets :
    NofTwoParty ∧ NofPartitionBound ∧ NofDiscrepancyMethod ∧ NofGeneralizedDiscrepancy ∧
      CubeBound ∧ NofEquality ∧ GipLowerBound ∧ GipUpperBound ∧ OrDualWitness ∧
      PatternTensorBound ∧ NofDisjLowerBound ∧ ExactNLowerBound ∧ ExactNUpperBound :=
  ⟨nofTwoParty, nofPartitionBound, nofDiscrepancyMethod, nofGeneralizedDiscrepancy, cubeBound,
    nofEquality, gipLowerBound, gipUpperBound, orDualWitness, patternTensorBound,
    nofDisjLowerBound, exactNLowerBound, exactNUpperBound⟩

/-! ### Generalized inner product -/

/-- **Generalized inner product, deterministic**: for `k ≥ 2` players, a protocol for `gip k n`
costs at least `n / 4^{k−1}`. It is `gipLowerBound` at error `0`, where
`log₂ (1 − 2 · 0) = log₂ 1 = 0`. -/
theorem gip_deterministic_lowerBound {k n c : ℕ} (hk : 2 ≤ k) (h : HasNOFProtocol (gip k n) c) :
    (n : ℝ) / 4 ^ (k - 1) ≤ c := by
  have hb := (gipLowerBound k n 0 c hk (by norm_num) (h.hasNOFPublicCoin le_rfl)).2
    (by norm_num)
  simpa using hb

/-- **Generalized inner product at error `1/3`**: for `k ≥ 2` players, a public-coin protocol for
`gip k n` with error `1/3` costs at least `n / 4^{k−1} − log₂ 3`, since
`log₂ (1 − 2/3) = −log₂ 3`. -/
theorem gip_publicCoin_oneThird {k n c : ℕ} (hk : 2 ≤ k)
    (h : HasNOFPublicCoinProtocol (gip k n) (1 / 3) c) :
    (n : ℝ) / 4 ^ (k - 1) - Real.logb 2 3 ≤ c := by
  have hb := (gipLowerBound k n (1 / 3) c hk (by norm_num) h).2 (by norm_num)
  have hl : Real.logb 2 (1 - 2 * (1 / 3)) = -Real.logb 2 3 := by
    rw [show (1 : ℝ) - 2 * (1 / 3) = 3⁻¹ by norm_num, Real.logb_inv]
  rw [hl] at hb
  linarith

/-- **Generalized inner product, both bounds.** For `k ≥ 2` players, Grolmusz's protocol solves
`gip k n` with `(k − 1)(⌈n / (2^{k−1} − 1)⌉ + 1)` bits ([Gro94]), and every public-coin protocol
with error `1/3` costs at least `n / 4^{k−1} − log₂ 3` ([BNS92]). -/
theorem gip_bounds (k n : ℕ) (hk : 2 ≤ k) :
    HasNOFProtocol (gip k n) ((k - 1) * ((n + 2 ^ (k - 1) - 2) / (2 ^ (k - 1) - 1) + 1)) ∧
      ∀ c : ℕ, HasNOFPublicCoinProtocol (gip k n) (1 / 3) c →
        (n : ℝ) / 4 ^ (k - 1) - Real.logb 2 3 ≤ c :=
  ⟨gipUpperBound k n hk, fun _ h => gip_publicCoin_oneThird hk h⟩

end CommunicationComplexity.NOF
