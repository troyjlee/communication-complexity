import CommunicationComplexity

/-!
# Sanity checks for the unconditional randomized disjointness bound

These examples test Stage 11 of `NOF_DISJ_RAND_PLAN.md` (`NOF/DisjRand/Main.lean`), where every
statement is proved without hypotheses:

* **the chain**: `GammaXorDiscBound` from `lambdaDecomposition` and `claim416` through
  `gammaRecurrence_of_claim416` and `gammaXorDiscBound_of`, and `NofDisjRandLowerBound` from it
  and `parityApprox` through `nofDisjRand_lowerBound_of`, as an alternative to the explicit route;
* **the explicit discrepancy bound is not vacuous**: at `k = 2` and `t = 10^{10}` its base is
  `< 1`, so the correlation of every cylinder intersection with one block is `< 1`; at `m = 0`
  blocks the bound is `1`;
* **no cheap protocols**: `nofDisj 2 (2^{180})` has no public-coin protocol of cost `1000` with
  error `1/3` (the explicit bound gives `2^{90} / (2^{77} · 8) − 1 = 1023`);
* **satisfiable hypotheses**: the trivial protocol of cost `17` for `nofDisj 2 16` satisfies the
  explicit bound and the target;
* **the comparisons**: a protocol satisfies the three explicit bounds (the [LS09] one of
  `NOF/Main.lean`, Stage A's and the new one), and above the thresholds the new right-hand side
  is the largest; at `k = 6` for every `n`;
* **the thresholds are not vacuous**: at `k = 2` and `n = 2^{240}` the [LS09] right-hand side is
  still larger than the new one (`2^{80} / (8 · 10⁷) − 4` against `2^{40} − 1`), and at `k = 2`,
  `n = 16 · 2000⁴` Stage A's (`1`) is larger than the new one (`< 0`);
* **the targets**: `disjRandTargets` and `disjRandPartOneTargets` unpack to the proved targets.
-/

namespace CommunicationComplexityChecks.DisjRandMain

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjRand

/-! ### The chain -/

/-- Corollary 4.19 from Theorem 4.12 and Claim 4.16, through Lemma 4.15. -/
example : GammaXorDiscBound :=
  gammaXorDiscBound_of (gammaRecurrence_of_claim416 lambdaDecomposition claim416)

/-- The target lower bound through the conditional theorem of Stage 4. -/
example : NofDisjRandLowerBound := nofDisjRand_lowerBound_of gammaXorDiscBound parityApprox

/-! ### The explicit discrepancy bound -/

/-- At `k = 2` and `t = 10^{10}` the base `40960001 k² 4^k / ℓ` is `< 1`. -/
theorem base_lt_one : (40960001 * (2 : ℕ) ^ 2 * 4 ^ 2 / (gammaLen 2 (10 ^ 10) : ℝ)) < 1 := by
  rw [div_lt_one (by exact_mod_cast Disc.gammaLen_pos 2 _)]
  simp only [gammaLen]
  norm_num

/-- So with one block every cylinder intersection has correlation `< 1` (fourth power). -/
example (C : Set (Fin 2 → Fin 1 × Fin (gammaLen 2 (10 ^ 10)) → Bool))
    (hC : IsCylIntersection C) :
    (∑ x, C.indicator (fun x => (∏ i, gamma 2 (10 ^ 10) (block x i)) *
      ∏ i, disjSign (block x i)) x) ^ 4 < 1 := by
  have h := gammaXorDiscBound_explicit le_rfl hC
  rw [pow_one] at h
  exact lt_of_le_of_lt h base_lt_one

/-- At `m = 0` blocks the bound is `1`. -/
example (C : Set (Fin 3 → Fin 0 × Fin (gammaLen 3 5) → Bool)) (hC : IsCylIntersection C) :
    (∑ x, C.indicator (fun x => (∏ i, gamma 3 5 (block x i)) *
      ∏ i, disjSign (block x i)) x) ^ 4 ≤ 1 := by
  simpa using gammaXorDiscBound_explicit (by norm_num) hC

/-! ### The lower bound at concrete sizes -/

/-- No cheap protocols: at `k = 2` and `n = 2^{180}`, `√n = 2^{90}` and the explicit bound gives
cost at least `2^{90} / (2^{77} · 2 · 4) − 1 = 1023`. -/
example : ¬ HasNOFPublicCoinProtocol (nofDisj 2 (2 ^ 180)) (1 / 3) 1000 := fun h => by
  have hb := nofDisjRand_lowerBound_explicit le_rfl le_rfl h
  have hs : Real.sqrt ((2 ^ 180 : ℕ) : ℝ) = 2 ^ 90 := by
    rw [show ((2 ^ 180 : ℕ) : ℝ) = ((2 : ℝ) ^ 90) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [hs] at hb
  norm_num at hb

/-- The trivial protocol of cost `n + 1` for `nofDisj 2 16` is a public-coin protocol with
error `0`. -/
theorem trivial_protocol : HasNOFPublicCoinProtocol (nofDisj 2 16) 0 (16 + 1) :=
  (hasNOFProtocol_of_card_le (nofDisj 2 16) (i := 0) (j := 1) (by decide)
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).hasNOFPublicCoin le_rfl

/-- The explicit bound applies to it. -/
example : 1 / 2 ^ 77 * Real.sqrt ((16 : ℕ) : ℝ) / ((2 : ℕ) * 2 ^ 2) - 1 ≤ ((16 + 1 : ℕ) : ℝ) :=
  nofDisjRand_lowerBound_explicit le_rfl (by norm_num) trivial_protocol

/-- And so does the target, with its existential constants. -/
example : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ,
    c₀ * Real.sqrt ((16 : ℕ) : ℝ) / ((2 : ℕ) * 2 ^ 2) - C₀ ≤ ((16 + 1 : ℕ) : ℝ) := by
  obtain ⟨c₀, hc₀, C₀, h⟩ := nofDisjRandLowerBound
  exact ⟨c₀, hc₀, C₀, h 2 16 0 (16 + 1) le_rfl (by norm_num) trivial_protocol⟩

/-! ### The comparisons -/

/-- A protocol for `nofDisj k n` satisfies the three explicit bounds, and for `n ≥ 2^{324}` the
new right-hand side is larger than the [LS09] one. -/
example {k n c : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : ε ≤ 1 / 3) (hn : 2 ^ 324 ≤ n)
    (h : HasNOFPublicCoinProtocol (nofDisj k n) ε c) :
    1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k - 4 ≤ c ∧
      1 / 500 * ((n : ℝ) / 4 ^ k) ^ (1 / 4 : ℝ) - 3 ≤ c ∧
      1 / 2 ^ 77 * Real.sqrt n / (k * 2 ^ k) - 1 ≤ c ∧
      1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k - 4 <
        1 / 2 ^ 77 * Real.sqrt n / (k * 2 ^ k) - 1 :=
  ⟨nofDisj_lowerBound_explicit hk hε h, Quarter.lowerBound_explicit hk hε h,
    nofDisjRand_lowerBound_explicit hk hε h, nofDisj_explicit_lt_rand hk hn⟩

/-- Six players: the new right-hand side beats the [LS09] one already at `n = 0`. -/
example : 1 / (5 * 10 ^ 6) * ((0 : ℕ) : ℝ) ^ (1 / (((6 : ℕ) : ℝ) + 1)) / 2 ^ 2 ^ 6 - 4 <
    1 / 2 ^ 77 * Real.sqrt ((0 : ℕ) : ℝ) / ((6 : ℕ) * 2 ^ 6) - 1 :=
  nofDisj_explicit_lt_rand_of_six_le le_rfl 0

/-- Above `2^{308} k⁴ 4^k` the new right-hand side beats Stage A's. -/
example {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ^ 308 * k ^ 4 * 4 ^ k ≤ n) :
    1 / 500 * ((n : ℝ) / 4 ^ k) ^ (1 / 4 : ℝ) - 3 <
      1 / 2 ^ 77 * Real.sqrt n / (k * 2 ^ k) - 1 :=
  nofDisjQuarter_explicit_lt_rand hk hn

/-- The threshold of `nofDisj_explicit_lt_rand` is not vacuous: at `k = 2` and `n = 2^{240}`,
`n^{1/3} = 2^{80}` and `√n = 2^{120}`, and the [LS09] right-hand side
`2^{80} / (5 · 10⁶ · 16) − 4` is larger than the new one, `2^{120} / (2^{77} · 8) − 1`. -/
example : 1 / 2 ^ 77 * Real.sqrt ((2 ^ 240 : ℕ) : ℝ) / ((2 : ℕ) * 2 ^ 2) - 1 <
    1 / (5 * 10 ^ 6) * ((2 ^ 240 : ℕ) : ℝ) ^ (1 / (((2 : ℕ) : ℝ) + 1)) / 2 ^ 2 ^ 2 - 4 := by
  have h1 : ((2 ^ 240 : ℕ) : ℝ) ^ (1 / (((2 : ℕ) : ℝ) + 1)) = 2 ^ 80 := by
    rw [show ((2 ^ 240 : ℕ) : ℝ) = ((2 : ℝ) ^ 80) ^ 3 by norm_num,
      show (1 / (((2 : ℕ) : ℝ) + 1)) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have h2 : Real.sqrt ((2 ^ 240 : ℕ) : ℝ) = 2 ^ 120 := by
    rw [show ((2 ^ 240 : ℕ) : ℝ) = ((2 : ℝ) ^ 120) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [h1, h2]
  norm_num

/-- The threshold of `nofDisjQuarter_explicit_lt_rand` is not vacuous: at `k = 2` and
`n = 16 · 2000⁴`, `(n / 16)^{1/4} = 2000` and `√n = 4 · 2000²`, so Stage A's right-hand side is
`1` and the new one is negative. -/
example : 1 / 2 ^ 77 * Real.sqrt ((16 * 2000 ^ 4 : ℕ) : ℝ) / ((2 : ℕ) * 2 ^ 2) - 1 <
    1 / 500 * (((16 * 2000 ^ 4 : ℕ) : ℝ) / 4 ^ 2) ^ (1 / 4 : ℝ) - 3 := by
  have h1 : (((16 * 2000 ^ 4 : ℕ) : ℝ) / 4 ^ 2) ^ (1 / 4 : ℝ) = 2000 := by
    rw [show ((16 * 2000 ^ 4 : ℕ) : ℝ) / 4 ^ 2 = (2000 : ℝ) ^ 4 by norm_num,
      show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have h2 : Real.sqrt ((16 * 2000 ^ 4 : ℕ) : ℝ) = 4 * 2000 ^ 2 := by
    rw [show ((16 * 2000 ^ 4 : ℕ) : ℝ) = ((4 : ℝ) * 2000 ^ 2) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  rw [h1, h2]
  norm_num

/-! ### The targets -/

/-- The four targets of `NOF/DisjRand/Interfaces.lean`, unpacked. -/
example : GammaXorDiscBound ∧ ParityApprox ∧ NofDisjRandLowerBound ∧ NofDisjQuarterLowerBound :=
  ⟨disjRandTargets.1, disjRandTargets.2.1, disjRandTargets.2.2.1, disjRandTargets.2.2.2⟩

/-- The three targets of `NOF/DisjRand/PartOneInterfaces.lean`, unpacked. -/
example : GammaRecurrence ∧ LambdaDecomposition ∧ Claim416 :=
  ⟨disjRandPartOneTargets.1, disjRandPartOneTargets.2.1, disjRandPartOneTargets.2.2⟩

end CommunicationComplexityChecks.DisjRandMain
