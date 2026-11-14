import CommunicationComplexity.NOF.Main
import CommunicationComplexity.NOF.DisjRand.Claim416
import CommunicationComplexity.NOF.DisjRand.Discrepancy
import CommunicationComplexity.NOF.DisjRand.Induction
import CommunicationComplexity.NOF.DisjRand.LowerBound
import CommunicationComplexity.NOF.DisjRand.ParityApprox
import CommunicationComplexity.NOF.DisjRand.Quarter
import CommunicationComplexity.NOF.DisjRand.Statistics

/-!
# Randomized NOF disjointness: the unconditional theorems

Stage 11 of `NOF_DISJ_RAND_PLAN.md`. This file discharges the conditional steps of the earlier
stages and collects the targets of `NOF/DisjRand/Interfaces.lean` and
`NOF/DisjRand/PartOneInterfaces.lean`. The chain is

* `lambdaDecomposition` (`NOF/DisjRand/Statistics.lean`, Stage 7): [She13] Theorem 4.12, with
  `c = 1/1024`;
* `claim416` (`NOF/DisjRand/Claim416.lean`, Stage 9b): [She13] Claim 4.16;
* `gammaRecurrence_of_claim416` (`NOF/DisjRand/Induction.lean`, Stage 9a): [She13] Lemma 4.15
  from the two, with the same `c`;
* `gammaXorDiscBound_of` (`NOF/DisjRand/Discrepancy.lean`, Stage 10): [She13] Theorem 4.18 and
  Corollary 4.19 (in the form of [RY15] Theorem 6) from Lemma 4.15, with `c₀ = 40000 / c + 1`;
* `parityApprox` (`NOF/DisjRand/ParityApprox.lean`, Stage 2): [RY15] Theorem 3;
* `nofDisjRand_lowerBound_of` (`NOF/DisjRand/LowerBound.lean`, Stage 4): [RY15] Theorem 2 from
  the discrepancy bound and `ParityApprox`, with `c₀' = 1 / (2^{64} √(c₀ + 1))` and `C₀ = 1`.

## Main results

* `gammaRecurrence`, `gammaXorDiscBound`: [She13] Lemma 4.15 and Corollary 4.19 without
  hypotheses; `gammaXorDiscBound_explicit` is the latter with `c₀ = 40000 · 1024 + 1 = 40960001`.
* `nofDisjRandLowerBound : NofDisjRandLowerBound`: **randomized disjointness is hard**
  ([She13] Theorem 1.1, [RY15] Theorem 2). For `k ≥ 2` players and error `ε ≤ 1/3`, a public-coin
  protocol for `nofDisj k n` costs `Ω(√n / (k 2^k))`; explicitly
  (`nofDisjRand_lowerBound_explicit`), `√n / (2^{77} k 2^k) − 1 ≤ c`.
* `disjRandTargets`: the four targets of `NOF/DisjRand/Interfaces.lean` (with Stage A's
  `nofDisjQuarterLowerBound`, [She12]'s `Ω((n / 4^k)^{1/4})`), without hypotheses;
  `disjRandPartOneTargets`: the three of `NOF/DisjRand/PartOneInterfaces.lean`.
* **Comparisons** of the right-hand sides of the explicit bounds:
  - `nofDisj_explicit_lt_rand`: the new bound is strictly larger than
    `nofDisj_lowerBound_explicit` (`NOF/Main.lean`, `n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4`) for
    every `k ≥ 2` once `n ≥ 2^{324}`; `nofDisj_explicit_lt_rand_of_six_le`: for `k ≥ 6`, for
    every `n`. (At `k = 2` the old bound is `n^{1/3}` times a coefficient `2^{77} / 10⁷ ≈ 2^{53.7}`
    times the new one's, so there the two right-hand sides cross near `n = 2^{322}`; the threshold
    `2^{324} = (2^{54})^6` is of the right order.)
  - `nofDisjQuarter_explicit_lt_rand`: the new bound is strictly larger than Stage A's
    `(n / 4^k)^{1/4} / 500 − 3` (`DisjRand.Quarter.lowerBound_explicit`) once
    `n ≥ 2^{308} k⁴ 4^k`.

No statement here assumes a target: every theorem is proved from the library alone.
-/

namespace CommunicationComplexity.NOF

/-! ### Part one: Sherstov's discrepancy bound -/

/-- **[She13] Lemma 4.15**, the target statement of `NOF/DisjRand/PartOneInterfaces.lean`: the
recurrence for `Γ`, with `c = 1/1024` (from `lambdaDecomposition`). -/
theorem gammaRecurrence : GammaRecurrence :=
  gammaRecurrence_of_claim416 lambdaDecomposition claim416

/-- **Sherstov's discrepancy bound** ([She13] Corollary 4.19 in the form of [RY15] Theorem 6),
the target statement of `NOF/DisjRand/Interfaces.lean`: for `k ≥ 2`, `m` independent blocks
drawn from `γ_{k,t}` and a cylinder intersection `C`, the fourth power of the correlation of `C`
with the parity of the number of disjoint blocks is at most `(c₀ k² 4^k / ℓ)^m`, where
`ℓ = gammaLen k t`. The constant is `c₀ = 40960001` (`gammaXorDiscBound_explicit`). -/
theorem gammaXorDiscBound : GammaXorDiscBound :=
  gammaXorDiscBound_of gammaRecurrence

/-- **Sherstov's discrepancy bound with an explicit constant**: the body of `GammaXorDiscBound`
with `c₀ = 40000 · 1024 + 1 = 40960001`, from `DisjRand.Disc.gammaXorDiscBound_explicit`
(`c₀ = 40000 / c + 1`) at the constant `c = 1/1024` of `DisjRand.St.lambdaDecomposition_explicit`
and `DisjRand.Ind.gammaRecurrence_explicit`. -/
theorem gammaXorDiscBound_explicit {k t m : ℕ} (hk : 2 ≤ k)
    {C : Set (Fin k → Fin m × Fin (DisjRand.gammaLen k t) → Bool)} (hC : IsCylIntersection C) :
    (∑ x, C.indicator (fun x => (∏ i, DisjRand.gamma k t (DisjRand.block x i)) *
        ∏ i, DisjRand.disjSign (DisjRand.block x i)) x) ^ 4 ≤
      (40960001 * k ^ 2 * 4 ^ k / DisjRand.gammaLen k t) ^ m := by
  have h := DisjRand.Disc.gammaXorDiscBound_explicit (c := 1 / 1024) (by norm_num)
    (DisjRand.Ind.gammaRecurrence_explicit
      (fun _ hα0 hα1 _ _ hk hm i => DisjRand.St.lambdaDecomposition_explicit hα0 hα1 hk hm i)
      claim416) k t m hk C hC
  have hc : (40000 / (1 / 1024) + 1 : ℝ) = 40960001 := by norm_num
  rwa [hc] at h

/-! ### The lower bound -/

/-- **Randomized disjointness with explicit constants**: for `k ≥ 2` players and error
`ε ≤ 1/3`, a public-coin protocol of cost `c` for `nofDisj k n` has
`√n / (2^{77} k 2^k) − 1 ≤ c`. This is `DisjRand.LB.lowerBound_explicit` at
`c₀ = 40960001` (`gammaXorDiscBound_explicit`), which gives the coefficient
`1 / (2^{64} √40960002)`, rounded down to `2^{−77}` via `√40960002 ≤ 2^{13}`. -/
theorem nofDisjRand_lowerBound_explicit {k n : ℕ} {ε : ℝ} {c : ℕ} (hk : 2 ≤ k)
    (hε : ε ≤ 1 / 3) (h : HasNOFPublicCoinProtocol (nofDisj k n) ε c) :
    1 / 2 ^ 77 * Real.sqrt n / (k * 2 ^ k) - 1 ≤ c := by
  have hlb := DisjRand.LB.lowerBound_explicit (c₀ := 40960001) (by norm_num)
    (fun _ _ _ hk _ hC => gammaXorDiscBound_explicit hk hC) parityApprox hk hε h
  have hs : Real.sqrt (40960001 + 1) ≤ 2 ^ 13 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcoef : (1 : ℝ) / 2 ^ 77 ≤ 1 / (2 ^ 64 * Real.sqrt (40960001 + 1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    calc 2 ^ 64 * Real.sqrt (40960001 + 1) ≤ 2 ^ 64 * 2 ^ 13 := by gcongr
      _ = 2 ^ 77 := by norm_num
  have hX : 0 ≤ Real.sqrt n / (k * 2 ^ k) := by positivity
  have hle : 1 / 2 ^ 77 * Real.sqrt n / (k * 2 ^ k) ≤
      1 / (2 ^ 64 * Real.sqrt (40960001 + 1)) * Real.sqrt n / (k * 2 ^ k) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hcoef hX
  linarith

/-- **Randomized disjointness is hard** ([She13] Theorem 1.1, in the form of [RY15] Theorem 2),
the target statement of `NOF/DisjRand/Interfaces.lean`: for `k ≥ 2` players and error
`ε ≤ 1/3`, a public-coin protocol of cost `c` for `nofDisj k n` has
`c₀ √n / (k 2^k) − C₀ ≤ c`, with `c₀ = 2^{−77}` and `C₀ = 1`
(`nofDisjRand_lowerBound_explicit`). It also follows as
`nofDisjRand_lowerBound_of gammaXorDiscBound parityApprox`. -/
theorem nofDisjRandLowerBound : NofDisjRandLowerBound :=
  ⟨1 / 2 ^ 77, by norm_num, 1, fun _ _ _ _ hk hε h => nofDisjRand_lowerBound_explicit hk hε h⟩

/-! ### The targets -/

/-- Every target of `NOF/DisjRand/Interfaces.lean`, without hypotheses. -/
theorem disjRandTargets :
    GammaXorDiscBound ∧ ParityApprox ∧ NofDisjRandLowerBound ∧ NofDisjQuarterLowerBound :=
  ⟨gammaXorDiscBound, parityApprox, nofDisjRandLowerBound, nofDisjQuarterLowerBound⟩

/-- Every target of `NOF/DisjRand/PartOneInterfaces.lean`, without hypotheses. -/
theorem disjRandPartOneTargets : GammaRecurrence ∧ LambdaDecomposition ∧ Claim416 :=
  ⟨gammaRecurrence, lambdaDecomposition, claim416⟩

/-! ### Comparison with the earlier randomized bounds -/

/-- `k 2^{k+1} ≤ 2^{2^k}` for `k ≥ 1`: with `k = j + 1`, `j + 1 ≤ 2^j` gives
`k 2^{k+1} ≤ 2^{2j+2}` and `2j + 2 ≤ 2^{j+1}`. -/
private theorem mul_two_pow_succ_le {k : ℕ} (hk : 1 ≤ k) : k * 2 ^ (k + 1) ≤ 2 ^ 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  calc (j + 1) * 2 ^ (j + 1 + 1) ≤ 2 ^ j * 2 ^ (j + 1 + 1) := Nat.mul_le_mul_right _ hj
    _ = 2 ^ (2 * j + 2) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ]; omega)

/-- `2^{23} k 2^k ≤ 5 · 10⁶ · 2^{2^k}` for `k ≥ 1` (from `mul_two_pow_succ_le` and
`2^{22} ≤ 5 · 10⁶`). -/
private theorem two_pow_23_le {k : ℕ} (hk : 1 ≤ k) :
    2 ^ 23 * k * 2 ^ k ≤ 5 * 10 ^ 6 * 2 ^ 2 ^ k := by
  calc 2 ^ 23 * k * 2 ^ k = 2 ^ 22 * (k * 2 ^ (k + 1)) := by ring
    _ ≤ 2 ^ 22 * 2 ^ 2 ^ k := Nat.mul_le_mul_left _ (mul_two_pow_succ_le hk)
    _ ≤ 5 * 10 ^ 6 * 2 ^ 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)

/-- `2^{55} k 2^k ≤ 2^{2^k}` for `k ≥ 6`: at `k = 6`, `6 · 2^{61} ≤ 2^{64}`; each step multiplies
the left side by `2(k + 1)/k ≤ 4` and squares the right side. -/
private theorem two_pow_55_le {k : ℕ} (hk : 6 ≤ k) : 2 ^ 55 * k * 2 ^ k ≤ 2 ^ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h4 : 4 ≤ 2 ^ 2 ^ k :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num)
            (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k)))
    calc 2 ^ 55 * (k + 1) * 2 ^ (k + 1) = 2 ^ 56 * 2 ^ k * (k + 1) := by ring
      _ ≤ 2 ^ 56 * 2 ^ k * (2 * k) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (2 ^ 55 * k * 2 ^ k) := by ring
      _ ≤ 4 * 2 ^ 2 ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ 2 ^ 2 ^ k * 2 ^ 2 ^ k := Nat.mul_le_mul_right _ h4
      _ = 2 ^ 2 ^ (k + 1) := by rw [← sq, ← pow_mul, ← pow_succ]

/-- `2^{77} k 2^k ≤ 5 · 10⁶ · 2^{2^k}` for `k ≥ 6` (from `two_pow_55_le` and
`2^{22} ≤ 5 · 10⁶`). -/
private theorem two_pow_77_le {k : ℕ} (hk : 6 ≤ k) :
    2 ^ 77 * k * 2 ^ k ≤ 5 * 10 ^ 6 * 2 ^ 2 ^ k := by
  calc 2 ^ 77 * k * 2 ^ k = 2 ^ 22 * (2 ^ 55 * k * 2 ^ k) := by ring
    _ ≤ 2 ^ 22 * 2 ^ 2 ^ k := Nat.mul_le_mul_left _ (two_pow_55_le hk)
    _ ≤ 5 * 10 ^ 6 * 2 ^ 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)

/-- **The new bound beats the old one for large `n`.** For every `k ≥ 2` and `n ≥ 2^{324}`, the
right-hand side of `nofDisj_lowerBound_explicit` (`NOF/Main.lean`, [LS09]),
`n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4`, is strictly below the right-hand side
`√n / (2^{77} k 2^k) − 1` of `nofDisjRand_lowerBound_explicit`. Proof: `n^{1/(k+1)} ≤ n^{1/3}`,
`√n = n^{1/3} n^{1/6}` with `n^{1/6} ≥ 2^{54}`, and `2^{77} k 2^k ≤ 2^{54} · 5 · 10⁶ · 2^{2^k}`
(`two_pow_23_le`), so the leading terms compare and `−4 < −1`. -/
theorem nofDisj_explicit_lt_rand {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ^ 324 ≤ n) :
    1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k - 4 <
      1 / 2 ^ 77 * Real.sqrt n / (k * 2 ^ k) - 1 := by
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans Nat.one_le_two_pow hn
  have hx0 : (0 : ℝ) < n := by linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have h1 : (n : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have h2 : Real.sqrt n = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    norm_num
  have h3 : (2 : ℝ) ^ 54 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    have hn' : ((2 : ℝ) ^ 54) ^ 6 ≤ n := by
      have : ((2 ^ 324 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      calc ((2 : ℝ) ^ 54) ^ 6 = ((2 ^ 324 : ℕ) : ℝ) := by
            rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ n := this
    calc (2 : ℝ) ^ 54 = (((2 : ℝ) ^ 54) ^ 6) ^ ((6 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ = (((2 : ℝ) ^ 54) ^ 6) ^ (1 / 6 : ℝ) := by norm_num
      _ ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hn' (by norm_num)
  have h4 : (2 : ℝ) ^ 23 * k * 2 ^ k ≤ 5 * 10 ^ 6 * 2 ^ 2 ^ k := by
    exact_mod_cast two_pow_23_le (by omega)
  have hy0 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
  have hlead : 1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k ≤
      1 / 2 ^ 77 * Real.sqrt n / (k * 2 ^ k) := by
    rw [h2, div_le_div_iff₀ (by positivity) (mul_pos hkpos (by positivity))]
    calc 1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) * (k * 2 ^ k)
        ≤ 1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / 3 : ℝ) * (k * 2 ^ k) := by gcongr
      _ = 1 / 2 ^ 77 * (n : ℝ) ^ (1 / 3 : ℝ) * 2 ^ 54 * (2 ^ 23 * k * 2 ^ k) / (5 * 10 ^ 6) := by
          ring
      _ ≤ 1 / 2 ^ 77 * (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) *
            (5 * 10 ^ 6 * 2 ^ 2 ^ k) / (5 * 10 ^ 6) := by gcongr
      _ = 1 / 2 ^ 77 * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) * 2 ^ 2 ^ k := by ring
  linarith

/-- **For `k ≥ 6` the new bound beats the old one for every `n`.** Here
`2^{77} k 2^k ≤ 5 · 10⁶ · 2^{2^k}` (`two_pow_77_le`) and `n^{1/(k+1)} ≤ √n`, so the leading
term of `nofDisj_lowerBound_explicit` is at most that of `nofDisjRand_lowerBound_explicit`, and
`−4 < −1`. -/
theorem nofDisj_explicit_lt_rand_of_six_le {k : ℕ} (hk : 6 ≤ k) (n : ℕ) :
    1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k - 4 <
      1 / 2 ^ 77 * Real.sqrt n / (k * 2 ^ k) - 1 := by
  have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have h1 : (n : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ Real.sqrt n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, Real.zero_rpow (one_div_pos.mpr hk1).ne', Real.sqrt_zero]
    · rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have h4 : (2 : ℝ) ^ 77 * k * 2 ^ k ≤ 5 * 10 ^ 6 * 2 ^ 2 ^ k := by
    exact_mod_cast two_pow_77_le hk
  have hlead : 1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k ≤
      1 / 2 ^ 77 * Real.sqrt n / (k * 2 ^ k) := by
    rw [div_le_div_iff₀ (by positivity) (mul_pos hkpos (by positivity))]
    calc 1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) * (k * 2 ^ k)
        ≤ 1 / (5 * 10 ^ 6) * Real.sqrt n * (k * 2 ^ k) := by gcongr
      _ = 1 / 2 ^ 77 * Real.sqrt n * (2 ^ 77 * k * 2 ^ k) / (5 * 10 ^ 6) := by ring
      _ ≤ 1 / 2 ^ 77 * Real.sqrt n * (5 * 10 ^ 6 * 2 ^ 2 ^ k) / (5 * 10 ^ 6) := by gcongr
      _ = 1 / 2 ^ 77 * Real.sqrt n * 2 ^ 2 ^ k := by ring
  linarith

/-- **The new bound beats [She12]'s for large `n`.** For `k ≥ 2` and `n ≥ 2^{308} k⁴ 4^k`, the
right-hand side of Stage A's `DisjRand.Quarter.lowerBound_explicit`,
`(n / 4^k)^{1/4} / 500 − 3`, is strictly below the right-hand side `√n / (2^{77} k 2^k) − 1` of
`nofDisjRand_lowerBound_explicit`. With `Y = (n / 4^k)^{1/4}`, `√n = 2^k Y²`, so the new leading
term is `Y · Y / (2^{77} k) ≥ Y` once `Y ≥ 2^{77} k`, i.e. once `n ≥ 2^{308} k⁴ 4^k`. -/
theorem nofDisjQuarter_explicit_lt_rand {k n : ℕ} (hk : 2 ≤ k)
    (hn : 2 ^ 308 * k ^ 4 * 4 ^ k ≤ n) :
    1 / 500 * ((n : ℝ) / 4 ^ k) ^ (1 / 4 : ℝ) - 3 <
      1 / 2 ^ 77 * Real.sqrt n / (k * 2 ^ k) - 1 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
  have h4k : (0 : ℝ) < 4 ^ k := by positivity
  have hnk : 0 ≤ (n : ℝ) / 4 ^ k := by positivity
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  set Y := ((n : ℝ) / 4 ^ k) ^ (1 / 4 : ℝ) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hnk _
  have hY4 : Y ^ 4 = n / 4 ^ k := by
    rw [← Real.rpow_natCast Y 4, hY, ← Real.rpow_mul hnk]
    norm_num
  have hsq : Real.sqrt n = 2 ^ k * Y ^ 2 := by
    have hn_eq : (n : ℝ) = (2 ^ k * Y ^ 2) ^ 2 := by
      calc (n : ℝ) = 4 ^ k * (n / 4 ^ k) := by field_simp
        _ = (2 ^ k * Y ^ 2) ^ 2 := by rw [← hY4, h4]; ring
    rw [hn_eq, Real.sqrt_sq (by positivity)]
  have hYge : (2 : ℝ) ^ 77 * k ≤ Y := by
    have h1 : ((2 : ℝ) ^ 77 * k) ^ 4 ≤ Y ^ 4 := by
      rw [hY4, le_div_iff₀ h4k]
      have : ((2 ^ 308 * k ^ 4 * 4 ^ k : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_ofNat] at this
      calc ((2 : ℝ) ^ 77 * k) ^ 4 * 4 ^ k = 2 ^ (77 * 4) * k ^ 4 * 4 ^ k := by
            rw [mul_pow, ← pow_mul]
        _ ≤ (n : ℝ) := this
    exact (pow_le_pow_iff_left₀ (by positivity) hY0 (by norm_num)).mp h1
  have hpos : (0 : ℝ) < 2 ^ 77 * k := mul_pos (by positivity) hkpos
  have hlead : 1 / 500 * Y ≤ 1 / 2 ^ 77 * Real.sqrt n / (k * 2 ^ k) := by
    rw [hsq]
    calc 1 / 500 * Y ≤ Y := by linarith
      _ ≤ Y * (Y / (2 ^ 77 * k)) := by
          apply le_mul_of_one_le_right hY0
          rw [le_div_iff₀ hpos]
          linarith
      _ = 1 / 2 ^ 77 * (2 ^ k * Y ^ 2) / (k * 2 ^ k) := by
          field_simp
  linarith

end CommunicationComplexity.NOF
