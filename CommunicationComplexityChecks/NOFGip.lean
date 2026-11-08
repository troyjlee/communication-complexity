import CommunicationComplexity

/-!
# Sanity checks for the generalized inner product lower bound

These examples test Stage 4 of `NOF_PLAN.md` (`NOF/GIP.lean`):

* the corners of one column at `k = 3`, written out by hand: the product over the four corners
  is `−1` when `s` and `t` differ on rows `1` and `2` (exactly one corner is all ones) and `1`
  when they agree on row `1`; averaging over row `0` gives `0` and `1`, as `expect_colCorner`
  says;
* the right side of the cube bound for `sgn ∘ gip` at `k = 3, n = 1` is `3/4`; at `n = 0` it is
  `1`; at `k = 1` (no doubled players) and `n = 1` it is `0`;
* at `k = 2` the exponential form is exactly `(1 − 2ε)² 2^n ≤ 4^c`, the inner-product bound
  `Examples.innerProduct_publicCoin_lowerBound`, and `gip_lowerBound_of` yields it for `gip 2 n`;
* at error `0` the logarithmic form gives the deterministic bound `n / 4^{k−1} ≤ c`;
* the conclusion is not vacuous: under the two hypotheses, `gip 2 1` has no exact protocol of cost
  `0`;
* the hypotheses of `GipLowerBound` are satisfiable: a fair coin has cost `0` and error `1/2`,
  where the exponential form reads `0 ≤ (1 − 2^{1−k})^n` and the logarithmic form does not apply;
  and at `n = 0` the problem is constant, a protocol of cost `0` and error `0` exists, and both
  forms hold with equality.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.NOF Finset
open scoped BigOperators

/-! ### The corners of one column at `k = 3` -/

private theorem gip_corners_three :
    (univ.erase (0 : Fin 3)).powerset = {∅, {1}, {2}, {1, 2}} := by
  decide

/-- The four corners of a column at `k = 3` and `i₀ = 0`: rows `1` and `2` come from `s` or `t`,
row `0` is `u`. -/
private theorem gip_colCorner_three (s t : Fin 3 → Bool) (u : Bool) :
    GIP.colCorner (0 : Fin 3) s t u =
      GIP.colSign ![u, s 1, s 2] * (GIP.colSign ![u, t 1, s 2] *
        (GIP.colSign ![u, s 1, t 2] * GIP.colSign ![u, t 1, t 2])) := by
  rw [GIP.colCorner, gip_corners_three, prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), prod_singleton]
  congr 1 <;> [skip; congr 1 <;> [skip; congr 1]] <;> congr 1 <;> ext i <;> fin_cases i <;> rfl

/-- `s` and `t` differ on rows `1` and `2`: only the corner `(1, s 1, t 2) = (1, 1, 1)` is all
ones. -/
example : GIP.colCorner (0 : Fin 3) ![true, true, false] ![true, false, true] true = -1 := by
  rw [gip_colCorner_three]
  simp [GIP.colSign, Fin.forall_fin_succ]

/-- `s` and `t` agree on row `1`: the corners `(1, 1, 1)` come in pairs. -/
example : GIP.colCorner (0 : Fin 3) ![true, true, false] ![true, true, true] true = 1 := by
  rw [gip_colCorner_three]
  simp [GIP.colSign, Fin.forall_fin_succ]

/-- Averaging over row `0`, by hand: `0` when `s` and `t` differ on rows `1` and `2`. -/
example : 𝔼 u, GIP.colCorner (0 : Fin 3) ![true, true, false] ![true, false, true] u = 0 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, gip_colCorner_three,
    gip_colCorner_three]
  simp [GIP.colSign, Fin.forall_fin_succ]

/-- The same average from `expect_colCorner`. -/
example : 𝔼 u, GIP.colCorner (0 : Fin 3) ![true, true, false] ![true, false, true] u = 0 := by
  rw [GIP.expect_colCorner, sub_eq_zero, eq_comm]
  exact Finset.prod_eq_one fun i hi => by fin_cases i <;> simp_all

/-! ### The right side of the cube bound -/

/-- **`k = 3`, `n = 1`**: the corner average is `1 − 1/4 = 3/4`. -/
example : 𝔼 a : Fin 3 → Fin 1 → Bool, 𝔼 b : Fin 3 → Fin 1 → Bool, |𝔼 z : Fin 1 → Bool,
    ∏ U ∈ (univ.erase (0 : Fin 3)).powerset,
      sgn ((gip 3 1).value (Function.update (U.piecewise b a) 0 z))| = 3 / 4 := by
  rw [GIP.cornerAvg]
  norm_num

/-- **`n = 0`**: the corner average is `1`. -/
example (k : ℕ) (i₀ : Fin k) : 𝔼 a : Fin k → Fin 0 → Bool, 𝔼 b : Fin k → Fin 0 → Bool,
    |𝔼 z : Fin 0 → Bool, ∏ U ∈ (univ.erase i₀).powerset,
      sgn ((gip k 0).value (Function.update (U.piecewise b a) i₀ z))| = 1 := by
  rw [GIP.cornerAvg, pow_zero]

/-- **`k = 1`, `n = 1`**: with no doubled players the corner average is `|𝔼_z sgn (z 0)| = 0`. -/
example : 𝔼 a : Fin 1 → Fin 1 → Bool, 𝔼 b : Fin 1 → Fin 1 → Bool, |𝔼 z : Fin 1 → Bool,
    ∏ U ∈ (univ.erase (0 : Fin 1)).powerset,
      sgn ((gip 1 1).value (Function.update (U.piecewise b a) 0 z))| = 0 := by
  rw [GIP.cornerAvg]
  norm_num

/-! ### The bound at `k = 2` and at error `0` -/

/-- **The `k = 2` instance of the exponential form** is the inner-product bound
`(1 − 2ε)² 2^n ≤ 4^c`. -/
private theorem gip_exp_form_two (n c : ℕ) (ε : ℝ) :
    (1 - 2 * ε) ^ 2 ^ (2 - 1) ≤ 2 ^ (c * 2 ^ (2 - 1)) * (1 - (1 / 2 : ℝ) ^ (2 - 1)) ^ n ↔
      (1 - 2 * ε) ^ 2 * 2 ^ n ≤ 4 ^ c := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have e : (2 : ℝ) ^ (c * 2 ^ (2 - 1)) * (1 - (1 / 2 : ℝ) ^ (2 - 1)) ^ n = 4 ^ c / 2 ^ n := by
    rw [show 2 ^ (2 - 1) = 2 from rfl, pow_mul']
    norm_num [div_eq_mul_inv]
    rw [one_div, inv_pow]
  rw [e, le_div_iff₀ h2, show 2 ^ (2 - 1) = 2 from rfl]

/-- At `k = 2`, `gip_lowerBound_of` gives the bound of
`Examples.innerProduct_publicCoin_lowerBound` for `gip 2 n`. -/
example (hD : NofDiscrepancyMethod) (hC : CubeBound) (n c : ℕ) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (h : HasNOFPublicCoinProtocol (gip 2 n) ε c) : (1 - 2 * ε) ^ 2 * 2 ^ n ≤ 4 ^ c :=
  (gip_exp_form_two n c ε).mp (gip_lowerBound_of hD hC 2 n ε c le_rfl hε h).1

/-- At error `0` the logarithmic form is the deterministic bound `n / 4^{k−1} ≤ c`. -/
example (hD : NofDiscrepancyMethod) (hC : CubeBound) (k n c : ℕ) (hk : 2 ≤ k)
    (h : HasNOFPublicCoinProtocol (gip k n) 0 c) : (n : ℝ) / 4 ^ (k - 1) ≤ c := by
  have := (gip_lowerBound_of hD hC k n 0 c hk (by norm_num) h).2 (by norm_num)
  simpa using this

/-- **The conclusion is not vacuous**: under the two hypotheses, `gip 2 1` (the AND of two bits)
has no exact protocol of cost `0`, since the exponential form would read `1 ≤ 1/2`. -/
example (hD : NofDiscrepancyMethod) (hC : CubeBound) :
    ¬ HasNOFPublicCoinProtocol (gip 2 1) 0 0 := by
  intro h
  have := (gip_lowerBound_of hD hC 2 1 0 0 le_rfl (by norm_num) h).1
  norm_num at this

/-! ### The hypotheses of `GipLowerBound` are satisfiable -/

/-- **A fair coin** has cost `0` and error `1/2` for `gip k n`. -/
private theorem gip_fairCoin (k n : ℕ) : HasNOFPublicCoinProtocol (gip k n) (1 / 2) 0 := by
  refine ⟨2, FinDist.uniform univ univ_nonempty, fun r => .output (decide (r = 1)),
    fun r _ => le_rfl, fun x _ => ?_⟩
  simp only [nofErrProb, nofWrong, NOFProtocol.run_output, FinDist.uniform, mem_univ,
    card_univ, Fintype.card_fin, Fin.sum_univ_two]
  cases (gip k n).value x <;> norm_num

/-- At the fair coin (`ε = 1/2`, `c = 0`) the exponential form reads `0 ≤ (1 − 2^{1−k})^n`, which
holds (for every `k`); the logarithmic form needs `ε < 1/2` and does not apply. -/
example (k n : ℕ) :
    (1 - 2 * (1 / 2 : ℝ)) ^ 2 ^ (k - 1) ≤
      2 ^ (0 * 2 ^ (k - 1)) * (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ n ∧ ¬ (1 / 2 : ℝ) < 1 / 2 := by
  refine ⟨?_, lt_irrefl _⟩
  have ht : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, zero_pow (by positivity), zero_mul, pow_zero,
    one_mul]
  exact pow_nonneg (by linarith) n

/-- **`n = 0`**: no columns, so `gip k 0` is constantly `false`, and outputting `false` is a
protocol of cost `0` and error `0`. -/
private theorem gip_zero_exact (k : ℕ) : HasNOFPublicCoinProtocol (gip k 0) 0 0 := by
  refine ⟨1, FinDist.uniform univ univ_nonempty, fun _ => .output false, fun _ _ => le_rfl,
    fun x _ => ?_⟩
  simp [nofErrProb, nofWrong]

/-- At `n = 0`, `ε = 0` and `c = 0` both forms hold with equality: `1 ≤ 1` and `0 ≤ 0`. -/
example (k : ℕ) :
    (1 - 2 * (0 : ℝ)) ^ 2 ^ (k - 1) = 2 ^ (0 * 2 ^ (k - 1)) * (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ 0 ∧
      ((0 : ℕ) : ℝ) / 4 ^ (k - 1) + Real.logb 2 (1 - 2 * 0) = ((0 : ℕ) : ℝ) := by
  simp

end CommunicationComplexityChecks
