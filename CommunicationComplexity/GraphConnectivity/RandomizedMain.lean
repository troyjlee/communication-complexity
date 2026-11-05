import CommunicationComplexity.GraphConnectivity.RandomizedLowerBound
import CommunicationComplexity.GraphConnectivity.RandomizedRecurrence

/-!
# Randomized connectivity: the unconditional theorems (Zhang, Theorems 5.1 and 1.2)

This file discharges the targets of `RandomizedInterfaces.lean` that concern protocols. The
chain is:

* `lemma52 : Lemma52` (`RandomizedRecurrence.lean`), from `lemma53` (`AlmostMonoEntropy.lean`),
  which uses `lemma46Weighted` and `shrinkFiberBound` (Stage 3);
* the conditional results of `RandomizedLowerBound.lean`: `bconnSmallErrorLowerBound_of`,
  `bconnRandomizedLowerBound_of`, `connRandomizedLowerBound_of` and the private-coin forms.

## Main results

* `bconnRandomizedLowerBound`: **Theorem 5.1**. For some `a > 0` and all `n ≥ n₀`, every
  public-coin protocol for `BConn n` with error `ε ∈ (0, 1/3)` has cost at least
  `a · n · log₂ (min (1/ε) n)`. With `N = 2n` vertices this is
  `R_ε(bConn_N) = Ω(N log min(1/ε, N))`.
* `connRandomizedLowerBound`: **Theorem 1.2**, the same for connectivity on `N` vertices with
  disjoint edge ownership.
* `bconnSmallErrorLowerBound`: the case `ε ≤ n^{-10}`, with `a = 1/5`.
* `bconn_privateCoin_lowerBound`, `conn_privateCoin_lowerBound`: the private-coin forms.
* Explicit forms with the constant `K = 7` of `lemma52_bound`:
  * `corruptionBound_bconn`: the corruption witness, a bound on the uniform mass of `δ`-almost
    `true` rectangles;
  * `bconn_smallError_explicit`: an inequality with no hidden constants for every `n ≥ 3`;
  * `bconn_smallError_threshold`: `(1/5) n log₂ n ≤ c` for `n ≥ 2^12100`.
* `conn_publicCoin_upperBound`: the existing deterministic protocol for connectivity
  (`conn_upperBound`) is a public-coin protocol of cost `O(N log N)` for every error `ε ≥ 0`.
  `conn_publicCoin_lowerBound_inv` gives the matching lower bound at error `1/N`. So the
  public-coin complexity of `N`-vertex connectivity at error `1/N` is `Θ(N log N)`.

No statement here assumes a target: every theorem is proved from the library alone.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv Real

/-! ### The targets -/

/-- The small-error case of Theorem 5.1, without hypotheses. -/
theorem bconnSmallErrorLowerBound : BConnSmallErrorLowerBound :=
  bconnSmallErrorLowerBound_of lemma52

/-- **Theorem 5.1**, the target statement of `RandomizedInterfaces.lean`: for some `a > 0` and
all `n ≥ n₀`, every public-coin protocol for `BConn n` with error `ε ∈ (0, 1/3)` has cost at
least `a · n · log₂ (min (1/ε) n)`. -/
theorem bconnRandomizedLowerBound : BConnRandomizedLowerBound :=
  bconnRandomizedLowerBound_of bconnSmallErrorLowerBound

/-- **Theorem 1.2**, the target statement of `RandomizedInterfaces.lean`: the bound of Theorem 5.1
for connectivity on `N` vertices with disjoint edge ownership. -/
theorem connRandomizedLowerBound : ConnRandomizedLowerBound :=
  connRandomizedLowerBound_of bconnRandomizedLowerBound

/-- **Theorem 5.1 for private coins.** -/
theorem bconn_privateCoin_lowerBound :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
      HasPrivateCoinProtocol (BConn n) ε c → a * n * Real.logb 2 (min ε⁻¹ n) ≤ c :=
  bconn_privateCoin_lowerBound_of bconnRandomizedLowerBound

/-- **Theorem 1.2 for private coins.** -/
theorem conn_privateCoin_lowerBound :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
      HasPrivateCoinProtocol (Conn (Fin N)) ε c → a * N * Real.logb 2 (min ε⁻¹ N) ≤ c :=
  conn_privateCoin_lowerBound_of connRandomizedLowerBound

/-! ### Explicit forms with `K = 7` -/

/-- The body of `Lemma52` with the explicit constant `7` (`lemma52_bound`). -/
theorem lemma52_body_seven : ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ → ∀ μ ν : FinDist (Perm (Fin n)),
    rejectMass μ ν ≤ δ → (μ.prod ν).entropy ≤ connRecBound 7 δ n :=
  fun _ hn _ hδ _ _ hΔ => lemma52_bound hn hδ hΔ

/-- **The corruption witness.** Under the uniform distribution on pairs of permutations of
`Fin n`, every rectangle that is `δ`-almost `true` for `BConn n` has mass at most
`2^{S'_{n,δ}} / (n!)²`, where `S'_{n,δ} = connRecBound 7 δ n`. -/
theorem corruptionBound_bconn {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    CorruptionBound (BConn n) (FinDist.uniform Finset.univ Finset.univ_nonempty) true δ
      ((2 : ℝ) ^ connRecBound 7 δ n / ((n.factorial : ℝ) * n.factorial)) :=
  corruptionBound_bconn_of lemma52_body_seven hn hδ

/-- **The explicit small-error bound.** For `n ≥ 3` and error `ε` with `ε n^10 ≤ 1`, every
public-coin protocol of cost `c` for `BConn n` has
`c ≥ (2/5) n log₂ n − 2n / ln 2 − 1 − (33/5) log₂ n − (28/5) n E(n)`. -/
theorem bconn_smallError_explicit {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : ε * (n : ℝ) ^ 10 ≤ 1)
    {c : ℕ} (hc : HasPublicCoinProtocol (BConn n) ε c) :
    2 / 5 * n * Real.logb 2 n - 2 * n / Real.log 2 - 1 - 33 / 5 * Real.logb 2 n -
      28 / 5 * n * logLogError n ≤ c := by
  have h := bconn_smallError_explicit_of (K := 7) (by norm_num) lemma52_body_seven hn hε hc
  have e1 : (1 + 4 * (7 : ℝ) / 5) = 33 / 5 := by norm_num
  have e2 : 4 / 5 * (7 : ℝ) = 28 / 5 := by norm_num
  rw [e1, e2] at h
  exact h

/-- **The explicit threshold.** For `n ≥ 2^12100` and error `ε` with `ε n^10 ≤ 1`, every
public-coin protocol of cost `c` for `BConn n` has `(1/5) n log₂ n ≤ c`. The exponent is
`⌈(12 · 7 + 26)²⌉ = 12100`. -/
theorem bconn_smallError_threshold {n : ℕ} (hn : 2 ^ 12100 ≤ n) {ε : ℝ}
    (hε : ε * (n : ℝ) ^ 10 ≤ 1) {c : ℕ} (hc : HasPublicCoinProtocol (BConn n) ε c) :
    1 / 5 * n * Real.logb 2 n ≤ c := by
  have hceil : ⌈(12 * (7 : ℝ) + 26) ^ 2⌉₊ = 12100 := by
    rw [show (12 * (7 : ℝ) + 26) ^ 2 = ((12100 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  exact bconn_smallError_threshold_of (K := 7) (by norm_num) lemma52_body_seven
    (by rw [hceil]; exact hn) hε hc

/-! ### The matching upper bound -/

/-- **Upper bound.** For all large `N`, connectivity on `N` vertices has a public-coin protocol of
cost at most `C · N · log₂ N` and error `ε` for every `ε ≥ 0`: the deterministic protocol of
`conn_upperBound`. -/
theorem conn_publicCoin_upperBound :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ k : ℕ,
      (k : ℝ) ≤ C * N * Real.logb 2 N ∧
        ∀ ε : ℝ, 0 ≤ ε → HasPublicCoinProtocol (Conn (Fin N)) ε k := by
  obtain ⟨C, N₀, h⟩ := conn_upperBound
  exact ⟨C, N₀, fun N hN => by
    obtain ⟨k, hk, hP⟩ := h N hN
    exact ⟨k, hk, fun ε hε => hP.hasPublicCoin hε⟩⟩

/-- **Lower bound at error `1/N`.** For some `a > 0` and all large `N`, every public-coin
protocol for connectivity on `N` vertices with error `1/N` has cost at least `a · N · log₂ N`.
With `conn_publicCoin_upperBound`, the public-coin complexity at error `1/N` is
`Θ(N log N)`. -/
theorem conn_publicCoin_lowerBound_inv :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : ℕ,
      HasPublicCoinProtocol (Conn (Fin N)) (1 / N) c → a * N * Real.logb 2 N ≤ c := by
  obtain ⟨a, ha, N₀, h⟩ := connRandomizedLowerBound
  refine ⟨a, ha, max N₀ 4, fun N hN c hc => ?_⟩
  have hN0 : N₀ ≤ N := le_of_max_le_left hN
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
  have hpos : (0 : ℝ) < N := by linarith
  have hε0 : (0 : ℝ) < 1 / N := by positivity
  have hε : (1 : ℝ) / N < 1 / 3 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith
  have key := h N hN0 (1 / N) hε0 hε c hc
  rwa [one_div, inv_inv, min_self] at key

end CommunicationComplexity.GraphConnectivity
