import CommunicationComplexity.Disjointness.Corruption
import CommunicationComplexity.Randomized.Amplification

/-!
# Randomized Disjointness

`R_{1/3}(DISJ_n) = Θ(n)`, for public and for private coins.

* `disjointness_smallError`: a public-coin protocol for `DISJ_{4k-1}` with error `1/156` and cost
  `c` satisfies `1/4 ≤ 2^c · 18 · 2^(-κk)`. This is the corruption bound with `δ = 1/38`,
  `ν(DISJ = true) = 1/2` and the witness (5):
  `1/2 - 1/156 - (1/156)/(1/38) = 1/4`.
* `disjointness_smallError_linear`: hence `κk - 7 ≤ c`, since `18 · 2^(-7) < 1/4`.
* `hasPublicCoin_amplify_third`: majority over `81` runs takes error `1/3` to `1/156`, because
  `2/3 · (8/9)^40 ≤ 1/156`.
* `disjointnessCastReduction`: `DISJ_m` reduces to `DISJ_n` for `m ≤ n` by embedding `Fin m`
  into `Fin n`.
* `disjointness_publicCoin_linear`: there are `a > 0` and `n₀` such that every public-coin
  protocol for `DISJ_n` with error `1/3`, for `n ≥ n₀`, has cost at least `a n`. Take
  `k = ⌊(n+1)/4⌋`, so `4k - 1 ≤ n` and `k ≥ n/8`, and `n₀` with `k ≥ k₀` and `κk ≥ 14`; then
  `81c ≥ κk - 7 ≥ κk/2`, and `a = κ/1296` works.
* `disjointness_privateCoin_linear`: the same for private coins, by the public-coin simulation.
* `disjointness_publicCoin_upper`: `n + 1` bits suffice, by the deterministic protocol.
-/

namespace CommunicationComplexity.Examples

open Disjointness Real

variable {k : ℕ}

/-- **Small-error bound**, exponential form: a public-coin protocol for `DISJ_{4k-1}` with error
`1/156` and cost `c` has `1/4 ≤ 2^c · 18 · 2^(-κk)`. -/
theorem disjointness_smallError (hk : 1 ≤ k) (hlog : logb 2 (2 * k + 1) ≤ denseExponent * k)
    {c : ℕ} (h : HasPublicCoinProtocol (disjointness (4 * k - 1)) (1 / 156) c) :
    (1 : ℝ) / 4 ≤ 2 ^ c * (18 * tau k) := by
  have := h.corruption_le (ν := hardDist hk) (b := true) (fun p _ => Set.mem_univ p)
    (by norm_num) (corruptionBound_hardDist hk hlog)
  rw [hardDist_disjoint] at this
  norm_num at this ⊢
  linarith

/-- **Small-error bound**, linear form: `κk - 7 ≤ c`. -/
theorem disjointness_smallError_linear (hk : 1 ≤ k)
    (hlog : logb 2 (2 * k + 1) ≤ denseExponent * k) {c : ℕ}
    (h : HasPublicCoinProtocol (disjointness (4 * k - 1)) (1 / 156) c) :
    denseExponent * k - 7 ≤ c := by
  have h1 := disjointness_smallError hk hlog h
  by_contra hlt
  push Not at hlt
  have e : (2 : ℝ) ^ c * tau k = 2 ^ ((c : ℝ) - denseExponent * k) := by
    rw [tau, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    ring_nf
  have h2 : (2 : ℝ) ^ ((c : ℝ) - denseExponent * k) < 2 ^ (-7 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h3 : (2 : ℝ) ^ (-7 : ℝ) = 1 / 128 := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  have : (2 : ℝ) ^ c * (18 * tau k) = 18 * 2 ^ ((c : ℝ) - denseExponent * k) := by
    rw [← e]; ring
  rw [this] at h1
  rw [h3] at h2
  linarith

/-- **Amplification from `1/3` to `1/156`**: majority of `81` runs, since
`2/3 · (8/9)^40 ≤ 1/156`. -/
theorem hasPublicCoin_amplify_third {X Y : Type*} {P : Problem X Y} {c : ℕ}
    (h : HasPublicCoinProtocol P (1 / 3) c) : HasPublicCoinProtocol P (1 / 156) (81 * c) := by
  have := CommunicationComplexity.HasPublicCoinProtocol.amplify h (by norm_num) (by norm_num) 40
  refine CommunicationComplexity.HasPublicCoinProtocol.mono this ?_ (by norm_num)
  norm_num

/-- Padding: `DISJ_m` reduces to `DISJ_n` for `m ≤ n` by embedding the ground set. -/
def disjointnessCastReduction {m n : ℕ} (h : m ≤ n) :
    (disjointness m).Reduction (disjointness n) where
  mapA x := x.map (Fin.castLEEmb h)
  mapB y := y.map (Fin.castLEEmb h)
  valid _ _ _ := Set.mem_univ _
  value_eq x y _ := by simp [disjointness, Finset.disjoint_map]

/-- **Randomized Disjointness, public coins**: `R_{1/3}(DISJ_n) = Ω(n)`. -/
theorem disjointness_publicCoin_linear :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ c : ℕ,
      HasPublicCoinProtocol (disjointness n) (1 / 3) c → a * (n : ℝ) ≤ (c : ℝ) := by
  obtain ⟨k₀, hk₀, hlog⟩ := exists_logb_two_mul_add_one_le denseExponent_pos
  have hκ := denseExponent_pos
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (14 / denseExponent)
  refine ⟨denseExponent / 1296, by positivity, 4 * max k₀ K₁ + 8, fun n hn c h => ?_⟩
  have hkK : max k₀ K₁ ≤ (n + 1) / 4 := by omega
  have hk1 : 1 ≤ (n + 1) / 4 := le_trans hk₀ (le_trans (le_max_left _ _) hkK)
  have hkn : 4 * ((n + 1) / 4) - 1 ≤ n := by omega
  have h' := HasPublicCoinProtocol.of_reduction (disjointnessCastReduction hkn) h
  have hlin := disjointness_smallError_linear hk1
    (hlog _ (le_trans (le_max_left _ _) hkK)) (hasPublicCoin_amplify_third h')
  have hK : (K₁ : ℝ) ≤ ((n + 1) / 4 : ℕ) := by exact_mod_cast le_trans (le_max_right _ _) hkK
  have h14 : 14 ≤ denseExponent * ((n + 1) / 4 : ℕ) := by
    rw [div_lt_iff₀ hκ] at hK₁
    nlinarith
  have h8 : (n : ℝ) ≤ 8 * ((n + 1) / 4 : ℕ) := by
    exact_mod_cast (show n ≤ 8 * ((n + 1) / 4) by omega)
  push_cast at hlin
  nlinarith

/-- **Randomized Disjointness, private coins**: `R^{priv}_{1/3}(DISJ_n) = Ω(n)`. -/
theorem disjointness_privateCoin_linear :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ c : ℕ,
      HasPrivateCoinProtocol (disjointness n) (1 / 3) c → a * (n : ℝ) ≤ (c : ℝ) := by
  obtain ⟨a, ha, n₀, h⟩ := disjointness_publicCoin_linear
  exact ⟨a, ha, n₀, fun n hn c hc => h n hn c hc.hasPublicCoin⟩

/-- **The matching upper bound**: `n + 1` bits suffice, by the deterministic protocol. -/
theorem disjointness_publicCoin_upper (n : ℕ) :
    HasPublicCoinProtocol (disjointness n) (1 / 3) (n + 1) :=
  ((hasProtocol_detComplexity _).mono (disjointness_detComplexity_le n)).hasPublicCoin
    (by norm_num)

end CommunicationComplexity.Examples
