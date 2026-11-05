import CommunicationComplexity.GraphConnectivity.RandomizedInterfaces
import CommunicationComplexity.GraphConnectivity.NondeterministicLowerBound
import CommunicationComplexity.Bounds.Corruption
import CommunicationComplexity.Randomized.Amplification
import CommunicationComplexity.Examples.RandomizedDisjointness

/-!
# Theorems 5.1 and 1.2 from Lemma 5.2

This file derives Zhang's Theorem 5.1 (`R_ε(bConn_N) = Ω(N log min(1/ε, N))`) and its graph form,
Theorem 1.2, from Lemma 5.2. It is Stage 6 of `RANDOMIZED_CONNECTIVITY_PLAN.md`.

**Everything here is conditional on Lemma 5.2.** The theorems take `Lemma52` (or the body of
`Lemma52` for a fixed constant `K`) as a hypothesis. They become unconditional once `Lemma52` is
proved.

## Main declarations

* `connRecBound_le`: the solved recurrence,
  `S'_{n,δ} ≤ (4/5) n (2 log₂ n + K E(n) + K √δ n³ log₂ n)` for `n ≥ 1` and `K, δ ≥ 0`.
* `corruptionBound_bconn_of`: from the body of `Lemma52`, the corruption bound
  `CorruptionBound (BConn n) unif true δ (2 ^ S'_{n,δ} / (n! · n!))` under the uniform
  distribution on all inputs.
* `bconn_smallError_explicit_of`: an explicit inequality with no hidden constants. For `n ≥ 3`,
  error `ε` with `ε n^10 ≤ 1`, and cost `c`,
  `(2/5) n log₂ n − 2n / ln 2 − 1 − (1 + 4K/5) log₂ n − (4/5) K n E(n) ≤ c`.
* `bconn_smallError_threshold_of`: hence `(1/5) n log₂ n ≤ c` for `n ≥ 2 ^ ⌈(12K + 26)²⌉₊`.
* `bconnSmallErrorLowerBound_of : Lemma52 → BConnSmallErrorLowerBound`, with `a = 1/5`.
* `bconnRandomizedLowerBound_of : BConnSmallErrorLowerBound → BConnRandomizedLowerBound`, with
  `a = a₀ / 5670` and `n₀' = max n₀ 64`, where `a₀, n₀` are the small-error constants.
* `connRandomizedLowerBound_of : BConnRandomizedLowerBound → ConnRandomizedLowerBound`, with
  `a' = a / 16` and `N₀ = max (4 n₀) 64`.
* `bconn_privateCoin_lowerBound_of`, `conn_privateCoin_lowerBound_of`: the private-coin forms.

## Proof outline

1. **Recurrence.** With the nonnegative, nondecreasing term
   `g(n) = 2 log₂ n + K (E(n) + √δ n³ log₂ n)` (`connRecTerm`), induction as in `rectLog_le`
   gives `S'_n ≤ (4/5) n g(n)`, because `(4n/(4n+1)) · ((4/5)(n−1) + 1) = 4n/5`.
2. **Corruption witness.** For a nonempty rectangle `A × B` that is `δ`-almost 1-monochromatic
   under the uniform distribution, `unif A ⊗ unif B = unif (A × B)` has rejection mass at most
   `δ`, so Lemma 5.2 bounds its entropy `log₂ (|A| |B|)` by `S'_{n,δ}`. The mass of `A × B` is
   `|A| |B| / (n!)²`. This is plan §2, departure 1: the transcript argument of the paper is
   replaced by the library's corruption bound `HasPublicCoinProtocol.corruption_le`.
3. **Small error.** Take `δ = n^{-8}`, so `√δ n⁴ = 1`. Under the uniform distribution
   `BConn n` accepts with probability `n!(n−1)!/(n!)² = 1/n` (`card_bconn_accepting`), and
   `ε n^10 ≤ 1` gives `1/n − ε − ε/δ ≥ 1/(2n)` for `n ≥ 3`. The corruption bound gives
   `2 log₂ n! − log₂ (2n) − S'_{n,δ} ≤ c`; step 1 and `log₂ n! ≥ n log₂ n − n / ln 2` give the
   explicit inequality. The remainder estimate `smallError_remainder_le` uses
   `log₂ x ≤ 3 (√x − 1)` for `x = log₂ (n + 2) ≥ 1`, from `log y ≤ y − 1`; no limits.
   The resulting threshold depends on the constant `K` of Lemma 5.2. For the plan's `K = 7` it
   is `2 ^ 12100`.
4. **All errors** (plan §2, departure 7). For `ε n^10 ≤ 1` the small-error bound applies
   directly. For `n^{-10} < ε ≤ 1/64`, the majority of `2t + 1` runs
   (`HasPublicCoinProtocol.amplify`) with `t = ⌈20 log₂ n / log₂ (1/ε)⌉₊` has error
   `2ε(4ε(1−ε))^t ≤ (√ε)^t ≤ n^{-10}` at cost `(2t+1) c`, and
   `(2t + 1) log₂ (1/ε) ≤ 70 log₂ n`. For `1/64 < ε < 1/3`, first amplify to error `1/156` at
   cost `81 c` (`hasPublicCoin_amplify_third`) and use `log₂ min(1/ε, n) ≤ 6 ≤ log₂ min(156, n)`.
5. **Graphs.** `BConn ⌊N/4⌋` reduces to `Conn (Fin N)` through the port gadget, relabelling and
   padding, as in `hasCertificates_bconn_of_conn`. For `N ≥ 64`, `⌊N/4⌋ ≥ N/8` and
   `log₂ min(1/ε, N) ≤ 2 log₂ min(1/ε, ⌊N/4⌋)`.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv Real

/-! ### The solved recurrence -/

/-- The inhomogeneous term `g(n) = 2 log₂ n + K (E(n) + √δ n³ log₂ n)` of the recurrence for
`connRecBound K δ`. It is used only for `n ≥ 1`. -/
noncomputable def connRecTerm (K δ : ℝ) (n : ℕ) : ℝ :=
  2 * logb 2 n + K * (logLogError n + Real.sqrt δ * (n : ℝ) ^ 3 * logb 2 n)

theorem connRecTerm_nonneg {K δ : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ connRecTerm K δ n := by
  have h1 := logb_natCast_nonneg hn
  have h2 := logLogError_nonneg n
  have h3 : 0 ≤ Real.sqrt δ * (n : ℝ) ^ 3 * logb 2 n :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg δ) (by positivity)) h1
  have h4 := mul_nonneg hK (add_nonneg h2 h3)
  unfold connRecTerm
  linarith

theorem connRecTerm_mono {K δ : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 1 ≤ n) :
    connRecTerm K δ n ≤ connRecTerm K δ (n + 1) := by
  have hL0 := logb_natCast_nonneg hn
  have hL : logb 2 (n : ℝ) ≤ logb 2 ((n + 1 : ℕ) : ℝ) :=
    logb_le_logb_of_le one_lt_two (by exact_mod_cast hn) (by push_cast; linarith)
  have hp : (n : ℝ) ^ 3 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg n) (by push_cast; linarith) 3
  have hprod : Real.sqrt δ * (n : ℝ) ^ 3 * logb 2 n ≤
      Real.sqrt δ * ((n + 1 : ℕ) : ℝ) ^ 3 * logb 2 ((n + 1 : ℕ) : ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg δ)) hL hL0 (by positivity)
  have hK' := mul_le_mul_of_nonneg_left (add_le_add (logLogError_mono n) hprod) hK
  unfold connRecTerm
  linarith

/-- `S'_n ≤ (4/5) n g(n)` for `n ≥ 1`, by induction on `n`. -/
theorem connRecBound_le_connRecTerm {K δ : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 1 ≤ n) :
    connRecBound K δ n ≤ 4 / 5 * n * connRecTerm K δ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [connRecBound_one]
    have := connRecTerm_nonneg (δ := δ) hK (le_refl 1)
    push_cast
    linarith
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    show connRecBound K δ (k + 2) ≤ 4 / 5 * ((k + 2 : ℕ) : ℝ) * connRecTerm K δ (k + 2)
    have hrec := connRecBound_recurrence K δ k
    have hg0 := connRecTerm_nonneg (δ := δ) hK (n := k + 2) (by omega)
    have hgdef : connRecTerm K δ (k + 2) = 2 * logb 2 ((k : ℝ) + 2) +
        K * (logLogError (k + 2) + Real.sqrt δ * ((k : ℝ) + 2) ^ 3 * logb 2 ((k : ℝ) + 2)) := by
      unfold connRecTerm
      push_cast
      rfl
    have hS : connRecBound K δ (k + 1) ≤ 4 / 5 * ((k : ℝ) + 1) * connRecTerm K δ (k + 2) := by
      have := ih.trans (mul_le_mul_of_nonneg_left (connRecTerm_mono hK hm) (by positivity))
      push_cast at this
      exact this
    have hpos : (0 : ℝ) < 1 + 1 / (4 * ((k : ℝ) + 2)) := by positivity
    have hexp : (1 + 1 / (4 * ((k : ℝ) + 2))) * (4 / 5 * ((k : ℝ) + 2) * connRecTerm K δ (k + 2)) =
        (4 / 5 * ((k : ℝ) + 1) + 1) * connRecTerm K δ (k + 2) := by
      field_simp
      ring
    have key : (1 + 1 / (4 * ((k : ℝ) + 2))) * connRecBound K δ (k + 2) ≤
        (1 + 1 / (4 * ((k : ℝ) + 2))) * (4 / 5 * ((k : ℝ) + 2) * connRecTerm K δ (k + 2)) := by
      rw [hexp, hrec]
      linarith
    push_cast
    exact le_of_mul_le_mul_left key hpos

/-- **The solved recurrence of Lemma 5.2.** For `K, δ ≥ 0` and `n ≥ 1`,
`S'_{n,δ} ≤ (4/5) n (2 log₂ n + K E(n) + K √δ n³ log₂ n)`. This is the paper's
`S'_{n,δ} ≤ (8/5) n log n + O(n log log n + √δ n⁴ log n)` with explicit constants.
The hypothesis `0 ≤ δ` is not used by the proof, since `Real.sqrt` is nonnegative everywhere; it
is kept so that `√δ` appears only for `δ ≥ 0`, as in the plan's conventions. -/
theorem connRecBound_le {K δ : ℝ} (hK : 0 ≤ K) (_hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n) :
    connRecBound K δ n ≤ 4 / 5 * n * (2 * Real.logb 2 n + K * logLogError n +
      K * Real.sqrt δ * (n : ℝ) ^ 3 * Real.logb 2 n) := by
  have h := connRecBound_le_connRecTerm (δ := δ) hK hn
  have he : connRecTerm K δ n = 2 * Real.logb 2 n + K * logLogError n +
      K * Real.sqrt δ * (n : ℝ) ^ 3 * Real.logb 2 n := by
    unfold connRecTerm
    ring
  rwa [he] at h

/-! ### The corruption witness -/

/-- The product of the uniform distributions on nonempty finsets `s` and `t` is the uniform
distribution on `s ×ˢ t`. -/
theorem prod_uniform_eq_uniform_product {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (s : Finset α) (t : Finset β) (hs : s.Nonempty) (ht : t.Nonempty) :
    (FinDist.uniform s hs).prod (FinDist.uniform t ht) =
      FinDist.uniform (s ×ˢ t) (hs.product ht) := by
  apply FinDist.ext
  funext p
  rw [FinDist.prod_prob, FinDist.uniform_prob, FinDist.uniform_prob, FinDist.uniform_prob,
    Finset.card_product]
  simp only [Finset.mem_product]
  by_cases h1 : p.1 ∈ s <;> by_cases h2 : p.2 ∈ t <;> simp [h1, h2, mul_comm]

/-- **The corruption witness from Lemma 5.2.** Assume the body of `Lemma52` for a constant `K`.
Under the uniform distribution on `Perm (Fin n) × Perm (Fin n)`, every `δ`-almost
1-monochromatic rectangle of `BConn n` has mass at most `2 ^ S'_{n,δ} / (n! · n!)`. -/
theorem corruptionBound_bconn_of {K : ℝ}
    (hK : ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ → ∀ μ ν : FinDist (Perm (Fin n)),
      rejectMass μ ν ≤ δ → (μ.prod ν).entropy ≤ connRecBound K δ n)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    CorruptionBound (BConn n) (FinDist.uniform Finset.univ Finset.univ_nonempty) true δ
      ((2 : ℝ) ^ connRecBound K δ n / ((n.factorial : ℝ) * n.factorial)) := by
  classical
  intro A B hAB
  set A' : Finset (Perm (Fin n)) := Finset.univ.filter (· ∈ A) with hA'
  set B' : Finset (Perm (Fin n)) := Finset.univ.filter (· ∈ B) with hB'
  set F : ℝ := (n.factorial : ℝ) * n.factorial with hFdef
  have hF0 : 0 < F := by positivity
  have hcardU : ((Finset.univ : Finset (Perm (Fin n) × Perm (Fin n))).card : ℝ) = F := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    push_cast
    rfl
  have hR : (FinDist.uniform (Finset.univ : Finset (Perm (Fin n) × Perm (Fin n)))
      Finset.univ_nonempty).eventMass (A ×ˢ B) = ((A' ×ˢ B').card : ℝ) / F := by
    rw [FinDist.eventMass_uniform, hcardU]
    congr 3
    ext p
    simp [A', B', Set.mem_prod]
  set C := (A' ×ˢ B').filter fun p => (BConn n).value p.1 p.2 = false with hC
  have hbad : (FinDist.uniform (Finset.univ : Finset (Perm (Fin n) × Perm (Fin n)))
      Finset.univ_nonempty).eventMass ((A ×ˢ B) ∩ {p | (BConn n).value p.1 p.2 ≠ true}) =
      (C.card : ℝ) / F := by
    rw [FinDist.eventMass_uniform, hcardU]
    congr 3
    ext p
    simp [A', B', C, Set.mem_prod]
  rw [hR, hbad] at hAB
  rw [hR]
  have hM0 : 0 ≤ (2 : ℝ) ^ connRecBound K δ n / F := by positivity
  rcases (A' ×ˢ B').eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hM0
  obtain ⟨hA, hB⟩ := Finset.nonempty_product.1 hne
  have hpos : (0 : ℝ) < (A' ×ˢ B').card := by exact_mod_cast hne.card_pos
  have hCle : (C.card : ℝ) ≤ δ * (A' ×ˢ B').card := by
    rw [← mul_div_assoc] at hAB
    exact (div_le_div_iff_of_pos_right hF0).1 hAB
  have hprod := prod_uniform_eq_uniform_product A' B' hA hB
  have hrej : rejectMass (FinDist.uniform A' hA) (FinDist.uniform B' hB) ≤ δ := by
    rw [rejectMass, hprod, FinDist.eventMass_uniform, div_le_iff₀ hpos]
    have hfilt : (A' ×ˢ B').filter
        (· ∈ {p : Perm (Fin n) × Perm (Fin n) | (BConn n).value p.1 p.2 = false}) = C := by
      ext p
      simp [C]
    rw [hfilt]
    exact hCle
  have hent := hK n hn δ hδ _ _ hrej
  rw [hprod, FinDist.entropy_uniform] at hent
  have hcard : ((A' ×ˢ B').card : ℝ) ≤ 2 ^ connRecBound K δ n :=
    (Real.logb_le_iff_le_rpow one_lt_two hpos).1 hent
  exact div_le_div_of_nonneg_right hcard hF0.le

/-! ### Small error: the explicit inequality -/

/-- `log₂ n! ≥ n log₂ n − n / ln 2` for `n ≥ 1`. -/
theorem logb_factorial_ge_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * logb 2 n - n / Real.log 2 ≤ logb 2 (n.factorial : ℝ) := by
  have h := log_factorial_ge hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [Real.logb]
  rw [le_div_iff₀ hlog2]
  have hrw : ((n : ℝ) * (Real.log n / Real.log 2) - n / Real.log 2) * Real.log 2 =
      n * Real.log n - n := by
    field_simp
  linarith

/-- Under the uniform distribution on `Perm (Fin n) × Perm (Fin n)`, `n ≥ 1`, `BConn n` accepts
with probability `n!(n−1)!/(n!)² = 1/n`. -/
theorem eventMass_uniform_bconn_true {n : ℕ} (hn : 1 ≤ n) :
    (FinDist.uniform (Finset.univ : Finset (Perm (Fin n) × Perm (Fin n)))
      Finset.univ_nonempty).eventMass {p | (BConn n).value p.1 p.2 = true} = 1 / n := by
  rw [FinDist.eventMass_uniform]
  have hfilter : Finset.univ.filter
      (· ∈ {p : Perm (Fin n) × Perm (Fin n) | (BConn n).value p.1 p.2 = true}) =
      Finset.univ.filter fun p : Perm (Fin n) × Perm (Fin n) => (BConn n).value p.1 p.2 = true := by
    ext p
    simp
  rw [hfilter, card_bconn_accepting hn, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin]
  have hfac : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hf0 : ((n - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (n - 1).factorial_ne_zero
  rw [hfac]
  push_cast
  field_simp

/-- **Theorem 5.1, small error, explicit form** (conditional on Lemma 5.2 for the constant `K`).
For `n ≥ 3`, every public-coin protocol for `BConn n` with error `ε` such that `ε n^10 ≤ 1` and
cost `c` satisfies
`(2/5) n log₂ n − 2n / ln 2 − 1 − (1 + 4K/5) log₂ n − (4/5) K n E(n) ≤ c`.
The proof uses the corruption bound with `δ = n^{-8}`. -/
theorem bconn_smallError_explicit_of {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ → ∀ μ ν : FinDist (Perm (Fin n)),
      rejectMass μ ν ≤ δ → (μ.prod ν).entropy ≤ connRecBound K δ n)
    {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : ε * (n : ℝ) ^ 10 ≤ 1) {c : ℕ}
    (hc : HasPublicCoinProtocol (BConn n) ε c) :
    2 / 5 * n * Real.logb 2 n - 2 * n / Real.log 2 - 1 - (1 + 4 * K / 5) * Real.logb 2 n -
      4 / 5 * K * n * logLogError n ≤ c := by
  have hn1 : 1 ≤ n := by omega
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set δ : ℝ := ((n : ℝ) ^ 8)⁻¹ with hδdef
  have hδ : 0 < δ := by positivity
  set S := connRecBound K δ n with hSdef
  set F : ℝ := (n.factorial : ℝ) * n.factorial with hFdef
  have hF0 : 0 < F := by positivity
  have hM := corruptionBound_bconn_of hK hn1 hδ.le
  have hcor := hc.corruption_le (fun p _ => by simp) hδ hM
  rw [eventMass_uniform_bconn_true hn1] at hcor
  -- The accepted mass minus the error terms is at least `1/(2n)`.
  have hq : 1 / (2 * (n : ℝ)) ≤ 1 / n - ε - ε / δ := by
    have hεle : ε ≤ 1 / (n : ℝ) ^ 10 := (le_div_iff₀ (by positivity)).2 hε
    have hεδ : ε / δ = ε * (n : ℝ) ^ 8 := by rw [hδdef, div_inv_eq_mul]
    have hm3 : (3 : ℝ) ≤ (n : ℝ) ^ 8 :=
      le_trans hn3 (le_self_pow₀ (by linarith) (by norm_num))
    have hkey : 2 * (n : ℝ) * (1 + (n : ℝ) ^ 8) ≤ (n : ℝ) ^ 10 := by
      have hm0 : (0 : ℝ) ≤ (n : ℝ) ^ 8 := by positivity
      nlinarith [mul_nonneg (mul_nonneg hn0.le (sub_nonneg.2 hn3)) hm0,
        mul_nonneg hn0.le (by linarith : (0 : ℝ) ≤ (n : ℝ) ^ 8 - 2)]
    have h1 : ε * (1 + (n : ℝ) ^ 8) ≤ 1 / (n : ℝ) ^ 10 * (1 + (n : ℝ) ^ 8) :=
      mul_le_mul_of_nonneg_right hεle (by positivity)
    have h2 : 1 / (n : ℝ) ^ 10 * (1 + (n : ℝ) ^ 8) ≤ 1 / (2 * n) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h3 : 1 / (n : ℝ) - 1 / (2 * n) = 1 / (2 * n) := by
      field_simp
      ring
    rw [hεδ]
    linarith
  obtain ⟨-, hlog⟩ := logb_div_le_of_le_two_pow_mul (by positivity) (hq.trans hcor)
  -- Evaluate `log₂ ((1/(2n)) / (2^S / F)) = 2 log₂ n! − 1 − log₂ n − S`.
  have hval : logb 2 (1 / (2 * (n : ℝ)) / (2 ^ S / F)) =
      2 * logb 2 (n.factorial : ℝ) - 1 - logb 2 n - S := by
    have hfac0 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h2S : (0 : ℝ) < 2 ^ S := by positivity
    have hrw : 1 / (2 * (n : ℝ)) / (2 ^ S / F) = F / (2 * n * 2 ^ S) := by
      field_simp
    rw [hrw, logb_div hF0.ne' (by positivity), logb_mul (by positivity) h2S.ne',
      logb_mul (by norm_num) hn0.ne', hFdef, logb_mul hfac0 hfac0,
      logb_self_eq_one one_lt_two, Real.logb_rpow (by norm_num) (by norm_num)]
    ring
  rw [hval] at hlog
  -- Factorials and the solved recurrence.
  have hfact := logb_factorial_ge_of_one_le hn1
  have hS := connRecBound_le hK0 hδ.le hn1
  have hsqrt : Real.sqrt δ = ((n : ℝ) ^ 4)⁻¹ := by
    rw [hδdef, Real.sqrt_inv, show (n : ℝ) ^ 8 = ((n : ℝ) ^ 4) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hterm : 4 / 5 * (n : ℝ) * (K * Real.sqrt δ * (n : ℝ) ^ 3 * logb 2 n) =
      4 / 5 * K * logb 2 n := by
    rw [hsqrt]
    field_simp
  have hS' : S ≤ 4 / 5 * n * (2 * logb 2 n + K * logLogError n) + 4 / 5 * K * logb 2 n := by
    rw [← hterm]
    linarith
  have hdiv : 2 * (n : ℝ) / Real.log 2 = 2 * (n / Real.log 2) := by ring
  linarith

/-- **The explicit remainder estimate.** For `K ≥ 0` and `n ≥ 2 ^ ⌈(12K + 26)²⌉₊`,
`2n / ln 2 + 1 + (1 + 4K/5) log₂ n + (4/5) K n E(n) ≤ (1/5) n log₂ n`.
The proof is elementary. Put `x = log₂ (n + 2)` and `s = √x`. Then `log₂ x ≤ 3 (s − 1)` by
`log s ≤ s − 1` and `ln 2 ≥ 2/3`, and `s ≥ 12K + 26` gives `s² ≥ 12 K s + 26`. -/
theorem smallError_remainder_le {K : ℝ} (hK : 0 ≤ K) {n : ℕ}
    (hn : 2 ^ ⌈(12 * K + 26) ^ 2⌉₊ ≤ n) :
    2 * n / Real.log 2 + 1 + (1 + 4 * K / 5) * logb 2 n + 4 / 5 * K * n * logLogError n ≤
      1 / 5 * n * logb 2 n := by
  set T := ⌈(12 * K + 26) ^ 2⌉₊ with hT
  have hT1 : (12 * K + 26) ^ 2 ≤ (T : ℝ) := Nat.le_ceil _
  have hT676 : (676 : ℝ) ≤ T := le_trans (by nlinarith) hT1
  have hTpos : 1 ≤ T := by exact_mod_cast (show (1 : ℝ) ≤ T by linarith)
  have hnr : (2 : ℝ) ^ T ≤ n := by exact_mod_cast hn
  have hn2 : (2 : ℝ) ≤ n :=
    le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hTpos)) hnr
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2' : 2 / 3 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  have hLT : (T : ℝ) ≤ logb 2 n := by
    have h : logb 2 ((2 : ℝ) ^ T) = T := by
      rw [logb_pow, logb_self_eq_one one_lt_two, mul_one]
    rw [← h]
    exact logb_le_logb_of_le one_lt_two (by positivity) hnr
  set x := logb 2 ((n : ℝ) + 2) with hx
  have hlow : x - 1 ≤ logb 2 n := by
    have h := logb_le_logb_of_le one_lt_two (by linarith : (0 : ℝ) < n + 2)
      (by linarith : (n : ℝ) + 2 ≤ 2 * n)
    rw [logb_mul two_ne_zero hn0.ne', logb_self_eq_one one_lt_two] at h
    linarith
  have hxL : logb 2 (n : ℝ) ≤ x := logb_le_logb_of_le one_lt_two hn0 (by linarith)
  have hup : logb 2 n ≤ n := by
    have h2n : (n : ℝ) < 2 ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self
    exact ((logb_lt_iff_lt_rpow one_lt_two hn0).2 h2n).le
  have hx0 : 0 ≤ x := by linarith
  set s := Real.sqrt x with hs
  have hsx : s ^ 2 = x := Real.sq_sqrt hx0
  have hs0 : 12 * K + 26 ≤ s := by
    rw [hs, ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 12 * K + 26)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs1 : 1 ≤ s := by linarith
  have hlogx : logb 2 x ≤ 3 * (s - 1) := by
    have hspos : 0 < s := by linarith
    have hlx : Real.log x = 2 * Real.log s := by
      rw [← hsx, Real.log_pow]
      push_cast
      ring
    have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hspos
    rw [logb, div_le_iff₀ hlog2, hlx]
    nlinarith
  have hE : logLogError n = 1 + logb 2 x := rfl
  rw [hE]
  have hKn : 0 ≤ K * n := mul_nonneg hK hn0.le
  have h1 : 2 * n / Real.log 2 ≤ 3 * n := by
    rw [div_le_iff₀ hlog2]
    nlinarith
  have hs2 : 26 + 12 * K * s ≤ s ^ 2 := by nlinarith
  have hA : 4 / 5 * K * n * (1 + logb 2 x) ≤ 4 / 5 * K * n * (3 * s - 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB : (1 + 4 * K / 5) * logb 2 n ≤ (1 + 4 * K / 5) * n :=
    mul_le_mul_of_nonneg_left hup (by positivity)
  have hC : 1 / 5 * (n : ℝ) * (x - 1) ≤ 1 / 5 * n * logb 2 n :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  have hD : (n : ℝ) * (26 + 12 * K * s) ≤ n * s ^ 2 := mul_le_mul_of_nonneg_left hs2 hn0.le
  rw [← hsx] at hC
  nlinarith

/-- **Theorem 5.1, small error, explicit threshold** (conditional on Lemma 5.2 for the constant
`K`). For `n ≥ 2 ^ ⌈(12K + 26)²⌉₊`, every public-coin protocol for `BConn n` with error `ε`,
`ε n^10 ≤ 1`, and cost `c` has `(1/5) n log₂ n ≤ c`. -/
theorem bconn_smallError_threshold_of {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ → ∀ μ ν : FinDist (Perm (Fin n)),
      rejectMass μ ν ≤ δ → (μ.prod ν).entropy ≤ connRecBound K δ n)
    {n : ℕ} (hn : 2 ^ ⌈(12 * K + 26) ^ 2⌉₊ ≤ n) {ε : ℝ} (hε : ε * (n : ℝ) ^ 10 ≤ 1) {c : ℕ}
    (hc : HasPublicCoinProtocol (BConn n) ε c) :
    1 / 5 * n * Real.logb 2 n ≤ c := by
  have hT : 2 ≤ ⌈(12 * K + 26) ^ 2⌉₊ := by
    have h1 : (12 * K + 26) ^ 2 ≤ (⌈(12 * K + 26) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) ≤ ⌈(12 * K + 26) ^ 2⌉₊ := le_trans (by nlinarith) h1
    exact_mod_cast h2
  have hn3 : 3 ≤ n :=
    le_trans (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hT)) hn
  have h1 := bconn_smallError_explicit_of hK0 hK hn3 hε hc
  have h2 := smallError_remainder_le hK0 hn
  linarith

/-- **Theorem 5.1, small error, from Lemma 5.2.** `Lemma52` implies the target
`BConnSmallErrorLowerBound`, with `a = 1/5` and `n₀ = 2 ^ ⌈(12K + 26)²⌉₊`, where `K` is the
constant of `Lemma52`. -/
theorem bconnSmallErrorLowerBound_of (h : Lemma52) : BConnSmallErrorLowerBound := by
  obtain ⟨K, hK0, hK⟩ := h
  exact ⟨1 / 5, by norm_num, 2 ^ ⌈(12 * K + 26) ^ 2⌉₊,
    fun _ hn _ hε _ hc => bconn_smallError_threshold_of hK0 hK hn hε hc⟩

/-! ### All errors: amplification -/

/-- `log₂ 64 = 6`. -/
theorem logb_two_sixtyFour : logb 2 (64 : ℝ) = 6 := by
  rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, logb_pow, logb_self_eq_one one_lt_two]
  norm_num

/-- **Amplification in the middle range.** Assume the small-error bound with constant `a₀` from
`n₀` on. For `n ≥ max n₀ 2` and `n^{-10} < ε ≤ 1/64`, a protocol of cost `c` and error `ε` has
`a₀ n log₂ (1/ε) ≤ 70 c`: majority of `2t + 1` runs with `t = ⌈20 log₂ n / log₂ (1/ε)⌉₊`
has error at most `n^{-10}`, and `(2t + 1) log₂ (1/ε) ≤ 70 log₂ n`. -/
theorem bconn_amplified_lowerBound {a₀ : ℝ} {n₀ : ℕ}
    (h0 : ∀ n ≥ n₀, ∀ ε : ℝ, ε * (n : ℝ) ^ 10 ≤ 1 → ∀ c : ℕ,
      HasPublicCoinProtocol (BConn n) ε c → a₀ * n * Real.logb 2 n ≤ c)
    {n : ℕ} (hn : n₀ ≤ n) (hn2 : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 64)
    (hεn : 1 < ε * (n : ℝ) ^ 10) {c : ℕ} (hc : HasPublicCoinProtocol (BConn n) ε c) :
    a₀ * n * logb 2 ε⁻¹ ≤ 70 * c := by
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  set L := logb 2 (n : ℝ) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← logb_self_eq_one one_lt_two]
    exact logb_le_logb_of_le one_lt_two (by norm_num) hn2r
  set lam := logb 2 ε⁻¹ with hlam
  have h64 : (64 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]
    linarith
  have hlam6 : 6 ≤ lam := by
    rw [hlam, ← logb_two_sixtyFour]
    exact logb_le_logb_of_le one_lt_two (by norm_num) h64
  have hlam0 : 0 < lam := by linarith
  have hinv : ε⁻¹ < (n : ℝ) ^ 10 := by
    calc ε⁻¹ = ε⁻¹ * 1 := (mul_one _).symm
      _ < ε⁻¹ * (ε * (n : ℝ) ^ 10) := mul_lt_mul_of_pos_left hεn (inv_pos.2 hε0)
      _ = (n : ℝ) ^ 10 := by field_simp
  have hlamL : lam < 10 * L := by
    have h := logb_lt_logb one_lt_two (inv_pos.2 hε0) hinv
    rw [logb_pow] at h
    push_cast at h
    exact h
  set t := ⌈20 * L / lam⌉₊ with ht
  have ht1 : 20 * L / lam ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) < 20 * L / lam + 1 := Nat.ceil_lt_add_one (by positivity)
  have htlam : 20 * L ≤ t * lam := by rwa [div_le_iff₀ hlam0] at ht1
  have htlam' : (t : ℝ) * lam < 20 * L + lam := by
    have h := mul_lt_mul_of_pos_right ht2 hlam0
    rwa [add_mul, div_mul_cancel₀ _ hlam0.ne', one_mul] at h
  have h2t : (2 * t + 1 : ℝ) * lam ≤ 70 * L := by linarith
  -- The amplified error is at most `n^{-10}`.
  have herr : 2 * ε * (4 * ε * (1 - ε)) ^ t ≤ ((n : ℝ) ^ 10)⁻¹ := by
    set s := Real.sqrt ε with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hε0
    have hss : s ^ 2 = ε := Real.sq_sqrt hε0.le
    have hs8 : s ≤ 1 / 8 := by
      rw [hs, show (1 / 8 : ℝ) = Real.sqrt ((1 / 8) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hbase0 : 0 ≤ 4 * ε * (1 - ε) := by nlinarith
    have hbase : 4 * ε * (1 - ε) ≤ s := by nlinarith
    have hpow : (4 * ε * (1 - ε)) ^ t ≤ s ^ t := pow_le_pow_left₀ hbase0 hbase t
    have h2ε : 2 * ε ≤ 1 := by linarith
    have hst : s ^ t ≤ ((n : ℝ) ^ 10)⁻¹ := by
      rw [← Real.logb_le_logb one_lt_two (pow_pos hs0 t) (by positivity), logb_pow,
        Real.logb_inv, logb_pow]
      have hlogs : logb 2 s = -lam / 2 := by
        rw [hlam, Real.logb_inv, hs]
        unfold logb
        rw [Real.log_sqrt hε0.le]
        ring
      rw [hlogs]
      push_cast
      linarith
    calc 2 * ε * (4 * ε * (1 - ε)) ^ t ≤ 1 * s ^ t :=
          mul_le_mul h2ε hpow (by positivity) (by norm_num)
      _ = s ^ t := one_mul _
      _ ≤ ((n : ℝ) ^ 10)⁻¹ := hst
  have hamp := (hc.amplify hε0 (by linarith) t).mono herr le_rfl
  have hsm := h0 n hn _ (by rw [inv_mul_cancel₀ (by positivity)]) _ hamp
  push_cast at hsm
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have k1 : a₀ * n * L * lam ≤ (2 * t + 1) * c * lam := mul_le_mul_of_nonneg_right hsm hlam0.le
  have k2 : (2 * t + 1 : ℝ) * c * lam ≤ 70 * L * c := by
    have := mul_le_mul_of_nonneg_right h2t hc0
    linarith
  have k3 : L * (a₀ * n * lam) ≤ L * (70 * c) := by linarith
  exact le_of_mul_le_mul_left k3 (by linarith)

/-- **Errors up to `1/64`.** Under the small-error bound with constant `a₀ > 0`, for
`n ≥ max n₀ 2` and `0 < ε ≤ 1/64`, a protocol of cost `c` and error `ε` has
`a₀ n log₂ min(1/ε, n) ≤ 70 c`. -/
theorem bconn_lowerBound_of_le_sixtyFourth {a₀ : ℝ} (ha₀ : 0 < a₀) {n₀ : ℕ}
    (h0 : ∀ n ≥ n₀, ∀ ε : ℝ, ε * (n : ℝ) ^ 10 ≤ 1 → ∀ c : ℕ,
      HasPublicCoinProtocol (BConn n) ε c → a₀ * n * Real.logb 2 n ≤ c)
    {n : ℕ} (hn : n₀ ≤ n) (hn2 : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 64) {c : ℕ}
    (hc : HasPublicCoinProtocol (BConn n) ε c) :
    a₀ * n * logb 2 (min ε⁻¹ n) ≤ 70 * c := by
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have h64 : (64 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]
    linarith
  have hmin1 : 1 ≤ min ε⁻¹ (n : ℝ) := le_min (by linarith) (by linarith)
  have hmin0 : 0 < min ε⁻¹ (n : ℝ) := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  by_cases hsm : ε * (n : ℝ) ^ 10 ≤ 1
  · have h := h0 n hn ε hsm c hc
    have hle : logb 2 (min ε⁻¹ (n : ℝ)) ≤ logb 2 n :=
      logb_le_logb_of_le one_lt_two hmin0 (min_le_right _ _)
    have h1 : a₀ * n * logb 2 (min ε⁻¹ (n : ℝ)) ≤ a₀ * n * logb 2 n :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  · push Not at hsm
    have h := bconn_amplified_lowerBound h0 hn hn2 hε0 hε hsm hc
    have hle : logb 2 (min ε⁻¹ (n : ℝ)) ≤ logb 2 ε⁻¹ :=
      logb_le_logb_of_le one_lt_two hmin0 (min_le_left _ _)
    have h1 : a₀ * n * logb 2 (min ε⁻¹ (n : ℝ)) ≤ a₀ * n * logb 2 ε⁻¹ :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith

/-- **Theorem 5.1 from the small-error case.** `BConnSmallErrorLowerBound` implies the target
`BConnRandomizedLowerBound`. With small-error constants `a₀, n₀`, the witnesses are
`a = a₀ / 5670` and `n₀' = max n₀ 64`. Errors `ε ≤ 1/64` are handled by
`bconn_lowerBound_of_le_sixtyFourth`; errors in `(1/64, 1/3)` are first amplified to `1/156` at
cost `81 c`. -/
theorem bconnRandomizedLowerBound_of (h : BConnSmallErrorLowerBound) :
    BConnRandomizedLowerBound := by
  obtain ⟨a₀, ha₀, n₀, h0⟩ := h
  refine ⟨a₀ / 5670, by positivity, max n₀ 64, fun n hn ε hε0 hε c hc => ?_⟩
  have hn₀ : n₀ ≤ n := le_of_max_le_left hn
  have hn64 : 64 ≤ n := le_of_max_le_right hn
  have hn64r : (64 : ℝ) ≤ n := by exact_mod_cast hn64
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h3 : (3 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]
    linarith
  have hmin0 : 0 < min ε⁻¹ (n : ℝ) := lt_min (by linarith) (by linarith)
  have hlogmin0 : 0 ≤ logb 2 (min ε⁻¹ (n : ℝ)) :=
    logb_nonneg one_lt_two (le_min (by linarith) (by linarith))
  by_cases hε64 : ε ≤ 1 / 64
  · have h := bconn_lowerBound_of_le_sixtyFourth ha₀ h0 hn₀ (by omega) hε0 hε64 hc
    have hnn : 0 ≤ a₀ * n * logb 2 (min ε⁻¹ (n : ℝ)) := by positivity
    linarith
  · push Not at hε64
    have h1 : HasPublicCoinProtocol (BConn n) (1 / 156) (81 * c) :=
      Examples.hasPublicCoin_amplify_third (hc.mono hε.le le_rfl)
    have h2 := bconn_lowerBound_of_le_sixtyFourth ha₀ h0 hn₀ (by omega) (by norm_num)
      (by norm_num) h1
    push_cast at h2
    have hlog6 : 6 ≤ logb 2 (min (1 / 156 : ℝ)⁻¹ (n : ℝ)) := by
      rw [← logb_two_sixtyFour]
      exact logb_le_logb_of_le one_lt_two (by norm_num) (le_min (by norm_num) hn64r)
    have hε6 : logb 2 (min ε⁻¹ (n : ℝ)) ≤ 6 := by
      have hlt : ε⁻¹ ≤ 64 := by
        rw [inv_le_comm₀ hε0 (by norm_num)]
        linarith
      rw [← logb_two_sixtyFour]
      exact logb_le_logb_of_le one_lt_two hmin0 ((min_le_left _ _).trans hlt)
    have k1 : a₀ * n * logb 2 (min ε⁻¹ (n : ℝ)) ≤ a₀ * n * 6 :=
      mul_le_mul_of_nonneg_left hε6 (by positivity)
    have k2 : a₀ * n * 6 ≤ a₀ * n * logb 2 (min (1 / 156 : ℝ)⁻¹ (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog6 (by positivity)
    linarith

/-! ### Graph connectivity -/

/-- **Theorem 1.2 from Theorem 5.1.** `BConnRandomizedLowerBound` implies the target
`ConnRandomizedLowerBound`. With constants `a, n₀` for `BConn`, the witnesses are `a / 16` and
`N₀ = max (4 n₀) 64`. A protocol for `Conn (Fin N)` gives one for `BConn ⌊N/4⌋` of the same cost
and error, through the port gadget, relabelling and padding. -/
theorem connRandomizedLowerBound_of (h : BConnRandomizedLowerBound) :
    ConnRandomizedLowerBound := by
  obtain ⟨a, ha, n₀, h0⟩ := h
  refine ⟨a / 16, by positivity, max (4 * n₀) 64, fun N hN ε hε0 hε c hc => ?_⟩
  have hN64 : 64 ≤ N := le_of_max_le_right hN
  have hn₀ : n₀ ≤ N / 4 := by
    have := le_of_max_le_left hN
    omega
  have hn1 : 1 ≤ N / 4 := by omega
  have h4n : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
  have hcard : Fintype.card (PortVertex (N / 4)) = 4 * (N / 4) := by
    simp only [PortVertex, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_bool]
    ring
  have hb := h0 (N / 4) hn₀ ε hε0 hε c (hc.of_reduction ((bconnToPort hn1).comp
    ((Conn.relabel (Fintype.equivFinOfCardEq hcard)).comp (padReduction (by omega) h4n))))
  have hnN : N / 4 ≤ N := Nat.div_le_self N 4
  have hN4 : N ≤ 4 * (N / 4) + 3 := by omega
  set n := N / 4 with hn
  have hNr : (64 : ℝ) ≤ N := by exact_mod_cast hN64
  have hn8 : (N : ℝ) / 8 ≤ n := by
    have : (N : ℝ) ≤ 4 * n + 3 := by exact_mod_cast hN4
    linarith
  have hnNr : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hn0 : (0 : ℝ) < n := by linarith
  have h3 : (3 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]
    linarith
  have hmN0 : 0 < min ε⁻¹ (N : ℝ) := lt_min (by linarith) (by linarith)
  have hlogN0 : 0 ≤ logb 2 (min ε⁻¹ (N : ℝ)) :=
    logb_nonneg one_lt_two (le_min (by linarith) (by linarith))
  have hcomp : logb 2 (min ε⁻¹ (N : ℝ)) ≤ 2 * logb 2 (min ε⁻¹ (n : ℝ)) := by
    by_cases hle : ε⁻¹ ≤ (n : ℝ)
    · rw [min_eq_left hle, min_eq_left (hle.trans hnNr)]
      have : 0 ≤ logb 2 ε⁻¹ := logb_nonneg one_lt_two (by linarith)
      linarith
    · push Not at hle
      rw [min_eq_right hle.le]
      have hNn : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
        nlinarith [mul_le_mul hn8 hn8 (by positivity) hn0.le,
          mul_le_mul_of_nonneg_left hNr (by positivity : (0 : ℝ) ≤ N)]
      calc logb 2 (min ε⁻¹ (N : ℝ)) ≤ logb 2 (N : ℝ) :=
            logb_le_logb_of_le one_lt_two hmN0 (min_le_right _ _)
        _ ≤ logb 2 ((n : ℝ) ^ 2) := logb_le_logb_of_le one_lt_two (by linarith) hNn
        _ = 2 * logb 2 (n : ℝ) := by
          rw [logb_pow]
          push_cast
          ring
  calc a / 16 * N * logb 2 (min ε⁻¹ (N : ℝ)) =
        a * ((N : ℝ) / 8) * (logb 2 (min ε⁻¹ (N : ℝ)) / 2) := by ring
    _ ≤ a * n * logb 2 (min ε⁻¹ (n : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn8 ha.le) (by linarith) (by linarith)
          (by positivity)
    _ ≤ c := hb

/-! ### Private coins -/

/-- **Theorem 5.1, private coins**, from the public-coin form: private coins are simulated by
public coins at the same cost and error (`HasPrivateCoinProtocol.hasPublicCoin`). -/
theorem bconn_privateCoin_lowerBound_of (h : BConnRandomizedLowerBound) :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
      HasPrivateCoinProtocol (BConn n) ε c → a * n * Real.logb 2 (min ε⁻¹ n) ≤ c := by
  obtain ⟨a, ha, n₀, h0⟩ := h
  exact ⟨a, ha, n₀, fun n hn ε hε0 hε c hc => h0 n hn ε hε0 hε c hc.hasPublicCoin⟩

/-- **Theorem 1.2, private coins**, from the public-coin form. -/
theorem conn_privateCoin_lowerBound_of (h : ConnRandomizedLowerBound) :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
      HasPrivateCoinProtocol (Conn (Fin N)) ε c → a * N * Real.logb 2 (min ε⁻¹ N) ≤ c := by
  obtain ⟨a, ha, N₀, h0⟩ := h
  exact ⟨a, ha, N₀, fun N hN ε hε0 hε c hc => h0 N hN ε hε0 hε c hc.hasPublicCoin⟩

end CommunicationComplexity.GraphConnectivity
