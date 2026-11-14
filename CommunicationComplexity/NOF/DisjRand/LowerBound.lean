import CommunicationComplexity.NOF.DisjRand.Symmetrize
import CommunicationComplexity.NOF.OrWitness
import CommunicationComplexity.ApproxDegree.Upper

/-!
# The randomized disjointness bound from the two targets

Stage 4 of `NOF_DISJ_RAND_PLAN.md` (§2.3.5–6): [She13] Theorem 1.1 in the form of [RY15]
Theorem 2, `R_{1/3}(DISJ_{k,n}) = Ω(√n / (k 2^k))`, from the two pinned targets
`GammaXorDiscBound` ([She13] Corollary 4.19, [RY15] Theorem 6) and `ParityApprox` ([RY15]
Theorem 3). Sources: [RY15] A. Rao and A. Yehudayoff, *Simplified lower bounds on the multiparty
communication complexity of disjointness*, CCC 2015 (ECCC TR14-060 rev. 1), proof of Theorem 2;
[She13] A. Sherstov, *Communication lower bounds using directional derivatives*, STOC 2013.

## Main results

* `nofDisjRand_lowerBound_of (h₁ : GammaXorDiscBound) (h₂ : ParityApprox) :
  NofDisjRandLowerBound`.
* `DisjRand.LB.lowerBound_explicit`: for `c₀ > 0` with the body of `GammaXorDiscBound` at `c₀`,
  and `ParityApprox`, a public-coin protocol of cost `c` and error `ε ≤ 1/3` for `nofDisj k n`
  (`k ≥ 2`) has `√n / (2^64 √(c₀ + 1) k 2^k) − 1 ≤ c`.
* `DisjRand.LB.degree_bound` (replaces [RY15] Theorem 7, plan §1.3): if `|g(t)| ≤ ε` for
  `t < m` and `|1 − g(m)| ≤ ε` (`0 < ε < 1/2`), then `deg g > ⌊(1 − 2ε)/(10(1 − ε)) √m⌋`.

## Route

1. **Degree bound** (`degree_bound`). `p(x) = 1 − g(m − |x|)` is `1 - liftPoly m g`
   (`ApproxDegree.liftPoly`, the substitution `z ↦ m − Σᵢ Xᵢ` of `ApproxDegree/Upper.lean`), of
   total degree `≤ deg g`. It approximates `ORf` within `ε` (`approximates_ORf`: `|x| = 0` uses
   `g(m)`, `|x| ≥ 1` uses `g(m − |x|)` with `m − |x| < m`), which `orDualWitness` and
   `ApproxDegree.no_approx_of_dualWitness` forbid at degree `⌊(1 − 2ε)/(10(1 − ε)) √m⌋`.
2. **Parameters.** For the constant `c₀` of `GammaXorDiscBound`,
   `t = tParam c₀ k = ⌈2^{112} c₀ k² 4^k / (2^k − 1)⌉` and `ℓ = gammaLen k t`, so
   `2^{112} c₀ k² 4^k ≤ ℓ ≤ 2^{112} (c₀ + 1) k² 4^k` (`le_gammaLen_tParam`,
   `gammaLen_tParam_le`) and `B = c₀ k² 4^k / ℓ ≤ 2^{−112}` (`bias_le`). If `n < ℓ` the explicit
   bound is at most `0` (`scaled_sqrt_le_one_of_lt`). Otherwise `m = 2^μ` with
   `μ = ⌊log₂ ⌊n / ℓ⌋⌋` satisfies `m ℓ ≤ n < 2 m ℓ` (`exists_blocks`).
3. **Embedding** (`embed`, `liftP`). Block-game inputs `Fin k → Fin m × Fin ℓ → Bool` (same
   players, no relabeling) are laid out in `Fin n` through `finProdFinEquiv` on the first `m ℓ`
   positions, with `false` elsewhere for every player. Each row of `embed n y` depends only on the
   same row of `y`, so `NOFProtocol.comap` gives a protocol on the block game with the same depth
   and the same coins (`liftP`). For `k ≥ 1` a padding column is never all-true, so the embedded
   input is disjoint iff every block is, i.e. iff `numDisj y = m` (`value_embed`).
4. **The acceptance function** `f s = acceptGiven k t m μ (liftP n π) s`. From the error bound,
   `acceptProb ≥ 1 − ε` when `numDisj = m` and `≤ ε` when `numDisj < m`, so by
   `acceptGiven_mem_Icc`: `f m ≥ 1 − ε ≥ 2/3` and `0 ≤ f s ≤ ε ≤ 1/3` for `s < m`
   (`acceptGiven_top`, `acceptGiven_low`).
5. **Parity correlations** (`abs_parityCorr_le`): `parityCorr_acceptGiven_pow_four_le` with
   `B ≤ 2^{−112}` gives `|parityCorr m j f| ≤ 2^{c − 28 j}` for `1 ≤ j ≤ m`.
6. **Approximation.** Since `pow2Ceil j < 2 j` (`pow2Ceil_lt_two_mul`), `2^{c − 28 j}` is at most
   `2^{−3c−3} / 2^{12 J}` for `j ≥ c + 1` (`corr_target_le`), so `ParityApprox` with `d = c + 1`
   and `δ = 2^{−3c−3} ≤ 1/8` gives `g` of degree `≤ c` with `|g(s)| ≤ 11/24` for `s < m` and
   `|1 − g(m)| ≤ 11/24`.
7. **Conclusion.** `degree_bound` at `ε = 11/24` (constant `1/65`) gives `√m / 65 < c`, so
   `m < 4225 c²` (`pow_lt_of_protocol`) and `n < 2 m ℓ ≤ 2^{128} (c₀ + 1) (k 2^k)² c²`, i.e.
   `√n / (2^{64} √(c₀ + 1) k 2^k) ≤ c` (`scaled_sqrt_le`).

Departure from plan §2.3.6: `ParityApprox` is applied with `d = c + 1` (degree `≤ c`) and
`δ = 2^{−3c−3}` instead of `d = c` and `δ = 2^{−3c}`; then `degree_bound` gives `c > √m / 65`
directly (no `− 1`, and `c = 0` needs no separate case). The constants are
`c₀' = 1 / (2^{64} √(c₀ + 1))` and `C₀' = 1`; the trivial case is `n < ℓ`.

Helpers live in `CommunicationComplexity.NOF.DisjRand.LB`. Every division is by a quantity proved
positive; `⌊n / ℓ⌋` is natural floor division by `ℓ > 0`.
-/

namespace CommunicationComplexity.NOF.DisjRand.LB

open CommunicationComplexity Finset

/-! ### The degree bound (replaces [RY15] Theorem 7) -/

/-- `1 - liftPoly m g` evaluates to `1 − g(m − |x|)` on the cube. -/
theorem evalB_one_sub_liftPoly (m : ℕ) (g : Polynomial ℝ) (x : Fin m → Bool) :
    ApproxDegree.evalB (1 - ApproxDegree.liftPoly m g) x =
      1 - g.eval ((m - ApproxDegree.wt x : ℕ) : ℝ) := by
  rw [ApproxDegree.evalB, map_sub, map_one,
    show MvPolynomial.eval (ApproxDegree.toReal x) (ApproxDegree.liftPoly m g) =
      ApproxDegree.evalB (ApproxDegree.liftPoly m g) x from rfl,
    ApproxDegree.evalB_liftPoly, ApproxDegree.sum_toReal, Nat.cast_sub (ApproxDegree.wt_le x)]

/-- `1 - liftPoly m g` has total degree at most `deg g`. -/
theorem totalDegree_one_sub_liftPoly_le (m : ℕ) (g : Polynomial ℝ) :
    (1 - ApproxDegree.liftPoly m g).totalDegree ≤ g.natDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_one]
    exact Nat.zero_le _
  · rw [MvPolynomial.totalDegree_neg]
    exact ApproxDegree.totalDegree_liftPoly_le m g

/-- If `|g(t)| ≤ ε` for `t < m` and `|1 − g(m)| ≤ ε`, then `1 − g(m − |x|)` approximates `OR_m`
within `ε` on the cube. -/
theorem approximates_ORf {m : ℕ} {ε : ℝ} (g : Polynomial ℝ)
    (hlt : ∀ t : ℕ, t < m → |g.eval (t : ℝ)| ≤ ε) (hm' : |1 - g.eval (m : ℝ)| ≤ ε) :
    ApproxDegree.Approximates (1 - ApproxDegree.liftPoly m g) ApproxDegree.ORf ε := by
  intro x
  rw [evalB_one_sub_liftPoly]
  by_cases h : ∃ i, x i = true
  · have hw : 1 ≤ ApproxDegree.wt x := by
      obtain ⟨i, hi⟩ := h
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    rw [ApproxDegree.ORf, ite_eq_left h, sub_sub_cancel_left, abs_neg]
    exact hlt _ (by have := ApproxDegree.wt_le x; omega)
  · have hw : ApproxDegree.wt x = 0 := by
      rw [ApproxDegree.wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hx
      exact h ⟨i, hx⟩
    rw [ApproxDegree.ORf, ite_eq_right h, hw, Nat.sub_zero, sub_zero]
    exact hm'

/-- **The degree bound** (replaces [RY15] Theorem 7, plan §1.3): for `m ≥ 1` and `0 < ε < 1/2`,
a real polynomial `g` with `|g(t)| ≤ ε` for `t = 0, …, m − 1` and `|1 − g(m)| ≤ ε` has degree
more than `⌊(1 − 2ε)/(10(1 − ε)) √m⌋`. Otherwise `1 − g(m − |x|)` would approximate `OR_m` within
`ε` at a degree where `orDualWitness` gives a dual witness. -/
theorem degree_bound {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (g : Polynomial ℝ) (hlt : ∀ t : ℕ, t < m → |g.eval (t : ℝ)| ≤ ε)
    (hm' : |1 - g.eval (m : ℝ)| ≤ ε) :
    ⌊(1 - 2 * ε) / (10 * (1 - ε)) * Real.sqrt m⌋₊ < g.natDegree := by
  obtain ⟨W⟩ := orDualWitness m ε hm hε0 hε
  by_contra hle
  exact ApproxDegree.no_approx_of_dualWitness W _
    ((totalDegree_one_sub_liftPoly_le m g).trans (not_lt.mp hle)) (approximates_ORf g hlt hm')

/-! ### Parameters -/

/-- `pow2Ceil j < 2 j` for `j ≥ 1`, i.e. `J ≤ 2 j − 1`. -/
theorem pow2Ceil_lt_two_mul {j : ℕ} (hj : 1 ≤ j) : pow2Ceil j < 2 * j := by
  rw [pow2Ceil]
  rcases Nat.lt_or_ge 1 j with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
    have h2 := Nat.clog_pos (by norm_num : 1 < 2) h
    calc 2 ^ Nat.clog 2 j = 2 * 2 ^ (Nat.clog 2 j).pred := by
          rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h2]
      _ < 2 * j := by omega
  · obtain rfl : j = 1 := by omega
    rw [Nat.clog_one_right]
    norm_num

/-- The hypothesis of `ParityApprox` at `d = c + 1` and `δ = 2^{−3c−3}`:
`2^{c − 28 j} ≤ 2^{−3c−3} / 2^{12 J}` for `j ≥ c + 1`, since `J ≤ 2 j − 1`. -/
theorem corr_target_le {c j : ℕ} (hj : c + 1 ≤ j) :
    (2 : ℝ) ^ c / 2 ^ (28 * j) ≤ 1 / 2 ^ (3 * c + 3) / 2 ^ (12 * pow2Ceil j) := by
  have hJ := pow2Ceil_lt_two_mul (show 1 ≤ j by omega)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The parameter `t = ⌈2^{112} c₀ k² 4^k / (2^k − 1)⌉` of [RY15] (with `2^{112}` for their
`2^{64}`, plan §1.3). -/
noncomputable def tParam (c₀ : ℝ) (k : ℕ) : ℕ :=
  ⌈2 ^ 112 * c₀ * k ^ 2 * 4 ^ k / (2 ^ k - 1)⌉₊

theorem tParam_def (c₀ : ℝ) (k : ℕ) :
    tParam c₀ k = ⌈2 ^ 112 * c₀ * k ^ 2 * 4 ^ k / (2 ^ k - 1)⌉₊ :=
  rfl

/-- `2^k − 1 > 0` for `k ≥ 1`. -/
theorem two_pow_sub_one_pos {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < 2 ^ k - 1 := by
  have : (2 : ℝ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  linarith

/-- The block length is positive. -/
theorem gammaLen_pos (k t : ℕ) : 0 < gammaLen k t := by
  rw [gammaLen]
  positivity

/-- `ℓ = 2^{k−1} + t (2^k − 1)` in `ℝ`. -/
theorem cast_gammaLen (k t : ℕ) :
    (gammaLen k t : ℝ) = 2 ^ (k - 1) + t * (2 ^ k - 1) := by
  rw [gammaLen, Nat.cast_add, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  ring

/-- **The block length is large**: `2^{112} c₀ k² 4^k ≤ ℓ`. -/
theorem le_gammaLen_tParam (c₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    2 ^ 112 * c₀ * k ^ 2 * 4 ^ k ≤ (gammaLen k (tParam c₀ k) : ℝ) := by
  have hpos := two_pow_sub_one_pos hk
  have h1 : 2 ^ 112 * c₀ * k ^ 2 * 4 ^ k / (2 ^ k - 1) ≤ (tParam c₀ k : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hpos] at h1
  rw [cast_gammaLen]
  have : (0 : ℝ) ≤ 2 ^ (k - 1) := by positivity
  linarith

/-- **The block length is `O(k² 4^k)`**: `ℓ ≤ 2^{112} (c₀ + 1) k² 4^k` for `c₀ ≥ 0`. -/
theorem gammaLen_tParam_le {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {k : ℕ} (hk : 1 ≤ k) :
    (gammaLen k (tParam c₀ k) : ℝ) ≤ 2 ^ 112 * (c₀ + 1) * k ^ 2 * 4 ^ k := by
  have hpos := two_pow_sub_one_pos hk
  have hA : (0 : ℝ) ≤ 2 ^ 112 * c₀ * k ^ 2 * 4 ^ k :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₀) (by positivity)) (by positivity)
  have hX : (0 : ℝ) ≤ 2 ^ 112 * c₀ * k ^ 2 * 4 ^ k / (2 ^ k - 1) := div_nonneg hA hpos.le
  have h1 : (tParam c₀ k : ℝ) < 2 ^ 112 * c₀ * k ^ 2 * 4 ^ k / (2 ^ k - 1) + 1 :=
    Nat.ceil_lt_add_one hX
  have h2 : (tParam c₀ k : ℝ) * (2 ^ k - 1) ≤ 2 ^ 112 * c₀ * k ^ 2 * 4 ^ k + (2 ^ k - 1) := by
    have h3 : 2 ^ 112 * c₀ * k ^ 2 * 4 ^ k / (2 ^ k - 1) * (2 ^ k - 1) =
        2 ^ 112 * c₀ * k ^ 2 * 4 ^ k := div_mul_cancel₀ _ hpos.ne'
    calc (tParam c₀ k : ℝ) * (2 ^ k - 1) ≤
          (2 ^ 112 * c₀ * k ^ 2 * 4 ^ k / (2 ^ k - 1) + 1) * (2 ^ k - 1) :=
          mul_le_mul_of_nonneg_right h1.le hpos.le
      _ = 2 ^ 112 * c₀ * k ^ 2 * 4 ^ k + (2 ^ k - 1) := by rw [add_mul, h3, one_mul]
  have h4 : (2 : ℝ) ^ (k - 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
  have h5 : (2 : ℝ) * 2 ^ k ≤ k ^ 2 * 4 ^ k := by
    have hk' : (1 : ℝ) ≤ k ^ 2 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have h2k : (2 : ℝ) ≤ 2 ^ k := by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
      linarith
    have h4k : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
      rw [← mul_pow]
      norm_num
    have h0 : (0 : ℝ) ≤ 2 ^ k := by positivity
    rw [h4k]
    nlinarith
  have h6 : (0 : ℝ) ≤ k ^ 2 * 4 ^ k := by positivity
  rw [cast_gammaLen]
  nlinarith

/-- **The bias parameter** `B = c₀ k² 4^k / ℓ ≤ 2^{−112}`. -/
theorem bias_le (c₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    c₀ * k ^ 2 * 4 ^ k / gammaLen k (tParam c₀ k) ≤ 1 / 2 ^ 112 := by
  have hℓ : (0 : ℝ) < gammaLen k (tParam c₀ k) := by exact_mod_cast gammaLen_pos _ _
  rw [div_le_iff₀ hℓ]
  have := le_gammaLen_tParam c₀ hk
  linarith

/-- **The number of blocks**: for `0 < ℓ ≤ n` there is `m = 2^μ` with `m ℓ ≤ n < 2 m ℓ`. -/
theorem exists_blocks {n ℓ : ℕ} (hℓ : 0 < ℓ) (hn : ℓ ≤ n) :
    ∃ μ' : ℕ, 2 ^ μ' * ℓ ≤ n ∧ n < 2 * 2 ^ μ' * ℓ := by
  refine ⟨Nat.log 2 (n / ℓ), ?_, ?_⟩
  · have h1 := Nat.pow_log_le_self 2 (Nat.div_pos hn hℓ).ne'
    exact (Nat.mul_le_mul_right ℓ h1).trans (Nat.div_mul_le_self n ℓ)
  · have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / ℓ)
    have h2 := Nat.lt_mul_div_succ n hℓ
    rw [pow_succ] at h1
    calc n < ℓ * (n / ℓ + 1) := h2
      _ ≤ ℓ * (2 ^ Nat.log 2 (n / ℓ) * 2) := Nat.mul_le_mul_left ℓ h1
      _ = 2 * 2 ^ Nat.log 2 (n / ℓ) * ℓ := by ring

/-! ### The embedding of the block game into `nofDisj k n` -/

section Embedding

variable {k m ℓ : ℕ}

/-- A row of the block game laid out in `Fin n`: position `u < m ℓ` holds column
`finProdFinEquiv.symm u` of the row, every other position holds `false`. -/
def embedRow (n : ℕ) (r : Fin m × Fin ℓ → Bool) : Fin n → Bool :=
  fun u : Fin n => if hu : (u : ℕ) < m * ℓ then r (finProdFinEquiv.symm ⟨u, hu⟩) else false

theorem embedRow_def (n : ℕ) (r : Fin m × Fin ℓ → Bool) :
    embedRow n r = fun u : Fin n => if hu : (u : ℕ) < m * ℓ then r (finProdFinEquiv.symm ⟨u, hu⟩)
      else false :=
  rfl

/-- **The embedding**: each player's row is laid out by `embedRow` (no relabeling of players). -/
def embed (n : ℕ) (y : Fin k → Fin m × Fin ℓ → Bool) : Fin k → Fin n → Bool :=
  fun p => embedRow n (y p)

theorem embed_def (n : ℕ) (y : Fin k → Fin m × Fin ℓ → Bool) :
    embed n y = fun p => embedRow n (y p) :=
  rfl

/-- For `k ≥ 1` and `m ℓ ≤ n`, the embedded input has an all-ones column iff the block-game input
has one: padding columns are all `false`. -/
theorem exists_allTrue_embed_iff (hk : 1 ≤ k) {n : ℕ} (hmn : m * ℓ ≤ n)
    (y : Fin k → Fin m × Fin ℓ → Bool) :
    (∃ u : Fin n, ∀ p, embed n y p u = true) ↔ ∃ v : Fin m × Fin ℓ, ∀ p, y p v = true := by
  constructor
  · rintro ⟨u, hu⟩
    by_cases h : (u : ℕ) < m * ℓ
    · refine ⟨finProdFinEquiv.symm ⟨u, h⟩, fun p => ?_⟩
      have := hu p
      rwa [embed, embedRow, dite_eq_left h] at this
    · have := hu ⟨0, hk⟩
      rw [embed, embedRow, dite_eq_right h] at this
      exact absurd this Bool.false_ne_true
  · rintro ⟨v, hv⟩
    refine ⟨Fin.castLE hmn (finProdFinEquiv v), fun p => ?_⟩
    have h : ((Fin.castLE hmn (finProdFinEquiv v) : Fin n) : ℕ) < m * ℓ :=
      (finProdFinEquiv v).isLt
    have heq : (⟨(Fin.castLE hmn (finProdFinEquiv v) : ℕ), h⟩ : Fin (m * ℓ)) =
        finProdFinEquiv v :=
      Fin.ext rfl
    rw [embed, embedRow, dite_eq_left h, heq, Equiv.symm_apply_apply]
    exact hv p

/-- Every block is disjoint iff the block-game input has no all-ones column. -/
theorem numDisj_eq_iff (y : Fin k → Fin m × Fin ℓ → Bool) :
    numDisj y = m ↔ ¬ ∃ v : Fin m × Fin ℓ, ∀ p, y p v = true := by
  constructor
  · rintro h ⟨⟨i, u⟩, hv⟩
    have hfilt : univ.filter (fun i => ¬ ∃ u, ∀ p, block y i p u = true) = univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h)
    have hi : i ∈ univ.filter (fun i => ¬ ∃ u, ∀ p, block y i p u = true) := by
      rw [hfilt]
      exact mem_univ i
    exact (mem_filter.mp hi).2 ⟨u, hv⟩
  · intro h
    rw [numDisj, Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
    rintro i - ⟨u, hu⟩
    exact h ⟨(i, u), hu⟩

/-- At most `m` blocks are disjoint. -/
theorem numDisj_le (y : Fin k → Fin m × Fin ℓ → Bool) : numDisj y ≤ m :=
  (card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- **Disjointness of the embedded input**: for `k ≥ 1` and `m ℓ ≤ n`, the embedded input is
disjoint iff every block is disjoint, i.e. iff `numDisj y = m`. -/
theorem value_embed (hk : 1 ≤ k) {n : ℕ} (hmn : m * ℓ ≤ n) (y : Fin k → Fin m × Fin ℓ → Bool) :
    (nofDisj k n).value (embed n y) = decide (numDisj y = m) := by
  rw [nofDisj_value]
  exact decide_eq_decide.mpr (by rw [numDisj_eq_iff, exists_allTrue_embed_iff hk hmn])

/-- **The protocol on the block game**: run `π r` on the embedded input (`NOFProtocol.comap`; row
`p` of `embed n y` depends only on row `p` of `y`). Same coins, same depth. -/
def liftP (n : ℕ) {N : ℕ} (π : Fin N → NOFProtocol (fun _ : Fin k => Fin n → Bool) Bool) :
    Fin N → NOFProtocol (fun _ : Fin k => Fin m × Fin ℓ → Bool) Bool :=
  fun r => (π r).comap id (embed n) fun _ _ _ h j hj => congrArg (embedRow n) (h j hj)

@[simp] theorem run_liftP (n : ℕ) {N : ℕ}
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin n → Bool) Bool) (r : Fin N)
    (y : Fin k → Fin m × Fin ℓ → Bool) : (liftP n π r).run y = (π r).run (embed n y) :=
  NOFProtocol.run_comap _ _ _ _ _

@[simp] theorem depth_liftP (n : ℕ) {N : ℕ}
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin n → Bool) Bool) (r : Fin N) :
    (liftP (m := m) (ℓ := ℓ) n π r).depth = (π r).depth :=
  NOFProtocol.depth_comap _ _ _ _

end Embedding

/-! ### The acceptance function -/

section Accept

variable {k m ℓ N : ℕ}

theorem acceptProb_nonneg (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin m × Fin ℓ → Bool) Bool)
    (y : Fin k → Fin m × Fin ℓ → Bool) : 0 ≤ acceptProb μ π y :=
  sum_nonneg fun r _ => mul_nonneg (μ.nonneg r) (by split_ifs <;> norm_num)

theorem acceptProb_le_one (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin m × Fin ℓ → Bool) Bool)
    (y : Fin k → Fin m × Fin ℓ → Bool) : acceptProb μ π y ≤ 1 := by
  rw [acceptProb]
  refine (sum_le_sum fun r _ => ?_).trans_eq μ.sum_eq_one
  calc μ.prob r * (if (π r).run y then 1 else 0) ≤ μ.prob r * 1 :=
        mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (μ.nonneg r)
    _ = μ.prob r := mul_one _

/-- On a block-game input with every block disjoint, the lifted protocol accepts with
probability at least `1 − ε`. -/
theorem one_sub_le_acceptProb (hk : 1 ≤ k) {n : ℕ} (hmn : m * ℓ ≤ n) {ε : ℝ}
    (μ : FinDist (Fin N)) (π : Fin N → NOFProtocol (fun _ : Fin k => Fin n → Bool) Bool)
    {y : Fin k → Fin m × Fin ℓ → Bool} (herr : nofErrProb (nofDisj k n) μ π (embed n y) ≤ ε)
    (hy : numDisj y = m) : 1 - ε ≤ acceptProb μ (liftP n π) y := by
  have hv : (nofDisj k n).value (embed n y) = true := by
    rw [value_embed hk hmn, decide_eq_true hy]
  have h : nofErrProb (nofDisj k n) μ π (embed n y) = 1 - acceptProb μ (liftP n π) y := by
    have h1 : ∀ r, μ.prob r * nofWrong (nofDisj k n) ((π r).run (embed n y)) (embed n y) =
        μ.prob r - μ.prob r * if (liftP n π r).run y then 1 else 0 := by
      intro r
      rw [nofWrong, hv, run_liftP]
      cases (π r).run (embed n y) <;> simp
    rw [nofErrProb, acceptProb, sum_congr rfl fun r _ => h1 r, sum_sub_distrib, μ.sum_eq_one]
  linarith

/-- On a block-game input with a non-disjoint block, the lifted protocol accepts with
probability at most `ε`. -/
theorem acceptProb_le_of_lt (hk : 1 ≤ k) {n : ℕ} (hmn : m * ℓ ≤ n) {ε : ℝ}
    (μ : FinDist (Fin N)) (π : Fin N → NOFProtocol (fun _ : Fin k => Fin n → Bool) Bool)
    {y : Fin k → Fin m × Fin ℓ → Bool} (herr : nofErrProb (nofDisj k n) μ π (embed n y) ≤ ε)
    (hy : numDisj y < m) : acceptProb μ (liftP n π) y ≤ ε := by
  have hv : (nofDisj k n).value (embed n y) = false := by
    rw [value_embed hk hmn, decide_eq_false hy.ne]
  have h : nofErrProb (nofDisj k n) μ π (embed n y) = acceptProb μ (liftP n π) y := by
    rw [nofErrProb, acceptProb]
    refine sum_congr rfl fun r _ => ?_
    rw [nofWrong, hv, run_liftP]
    cases (π r).run (embed n y) <;> simp
  linarith

/-- **`f(m) ≥ 1 − ε`**: the acceptance function at `m` disjoint blocks. -/
theorem acceptGiven_top {t n : ℕ} (hk : 1 ≤ k) (hmn : m * gammaLen k t ≤ n) {ε : ℝ}
    (μ : FinDist (Fin N)) (π : Fin N → NOFProtocol (fun _ : Fin k => Fin n → Bool) Bool)
    (herr : ∀ x, nofErrProb (nofDisj k n) μ π x ≤ ε) :
    1 - ε ≤ acceptGiven k t m μ (liftP n π) m ∧ acceptGiven k t m μ (liftP n π) m ≤ 1 :=
  acceptGiven_mem_Icc hk μ _ le_rfl fun y hy =>
    ⟨one_sub_le_acceptProb hk hmn μ π (herr _) hy, acceptProb_le_one μ _ y⟩

/-- **`0 ≤ f(s) ≤ ε` for `s < m`**: the acceptance function below `m` disjoint blocks. -/
theorem acceptGiven_low {t n : ℕ} (hk : 1 ≤ k) (hmn : m * gammaLen k t ≤ n) {ε : ℝ}
    (μ : FinDist (Fin N)) (π : Fin N → NOFProtocol (fun _ : Fin k => Fin n → Bool) Bool)
    (herr : ∀ x, nofErrProb (nofDisj k n) μ π x ≤ ε) {s : ℕ} (hs : s < m) :
    0 ≤ acceptGiven k t m μ (liftP n π) s ∧ acceptGiven k t m μ (liftP n π) s ≤ ε :=
  acceptGiven_mem_Icc hk μ _ hs.le fun y hy =>
    ⟨acceptProb_nonneg μ _ y, acceptProb_le_of_lt hk hmn μ π (herr _) (hy ▸ hs)⟩

end Accept

/-! ### Parity correlations and the main estimate -/

/-- **The parity-correlation bound**: with `B ≤ 2^{−112}` in [RY15] Lemma 9,
`|parityCorr m j f| ≤ 2^{c − 28 j}`. -/
theorem abs_parityCorr_le {k t μ' j c N : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjm : j ≤ 2 ^ μ')
    {B : ℝ} (hB0 : 0 ≤ B) (hB : B ≤ 1 / 2 ^ 112)
    (hdisc : ∀ C : Set (Fin k → Fin j × Fin (gammaLen k t) → Bool), IsCylIntersection C →
      (∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
        ∏ i, disjSign (block x i)) x) ^ 4 ≤ B ^ j)
    (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin (2 ^ μ') × Fin (gammaLen k t) → Bool) Bool)
    (hπ : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) :
    |parityCorr (2 ^ μ') j (acceptGiven k t (2 ^ μ') μ π)| ≤ 2 ^ c / 2 ^ (28 * j) := by
  have h4 := parityCorr_acceptGiven_pow_four_le hk hj hjm hB0 hdisc μ π hπ
  have hBj : B ^ j ≤ (1 / 2 ^ 112) ^ j := pow_le_pow_left₀ hB0 hB j
  have e : (2 : ℝ) ^ (4 * c) * (1 / 2 ^ 112) ^ j = (2 ^ c / 2 ^ (28 * j)) ^ 4 := by
    rw [one_div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_one_div, mul_comm c 4,
      show 28 * j * 4 = 112 * j by ring]
  have h4' : parityCorr (2 ^ μ') j (acceptGiven k t (2 ^ μ') μ π) ^ 4 ≤
      (2 ^ c / 2 ^ (28 * j)) ^ 4 := by
    calc _ ≤ 2 ^ (4 * c) * B ^ j := h4
      _ ≤ 2 ^ (4 * c) * (1 / 2 ^ 112) ^ j := mul_le_mul_of_nonneg_left hBj (by positivity)
      _ = _ := e
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0),
    Even.pow_abs (by decide)]
  exact h4'

/-- **The main estimate**: with the body of `GammaXorDiscBound` at `c₀ > 0` and `ParityApprox`,
a public-coin protocol of cost `c` and error `ε ≤ 1/3` for `nofDisj k n` (`k ≥ 2`), and
`m = 2^μ'` blocks of length `ℓ = gammaLen k (tParam c₀ k)` with `m ℓ ≤ n`, give `m < 4225 c²`. -/
theorem pow_lt_of_protocol {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h₁ : ∀ k t m : ℕ, 2 ≤ k →
      ∀ C : Set (Fin k → Fin m × Fin (gammaLen k t) → Bool), IsCylIntersection C →
        (∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
            ∏ i, disjSign (block x i)) x) ^ 4 ≤
          (c₀ * k ^ 2 * 4 ^ k / gammaLen k t) ^ m)
    (h₂ : ParityApprox) {k n c μ' : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : ε ≤ 1 / 3)
    (h : HasNOFPublicCoinProtocol (nofDisj k n) ε c)
    (hmn : 2 ^ μ' * gammaLen k (tParam c₀ k) ≤ n) :
    ((2 ^ μ' : ℕ) : ℝ) < 4225 * c ^ 2 := by
  obtain ⟨N, μ, π, hπ, herr⟩ := h
  have hk1 : 1 ≤ k := by omega
  set t := tParam c₀ k with ht
  set f := acceptGiven k t (2 ^ μ') μ (liftP n π) with hf
  have herr' : ∀ x, nofErrProb (nofDisj k n) μ π x ≤ ε := fun x => herr x (Set.mem_univ x)
  have hπ' : ∀ r, μ.prob r ≠ 0 →
      (liftP (m := 2 ^ μ') (ℓ := gammaLen k t) n π r).depth ≤ c := fun r hr =>
    (depth_liftP (m := 2 ^ μ') (ℓ := gammaLen k t) n π r).trans_le (hπ r hr)
  have hB0 : 0 ≤ c₀ * k ^ 2 * 4 ^ k / (gammaLen k t : ℝ) := by positivity
  have hcorr : ∀ j, c + 1 ≤ j → j ≤ 2 ^ μ' →
      |parityCorr (2 ^ μ') j f| ≤ 1 / 2 ^ (3 * c + 3) / 2 ^ (12 * pow2Ceil j) :=
    fun j hj hjm => (abs_parityCorr_le hk1 (by omega) hjm hB0 (bias_le c₀ hk1) (h₁ k t j hk) μ
      (liftP n π) hπ').trans (corr_target_le hj)
  obtain ⟨g, hgdeg, hg⟩ :=
    h₂ μ' (c + 1) f (1 / 2 ^ (3 * c + 3)) (by omega) (by positivity) hcorr
  have hδ : (1 : ℝ) / 2 ^ (3 * c + 3) ≤ 1 / 8 := by
    have : (2 : ℝ) ^ 3 ≤ 2 ^ (3 * c + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hlt : ∀ s : ℕ, s < 2 ^ μ' → |g.eval (s : ℝ)| ≤ 11 / 24 := by
    intro s hs
    have h1 := hg s hs.le
    have h2 := acceptGiven_low hk1 hmn μ π herr' hs
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h2.1, h2.2]
  have htop : |1 - g.eval ((2 ^ μ' : ℕ) : ℝ)| ≤ 11 / 24 := by
    have h1 := hg (2 ^ μ') le_rfl
    have h2 := acceptGiven_top hk1 hmn μ π herr'
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h2.1, h2.2]
  have hdeg := degree_bound Nat.one_le_two_pow (by norm_num) (by norm_num) g hlt htop
  have hconst : (1 - 2 * (11 / 24 : ℝ)) / (10 * (1 - 11 / 24)) = 1 / 65 := by norm_num
  rw [hconst] at hdeg
  have hc : ⌊1 / 65 * Real.sqrt ((2 ^ μ' : ℕ) : ℝ)⌋₊ + 1 ≤ c := by omega
  have h3 : 1 / 65 * Real.sqrt ((2 ^ μ' : ℕ) : ℝ) < c := by
    have h4 := Nat.lt_floor_add_one (1 / 65 * Real.sqrt ((2 ^ μ' : ℕ) : ℝ))
    have h5 : (⌊1 / 65 * Real.sqrt ((2 ^ μ' : ℕ) : ℝ)⌋₊ : ℝ) + 1 ≤ c := by exact_mod_cast hc
    linarith
  have h6 := Real.lt_sq_of_sqrt_lt (show Real.sqrt ((2 ^ μ' : ℕ) : ℝ) < 65 * c by linarith)
  linarith

/-- From `n ≤ 2^{128} (c₀ + 1) (k 2^k)² X²` to `√n / (2^{64} √(c₀ + 1) k 2^k) ≤ X`. -/
theorem scaled_sqrt_le {c₀ X : ℝ} (hc₀ : 0 ≤ c₀) {k n : ℕ} (hk : 1 ≤ k) (hX : 0 ≤ X)
    (hn : (n : ℝ) ≤ 2 ^ 128 * (c₀ + 1) * ((k : ℝ) * 2 ^ k) ^ 2 * X ^ 2) :
    1 / (2 ^ 64 * Real.sqrt (c₀ + 1)) * Real.sqrt n / (k * 2 ^ k) ≤ X := by
  have hS : 0 < Real.sqrt (c₀ + 1) := Real.sqrt_pos.mpr (by linarith)
  have hK : (0 : ℝ) < k * 2 ^ k :=
    mul_pos (by exact_mod_cast (show 0 < k by omega)) (by positivity)
  have hsq : Real.sqrt n ≤ 2 ^ 64 * Real.sqrt (c₀ + 1) * (k * 2 ^ k) * X := by
    rw [Real.sqrt_le_left (mul_nonneg (mul_nonneg (by positivity) hK.le) hX)]
    calc (n : ℝ) ≤ _ := hn
      _ = 2 ^ 128 * Real.sqrt (c₀ + 1) ^ 2 * ((k : ℝ) * 2 ^ k) ^ 2 * X ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]
      _ = (2 ^ 64 * Real.sqrt (c₀ + 1) * (k * 2 ^ k) * X) ^ 2 := by ring
  rw [one_div_mul_eq_div, div_div, div_le_iff₀ (mul_pos (by positivity) hK)]
  calc Real.sqrt n ≤ _ := hsq
    _ = X * (2 ^ 64 * Real.sqrt (c₀ + 1) * (k * 2 ^ k)) := by ring

/-- **The trivial case** `n < ℓ`: then `√n / (2^{64} √(c₀ + 1) k 2^k) ≤ 1`, so the explicit
bound is at most `0`. -/
theorem scaled_sqrt_le_one_of_lt {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {k n : ℕ} (hk : 1 ≤ k)
    (hn : n < gammaLen k (tParam c₀ k)) :
    1 / (2 ^ 64 * Real.sqrt (c₀ + 1)) * Real.sqrt n / (k * 2 ^ k) ≤ 1 := by
  refine scaled_sqrt_le hc₀ hk zero_le_one ?_
  have h1 : (n : ℝ) ≤ gammaLen k (tParam c₀ k) := by exact_mod_cast hn.le
  have h2 := gammaLen_tParam_le hc₀ hk
  have h3 : (k : ℝ) ^ 2 * 4 ^ k = ((k : ℝ) * 2 ^ k) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have h4 : (0 : ℝ) ≤ (c₀ + 1) * ((k : ℝ) * 2 ^ k) ^ 2 := by
    have : (0 : ℝ) ≤ c₀ + 1 := by linarith
    positivity
  calc (n : ℝ) ≤ 2 ^ 112 * ((c₀ + 1) * ((k : ℝ) * 2 ^ k) ^ 2) := by
        rw [← h3]
        linarith
    _ ≤ 2 ^ 128 * ((c₀ + 1) * ((k : ℝ) * 2 ^ k) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) h4
    _ = 2 ^ 128 * (c₀ + 1) * ((k : ℝ) * 2 ^ k) ^ 2 * 1 ^ 2 := by ring

/-- **[She13] Theorem 1.1 with explicit constants**, from the body of `GammaXorDiscBound` at a
fixed `c₀ > 0` and `ParityApprox`: for `k ≥ 2` and error `ε ≤ 1/3`, a public-coin protocol for
`nofDisj k n` of cost `c` has `c₀' √n / (k 2^k) − 1 ≤ c` with `c₀' = 1 / (2^{64} √(c₀ + 1))`. -/
theorem lowerBound_explicit {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h₁ : ∀ k t m : ℕ, 2 ≤ k →
      ∀ C : Set (Fin k → Fin m × Fin (gammaLen k t) → Bool), IsCylIntersection C →
        (∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
            ∏ i, disjSign (block x i)) x) ^ 4 ≤
          (c₀ * k ^ 2 * 4 ^ k / gammaLen k t) ^ m)
    (h₂ : ParityApprox) {k n c : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : ε ≤ 1 / 3)
    (h : HasNOFPublicCoinProtocol (nofDisj k n) ε c) :
    1 / (2 ^ 64 * Real.sqrt (c₀ + 1)) * Real.sqrt n / (k * 2 ^ k) - 1 ≤ c := by
  have hk1 : 1 ≤ k := by omega
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rcases Nat.lt_or_ge n (gammaLen k (tParam c₀ k)) with hnℓ | hnℓ
  · have := scaled_sqrt_le_one_of_lt hc₀.le hk1 hnℓ
    linarith
  · obtain ⟨μ', hmn, hlt⟩ := exists_blocks (gammaLen_pos k (tParam c₀ k)) hnℓ
    have hm := pow_lt_of_protocol hc₀ h₁ h₂ hk hε h hmn
    push_cast at hm
    have hlt' : (n : ℝ) < 2 * 2 ^ μ' * gammaLen k (tParam c₀ k) := by exact_mod_cast hlt
    have hℓ := gammaLen_tParam_le hc₀.le hk1
    have h3 : (k : ℝ) ^ 2 * 4 ^ k = ((k : ℝ) * 2 ^ k) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    have hP : (0 : ℝ) ≤ (c₀ + 1) * ((k : ℝ) * 2 ^ k) ^ 2 := by
      have : (0 : ℝ) ≤ c₀ + 1 := by linarith
      positivity
    have hn : (n : ℝ) ≤ 2 ^ 128 * (c₀ + 1) * ((k : ℝ) * 2 ^ k) ^ 2 * (c : ℝ) ^ 2 := by
      calc (n : ℝ) ≤ 2 * 2 ^ μ' * gammaLen k (tParam c₀ k) := hlt'.le
        _ ≤ 2 * (4225 * c ^ 2) * (2 ^ 112 * ((c₀ + 1) * ((k : ℝ) * 2 ^ k) ^ 2)) := by
          rw [← h3]
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = (2 * 4225 * 2 ^ 112) * ((c₀ + 1) * ((k : ℝ) * 2 ^ k) ^ 2 * (c : ℝ) ^ 2) := by ring
        _ ≤ 2 ^ 128 * ((c₀ + 1) * ((k : ℝ) * 2 ^ k) ^ 2 * (c : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 2 ^ 128 * (c₀ + 1) * ((k : ℝ) * 2 ^ k) ^ 2 * (c : ℝ) ^ 2 := by ring
    have := scaled_sqrt_le hc₀.le hk1 hc0 hn
    linarith

end CommunicationComplexity.NOF.DisjRand.LB

namespace CommunicationComplexity.NOF

/-- **Randomized disjointness from the two targets** ([She13] Theorem 1.1 in the form of [RY15]
Theorem 2): `GammaXorDiscBound` and `ParityApprox` give `NofDisjRandLowerBound`, with
`c₀' = 1 / (2^{64} √(c₀ + 1))` for the constant `c₀` of `GammaXorDiscBound`, and `C₀ = 1`
(`DisjRand.LB.lowerBound_explicit`). -/
theorem nofDisjRand_lowerBound_of (h₁ : GammaXorDiscBound) (h₂ : ParityApprox) :
    NofDisjRandLowerBound := by
  obtain ⟨c₀, hc₀, hd⟩ := h₁
  exact ⟨1 / (2 ^ 64 * Real.sqrt (c₀ + 1)),
    div_pos one_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (by linarith))), 1,
    fun _ _ _ _ hk hε h => DisjRand.LB.lowerBound_explicit hc₀ hd h₂ hk hε h⟩

end CommunicationComplexity.NOF
