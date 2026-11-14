import CommunicationComplexity.NOF.DisjRand.BlockMono
import CommunicationComplexity.NOF.DisjRand.Recurrence

/-!
# [She13] Theorem 4.18 and Corollary 4.19: `GammaXorDiscBound` from `GammaRecurrence`

Stage 10 of `NOF_DISJ_RAND_PLAN.md` (§2.1, §2.2 items 5–6; §4 Stage 10). Sources: [She13]
A. Sherstov, *Communication lower bounds using directional derivatives*, STOC 2013 (ECCC
TR13-005), Theorem 4.18 and Corollary 4.19 (pp. 58–59); [RY15] A. Rao and A. Yehudayoff,
*Simplified lower bounds on the multiparty communication complexity of disjointness*, CCC 2015,
Theorem 6 (the statement for cylinder intersections).

The result is `gammaXorDiscBound_of : GammaRecurrence → GammaXorDiscBound`, with the explicit
form `Disc.gammaXorDiscBound_explicit`: if `c > 0` satisfies the body of `GammaRecurrence`
([She13] Lemma 4.15), the body of `GammaXorDiscBound` holds with `c₀ = 40000 / c + 1`.

## Parameters (Theorem 4.18)

For `μ > 0` put `P_k = ∏_{i ∈ [1, k]} (1 − (3/4)^i)` (`Disc.prodP`, with
`1/100 ≤ P_k ≤ 1` by Stage 6's `one_div_hundred_le_prod`), `α_k = (3/4)^k` (`Disc.alphaK`) and
`m_k = ⌈2^k μ / P_k⌉₊` (`Disc.mK`, [She13]'s `m_k` with a real `μ` in place of its `m`). Then
`m_k ≥ 1` for every `k` (`Disc.one_le_mK`), and `P_k = P_{k−1} (1 − α_k)` gives the step
condition `m_{k−1} ≤ ⌈(1 − α_k) m_k / 2⌉₊` (`Disc.mK_step`). With
`p_k = √(2^k / (c m_k)) + 2^k / 2^{c α_k² m_k}` (`Disc.pK`) and `q_k = 2^k / 2^{c α_k² m_k}`
(`Disc.qK`), both positive for every `k`:

* **Theorem 4.18** (`Disc.gamma_sq_le`): `Γ(k, m_k, d, ℓ)² ≤ (Σ_{i ≤ k} p_i + 8 Σ_{i ≤ k}
  q_i^{1/(d + k − i + 1)})^{Σ ℓ}`, by Stage 6's `recurrence_bound` (Lemma 4.17) with
  `A k d ℓ = Γ(k, m_k, d, ℓ)`: `Gamma_nonneg`, `Gamma_le_one`, the base case `Gamma_one_eq_zero`,
  and the recurrence from `GammaRecurrence` at `α = α_k`, `m = m_k` on the domain `ℓ_t ≤ 2^d`
  (its inner bound `Γ(k − 1, ⌈(1 − α_k) m_k / 2⌉₊, d + 1, ℓ') ≤ Γ(k − 1, m_{k−1}, d + 1, ℓ')` by
  `Gamma_antitone`, which needs `k − 1 ≥ 1`); off the domain the left side is `0`
  (`Gamma_of_lt`) and the right side is `≥ 0` because every `M i j` bounds some `Γ ≥ 0`.
* **The base estimate at `d = 0`** (`Disc.base_le`, [She13] p. 58 "one easily verifies"): for
  `k ≥ 1` and `y = c μ ≥ 4 k²`, `Σ_{i ≤ k} p_i + 8 Σ_{i ≤ k} q_i^{1/(k − i + 1)} ≤ 10 k / √y`.
  Indeed `m_i ≥ 2^i μ` gives `√(2^i / (c m_i)) ≤ 1/√y`, and `α_i² m_i ≥ (9/8)^i μ ≥ μ` gives
  `q_i ≤ 2^{i − y}` (`Disc.qK_le`). With `v = √y ≥ 2k`: `i − y ≤ −v` and, for
  `D = k − i + 1 ∈ [1, k]`, `(i − y)/D ≤ −v` (both since `y = v² ≥ 2kv ≥ vD + k`), and
  `2^{−v} ≤ 1/v` (`Disc.two_rpow_neg_le`, from `v ≤ 2^v`, `Disc.le_two_rpow`). So every
  `p_i ≤ 2/v` and every `q_i^{1/D} ≤ 1/v`. Every real power has base `2` or `q_i > 0`.

## Corollary 4.19 and `GammaXorDiscBound`

Let `k ≥ 2`, `t`, `n` blocks (the target's `m`), `ℓ = gammaLen k t`, a cylinder intersection `C`
with correlation `E`, and `R = c₀ k² 4^k / ℓ`. By `Disc.abs_sum_le_Gamma_half`
(`NOF/DisjRand/BlockMono.lean`), `|E| ≤ Γ(k, s, 0, 1, …, 1)` with `s = ⌊t/2⌋`.

* If `R ≥ 1`: `E⁴ ≤ 1 ≤ R^n` (`Γ ≤ 1`). This covers `t ≤ 1` (`ℓ ≤ 2^{k+1} ≤ k² 4^k`), in
  particular `t = 0`, and `n = 0`.
* Otherwise `s ≥ 1`; put `μ = s / (100 · 2^k)`, so `m_k ≤ s` (`P_k ≥ 1/100`) and
  `ℓ ≤ 2^k (2s + 2) ≤ 4 s 2^k`. If `c μ < 4k²` then `c ℓ < 1600 k² 4^k ≤ c c₀ k² 4^k`, i.e.
  `R > 1`, a contradiction. So `c μ ≥ 4k²`, and
  `E⁴ ≤ Γ(k, m_k, 0, 1)⁴ ≤ (base²)^n ≤ (100 k² / (c μ))^n ≤ R^n`, the last step because
  `100 k² ℓ ≤ 400 k² 2^k s ≤ c₀ c k² 4^k μ` (`c₀ c ≥ 40000`).

Only `n`-th powers and fourth powers of nonnegative reals are used; every division is by a
quantity proved positive. Helpers live in `CommunicationComplexity.NOF.DisjRand.Disc`.
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace Disc

/-! ### The recurrence hypothesis -/

/-- The body of `GammaRecurrence` ([She13] Lemma 4.15) at the constant `c`. The truncated
subtraction `ℓ t - i t - (d + 1) * j t` is [She13]'s `max{0, ·}` (intended). -/
def RecBody (c : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ (k m d n : ℕ), 2 ≤ k → 1 ≤ m →
    ∀ ℓ : Fin n → ℕ, (∀ t, ℓ t ≤ 2 ^ d) →
    ∀ M : (Fin n → ℕ) → (Fin n → ℕ) → ℝ,
      (∀ i j ℓ' : Fin n → ℕ, (∀ t, 2 * (ℓ t - i t - (d + 1) * j t) ≤ ℓ' t) →
        (∀ t, ℓ' t ≤ 2 ^ (d + 1)) →
        Gamma (k - 1) ⌈(1 - α) * m / 2⌉₊ (d + 1) ℓ' ≤ M i j) →
      Gamma k m d ℓ ^ 2 ≤
        ∑ i ∈ Fintype.piFinset fun t => range (ℓ t + 1),
          ∑ j ∈ Fintype.piFinset fun t => range (ℓ t + 1),
            (∏ t, ((ℓ t).choose (i t) * (ℓ t - i t).choose (j t) : ℝ) *
              (Real.sqrt (2 ^ k / (c * m)) + 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m)) ^ i t *
              (2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m)) ^ j t) * M i j

theorem gammaRecurrence_iff_recBody : GammaRecurrence ↔ ∃ c : ℝ, 0 < c ∧ RecBody c :=
  Iff.rfl

/-! ### The parameters of Theorem 4.18 -/

/-- `P_k = ∏_{i ∈ [1, k]} (1 − (3/4)^i)`. -/
noncomputable def prodP (k : ℕ) : ℝ := ∏ i ∈ Icc 1 k, (1 - (3 / 4 : ℝ) ^ i)

theorem prodP_def (k : ℕ) : prodP k = ∏ i ∈ Icc 1 k, (1 - (3 / 4 : ℝ) ^ i) :=
  rfl

theorem one_div_hundred_le_prodP (k : ℕ) : 1 / 100 ≤ prodP k :=
  one_div_hundred_le_prod k

theorem prodP_pos (k : ℕ) : 0 < prodP k :=
  lt_of_lt_of_le (by norm_num) (one_div_hundred_le_prodP k)

theorem prodP_le_one (k : ℕ) : prodP k ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => by
      have : (3 / 4 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith)
    fun i _ => by
      have : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ i := by positivity
      linarith

theorem prodP_succ (k : ℕ) : prodP (k + 1) = prodP k * (1 - (3 / 4 : ℝ) ^ (k + 1)) :=
  prod_Icc_succ_top (by omega) _

/-- `α_k = (3/4)^k`. -/
noncomputable def alphaK (k : ℕ) : ℝ := (3 / 4 : ℝ) ^ k

theorem alphaK_def (k : ℕ) : alphaK k = (3 / 4 : ℝ) ^ k :=
  rfl

/-- `m_k = ⌈2^k μ / P_k⌉₊` ([She13] p. 58, with a real parameter `μ > 0`). -/
noncomputable def mK (μ : ℝ) (k : ℕ) : ℕ := ⌈2 ^ k * μ / prodP k⌉₊

theorem mK_def (μ : ℝ) (k : ℕ) : mK μ k = ⌈2 ^ k * μ / prodP k⌉₊ :=
  rfl

/-- `p_k = √(2^k / (c m_k)) + 2^k / 2^{c α_k² m_k}` ([She13] p. 58). -/
noncomputable def pK (c μ : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 ^ k / (c * mK μ k)) + 2 ^ k / (2 : ℝ) ^ (c * alphaK k ^ 2 * mK μ k)

theorem pK_def (c μ : ℝ) (k : ℕ) :
    pK c μ k = Real.sqrt (2 ^ k / (c * mK μ k)) + 2 ^ k / (2 : ℝ) ^ (c * alphaK k ^ 2 * mK μ k) :=
  rfl

/-- `q_k = 2^k / 2^{c α_k² m_k}` ([She13] p. 58). -/
noncomputable def qK (c μ : ℝ) (k : ℕ) : ℝ := 2 ^ k / (2 : ℝ) ^ (c * alphaK k ^ 2 * mK μ k)

theorem qK_def (c μ : ℝ) (k : ℕ) : qK c μ k = 2 ^ k / (2 : ℝ) ^ (c * alphaK k ^ 2 * mK μ k) :=
  rfl

theorem pK_eq (c μ : ℝ) (k : ℕ) : pK c μ k = Real.sqrt (2 ^ k / (c * mK μ k)) + qK c μ k :=
  rfl

theorem qK_pos (c μ : ℝ) (k : ℕ) : 0 < qK c μ k :=
  div_pos (by positivity) (Real.rpow_pos_of_pos two_pos _)

theorem pK_pos (c μ : ℝ) (k : ℕ) : 0 < pK c μ k := by
  rw [pK_eq]
  exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (qK_pos c μ k)

/-- `m_k ≥ 1` for every `k` (`μ > 0`). -/
theorem one_le_mK {μ : ℝ} (hμ : 0 < μ) (k : ℕ) : 1 ≤ mK μ k :=
  Nat.ceil_pos.mpr (div_pos (by positivity) (prodP_pos k))

theorem le_mK (μ : ℝ) (k : ℕ) : 2 ^ k * μ / prodP k ≤ mK μ k :=
  Nat.le_ceil _

/-- `2^k μ ≤ m_k` (`P_k ≤ 1`). -/
theorem two_pow_mul_le_mK {μ : ℝ} (hμ : 0 < μ) (k : ℕ) : 2 ^ k * μ ≤ mK μ k :=
  (le_div_self (by positivity) (prodP_pos k) (prodP_le_one k)).trans (le_mK μ k)

/-- **The step condition** `m_{k−1} ≤ ⌈(1 − α_k) m_k / 2⌉₊` (here `k = j + 1`): from
`P_{j+1} = P_j (1 − α_{j+1})`. -/
theorem mK_step {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    mK μ j ≤ ⌈(1 - alphaK (j + 1)) * (mK μ (j + 1) : ℝ) / 2⌉₊ := by
  refine Nat.ceil_mono ?_
  have hP := prodP_pos j
  have ha : 0 < 1 - (3 / 4 : ℝ) ^ (j + 1) := by
    have : (3 / 4 : ℝ) ^ (j + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  calc 2 ^ j * μ / prodP j
      = (1 - alphaK (j + 1)) * (2 ^ (j + 1) * μ / prodP (j + 1)) / 2 := by
        rw [prodP_succ, alphaK]
        field_simp
        ring
    _ ≤ (1 - alphaK (j + 1)) * (mK μ (j + 1) : ℝ) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_mK μ (j + 1)) ha.le)
          (by norm_num)

/-! ### Theorem 4.18 -/

/-- **[She13] Theorem 4.18** (in the form (4.62), squared): with the parameters `m_k`, `α_k`,
`p_k`, `q_k` above, `Γ(k, m_k, d, ℓ)² ≤ (Σ_{i ∈ [1,k]} p_i + 8 Σ_{i ∈ [1,k]}
q_i^{1/(d + k − i + 1)})^{Σ_t ℓ_t}`, from Stage 6's `recurrence_bound` ([She13] Lemma 4.17)
with `A k d ℓ = Γ(k, m_k, d, ℓ)`. Only `RecBody c` is assumed: the proof uses `p_k`, `q_k`
only through `p_k, q_k > 0` and the recurrence (for the pinned `c > 0` every division in `p_k` is
by a positive number, as `m_k ≥ 1`). -/
theorem gamma_sq_le {c : ℝ} (h : RecBody c) {μ : ℝ} (hμ : 0 < μ) {n k : ℕ} (hk : 1 ≤ k)
    (d : ℕ) (ℓ : Fin n → ℕ) :
    Gamma k (mK μ k) d ℓ ^ 2 ≤ (∑ i ∈ Icc 1 k, pK c μ i +
      8 * ∑ i ∈ Icc 1 k, qK c μ i ^ (1 / ((d : ℝ) + k - i + 1))) ^ ∑ t, ℓ t := by
  refine recurrence_bound (fun k d ℓ => Gamma k (mK μ k) d ℓ) (pK c μ) (qK c μ)
    (pK_pos c μ) (qK_pos c μ) (fun _ _ _ => Gamma_nonneg _ _ _ _)
    (fun _ _ _ => Gamma_le_one _ _ _ _) (fun d _ hℓ => Gamma_one_eq_zero _ d hℓ) ?_ hk d ℓ
  intro k' hk' d' ℓ' M hM
  obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
  have hj : 1 ≤ j := by omega
  simp only [Nat.add_sub_cancel] at hM ⊢
  by_cases hdom : ∀ t, ℓ' t ≤ 2 ^ d'
  · have hα0 : 0 < alphaK (j + 1) := by unfold alphaK; positivity
    have hα1 : alphaK (j + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have key := h (alphaK (j + 1)) hα0 hα1 (j + 1) (mK μ (j + 1)) d' n hk' (one_le_mK hμ _) ℓ'
      hdom M fun i jj ℓ'' h1 _ => by
        simp only [Nat.add_sub_cancel]
        exact (Gamma_antitone hj (mK_step hμ j) ℓ'').trans (hM i jj ℓ'' h1)
    exact key
  · push Not at hdom
    rw [Gamma_of_lt hdom, sq, zero_mul]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun jj _ => mul_nonneg
      (Finset.prod_nonneg fun t _ => ?_) ?_
    · have := pK_pos c μ (j + 1)
      have := qK_pos c μ (j + 1)
      positivity
    · exact (Gamma_nonneg _ _ _ _).trans (hM i jj (fun t => 2 * ℓ' t)
        fun t => Nat.mul_le_mul_left 2 ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))

/-! ### The base estimate at `d = 0` -/

/-- `v ≤ 2^v` for `v ≥ 0` (from `⌊v⌋₊ < 2^{⌊v⌋₊}`). -/
theorem le_two_rpow {v : ℝ} (hv : 0 ≤ v) : v ≤ (2 : ℝ) ^ v := by
  have h1 : v < ⌊v⌋₊ + 1 := Nat.lt_floor_add_one v
  have h2 : ((⌊v⌋₊ : ℕ) : ℝ) + 1 ≤ 2 ^ (⌊v⌋₊ : ℕ) := by
    exact_mod_cast Nat.lt_two_pow_self
  have h3 : (2 : ℝ) ^ (⌊v⌋₊ : ℕ) ≤ 2 ^ v := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hv)
  linarith

/-- `2^{−v} ≤ 1/v` for `v > 0`. -/
theorem two_rpow_neg_le {v : ℝ} (hv : 0 < v) : (2 : ℝ) ^ (-v) ≤ 1 / v := by
  rw [Real.rpow_neg (by norm_num), one_div]
  exact inv_anti₀ hv (le_two_rpow hv.le)

/-- `q_i ≤ 2^{i − c μ}`: `c α_i² m_i ≥ c (9/16)^i 2^i μ ≥ c μ`. -/
theorem qK_le {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) (i : ℕ) :
    qK c μ i ≤ (2 : ℝ) ^ ((i : ℝ) - c * μ) := by
  have hm := two_pow_mul_le_mK hμ i
  have ha : alphaK i ^ 2 * (2 : ℝ) ^ i = (9 / 8 : ℝ) ^ i := by
    rw [alphaK, ← pow_mul, mul_comm i 2, pow_mul, ← mul_pow]
    norm_num
  have h98 : (1 : ℝ) ≤ (9 / 8 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have hX : c * μ ≤ c * alphaK i ^ 2 * mK μ i := by
    have h1 : μ ≤ alphaK i ^ 2 * mK μ i := by
      calc μ ≤ (9 / 8 : ℝ) ^ i * μ := le_mul_of_one_le_left hμ.le h98
        _ = alphaK i ^ 2 * (2 ^ i * μ) := by rw [← ha]; ring
        _ ≤ alphaK i ^ 2 * mK μ i := by gcongr
    calc c * μ ≤ c * (alphaK i ^ 2 * mK μ i) := mul_le_mul_of_nonneg_left h1 hc.le
      _ = c * alphaK i ^ 2 * mK μ i := by ring
  calc qK c μ i = (2 : ℝ) ^ ((i : ℝ) - c * alphaK i ^ 2 * mK μ i) := by
        rw [qK, Real.rpow_sub two_pos, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((i : ℝ) - c * μ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- `√(2^i / (c m_i)) ≤ 1 / √(c μ)` (`m_i ≥ 2^i μ`). -/
theorem sqrt_part_le {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) (i : ℕ) :
    Real.sqrt (2 ^ i / (c * mK μ i)) ≤ 1 / Real.sqrt (c * μ) := by
  have hm := two_pow_mul_le_mK hμ i
  have hm0 : (0 : ℝ) < mK μ i := by exact_mod_cast one_le_mK hμ i
  rw [one_div, ← Real.sqrt_inv]
  refine Real.sqrt_le_sqrt ?_
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (2 : ℝ) ^ i * (c * μ) = c * (2 ^ i * μ) := by ring
    _ ≤ c * mK μ i := mul_le_mul_of_nonneg_left hm hc.le
    _ = 1 * (c * mK μ i) := by ring

/-- **The base estimate at `d = 0`** ([She13] p. 58, "one easily verifies", with the case
analysis made explicit): for `k ≥ 1` and `c μ ≥ 4 k²`,
`Σ_{i ∈ [1,k]} p_i + 8 Σ_{i ∈ [1,k]} q_i^{1/(k − i + 1)} ≤ 10 k / √(c μ)`. -/
theorem base_le {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) {k : ℕ} (hk : 1 ≤ k)
    (hy : 4 * (k : ℝ) ^ 2 ≤ c * μ) :
    ∑ i ∈ Icc 1 k, pK c μ i + 8 * ∑ i ∈ Icc 1 k, qK c μ i ^ (1 / (((0 : ℕ) : ℝ) + k - i + 1)) ≤
      10 * k / Real.sqrt (c * μ) := by
  have hcμ : 0 < c * μ := mul_pos hc hμ
  set v := Real.sqrt (c * μ) with hv
  have hv0 : 0 < v := Real.sqrt_pos.mpr hcμ
  have hvsq : v ^ 2 = c * μ := Real.sq_sqrt hcμ.le
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hv2k : 2 * (k : ℝ) ≤ v := by
    have h4 : (2 * (k : ℝ)) ^ 2 ≤ v ^ 2 := by rw [hvsq]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hv0.le two_ne_zero).mp h4
  have hneg : (2 : ℝ) ^ (-v) ≤ 1 / v := two_rpow_neg_le hv0
  have hvk : 2 * (k : ℝ) * v ≤ v * v := mul_le_mul_of_nonneg_right hv2k hv0.le
  have hkv : 1 * v ≤ (k : ℝ) * v := mul_le_mul_of_nonneg_right hk1 hv0.le
  have hp : ∀ i ∈ Icc 1 k, pK c μ i ≤ 2 / v := by
    intro i hi
    rw [mem_Icc] at hi
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast hi.2
    rw [pK_eq]
    have h1 : Real.sqrt (2 ^ i / (c * mK μ i)) ≤ 1 / v := sqrt_part_le hc hμ i
    have h2 : qK c μ i ≤ 1 / v := by
      refine (qK_le hc hμ i).trans (le_trans ?_ hneg)
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      nlinarith
    calc _ ≤ 1 / v + 1 / v := add_le_add h1 h2
      _ = 2 / v := by ring
  have hq : ∀ i ∈ Icc 1 k, qK c μ i ^ (1 / (((0 : ℕ) : ℝ) + k - i + 1)) ≤ 1 / v := by
    intro i hi
    rw [mem_Icc] at hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast hi.2
    set D : ℝ := ((0 : ℕ) : ℝ) + k - i + 1 with hD
    have hD1 : 1 ≤ D := by rw [hD, Nat.cast_zero]; linarith
    have hDk : D ≤ k := by rw [hD, Nat.cast_zero]; linarith
    have hvD : v * D ≤ v * k := mul_le_mul_of_nonneg_left hDk hv0.le
    calc qK c μ i ^ (1 / D) ≤ ((2 : ℝ) ^ ((i : ℝ) - c * μ)) ^ (1 / D) :=
          Real.rpow_le_rpow (qK_pos c μ i).le (qK_le hc hμ i) (by positivity)
      _ = (2 : ℝ) ^ (((i : ℝ) - c * μ) * (1 / D)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (-v) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [mul_one_div, div_le_iff₀ (by linarith)]
          nlinarith
      _ ≤ 1 / v := hneg
  have hcard : (Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
  calc _ ≤ ∑ _i ∈ Icc 1 k, 2 / v + 8 * ∑ _i ∈ Icc 1 k, 1 / v :=
        add_le_add (Finset.sum_le_sum hp)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hq) (by norm_num))
    _ = 10 * k / v := by
        rw [Finset.sum_const, Finset.sum_const, hcard, nsmul_eq_mul, nsmul_eq_mul]
        ring

/-! ### Corollary 4.19 -/

/-- `ℓ = gammaLen k t ≤ 2^k (2 ⌊t/2⌋ + 2)`. -/
theorem gammaLen_le (k t : ℕ) : gammaLen k t ≤ 2 ^ k * (2 * (t / 2) + 2) :=
  calc gammaLen k t = 2 ^ (k - 1) + t * (2 ^ k - 1) := rfl
    _ ≤ 2 ^ k + t * 2 ^ k :=
        add_le_add (Nat.pow_le_pow_right two_pos (Nat.sub_le k 1))
          (Nat.mul_le_mul_left t (Nat.sub_le _ _))
    _ = 2 ^ k * (t + 1) := by ring
    _ ≤ 2 ^ k * (2 * (t / 2) + 2) := Nat.mul_le_mul_left _ (by omega)

theorem gammaLen_pos (k t : ℕ) : 0 < gammaLen k t :=
  Nat.add_pos_left (Nat.two_pow_pos _) _

/-- **[She13] Corollary 4.19 in the form of `GammaXorDiscBound`, explicit**: if `c > 0`
satisfies the body of `GammaRecurrence` ([She13] Lemma 4.15), then for `k ≥ 2`, every `t`, `m`
blocks and every cylinder intersection `C` of the block game,
`E⁴ ≤ ((40000 / c + 1) k² 4^k / ℓ)^m` with `ℓ = gammaLen k t`. The truncated subtraction in the
hypothesis is [She13]'s `max{0, ·}` (intended). -/
theorem gammaXorDiscBound_explicit {c : ℝ} (hc : 0 < c)
    (h : ∀ α : ℝ, 0 < α → α < 1 → ∀ (k m d n : ℕ), 2 ≤ k → 1 ≤ m →
      ∀ ℓ : Fin n → ℕ, (∀ t, ℓ t ≤ 2 ^ d) →
      ∀ M : (Fin n → ℕ) → (Fin n → ℕ) → ℝ,
        (∀ i j ℓ' : Fin n → ℕ, (∀ t, 2 * (ℓ t - i t - (d + 1) * j t) ≤ ℓ' t) →
          (∀ t, ℓ' t ≤ 2 ^ (d + 1)) →
          Gamma (k - 1) ⌈(1 - α) * m / 2⌉₊ (d + 1) ℓ' ≤ M i j) →
        Gamma k m d ℓ ^ 2 ≤
          ∑ i ∈ Fintype.piFinset fun t => range (ℓ t + 1),
            ∑ j ∈ Fintype.piFinset fun t => range (ℓ t + 1),
              (∏ t, ((ℓ t).choose (i t) * (ℓ t - i t).choose (j t) : ℝ) *
                (Real.sqrt (2 ^ k / (c * m)) + 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m)) ^ i t *
                (2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m)) ^ j t) * M i j) :
    ∀ k t m : ℕ, 2 ≤ k →
      ∀ C : Set (Fin k → Fin m × Fin (gammaLen k t) → Bool), IsCylIntersection C →
        (∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
            ∏ i, disjSign (block x i)) x) ^ 4 ≤
          ((40000 / c + 1) * k ^ 2 * 4 ^ k / gammaLen k t) ^ m := by
  intro k t n hk C hC
  set E := ∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
    ∏ i, disjSign (block x i)) x with hE
  set c₀ : ℝ := 40000 / c + 1 with hc₀
  have hc₀c : c₀ * c = 40000 + c := by rw [hc₀]; field_simp
  have hc₀1 : 1 ≤ c₀ := by
    have : 0 < 40000 / c := by positivity
    linarith
  have hE1 : |E| ≤ Gamma k (t / 2) 0 (fun _ : Fin n => 1) := abs_sum_le_Gamma_half hk t C hC
  have hℓ0 : (0 : ℝ) < gammaLen k t := by exact_mod_cast gammaLen_pos k t
  set ℓ : ℝ := (gammaLen k t : ℝ) with hℓ
  set K : ℝ := (k : ℝ) ^ 2 with hK
  set T : ℝ := (2 : ℝ) ^ k with hT
  have hT1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hT4 : (4 : ℝ) ^ k = T * T := by rw [hT, ← mul_pow]; norm_num
  have hK4 : 4 ≤ K := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hE4 : E ^ 4 = |E| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ E).symm
  by_cases hR : 1 ≤ c₀ * K * 4 ^ k / ℓ
  · -- the trivial regime
    calc E ^ 4 = |E| ^ 4 := hE4
      _ ≤ 1 := pow_le_one₀ (abs_nonneg E) (hE1.trans (Gamma_le_one _ _ _ _))
      _ ≤ (c₀ * K * 4 ^ k / ℓ) ^ n := one_le_pow₀ hR
  push Not at hR
  have hbig : c₀ * K * 4 ^ k < ℓ := (div_lt_one hℓ0).mp hR
  set s : ℕ := t / 2 with hs
  have hℓs : ℓ ≤ T * (2 * s + 2) := by
    rw [hℓ, hT]
    exact_mod_cast gammaLen_le k t
  have hs1 : 1 ≤ s := by
    by_contra hs0
    have h0 : (s : ℝ) = 0 := by exact_mod_cast (show s = 0 by omega)
    rw [h0] at hℓs
    have : T * (2 * 0 + 2) ≤ c₀ * K * 4 ^ k := by
      rw [hT4]
      have h1 : T * 2 ≤ T * T * 4 := by nlinarith
      have h2 : T * T * 4 ≤ c₀ * K * (T * T) := by
        have : (4 : ℝ) ≤ c₀ * K := by nlinarith
        nlinarith [mul_pos (by positivity : (0 : ℝ) < T) (by positivity : (0 : ℝ) < T)]
      linarith
    linarith
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hℓ4 : ℓ ≤ 4 * T * s := by nlinarith
  set μ : ℝ := s / (100 * T) with hμ_def
  have hμ : 0 < μ := by positivity
  have hcμ : c * μ * (100 * T) = c * s := by rw [hμ_def]; field_simp
  have hy : 4 * (k : ℝ) ^ 2 ≤ c * μ := by
    by_contra hy
    push Not at hy
    have h1 : c * s < 400 * T * K := by
      rw [← hcμ]
      have : 0 < 100 * T := by positivity
      nlinarith
    have h2 : c * ℓ < 1600 * K * (T * T) := by
      have : c * ℓ ≤ 4 * T * (c * s) := by nlinarith
      have hT0 : 0 < 4 * T := by positivity
      nlinarith [mul_lt_mul_of_pos_left h1 hT0]
    have h3 : 1600 * K * (T * T) ≤ c * (c₀ * K * 4 ^ k) := by
      rw [hT4]
      have hKT : 0 ≤ K * (T * T) := by positivity
      nlinarith
    have : c * ℓ < c * (c₀ * K * 4 ^ k) := lt_of_lt_of_le h2 h3
    have := lt_of_mul_lt_mul_left this hc.le
    linarith
  have hmk : mK μ k ≤ s := by
    refine Nat.ceil_le.mpr ?_
    have hP := prodP_pos k
    have hP100 := one_div_hundred_le_prodP k
    have heq : 2 ^ k * μ / prodP k = s / (100 * prodP k) := by
      rw [hμ_def, hT]
      field_simp
    rw [heq]
    exact div_le_self (Nat.cast_nonneg _) (by linarith)
  have hG : Gamma k s 0 (fun _ : Fin n => 1) ≤ Gamma k (mK μ k) 0 (fun _ : Fin n => 1) :=
    Gamma_antitone (by omega) hmk _
  have hTh := gamma_sq_le h hμ (n := n) (k := k) (by omega) 0 (fun _ => 1)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hTh
  have hB := base_le hc hμ (by omega) hy
  set base := ∑ i ∈ Icc 1 k, pK c μ i +
    8 * ∑ i ∈ Icc 1 k, qK c μ i ^ (1 / (((0 : ℕ) : ℝ) + k - i + 1)) with hbase
  have hb0 : 0 ≤ base := by
    have h1 : 0 ≤ ∑ i ∈ Icc 1 k, pK c μ i := Finset.sum_nonneg fun i _ => (pK_pos c μ i).le
    have h2 : 0 ≤ ∑ i ∈ Icc 1 k, qK c μ i ^ (1 / (((0 : ℕ) : ℝ) + k - i + 1)) :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (qK_pos c μ i).le _
    linarith
  have hcμ0 : 0 < c * μ := mul_pos hc hμ
  have hb2 : base ^ 2 ≤ c₀ * K * 4 ^ k / ℓ := by
    have h1 : base ^ 2 ≤ (10 * k / Real.sqrt (c * μ)) ^ 2 := pow_le_pow_left₀ hb0 hB 2
    have h2 : (10 * k / Real.sqrt (c * μ)) ^ 2 = 100 * K / (c * μ) := by
      rw [div_pow, Real.sq_sqrt hcμ0.le, hK]
      ring
    have h3 : 100 * K / (c * μ) ≤ c₀ * K * 4 ^ k / ℓ := by
      rw [div_le_div_iff₀ hcμ0 hℓ0]
      have hKTs : 0 ≤ K * T * s := by positivity
      calc 100 * K * ℓ ≤ 100 * K * (4 * T * s) := by gcongr
        _ = 400 * (K * T * s) := by ring
        _ ≤ (c₀ * c) * (K * T * s) / 100 := by rw [hc₀c]; nlinarith
        _ = c₀ * K * (T * T) * (c * μ) := by
            have : c * μ = c * s / (100 * T) := by
              rw [← hcμ]; field_simp
            rw [this]
            field_simp
        _ = c₀ * K * 4 ^ k * (c * μ) := by rw [hT4]
    rw [← h2] at h3
    exact h1.trans h3
  calc E ^ 4 = |E| ^ 4 := hE4
    _ ≤ Gamma k (mK μ k) 0 (fun _ : Fin n => 1) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg E) (hE1.trans hG) 4
    _ = (Gamma k (mK μ k) 0 (fun _ : Fin n => 1) ^ 2) ^ 2 := by ring
    _ ≤ (base ^ n) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hTh 2
    _ = (base ^ 2) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (c₀ * K * 4 ^ k / ℓ) ^ n := pow_le_pow_left₀ (sq_nonneg _) hb2 n

end Disc

end DisjRand

/-- **[She13] Corollary 4.19 / [RY15] Theorem 6 from Lemma 4.15**: the recurrence for `Γ`
(`GammaRecurrence`, with constant `c`) implies Sherstov's discrepancy bound for the block game,
with `c₀ = 40000 / c + 1` (`DisjRand.Disc.gammaXorDiscBound_explicit`). -/
theorem gammaXorDiscBound_of (h : GammaRecurrence) : GammaXorDiscBound := by
  obtain ⟨c, hc, hrec⟩ := h
  exact ⟨40000 / c + 1, by positivity, DisjRand.Disc.gammaXorDiscBound_explicit hc hrec⟩

end CommunicationComplexity.NOF
