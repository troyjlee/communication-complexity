import CommunicationComplexity.NOF.DisjRand.StatL1

/-!
# Bad mass of `λ_{k,m}` and of the `ν`-weights ([She13] Lemmas 4.10–4.11)

Stage 7 of `NOF_DISJ_RAND_PLAN.md` (§2.2.2, §4 Stage 7). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005),
pp. 41–43. Helpers live in `CommunicationComplexity.NOF.DisjRand.St`.

With `m' = ⌈(1 − α) m / 2⌉`, both bounds are `2^{k+1} e^{−α² m / 24}`, under the hypothesis
`8 ≤ α m` (`lemma410`, `lemma411`). [She13] claims `P[¬E] ≤ 2^{−Ω(α² m)}` per block, which is
false for small `α² m` (outline §9 items 4–5); Theorem 4.12 only uses the bounds when `α² m` is
large, and its other case is trivial (`NOF/DisjRand/Statistics.lean`).

* **Tails** (`ov_low_tail`, `block_tail`, `beta_tail`, `hypW_tail`): every pattern count is
  hypergeometric (`hypBeta M` is `r = M + 2` draws from `2M + 3` with `M + 2` marked, `hypW M` is
  `M` draws from `2M` with `M` marked), and Stage 6's Hoeffding bound
  (`sum_choose_mul_choose_le_exp`) bounds both tails; the upper tail is the lower tail of the
  unmarked count (`Finset.sum_range_reflect`).
* **Blocks.** Under `λ` (Algorithm 2) the count `c` of `(e_z, e'_z)` gives the block
  `{c, c − 1, s + 1 − c, s + 1 − c}`, which is good when `t < c < s'` (`badA`, `badB`); under `ν`
  goodness of `P(J, J')` needs `2m' ≤ J z ≤ 2m − 1 − 2m'` and `m' ≤ J' z ≤ m − 1 − m'`
  (`badJA`, `badJB`). Each bad event has probability at most `2 e^{−α² m / 24}`
  (`tailA_lam`, `tailB_lam`, `tailA_nu`, `tailB_nu`): the thresholds are at least `α m / 4`
  below the means `≈ m` (resp. `m/2`), since `2m' < (1 − α) m + 2`.
* **Union bound** over the `2^{k−1}` blocks of each matrix, through the marginals of product
  laws (`sum_prod_marg`). For `λ` the block `1^{k−1}` is always good (`2m + 1 − f − f' ≥ 2m'`),
  which is where `m ≥ 2` enters ([She13] (4.21)).
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace St

open P1

variable {k : ℕ}

/-! ### Hypergeometric tails -/

/-- Stage 6's Hoeffding bound, normalized, with a gap `g` below the mean. -/
theorem ov_low_tail {N K r t : ℕ} {g : ℝ} (hK : K ≤ N) (hr : 1 ≤ r) (hrN : r ≤ N) (hg : 0 ≤ g)
    (ht : (t : ℝ) + g ≤ r * K / N) :
    ∑ i ∈ range (t + 1), (K.choose i * (N - K).choose (r - i) : ℝ) / N.choose r ≤
      Real.exp (-2 * g ^ 2 / r) := by
  have hC : (0 : ℝ) < N.choose r := by exact_mod_cast Nat.choose_pos hrN
  have h := sum_choose_mul_choose_le_exp hK hr hrN (by linarith : (t : ℝ) ≤ r * K / N)
  rw [← Finset.sum_div, div_le_iff₀ hC]
  refine h.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hC.le
  apply Real.exp_le_exp.mpr
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsq : g ^ 2 ≤ ((r : ℝ) * K / N - t) ^ 2 := by nlinarith
  rw [div_le_div_iff_of_pos_right hrR]
  linarith

/-- **Two-sided tail of a hypergeometric law on `Fin n`**: the mass of `{j ≤ t} ∪ {s ≤ j}` is at
most `2 e^{−2g²/r}` when `t` is `g` below the mean `rK/N` of the marked count and `r − s` is `g`
below the mean of the unmarked count. -/
theorem block_tail {N K r n t s : ℕ} {g : ℝ} (p : ℕ → ℝ) (hK : K ≤ N) (hr : 1 ≤ r)
    (hrN : r ≤ N) (hrn : r + 1 ≤ n) (htr : t ≤ r) (hs : s ≤ r) (hg : 0 ≤ g)
    (hp : ∀ j, j ≤ r → p j = (K.choose j * (N - K).choose (r - j) : ℝ) / N.choose r)
    (hp0 : ∀ j, r < j → p j = 0)
    (ht : (t : ℝ) + g ≤ r * K / N) (hs' : ((r - s : ℕ) : ℝ) + g ≤ r * ((N - K : ℕ) : ℝ) / N) :
    ∑ j : Fin n, p j * (if (j : ℕ) ≤ t ∨ s ≤ (j : ℕ) then 1 else 0) ≤
      2 * Real.exp (-2 * g ^ 2 / r) := by
  have hC : (0 : ℝ) < N.choose r := by exact_mod_cast Nat.choose_pos hrN
  have hpn : ∀ j, 0 ≤ p j := by
    intro j
    by_cases hj : j ≤ r
    · rw [hp j hj]; positivity
    · rw [hp0 j (by omega)]
  have hsplit : ∀ j : Fin n, p j * (if (j : ℕ) ≤ t ∨ s ≤ (j : ℕ) then 1 else 0) ≤
      p j * (if (j : ℕ) ≤ t then 1 else 0) + p j * (if s ≤ (j : ℕ) then 1 else 0) := by
    intro j
    have := hpn j
    split_ifs <;> simp_all
  refine (Finset.sum_le_sum fun j _ => hsplit j).trans ?_
  rw [Finset.sum_add_distrib, two_mul]
  refine add_le_add ?_ ?_
  · rw [Fin.sum_univ_eq_sum_range (fun j => p j * (if j ≤ t then 1 else 0)) n,
      ← Finset.sum_range_add_sum_Ico _ (show t + 1 ≤ n by omega)]
    have h0 : ∑ j ∈ Ico (t + 1) n, p j * (if j ≤ t then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [mem_Ico] at hj; rw [ite_eq_right (by omega), mul_zero]
    rw [h0, add_zero]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j hj => ?_) (ov_low_tail hK hr hrN hg ht)
    rw [mem_range] at hj
    rw [ite_eq_left (by omega), mul_one, hp j (by omega)]
  · rw [Fin.sum_univ_eq_sum_range (fun j => p j * (if s ≤ j then 1 else 0)) n,
      ← Finset.sum_range_add_sum_Ico _ hrn]
    have h0 : ∑ j ∈ Ico (r + 1) n, p j * (if s ≤ j then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [mem_Ico] at hj; rw [hp0 j (by omega), zero_mul]
    rw [h0, add_zero, ← Finset.sum_range_reflect]
    simp only [show r + 1 - 1 = r by omega]
    rw [← Finset.sum_range_add_sum_Ico _ (show r - s + 1 ≤ r + 1 by omega)]
    have h1 : ∑ i ∈ Ico (r - s + 1) (r + 1), p (r - i) * (if s ≤ r - i then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [mem_Ico] at hi; rw [ite_eq_right (by omega), mul_zero]
    rw [h1, add_zero]
    have hNK : N - (N - K) = K := by omega
    have hlow := ov_low_tail (K := N - K) (t := r - s) (Nat.sub_le N K) hr hrN hg
      (by rw [show ((N - K : ℕ) : ℝ) = ((N - K : ℕ) : ℝ) from rfl]; exact hs')
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i hi => ?_) hlow
    rw [mem_range] at hi
    rw [ite_eq_left (by omega), mul_one, hp (r - i) (by omega), hNK,
      show r - (r - i) = i by omega, mul_comm]

/-- `hypBeta M j` as a hypergeometric law: `r = M + 2` draws from `2M + 3` with `M + 2` marked. -/
theorem hypBeta_ov (M j : ℕ) (hj : j ≤ M + 2) :
    hypBeta M j = ((M + 2).choose j * (2 * M + 3 - (M + 2)).choose (M + 2 - j) : ℝ) /
      (2 * M + 3).choose (M + 2) := by
  rw [show 2 * M + 3 - (M + 2) = M + 1 by omega,
    show (2 * M + 3).choose (M + 2) = (2 * M + 3).choose (M + 1) by
      rw [Nat.choose_symm_of_eq_add]; ring]
  unfold hypBeta
  split_ifs with h1
  · rw [show M + 2 - j = M + 1 - (j - 1) by omega, Nat.choose_symm (by omega)]
  · rw [show j = 0 by omega]
    simp

theorem hypBeta_of_gt {M j : ℕ} (hj : M + 2 < j) : hypBeta M j = 0 := by
  unfold hypBeta
  split_ifs
  · rw [Nat.choose_eq_zero_of_lt hj]; simp
  · rfl

/-- Two-sided tail of `hypBeta M` on `Fin (M + 3)`. -/
theorem beta_tail {M n t s : ℕ} {g : ℝ} (hn : n = M + 3) (ht : t ≤ M + 2) (hs : s ≤ M + 2)
    (hg : 0 ≤ g) (ht' : (t : ℝ) + g ≤ ((M : ℝ) + 2) ^ 2 / (2 * M + 3))
    (hs' : ((M + 2 - s : ℕ) : ℝ) + g ≤ ((M : ℝ) + 2) * (M + 1) / (2 * M + 3)) :
    ∑ j : Fin n, hypBeta M j * (if (j : ℕ) ≤ t ∨ s ≤ (j : ℕ) then 1 else 0) ≤
      2 * Real.exp (-2 * g ^ 2 / ((M : ℝ) + 2)) := by
  have h := block_tail (N := 2 * M + 3) (K := M + 2) (r := M + 2) (n := n) (t := t) (s := s)
    (fun j => hypBeta M j) (by omega) (by omega) (by omega) (by omega) ht hs hg
    (fun j hj => hypBeta_ov M j hj) (fun j hj => hypBeta_of_gt hj)
    (by push_cast; rw [show ((M : ℝ) + 2) * (M + 2) = ((M : ℝ) + 2) ^ 2 by ring]; exact ht')
    (by rw [show 2 * M + 3 - (M + 2) = M + 1 by omega]; push_cast; exact hs')
  push_cast at h
  exact h

/-- Two-sided tail of `hypW M` on `Fin (M + 1)`. -/
theorem hypW_tail {M n t s : ℕ} {g : ℝ} (hM : 1 ≤ M) (hn : n = M + 1) (ht : t ≤ M) (hs : s ≤ M)
    (hg : 0 ≤ g) (ht' : (t : ℝ) + g ≤ (M : ℝ) / 2) (hs' : ((M - s : ℕ) : ℝ) + g ≤ (M : ℝ) / 2) :
    ∑ j : Fin n, hypW M j * (if (j : ℕ) ≤ t ∨ s ≤ (j : ℕ) then 1 else 0) ≤
      2 * Real.exp (-2 * g ^ 2 / M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have e2 : 2 * M - M = M := by omega
  refine block_tail (N := 2 * M) (K := M) (r := M) (n := n) (t := t) (s := s)
    (fun j => hypW M j) (by omega) hM (by omega) (by omega) ht hs hg
    (fun j _ => by simp only [hypW, e2]) (fun j hj => by
      simp only [hypW, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul, zero_div])
    (by push_cast; rw [show (M : ℝ) * M / (2 * M) = M / 2 by field_simp]; exact ht')
    (by rw [e2]; push_cast; rw [show (M : ℝ) * M / (2 * M) = M / 2 by field_simp]; exact hs')

/-! ### `m' = ⌈(1 − α) m / 2⌉` -/

theorem mPrime_lt {α : ℝ} (hα1 : α < 1) (m : ℕ) : (mPrime α m : ℝ) < (1 - α) * m / 2 + 1 :=
  Nat.ceil_lt_add_one (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith)

theorem one_le_mPrime {α : ℝ} (hα1 : α < 1) {m : ℕ} (hm : 1 ≤ m) : 1 ≤ mPrime α m := by
  unfold mPrime
  rw [Nat.one_le_ceil_iff]
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

theorem mPrime_add_one_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hαm : 8 ≤ α * m) :
    mPrime α m + 1 ≤ m := by
  have h := mPrime_lt hα1 m
  have hm : (8 : ℝ) ≤ m := by nlinarith
  have : (mPrime α m : ℝ) + 1 ≤ m := by nlinarith
  exact_mod_cast this

/-! ### The four block tails -/

section Tails

variable {α : ℝ} {m : ℕ}

/-- The bad event for a block of `A` under `λ`: the pattern count is `≤ 2m'` or `≥ 2m + 2 − 2m'`. -/
def badA (α : ℝ) (m j : ℕ) : Prop := j ≤ 2 * mPrime α m ∨ 2 * m + 2 - 2 * mPrime α m ≤ j

/-- The bad event for a block of `B` under `λ`. -/
def badB (α : ℝ) (m j : ℕ) : Prop := j ≤ mPrime α m ∨ m + 2 - mPrime α m ≤ j

/-- The bad event for `J z` (`z ≠ 1^{k−1}`) under `ν`. -/
def badJA (α : ℝ) (m j : ℕ) : Prop := j ≤ 2 * mPrime α m - 1 ∨ 2 * m - 2 * mPrime α m ≤ j

/-- The bad event for `J' z` under `ν`. -/
def badJB (α : ℝ) (m j : ℕ) : Prop := j ≤ mPrime α m - 1 ∨ m - mPrime α m ≤ j

noncomputable instance (α : ℝ) (m j : ℕ) : Decidable (badA α m j) := by unfold badA; infer_instance
noncomputable instance (α : ℝ) (m j : ℕ) : Decidable (badB α m j) := by unfold badB; infer_instance
noncomputable instance (α : ℝ) (m j : ℕ) : Decidable (badJA α m j) := by
  unfold badJA; infer_instance
noncomputable instance (α : ℝ) (m j : ℕ) : Decidable (badJB α m j) := by
  unfold badJB; infer_instance

theorem gap_exponent {D : ℝ} {α : ℝ} {m : ℕ} (hD : 0 < D) (hDm : D ≤ 3 * m) :
    -2 * (α * m / 4) ^ 2 / D ≤ -(α ^ 2 * m / 24) := by
  have hm : (0 : ℝ) ≤ m := by nlinarith
  have h1 : α ^ 2 * m / 24 ≤ 2 * (α * m / 4) ^ 2 / D := by
    rw [div_le_div_iff₀ (by norm_num) hD]
    have : 0 ≤ α ^ 2 * m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hDm this]
  have h2 : -2 * (α * m / 4) ^ 2 / D = -(2 * (α * m / 4) ^ 2 / D) := by ring
  linarith

variable (hα0 : 0 < α) (hα1 : α < 1) (hαm : 8 ≤ α * m)
include hα0 hα1 hαm

theorem tailA_lam :
    ∑ j : Fin (2 * m + 2), hypBeta (2 * m - 1) j * (if badA α m j then 1 else 0) ≤
      2 * Real.exp (-(α ^ 2 * m / 24)) := by
  have hm8 : (8 : ℝ) ≤ m := by nlinarith
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hp1 := one_le_mPrime hα1 hm1
  have hpm := mPrime_add_one_le hα0 hα1 hαm
  have hlt := mPrime_lt hα1 m
  have hM : ((2 * m - 1 : ℕ) : ℝ) = 2 * m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hs : ((2 * m - 1 + 2 - (2 * m + 2 - 2 * mPrime α m) : ℕ) : ℝ) = 2 * mPrime α m - 1 := by
    rw [show 2 * m - 1 + 2 - (2 * m + 2 - 2 * mPrime α m) = 2 * mPrime α m - 1 by omega,
      Nat.cast_sub (by omega)]; push_cast; ring
  have h := beta_tail (M := 2 * m - 1) (n := 2 * m + 2) (t := 2 * mPrime α m)
    (s := 2 * m + 2 - 2 * mPrime α m) (g := α * m / 4) (by omega) (by omega) (by omega)
    (by positivity) (by
      rw [hM, le_div_iff₀ (by linarith)]; push_cast; nlinarith)
    (by rw [hs, hM, le_div_iff₀ (by linarith)]; nlinarith)
  refine (le_of_eq_of_le (Finset.sum_congr rfl fun j _ => by rfl) h).trans ?_
  gcongr
  exact gap_exponent (by rw [hM]; linarith) (by rw [hM]; linarith)

theorem tailB_lam :
    ∑ j : Fin (m + 2), hypBeta (m - 1) j * (if badB α m j then 1 else 0) ≤
      2 * Real.exp (-(α ^ 2 * m / 24)) := by
  have hm8 : (8 : ℝ) ≤ m := by nlinarith
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hp1 := one_le_mPrime hα1 hm1
  have hpm := mPrime_add_one_le hα0 hα1 hαm
  have hlt := mPrime_lt hα1 m
  have hM : ((m - 1 : ℕ) : ℝ) = m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hs : ((m - 1 + 2 - (m + 2 - mPrime α m) : ℕ) : ℝ) = mPrime α m - 1 := by
    rw [show m - 1 + 2 - (m + 2 - mPrime α m) = mPrime α m - 1 by omega,
      Nat.cast_sub (by omega)]; push_cast; ring
  have h := beta_tail (M := m - 1) (n := m + 2) (t := mPrime α m)
    (s := m + 2 - mPrime α m) (g := α * m / 4) (by omega) (by omega) (by omega)
    (by positivity) (by rw [hM, le_div_iff₀ (by linarith)]; nlinarith)
    (by rw [hs, hM, le_div_iff₀ (by linarith)]; nlinarith)
  refine (le_of_eq_of_le (Finset.sum_congr rfl fun j _ => by rfl) h).trans ?_
  gcongr
  exact gap_exponent (by rw [hM]; linarith) (by rw [hM]; linarith)

theorem tailA_nu :
    ∑ j : Fin (2 * m), hypW (2 * m - 1) j * (if badJA α m j then 1 else 0) ≤
      2 * Real.exp (-(α ^ 2 * m / 24)) := by
  have hm8 : (8 : ℝ) ≤ m := by nlinarith
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hp1 := one_le_mPrime hα1 hm1
  have hpm := mPrime_add_one_le hα0 hα1 hαm
  have hlt := mPrime_lt hα1 m
  have hM : ((2 * m - 1 : ℕ) : ℝ) = 2 * m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ht : ((2 * mPrime α m - 1 : ℕ) : ℝ) = 2 * mPrime α m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hs : ((2 * m - 1 - (2 * m - 2 * mPrime α m) : ℕ) : ℝ) = 2 * mPrime α m - 1 := by
    rw [show 2 * m - 1 - (2 * m - 2 * mPrime α m) = 2 * mPrime α m - 1 by omega, ht]
  have h := hypW_tail (M := 2 * m - 1) (n := 2 * m) (t := 2 * mPrime α m - 1)
    (s := 2 * m - 2 * mPrime α m) (g := α * m / 4) (by omega) (by omega) (by omega) (by omega)
    (by positivity) (by rw [ht, hM]; nlinarith) (by rw [hs, hM]; nlinarith)
  refine (le_of_eq_of_le (Finset.sum_congr rfl fun j _ => by rfl) h).trans ?_
  gcongr
  exact gap_exponent (by rw [hM]; linarith) (by rw [hM]; linarith)

theorem tailB_nu :
    ∑ j : Fin m, hypW (m - 1) j * (if badJB α m j then 1 else 0) ≤
      2 * Real.exp (-(α ^ 2 * m / 24)) := by
  have hm8 : (8 : ℝ) ≤ m := by nlinarith
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hp1 := one_le_mPrime hα1 hm1
  have hpm := mPrime_add_one_le hα0 hα1 hαm
  have hlt := mPrime_lt hα1 m
  have hM : ((m - 1 : ℕ) : ℝ) = m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ht : ((mPrime α m - 1 : ℕ) : ℝ) = mPrime α m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hs : ((m - 1 - (m - mPrime α m) : ℕ) : ℝ) = mPrime α m - 1 := by
    rw [show m - 1 - (m - mPrime α m) = mPrime α m - 1 by omega, ht]
  have h := hypW_tail (M := m - 1) (n := m) (t := mPrime α m - 1)
    (s := m - mPrime α m) (g := α * m / 4) (by omega) (by omega) (by omega) (by omega)
    (by positivity) (by rw [ht, hM]; nlinarith) (by rw [hs, hM]; nlinarith)
  refine (le_of_eq_of_le (Finset.sum_congr rfl fun j _ => by rfl) h).trans ?_
  gcongr
  exact gap_exponent (by rw [hM]; linarith) (by rw [hM]; linarith)

end Tails

/-! ### Marginals of product laws -/

/-- The marginal of a product of distributions at one coordinate. -/
theorem sum_prod_marg {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℕ} (q : ι → Fin R → ℝ)
    (hq : ∀ i, ∑ j, q i j = 1) (i₀ : ι) (g : Fin R → ℝ) :
    ∑ c : ι → Fin R, (∏ i, q i (c i)) * g (c i₀) = ∑ j, q i₀ j * g j := by
  have h : ∀ c : ι → Fin R, (∏ i, q i (c i)) * g (c i₀) =
      ∏ i, (if i = i₀ then q i (c i) * g (c i) else q i (c i)) := by
    intro c
    rw [← Finset.mul_prod_erase univ _ (mem_univ i₀), ← Finset.mul_prod_erase univ _ (mem_univ i₀),
      ite_eq_left rfl]
    rw [Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)]
    ring
  simp only [h]
  rw [← Fintype.prod_sum (fun i j => if i = i₀ then q i j * g j else q i j),
    ← Finset.mul_prod_erase univ _ (mem_univ i₀)]
  simp only [↓reduceIte]
  rw [Finset.prod_congr rfl fun i hi => by
    rw [Finset.sum_congr rfl fun j _ => ite_eq_right (Finset.ne_of_mem_erase hi), hq i],
    Finset.prod_const_one, mul_one]

/-- The marginal of a product of two product laws at a coordinate of the first factor. -/
theorem sum_marg2 {ι : Type*} [Fintype ι] [DecidableEq ι] {R R' : ℕ} (q : ι → Fin R → ℝ)
    (q' : ι → Fin R' → ℝ) (hq : ∀ i, ∑ j, q i j = 1) (hq' : ∀ i, ∑ j, q' i j = 1) (i₀ : ι)
    (g : Fin R → ℝ) :
    ∑ c : ι → Fin R, ∑ c' : ι → Fin R', (∏ i, q i (c i)) * (∏ i, q' i (c' i)) * g (c i₀) =
      ∑ j, q i₀ j * g j := by
  have h : ∀ c : ι → Fin R, ∑ c' : ι → Fin R', (∏ i, q i (c i)) * (∏ i, q' i (c' i)) *
      g (c i₀) = (∏ i, q i (c i)) * g (c i₀) := by
    intro c
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Fintype.prod_sum q',
      Finset.prod_eq_one fun i _ => hq' i, mul_one]
  rw [Finset.sum_congr rfl fun c _ => h c]
  exact sum_prod_marg q hq i₀ g

/-- The marginal of a product of two product laws at a coordinate of the second factor. -/
theorem sum_marg2' {ι : Type*} [Fintype ι] [DecidableEq ι] {R R' : ℕ} (q : ι → Fin R → ℝ)
    (q' : ι → Fin R' → ℝ) (hq : ∀ i, ∑ j, q i j = 1) (hq' : ∀ i, ∑ j, q' i j = 1) (i₀ : ι)
    (g : Fin R' → ℝ) :
    ∑ c : ι → Fin R, ∑ c' : ι → Fin R', (∏ i, q i (c i)) * (∏ i, q' i (c' i)) * g (c' i₀) =
      ∑ j, q' i₀ j * g j := by
  rw [Finset.sum_comm]
  have h : ∀ c' : ι → Fin R', ∑ c : ι → Fin R, (∏ i, q i (c i)) * (∏ i, q' i (c' i)) *
      g (c' i₀) = (∏ i, q' i (c' i)) * g (c' i₀) := by
    intro c'
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Fintype.prod_sum q,
      Finset.prod_eq_one fun i _ => hq i, one_mul]
  rw [Finset.sum_congr rfl fun c' _ => h c']
  exact sum_prod_marg q' hq' i₀ g

/-! ### Lemma 4.10 -/

theorem regVal_ge {s j t : ℕ} (e₀ e₀' : Bool) (h1 : t + 1 ≤ j) (h2 : j + t ≤ s + 1) (x y : Bool) :
    t ≤ regVal s e₀ e₀' j x y := by
  unfold regVal; split_ifs <;> omega

/-- Good blocks give a good histogram pair. -/
theorem good_of_blocks (hk : 1 ≤ k) {α : ℝ} {m : ℕ} (hpm : mPrime α m + 1 ≤ m) (f f' : Bool)
    (c : Col (k - 1) → ℕ) (c' : Col (k - 1) → ℕ)
    (hA : ∀ z, z ≠ allOnes (k - 1) → ¬ badA α m (c z)) (hc1 : c (allOnes (k - 1)) ≤ 1)
    (hB : ∀ z, ¬ badB α m (c' z)) :
    goodReqA k (mPrime α m) ≤ GA k m f f' c ∧ mPrime α m • hcube (k + 1) ≤ GB k m f f' c' := by
  constructor
  · rw [le_iff_colOf hk]
    intro z x y
    simp only [goodReqA, topC_colOf, rowA_colOf, rowB_colOf hk, GA, Gof_colOf hk, gaVal]
    by_cases hz : z = allOnes (k - 1)
    · subst hz
      simp only [↓reduceIte]
      cases x <;> cases y <;> simp [goodValA, hcube', oneVal]
      cases f <;> cases f' <;> simp <;> omega
    · have hb := hA z hz
      unfold badA at hb
      push Not at hb
      have hge := regVal_ge (s := 2 * m) (t := 2 * mPrime α m) (j := c z) (eBit f z) (eBit f' z)
        (by omega) (by omega)
      simp only [hz, ↓reduceIte]
      cases x <;> cases y <;> simp [goodValA, hcube', hz] <;> exact hge _ _
  · rw [le_iff_colOf hk]
    intro z x y
    simp only [GB, Gof_colOf hk, Pi.smul_apply, hcube, smul_eq_mul, mul_one]
    have hb := hB z
    unfold badB at hb
    push Not at hb
    exact regVal_ge (eBit f z) (eBit f' z) (by omega) (by omega) x y

/-- The union bound for one pair of pattern counts `θ = (c, c')`. -/
noncomputable def Ubad (α : ℝ) (m : ℕ)
    (θ : (Col (k - 1) → Fin (2 * m + 2)) × (Col (k - 1) → Fin (m + 2))) : ℝ :=
  ∑ z : Col (k - 1), (if z ≠ allOnes (k - 1) ∧ badA α m (θ.1 z) then 1 else 0) +
    ∑ z : Col (k - 1), (if badB α m (θ.2 z) then 1 else 0)

theorem Ubad_nonneg (α : ℝ) (m : ℕ) (θ) : 0 ≤ Ubad (k := k) α m θ :=
  add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

/-- On a set of bad pairs, the uniform arrangements of a pattern-count pair `θ` with positive
weight have mass at most `Ubad θ`. -/
theorem pLam_mul_sum_le (hk : 1 ≤ k) {α : ℝ} {m : ℕ} (hpm : mPrime α m + 1 ≤ m) (f f' : Bool)
    (S : Finset (LamSpace k m)) (hS : ∀ x ∈ S, ¬ IsGood k m α x) (θ) :
    pLam k m f f' θ * ∑ x ∈ S, aMix k m f f' θ x ≤ pLam k m f f' θ * Ubad α m θ := by
  have hp0 : 0 ≤ pLam k m f f' θ :=
    mul_nonneg (Finset.prod_nonneg fun z _ => (isDist_qLA (k := k) (by omega) f f' z).1 _)
      (Finset.prod_nonneg fun z _ => hypBeta_nonneg _ _)
  have hmass : ∑ x ∈ S, aMix k m f f' θ x ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun x _ _ => aMix_nonneg k m f f' θ x)).trans (sum_aMix_le k m f f' θ)
  by_cases hgood : (∀ z, z ≠ allOnes (k - 1) → ¬ badA α m (θ.1 z)) ∧ ∀ z, ¬ badB α m (θ.2 z)
  · by_cases hc1 : ((θ.1 (allOnes (k - 1)) : Fin (2 * m + 2)) : ℕ) ≤ 1
    · have hg := good_of_blocks hk hpm f f' (fun z => (θ.1 z : ℕ)) (fun z => (θ.2 z : ℕ))
        hgood.1 hc1 hgood.2
      have h0 : ∑ x ∈ S, aMix k m f f' θ x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        by_contra hne
        apply hS x hx
        have h1 : hist x.1 = GA k m f f' fun z => (θ.1 z : ℕ) := by
          by_contra h; exact hne (by unfold aMix; rw [arrW_eq_zero h, zero_mul])
        have h2 : hist x.2 = GB k m f f' fun z => (θ.2 z : ℕ) := by
          by_contra h; exact hne (by unfold aMix; rw [arrW_eq_zero h, mul_zero])
        exact ⟨h1 ▸ hg.1, h2 ▸ hg.2⟩
      rw [h0, mul_zero]
      exact mul_nonneg hp0 (Ubad_nonneg α m θ)
    · have hz : pLam k m f f' θ = 0 := by
        unfold pLam
        refine mul_eq_zero_of_left (Finset.prod_eq_zero (mem_univ (allOnes (k - 1))) ?_) _
        simp only [qLA, ↓reduceIte, qOne]
        split_ifs <;> first | omega | rfl
      rw [hz, zero_mul, zero_mul]
  · have hone : (1 : ℝ) ≤ Ubad α m θ := by
      have hA0 : 0 ≤ ∑ z : Col (k - 1),
          (if z ≠ allOnes (k - 1) ∧ badA α m (θ.1 z) then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have hB0 : 0 ≤ ∑ z : Col (k - 1), (if badB α m (θ.2 z) then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      unfold Ubad
      rw [not_and_or] at hgood
      rcases hgood with h | h
      · push Not at h
        obtain ⟨z, hz, hb⟩ := h
        have : (1 : ℝ) ≤ ∑ z : Col (k - 1),
            (if z ≠ allOnes (k - 1) ∧ badA α m (θ.1 z) then 1 else 0) := by
          refine le_trans ?_ (Finset.single_le_sum (fun z _ => by split_ifs <;> norm_num)
            (mem_univ z))
          rw [ite_eq_left ⟨hz, hb⟩]
        linarith
      · push Not at h
        obtain ⟨z, hb⟩ := h
        have : (1 : ℝ) ≤ ∑ z : Col (k - 1), (if badB α m (θ.2 z) then 1 else 0) := by
          refine le_trans ?_ (Finset.single_le_sum (fun z _ => by split_ifs <;> norm_num)
            (mem_univ z))
          rw [ite_eq_left hb]
        linarith
    exact mul_le_mul_of_nonneg_left (hmass.trans hone) hp0

/-- `λ^{ff'}` puts mass at most `Σ_{z ≠ 1^{k−1}} P[A-block bad] + Σ_z P[B-block bad]` on a set
of bad pairs. -/
theorem lam_ff_bad_le (hk : 1 ≤ k) {α : ℝ} {m : ℕ} (hm : 1 ≤ m) (hpm : mPrime α m + 1 ≤ m)
    (f f' : Bool) (S : Finset (LamSpace k m)) (hS : ∀ x ∈ S, ¬ IsGood k m α x) :
    ∑ x ∈ S, lamA k m f f' x.1 * lamB k m f f' x.2 ≤
      ∑ _z : Col (k - 1),
        ∑ j : Fin (2 * m + 2), hypBeta (2 * m - 1) j * (if badA α m j then 1 else 0) +
      ∑ _z : Col (k - 1), ∑ j : Fin (m + 2), hypBeta (m - 1) j * (if badB α m j then 1 else 0) := by
  have hqA : ∀ z, ∑ j : Fin (2 * m + 2), qLA k m f f' z j = 1 := fun z => sum_fin_qLA m hm f f' z
  have hqB : ∀ _z : Col (k - 1), ∑ j : Fin (m + 2), hypBeta (m - 1) j = 1 := fun _ =>
    sum_fin_hypBeta (m - 1) _ (by omega)
  calc ∑ x ∈ S, lamA k m f f' x.1 * lamB k m f f' x.2
      = ∑ θ, pLam k m f f' θ * ∑ x ∈ S, aMix k m f f' θ x := by
        simp only [lamAB_eq hk hm, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ θ, pLam k m f f' θ * Ubad α m θ :=
        Finset.sum_le_sum fun θ _ => pLam_mul_sum_le hk hpm f f' S hS θ
    _ = ∑ z : Col (k - 1), ∑ j : Fin (2 * m + 2), qLA k m f f' z j *
            (if z ≠ allOnes (k - 1) ∧ badA α m j then 1 else 0) +
          ∑ z : Col (k - 1), ∑ j : Fin (m + 2), hypBeta (m - 1) j *
            (if badB α m j then 1 else 0) := by
        simp only [Ubad, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ)
          (f := fun θ z => pLam k m f f' θ * if badB α m (θ.2 z) then 1 else 0)]
        congr 1
        · refine Finset.sum_congr rfl fun z _ => ?_
          rw [Fintype.sum_prod_type]
          exact sum_marg2 (fun z (j : Fin (2 * m + 2)) => qLA k m f f' z j)
            (fun _ (j : Fin (m + 2)) => hypBeta (m - 1) j) hqA hqB z
            (fun j => if z ≠ allOnes (k - 1) ∧ badA α m j then 1 else 0)
        · refine Finset.sum_congr rfl fun z _ => ?_
          rw [Fintype.sum_prod_type]
          exact sum_marg2' (fun z (j : Fin (2 * m + 2)) => qLA k m f f' z j)
            (fun _ (j : Fin (m + 2)) => hypBeta (m - 1) j) hqA hqB z
            (fun j => if badB α m j then 1 else 0)
    _ ≤ _ := by
        refine add_le_add (Finset.sum_le_sum fun z _ => ?_) le_rfl
        unfold qLA
        by_cases hz : z = allOnes (k - 1)
        · simp only [hz, ne_eq, not_true_eq_false, false_and, ↓reduceIte, mul_zero,
            Finset.sum_const_zero]
          exact Finset.sum_nonneg fun j _ =>
            mul_nonneg (hypBeta_nonneg _ _) (by split_ifs <;> norm_num)
        · simp only [hz, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
          rfl

/-- **[She13] Lemma 4.10** (for `8 ≤ α m`): `λ_{k,m}` puts mass at most
`2^{k+1} e^{−α² m / 24}` on any set of `(k, m, α)`-bad pairs. -/
theorem lemma410 (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hαm : 8 ≤ α * m)
    (S : Finset (LamSpace k m)) (hS : ∀ x ∈ S, ¬ IsGood k m α x) :
    ∑ x ∈ S, lam k m x ≤ 2 ^ (k + 1) * Real.exp (-(α ^ 2 * m / 24)) := by
  have hm8 : (8 : ℝ) ≤ m := by nlinarith
  have hm : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hpm := mPrime_add_one_le hα0 hα1 hαm
  have hff : ∀ f f' : Bool, ∑ x ∈ S, lamA k m f f' x.1 * lamB k m f f' x.2 ≤
      2 ^ (k + 1) * Real.exp (-(α ^ 2 * m / 24)) := by
    intro f f'
    refine (lam_ff_bad_le hk hm hpm f f' S hS).trans ?_
    have hA := tailA_lam hα0 hα1 hαm
    have hB := tailB_lam hα0 hα1 hαm
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
      card_col]
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * 2 * 2 ^ (k - 1) := by
      rw [show k + 1 = (k - 1) + 1 + 1 by omega, pow_succ, pow_succ]; ring
    rw [hpow]
    have hP : (0 : ℝ) ≤ 2 ^ (k - 1) := by positivity
    nlinarith
  calc ∑ x ∈ S, lam k m x
      = ∑ f : Bool, ∑ f' : Bool, (∑ x ∈ S, lamA k m f f' x.1 * lamB k m f f' x.2) / 4 := by
        simp only [lam_eq hk]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f' _ => ?_
        rw [Finset.sum_div]
    _ ≤ ∑ _f : Bool, ∑ _f' : Bool, 2 ^ (k + 1) * Real.exp (-(α ^ 2 * m / 24)) / 4 := by
        gcongr with f _ f' _
        exact hff f f'
    _ = 2 ^ (k + 1) * Real.exp (-(α ^ 2 * m / 24)) := by
        simp only [Fintype.sum_bool]; ring

/-! ### Lemma 4.11 -/

theorem sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (g : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, g a b c = ∑ c, ∑ a, ∑ b, g a b c := by
  calc ∑ a, ∑ b, ∑ c, g a b c = ∑ a, ∑ c, ∑ b, g a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, g a b c := Finset.sum_comm

/-- The `(J, J')` read off Algorithm 4 for which [She13]'s `P(J, J')` is certified good:
`2m' ≤ J z ≤ 2m − 1 − 2m'` for `z ≠ 1^{k−1}` and `m' ≤ J' z ≤ m − 1 − m'`. -/
def GoodJ (k : ℕ) (α : ℝ) (m : ℕ) (J : Col (k - 1) → Fin (2 * m)) (J' : Col (k - 1) → Fin m) :
    Prop :=
  (∀ z, z ≠ allOnes (k - 1) → ¬ badJA α m (J z)) ∧ ∀ z, ¬ badJB α m (J' z)

theorem GoodJ_def (k : ℕ) (α : ℝ) (m : ℕ) (J : Col (k - 1) → Fin (2 * m))
    (J' : Col (k - 1) → Fin m) :
    GoodJ k α m J J' = ((∀ z, z ≠ allOnes (k - 1) → ¬ badJA α m (J z)) ∧
      ∀ z, ¬ badJB α m (J' z)) :=
  rfl

noncomputable instance (k : ℕ) (α : ℝ) (m : ℕ) (J : Col (k - 1) → Fin (2 * m))
    (J' : Col (k - 1) → Fin m) : Decidable (GoodJ k α m J J') := by unfold GoodJ; infer_instance

/-- **[She13] Lemma 4.11 (iii)** (for `8 ≤ α m`): the Algorithm 3 weights of the `(J, J')` that
are not `GoodJ` add up to at most `2^{k+1} e^{−α² m / 24}`. -/
theorem lemma411 (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hαm : 8 ≤ α * m) :
    ∑ J : Col (k - 1) → Fin (2 * m), ∑ J' : Col (k - 1) → Fin m,
        (if GoodJ k α m J J' then 0 else wJ k m J J') ≤
      2 ^ (k + 1) * Real.exp (-(α ^ 2 * m / 24)) := by
  have hm8 : (8 : ℝ) ≤ m := by nlinarith
  have hm : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hqA : ∀ z, ∑ j : Fin (2 * m), wA k m z j = 1 := fun z => sum_fin_wA k m hm z
  have hqB : ∀ _z : Col (k - 1), ∑ j : Fin m, hypW (m - 1) j = 1 := fun _ =>
    sum_fin_hypW (m - 1) m (by omega)
  have hU : ∀ (J : Col (k - 1) → Fin (2 * m)) (J' : Col (k - 1) → Fin m),
      (if GoodJ k α m J J' then 0 else wJ k m J J') ≤
        wJ k m J J' * (∑ z : Col (k - 1),
          (if z ≠ allOnes (k - 1) ∧ badJA α m (J z) then 1 else 0) +
          ∑ z : Col (k - 1), (if badJB α m (J' z) then 1 else 0)) := by
    intro J J'
    have hw := wJ_nonneg k m J J'
    have hA0 : 0 ≤ ∑ z : Col (k - 1),
        (if z ≠ allOnes (k - 1) ∧ badJA α m (J z) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hB0 : 0 ≤ ∑ z : Col (k - 1), (if badJB α m (J' z) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases hg : GoodJ k α m J J'
    · rw [ite_eq_left hg]; exact mul_nonneg hw (add_nonneg hA0 hB0)
    · rw [ite_eq_right hg]
      have hone : (1 : ℝ) ≤ ∑ z : Col (k - 1),
          (if z ≠ allOnes (k - 1) ∧ badJA α m (J z) then 1 else 0) +
          ∑ z : Col (k - 1), (if badJB α m (J' z) then 1 else 0) := by
        unfold GoodJ at hg
        rw [not_and_or] at hg
        rcases hg with h | h
        · push Not at h
          obtain ⟨z, hz, hb⟩ := h
          have : (1 : ℝ) ≤ ∑ z : Col (k - 1),
              (if z ≠ allOnes (k - 1) ∧ badJA α m (J z) then 1 else 0) := by
            refine le_trans ?_ (Finset.single_le_sum (fun z _ => by split_ifs <;> norm_num)
              (mem_univ z))
            rw [ite_eq_left ⟨hz, hb⟩]
          linarith
        · push Not at h
          obtain ⟨z, hb⟩ := h
          have : (1 : ℝ) ≤ ∑ z : Col (k - 1), (if badJB α m (J' z) then 1 else 0) := by
            refine le_trans ?_ (Finset.single_le_sum (fun z _ => by split_ifs <;> norm_num)
              (mem_univ z))
            rw [ite_eq_left hb]
          linarith
      nlinarith
  calc ∑ J : Col (k - 1) → Fin (2 * m), ∑ J' : Col (k - 1) → Fin m,
        (if GoodJ k α m J J' then 0 else wJ k m J J')
      ≤ ∑ J : Col (k - 1) → Fin (2 * m), ∑ J' : Col (k - 1) → Fin m,
          wJ k m J J' * (∑ z : Col (k - 1),
            (if z ≠ allOnes (k - 1) ∧ badJA α m (J z) then 1 else 0) +
            ∑ z : Col (k - 1), (if badJB α m (J' z) then 1 else 0)) :=
        Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun J' _ => hU J J'
    _ = ∑ z : Col (k - 1), ∑ j : Fin (2 * m), wA k m z j *
            (if z ≠ allOnes (k - 1) ∧ badJA α m j then 1 else 0) +
          ∑ z : Col (k - 1), ∑ j : Fin m, hypW (m - 1) j * (if badJB α m j then 1 else 0) := by
        simp only [wJ, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        · rw [sum_comm3]
          refine Finset.sum_congr rfl fun z _ => ?_
          exact sum_marg2 (fun z (j : Fin (2 * m)) => wA k m z j)
            (fun _ (j : Fin m) => hypW (m - 1) j) hqA hqB z
            (fun j => if z ≠ allOnes (k - 1) ∧ badJA α m j then 1 else 0)
        · rw [sum_comm3]
          refine Finset.sum_congr rfl fun z _ => ?_
          exact sum_marg2' (fun z (j : Fin (2 * m)) => wA k m z j)
            (fun _ (j : Fin m) => hypW (m - 1) j) hqA hqB z
            (fun j => if badJB α m j then 1 else 0)
    _ ≤ ∑ _z : Col (k - 1), 2 * Real.exp (-(α ^ 2 * m / 24)) +
          ∑ _z : Col (k - 1), 2 * Real.exp (-(α ^ 2 * m / 24)) := by
        refine add_le_add (Finset.sum_le_sum fun z _ => ?_)
          (Finset.sum_le_sum fun z _ => tailB_nu hα0 hα1 hαm)
        unfold wA
        by_cases hz : z = allOnes (k - 1)
        · simp only [hz, ne_eq, not_true_eq_false, false_and, ↓reduceIte, mul_zero,
            Finset.sum_const_zero]
          positivity
        · simp only [hz, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
          exact tailA_nu hα0 hα1 hαm
    _ = 2 ^ (k + 1) * Real.exp (-(α ^ 2 * m / 24)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_col]
        rw [show k + 1 = (k - 1) + 1 + 1 by omega, pow_succ, pow_succ]
        ring

end St

end CommunicationComplexity.NOF.DisjRand
