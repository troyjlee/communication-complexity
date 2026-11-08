import CommunicationComplexity.Probability.SubsetEntropy

/-!
# Sampling for the Projection Lemma: Claims 9 and 10

This file holds the probabilistic part of the Projection Lemma (Lemma 7 of Göös, Pitassi and
Watson, *Deterministic Communication vs. Partition Number*), following `PARTITION_PLAN.md` §2.4.
All probabilities are counts. A sample is a function `j : Fin s → Fin m` (sampling **with
replacement**), and `V_j = {w : Fin m → Bool | ∀ t, w (j t) = b}` is the set of gadget columns
that equal `b` on the sampled indices.

## Claim 10

For `W ⊆ {0,1}^m` let `W^a = {w ∈ W | w a = b}` (`fixAt`) and
`Bad(W) = {a | 4 |W^a| < |W|}` (`badSet`).

* `card_badSet_le_real`: `|Bad(W)| ≤ 6 (m − log₂ |W|)` for nonempty `W`. This is
  `entropyGap_mul_card_rare_le` (`Probability/SubsetEntropy.lean`) for the family of sets
  `{a | w a = b}`, `w ∈ W`, together with `entropyGap ≥ 1/6` (`one_sixth_le_entropyGap`), i.e.
  `h(1/4) = 2 − (3/4) log₂ 3 ≤ 5/6`, i.e. `2^14 ≤ 3^9`.
* `card_badSet_le`: the same in natural numbers: if `2^m ≤ 2^K |W|` (deficiency at most `K`),
  then `|Bad(W)| ≤ 6K`.

## Claim 9

`hitSet b r W` is the set of samples `j : Fin r → Fin m` with `V_j ∩ W ≠ ∅`.

* `card_hitSet_succ`: `|hitSet (r+1) W| = ∑_a |hitSet r W^a|`, from
  `Fin (r + 1) → Fin m ≃ Fin m × (Fin r → Fin m)` (`Fin.consEquiv`) and
  `V_{cons a j'} ∩ W = V_{j'} ∩ W^a`.
* `pow_succ_le_hitSet`: if `W` is nonempty and `2^m ≤ 2^K |W|`, then
  `m^(r+1) ≤ m |hitSet r W| + 6 r (K + 2r) m^r`, i.e.
  `Pr[V_j ∩ W ≠ ∅] ≥ 1 − 6r(K + 2r)/m`. Induction on `r`, generalizing `W` and `K`: a first
  sample `a ∉ Bad(W)` leaves `W^a` with `4 |W^a| ≥ |W|`, deficiency at most `K + 2`.
* `three_mul_pow_le_four_mul_card_hitSet`: if moreover `24 s (K + 2s) ≤ m`, then
  `Pr[V_j ∩ W ≠ ∅] ≥ 3/4`. For `m = N^20`, `s = N^7`, `K = N^11` this needs `N ≥ 5`
  (`twentyfour_mul_le`).

## Missing a large set

* `card_filter_forall_notMem`: `#{j | ∀ t, j t ∉ L} = |Lᶜ|^s`.
* `two_mul_pred_pow_le`: `2 (k − 1)^k ≤ k^k` for `k ≥ 1`, i.e. `(1 − 1/k)^k ≤ e^{−1} ≤ 1/2`
  (`Real.one_sub_div_pow_le_exp_neg`, `Real.add_one_le_exp`).
* `two_pow_mul_card_miss_le`: for `m = N^20`, `s = N^7` and `|L| ≥ N^17`,
  `2^{N^4} · #{j | image j ∩ L = ∅} ≤ m^s`. This is `(1 − N^{−3})^{N^7} ≤ e^{−N^4} ≤ 2^{−N^4}`
  in natural numbers.
* `two_pow_mul_card_fail_le`: the union bound over a family of right nodes `r ∈ R` with
  `|L_r| ≥ N^17`: `2^{N^4} · #{j | ∃ r ∈ R, image j ∩ L_r = ∅} ≤ |R| m^s`.

## Constants

* `eight_mul_two_pow_mul_lt`: `8 · 2^{N²} · (N^20)^N < 2^{N^4}` for `N ≥ 5`, from `N < 2^N` and
  `21 N² + 3 < N^4`. This is the plan's `N^{20N} e^{−N^4} < 2^{−N² − 3}`, with `2^{−N^4}` in
  place of `e^{−N^4}`.
* `eight_mul_two_pow_le`: `8 · 2^{N²} ≤ 2^{N^11}` for `N ≥ 2`.
-/

namespace CommunicationComplexity.Partition.Proj

open Real Finset

/-! ### Claim 10 -/

section Claim10

variable {m : ℕ}

/-- `W^a = {w ∈ W | w a = b}`. -/
def fixAt (b : Bool) (W : Finset (Fin m → Bool)) (a : Fin m) : Finset (Fin m → Bool) :=
  W.filter fun w => w a = b

/-- `Bad(W) = {a | 4 |W^a| < |W|}`: the indices `a` for which fewer than a quarter of the members
of `W` have the value `b` at `a`. -/
def badSet (b : Bool) (W : Finset (Fin m → Bool)) : Finset (Fin m) :=
  univ.filter fun a => 4 * (fixAt b W a).card < W.card

/-- `h(1/4) = 2 − (3/4) log₂ 3 ≤ 5/6`, since `2^14 ≤ 3^9`. -/
theorem binEntropyBits_quarter_le : binEntropyBits (1 / 4) ≤ 5 / 6 := by
  have h2 : (0 : ℝ) < log 2 := log_pos (by norm_num)
  have hlog : 14 * log 2 ≤ 9 * log 3 := by
    have h := Real.log_le_log (by positivity) (show (2 : ℝ) ^ 14 ≤ 3 ^ 9 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have h4 : log ((1 / 4 : ℝ)⁻¹) = 2 * log 2 := by
    rw [show ((1 / 4 : ℝ)⁻¹) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have h43 : log ((1 - 1 / 4 : ℝ)⁻¹) = 2 * log 2 - log 3 := by
    rw [show ((1 - 1 / 4 : ℝ)⁻¹) = 2 ^ 2 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [binEntropyBits, binEntropy, h4, h43, div_le_iff₀ h2]
  linarith

/-- The entropy gap `1 − h(1/4)` is at least `1/6`. -/
theorem one_sixth_le_entropyGap : 1 / 6 ≤ entropyGap := by
  unfold entropyGap
  linarith [binEntropyBits_quarter_le]

/-- **Claim 10.** For nonempty `W ⊆ {0,1}^m`, `|Bad(W)| ≤ 6 (m − log₂ |W|)`. -/
theorem card_badSet_le_real (b : Bool) {W : Finset (Fin m → Bool)} (hW : W.Nonempty) :
    ((badSet b W).card : ℝ) ≤ 6 * (m - logb 2 W.card) := by
  let φ : (Fin m → Bool) → Finset (Fin m) := fun w => univ.filter fun a => w a = b
  have hmem : ∀ w a, a ∈ φ w ↔ w a = b := fun w a => by simp [φ]
  have hφ : Function.Injective φ := by
    intro w w' h
    funext a
    have h' : w a = b ↔ w' a = b := by rw [← hmem, ← hmem, h]
    cases hwa : w a <;> cases hw'a : w' a <;> cases b <;> simp_all
  have hF : (W.image φ).card = W.card := card_image_of_injective _ hφ
  have hcont : ∀ a, (containing (W.image φ) a).card = (fixAt b W a).card := by
    intro a
    rw [containing, filter_image, card_image_of_injective _ hφ, fixAt]
    congr 1
    exact filter_congr fun w _ => hmem w a
  have hrare : rare univ (W.image φ) = badSet b W := by
    ext a
    simp only [rare, badSet, mem_filter, hcont, hF]
  have h := entropyGap_mul_card_rare_le (univ : Finset (Fin m)) (W.image φ)
    (fun _ _ => subset_univ _) (hW.image _)
  rw [hrare, hF, card_univ, Fintype.card_fin] at h
  have hg := one_sixth_le_entropyGap
  have hc : (0 : ℝ) ≤ (badSet b W).card := by positivity
  nlinarith

/-- **Claim 10**, in natural numbers: if `W` is nonempty with deficiency at most `K`
(`2^m ≤ 2^K |W|`), then `|Bad(W)| ≤ 6K`. -/
theorem card_badSet_le (b : Bool) {W : Finset (Fin m → Bool)} (hW : W.Nonempty) {K : ℕ}
    (hK : 2 ^ m ≤ 2 ^ K * W.card) : (badSet b W).card ≤ 6 * K := by
  have h := card_badSet_le_real b hW
  have hpos : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hlog : (m : ℝ) ≤ K + logb 2 W.card := by
    have hK' : ((2 : ℝ) ^ m) ≤ 2 ^ K * W.card := by exact_mod_cast hK
    have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) hK'
    rw [Real.logb_mul (by positivity) hpos.ne', Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two] at this
    simpa using this
  have : ((badSet b W).card : ℝ) ≤ 6 * K := by linarith
  exact_mod_cast this

end Claim10

/-! ### Claim 9 -/

section Claim9

variable {m : ℕ}

/-- The samples `j : Fin r → Fin m` with `V_j ∩ W ≠ ∅`, where
`V_j = {w | ∀ t, w (j t) = b}`. -/
def hitSet (b : Bool) (r : ℕ) (W : Finset (Fin m → Bool)) : Finset (Fin r → Fin m) :=
  univ.filter fun j => ∃ w ∈ W, ∀ t, w (j t) = b

/-- Conditioning on the first sample: `|hitSet (r + 1) W| = ∑_a |hitSet r W^a|`, since
`V_{cons a j'} ∩ W = V_{j'} ∩ W^a`. -/
theorem card_hitSet_succ (b : Bool) (r : ℕ) (W : Finset (Fin m → Bool)) :
    (hitSet b (r + 1) W).card = ∑ a : Fin m, (hitSet b r (fixAt b W a)).card := by
  rw [hitSet, card_filter, ← (Fin.consEquiv fun _ => Fin m).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [hitSet, card_filter]
  refine sum_congr rfl fun j _ => ?_
  have hiff : (∃ w ∈ W, ∀ t, w ((Fin.consEquiv fun _ => Fin m) (a, j) t) = b) ↔
      ∃ w ∈ fixAt b W a, ∀ t, w (j t) = b := by
    simp [Fin.consEquiv, fixAt, Fin.forall_fin_succ, and_assoc]
  simp only [hiff]

/-- **Claim 9.** If `W` is nonempty with deficiency at most `K` (`2^m ≤ 2^K |W|`), then
`m^(r+1) ≤ m |hitSet r W| + 6 r (K + 2r) m^r`, i.e. a uniform sample `j : Fin r → Fin m` has
`V_j ∩ W ≠ ∅` with probability at least `1 − 6r(K + 2r)/m`. -/
theorem pow_succ_le_hitSet (b : Bool) (r : ℕ) : ∀ (W : Finset (Fin m → Bool)) (K : ℕ),
    W.Nonempty → 2 ^ m ≤ 2 ^ K * W.card →
      m ^ (r + 1) ≤ m * (hitSet b r W).card + 6 * r * (K + 2 * r) * m ^ r := by
  induction r with
  | zero =>
    intro W K hW _
    have : hitSet b 0 W = univ := by
      ext j
      simp only [hitSet, mem_filter, mem_univ, true_and, IsEmpty.forall_iff, and_true,
        iff_true]
      exact hW
    simp [this]
  | succ r ih =>
    intro W K hW hK
    have hBad : (badSet b W).card ≤ 6 * K := card_badSet_le b hW hK
    have hgood : ∀ a ∈ (badSet b W)ᶜ, m ^ (r + 1) ≤
        m * (hitSet b r (fixAt b W a)).card + 6 * r * (K + 2 + 2 * r) * m ^ r := by
      intro a ha
      have ha' : W.card ≤ 4 * (fixAt b W a).card := by
        simpa [badSet] using ha
      apply ih
      · apply card_pos.1
        have := hW.card_pos
        omega
      · calc 2 ^ m ≤ 2 ^ K * W.card := hK
          _ ≤ 2 ^ K * (4 * (fixAt b W a).card) := Nat.mul_le_mul_left _ ha'
          _ = 2 ^ (K + 2) * (fixAt b W a).card := by ring
    have h1 := sum_le_sum hgood
    rw [sum_add_distrib, sum_const, sum_const, ← mul_sum, smul_eq_mul, smul_eq_mul] at h1
    have h2 : ∑ a ∈ (badSet b W)ᶜ, (hitSet b r (fixAt b W a)).card ≤
        (hitSet b (r + 1) W).card := by
      rw [card_hitSet_succ]
      exact sum_le_sum_of_subset (subset_univ _)
    have h3 : (badSet b W).card + (badSet b W)ᶜ.card = m := by
      rw [card_add_card_compl, Fintype.card_fin]
    set c := (badSet b W)ᶜ.card
    set C := 6 * r * (K + 2 + 2 * r)
    set h := (hitSet b (r + 1) W).card
    set S := ∑ a ∈ (badSet b W)ᶜ, (hitSet b r (fixAt b W a)).card
    have hc : c ≤ m := by omega
    have hC : 6 * K + C ≤ 6 * (r + 1) * (K + 2 * (r + 1)) := by
      simp only [C]
      nlinarith
    calc m ^ (r + 1 + 1) = (badSet b W).card * m ^ (r + 1) + c * m ^ (r + 1) := by
          rw [← add_mul, h3]; ring
      _ ≤ 6 * K * m ^ (r + 1) + (m * S + c * (C * m ^ r)) := by
          gcongr
      _ ≤ 6 * K * m ^ (r + 1) + (m * h + m * (C * m ^ r)) := by
          gcongr
      _ = m * h + (6 * K + C) * m ^ (r + 1) := by ring
      _ ≤ m * h + 6 * (r + 1) * (K + 2 * (r + 1)) * m ^ (r + 1) := by
          gcongr

/-- **Claim 9 at the sample size.** If `W` has deficiency at most `K` and `24 s (K + 2s) ≤ m`,
then at least three quarters of the samples `j : Fin s → Fin m` have `V_j ∩ W ≠ ∅`. -/
theorem three_mul_pow_le_four_mul_card_hitSet (b : Bool) {s K : ℕ} (hm : 0 < m)
    (hsK : 24 * s * (K + 2 * s) ≤ m) (W : Finset (Fin m → Bool))
    (hK : 2 ^ m ≤ 2 ^ K * W.card) : 3 * m ^ s ≤ 4 * (hitSet b s W).card := by
  have hW : W.Nonempty := by
    apply card_pos.1
    rcases Nat.eq_zero_or_pos W.card with h0 | h0
    · rw [h0, mul_zero] at hK
      have := Nat.two_pow_pos m
      omega
    · exact h0
  have h := pow_succ_le_hitSet b s W K hW hK
  refine Nat.le_of_mul_le_mul_left ?_ hm
  have h4 : 4 * (6 * s * (K + 2 * s)) * m ^ s ≤ m * m ^ s :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have h' : m * m ^ s ≤ m * (hitSet b s W).card + 6 * s * (K + 2 * s) * m ^ s := by
    rw [pow_succ, mul_comm] at h
    exact h
  linarith

/-- `24 N^7 (N^11 + 2 N^7) ≤ N^20` for `N ≥ 5`. -/
theorem twentyfour_mul_le {N : ℕ} (hN : 5 ≤ N) :
    24 * N ^ 7 * (N ^ 11 + 2 * N ^ 7) ≤ N ^ 20 := by
  have h4 : 625 ≤ N ^ 4 := by
    calc 625 = 5 ^ 4 := by norm_num
      _ ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
  have h2 : 25 ≤ N ^ 2 := by
    calc 25 = 5 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  have h6 : 24 * N ^ 4 + 48 ≤ N ^ 6 := by
    have : N ^ 6 = N ^ 2 * N ^ 4 := by ring
    rw [this]
    nlinarith
  calc 24 * N ^ 7 * (N ^ 11 + 2 * N ^ 7) = N ^ 14 * (24 * N ^ 4 + 48) := by ring
    _ ≤ N ^ 14 * N ^ 6 := Nat.mul_le_mul_left _ h6
    _ = N ^ 20 := by ring

end Claim9

/-! ### Missing a large set -/

section Miss

variable {m : ℕ}

/-- The samples that miss `L` are the functions into `Lᶜ`: `#{j | ∀ t, j t ∉ L} = |Lᶜ|^s`. -/
theorem card_filter_forall_notMem (L : Finset (Fin m)) (s : ℕ) :
    (univ.filter fun j : Fin s → Fin m => ∀ t, j t ∉ L).card = Lᶜ.card ^ s := by
  have : (univ.filter fun j : Fin s → Fin m => ∀ t, j t ∉ L) =
      Fintype.piFinset fun _ => Lᶜ := by
    ext j
    simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

/-- `2 (k − 1)^k ≤ k^k` for `k ≥ 1`: `(1 − 1/k)^k ≤ e^{−1} ≤ 1/2`. -/
theorem two_mul_pred_pow_le {k : ℕ} (hk : 1 ≤ k) : 2 * (k - 1) ^ k ≤ k ^ k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hexp : (1 - 1 / (k : ℝ)) ^ k ≤ 1 / 2 := by
    refine (Real.one_sub_div_pow_le_exp_neg hk').trans ?_
    have h := Real.add_one_le_exp 1
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hcast : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have key : (2 : ℝ) * ((k : ℝ) - 1) ^ k ≤ (k : ℝ) ^ k := by
    have : (k : ℝ) - 1 = k * (1 - 1 / k) := by field_simp
    rw [this, mul_pow]
    have hkk : (0 : ℝ) < (k : ℝ) ^ k := by positivity
    nlinarith
  have : ((2 * (k - 1) ^ k : ℕ) : ℝ) ≤ ((k ^ k : ℕ) : ℝ) := by
    push_cast
    rw [hcast]
    exact key
  exact_mod_cast this

/-- `2^{N^4} c^{N^7} ≤ (N^20)^{N^7}` whenever `c + N^17 ≤ N^20`: a sample of `N^7` indices from
`[N^20]` misses a fixed set of `N^17` indices with probability at most
`(1 − N^{−3})^{N^7} ≤ 2^{−N^4}`. -/
theorem two_pow_mul_pow_le {N c : ℕ} (hN : 1 ≤ N) (hc : c + N ^ 17 ≤ N ^ 20) :
    2 ^ N ^ 4 * c ^ N ^ 7 ≤ (N ^ 20) ^ N ^ 7 := by
  have hk : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN
  have hc' : c ≤ N ^ 17 * (N ^ 3 - 1) := by
    rw [Nat.mul_sub_one, ← pow_add]
    norm_num
    omega
  have hkey := two_mul_pred_pow_le hk
  calc 2 ^ N ^ 4 * c ^ N ^ 7 ≤ 2 ^ N ^ 4 * (N ^ 17 * (N ^ 3 - 1)) ^ N ^ 7 := by gcongr
    _ = (N ^ 17) ^ N ^ 7 * (2 * (N ^ 3 - 1) ^ N ^ 3) ^ N ^ 4 := by
        rw [mul_pow, mul_pow, ← pow_mul (N ^ 3 - 1), show N ^ 3 * N ^ 4 = N ^ 7 by ring]
        ring
    _ ≤ (N ^ 17) ^ N ^ 7 * ((N ^ 3) ^ N ^ 3) ^ N ^ 4 := by gcongr
    _ = (N ^ 20) ^ N ^ 7 := by
        rw [← pow_mul (N ^ 3) (N ^ 3) (N ^ 4), show N ^ 3 * N ^ 4 = N ^ 7 by ring, ← mul_pow,
          ← pow_add]

/-- A sample of `N^7` indices from `[N^20]` misses a set of at least `N^17` indices with
probability at most `2^{−N^4}`. -/
theorem two_pow_mul_card_miss_le {N : ℕ} (hN : 1 ≤ N) (L : Finset (Fin (N ^ 20)))
    (hL : N ^ 17 ≤ L.card) :
    2 ^ N ^ 4 * (univ.filter fun j : Fin (N ^ 7) → Fin (N ^ 20) => ∀ t, j t ∉ L).card ≤
      (N ^ 20) ^ N ^ 7 := by
  rw [card_filter_forall_notMem]
  apply two_pow_mul_pow_le hN
  have := card_add_card_compl L
  rw [Fintype.card_fin] at this
  omega

/-- **The union bound for property (0).** If every right node `r ∈ R` has at least `N^17`
neighbours `L r`, then at most `|R| (N^20)^{N^7} / 2^{N^4}` samples miss the neighbours of some
right node. -/
theorem two_pow_mul_card_fail_le {ρ : Type*} {N : ℕ} (hN : 1 ≤ N) (R : Finset ρ)
    (L : ρ → Finset (Fin (N ^ 20))) (hL : ∀ r ∈ R, N ^ 17 ≤ (L r).card) :
    2 ^ N ^ 4 * (univ.filter fun j : Fin (N ^ 7) → Fin (N ^ 20) =>
      ∃ r ∈ R, ∀ t, j t ∉ L r).card ≤ R.card * (N ^ 20) ^ N ^ 7 := by
  have hsub : (univ.filter fun j : Fin (N ^ 7) → Fin (N ^ 20) => ∃ r ∈ R, ∀ t, j t ∉ L r) ⊆
      R.biUnion fun r => univ.filter fun j : Fin (N ^ 7) → Fin (N ^ 20) => ∀ t, j t ∉ L r := by
    intro j hj
    obtain ⟨r, hr, hjr⟩ := (mem_filter.1 hj).2
    exact mem_biUnion.2 ⟨r, hr, mem_filter.2 ⟨mem_univ _, hjr⟩⟩
  calc 2 ^ N ^ 4 * (univ.filter fun j : Fin (N ^ 7) → Fin (N ^ 20) =>
        ∃ r ∈ R, ∀ t, j t ∉ L r).card
      ≤ 2 ^ N ^ 4 * ∑ r ∈ R,
          (univ.filter fun j : Fin (N ^ 7) → Fin (N ^ 20) => ∀ t, j t ∉ L r).card :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ r ∈ R, 2 ^ N ^ 4 *
          (univ.filter fun j : Fin (N ^ 7) → Fin (N ^ 20) => ∀ t, j t ∉ L r).card := mul_sum ..
    _ ≤ ∑ _r ∈ R, (N ^ 20) ^ N ^ 7 :=
        sum_le_sum fun r hr => two_pow_mul_card_miss_le hN (L r) (hL r hr)
    _ = R.card * (N ^ 20) ^ N ^ 7 := by rw [sum_const, smul_eq_mul]

end Miss

/-! ### Constants -/

/-- `8 · 2^{N²} · (N^20)^N < 2^{N^4}` for `N ≥ 5`: there are at most `(N^20)^N` right nodes, each
missed with probability at most `2^{−N^4}`, and this beats the `2^{−N²}/8` fraction of good
samples for property (3). -/
theorem eight_mul_two_pow_mul_lt {N : ℕ} (hN : 5 ≤ N) :
    8 * 2 ^ N ^ 2 * (N ^ 20) ^ N < 2 ^ N ^ 4 := by
  have h1 : (N ^ 20) ^ N ≤ 2 ^ (20 * N ^ 2) := by
    calc (N ^ 20) ^ N ≤ ((2 ^ N) ^ 20) ^ N := by
          gcongr
          exact Nat.lt_two_pow_self.le
      _ = 2 ^ (20 * N ^ 2) := by rw [← pow_mul, ← pow_mul]; ring_nf
  have h2 : 25 ≤ N ^ 2 := by
    calc 25 = 5 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  have h3 : 3 + N ^ 2 + 20 * N ^ 2 < N ^ 4 := by
    have : N ^ 4 = N ^ 2 * N ^ 2 := by ring
    rw [this]
    nlinarith
  calc 8 * 2 ^ N ^ 2 * (N ^ 20) ^ N ≤ 2 ^ 3 * 2 ^ N ^ 2 * 2 ^ (20 * N ^ 2) := by
        gcongr
        norm_num
    _ = 2 ^ (3 + N ^ 2 + 20 * N ^ 2) := by rw [← pow_add, ← pow_add]
    _ < 2 ^ N ^ 4 := Nat.pow_lt_pow_right (by norm_num) h3

/-- `8 · 2^{N²} ≤ 2^{N^11}` for `N ≥ 2`: the light right nodes (deficiency above `N^11`) carry at
most an eighth of `B_I`. -/
theorem eight_mul_two_pow_le {N : ℕ} (hN : 2 ≤ N) : 8 * 2 ^ N ^ 2 ≤ 2 ^ N ^ 11 := by
  have h : 3 + N ^ 2 ≤ N ^ 11 := by
    have h9 : 4 ≤ N ^ 9 :=
      calc 4 ≤ 2 ^ 9 := by norm_num
        _ ≤ N ^ 9 := Nat.pow_le_pow_left hN 9
    have h2 : 4 ≤ N ^ 2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
    have : N ^ 11 = N ^ 2 * N ^ 9 := by ring
    rw [this]
    nlinarith
  calc 8 * 2 ^ N ^ 2 = 2 ^ (3 + N ^ 2) := by rw [pow_add]; norm_num
    _ ≤ 2 ^ N ^ 11 := Nat.pow_le_pow_right (by norm_num) h

end CommunicationComplexity.Partition.Proj
