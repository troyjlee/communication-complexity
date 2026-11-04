import CommunicationComplexity.Probability.Subadditivity
import CommunicationComplexity.Probability.Uniform
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central

/-!
# Dense families of subsets have few rare coordinates

Let `F` be a nonempty family of subsets of a finite set `U`. For `i ∈ U` let
`r_i = |{x ∈ F | i ∈ x}| / |F|` be the probability that a uniformly chosen member of `F` contains
`i`. Write `h(t) = binEntropy t / log 2` for the binary entropy in bits and `g = 1 - h(1/4) > 0`
(`entropyGap`). A coordinate is *rare* if fewer than a quarter of the members contain it
(`rare U F`, the coordinates with `4 |{x ∈ F | i ∈ x}| < |F|`, i.e. `r_i < 1/4`).

* `logb_card_le_sum_binEntropyBits`: `log₂ |F| ≤ ∑_{i ∈ U} h(r_i)`. A uniformly chosen member of
  `F` is encoded injectively by its membership bits on `U`; the uniform-entropy and
  subadditivity theorems of the library give the bound.
* `entropyGap_mul_card_rare_le`: `g · |J| ≤ |U| - log₂ |F|` for the rare set `J`, since
  `h(r_i) ≤ h(1/4)` for rare `i` and `h ≤ 1` always.
* `two_mul_sub_logb_le_logb_choose`: `2k - log₂ (2k + 1) ≤ log₂ C(2k, k)`, from
  `4^k ≤ (2k + 1) C(2k, k)`.
* `entropyGap_mul_card_rare_le_density`: inequality (4) of the plan. If `|U| = 2k` and
  `p = |F| / C(2k, k)`, then `g · |J| ≤ log₂ (2k + 1) - log₂ p`.
* `four_mul_card_rare_le`: with `κ = g / 8` (`denseExponent`), if `|U| = 2k`,
  `|F| ≥ 2^(-κk) C(2k, k)` and `log₂ (2k + 1) ≤ κk`, then `4 |J| ≤ k`: at most an eighth of
  the `2k` coordinates are rare.
* `exists_logb_two_mul_add_one_le`: for every `κ > 0` there is `k₀ ≥ 1` with
  `log₂ (2k + 1) ≤ κk` for all `k ≥ k₀`, from `log y ≤ 2 √y`.

The members of `F` need not have `k` elements for these bounds; in the application they do.
Every logarithm is of a positive quantity: `F` is nonempty, or its density is positive.
-/

namespace CommunicationComplexity

open Real

/-- Binary entropy in bits: `h(t) = -t log₂ t - (1 - t) log₂ (1 - t)`. -/
noncomputable def binEntropyBits (t : ℝ) : ℝ := binEntropy t / log 2

private theorem log_two_pos' : 0 < log 2 := log_pos (by norm_num)

theorem binEntropyBits_le_one (t : ℝ) : binEntropyBits t ≤ 1 := by
  rw [binEntropyBits, div_le_one log_two_pos']
  exact binEntropy_le_log_two

theorem binEntropyBits_le_quarter {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1 / 4) :
    binEntropyBits t ≤ binEntropyBits (1 / 4) := by
  unfold binEntropyBits
  refine div_le_div_of_nonneg_right ?_ log_two_pos'.le
  refine (binEntropy_strictMonoOn ⟨h0, by linarith⟩ ⟨by norm_num, by norm_num⟩ ht).le

/-- The entropy gap `g = 1 - h(1/4)`. -/
noncomputable def entropyGap : ℝ := 1 - binEntropyBits (1 / 4)

theorem entropyGap_pos : 0 < entropyGap := by
  have : binEntropy (1 / 4) < log 2 := binEntropy_lt_log_two.2 (by norm_num)
  have : binEntropyBits (1 / 4) < 1 := by
    rw [binEntropyBits, div_lt_one log_two_pos']
    exact this
  unfold entropyGap
  linarith

namespace FinDist

/-- A distribution on `Bool` has entropy `h(P(true))`. -/
theorem entropy_bool (μ : FinDist Bool) : μ.entropy = binEntropyBits (μ.prob true) := by
  have hsum : μ.prob false = 1 - μ.prob true := by
    have := μ.sum_eq_one
    rw [Fintype.sum_bool] at this
    linarith
  rw [entropy, shannon, Fintype.sum_bool, binEntropyBits,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, hsum, add_div]

end FinDist

variable {α : Type*} [DecidableEq α]

/-- The members of `F` containing `i`. -/
def containing (F : Finset (Finset α)) (i : α) : Finset (Finset α) := F.filter (i ∈ ·)

/-- **Entropy of a set family.** If the members of the nonempty family `F` lie in `U`, then
`log₂ |F| ≤ ∑_{i ∈ U} h(r_i)`, where `r_i = |{x ∈ F | i ∈ x}| / |F|`. -/
theorem logb_card_le_sum_binEntropyBits (U : Finset α) (F : Finset (Finset α))
    (hFU : ∀ x ∈ F, x ⊆ U) (hne : F.Nonempty) :
    logb 2 F.card ≤ ∑ i ∈ U, binEntropyBits ((containing F i).card / F.card) := by
  have : Nonempty F := hne.coe_sort
  let X : F → U → Bool := fun ω i => decide (i.1 ∈ ω.1)
  have hX : Function.Injective X := by
    intro ω ω' h
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ U
    · have := congrFun h ⟨a, ha⟩
      simpa [X] using this
    · exact iff_of_false (fun h' => ha (hFU _ ω.2 h')) (fun h' => ha (hFU _ ω'.2 h'))
  have hent := FinDist.entropy_law_unif_of_injective hX
  rw [Fintype.card_coe] at hent
  rw [← hent]
  refine (FinDist.entropy_law_pi_le _ X).trans_eq ?_
  rw [← Finset.sum_coe_sort U]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FinDist.entropy_bool, FinDist.law_prob]
  congr 1
  simp only [FinDist.unif_prob, Fintype.card_coe, X, decide_eq_true_eq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  congr 1
  have : (Finset.univ.filter fun ω : F => i.1 ∈ ω.1).card = (containing F i).card := by
    rw [containing, ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext x
    simp [and_comm]
  exact_mod_cast this

/-- The coordinates of `U` contained in fewer than a quarter of the members of `F`. -/
def rare (U : Finset α) (F : Finset (Finset α)) : Finset α :=
  U.filter fun i => 4 * (containing F i).card < F.card

/-- **Few rare coordinates.** `g · |J| ≤ |U| - log₂ |F|`, where `J` is the set of coordinates
contained in fewer than a quarter of the members of `F`. -/
theorem entropyGap_mul_card_rare_le (U : Finset α) (F : Finset (Finset α))
    (hFU : ∀ x ∈ F, x ⊆ U) (hne : F.Nonempty) :
    entropyGap * (rare U F).card ≤ U.card - logb 2 F.card := by
  have h := logb_card_le_sum_binEntropyBits U F hFU hne
  have hF : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  have hsplit : ∑ i ∈ U, binEntropyBits ((containing F i).card / F.card) ≤
      (U.card - (rare U F).card) + (rare U F).card * binEntropyBits (1 / 4) := by
    rw [← Finset.sum_filter_add_sum_filter_not U fun i => 4 * (containing F i).card < F.card]
    have hcard := Finset.card_filter_add_card_filter_not (s := U)
      (fun i => 4 * (containing F i).card < F.card)
    have h1 : ∑ i ∈ U.filter (fun i => 4 * (containing F i).card < F.card),
        binEntropyBits ((containing F i).card / F.card) ≤
          (rare U F).card * binEntropyBits (1 / 4) := by
      rw [rare, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
      have hi := (Finset.mem_filter.1 hi).2
      refine binEntropyBits_le_quarter (by positivity) ?_
      rw [div_lt_iff₀ hF]
      have : (4 : ℝ) * (containing F i).card < F.card := by exact_mod_cast hi
      linarith
    have h2 : ∑ i ∈ U.filter (fun i => ¬ 4 * (containing F i).card < F.card),
        binEntropyBits ((containing F i).card / F.card) ≤
          (U.filter (fun i => ¬ 4 * (containing F i).card < F.card)).card := by
      have := Finset.sum_le_card_nsmul (U.filter (fun i => ¬ 4 * (containing F i).card < F.card))
        (fun i => binEntropyBits ((containing F i).card / F.card)) 1
        fun i _ => binEntropyBits_le_one _
      simpa using this
    have hc : ((U.filter (fun i => ¬ 4 * (containing F i).card < F.card)).card : ℝ) =
        U.card - (rare U F).card := by
      rw [rare, ← hcard]
      push_cast
      ring
    linarith
  unfold entropyGap
  nlinarith

/-- **Central binomial coefficient.** `2k - log₂ (2k + 1) ≤ log₂ C(2k, k)`. -/
theorem two_mul_sub_logb_le_logb_choose (k : ℕ) :
    2 * k - logb 2 (2 * k + 1) ≤ logb 2 ((2 * k).choose k) := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have hpos : (0 : ℝ) < (2 * k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have h' : (2 : ℝ) ^ (2 * k) ≤ (2 * k + 1) * (2 * k).choose k := by
    have : ((4 ^ k : ℕ) : ℝ) ≤ (((2 * k + 1) * (2 * k).choose k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    rwa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have := (logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).2 h'
  rw [logb_pow, logb_self_eq_one (by norm_num), logb_mul (by positivity) hpos.ne'] at this
  push_cast at this
  linarith

/-- **Inequality (4).** If `|U| = 2k` and the nonempty family `F` of subsets of `U` has density
`p = |F| / C(2k, k)`, then `g · |J| ≤ log₂ (2k + 1) - log₂ p`. -/
theorem entropyGap_mul_card_rare_le_density {k : ℕ} (U : Finset α) (F : Finset (Finset α))
    (hU : U.card = 2 * k) (hFU : ∀ x ∈ F, x ⊆ U) (hne : F.Nonempty) :
    entropyGap * (rare U F).card ≤
      logb 2 (2 * k + 1) - logb 2 (F.card / (2 * k).choose k) := by
  have hchoose : (0 : ℝ) < (2 * k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hF : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  have h1 := entropyGap_mul_card_rare_le U F hFU hne
  have h2 := two_mul_sub_logb_le_logb_choose k
  rw [logb_div hF.ne' hchoose.ne']
  rw [hU] at h1
  push_cast at h1
  linarith

/-- The threshold exponent `κ = g / 8`. -/
noncomputable def denseExponent : ℝ := entropyGap / 8

theorem denseExponent_pos : 0 < denseExponent := by
  unfold denseExponent
  linarith [entropyGap_pos]

/-- **Dense families have few rare coordinates.** Suppose `|U| = 2k`, the members of `F` lie in
`U`, `|F| ≥ 2^(-κk) · C(2k, k)` and `log₂ (2k + 1) ≤ κk`, where `κ = g/8`. Then at most `k/4`
coordinates of `U` are rare: `4 |J| ≤ k`. -/
theorem four_mul_card_rare_le {k : ℕ} (U : Finset α) (F : Finset (Finset α))
    (hU : U.card = 2 * k) (hFU : ∀ x ∈ F, x ⊆ U)
    (hdense : (2 : ℝ) ^ (-(denseExponent * k)) * (2 * k).choose k ≤ F.card)
    (hlog : logb 2 (2 * k + 1) ≤ denseExponent * k) :
    4 * (rare U F).card ≤ k := by
  have hchoose : (0 : ℝ) < (2 * k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hF : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) hdense
  have hne : F.Nonempty := Finset.card_pos.1 (by exact_mod_cast hF)
  have h1 := entropyGap_mul_card_rare_le U F hFU hne
  have h2 := (logb_le_logb (b := 2) (by norm_num) (by positivity) hF).2 hdense
  rw [logb_mul (by positivity) hchoose.ne', logb_rpow (by norm_num) (by norm_num)] at h2
  have h3 := two_mul_sub_logb_le_logb_choose k
  rw [hU] at h1
  push_cast at h1
  have hg := entropyGap_pos
  have key : entropyGap * (rare U F).card ≤ entropyGap * (k / 4) := by
    unfold denseExponent at h2 hlog
    linarith
  have := le_of_mul_le_mul_left key hg
  have : (4 * (rare U F).card : ℝ) ≤ k := by linarith
  exact_mod_cast this

/-- **The threshold.** For every `κ > 0`, `log₂ (2k + 1) ≤ κk` for all large `k`. -/
theorem exists_logb_two_mul_add_one_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → logb 2 (2 * k + 1) ≤ κ * k := by
  set a := κ * log 2 / 2 with ha
  have hapos : 0 < a := by have := log_two_pos'; positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (3 / a ^ 2)
  refine ⟨k₀ + 1, by omega, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkk : 3 / a ^ 2 < k := lt_of_lt_of_le hk₀ (by exact_mod_cast (show k₀ ≤ k by omega))
  have hy : (0 : ℝ) ≤ 2 * k + 1 := by positivity
  have hlog := log_le_rpow_div hy (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← sqrt_eq_rpow] at hlog
  have hsq : 2 * (k : ℝ) + 1 ≤ (a * k) ^ 2 := by
    have : 3 < a ^ 2 * k := by
      rw [div_lt_iff₀ (by positivity)] at hkk
      linarith
    nlinarith
  have hsqrt : √(2 * (k : ℝ) + 1) ≤ a * k := by
    calc √(2 * (k : ℝ) + 1) ≤ √((a * k) ^ 2) := sqrt_le_sqrt hsq
      _ = a * k := sqrt_sq (by positivity)
  rw [logb, div_le_iff₀ log_two_pos']
  have : log (2 * k + 1) ≤ 2 * (a * k) := by linarith
  rw [ha] at this
  linarith

end CommunicationComplexity
