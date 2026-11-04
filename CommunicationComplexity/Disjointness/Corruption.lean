import CommunicationComplexity.Disjointness.Sampling
import CommunicationComplexity.Probability.SubsetEntropy
import CommunicationComplexity.Bounds.Corruption

/-!
# Razborov's rectangle lemma and the corruption witness

Fix `k ≥ 1`, `D = C(2k-1, k)`, `κ = g/8` (`denseExponent`) and `τ = 2^(-κk)` (`tau k`). Assume
`log₂ (2k + 1) ≤ κk`, which holds for all large `k` (`exists_logb_two_mul_add_one_le`).

A partition `p = (T, i)` is *row-exceptional* for `A` if `p₁ < p₀/3`, i.e.
`3 · row_true(A) p < row_false(A) p`, and *column-exceptional* for `B` if
`3 · col_true(B) p < col_false(B) p`.

* `exc_iff_mem_rare`: with `T` fixed, `(T, i)` is row-exceptional iff `i` is a rare coordinate
  of the family `famSet A T` of members of `A` among the `k`-subsets of `U = Tᶜ`
  (`|U| = 2k`). Indeed `p₁ = 2p r_i` and `p₀ = 2p (1 - r_i)`.
* `sum_exc_row_le`, in counts `row₀ = row k false A (T, i)` (so `p₀ = row₀ / D`): for fixed `T`,
  the exceptional `i` carry at most a quarter of `∑_{i ∈ U} row₀`, plus `τ D |U|`. If the density
  of `A` in `U` is at least `τ`, the dense-family estimate gives at most `k/4` rare coordinates,
  each with `row₀ ≤ |famSet A T|`, while `∑_{i ∈ U} row₀ = k |famSet A T|`. Otherwise
  `∑_{i ∈ U} row₀ = k |famSet A T|` is below `kτ C(2k, k) = τ D |U|`.
* `sum_exc_row_mul_le`, `sum_exc_col_mul_le`: the weighted estimates
  `E[p₀ q₀ 1_{exceptional}] ≤ E[p₀ q₀]/4 + τ`, stated in counts as
  `∑_{exc} row₀ col₀ ≤ (1/4) ∑ row₀ col₀ + τ |parts| D²`. The weight `p₀ q₀` stays in the
  estimate; Bob's count `col₀` is constant once `T` is fixed. The column estimate is the row
  estimate for `(B, A)` after flipping the partitions.
* `razborov_sum`: outside both exceptional sets `p₁ q₁ ≥ p₀ q₀ / 9`, so
  `E[p₁q₁] ≥ (E[p₀q₀] - E[p₀q₀]/2 - 2τ)/9`.
* `razborov`, Razborov's lemma (2): `μ₁(R) ≥ μ₀(R)/18 - τ` for every rectangle `R = A × B`,
  through the sampling identities `E[p₀q₀] = μ₀(R)` and `E[p₁q₁] = μ₁(R)`.
  `exists_razborov` quantifies the threshold.
* `corruptionBound_hardDist`, the witness (5): under `ν = (μ₀ + μ₁)/2`, every rectangle that is
  `1/38`-almost `true`-monochromatic has mass at most `18 τ`. If `x = μ₀(R)` and `y = μ₁(R)`,
  then `y/2 ≤ (x + y)/76` and `y ≥ x/18 - τ` give `(x + y)/2 ≤ 18τ`.
  `exists_corruptionBound_hardDist` quantifies the threshold.

The constants are the plan's targets, not those of Razborov's paper.
-/

namespace CommunicationComplexity.Disjointness

open Finset

variable {k : ℕ}

section Weighted

variable (A B : Set (Finset (Pt k))) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]

open Real

/-- `τ = 2^(-κk)`. -/
noncomputable def tau (k : ℕ) : ℝ := (2 : ℝ) ^ (-(denseExponent * k))

theorem tau_pos (k : ℕ) : 0 < tau k := by unfold tau; positivity

theorem choose_two_mul (hk : 1 ≤ k) : (2 * k).choose k = 2 * (2 * k - 1).choose k := by
  have h := Nat.choose_succ_succ (2 * k - 1) (k - 1)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show 2 * k - 1 + 1 = 2 * k by omega,
    show k - 1 + 1 = k by omega] at h
  have h2 : (2 * k - 1).choose (k - 1) = (2 * k - 1).choose k := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, show k = (k - 1) + 1 by omega]
    simp only [Nat.add_sub_cancel]
    exact (Nat.choose_symm_half (k - 1)).symm
  omega

theorem famSet_subset (T : Finset (Pt k)) : ∀ x ∈ famSet A T, x ⊆ Tᶜ :=
  fun _ hx => (mem_filter.1 hx).2.2

theorem row_true_eq_containing (T : Finset (Pt k)) (i : Pt k) :
    row k true A (T, i) = (containing (famSet A T) i).card := by
  rw [row_eq_filter]
  simp [containing]

/-- A partition is row-exceptional iff its coordinate is rare for the row family. -/
theorem exc_iff_mem_rare (T : Finset (Pt k)) {i : Pt k} (hi : i ∈ Tᶜ) :
    3 * row k true A (T, i) < row k false A (T, i) ↔ i ∈ rare Tᶜ (famSet A T) := by
  have h := row_false_add_row_true A T i
  rw [row_true_eq_containing] at h ⊢
  simp only [rare, mem_filter, hi, true_and]
  omega

/-- **Weighted row estimate for fixed `T`.** -/
theorem sum_exc_row_le (hk : 1 ≤ k) (hlog : logb 2 (2 * k + 1) ≤ denseExponent * k)
    {T : Finset (Pt k)} (hT : T.card = 2 * k - 1) :
    (∑ i ∈ Tᶜ, if 3 * row k true A (T, i) < row k false A (T, i) then
        (row k false A (T, i) : ℝ) else 0) ≤
      1 / 4 * ∑ i ∈ Tᶜ, (row k false A (T, i) : ℝ) +
        tau k * (2 * k - 1).choose k * Tᶜ.card := by
  set F := famSet A T with hF
  have hU : Tᶜ.card = 2 * k := by rw [card_compl, Fintype.card_fin, hT]; omega
  have hsum0 : ∑ i ∈ Tᶜ, (row k false A (T, i) : ℝ) = k * F.card := by
    exact_mod_cast sum_row_false A hT hk
  have hle : ∀ i, (row k false A (T, i) : ℝ) ≤ F.card := fun i => by
    have := row_false_add_row_true A T i
    rw [← hF] at this
    exact_mod_cast (show row k false A (T, i) ≤ F.card by omega)
  have hnn : ∀ i ∈ Tᶜ, (0 : ℝ) ≤
      if 3 * row k true A (T, i) < row k false A (T, i) then (row k false A (T, i) : ℝ) else 0 :=
    fun i _ => by split_ifs <;> positivity
  have hD : (0 : ℝ) ≤ (2 * k - 1).choose k := by positivity
  by_cases hd : (2 : ℝ) ^ (-(denseExponent * k)) * (2 * k).choose k ≤ F.card
  · have hr := four_mul_card_rare_le Tᶜ F hU (famSet_subset A T) hd hlog
    have h1 : (∑ i ∈ Tᶜ, if 3 * row k true A (T, i) < row k false A (T, i) then
        (row k false A (T, i) : ℝ) else 0) ≤ ∑ i ∈ rare Tᶜ F, (F.card : ℝ) := by
      rw [← sum_filter]
      have hfil : (Tᶜ.filter fun i => 3 * row k true A (T, i) < row k false A (T, i)) =
          rare Tᶜ F := by
        ext i
        constructor
        · intro h
          obtain ⟨hi, hexc⟩ := mem_filter.1 h
          exact (exc_iff_mem_rare A T hi).1 hexc
        · intro h
          have hi : i ∈ Tᶜ := (mem_filter.1 h).1
          exact mem_filter.2 ⟨hi, (exc_iff_mem_rare A T hi).2 h⟩
      rw [hfil]
      exact sum_le_sum fun i _ => hle i
    rw [sum_const, nsmul_eq_mul] at h1
    have hr' : ((rare Tᶜ F).card : ℝ) * 4 ≤ k := by exact_mod_cast (by omega : (rare Tᶜ F).card * 4 ≤ k)
    have hFnn : (0 : ℝ) ≤ F.card := by positivity
    have : ((rare Tᶜ F).card : ℝ) * F.card ≤ 1 / 4 * (k * F.card) := by nlinarith
    have htail : 0 ≤ tau k * (2 * k - 1).choose k * Tᶜ.card := by
      have := tau_pos k; positivity
    rw [hsum0]
    linarith
  · push Not at hd
    have h1 : (∑ i ∈ Tᶜ, if 3 * row k true A (T, i) < row k false A (T, i) then
        (row k false A (T, i) : ℝ) else 0) ≤ ∑ i ∈ Tᶜ, (row k false A (T, i) : ℝ) :=
      sum_le_sum fun i _ => by split_ifs <;> simp
    have hchoose : ((2 * k).choose k : ℝ) = 2 * (2 * k - 1).choose k := by
      exact_mod_cast choose_two_mul hk
    rw [hchoose] at hd
    have h0 : (0 : ℝ) ≤ ∑ i ∈ Tᶜ, (row k false A (T, i) : ℝ) := by positivity
    rw [hsum0] at h1 h0
    have hk' : (0 : ℝ) ≤ k := by positivity
    have : (k : ℝ) * F.card ≤ tau k * (2 * k - 1).choose k * Tᶜ.card := by
      rw [hU]; push_cast
      unfold tau
      nlinarith
    linarith

/-- Bob's mode-`0` count for fixed `T`. -/
def colFam (T : Finset (Pt k)) : ℕ := ((ksets k).filter fun y => y ∈ B ∧ y ⊆ T).card

theorem colFam_le {T : Finset (Pt k)} (hT : T.card = 2 * k - 1) :
    colFam B T ≤ (2 * k - 1).choose k := by
  calc colFam B T ≤ (T.powersetCard k).card := card_le_card fun y hy => by
        simp only [ksets, mem_filter, mem_powersetCard, subset_univ, true_and] at hy
        exact mem_powersetCard.2 ⟨hy.2.2, hy.1⟩
    _ = _ := by rw [card_powersetCard, hT]

theorem card_parts_eq_sum :
    ((parts k).card : ℝ) =
      ∑ T ∈ (univ : Finset (Pt k)).powersetCard (2 * k - 1), (Tᶜ.card : ℝ) := by
  rw [card_eq_sum_ones, sum_parts]
  push_cast
  simp

/-- **Weighted row estimate.** The partitions with `p₁ < p₀ / 3` carry at most a quarter of the
`p₀ q₀` weight, up to `τ`. -/
theorem sum_exc_row_mul_le (hk : 1 ≤ k) (hlog : logb 2 (2 * k + 1) ≤ denseExponent * k) :
    (∑ p ∈ parts k, if 3 * row k true A p < row k false A p then
        (row k false A p : ℝ) * col k false B p else 0) ≤
      1 / 4 * ∑ p ∈ parts k, (row k false A p : ℝ) * col k false B p +
        tau k * (parts k).card * ((2 * k - 1).choose k) ^ 2 := by
  rw [sum_parts, sum_parts, card_parts_eq_sum, mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun T hT => ?_
  have hTc : T.card = 2 * k - 1 := (mem_powersetCard.1 hT).2
  have hcol : ∀ i ∈ Tᶜ, col k false B (T, i) = colFam B T :=
    fun i hi => col_false_eq B (mem_compl.1 hi)
  have hc0 : (0 : ℝ) ≤ colFam B T := by positivity
  have hcD : (colFam B T : ℝ) ≤ (2 * k - 1).choose k := by exact_mod_cast colFam_le B hTc
  have h := sum_exc_row_le A hk hlog hTc
  have htau := tau_pos k
  have hD0 : (0 : ℝ) ≤ (2 * k - 1).choose k := by positivity
  have hU0 : (0 : ℝ) ≤ Tᶜ.card := by positivity
  have e1 : (∑ i ∈ Tᶜ, if 3 * row k true A (T, i) < row k false A (T, i) then
      (row k false A (T, i) : ℝ) * col k false B (T, i) else 0) =
      (∑ i ∈ Tᶜ, if 3 * row k true A (T, i) < row k false A (T, i) then
        (row k false A (T, i) : ℝ) else 0) * colFam B T := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [hcol i hi]
    split_ifs <;> simp
  have e2 : ∑ i ∈ Tᶜ, (row k false A (T, i) : ℝ) * col k false B (T, i) =
      (∑ i ∈ Tᶜ, (row k false A (T, i) : ℝ)) * colFam B T := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [hcol i hi]
  rw [e1, e2]
  have h3 := mul_le_mul_of_nonneg_right h hc0
  have h4 : tau k * (2 * k - 1).choose k * Tᶜ.card * colFam B T ≤
      tau k * (2 * k - 1).choose k * Tᶜ.card * (2 * k - 1).choose k :=
    mul_le_mul_of_nonneg_left hcD (by positivity)
  nlinarith

/-- **Weighted column estimate**, by flipping the partitions. -/
theorem sum_exc_col_mul_le (hk : 1 ≤ k) (hlog : logb 2 (2 * k + 1) ≤ denseExponent * k) :
    (∑ p ∈ parts k, if 3 * col k true B p < col k false B p then
        (row k false A p : ℝ) * col k false B p else 0) ≤
      1 / 4 * ∑ p ∈ parts k, (row k false A p : ℝ) * col k false B p +
        tau k * (parts k).card * ((2 * k - 1).choose k) ^ 2 := by
  have hflip : ∀ p ∈ parts k, row k false A p = col k false A (flip p) := fun p hp => by
    rw [col, flip_flip hp]
  have e1 : (∑ p ∈ parts k, if 3 * col k true B p < col k false B p then
        (row k false A p : ℝ) * col k false B p else 0) =
      ∑ p ∈ parts k, (fun q => if 3 * row k true B q < row k false B q then
        (row k false B q : ℝ) * col k false A q else 0) (flip p) := by
    refine sum_congr rfl fun p hp => ?_
    show (if 3 * row k true B (flip p) < row k false B (flip p) then
        (row k false A p : ℝ) * row k false B (flip p) else 0) =
      (if 3 * row k true B (flip p) < row k false B (flip p) then
        (row k false B (flip p) : ℝ) * row k false A (flip (flip p)) else 0)
    rw [flip_flip hp]
    split_ifs <;> ring
  have e2 : ∑ p ∈ parts k, (row k false A p : ℝ) * col k false B p =
      ∑ p ∈ parts k, (row k false B p : ℝ) * col k false A p := by
    rw [← sum_parts_flip hk]
    refine sum_congr rfl fun p hp => ?_
    show (row k false A (flip p) : ℝ) * row k false B (flip (flip p)) =
      row k false B p * row k false A (flip p)
    rw [flip_flip hp]
    ring
  rw [e1]
  refine (sum_parts_flip hk (fun q => if 3 * row k true B q < row k false B q then
    (row k false B q : ℝ) * col k false A q else 0)).trans_le ?_
  rw [e2]
  exact sum_exc_row_mul_le B A hk hlog

/-- **Razborov's inequality, counting form.** -/
theorem razborov_sum (hk : 1 ≤ k) (hlog : logb 2 (2 * k + 1) ≤ denseExponent * k) :
    1 / 18 * ∑ p ∈ parts k, (row k false A p : ℝ) * col k false B p -
        tau k * (parts k).card * ((2 * k - 1).choose k) ^ 2 ≤
      ∑ p ∈ parts k, (row k true A p : ℝ) * col k true B p := by
  have hR := sum_exc_row_mul_le A B hk hlog
  have hC := sum_exc_col_mul_le A B hk hlog
  have hpt : ∀ p ∈ parts k, (row k false A p : ℝ) * col k false B p ≤
      9 * ((row k true A p : ℝ) * col k true B p) +
        (if 3 * row k true A p < row k false A p then
          (row k false A p : ℝ) * col k false B p else 0) +
        (if 3 * col k true B p < col k false B p then
          (row k false A p : ℝ) * col k false B p else 0) := by
    intro p _
    have hnn : (0 : ℝ) ≤ (row k true A p : ℝ) * col k true B p := by positivity
    have hnn0 : (0 : ℝ) ≤ (row k false A p : ℝ) * col k false B p := by positivity
    by_cases h1 : 3 * row k true A p < row k false A p
    · rw [ite_eq_left h1]
      split_ifs <;> linarith
    · by_cases h2 : 3 * col k true B p < col k false B p
      · rw [ite_eq_right h1, ite_eq_left h2]
        linarith
      · rw [ite_eq_right h1, ite_eq_right h2]
        have : row k false A p * col k false B p ≤
            (3 * row k true A p) * (3 * col k true B p) :=
          Nat.mul_le_mul (not_lt.1 h1) (not_lt.1 h2)
        have : ((row k false A p * col k false B p : ℕ) : ℝ) ≤
            ((3 * row k true A p * (3 * col k true B p) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this
        linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  have htail : 0 ≤ tau k * (parts k).card * ((2 * k - 1).choose k) ^ 2 := by
    have := tau_pos k; positivity
  linarith

end Weighted

open Real

/-- **Razborov's lemma (2)** with `κ = g/8`: for `k ≥ 1` with `log₂ (2k+1) ≤ κk`, every
rectangle satisfies `μ₁(R) ≥ μ₀(R)/18 - 2^(-κk)`. -/
theorem razborov (hk : 1 ≤ k) (hlog : logb 2 (2 * k + 1) ≤ denseExponent * k)
    (A B : Set (Finset (Pt k))) :
    (sliceDist hk false).eventMass (A ×ˢ B) / 18 - tau k ≤
      (sliceDist hk true).eventMass (A ×ˢ B) := by
  classical
  have h0 := expect_row_mul_col A B hk false false
  have h1 := expect_row_mul_col A B hk true true
  simp only [Bool.and_self] at h0 h1
  rw [← h0, ← h1]
  have hD : (0 : ℝ) < (2 * k - 1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hP : (0 : ℝ) < (parts k).card := by exact_mod_cast (parts_nonempty hk).card_pos
  have conv : ∀ s t : Bool, (∑ p ∈ parts k, ((row k s A p : ℝ) / (2 * k - 1).choose k) *
      ((col k t B p : ℝ) / (2 * k - 1).choose k)) =
      (∑ p ∈ parts k, (row k s A p : ℝ) * col k t B p) / ((2 * k - 1).choose k) ^ 2 := by
    intro s t
    rw [sum_div]
    refine sum_congr rfl fun p _ => ?_
    ring
  rw [conv, conv]
  have hs := razborov_sum A B hk hlog
  set X := ∑ p ∈ parts k, (row k false A p : ℝ) * col k false B p
  set Y := ∑ p ∈ parts k, (row k true A p : ℝ) * col k true B p
  set D2 : ℝ := ((2 * k - 1).choose k) ^ 2
  set P : ℝ := ((parts k).card : ℝ)
  have hZ : 0 < D2 * P := by positivity
  have key : (X / 18 - tau k * (D2 * P)) / (D2 * P) ≤ Y / (D2 * P) :=
    div_le_div_of_nonneg_right (by linarith) hZ.le
  have hD2 : D2 ≠ 0 := by positivity
  have e1 : (X / 18 - tau k * (D2 * P)) / (D2 * P) = X / D2 / P / 18 - tau k := by
    field_simp
  rw [div_div Y, ← e1]
  exact key


/-- **The corruption witness (5).** Under `ν`, every `1/38`-almost `true`-monochromatic rectangle
has mass at most `18 · 2^(-κk)`. -/
theorem corruptionBound_hardDist (hk : 1 ≤ k) (hlog : logb 2 (2 * k + 1) ≤ denseExponent * k) :
    CorruptionBound (Examples.disjointness (4 * k - 1)) (hardDist hk) true (1 / 38)
      (18 * tau k) := by
  intro A B hAB
  have hR := razborov hk hlog A B
  rw [hardDist_inter_intersecting, eventMass_hardDist] at hAB
  rw [eventMass_hardDist]
  have hy := (sliceDist hk true).eventMass_nonneg (A ×ˢ B)
  linarith

/-- **Razborov's lemma (2)**, quantified. -/
theorem exists_razborov : ∃ κ : ℝ, 0 < κ ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧
    ∀ k (hk : 1 ≤ k), k₀ ≤ k → ∀ A B : Set (Finset (Pt k)),
      (sliceDist hk false).eventMass (A ×ˢ B) / 18 - (2 : ℝ) ^ (-(κ * k)) ≤
        (sliceDist hk true).eventMass (A ×ˢ B) := by
  obtain ⟨k₀, hk₀, hlog⟩ := exists_logb_two_mul_add_one_le denseExponent_pos
  exact ⟨denseExponent, denseExponent_pos, k₀, hk₀, fun k hk hkk A B =>
    razborov hk (hlog k hkk) A B⟩

/-- **The corruption witness (5)**, quantified. -/
theorem exists_corruptionBound_hardDist : ∃ κ : ℝ, 0 < κ ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧
    ∀ k (hk : 1 ≤ k), k₀ ≤ k →
      CorruptionBound (Examples.disjointness (4 * k - 1)) (hardDist hk) true (1 / 38)
        (18 * (2 : ℝ) ^ (-(κ * k))) := by
  obtain ⟨k₀, hk₀, hlog⟩ := exists_logb_two_mul_add_one_le denseExponent_pos
  exact ⟨denseExponent, denseExponent_pos, k₀, hk₀, fun k hk hkk =>
    corruptionBound_hardDist hk (hlog k hkk)⟩

end CommunicationComplexity.Disjointness
