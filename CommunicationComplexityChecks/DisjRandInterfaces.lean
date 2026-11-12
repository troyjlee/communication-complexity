import CommunicationComplexity

/-!
# Sanity checks for the randomized disjointness targets

These examples test the definitions and targets of `NOF/DisjRand/Interfaces.lean` (Stage 1 of
`NOF_DISJ_RAND_PLAN.md`):

* **block lengths**: `gammaLen 2 0 = 2`, `gammaLen 2 1 = 5`, `gammaLen 3 1 = 11`;
* **`gammaHist`** has `gammaLen k t` columns for both bits (`decide`, `k ∈ {2, 3}`, `t ∈ {0, 1}`),
  and contains the all-ones column exactly when `b = true` (all `k`, `t`);
* **`γ` is a distribution**: if both classes have an arrangement, `Σ γ = 1`; the counts are
  `2, 2` at `k = 2, t = 0` and `60, 30` at `k = 2, t = 1` (`decide`), so the two classes are
  normalized separately;
* **the sign**: on the class of `b`, `disjSign = 1` if `b = true` and `−1` otherwise (all `k`, `t`),
  so `Σ γ · disjSign = 0` whenever `Σ γ = 1`: the sign is balanced under `γ`;
* **`pow2Ceil`** at `0, …, 5` and `8, 9`;
* **`parityCorr`** at `j = 1`: `(f 0 − f m) / 2`; it vanishes on constants and is `1` for
  `f t = (−1)^t` at `m = 1`;
* **`ParityApprox` is not vacuous**: at `m = 1`, `d = 1` the hypothesis holds for a constant `f`
  and fails for `f t = (−1)^t` (for `δ < 2^{12}`); when `d > m` the conclusion is exact
  interpolation;
* **`GammaXorDiscBound` at `m = 0`**: the block game has one input, and the inequality reads
  `1_C(x)⁴ ≤ 1`;
* **the lower-bound targets' hypotheses are satisfiable**: the trivial protocol of cost `n + 1`
  for `nofDisj 2 16` is a public-coin protocol with error `0`.
-/

namespace CommunicationComplexityChecks.DisjRandInterfaces

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjRand
  Finset
open scoped BigOperators

/-! ### Block lengths and histograms -/

example : gammaLen 2 0 = 2 ∧ gammaLen 2 1 = 5 ∧ gammaLen 3 1 = 11 := by decide

example (b : Bool) : ∑ v, gammaHist 2 0 b v = gammaLen 2 0 := by revert b; decide

example (b : Bool) : ∑ v, gammaHist 2 1 b v = gammaLen 2 1 := by revert b; decide

example (b : Bool) : ∑ v, gammaHist 3 1 b v = gammaLen 3 1 := by revert b; decide

/-- The all-ones column appears once in the class `b = true` and not at all in the other. -/
theorem gammaHist_allOnes (k t : ℕ) (b : Bool) :
    gammaHist k t b (fun _ => true) = if b then 1 else 0 := by
  cases b <;> simp [gammaHist]

/-! ### `γ` is a distribution -/

/-- The number of arrangements of the class `b`. -/
abbrev count (k t : ℕ) (b : Bool) : ℕ :=
  (univ.filter fun x' : Fin k → Fin (gammaLen k t) → Bool => hist x' = gammaHist k t b).card

/-- If both classes have an arrangement, `γ` sums to `1`. -/
theorem sum_gamma {k t : ℕ} (h : ∀ b, 0 < count k t b) : ∑ x, gamma k t x = 1 := by
  simp only [gamma]
  rw [Finset.sum_comm]
  have hb : ∀ b : Bool, (∑ x : Fin k → Fin (gammaLen k t) → Bool,
      if hist x = gammaHist k t b then 1 / (2 * (count k t b : ℝ)) else 0) = 1 / 2 := by
    intro b
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < count k t b := by exact_mod_cast h b
    field_simp
  simp only [Fintype.sum_bool]
  rw [hb true, hb false]
  norm_num

example : count 2 0 true = 2 ∧ count 2 0 false = 2 := by decide

set_option maxRecDepth 100000 in
example : count 2 1 true = 60 ∧ count 2 1 false = 30 := by decide +kernel

example : ∑ x, gamma 2 0 x = 1 := sum_gamma fun b => by cases b <;> decide

set_option maxRecDepth 100000 in
example : ∑ x, gamma 2 1 x = 1 := sum_gamma fun b => by cases b <;> decide +kernel

/-! ### The sign -/

/-- On the class of `b`, the sets intersect exactly when `b = true`. -/
theorem disjSign_of_hist {k t : ℕ} {b : Bool} {x : Fin k → Fin (gammaLen k t) → Bool}
    (hx : hist x = gammaHist k t b) : disjSign x = if b then 1 else -1 := by
  have h1 := congrFun hx fun _ => true
  rw [gammaHist_allOnes, hist] at h1
  have hc : (∃ u, ∀ p, x p u = true) ↔
      0 < (univ.filter fun u => (fun p => x p u) = fun _ => true).card := by
    rw [Finset.card_pos]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, by simp only [mem_filter, mem_univ, true_and]; exact funext hu⟩
    · rintro ⟨u, hu⟩
      simp only [mem_filter, mem_univ, true_and] at hu
      exact ⟨u, fun p => congrFun hu p⟩
  rw [h1] at hc
  unfold disjSign
  cases b
  · have : ¬ ∃ u, ∀ p, x p u = true := fun h => by simpa using hc.mp h
    simp only [this, ↓reduceIte, Bool.false_eq_true]
  · have : ∃ u, ∀ p, x p u = true := hc.mpr (by simp)
    simp only [this, ↓reduceIte]

/-- The sign is balanced under `γ`. -/
theorem sum_gamma_mul_disjSign {k t : ℕ} (h : ∀ b, 0 < count k t b) :
    ∑ x, gamma k t x * disjSign x = 0 := by
  simp only [gamma, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hb : ∀ b : Bool, (∑ x : Fin k → Fin (gammaLen k t) → Bool,
      (if hist x = gammaHist k t b then 1 / (2 * (count k t b : ℝ)) else 0) * disjSign x) =
        (if b then 1 else -1) / 2 := by
    intro b
    have : ∀ x : Fin k → Fin (gammaLen k t) → Bool,
        (if hist x = gammaHist k t b then 1 / (2 * (count k t b : ℝ)) else 0) * disjSign x =
          if hist x = gammaHist k t b then (if b then 1 else -1) / (2 * (count k t b : ℝ))
          else 0 := by
      intro x
      by_cases hx : hist x = gammaHist k t b
      · simp only [hx, ↓reduceIte, disjSign_of_hist hx]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · simp only [↓reduceIte]; ring
      · simp only [hx, ↓reduceIte, zero_mul]
    rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    have hpos : (0 : ℝ) < count k t b := by exact_mod_cast h b
    field_simp
  simp only [Fintype.sum_bool]
  rw [hb true, hb false]
  norm_num

set_option maxRecDepth 100000 in
example : ∑ x, gamma 2 1 x * disjSign x = 0 :=
  sum_gamma_mul_disjSign fun b => by cases b <;> decide +kernel

/-! ### `pow2Ceil` and `parityCorr` -/

example : pow2Ceil 0 = 1 ∧ pow2Ceil 1 = 1 ∧ pow2Ceil 2 = 2 ∧ pow2Ceil 3 = 4 ∧ pow2Ceil 4 = 4 ∧
    pow2Ceil 5 = 8 ∧ pow2Ceil 8 = 8 ∧ pow2Ceil 9 = 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [pow2Ceil, Nat.clog] <;> decide

/-- At `j = 1`, `parityCorr m 1 f = (f 0 − f m) / 2`. -/
theorem parityCorr_one (m : ℕ) (f : ℕ → ℝ) : parityCorr m 1 f = (f 0 - f m) / 2 := by
  have h1 : pow2Ceil 1 = 1 := by simp [pow2Ceil, Nat.clog]
  rw [parityCorr, h1, Nat.div_one]
  have hsum : ∀ g : (Fin 1 → Bool) → ℝ, ∑ y, g y = g (fun _ => false) + g (fun _ => true) := by
    intro g
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
    rfl
  rw [hsum]
  simp
  ring

example (m : ℕ) (c : ℝ) : parityCorr m 1 (fun _ => c) = 0 := by
  rw [parityCorr_one]; ring

example : parityCorr 1 1 (fun t => (-1 : ℝ) ^ t) = 1 := by
  rw [parityCorr_one]; norm_num

/-! ### `ParityApprox` is not vacuous -/

/-- At `m = 1` and `d = 1`, the hypothesis of `ParityApprox` holds for a constant `f`, and the
constant polynomial satisfies the conclusion. -/
example (c δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ j, 1 ≤ j → j ≤ 2 ^ 0 →
      |parityCorr (2 ^ 0) j (fun _ => c)| ≤ δ / 2 ^ (12 * pow2Ceil j)) ∧
    ∃ g : Polynomial ℝ, g.natDegree < 1 ∧
      ∀ t : ℕ, t ≤ 2 ^ 0 → |g.eval (t : ℝ) - (fun _ => c) t| ≤ δ := by
  refine ⟨fun j hj hj' => ?_, Polynomial.C c, by simp, fun t _ => by simpa using hδ⟩
  obtain rfl : j = 1 := by simp at hj'; omega
  rw [pow_zero, parityCorr_one]
  simp only [sub_self, zero_div, abs_zero]
  positivity

/-- At `m = 1` and `d = 1`, the hypothesis fails for `f t = (−1)^t` unless `δ ≥ 2^{12}`. -/
example (δ : ℝ) (hδ : δ < 2 ^ 12) :
    ¬ ∀ j, 1 ≤ j → j ≤ 2 ^ 0 →
      |parityCorr (2 ^ 0) j (fun t => (-1 : ℝ) ^ t)| ≤ δ / 2 ^ (12 * pow2Ceil j) := by
  intro h
  have h1 := h 1 le_rfl (by norm_num)
  have hp : pow2Ceil 1 = 1 := by simp [pow2Ceil, Nat.clog]
  rw [pow_zero, parityCorr_one, hp] at h1
  norm_num at h1
  linarith

/-! ### `GammaXorDiscBound` at `m = 0` -/

/-- With no block the block game has one input, the weight and the sign are empty products, and
the inequality reads `1_C(x)⁴ ≤ 1`. -/
example (k t : ℕ) (c₀ : ℝ) (C : Set (Fin k → Fin 0 × Fin (gammaLen k t) → Bool)) :
    (∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
        ∏ i, disjSign (block x i)) x) ^ 4 ≤ (c₀ * k ^ 2 * 4 ^ k / gammaLen k t) ^ 0 := by
  rw [pow_zero]
  have hsub : Subsingleton (Fin k → Fin 0 × Fin (gammaLen k t) → Bool) :=
    ⟨fun x y => funext fun p => funext fun u => u.1.elim0⟩
  rw [Fintype.sum_subsingleton _ (fun _ u => u.1.elim0)]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  by_cases hx : (fun _ u => u.1.elim0 : Fin k → Fin 0 × Fin (gammaLen k t) → Bool) ∈ C
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-! ### The lower-bound targets -/

/-- The trivial protocol of cost `n + 1` for `nofDisj 2 16` is a public-coin protocol with
error `0`, so the hypotheses of `NofDisjRandLowerBound` and `NofDisjQuarterLowerBound` are
satisfiable. -/
example : HasNOFPublicCoinProtocol (nofDisj 2 16) 0 (16 + 1) :=
  (hasNOFProtocol_of_card_le (nofDisj 2 16) (i := 0) (j := 1) (by decide)
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).hasNOFPublicCoin le_rfl

end CommunicationComplexityChecks.DisjRandInterfaces
