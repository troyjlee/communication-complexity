import CommunicationComplexity

/-!
# Sanity checks for the randomized disjointness bound from the two targets

These examples test `NOF/DisjRand/LowerBound.lean` (Stage 4 of `NOF_DISJ_RAND_PLAN.md`) and the
lower half of [She13] Fact 2.1(ii) (`two_hellSq_le_l1`, `NOF/DisjRand/Dists.lean`):

* **the degree bound** at `m = 4`, `ε = 1/4` (the floor is `0`, so `g` is not constant), its
  hypotheses hold for `g = X (X − 1) (X − 2) (X − 3) / 24` of degree `4` (not vacuous), and at
  `m = 16900`, `ε = 11/24` the floor is `2`;
* **`pow2Ceil j < 2 j`** at `j = 1, 3, 5, 9`, tight up to `1` at `j = 5, 9` (`J = 2j − 2`), and
  the hypothesis of `ParityApprox` at `c = 0, j = 1` and `c = 2, j = 5`;
* **the parameters** at `c₀ = 1`: `t = (2^{118} + 2)/3`, `ℓ = 2^{118} + 4` at `k = 2` and
  `t = (9 · 2^{118} + 3)/7`, `ℓ = 9 · 2^{118} + 7` at `k = 3`, against the bounds
  `2^{112} c₀ k² 4^k ≤ ℓ ≤ 2^{112} (c₀ + 1) k² 4^k`, and `B ≤ 2^{−112}`;
* **the number of blocks**: `exists_blocks` at `n = 100`, `ℓ = 7` (`m = 8`);
* **the embedding**: on two concrete inputs with `k = 2`, `m = 2`, `ℓ = 1`, `n = 3` (one padding
  column), the embedded input is disjoint exactly when `numDisj = m` (`decide`), and
  `value_embed` at these parameters;
* **the trivial case** `n < ℓ`: at `c₀ = 1`, `k = 2`, `n = 5` the explicit bound is `≤ 0`;
* **the targets**: the trivial protocol of cost `17` for `nofDisj 2 16` satisfies the hypotheses
  of `NofDisjRandLowerBound` and of `lowerBound_explicit`; with `parityApprox` (Stage 2), the
  randomized bound needs only `GammaXorDiscBound`;
* **`two_hellSq_le_l1`** at two point masses on `Bool`, where it is an equality (`2 = 2`).
-/

namespace CommunicationComplexityChecks.DisjRandLowerBound

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjRand
  CommunicationComplexity.NOF.DisjRand.LB Finset Polynomial
open scoped BigOperators

/-! ### The degree bound -/

theorem sqrt_four : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- At `m = 4`, `ε = 1/4` the floor is `⌊(1/2)/(15/2) · 2⌋ = ⌊2/15⌋ = 0`. -/
example : ⌊(1 - 2 * (1 / 4 : ℝ)) / (10 * (1 - 1 / 4)) * Real.sqrt ((4 : ℕ) : ℝ)⌋₊ = 0 := by
  rw [sqrt_four, Nat.floor_eq_zero]
  norm_num

/-- `degree_bound` at `m = 4`, `ε = 1/4`: such a `g` is not constant. -/
example (g : Polynomial ℝ) (hlt : ∀ t : ℕ, t < 4 → |g.eval (t : ℝ)| ≤ 1 / 4)
    (hm' : |1 - g.eval ((4 : ℕ) : ℝ)| ≤ 1 / 4) : 0 < g.natDegree :=
  lt_of_le_of_lt (Nat.zero_le _) (degree_bound (m := 4) (by norm_num) (by norm_num) (by norm_num)
    g hlt hm')

/-- The polynomial `X (X − 1) (X − 2) (X − 3) / 24`: `0` at `0, 1, 2, 3` and `1` at `4`. -/
noncomputable def g4 : Polynomial ℝ := C (1 / 24) * (X * (X - C 1) * (X - C 2) * (X - C 3))

theorem g4_natDegree : g4.natDegree = 4 := by
  unfold g4
  compute_degree!

theorem g4_eval (t : ℝ) : g4.eval t = t * (t - 1) * (t - 2) * (t - 3) / 24 := by
  simp only [g4, eval_mul, eval_C, eval_sub, eval_X]
  ring

/-- **The degree bound is not vacuous**: its hypotheses hold at `m = 4` (any `ε > 0`) for `g4`,
of degree `4`. -/
example : (∀ t : ℕ, t < 4 → |g4.eval (t : ℝ)| ≤ 1 / 4) ∧ |1 - g4.eval ((4 : ℕ) : ℝ)| ≤ 1 / 4 ∧
    g4.natDegree = 4 := by
  refine ⟨fun t ht => ?_, ?_, g4_natDegree⟩
  · interval_cases t <;> norm_num [g4_eval]
  · norm_num [g4_eval]

/-- At `m = 16900 = 130²` and `ε = 11/24` (the value used in the assembly, constant `1/65`) the
floor is `2`, so `deg g ≥ 3`. -/
example (g : Polynomial ℝ) (hlt : ∀ t : ℕ, t < 16900 → |g.eval (t : ℝ)| ≤ 11 / 24)
    (hm' : |1 - g.eval ((16900 : ℕ) : ℝ)| ≤ 11 / 24) : 2 < g.natDegree := by
  have h := degree_bound (m := 16900) (by norm_num) (by norm_num) (by norm_num) g hlt hm'
  have hs : Real.sqrt ((16900 : ℕ) : ℝ) = 130 := by
    rw [show ((16900 : ℕ) : ℝ) = 130 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hf : ⌊(1 - 2 * (11 / 24 : ℝ)) / (10 * (1 - 11 / 24)) * Real.sqrt ((16900 : ℕ) : ℝ)⌋₊ =
      2 := by
    rw [hs, Nat.floor_eq_iff (by norm_num)]
    norm_num
  omega

/-! ### `pow2Ceil` and the hypothesis of `ParityApprox` -/

example : pow2Ceil 1 < 2 * 1 ∧ pow2Ceil 3 < 2 * 3 ∧ pow2Ceil 5 < 2 * 5 ∧ pow2Ceil 9 < 2 * 9 :=
  ⟨pow2Ceil_lt_two_mul le_rfl, pow2Ceil_lt_two_mul (by norm_num),
    pow2Ceil_lt_two_mul (by norm_num), pow2Ceil_lt_two_mul (by norm_num)⟩

/-- The bound `J ≤ 2 j − 1` is nearly tight: `J = 2 j − 2` at `j = 5` and `j = 9`. -/
example : pow2Ceil 5 = 2 * 5 - 2 ∧ pow2Ceil 9 = 2 * 9 - 2 := by
  refine ⟨?_, ?_⟩ <;> simp [pow2Ceil, Nat.clog] <;> decide

/-- The hypothesis of `ParityApprox` at `d = c + 1`, `δ = 2^{−3c−3}`, for `c = 0, j = 1` and
`c = 2, j = 5`. -/
example : (2 : ℝ) ^ 0 / 2 ^ (28 * 1) ≤ 1 / 2 ^ (3 * 0 + 3) / 2 ^ (12 * pow2Ceil 1) ∧
    (2 : ℝ) ^ 2 / 2 ^ (28 * 5) ≤ 1 / 2 ^ (3 * 2 + 3) / 2 ^ (12 * pow2Ceil 5) :=
  ⟨corr_target_le le_rfl, corr_target_le (by norm_num)⟩

/-! ### The parameters at `c₀ = 1` -/

theorem tParam_one_two : tParam 1 2 = (2 ^ 118 + 2) / 3 := by
  rw [tParam, Nat.ceil_eq_iff (by norm_num)]
  norm_num

theorem gammaLen_one_two : gammaLen 2 (tParam 1 2) = 2 ^ 118 + 4 := by
  rw [tParam_one_two, gammaLen]
  norm_num

theorem tParam_one_three : tParam 1 3 = (9 * 2 ^ 118 + 3) / 7 := by
  rw [tParam, Nat.ceil_eq_iff (by norm_num)]
  norm_num

theorem gammaLen_one_three : gammaLen 3 (tParam 1 3) = 9 * 2 ^ 118 + 7 := by
  rw [tParam_one_three, gammaLen]
  norm_num

/-- At `k = 2`: `2^{118} ≤ ℓ = 2^{118} + 4 ≤ 2^{119}`, from the general bounds. -/
example : (2 : ℝ) ^ 112 * 1 * (2 : ℕ) ^ 2 * 4 ^ 2 ≤ (gammaLen 2 (tParam 1 2) : ℝ) ∧
    (gammaLen 2 (tParam 1 2) : ℝ) ≤ 2 ^ 112 * (1 + 1) * (2 : ℕ) ^ 2 * 4 ^ 2 ∧
    ((2 : ℝ) ^ 112 * 1 * (2 : ℕ) ^ 2 * 4 ^ 2 = 2 ^ 118 ∧
      (2 : ℝ) ^ 112 * (1 + 1) * (2 : ℕ) ^ 2 * 4 ^ 2 = 2 ^ 119) :=
  ⟨le_gammaLen_tParam 1 (by norm_num), gammaLen_tParam_le zero_le_one (by norm_num),
    by norm_num, by norm_num⟩

/-- At `k = 3`: `9 · 2^{118} ≤ ℓ = 9 · 2^{118} + 7 ≤ 9 · 2^{119}`. -/
example : (2 : ℝ) ^ 112 * 1 * (3 : ℕ) ^ 2 * 4 ^ 3 ≤ (gammaLen 3 (tParam 1 3) : ℝ) ∧
    (gammaLen 3 (tParam 1 3) : ℝ) ≤ 2 ^ 112 * (1 + 1) * (3 : ℕ) ^ 2 * 4 ^ 3 ∧
    ((2 : ℝ) ^ 112 * 1 * (3 : ℕ) ^ 2 * 4 ^ 3 = 9 * 2 ^ 118 ∧
      (2 : ℝ) ^ 112 * (1 + 1) * (3 : ℕ) ^ 2 * 4 ^ 3 = 9 * 2 ^ 119) :=
  ⟨le_gammaLen_tParam 1 (by norm_num), gammaLen_tParam_le zero_le_one (by norm_num),
    by norm_num, by norm_num⟩

/-- The exact values are consistent with the bounds. -/
example : 2 ^ 118 ≤ gammaLen 2 (tParam 1 2) ∧ gammaLen 2 (tParam 1 2) ≤ 2 ^ 119 ∧
    9 * 2 ^ 118 ≤ gammaLen 3 (tParam 1 3) ∧ gammaLen 3 (tParam 1 3) ≤ 9 * 2 ^ 119 := by
  rw [gammaLen_one_two, gammaLen_one_three]
  norm_num

/-- The bias `B = c₀ k² 4^k / ℓ` at `c₀ = 1`, `k = 2`. -/
example : (1 : ℝ) * (2 : ℕ) ^ 2 * 4 ^ 2 / gammaLen 2 (tParam 1 2) ≤ 1 / 2 ^ 112 :=
  bias_le 1 (by norm_num)

/-! ### The number of blocks -/

/-- `n = 100`, `ℓ = 7`: `m = 2^μ'` with `m ℓ ≤ n < 2 m ℓ` is `m = 8` (`56 ≤ 100 < 112`). -/
example : ∃ μ' : ℕ, 2 ^ μ' * 7 ≤ 100 ∧ 100 < 2 * 2 ^ μ' * 7 :=
  exists_blocks (by norm_num) (by norm_num)

example (μ' : ℕ) (h : 2 ^ μ' * 7 ≤ 100 ∧ 100 < 2 * 2 ^ μ' * 7) : μ' = 3 := by
  obtain ⟨h1, h2⟩ := h
  rcases Nat.lt_or_ge μ' 3 with hμ | hμ
  · interval_cases μ' <;> omega
  · rcases Nat.lt_or_ge μ' 4 with hμ' | hμ'
    · omega
    · have : 2 ^ 4 ≤ 2 ^ μ' := Nat.pow_le_pow_right (by norm_num) hμ'
      omega

/-! ### The embedding -/

/-- Block `0` is all-ones for both players, block `1` is empty: one disjoint block. -/
def y₁ : Fin 2 → Fin 2 × Fin 1 → Bool := fun _ v => decide (v.1 = 0)

/-- Player `0` holds everything, player `1` nothing: both blocks are disjoint. -/
def y₂ : Fin 2 → Fin 2 × Fin 1 → Bool := fun p _ => decide (p = 0)

example : numDisj y₁ = 1 ∧ (nofDisj 2 3).value (embed 3 y₁) = false := by decide

example : numDisj y₂ = 2 ∧ (nofDisj 2 3).value (embed 3 y₂) = true := by decide

/-- The padding column `2` of `embed 3 y₂` is `false` for both players. -/
example : embed 3 y₂ 0 2 = false ∧ embed 3 y₂ 1 2 = false := by decide

example (y : Fin 2 → Fin 2 × Fin 1 → Bool) :
    (nofDisj 2 3).value (embed 3 y) = decide (numDisj y = 2) :=
  value_embed (by norm_num) (by norm_num) y

/-! ### The trivial case `n < ℓ` -/

/-- At `c₀ = 1`, `k = 2`, `n = 5 < ℓ = 2^{118} + 4`, the explicit bound is at most `0`. -/
example :
    1 / (2 ^ 64 * Real.sqrt (1 + 1)) * Real.sqrt ((5 : ℕ) : ℝ) / ((2 : ℕ) * 2 ^ 2) - 1 ≤ 0 := by
  have := scaled_sqrt_le_one_of_lt (c₀ := 1) (k := 2) (n := 5) zero_le_one (by norm_num)
    (by rw [gammaLen_one_two]; norm_num)
  linarith

/-! ### The targets -/

/-- The trivial protocol of cost `16 + 1` for `nofDisj 2 16` at error `0`. -/
theorem trivialProtocol : HasNOFPublicCoinProtocol (nofDisj 2 16) 0 (16 + 1) :=
  (hasNOFProtocol_of_card_le (nofDisj 2 16) (i := 0) (j := 1) (by decide)
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).hasNOFPublicCoin le_rfl

/-- The hypotheses of `NofDisjRandLowerBound` are satisfiable. -/
example : ∃ (k n : ℕ) (ε : ℝ) (c : ℕ), 2 ≤ k ∧ ε ≤ 1 / 3 ∧
    HasNOFPublicCoinProtocol (nofDisj k n) ε c :=
  ⟨2, 16, 0, 17, le_rfl, by norm_num, trivialProtocol⟩

/-- `lowerBound_explicit` applied to the trivial protocol. -/
example (c₀ : ℝ) (hc₀ : 0 < c₀)
    (h₁ : ∀ k t m : ℕ, 2 ≤ k →
      ∀ C : Set (Fin k → Fin m × Fin (gammaLen k t) → Bool), IsCylIntersection C →
        (∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
            ∏ i, disjSign (block x i)) x) ^ 4 ≤
          (c₀ * k ^ 2 * 4 ^ k / gammaLen k t) ^ m)
    (h₂ : ParityApprox) :
    1 / (2 ^ 64 * Real.sqrt (c₀ + 1)) * Real.sqrt ((16 : ℕ) : ℝ) / ((2 : ℕ) * 2 ^ 2) - 1 ≤
      ((16 + 1 : ℕ) : ℝ) :=
  lowerBound_explicit hc₀ h₁ h₂ le_rfl (by norm_num) trivialProtocol

/-- With `parityApprox` (Stage 2), the randomized bound needs only `GammaXorDiscBound`. -/
example (h₁ : GammaXorDiscBound) : NofDisjRandLowerBound :=
  nofDisjRand_lowerBound_of h₁ parityApprox

/-! ### The lower half of Fact 2.1(ii) -/

/-- Two point masses on `Bool`: `2 H² = 2 = ‖μ − ν‖₁`, so `two_hellSq_le_l1` is tight. -/
example : 2 * P1.hellSq (fun b : Bool => if b then (1 : ℝ) else 0)
      (fun b : Bool => if b then (0 : ℝ) else 1) ≤
      ∑ b : Bool, |(if b then (1 : ℝ) else 0) - (if b then (0 : ℝ) else 1)| ∧
    2 * P1.hellSq (fun b : Bool => if b then (1 : ℝ) else 0)
      (fun b : Bool => if b then (0 : ℝ) else 1) = 2 ∧
    ∑ b : Bool, |(if b then (1 : ℝ) else 0) - (if b then (0 : ℝ) else 1)| = 2 := by
  refine ⟨P1.two_hellSq_le_l1 ⟨fun b => by cases b <;> norm_num, by simp⟩
    ⟨fun b => by cases b <;> norm_num, by simp⟩, ?_, ?_⟩
  · simp [P1.hellSq, P1.bhatt]
  · norm_num

end CommunicationComplexityChecks.DisjRandLowerBound
