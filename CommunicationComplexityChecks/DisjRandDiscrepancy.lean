import CommunicationComplexity

/-!
# Sanity checks for [She13] Theorem 4.18 and Corollary 4.19 (Stage 10)

These examples test `NOF/DisjRand/BlockMono.lean` and `NOF/DisjRand/Discrepancy.lean` (Stage 10
of `NOF_DISJ_RAND_PLAN.md`):

* **the parameters**: `P_1 = 1/4`, `P_2 = 7/64`; at `μ = 1`, `m_1 = 8` and `m_2 = 37`, and the
  step condition `m_1 ≤ ⌈(1 − α_2) m_2 / 2⌉₊ = 9` by direct computation and from `Disc.mK_step`;
  `m_k ≥ 1` already at `k = 0` and tiny `μ`; `p_0, q_0 > 0` (so `recurrence_bound` applies at
  every index);
* **the real estimates**: `v ≤ 2^v` at `v = 0` and `v = 1/2`, `2^{−v} ≤ 1/v` at `v = 4`, and the
  base estimate at `k = 2`, `c = 1`, `μ = 16` (the boundary `c μ = 4 k²`), where it reads
  `base ≤ 5`; the base at `k = 1` (one term) against a direct bound;
* **Theorem 4.18** (`Disc.gamma_sq_le`) at `k = 2`, `d = 0`, one block, and at the empty list;
* **the block game**: `gammaLen 2 0 = 2`, `gammaLen 2 3 = 11 ≤ 16` (`Disc.gammaLen_le`); the
  monotonicity in `t` instantiated from `t = 0` to `t = 1` (one block, `k = 2`, `B = 1`) and with
  the bound `Γ(3, 1, 0, 1, 1)` from `t = 2` to `t = 3`; the block game versus `Γ` at the odd
  `t = 3` (`Γ(2, 1, 0, 1, 1)`) and at `t = 0` (`Γ(2, 0, 0, 1)`); `|E| ≤ 1` at `t = 1`;
* **Corollary 4.19** (`Disc.gammaXorDiscBound_explicit`) at one block for `k = 2, 3`, at `t = 0`
  and at an odd `t`; the explicit constant at `c = 1/1024` is `40960001`; at `t = 0` the bound
  is trivial (`≥ 1`), while at `k = 2`, `t = 10^{10}` it is `< 1`, so the conclusion is not
  vacuous; at `m = 0` blocks the bound is `1`;
* **the targets**: `GammaRecurrence` is `∃ c > 0, Disc.RecBody c`; `gammaXorDiscBound_of`
  composed with Stage 4's `nofDisjRand_lowerBound_of` and Stage 2's `parityApprox` gives
  `NofDisjRandLowerBound` from `GammaRecurrence` alone. (`GammaRecurrence` itself is Stage 9's
  result; Stage 11 composes the two.)
-/

namespace CommunicationComplexityChecks.DisjRandDiscrepancy

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjRand
  CommunicationComplexity.NOF.DisjRand.Disc Finset

/-! ### The parameters -/

theorem prodP_one : prodP 1 = 1 / 4 := by
  rw [prodP, show Icc 1 1 = {1} by rfl]
  norm_num

theorem prodP_two : prodP 2 = 7 / 64 := by
  rw [prodP, show Icc 1 2 = {1, 2} by rfl]
  norm_num

/-- `m_1 = ⌈2 / (1/4)⌉₊ = 8` at `μ = 1`. -/
theorem mK_one_one : mK 1 1 = 8 := by
  rw [mK, prodP_one, Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- `m_2 = ⌈4 / (7/64)⌉₊ = ⌈256/7⌉₊ = 37` at `μ = 1`. -/
theorem mK_one_two : mK 1 2 = 37 := by
  rw [mK, prodP_two, Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- The step condition at `μ = 1`, `k = 2`: `⌈(1 − 9/16) · 37 / 2⌉₊ = ⌈259/32⌉₊ = 9 ≥ 8`. -/
example : ⌈(1 - alphaK 2) * (mK 1 2 : ℝ) / 2⌉₊ = 9 ∧ mK 1 1 ≤ 9 := by
  refine ⟨?_, by rw [mK_one_one]; norm_num⟩
  rw [mK_one_two, alphaK, Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- The step condition from `mK_step` at `μ = 1`, `j = 1`. -/
example : mK 1 1 ≤ ⌈(1 - alphaK 2) * (mK 1 2 : ℝ) / 2⌉₊ :=
  mK_step one_pos 1

/-- The step condition at a fractional `μ` and `k = 4`. -/
example : mK (1 / 2) 3 ≤ ⌈(1 - alphaK 4) * (mK (1 / 2) 4 : ℝ) / 2⌉₊ :=
  mK_step (by norm_num) 3

/-- `m_k ≥ 1` already at `k = 0` and `μ = 10⁻⁶`. -/
example : 1 ≤ mK (1 / 1000000) 0 :=
  one_le_mK (by norm_num) 0

/-- `p_0, q_0 > 0` for any `c` (the hypotheses of `recurrence_bound` at index `0`). -/
example : 0 < pK (1 / 1024) 1 0 ∧ 0 < qK (1 / 1024) 1 0 :=
  ⟨pK_pos _ _ 0, qK_pos _ _ 0⟩

/-! ### The real estimates -/

example : (0 : ℝ) ≤ 2 ^ (0 : ℝ) := le_two_rpow le_rfl

example : (1 / 2 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) := le_two_rpow (by norm_num)

example : (2 : ℝ) ^ (-(4 : ℝ)) ≤ 1 / 4 := two_rpow_neg_le (by norm_num)

/-- The base estimate at `k = 2`, `c = 1`, `μ = 16` (the boundary `c μ = 4 k²`): `base ≤ 5`. -/
example : ∑ i ∈ Icc 1 2, pK 1 16 i +
    8 * ∑ i ∈ Icc 1 2, qK 1 16 i ^ (1 / (((0 : ℕ) : ℝ) + (2 : ℕ) - i + 1)) ≤ 5 := by
  have h := base_le (c := 1) (μ := 16) one_pos (by norm_num) (k := 2) (by norm_num)
    (by norm_num)
  have h16 : Real.sqrt (1 * 16) = 4 := by
    rw [one_mul, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h16] at h
  norm_num at h ⊢
  linarith

/-- At `k = 1` the base has one term: `p_1 + 8 q_1 ≤ 10 / √(c μ)` once `c μ ≥ 4`. -/
example {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) (h4 : 4 ≤ c * μ) :
    pK c μ 1 + 8 * qK c μ 1 ^ (1 / (((0 : ℕ) : ℝ) + (1 : ℕ) - (1 : ℕ) + 1)) ≤
      10 / Real.sqrt (c * μ) := by
  have h := base_le hc hμ (k := 1) le_rfl (by norm_num; linarith)
  simpa using h

/-! ### Theorem 4.18 -/

/-- Theorem 4.18 at `k = 2`, `d = 0`, one block: `Γ(2, m_2, 0, 1)² ≤ base`. -/
example {c μ : ℝ} (h : RecBody c) (hμ : 0 < μ) :
    Gamma 2 (mK μ 2) 0 (fun _ : Fin 1 => 1) ^ 2 ≤ (∑ i ∈ Icc 1 2, pK c μ i +
      8 * ∑ i ∈ Icc 1 2, qK c μ i ^ (1 / (((0 : ℕ) : ℝ) + (2 : ℕ) - i + 1))) ^ 1 := by
  have := gamma_sq_le h hμ (n := 1) (k := 2) (by norm_num) 0 (fun _ => 1)
  simpa using this

/-- Theorem 4.18 at the empty list (`Σ ℓ = 0`): `Γ² ≤ 1`, and `Γ = 1` there (`Gamma_zero`). -/
example {c μ : ℝ} (h : RecBody c) (hμ : 0 < μ) :
    Gamma 3 (mK μ 3) 1 (fun _ : Fin 2 => 0) ^ 2 ≤ 1 ∧
      Gamma 3 (mK μ 3) 1 (fun _ : Fin 2 => 0) = 1 := by
  refine ⟨?_, Gamma_zero _ _ _⟩
  have := gamma_sq_le h hμ (n := 2) (k := 3) (by norm_num) 1 (fun _ => 0)
  simpa using this

/-! ### The block game -/

example : gammaLen 2 0 = 2 := by decide

example : gammaLen 2 3 = 11 ∧ gammaLen 2 3 ≤ 2 ^ 2 * (2 * (3 / 2) + 2) :=
  ⟨by decide, gammaLen_le 2 3⟩

/-- Monotonicity in `t` from `t = 0` to `t = 1` (`k = 2`, one block, `B = 1`). -/
example (C : Set (Fin 2 → Fin 1 × Fin (gammaLen 2 (0 + 1)) → Bool)) (hC : IsCylIntersection C) :
    |∑ x, C.indicator (fun x => (∏ i, gamma 2 (0 + 1) (block x i)) *
      ∏ i, disjSign (block x i)) x| ≤ 1 :=
  abs_sum_block_succ_le (by norm_num) (fun C' hC' => abs_sum_block_le_one le_rfl 0 C' hC') C hC

/-- Monotonicity in `t` from `t = 2` to `t = 3` with the bound `Γ(3, 1, 0, 1, 1)` ((4.30)). -/
example (C : Set (Fin 3 → Fin 2 × Fin (gammaLen 3 (2 * 1 + 1)) → Bool))
    (hC : IsCylIntersection C) :
    |∑ x, C.indicator (fun x => (∏ i, gamma 3 (2 * 1 + 1) (block x i)) *
      ∏ i, disjSign (block x i)) x| ≤ Gamma 3 1 0 (fun _ : Fin 2 => 1) :=
  abs_sum_block_succ_le (by norm_num) (fun C' hC' => abs_sum_le_Gamma (by norm_num) C' hC') C hC

/-- The block game versus `Γ` at the odd `t = 3`: `≤ Γ(2, 1, 0, 1, 1)`. -/
example (C : Set (Fin 2 → Fin 2 × Fin (gammaLen 2 3) → Bool)) (hC : IsCylIntersection C) :
    |∑ x, C.indicator (fun x => (∏ i, gamma 2 3 (block x i)) *
      ∏ i, disjSign (block x i)) x| ≤ Gamma 2 1 0 (fun _ : Fin 2 => 1) :=
  abs_sum_le_Gamma_half le_rfl 3 C hC

/-- The block game versus `Γ` at `t = 0`: `≤ Γ(2, 0, 0, 1)`. -/
example (C : Set (Fin 2 → Fin 1 × Fin (gammaLen 2 0) → Bool)) (hC : IsCylIntersection C) :
    |∑ x, C.indicator (fun x => (∏ i, gamma 2 0 (block x i)) *
      ∏ i, disjSign (block x i)) x| ≤ Gamma 2 0 0 (fun _ : Fin 1 => 1) :=
  abs_sum_le_Gamma_half le_rfl 0 C hC

/-- `|E| ≤ 1` at the odd `t = 1`, for the whole input space. -/
example : |∑ x, (Set.univ : Set (Fin 2 → Fin 1 × Fin (gammaLen 2 1) → Bool)).indicator
    (fun x => (∏ i, gamma 2 1 (block x i)) * ∏ i, disjSign (block x i)) x| ≤ 1 :=
  abs_sum_block_le_one le_rfl 1 _ isCylIntersection_univ

/-! ### Corollary 4.19 -/

/-- The explicit constant at Stage 7's `c = 1/1024`. -/
example : (40000 / (1 / 1024 : ℝ) + 1) = 40960001 := by norm_num

/-- Corollary 4.19 at `k = 2`, `t = 0`, one block. -/
example {c : ℝ} (hc : 0 < c) (h : RecBody c)
    (C : Set (Fin 2 → Fin 1 × Fin (gammaLen 2 0) → Bool)) (hC : IsCylIntersection C) :
    (∑ x, C.indicator (fun x => (∏ i, gamma 2 0 (block x i)) *
      ∏ i, disjSign (block x i)) x) ^ 4 ≤
        ((40000 / c + 1) * (2 : ℕ) ^ 2 * 4 ^ 2 / gammaLen 2 0) ^ 1 :=
  gammaXorDiscBound_explicit hc h 2 0 1 le_rfl C hC

/-- At `t = 0` the bound is trivial: `(40000/c + 1) · 4 · 16 / 2 ≥ 1`. -/
example {c : ℝ} (hc : 0 < c) : 1 ≤ (40000 / c + 1) * (2 : ℕ) ^ 2 * 4 ^ 2 / (gammaLen 2 0 : ℝ) := by
  have : 0 < 40000 / c := by positivity
  rw [show gammaLen 2 0 = 2 by decide]
  norm_num
  linarith

/-- Corollary 4.19 at `k = 3`, the odd `t = 1`, one block. -/
example {c : ℝ} (hc : 0 < c) (h : RecBody c)
    (C : Set (Fin 3 → Fin 1 × Fin (gammaLen 3 1) → Bool)) (hC : IsCylIntersection C) :
    (∑ x, C.indicator (fun x => (∏ i, gamma 3 1 (block x i)) *
      ∏ i, disjSign (block x i)) x) ^ 4 ≤
        ((40000 / c + 1) * (3 : ℕ) ^ 2 * 4 ^ 3 / gammaLen 3 1) ^ 1 :=
  gammaXorDiscBound_explicit hc h 3 1 1 (by norm_num) C hC

/-- Corollary 4.19 at `k = 2`, the odd `t = 5`, one block, at `c = 1/1024`. -/
example (h : RecBody (1 / 1024))
    (C : Set (Fin 2 → Fin 1 × Fin (gammaLen 2 5) → Bool)) (hC : IsCylIntersection C) :
    (∑ x, C.indicator (fun x => (∏ i, gamma 2 5 (block x i)) *
      ∏ i, disjSign (block x i)) x) ^ 4 ≤
        ((40000 / (1 / 1024) + 1) * (2 : ℕ) ^ 2 * 4 ^ 2 / gammaLen 2 5) ^ 1 :=
  gammaXorDiscBound_explicit (by norm_num) h 2 5 1 le_rfl C hC

/-- The conclusion is not vacuous: at `c = 1/1024`, `k = 2` and `t = 10^{10}` the base of the
bound is `< 1`. -/
example : (40000 / (1 / 1024 : ℝ) + 1) * (2 : ℕ) ^ 2 * 4 ^ 2 / (gammaLen 2 (10 ^ 10) : ℝ) < 1 := by
  rw [div_lt_one (by exact_mod_cast gammaLen_pos 2 _)]
  simp only [gammaLen]
  norm_num

/-- At `m = 0` blocks the bound is `1`. -/
example {c : ℝ} (hc : 0 < c) (h : RecBody c)
    (C : Set (Fin 2 → Fin 0 × Fin (gammaLen 2 7) → Bool)) (hC : IsCylIntersection C) :
    (∑ x, C.indicator (fun x => (∏ i, gamma 2 7 (block x i)) *
      ∏ i, disjSign (block x i)) x) ^ 4 ≤ 1 := by
  simpa using gammaXorDiscBound_explicit hc h 2 7 0 le_rfl C hC

/-! ### The targets -/

example : GammaRecurrence ↔ ∃ c : ℝ, 0 < c ∧ RecBody c := gammaRecurrence_iff_recBody

example (h : GammaRecurrence) : GammaXorDiscBound := gammaXorDiscBound_of h

/-- `NofDisjRandLowerBound` from `GammaRecurrence` alone (with Stages 2 and 4). -/
example (h : GammaRecurrence) : NofDisjRandLowerBound :=
  nofDisjRand_lowerBound_of (gammaXorDiscBound_of h) parityApprox

end CommunicationComplexityChecks.DisjRandDiscrepancy
