import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# [She13] Lemma 4.17 and the real estimates of Theorem 4.18

Stage 6 of `NOF_DISJ_RAND_PLAN.md` (§2.2, items 5–6; §4, Stage 6), for [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005), pp. 56–58.
Consumed by Stage 10.

## Lemma 4.17 (`recurrence_bound`)

Fix `p_i, q_i > 0`. Let `A(k, d, ℓ) ∈ [0, 1]` (with `ℓ : Fin n → ℕ`) satisfy `A(1, d, ℓ) = 0`
whenever some `ℓ_t ≠ 0`, and for `k ≥ 2`
`A(k, d, ℓ)² ≤ Σ_{i, j} ∏_t C(ℓ_t, i_t) C(ℓ_t − i_t, j_t) p_k^{i_t} q_k^{j_t} · M(i, j)`
for every family `M` of upper bounds `M(i, j) ≥ A(k − 1, d + 1, ℓ')` over all `ℓ'` with
`ℓ'_t ≥ 2 max{0, ℓ_t − i_t − (d + 1) j_t}` (the paper's maximum is the least such family; ℕ
subtraction is the paper's `max{0, ·}`). Then
`A(k, d, ℓ)² ≤ (Σ_{i ≤ k} p_i + 8 Σ_{i ≤ k} q_i^{1/(d + k − i + 1)})^{Σ_t ℓ_t}`, the square of the
paper's (4.60).

The proof follows the paper, by induction on `k` for all `d, ℓ`. Write `base(k, d)` for the sum
in brackets; then `base(k, d) = base(k − 1, d + 1) + p_k + 8 q_k^{1/(d+1)}`. If `base(k, d) ≥ 1`
the claim follows from `A ≤ 1`. Otherwise `a = base(k − 1, d + 1) < 1` and `q_k < 1`, and the
induction hypothesis gives `A(k − 1, d + 1, ℓ') ≤ a^{Σ_t (ℓ_t − i_t − (d + 1) j_t)}` (from
`A² ≤ a^{Σ ℓ'}`, `Σ ℓ' ≥ 2 Σ_t (ℓ_t − i_t − (d+1) j_t)` and `a ≤ 1`), so we take that as `M`. The
sum then factorizes over `t` (`Finset.prod_univ_sum`), and for one coordinate
(`An.per_coord`) the binomial theorem in `i` and the inner claim (`An.inner_claim`)
`Σ_j C(L, j) q^j a^{max{0, L − Dj}} ≤ (a + 4 q^{1/D})^L` (`D ≥ 1`, `0 ≤ q ≤ 1`, `a ≥ 0`) give
`(p_k + a + 8 q_k^{1/(d+1)})^{ℓ_t}`.

The inner claim is proved more simply than in [She13] (which uses
`C(L, j) ≤ C(⌊L/D⌋, j)(2eD)^j` and gets the constant `2 + 2e < 8`): with `y = q^{1/D}`,
* the terms with `Dj ≤ L` are at most `C(L, Dj)(2y)^{Dj} a^{L − Dj}`, because
  `C(L, j) ≤ C(L, j) C(L − j, Dj − j) = C(L, Dj) C(Dj, j) ≤ C(L, Dj) 2^{Dj}`; the map `j ↦ Dj` is
  injective, so they sum to at most `(a + 2y)^L`;
* the terms with `Dj > L` are at most `C(L, j) y^L`, so they sum to at most `(2y)^L`;
* `(a + 2y)^L + (2y)^L ≤ (a + 4y)^L` for `L ≥ 1`. At `L = 0` the claim is `1 ≤ 1` (the paper's
  chain fails literally there, see the outline of [She13] §4, §9.6).

## Estimates for Theorem 4.18

* `one_div_hundred_le_prod`: `∏_{i ≤ k} (1 − (3/4)^i) ≥ 1/100`. The product is antitone in `k`;
  for `k ≥ 6` the invariant `P(k) ≥ 1/100 + (8/100)(3/4)^k` propagates, and `P(6)` is computed.
* `two_exp_mul_rpow_le`: `(2eD)^{1/D} ≤ 2e` for `D ≥ 1`, from `D ≤ (2e)^{D − 1}`.
* `sqrt_mul_exp_neg_le`: `√y e^{−y/(2C)} ≤ √(C/e)`, from `u e^{−u} ≤ e^{−1}`.

Helpers live in the namespace `CommunicationComplexity.NOF.DisjRand.An`.
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace An

/-- `C(L, j) ≤ C(L, Dj) 2^{Dj}` for `D ≥ 1` and `Dj ≤ L`. -/
lemma choose_le_choose_mul_two_pow {L D j : ℕ} (hD : 1 ≤ D) (h : D * j ≤ L) :
    L.choose j ≤ L.choose (D * j) * 2 ^ (D * j) := by
  have hj : j ≤ D * j := Nat.le_mul_of_pos_left j hD
  have h1 := Nat.choose_mul (n := L) (k := D * j) (s := j) hj
  have h2 : 0 < (L - j).choose (D * j - j) := Nat.choose_pos (by omega)
  calc L.choose j ≤ L.choose j * (L - j).choose (D * j - j) := Nat.le_mul_of_pos_right _ h2
    _ = L.choose (D * j) * (D * j).choose j := h1.symm
    _ ≤ L.choose (D * j) * 2 ^ (D * j) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)

/-- The inner claim of [She13] Lemma 4.17, with the constant `4` (the paper has `8`):
`Σ_j C(L, j) q^j a^{max{0, L − Dj}} ≤ (a + 4 q^{1/D})^L` for `D ≥ 1`, `0 ≤ q ≤ 1` and `a ≥ 0`.
The exponent `L − D * j` is ℕ (truncated) subtraction on purpose: it is the paper's
`max{0, L − Dj}`. -/
lemma inner_claim (L D : ℕ) (hD : 1 ≤ D) {q a : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha0 : 0 ≤ a) :
    ∑ j ∈ range (L + 1), (L.choose j : ℝ) * q ^ j * a ^ (L - D * j) ≤
      (a + 4 * q ^ (1 / (D : ℝ))) ^ L := by
  set y := q ^ (1 / (D : ℝ)) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hq0 _
  have hy1 : y ≤ 1 := Real.rpow_le_one hq0 hq1 (by positivity)
  have hyD : y ^ D = q := by rw [hy, one_div, Real.rpow_inv_natCast_pow hq0 (by omega)]
  have hqj : ∀ j, q ^ j = y ^ (D * j) := fun j => by rw [pow_mul, hyD]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  rw [← sum_filter_add_sum_filter_not (range (L + 1)) (fun j => D * j ≤ L)]
  have hA : ∑ j ∈ range (L + 1) with D * j ≤ L, (L.choose j : ℝ) * q ^ j * a ^ (L - D * j) ≤
      (a + 2 * y) ^ L := by
    calc _ ≤ ∑ j ∈ range (L + 1) with D * j ≤ L,
          (L.choose (D * j) : ℝ) * (2 * y) ^ (D * j) * a ^ (L - D * j) := by
          apply sum_le_sum
          intro j hj
          rw [mem_filter] at hj
          rw [hqj, mul_pow, ← mul_assoc]
          gcongr
          exact_mod_cast choose_le_choose_mul_two_pow hD hj.2
      _ = ∑ m ∈ ((range (L + 1)).filter (fun j => D * j ≤ L)).image (fun j => D * j),
          (L.choose m : ℝ) * (2 * y) ^ m * a ^ (L - m) := by
          rw [sum_image]
          intro x _ z _ h
          exact Nat.eq_of_mul_eq_mul_left (by omega) h
      _ ≤ ∑ m ∈ range (L + 1), (L.choose m : ℝ) * (2 * y) ^ m * a ^ (L - m) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro m hm
            simp only [mem_image, mem_filter, mem_range] at hm ⊢
            obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hm
            omega
          · intro m _ _
            positivity
      _ = (a + 2 * y) ^ L := by
          rw [add_comm a, add_pow]
          apply sum_congr rfl
          intro m _
          ring
  have hB : ∑ j ∈ range (L + 1) with ¬D * j ≤ L, (L.choose j : ℝ) * q ^ j * a ^ (L - D * j) ≤
      (2 * y) ^ L := by
    calc _ ≤ ∑ j ∈ range (L + 1) with ¬D * j ≤ L, (L.choose j : ℝ) * y ^ L := by
          apply sum_le_sum
          intro j hj
          rw [mem_filter] at hj
          rw [show L - D * j = 0 by omega, pow_zero, mul_one, hqj]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy0 hy1 (by omega))
            (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ range (L + 1), (L.choose j : ℝ) * y ^ L :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (2 * y) ^ L := by
          rw [← sum_mul, mul_pow]
          congr 1
          exact_mod_cast Nat.sum_range_choose L
  calc _ ≤ (a + 2 * y) ^ L + (2 * y) ^ L := add_le_add hA hB
    _ ≤ (a + 2 * y + 2 * y) ^ L := pow_add_pow_le (by positivity) (by positivity) (by omega)
    _ = (a + 4 * y) ^ L := by ring

/-- One coordinate of the factorized recurrence:
`Σ_{u, v ≤ L} C(L, u) C(L − u, v) p^u q^v a^{max{0, L − u − Dv}} ≤ (p + a + 8 q^{1/D})^L`.
The exponent uses ℕ (truncated) subtraction on purpose (the paper's `max{0, ·}`). -/
lemma per_coord (L D : ℕ) (hD : 1 ≤ D) {p q a : ℝ} (hp : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha0 : 0 ≤ a) :
    ∑ u ∈ range (L + 1), ∑ v ∈ range (L + 1),
      (L.choose u : ℝ) * ((L - u).choose v : ℝ) * p ^ u * q ^ v * a ^ (L - u - D * v) ≤
      (p + a + 8 * q ^ (1 / (D : ℝ))) ^ L := by
  have hy0 : 0 ≤ q ^ (1 / (D : ℝ)) := Real.rpow_nonneg hq0 _
  calc _ ≤ ∑ u ∈ range (L + 1),
        (L.choose u : ℝ) * p ^ u * (a + 8 * q ^ (1 / (D : ℝ))) ^ (L - u) := by
        apply sum_le_sum
        intro u hu
        rw [mem_range] at hu
        have hinner : ∑ v ∈ range (L + 1), ((L - u).choose v : ℝ) * q ^ v * a ^ (L - u - D * v) ≤
            (a + 8 * q ^ (1 / (D : ℝ))) ^ (L - u) := by
          rw [← sum_subset (range_subset_range.2 (by omega : L - u + 1 ≤ L + 1))]
          · refine (inner_claim (L - u) D hD hq0 hq1 ha0).trans ?_
            gcongr
            norm_num
          · intro v _ hv
            rw [mem_range, not_lt] at hv
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]
        calc _ = (L.choose u : ℝ) * p ^ u *
              ∑ v ∈ range (L + 1), ((L - u).choose v : ℝ) * q ^ v * a ^ (L - u - D * v) := by
              rw [mul_sum]
              apply sum_congr rfl
              intro v _
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (p + a + 8 * q ^ (1 / (D : ℝ))) ^ L := by
        rw [add_assoc, add_pow]
        apply sum_congr rfl
        intro u _
        ring

end An

/-- [She13] Lemma 4.17. `ℓ t - i t - (d + 1) * j t` is ℕ (truncated) subtraction on purpose:
it is the paper's `max{0, ℓ_t − i_t − (d+1) j_t}`. The recurrence is stated for every family `M`
of upper bounds on the inner values, which is equivalent to the paper's maximum. -/
theorem recurrence_bound {n : ℕ} (A : ℕ → ℕ → (Fin n → ℕ) → ℝ) (p q : ℕ → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hA0 : ∀ k d ℓ, 0 ≤ A k d ℓ) (hA1 : ∀ k d ℓ, A k d ℓ ≤ 1)
    (hbase : ∀ d (ℓ : Fin n → ℕ), (∃ t, ℓ t ≠ 0) → A 1 d ℓ = 0)
    (hrec : ∀ k, 2 ≤ k → ∀ (d : ℕ) (ℓ : Fin n → ℕ) (M : (Fin n → ℕ) → (Fin n → ℕ) → ℝ),
      (∀ i j ℓ' : Fin n → ℕ, (∀ t, 2 * (ℓ t - i t - (d + 1) * j t) ≤ ℓ' t) →
        A (k - 1) (d + 1) ℓ' ≤ M i j) →
      A k d ℓ ^ 2 ≤ ∑ i ∈ Fintype.piFinset fun t => range (ℓ t + 1),
        ∑ j ∈ Fintype.piFinset fun t => range (ℓ t + 1),
          (∏ t, ((ℓ t).choose (i t) * (ℓ t - i t).choose (j t) : ℝ) * p k ^ i t * q k ^ j t) *
            M i j)
    {k : ℕ} (hk : 1 ≤ k) (d : ℕ) (ℓ : Fin n → ℕ) :
    A k d ℓ ^ 2 ≤ (∑ i ∈ Icc 1 k, p i +
      8 * ∑ i ∈ Icc 1 k, q i ^ (1 / ((d : ℝ) + k - i + 1))) ^ ∑ t, ℓ t := by
  have hbase_nonneg : ∀ k d : ℕ, 0 ≤ ∑ i ∈ Icc 1 k, p i +
      8 * ∑ i ∈ Icc 1 k, q i ^ (1 / ((d : ℝ) + k - i + 1)) := by
    intro k d
    have h1 : 0 ≤ ∑ i ∈ Icc 1 k, p i := sum_nonneg fun i _ => (hp i).le
    have h2 : 0 ≤ ∑ i ∈ Icc 1 k, q i ^ (1 / ((d : ℝ) + k - i + 1)) :=
      sum_nonneg fun i _ => Real.rpow_nonneg (hq i).le _
    linarith
  induction k, hk using Nat.le_induction generalizing d ℓ with
  | base =>
    by_cases h : ∃ t, ℓ t ≠ 0
    · rw [hbase d ℓ h, sq, mul_zero]
      exact pow_nonneg (hbase_nonneg 1 d) _
    · push Not at h
      have h0 : ∑ t, ℓ t = 0 := sum_eq_zero fun t _ => h t
      rw [h0, pow_zero]
      nlinarith [hA0 1 d ℓ, hA1 1 d ℓ]
  | succ k hk ih =>
    set a : ℝ := ∑ i ∈ Icc 1 k, p i +
      8 * ∑ i ∈ Icc 1 k, q i ^ (1 / (((d + 1 : ℕ) : ℝ) + k - i + 1)) with ha_def
    set y : ℝ := q (k + 1) ^ (1 / ((d + 1 : ℕ) : ℝ)) with hy_def
    have ha0 : 0 ≤ a := hbase_nonneg k (d + 1)
    have hy0 : 0 ≤ y := Real.rpow_nonneg (hq _).le _
    have hsplit : ∑ i ∈ Icc 1 (k + 1), p i +
        8 * ∑ i ∈ Icc 1 (k + 1), q i ^ (1 / ((d : ℝ) + ↑(k + 1) - i + 1)) =
        p (k + 1) + a + 8 * y := by
      have e1 : ∀ i ∈ Icc 1 k, q i ^ (1 / ((d : ℝ) + ↑(k + 1) - i + 1)) =
          q i ^ (1 / (((d + 1 : ℕ) : ℝ) + k - i + 1)) := by
        intro i _
        congr 2
        push_cast
        ring
      have e2 : q (k + 1) ^ (1 / ((d : ℝ) + ↑(k + 1) - ↑(k + 1) + 1)) = y := by
        rw [hy_def]
        congr 2
        push_cast
        ring
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_congr rfl e1, e2, ha_def]
      ring
    rw [hsplit]
    by_cases hb1 : 1 ≤ p (k + 1) + a + 8 * y
    · calc A (k + 1) d ℓ ^ 2 ≤ 1 := by nlinarith [hA0 (k + 1) d ℓ, hA1 (k + 1) d ℓ]
        _ ≤ _ := one_le_pow₀ hb1
    push Not at hb1
    have hpk := hp (k + 1)
    have ha1 : a < 1 := by linarith
    have hq1 : q (k + 1) ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have : 1 ≤ y := Real.one_le_rpow hcon.le (by positivity)
      linarith
    -- the family of upper bounds `M i j = a ^ Σ_t (ℓ_t − i_t − (d+1) j_t)`
    have hM : ∀ i j ℓ' : Fin n → ℕ, (∀ t, 2 * (ℓ t - i t - (d + 1) * j t) ≤ ℓ' t) →
        A (k + 1 - 1) (d + 1) ℓ' ≤ a ^ (∑ t, (ℓ t - i t - (d + 1) * j t)) := by
      intro i j ℓ' hℓ'
      rw [Nat.add_sub_cancel]
      have h1 := ih (d + 1) ℓ'
      have h2 : a ^ (∑ t, ℓ' t) ≤ (a ^ (∑ t, (ℓ t - i t - (d + 1) * j t))) ^ 2 := by
        rw [← pow_mul]
        apply pow_le_pow_of_le_one ha0 ha1.le
        rw [sum_mul]
        apply sum_le_sum
        intro t _
        linarith [hℓ' t]
      exact (pow_le_pow_iff_left₀ (hA0 _ _ _) (by positivity) two_ne_zero).1 (h1.trans h2)
    have hr := hrec (k + 1) (by omega) d ℓ _ hM
    refine hr.trans ?_
    have hfact : ∑ i ∈ Fintype.piFinset (fun t => range (ℓ t + 1)),
        ∑ j ∈ Fintype.piFinset (fun t => range (ℓ t + 1)),
          (∏ t, ((ℓ t).choose (i t) * (ℓ t - i t).choose (j t) : ℝ) *
            p (k + 1) ^ i t * q (k + 1) ^ j t) * a ^ (∑ t, (ℓ t - i t - (d + 1) * j t)) =
        ∏ t, ∑ u ∈ range (ℓ t + 1), ∑ v ∈ range (ℓ t + 1),
          ((ℓ t).choose u : ℝ) * ((ℓ t - u).choose v : ℝ) * p (k + 1) ^ u * q (k + 1) ^ v *
            a ^ (ℓ t - u - (d + 1) * v) := by
      rw [prod_univ_sum]
      apply sum_congr rfl
      intro i _
      rw [prod_univ_sum]
      apply sum_congr rfl
      intro j _
      rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    rw [hfact, ← prod_pow_eq_pow_sum]
    apply prod_le_prod₀
    · intro t _
      apply sum_nonneg
      intro u _
      apply sum_nonneg
      intro v _
      have := hq (k + 1)
      positivity
    · intro t _
      exact An.per_coord (ℓ t) (d + 1) (by omega) hpk.le (hq _).le hq1 ha0

/-! ### Real estimates for [She13] Theorem 4.18 -/

/-- For [She13] Theorem 4.18: `∏_{i ≤ k} (1 − (3/4)^i) ≥ 1/100` (the infinite product is
`≈ 0.0155`). -/
theorem one_div_hundred_le_prod (k : ℕ) :
    (1 : ℝ) / 100 ≤ ∏ i ∈ Icc 1 k, (1 - (3 / 4 : ℝ) ^ i) := by
  set P : ℕ → ℝ := fun k => ∏ i ∈ Icc 1 k, (1 - (3 / 4 : ℝ) ^ i) with hP
  have hfac : ∀ i : ℕ, 0 ≤ 1 - (3 / 4 : ℝ) ^ i ∧ 1 - (3 / 4 : ℝ) ^ i ≤ 1 := by
    intro i
    constructor
    · have : (3 / 4 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · have : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ i := by positivity
      linarith
  have hsucc : ∀ k, P (k + 1) = P k * (1 - (3 / 4 : ℝ) ^ (k + 1)) := by
    intro k
    simp only [hP]
    rw [prod_Icc_succ_top (by omega)]
  have hnonneg : ∀ k, 0 ≤ P k := fun k => prod_nonneg fun i _ => (hfac i).1
  have hanti : Antitone P := antitone_nat_of_succ_le fun k => by
    rw [hsucc]
    exact mul_le_of_le_one_right (hnonneg k) (hfac _).2
  have h6 : P 6 = 7 * 37 * 175 * 781 * 3367 / 4 ^ 21 := by
    simp only [hP]
    rw [show Icc 1 6 = {1, 2, 3, 4, 5, 6} by rfl]
    norm_num
  -- the invariant `P k ≥ 1/100 + (8/100) (3/4)^k` for `k ≥ 6`
  have hinv : ∀ k, 6 ≤ k → (1 : ℝ) / 100 + 8 / 100 * (3 / 4 : ℝ) ^ k ≤ P k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [h6]
      norm_num
    | succ k hk ih =>
      rw [hsucc]
      set X : ℝ := (3 / 4 : ℝ) ^ k with hX
      have hX0 : 0 ≤ X := by positivity
      have hX6 : X ≤ (3 / 4 : ℝ) ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      have hX6' : X ≤ 729 / 4096 := by norm_num at hX6; linarith
      rw [pow_succ, ← hX]
      have hf : 0 ≤ 1 - X * (3 / 4) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right ih hf]
  rcases le_or_gt k 6 with hk | hk
  · calc (1 : ℝ) / 100 ≤ 1 / 100 + 8 / 100 * (3 / 4 : ℝ) ^ 6 := by norm_num
      _ ≤ P 6 := hinv 6 le_rfl
      _ ≤ P k := hanti hk
  · calc (1 : ℝ) / 100 ≤ 1 / 100 + 8 / 100 * (3 / 4 : ℝ) ^ k := by
          have : (0 : ℝ) ≤ 8 / 100 * (3 / 4 : ℝ) ^ k := by positivity
          linarith
      _ ≤ P k := hinv k hk.le

/-- For [She13] Theorem 4.18: `(2eD)^{1/D} ≤ 2e` for `D ≥ 1`. -/
theorem two_exp_mul_rpow_le {D : ℝ} (hD : 1 ≤ D) :
    (2 * Real.exp 1 * D) ^ (1 / D) ≤ 2 * Real.exp 1 := by
  have he : 0 < 2 * Real.exp 1 := by positivity
  have hlog : 1 ≤ Real.log (2 * Real.exp 1) := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hDle : D ≤ (2 * Real.exp 1) ^ (D - 1) := by
    rw [Real.rpow_def_of_pos he]
    have := Real.add_one_le_exp (Real.log (2 * Real.exp 1) * (D - 1))
    nlinarith
  have hpow : 2 * Real.exp 1 * D ≤ (2 * Real.exp 1) ^ D := by
    calc 2 * Real.exp 1 * D ≤ 2 * Real.exp 1 * (2 * Real.exp 1) ^ (D - 1) := by gcongr
      _ = (2 * Real.exp 1) ^ (D - 1 + 1) := by rw [Real.rpow_add_one he.ne', mul_comm]
      _ = (2 * Real.exp 1) ^ D := by rw [sub_add_cancel]
  calc (2 * Real.exp 1 * D) ^ (1 / D) ≤ ((2 * Real.exp 1) ^ D) ^ (1 / D) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = 2 * Real.exp 1 := by
        rw [← Real.rpow_mul he.le, mul_one_div_cancel (by positivity), Real.rpow_one]

/-- For [She13] Corollary 4.19: `sup_{y ≥ 0} √y e^{−y/(2C)} = √(C/e)`. -/
theorem sqrt_mul_exp_neg_le {y C : ℝ} (hy : 0 ≤ y) (hC : 0 < C) :
    Real.sqrt y * Real.exp (-y / (2 * C)) ≤ Real.sqrt (C / Real.exp 1) := by
  have h1 : y ≤ C * Real.exp (y / C - 1) := by
    have := Real.add_one_le_exp (y / C - 1)
    have h' : y / C ≤ Real.exp (y / C - 1) := by linarith
    calc y = C * (y / C) := by field_simp
      _ ≤ C * Real.exp (y / C - 1) := by gcongr
  have h2 : y * Real.exp (-y / C) ≤ C / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1)]
    calc y * Real.exp (-y / C) * Real.exp 1 = y * Real.exp (1 - y / C) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ C * Real.exp (y / C - 1) * Real.exp (1 - y / C) := by gcongr
      _ = C := by
          rw [mul_assoc, ← Real.exp_add, show y / C - 1 + (1 - y / C) = 0 by ring, Real.exp_zero,
            mul_one]
  have h3 : Real.exp (-y / C) = Real.exp (-y / (2 * C)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
    ring
  calc Real.sqrt y * Real.exp (-y / (2 * C)) =
        Real.sqrt y * Real.sqrt (Real.exp (-y / C)) := by
        rw [h3, Real.sqrt_sq (Real.exp_pos _).le]
    _ = Real.sqrt (y * Real.exp (-y / C)) := (Real.sqrt_mul hy _).symm
    _ ≤ Real.sqrt (C / Real.exp 1) := Real.sqrt_le_sqrt h2

end CommunicationComplexity.NOF.DisjRand
