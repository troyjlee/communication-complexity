import CommunicationComplexity.NOF.DisjRand.Interfaces
import CommunicationComplexity.NOF.DisjRand.QuarterMass
import CommunicationComplexity.NOF.Disjointness

/-!
# [She12]'s randomized bound `Ω((n / 4^k)^{1/4})` for disjointness

Stage A of `NOF_DISJ_RAND_PLAN.md` (§4, Stage A): **every public-coin `k`-party
number-on-the-forehead protocol for disjointness on `n` bits with error `1/3` costs
`Ω((n / 4^k)^{1/4})` bits** ([She12] A. Sherstov, *The multiparty communication complexity of set
disjointness*, STOC 2012). The proof is unconditional; it combines three results the library
already proves:

* the block discrepancy bound `disjBlockDiscBound` ([She12] Theorem 4.2; [RY15] A. Rao and
  A. Yehudayoff, *Simplified lower bounds on the multiparty communication complexity of
  disjointness*, CCC 2015, Appendix B), through the sub-block and mass bounds of
  `NOF/DisjRand/QuarterMass.lean`;
* the dual witness for `OR_m` (`orDualWitness`);
* the generalized discrepancy method (`nofGeneralizedDiscrepancy`).

[She13] (Corollary 4.19) is not used; it gives the stronger `Ω(√n / (k 2^k))` of
`NofDisjRandLowerBound`.

## Layout

`nofDisj (p + 1) n` is relabeled to players `Option (Fin p)` (`DisjDet.Lower.relDisj`), and the
input universe `Fin n` holds `m` blocks of length `ℓ = L²` (`DisjDet.Lower.block`) with padding
`false` for every player, exactly as in `NOF/DisjDet/LowerBound.lean`. On the valid inputs
`V = DisjDet.Lower.valid p n ℓ m` (one common element of the constrained players per block), the
`p + 1` sets intersect exactly when some block meets (`meetBits`), so the answer is
`¬ OR(meetBits x)`.

## The witness (`quarterWitness`)

Let `ψ` be the dual witness for `OR_m` at error `2/5` and degree `D = ⌊√m / 30⌋₊`, normalized to
`Σ |ψ| = 1`; it is orthogonal to every character of degree `≤ D` and has
`Σ_z ψ(z) sgn(OR z) ≥ 4/5`. Then `Ψ(x) = −2^m ψ(meetBits x) / |V|` on `V`, `0` off `V`.
* `Σ |Ψ| = Σ |ψ| = 1` (`sum_abs_quarterWitness`) and
  `Σ Ψ · sgn(DISJ) = Σ_z ψ(z) sgn(OR z) ≥ 4/5` (`sum_quarterWitness_mul_sgn`): the meeting bits
  are uniform on `V` (`two_pow_mul_sum_meetBits`), and the answer is `¬ OR(meetBits x)` on `V`.
* `|cylMass Ψ C| ≤ 2^{−D}` on every cylinder intersection when `8 ε m ≤ D` with
  `ε = (2^p − 1) / L` (`abs_cylMass_quarterWitness_le`), from the mass bound
  `two_pow_mul_abs_sum_le` and the tail bound `sum_tail_le`.

## Parameters and the bound

* For `j ≥ 1`: `m = 900 j²` blocks (`blockCount`, so `D = j`) of side `L = 7200 · 2^p · j`
  (`blockSide`), so `8 ε m ≤ (2^p − 1) j / 2^p ≤ j` (`tail_param`) and
  `m L² = 60⁶ 4^p j⁴` (`blockCount_mul_blockSide_sq`).
* `le_add_two`: if `60⁶ 4^p j⁴ ≤ n`, generalized discrepancy at error `ε ≤ 1/3` gives
  `4/5 − 2/3 ≤ 2^c 2^{−j}`, so `j ≤ c + 2`.
* `lowerBound_explicit`: with `Y = (n / 4^k)^{1/4}` and `j = ⌊Y / 500⌋₊`, `60⁶ 4^p j⁴ ≤ n`
  (since `60⁶ ≤ 500⁴`), so `Y / 500 − 3 ≤ c`. When `j = 0` the bound is negative. The real power
  appears only here, with a nonnegative base.
* `nofDisjQuarterLowerBound : NofDisjQuarterLowerBound` with `c₀ = 1/500` and `C₀ = 3`.

Departure from the plan's route: the tail `Σ_{s > D} C(m, s) ε^s` is bounded by a Chernoff-type
estimate (`(1 + 4ε)^m ≤ e^{4εm}`) instead of `C(m, s) ≤ (e m / s)^s`, and the block length is a
perfect square `L²`, so that `ε = (2^p − 1) / L` needs no square root.

Helpers live in the namespace `DisjRand.Quarter`. Every division is by a quantity proved
positive.
-/

namespace CommunicationComplexity.NOF.DisjRand.Quarter

open CommunicationComplexity Finset DisjDet
open scoped BigOperators

/-! ### The witness on the block layout -/

section Witness

variable {p n L m : ℕ}

/-- **The witness** `Ψ(x) = −2^m ψ(meetBits x) / |V|` on the valid inputs `V` of `m` blocks of
length `L²` in `Fin n`, and `0` off `V`. It is used only where `|V| > 0`
(`DisjDet.Lower.card_valid_pos`). -/
noncomputable def quarterWitness (p n L m : ℕ) (ψ : (Fin m → Bool) → ℝ) (x : Inp p (Fin n)) :
    ℝ :=
  -(2 ^ m / ((Lower.valid p n (L ^ 2) m).card : ℝ)) *
    if x ∈ Lower.valid p n (L ^ 2) m then ψ (meetBits (Lower.block n (L ^ 2) m) x) else 0

theorem quarterWitness_def (p n L m : ℕ) (ψ : (Fin m → Bool) → ℝ) (x : Inp p (Fin n)) :
    quarterWitness p n L m ψ x = -(2 ^ m / ((Lower.valid p n (L ^ 2) m).card : ℝ)) *
      if x ∈ Lower.valid p n (L ^ 2) m then ψ (meetBits (Lower.block n (L ^ 2) m) x) else 0 :=
  rfl

/-- `|V| > 0` for `p ≥ 1` and `L ≥ 1`. -/
theorem card_valid_pos (hp : 1 ≤ p) (hL : 1 ≤ L) (h : m * L ^ 2 ≤ n) :
    (0 : ℝ) < (Lower.valid p n (L ^ 2) m).card := by
  exact_mod_cast Lower.card_valid_pos hp (Nat.one_le_pow _ _ hL) h

/-- The meeting bits are uniform on the valid inputs of the layout:
`2^m Σ_{x ∈ V} g(meetBits x) = |V| Σ_z g(z)`. -/
theorem two_pow_mul_sum_valid (g : (Fin m → Bool) → ℝ) :
    2 ^ m * ∑ x ∈ Lower.valid p n (L ^ 2) m, g (meetBits (Lower.block n (L ^ 2) m) x) =
      ((Lower.valid p n (L ^ 2) m).card : ℝ) * ∑ z, g z := by
  have h := two_pow_mul_sum_meetBits (Lower.pairwise_disjoint_block n (L ^ 2) m)
    (fun _ _ => false : Inp p (Fin n)) g
  rwa [Fintype.card_fin] at h

/-- `Σ |Ψ| = Σ |ψ|`. -/
theorem sum_abs_quarterWitness (hp : 1 ≤ p) (hL : 1 ≤ L) (h : m * L ^ 2 ≤ n)
    (ψ : (Fin m → Bool) → ℝ) : ∑ x, |quarterWitness p n L m ψ x| = ∑ z, |ψ z| := by
  have hV := card_valid_pos hp hL h
  have h1 : ∀ x : Inp p (Fin n), |quarterWitness p n L m ψ x| =
      2 ^ m / ((Lower.valid p n (L ^ 2) m).card : ℝ) *
        if x ∈ Lower.valid p n (L ^ 2) m then
          |ψ (meetBits (Lower.block n (L ^ 2) m) x)| else 0 := by
    intro x
    rw [quarterWitness, abs_mul, abs_neg, abs_div, abs_pow, abs_two, abs_of_pos hV]
    by_cases hx : x ∈ Lower.valid p n (L ^ 2) m
    · rw [ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx, abs_zero]
  rw [sum_congr rfl fun x _ => h1 x, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter,
    div_mul_eq_mul_div, two_pow_mul_sum_valid fun z => |ψ z|]
  field_simp

/-- In signs, "every block is disjoint" is `¬ OR` of the meeting bits (for any decidability
instance on the left). -/
theorem sgn_forall_not_meet {U : Type} (B : Fin m → Finset U) (x : Inp p U)
    {d : Decidable (∀ t, ¬ ∃ u ∈ B t, ∀ j, x j u = true)} :
    sgn (@decide _ d) = -sgn (decide (∃ t, meetBits B x t = true)) := by
  by_cases h : ∃ t, ∃ u ∈ B t, ∀ j, x j u = true
  · have h1 : ¬ ∀ t, ¬ ∃ u ∈ B t, ∀ j, x j u = true := fun h' => h.elim h'
    have h2 : ∃ t, meetBits B x t = true := h.imp fun t ht => decide_eq_true ht
    rw [decide_eq_false h1, decide_eq_true h2]
    norm_num [sgn]
  · have h1 : ∀ t, ¬ ∃ u ∈ B t, ∀ j, x j u = true := fun t ht => h ⟨t, ht⟩
    have h2 : ¬ ∃ t, meetBits B x t = true := fun ⟨t, ht⟩ => h ⟨t, of_decide_eq_true ht⟩
    rw [decide_eq_true h1, decide_eq_false h2]
    norm_num [sgn]

/-- **The correlation**: `Σ Ψ · sgn(DISJ) = Σ_z ψ(z) sgn(OR z)`, for the relabeled disjointness
`DisjDet.Lower.relDisj p n`. -/
theorem sum_quarterWitness_mul_sgn (hp : 1 ≤ p) (hL : 1 ≤ L) (h : m * L ^ 2 ≤ n)
    (ψ : (Fin m → Bool) → ℝ) :
    ∑ x, quarterWitness p n L m ψ x * sgn ((Lower.relDisj p n).value x) =
      ∑ z, ψ z * sgn (decide (∃ t, z t = true)) := by
  have hV := card_valid_pos hp hL h
  have h1 : ∀ x : Inp p (Fin n),
      quarterWitness p n L m ψ x * sgn ((Lower.relDisj p n).value x) =
        2 ^ m / ((Lower.valid p n (L ^ 2) m).card : ℝ) *
          if x ∈ Lower.valid p n (L ^ 2) m then
            ψ (meetBits (Lower.block n (L ^ 2) m) x) *
              sgn (decide (∃ t, meetBits (Lower.block n (L ^ 2) m) x t = true)) else 0 := by
    intro x
    rw [quarterWitness]
    by_cases hx : x ∈ Lower.valid p n (L ^ 2) m
    · rw [ite_eq_left hx, ite_eq_left hx, Lower.relDisj_value_of_mem hx, sgn_forall_not_meet]
      ring
    · rw [ite_eq_right hx, ite_eq_right hx]
      ring
  rw [sum_congr rfl fun x _ => h1 x, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter,
    div_mul_eq_mul_div,
    two_pow_mul_sum_valid fun z => ψ z * sgn (decide (∃ t, z t = true))]
  field_simp

/-- The mass of `Ψ` on `C` is `−2^m / |V|` times `Σ_{x ∈ V} 1_C(x) ψ(meetBits x)`. -/
theorem cylMass_quarterWitness (ψ : (Fin m → Bool) → ℝ) (C : Set (Inp p (Fin n))) :
    cylMass (quarterWitness p n L m ψ) C =
      -(2 ^ m / ((Lower.valid p n (L ^ 2) m).card : ℝ)) *
        ∑ x ∈ Lower.valid p n (L ^ 2) m,
          C.indicator (fun x => ψ (meetBits (Lower.block n (L ^ 2) m) x)) x := by
  have h1 : ∀ x : Inp p (Fin n), C.indicator (quarterWitness p n L m ψ) x =
      -(2 ^ m / ((Lower.valid p n (L ^ 2) m).card : ℝ)) *
        if x ∈ Lower.valid p n (L ^ 2) m then
          C.indicator (fun x => ψ (meetBits (Lower.block n (L ^ 2) m) x)) x else 0 := by
    intro x
    by_cases hC : x ∈ C
    · rw [Set.indicator_of_mem hC, quarterWitness]
      by_cases hx : x ∈ Lower.valid p n (L ^ 2) m
      · rw [ite_eq_left hx, ite_eq_left hx, Set.indicator_of_mem hC]
      · rw [ite_eq_right hx, ite_eq_right hx]
    · rw [Set.indicator_of_notMem hC, Set.indicator_of_notMem hC, ite_self, mul_zero]
  rw [cylMass_def, sum_congr rfl fun x _ => h1 x, ← mul_sum, ← sum_filter, filter_mem_eq_inter,
    univ_inter]

/-- **The mass bound for the witness**: if `Σ |ψ| = 1`, `ψ` is orthogonal to the characters of
degree `≤ D`, and `8 ε m ≤ D` with `ε = (2^p − 1) / L`, then `|cylMass Ψ C| ≤ 2^{−D}` on every
cylinder intersection `C`. -/
theorem abs_cylMass_quarterWitness_le {D : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L) (h : m * L ^ 2 ≤ n)
    (ψ : (Fin m → Bool) → ℝ) (hψ : ∑ z, |ψ z| = 1)
    (horth : ∀ T : Finset (Fin m), T.card ≤ D → ∑ z, ψ z * chi T z = 0)
    (htail : 8 * (((2 : ℝ) ^ p - 1) / L) * m ≤ D) (C : Set (Inp p (Fin n)))
    (hC : IsCylIntersection C) :
    |cylMass (quarterWitness p n L m ψ) C| ≤ 1 / 2 ^ D := by
  have hV := card_valid_pos hp hL h
  have hmass := two_pow_mul_abs_sum_le (Lower.pairwise_disjoint_block n (L ^ 2) m) hL
    (Lower.card_block h) (fun _ _ => false : Inp p (Fin n)) ψ hψ horth C hC
  have htail' := sum_tail_le (m := m) (D := D)
    (div_nonneg (two_pow_sub_one_nonneg p) (Nat.cast_nonneg L)) htail
  rw [cylMass_quarterWitness, abs_mul, abs_neg, abs_div, abs_pow, abs_two, abs_of_pos hV,
    div_mul_eq_mul_div, div_le_iff₀ hV]
  calc 2 ^ m * |∑ x ∈ Lower.valid p n (L ^ 2) m,
        C.indicator (fun x => ψ (meetBits (Lower.block n (L ^ 2) m) x)) x| ≤
      ((Lower.valid p n (L ^ 2) m).card : ℝ) * ∑ T : Finset (Fin m),
        if D < T.card then (((2 : ℝ) ^ p - 1) / L) ^ T.card else 0 := hmass
    _ ≤ ((Lower.valid p n (L ^ 2) m).card : ℝ) * (1 / 2 ^ D) :=
        mul_le_mul_of_nonneg_left htail' hV.le
    _ = 1 / 2 ^ D * (Lower.valid p n (L ^ 2) m).card := mul_comm _ _

end Witness

/-! ### Parameters -/

/-- **The number of blocks** `m = 900 j²`, so that the dual witness for `OR_m` at error `2/5`
has degree `⌊√m / 30⌋₊ = j` (`degree_blockCount`). -/
def blockCount (j : ℕ) : ℕ := 900 * j ^ 2

/-- **The block side** `L = 7200 · 2^p · j`; the blocks have length `L²`. -/
def blockSide (p j : ℕ) : ℕ := 7200 * 2 ^ p * j

theorem blockCount_def (j : ℕ) : blockCount j = 900 * j ^ 2 :=
  rfl

theorem blockSide_def (p j : ℕ) : blockSide p j = 7200 * 2 ^ p * j :=
  rfl

/-- The degree of the dual witness for `OR_m` at `m = 900 j²` is `j`. -/
theorem degree_blockCount (j : ℕ) : ⌊Real.sqrt (blockCount j : ℝ) / 30⌋₊ = j :=
  Disj.floor_sqrt_nine_hundred j

/-- `m L² = 60⁶ 4^p j⁴`. -/
theorem blockCount_mul_blockSide_sq (p j : ℕ) :
    blockCount j * blockSide p j ^ 2 = 60 ^ 6 * 4 ^ p * j ^ 4 := by
  rw [blockCount, blockSide, show (4 : ℕ) ^ p = (2 ^ p) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  ring

/-- **The parameter choice** (plan Stage A, step 5): with `m = 900 j²` and `L = 7200 · 2^p · j`,
`8 ε m ≤ j` for `ε = (2^p − 1) / L`; indeed `8 ε m = (2^p − 1) j / 2^p`. -/
theorem tail_param (p : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    8 * (((2 : ℝ) ^ p - 1) / (blockSide p j : ℝ)) * (blockCount j : ℝ) ≤ j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h2 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have hL : (0 : ℝ) < (blockSide p j : ℝ) := by
    rw [blockSide]
    push_cast
    positivity
  rw [show 8 * (((2 : ℝ) ^ p - 1) / (blockSide p j : ℝ)) * (blockCount j : ℝ) =
    8 * ((2 : ℝ) ^ p - 1) * (blockCount j : ℝ) / (blockSide p j : ℝ) by ring,
    div_le_iff₀ hL, blockSide, blockCount]
  push_cast
  nlinarith [sq_nonneg (j : ℝ)]

/-! ### The bound -/

/-- `j ≥ 1` gives at least one block. -/
theorem one_le_blockCount {j : ℕ} (hj : 1 ≤ j) : 1 ≤ blockCount j := by
  rw [blockCount]
  have : 1 ≤ j ^ 2 := Nat.one_le_pow _ _ hj
  omega

/-- `j ≥ 1` gives a nonempty block. -/
theorem one_le_blockSide (p : ℕ) {j : ℕ} (hj : 1 ≤ j) : 1 ≤ blockSide p j := by
  rw [blockSide]
  have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ p * j := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [mul_assoc]
  omega

/-- **The lower bound for `m = 900 j²` blocks** ([She12]; plan Stage A, step 6). For `p ≥ 1`,
`j ≥ 1` and `60⁶ 4^p j⁴ ≤ n`, a public-coin protocol for `nofDisj (p + 1) n` of cost `c` and error
`ε ≤ 1/3` has `j ≤ c + 2`: generalized discrepancy with the witness `quarterWitness` gives
`4/5 − 2ε ≤ 2^c 2^{−j}`. -/
theorem le_add_two {p n j c : ℕ} {ε : ℝ} (hp : 1 ≤ p) (hj : 1 ≤ j)
    (hn : 60 ^ 6 * 4 ^ p * j ^ 4 ≤ n) (hε : ε ≤ 1 / 3)
    (h : HasNOFPublicCoinProtocol (nofDisj (p + 1) n) ε c) : j ≤ c + 2 := by
  have hmn : blockCount j * blockSide p j ^ 2 ≤ n := by
    rw [blockCount_mul_blockSide_sq]
    exact hn
  have hm1 := one_le_blockCount hj
  have hL1 := one_le_blockSide p hj
  -- The dual witness for `OR_m` at error `2/5`, of degree `j`, normalized.
  have hW' := orDualWitness (blockCount j) (2 / 5) hm1 (by norm_num) (by norm_num)
  rw [Disj.degree_two_fifths, degree_blockCount] at hW'
  obtain ⟨W⟩ := hW'
  set S := ∑ z, |W.ψ z| with hS
  have hcor := sum_mul_sgn_or_of_dualWitness W
  have hle : ∑ z, W.ψ z * sgn (decide (∃ t, z t = true)) ≤ S :=
    sum_le_sum fun z _ => Disj.mul_sgn_le_abs _ _
  have hSpos : 0 < S := by linarith
  set ψ : (Fin (blockCount j) → Bool) → ℝ := fun z => W.ψ z / S with hψ
  have hψ1 : ∑ z, |ψ z| = 1 := by
    simp only [hψ, abs_div, abs_of_pos hSpos, ← sum_div, ← hS]
    exact div_self hSpos.ne'
  have horth : ∀ T : Finset (Fin (blockCount j)), T.card ≤ j → ∑ z, ψ z * chi T z = 0 := by
    intro T hT
    simp only [hψ, div_mul_eq_mul_div, ← sum_div, sum_mul_chi_eq_zero_of_dualWitness W T hT,
      zero_div]
  have hψcor : (4 / 5 : ℝ) ≤ ∑ z, ψ z * sgn (decide (∃ t, z t = true)) := by
    simp only [hψ, div_mul_eq_mul_div, ← sum_div]
    rw [le_div_iff₀ hSpos]
    linarith
  -- Generalized discrepancy.
  have key := nofGeneralizedDiscrepancy (Lower.relDisj p n)
    (quarterWitness p n (blockSide p j) (blockCount j) ψ) (4 / 5) (1 / 2 ^ j) ε c
    (fun _ _ => trivial) ((sum_abs_quarterWitness hp hL1 hmn ψ).trans hψ1)
    (by rw [sum_quarterWitness_mul_sgn hp hL1 hmn ψ]; exact hψcor)
    (fun C hC => abs_cylMass_quarterWitness_le hp hL1 hmn ψ hψ1 horth (tail_param p hj) C hC)
    ((hasNOFPublicCoinProtocol_relabel_iff _).mpr h)
  have hk : (2 : ℝ) / 15 * 2 ^ j ≤ 2 ^ c := by
    rw [mul_one_div] at key
    rw [← le_div_iff₀ (by positivity)]
    linarith
  have hlt : (2 : ℝ) ^ (j + 1) < 2 ^ (c + 4) := by
    rw [pow_succ, pow_add]
    have : (0 : ℝ) < 2 ^ c := by positivity
    nlinarith
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
  omega

/-- **[She12]'s bound with explicit constants**: for `k ≥ 2` and error `ε ≤ 1/3`, a public-coin
protocol for `nofDisj k n` of cost `c` has `(n / 4^k)^{1/4} / 500 − 3 ≤ c`. With
`Y = (n / 4^k)^{1/4}` and `j = ⌊Y / 500⌋₊ ≥ 1`, `60⁶ 4^{k−1} j⁴ ≤ 60⁶ n / 500⁴ ≤ n`, so
`le_add_two` gives `j ≤ c + 2`; for `j = 0` the left side is negative. -/
theorem lowerBound_explicit {k n c : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : ε ≤ 1 / 3)
    (h : HasNOFPublicCoinProtocol (nofDisj k n) ε c) :
    1 / 500 * ((n : ℝ) / 4 ^ k) ^ (1 / 4 : ℝ) - 3 ≤ c := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  have hp : 1 ≤ p := by omega
  have hnk : 0 ≤ (n : ℝ) / 4 ^ (p + 1) := by positivity
  set Y := ((n : ℝ) / 4 ^ (p + 1)) ^ (1 / 4 : ℝ) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hnk _
  have hY4 : Y ^ 4 = n / 4 ^ (p + 1) := by
    rw [← Real.rpow_natCast Y 4, hY, ← Real.rpow_mul hnk]
    norm_num
  set j := ⌊Y / 500⌋₊ with hj
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hlt : Y / 500 < j + 1 := Nat.lt_floor_add_one _
  rcases Nat.eq_zero_or_pos j with hj0 | hj1
  · rw [hj0, Nat.cast_zero, zero_add] at hlt
    linarith
  · have hjY : (j : ℝ) ≤ Y / 500 := Nat.floor_le (by positivity)
    have hn : 60 ^ 6 * 4 ^ p * j ^ 4 ≤ n := by
      have h4 : (j : ℝ) ^ 4 ≤ (Y / 500) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hjY 4
      have h4p : (4 : ℝ) ^ p ≤ 4 ^ (p + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4pos : (0 : ℝ) < 4 ^ (p + 1) := by positivity
      have hreal : ((60 ^ 6 * 4 ^ p * j ^ 4 : ℕ) : ℝ) ≤ n := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        calc (60 : ℝ) ^ 6 * 4 ^ p * j ^ 4 ≤ 60 ^ 6 * 4 ^ (p + 1) * (Y / 500) ^ 4 := by gcongr
          _ = 60 ^ 6 / 500 ^ 4 * (4 ^ (p + 1) * Y ^ 4) := by ring
          _ = 60 ^ 6 / 500 ^ 4 * n := by rw [hY4]; field_simp
          _ ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num)
      exact_mod_cast hreal
    have hjc : (j : ℝ) ≤ c + 2 := by exact_mod_cast le_add_two hp hj1 hn hε h
    linarith

end CommunicationComplexity.NOF.DisjRand.Quarter

namespace CommunicationComplexity.NOF

/-- **Sherstov's 2012 bound** ([She12]), the target statement of `NOF/DisjRand/Interfaces.lean`:
`R_{1/3}(DISJ_{k,n}) = Ω((n / 4^k)^{1/4})`. For `k ≥ 2` players and error `ε ≤ 1/3`, a public-coin
protocol of cost `c` for `nofDisj k n` has `c₀ (n / 4^k)^{1/4} − C₀ ≤ c` with `c₀ = 1/500` and
`C₀ = 3` (`DisjRand.Quarter.lowerBound_explicit`). Proved from `disjBlockDiscBound`,
`orDualWitness` and `nofGeneralizedDiscrepancy`, without hypotheses. -/
theorem nofDisjQuarterLowerBound : NofDisjQuarterLowerBound :=
  ⟨1 / 500, by norm_num, 3, fun _ _ _ _ hk hε h => DisjRand.Quarter.lowerBound_explicit hk hε h⟩

end CommunicationComplexity.NOF
