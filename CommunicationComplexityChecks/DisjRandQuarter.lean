import CommunicationComplexity

/-!
# Sanity checks for [She12]'s bound `Ω((n / 4^k)^{1/4})`

These examples test `NOF/DisjRand/QuarterMass.lean` and `NOF/DisjRand/Quarter.lean` (Stage A of
`NOF_DISJ_RAND_PLAN.md`):

* **sub-block correlations at the extremes**: at `T = ∅` the bound reads
  `(Σ_{x ∈ V} 1_C(x))² ≤ |V|²`; at `T = univ` it is exactly the inequality of
  `disjBlockDiscBound` (same left and right sides);
* **the meeting bits are uniform**: at `p = 1` and one block of `ℓ = 2` elements, `4` of the `8`
  valid configurations are disjoint (`decide`), for both values of the meeting bit; with two
  singleton blocks every bit vector is taken by exactly one of the `4` valid inputs (`decide`);
* **characters**: `chi_∅` of the meeting bits is the empty block sign `1`;
* **the tail** is `0` when `D ≥ m` (no set of more than `D` blocks), and `sum_tail_le` applies;
* **the parameters at `k = 2, 3`** (`p = 1, 2`, `j = 1`): `m = 900`, `L = 14400, 28800`,
  `D = ⌊√900 / 30⌋₊ = 1`, `8 ε m = 1/2, 3/4 ≤ 1`, and `m L² = 60⁶ 4^p`;
* **the bound at concrete sizes**: `le_add_two` at `k = 2`, `j = 3`, `n = 60⁶ · 4 · 3⁴` gives
  cost `≥ 1`; `lowerBound_explicit` at `k = 2`, `n = 16 · 2000⁴`, where `(n / 4^k)^{1/4} = 2000`,
  gives cost `≥ 1`; at `n = 0` the explicit bound is negative (the small cases are absorbed into
  `C₀ = 3`);
* **the hypotheses of `NofDisjQuarterLowerBound` are satisfiable**: the trivial protocol of cost
  `n + 1` for `nofDisj 2 16` is a public-coin protocol with error `0`, and the explicit bound
  applies to it.
-/

namespace CommunicationComplexityChecks.DisjRandQuarter

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjDet
  CommunicationComplexity.NOF.DisjRand.Quarter Finset
open scoped BigOperators

/-! ### Sub-block correlations at `T = ∅` and `T = univ` -/

/-- At `T = ∅` the block sign is `1`, so the sub-block bound reads `(Σ_{x ∈ V} 1_C(x))² ≤ |V|²`. -/
example {p : ℕ} {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp p U) (C : Set (Inp p U))
    (hC : IsCylIntersection C) :
    (∑ x ∈ validSet B y, C.indicator (fun _ => (1 : ℝ)) x) ^ 2 ≤
      ((validSet B y).card : ℝ) ^ 2 := by
  have h := subBlock_bound hB y ∅ C hC
  have hs : (blockSign (p := p) fun i : (∅ : Finset I) => B i) = fun _ => (1 : ℝ) := by
    funext x
    rw [blockSign_def]
    exact Fintype.prod_empty _
  rw [hs, prod_empty, card_empty, mul_zero, pow_zero, mul_one, mul_one] at h
  exact h

/-- At `T = univ` the sub-block bound has the same left and right sides as `disjBlockDiscBound`. -/
example {p : ℕ} {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] (B : I → Finset U)
    (y : Inp p U) (C : Set (Inp p U)) :
    ((∑ x ∈ validSet B y, C.indicator (blockSign fun i : (univ : Finset I) => B i) x) ^ 2 *
        ∏ i ∈ univ, ((B i).card : ℝ) =
      (∑ x ∈ validSet B y, C.indicator (blockSign B) x) ^ 2 * ∏ i, ((B i).card : ℝ)) ∧
    ((validSet B y).card : ℝ) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * (univ : Finset I).card) =
      ((validSet B y).card : ℝ) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * Fintype.card I) := by
  have hs : (blockSign (p := p) fun i : (univ : Finset I) => B i) = blockSign B := by
    funext x
    rw [blockSign_def, blockSign_def]
    exact prod_coe_sort univ fun i => if ∃ u ∈ B i, ∀ j, x j u = true then (1 : ℝ) else -1
  rw [hs, card_univ]
  exact ⟨rfl, rfl⟩

/-- So `disjBlockDiscBound` follows from the sub-block bound at `T = univ`. -/
example {p : ℕ} {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp p U) (C : Set (Inp p U))
    (hC : IsCylIntersection C) :
    (∑ x ∈ validSet B y, C.indicator (blockSign B) x) ^ 2 * ∏ i, ((B i).card : ℝ) ≤
      ((validSet B y).card : ℝ) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * Fintype.card I) := by
  have h := subBlock_bound hB y univ C hC
  have hs : (blockSign (p := p) fun i : (univ : Finset I) => B i) = blockSign B := by
    funext x
    rw [blockSign_def, blockSign_def]
    exact prod_coe_sort univ fun i => if ∃ u ∈ B i, ∀ j, x j u = true then (1 : ℝ) else -1
  rwa [hs, card_univ] at h

/-! ### The meeting bits are uniform -/

/-- One block of `2` elements with one constrained player: `8` valid configurations, `4` of them
disjoint. -/
example : (blockValid (univ : Finset (Fin 2)) : Finset (Inp 1 (Fin 2))).card = 8 ∧
    ((blockValid (univ : Finset (Fin 2)) : Finset (Inp 1 (Fin 2))).filter fun x =>
      ¬ ∃ u ∈ (univ : Finset (Fin 2)), ∀ j, x j u = true).card = 4 := by
  decide

/-- The same count for both values of the meeting bit (`two_mul_card_blockValid_meet`). -/
example (b : Bool) : ((blockValid (univ : Finset (Fin 2)) : Finset (Inp 1 (Fin 2))).filter fun x =>
    decide (∃ u ∈ (univ : Finset (Fin 2)), ∀ j, x j u = true) = b).card = 4 := by
  have h := two_mul_card_blockValid_meet (p := 1) (univ : Finset (Fin 2)) b
  have h8 : (blockValid (univ : Finset (Fin 2)) : Finset (Inp 1 (Fin 2))).card = 8 := by decide
  rw [h8] at h
  -- The lemma's filter uses a different (equal) decidability instance than the goal's.
  have key : ∀ a : ℕ, 2 * a = 8 → a = 4 := by omega
  convert key _ h

/-- Two singleton blocks with one constrained player: every bit vector of meeting bits is taken by
exactly one of the `4` valid inputs. -/
example : (validSet (fun i : Fin 2 => ({i} : Finset (Fin 2)))
      (fun _ _ => false : Inp 1 (Fin 2))).card = 4 ∧
    ∀ b : Fin 2 → Bool, ((validSet (fun i : Fin 2 => ({i} : Finset (Fin 2)))
      (fun _ _ => false : Inp 1 (Fin 2))).filter fun x =>
        meetBits (fun i : Fin 2 => ({i} : Finset (Fin 2))) x = b).card = 1 := by
  decide

/-- The general uniformity statement at those blocks: `2^2 · 1 = 4`. -/
example (b : Fin 2 → Bool) : 2 ^ Fintype.card (Fin 2) *
    ((validSet (fun i : Fin 2 => ({i} : Finset (Fin 2))) (fun _ _ => false : Inp 1 (Fin 2))).filter
      fun x => meetBits (fun i : Fin 2 => ({i} : Finset (Fin 2))) x = b).card =
    (validSet (fun i : Fin 2 => ({i} : Finset (Fin 2))) (fun _ _ => false : Inp 1 (Fin 2))).card :=
  two_pow_mul_card_meetBits_eq (fun i i' h => by simpa using h) _ b

/-! ### Characters and the tail -/

/-- `chi_∅` of the meeting bits is the empty block sign. -/
example {p m : ℕ} {U : Type} (B : Fin m → Finset U) (x : Inp p U) :
    chi ∅ (meetBits B x) = blockSign (fun i : (∅ : Finset (Fin m)) => B i) x := by
  rw [chi_meetBits, card_empty, pow_zero, one_mul]

/-- When `D ≥ m` there is no set of more than `D` blocks, so the tail is `0`. -/
example (m D : ℕ) (hD : m ≤ D) (ε : ℝ) :
    ∑ T : Finset (Fin m), (if D < T.card then ε ^ T.card else 0) = 0 :=
  sum_eq_zero fun T _ => ite_eq_right (not_lt.mpr ((card_le_univ T).trans
    (by rw [Fintype.card_fin]; exact hD)))

/-- The tail bound at `m = 100`, `D = 8`, `ε = 1/100`: `8 ε m = 8 ≤ D`. -/
example : ∑ T : Finset (Fin 100), (if 8 < T.card then (1 / 100 : ℝ) ^ T.card else 0) ≤
    1 / 2 ^ 8 :=
  sum_tail_le (by norm_num) (by norm_num)

/-! ### The parameters at `k = 2, 3` -/

/-- `j = 1`: `m = 900` blocks of side `L = 14400` (`k = 2`) or `28800` (`k = 3`). -/
example : blockCount 1 = 900 ∧ blockSide 1 1 = 14400 ∧ blockSide 2 1 = 28800 := by decide

/-- The dual witness for `OR_900` at error `2/5` has degree `1`. -/
example : ⌊Real.sqrt (blockCount 1 : ℝ) / 30⌋₊ = 1 := degree_blockCount 1

/-- `8 ε m = 1/2` at `k = 2` and `3/4` at `k = 3`, both `≤ j = 1` (`tail_param`). -/
example : 8 * (((2 : ℝ) ^ 1 - 1) / (blockSide 1 1 : ℝ)) * (blockCount 1 : ℝ) = 1 / 2 ∧
    8 * (((2 : ℝ) ^ 2 - 1) / (blockSide 2 1 : ℝ)) * (blockCount 1 : ℝ) = 3 / 4 := by
  norm_num [blockSide, blockCount]

example : 8 * (((2 : ℝ) ^ 2 - 1) / (blockSide 2 1 : ℝ)) * (blockCount 1 : ℝ) ≤ (1 : ℕ) :=
  tail_param 2 le_rfl

/-- `m L² = 60⁶ 4^p` at `j = 1`: `900 · 14400² = 60⁶ · 4` and `900 · 28800² = 60⁶ · 16`. -/
example : blockCount 1 * blockSide 1 1 ^ 2 = 60 ^ 6 * 4 ∧
    blockCount 1 * blockSide 2 1 ^ 2 = 60 ^ 6 * 16 := by
  decide

example : blockCount 2 * blockSide 2 2 ^ 2 = 60 ^ 6 * 4 ^ 2 * 2 ^ 4 :=
  blockCount_mul_blockSide_sq 2 2

/-! ### The bound at concrete sizes -/

/-- `k = 2`, `j = 3`, `n = 60⁶ · 4 · 3⁴`: every protocol with error `≤ 1/3` costs at least `1`. -/
example {ε : ℝ} {c : ℕ} (hε : ε ≤ 1 / 3)
    (h : HasNOFPublicCoinProtocol (nofDisj 2 (60 ^ 6 * 4 ^ 1 * 3 ^ 4)) ε c) : 1 ≤ c := by
  have := le_add_two (p := 1) (j := 3) le_rfl (by norm_num) le_rfl hε h
  omega

/-- `k = 2`, `n = 16 · 2000⁴`: `(n / 4^k)^{1/4} = 2000`, so the explicit bound gives cost
`≥ 2000 / 500 − 3 = 1`. -/
example {ε : ℝ} {c : ℕ} (hε : ε ≤ 1 / 3)
    (h : HasNOFPublicCoinProtocol (nofDisj 2 (16 * 2000 ^ 4)) ε c) : 1 ≤ c := by
  have hb := lowerBound_explicit le_rfl hε h
  have hr : (((16 * 2000 ^ 4 : ℕ) : ℝ) / 4 ^ 2) ^ (1 / 4 : ℝ) = 2000 := by
    rw [show (((16 * 2000 ^ 4 : ℕ) : ℝ) / 4 ^ 2) = (2000 : ℝ) ^ 4 by push_cast; norm_num,
      show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  rw [hr] at hb
  have : (1 : ℝ) ≤ c := by linarith
  exact_mod_cast this

/-- At `n = 0` the explicit bound is negative: small cases are absorbed into `C₀ = 3`. -/
example : 1 / 500 * (((0 : ℕ) : ℝ) / 4 ^ 2) ^ (1 / 4 : ℝ) - 3 < 0 := by
  rw [Nat.cast_zero, zero_div, Real.zero_rpow (by norm_num)]
  norm_num

/-! ### The hypotheses are satisfiable -/

/-- The trivial protocol of cost `n + 1` for `nofDisj 2 16` is a public-coin protocol with
error `0`. -/
theorem trivial_protocol : HasNOFPublicCoinProtocol (nofDisj 2 16) 0 (16 + 1) :=
  (hasNOFProtocol_of_card_le (nofDisj 2 16) (i := 0) (j := 1) (by decide)
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).hasNOFPublicCoin le_rfl

/-- The explicit bound applies to it. -/
example : 1 / 500 * (((16 : ℕ) : ℝ) / 4 ^ 2) ^ (1 / 4 : ℝ) - 3 ≤ ((16 + 1 : ℕ) : ℝ) :=
  lowerBound_explicit le_rfl (by norm_num) trivial_protocol

/-- And so does the target, with its existential constants. -/
example : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ,
    c₀ * (((16 : ℕ) : ℝ) / 4 ^ 2) ^ (1 / 4 : ℝ) - C₀ ≤ ((16 + 1 : ℕ) : ℝ) := by
  obtain ⟨c₀, hc₀, C₀, h⟩ := nofDisjQuarterLowerBound
  exact ⟨c₀, hc₀, C₀, h 2 16 0 (16 + 1) le_rfl (by norm_num) trivial_protocol⟩

end CommunicationComplexityChecks.DisjRandQuarter
