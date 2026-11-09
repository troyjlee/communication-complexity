import CommunicationComplexity.NOF.Randomized
import CommunicationComplexity.NOF.CubeBound
import CommunicationComplexity.NOF.OrWitness
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Disjointness in the number-on-the-forehead model

Stage 10 of `NOF_PLAN.md` (route §2.9): the lower bound
`R_{1/3}(DISJ_{k,n}) ≥ c₀ n^{1/(k+1)} / 2^{2^k} − C₀` of [LS09] Theorem 8.9 (after [LS09a] and
[CA08]). The three tools are taken as hypotheses: `nofDisj_lowerBound_of` derives
`NofDisjLowerBound` from `NofGeneralizedDiscrepancy` ([LS09] Theorem 8.4, dual form),
`OrDualWitness` (the dual witness for `OR`) and `PatternTensorBound` ([LS09] Lemma 8.2). The
constants are `c₀ = 1 / (5 · 10⁶)` and `C₀ = 4`, uniform in `k` and `n`; the bound with these
constants is `Disj.nofDisj_lowerBound_explicit`.

## Pattern form (`Disj.patternOR_lowerBound`, `Disj.patternOR_lowerBound_logb`)

Let `p ≥ 1`, `D = ⌊√m / 30⌋₊ ≥ 1` and `2 e p 2^{2^p} m ≤ D M`. A public-coin protocol of cost `c`
and error `ε ≤ 1/3` for `patternOR p m M` has `2/15 ≤ 2^c 2^{−D/2^p}`, so
`D / 2^p − log₂ (15/2) ≤ c`.

* `OrDualWitness` at `ε = 2/5` gives a witness `ψ` of degree `⌊√m / 30⌋₊`
  (`Disj.degree_two_fifths`). It is orthogonal to `chi T` for `|T| ≤ D`
  (`sum_mul_chi_eq_zero_of_dualWitness`) and has `(4/5) ‖ψ‖₁ < ∑ ψ · sgn(OR)`
  (`sum_mul_sgn_or_of_dualWitness`), so `‖ψ‖₁ > 0`; let `v = ψ / ‖ψ‖₁`.
* **`select` is uniform** (`Disj.expect_comp_select`): `𝔼_w g (select w) = 𝔼_z g z` for every
  `g`. Resample the table (`Cube.expect_update` at player `none`); for fixed pointers, splitting
  each row of the table at its selected column (`Equiv.piSplitAt`) shows that the selected
  entries of a uniform table are uniform (`Disj.expect_comp_evalAt`). This needs `M ≥ 1`, so that
  every input type is nonempty.
* **The witness** `Ψ w = 2^m v(select w) / |W|` (`Disj.liftPsi`, with `|W| > 0` the number of
  inputs). By uniformity, `∑ |Ψ| = ∑ |v| = 1` and `∑ Ψ · sgn(patternOR) = ∑ v · sgn(OR) ≥ 4/5`;
  and `cylMass Ψ C = 2^m 𝔼_w 1_C(w) v(select w)` (`Disj.cylMass_liftPsi`), at most
  `2^m · 2^{−m} 2^{−D/2^p}` in absolute value by `PatternTensorBound`. `patternOR` is total, so
  `Ψ` lives on valid inputs. Generalized discrepancy with `δ = 4/5` gives `4/5 − 2ε ≤ 2^c γ`.

## Embedding (`Disj.hasNOFPublicCoinProtocol_patternOR`)

For `m M^p ≤ n`, a public-coin protocol for `nofDisj (p + 1) n` gives one for `patternOR p m M`
with the same cost and error. The column of `(t, s) ∈ Fin m × (Fin p → Fin M)` is
`Disj.colIdx`: `finProdFinEquiv` and `finFunctionFinEquiv` into `Fin (m M^p)`, then
`Fin.castLE` into `Fin n`; the other columns are padding. Player `none` writes its table as its
row, player `some i` writes `[s i = yᵢ t]` at column `(t, s)`, and every padding entry is `false`
(`Disj.embedRow`). Then some column is all ones exactly when some selected entry is `1`
(`Disj.exists_allOnes_iff`), so `patternOR p m M` reduces (`Disj.reduction`) to the complement of
`nofDisj (p + 1) n` with players relabeled by `(finSuccEquiv p).symm : Option (Fin p) ≃ Fin (p+1)`
(`hasNOFPublicCoinProtocol_relabel_iff`, `hasNOFPublicCoinProtocol_compl_iff`,
`HasNOFPublicCoinProtocol.of_reduction`).

## Parameters (`Disj.param_le`, `Disj.lower_le`)

For `k = p + 1 ≥ 2` let `A = 2 e p 2^{2^p}` (`Disj.coefA`, `A ≥ 1`), `B = 900 · 901^p · A^p`
(`Disj.coefB`), `X = (n / B)^{1/(p+2)}` and `j = ⌊X⌋₊`.
* If `j ≥ 1`: `m = 900 j²` (so `√m = 30 j` and `D = j`, `Disj.floor_sqrt_nine_hundred`) and
  `M = ⌈900 A j⌉₊`. Then `D M ≥ A m` (`Disj.coefA_mul_le`) and
  `m M^p ≤ 900 j² (901 A j)^p = B j^{p+2} ≤ B X^{p+2} = n`, so the pattern form gives
  `c ≥ j / 2^p − log₂ (15/2) ≥ X / 2^p − 4`, using `X < j + 1` and `log₂ (15/2) < 3`.
* If `j = 0`, then `X < 1`, so `X / 2^p − 4 < 0 ≤ c`. This covers `n = 0`, where
  `X = 0^{1/(p+2)} = 0`.
* Finally `B^{1/(p+2)} ≤ 900 · 901 · A` and `p 2^p 2^{2^p} ≤ 2^{2^{p+1}}`
  (`Disj.mul_two_pow_le`), and `e < 3`, so
  `X / 2^p ≥ n^{1/(k+1)} / (900 · 901 · 6 · 2^{2^k}) ≥ c₀ n^{1/(k+1)} / 2^{2^k}`.

Every real power has a nonnegative base, every division is by a positive number, and every
average is over a nonempty type.
-/

namespace CommunicationComplexity.NOF

open CommunicationComplexity Finset
open scoped BigOperators

namespace Disj

/-! ### `select` is uniform -/

/-- **Selected entries of a uniform table are uniform.** For fixed pointers `ptr`, the entries
`T t (ptr t)` of a uniform table `T` form a uniform string: split each row at its selected
column. -/
theorem expect_comp_evalAt {m : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (ptr : Fin m → S)
    (g : (Fin m → Bool) → ℝ) :
    𝔼 T : Fin m → S → Bool, g (fun t => T t (ptr t)) = 𝔼 z, g z := by
  let E : (Fin m → S → Bool) ≃ (Fin m → Bool) × (∀ t, {s // s ≠ ptr t} → Bool) :=
    (Equiv.piCongrRight fun t => Equiv.piSplitAt (ptr t) fun _ => Bool).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  refine (Fintype.expect_equiv E (fun T => g fun t => T t (ptr t)) (fun q => g q.1)
    fun T => rfl).trans ?_
  rw [← Finset.univ_product_univ, Finset.expect_product]
  exact Finset.expect_congr rfl fun z _ => Fintype.expect_const (g z)

/-- With `M ≥ 1`, every player's input type is nonempty. -/
theorem patIn_nonempty {p m M : ℕ} (hM : 0 < M) : ∀ i, Nonempty (PatIn p m M i)
  | none => ⟨fun _ _ => false⟩
  | some _ => ⟨fun _ => ⟨0, hM⟩⟩

theorem select_update_none {p m M : ℕ} (w : ∀ i, PatIn p m M i) (T : PatIn p m M none) :
    select (Function.update w none T) = fun t => (T : Fin m → (Fin p → Fin M) → Bool) t
      (fun i => (w (some i) : Fin m → Fin M) t) := by
  funext t
  simp [select]

/-- **`select` is uniform**: for `M ≥ 1` and every `g`, `𝔼_w g (select w) = 𝔼_z g z`. -/
theorem expect_comp_select {p m M : ℕ} (hM : 0 < M) (g : (Fin m → Bool) → ℝ) :
    𝔼 w : (∀ i, PatIn p m M i), g (select w) = 𝔼 z, g z := by
  have := patIn_nonempty (p := p) (m := m) hM
  rw [Cube.expect_update none]
  simp only [select_update_none]
  exact (Finset.expect_congr rfl fun w _ =>
    expect_comp_evalAt (fun t i => (w (some i) : Fin m → Fin M) t) g).trans
      (Fintype.expect_const _)

/-! ### The lifted witness -/

section Witness

variable {p m M : ℕ}

/-- **The lifted witness** `Ψ w = 2^m v(select w) / |W|`, where `|W|` is the number of inputs of
the pattern tensor. It is used only for `M ≥ 1`, where `|W| > 0` (`Disj.card_pos`). -/
noncomputable def liftPsi (p M : ℕ) {m : ℕ} (v : (Fin m → Bool) → ℝ)
    (w : ∀ i, PatIn p m M i) : ℝ :=
  2 ^ m * v (select w) / Fintype.card (∀ i, PatIn p m M i)

theorem card_pos (hM : 0 < M) : 0 < Fintype.card (∀ i, PatIn p m M i) := by
  have := patIn_nonempty (p := p) (m := m) hM
  exact Fintype.card_pos

/-- `∑_w 2^m F(w) / |W| = 2^m 𝔼_w F(w)`, for `M ≥ 1`, where `|W| > 0`. -/
theorem sum_mul_div_card (hM : 0 < M) (F : (∀ i, PatIn p m M i) → ℝ) :
    ∑ w, 2 ^ m * F w / Fintype.card (∀ i, PatIn p m M i) = 2 ^ m * 𝔼 w, F w := by
  have hc : (Fintype.card (∀ i, PatIn p m M i) : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos (p := p) (m := m) hM).ne'
  rw [← Finset.sum_div, ← Finset.mul_sum, ← Fintype.card_mul_expect, div_eq_iff hc]
  ring

/-- By uniformity, `∑_w 2^m f(select w) / |W| = ∑_z f(z)`. -/
theorem sum_select (hM : 0 < M) (f : (Fin m → Bool) → ℝ) :
    ∑ w : (∀ i, PatIn p m M i), 2 ^ m * f (select w) / Fintype.card (∀ i, PatIn p m M i) =
      ∑ z, f z := by
  rw [sum_mul_div_card hM, expect_comp_select hM, Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

theorem abs_liftPsi (v : (Fin m → Bool) → ℝ) (w : ∀ i, PatIn p m M i) :
    |liftPsi p M v w| = 2 ^ m * |v (select w)| / Fintype.card (∀ i, PatIn p m M i) := by
  rw [liftPsi, abs_div, abs_mul, abs_pow, abs_two, Nat.abs_cast]

/-- `∑ |Ψ| = ∑ |v|`. -/
theorem sum_abs_liftPsi (hM : 0 < M) (v : (Fin m → Bool) → ℝ) :
    ∑ w, |liftPsi p M v w| = ∑ z, |v z| := by
  simp only [abs_liftPsi]
  exact sum_select hM fun z => |v z|

/-- The correlation of `Ψ` with `sgn ∘ patternOR` is that of `v` with `sgn ∘ OR`. -/
theorem sum_liftPsi_mul_sgn (hM : 0 < M) (v : (Fin m → Bool) → ℝ) :
    ∑ w, liftPsi p M v w * sgn ((patternOR p m M).value w) =
      ∑ z, v z * sgn (decide (∃ t, z t = true)) := by
  rw [← sum_select (p := p) (M := M) hM]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [liftPsi, patternOR_value]
  ring

/-- The mass of `Ψ` on `C` is `2^m 𝔼_w 1_C(w) v(select w)`. -/
theorem cylMass_liftPsi (hM : 0 < M) (v : (Fin m → Bool) → ℝ) (C : Set (∀ i, PatIn p m M i)) :
    cylMass (liftPsi p M v) C = 2 ^ m * 𝔼 w, C.indicator (fun w => v (select w)) w := by
  rw [cylMass, ← sum_mul_div_card hM]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : w ∈ C
  · simp [hw, liftPsi]
  · simp [hw]

end Witness

/-! ### The pattern form -/

theorem mul_sgn_le_abs (a : ℝ) (b : Bool) : a * sgn b ≤ |a| := by
  cases b
  · simpa [sgn] using neg_le_abs a
  · simpa [sgn] using le_abs_self a

/-- The degree of the dual witness for `OR_m` at `ε = 2/5` is `⌊√m / 30⌋₊`. -/
theorem degree_two_fifths (m : ℕ) :
    ⌊(1 - 2 * (2 / 5 : ℝ)) / (10 * (1 - 2 / 5)) * Real.sqrt m⌋₊ = ⌊Real.sqrt m / 30⌋₊ := by
  congr 1
  ring

/-- **The pattern form** ([LS09] Theorem 8.9, first part). Let `p ≥ 1`, `D = ⌊√m / 30⌋₊ ≥ 1` and
`2 e p 2^{2^p} m ≤ D M`. A public-coin protocol for `patternOR p m M` of cost `c` and error
`ε ≤ 1/3` has `2/15 ≤ 2^c 2^{−D/2^p}`. -/
theorem patternOR_lowerBound (hG : NofGeneralizedDiscrepancy) (hW : OrDualWitness)
    (hP : PatternTensorBound) {p m M c : ℕ} {ε : ℝ} (hp : 1 ≤ p)
    (hD : 1 ≤ ⌊Real.sqrt m / 30⌋₊)
    (hDM : 2 * Real.exp 1 * p * 2 ^ 2 ^ p * m ≤ (⌊Real.sqrt m / 30⌋₊ : ℝ) * M)
    (hε : ε ≤ 1 / 3) (h : HasNOFPublicCoinProtocol (patternOR p m M) ε c) :
    (2 : ℝ) / 15 ≤ 2 ^ c * (2 : ℝ) ^ (-(⌊Real.sqrt m / 30⌋₊ : ℝ) / 2 ^ p) := by
  set D := ⌊Real.sqrt m / 30⌋₊ with hDdef
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp [hDdef] at hD
    · exact h0
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0
      have : (0 : ℝ) < 2 * Real.exp 1 * p * 2 ^ 2 ^ p * m := by
        have : (0 : ℝ) < p := by exact_mod_cast hp
        have : (0 : ℝ) < m := by exact_mod_cast hm
        positivity
      simp only [CharP.cast_eq_zero, mul_zero] at hDM
      linarith
    · exact h0
  -- The dual witness at `ε = 2/5`, of degree `D`, normalized.
  have hW' := hW m (2 / 5) hm (by norm_num) (by norm_num)
  rw [degree_two_fifths, ← hDdef] at hW'
  obtain ⟨W⟩ := hW'
  set S := ∑ z, |W.ψ z| with hS
  have hcor := sum_mul_sgn_or_of_dualWitness W
  have hle : ∑ z, W.ψ z * sgn (decide (∃ t, z t = true)) ≤ S :=
    Finset.sum_le_sum fun z _ => mul_sgn_le_abs _ _
  have hSpos : 0 < S := by linarith
  set v : (Fin m → Bool) → ℝ := fun z => W.ψ z / S with hv
  have hv1 : ∑ z, |v z| = 1 := by
    simp only [hv, abs_div, abs_of_pos hSpos, ← Finset.sum_div, ← hS]
    exact div_self hSpos.ne'
  have horth : ∀ T : Finset (Fin m), T.card ≤ D → ∑ z, v z * chi T z = 0 := by
    intro T hT
    simp only [hv, div_mul_eq_mul_div, ← Finset.sum_div,
      sum_mul_chi_eq_zero_of_dualWitness W T hT, zero_div]
  have hvcor : (4 / 5 : ℝ) ≤ ∑ z, v z * sgn (decide (∃ t, z t = true)) := by
    simp only [hv, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [le_div_iff₀ hSpos]
    linarith
  -- The cylinder masses of the lifted witness, by the pattern-tensor bound.
  have hPC := hP p m M D v hp hD hv1.le horth hDM
  have hγ : ∀ C : Set (∀ i, PatIn p m M i), IsCylIntersection C →
      |cylMass (liftPsi p M v) C| ≤ (2 : ℝ) ^ (-(D : ℝ) / 2 ^ p) := by
    intro C hC
    rw [cylMass_liftPsi hM, abs_mul, abs_pow, abs_two]
    calc (2 : ℝ) ^ m * |𝔼 w, C.indicator (fun w => v (select w)) w|
        ≤ 2 ^ m * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(D : ℝ) / 2 ^ p)) :=
          mul_le_mul_of_nonneg_left (hPC C hC) (by positivity)
      _ = (2 : ℝ) ^ (-(D : ℝ) / 2 ^ p) := by
          rw [← mul_assoc, Real.rpow_neg (by norm_num), Real.rpow_natCast,
            mul_inv_cancel₀ (by positivity), one_mul]
  have key := hG (patternOR p m M) (liftPsi p M v) (4 / 5) _ ε c (fun _ _ => trivial)
    ((sum_abs_liftPsi hM v).trans hv1) (by rw [sum_liftPsi_mul_sgn hM]; exact hvcor) hγ h
  linarith

/-- **The pattern form, logarithmically**: under the hypotheses of `patternOR_lowerBound`,
`D / 2^p − log₂ (15/2) ≤ c`. -/
theorem patternOR_lowerBound_logb (hG : NofGeneralizedDiscrepancy) (hW : OrDualWitness)
    (hP : PatternTensorBound) {p m M c : ℕ} {ε : ℝ} (hp : 1 ≤ p)
    (hD : 1 ≤ ⌊Real.sqrt m / 30⌋₊)
    (hDM : 2 * Real.exp 1 * p * 2 ^ 2 ^ p * m ≤ (⌊Real.sqrt m / 30⌋₊ : ℝ) * M)
    (hε : ε ≤ 1 / 3) (h : HasNOFPublicCoinProtocol (patternOR p m M) ε c) :
    (⌊Real.sqrt m / 30⌋₊ : ℝ) / 2 ^ p - Real.logb 2 (15 / 2) ≤ c := by
  have h1 := patternOR_lowerBound hG hW hP hp hD hDM hε h
  set t : ℝ := (c : ℝ) - (⌊Real.sqrt m / 30⌋₊ : ℝ) / 2 ^ p with ht
  have h2 : (2 : ℝ) ^ c * (2 : ℝ) ^ (-(⌊Real.sqrt m / 30⌋₊ : ℝ) / 2 ^ p) = 2 ^ t := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), ht, neg_div, sub_eq_add_neg]
  rw [h2] at h1
  have h3 : (2 : ℝ) ^ (-t) ≤ 15 / 2 := by
    rw [Real.rpow_neg (by norm_num)]
    calc ((2 : ℝ) ^ t)⁻¹ ≤ (2 / 15)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 15 / 2 := by norm_num
  have h4 := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by norm_num)).mpr h3
  linarith

/-! ### The embedding -/

section Embedding

variable {p m M n : ℕ}

/-- The column of `(t, s)`: into `Fin (m M^p)` by `finProdFinEquiv` and `finFunctionFinEquiv`,
then into `Fin n`. The columns outside the range are padding. -/
def colIdx (h : m * M ^ p ≤ n) (q : Fin m × (Fin p → Fin M)) : Fin n :=
  Fin.castLE h (finProdFinEquiv (q.1, finFunctionFinEquiv q.2))

theorem colIdx_injective (h : m * M ^ p ≤ n) : Function.Injective (colIdx h) := by
  intro q q' hq
  have h1 := finProdFinEquiv.injective (Fin.castLE_injective h hq)
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h1
  exact Prod.ext h1.1 h1.2

/-- **The rows of the embedding.** At column `(t, s)`, player `none` writes its table entry
`T t s` and player `some i` writes `[s i = yᵢ t]`. Every padding entry is `false`. -/
def embedRow (h : m * M ^ p ≤ n) : ∀ i : Option (Fin p), PatIn p m M i → Fin n → Bool
  | none, T, j => decide (∃ q, colIdx h q = j ∧
      (T : Fin m → (Fin p → Fin M) → Bool) q.1 q.2 = true)
  | some i, y, j => decide (∃ q, colIdx h q = j ∧ q.2 i = (y : Fin m → Fin M) q.1)

theorem embedRow_none (h : m * M ^ p ≤ n) (T : PatIn p m M none) (j : Fin n) :
    embedRow h none T j = decide (∃ q, colIdx h q = j ∧
      (T : Fin m → (Fin p → Fin M) → Bool) q.1 q.2 = true) :=
  rfl

theorem embedRow_some (h : m * M ^ p ≤ n) (i : Fin p) (y : PatIn p m M (some i)) (j : Fin n) :
    embedRow h (some i) y j = decide (∃ q, colIdx h q = j ∧ q.2 i = (y : Fin m → Fin M) q.1) :=
  rfl

theorem embedRow_colIdx_none (h : m * M ^ p ≤ n) (T : PatIn p m M none)
    (q : Fin m × (Fin p → Fin M)) :
    embedRow h none T (colIdx h q) = (T : Fin m → (Fin p → Fin M) → Bool) q.1 q.2 := by
  rw [embedRow_none]
  by_cases hT : (T : Fin m → (Fin p → Fin M) → Bool) q.1 q.2 = true
  · rw [hT, decide_eq_true_eq]
    exact ⟨q, rfl, hT⟩
  · rw [Bool.not_eq_true] at hT
    rw [hT, decide_eq_false_iff_not]
    rintro ⟨q', hq', hT'⟩
    rw [colIdx_injective h hq'] at hT'
    simp [hT] at hT'

theorem embedRow_colIdx_some (h : m * M ^ p ≤ n) (i : Fin p) (y : PatIn p m M (some i))
    (q : Fin m × (Fin p → Fin M)) :
    embedRow h (some i) y (colIdx h q) = decide (q.2 i = (y : Fin m → Fin M) q.1) := by
  rw [embedRow_some]
  refine decide_eq_decide.mpr ⟨fun ⟨q', hq', h'⟩ => ?_, fun h' => ⟨q, rfl, h'⟩⟩
  rwa [colIdx_injective h hq'] at h'

/-- A padding column of the table holder's row is `false`. -/
theorem embedRow_none_of_notMem (h : m * M ^ p ≤ n) (T : PatIn p m M none) {j : Fin n}
    (hj : j ∉ Set.range (colIdx h)) : embedRow h none T j = false := by
  rw [embedRow_none, decide_eq_false_iff_not]
  rintro ⟨q, rfl, -⟩
  exact hj ⟨q, rfl⟩

/-- **The embedding**: some column is all ones exactly when some selected entry is `1`. -/
theorem exists_allOnes_iff (h : m * M ^ p ≤ n) (w : ∀ i, PatIn p m M i) :
    (∃ j, ∀ i, embedRow h i (w i) j = true) ↔ ∃ t, select w t = true := by
  constructor
  · rintro ⟨j, hj⟩
    have h0 := hj none
    rw [embedRow_none, decide_eq_true_eq] at h0
    obtain ⟨q, rfl, hq⟩ := h0
    have hs : q.2 = fun i => (w (some i) : Fin m → Fin M) q.1 := by
      funext i
      have := hj (some i)
      rwa [embedRow_colIdx_some, decide_eq_true_eq] at this
    refine ⟨q.1, ?_⟩
    rw [select_apply, ← hs]
    exact hq
  · rintro ⟨t, ht⟩
    refine ⟨colIdx h (t, fun i => (w (some i) : Fin m → Fin M) t), fun i => ?_⟩
    cases i with
    | none => rw [embedRow_colIdx_none]; exact ht
    | some i => rw [embedRow_colIdx_some, decide_eq_true_eq]

/-- The players of `nofDisj (p + 1) n`, indexed as those of the pattern tensor. -/
abbrev playerEquiv (p : ℕ) : Option (Fin p) ≃ Fin (p + 1) :=
  (finSuccEquiv p).symm

theorem forall_relabel_iff (x : ∀ _ : Option (Fin p), Fin n → Bool) (j : Fin n) :
    (∀ i, Equiv.piCongrLeft (fun _ : Fin (p + 1) => Fin n → Bool) (playerEquiv p) x i j = true)
      ↔ ∀ i, x i j = true := by
  rw [← (playerEquiv p).forall_congr_right]
  simp only [Equiv.piCongrLeft_apply_apply]

/-- **The reduction**: `patternOR p m M` reduces to the complement of `nofDisj (p + 1) n`, with
the players relabeled along `Option (Fin p) ≃ Fin (p + 1)`. Player `i` maps its input to the row
`embedRow h i`, which depends on its own input only. -/
def reduction (h : m * M ^ p ≤ n) :
    (patternOR p m M).Reduction (((nofDisj (p + 1) n).relabel (playerEquiv p)).compl) where
  map := embedRow h
  valid _ _ := trivial
  value_eq w _ := by
    rw [NOFProblem.compl_value, NOFProblem.relabel_value, nofDisj_value, patternOR_value]
    simp only [forall_relabel_iff, exists_allOnes_iff h, decide_not, Bool.not_not]

/-- **Disjointness protocols solve the pattern tensor**: for `m M^p ≤ n`, a public-coin protocol
for `nofDisj (p + 1) n` gives one for `patternOR p m M` of the same cost and error. -/
theorem hasNOFPublicCoinProtocol_patternOR (h : m * M ^ p ≤ n) {ε : ℝ} {c : ℕ}
    (hd : HasNOFPublicCoinProtocol (nofDisj (p + 1) n) ε c) :
    HasNOFPublicCoinProtocol (patternOR p m M) ε c :=
  HasNOFPublicCoinProtocol.of_reduction (reduction h)
    (hasNOFPublicCoinProtocol_compl_iff.mpr ((hasNOFPublicCoinProtocol_relabel_iff _).mpr hd))

end Embedding

/-! ### Parameters -/

/-- `A = 2 e p 2^{2^p}`, the coefficient of `PatternTensorBound`. -/
noncomputable def coefA (p : ℕ) : ℝ := 2 * Real.exp 1 * p * 2 ^ 2 ^ p

/-- `B = 900 · 901^p · A^p`, so that `m M^p ≤ B j^{p+2}` for the choice of `m` and `M`. -/
noncomputable def coefB (p : ℕ) : ℝ := 900 * 901 ^ p * coefA p ^ p

theorem one_le_coefA {p : ℕ} (hp : 1 ≤ p) : 1 ≤ coefA p := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (1 : ℝ) ≤ 2 ^ 2 ^ p := one_le_pow₀ (by norm_num)
  calc (1 : ℝ) ≤ 2 * 1 * 1 * 1 := by norm_num
    _ ≤ 2 * Real.exp 1 * p * 2 ^ 2 ^ p := by gcongr

theorem coefB_pos {p : ℕ} (hp : 1 ≤ p) : 0 < coefB p := by
  have := one_le_coefA hp
  unfold coefB
  positivity

theorem two_mul_le_two_pow (p : ℕ) : 2 * p ≤ 2 ^ p := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h
      norm_num
    · have : 2 ≤ 2 ^ p := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ]
      omega

/-- `p 2^p 2^{2^p} ≤ 2^{2^{p+1}}`, since `p 2^p ≤ 2^{2p} ≤ 2^{2^p}`. -/
theorem mul_two_pow_le (p : ℕ) : p * 2 ^ p * 2 ^ 2 ^ p ≤ 2 ^ 2 ^ (p + 1) := by
  have h1 : p * 2 ^ p ≤ 2 ^ 2 ^ p :=
    calc p * 2 ^ p ≤ 2 ^ p * 2 ^ p := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * p) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (two_mul_le_two_pow p)
  calc p * 2 ^ p * 2 ^ 2 ^ p ≤ 2 ^ 2 ^ p * 2 ^ 2 ^ p := Nat.mul_le_mul_right _ h1
    _ = 2 ^ 2 ^ (p + 1) := by rw [← pow_add, pow_succ, mul_two]

/-- With `m = 900 j²`, `D = ⌊√m / 30⌋₊ = j`. -/
theorem floor_sqrt_nine_hundred (j : ℕ) :
    ⌊Real.sqrt ((900 * j ^ 2 : ℕ) : ℝ) / 30⌋₊ = j := by
  have : Real.sqrt ((900 * j ^ 2 : ℕ) : ℝ) = 30 * j := by
    rw [show ((900 * j ^ 2 : ℕ) : ℝ) = (30 * j) ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  rw [this, mul_div_cancel_left₀ _ (by norm_num), Nat.floor_natCast]

/-- With `m = 900 j²` and `M = ⌈900 A j⌉₊`, `A m ≤ j M`. -/
theorem coefA_mul_le (p j : ℕ) :
    2 * Real.exp 1 * p * 2 ^ 2 ^ p * ((900 * j ^ 2 : ℕ) : ℝ) ≤
      (j : ℝ) * (⌈900 * coefA p * j⌉₊ : ℝ) := by
  have hA : 0 ≤ coefA p := by unfold coefA; positivity
  have := Nat.le_ceil (900 * coefA p * j)
  calc 2 * Real.exp 1 * p * 2 ^ 2 ^ p * ((900 * j ^ 2 : ℕ) : ℝ)
      = (j : ℝ) * (900 * coefA p * j) := by rw [coefA]; push_cast; ring
    _ ≤ (j : ℝ) * (⌈900 * coefA p * j⌉₊ : ℝ) := by gcongr

/-- **The parameter choice.** If every `j ≥ 1` with `900 j² ⌈900 A j⌉₊^p ≤ n` gives
`j / 2^p − log₂ (15/2) ≤ c`, then `X / 2^p − 4 ≤ c` for `X = (n / B)^{1/(p+2)}`: apply the
hypothesis at `j = ⌊X⌋₊` when `j ≥ 1`; when `j = 0`, `X < 1` and the bound is negative. -/
theorem param_le {p n c : ℕ} (hp : 1 ≤ p)
    (H : ∀ j : ℕ, 1 ≤ j → 900 * j ^ 2 * ⌈900 * coefA p * j⌉₊ ^ p ≤ n →
      (j : ℝ) / 2 ^ p - Real.logb 2 (15 / 2) ≤ c) :
    ((n : ℝ) / coefB p) ^ (1 / ((p : ℝ) + 2)) / 2 ^ p - 4 ≤ c := by
  set X := ((n : ℝ) / coefB p) ^ (1 / ((p : ℝ) + 2)) with hX
  have hB := coefB_pos hp
  have hnB : 0 ≤ (n : ℝ) / coefB p := div_nonneg (Nat.cast_nonneg _) hB.le
  have hX0 : 0 ≤ X := Real.rpow_nonneg hnB _
  have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have hXp : X / 2 ^ p ≤ X := div_le_self hX0 h2p
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  set j := ⌊X⌋₊ with hj
  rcases Nat.eq_zero_or_pos j with hj0 | hj1
  · -- `j = 0`: `X < 1`, so the bound is negative.
    have : X < 1 := Nat.floor_eq_zero.mp hj0
    linarith
  · -- `j ≥ 1`: `m = 900 j²` and `M = ⌈900 A j⌉₊`.
    have hjX : (j : ℝ) ≤ X := Nat.floor_le hX0
    have hXj : X < j + 1 := Nat.lt_floor_add_one X
    have hA := one_le_coefA hp
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hmn : 900 * j ^ 2 * ⌈900 * coefA p * j⌉₊ ^ p ≤ n := by
      have hM : (⌈900 * coefA p * j⌉₊ : ℝ) ≤ 901 * coefA p * j := by
        have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 900 * coefA p * j by positivity)
        have : 1 ≤ coefA p * j := by nlinarith
        linarith
      have hXpow : X ^ (p + 2) = n / coefB p := by
        rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hnB]
        rw [show 1 / ((p : ℝ) + 2) * ((p + 2 : ℕ) : ℝ) = 1 by push_cast; field_simp]
        exact Real.rpow_one _
      have : ((900 * j ^ 2 * ⌈900 * coefA p * j⌉₊ ^ p : ℕ) : ℝ) ≤ n := by
        push_cast
        calc (900 : ℝ) * j ^ 2 * (⌈900 * coefA p * j⌉₊ : ℝ) ^ p
            ≤ 900 * j ^ 2 * (901 * coefA p * j) ^ p := by gcongr
          _ = coefB p * j ^ (p + 2) := by rw [coefB]; ring
          _ ≤ coefB p * X ^ (p + 2) := by gcongr
          _ = n := by rw [hXpow]; field_simp
      exact_mod_cast this
    have h1 := H j hj1 hmn
    have hlog : Real.logb 2 (15 / 2) < 3 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
      norm_num
    have h3 : X / 2 ^ p ≤ j / 2 ^ p + 1 := by
      have h4 : X / 2 ^ p ≤ (j + 1) / 2 ^ p := div_le_div_of_nonneg_right hXj.le (by positivity)
      have h5 : (1 : ℝ) / 2 ^ p ≤ 1 := by rw [div_le_one (by positivity)]; exact h2p
      rw [add_div] at h4
      linarith
    linarith

/-- **The constants.** `n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) ≤ X / 2^p` for `k = p + 1`, since
`B^{1/(p+2)} ≤ 900 · 901 · A`, `p 2^p 2^{2^p} ≤ 2^{2^k}` and `e < 3`. -/
theorem lower_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / (((p + 1 : ℕ) : ℝ) + 1)) / 2 ^ 2 ^ (p + 1) ≤
      ((n : ℝ) / coefB p) ^ (1 / ((p : ℝ) + 2)) / 2 ^ p := by
  have he : (1 : ℝ) / (((p + 1 : ℕ) : ℝ) + 1) = 1 / ((p : ℝ) + 2) := by push_cast; ring
  rw [he]
  set e := 1 / ((p : ℝ) + 2) with he'
  have he0 : 0 ≤ e := by positivity
  have hB := coefB_pos hp
  have hA := one_le_coefA hp
  set Y := (n : ℝ) ^ e with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set K := 900 * 901 * coefA p with hK
  have hK0 : 0 < K := by positivity
  have hBK : coefB p ≤ K ^ (p + 2) := by
    rw [hK, coefB, mul_pow, mul_pow]
    have h1 : (900 : ℝ) ≤ 900 ^ (p + 2) := le_self_pow₀ (by norm_num) (by omega)
    have h2 : (901 : ℝ) ^ p ≤ 901 ^ (p + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : coefA p ^ p ≤ coefA p ^ (p + 2) := pow_le_pow_right₀ hA (by omega)
    gcongr
  have hBe : coefB p ^ e ≤ K := by
    calc coefB p ^ e ≤ (K ^ (p + 2)) ^ e := Real.rpow_le_rpow hB.le hBK he0
      _ = K := by
        rw [he', show (1 : ℝ) / ((p : ℝ) + 2) = ((p + 2 : ℕ) : ℝ)⁻¹ by push_cast; ring]
        exact Real.pow_rpow_inv_natCast hK0.le (by omega)
  have hBe0 : 0 < coefB p ^ e := Real.rpow_pos_of_pos hB _
  rw [Real.div_rpow (Nat.cast_nonneg _) hB.le]
  have hpow : (p : ℝ) * 2 ^ p * 2 ^ 2 ^ p ≤ 2 ^ 2 ^ (p + 1) := by
    exact_mod_cast mul_two_pow_le p
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hK2 : K * 2 ^ p ≤ 5 * 10 ^ 6 * 2 ^ 2 ^ (p + 1) := by
    calc K * 2 ^ p = 1621800 * Real.exp 1 * ((p : ℝ) * 2 ^ p * 2 ^ 2 ^ p) := by
          rw [hK, coefA]; ring
      _ ≤ 1621800 * 3 * 2 ^ 2 ^ (p + 1) := by gcongr
      _ ≤ 5 * 10 ^ 6 * 2 ^ 2 ^ (p + 1) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  calc 1 / (5 * 10 ^ 6) * Y / 2 ^ 2 ^ (p + 1) = Y / (5 * 10 ^ 6 * 2 ^ 2 ^ (p + 1)) := by
        ring
    _ ≤ Y / (K * 2 ^ p) := div_le_div_of_nonneg_left hY0 (by positivity) hK2
    _ ≤ Y / coefB p ^ e / 2 ^ p := by
        rw [div_div]
        exact div_le_div_of_nonneg_left hY0 (by positivity) (by gcongr)

end Disj

/-! ### The lower bound -/

/-- **The lower bound with explicit constants**: for `k ≥ 2` and error `ε ≤ 1/3`, a public-coin
protocol for `nofDisj k n` of cost `c` has `n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4 ≤ c`. -/
theorem Disj.nofDisj_lowerBound_explicit (hG : NofGeneralizedDiscrepancy) (hW : OrDualWitness)
    (hP : PatternTensorBound) {k n : ℕ} {ε : ℝ} {c : ℕ} (hk : 2 ≤ k) (hε : ε ≤ 1 / 3)
    (h : HasNOFPublicCoinProtocol (nofDisj k n) ε c) :
    1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k - 4 ≤ c := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  have hp : 1 ≤ p := by omega
  have hX := Disj.param_le (n := n) (c := c) hp fun j hj hmn => by
    have hfl := Disj.floor_sqrt_nine_hundred j
    have := Disj.patternOR_lowerBound_logb hG hW hP hp (m := 900 * j ^ 2)
      (M := ⌈900 * Disj.coefA p * j⌉₊) (by rw [hfl]; exact hj)
      (by rw [hfl]; exact Disj.coefA_mul_le p j) hε
      (Disj.hasNOFPublicCoinProtocol_patternOR hmn h)
    rwa [hfl] at this
  linarith [Disj.lower_le hp n]

/-- **Disjointness is hard in the NOF model** ([LS09] Theorem 8.9), from generalized discrepancy,
the dual witness for `OR` and the pattern-tensor bound, with `c₀ = 1 / (5 · 10⁶)` and `C₀ = 4`
(`Disj.nofDisj_lowerBound_explicit`). -/
theorem nofDisj_lowerBound_of (hG : NofGeneralizedDiscrepancy) (hW : OrDualWitness)
    (hP : PatternTensorBound) : NofDisjLowerBound :=
  ⟨1 / (5 * 10 ^ 6), by norm_num, 4, fun _ _ _ _ hk hε h =>
    Disj.nofDisj_lowerBound_explicit hG hW hP hk hε h⟩

end CommunicationComplexity.NOF
