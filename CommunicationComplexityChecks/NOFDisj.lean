import CommunicationComplexity

/-!
# Sanity checks for the disjointness lower bound

These examples test Stage 10 of `NOF_PLAN.md` (`NOF/Disjointness.lean`):

* **the embedding** at `p = 1, m = 2, M = 2, n = 4`. The input `wSel` has the table
  `[t = 1 ∧ s 0 = 1]` and the pointers `y t = t`, so its selected entries are `(false, true)`.
  Column `(t, s)` is `2t + s 0`, so the table holder writes `0001` and the pointer holder writes
  `[s 0 = t]`, that is `1001`. Column `3` is all ones, so the embedded input is not disjoint, and
  `patternOR` is `true`. The input `wUnsel` has its `1` at the unselected entry `(0, 1)`; no
  column is all ones and `patternOR` is `false`. Both instances of the reduction preserve the
  answer, including the relabeling `Option (Fin 1) ≃ Fin 2` and the complement;
* **padding** at `n = 5 > m M^p = 4`: column `4` is outside the range of `Disj.colIdx`, the table
  holder's row is `false` there, and the answers are unchanged;
* **the degree identity** at `m = 900`: `⌊(1 − 4/5)/(10 · 3/5) √900⌋₊ = ⌊√900 / 30⌋₊ = 1`; and
  at `m = 899` the degree is `0`;
* **the parameter choice** at `k = 2` (`p = 1`) and `n = 2 · 10⁷`, where `j = ⌊X⌋₊ ≥ 1`: with
  `j = 1`, `m = 900` and `M = ⌈900 A⌉₊ ≤ 21600`, so `m M^p ≤ n` and `D M ≥ A m`;
* **`n = 0`** at `k = 2`: `0^{1/3} = 0`, so the explicit bound reads `−4 ≤ c`;
* **non-vacuity**: at `k = 2` and `n = 10²⁷` the explicit bound is
  `10⁹ / (5 · 10⁶ · 16) − 4 > 8`, so (given the three hypotheses) no protocol of cost `8` and
  error `1/3` exists;
* **satisfiability**: the pattern form's hypotheses hold at `m = 900 j²`, `M = ⌈900 A j⌉₊` for
  every `j ≥ 1` and `p ≥ 1`; the trivial protocol solves `nofDisj 2 n` with error `0`, so the
  hypotheses of `NofDisjLowerBound` can hold; and `NofGeneralizedDiscrepancy` and `OrDualWitness`
  are proved (Stages 2 and 8), so `nofDisj_lowerBound_of` needs only `PatternTensorBound`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.NOF

/-! ### The embedding at `p = 1, m = 2, M = 2` -/

/-- Table `[t = 1 ∧ s 0 = 1]`, pointers `y t = t`: the entry selected in row `1` is `1`. -/
private def wSel : ∀ i : Option (Fin 1), PatIn 1 2 2 i
  | none => fun t s => decide (t = 1 ∧ s 0 = 1)
  | some _ => fun t => t

/-- Table `[t = 0 ∧ s 0 = 1]`, pointers `y t = t`: the only `1` is not selected. -/
private def wUnsel : ∀ i : Option (Fin 1), PatIn 1 2 2 i
  | none => fun t s => decide (t = 0 ∧ s 0 = 1)
  | some _ => fun t => t

private theorem h4 : 2 * 2 ^ 1 ≤ 4 := le_refl _

example : select wSel = ![false, true] := by decide

example : (patternOR 1 2 2).value wSel = true := by decide

example : select wUnsel = ![false, false] := by decide

example : (patternOR 1 2 2).value wUnsel = false := by decide

/-- Column `(t, s)` is `2t + s 0`. -/
example : Disj.colIdx h4 (1, fun _ => 1) = 3 ∧ Disj.colIdx h4 (1, fun _ => 0) = 2 ∧
    Disj.colIdx h4 (0, fun _ => 1) = 1 := by
  decide

/-- The rows of `wSel`: column `3` is all ones. -/
example : Disj.embedRow h4 none (wSel none) = ![false, false, false, true] ∧
    Disj.embedRow h4 (some 0) (wSel (some 0)) = ![true, false, false, true] := by
  decide

/-- The rows of `wUnsel`: no column is all ones. -/
example : Disj.embedRow h4 none (wUnsel none) = ![false, true, false, false] ∧
    Disj.embedRow h4 (some 0) (wUnsel (some 0)) = ![true, false, false, true] := by
  decide

example : ∃ j, ∀ i, Disj.embedRow h4 i (wSel i) j = true :=
  (Disj.exists_allOnes_iff h4 wSel).mpr ⟨1, by decide⟩

example : ¬ ∃ j, ∀ i, Disj.embedRow h4 i (wUnsel i) j = true := by
  rw [Disj.exists_allOnes_iff h4 wUnsel]
  decide

/-- The embedded input of `wSel`, as an input of `nofDisj 2 4` (player `0` holds the table): not
disjoint. -/
example : (nofDisj 2 4).value
    ((Equiv.piCongrLeft (fun _ : Fin 2 => Fin 4 → Bool) (Disj.playerEquiv 1))
      fun i => Disj.embedRow h4 i (wSel i)) = false := by
  decide

/-- The reduction's answer, through the relabeling and the complement, is `patternOR`'s. -/
example : (((nofDisj 2 4).relabel (Disj.playerEquiv 1)).compl).value
    (fun i => (Disj.reduction h4).map i (wSel i)) = (patternOR 1 2 2).value wSel :=
  (Disj.reduction h4).value_eq wSel trivial

example : (((nofDisj 2 4).relabel (Disj.playerEquiv 1)).compl).value
    (fun i => (Disj.reduction h4).map i (wUnsel i)) = false := by
  rw [(Disj.reduction h4).value_eq wUnsel trivial]
  decide

/-! ### Padding at `n = 5` -/

private theorem h5 : 2 * 2 ^ 1 ≤ 5 := by norm_num

example : (4 : Fin 5) ∉ Set.range (Disj.colIdx h5) := by
  rintro ⟨q, hq⟩
  have := congrArg Fin.val hq
  simp only [Disj.colIdx, Fin.val_castLE] at this
  have hlt := (finProdFinEquiv (q.1, finFunctionFinEquiv q.2)).isLt
  omega

example : Disj.embedRow h5 none (wSel none) = ![false, false, false, true, false] ∧
    Disj.embedRow h5 (some 0) (wSel (some 0)) = ![true, false, false, true, false] := by
  decide

example : Disj.embedRow h5 none (wSel none) 4 = false :=
  Disj.embedRow_none_of_notMem h5 _ fun ⟨q, hq⟩ => by
    have := congrArg Fin.val hq
    simp only [Disj.colIdx, Fin.val_castLE] at this
    have hlt := (finProdFinEquiv (q.1, finFunctionFinEquiv q.2)).isLt
    omega

example : ∃ j, ∀ i, Disj.embedRow h5 i (wSel i) j = true :=
  (Disj.exists_allOnes_iff h5 wSel).mpr ⟨1, by decide⟩

example : ¬ ∃ j, ∀ i, Disj.embedRow h5 i (wUnsel i) j = true := by
  rw [Disj.exists_allOnes_iff h5 wUnsel]
  decide

/-! ### The degree of the dual witness -/

example : ⌊(1 - 2 * (2 / 5 : ℝ)) / (10 * (1 - 2 / 5)) * Real.sqrt (900 : ℕ)⌋₊ = 1 := by
  rw [Disj.degree_two_fifths, show ((900 : ℕ) : ℝ) = 30 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

example : ⌊Real.sqrt ((900 * 1 ^ 2 : ℕ) : ℝ) / 30⌋₊ = 1 := Disj.floor_sqrt_nine_hundred 1

example : ⌊Real.sqrt (899 : ℕ) / 30⌋₊ = 0 := by
  rw [Nat.floor_eq_zero, div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]
  norm_num

/-! ### The parameter choice at `k = 2`, `n = 2 · 10⁷` -/

private theorem coefA_one_le : Disj.coefA 1 ≤ 24 := by
  have := Real.exp_one_lt_three
  rw [Disj.coefA]
  norm_num
  linarith

/-- `M = ⌈900 A⌉₊ ≤ 21600`, since `A = 8e < 24`. -/
example : ⌈900 * Disj.coefA 1 * (1 : ℕ)⌉₊ ≤ 21600 := by
  rw [Nat.ceil_le]
  have := coefA_one_le
  push_cast
  linarith

/-- `m M^p ≤ n` with `m = 900`, `p = 1`, `n = 2 · 10⁷`. -/
example : 900 * 1 ^ 2 * ⌈900 * Disj.coefA 1 * (1 : ℕ)⌉₊ ^ 1 ≤ 2 * 10 ^ 7 := by
  have : ⌈900 * Disj.coefA 1 * (1 : ℕ)⌉₊ ≤ 21600 := by
    rw [Nat.ceil_le]
    have := coefA_one_le
    push_cast
    linarith
  rw [one_pow, mul_one, pow_one]
  omega

/-- `D M ≥ A m` with `D = j = 1`, `m = 900`. -/
example : 2 * Real.exp 1 * (1 : ℕ) * 2 ^ 2 ^ 1 * ((900 * 1 ^ 2 : ℕ) : ℝ) ≤
    (⌊Real.sqrt ((900 * 1 ^ 2 : ℕ) : ℝ) / 30⌋₊ : ℝ) * (⌈900 * Disj.coefA 1 * (1 : ℕ)⌉₊ : ℝ) := by
  rw [Disj.floor_sqrt_nine_hundred]
  exact Disj.coefA_mul_le 1 1

/-- At `n = 2 · 10⁷` the choice is in its nondegenerate case: `j = ⌊(n / B)^{1/3}⌋₊ ≥ 1`. -/
example : 1 ≤ ⌊(((2 * 10 ^ 7 : ℕ) : ℝ) / Disj.coefB 1) ^ (1 / ((1 : ℝ) + 2))⌋₊ := by
  have hB : Disj.coefB 1 ≤ 2 * 10 ^ 7 := by
    have := coefA_one_le
    rw [Disj.coefB]
    norm_num
    linarith
  have hB0 := Disj.coefB_pos (le_refl 1)
  rw [Nat.one_le_floor_iff]
  apply Real.one_le_rpow _ (by norm_num)
  rw [one_le_div hB0]
  push_cast
  linarith

/-! ### `n = 0` and non-vacuity at `k = 2` -/

example : (0 : ℝ) ^ (1 / ((2 : ℝ) + 1)) = 0 := Real.zero_rpow (by norm_num)

/-- At `n = 0` the explicit bound is `−4 ≤ c`. -/
example (hG : NofGeneralizedDiscrepancy) (hW : OrDualWitness) (hP : PatternTensorBound)
    {ε : ℝ} {c : ℕ} (hε : ε ≤ 1 / 3) (h : HasNOFPublicCoinProtocol (nofDisj 2 0) ε c) :
    (-4 : ℝ) ≤ c := by
  have := Disj.nofDisj_lowerBound_explicit hG hW hP (le_refl 2) hε h
  rw [Nat.cast_zero, Real.zero_rpow (by norm_num)] at this
  simpa using this

/-- At `n = 10²⁷` the bound is more than `8`: no protocol of cost `8` and error `1/3`. -/
example (hG : NofGeneralizedDiscrepancy) (hW : OrDualWitness) (hP : PatternTensorBound) :
    ¬ HasNOFPublicCoinProtocol (nofDisj 2 (10 ^ 27)) (1 / 3) 8 := by
  intro h
  have := Disj.nofDisj_lowerBound_explicit hG hW hP (le_refl 2) (le_refl _) h
  have hroot : ((10 ^ 27 : ℕ) : ℝ) ^ (1 / ((2 : ℕ) + 1 : ℝ)) = 10 ^ 9 := by
    rw [show ((10 ^ 27 : ℕ) : ℝ) = ((10 : ℝ) ^ 9) ^ 3 by norm_num,
      show (1 / ((2 : ℕ) + 1 : ℝ)) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
  rw [hroot] at this
  norm_num at this

/-! ### Satisfiability -/

/-- The pattern form's hypotheses hold at `m = 900 j²` and `M = ⌈900 A j⌉₊`. -/
example (p j : ℕ) (hj : 1 ≤ j) :
    1 ≤ ⌊Real.sqrt ((900 * j ^ 2 : ℕ) : ℝ) / 30⌋₊ ∧
      2 * Real.exp 1 * p * 2 ^ 2 ^ p * ((900 * j ^ 2 : ℕ) : ℝ) ≤
        (⌊Real.sqrt ((900 * j ^ 2 : ℕ) : ℝ) / 30⌋₊ : ℝ) * (⌈900 * Disj.coefA p * j⌉₊ : ℝ) := by
  rw [Disj.floor_sqrt_nine_hundred]
  exact ⟨hj, Disj.coefA_mul_le p j⟩

/-- The pattern form at `p = 1`, `m = 900` (`D = 1`). -/
example (hG : NofGeneralizedDiscrepancy) (hW : OrDualWitness) (hP : PatternTensorBound)
    {ε : ℝ} {c : ℕ} (hε : ε ≤ 1 / 3)
    (h : HasNOFPublicCoinProtocol
      (patternOR 1 (900 * 1 ^ 2) ⌈900 * Disj.coefA 1 * (1 : ℕ)⌉₊) ε c) :
    (2 : ℝ) / 15 ≤ 2 ^ c * (2 : ℝ) ^ (-(1 : ℝ) / 2 ^ 1) := by
  have hfl := Disj.floor_sqrt_nine_hundred 1
  have hD : 1 ≤ ⌊Real.sqrt ((900 * 1 ^ 2 : ℕ) : ℝ) / 30⌋₊ := hfl.ge
  have hDM : 2 * Real.exp 1 * (1 : ℕ) * 2 ^ 2 ^ 1 * ((900 * 1 ^ 2 : ℕ) : ℝ) ≤
      (⌊Real.sqrt ((900 * 1 ^ 2 : ℕ) : ℝ) / 30⌋₊ : ℝ) *
        (⌈900 * Disj.coefA 1 * (1 : ℕ)⌉₊ : ℝ) := by
    rw [hfl]
    exact Disj.coefA_mul_le 1 1
  have := Disj.patternOR_lowerBound hG hW hP (le_refl 1) hD hDM hε h
  rwa [hfl, Nat.cast_one] at this

/-- The hypotheses of `NofDisjLowerBound` can hold: the trivial protocol solves `nofDisj 2 n` with
error `0` at cost `n + 1`, consistently with the explicit bound. -/
example (n : ℕ) : HasNOFPublicCoinProtocol (nofDisj 2 n) 0 (n + 1) :=
  (hasNOFProtocol_of_card_le (nofDisj 2 n) (i := 0) (j := 1) (by decide)
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).hasNOFPublicCoin le_rfl

/-- Two of the three hypotheses are proved; only `PatternTensorBound` (Stage 9) remains. -/
example : PatternTensorBound → NofDisjLowerBound :=
  nofDisj_lowerBound_of nofGeneralizedDiscrepancy orDualWitness

end CommunicationComplexityChecks
