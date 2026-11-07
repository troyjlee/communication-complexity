import CommunicationComplexity.GreaterThan.Interfaces
import CommunicationComplexity.Examples.RandomizedEquality
import CommunicationComplexity.Probability.Independent

/-!
# Greater-than: the first differing bit and one-sided prefix tests

This file prepares the noisy binary search of `GREATER_THAN_PLAN.md` §2.3.

## The first differing bit

* `Search.agree x y j`: the numbers `x` and `y` agree on all bits of index `≥ j`, that is
  `x / 2^j = y / 2^j`. This is monotone in `j` (`agree.mono`) and true for `j ≥ n`.
* `Search.jstar x y`: the least `j` with `agree x y j`, so `agree x y m ↔ jstar x y ≤ m`
  (`agree_iff_jstar_le`) and `jstar x y ≤ n`.
* `Search.leafAnswer_jstar`: the value of `GT` is read off `j*`. If `j* = 0` then `x = y` and the
  value is `false`; otherwise bit `j* - 1` is the highest bit where the numbers differ, and
  `x > y` iff that bit of `x` is set (`value_eq_testBit`).

## One-sided prefix tests

* `Search.topBits j x`: the bits of `x` of index `≥ j`, as a string in `Fin n → Bool`, with
  `topBits j x = topBits j y ↔ agree x y j` (`topBits_eq_iff`).
* `Search.testProtocol t j s`: the random parity test of `Examples/RandomizedEquality.lean` with
  `t` hash strings `s`, applied to the top bits. It costs `t + 1` bits
  (`depth_testProtocol`) and answers `testAnswer t j s x y`.
* `Search.testDist n t`: `t` independent uniform hash strings.
* One-sided error: if `agree x y j` the test always answers `true` (`testAnswer_of_agree`);
  otherwise it answers `true` with probability exactly `(1/2)^t` (`sum_testDist_testAnswer`).
  So it errs with probability at most `(1/2)^t` (`sum_testDist_wrong_le`).
-/

namespace CommunicationComplexity.GreaterThan.Search

open CommunicationComplexity CommunicationComplexity.Examples Protocol

/-! ### Random parity tests on bit strings -/

/-- **One parity test passes for half of all strings.** For `u ≠ v`, a uniform string `r` has
`⟨u, r⟩ = ⟨v, r⟩` with probability `1/2`. -/
theorem sum_unif_dot_eq {m : ℕ} {u v : Fin m → Bool} (huv : u ≠ v) :
    ∑ r, (FinDist.unif (Fin m → Bool)).prob r * (if dot u r = dot v r then 1 else 0) =
      (1 / 2 : ℝ) := by
  have h2 := two_mul_card_dot_eq huv
  simp only [FinDist.unif_prob, ← Finset.mul_sum, Finset.sum_boole, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  have h2' : (2 : ℝ) * (Finset.univ.filter fun r : Fin m → Bool => dot u r = dot v r).card =
      2 ^ m := by exact_mod_cast h2
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  field_simp
  push_cast
  linarith

/-- **`t` independent parity tests** all pass with probability exactly `(1/2)^t` when `u ≠ v`. -/
theorem sum_pi_unif_dot_eq {m : ℕ} (t : ℕ) {u v : Fin m → Bool} (huv : u ≠ v) :
    ∑ s, ((FinDist.unif (Fin m → Bool)).pi t).prob s *
        (if ∀ r, dot u (s r) = dot v (s r) then 1 else 0) = (1 / 2 : ℝ) ^ t := by
  have hprod : ∀ s : Fin t → Fin m → Bool, (if ∀ r, dot u (s r) = dot v (s r) then (1 : ℝ) else 0)
      = ∏ r, if dot u (s r) = dot v (s r) then (1 : ℝ) else 0 := fun s => by
    rw [Finset.prod_boole]
    simp
  simp only [hprod]
  rw [FinDist.sum_pi_mul_prod _ t fun r => if dot u r = dot v r then (1 : ℝ) else 0,
    sum_unif_dot_eq huv]

/-! ### Agreement on the high bits -/

variable {n : ℕ}

/-- `x` and `y` agree on all bits of index `≥ j`. -/
def agree (x y : Fin (2 ^ n)) (j : ℕ) : Prop :=
  x.val / 2 ^ j = y.val / 2 ^ j

instance (x y : Fin (2 ^ n)) (j : ℕ) : Decidable (agree x y j) :=
  inferInstanceAs (Decidable (_ = _))

/-- Agreement above `j` implies agreement above every `j' ≥ j`. -/
theorem agree.mono {x y : Fin (2 ^ n)} {j j' : ℕ} (h : agree x y j) (hj : j ≤ j') :
    agree x y j' := by
  unfold agree at h ⊢
  have e : 2 ^ j' = 2 ^ j * 2 ^ (j' - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- All `n`-bit numbers agree above `n`. -/
theorem agree_of_le {x y : Fin (2 ^ n)} {j : ℕ} (hj : n ≤ j) : agree x y j := by
  have hlt : ∀ z : Fin (2 ^ n), z.val < 2 ^ j := fun z =>
    lt_of_lt_of_le z.isLt (Nat.pow_le_pow_right two_pos hj)
  unfold agree
  rw [Nat.div_eq_of_lt (hlt x), Nat.div_eq_of_lt (hlt y)]

theorem exists_agree (x y : Fin (2 ^ n)) : ∃ j, agree x y j :=
  ⟨n, agree_of_le le_rfl⟩

/-- `j*`: the least `j` such that `x` and `y` agree on all bits of index `≥ j`. -/
def jstar (x y : Fin (2 ^ n)) : ℕ :=
  Nat.find (exists_agree x y)

theorem jstar_le (x y : Fin (2 ^ n)) : jstar x y ≤ n :=
  Nat.find_min' _ (agree_of_le le_rfl)

/-- Agreement above `m` holds exactly from `j*` on. -/
theorem agree_iff_jstar_le {x y : Fin (2 ^ n)} {m : ℕ} : agree x y m ↔ jstar x y ≤ m :=
  ⟨fun h => Nat.find_min' _ h, fun h => (Nat.find_spec (exists_agree x y)).mono h⟩

theorem eq_of_jstar_eq_zero {x y : Fin (2 ^ n)} (h : jstar x y = 0) : x = y := by
  have := agree_iff_jstar_le.2 h.le
  unfold agree at this
  simpa [Fin.ext_iff] using this

/-- **The value from `j*`.** If `j* ≠ 0`, bit `j* - 1` is the highest bit where `x` and `y`
differ, and `x > y` iff this bit of `x` is set. -/
theorem value_eq_testBit {x y : Fin (2 ^ n)} (h : jstar x y ≠ 0) :
    (greaterThan n).value x y = x.val.testBit (jstar x y - 1) := by
  obtain ⟨j, hj⟩ : ∃ j, jstar x y = j + 1 := ⟨jstar x y - 1, by omega⟩
  have hagree : agree x y (j + 1) := agree_iff_jstar_le.2 hj.le
  have hnot : ¬ agree x y j := fun h' => by
    have := agree_iff_jstar_le.1 h'
    omega
  rw [hj, Nat.add_sub_cancel, greaterThan_value, Nat.testBit_eq_decide_div_mod_eq]
  unfold agree at hagree hnot
  set X := x.val / 2 ^ j
  set Y := y.val / 2 ^ j
  have hhalf : X / 2 = Y / 2 := by
    simp only [X, Y, Nat.div_div_eq_div_mul, ← pow_succ]
    exact hagree
  have hlt : y < x ↔ Y < X := by
    constructor
    · intro hyx
      exact lt_of_le_of_ne (Nat.div_le_div_right hyx.le) fun e => hnot e.symm
    · intro hYX
      by_contra hxy
      exact absurd (Nat.div_le_div_right (c := 2 ^ j) (not_lt.1 hxy)) (not_le.2 hYX)
  have hX := Nat.div_add_mod X 2
  have hY := Nat.div_add_mod Y 2
  have hX2 := Nat.mod_lt X two_pos
  have hY2 := Nat.mod_lt Y two_pos
  rw [decide_eq_decide, hlt]
  omega

/-- The bit Alice announces at the leaf `b` of the search tree: the value of `GT` if `b = j*`. -/
def leafAnswer (b : ℕ) (x : Fin (2 ^ n)) : Bool :=
  if b = 0 then false else x.val.testBit (b - 1)

theorem leafAnswer_jstar (x y : Fin (2 ^ n)) :
    leafAnswer (jstar x y) x = (greaterThan n).value x y := by
  unfold leafAnswer
  split_ifs with h
  · rw [eq_of_jstar_eq_zero h]
    simp
  · exact (value_eq_testBit h).symm

/-! ### The top bits -/

/-- The bits of `x` of index `≥ j`, as an `n`-bit string. -/
def topBits (j : ℕ) (x : Fin (2 ^ n)) : Fin n → Bool :=
  fun i => decide (j ≤ i.val) && x.val.testBit i

theorem topBits_eq_iff {x y : Fin (2 ^ n)} {j : ℕ} : topBits j x = topBits j y ↔ agree x y j := by
  constructor
  · intro h
    unfold agree
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i + j < n
    · have := congrFun h ⟨i + j, hi⟩
      simpa [topBits] using this
    · have hle : 2 ^ n ≤ 2 ^ (i + j) := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt hle),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt hle)]
  · intro h
    funext i
    simp only [topBits]
    by_cases hi : j ≤ i.val
    · have := congrArg (fun z => z.testBit (i.val - j)) h
      simp only [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi] at this
      simp [hi, this]
    · simp [hi]

/-! ### The one-sided prefix test -/

/-- The prefix test with hash strings `s`: the parity test on the top bits from `j` on. -/
def testProtocol (t j : ℕ) (s : Fin t → Fin n → Bool) :
    Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) Bool :=
  (parityProtocol t s).comap (topBits j) (topBits j)

/-- The answer of the prefix test: `true` iff all `t` parities of the top bits match. -/
def testAnswer (t j : ℕ) (s : Fin t → Fin n → Bool) (x y : Fin (2 ^ n)) : Bool :=
  decide (∀ r, dot (topBits j x) (s r) = dot (topBits j y) (s r))

@[simp] theorem run_testProtocol (t j : ℕ) (s : Fin t → Fin n → Bool) (x y : Fin (2 ^ n)) :
    (testProtocol t j s).run x y = testAnswer t j s x y := by
  simp [testProtocol, testAnswer, run_parityProtocol]

theorem depth_testProtocol (t j : ℕ) (s : Fin t → Fin n → Bool) :
    (testProtocol t j s).depth ≤ t + 1 := by
  simpa [testProtocol] using depth_parityProtocol t s

/-- The law of one hash string: uniform on `Fin n → Bool`. -/
noncomputable def hashDist (n : ℕ) : FinDist (Fin n → Bool) :=
  FinDist.unif (Fin n → Bool)

/-- The law of the `t` hash strings of one test: independent and uniform. -/
noncomputable def testDist (n t : ℕ) : FinDist (Fin t → Fin n → Bool) :=
  (hashDist n).pi t

/-- If `x` and `y` agree above `j`, the test always answers `true`. -/
theorem testAnswer_of_agree {t j : ℕ} (s : Fin t → Fin n → Bool) {x y : Fin (2 ^ n)}
    (h : agree x y j) : testAnswer t j s x y = true := by
  simp [testAnswer, topBits_eq_iff.2 h]

/-- If `x` and `y` do not agree above `j`, the test answers `true` with probability exactly
`(1/2)^t`. -/
theorem sum_testDist_testAnswer (t j : ℕ) {x y : Fin (2 ^ n)} (h : ¬ agree x y j) :
    ∑ s, (testDist n t).prob s * (if testAnswer t j s x y = true then 1 else 0) =
      (1 / 2 : ℝ) ^ t := by
  have hne : topBits j x ≠ topBits j y := fun e => h (topBits_eq_iff.1 e)
  simp only [testAnswer, decide_eq_true_eq]
  exact sum_pi_unif_dot_eq t hne

/-- **One-sided error of the prefix test.** The test answer differs from the truth
`decide (agree x y j)` with probability at most `(1/2)^t`. -/
theorem sum_testDist_wrong_le (t j : ℕ) (x y : Fin (2 ^ n)) :
    ∑ s, (testDist n t).prob s *
        (if testAnswer t j s x y = decide (agree x y j) then 0 else 1) ≤ (1 / 2 : ℝ) ^ t := by
  by_cases h : agree x y j
  · simp only [testAnswer_of_agree _ h, decide_eq_true h, ite_true, mul_zero,
      Finset.sum_const_zero]
    positivity
  · refine le_of_eq (Eq.trans ?_ (sum_testDist_testAnswer t j h))
    refine Finset.sum_congr rfl fun s _ => ?_
    cases testAnswer t j s x y <;> simp [h]

end CommunicationComplexity.GreaterThan.Search
