import CommunicationComplexity

/-!
# Sanity checks for the Milestone 0 definitions

These examples test the orientation and boundary conventions of the definitions behind the target
statements in `CommunicationComplexity.GraphConnectivity.Interfaces`. They also show that the
statements are not vacuous:

* `BConn n` has 1-certificates of length `⌈log₂ n!⌉`, so `BConnLowerBound` constrains real
  certificate systems;
* certificate length `0` does not suffice for `BConn 3`, so `HasCertificates` is not trivially
  satisfiable;
* the hypotheses of `Lemma46` are satisfiable for every `n`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.GraphConnectivity Equiv

/-! ### Full cycles and `BConn` -/

-- `b⁻¹ * a` is the composite `b⁻¹ ∘ a`.
example (a b : Perm (Fin 3)) (u : Fin 3) : (b⁻¹ * a) u = b⁻¹ (a u) := rfl

example : IsFullCycle (finRotate 4) := by decide
example : ¬ IsFullCycle (swap (0 : Fin 4) 1 * swap 2 3) := by decide
-- The identity of a one-point type is a full cycle; on two points it is not.
example : IsFullCycle (1 : Perm (Fin 1)) := by decide
example : ¬ IsFullCycle (1 : Perm (Fin 2)) := by decide

example : (BConn 3).value (finRotate 3) 1 = true := by decide
example : (BConn 3).value 1 1 = false := by decide
-- The union of the matchings `a = (0 1)(2 3)` and `b = 1` has two components.
example : (BConn 4).value (swap 0 1 * swap 2 3) 1 = false := by decide
-- Acceptance depends only on `b⁻¹ * a`: with `a = finRotate 4`, `b = 1` and `c = swap 0 2`,
-- the input `(c * a, c * b)` is accepted, like `(a, b)`.
example : (BConn 4).value (swap 0 2 * finRotate 4) (swap 0 2) = true := by decide

/-! ### Cyclic order -/

-- `finRotate 4` sends `i ↦ i + 1`, so `0, 1, 2` follow the order `(0 1 2)` along it.
example : InCyclicOrder (finRotate 4) 0 1 2 := by decide
example : ¬ InCyclicOrder (finRotate 4) 0 2 1 := by decide
-- Along the inverse rotation the orientation reverses.
example : InCyclicOrder (finRotate 4)⁻¹ 0 2 1 := by decide
-- Rotations of the same cyclic order.
example : InCyclicOrder (finRotate 4) 1 2 0 ∧ InCyclicOrder (finRotate 4) 2 0 1 := by decide
-- The three points must be distinct.
example : ¬ InCyclicOrder (finRotate 4) 0 0 1 := by decide
example : ¬ InCyclicOrder (finRotate 4) 0 1 1 := by decide
-- Not a full cycle, so not a cyclic order: `σ = (0 1 2)` on `Fin 5` wraps around its orbit within
-- `5` steps, and both orientations hold. The definition is meant only for full cycles.
example : let σ : Perm (Fin 5) := swap 0 1 * swap 1 2
    ¬ IsFullCycle σ ∧ InCyclicOrder σ 0 1 2 ∧ InCyclicOrder σ 0 2 1 := by decide

/-! ### The paper's `𝒲` -/

-- For `A = {finRotate 4}` and `b = 1`, the cycle `b⁻¹ a` is `(0 1 2 3)`. Every `w ∉ {0, 1}`
-- satisfies `(w 0 1)`, because `1` immediately follows `0`.
example : compatibleSet {finRotate 4} 1 0 1 = {2, 3} := by
  ext w
  fin_cases w <;> simp [compatibleSet] <;> decide

-- For the pair `(0, 2)`: `(1 0 2)` fails since `1` comes after `0`, while `(3 0 2)` holds.
example : compatibleSet {finRotate 4} 1 0 2 = {3} := by
  ext w
  fin_cases w <;> simp [compatibleSet] <;> decide

-- Adding the reversed cycle to `A` leaves no compatible point.
example : compatibleSet {finRotate 4, (finRotate 4)⁻¹} 1 0 2 = ∅ := by
  ext w
  fin_cases w <;> simp [compatibleSet] <;> decide

/-! ### The target statements are not vacuous -/

/-- Alice can send her permutation, so `N₁(BConn n) ≤ ⌈log₂ n!⌉`. -/
theorem bconn_hasCertificates_clog (n : ℕ) :
    HasCertificates (BConn n) true (Nat.clog 2 n.factorial) :=
  hasCertificates_of_card_le _ _ (by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.le_pow_clog (by norm_num) _)

/-- Certificates of length `0` do not suffice for `BConn 3`: the accepting inputs
`(finRotate 3, 1)` and `(1, (finRotate 3)⁻¹)` would force the rejecting input `(1, 1)` to be
accepted. -/
theorem bconn_three_not_hasCertificates_zero : ¬ HasCertificates (BConn 3) true 0 := by
  rintro ⟨S⟩
  have h₁ := (S.correct (finRotate 3) 1 (by simp)).1 (by decide)
  have h₂ := (S.correct 1 (finRotate 3)⁻¹ (by simp)).1 (by decide)
  obtain ⟨w, hA, -⟩ := h₂
  obtain ⟨w', -, hB⟩ := h₁
  have hw : w' = w := Subsingleton.elim _ _
  subst hw
  have h₃ := (S.correct 1 1 (by simp)).2 ⟨w', hA, hB⟩
  revert h₃
  decide

/-- `Lemma46` is proved (`lemma46`, Milestone 4). Restated through its pinned `Iff.rfl` form, this
is exactly the protected statement text, so the proof is checked against that text. -/
example : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (A : Finset (Perm (Fin n))) (b : Perm (Fin n)),
    A.Nonempty → (∀ a ∈ A, IsFullCycle (b⁻¹ * a)) →
      (∑ u : Fin n, ∑ a ∈ A,
          Real.logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) / (n * A.card) ≤
        Real.logb 2 n - Real.logb 2 A.card / (2 * n) + K * logLogError n :=
  lemma46_iff.1 lemma46

/-- `BConnLowerBound` is proved (`bconn_lowerBound`, Milestone 5). Restated through its pinned
`Iff.rfl` form, this is the protected statement text. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ,
    HasCertificates (BConn n) true k → c * n * Real.logb 2 n ≤ k :=
  bconnLowerBound_iff.1 bconn_lowerBound

/-- `BConnUpperBound` and `Theorem41` are proved (Milestone 6), here through the pinned
`Iff.rfl` form of the upper bound. -/
example : ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ k : ℕ,
    (k : ℝ) ≤ C * n * Real.logb 2 n ∧ HasCertificates (BConn n) true k :=
  bconnUpperBound_iff.1 bconn_upperBound
example : Theorem41 := theorem41

/-- The hypotheses of `Lemma46` hold for `A = {finRotate n}` and `b = 1`, for every `n`. -/
theorem lemma46_hypotheses_satisfiable (n : ℕ) :
    ({finRotate n} : Finset (Perm (Fin n))).Nonempty ∧
      ∀ a ∈ ({finRotate n} : Finset (Perm (Fin n))), IsFullCycle ((1 : Perm (Fin n))⁻¹ * a) := by
  simp [isFullCycle_finRotate]

end CommunicationComplexityChecks
