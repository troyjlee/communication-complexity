import CommunicationComplexity

/-!
# Sanity checks for Exact-`N`

These examples test Stage 7 of `NOF_PLAN.md` (`NOF/ExactN.lean`):

* **the fooling input is valid for both signs of the side**: at `N = 4`, the corner
  `(1, 1), (1, 3), (3, 1)` (side `+2`, `x₂ > x₁`) gives the fooling input `(1, 1, 0)`, and the
  corner `(2, 2), (2, 1), (1, 2)` (side `−1`, `x₂ < x₁`) gives `(2, 2, 1)`. In both cases the third
  entry is the integer `N − x₁ − y₁ − d`, without truncation, the input agrees with the three
  1-inputs off the right coordinates, and it is a 0-input;
* **the three numbers of the upper bound** form the progression `13, 14, 15` on the input
  `(1, 2, 0)` at `N = 4` (`d = 1`), and coincide (`13`) on `(1, 2, 1)`, whose sum is `N`;
* **the protocol runs** at `N = 4` with the identity coloring of `range 21` (every class a
  singleton), on a 1-input and a 0-input, at cost at most `⌈log₂ 21⌉ + 2 = 7`;
* **`N = 0`**: one bit-free protocol computes `exactN 0` (its only input is a 1-input), the
  coloring construction gives cost `2` with one color, and consequently the hypothesis of
  `not_hasNOFProtocol_exactN` fails at `c = 0, N = 0` (it is not vacuous);
* `exactN 1` needs at least one bit, so the problem is not trivial;
* **satisfiability**: for every `c` the hypothesis of `not_hasNOFProtocol_exactN` holds for some
  `N`, and the theorem then rules out cost `c`;
* instances of `exactNLowerBound` and `exactNUpperBound` (cost at most `35` at `N = 2`).
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.NOF Finset

/-! ### The fooling input, side `+2` (`x₂ > x₁`) -/

/-- The corner `(1, 1), (1, 3), (3, 1)` lies in the triangle at `N = 4`; it is a corner with
`x₁ + y₂ = x₂ + y₁`. -/
example : (1, 1) ∈ ExactN.triangle 4 ∧ (1, 3) ∈ ExactN.triangle 4 ∧
    (3, 1) ∈ ExactN.triangle 4 ∧ 1 + 3 = 3 + 1 := by
  decide

/-- Its fooling input is `(1, 1, 0)`; the last entry is `N − x₁ − y₁ − d = 4 − 1 − 1 − 2` in
`ℤ`, so nothing is truncated. -/
example : ExactN.foolingInput 4 1 1 3 = ![1, 1, 0] ∧
    ((ExactN.foolingInput 4 1 1 3 2 : ℕ) : ℤ) = 4 - 1 - 1 - (3 - 1) := by
  decide

/-- It agrees with the 1-inputs of `(3, 1)`, `(1, 3)`, `(1, 1)` off coordinates `0`, `1`, `2`. -/
example : (∀ j, j ≠ 0 → ExactN.oneInput 4 (3, 1) j = ExactN.foolingInput 4 1 1 3 j) ∧
    (∀ j, j ≠ 1 → ExactN.oneInput 4 (1, 3) j = ExactN.foolingInput 4 1 1 3 j) ∧
    (∀ j, j ≠ 2 → ExactN.oneInput 4 (1, 1) j = ExactN.foolingInput 4 1 1 3 j) := by
  decide

/-- The three 1-inputs are 1-inputs and the fooling input is a 0-input. -/
example : (exactN 4).value (ExactN.oneInput 4 (3, 1)) = true ∧
    (exactN 4).value (ExactN.oneInput 4 (1, 3)) = true ∧
    (exactN 4).value (ExactN.oneInput 4 (1, 1)) = true ∧
    (exactN 4).value (ExactN.foolingInput 4 1 1 3) = false := by
  decide

/-! ### The fooling input, side `−1` (`x₂ < x₁`) -/

/-- The corner `(2, 2), (2, 1), (1, 2)` lies in the triangle at `N = 4`. -/
example : (2, 2) ∈ ExactN.triangle 4 ∧ (2, 1) ∈ ExactN.triangle 4 ∧
    (1, 2) ∈ ExactN.triangle 4 ∧ 2 + 1 = 1 + 2 := by
  decide

/-- Its fooling input is `(2, 2, 1)`; the last entry is `N − x₁ − y₁ − d = 4 − 2 − 2 + 1` in `ℤ`,
which exceeds the last entry `0` of the 1-input of `(2, 2)`. -/
example : ExactN.foolingInput 4 2 2 1 = ![2, 2, 1] ∧
    ((ExactN.foolingInput 4 2 2 1 2 : ℕ) : ℤ) = 4 - 2 - 2 - (1 - 2) := by
  decide

example : (∀ j, j ≠ 0 → ExactN.oneInput 4 (1, 2) j = ExactN.foolingInput 4 2 2 1 j) ∧
    (∀ j, j ≠ 1 → ExactN.oneInput 4 (2, 1) j = ExactN.foolingInput 4 2 2 1 j) ∧
    (∀ j, j ≠ 2 → ExactN.oneInput 4 (2, 2) j = ExactN.foolingInput 4 2 2 1 j) ∧
    (exactN 4).value (ExactN.foolingInput 4 2 2 1) = false := by
  decide

/-- The general value lemma at the side `−1` corner: a 1-input iff `x₁ = x₂`. -/
example : (exactN 4).value (ExactN.foolingInput 4 2 2 1) = decide (2 = 1) :=
  ExactN.exactN_value_foolingInput (by norm_num) (by norm_num) (by norm_num)

/-! ### The three numbers of the upper bound -/

/-- On `(1, 2, 0)` at `N = 4` (`d = 1`): `s = 13`, `s + d = 14`, `s + 2d = 15`. -/
example : ExactN.num2 4 ![1, 2, 0] = 13 ∧ ExactN.num0 4 ![1, 2, 0] = 14 ∧
    ExactN.num1 4 ![1, 2, 0] = 15 := by
  decide

/-- The progression identity of `ExactN.num2_add_num1` on that input. -/
example : ExactN.num2 4 ![1, 2, 0] + ExactN.num1 4 ![1, 2, 0] =
    ExactN.num0 4 ![1, 2, 0] + ExactN.num0 4 ![1, 2, 0] :=
  ExactN.num2_add_num1 _

/-- On `(1, 2, 1)`, whose sum is `N = 4`, the three numbers coincide. -/
example : ExactN.num2 4 ![1, 2, 1] = 13 ∧ ExactN.num0 4 ![1, 2, 1] = 13 ∧
    ExactN.num1 4 ![1, 2, 1] = 13 := by
  decide

/-- The integer forms `s + d` and `s + 2d` at a 0-input with `d < 0`: on `(4, 4, 4)` at `N = 4`,
`d = −8`, `s = 20`, `s + d = 12`, `s + 2d = 4`. -/
example : ExactN.num2 4 ![4, 4, 4] = 20 ∧ ExactN.num0 4 ![4, 4, 4] = 12 ∧
    ExactN.num1 4 ![4, 4, 4] = 4 ∧
    (ExactN.num0 4 ![4, 4, 4] : ℤ) = ExactN.num2 4 ![4, 4, 4] + (4 - 4 - 4 - 4) := by
  decide

/-! ### The protocol at `N = 4` -/

/-- The identity coloring of `range 21`: within `range 21` every class is a singleton. -/
private def idColor : ℕ → Fin 21 := fun n => Fin.ofNat 21 n

private theorem idColor_threeAPFree (j : Fin 21) :
    ThreeAPFree {z : ℕ | z < 5 * 4 + 1 ∧ idColor z = j} :=
  Set.Subsingleton.threeAPFree fun a ha b hb => by
    have h := ha.2.trans hb.2.symm
    simp only [idColor, Fin.ext_iff, Fin.val_ofNat] at h
    rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at h

/-- The protocol accepts the 1-input `(1, 2, 1)` and rejects the 0-input `(1, 2, 0)`. -/
example : (ExactN.protocol 4 idColor).run ![1, 2, 1] = true ∧
    (ExactN.protocol 4 idColor).run ![1, 2, 0] = false := by
  rw [ExactN.run_protocol, ExactN.run_protocol]
  decide

/-- It is correct on every input, at cost at most `⌈log₂ 21⌉ + 2 = 7`. -/
example : (∀ x, (ExactN.protocol 4 idColor).run x = (exactN 4).value x) ∧
    (ExactN.protocol 4 idColor).depth ≤ 7 := by
  refine ⟨ExactN.run_protocol_eq 4 idColor idColor_threeAPFree, ?_⟩
  have h : Nat.clog 2 21 = 5 := by decide
  have := ExactN.depth_protocol_le 4 idColor
  omega

/-! ### `N = 0` and small `N` -/

/-- At `N = 0` the only input is a 1-input, so no bit is needed. -/
private theorem hasNOFProtocol_exactN_zero : HasNOFProtocol (exactN 0) 0 :=
  ⟨.output true, le_rfl, fun x _ => by
    have h : ∀ i, x i = 0 := fun i => Subsingleton.elim (α := Fin 1) _ _
    simp [h]⟩

/-- At `N = 0` the coloring construction works with one color, at cost `2`. -/
example : HasNOFProtocol (exactN 0) 2 :=
  ExactN.hasNOFProtocol_of_coloring 0 (fun _ => (0 : Fin 1))
    fun _ => Set.Subsingleton.threeAPFree fun a ha b hb => by
      have := ha.1
      have := hb.1
      omega

/-- The Behrend form of the upper bound holds at `N = 0` too. -/
example : ∃ K : ℕ, HasNOFProtocol (exactN 0) (Nat.clog 2 K + 2) := by
  obtain ⟨K, -, h⟩ := ExactN.hasNOFProtocol_exactN_behrend 0
  exact ⟨K, h⟩

/-- So the hypothesis of the explicit lower bound fails at `c = 0`, `N = 0`: the corners bound
is not trivially small. -/
example : ¬ cornersTheoremBound ((1 / 2 ^ (0 + 1) : ℝ) / 9) ≤ 0 + 1 := fun h =>
  not_hasNOFProtocol_exactN 0 0 h hasNOFProtocol_exactN_zero

/-- `exactN 1` needs at least one bit: `(1, 0, 0)` is a 1-input and `(1, 1, 0)` a 0-input. -/
example : ¬ HasNOFProtocol (exactN 1) 0 := by
  rintro ⟨π, hπ, hrun⟩
  cases π with
  | output o =>
    have h1 := hrun ![1, 0, 0] (Set.mem_univ _)
    have h2 := hrun ![1, 1, 0] (Set.mem_univ _)
    simp only [NOFProtocol.run_output] at h1 h2
    rw [h1] at h2
    revert h2
    decide
  | speak i f hf next => simp at hπ

/-! ### Satisfiability and instances -/

/-- For every `c` the hypothesis of `not_hasNOFProtocol_exactN` holds for some `N`. -/
example (c : ℕ) : ∃ N : ℕ, cornersTheoremBound ((1 / 2 ^ (c + 1) : ℝ) / 9) ≤ N + 1 :=
  ⟨cornersTheoremBound ((1 / 2 ^ (c + 1) : ℝ) / 9), Nat.le_succ _⟩

/-- An instance of the explicit lower bound: three bits do not suffice at the threshold. -/
example : ¬ HasNOFProtocol (exactN (cornersTheoremBound ((1 / 2 ^ (3 + 1) : ℝ) / 9))) 3 :=
  not_hasNOFProtocol_exactN 3 _ (Nat.le_succ _)

/-- An instance of `exactNLowerBound`: ten bits fail for all large `N`. -/
example : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ¬ HasNOFProtocol (exactN N) 10 :=
  exactNLowerBound 10

/-- An instance of the explicit upper bound: at `N = 2`, `35 √(log₂ 2) = 35` bits suffice. -/
example : ∃ c : ℕ, c ≤ 35 ∧ HasNOFProtocol (exactN 2) c := by
  obtain ⟨c, hc, h⟩ := ExactN.hasNOFProtocol_exactN_le 2 le_rfl
  refine ⟨c, ?_, h⟩
  have h2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat]
    exact Real.logb_self_eq_one one_lt_two
  rw [h2, Real.sqrt_one, mul_one] at hc
  exact_mod_cast hc

/-- `exactNUpperBound` gives a constant with a protocol for every `N ≥ 2`. -/
example : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∃ c : ℕ, (c : ℝ) ≤ C * Real.sqrt (Real.logb 2 N) ∧ HasNOFProtocol (exactN N) c :=
  exactNUpperBound

end CommunicationComplexityChecks
