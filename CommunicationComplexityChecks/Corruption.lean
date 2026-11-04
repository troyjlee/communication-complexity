import CommunicationComplexity

/-!
# Sanity checks for the corruption bound

Concrete instances on one-bit inputs, where every rectangle can be checked by cases:

* equality on one bit under the uniform distribution, for both outputs `b = true` and
  `b = false`. Each gives a `CorruptionBound` with `M = 1/4`. The corruption theorem then rules
  out public-coin protocols of cost `0` and error `1/40`.
* a promise problem: equality on one bit with the input `(true, true)` excluded, under the
  uniform distribution on the three valid inputs. Rectangles may contain the excluded input,
  which has mass `0`. For `b = false` the bound is `M = 1/3`, and it rules out cost `0` with
  error `1/30`.

The remaining checks exercise the interface: the empty rectangle forces `0 ≤ M`, the finite
maximum, and complementation.
-/

namespace CommunicationComplexityChecks.Corruption

open CommunicationComplexity

/-- An event on `Bool × Bool` has mass equal to the sum over its four points. -/
theorem eventMass_bool2 (μ : FinDist (Bool × Bool)) (S : Set (Bool × Bool))
    [DecidablePred (· ∈ S)] :
    μ.eventMass S = (if (false, false) ∈ S then μ.prob (false, false) else 0) +
      (if (false, true) ∈ S then μ.prob (false, true) else 0) +
      (if (true, false) ∈ S then μ.prob (true, false) else 0) +
      (if (true, true) ∈ S then μ.prob (true, true) else 0) := by
  rw [FinDist.eventMass_eq_sum_ite, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  ring

/-! ### Equality on one bit -/

/-- Equality on one bit. -/
def eqBool : Problem Bool Bool := Problem.total fun x y => decide (x = y)

/-- The uniform distribution on `Bool × Bool`. -/
noncomputable def unif4 : FinDist (Bool × Bool) := FinDist.uniform Finset.univ Finset.univ_nonempty

theorem unif4_prob (p : Bool × Bool) : unif4.prob p = 1 / 4 := by
  rw [unif4, FinDist.uniform_prob, ite_eq_left (Finset.mem_univ p)]
  norm_num [Finset.card_univ]

/-- Under the uniform distribution, a `1/4`-almost `true`-monochromatic rectangle of `eqBool`
has mass at most `1/4`: it cannot contain an off-diagonal input together with a diagonal one. -/
theorem eqBool_corruption_true : CorruptionBound eqBool unif4 true (1 / 4) (1 / 4) := by
  classical
  intro A B hAB
  simp only [eventMass_bool2, unif4_prob] at hAB ⊢
  by_cases a0 : false ∈ A <;> by_cases a1 : true ∈ A <;> by_cases b0 : false ∈ B <;>
    by_cases b1 : true ∈ B <;> simp [eqBool, a0, a1, b0, b1] at hAB ⊢ <;> linarith

/-- The same for the output `false`. -/
theorem eqBool_corruption_false : CorruptionBound eqBool unif4 false (1 / 4) (1 / 4) := by
  classical
  intro A B hAB
  simp only [eventMass_bool2, unif4_prob] at hAB ⊢
  by_cases a0 : false ∈ A <;> by_cases a1 : true ∈ A <;> by_cases b0 : false ∈ B <;>
    by_cases b1 : true ∈ B <;> simp [eqBool, a0, a1, b0, b1] at hAB ⊢ <;> linarith

theorem eqBool_mass (b : Bool) : unif4.eventMass {p | eqBool.value p.1 p.2 = b} = 1 / 2 := by
  classical
  rw [eventMass_bool2]
  simp only [unif4_prob]
  cases b <;> simp [eqBool] <;> norm_num

/-- `b = true`: no public-coin protocol of cost `0` has error `1/40`:
`1/2 - 1/40 - 4/40 = 3/8 > 1/4 = 2^0 · M`. -/
example : ¬ HasPublicCoinProtocol eqBool (1 / 40) 0 := fun h => by
  have := h.corruption_le (fun p _ => Set.mem_univ p) (by norm_num) eqBool_corruption_true
  rw [eqBool_mass] at this
  norm_num at this

/-- `b = false`: the same conclusion from the other output. -/
example : ¬ HasPublicCoinProtocol eqBool (1 / 40) 0 := fun h => by
  have := h.corruption_le (fun p _ => Set.mem_univ p) (by norm_num) eqBool_corruption_false
  rw [eqBool_mass] at this
  norm_num at this

/-! ### A proper promise -/

/-- Equality on one bit, with the input `(true, true)` outside the promise. -/
def eqPromise : Problem Bool Bool where
  domain := {p | p ≠ (true, true)}
  value x y := decide (x = y)

/-- The valid inputs of `eqPromise`. -/
def valid3 : Finset (Bool × Bool) := Finset.univ.erase (true, true)

theorem valid3_nonempty : valid3.Nonempty := ⟨(false, false), by decide⟩

/-- The uniform distribution on the three valid inputs. -/
noncomputable def unif3 : FinDist (Bool × Bool) := FinDist.uniform valid3 valid3_nonempty

theorem unif3_prob (p : Bool × Bool) : unif3.prob p = if p = (true, true) then 0 else 1 / 3 := by
  have hcard : valid3.card = 3 := by decide
  rw [unif3, FinDist.uniform_prob, hcard]
  by_cases hp : p = (true, true)
  · subst hp
    simp [valid3]
  · simp [valid3, hp]

theorem unif3_support (p : Bool × Bool) (hp : unif3.prob p ≠ 0) : p ∈ eqPromise.domain := by
  intro h
  rw [unif3_prob, ite_eq_left h] at hp
  exact hp rfl

/-- A `1/4`-almost `false`-monochromatic rectangle has mass at most `1/3`, even when it contains
the input `(true, true)` outside the promise. -/
theorem eqPromise_corruption_false : CorruptionBound eqPromise unif3 false (1 / 4) (1 / 3) := by
  classical
  intro A B hAB
  simp only [eventMass_bool2, unif3_prob] at hAB ⊢
  by_cases a0 : false ∈ A <;> by_cases a1 : true ∈ A <;> by_cases b0 : false ∈ B <;>
    by_cases b1 : true ∈ B <;> simp [eqPromise, a0, a1, b0, b1] at hAB ⊢ <;> linarith

/-- Cost `0` and error `1/30` are impossible: `2/3 - 1/30 - 4/30 = 1/2 > 1/3`. -/
example : ¬ HasPublicCoinProtocol eqPromise (1 / 30) 0 := fun h => by
  have := h.corruption_le unif3_support (by norm_num) eqPromise_corruption_false
  have hmass : unif3.eventMass {p | eqPromise.value p.1 p.2 = false} = 2 / 3 := by
    classical
    rw [eventMass_bool2]
    simp only [unif3_prob]
    simp [eqPromise]
    norm_num
  rw [hmass] at this
  norm_num at this

/-! ### Interface -/

-- The empty rectangle forces `0 ≤ M`.
example {X Y : Type*} [Fintype X] [Fintype Y] {P : Problem X Y} {ν : FinDist (X × Y)} {b : Bool}
    {δ M : ℝ} (hM : CorruptionBound P ν b δ M) : 0 ≤ M := hM.nonneg

-- The predicate is the finite maximum `δ-mono_ν(f) ≤ M`.
example : maxAlmostMonoMass eqBool unif4 true (1 / 4) ≤ 1 / 4 :=
  corruptionBound_iff_maxAlmostMonoMass_le.1 eqBool_corruption_true

-- Complementing the problem exchanges the two outputs.
example : CorruptionBound eqBool.compl unif4 true (1 / 4) (1 / 4) :=
  corruptionBound_compl_iff.2 eqBool_corruption_false

-- The logarithmic form: `log₂ ((3/8) / (1/4)) ≤ c` for every public-coin protocol of error
-- `1/40` for `eqBool`.
example {c : ℕ} (h : HasPublicCoinProtocol eqBool (1 / 40) c) :
    Real.logb 2 ((1 / 2 - 1 / 40 - (1 / 40) / (1 / 4)) / (1 / 4)) ≤ c := by
  have := h.logb_le_of_corruption (fun p _ => Set.mem_univ p) (by norm_num) eqBool_corruption_true
    (by rw [eqBool_mass]; norm_num)
  rwa [eqBool_mass] at this

/-! ### Dense families (Stage 3) -/

-- With one member `{0, 1}` in `U = {0, 1, 2, 3}`, the coordinates `2` and `3` are rare.
example : rare (Finset.range 4) {{0, 1}} = {2, 3} := by decide

-- The entropy gap and the threshold exponent are positive.
example : 0 < entropyGap := entropyGap_pos
example : 0 < denseExponent := denseExponent_pos

-- A fair coin has one bit of entropy.
example : binEntropyBits (1 / 2) = 1 := by
  rw [binEntropyBits, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv,
    div_self (Real.log_pos (by norm_num)).ne']

/-! ### The hard distribution and sampling (Stage 2), on the smallest slice `k = 1`

The ground set is `Fin 3`; the `k`-sets are singletons. `S_0` has the `6` ordered pairs of
distinct singletons and `S_1` the `3` pairs of equal ones. A partition `(T, i)` has `|T| = 1`. -/

section Sampling

open CommunicationComplexity.Disjointness

example : (slice 1 0).card = 6 := by decide
example : (slice 1 1).card = 3 := by decide
example : (parts 1).card = 6 := by decide

-- The distinguished coordinate: `({0}, {0}) ∈ S_1` is compatible in mode `(1, 1)` exactly with
-- the partitions `(T, 0)`, of which there are two.
example : ((parts 1).filter fun p => Compat true true p ({0}, {0})).card = 2 := by decide
-- `({0}, {1}) ∈ S_0` is compatible in mode `(0, 0)` only with `({1}, 2)`.
example : ((parts 1).filter fun p => Compat false false p ({0}, {1})).card = 1 := by decide
example : ((parts 1).filter fun p => Compat false false p ({0}, {1})) = {({1}, 2)} := by decide
-- A pair in the wrong slice has no compatible partition.
example : ((parts 1).filter fun p => Compat true true p ({0}, {1})).card = 0 := by decide

-- The constants and the normalization `compatCount · |S_j| = |parts| · C(1, 1)²`.
example : compatCount 1 true true = 2 := by decide
example : compatCount 1 false false = 1 := by decide
example : compatCount 1 true false = 1 ∧ compatCount 1 false true = 1 := by decide

-- The swapped sum for `A = B = {{0}}`: one pair of `S_1`, counted `compatCount 1 true true = 2`
-- times, and no pair of `S_0`.
example : ∑ p ∈ parts 1, row 1 true {x | x = {0}} p * col 1 true {y | y = {0}} p = 2 := by
  decide
example : ∑ p ∈ parts 1, row 1 false {x | x = {0}} p * col 1 false {y | y = {0}} p = 0 := by
  decide

-- For `A = {{0}}` and `B = {{1}}`, the pair `({0}, {1}) ∈ S_0` is seen in modes `(0, 0)`,
-- `(1, 0)` and `(0, 1)`, once each, and never in mode `(1, 1)`.
example : ∑ p ∈ parts 1, row 1 false {x | x = {0}} p * col 1 false {y | y = {1}} p = 1 := by
  decide
example : ∑ p ∈ parts 1, row 1 true {x | x = {0}} p * col 1 false {y | y = {1}} p = 1 := by
  decide
example : ∑ p ∈ parts 1, row 1 false {x | x = {0}} p * col 1 true {y | y = {1}} p = 1 := by
  decide
example : ∑ p ∈ parts 1, row 1 true {x | x = {0}} p * col 1 true {y | y = {1}} p = 0 := by
  decide

end Sampling

/-! ### Razborov's lemma and the corruption witness (Stage 4) -/

section Witness

open CommunicationComplexity.Disjointness

-- The rational step behind the witness (5): a `1/38`-almost `true`-monochromatic rectangle with
-- `μ₀(R) = x`, `μ₁(R) = y` and Razborov's inequality has `ν(R) = (x + y)/2 ≤ 18τ`.
example (x y τ : ℝ) (h1 : y / 2 ≤ 1 / 38 * ((x + y) / 2))
    (h2 : x / 18 - τ ≤ y) : (x + y) / 2 ≤ 18 * τ := by
  linarith

-- `μ₁(R) = 0` forces `μ₀(R) ≤ 18τ`: rectangles avoiding `S_1` are small under `μ₀`.
example {k : ℕ} (hk : 1 ≤ k) (hlog : Real.logb 2 (2 * k + 1) ≤ denseExponent * k)
    (A B : Set (Finset (Pt k))) (h : (sliceDist hk true).eventMass (A ×ˢ B) = 0) :
    (sliceDist hk false).eventMass (A ×ˢ B) ≤ 18 * tau k := by
  have := razborov hk hlog A B
  linarith

-- The witness instantiates the general corruption bound for `b = true`.
example {k : ℕ} (hk : 1 ≤ k) (hlog : Real.logb 2 (2 * k + 1) ≤ denseExponent * k) :
    maxAlmostMonoMass (Examples.disjointness (4 * k - 1)) (hardDist hk) true (1 / 38) ≤
      18 * tau k :=
  corruptionBound_iff_maxAlmostMonoMass_le.1 (corruptionBound_hardDist hk hlog)

end Witness

/-! ### Randomized Disjointness (Stage 5) -/

section Randomized

open CommunicationComplexity.Examples

-- The corruption conversion: `ν(DISJ = true) - ε - ε/δ = 1/4` for `ε = 1/156`, `δ = 1/38`.
example : (1 : ℝ) / 2 - 1 / 156 - (1 / 156) / (1 / 38) = 1 / 4 := by norm_num

-- The `81`-fold majority: `2ε(4ε(1 - ε))^40 ≤ 1/156` at `ε = 1/3`, with `2 · 40 + 1 = 81` runs.
example : 2 * (1 / 3 : ℝ) * (4 * (1 / 3) * (1 - 1 / 3)) ^ 40 ≤ 1 / 156 := by norm_num

-- `18 · 2^(-7) < 1/4`, which turns the exponential bound into `κk - 7 ≤ c`.
example : (18 : ℝ) * (1 / 128) < 1 / 4 := by norm_num

-- Padding preserves the answer.
example : (disjointnessCastReduction (show 3 ≤ 5 by decide)).mapA {0, 2} = {0, 2} := by decide

-- The final statements, for public and private coins, and the matching upper bound.
example : ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ c : ℕ,
    HasPublicCoinProtocol (disjointness n) (1 / 3) c → a * (n : ℝ) ≤ (c : ℝ) :=
  disjointness_publicCoin_linear
example : ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ c : ℕ,
    HasPrivateCoinProtocol (disjointness n) (1 / 3) c → a * (n : ℝ) ≤ (c : ℝ) :=
  disjointness_privateCoin_linear
example (n : ℕ) : HasPublicCoinProtocol (disjointness n) (1 / 3) (n + 1) :=
  disjointness_publicCoin_upper n

end Randomized

end CommunicationComplexityChecks.Corruption
