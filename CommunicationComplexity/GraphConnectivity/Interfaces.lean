import CommunicationComplexity.Nondeterministic.Certificate
import CommunicationComplexity.GraphConnectivity.PermutationProblem
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Target statements for the graph-connectivity application

This file states, but does not prove, the results that later milestones must establish:

* `BConnLowerBound`: the lower bound in Theorem 4.1, the core application (Milestone 5).
  **Proved** as `GraphConnectivity.bconn_lowerBound` in `NondeterministicLowerBound.lean`, with
  `c = 1/5`;
* `BConnUpperBound`: the matching upper bound, completing Theorem 4.1 (Milestone 6).
  **Proved** as `GraphConnectivity.bconn_upperBound` in `UpperBound.lean`, and `Theorem41` as
  `GraphConnectivity.theorem41`;
* `Lemma46`: the entropy estimate of Lemma 4.6 (Milestone 4). **Proved** as
  `GraphConnectivity.lemma46` in `EntropyBound.lean`, with `K = 4`.

Each is a `Prop`-valued definition, so nothing here is assumed. A later milestone discharges a
statement by proving a theorem whose type is that definition. The `*_iff` theorems restate the
definitions by `Iff.rfl`. They exist so that `lean-loop` can protect the statement text, since it
protects theorem types but not definition bodies. Changing a definition without changing its
`*_iff` theorem breaks the build, and changing the theorem shows up as statement drift.

Asymptotic notation is replaced by explicit quantifiers. The paper's `O(log log n)` becomes
`K * logLogError n` for a single constant `K`. Logarithms are `Real.logb 2`.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv

/-- The regularized `O(log log n)` term `E(n) = 1 + log₂ (log₂ (n + 2))`. For every `n` it is at
least `1`, and it grows like `log₂ log₂ n`. -/
noncomputable def logLogError (n : ℕ) : ℝ :=
  1 + Real.logb 2 (Real.logb 2 (n + 2))

/-- The definition of `E(n)`, stated as a theorem so that `lean-loop` protects its text. -/
theorem logLogError_eq (n : ℕ) : logLogError n = 1 + Real.logb 2 (Real.logb 2 ((n : ℝ) + 2)) :=
  rfl

/-- **Theorem 4.1, lower bound.** Certifying connectivity of `BConn n` requires `Ω(n log n)`
bits. For some `c > 0`, every cost-`k` 1-certificate system for `BConn n` with `n ≥ n₀` has
`c · n · log₂ n ≤ k`. Once `N₁` is defined as the least cost (Milestone 1), this is the bound
`c n log₂ n ≤ N₁(BConn n)`.
Here `n` counts one side, so the paper's `N = 2n`. -/
def BConnLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ,
    HasCertificates (BConn n) true k → c * n * Real.logb 2 n ≤ k

theorem bconnLowerBound_iff :
    BConnLowerBound ↔
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ,
        HasCertificates (BConn n) true k → c * n * Real.logb 2 n ≤ k :=
  Iff.rfl

/-- **Theorem 4.1, upper bound.** `N₁(BConn n) = O(n log n)`: for all large `n` there are
1-certificate systems of cost at most `C · n · log₂ n`. -/
def BConnUpperBound : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ k : ℕ,
    (k : ℝ) ≤ C * n * Real.logb 2 n ∧ HasCertificates (BConn n) true k

theorem bconnUpperBound_iff :
    BConnUpperBound ↔
      ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ k : ℕ,
        (k : ℝ) ≤ C * n * Real.logb 2 n ∧ HasCertificates (BConn n) true k :=
  Iff.rfl

/-- **Theorem 4.1** for the permutation problem: `N₁(BConn n) = Θ(n log n)`. -/
def Theorem41 : Prop :=
  BConnLowerBound ∧ BConnUpperBound

/-- **Lemma 4.6.** There is one constant `K ≥ 0` that works for every `n ≥ 2`, every nonempty
set `A` of Alice's permutations, and every `b` such that `b⁻¹ * a` is a full cycle for all
`a ∈ A`. For such data, the average of `log₂ (|𝒲_{(u, b⁻¹(a u))}(b)| + 1)` over independent
uniform `u ∈ Fin n` and `a ∈ A` is at most `log₂ n - log₂ |A| / (2n) + K · E(n)`.

The paper states this for `b ∈ B`, where `A × B` is a 1-monochromatic rectangle of `BConn n`.
Its proof uses only that `b⁻¹ a` is an `n`-cycle for each `a ∈ A`, which is the hypothesis here.
The paper's `ℍ(A)` is the entropy of a uniform `A ∼ 𝒜`, which equals `log₂ |A|`. -/
def Lemma46 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (A : Finset (Perm (Fin n))) (b : Perm (Fin n)),
    A.Nonempty → (∀ a ∈ A, IsFullCycle (b⁻¹ * a)) →
      (∑ u : Fin n, ∑ a ∈ A,
          Real.logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) / (n * A.card) ≤
        Real.logb 2 n - Real.logb 2 A.card / (2 * n) + K * logLogError n

theorem lemma46_iff :
    Lemma46 ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (A : Finset (Perm (Fin n))) (b : Perm (Fin n)),
        A.Nonempty → (∀ a ∈ A, IsFullCycle (b⁻¹ * a)) →
          (∑ u : Fin n, ∑ a ∈ A,
              Real.logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) / (n * A.card) ≤
            Real.logb 2 n - Real.logb 2 A.card / (2 * n) + K * logLogError n :=
  Iff.rfl

end CommunicationComplexity.GraphConnectivity
