import CommunicationComplexity.GraphConnectivity.Interfaces
import CommunicationComplexity.GraphConnectivity.ShrinkRectangle
import CommunicationComplexity.GraphConnectivity.Connectivity
import CommunicationComplexity.Randomized.Basic
import CommunicationComplexity.Probability.ConditionalEntropy
import CommunicationComplexity.Probability.Events

/-!
# Target statements for randomized connectivity (Zhang, Section 5)

This file states, but does not prove, the results of `RANDOMIZED_CONNECTIVITY_PLAN.md`: Zhang's
Theorem 5.1 (`docs/nondeterministic.pdf`, printed pages 14–21 = PDF pages 16–24), its
ingredients, and its graph form, Theorem 1.2.

* `ShrinkFiberBound`: equation (5). Shrinking at `(u, v)` is at most `(n+1)`-to-one on all of
  `Perm (Fin (n + 1))`.
* `Lemma46Weighted`: Lemma 4.6 for an arbitrary distribution on Alice's side, as footnote 13 of
  the paper asserts. `Lemma46` is the special case of a uniform distribution.
* `Lemma53`: Lemma 5.3, the analogue of Lemmas 4.5 and 4.6 for product distributions that are
  `δ`-close to 1-monochromatic.
* `Lemma52`: Lemma 5.2, the entropy recurrence `S_{n,δ} ≤ S'_{n,δ}`, stated for every product
  distribution rather than through a maximum.
* `BConnSmallErrorLowerBound`: the first case of the proof of Theorem 5.1, error at most
  `n^{-10}`.
* `BConnRandomizedLowerBound`: **Theorem 5.1**, `R_ε(bConn_N) = Ω(N log min(1/ε, N))` for
  `ε ∈ (0, 1/3)`.
* `ConnRandomizedLowerBound`: **Theorem 1.2**, the same bound for `N`-vertex graph
  connectivity with disjoint edge ownership.

Each is a `Prop`-valued definition, so nothing here is assumed. A later stage discharges a
statement by proving a theorem whose type is that definition. The `*_iff` theorems restate the
definitions by `Iff.rfl`, and `rejectMass_eq` and the `connRecBound_*` equations fix the two
auxiliary definitions, so that `lean-loop` can protect all of their texts.

Conventions are those of `Interfaces.lean`. `BConn n` counts the vertices on one side, so the
paper's `N = 2n`. Lemma 5.3 is stated for `n + 1` vertices because `shrink` maps
`Perm (Fin (n + 1))` to `Perm (Fin n)`. For `b` with `b u = v`, `shrink u v b` is the restriction
of `b`, which is the paper's extended `b_{(u,v)}` (Section 5.1). The paper's `O(log log n)` is
`K * logLogError n`. The paper's `δ ∈ [0, 1]` becomes `0 ≤ δ`, since the statements are trivial
or vacuous for `δ > 1`. The randomized model is the library's public-coin model with worst-case
error; private coins are weaker (`HasPrivateCoinProtocol.hasPublicCoin`), so the private-coin
bounds are corollaries.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv

/-! ### Auxiliary definitions -/

/-- `Δ(μ ⊗ ν)`: the probability that `BConn n` rejects `(a, b)` drawn from the product
distribution `μ ⊗ ν`. This is the paper's distance of `Q = μ ⊗ ν` from being 1-monochromatic.
Every product distribution on `Perm (Fin n) × Perm (Fin n)` is `μ.prod ν` for its marginals. -/
noncomputable def rejectMass {n : ℕ} (μ ν : FinDist (Perm (Fin n))) : ℝ :=
  (μ.prod ν).eventMass {p | (BConn n).value p.1 p.2 = false}

theorem rejectMass_eq {n : ℕ} (μ ν : FinDist (Perm (Fin n))) :
    rejectMass μ ν = (μ.prod ν).eventMass {p | (BConn n).value p.1 p.2 = false} :=
  rfl

/-- The paper's `S'_{n,δ}` (Lemma 5.2) with constant `K`: `S'_{1,δ} = 0` and, for `n ≥ 2`,
`(1 + 1/(4n)) S'_{n,δ} = S'_{n-1,δ} + 2 log₂ n + K (E(n) + √δ n³ log₂ n)`.
The value at `n = 0` is unused. -/
noncomputable def connRecBound (K δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    (connRecBound K δ (n + 1) + 2 * Real.logb 2 ((n : ℝ) + 2) +
        K * (logLogError (n + 2) + Real.sqrt δ * ((n : ℝ) + 2) ^ 3 * Real.logb 2 ((n : ℝ) + 2))) /
      (1 + 1 / (4 * ((n : ℝ) + 2)))

theorem connRecBound_zero (K δ : ℝ) : connRecBound K δ 0 = 0 :=
  rfl

theorem connRecBound_one (K δ : ℝ) : connRecBound K δ 1 = 0 :=
  rfl

theorem connRecBound_add_two (K δ : ℝ) (n : ℕ) :
    connRecBound K δ (n + 2) =
      (connRecBound K δ (n + 1) + 2 * Real.logb 2 ((n : ℝ) + 2) +
          K * (logLogError (n + 2) +
            Real.sqrt δ * ((n : ℝ) + 2) ^ 3 * Real.logb 2 ((n : ℝ) + 2))) /
        (1 + 1 / (4 * ((n : ℝ) + 2))) :=
  rfl

/-- The recurrence of Lemma 5.2 in the paper's multiplied-out form, for `n + 2 ≥ 2`. -/
theorem connRecBound_recurrence (K δ : ℝ) (n : ℕ) :
    (1 + 1 / (4 * ((n : ℝ) + 2))) * connRecBound K δ (n + 2) =
      connRecBound K δ (n + 1) + 2 * Real.logb 2 ((n : ℝ) + 2) +
        K * (logLogError (n + 2) + Real.sqrt δ * ((n : ℝ) + 2) ^ 3 * Real.logb 2 ((n : ℝ) + 2)) := by
  rw [connRecBound_add_two]
  have h : (0 : ℝ) < 1 + 1 / (4 * ((n : ℝ) + 2)) := by positivity
  field_simp

/-! ### Equation (5) and the weighted Lemma 4.6 -/

/-- **Equation (5).** For all `u, v` and `b`, at most `n + 1` permutations `b'` of
`Fin (n + 1)` have `b'_{(u,v)} = b_{(u,v)}`. Unlike Lemma 4.5 there is no rectangle, and `b u = v`
is allowed. -/
def ShrinkFiberBound : Prop :=
  ∀ (n : ℕ) (u v : Fin (n + 1)) (b : Perm (Fin (n + 1))),
    (Finset.univ.filter fun b' : Perm (Fin (n + 1)) => shrink u v b' = shrink u v b).card ≤ n + 1

theorem shrinkFiberBound_iff :
    ShrinkFiberBound ↔
      ∀ (n : ℕ) (u v : Fin (n + 1)) (b : Perm (Fin (n + 1))),
        (Finset.univ.filter fun b' : Perm (Fin (n + 1)) => shrink u v b' = shrink u v b).card ≤
          n + 1 :=
  Iff.rfl

/-- **Lemma 4.6 for an arbitrary distribution** (footnote 13). There is one constant `K ≥ 0`
such that for every `n ≥ 2`, every set `A` and every `b` with `b⁻¹ a` a full cycle for all
`a ∈ A`, and every distribution `μ` supported in `A`, the average over a uniform `u ∈ Fin n` and
`a ∼ μ` of `log₂ (|𝒲_{(u, b⁻¹(a u))}(b)| + 1)` is at most `log₂ n - H(μ)/(2n) + K E(n)`.
The set `𝒲` is computed from `A`, as in `Lemma46`. -/
def Lemma46Weighted : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (A : Finset (Perm (Fin n))) (b : Perm (Fin n)),
    (∀ a ∈ A, IsFullCycle (b⁻¹ * a)) → ∀ μ : FinDist (Perm (Fin n)),
      (∀ a, μ.prob a ≠ 0 → a ∈ A) →
        (∑ u : Fin n, ∑ a, μ.prob a *
            Real.logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) / n ≤
          Real.logb 2 n - μ.entropy / (2 * n) + K * logLogError n

theorem lemma46Weighted_iff :
    Lemma46Weighted ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (A : Finset (Perm (Fin n))) (b : Perm (Fin n)),
        (∀ a ∈ A, IsFullCycle (b⁻¹ * a)) → ∀ μ : FinDist (Perm (Fin n)),
          (∀ a, μ.prob a ≠ 0 → a ∈ A) →
            (∑ u : Fin n, ∑ a, μ.prob a *
                Real.logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) / n ≤
              Real.logb 2 n - μ.entropy / (2 * n) + K * logLogError n :=
  Iff.rfl

/-! ### Lemmas 5.3 and 5.2 -/

/-- **Lemma 5.3.** There is one constant `K ≥ 0` such that for every `n ≥ 1`, `δ ≥ 0` and
distributions `μ, ν` on `Perm (Fin (n + 1))` with `Δ(μ ⊗ ν) ≤ δ`: with `(A, B) ∼ μ ⊗ ν` and
`u ∈ Fin (n + 1)` uniform,
`E_u H(B | A(u), B_{(u, A(u))}) ≤ log₂ (n+1) - H(μ)/(2(n+1)) + K (E(n+1) + √δ (n+1)³ log₂ (n+1))`.
The conditional entropy is `FinDist.condEntropy` on the product space. -/
def Lemma53 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
    ∀ μ ν : FinDist (Perm (Fin (n + 1))), rejectMass μ ν ≤ δ →
      (∑ u : Fin (n + 1), FinDist.condEntropy (μ.prod ν) (fun p => p.2)
          (fun p => (p.1 u, shrink u (p.1 u) p.2))) / ((n : ℝ) + 1) ≤
        Real.logb 2 ((n : ℝ) + 1) - μ.entropy / (2 * ((n : ℝ) + 1)) +
          K * (logLogError (n + 1) +
            Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1))

theorem lemma53_iff :
    Lemma53 ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
        ∀ μ ν : FinDist (Perm (Fin (n + 1))), rejectMass μ ν ≤ δ →
          (∑ u : Fin (n + 1), FinDist.condEntropy (μ.prod ν) (fun p => p.2)
              (fun p => (p.1 u, shrink u (p.1 u) p.2))) / ((n : ℝ) + 1) ≤
            Real.logb 2 ((n : ℝ) + 1) - μ.entropy / (2 * ((n : ℝ) + 1)) +
              K * (logLogError (n + 1) +
                Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1)) :=
  Iff.rfl

/-- **Lemma 5.2.** There is one constant `K ≥ 0` such that every product distribution `μ ⊗ ν`
on `Perm (Fin n) × Perm (Fin n)` with `n ≥ 1` and `Δ(μ ⊗ ν) ≤ δ` has entropy at most
`S'_{n,δ} = connRecBound K δ n`. The paper's `S_{n,δ}` is the maximum of the left side over such
distributions, so this is `S_{n,δ} ≤ S'_{n,δ}` without the maximum. -/
def Lemma52 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
    ∀ μ ν : FinDist (Perm (Fin n)), rejectMass μ ν ≤ δ →
      (μ.prod ν).entropy ≤ connRecBound K δ n

theorem lemma52_iff :
    Lemma52 ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
        ∀ μ ν : FinDist (Perm (Fin n)), rejectMass μ ν ≤ δ →
          (μ.prod ν).entropy ≤ connRecBound K δ n :=
  Iff.rfl

/-! ### Theorems 5.1 and 1.2 -/

/-- **Theorem 5.1, small error.** For some `a > 0` and all `n ≥ n₀`, every public-coin protocol
for `BConn n` with error `ε ≤ n^{-10}` has cost at least `a · n · log₂ n`. This is the first case
of the paper's proof; the condition is written `ε · n^10 ≤ 1`. -/
def BConnSmallErrorLowerBound : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : ℝ, ε * (n : ℝ) ^ 10 ≤ 1 → ∀ c : ℕ,
    HasPublicCoinProtocol (BConn n) ε c → a * n * Real.logb 2 n ≤ c

theorem bconnSmallErrorLowerBound_iff :
    BConnSmallErrorLowerBound ↔
      ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : ℝ, ε * (n : ℝ) ^ 10 ≤ 1 → ∀ c : ℕ,
        HasPublicCoinProtocol (BConn n) ε c → a * n * Real.logb 2 n ≤ c :=
  Iff.rfl

/-- **Theorem 5.1.** For some `a > 0` and all `n ≥ n₀`, every public-coin protocol for `BConn n`
with error `ε ∈ (0, 1/3)` has cost at least `a · n · log₂ (min (1/ε) n)`. The error may depend
on `n`; `a` and `n₀` may not. With `N = 2n` this is `R_ε(bConn_N) = Ω(N log min(1/ε, N))`. -/
def BConnRandomizedLowerBound : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
    HasPublicCoinProtocol (BConn n) ε c → a * n * Real.logb 2 (min ε⁻¹ n) ≤ c

theorem bconnRandomizedLowerBound_iff :
    BConnRandomizedLowerBound ↔
      ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
        HasPublicCoinProtocol (BConn n) ε c → a * n * Real.logb 2 (min ε⁻¹ n) ≤ c :=
  Iff.rfl

/-- **Theorem 1.2.** The same bound for connectivity on `N` vertices with disjoint edge
ownership (`Conn`, the problem of Theorem 1.1): every public-coin protocol with error
`ε ∈ (0, 1/3)` has cost at least `a · N · log₂ (min (1/ε) N)` for `N ≥ N₀`. -/
def ConnRandomizedLowerBound : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
    HasPublicCoinProtocol (Conn (Fin N)) ε c → a * N * Real.logb 2 (min ε⁻¹ N) ≤ c

theorem connRandomizedLowerBound_iff :
    ConnRandomizedLowerBound ↔
      ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
        HasPublicCoinProtocol (Conn (Fin N)) ε c → a * N * Real.logb 2 (min ε⁻¹ N) ≤ c :=
  Iff.rfl

end CommunicationComplexity.GraphConnectivity
