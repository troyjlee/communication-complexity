import CommunicationComplexity.Randomized.Basic
import CommunicationComplexity.Nondeterministic.Cover

/-!
# Target statements for greater-than

This file states, but does not prove, the results of `GREATER_THAN_PLAN.md` on the greater-than
problem: Alice holds an `n`-bit number `x`, Bob holds an `n`-bit number `y`, and they must decide
whether `x > y`.

## The problem

* `greaterThan n`: the total problem on `Fin (2 ^ n) × Fin (2 ^ n)` with value `decide (y < x)`.
  The value `true` means that Alice's number is larger.

## The targets

* `GtDetComplexity`: `D(GT_n) = n + 1` for `n ≥ 1`. For `n = 0` the problem is constant.
* `GtCoverNumber`: `C₀(GT_n) = 2 ^ n` and `C₁(GT_n) = 2 ^ n - 1`, for every `n`.
* `GtCertComplexity`: `N₀(GT_n) = n` for every `n`, and `N₁(GT_n) = n` for `n ≥ 2`. At `n = 1`
  the only input of value `true` is `(1, 0)`, so `N₁(GT_1) = 0`.
* `GtPublicCoinUpperBound`: one constant `K` such that error `(1/2)^k` costs at most
  `K (⌈log₂ (n + 1)⌉ + k + 1)` bits with public coins, for every `n` and `k`. This is
  `O(log n + log (1/ε))`, by noisy binary search.
* `GtPublicCoinLowerBound`: a public-coin protocol of cost `c` and error `ε ≤ 1/2` has
  `(1 - 2ε)² n ≤ 4 ^ (c + 1)`. For `n > 0` and `ε < 1/2` this gives
  `c ≥ (log₂ n)/2 + log₂ (1 - 2ε) - 1` (`gt_publicCoin_lowerBound_log`); at `ε = 1/2` a fair
  public coin has cost `0`, and the logarithmic form fails. This is `Ω(log n)` for every fixed
  `ε < 1/2`, by discrepancy.
* `GtPrivateCoinUpperBound`: error `1/3` with private coins costs `O(log n)`, by Newman's theorem.

With `GtDetComplexity`, the public-coin bounds separate deterministic from randomized
complexity exponentially: `n + 1` against `Θ(log n)`.

Each target is a `Prop`-valued definition, so nothing here is assumed; the `*_iff` theorems
restate the definitions by `Iff.rfl` so that `lean-loop` protects their texts.
-/

namespace CommunicationComplexity.GreaterThan

open CommunicationComplexity

/-- **Greater-than on `n`-bit numbers**: a total problem with value `true` iff Alice's number `x`
is larger than Bob's number `y`. -/
def greaterThan (n : ℕ) : Problem (Fin (2 ^ n)) (Fin (2 ^ n)) :=
  Problem.total fun x y => decide (y < x)

variable {n : ℕ}

@[simp] theorem greaterThan_domain : (greaterThan n).domain = Set.univ :=
  rfl

@[simp] theorem greaterThan_value (x y : Fin (2 ^ n)) :
    (greaterThan n).value x y = decide (y < x) :=
  rfl

/-! ### Deterministic and nondeterministic complexity -/

/-- `D(GT_n) = n + 1` for `n ≥ 1`. -/
def GtDetComplexity : Prop :=
  ∀ n : ℕ, 0 < n → detComplexity (greaterThan n) = n + 1

theorem gtDetComplexity_iff :
    GtDetComplexity ↔ ∀ n : ℕ, 0 < n → detComplexity (greaterThan n) = n + 1 :=
  Iff.rfl

/-- `C₀(GT_n) = 2 ^ n` and `C₁(GT_n) = 2 ^ n - 1`, for every `n`. -/
def GtCoverNumber : Prop :=
  ∀ n : ℕ, coverNumber (greaterThan n) false = 2 ^ n ∧
    coverNumber (greaterThan n) true = 2 ^ n - 1

theorem gtCoverNumber_iff :
    GtCoverNumber ↔ ∀ n : ℕ, coverNumber (greaterThan n) false = 2 ^ n ∧
      coverNumber (greaterThan n) true = 2 ^ n - 1 :=
  Iff.rfl

/-- `N₀(GT_n) = n` for every `n`, and `N₁(GT_n) = n` for `n ≥ 2`. -/
def GtCertComplexity : Prop :=
  ∀ n : ℕ, certComplexity (greaterThan n) false = n ∧
    (2 ≤ n → certComplexity (greaterThan n) true = n)

theorem gtCertComplexity_iff :
    GtCertComplexity ↔ ∀ n : ℕ, certComplexity (greaterThan n) false = n ∧
      (2 ≤ n → certComplexity (greaterThan n) true = n) :=
  Iff.rfl

/-! ### Randomized complexity -/

/-- **Public coins, upper bound**: `O(log n + log (1/ε))`. One constant `K` gives, for every `n`
and `k`, a public-coin protocol with error `(1/2)^k` and cost `K (⌈log₂ (n + 1)⌉ + k + 1)`. -/
def GtPublicCoinUpperBound : Prop :=
  ∃ K : ℕ, ∀ n k : ℕ,
    HasPublicCoinProtocol (greaterThan n) ((1 / 2) ^ k) (K * (Nat.clog 2 (n + 1) + k + 1))

theorem gtPublicCoinUpperBound_iff :
    GtPublicCoinUpperBound ↔ ∃ K : ℕ, ∀ n k : ℕ,
      HasPublicCoinProtocol (greaterThan n) ((1 / 2) ^ k) (K * (Nat.clog 2 (n + 1) + k + 1)) :=
  Iff.rfl

/-- **Public coins, lower bound**: `Ω(log n)` for every error `ε < 1/2`. A public-coin protocol
of cost `c` and error `ε ≤ 1/2` satisfies `(1 - 2ε)² n ≤ 4 ^ (c + 1)`. -/
def GtPublicCoinLowerBound : Prop :=
  ∀ (n c : ℕ) (ε : ℝ), ε ≤ 1 / 2 → HasPublicCoinProtocol (greaterThan n) ε c →
    (1 - 2 * ε) ^ 2 * n ≤ 4 ^ (c + 1)

theorem gtPublicCoinLowerBound_iff :
    GtPublicCoinLowerBound ↔ ∀ (n c : ℕ) (ε : ℝ), ε ≤ 1 / 2 →
      HasPublicCoinProtocol (greaterThan n) ε c → (1 - 2 * ε) ^ 2 * n ≤ 4 ^ (c + 1) :=
  Iff.rfl

/-- **Private coins, upper bound**: `O(log n)` at error `1/3`. One constant `K` gives, for every
`n`, a private-coin protocol with error `1/3` and cost `K (⌈log₂ (n + 1)⌉ + 1)`. -/
def GtPrivateCoinUpperBound : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, HasPrivateCoinProtocol (greaterThan n) (1 / 3) (K * (Nat.clog 2 (n + 1) + 1))

theorem gtPrivateCoinUpperBound_iff :
    GtPrivateCoinUpperBound ↔ ∃ K : ℕ, ∀ n : ℕ,
      HasPrivateCoinProtocol (greaterThan n) (1 / 3) (K * (Nat.clog 2 (n + 1) + 1)) :=
  Iff.rfl

end CommunicationComplexity.GreaterThan
