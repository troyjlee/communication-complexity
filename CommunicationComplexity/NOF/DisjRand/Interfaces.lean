import CommunicationComplexity.NOF.Interfaces
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Target statements for the randomized disjointness bound

This file states, but does not prove, the results of `NOF_DISJ_RAND_PLAN.md`: Sherstov's lower
bound `Ω(√n / (k 2^k))` for public-coin number-on-the-forehead protocols computing disjointness
with error `1/3`, and the weaker `Ω((n / 4^k)^{1/4})` of [She12] (Stage A of the plan). Sources:
[She13] A. Sherstov, *Communication lower bounds using directional derivatives*, STOC 2013
(ECCC TR13-005), Corollary 4.19; [RY15] A. Rao and A. Yehudayoff, *Simplified lower bounds on the
multiparty communication complexity of disjointness*, CCC 2015 (ECCC TR14-060, revision 1),
Figure 2, Theorems 2, 3 and 6; [She12] A. Sherstov, *The multiparty communication complexity of
set disjointness*, STOC 2012.

## The distribution `γ`

A `k`-row Boolean matrix with `ℓ` columns is a player-major input `x : Fin k → Fin ℓ → Bool`:
player `p` holds row `p`, the set `{u | x p u = true}`. The column at `u` is
`fun p => x p u : Col k`.

* `hist x v`: the number of columns of `x` equal to `v`.
* `gammaLen k t = 2^{k−1} + t (2^k − 1)`: the block length `ℓ` of [RY15] Figure 2.
* `gammaHist k t b`: the column multiset of a sample of `γ` with bit `b`. It holds `t` copies of
  every column except the all-ones column `1^k` (the matrix `H'_{k,t}` of [She13]), and one copy
  of every column of one parity class: for `b = true` the columns `v` with `|v| ≡ k (mod 2)`,
  which include `1^k` ([She13]'s `T_k`), and for `b = false` the others (`F_k`). So a sample has
  an all-ones column, i.e. its `k` sets intersect, exactly when `b = true`.
* `gamma k t x`: the weight of `x` under `γ` ([RY15] Figure 2; [She13]'s `π_{k,t}`, §4.3): a fair
  bit `b`, then a uniformly random arrangement of `gammaHist k t b`. The two classes have
  different numbers of arrangements (at `k = 2, t = 1`: `60` and `30`), so each is normalized
  separately. For `k ≥ 1` both counts are positive; the checks verify `Σ γ = 1` at small `k, t`.
  (At `k = 0` the class `b = false` is empty and its term is never used.)

## The block game

`m` blocks of `ℓ` columns: inputs `Fin k → Fin m × Fin ℓ → Bool`, with `block x i` the `i`-th
block. The weight of an input is `∏ᵢ γ(block x i)` (independent blocks), and its sign is
`∏ᵢ disjSign (block x i)`, where `disjSign y = 1` if `y` has an all-ones column and `−1` if the
sets are disjoint. This is [She13]'s `DISJ` and [RY15]'s `(−1)^{Disjoint(F)}`, so the product is
`(−1)^{Σᵢ Disjoint(Fᵢ)}`.

## Parity correlations

* `pow2Ceil j = 2^{⌈log₂ j⌉}`: the smallest power of two that is at least `j` (`1` for `j ≤ 1`).
* `parityCorr m j f = 𝔼_{Y ∈ {0,1}^j} f(|Y| · m / J) (−1)^{|Y|}` with `J = pow2Ceil j`: the left side
  of [RY15] (1). For `m` a power of two and `j ≤ m`, `J` divides `m`, so `|Y| · m / J` is the exact
  integer `(m / J) |Y| ≤ m`.

## Targets

* `GammaXorDiscBound` ([She13] Corollary 4.19; [RY15] Theorem 6 for cylinder intersections):
  there is `c₀ > 0` such that for `k ≥ 2`, all `t, m` and every cylinder intersection `C` of the
  block game, `(𝔼_{γ^m} 1_C ∏ᵢ disjSign(blockᵢ))⁴ ≤ (c₀ k² 4^k / ℓ)^m`. This is
  `|𝔼| ≤ (c₀ k² 4^k / ℓ)^{m/4}` without real exponents.
* `ParityApprox` ([RY15] Theorem 3): let `m = 2^μ`, `d > 0` and `δ ≥ 0`. If
  `|parityCorr m j f| ≤ 2^{−12 J} δ` for every `j` with `d ≤ j ≤ m`, then a real polynomial `g` of
  degree `< d` has `|g(t) − f(t)| ≤ δ` for `t = 0, 1, …, m`. [RY15] state it for a polynomial `f`
  of degree `≤ m` and approximate on the interval `[0, m]`; their proof only needs, and their
  application only uses, the values at the integers `0, …, m`, where every function agrees with
  a polynomial of degree `≤ m`.
* `NofDisjRandLowerBound` ([She13] Theorem 1.1; [RY15] Theorem 2): there are `c₀ > 0` and `C₀`
  such that for `k ≥ 2` players and error `ε ≤ 1/3`, a public-coin protocol of cost `c` for
  `nofDisj k n` has `c₀ √n / (k 2^k) − C₀ ≤ c`.
* `NofDisjQuarterLowerBound` ([She12]): the same with `c₀ (n / 4^k)^{1/4} − C₀ ≤ c`.

The constants are existential, as in `NofDisjLowerBound`.
-/

namespace CommunicationComplexity.NOF

open Finset

namespace DisjRand

/-- A column of a `k`-row Boolean matrix: one bit per player. -/
abbrev Col (k : ℕ) := Fin k → Bool

/-- The block length `ℓ = 2^{k−1} + t (2^k − 1)` of [RY15] Figure 2. -/
def gammaLen (k t : ℕ) : ℕ := 2 ^ (k - 1) + t * (2 ^ k - 1)

theorem gammaLen_def (k t : ℕ) : gammaLen k t = 2 ^ (k - 1) + t * (2 ^ k - 1) :=
  rfl

variable {k ℓ m : ℕ}

/-- The column histogram of a `k × ℓ` matrix: the number of columns equal to `v`. -/
def hist (x : Fin k → Fin ℓ → Bool) (v : Col k) : ℕ :=
  (univ.filter fun u => (fun p => x p u) = v).card

theorem hist_def (x : Fin k → Fin ℓ → Bool) (v : Col k) :
    hist x v = (univ.filter fun u => (fun p => x p u) = v).card :=
  rfl

/-- The column multiset of `γ` given the bit `b`: `t` copies of every column except `1^k`, and
one copy of each column of the parity class of `1^k` (`b = true`, [She13]'s `T_k`) or of the
other class (`b = false`, `F_k`). -/
def gammaHist (k t : ℕ) (b : Bool) (v : Col k) : ℕ :=
  (if decide ((univ.filter fun p => v p = true).card % 2 = k % 2) = b then 1 else 0) +
    if v = fun _ => true then 0 else t

theorem gammaHist_def (k t : ℕ) (b : Bool) (v : Col k) :
    gammaHist k t b v =
      (if decide ((univ.filter fun p => v p = true).card % 2 = k % 2) = b then 1 else 0) +
        if v = fun _ => true then 0 else t :=
  rfl

/-- **The distribution `γ`** of [RY15] Figure 2 ([She13]'s `π_{k,t}`): a fair bit `b`, then a
uniformly random arrangement of the columns `gammaHist k t b`. Each class is normalized by its
own number of arrangements. -/
noncomputable def gamma (k t : ℕ) (x : Fin k → Fin (gammaLen k t) → Bool) : ℝ :=
  ∑ b : Bool, if hist x = gammaHist k t b then
    1 / (2 * ((univ.filter fun x' : Fin k → Fin (gammaLen k t) → Bool =>
      hist x' = gammaHist k t b).card : ℝ)) else 0

theorem gamma_def (k t : ℕ) (x : Fin k → Fin (gammaLen k t) → Bool) :
    gamma k t x = ∑ b : Bool, if hist x = gammaHist k t b then
      1 / (2 * ((univ.filter fun x' : Fin k → Fin (gammaLen k t) → Bool =>
        hist x' = gammaHist k t b).card : ℝ)) else 0 :=
  rfl

/-- The `i`-th block of an input of the block game. -/
def block (x : Fin k → Fin m × Fin ℓ → Bool) (i : Fin m) : Fin k → Fin ℓ → Bool :=
  fun p u => x p (i, u)

theorem block_def (x : Fin k → Fin m × Fin ℓ → Bool) (i : Fin m) :
    block x i = fun p u => x p (i, u) :=
  rfl

/-- `1` if the `k` sets of a block intersect (an all-ones column), `−1` if they are disjoint:
[She13]'s `DISJ`, [RY15]'s `(−1)^{Disjoint}`. -/
def disjSign (y : Fin k → Fin ℓ → Bool) : ℝ :=
  if ∃ u, ∀ p, y p u = true then 1 else -1

theorem disjSign_def (y : Fin k → Fin ℓ → Bool) :
    disjSign y = if ∃ u, ∀ p, y p u = true then 1 else -1 :=
  rfl

/-- The smallest power of two that is at least `j` (`1` for `j ≤ 1`). -/
def pow2Ceil (j : ℕ) : ℕ := 2 ^ Nat.clog 2 j

theorem pow2Ceil_def (j : ℕ) : pow2Ceil j = 2 ^ Nat.clog 2 j :=
  rfl

/-- `𝔼_{Y ∈ {0,1}^j} f(|Y| m / J) (−1)^{|Y|}` with `J = pow2Ceil j`, the left side of [RY15] (1).
The argument is written `(m / J) |Y|`, which is exact when `J` divides `m`. -/
noncomputable def parityCorr (m j : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ y : Fin j → Bool, f (m / pow2Ceil j * (univ.filter fun i => y i = true).card) *
      (-1) ^ (univ.filter fun i => y i = true).card) / 2 ^ j

theorem parityCorr_def (m j : ℕ) (f : ℕ → ℝ) :
    parityCorr m j f =
      (∑ y : Fin j → Bool, f (m / pow2Ceil j * (univ.filter fun i => y i = true).card) *
        (-1) ^ (univ.filter fun i => y i = true).card) / 2 ^ j :=
  rfl

end DisjRand

/-- **Sherstov's discrepancy bound** ([She13] Corollary 4.19; [RY15] Theorem 6 for cylinder
intersections): there is `c₀ > 0` such that for `k ≥ 2` players, `m` independent blocks drawn from
`γ` and every cylinder intersection `C`,
`(𝔼_{γ^m} 1_C ∏ᵢ disjSign(blockᵢ))⁴ ≤ (c₀ k² 4^k / ℓ)^m`, with `ℓ = gammaLen k t`. -/
def GammaXorDiscBound : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k t m : ℕ, 2 ≤ k →
    ∀ C : Set (Fin k → Fin m × Fin (DisjRand.gammaLen k t) → Bool), IsCylIntersection C →
      (∑ x, C.indicator (fun x => (∏ i, DisjRand.gamma k t (DisjRand.block x i)) *
          ∏ i, DisjRand.disjSign (DisjRand.block x i)) x) ^ 4 ≤
        (c₀ * k ^ 2 * 4 ^ k / DisjRand.gammaLen k t) ^ m

theorem gammaXorDiscBound_iff :
    GammaXorDiscBound ↔ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k t m : ℕ, 2 ≤ k →
      ∀ C : Set (Fin k → Fin m × Fin (DisjRand.gammaLen k t) → Bool), IsCylIntersection C →
        (∑ x, C.indicator (fun x => (∏ i, DisjRand.gamma k t (DisjRand.block x i)) *
            ∏ i, DisjRand.disjSign (DisjRand.block x i)) x) ^ 4 ≤
          (c₀ * k ^ 2 * 4 ^ k / DisjRand.gammaLen k t) ^ m :=
  Iff.rfl

/-- **Functions uncorrelated with parities are close to low-degree polynomials** ([RY15]
Theorem 3), on the integer points: for `m = 2^μ`, `d > 0` and `δ ≥ 0`, if
`|parityCorr m j f| ≤ 2^{−12 J} δ` (`J = pow2Ceil j`) for every `j` with `d ≤ j ≤ m`, then some
real polynomial `g` of degree `< d` has `|g(t) − f(t)| ≤ δ` for `t = 0, …, m`. -/
def ParityApprox : Prop :=
  ∀ (μ d : ℕ) (f : ℕ → ℝ) (δ : ℝ), 0 < d → 0 ≤ δ →
    (∀ j, d ≤ j → j ≤ 2 ^ μ →
      |DisjRand.parityCorr (2 ^ μ) j f| ≤ δ / 2 ^ (12 * DisjRand.pow2Ceil j)) →
      ∃ g : Polynomial ℝ, g.natDegree < d ∧
        ∀ t : ℕ, t ≤ 2 ^ μ → |g.eval (t : ℝ) - f t| ≤ δ

theorem parityApprox_iff :
    ParityApprox ↔ ∀ (μ d : ℕ) (f : ℕ → ℝ) (δ : ℝ), 0 < d → 0 ≤ δ →
      (∀ j, d ≤ j → j ≤ 2 ^ μ →
        |DisjRand.parityCorr (2 ^ μ) j f| ≤ δ / 2 ^ (12 * DisjRand.pow2Ceil j)) →
        ∃ g : Polynomial ℝ, g.natDegree < d ∧
        ∀ t : ℕ, t ≤ 2 ^ μ → |g.eval (t : ℝ) - f t| ≤ δ :=
  Iff.rfl

/-- **Randomized disjointness is hard** ([She13] Theorem 1.1; [RY15] Theorem 2):
`R_{1/3}(DISJ_{k,n}) = Ω(√n / (k 2^k))`, with constants `c₀ > 0` and `C₀` uniform in `k` and `n`. -/
def NofDisjRandLowerBound : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, ∀ (k n : ℕ) (ε : ℝ) (c : ℕ), 2 ≤ k → ε ≤ 1 / 3 →
    HasNOFPublicCoinProtocol (nofDisj k n) ε c → c₀ * Real.sqrt n / (k * 2 ^ k) - C₀ ≤ c

theorem nofDisjRandLowerBound_iff :
    NofDisjRandLowerBound ↔ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, ∀ (k n : ℕ) (ε : ℝ) (c : ℕ), 2 ≤ k →
      ε ≤ 1 / 3 → HasNOFPublicCoinProtocol (nofDisj k n) ε c →
        c₀ * Real.sqrt n / (k * 2 ^ k) - C₀ ≤ c :=
  Iff.rfl

/-- **Sherstov's 2012 bound** ([She12]): `R_{1/3}(DISJ_{k,n}) = Ω((n / 4^k)^{1/4})`, with constants
`c₀ > 0` and `C₀` uniform in `k` and `n`. -/
def NofDisjQuarterLowerBound : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, ∀ (k n : ℕ) (ε : ℝ) (c : ℕ), 2 ≤ k → ε ≤ 1 / 3 →
    HasNOFPublicCoinProtocol (nofDisj k n) ε c → c₀ * ((n : ℝ) / 4 ^ k) ^ (1 / 4 : ℝ) - C₀ ≤ c

theorem nofDisjQuarterLowerBound_iff :
    NofDisjQuarterLowerBound ↔ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, ∀ (k n : ℕ) (ε : ℝ) (c : ℕ),
      2 ≤ k → ε ≤ 1 / 3 → HasNOFPublicCoinProtocol (nofDisj k n) ε c →
        c₀ * ((n : ℝ) / 4 ^ k) ^ (1 / 4 : ℝ) - C₀ ≤ c :=
  Iff.rfl

end CommunicationComplexity.NOF
