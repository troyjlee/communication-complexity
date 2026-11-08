import CommunicationComplexity.NOF.Basic
import CommunicationComplexity.ApproxDegree.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Target statements for the number-on-the-forehead model

This file states, but does not prove, the results of `NOF_PLAN.md`. Sources: [LS09] T. Lee and
A. Shraibman, *Lower Bounds in Communication Complexity*, Chapters 8–9; [BNS92] Babai, Nisan and
Szegedy; [Gro94] Grolmusz; [CFL83] Chandra, Furst and Lipton; and the approximate-degree library
`ApproxDegOr` (`~/TEX/APPROX/lean`).

## Problems

* `gip k n`: generalized inner product. `k` players hold rows `x i : Fin n → Bool`; the answer is
  `true` when the number of all-ones columns is odd.
* `nofDisj k n`: disjointness. The answer is `true` when no column is all ones (`true` means
  disjoint, as in `Examples.disjointness`).
* `nofEq k n`: are all `k` rows equal?
* `exactN N`: three numbers in `{0, …, N}`; is their sum `N`?
* `NOFProblem.toTwoParty`: a two-player NOF problem as a two-party problem in which Alice holds
  `x 0` and Bob holds `x 1`. In the NOF model player `1` sees `x 0` and player `0` sees `x 1`.
* Pattern tensors ([LS09] §8.3), with `p` pointer players: player `none` holds a table
  `Fin m → (Fin p → Fin M) → Bool`, player `some i` holds pointers `Fin m → Fin M`, `select w`
  is the `m` table entries the pointers pick out, and `patternOR p m M` is `OR` of them.
* `chi T`: the Walsh character `z ↦ ∏_{t ∈ T} (−1)^{z t}` on `{0,1}^m`.

## Targets

* `NofTwoParty`: with two players, the NOF model is the two-party model (deterministic and public
  coins).
* `NofPartitionBound` ([LS09] Theorem 8.2): a correct protocol of depth `c` partitions the inputs
  into at most `2^c` cylinder intersections, each monochromatic on valid inputs.
* `NofDiscrepancyMethod`: `1 − 2ε ≤ 2^c γ` from a discrepancy bound `γ` under a distribution
  supported on valid inputs.
* `NofGeneralizedDiscrepancy` ([LS09] Theorem 8.4, dual form): `δ − 2ε ≤ 2^c γ` for a signed
  weight `ψ` of total mass `1` supported on valid inputs, with correlation `δ` and mass at most
  `γ` on every cylinder intersection.
* `CubeBound` ([LS09] Theorem 8.6, after Babai–Nisan–Szegedy and Chattopadhyay).
* `NofEquality`: two bits suffice for `k ≥ 3` players; with two players every protocol costs at
  least `n`.
* `GipLowerBound` ([BNS92]) and `GipUpperBound` ([Gro94]; [LS09] Remark 9.1).
* `OrDualWitness`: the dual witness for `OR_m` of degree `⌊(1 − 2ε)/(10(1 − ε)) √m⌋₊` (ApproxDegOr).
* `PatternTensorBound` ([LS09] Lemma 8.2) and `NofDisjLowerBound` ([LS09] Theorem 8.9).
* `ExactNLowerBound` and `ExactNUpperBound` ([CFL83]).

Each target is a `Prop`-valued definition, so nothing here is assumed; the `*_iff` theorems
restate the definitions by `Iff.rfl` so that `lean-loop` protects their texts. The unfolding
theorems `gip_value`, `nofDisj_value`, `nofEq_value`, `exactN_value`, `patIn_none`, `patIn_some`,
`select_apply`, `patternOR_value`, `chi_def`, `NOFProblem.toTwoParty_domain` and
`NOFProblem.toTwoParty_value`, together with those of `NOF/Basic.lean` and
`ApproxDegree/Basic.lean`, protect the definitions the targets depend on.
-/

namespace CommunicationComplexity.NOF

open CommunicationComplexity Finset
open scoped BigOperators

universe v

/-! ### Problems -/

/-- **Generalized inner product.** `k` players hold rows `x i : Fin n → Bool`; the answer is
`true` when the number of all-ones columns is odd. -/
def gip (k n : ℕ) : NOFProblem (fun _ : Fin k => Fin n → Bool) :=
  NOFProblem.total fun x => decide (Odd (univ.filter fun j => ∀ i, x i j = true).card)

@[simp] theorem gip_value (k n : ℕ) (x : Fin k → Fin n → Bool) :
    (gip k n).value x = decide (Odd (univ.filter fun j => ∀ i, x i j = true).card) :=
  rfl

/-- **Disjointness.** The answer is `true` when no column is all ones, that is, when the sets
with characteristic vectors `x i` have no common element. -/
def nofDisj (k n : ℕ) : NOFProblem (fun _ : Fin k => Fin n → Bool) :=
  NOFProblem.total fun x => decide (¬ ∃ j, ∀ i, x i j = true)

@[simp] theorem nofDisj_value (k n : ℕ) (x : Fin k → Fin n → Bool) :
    (nofDisj k n).value x = decide (¬ ∃ j, ∀ i, x i j = true) :=
  rfl

/-- **Equality** of `k` strings of `n` bits. -/
def nofEq (k n : ℕ) : NOFProblem (fun _ : Fin k => Fin n → Bool) :=
  NOFProblem.total fun x => decide (∀ i j, x i = x j)

@[simp] theorem nofEq_value (k n : ℕ) (x : Fin k → Fin n → Bool) :
    (nofEq k n).value x = decide (∀ i j, x i = x j) :=
  rfl

/-- **Exact-`N`** ([CFL83]): three numbers in `{0, …, N}`; is their sum `N`? -/
def exactN (N : ℕ) : NOFProblem (fun _ : Fin 3 => Fin (N + 1)) :=
  NOFProblem.total fun x => decide ((x 0 : ℕ) + x 1 + x 2 = N)

@[simp] theorem exactN_value (N : ℕ) (x : Fin 3 → Fin (N + 1)) :
    (exactN N).value x = decide ((x 0 : ℕ) + x 1 + x 2 = N) :=
  rfl

/-- A two-player NOF problem as a two-party problem: Alice holds `x 0` and Bob holds `x 1`. -/
def NOFProblem.toTwoParty {X : Fin 2 → Type v} (P : NOFProblem X) : Problem (X 0) (X 1) where
  domain := {p | (piFinTwoEquiv X).symm p ∈ P.domain}
  value a b := P.value ((piFinTwoEquiv X).symm (a, b))

theorem NOFProblem.toTwoParty_domain {X : Fin 2 → Type v} (P : NOFProblem X) :
    P.toTwoParty.domain = {p | (piFinTwoEquiv X).symm p ∈ P.domain} :=
  rfl

theorem NOFProblem.toTwoParty_value {X : Fin 2 → Type v} (P : NOFProblem X) (a : X 0)
    (b : X 1) : P.toTwoParty.value a b = P.value ((piFinTwoEquiv X).symm (a, b)) :=
  rfl

/-! ### Pattern tensors -/

/-- The inputs of the pattern tensor with `p` pointer players ([LS09] §8.3): player `none` holds
an `m × M^p` table, player `some i` holds pointers `Fin m → Fin M`. -/
def PatIn (p m M : ℕ) : Option (Fin p) → Type
  | none => Fin m → (Fin p → Fin M) → Bool
  | some _ => Fin m → Fin M

theorem patIn_none (p m M : ℕ) : PatIn p m M none = (Fin m → (Fin p → Fin M) → Bool) :=
  rfl

theorem patIn_some (p m M : ℕ) (i : Fin p) : PatIn p m M (some i) = (Fin m → Fin M) :=
  rfl

instance PatIn.instFintype (p m M : ℕ) : ∀ i, Fintype (PatIn p m M i)
  | none => inferInstanceAs (Fintype (Fin m → (Fin p → Fin M) → Bool))
  | some _ => inferInstanceAs (Fintype (Fin m → Fin M))

/-- The `m` table entries the pointers select: entry `t` is the table's value at row `t` and
column `(y 0 t, …, y (p − 1) t)`. -/
def select {p m M : ℕ} (w : ∀ i, PatIn p m M i) (t : Fin m) : Bool :=
  (w none : Fin m → (Fin p → Fin M) → Bool) t fun i => (w (some i) : Fin m → Fin M) t

theorem select_apply {p m M : ℕ} (w : ∀ i, PatIn p m M i) (t : Fin m) :
    select w t = (w none : Fin m → (Fin p → Fin M) → Bool) t
      (fun i => (w (some i) : Fin m → Fin M) t) :=
  rfl

/-- **The pattern tensor of `OR_m`**: `OR` of the selected entries. -/
def patternOR (p m M : ℕ) : NOFProblem (PatIn p m M) :=
  NOFProblem.total fun w => decide (∃ t, select w t = true)

@[simp] theorem patternOR_value (p m M : ℕ) (w : ∀ i, PatIn p m M i) :
    (patternOR p m M).value w = decide (∃ t, select w t = true) :=
  rfl

/-- The Walsh character `z ↦ ∏_{t ∈ T} (−1)^{z t}` on `{0,1}^m`. -/
def chi {m : ℕ} (T : Finset (Fin m)) (z : Fin m → Bool) : ℝ :=
  ∏ t ∈ T, if z t then -1 else 1

theorem chi_def {m : ℕ} (T : Finset (Fin m)) (z : Fin m → Bool) :
    chi T z = ∏ t ∈ T, if z t then -1 else 1 :=
  rfl

/-! ### The model -/

/-- **Two players.** With two players, the NOF model is the two-party model: deterministic
protocols and public-coin protocols of every error transfer in both directions at equal cost. -/
def NofTwoParty : Prop :=
  ∀ {X : Fin 2 → Type} (P : NOFProblem X) (c : ℕ),
    (HasNOFProtocol P c ↔ HasProtocol P.toTwoParty c) ∧
      ∀ ε : ℝ, HasNOFPublicCoinProtocol P ε c ↔ HasPublicCoinProtocol P.toTwoParty ε c

theorem nofTwoParty_iff :
    NofTwoParty ↔ ∀ {X : Fin 2 → Type} (P : NOFProblem X) (c : ℕ),
      (HasNOFProtocol P c ↔ HasProtocol P.toTwoParty c) ∧
        ∀ ε : ℝ, HasNOFPublicCoinProtocol P ε c ↔ HasPublicCoinProtocol P.toTwoParty ε c :=
  Iff.rfl

/-- **The NOF partition bound** ([LS09] Theorem 8.2). A correct protocol of depth at most `c`
partitions the inputs into at most `2^c` cylinder intersections, each monochromatic on valid
inputs. "At most", as in the source: padding to exactly `2^c` pieces with `∅` would need a
player, since with no players every cylinder intersection is the whole (one-point) input space. -/
def NofPartitionBound : Prop :=
  ∀ {ι : Type} {X : ι → Type} (P : NOFProblem X) (c : ℕ), HasNOFProtocol P c →
    ∃ (r : ℕ) (C : Fin r → Set (∀ i, X i)), r ≤ 2 ^ c ∧ (∀ t, IsCylIntersection (C t)) ∧
      Pairwise (Function.onFun Disjoint C) ∧ (⋃ t, C t) = Set.univ ∧
        ∀ t, ∃ b : Bool, ∀ x ∈ C t, x ∈ P.domain → P.value x = b

theorem nofPartitionBound_iff :
    NofPartitionBound ↔ ∀ {ι : Type} {X : ι → Type} (P : NOFProblem X) (c : ℕ),
      HasNOFProtocol P c →
        ∃ (r : ℕ) (C : Fin r → Set (∀ i, X i)), r ≤ 2 ^ c ∧ (∀ t, IsCylIntersection (C t)) ∧
          Pairwise (Function.onFun Disjoint C) ∧ (⋃ t, C t) = Set.univ ∧
            ∀ t, ∃ b : Bool, ∀ x ∈ C t, x ∈ P.domain → P.value x = b :=
  Iff.rfl

/-- **The discrepancy method.** If `ν` is supported on valid inputs and every cylinder
intersection has `ν`-bias at most `γ`, a public-coin protocol of cost `c` and error `ε` gives
`1 − 2ε ≤ 2^c γ`. -/
def NofDiscrepancyMethod : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
    (P : NOFProblem X) (ν : FinDist (∀ i, X i)) (γ ε : ℝ) (c : ℕ),
    (∀ x, ν.prob x ≠ 0 → x ∈ P.domain) → CylDiscBound P ν γ →
      HasNOFPublicCoinProtocol P ε c → 1 - 2 * ε ≤ 2 ^ c * γ

theorem nofDiscrepancyMethod_iff :
    NofDiscrepancyMethod ↔ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
      [∀ i, Fintype (X i)] (P : NOFProblem X) (ν : FinDist (∀ i, X i)) (γ ε : ℝ) (c : ℕ),
      (∀ x, ν.prob x ≠ 0 → x ∈ P.domain) → CylDiscBound P ν γ →
        HasNOFPublicCoinProtocol P ε c → 1 - 2 * ε ≤ 2 ^ c * γ :=
  Iff.rfl

/-- **The generalized discrepancy method** ([LS09] Theorem 8.4, dual form). Let `ψ` be supported
on valid inputs with `∑ |ψ| = 1`, correlation at least `δ` with `sgn P`, and mass at most `γ` in
absolute value on every cylinder intersection. Then a public-coin protocol of cost `c` and error
`ε` gives `δ − 2ε ≤ 2^c γ`. -/
def NofGeneralizedDiscrepancy : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
    (P : NOFProblem X) (ψ : (∀ i, X i) → ℝ) (δ γ ε : ℝ) (c : ℕ),
    (∀ x, ψ x ≠ 0 → x ∈ P.domain) → ∑ x, |ψ x| = 1 → δ ≤ ∑ x, ψ x * sgn (P.value x) →
      (∀ C : Set (∀ i, X i), IsCylIntersection C → |cylMass ψ C| ≤ γ) →
        HasNOFPublicCoinProtocol P ε c → δ - 2 * ε ≤ 2 ^ c * γ

theorem nofGeneralizedDiscrepancy_iff :
    NofGeneralizedDiscrepancy ↔ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
      [∀ i, Fintype (X i)] (P : NOFProblem X) (ψ : (∀ i, X i) → ℝ) (δ γ ε : ℝ) (c : ℕ),
      (∀ x, ψ x ≠ 0 → x ∈ P.domain) → ∑ x, |ψ x| = 1 → δ ≤ ∑ x, ψ x * sgn (P.value x) →
        (∀ C : Set (∀ i, X i), IsCylIntersection C → |cylMass ψ C| ≤ γ) →
          HasNOFPublicCoinProtocol P ε c → δ - 2 * ε ≤ 2 ^ c * γ :=
  Iff.rfl

/-- **The cube bound** ([LS09] Theorem 8.6, after Babai–Nisan–Szegedy and Chattopadhyay). For a
player `i₀`, a real function `M` and a cylinder intersection `C`, under the uniform average:
`|𝔼ₓ 1_C M|^{2^{k−1}} ≤ 𝔼_{a,b} |𝔼_z ∏_U M(corner U)|`, where `U` ranges over the subsets of the
other `k − 1` players, and corner `U` takes `b` on `U`, `a` on the other players outside `i₀`,
and `z` at `i₀`. Coordinate `i₀` is the book's `x`; the others are doubled. -/
def CubeBound : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] (i₀ : ι) (M : (∀ i, X i) → ℝ) (C : Set (∀ i, X i)),
    IsCylIntersection C →
      |𝔼 x, C.indicator M x| ^ 2 ^ (Fintype.card ι - 1) ≤
        𝔼 a, 𝔼 b, |𝔼 z, ∏ U ∈ (univ.erase i₀).powerset,
          M (Function.update (U.piecewise b a) i₀ z)|

theorem cubeBound_iff :
    CubeBound ↔ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
      [∀ i, Nonempty (X i)] (i₀ : ι) (M : (∀ i, X i) → ℝ) (C : Set (∀ i, X i)),
      IsCylIntersection C →
        |𝔼 x, C.indicator M x| ^ 2 ^ (Fintype.card ι - 1) ≤
          𝔼 a, 𝔼 b, |𝔼 z, ∏ U ∈ (univ.erase i₀).powerset,
            M (Function.update (U.piecewise b a) i₀ z)| :=
  Iff.rfl

/-- **Equality** ([LS09], Chapter 8 introduction). For `k ≥ 3` players two bits suffice; with two
players (the two-party model) every protocol costs at least `n`. -/
def NofEquality : Prop :=
  (∀ k n : ℕ, 3 ≤ k → HasNOFProtocol (nofEq k n) 2) ∧
    ∀ n c : ℕ, HasNOFProtocol (nofEq 2 n) c → n ≤ c

theorem nofEquality_iff :
    NofEquality ↔ (∀ k n : ℕ, 3 ≤ k → HasNOFProtocol (nofEq k n) 2) ∧
      ∀ n c : ℕ, HasNOFProtocol (nofEq 2 n) c → n ≤ c :=
  Iff.rfl

/-! ### Generalized inner product -/

/-- **The generalized inner product lower bound** ([BNS92]). For `k ≥ 2` players and `ε ≤ 1/2`, a
public-coin protocol of cost `c` and error `ε` satisfies
`(1 − 2ε)^{2^{k−1}} ≤ 2^{c 2^{k−1}} (1 − 2^{1−k})^n`, and `n / 4^{k−1} + log₂ (1 − 2ε) ≤ c` when
`ε < 1/2`. At `k = 2` the first form is `(1 − 2ε)² 2^n ≤ 4^c`, the bound for inner product. -/
def GipLowerBound : Prop :=
  ∀ (k n : ℕ) (ε : ℝ) (c : ℕ), 2 ≤ k → ε ≤ 1 / 2 → HasNOFPublicCoinProtocol (gip k n) ε c →
    (1 - 2 * ε) ^ 2 ^ (k - 1) ≤ 2 ^ (c * 2 ^ (k - 1)) * (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ n ∧
      (ε < 1 / 2 → (n : ℝ) / 4 ^ (k - 1) + Real.logb 2 (1 - 2 * ε) ≤ c)

theorem gipLowerBound_iff :
    GipLowerBound ↔ ∀ (k n : ℕ) (ε : ℝ) (c : ℕ), 2 ≤ k → ε ≤ 1 / 2 →
      HasNOFPublicCoinProtocol (gip k n) ε c →
        (1 - 2 * ε) ^ 2 ^ (k - 1) ≤ 2 ^ (c * 2 ^ (k - 1)) * (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ n ∧
          (ε < 1 / 2 → (n : ℝ) / 4 ^ (k - 1) + Real.logb 2 (1 - 2 * ε) ≤ c) :=
  Iff.rfl

/-- **Grolmusz's protocol** ([Gro94]; [LS09] Remark 9.1). For `k ≥ 2` players, generalized inner
product has a protocol of cost `(k − 1)(⌈n / (2^{k−1} − 1)⌉ + 1)`. Here
`(n + 2^{k−1} − 2) / (2^{k−1} − 1)` is `⌈n / (2^{k−1} − 1)⌉`, since `2^{k−1} − 1 ≥ 1`. -/
def GipUpperBound : Prop :=
  ∀ k n : ℕ, 2 ≤ k →
    HasNOFProtocol (gip k n) ((k - 1) * ((n + 2 ^ (k - 1) - 2) / (2 ^ (k - 1) - 1) + 1))

theorem gipUpperBound_iff :
    GipUpperBound ↔ ∀ k n : ℕ, 2 ≤ k →
      HasNOFProtocol (gip k n) ((k - 1) * ((n + 2 ^ (k - 1) - 2) / (2 ^ (k - 1) - 1) + 1)) :=
  Iff.rfl

/-! ### Disjointness -/

/-- **The dual witness for `OR`** (ApproxDegOr, `approxDegree_OR_lower_explicit`). For `m ≥ 1` and
`0 < ε < 1/2` there is a dual witness for `ORf` at error `ε` and degree
`⌊(1 − 2ε)/(10(1 − ε)) √m⌋₊`. -/
def OrDualWitness : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 1 ≤ m → 0 < ε → ε < 1 / 2 →
    Nonempty (ApproxDegree.DualWitness (ApproxDegree.ORf : (Fin m → Bool) → ℝ) ε
      ⌊(1 - 2 * ε) / (10 * (1 - ε)) * Real.sqrt m⌋₊)

theorem orDualWitness_iff :
    OrDualWitness ↔ ∀ (m : ℕ) (ε : ℝ), 1 ≤ m → 0 < ε → ε < 1 / 2 →
      Nonempty (ApproxDegree.DualWitness (ApproxDegree.ORf : (Fin m → Bool) → ℝ) ε
        ⌊(1 - 2 * ε) / (10 * (1 - ε)) * Real.sqrt m⌋₊) :=
  Iff.rfl

/-- **The pattern-tensor bound** ([LS09] Lemma 8.2), in normalized form. Let `v` have `ℓ¹` mass at
most `1` and be orthogonal to every Walsh character of degree at most `d`, and let
`d M ≥ 2 e p 2^{2^p} m`. Then for every cylinder intersection `C` of the pattern-tensor inputs,
`|𝔼_w 1_C(w) v(select w)| ≤ 2^{−m} 2^{−d/2^p}`. The book's
`µ*(Q) ≤ size(Q) / 2^{m + d/2^{k−1}}`, with `k = p + 1`, is this bound times `size(Q)`. -/
def PatternTensorBound : Prop :=
  ∀ (p m M d : ℕ) (v : (Fin m → Bool) → ℝ), 1 ≤ p → 1 ≤ d → ∑ z, |v z| ≤ 1 →
    (∀ T : Finset (Fin m), T.card ≤ d → ∑ z, v z * chi T z = 0) →
      2 * Real.exp 1 * p * 2 ^ 2 ^ p * m ≤ (d : ℝ) * M →
        ∀ C : Set (∀ i, PatIn p m M i), IsCylIntersection C →
          |𝔼 w, C.indicator (fun w => v (select w)) w| ≤
            (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(d : ℝ) / 2 ^ p)

theorem patternTensorBound_iff :
    PatternTensorBound ↔ ∀ (p m M d : ℕ) (v : (Fin m → Bool) → ℝ), 1 ≤ p → 1 ≤ d →
      ∑ z, |v z| ≤ 1 → (∀ T : Finset (Fin m), T.card ≤ d → ∑ z, v z * chi T z = 0) →
        2 * Real.exp 1 * p * 2 ^ 2 ^ p * m ≤ (d : ℝ) * M →
          ∀ C : Set (∀ i, PatIn p m M i), IsCylIntersection C →
            |𝔼 w, C.indicator (fun w => v (select w)) w| ≤
              (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(d : ℝ) / 2 ^ p) :=
  Iff.rfl

/-- **Disjointness is hard in the NOF model** ([LS09] Theorem 8.9, after [LS09a] and [CA08]):
`R_{1/3}(DISJ_{k,n}) ≥ Ω(n^{1/(k+1)} / 2^{2^k})`, with constants `c₀ > 0` and `C₀` uniform in `k`
and `n`. -/
def NofDisjLowerBound : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, ∀ (k n : ℕ) (ε : ℝ) (c : ℕ), 2 ≤ k → ε ≤ 1 / 3 →
    HasNOFPublicCoinProtocol (nofDisj k n) ε c →
      c₀ * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k - C₀ ≤ c

theorem nofDisjLowerBound_iff :
    NofDisjLowerBound ↔ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, ∀ (k n : ℕ) (ε : ℝ) (c : ℕ), 2 ≤ k →
      ε ≤ 1 / 3 → HasNOFPublicCoinProtocol (nofDisj k n) ε c →
        c₀ * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k - C₀ ≤ c :=
  Iff.rfl

/-! ### Exact-`N` -/

/-- **Exact-`N` is not constant-cost** ([CFL83]): for every `c`, no protocol of cost `c` solves
`exactN N` once `N` is large. -/
def ExactNLowerBound : Prop :=
  ∀ c : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ¬ HasNOFProtocol (exactN N) c

theorem exactNLowerBound_iff :
    ExactNLowerBound ↔ ∀ c : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ¬ HasNOFProtocol (exactN N) c :=
  Iff.rfl

/-- **Exact-`N` in `O(√log N)` bits** ([CFL83], through Behrend's construction). -/
def ExactNUpperBound : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∃ c : ℕ, (c : ℝ) ≤ C * Real.sqrt (Real.logb 2 N) ∧ HasNOFProtocol (exactN N) c

theorem exactNUpperBound_iff :
    ExactNUpperBound ↔ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∃ c : ℕ, (c : ℝ) ≤ C * Real.sqrt (Real.logb 2 N) ∧ HasNOFProtocol (exactN N) c :=
  Iff.rfl

end CommunicationComplexity.NOF
