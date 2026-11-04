import CommunicationComplexity.LinearAlgebra.SignMatrix
import CommunicationComplexity.Bounds.DiscrepancyLower
import CommunicationComplexity.Rectangle.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Target statements for the square-root-rank bound

This file states, but does not prove, the results that the stages of `LOVETT_RANK_PLAN.md`
hand to each other. Each is a `Prop`-valued definition, so nothing here is assumed. A stage
discharges a statement by proving a theorem whose type is that definition. The `*_iff`
theorems restate the definitions by `Iff.rfl`, so that `lean-loop` protects the statement text:
it protects theorem types but not definition bodies.

`r` is always the real rank of the `±1` sign matrix `signMatrix f` (`true ↦ 1`, `false ↦ -1`),
not the rank of the `0/1` matrix. Rectangles are pairs of sets, and the relative area of
`A × B` in `X × Y` is compared by the natural-number inequality
`|X| · |Y| ≤ K · (|A| · |B|)`, so no division by an empty matrix's area occurs. Every division
and logarithm below has a positive argument by an explicit hypothesis (`1 ≤ r`, `0 < δ`) or by
an added constant (`r + 1`, `r + 2`).

| Definition | Statement | Plan | Stage |
| --- | --- | --- | --- |
| `AmplificationBound X Y` | bound (3): a large rectangle with error fraction `≤ ε` | §4 | 2 |
| `CleanupBound X Y` | Lovett's Claim 4.1: an almost monochromatic low-rank matrix has a monochromatic rectangle of area `≥ 1/8` | §6 | 3 |
| `SlabRankBound X Y` | the slab-rank inequality (added hand-off) | §7 | 3 |
| `DistinctRowsBound X Y` | at most `2 ^ r` distinct rows (added hand-off) | §7 | 3 |
| `RankDiscrepancyBound X Y` | (4): `r ≥ 1 → DiscAtLeast f (1/(8√r))` | §5 | 4 |
| `ExplicitMonoRectBound X Y` | (7) with the explicit area `(1/(192√r)) (1/(4r))^⌈24√r⌉` | §6 | 5 |
| `LargeMonoRectBound` | (7) with a monotone exponent `q(r) ≤ C₁ √(r+1) log₂(r+2)` | §6 | 5 |
| `NisanWigdersonBound` | the protocol theorem: from a rectangle exponent `q` to protocols whose depth sums `2 q(k) + O(log k)` over the phase ranks | §7 | 6 |
| `SqrtRankBound` | the final target `exists_hasProtocol_sqrt_rank` | §2 | 7 |
| `SqrtRankBoundUnshifted` | the unshifted `C' √r log₂ r` bound for `r ≥ 2` | §2 | 7 |

## How the statements compose

* **(3) + (4) + cleanup ⇒ explicit (7).** Let `f` have rank at most `r ≥ 1` on nonempty inputs
  (on empty inputs every rectangle conclusion here is trivial). Its rank is at least `1`
  (`one_le_rank_signMatrix`), so (4) gives `DiscAtLeast f (1/(8√rank))`, hence
  `DiscAtLeast f δ` for `δ = 1/(8√r) ≤ 1` (`DiscAtLeast.mono`). Under the uniform
  distribution choose a majority output `b`, so `μ(f ≠ b) ≤ 1/2`. Apply (3) with this `δ` and
  `ε = 1/(4r) ≤ 1/2`: since `3/δ = 24√r` and `δ/3 = 1/(24√r)`, some rectangle `A × B` has
  `|A||B| ≥ (1/(24√r)) (1/(4r))^⌈24√r⌉ |X||Y|` and at most `|A||B|/(4r)` errors. The submatrix on
  `A × B` has rank at most `r` (`rank_signMatrix_comap_le`), so the cleanup theorem applied to it
  gives a monochromatic rectangle of at least `|A||B|/8` entries.
* **Explicit (7) ⇒ (7).** Choose a monotone natural exponent `q(r)` with
  `2^q(r) ≥ 192 √r (4r)^⌈24√r⌉`; it is `O(√(r+1) log(r+2))`.
* **(7) + protocol theorem ⇒ final target.** Take any `D` satisfying the recurrence of
  `NisanWigdersonBound` with `D(k) = O(√(k+1) log(k+2))`. Such a `D` exists because
  `√(k+1) - √(⌊3k/4⌋+1) ≥ √(k+1)/12` for `k ≥ 2`, so the recurrence gains a constant multiple
  of `√(k+1) log₂(k+2)` at each phase, which dominates `2 q(k) + 2 ⌈log₂(k+1)⌉ + 16`. The
  universes are instantiated at `Type`, since the target is about `Fin m → Fin n → Bool`.

The protocol theorem takes the rectangle guarantee as a hypothesis, so Stage 6 is independent
of Stages 2, 4 and 5. Its proof needs the low-rank algebra of §7 (the slab inequality and the
distinct-row bound); these are pinned here as `SlabRankBound` and `DistinctRowsBound` so that
Stage 6 can use them as hypotheses of an intermediate theorem if Stage 3 is not yet done.
-/

namespace CommunicationComplexity.SqrtRank

universe u v

/-! ### Stage 2: elementary amplification -/

/-- **Bound (3), elementary amplification** (plan §4). Let `0 < δ ≤ 1` and `0 < ε ≤ 1/2`, and
let `f` have hereditary discrepancy at least `δ`. For every input distribution `μ` and every
majority output `b` (that is, `μ(f ≠ b) ≤ 1/2`), some rectangle `T = A × B` has
`μ(T) ≥ (δ/3) ε^⌈3/δ⌉` and error mass `μ(T ∩ {f ≠ b}) ≤ ε μ(T)`.

The error is a fraction of the rectangle's mass, not a signed expectation. The output `b` is
fixed in advance. -/
def AmplificationBound (X Y : Type*) [Fintype X] [Fintype Y] : Prop :=
  ∀ (f : X → Y → Bool) (μ : FinDist (X × Y)) (b : Bool) (δ ε : ℝ),
    0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 / 2 → DiscAtLeast f δ →
      μ.eventMass {z | f z.1 z.2 ≠ b} ≤ 1 / 2 →
        ∃ (A : Set X) (B : Set Y),
          δ / 3 * ε ^ ⌈3 / δ⌉₊ ≤ μ.eventMass (A ×ˢ B) ∧
            μ.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 ≠ b}) ≤ ε * μ.eventMass (A ×ˢ B)

theorem amplificationBound_iff (X Y : Type*) [Fintype X] [Fintype Y] :
    AmplificationBound X Y ↔
      ∀ (f : X → Y → Bool) (μ : FinDist (X × Y)) (b : Bool) (δ ε : ℝ),
        0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 / 2 → DiscAtLeast f δ →
          μ.eventMass {z | f z.1 z.2 ≠ b} ≤ 1 / 2 →
            ∃ (A : Set X) (B : Set Y),
              δ / 3 * ε ^ ⌈3 / δ⌉₊ ≤ μ.eventMass (A ×ˢ B) ∧
                μ.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 ≠ b}) ≤ ε * μ.eventMass (A ×ˢ B) :=
  Iff.rfl

/-! ### Stage 3: low-rank algebra -/

/-- **Almost monochromatic to monochromatic** (plan §6, Lovett's Claim 4.1). If the sign
matrix of `f` has rank at most `r ≥ 1` and at most a `1/(4r)` fraction of its entries differ
from some value `b`, then `f` has a monochromatic rectangle `A × B` (of some color `c`, which
need not be `b`) with at least `1/8` of the entries: `|X||Y| ≤ 8 |A||B|`.

The fraction is stated multiplied out, `4r · #{f ≠ b} ≤ |X||Y|`. The plan assumes a nonempty
matrix; that hypothesis is omitted because for an empty matrix the conclusion holds with
`A = B = ∅`. -/
def CleanupBound (X Y : Type*) [Fintype X] [Fintype Y] : Prop :=
  ∀ (f : X → Y → Bool) (r : ℕ) (b : Bool), 1 ≤ r → (signMatrix f).rank ≤ r →
    4 * r * {z : X × Y | f z.1 z.2 ≠ b}.ncard ≤ Fintype.card X * Fintype.card Y →
      ∃ (A : Set X) (B : Set Y) (c : Bool), IsMonoRect (Problem.total f) c A B ∧
        Fintype.card X * Fintype.card Y ≤ 8 * (A.ncard * B.ncard)

theorem cleanupBound_iff (X Y : Type*) [Fintype X] [Fintype Y] :
    CleanupBound X Y ↔
      ∀ (f : X → Y → Bool) (r : ℕ) (b : Bool), 1 ≤ r → (signMatrix f).rank ≤ r →
        4 * r * {z : X × Y | f z.1 z.2 ≠ b}.ncard ≤ Fintype.card X * Fintype.card Y →
          ∃ (A : Set X) (B : Set Y) (c : Bool), IsMonoRect (Problem.total f) c A B ∧
            Fintype.card X * Fintype.card Y ≤ 8 * (A.ncard * B.ncard) :=
  Iff.rfl

/-- **The slab-rank inequality** (plan §7, "Algebra and compression"). If `A × B` is
monochromatic for `f`, the rows `A` (the slab `M_top`) and the columns `B` (the slab `M_left`)
have sign-matrix ranks with `rank M_top + rank M_left ≤ rank M + 1`. Hence one slab has rank
at most `⌊(rank M + 1)/2⌋`. This is a hand-off from Stage 3 to Stage 6 added to the plan's
list. -/
def SlabRankBound (X Y : Type*) [Fintype X] [Fintype Y] : Prop :=
  ∀ (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (c : Bool),
    IsMonoRect (Problem.total f) c ↑A ↑B →
      (signMatrix fun (x : A) (y : Y) => f x y).rank +
          (signMatrix fun (x : X) (y : B) => f x y).rank ≤
        (signMatrix f).rank + 1

theorem slabRankBound_iff (X Y : Type*) [Fintype X] [Fintype Y] :
    SlabRankBound X Y ↔
      ∀ (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (c : Bool),
        IsMonoRect (Problem.total f) c ↑A ↑B →
          (signMatrix fun (x : A) (y : Y) => f x y).rank +
              (signMatrix fun (x : X) (y : B) => f x y).rank ≤
            (signMatrix f).rank + 1 :=
  Iff.rfl

/-- **Repeated rows** (plan §7, "Algebra and compression"). A sign matrix of rank `r` has at
most `2 ^ r` distinct rows. Distinct columns follow by transposition
(`rank_signMatrix_swap`). This is a hand-off from Stage 3 to Stage 6 added to the plan's
list. -/
def DistinctRowsBound (X Y : Type*) [Fintype X] [Fintype Y] : Prop :=
  ∀ f : X → Y → Bool, (Set.range f).ncard ≤ 2 ^ (signMatrix f).rank

theorem distinctRowsBound_iff (X Y : Type*) [Fintype X] [Fintype Y] :
    DistinctRowsBound X Y ↔ ∀ f : X → Y → Bool, (Set.range f).ncard ≤ 2 ^ (signMatrix f).rank :=
  Iff.rfl

/-! ### Stage 4: rank and discrepancy -/

/-- **Theorem (4), rank and discrepancy** (plan §5; Lovett's Theorem 2.1). If the sign matrix
of `f` has rank `r ≥ 1`, then `f` has hereditary discrepancy at least `1/(8√r)`. -/
def RankDiscrepancyBound (X Y : Type*) [Fintype X] [Fintype Y] : Prop :=
  ∀ f : X → Y → Bool, 1 ≤ (signMatrix f).rank →
    DiscAtLeast f (1 / (8 * Real.sqrt ((signMatrix f).rank : ℝ)))

theorem rankDiscrepancyBound_iff (X Y : Type*) [Fintype X] [Fintype Y] :
    RankDiscrepancyBound X Y ↔
      ∀ f : X → Y → Bool, 1 ≤ (signMatrix f).rank →
        DiscAtLeast f (1 / (8 * Real.sqrt ((signMatrix f).rank : ℝ))) :=
  Iff.rfl

/-! ### Stage 5: large monochromatic rectangles -/

/-- **Explicit form of (7)** (plan §6). If the sign matrix of `f` has rank at most `r ≥ 1`,
then `f` has a monochromatic rectangle `A × B` with
`|A||B| ≥ (1/(192√r)) (1/(4r))^⌈24√r⌉ |X||Y|`. This is (3) with `δ = 1/(8√r)` and
`ε = 1/(4r)` under the uniform distribution, followed by the cleanup theorem. -/
def ExplicitMonoRectBound (X Y : Type*) [Fintype X] [Fintype Y] : Prop :=
  ∀ (f : X → Y → Bool) (r : ℕ), 1 ≤ r → (signMatrix f).rank ≤ r →
    ∃ (A : Set X) (B : Set Y) (c : Bool), IsMonoRect (Problem.total f) c A B ∧
      1 / (192 * Real.sqrt r) * (1 / (4 * r)) ^ ⌈24 * Real.sqrt r⌉₊ *
          ((Fintype.card X : ℝ) * Fintype.card Y) ≤
        (A.ncard : ℝ) * B.ncard

theorem explicitMonoRectBound_iff (X Y : Type*) [Fintype X] [Fintype Y] :
    ExplicitMonoRectBound X Y ↔
      ∀ (f : X → Y → Bool) (r : ℕ), 1 ≤ r → (signMatrix f).rank ≤ r →
        ∃ (A : Set X) (B : Set Y) (c : Bool), IsMonoRect (Problem.total f) c A B ∧
          1 / (192 * Real.sqrt r) * (1 / (4 * r)) ^ ⌈24 * Real.sqrt r⌉₊ *
              ((Fintype.card X : ℝ) * Fintype.card Y) ≤
            (A.ncard : ℝ) * B.ncard :=
  Iff.rfl

/-- `f` has a monochromatic rectangle of relative area at least `2 ^ (-q)`, stated as
`|X||Y| ≤ 2 ^ q · |A||B|`. For an empty matrix this holds with `A = B = ∅`. -/
def HasLargeMonoRect {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) (q : ℕ) : Prop :=
  ∃ (A : Set X) (B : Set Y) (c : Bool), IsMonoRect (Problem.total f) c A B ∧
    Fintype.card X * Fintype.card Y ≤ 2 ^ q * (A.ncard * B.ncard)

theorem hasLargeMonoRect_iff {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (q : ℕ) :
    HasLargeMonoRect f q ↔
      ∃ (A : Set X) (B : Set Y) (c : Bool), IsMonoRect (Problem.total f) c A B ∧
        Fintype.card X * Fintype.card Y ≤ 2 ^ q * (A.ncard * B.ncard) :=
  Iff.rfl

/-- **Rectangle exponent.** `q` is a rectangle exponent if every function on finite types (in
the universes `u`, `v`) whose sign matrix has rank at most `r ≥ 1` has a monochromatic
rectangle of relative area at least `2 ^ (-q r)`. The quantification over all types lets the
protocol construction apply the guarantee to submatrices. -/
def IsMonoRectExponent (q : ℕ → ℕ) : Prop :=
  ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (r : ℕ),
    1 ≤ r → (signMatrix f).rank ≤ r → HasLargeMonoRect f (q r)

theorem isMonoRectExponent_iff (q : ℕ → ℕ) :
    IsMonoRectExponent.{u, v} q ↔
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (r : ℕ),
        1 ≤ r → (signMatrix f).rank ≤ r → HasLargeMonoRect f (q r) :=
  Iff.rfl

/-- **Large monochromatic rectangles (7)** (plan §6). There is a monotone natural exponent `q`
with `q(r) ≤ C₁ √(r+1) log₂(r+2)` for all `r` that is a rectangle exponent: every sign matrix
of rank at most `r ≥ 1` has a monochromatic rectangle of relative area at least `2 ^ (-q r)`. -/
def LargeMonoRectBound : Prop :=
  ∃ q : ℕ → ℕ, Monotone q ∧
    (∃ C₁ : ℝ, ∀ r : ℕ,
      (q r : ℝ) ≤ C₁ * Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2)) ∧
    IsMonoRectExponent.{u, v} q

theorem largeMonoRectBound_iff :
    LargeMonoRectBound.{u, v} ↔
      ∃ q : ℕ → ℕ, Monotone q ∧
        (∃ C₁ : ℝ, ∀ r : ℕ,
          (q r : ℝ) ≤ C₁ * Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2)) ∧
        IsMonoRectExponent.{u, v} q :=
  Iff.rfl

/-! ### Stage 6: the protocol -/

/-- **The rank-sensitive Nisan–Wigderson protocol** (plan §7). Let `q` be a rectangle
exponent. Let `D` dominate the phase recurrence: `D 1 ≥ 2`, and for `k ≥ 2`,
`D ⌊3k/4⌋ + 2 q(k) + 2 ⌈log₂(k+1)⌉ + 16 ≤ D k`. Then every total function whose sign matrix
has rank at most `r` has a protocol of depth `D r`.

The recurrence is the plan's phase structure: a phase starting at rank bound `k` compresses
repeated rows and columns (area at most `4 ^ k`), cuts a nested chain of at most
`O(2 ^ q(k) · k)` rectangles, locates the input's exit by binary search with two bits per probe,
and continues on an exit of rank at most `⌊3k/4⌋`. Unfolding it, `D r` is at least the sum of
`2 q(k_i) + 2 ⌈log₂(k_i+1)⌉ + 16` over the phase ranks `k_0 = r`, `k_{i+1} = ⌊3k_i/4⌋`, while
`k_i ≥ 2`, plus `2` for the final rank-one phase. Rank `0` means an empty matrix, which needs no
communication, so `D 0` is unconstrained. -/
def NisanWigdersonBound : Prop :=
  ∀ q D : ℕ → ℕ, IsMonoRectExponent.{u, v} q → 2 ≤ D 1 →
    (∀ k : ℕ, 2 ≤ k → D (3 * k / 4) + 2 * q k + 2 * Nat.clog 2 (k + 1) + 16 ≤ D k) →
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (r : ℕ),
        (signMatrix f).rank ≤ r → HasProtocol (Problem.total f) (D r)

theorem nisanWigdersonBound_iff :
    NisanWigdersonBound.{u, v} ↔
      ∀ q D : ℕ → ℕ, IsMonoRectExponent.{u, v} q → 2 ≤ D 1 →
        (∀ k : ℕ, 2 ≤ k → D (3 * k / 4) + 2 * q k + 2 * Nat.clog 2 (k + 1) + 16 ≤ D k) →
          ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (r : ℕ),
            (signMatrix f).rank ≤ r → HasProtocol (Problem.total f) (D r) :=
  Iff.rfl

/-! ### Stage 7: the final theorem -/

/-- **The square-root-rank bound** (plan §2), the statement of `exists_hasProtocol_sqrt_rank`.
There is a universal constant `C > 0` such that every total function `f : Fin m → Fin n → Bool`
whose sign matrix has rank `r` has a deterministic protocol of depth at most
`C √(r+1) log₂(r+2)`. The shifts include empty matrices (`r = 0`) and nonconstant rank-one
matrices. -/
def SqrtRankBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    let r := (signMatrix f).rank
    ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
      (c : ℝ) ≤ C * Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2)

theorem sqrtRankBound_iff :
    SqrtRankBound ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
        let r := (signMatrix f).rank
        ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
          (c : ℝ) ≤ C * Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2) :=
  Iff.rfl

/-- **The unshifted bound** (plan §2). For rank `r ≥ 2`, depth at most `C' √r log₂ r`, with a
universal constant `C' > 0`. The hypothesis `2 ≤ r` makes `log₂ r` positive. -/
def SqrtRankBoundUnshifted : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    let r := (signMatrix f).rank
    2 ≤ r → ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
      (c : ℝ) ≤ C * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ)

theorem sqrtRankBoundUnshifted_iff :
    SqrtRankBoundUnshifted ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
        let r := (signMatrix f).rank
        2 ≤ r → ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
          (c : ℝ) ≤ C * Real.sqrt (r : ℝ) * Real.logb 2 (r : ℝ) :=
  Iff.rfl

end CommunicationComplexity.SqrtRank
