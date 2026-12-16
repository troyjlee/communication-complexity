import CommunicationComplexity.Bounds.CubeRootRank.Interfaces
import CommunicationComplexity.Bounds.CubeRootRank.GaussianFock
import CommunicationComplexity.Probability.Conditioning
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Target statements for Luo's subpolynomial log-rank bound

Milestone 0 of `docs/plans/SUBPOLY_RANK_PLAN.md`. This file states, but does not prove, the main
theorem of J. Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), and
the four intermediate results its proof combines. Each is a `Prop`-valued definition, so nothing
here is assumed. The `*_iff` theorems restate the definitions by `Iff.rfl`, so that `lean-loop`
protects the statement text.

* `MainBound`: Theorem 1.1, with `H_C(r) = exp(C √(ℓ(r) ℓ(ℓ(r))))` (`subRate`), where
  `ℓ(x) = max 1 (ln x)`: the paper takes every logarithm in `H_C` to be at least one.
* `LocalInterpBound`: Lemma 2.1, local fits give a rectangle.
* `CommonRowRepr`: Proposition 2.2, the common row representation.
* `Heat.HeatEstimate`: Proposition 3.1, the heat estimate.
* `TwoSamples`: Lemma 4.1, independent against repeated samples.
* `BrouwerBall`: Brouwer's fixed-point theorem for the closed unit ball of `ℝⁿ`, which §4.4 uses
  and Mathlib does not have. It is a statement to be proved on its own track, not an axiom.

Throughout, the rank is the real rank of the **sign** matrix `signMatrix f`, as in the paper.

`CommunicationComplexityChecks/SubpolyRankInterfaces.lean` shows that the hypotheses can be met:
a fit with nonzero targets, all hypotheses of `LocalInterpBound` at once, those of `TwoSamples`
for every `k ≥ exp(2·10⁴)`, and the structural hypotheses of `HeatEstimate` together with its
conditions (i), (ii) and (iv) at every scale `E ≥ 1`. It also checks that `CommonRowRepr` and
`LocalInterpBound` compose, by the averaging in the proof of Theorem 1.1.

## Readings chosen where the paper is ambiguous

The milestone-0 read of the paper settled these; each is the reading the later use needs.

* **Lemma 2.1.** `F` is the `±1` sign matrix of `f`; the scale `a ≥ 1` and the bound `M` are
  shared by all pairs; the fits are stated in Gram form (`HasExpFit`). For `a > 0` and `M ≥ 0`, a
  vector `w` with `‖w‖ ≤ M` and `⟨w, q_a(p_i - p_x)⟩ = c_i` for every row `i` exists, in any Hilbert space
  carrying the feature map `q_a(z) = ⊕_j a^{j/2} (j!)^{-1/2} z^{⊗j}`, if and only if some `β` has
  `K β = c` and `βᵀ K β ≤ M²`, for `K_{ij} = exp(a ⟨p_i - p_x, p_j - p_x⟩)`: the minimum-norm fit
  is `∑ β_j q_a(p_j - p_x)`. The equivalence needs `M ≥ 0`: for `M < 0` and zero targets, `β = 0`
  meets the Gram condition but no vector has negative norm. It also needs `a > 0`, since `q_a`
  is defined through `a^{j/2}`: for `a < 0`, two points at distance one admit a Gram fit with
  `M = 0` to nonzero targets. Lemma 2.1 and Proposition 2.2 both require `a ≥ 1` and `M ≥ 0`.
* **Proposition 2.2.** The points are common to all rows and columns for a fixed column law `ν`;
  `a`, `M`, `c` may depend on `ν` (as printed); each row `x` has its own column set of `ν`-mass at
  least `c` (mass under `ν` itself, not a conditioned law). The threshold `r₀` and the constant
  `c_*` are existential. The dimension `n₀` is at least one, so that `ln n₀` is not Lean's
  `Real.log 0 = 0`; this loses nothing, since points in `ℝ⁰` can be replaced by the zero points of
  `ℝ¹`, which have the same Gram matrices.
* **Lemma 4.1.** A restriction of cost `b` conditions the column law on a set of mass at least
  `e^{-b}`; here `b = k ln(1 + d₀) ≤ k ln N`. The two indices are independent draws from the
  conditioned law. One set works for every contraction `Q` from the tensor square into any inner
  product space, and is chosen before `Q`.
* **Proposition 3.1.** See `Heat`: `V⁺ = ℝ1 ⊕ V` is given by structure constants; the split maps
  of (3.3) depend on the split and on the block and have their own codomains; the test in (iv)
  uses the first `a` slots of `Z_s` and the first `b` slots of `Z_l`, carrying the unused slots;
  the norm in (iv) is the full Euclidean norm.
-/

namespace CommunicationComplexity.SubpolyRank

open SqrtRank CubeRootRank Matrix
open scoped InnerProductSpace

universe u v

/-! ### Theorem 1.1 -/

/-- `ℓ(x) = max 1 (ln x)`: the paper takes every logarithm in `H_C` to be at least one. -/
noncomputable def logOne (x : ℝ) : ℝ := max 1 (Real.log x)

theorem logOne_def (x : ℝ) : logOne x = max 1 (Real.log x) := rfl

/-- The paper's `H_C(r) = exp(C √(ln r · ln ln r))`, every logarithm at least one. -/
noncomputable def subRate (C : ℝ) (r : ℕ) : ℝ :=
  Real.exp (C * Real.sqrt (logOne r * logOne (logOne r)))

theorem subRate_def (C : ℝ) (r : ℕ) :
    subRate C r = Real.exp (C * Real.sqrt (logOne r * logOne (logOne r))) := rfl

/-- **Theorem 1.1** (Luo). One absolute constant `C > 0`: every total `f` whose sign matrix has
real rank `r` has a deterministic protocol of cost at most `H_C(r)`, and under every product law
`μ × ν` a monochromatic rectangle of cost `-ln(μ(A) ν(B))` at most `H_C(r)`. (The paper's
`r ≥ 1` is automatic: a sign matrix on nonempty types has a nonzero entry.) -/
def MainBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
      [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
      let r := (signMatrix f).rank
      (detComplexity (Problem.total f) : ℝ) ≤ subRate C r ∧
      ∀ (μ : FinDist X) (ν : FinDist Y),
        ∃ (A : Set X) (B : Set Y) (b : Bool),
          IsMonoRect (Problem.total f) b A B ∧
          Real.exp (-(subRate C r)) ≤ μ.eventMass A * ν.eventMass B

theorem mainBound_iff :
    MainBound.{u, v} ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
          [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
          let r := (signMatrix f).rank
          (detComplexity (Problem.total f) : ℝ) ≤ subRate C r ∧
          ∀ (μ : FinDist X) (ν : FinDist Y),
            ∃ (A : Set X) (B : Set Y) (b : Bool),
              IsMonoRect (Problem.total f) b A B ∧
              Real.exp (-(subRate C r)) ≤ μ.eventMass A * ν.eventMass B :=
  Iff.rfl

/-! ### Lemma 2.1 and Proposition 2.2 -/

/-- The matrix `K_{ij} = exp(a ⟨p_i - p_x, p_j - p_x⟩)`. For `a > 0` it is the Gram matrix
`⟨q_a(p_i - p_x), q_a(p_j - p_x)⟩` of the feature map `q_a` at the differences from the anchor
`x`; the definition makes sense for every `a`. -/
noncomputable def expGram {X : Type*} {n : ℕ} (a : ℝ) (p : X → EuclideanSpace ℝ (Fin n)) (x : X) :
    Matrix X X ℝ :=
  Matrix.of fun i j => Real.exp (a * ⟪p i - p x, p j - p x⟫_ℝ)

theorem expGram_apply {X : Type*} {n : ℕ} (a : ℝ) (p : X → EuclideanSpace ℝ (Fin n)) (x : X)
    (i j : X) : expGram a p x i j = Real.exp (a * ⟪p i - p x, p j - p x⟫_ℝ) := rfl

/-- A fit `(2.1)` of norm at most `M` at the anchor `x` with targets `c`, in Gram form: some `β`
has `K β = c` and `βᵀ K β ≤ M²`. For `a > 0` and `M ≥ 0` this is equivalent to a vector `w` of
norm at most `M` in the feature space with `⟨w, q_a(p_i - p_x)⟩ = c_i` for every `i`. For `M < 0`
it is not: with zero targets `β = 0` meets the Gram condition, but no vector has negative norm.
Nor is it for `a < 0`, where `q_a` is not defined and the Gram form can hold with `M = 0` for
nonzero targets. -/
def HasExpFit {X : Type*} [Fintype X] {n : ℕ} (a : ℝ) (p : X → EuclideanSpace ℝ (Fin n)) (x : X)
    (c : X → ℝ) (M : ℝ) : Prop :=
  ∃ β : X → ℝ, expGram a p x *ᵥ β = c ∧ β ⬝ᵥ (expGram a p x *ᵥ β) ≤ M ^ 2

theorem hasExpFit_iff {X : Type*} [Fintype X] {n : ℕ} (a : ℝ) (p : X → EuclideanSpace ℝ (Fin n))
    (x : X) (c : X → ℝ) (M : ℝ) :
    HasExpFit a p x c M ↔
      ∃ β : X → ℝ, expGram a p x *ᵥ β = c ∧ β ⬝ᵥ (expGram a p x *ᵥ β) ≤ M ^ 2 :=
  Iff.rfl

/-- **Lemma 2.1** (local interpolation). One absolute constant `C`: if the points `p_i ∈ ℝ^{n₀}`
have norm at most two, `a ≥ 1`, and every pair `(x, y)` of a set `G` of `μ × ν`-mass at least
`c > 0` has a fit of norm at most `M` to the targets `F_{iy} - F_{xy}`, then there is a
monochromatic rectangle of cost at most `C ((1+a) ℓ⁴ + (1+M²) ℓ³ + ℓ ln(1/c))`, where
`ℓ = log₂(16 + r² + n₀)`. The fits are stated in Gram form (`HasExpFit`), which is equivalent to
a fit in the feature space because `a ≥ 1` and `M ≥ 0` are assumed. -/
def LocalInterpBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool)
      (μ : FinDist X) (ν : FinDist Y) (n : ℕ) (p : X → EuclideanSpace ℝ (Fin n))
      (a M c : ℝ) (G : Finset (X × Y)),
      (∀ i, ‖p i‖ ≤ 2) → 1 ≤ a → 0 ≤ M → 0 < c →
      c ≤ ∑ q ∈ G, μ.prob q.1 * ν.prob q.2 →
      (∀ q ∈ G, HasExpFit a p q.1 (fun i => signMatrix f i q.2 - signMatrix f q.1 q.2) M) →
      let ℓ := Real.logb 2 (16 + ((signMatrix f).rank : ℝ) ^ 2 + n)
      HasWeightedMonoRect f μ ν
        (Real.exp (-(C * ((1 + a) * ℓ ^ 4 + (1 + M ^ 2) * ℓ ^ 3 + ℓ * Real.log (1 / c)))))

theorem localInterpBound_iff :
    LocalInterpBound.{u, v} ↔
      ∃ C : ℝ, 0 < C ∧
        ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool)
          (μ : FinDist X) (ν : FinDist Y) (n : ℕ) (p : X → EuclideanSpace ℝ (Fin n))
          (a M c : ℝ) (G : Finset (X × Y)),
          (∀ i, ‖p i‖ ≤ 2) → 1 ≤ a → 0 ≤ M → 0 < c →
          c ≤ ∑ q ∈ G, μ.prob q.1 * ν.prob q.2 →
          (∀ q ∈ G, HasExpFit a p q.1 (fun i => signMatrix f i q.2 - signMatrix f q.1 q.2) M) →
          let ℓ := Real.logb 2 (16 + ((signMatrix f).rank : ℝ) ^ 2 + n)
          HasWeightedMonoRect f μ ν
            (Real.exp (-(C * ((1 + a) * ℓ ^ 4 + (1 + M ^ 2) * ℓ ^ 3 + ℓ * Real.log (1 / c))))) :=
  Iff.rfl

/-- `k = exp(J/E)` with `J = ln r` and `E = ⌊c_* √(J / ln J)⌋` (Proposition 2.2). -/
noncomputable def kParam (cs : ℝ) (r : ℕ) : ℝ :=
  Real.exp (Real.log r / ⌊cs * Real.sqrt (Real.log r / Real.log (Real.log r))⌋₊)

theorem kParam_def (cs : ℝ) (r : ℕ) :
    kParam cs r =
      Real.exp (Real.log r / ⌊cs * Real.sqrt (Real.log r / Real.log (Real.log r))⌋₊) := rfl

/-- **Proposition 2.2** (common row representation). For some `c_* > 0`, `C` and `r₀`: for every
`f` of rank `r ≥ r₀` and every column law `ν` there are common row points `p_i ∈ ℝ^{n₀}`, with
`n₀ ≥ 1`, of norm at most two and parameters `a ≥ 1`, `M ≥ 0`, `0 < c ≤ 1` with
`a, M, ln n₀, ln(1/c) ≤ k^C`, such that every row `x` has a set of columns of `ν`-mass at least
`c` carrying fits of norm at most `M`. (`n₀ ≥ 1` keeps `ln n₀` away from Lean's `Real.log 0 = 0`;
points in `ℝ⁰` can be replaced by the zero points of `ℝ¹`, which have the same Gram matrices.) -/
def CommonRowRepr : Prop :=
  ∃ (cs C : ℝ) (r₀ : ℕ), 0 < cs ∧ 0 < C ∧
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      r₀ ≤ (signMatrix f).rank →
      ∀ ν : FinDist Y,
        ∃ (n : ℕ) (p : X → EuclideanSpace ℝ (Fin n)) (a M c : ℝ),
          1 ≤ n ∧ (∀ i, ‖p i‖ ≤ 2) ∧ 1 ≤ a ∧ 0 ≤ M ∧ 0 < c ∧ c ≤ 1 ∧
          a ≤ kParam cs (signMatrix f).rank ^ C ∧ M ≤ kParam cs (signMatrix f).rank ^ C ∧
          Real.log n ≤ kParam cs (signMatrix f).rank ^ C ∧
          Real.log (1 / c) ≤ kParam cs (signMatrix f).rank ^ C ∧
          ∀ x, ∃ E : Finset Y, c ≤ ∑ y ∈ E, ν.prob y ∧
            ∀ y ∈ E, HasExpFit a p x (fun i => signMatrix f i y - signMatrix f x y) M

theorem commonRowRepr_iff :
    CommonRowRepr.{u, v} ↔
      ∃ (cs C : ℝ) (r₀ : ℕ), 0 < cs ∧ 0 < C ∧
        ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
          r₀ ≤ (signMatrix f).rank →
          ∀ ν : FinDist Y,
            ∃ (n : ℕ) (p : X → EuclideanSpace ℝ (Fin n)) (a M c : ℝ),
              1 ≤ n ∧ (∀ i, ‖p i‖ ≤ 2) ∧ 1 ≤ a ∧ 0 ≤ M ∧ 0 < c ∧ c ≤ 1 ∧
              a ≤ kParam cs (signMatrix f).rank ^ C ∧ M ≤ kParam cs (signMatrix f).rank ^ C ∧
              Real.log n ≤ kParam cs (signMatrix f).rank ^ C ∧
              Real.log (1 / c) ≤ kParam cs (signMatrix f).rank ^ C ∧
              ∀ x, ∃ E : Finset Y, c ≤ ∑ y ∈ E, ν.prob y ∧
                ∀ y ∈ E, HasExpFit a p x (fun i => signMatrix f i y - signMatrix f x y) M :=
  Iff.rfl

/-! ### Lemma 4.1 -/

/-- `u ⊗ v` in coordinates: `(u ⊗ v)(p, q) = u_p v_q`. -/
noncomputable def tens {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 fun q => u q.1 * v q.2

/-- **Lemma 4.1** (two samples). For large `k`: let `u_y` (`y` drawn from `ν`) lie in the unit
ball, let `d₀` be the dimension of their span, `N = 2 + 2 d₀` and `ln N ≤ 10⁻⁸ (ln k)²`. Then
some column set `S` of mass at least `e^{-k ln(1 + d₀)}` has, under `ν` conditioned on `S`, for
every linear `Q` of norm at most one from the tensor square into any inner product space:
`E_{y,y'} ‖Q(u_y ⊗ u_{y'})‖² ≤ 1/k` (independent draws) implies `E_y ‖Q(u_y ⊗ u_y)‖² ≤ k^{-1/1024}`.
The set does not depend on `Q`.

The cost is the paper's `O(k log N)` with constant one and `log(1 + d₀) ≤ log N`: the set is the
entropy minimizer at `K = k` (§5.1), whose cost is at most `k log(1 + d₀)`; the further
restrictions of §5.2–5.5 occur only inside the proof by contradiction. The index types `Y`, `ι`
and `K` live in `Type`; a column type in another universe is first reindexed by
`Fin (Fintype.card Y)`, which carries the law, the list and the conditioned laws along. -/
def TwoSamples : Prop :=
  ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
    ∀ (Y : Type) [Fintype Y] (ν : FinDist Y) (ι : Type) [Fintype ι]
      (u : Y → EuclideanSpace ℝ ι), (∀ y, ‖u y‖ ≤ 1) →
      let d₀ : ℕ := Module.finrank ℝ (Submodule.span ℝ (Set.range u))
      Real.log (2 + 2 * d₀) ≤ 1e-8 * Real.log k ^ 2 →
      ∃ (S : Set Y) (hS : 0 < ν.eventMass S),
        Real.exp (-(k * Real.log (1 + d₀))) ≤ ν.eventMass S ∧
        ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
          (Q : EuclideanSpace ℝ (ι × ι) →L[ℝ] K), ‖Q‖ ≤ 1 →
          (∑ y, ∑ y', (ν.cond S hS).prob y * (ν.cond S hS).prob y' *
              ‖Q (tens (u y) (u y'))‖ ^ 2 ≤ k⁻¹) →
          ∑ y, (ν.cond S hS).prob y * ‖Q (tens (u y) (u y))‖ ^ 2 ≤ k ^ (-(1 / 1024 : ℝ))

theorem twoSamples_iff :
    TwoSamples ↔
      ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
        ∀ (Y : Type) [Fintype Y] (ν : FinDist Y) (ι : Type) [Fintype ι]
          (u : Y → EuclideanSpace ℝ ι), (∀ y, ‖u y‖ ≤ 1) →
          let d₀ : ℕ := Module.finrank ℝ (Submodule.span ℝ (Set.range u))
          Real.log (2 + 2 * d₀) ≤ 1e-8 * Real.log k ^ 2 →
          ∃ (S : Set Y) (hS : 0 < ν.eventMass S),
            Real.exp (-(k * Real.log (1 + d₀))) ≤ ν.eventMass S ∧
            ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
              (Q : EuclideanSpace ℝ (ι × ι) →L[ℝ] K), ‖Q‖ ≤ 1 →
              (∑ y, ∑ y', (ν.cond S hS).prob y * (ν.cond S hS).prob y' *
                  ‖Q (tens (u y) (u y'))‖ ^ 2 ≤ k⁻¹) →
              ∑ y, (ν.cond S hS).prob y * ‖Q (tens (u y) (u y))‖ ^ 2 ≤
                k ^ (-(1 / 1024 : ℝ)) :=
  Iff.rfl

/-! ### Brouwer's fixed-point theorem -/

/-- Brouwer's fixed-point theorem for the closed unit ball of `ℝⁿ`: a continuous self-map has a
fixed point. §4.4 applies it to a finite product of balls, which the milestone-0 read reduces to
one ball. Mathlib does not have it; it is proved on its own track, and until then results that
use it take it as an explicit hypothesis. -/
def BrouwerBall : Prop :=
  ∀ (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    ContinuousOn g (Metric.closedBall 0 1) →
    Set.MapsTo g (Metric.closedBall 0 1) (Metric.closedBall 0 1) →
    ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g x = x

theorem brouwerBall_iff :
    BrouwerBall ↔
      ∀ (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        ContinuousOn g (Metric.closedBall 0 1) →
        Set.MapsTo g (Metric.closedBall 0 1) (Metric.closedBall 0 1) →
        ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g x = x :=
  Iff.rfl

/-! ### Proposition 3.1 -/

namespace Heat

/-- `V^{⊗u}` for `V = ℝⁿ`. -/
abbrev VT (n u : ℕ) := TPow (Fin n) u
/-- `(V⁺)^{⊗u}` for `V⁺ = ℝ^{Option (Fin n)}`, the coordinate `none` being the unit. -/
abbrev VPT (n u : ℕ) := TPow (Option (Fin n)) u
/-- `𝓜 ⊗ (V⁺)^{⊗u}` with `𝓜 = ℝ^μ`. -/
abbrev Cod (n : ℕ) (μ : Type) [Fintype μ] (u : ℕ) :=
  EuclideanSpace ℝ (μ × (Fin u → Option (Fin n)))

section Params
variable (E : ℕ)
/-- The parameters (3.1): `D = 20E`. -/
def dD : ℕ := 20 * E
/-- `R = D^{10⁶}`. -/
noncomputable def rR : ℝ := (dD E : ℝ) ^ (10 ^ 6 : ℕ)
/-- `L = R^D`. -/
noncomputable def lL : ℝ := rR E ^ dD E
/-- `B = 4 R^E`. -/
noncomputable def bB : ℝ := 4 * rR E ^ E
/-- `η = L⁻⁴`. -/
noncomputable def eta : ℝ := (lL E ^ 4)⁻¹
/-- `ζ = D⁴⁰`. -/
noncomputable def zeta : ℝ := (dD E : ℝ) ^ 40
/-- `λ_u = L⁴ D^{40(2D-u)}`. -/
noncomputable def lam (u : ℕ) : ℝ := lL E ^ 4 * (dD E : ℝ) ^ (40 * (2 * dD E - u))
end Params

/-- Structure constants `e_i e_j = ∑_k c i j k e_k` of a commutative associative algebra on
`ℝ^{Option (Fin n)}` with unit `e_none` and ideal `V = span {e_(some i)}`, whose multiplication
has norm at most four on the Hilbert tensor product. -/
structure HeatAlg (n : ℕ) where
  c : Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ
  unit_mul : ∀ j k, c none j k = if j = k then 1 else 0
  comm : ∀ i j k, c i j k = c j i k
  assoc : ∀ i j k l, ∑ m, c i j m * c m k l = ∑ m, c j k m * c i m l
  ideal : ∀ i j, c (some i) j none = 0
  norm_mul_le : ∀ x : EuclideanSpace ℝ (Option (Fin n) × Option (Fin n)),
    ‖(WithLp.toLp 2 (fun k => ∑ p, x p * c p.1 p.2 k) : EuclideanSpace ℝ (Option (Fin n)))‖ ≤
      4 * ‖x‖

variable {n : ℕ}

/-- Slotwise product on `(V⁺)^{⊗u}`. -/
noncomputable def slotMul (A : HeatAlg n) {u : ℕ} (x y : VPT n u) : VPT n u :=
  WithLp.toLp 2 fun κ => ∑ ι, ∑ ι', x ι * y ι' * ∏ r, A.c (ι r) (ι' r) (κ r)

/-- `V^{⊗u} ⊆ (V⁺)^{⊗u}`. -/
noncomputable def incl {u : ℕ} (x : VT n u) : VPT n u :=
  WithLp.toLp 2 fun κ => ∑ ι, if κ = (fun r => some (ι r)) then x ι else 0

/-- `1^{⊗u}`. -/
noncomputable def oneT (n u : ℕ) : VPT n u := EuclideanSpace.single (fun _ => none) 1

/-- `m ⊗ w ∈ 𝓜 ⊗ (V⁺)^{⊗u}`. -/
noncomputable def tensM {μ : Type} [Fintype μ] {u : ℕ} (m : EuclideanSpace ℝ μ) (w : VPT n u) :
    Cod n μ u :=
  WithLp.toLp 2 fun p => m p.1 * w p.2

/-- Permuting the slots of a tensor: `(σ x)(κ) = x(κ ∘ σ)`. -/
noncomputable def permT {ι : Type*} [Fintype ι] {u : ℕ} (σ : Equiv.Perm (Fin u)) (x : TPow ι u) :
    TPow ι u :=
  WithLp.toLp 2 fun κ => x (κ ∘ σ)

/-- Permuting the external slots of `𝓜 ⊗ (V⁺)^{⊗u}`, trivially on `𝓜`. -/
noncomputable def permCod {μ : Type} [Fintype μ] {u : ℕ} (σ : Equiv.Perm (Fin u))
    (y : Cod n μ u) : Cod n μ u :=
  WithLp.toLp 2 fun p => y (p.1, p.2 ∘ σ)

/-- Matrix entry of a map between coordinate spaces. -/
noncomputable def ent {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) (b : β) (a : α) : ℝ :=
  F (EuclideanSpace.single a 1) b

/-- `(F ⊗ G) y` for `y ∈ ℝ^{α × γ}`. -/
noncomputable def kron {α β γ δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
    [DecidableEq γ] [Fintype δ]
    (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ)
    (y : EuclideanSpace ℝ (α × γ)) : EuclideanSpace ℝ (β × δ) :=
  WithLp.toLp 2 fun q => ∑ p, ent F q.1 p.1 * ent G q.2 p.2 * y p

/-- `V^{⊗(a+b)} = V^{⊗a} ⊗ V^{⊗b}`: first `a` slots, last `b` slots. -/
noncomputable def splitT {a b : ℕ} (x : VT n (a + b)) :
    EuclideanSpace ℝ ((Fin a → Fin n) × (Fin b → Fin n)) :=
  WithLp.toLp 2 fun p => x (Fin.append p.1 p.2)

/-- The factorization (3.3) for one ordered split `a + b`. The two blocks have their own maps
(they may differ when `a = b`) and their own codomains `ℝ^{ι₁}`, `ℝ^{ι₂}`. -/
structure Factor (μ : ℕ → Type) [∀ u, Fintype (μ u)] (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (a b : ℕ) where
  ι₁ : Type
  ι₂ : Type
  [fin₁ : Fintype ι₁]
  [fin₂ : Fintype ι₂]
  [dec₁ : DecidableEq ι₁]
  [dec₂ : DecidableEq ι₂]
  U₁ : VT n a →L[ℝ] EuclideanSpace ℝ ι₁
  V₁ : VT n a →L[ℝ] EuclideanSpace ℝ ι₁
  U₂ : VT n b →L[ℝ] EuclideanSpace ℝ ι₂
  V₂ : VT n b →L[ℝ] EuclideanSpace ℝ ι₂
  Lab : EuclideanSpace ℝ (ι₁ × ι₂) →L[ℝ] Cod n (μ (a + b)) (a + b)
  norm_Lab : ‖Lab‖ ≤ 1
  norm_U₁ : ‖U₁‖ ≤ 1
  norm_U₂ : ‖U₂‖ ≤ 1
  norm_V₁ : ‖V₁‖ ≤ 1
  norm_V₂ : ‖V₂‖ ≤ 1
  norm_UV₁ : ‖U₁ + V₁‖ ≤ 1
  norm_UV₂ : ‖U₂ + V₂‖ ≤ 1
  factor : ∀ x, Φ (a + b) x = Lab (kron (U₁ + V₁) (U₂ + V₂) (splitT x))
  /-- `V₁^* V₁ ⪯ Φ_a^* Φ_a`, as a quadratic-form inequality. -/
  dom₁ : ∀ x, ‖V₁ x‖ ≤ ‖Φ a x‖
  /-- `V₂^* V₂ ⪯ Φ_b^* Φ_b`, as a quadratic-form inequality. -/
  dom₂ : ∀ y, ‖V₂ y‖ ≤ ‖Φ b y‖

attribute [instance] Factor.fin₁ Factor.fin₂ Factor.dec₁ Factor.dec₂

section Ops
variable {μ : ℕ → Type} [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]

/-- Position of `r ∈ I` in the increasing enumeration of `I`. -/
noncomputable def pos {s : ℕ} (I : Finset (Fin s)) (r : Fin s) (h : r ∈ I) : Fin I.card :=
  (I.orderIsoOfFin rfl).symm ⟨r, h⟩

/-- `Φ_{|I|,I}`: `Φ_{|I|}` on the slots in `I` (in increasing order), the other slots carried
along: `V^{⊗s} → (𝓜 ⊗ (V⁺)^{⊗|I|}) ⊗ V^{⊗([s] \ I)}`. -/
noncomputable def phiOn (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (I : Finset (Fin s)) :
    VT n s →L[ℝ]
      EuclideanSpace ℝ ((μ I.card × (Fin I.card → Option (Fin n))) × ({r // r ∉ I} → Fin n)) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin fun q (κ : Fin s → Fin n) =>
      ent (Φ I.card) q.1 (fun j => κ (I.orderIsoOfFin rfl j)) *
        if (fun r : {r // r ∉ I} => κ r.1) = q.2 then 1 else 0)

/-- The heat operator (3.4), `A_s = ∑_{∅ ≠ I ⊆ [s]} λ_{|I|} Φ_{|I|,I}^* Φ_{|I|,I}`. -/
noncomputable def heatOp (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (s : ℕ) :
    VT n s →L[ℝ] VT n s :=
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin s))).filter (· ≠ ∅),
    lam E I.card • (ContinuousLinearMap.adjoint (phiOn Φ I) ∘L phiOn Φ I)

/-- `Z_s(t) = e^{-t A_s} T_s`. -/
noncomputable def heatZ (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (s : ℕ)
    (t : ℝ) : VT n s :=
  NormedSpace.exp (-(t • heatOp E Φ s)) (T s)

/-- One ordered cover `I ∪ J = [s]`: `x` on the slots of `I`, `y` on those of `J`, multiplied
(by `μ₀`) on `I ∩ J`. -/
noncomputable def coverT (A : HeatAlg n) {s : ℕ} (I J : Finset (Fin s)) (x : VT n I.card)
    (y : VT n J.card) : VT n s :=
  WithLp.toLp 2 fun κ => ∑ α, ∑ β, x α * y β * ∏ r,
    if hI : r ∈ I then
      if hJ : r ∈ J then A.c (some (α (pos I r hI))) (some (β (pos J r hJ))) (some (κ r))
      else if α (pos I r hI) = κ r then 1 else 0
    else if hJ : r ∈ J then (if β (pos J r hJ) = κ r then 1 else 0) else 0

/-- `C_s(T)`: the sum over ordered covers `I ∪ J = [s]` by nonempty sets. -/
noncomputable def coverSum (A : HeatAlg n) (T : ∀ s, VT n s) (s : ℕ) : VT n s :=
  ∑ IJ ∈ (Finset.univ : Finset (Finset (Fin s) × Finset (Fin s))).filter
      (fun IJ => IJ.1 ≠ ∅ ∧ IJ.2 ≠ ∅ ∧ IJ.1 ∪ IJ.2 = Finset.univ),
    coverT A IJ.1 IJ.2 (T IJ.1.card) (T IJ.2.card)

/-- The test of (iv): `Q_{a,b} = L_{a,b}(U_a ⊗ U_b)` on the first `a` slots of `Z_s` and the
first `b` slots of `Z_l`, with the `s' = s - a` and `l' = l - b` unused slots carried along. -/
noncomputable def testT {Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u} {a b : ℕ} (F : Factor μ Φ a b)
    {s' l' : ℕ} (Zs : VT n (a + s')) (Zl : VT n (b + l')) :
    EuclideanSpace ℝ
      ((μ (a + b) × (Fin (a + b) → Option (Fin n))) × ((Fin s' → Fin n) × (Fin l' → Fin n))) :=
  WithLp.toLp 2 fun q => ∑ p : (Fin a → Fin n) × (Fin b → Fin n),
    F.Lab (kron F.U₁ F.U₂ (EuclideanSpace.single p 1)) q.1 *
      Zs (Fin.append p.1 q.2.1) * Zl (Fin.append p.2 q.2.2)

end Ops

/-- **Proposition 3.1** (heat estimate). For `D = 20E` with `E` large, no data satisfy the
hypotheses on `V⁺`, `Φ_u` and the splits together with (i)–(iv). -/
def HeatEstimate : Prop :=
  ∃ E₀ : ℕ, ∀ E ≥ E₀,
    ∀ (n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
      (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u),
      -- contractions
      (∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖Φ u‖ ≤ 1) →
      -- intertwining permutations of the `u` slots, trivially on `𝓜_u`
      (∀ u, 1 ≤ u → u ≤ 2 * dD E → ∀ σ x, Φ u (permT σ x) = permCod σ (Φ u x)) →
      -- (3.2): `Φ_u^*(m ⊗ w) = Φ_u^*(m ⊗ 1^{⊗u}) · w`
      (∀ u, 1 ≤ u → u ≤ 2 * dD E → ∀ m w,
        incl (ContinuousLinearMap.adjoint (Φ u) (tensM m w)) =
          slotMul A (incl (ContinuousLinearMap.adjoint (Φ u) (tensM m (oneT n u)))) w) →
      -- (3.3) for every ordered split `a + b = u ≤ 2D`
      ∀ (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b)
      (T : ∀ s, VT n s), (∀ s, 1 ≤ s → s ≤ 2 * dD E → ∀ σ, permT σ (T s) = T s) →
      ¬ ( -- (i)
          (∀ s, 1 ≤ s → s ≤ 2 * dD E → ‖T s‖ ≤ bB E ∧
            (dD E < s → ‖T s‖ ≤ bB E * rR E ^ (-(9 * (s : ℝ) / 10)))) ∧
          -- (ii)
          (∃ v : VT n 1, ‖v‖ ≤ 1 ∧ ⟪v, T 1⟫_ℝ = 1 ∧ ‖Φ 1 v‖ ≤ 3 * eta E) ∧
          -- (iii)
          (∃ θ : ℝ, |θ| ≤ (lL E ^ 10)⁻¹ ∧ ∃ m : ∀ s, EuclideanSpace ℝ (μ s),
            ∀ s, 1 ≤ s → s ≤ 2 * dD E →
              ‖m s‖ ≤ bB E ^ 2 + 2 * |θ| * bB E ∧
              coverSum A T s + (2 * θ) • T s =
                ContinuousLinearMap.adjoint (Φ s) (tensM (m s) (oneT n s))) ∧
          -- (iv)
          (∀ a s' b l' (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : a + s' ≤ dD E) (hl : b + l' ≤ dD E),
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              ‖testT (F a b ha hb (by omega)) (heatZ E Φ T (a + s') t) (heatZ E Φ T (b + l') t)‖ ≤
                (lL E ^ 10)⁻¹))


theorem heatEstimate_iff :
    HeatEstimate ↔
    ∃ E₀ : ℕ, ∀ E ≥ E₀,
      ∀ (n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
        (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u),
        -- contractions
        (∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖Φ u‖ ≤ 1) →
        -- intertwining permutations of the `u` slots, trivially on `𝓜_u`
        (∀ u, 1 ≤ u → u ≤ 2 * dD E → ∀ σ x, Φ u (permT σ x) = permCod σ (Φ u x)) →
        -- (3.2): `Φ_u^*(m ⊗ w) = Φ_u^*(m ⊗ 1^{⊗u}) · w`
        (∀ u, 1 ≤ u → u ≤ 2 * dD E → ∀ m w,
          incl (ContinuousLinearMap.adjoint (Φ u) (tensM m w)) =
            slotMul A (incl (ContinuousLinearMap.adjoint (Φ u) (tensM m (oneT n u)))) w) →
        -- (3.3) for every ordered split `a + b = u ≤ 2D`
        ∀ (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b)
        (T : ∀ s, VT n s), (∀ s, 1 ≤ s → s ≤ 2 * dD E → ∀ σ, permT σ (T s) = T s) →
        ¬ ( -- (i)
            (∀ s, 1 ≤ s → s ≤ 2 * dD E → ‖T s‖ ≤ bB E ∧
              (dD E < s → ‖T s‖ ≤ bB E * rR E ^ (-(9 * (s : ℝ) / 10)))) ∧
            -- (ii)
            (∃ v : VT n 1, ‖v‖ ≤ 1 ∧ ⟪v, T 1⟫_ℝ = 1 ∧ ‖Φ 1 v‖ ≤ 3 * eta E) ∧
            -- (iii)
            (∃ θ : ℝ, |θ| ≤ (lL E ^ 10)⁻¹ ∧ ∃ m : ∀ s, EuclideanSpace ℝ (μ s),
              ∀ s, 1 ≤ s → s ≤ 2 * dD E →
                ‖m s‖ ≤ bB E ^ 2 + 2 * |θ| * bB E ∧
                coverSum A T s + (2 * θ) • T s =
                  ContinuousLinearMap.adjoint (Φ s) (tensM (m s) (oneT n s))) ∧
            -- (iv)
            (∀ a s' b l' (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : a + s' ≤ dD E) (hl : b + l' ≤ dD E),
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
                ‖testT (F a b ha hb (by omega)) (heatZ E Φ T (a + s') t) (heatZ E Φ T (b + l') t)‖ ≤
                  (lL E ^ 10)⁻¹)) :=
  Iff.rfl

end Heat

end CommunicationComplexity.SubpolyRank
