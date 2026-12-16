import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Defs

/-!
# The parts of `CycleValues` (§4.4–§4.5, §4.7)

`CycleValues` (`Construct/Pins.lean`) split into ten statements, each pinned as a `Prop`-valued
definition with an `Iff.rfl` restatement. `Append/Glue.lean` proves `CycleValues` from them
(`cycleValues_of_parts`): it builds the data of the appends from `AppendNames` and `CovFactor`,
applies Brouwer's fixed-point theorem (`exists_fixedPoint_closedBall_of_normedSpace`) to the map
`Geom.Ψ` at every `ρ = 1/(k+2)`, passes to a convergent subsequence as `ρ ↓ 0`
(`tendsto_subseq_of_bounded`), and reads `LimitRel` and (4.7) off the limit.

The order of the argument follows the milestone-0 report (`sec4b-construction.md`): F8 (the
unknown is `G = HC`, here the proposals and the arrays together, in a product of Frobenius balls),
F11 (only quantities bounded uniformly in `ρ` are passed to the limit: points, `P`, `I - P`,
proposals; the residual `R̄_u` is a square root of the limit of `I - P`, and the limit `P̄` need not
be a projection), F18 and F27 ((4.7) is bounded at each fixed `ρ` with an error `O(y_{e+1})`, and
only then the limit is taken: the combining vectors of order `1/√y_e` are never passed to the
limit).

| part | paper | status |
|---|---|---|
| `AppendNames` | §4.4 (681–686), §4.7 (846–856) | proved: `appendNames` (`Names.lean`) |
| `AnaNorm` | §4.3 (631–632) | from `StructuralMaps`: `anaNorm_of_structuralMaps` (`Reduce.lean`) |
| `AppendRegime` | §4.5 (792–793) | proved: `appendRegime` (`Reduce.lean`) |
| `CovFactor` | §4.4 (665–671) | proved: `covFactor` (`Covariance.lean`) |
| `PsdSqrt` | (F11c) | proved: `psdSqrt` (`Sqrt.lean`) |
| `HeatGram` | (3.4), F6, F7 | proved: `heatGram` (`HeatGram.lean`) |
| `FixedPointCont` | §4.4 (689–690), F6 | proved: `fixedPointCont` (`Continuity.lean`) |
| `FiniteRel` | §4.3 (641–649), §4.4 (696–707), §4.6 (834) | proved: `finiteRel` (`Ridge.lean`) |
| `FiniteTranslate` | §4.5 (709–794), F14–F28 | proved: `finiteTranslate` (`Translate.lean`) |
| `TestAlgebra` | §4.5 (789–792), F26 | proved: `testAlgebra` (`TestAlgebra.lean`) |

`cycleValues_of_remaining` (`Append/Reduce.lean`) proves `CycleValues` from `AppendNames`,
`FiniteTranslate` and the shared pin `StructuralMaps` (`Construct/Pins.lean`). It is an
intermediate reduction: all three are proved (`appendNames`, `finiteTranslate`,
`Construct.structuralMaps`), and `commonRowRepr` (`Bounds/SubpolyRank/CommonRowRepr.lean`) proves
Proposition 2.2.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

universe u v

open Heat CubeRootRank
open scoped InnerProductSpace

/-! ### Names and parameters -/

/-- **The names of the appended coordinates** (§4.4, lines 681–686; the count of §4.7,
lines 846–856). In the regime, for a cycle whose base has at most `r^{C g}` variables of grade `g`
and whose room has at least `r^{(C + cK E) g}` names of each grade `1 ≤ g ≤ G_j`, there are local
sets `loc e` (`loc 0 = base`, increasing, inside `base ∪ room`) and an injective naming of the
appended entries by variables of `room`, the name of an entry of round `e + 1` new at index
`e + 1`, of grade the sum of its moment and external grades (`NameRel`).

Proof sketch (milestone-0 report F47): define `loc` and the names by recursion on the round `e`,
with the invariant that `loc e` has at most `r^{(C + 6e) g}` variables of grade `g`. Monomials of
grade exactly `g'` in variables counted by `r^{c i}` number at most `2^{g'} r^{c g'}` (sequences
of variables with grades summing to `g'`, by recursion on the first variable). An entry of grade
`g` is a moment, at most `D` external base monomials, a key and a column: at most
`(g + 1)^{D+1} 2^g r^{c g} · D² (gridN + 1) r ≤ r^{(c + 5) g}` entries, using `2^{D+2} ≤ r²` and
`D² (gridN + 1) ≤ r²` in the regime (`ln L = 10⁶ D ln D = o(ln r)`). Every entry has grade at least
one and at most `b_a + D g₀ ≤ G_j`, so the room has enough unused names of its grade: the used ones
lie in `loc (e + 1)`, at most `r^{(C + 6e + 6) g} ≤ r^{(C + cK E) g}`. Suggested files:
`Construct/Append/Names/{Count,Build}.lean`. -/
def AppendNames : Prop :=
  Regime fun cs r => ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base old room : Finset τ) (C : ℕ),
      (∀ v, 1 ≤ gr v) → base ⊆ old → Disjoint room old →
      (∀ g : ℕ, 1 ≤ g → ((base.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (C * g)) →
      (∀ g : ℕ, 1 ≤ g → g ≤ pG cs r (jp + 1) →
        (r : ℝ) ^ ((C + cK (pE cs r)) * g) ≤ (room.filter (gr · = g)).card) →
      ∃ loc : ℕ → Finset τ, LocRel (pE cs r) base room loc ∧
        ∃ nm : NIdx gr base (pE cs r) (pG cs r (jp + 1)) r loc → τ,
          NameRel gr base room (pE cs r) (pG cs r (jp + 1)) r loc nm

theorem appendNames_iff :
    AppendNames ↔
      Regime fun cs r => ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
        ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base old room : Finset τ)
          (C : ℕ),
          (∀ v, 1 ≤ gr v) → base ⊆ old → Disjoint room old →
          (∀ g : ℕ, 1 ≤ g → ((base.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (C * g)) →
          (∀ g : ℕ, 1 ≤ g → g ≤ pG cs r (jp + 1) →
            (r : ℝ) ^ ((C + cK (pE cs r)) * g) ≤ (room.filter (gr · = g)).card) →
          ∃ loc : ℕ → Finset τ, LocRel (pE cs r) base room loc ∧
            ∃ nm : NIdx gr base (pE cs r) (pG cs r (jp + 1)) r loc → τ,
              NameRel gr base room (pE cs r) (pG cs r (jp + 1)) r loc nm :=
  Iff.rfl

/-- **`𝒜_a` is a contraction** (§4.3, lines 631–632) on the moments of order `a` in any local set
containing the base. This is the norm part of `StructuralMaps`, and follows from it
(`anaNorm_of_structuralMaps`, with `R̄ = I`).

Proof sketch: `‖𝒜_a‖ ≤ ∑_{l ≥ a} 4^a (16 a β_a)^l < 1` (line 632): splitting a degree-`l` moment
into `a` parts costs `a^l`, the damped basis `16^l`, the slotwise products `4^a`. -/
def AnaNorm : Prop :=
  ∀ (E G : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base S : Finset τ) (a : ℕ),
    1 ≤ E → base ⊆ S → 1 ≤ a → a ≤ 2 * dD E →
      ‖anaM gr base (g0 E G) S (pbu E G a) (mw a) a‖ ≤ 1

theorem anaNorm_iff :
    AnaNorm ↔
      ∀ (E G : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base S : Finset τ)
        (a : ℕ), 1 ≤ E → base ⊆ S → 1 ≤ a → a ≤ 2 * dD E →
          ‖anaM gr base (g0 E G) S (pbu E G a) (mw a) a‖ ≤ 1 :=
  Iff.rfl

/-- **The parameters of (4.7)** (§4.5, lines 792–793): in the regime, `E ≥ 1`, and at every stage
`2 ≤ j ≤ m`: `h, t_j, k > 0` and `(10⁶ D² t_j/(α √h))² ≤ 1/k`.

Proof (`appendRegime`, `Append/Reduce.lean`): `√h = k T` and `t_j = T/R^j` give
`t_j/(α √h) = 1/(R^j α k)`, and `α² k = k^{3/4} ≥ 1` (`k ≥ 1` as `ln r ≥ 0`), so the bound reduces
to `10¹² D⁴ ≤ R^{2j}`, true as `R = D^{10⁶}` and `D ≥ 20`; `E ≥ 1` once `ln r ≥ 4/c_*⁴ + 3`. -/
def AppendRegime : Prop :=
  Regime fun cs r => 1 ≤ pE cs r ∧ ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
    0 < ph cs r ∧ 0 < pt cs r (jp + 1) ∧ 0 < pk cs r ∧
    (10 ^ 6 * (dD (pE cs r) : ℝ) ^ 2 *
      (pt cs r (jp + 1) / (alpha (pk cs r) * Real.sqrt (ph cs r)))) ^ 2 ≤ (pk cs r)⁻¹

theorem appendRegime_iff :
    AppendRegime ↔
      Regime fun cs r => 1 ≤ pE cs r ∧ ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
        0 < ph cs r ∧ 0 < pt cs r (jp + 1) ∧ 0 < pk cs r ∧
        (10 ^ 6 * (dD (pE cs r) : ℝ) ^ 2 *
          (pt cs r (jp + 1) / (alpha (pk cs r) * Real.sqrt (ph cs r)))) ^ 2 ≤ (pk cs r)⁻¹ :=
  Iff.rfl

/-! ### Linear algebra -/

/-- **Covariance factors** (§4.4, lines 665–671): for a finite law and vectors spanning at most
`r` dimensions there is an array `C` with `r` columns and `C C^* = 𝔼_y[v_y v_y^*]`, in the form
used: for every linear map `Λ` into an inner product space,
`∑_q ‖Λ C e_q‖² = 𝔼_y ‖Λ v_y‖²`.

Proof sketch: `M = ∑_y π_y v_y v_y^*` is positive with range in `S = span (v_y)`; take an
orthonormal basis `b_1, …, b_d` of `S` (`d ≤ r`) and the positive square root `√M` (`PsdSqrt`), and
`C e_q = √M b_q` (zero for `q ≥ d`). As `√M` vanishes on `S^⊥`, `C C^* = √M Π_S √M = M`. Then
`∑_q ‖Λ C e_q‖² = ∑_{a,b} M_{ab} ⟨Λ e_a, Λ e_b⟩ = ∑_y π_y ‖Λ v_y‖²`. Suggested file:
`Construct/Append/Covariance.lean`. -/
def CovFactor : Prop :=
  ∀ (Y : Type v) [Fintype Y] (π : FinDist Y) (ι : Type) [Fintype ι] [DecidableEq ι]
    (vec : Y → EuclideanSpace ℝ ι) (r : ℕ),
    Module.finrank ℝ (Submodule.span ℝ (Set.range vec)) ≤ r →
    ∃ c : EuclideanSpace ℝ (ι × Fin r),
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
        (Λ : EuclideanSpace ℝ ι →L[ℝ] K),
        ∑ q, ‖Λ (col c q)‖ ^ 2 = ∑ y, π.prob y * ‖Λ (vec y)‖ ^ 2

theorem covFactor_iff :
    CovFactor.{v} ↔
      ∀ (Y : Type v) [Fintype Y] (π : FinDist Y) (ι : Type) [Fintype ι] [DecidableEq ι]
        (vec : Y → EuclideanSpace ℝ ι) (r : ℕ),
        Module.finrank ℝ (Submodule.span ℝ (Set.range vec)) ≤ r →
        ∃ c : EuclideanSpace ℝ (ι × Fin r),
          ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
            (Λ : EuclideanSpace ℝ ι →L[ℝ] K),
            ∑ q, ‖Λ (col c q)‖ ^ 2 = ∑ y, π.prob y * ‖Λ (vec y)‖ ^ 2 :=
  Iff.rfl

/-- **Positive square roots** (milestone-0 report F11c): a symmetric positive operator on `ℝ^ι`
is the square of a symmetric positive operator.

Proof sketch: spectral theorem (`LinearMap.IsSymmetric.eigenvectorBasis`); the eigenvalues are
nonnegative; `R = ∑_i √λ_i ⟨b_i, ·⟩ b_i`. Suggested file: `Construct/Append/Sqrt.lean`. -/
def PsdSqrt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
    (∀ v w, ⟪Q v, w⟫_ℝ = ⟪v, Q w⟫_ℝ) → (∀ v, 0 ≤ ⟪Q v, v⟫_ℝ) →
    ∃ R : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
      (∀ v w, ⟪R v, w⟫_ℝ = ⟪v, R w⟫_ℝ) ∧ (∀ v, 0 ≤ ⟪R v, v⟫_ℝ) ∧ R ∘L R = Q

theorem psdSqrt_iff :
    PsdSqrt ↔
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
        (∀ v w, ⟪Q v, w⟫_ℝ = ⟪v, Q w⟫_ℝ) → (∀ v, 0 ≤ ⟪Q v, v⟫_ℝ) →
        ∃ R : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
          (∀ v w, ⟪R v, w⟫_ℝ = ⟪v, R w⟫_ℝ) ∧ (∀ v, 0 ≤ ⟪R v, v⟫_ℝ) ∧ R ∘L R = Q :=
  Iff.rfl

/-- **The heat generator from Gram operators** ((3.4); milestone-0 report F6, F7): (a) `A_s`
depends on `Φ` only through `Φ_u^* Φ_u` (`heatOp = heatOpG`); (b) `heatOpG` is continuous in the
Gram operators; (c) `e^{-tA}` is a contraction for symmetric positive `A` and `t ≥ 0`.

Proof sketch: (a) compare matrix entries: `⟨A_s e_{κ'}, e_κ⟩ = ∑_I λ_{|I|} ⟨Φ_{|I|,I} e_{κ'},
Φ_{|I|,I} e_κ⟩` (`inner_heatOp`) and `⟨Φ_{|I|,I} x, Φ_{|I|,I} y⟩ = ∑_ρ ⟨Φ x_ρ, Φ y_ρ⟩`
(`phiOn_apply_eq`); (b) the entries are finite sums of continuous functions and `matCLM` is
linear on a finite-dimensional space; (c) `t ↦ ‖e^{-tA} v‖²` has derivative
`-2⟨A e^{-tA} v, e^{-tA} v⟩ ≤ 0` (`hasDerivAt_exp_smul_const`), so it is antitone. Suggested file:
`Construct/Append/HeatGram.lean`. -/
def HeatGram : Prop :=
  (∀ (E n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
      (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (s : ℕ),
      heatOp E Φ s = heatOpG E (fun u => ContinuousLinearMap.adjoint (Φ u) ∘L Φ u) s) ∧
    (∀ E n s : ℕ, Continuous fun Γ : (∀ u, VT n u →L[ℝ] VT n u) => heatOpG E Γ s) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
      (∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) → (∀ v, 0 ≤ ⟪A v, v⟫_ℝ) →
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (-(t • A))‖ ≤ 1

theorem heatGram_iff :
    HeatGram ↔
      (∀ (E n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
          (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (s : ℕ),
          heatOp E Φ s = heatOpG E (fun u => ContinuousLinearMap.adjoint (Φ u) ∘L Φ u) s) ∧
        (∀ E n s : ℕ, Continuous fun Γ : (∀ u, VT n u →L[ℝ] VT n u) => heatOpG E Γ s) ∧
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
          (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
          (∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) → (∀ v, 0 ≤ ⟪A v, v⟫_ℝ) →
          ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (-(t • A))‖ ≤ 1 :=
  Iff.rfl

/-- **The bilinear test against covariance factors** (§4.5, lines 789–792; milestone-0 report
F26), and the residual of `L_{a,b}`: (a) a map composed after `L_{a,b}` acts on the first factor
of the test; (b) if `c₁`, `c₂` are covariance factors of `v₁`, `v₂` under a law `π`, the test
summed over the columns of `c₁ ⊗ c₂` is the mean over two independent columns.

Proof sketch: (a) linearity of `F` in the sum defining `testRaw`; (b) `testRaw` is bilinear in
`(Zs, Zl)`: apply the covariance identity to `Zs ↦ testRaw … Zs (col c₂ q₂)` for each `q₂`, then to
`Zl ↦ testRaw … (v₁ y) Zl` for each `y`. Suggested file: `Construct/Append/TestAlgebra.lean`. -/
def TestAlgebra : Prop :=
  (∀ (n a b s' l' : ℕ) (ι₁ ι₂ ν ν' : Type) [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
      [DecidableEq ι₂] [Fintype ν] [Fintype ν'] (U₁ : VT n a →L[ℝ] EuclideanSpace ℝ ι₁)
      (U₂ : VT n b →L[ℝ] EuclideanSpace ℝ ι₂)
      (Lab : EuclideanSpace ℝ (ι₁ × ι₂) →L[ℝ] EuclideanSpace ℝ ν)
      (F : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℝ ν') (Zs : VT n (a + s'))
      (Zl : VT n (b + l')),
      testRaw U₁ U₂ (F ∘L Lab) Zs Zl = colMap F (testRaw U₁ U₂ Lab Zs Zl)) ∧
    ∀ (Y : Type v) [Fintype Y] (π : FinDist Y) (n a b s' l' r₁ r₂ : ℕ) (ι₁ ι₂ ν : Type)
      [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ν]
      (U₁ : VT n a →L[ℝ] EuclideanSpace ℝ ι₁) (U₂ : VT n b →L[ℝ] EuclideanSpace ℝ ι₂)
      (Lab : EuclideanSpace ℝ (ι₁ × ι₂) →L[ℝ] EuclideanSpace ℝ ν)
      (v₁ : Y → VT n (a + s')) (v₂ : Y → VT n (b + l'))
      (c₁ : EuclideanSpace ℝ ((Fin (a + s') → Fin n) × Fin r₁))
      (c₂ : EuclideanSpace ℝ ((Fin (b + l') → Fin n) × Fin r₂)),
      (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
        (Λ : VT n (a + s') →L[ℝ] K), ∑ q, ‖Λ (col c₁ q)‖ ^ 2 = ∑ y, π.prob y * ‖Λ (v₁ y)‖ ^ 2) →
      (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
        (Λ : VT n (b + l') →L[ℝ] K), ∑ q, ‖Λ (col c₂ q)‖ ^ 2 = ∑ y, π.prob y * ‖Λ (v₂ y)‖ ^ 2) →
      ∑ q₁, ∑ q₂, ‖testRaw U₁ U₂ Lab (col c₁ q₁) (col c₂ q₂)‖ ^ 2 =
        ∑ y, ∑ y', π.prob y * π.prob y' * ‖testRaw U₁ U₂ Lab (v₁ y) (v₂ y')‖ ^ 2

theorem testAlgebra_iff :
    TestAlgebra.{v} ↔
      (∀ (n a b s' l' : ℕ) (ι₁ ι₂ ν ν' : Type) [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
          [DecidableEq ι₂] [Fintype ν] [Fintype ν'] (U₁ : VT n a →L[ℝ] EuclideanSpace ℝ ι₁)
          (U₂ : VT n b →L[ℝ] EuclideanSpace ℝ ι₂)
          (Lab : EuclideanSpace ℝ (ι₁ × ι₂) →L[ℝ] EuclideanSpace ℝ ν)
          (F : EuclideanSpace ℝ ν →L[ℝ] EuclideanSpace ℝ ν') (Zs : VT n (a + s'))
          (Zl : VT n (b + l')),
          testRaw U₁ U₂ (F ∘L Lab) Zs Zl = colMap F (testRaw U₁ U₂ Lab Zs Zl)) ∧
        ∀ (Y : Type v) [Fintype Y] (π : FinDist Y) (n a b s' l' r₁ r₂ : ℕ) (ι₁ ι₂ ν : Type)
          [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ν]
          (U₁ : VT n a →L[ℝ] EuclideanSpace ℝ ι₁) (U₂ : VT n b →L[ℝ] EuclideanSpace ℝ ι₂)
          (Lab : EuclideanSpace ℝ (ι₁ × ι₂) →L[ℝ] EuclideanSpace ℝ ν)
          (v₁ : Y → VT n (a + s')) (v₂ : Y → VT n (b + l'))
          (c₁ : EuclideanSpace ℝ ((Fin (a + s') → Fin n) × Fin r₁))
          (c₂ : EuclideanSpace ℝ ((Fin (b + l') → Fin n) × Fin r₂)),
          (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
            (Λ : VT n (a + s') →L[ℝ] K),
            ∑ q, ‖Λ (col c₁ q)‖ ^ 2 = ∑ y, π.prob y * ‖Λ (v₁ y)‖ ^ 2) →
          (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
            (Λ : VT n (b + l') →L[ℝ] K),
            ∑ q, ‖Λ (col c₂ q)‖ ^ 2 = ∑ y, π.prob y * ‖Λ (v₂ y)‖ ^ 2) →
          ∑ q₁, ∑ q₂, ‖testRaw U₁ U₂ Lab (col c₁ q₁) (col c₂ q₂)‖ ^ 2 =
            ∑ y, ∑ y', π.prob y * π.prob y' * ‖testRaw U₁ U₂ Lab (v₁ y) (v₂ y')‖ ^ 2 :=
  Iff.rfl

/-! ### The fixed point at `ρ > 0` -/

/-- **Continuity of the map of the fixed point** (§4.4, lines 689–690; milestone-0 report F6):
for `ρ > 0`, `Geom.Ψ` is continuous.

Proof sketch: the points are affine in the arrays; the moment evaluations are polynomial in the
points (`pmon`); `L ↦ L (L^*L + y)^{-1} L^*` is continuous for `y > 0` (`L^*L + y` is a unit, and
`Ring.inverse` is continuous at units, `NormedRing.inverse_continuousAt`); `𝒜^*(Q ⊗ I)𝒜`,
`heatOpG` (`HeatGram` (b), or directly), `exp`, `colMap`, `onFirst` are continuous. Suggested
file: `Construct/Append/Continuity.lean`. -/
def FixedPointCont : Prop :=
  ∀ (X : Type u) [Fintype X] (τ : Type) [Fintype τ] [DecidableEq τ] (𝔤 : Geom X τ)
    (cv : 𝔤.GSp) (ρ : ℝ), 0 < ρ → Continuous (𝔤.Ψ cv ρ)

theorem fixedPointCont_iff :
    FixedPointCont.{u} ↔
      ∀ (X : Type u) [Fintype X] (τ : Type) [Fintype τ] [DecidableEq τ] (𝔤 : Geom X τ)
        (cv : 𝔤.GSp) (ρ : ℝ), 0 < ρ → Continuous (𝔤.Ψ cv ρ) :=
  Iff.rfl

/-- **The ridge relations at fixed `ρ`** (§4.3, lines 641–649; §4.4, lines 696–707; §4.6,
line 834; milestone-0 report F10, F12, F41). For `0 < ρ < 1`, any unknowns `u` and anchor `x`:
`P_{i,f}(y_f)` and `I - P_{i,f}(y_f)` are contractions; `Q_i = I - P_{i,e_i}(s_{e_i})` is
symmetric with `‖Q m‖² ≤ ⟨Q m, m⟩ ≤ ‖m‖²`; the domination `‖(I - P_{i,f}(y_f)) m‖² ≤ ⟨Q_i m, m⟩`
for `f < e_i`; `⟨Q_i L e_j, L e_j⟩ ≤ s_{e_i}` for the evaluations of `L = L_{i,e_i}`; and
`Q_i m = m` for a base-supported moment `m` orthogonal to the evaluations at the base points.

Proof sketch: write `c = (L^*L + s)^{-1} L^* z`, so `P z = L c`. Then
`⟨(I - P) z, z⟩ = ‖z - L c‖² + s ‖c‖² = min_v (‖z - L v‖² + s ‖v‖²)` (expand around `c`); this gives
`0 ≤ ⟨(I-P)z, z⟩ ≤ ‖z‖²`, `‖(I - P) z‖² = ‖z - L c‖² ≤ ⟨(I-P)z, z⟩`, `‖P z‖ ≤ ‖z‖`, and
`⟨(I-P) L v, L v⟩ ≤ s ‖v‖²` (take `v`). Domination: `L_{i,f}` is `L_{i,e_i}` restricted to the rows of
`loc f ⊆ loc e_i`, and `y_f ≤ s_{e_i}` (`f < e_i`, `ρ < 1`), so the minimum can only grow. A
base-supported `m` pairs with the evaluations only through base coordinates, where the appended
points agree with `p` (`NameRel`, `Disjoint base room`); so `L^* m = 0` and `P m = 0`. Suggested
file: `Construct/Append/Ridge.lean`. -/
def FiniteRel : Prop :=
  ∀ (X : Type u) [Fintype X] (τ : Type) [Fintype τ] [DecidableEq τ] (𝔤 : Geom X τ)
    (room : Finset τ), 𝔤.Hyp room → ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ (u : 𝔤.USp) (x : X),
    (∀ i f, 1 ≤ i → i ≤ 2 * dD 𝔤.E → f ≤ pemax 𝔤.E →
      ‖𝔤.Pr ρ u x i f‖ ≤ 1 ∧ ‖1 - 𝔤.Pr ρ u x i f‖ ≤ 1) ∧
    (∀ i, 1 ≤ i → i ≤ 2 * dD 𝔤.E →
      (∀ m m', ⟪𝔤.Qr ρ u x i m, m'⟫_ℝ = ⟪m, 𝔤.Qr ρ u x i m'⟫_ℝ) ∧
      ∀ m, ‖𝔤.Qr ρ u x i m‖ ^ 2 ≤ ⟪𝔤.Qr ρ u x i m, m⟫_ℝ ∧ ⟪𝔤.Qr ρ u x i m, m⟫_ℝ ≤ ‖m‖ ^ 2) ∧
    (∀ i f, 1 ≤ i → i ≤ 2 * dD 𝔤.E → f < peu 𝔤.E i →
      ∀ m, ‖(1 - 𝔤.Pr ρ u x i f) m‖ ^ 2 ≤ ⟪𝔤.Qr ρ u x i (transfer m), transfer m⟫_ℝ) ∧
    (∀ i, 1 ≤ i → i ≤ 2 * dD 𝔤.E → ∀ j,
      ⟪𝔤.Qr ρ u x i (momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
          (stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x j)),
        momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
          (stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x j)⟫_ℝ ≤ sρ 𝔤.E ρ (peu 𝔤.E i)) ∧
    (∀ i, 1 ≤ i → i ≤ 2 * dD 𝔤.E → ∀ m : EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i),
      (∀ ν : muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i, (∃ v, v ∉ 𝔤.base ∧ ν.1 v ≠ 0) → m ν = 0) →
      (∀ j, ⟪m, momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
        (stageZ 𝔤.h 𝔤.tj 𝔤.p x j)⟫_ℝ = 0) →
      𝔤.Qr ρ u x i m = m)

theorem finiteRel_iff :
    FiniteRel.{u} ↔
      ∀ (X : Type u) [Fintype X] (τ : Type) [Fintype τ] [DecidableEq τ] (𝔤 : Geom X τ)
        (room : Finset τ), 𝔤.Hyp room → ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ (u : 𝔤.USp) (x : X),
        (∀ i f, 1 ≤ i → i ≤ 2 * dD 𝔤.E → f ≤ pemax 𝔤.E →
          ‖𝔤.Pr ρ u x i f‖ ≤ 1 ∧ ‖1 - 𝔤.Pr ρ u x i f‖ ≤ 1) ∧
        (∀ i, 1 ≤ i → i ≤ 2 * dD 𝔤.E →
          (∀ m m', ⟪𝔤.Qr ρ u x i m, m'⟫_ℝ = ⟪m, 𝔤.Qr ρ u x i m'⟫_ℝ) ∧
          ∀ m, ‖𝔤.Qr ρ u x i m‖ ^ 2 ≤ ⟪𝔤.Qr ρ u x i m, m⟫_ℝ ∧
            ⟪𝔤.Qr ρ u x i m, m⟫_ℝ ≤ ‖m‖ ^ 2) ∧
        (∀ i f, 1 ≤ i → i ≤ 2 * dD 𝔤.E → f < peu 𝔤.E i →
          ∀ m, ‖(1 - 𝔤.Pr ρ u x i f) m‖ ^ 2 ≤ ⟪𝔤.Qr ρ u x i (transfer m), transfer m⟫_ℝ) ∧
        (∀ i, 1 ≤ i → i ≤ 2 * dD 𝔤.E → ∀ j,
          ⟪𝔤.Qr ρ u x i (momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
              (stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x j)),
            momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
              (stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x j)⟫_ℝ ≤ sρ 𝔤.E ρ (peu 𝔤.E i)) ∧
        (∀ i, 1 ≤ i → i ≤ 2 * dD 𝔤.E → ∀ m : EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i),
          (∀ ν : muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i, (∃ v, v ∉ 𝔤.base ∧ ν.1 v ≠ 0) → m ν = 0) →
          (∀ j, ⟪m, momEvalV 𝔤.gr (𝔤.loc (peu 𝔤.E i)) (pbu 𝔤.E 𝔤.G i) (mw i)
            (stageZ 𝔤.h 𝔤.tj 𝔤.p x j)⟫_ℝ = 0) →
          𝔤.Qr ρ u x i m = m) :=
  Iff.rfl

/-- **The translation estimate at fixed `ρ`** (§4.5, lines 709–794, (4.8), (4.9); milestone-0
report F14–F28, in the order of F27). For `0 < ρ < 1` and unknowns whose arrays are those of
`Ψ` ((4.6)) and whose proposals lie in the unit balls: at every anchor `x` and keys
`κ₁ = (a, s', g)`, `κ₂ = (b, l', g)`, with `e = e_{a+b}`, the test of the split `a + b` on the
proposals, after the residual `(I - P_{a+b,e}(s_e))^{1/2}`, has squared Frobenius norm at most
`(10⁶ D² t_j/(α√h) + n y_{e+1})²` (`n = |X|`).

Proof sketch (`Y_i = P_{a,e}(y_e) 𝒜_a G_{i,κ₁} = L_i c_i` with `‖c_i‖ ≤ 1/(2√y_e)`;
`Y' = L'_x c'` at index `e + 1` with `‖c'‖ ≤ 1/(2√y_{e+1})`; `R = Q^{1/2}`, `‖R L_u‖ ≤ √s_e = y_e`):
1. `Δ₂(Y ⊗ ev_b(z')) = S_{w} Y - J Y` for the old part `w` of `z'`, where
   `⟨m, S_w Y⟩ = Λ_Y[P_m(w + ·) - P_m(w)]`, `J` rescales moments of order `a` to order `u`, and
   `p_ν(z + w) = ∑ splitCoef(ν; ν₁, ν₂) p_{ν₁}(z) p_{ν₂}(w)`;
2. `S_w ev_a(z) = ev_u(z + w) - ev_u(w)`, `J ev_a(z) = ev_u(z)`; with `z_{i'i} + z_{ix} = z_{i'x}` the
   term `R(S_{w_i} Y_i - J Y_x)` has norm at most `3 √n √s_e/(2√y_e)`;
3. `Y_i - Y_x = (t_j/(α√h)) W_i` with `W_i` the new coordinates of row `i` (`NameRel`), and
   `S_{w_i} W_i = K ev_b(z^{(e+1)}_{ix})` for a fixed map `K` with `‖K‖ ≤ β_b^{-1} ≤ 10⁶ D²`: an entry
   `e_v + μ` (one new variable `v = nm(ν₁, ·)`, old monomial `μ`, grade `≤ b_u + D g₀ ≤ b_b`) reads
   only `m[ν₁ + μ]`, with weight `β_u^{|ν|} β_a^{-|ν₁|} β_b^{-|μ|-1} splitCoef/√(|μ|+1)`, and
   `∑_{ν₁} weight² ≤ β_b^{-2} ((a² + b²)/u²)^{2|ν|} ≤ β_b^{-2}` (Vandermonde);
4. sum over `i` with `c'`: the first part is at most `(3n/4) y_e/√(y_e y_{e+1}) ≤ n y_{e+1}`
   (`y_e = y_{e+1}⁴`), the second at most `10⁶ D² (t_j/(α√h)) ‖Y'‖`, `‖Y'‖ ≤ 1`.
Suggested split: `Construct/Append/Translate/{Poly,Shift,Reindex,Assemble}.lean`. -/
def FiniteTranslate : Prop :=
  ∀ (X : Type u) [Fintype X] (τ : Type) [Fintype τ] [DecidableEq τ] (𝔤 : Geom X τ)
    (room : Finset τ) (cv : 𝔤.GSp), 𝔤.Hyp room → ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∀ u : 𝔤.USp, (∀ x κ, ‖u.1 x κ‖ ≤ 1) → u.2 = (𝔤.Ψ cv ρ u).2 →
    ∀ (x : X) (κ₁ κ₂ : AKey 𝔤.E), κ₁.kg = κ₂.kg →
      ∑ p₁ : Fin 𝔤.r, ∑ p₂ : Fin 𝔤.r,
        qform (𝔤.Qr ρ u x (κ₁.ka + κ₂.ka))
          (testRaw (fU1 𝔤.base (𝔤.Pr ρ u x) κ₁.ka κ₂.ka) (fU2 𝔤.base (𝔤.Pr ρ u x) κ₁.ka κ₂.ka)
            (d2L 𝔤.base κ₁.ka κ₂.ka) (col (u.1 x κ₁) p₁) (col (u.1 x κ₂) p₂)) ≤
        (10 ^ 6 * (dD 𝔤.E : ℝ) ^ 2 * (𝔤.tj / (𝔤.α * Real.sqrt 𝔤.h)) +
          Fintype.card X * yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1)) ^ 2

theorem finiteTranslate_iff :
    FiniteTranslate.{u} ↔
      ∀ (X : Type u) [Fintype X] (τ : Type) [Fintype τ] [DecidableEq τ] (𝔤 : Geom X τ)
        (room : Finset τ) (cv : 𝔤.GSp), 𝔤.Hyp room → ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        ∀ u : 𝔤.USp, (∀ x κ, ‖u.1 x κ‖ ≤ 1) → u.2 = (𝔤.Ψ cv ρ u).2 →
        ∀ (x : X) (κ₁ κ₂ : AKey 𝔤.E), κ₁.kg = κ₂.kg →
          ∑ p₁ : Fin 𝔤.r, ∑ p₂ : Fin 𝔤.r,
            qform (𝔤.Qr ρ u x (κ₁.ka + κ₂.ka))
              (testRaw (fU1 𝔤.base (𝔤.Pr ρ u x) κ₁.ka κ₂.ka)
                (fU2 𝔤.base (𝔤.Pr ρ u x) κ₁.ka κ₂.ka)
                (d2L 𝔤.base κ₁.ka κ₂.ka) (col (u.1 x κ₁) p₁) (col (u.1 x κ₂) p₂)) ≤
            (10 ^ 6 * (dD 𝔤.E : ℝ) ^ 2 * (𝔤.tj / (𝔤.α * Real.sqrt 𝔤.h)) +
              Fintype.card X * yρ 𝔤.E ρ (peu 𝔤.E (κ₁.ka + κ₂.ka) + 1)) ^ 2 :=
  Iff.rfl

end CommunicationComplexity.SubpolyRank.Construct.Append
