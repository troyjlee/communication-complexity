import CommunicationComplexity.Bounds.SubpolyRank.Construct.Cycle
import CommunicationComplexity.Bounds.SubpolyRank.Heat.Pins

/-!
# The parts of the proof of Proposition 2.2 (§4)

Luo's §4 (lines 469–866 of the source) split into twelve statements, each pinned as a
`Prop`-valued definition with an `Iff.rfl` restatement. `Outcome.lean` proves that the cycle
parts give `CycleOutcome` (`cycleOutcome_of_parts`; it applies Lemma 4.1 (`twoSamples`) and
Proposition 3.1 (`Heat.heatEstimate`) itself), and `CommonRow.lean` proves Proposition 2.2 from all
parts (`commonRowRepr_of_parts`).

Each part assumes only what its proof in the paper uses. The parts with thresholds are stated in
the `Regime` form (for all small `c_*` and all large `r`); the structural parts hold for all data.
The four hypotheses of Proposition 3.1 are separate parts (`StructuralMaps` for the hypotheses on
`Φ_u` and the splits, `TensorBounds` for symmetry and (i), `SecondHyp`, `ThirdHyp`, and
`GridToAll` with `ExcMass` for (iv)); none of them assumes the conclusion of another.

| part | paper | size (lines, estimate) |
|---|---|---|
| `ParamBounds` | §4.1 (489–505), §4.6 (803–806), §4.7 (858–865) | 600–900 |
| `MaxDetBasis` | §4.1 (506–509) | 300–400 |
| `FitBridge` | §4.7 (861–865), with Lemma 2.1's Gram form | 400–600 |
| `DampedAlgebra` | §4.3 (584–593) | 600–900 |
| `StructuralMaps` | §4.3 (594–662), (4.5) | 2000–3000 |
| `TensorBounds` | §4.3 (600–606, 621–624) | 1000–1500 |
| `SecondHyp` | §4.6 (815–827) | 1000–1500 |
| `ThirdHyp` | §4.6 (828–835), (4.3) | 1000–1500 |
| `GridToAll` | §4.6 (807–812) | 400–700 |
| `ExcMass` | §4.6 (796–806) | 500–800 |
| `CycleValues` | §4.4–§4.5 (663–794), §4.7 (846–856) | 5000–7000 (split further) |
| `StageProcess` | §4.1–§4.2 (510–576), §4.7 (839–857) | 2500–3500 |
-/

namespace CommunicationComplexity.SubpolyRank.Construct

universe u v

open Heat
open scoped InnerProductSpace

/-! ### Parameters and the initial basis -/

/-- **Parameter estimates** (§4.1 lines 489–505, §4.6 lines 803–806, §4.7 lines 858–865). For all
`E₀` and `k₀`, in the regime: `E ≥ E₀`, `k ≥ k₀`, `ln(2 + 2r) ≤ 10⁻⁸ (ln k)²` (the size condition
of Lemma 4.1 with `d₀ ≤ r`), the union bound of §4.6, and the final bounds of §4.7 with exponent
`5`: `1 ≤ h G_m ≤ k⁵`, `0 < γ`, `2 R^E 2^{-m}/γ ≤ k⁵` (`γ ≥ k^{-1} R^{-E}` and `R^{2E} ≤ k`) and
`k L^{10} ≤ k⁵` (`k ≥ L^{10⁸}`).

Proof sketch: `J = ln r`, `E ≈ c_* √(J/ln J)`, `ln k = J/E ≈ √(J ln J)/c_*`, `ln L = 2·10⁷ E ln D`
so `ln L / ln k = 2·10⁷ E² ln D / J ≤ 2·10⁷ c_*² ln D / ln J`; with `c_* ≤ 10^{-8}` this gives
`k ≥ L^{10⁸}` for large `r` (milestone-0 report, finding 8). `T = R^m ≤ e^{(J - 2 ln k)/E} ≤ k`,
`2^m = k^{o(1)}`, `D^{10m} = k^{O(10^{-5})}`. Reuse `Reduction.lean` (`kThreshold`,
`le_log_of_kThreshold_le`, `two_le_kFloor`). Suggested file: `Construct/ParamBounds.lean`. -/
def ParamBounds : Prop :=
  ∀ (E₀ : ℕ) (k₀ : ℝ), Regime fun cs r =>
    E₀ ≤ pE cs r ∧ 1 ≤ pE cs r ∧ k₀ ≤ pk cs r ∧ 1 ≤ pk cs r ∧
    Real.log (2 + 2 * (r : ℝ)) ≤ 1e-8 * Real.log (pk cs r) ^ 2 ∧
    (gridN (pE cs r) + 1 : ℝ) * (dD (pE cs r) + 1) ^ 4 * c0 (pE cs r) ^ 4 *
        lL (pE cs r) ^ 22 * pk cs r ^ (-(1 / 1024 : ℝ)) ≤ 1 / 4 ∧
    1 ≤ pG cs r (pm cs r) ∧ 0 < ph cs r ∧ 1 ≤ ph cs r * pG cs r (pm cs r) ∧
    ph cs r * pG cs r (pm cs r) ≤ pk cs r ^ 5 ∧ 0 < pγ cs r ∧
    2 * rR (pE cs r) ^ pE cs r / 2 ^ pm cs r / pγ cs r ≤ pk cs r ^ 5 ∧
    pk cs r * lL (pE cs r) ^ 10 ≤ pk cs r ^ 5

theorem paramBounds_iff :
    ParamBounds ↔
      ∀ (E₀ : ℕ) (k₀ : ℝ), Regime fun cs r =>
        E₀ ≤ pE cs r ∧ 1 ≤ pE cs r ∧ k₀ ≤ pk cs r ∧ 1 ≤ pk cs r ∧
        Real.log (2 + 2 * (r : ℝ)) ≤ 1e-8 * Real.log (pk cs r) ^ 2 ∧
        (gridN (pE cs r) + 1 : ℝ) * (dD (pE cs r) + 1) ^ 4 * c0 (pE cs r) ^ 4 *
            lL (pE cs r) ^ 22 * pk cs r ^ (-(1 / 1024 : ℝ)) ≤ 1 / 4 ∧
        1 ≤ pG cs r (pm cs r) ∧ 0 < ph cs r ∧ 1 ≤ ph cs r * pG cs r (pm cs r) ∧
        ph cs r * pG cs r (pm cs r) ≤ pk cs r ^ 5 ∧ 0 < pγ cs r ∧
        2 * rR (pE cs r) ^ pE cs r / 2 ^ pm cs r / pγ cs r ≤ pk cs r ^ 5 ∧
        pk cs r * lL (pE cs r) ^ 10 ≤ pk cs r ^ 5 :=
  Iff.rfl

/-- **The initial basis** (§4.1, lines 506–509): for a `±1` matrix of rank `r ≥ 1`, some `r`
columns span the columns with coefficients of absolute value at most one.

Proof sketch: choose an `r × r` minor of maximal `|det|` (it is nonzero since the rank is `r`);
its `r` columns are a basis of the column space; by Cramer's rule on the `r` selected rows the
coefficients of any column are ratios of `r × r` minors to the maximal one. Mathlib:
`Matrix.rank`, `Matrix.det`, `Matrix.cramer`, `Finset.exists_max_image`. Suggested file:
`Construct/MaxDet.lean`. -/
def MaxDetBasis : Prop :=
  ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    1 ≤ (signMatrix f).rank →
    ∃ (col : Fin (signMatrix f).rank → Y) (w : Y → Fin (signMatrix f).rank → ℝ),
      (∀ y c, |w y c| ≤ 1) ∧ ∀ i y, signMatrix f i y = ∑ c, signMatrix f i (col c) * w y c

theorem maxDetBasis_iff :
    MaxDetBasis.{u, v} ↔
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        1 ≤ (signMatrix f).rank →
        ∃ (col : Fin (signMatrix f).rank → Y) (w : Y → Fin (signMatrix f).rank → ℝ),
          (∀ y c, |w y c| ≤ 1) ∧ ∀ i y, signMatrix f i y = ∑ c, signMatrix f i (col c) * w y c :=
  Iff.rfl

/-- **From a polynomial fit to the Gram form** (§4.7, lines 861–865). A fit of the targets `γ c_i`
by a polynomial of grade at most `G` (variables of grade at least one), with coefficient norm at
most `N` in the coordinates `p_ν`, evaluated at `√h (P_i - P_x)`, gives a fit of `c` of norm at
most `N/γ` for the kernel `exp(h G ⟨·,·⟩)`.

Proof sketch: with `a = hG` the feature map has coordinates `q_a(z)_ν = √(a^{|ν|}/|ν|!) p_ν(z)`,
so the coefficients `w_ν √(|ν|!/G^{|ν|})` (norm at most `‖w‖`, as `|ν| ≤ G`) fit the targets at
`q_a(P_i - P_x)`; project onto the span of the features and read off `β`. The Fock space and the
exponential kernel are in `CubeRootRank/GaussianFock.lean` (`featMap`). Suggested file:
`Construct/FitBridge.lean`. -/
def FitBridge : Prop :=
  ∀ (X : Type u) [Fintype X] (n : ℕ) (gr : Fin n → ℕ) (G : ℕ) (P : X → EuclideanSpace ℝ (Fin n))
    (h γ N : ℝ) (x : X) (c : X → ℝ) (w : EuclideanSpace ℝ (Mon gr Finset.univ G)),
    (∀ v, 1 ≤ gr v) → 1 ≤ G → 0 < h → 0 < γ → ‖w‖ ≤ N →
    (∀ i, ⟪w, evalV gr Finset.univ G (Real.sqrt h • (P i - P x))⟫_ℝ = γ * c i) →
    HasExpFit (h * G) P x c (N / γ)

theorem fitBridge_iff :
    FitBridge.{u} ↔
      ∀ (X : Type u) [Fintype X] (n : ℕ) (gr : Fin n → ℕ) (G : ℕ)
        (P : X → EuclideanSpace ℝ (Fin n)) (h γ N : ℝ) (x : X) (c : X → ℝ)
        (w : EuclideanSpace ℝ (Mon gr Finset.univ G)),
        (∀ v, 1 ≤ gr v) → 1 ≤ G → 0 < h → 0 < γ → ‖w‖ ≤ N →
        (∀ i, ⟪w, evalV gr Finset.univ G (Real.sqrt h • (P i - P x))⟫_ℝ = γ * c i) →
        HasExpFit (h * G) P x c (N / γ) :=
  Iff.rfl

/-! ### The algebra and the maps (§4.3) -/

/-- **The damped algebra** (§4.3, lines 584–593): the structure constants `dc` are those of a
`Heat.HeatAlg`: unit, commutative, associative, `V` an ideal, multiplication of norm at most four.

Proof sketch: `dc` is the multiplication of the polynomials in the base variables modulo the span
of the monomials outside `{0} ∪ monSet gr base g` (an ideal: grades and exponents only grow; the
constant monomial, which `Mon` excludes since it requires positive degree, is kept as the unit),
in the basis
`d_l p_ν`; commutativity and associativity come from the polynomial ring. Norm: inputs of
different total degree are orthogonal; for output degree `l` the symmetric multiplication of
degrees `(i, l - i)` is a contraction (a symmetric projection) and
`∑_{0<i<l} (d_i d_{l-i}/d_l)² ≤ 4(π²/6 - 1)`; the unit and the truncation add at most `2` to the
squared norm (milestone-0 report: the damped norm is at most `√3.52`). Suggested file:
`Construct/DampedAlgebra.lean`. -/
def DampedAlgebra : Prop :=
  ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base : Finset τ) (g : ℕ),
    ∃ A : HeatAlg (nB gr base g), A.c = dc gr base g

theorem dampedAlgebra_iff :
    DampedAlgebra ↔
      ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base : Finset τ) (g : ℕ),
        ∃ A : HeatAlg (nB gr base g), A.c = dc gr base g :=
  Iff.rfl

/-- **The structural hypotheses of Proposition 3.1** (§4.3, lines 594–662 and (4.5)): for any
local sets `loc` (increasing from the base) and any operators `R̄_u`, `P̄_{i,f}` with the norm and
domination relations of `LimitRel`, the maps `Φ_u = (R̄_u ⊗ I) 𝒜_u` are contractions, intertwine
slot permutations and have the module property (3.2) for the damped algebra, and every split
`a + b ≤ 2D` has the factorization (3.3) by `fU1, fV1, fU2, fV2, fLab` (`FactorFacts`).

Proof sketch: `‖𝒜_u‖ ≤ ∑_{l≥u} 4^u (16 u β_u)^l < 1` (line 632; `Δ_u` costs `u^l`, the damped basis
`16^l`, the slot products `4^u`), and `‖Δ₂^*‖ ≤ 1` by (4.5) (`Δ₂^*` is block diagonal in the
moment, and `∑_{ν₁} splitCoef² = binom(l, i)²`); the module property is the slotwise identity of
`synthEntry` with `ω = none` composed with `dc`; (3.3) is `𝒜_u = Δ₂ (𝒜_a ⊗ 𝒜_b) split` from the
multiplicativity of `splitCoef` (line 661); `V_i = ((I - P̄) ⊗ I) 𝒜_i` and the domination give
`dom` at `f_a = e_u < e_a`, `f_b = e_u + 1 < e_b`, using that `𝒜_i` takes values in base-supported
moments, the same at every local index containing the base. Suggested files:
`Construct/Structural/{Norm,Module,Factor}.lean`. -/
def StructuralMaps : Prop :=
  ∀ (E G : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base : Finset τ)
    (loc : ℕ → Finset τ) (Rb : RbT gr E G loc) (Pb : PbT gr E G loc),
    1 ≤ E → loc 0 = base → (∀ e, e < pemax E → loc e ⊆ loc (e + 1)) →
    (∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖Rb u‖ ≤ 1) →
    (∀ i f, 1 ≤ i → i ≤ 2 * dD E → f ≤ pemax E → ‖Pb i f‖ ≤ 1 ∧ ‖1 - Pb i f‖ ≤ 1) →
    (∀ i f, 1 ≤ i → i ≤ 2 * dD E → f < peu E i →
      ∀ m, ‖(1 - Pb i f) m‖ ≤ ‖Rb i (transfer m)‖) →
    (∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖phiMap base Rb u‖ ≤ 1) ∧ Intertwines E (phiMap base Rb) ∧
      (∀ A : HeatAlg (nV gr base E G), A.c = dc gr base (g0 E G) →
        ModuleProp E A (phiMap base Rb)) ∧
      ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → FactorFacts base Rb Pb a b

theorem structuralMaps_iff :
    StructuralMaps ↔
      ∀ (E G : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base : Finset τ)
        (loc : ℕ → Finset τ) (Rb : RbT gr E G loc) (Pb : PbT gr E G loc),
        1 ≤ E → loc 0 = base → (∀ e, e < pemax E → loc e ⊆ loc (e + 1)) →
        (∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖Rb u‖ ≤ 1) →
        (∀ i f, 1 ≤ i → i ≤ 2 * dD E → f ≤ pemax E → ‖Pb i f‖ ≤ 1 ∧ ‖1 - Pb i f‖ ≤ 1) →
        (∀ i f, 1 ≤ i → i ≤ 2 * dD E → f < peu E i →
          ∀ m, ‖(1 - Pb i f) m‖ ≤ ‖Rb i (transfer m)‖) →
        (∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖phiMap base Rb u‖ ≤ 1) ∧ Intertwines E (phiMap base Rb) ∧
          (∀ A : HeatAlg (nV gr base E G), A.c = dc gr base (g0 E G) →
            ModuleProp E A (phiMap base Rb)) ∧
          ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → FactorFacts base Rb Pb a b :=
  Iff.rfl

/-! ### The hypotheses (i)–(iv) on a cycle (§4.3, §4.6) -/

/-- **Symmetry, (i), and the input of Lemma 4.1** (§4.3, lines 600–606 and 621–624): the tensors
`T_s` of a cycle are symmetric and satisfy (i); `‖u_y‖ ≤ 1`; and the `u_y` (and each `T_s(y)`)
span at most `r` dimensions.

Proof sketch: `T_s = Δ_s W` is symmetric in its slots. For a qualified column the degree-`l` part
of `W` has norm at most `2R^{E-l}` (`‖wprev‖ ≤ 2a`), all of grade at most `G_{jp} ≤ g₀/2`; so
`‖T_s‖ ≤ 2R^E ∑_{l≥s} (16 s/R)^l`, which gives (i) (`16 s ≤ R^{1/10}`); `‖u_y‖² ≤ D B²/c₀² ≤ 1`.
Spans: `wprev x y` is the minimal fit of targets that are a linear image of the column `F_{·y}`
(`F_{iy} - F_{xy}`), so it is a fixed linear map of `F_{·y}` (uniqueness of `IsMinFit`); `T_s(y)`
and `u_y` are scalar multiples of fixed linear images of it, and the columns span
`rank ≤ r` dimensions. Suggested file: `Construct/TensorBounds.lean`. -/
def TensorBounds : Prop :=
  Regime fun cs r => ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (F : X → Y → ℝ) (τ : Type) [Fintype τ]
      [DecidableEq τ] (gr : τ → ℕ) (base old room : Finset τ) (C : ℕ)
      (p : X → EuclideanSpace ℝ τ) (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
      (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))),
      CycleHyps gr base cs r jp F old room C p wprev wcur →
      ∀ x, (∀ y, SymmT (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y))) ∧
        (∀ y, CondI (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y))) ∧
        (∀ y, ‖uVec (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y))‖ ≤ 1) ∧
        Module.finrank ℝ (Submodule.span ℝ
          (Set.range fun y => uVec (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y)))) ≤ r ∧
        ∀ s, Module.finrank ℝ (Submodule.span ℝ
          (Set.range fun y => cycT gr base cs r jp (wprev x y) (wcur x y) s)) ≤ r

theorem tensorBounds_iff :
    TensorBounds.{u, v} ↔
      Regime fun cs r => ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
        ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (F : X → Y → ℝ) (τ : Type)
          [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base old room : Finset τ) (C : ℕ)
          (p : X → EuclideanSpace ℝ τ)
          (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
          (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))),
          CycleHyps gr base cs r jp F old room C p wprev wcur →
          ∀ x, (∀ y, SymmT (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y))) ∧
            (∀ y, CondI (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y))) ∧
            (∀ y, ‖uVec (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y))‖ ≤ 1) ∧
            Module.finrank ℝ (Submodule.span ℝ
              (Set.range fun y =>
                uVec (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y)))) ≤ r ∧
            ∀ s, Module.finrank ℝ (Submodule.span ℝ
              (Set.range fun y => cycT gr base cs r jp (wprev x y) (wcur x y) s)) ≤ r :=
  Iff.rfl

/-- **Hypothesis (ii)** (§4.6, lines 815–827): at a qualified column whose cycle is good
(`‖wcur - wnew‖ ≤ η a`), (ii) holds, with `v` the damped restriction of `ψ = wcur/a` to the base
monomials of grade at most `g₀`.

Proof sketch: `⟨v, T_1⟩ = ⟨ψ, W⟩ = 1` by (4.3): `wcur` is a combination of the evaluations at the
stage-`j` points, where `W` takes the values `target/a` (because `t_{jp} = R t_j`). For
`‖Φ_1 v‖ ≤ 2η`: extend `𝒜_1` to the damped local monomials through grade `G` (moments not
restricted to the base; still a contraction); on a damped evaluation it gives a moment evaluation
tensor an evaluation of `V⁺` (`b_1 + g₀ ≤ G`), killed by `R̄_1` (`LimitRel`); the restriction of
`wnew/a` to `loc e_1` is a combination of such evaluations; it differs from that of `ψ` by at most
`η`, and the latter differs from `v` only in base monomials of grade above `g₀`, hence of degree at
least `g₀/G_{jp} ≥ D⁸/200`, damped below `η` (milestone-0 report F38). Suggested file:
`Construct/SecondHyp.lean`. -/
def SecondHyp : Prop :=
  Regime fun cs r => ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (F : X → Y → ℝ) (τ : Type) [Fintype τ]
      [DecidableEq τ] (gr : τ → ℕ) (base old room : Finset τ) (C : ℕ)
      (p : X → EuclideanSpace ℝ τ) (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
      (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))),
      CycleHyps gr base cs r jp F old room C p wprev wcur →
      ∀ (loc : ℕ → Finset τ) (q : X → EuclideanSpace ℝ τ), LocRel (pE cs r) base room loc →
      (∀ i v, v ∉ room → q i v = 0) →
      ∀ x (Rb : RbT gr (pE cs r) (pG cs r (jp + 1)) loc)
        (Pb : PbT gr (pE cs r) (pG cs r (jp + 1)) loc),
      LimitRel base (ph cs r) (pt cs r (jp + 1)) (p + q) x Rb Pb →
      ∀ y (wnew : EuclideanSpace ℝ (Mon gr (old ∪ room) (pG cs r (jp + 1)))),
      IsMinFit gr (old ∪ room) (pG cs r (jp + 1)) (stageZ (ph cs r) (pt cs r (jp + 1)) (p + q) x)
        (stageTgt (pγ cs r) (pt cs r (jp + 1)) (pE cs r) F x y) wnew →
      Qualified cs r ‖wcur x y‖ ‖wprev x y‖ →
      ‖transfer (wcur x y) - wnew‖ ≤ eta (pE cs r) * ‖wcur x y‖ →
      CondII (pE cs r) (phiMap base Rb) (cycT gr base cs r jp (wprev x y) (wcur x y))

theorem secondHyp_iff :
    SecondHyp.{u, v} ↔
      Regime fun cs r => ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
        ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (F : X → Y → ℝ) (τ : Type)
          [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base old room : Finset τ) (C : ℕ)
          (p : X → EuclideanSpace ℝ τ)
          (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
          (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))),
          CycleHyps gr base cs r jp F old room C p wprev wcur →
          ∀ (loc : ℕ → Finset τ) (q : X → EuclideanSpace ℝ τ), LocRel (pE cs r) base room loc →
          (∀ i v, v ∉ room → q i v = 0) →
          ∀ x (Rb : RbT gr (pE cs r) (pG cs r (jp + 1)) loc)
            (Pb : PbT gr (pE cs r) (pG cs r (jp + 1)) loc),
          LimitRel base (ph cs r) (pt cs r (jp + 1)) (p + q) x Rb Pb →
          ∀ y (wnew : EuclideanSpace ℝ (Mon gr (old ∪ room) (pG cs r (jp + 1)))),
          IsMinFit gr (old ∪ room) (pG cs r (jp + 1))
            (stageZ (ph cs r) (pt cs r (jp + 1)) (p + q) x)
            (stageTgt (pγ cs r) (pt cs r (jp + 1)) (pE cs r) F x y) wnew →
          Qualified cs r ‖wcur x y‖ ‖wprev x y‖ →
          ‖transfer (wcur x y) - wnew‖ ≤ eta (pE cs r) * ‖wcur x y‖ →
          CondII (pE cs r) (phiMap base Rb) (cycT gr base cs r jp (wprev x y) (wcur x y)) :=
  Iff.rfl

/-- **Hypothesis (iii)** (§4.6, lines 828–835, with (4.3)): at a qualified column with
`a > 2^{-m}`, (iii) holds with `θ = γ F_{xy}/(a t_j^E)` and `m_s` the moment coordinates of
`W² + 2θW` (degree-`l` coefficients divided by `β_s^l`).

Proof sketch: `|θ| ≤ γ 2^m ≤ 2^m/k ≤ L^{-10}` (`t_j ≥ 1`); `W² + 2θW` has grade at most
`2G_{jp} ≤ min(g₀, b_s)` and norm at most `B² + 2|θ|B` (weighted degree bound
`∑_l β_s^{-l} ‖W_l‖ ≤ B`); it vanishes at the base differences by (4.3) (`F_{iy}² = F_{xy}²`), so
`R̄_s` fixes it (`LimitRel`, self-adjointness); `𝒜_s^*(m ⊗ 1^{⊗s}) = Δ_s(W² + 2θW)` in the damped
basis, and `Δ_s(W²) = C_s(T)` (sum over ordered covers, no truncation below `g₀`). Suggested file:
`Construct/ThirdHyp.lean`. -/
def ThirdHyp : Prop :=
  Regime fun cs r => ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (F : X → Y → ℝ) (τ : Type) [Fintype τ]
      [DecidableEq τ] (gr : τ → ℕ) (base old room : Finset τ) (C : ℕ)
      (p : X → EuclideanSpace ℝ τ) (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
      (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))),
      CycleHyps gr base cs r jp F old room C p wprev wcur →
      ∀ (loc : ℕ → Finset τ) (q : X → EuclideanSpace ℝ τ), LocRel (pE cs r) base room loc →
      (∀ i v, v ∉ room → q i v = 0) →
      ∀ x (Rb : RbT gr (pE cs r) (pG cs r (jp + 1)) loc)
        (Pb : PbT gr (pE cs r) (pG cs r (jp + 1)) loc),
      LimitRel base (ph cs r) (pt cs r (jp + 1)) (p + q) x Rb Pb →
      ∀ y, Qualified cs r ‖wcur x y‖ ‖wprev x y‖ → ((2 : ℝ) ^ pm cs r)⁻¹ < ‖wcur x y‖ →
      ∀ A : HeatAlg (nV gr base (pE cs r) (pG cs r (jp + 1))),
        A.c = dc gr base (g0 (pE cs r) (pG cs r (jp + 1))) →
        CondIII (pE cs r) A (phiMap base Rb) (cycT gr base cs r jp (wprev x y) (wcur x y))

theorem thirdHyp_iff :
    ThirdHyp.{u, v} ↔
      Regime fun cs r => ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
        ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (F : X → Y → ℝ) (τ : Type)
          [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base old room : Finset τ) (C : ℕ)
          (p : X → EuclideanSpace ℝ τ)
          (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
          (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))),
          CycleHyps gr base cs r jp F old room C p wprev wcur →
          ∀ (loc : ℕ → Finset τ) (q : X → EuclideanSpace ℝ τ), LocRel (pE cs r) base room loc →
          (∀ i v, v ∉ room → q i v = 0) →
          ∀ x (Rb : RbT gr (pE cs r) (pG cs r (jp + 1)) loc)
            (Pb : PbT gr (pE cs r) (pG cs r (jp + 1)) loc),
          LimitRel base (ph cs r) (pt cs r (jp + 1)) (p + q) x Rb Pb →
          ∀ y, Qualified cs r ‖wcur x y‖ ‖wprev x y‖ → ((2 : ℝ) ^ pm cs r)⁻¹ < ‖wcur x y‖ →
          ∀ A : HeatAlg (nV gr base (pE cs r) (pG cs r (jp + 1))),
            A.c = dc gr base (g0 (pE cs r) (pG cs r (jp + 1))) →
            CondIII (pE cs r) A (phiMap base Rb) (cycT gr base cs r jp (wprev x y) (wcur x y)) :=
  Iff.rfl

/-- **(iv) from the grid** (§4.6, lines 807–812): if every grid value of a test of (iv) is at most
`L^{-11}`, then every value on `[0, 1]` is at most `L^{-10}`.

Proof sketch: `‖A_s‖ ≤ 2^D L^5` from (3.4) and `‖Φ_u‖ ≤ 1`; `e^{-tA_s}` is a contraction
(`A_s ⪰ 0`), so `‖Ż_s‖ ≤ 2^D L^5 B`; the test is a bilinear contraction (`‖L‖, ‖U_i‖ ≤ 1`), so it
moves by at most `2^{D+1} L^5 B² L^{-20} ≤ L^{-10} - L^{-11}` between grid points. Suggested file:
`Construct/GridToAll.lean`. -/
def GridToAll : Prop :=
  ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u), (∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖Φ u‖ ≤ 1) →
    ∀ T : ∀ s, VT n s, (∀ s, 1 ≤ s → s ≤ 2 * dD E → ‖T s‖ ≤ bB E) →
    ∀ (a b s' l' : ℕ) (F : Factor μ Φ a b), 1 ≤ a → 1 ≤ b → a + s' ≤ dD E → b + l' ≤ dD E →
      (∀ g : ℕ, g ≤ gridN E →
        ‖testT F (heatZ E Φ T (a + s') ((g : ℝ) / gridN E))
          (heatZ E Φ T (b + l') ((g : ℝ) / gridN E))‖ ≤ (lL E ^ 11)⁻¹) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖testT F (heatZ E Φ T (a + s') t) (heatZ E Φ T (b + l') t)‖ ≤ (lL E ^ 10)⁻¹

theorem gridToAll_iff :
    GridToAll ↔
      ∀ E : ℕ, 1 ≤ E → ∀ (n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
        (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u), (∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖Φ u‖ ≤ 1) →
        ∀ T : ∀ s, VT n s, (∀ s, 1 ≤ s → s ≤ 2 * dD E → ‖T s‖ ≤ bB E) →
        ∀ (a b s' l' : ℕ) (F : Factor μ Φ a b), 1 ≤ a → 1 ≤ b → a + s' ≤ dD E → b + l' ≤ dD E →
          (∀ g : ℕ, g ≤ gridN E →
            ‖testT F (heatZ E Φ T (a + s') ((g : ℝ) / gridN E))
              (heatZ E Φ T (b + l') ((g : ℝ) / gridN E))‖ ≤ (lL E ^ 11)⁻¹) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ‖testT F (heatZ E Φ T (a + s') t) (heatZ E Φ T (b + l') t)‖ ≤ (lL E ^ 10)⁻¹ :=
  Iff.rfl

/-- **The exceptional set is small** (§4.6, lines 796–806): if a law has the conclusion of
Lemma 4.1 for `u_y = (T_1, …, T_D)(y)/c₀` and the independent bound (4.7) holds at the grid times,
then the exceptional set has mass at most `1/4`.

Proof sketch: for fixed `(a, s', b, l', g)` the map
`Q(v ⊗ v') = testT F (e^{-tA}·v_{a+s'}) (e^{-tA}·v'_{b+l'})` is a linear contraction on the tensor
square (milestone-0 report F29), its independent mean is the hypothesis, so `SampleProp` bounds its
repeated mean by `k^{-1/1024}`; Markov's inequality at `c₀^{-4} L^{-22}` and a union bound over at
most `(gridN + 1)(D + 1)⁴` tests. Suggested file: `Construct/ExcMass.lean`. -/
def ExcMass : Prop :=
  ∀ E : ℕ, 1 ≤ E → ∀ k : ℝ, 0 < k →
    (gridN E + 1 : ℝ) * (dD E + 1) ^ 4 * c0 E ^ 4 * lL E ^ 22 * k ^ (-(1 / 1024 : ℝ)) ≤ 1 / 4 →
    ∀ (n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
      (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
      (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b) (Y : Type v) [Fintype Y]
      (π : FinDist Y) (T : Y → ∀ s, VT n s),
      SampleProp π (fun y => uVec E (T y)) k →
      (∀ (a s' b l' : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : a + s' ≤ dD E) (hl : b + l' ≤ dD E),
        ∀ g : ℕ, g ≤ gridN E →
          ∑ y, ∑ y', π.prob y * π.prob y' *
            ‖testT (F a b ha hb (by omega))
              ((c0 E)⁻¹ • heatZ E Φ (T y) (a + s') ((g : ℝ) / gridN E))
              ((c0 E)⁻¹ • heatZ E Φ (T y') (b + l') ((g : ℝ) / gridN E))‖ ^ 2 ≤ k⁻¹) →
      π.eventMass (heatExc E Φ F T) ≤ 1 / 4

theorem excMass_iff :
    ExcMass.{v} ↔
      ∀ E : ℕ, 1 ≤ E → ∀ k : ℝ, 0 < k →
        (gridN E + 1 : ℝ) * (dD E + 1) ^ 4 * c0 E ^ 4 * lL E ^ 22 * k ^ (-(1 / 1024 : ℝ)) ≤
          1 / 4 →
        ∀ (n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)]
          (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
          (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b) (Y : Type v)
          [Fintype Y] (π : FinDist Y) (T : Y → ∀ s, VT n s),
          SampleProp π (fun y => uVec E (T y)) k →
          (∀ (a s' b l' : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : a + s' ≤ dD E)
            (hl : b + l' ≤ dD E), ∀ g : ℕ, g ≤ gridN E →
              ∑ y, ∑ y', π.prob y * π.prob y' *
                ‖testT (F a b ha hb (by omega))
                  ((c0 E)⁻¹ • heatZ E Φ (T y) (a + s') ((g : ℝ) / gridN E))
                  ((c0 E)⁻¹ • heatZ E Φ (T y') (b + l') ((g : ℝ) / gridN E))‖ ^ 2 ≤ k⁻¹) →
          π.eventMass (heatExc E Φ F T) ≤ 1 / 4 :=
  Iff.rfl

/-! ### The appends and the stages (§4.2, §4.4, §4.5, §4.7) -/

/-- **The appended coordinates of a cycle** (§4.4–§4.5, lines 663–794, and the count of §4.7,
lines 846–856). For any cycle data, column laws `π` and tensors `T` with `‖T_s‖ ≤ B` and per-`s`
spans of dimension at most `r`: there are local sets `loc` and appended coordinates `q` on `room`
(each row's squared norm at most `karr E · α²`), and at every anchor limiting operators `R̄`, `P̄`
with `LimitRel` and the independent bound (4.7) at the grid times for the law `π x`.

This pins a process: the rounds (4.6), Brouwer's fixed point at each `ρ > 0`, and the limit
`ρ ↓ 0`, as the existence of its outcome. The names of the appended coordinates depend only on the
round, time, order, slots, column position, moment and external monomials (§4.7), so they fit into
`room` by its count hypothesis (`cK E = 6 e_max` per cycle suffices for large `r`).

Proof sketch (milestone-0 report F1–F28): covariance factors `C_{x,s}` with `r` columns
(span bound); for fixed `ρ` the rounds are continuous in the proposals `H`, and the proposals
`H ↦ e^{-tA_s}` map a product of operator-norm balls into itself: apply `BrouwerBall` (reduced to
one ball, F8); take a convergent subsequence as `ρ ↓ 0` (F11): the relations of `LimitRel` are
closed; (4.7) is the translation argument of lines 721–794 with the explicit constant of F18, in
the order of F27, giving `D^{O(1)} t_j²/(α² h) ≤ k^{-1}`. Recommended split (≤ 3000 lines each):
a finite-`ρ` fixed-point statement (defining `P_{u,e}(s) = L(L^*L + sI)^{-1}L^*` and a square root
of `I - P`, with Brouwer applied in proved code), a limit statement, and the translation
estimate. Suggested files: `Construct/Append/{Names,FixedPoint,Limit,Translate}.lean`. -/
def CycleValues : Prop :=
  Regime fun cs r => ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (F : X → Y → ℝ) (τ : Type) [Fintype τ]
      [DecidableEq τ] (gr : τ → ℕ) (base old room : Finset τ) (C : ℕ)
      (p : X → EuclideanSpace ℝ τ) (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
      (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))),
      CycleHyps gr base cs r jp F old room C p wprev wcur →
      ∀ (π : X → FinDist Y) (T : X → Y → ∀ s, VT (nV gr base (pE cs r) (pG cs r (jp + 1))) s),
      (∀ x y s, 1 ≤ s → s ≤ 2 * dD (pE cs r) → ‖T x y s‖ ≤ bB (pE cs r)) →
      (∀ x s, Module.finrank ℝ (Submodule.span ℝ (Set.range fun y => T x y s)) ≤ r) →
      ∃ (loc : ℕ → Finset τ) (q : X → EuclideanSpace ℝ τ), LocRel (pE cs r) base room loc ∧
        (∀ i v, v ∉ room → q i v = 0) ∧
        (∀ i, ‖q i‖ ^ 2 ≤ karr (pE cs r) * alpha (pk cs r) ^ 2) ∧
        ∀ x, ∃ (Rb : RbT gr (pE cs r) (pG cs r (jp + 1)) loc)
          (Pb : PbT gr (pE cs r) (pG cs r (jp + 1)) loc),
          LimitRel base (ph cs r) (pt cs r (jp + 1)) (p + q) x Rb Pb ∧
          IndepRel base (pk cs r) Rb Pb (π x) (T x)

theorem cycleValues_iff :
    CycleValues.{u, v} ↔
      Regime fun cs r => ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
        ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (F : X → Y → ℝ) (τ : Type)
          [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base old room : Finset τ) (C : ℕ)
          (p : X → EuclideanSpace ℝ τ)
          (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
          (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))),
          CycleHyps gr base cs r jp F old room C p wprev wcur →
          ∀ (π : X → FinDist Y)
            (T : X → Y → ∀ s, VT (nV gr base (pE cs r) (pG cs r (jp + 1))) s),
          (∀ x y s, 1 ≤ s → s ≤ 2 * dD (pE cs r) → ‖T x y s‖ ≤ bB (pE cs r)) →
          (∀ x s, Module.finrank ℝ (Submodule.span ℝ (Set.range fun y => T x y s)) ≤ r) →
          ∃ (loc : ℕ → Finset τ) (q : X → EuclideanSpace ℝ τ), LocRel (pE cs r) base room loc ∧
            (∀ i v, v ∉ room → q i v = 0) ∧
            (∀ i, ‖q i‖ ^ 2 ≤ karr (pE cs r) * alpha (pk cs r) ^ 2) ∧
            ∀ x, ∃ (Rb : RbT gr (pE cs r) (pG cs r (jp + 1)) loc)
              (Pb : PbT gr (pE cs r) (pG cs r (jp + 1)) loc),
              LimitRel base (ph cs r) (pt cs r (jp + 1)) (p + q) x Rb Pb ∧
              IndepRel base (pk cs r) Rb Pb (π x) (T x) :=
  Iff.rfl

/-- **The stages** (§4.1–§4.2, lines 510–576, and the accounting of §4.7, lines 839–857). In the
regime: for a `±1` matrix of rank `r`, a column law `ν`, the initial basis of `MaxDetBasis`, and
the outcome of every cycle of every stage `2 ≤ j ≤ m` (`CycleOutcome`), the final fits (4.4) exist.

This pins the stage process: stage one (no appends, `a_0 ≤ 1` from the initial basis), the cycles
of each stage `j ≥ 2` at all active anchors with the stopping rule of lines 555–561 (keep the good
columns outside the exceptional set if they carry half the restricted mass, otherwise the
failures), and (4.4) by maximizing `2^j a_j` (lines 563–576).

Proof sketch: allocate one finite variable type for the whole process (initial variables of grade
one; for every stage and cycle a room with `⌈r^{(C_j + cK E) g}⌉` names of each grade `g ≤ G_j`);
the minimal fits exist and appending only decreases them (Pythagoras: a failure multiplies the
squared minimum by at most `1 - η²`); the entry bound `R^{E-1} a_{j-1}`; with `N_*` cycles a pair
that never meets a good cycle ends with `a_j < a_{j-1}/2`; `CycleOutcome` excludes a good kept
column that is qualified above `2^{-m}`; the masses multiply to at least `e^{-k L^{10}}`; the radius
adds at most `m N_* karr α² ≤ 3`; `ln n₀ = O((1 + m D) G_m J) ≤ k⁵`. Suggested files:
`Construct/Stages/{Variables,Fits,Loop,Final}.lean`. -/
def StageProcess : Prop :=
  Regime fun cs r =>
    ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (signMatrix f).rank = r → ∀ ν : FinDist Y,
      (∃ (col : Fin r → Y) (w : Y → Fin r → ℝ), (∀ y c, |w y c| ≤ 1) ∧
        ∀ i y, signMatrix f i y = ∑ c, signMatrix f i (col c) * w y c) →
      (∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
        CycleOutcome cs r jp (fun i y => signMatrix f i y)) →
      FinalFits cs r (fun i y => signMatrix f i y) ν

theorem stageProcess_iff :
    StageProcess.{u, v} ↔
      Regime fun cs r =>
        ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
          (signMatrix f).rank = r → ∀ ν : FinDist Y,
          (∃ (col : Fin r → Y) (w : Y → Fin r → ℝ), (∀ y c, |w y c| ≤ 1) ∧
            ∀ i y, signMatrix f i y = ∑ c, signMatrix f i (col c) * w y c) →
          (∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
            CycleOutcome cs r jp (fun i y => signMatrix f i y)) →
          FinalFits cs r (fun i y => signMatrix f i y) ν :=
  Iff.rfl

end CommunicationComplexity.SubpolyRank.Construct
