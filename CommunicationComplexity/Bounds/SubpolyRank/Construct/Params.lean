import CommunicationComplexity.Bounds.SubpolyRank.Heat.Reduction

/-!
# The parameters of §4 and the regime of large rank

The parameters of Luo's §4 ("Scaling and projection", lines 489–505 of the source, display
(4.1)), as functions of `c_*` (`cs`) and the rank `r`, and the constants of §4.3–§4.7 that depend
only on `E`. The scales `D, R, L, B, η` of (3.1) are those of `Heat` (`dD`, `rR`, `lL`, `bB`,
`eta`) at `E = pE cs r`.

* `pE cs r = ⌊c_* √(J / ln J)⌋`, `pk cs r = kParam cs r = exp(J / E)` with `J = ln r`;
* `pm = ⌊(J - 2 ln k)/(E ln R)⌋`, `pT = R^m`, `pt j = T / R^j`, `ph = k²T²`, `pγ = k T^E / r`,
  `pG j = D^{10 j} ⌈J²⌉` (4.1);
* `g0 E G = ⌊G / (100 D²)⌋`, `pbu E G u = ⌊G/2⌋ - 2 D u g₀`, `damp l = 8^{-l}/(1 + l)` and
  `mw u = 1/(10⁶ u²)` (§4.3, line 582);
* `pemax E = 4D + 2` rounds and `peu E u = 2(2D - u) + 2` (§4.3, lines 627 and 641);
* `c0 E = 1 + √D B` (line 622), `gridN E = ⌈L^{20}⌉` (the grid `g / gridN`, `0 ≤ g ≤ gridN`, has
  mesh at most `L^{-20}` and at most `2 + L^{20}` points, line 664), `alpha k = k^{-1/8}`
  (line 664), `nStar E = ⌈100 D ln R / η²⌉` (line 536).

`pbu` and `peu` use natural-number subtraction; they are used only for `1 ≤ u ≤ 2D`, where
`2D - u` is exact and `⌊G/2⌋ ≥ 2Dug₀` (as `4D² g₀ ≤ G/25`). `mw 0` is never used.

`Regime P` says that `P cs r` holds for every small enough `c_* > 0` and every large enough `r`
(depending on `c_*`). Every threshold of §4 is stated in this form; nothing is evaluated
numerically (milestone-0 report, finding 8: `k ≥ L^{10⁸}` forces `c_* ≤ 10^{-7.5}`).
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open Heat

/-! ### The regime -/

/-- `P cs r` holds for all `0 < c_* ≤ c₀` and all `r ≥ r₀(c_*)`. -/
def Regime (P : ℝ → ℕ → Prop) : Prop :=
  ∃ cs₀ : ℝ, 0 < cs₀ ∧ ∀ cs : ℝ, 0 < cs → cs ≤ cs₀ → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → P cs r

theorem regime_iff (P : ℝ → ℕ → Prop) :
    Regime P ↔
      ∃ cs₀ : ℝ, 0 < cs₀ ∧ ∀ cs : ℝ, 0 < cs → cs ≤ cs₀ → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → P cs r :=
  Iff.rfl

theorem Regime.and {P Q : ℝ → ℕ → Prop} (hP : Regime P) (hQ : Regime Q) :
    Regime fun cs r => P cs r ∧ Q cs r := by
  obtain ⟨a, ha, hPa⟩ := hP
  obtain ⟨b, hb, hQb⟩ := hQ
  refine ⟨min a b, lt_min ha hb, fun cs hcs hle => ?_⟩
  obtain ⟨r₁, h₁⟩ := hPa cs hcs (hle.trans (min_le_left _ _))
  obtain ⟨r₂, h₂⟩ := hQb cs hcs (hle.trans (min_le_right _ _))
  exact ⟨max r₁ r₂, fun r hr =>
    ⟨h₁ r ((le_max_left _ _).trans hr), h₂ r ((le_max_right _ _).trans hr)⟩⟩

theorem Regime.mono {P Q : ℝ → ℕ → Prop} (hP : Regime P) (h : ∀ cs r, P cs r → Q cs r) :
    Regime Q := by
  obtain ⟨a, ha, hPa⟩ := hP
  exact ⟨a, ha, fun cs hcs hle => (hPa cs hcs hle).imp fun r₀ h' r hr => h cs r (h' r hr)⟩

/-- A regime holds at some `c_* > 0` for all large `r`. -/
theorem Regime.exists {P : ℝ → ℕ → Prop} (hP : Regime P) :
    ∃ cs : ℝ, 0 < cs ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → P cs r := by
  obtain ⟨a, ha, hPa⟩ := hP
  exact ⟨a, ha, hPa a ha le_rfl⟩

/-! ### The parameters (4.1) -/

/-- `E = ⌊c_* √(J / ln J)⌋` with `J = ln r`, as in `kParam`. -/
noncomputable def pE (cs : ℝ) (r : ℕ) : ℕ :=
  ⌊cs * Real.sqrt (Real.log r / Real.log (Real.log r))⌋₊

/-- `k = exp(J / E)`. -/
noncomputable def pk (cs : ℝ) (r : ℕ) : ℝ := kParam cs r

theorem pk_eq (cs : ℝ) (r : ℕ) : pk cs r = Real.exp (Real.log r / pE cs r) := rfl

/-- `m = ⌊(J - 2 ln k)/(E ln R)⌋`. -/
noncomputable def pm (cs : ℝ) (r : ℕ) : ℕ :=
  ⌊(Real.log r - 2 * Real.log (pk cs r)) / (pE cs r * Real.log (rR (pE cs r)))⌋₊

/-- `T = R^m`. -/
noncomputable def pT (cs : ℝ) (r : ℕ) : ℝ := rR (pE cs r) ^ pm cs r

/-- `t_j = T / R^j`. -/
noncomputable def pt (cs : ℝ) (r j : ℕ) : ℝ := pT cs r / rR (pE cs r) ^ j

/-- `h = k² T²`. -/
noncomputable def ph (cs : ℝ) (r : ℕ) : ℝ := pk cs r ^ 2 * pT cs r ^ 2

/-- `γ = k T^E / r`. -/
noncomputable def pγ (cs : ℝ) (r : ℕ) : ℝ := pk cs r * pT cs r ^ pE cs r / r

/-- `G_j = D^{10 j} ⌈J²⌉`. -/
noncomputable def pG (cs : ℝ) (r j : ℕ) : ℕ := dD (pE cs r) ^ (10 * j) * ⌈Real.log r ^ 2⌉₊

/-! ### Constants of §4.3–§4.7 depending on `E` -/

/-- `g₀ = ⌊G / (100 D²)⌋`, the grade bound of the base monomials spanning `V`. -/
def g0 (E G : ℕ) : ℕ := G / (100 * dD E ^ 2)

/-- `b_u = ⌊G/2⌋ - 2 D u g₀`, the grade bound of the moments of order `u` (used for
`1 ≤ u ≤ 2D`, where the subtraction is exact). -/
def pbu (E G u : ℕ) : ℕ := G / 2 - 2 * dD E * u * g0 E G

/-- The damping `d_l = 8^{-l} / (1 + l)`. -/
noncomputable def damp (l : ℕ) : ℝ := ((8 : ℝ) ^ l)⁻¹ / (1 + l)

/-- The moment weight `β_u = 1 / (10⁶ u²)` (used for `u ≥ 1`). -/
noncomputable def mw (u : ℕ) : ℝ := (10 ^ 6 * (u : ℝ) ^ 2)⁻¹

/-- `e_max = 4D + 2` rounds of appends. -/
def pemax (E : ℕ) : ℕ := 4 * dD E + 2

/-- `e_u = 2(2D - u) + 2`, the local index of the moments of `Φ_u` (used for `1 ≤ u ≤ 2D`). -/
def peu (E u : ℕ) : ℕ := 2 * (2 * dD E - u) + 2

/-- `c₀ = 1 + √D B`. -/
noncomputable def c0 (E : ℕ) : ℝ := 1 + Real.sqrt (dD E) * bB E

/-- The number of grid steps: the grid is `g / gridN E` for `0 ≤ g ≤ gridN E`. -/
noncomputable def gridN (E : ℕ) : ℕ := ⌈lL E ^ 20⌉₊

/-- `α = k^{-1/8}`, the scale of the appended coordinates. -/
noncomputable def alpha (k : ℝ) : ℝ := k ^ (-(1 / 8 : ℝ))

/-- The cap `N_* = ⌈100 D ln R / η²⌉` on the number of cycles of a stage. -/
noncomputable def nStar (E : ℕ) : ℕ := ⌈100 * dD E * Real.log (rR E) / eta E ^ 2⌉₊

/-- The growth of the coordinate-count exponent in one cycle (§4.7: an absolute constant per
round, here `6` per round of the `e_max` rounds). -/
def cK (E : ℕ) : ℕ := 6 * pemax E

/-- An upper bound on the number of arrays appended to a row in one cycle (rounds, grid times,
orders, subsets); each adds at most `α²` to the squared radius (§4.4, line 683). It counts
`D 2^D` order/subset choices, more than the exact `∑_{s ≤ D} (2^s - 1) = 2^{D+1} - D - 2`; an
upper bound is all the radius estimate needs. -/
noncomputable def karr (E : ℕ) : ℝ := pemax E * (gridN E + 1) * dD E * 2 ^ dD E

end CommunicationComplexity.SubpolyRank.Construct
