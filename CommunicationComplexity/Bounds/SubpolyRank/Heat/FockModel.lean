import CommunicationComplexity.Bounds.SubpolyRank.Interfaces
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight

/-!
# The Fock model of §3.2–§3.3

The objects of the proof of Proposition 3.1 (Luo, §3.2–§3.3, lines 278–414 of the source),
built without a Gaussian measure, as the milestone-0 report recommends (`sec3-heat.md`, §4).
The paper evaluates holomorphic polynomials at a complex Gaussian `g`; the proof uses the
Gaussian only through the inner product `⟨g^α, g^β⟩ = α! [α = β]`, so we work with real
polynomials (`MvPolynomial (Fin n) ℝ`) and this inner product.

* `mfact α = α! = ∏ α_i!`, and `fock p q = ∑_α α! p_α q_α`, the Gaussian `L²` inner product of
  holomorphic polynomials (`fockSq p = ‖p‖₂²`).
* `gw ι = g^ι = ∏_r g_{ι_r}` for a word `ι ∈ [n]^h`, and `ev T = ⟨T, g^{⊗s}⟩_bil = ∑_ι T_ι g^ι`.
* `dw ι p = ∂_{ι_0} ⋯ ∂_{ι_{h-1}} p`, the entry of the full ordered derivative `∇^h p` at `ι`.
* `bOp E Φ u p = 𝓑_u p = √(λ_u/u!) Φ_u ∇^u p`, a polynomial with values in
  `𝓜_u ⊗ (V⁺)^{⊗u}`, given by its coordinates (`CodIdx`).
* `fFock E Φ T t = f(t) = ∑_{s=1}^{D} ζ^{s/2}/s! ⟨Z_s(t), g^{⊗s}⟩` with `Z_s(t) = heatZ E Φ T s t`;
  `ζ^{s/2} = D^{20 s}`.
* `xFock = X = f²`, `wFock u = W_u = f 𝓑_u f`, `cFock u = C_u = 𝓑_u X - 2 W_u` ((3.6)),
  `sFock = S = ∑_{h=1}^{D} ζ^{-h/2}/h! ⟨g^{⊗h}, μ₀^{⊗h}(∇^h f ⊗ ∇^h f)⟩`, and `pFock = P = X + S`.

For the energy lemma these are placed in finite-dimensional coordinate spaces. `H` has the
monomials of degree at most `2D` as coordinates (`HIdx`), `G = ⊕_{u=1}^{2D}` (coordinates of
`𝓜_u ⊗ (V⁺)^{⊗u}` times monomials of degree at most `2D - u`) (`GIdx`). The coordinates are
normalized, `p ↦ (√(α!) p_α)_α` (`embH`, `embG`), so that the Euclidean inner product is the Fock
inner product on polynomials of bounded degree. `bH E Φ` is `𝓑` in these coordinates:
`x ↦ embG (𝓑 (unembH x))`, where `unembH` inverts `embH`. The curves `xH`, `pH`, `sH`, `wH`,
`cH` are the images of `X`, `P`, `S`, `W`, `C`.

This file only defines; the statements about these objects are in `Heat/Pins.lean`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat

open MvPolynomial

variable {n : ℕ}

/-! ### Polynomials and the Fock inner product -/

/-- Real polynomials in `g = (g_1, …, g_n)`. -/
abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℝ

/-- `α! = ∏_i α_i!`. -/
def mfact (α : Fin n →₀ ℕ) : ℕ := ∏ i, (α i).factorial

/-- The Fock (Gaussian `L²`) inner product `⟨p, q⟩ = ∑_α α! p_α q_α`. -/
noncomputable def fock (p q : Pol n) : ℝ :=
  ∑ α ∈ p.support ∪ q.support, (mfact α : ℝ) * p.coeff α * q.coeff α

/-- The squared Fock norm `‖p‖₂² = ∑_α α! p_α²`. -/
noncomputable def fockSq (p : Pol n) : ℝ := fock p p

/-- The monomial `g^ι = ∏_r g_{ι_r}` of a word `ι ∈ [n]^h`. -/
noncomputable def gw {h : ℕ} (ι : Fin h → Fin n) : Pol n := ∏ r, X (ι r)

/-- `∂_ι = ∂_{ι_0} ∘ ⋯ ∘ ∂_{ι_{h-1}}`, as a linear map. -/
noncomputable def dwL : {h : ℕ} → (Fin h → Fin n) → Pol n →ₗ[ℝ] Pol n
  | 0, _ => LinearMap.id
  | _ + 1, ι => (pderiv (R := ℝ) (ι 0)).toLinearMap ∘ₗ dwL (Fin.tail ι)

/-- `∂_ι p`, the entry of the ordered derivative `∇^h p` at the word `ι`. -/
noncomputable def dw {h : ℕ} (ι : Fin h → Fin n) (p : Pol n) : Pol n := dwL ι p

/-- `⟨T, g^{⊗s}⟩_bil = ∑_ι T_ι g^ι`. -/
noncomputable def ev {s : ℕ} (T : VT n s) : Pol n := ∑ ι, T ι • gw ι

/-! ### The operator `𝓑` and the curves of §3.3 -/

/-- Coordinates of `𝓜_u ⊗ (V⁺)^{⊗u}`. -/
abbrev CodIdx (n : ℕ) (μ : ℕ → Type) (u : ℕ) := μ u × (Fin u → Option (Fin n))

section Model

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- `c_u = √(λ_u / u!)`. -/
noncomputable def cB (E u : ℕ) : ℝ := √(lam E u / u.factorial)

/-- `𝓑_u p = √(λ_u/u!) Φ_u ∇^u p`, coordinatewise in `𝓜_u ⊗ (V⁺)^{⊗u}`. -/
noncomputable def bOp (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) (p : Pol n) :
    CodIdx n μ u → Pol n :=
  fun q => cB E u • ∑ ι : Fin u → Fin n, ent (Φ u) q ι • dw ι p

/-- `f(t) = ∑_{s=1}^{D} ζ^{s/2}/s! ⟨Z_s(t), g^{⊗s}⟩`, with `ζ^{s/2} = D^{20 s}`. -/
noncomputable def fFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : Pol n :=
  ∑ s ∈ Finset.Icc 1 (dD E), ((dD E : ℝ) ^ (20 * s) / s.factorial) • ev (heatZ E Φ T s t)

/-- `X = f²`. -/
noncomputable def xFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : Pol n :=
  fFock E Φ T t ^ 2

/-- `W_u = f 𝓑_u f`. -/
noncomputable def wFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (u : ℕ) (t : ℝ) : CodIdx n μ u → Pol n :=
  fun q => fFock E Φ T t * bOp E Φ u (fFock E Φ T t) q

/-- `C_u = 𝓑_u X - 2 W_u`, so that `𝓑 X = 2 W + C` ((3.6)). -/
noncomputable def cFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (u : ℕ) (t : ℝ) : CodIdx n μ u → Pol n :=
  fun q => bOp E Φ u (xFock E Φ T t) q - 2 * wFock E Φ T u t q

/-- The correction for shared arguments,
`S = ∑_{h=1}^{D} ζ^{-h/2}/h! ⟨g^{⊗h}, μ₀^{⊗h}(∇^h f ⊗ ∇^h f)⟩`: the `r`-th derivative index of
the first factor is multiplied with the `r`-th of the second by `μ₀`, and the product is
contracted with `g`. Here `ζ^{-h/2} = D^{-20 h}`. -/
noncomputable def sFock (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) : Pol n :=
  ∑ h ∈ Finset.Icc 1 (dD E), ((dD E : ℝ) ^ (20 * h) * h.factorial)⁻¹ •
    ∑ ι : Fin h → Fin n, gw ι * ∑ k : Fin h → Fin n, ∑ k' : Fin h → Fin n,
      (∏ r, A.c (some (k r)) (some (k' r)) (some (ι r))) •
        (dw k (fFock E Φ T t) * dw k' (fFock E Φ T t))

/-- `P = X + S`. -/
noncomputable def pFock (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) : Pol n :=
  xFock E Φ T t + sFock E A Φ T t

end Model

/-! ### Normalized coordinates -/

/-- Monomials of degree at most `d`. -/
abbrev Mono (n d : ℕ) := ↥{α : Fin n →₀ ℕ | α.degree ≤ d}

noncomputable instance (n d : ℕ) : Fintype (Mono n d) := (Finsupp.finite_of_degree_le d).fintype

/-- Coordinates of `H`: monomials of degree at most `2D`. -/
abbrev HIdx (E n : ℕ) := Mono n (2 * dD E)

/-- Coordinates of `G = ⊕_{u=1}^{2D} 𝓜_u ⊗ (V⁺)^{⊗u} ⊗ (polynomials of degree ≤ 2D - u)`;
the component `u` is indexed by `u - 1 ∈ Fin (2D)`. -/
abbrev GIdx (E n : ℕ) (μ : ℕ → Type) :=
  Σ u : Fin (2 * dD E), CodIdx n μ (u + 1) × Mono n (2 * dD E - (u + 1))

/-- The normalized coordinates `(√(α!) p_α)_{deg α ≤ 2D}` of a polynomial. -/
noncomputable def embH (E : ℕ) (p : Pol n) : EuclideanSpace ℝ (HIdx E n) :=
  WithLp.toLp 2 fun α => √(mfact α.1 : ℝ) * p.coeff α.1

/-- The polynomial `∑_α (x_α / √(α!)) g^α` with normalized coordinates `x`. -/
noncomputable def unembH (E : ℕ) (x : EuclideanSpace ℝ (HIdx E n)) : Pol n :=
  ∑ α, (x α / √(mfact α.1 : ℝ)) • monomial α.1 1

section Coords

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- The normalized coordinates of a family `(W_u)_u` of vector-valued polynomials. -/
noncomputable def embG (E : ℕ) (W : ∀ u, CodIdx n μ u → Pol n) :
    EuclideanSpace ℝ (GIdx E n μ) :=
  WithLp.toLp 2 fun x => √(mfact x.2.2.1 : ℝ) * (W (x.1 + 1) x.2.1).coeff x.2.2.1

theorem unembH_add (E : ℕ) (x y : EuclideanSpace ℝ (HIdx E n)) :
    unembH E (x + y) = unembH E x + unembH E y := by
  simp only [unembH, PiLp.add_apply, add_div, add_smul, Finset.sum_add_distrib]

theorem unembH_smul (E : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (HIdx E n)) :
    unembH E (c • x) = c • unembH E x := by
  simp only [unembH, PiLp.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul, Finset.smul_sum]

theorem bOp_add (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) (p q : Pol n) :
    bOp E Φ u (p + q) = bOp E Φ u p + bOp E Φ u q := by
  funext x
  simp only [bOp, dw, map_add, smul_add, Finset.sum_add_distrib, Pi.add_apply]

theorem bOp_smul (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) (c : ℝ) (p : Pol n) :
    bOp E Φ u (c • p) = c • bOp E Φ u p := by
  funext x
  simp only [bOp, dw, map_smul, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

omit [∀ u, Fintype (μ u)] in
theorem embG_add (E : ℕ) (V W : ∀ u, CodIdx n μ u → Pol n) :
    embG E (V + W) = embG E V + embG E W := by
  ext x
  simp [embG, mul_add]

omit [∀ u, Fintype (μ u)] in
theorem embG_smul (E : ℕ) (c : ℝ) (W : ∀ u, CodIdx n μ u → Pol n) :
    embG E (c • W) = c • embG E W := by
  ext x
  simp only [embG, Pi.smul_apply, coeff_smul, smul_eq_mul, PiLp.smul_apply]
  ring

/-- `𝓑` in normalized coordinates: `x ↦ embG (𝓑 (unembH x))`. -/
noncomputable def bH (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) :
    EuclideanSpace ℝ (HIdx E n) →L[ℝ] EuclideanSpace ℝ (GIdx E n μ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => embG E (fun u => bOp E Φ u (unembH E x))
      map_add' := fun x y => by
        rw [← embG_add]
        congr 1
        funext u
        rw [unembH_add, bOp_add]
        rfl
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← embG_smul]
        congr 1
        funext u
        rw [unembH_smul, bOp_smul]
        rfl }

theorem bH_apply (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (x : EuclideanSpace ℝ (HIdx E n)) :
    bH E Φ x = embG E (fun u => bOp E Φ u (unembH E x)) := rfl

/-- `X(t)` in normalized coordinates. -/
noncomputable def xH (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : EuclideanSpace ℝ (HIdx E n) :=
  embH E (xFock E Φ T t)

/-- `S(t)` in normalized coordinates. -/
noncomputable def sH (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) : EuclideanSpace ℝ (HIdx E n) :=
  embH E (sFock E A Φ T t)

/-- `P(t) = X(t) + S(t)` in normalized coordinates. -/
noncomputable def pH (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) : EuclideanSpace ℝ (HIdx E n) :=
  embH E (pFock E A Φ T t)

/-- `W(t) = (W_u(t))_u` in normalized coordinates. -/
noncomputable def wH (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : EuclideanSpace ℝ (GIdx E n μ) :=
  embG E (fun u => wFock E Φ T u t)

/-- `C(t) = (C_u(t))_u` in normalized coordinates. -/
noncomputable def cH (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : EuclideanSpace ℝ (GIdx E n μ) :=
  embG E (fun u => cFock E Φ T u t)

end Coords

end CommunicationComplexity.SubpolyRank.Heat
