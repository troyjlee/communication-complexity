import CommunicationComplexity.Bounds.SubpolyRank.Construct.Params

/-!
# Graded monomials, evaluations and minimal fits (§4.1)

Polynomials of §4 are coefficient vectors over monomials `ν : τ → ℕ` in a finite set `τ` of
variables, each variable carrying a positive integer grade `gr` (line 512: "Grade is additive on
products"). The coordinates are the orthonormal symmetric ones `p_ν(z) = √(l!/ν!) z^ν`, `l = |ν|`
(lines 514–516).

* `Mon gr S b`: monomials of positive degree supported on `S` with grade at most `b`;
* `evalV gr S b z = (p_ν(z))_ν`, the evaluation vector, and
  `momEvalV gr S b β z = (β^{|ν|} p_ν(z))_ν`,
  the evaluation in the moment coordinates `β^l p_ν` of §4.3 (line 627);
* `transfer`: the same coefficients on another monomial set, zero where absent (zero extension
  and restriction, line 528);
* `stageZ h t p x i = (√h / t)(p_i - p_x)` and `stageTgt γ t E F x y i = γ (F_{iy} - F_{xy}) / t^E`:
  a scaled coefficient vector `w` of the polynomial `U(t z)/t^E` of §4.1 fits (4.2) at stage `t`
  iff `⟨w, evalV (stageZ h t p x i)⟩ = stageTgt γ t E F x y i` for every `i`;
* `IsMinFit`: `w` meets the interpolation conditions and lies in the span of the evaluations,
  i.e. `w` is the minimal-norm solution (line 529: "The new minimum is the orthogonal projection
  of any feasible coefficient vector onto the span of the new evaluations");
* `mulCoef ν μ`: `p_ν p_μ = mulCoef ν μ · p_{ν+μ}`; `splitCoef ν κ`: the coefficient of
  `∏_k p_{κ_k}(z_k)` in `p_ν(z_1 + ⋯ + z_s)` when `∑ κ_k = ν`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-- The ordinary degree `|ν|`. -/
def mdeg (ν : τ → ℕ) : ℕ := ∑ i, ν i

/-- The grade `∑ gr_i ν_i`. -/
def mgrade (gr ν : τ → ℕ) : ℕ := ∑ i, gr i * ν i

/-- `ν! = ∏ ν_i!`. -/
def mfact (ν : τ → ℕ) : ℕ := ∏ i, (ν i).factorial

/-- Monomials of positive degree supported on `S` with grade at most `b` (as a finset; the box
`ν_i ≤ b` only makes the set finite, it is implied by the grade bound when `gr ≥ 1`). -/
def monSet (gr : τ → ℕ) (S : Finset τ) (b : ℕ) : Finset (τ → ℕ) :=
  (Fintype.piFinset fun i => if i ∈ S then Finset.range (b + 1) else {0}).filter
    fun ν => 0 < mdeg ν ∧ mgrade gr ν ≤ b

/-- The monomials of `monSet gr S b`, as an index type. -/
abbrev Mon (gr : τ → ℕ) (S : Finset τ) (b : ℕ) : Type := {ν : τ → ℕ // ν ∈ monSet gr S b}

/-- `p_ν(z) = √(|ν|!/ν!) z^ν`. -/
noncomputable def pmon (ν : τ → ℕ) (z : EuclideanSpace ℝ τ) : ℝ :=
  Real.sqrt ((mdeg ν).factorial / mfact ν) * ∏ i, z i ^ ν i

/-- The evaluation vector `(p_ν(z))_ν`: `⟨w, evalV z⟩` is the value at `z` of the polynomial
with coefficients `w`. -/
noncomputable def evalV (gr : τ → ℕ) (S : Finset τ) (b : ℕ) (z : EuclideanSpace ℝ τ) :
    EuclideanSpace ℝ (Mon gr S b) :=
  WithLp.toLp 2 fun ν => pmon ν.1 z

/-- The evaluation in moment coordinates `β^{|ν|} p_ν`: `(β^{|ν|} p_ν(z))_ν`. -/
noncomputable def momEvalV (gr : τ → ℕ) (S : Finset τ) (b : ℕ) (β : ℝ)
    (z : EuclideanSpace ℝ τ) : EuclideanSpace ℝ (Mon gr S b) :=
  WithLp.toLp 2 fun ν => β ^ mdeg ν.1 * pmon ν.1 z

/-- The same coefficients on another monomial set: zero extension, or restriction. -/
noncomputable def transfer {gr : τ → ℕ} {S S' : Finset τ} {b b' : ℕ}
    (w : EuclideanSpace ℝ (Mon gr S b)) : EuclideanSpace ℝ (Mon gr S' b') :=
  WithLp.toLp 2 fun ν => if h : ν.1 ∈ monSet gr S b then w ⟨ν.1, h⟩ else 0

/-- The scaled differences `(√h / t)(p_i - p_x)` of stage scale `t`. -/
noncomputable def stageZ {X : Type*} (h t : ℝ) (p : X → EuclideanSpace ℝ τ) (x i : X) :
    EuclideanSpace ℝ τ :=
  (Real.sqrt h / t) • (p i - p x)

/-- The scaled targets `γ (F_{iy} - F_{xy}) / t^E` of stage scale `t`. -/
noncomputable def stageTgt {X Y : Type*} (γ t : ℝ) (E : ℕ) (F : X → Y → ℝ) (x : X) (y : Y)
    (i : X) : ℝ :=
  γ * (F i y - F x y) / t ^ E

/-- `w` is the minimal-norm coefficient vector interpolating the targets `c` at the points
`z`: it interpolates, and it lies in the span of the evaluations. -/
def IsMinFit {X : Type*} (gr : τ → ℕ) (S : Finset τ) (b : ℕ) (z : X → EuclideanSpace ℝ τ)
    (c : X → ℝ) (w : EuclideanSpace ℝ (Mon gr S b)) : Prop :=
  (∀ i, ⟪w, evalV gr S b (z i)⟫_ℝ = c i) ∧
    w ∈ Submodule.span ℝ (Set.range fun i => evalV gr S b (z i))

/-- `p_ν p_μ = mulCoef ν μ · p_{ν+μ}`: `√(|ν|! |μ|! (ν+μ)! / (ν! μ! |ν+μ|!))`. -/
noncomputable def mulCoef (ν μ : τ → ℕ) : ℝ :=
  Real.sqrt ((mdeg ν).factorial * (mdeg μ).factorial * mfact (ν + μ) /
    (mfact ν * mfact μ * (mdeg (ν + μ)).factorial))

/-- The splitting coefficient `√(|ν|! ν! / (∏ κ_k! ∏ |κ_k|!))`: for `∑ κ_k = ν` it is the
coefficient of `∏_k p_{κ_k}(z_k)` in `p_ν(z_1 + ⋯ + z_s)` (§4.3, line 597). -/
noncomputable def splitCoef {s : ℕ} (ν : τ → ℕ) (κ : Fin s → τ → ℕ) : ℝ :=
  Real.sqrt ((mdeg ν).factorial * mfact ν /
    ((∏ k, mfact (κ k)) * ∏ k, (mdeg (κ k)).factorial))

end CommunicationComplexity.SubpolyRank.Construct
