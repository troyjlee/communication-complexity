import CommunicationComplexity.Bounds.SubpolyRank.Construct.Poly

/-!
# The algebra, the tensors and the maps of §4.3

The objects of "Splitting the polynomial and defining the maps" (Luo §4.3, lines 577–662), in the
coordinate form of `Heat` (Proposition 3.1).

* `V = ℝⁿ` with `n = nB gr base g₀`: its coordinates are the positive-degree base monomials of
  grade at most `g₀`, in the damped basis `d_l p_ν` (lines 584–585); `bmon i` is the monomial of
  coordinate `i` (through `Fintype.equivFin`), `omon` extends it by the unit (`none ↦ 0`).
* `dc`: the structure constants of `V⁺ = ℝ ⊕ V`: the unit `none`, and
  `e_ν e_μ = (d_{|ν|} d_{|μ|} / d_{|ν+μ|}) mulCoef ν μ · e_{ν+μ}` when `ν + μ` is again a
  coordinate, `0` otherwise ("Multiply by discarding grades above `g₀`", line 584).
* `tensT W s`: `T_s = Δ_s W` in the damped basis (line 596): the entry at `κ` is
  `W_ν · splitCoef ν (κ) / ∏ d_{|κ_k|}` with `ν = ∑ κ_k`, for a coefficient function `W`.
* `anaM S b β u`: the map `𝒜_u` of line 631 into moments `β^l p_ν` (`ν ∈ Mon gr S b`) tensor
  `(V⁺)^{⊗u}`, as the adjoint of the synthesis `𝒜_u^*`: restrict the moment to the base, take
  `Δ_u`, multiply by the external factors slotwise in `V⁺` and discard grades above `g₀` (the grade
  truncation of the milestone-0 report, finding 3). Its matrix entry `synthEntry` at
  `((ν, ω), κ)` is nonzero only if `κ_k = ω_k + ν_k` with `|ν_k| ≥ 1` and `∑ ν_k = ν`.
* `phiMap Rb u = (R̄_u ⊗ I) 𝒜_u` with the moments of order `u` at the local index `e_u` (line 636),
  for any operators `R̄_u` on the moments (the limits of `(I - P_{u,e_u}(s_{e_u}))^{1/2}`; their
  properties are hypotheses, see `Cycle.lean`).
* `fU1, fV1, fU2, fV2, fLab`: the maps of the split `a + b = u` (lines 652–662):
  `U_i = (P̄ ⊗ I) 𝒜_i` at the indices `f_a = e_u`, `f_b = e_u + 1`, `V_i = 𝒜_i - U_i`, and
  `L_{a,b} = (R̄_u ⊗ I) Δ₂` with `Δ₂` (`d2L`) the adjoint of the splitting `Δ₂^*` of a moment of
  order `u` into moments of orders `a` and `b`. `FactorFacts` collects the fields of
  `Heat.Factor` for them, and `mkFactor` builds the `Heat.Factor`.
* `testRaw`: the body of `Heat.testT` for explicit maps (`testT_mkFactor` is `rfl`);
  `heatExc`: the exceptional set of §4.6 (line 803) for a family of factorizations;
  `uVec E T = (T_1, …, T_D)/c₀` (line 608); `SampleProp`: the conclusion of Lemma 4.1 for a law.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open Heat
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-- The continuous linear map of a matrix between coordinate spaces. -/
noncomputable def matCLM {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (M : Matrix β α ℝ) : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

/-- `R ⊗ I` on `ℝ^{μ × ω}`, acting on the first factor. -/
noncomputable def tensIdL {μ ω : Type*} [Fintype μ] [DecidableEq μ] [Fintype ω] [DecidableEq ω]
    (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ) :
    EuclideanSpace ℝ (μ × ω) →L[ℝ] EuclideanSpace ℝ (μ × ω) :=
  matCLM (Matrix.of fun q q' : μ × ω => ent R q.1 q'.1 * if q.2 = q'.2 then 1 else 0)

/-- A moment index with `u` external factors in `V⁺ = ℝ^{Option (Fin n)}`. -/
abbrev Blk (gr : τ → ℕ) (S : Finset τ) (b u n : ℕ) : Type :=
  Mon gr S b × (Fin u → Option (Fin n))

/-- Decidable equality of `Blk`, registered directly: instance search does not find it for
products of two blocks within the default size limit. -/
instance (priority := high) instDecidableEqBlk (gr : τ → ℕ) (S : Finset τ) (b u n : ℕ) :
    DecidableEq (Blk gr S b u n) :=
  instDecidableEqProd

/-! ### `V`, the damped algebra and the tensors -/

section Base

variable (gr : τ → ℕ) (base : Finset τ) (g : ℕ)

/-- `n = dim V`: the number of positive-degree base monomials of grade at most `g` (`= g₀`). -/
abbrev nB : ℕ := Fintype.card (Mon gr base g)

/-- The base monomial of the coordinate `i` of `V = ℝⁿ`. -/
noncomputable def bmon (i : Fin (nB gr base g)) : τ → ℕ :=
  ((Fintype.equivFin (Mon gr base g)).symm i).1

/-- The monomial of a coordinate of `V⁺`; the unit `none` is the empty monomial. -/
noncomputable def omon : Option (Fin (nB gr base g)) → τ → ℕ
  | none => 0
  | some i => bmon gr base g i

/-- The structure constants of the damped, grade-truncated algebra `V⁺` (§4.3, lines 584–593):
`none` is the unit, `V` is an ideal, and
`e_i e_j = (d_{|ν_i|} d_{|ν_j|}/d_{|ν_l|}) mulCoef ν_i ν_j e_l`
when `ν_l = ν_i + ν_j`; a product of grade above `g₀` is discarded (no `l` matches). -/
noncomputable def dc :
    Option (Fin (nB gr base g)) → Option (Fin (nB gr base g)) → Option (Fin (nB gr base g)) → ℝ
  | none, j, k => if j = k then 1 else 0
  | some i, none, k => if some i = k then 1 else 0
  | some _, some _, none => 0
  | some i, some j, some l =>
      if bmon gr base g l = bmon gr base g i + bmon gr base g j then
        damp (mdeg (bmon gr base g i)) * damp (mdeg (bmon gr base g j)) /
            damp (mdeg (bmon gr base g l)) * mulCoef (bmon gr base g i) (bmon gr base g j)
      else 0

/-- `T_s = Δ_s W` in the damped basis, for the coefficient function `W` (in the coordinates
`p_ν`) of a polynomial: the entry at `κ` is `W_ν splitCoef ν (κ) / ∏_k d_{|κ_k|}`,
`ν = ∑_k κ_k` (line 596). -/
noncomputable def tensT (W : (τ → ℕ) → ℝ) (s : ℕ) : VT (nB gr base g) s :=
  WithLp.toLp 2 fun κ =>
    W (∑ k, bmon gr base g (κ k)) *
        splitCoef (∑ k, bmon gr base g (κ k)) (fun k => bmon gr base g (κ k)) /
      ∏ k, damp (mdeg (bmon gr base g (κ k)))

open Classical in
/-- The matrix entry of the synthesis `𝒜_u^*` (line 631) at the moment `ν` (weight `β^{|ν|}`), the
external factors `ω` and the output `κ`: the term of `Δ_u(β^{|ν|} p_ν)` with parts
`ν_k = κ_k - ω_k` (each of positive degree), multiplied slotwise by the external factors
`d_{|ω_k|} p_{ω_k}` and written in the damped basis. Outputs of grade above `g₀` do not exist in
`V`, so they are discarded. A moment not supported on the base has no such terms. -/
noncomputable def synthEntry (β : ℝ) {u : ℕ} (ν : τ → ℕ) (ω : Fin u → Option (Fin (nB gr base g)))
    (κ : Fin u → Fin (nB gr base g)) : ℝ :=
  if (∀ k, omon gr base g (ω k) ≤ bmon gr base g (κ k) ∧
        0 < mdeg (bmon gr base g (κ k) - omon gr base g (ω k))) ∧
      ∑ k, (bmon gr base g (κ k) - omon gr base g (ω k)) = ν then
    β ^ mdeg ν * splitCoef ν (fun k => bmon gr base g (κ k) - omon gr base g (ω k)) *
      ∏ k, (damp (mdeg (omon gr base g (ω k))) *
          mulCoef (bmon gr base g (κ k) - omon gr base g (ω k)) (omon gr base g (ω k)) /
        damp (mdeg (bmon gr base g (κ k))))
  else 0

/-- `𝒜_u : V^{⊗u} → 𝓜 ⊗ (V⁺)^{⊗u}` with moments `β^{|ν|} p_ν`, `ν ∈ Mon gr S b` (line 631). -/
noncomputable def anaM (S : Finset τ) (b : ℕ) (β : ℝ) (u : ℕ) :
    VT (nB gr base g) u →L[ℝ] Cod (nB gr base g) (Mon gr S b) u :=
  matCLM (Matrix.of fun q κ => synthEntry gr base g β q.1.1 q.2 κ)

end Base

/-! ### `Φ_u` and the splits -/

section Moments

variable (gr : τ → ℕ) (base : Finset τ) (E G : ℕ) (loc : ℕ → Finset τ)

/-- `dim V` at the stage grade bound `G` (`g₀ = g0 E G`). -/
abbrev nV : ℕ := nB gr base (g0 E G)

/-- The index type of `𝓜_u`: moments of order `u` (grade at most `b_u`) in the local variables
at index `e_u`. -/
abbrev muT (u : ℕ) : Type := Mon gr (loc (peu E u)) (pbu E G u)

/-- Operators `R̄_u` on the moments of order `u`. -/
abbrev RbT : Type :=
  ∀ u, EuclideanSpace ℝ (muT gr E G loc u) →L[ℝ] EuclideanSpace ℝ (muT gr E G loc u)

/-- Operators `P̄_{i,f}` on the moments of order `i` at local index `f`. -/
abbrev PbT : Type :=
  ∀ i f : ℕ, EuclideanSpace ℝ (Mon gr (loc f) (pbu E G i)) →L[ℝ]
    EuclideanSpace ℝ (Mon gr (loc f) (pbu E G i))

variable {gr E G loc}

/-- `Φ_u = (R̄_u ⊗ I) 𝒜_u` (line 636). -/
noncomputable def phiMap (Rb : RbT gr E G loc) (u : ℕ) :
    VT (nV gr base E G) u →L[ℝ] Cod (nV gr base E G) (muT gr E G loc u) u :=
  tensIdL (Rb u) ∘L anaM gr base (g0 E G) (loc (peu E u)) (pbu E G u) (mw u) u

/-- `𝒜_a` into the moments of order `a` at index `f_a = e_{a+b}`. -/
noncomputable def fA1 (a b : ℕ) :
    VT (nV gr base E G) a →L[ℝ] Cod (nV gr base E G) (Mon gr (loc (peu E (a + b))) (pbu E G a)) a :=
  anaM gr base (g0 E G) (loc (peu E (a + b))) (pbu E G a) (mw a) a

/-- `𝒜_b` into the moments of order `b` at index `f_b = e_{a+b} + 1`. -/
noncomputable def fA2 (a b : ℕ) :
    VT (nV gr base E G) b →L[ℝ]
      Cod (nV gr base E G) (Mon gr (loc (peu E (a + b) + 1)) (pbu E G b)) b :=
  anaM gr base (g0 E G) (loc (peu E (a + b) + 1)) (pbu E G b) (mw b) b

/-- `U_a = (P̄_{a,f_a} ⊗ I) 𝒜_a`. -/
noncomputable def fU1 (Pb : PbT gr E G loc) (a b : ℕ) :
    VT (nV gr base E G) a →L[ℝ] Cod (nV gr base E G) (Mon gr (loc (peu E (a + b))) (pbu E G a)) a :=
  tensIdL (Pb a (peu E (a + b))) ∘L fA1 base a b

/-- `V_a = 𝒜_a - U_a`. -/
noncomputable def fV1 (Pb : PbT gr E G loc) (a b : ℕ) :
    VT (nV gr base E G) a →L[ℝ] Cod (nV gr base E G) (Mon gr (loc (peu E (a + b))) (pbu E G a)) a :=
  fA1 base a b - fU1 base Pb a b

/-- `U_b = (P̄_{b,f_b} ⊗ I) 𝒜_b`. -/
noncomputable def fU2 (Pb : PbT gr E G loc) (a b : ℕ) :
    VT (nV gr base E G) b →L[ℝ]
      Cod (nV gr base E G) (Mon gr (loc (peu E (a + b) + 1)) (pbu E G b)) b :=
  tensIdL (Pb b (peu E (a + b) + 1)) ∘L fA2 base a b

/-- `V_b = 𝒜_b - U_b`. -/
noncomputable def fV2 (Pb : PbT gr E G loc) (a b : ℕ) :
    VT (nV gr base E G) b →L[ℝ]
      Cod (nV gr base E G) (Mon gr (loc (peu E (a + b) + 1)) (pbu E G b)) b :=
  fA2 base a b - fU2 base Pb a b

/-- The matrix entry of `Δ₂^*` (line 655): a moment `ν` of order `a + b` with external factors
`w` goes to `∑_{ν₁ + ν₂ = ν} β_{a+b}^{|ν|} splitCoef ν (ν₁, ν₂) / (β_a^{|ν₁|} β_b^{|ν₂|})` times the
moments `ν₁` (order `a`, index `e`) and `ν₂` (order `b`, index `e + 1`), with `w = w₁ ++ w₂`. -/
noncomputable def d2Entry (a b : ℕ)
    (q : muT gr E G loc (a + b) × (Fin (a + b) → Option (Fin (nV gr base E G))))
    (p : (Mon gr (loc (peu E (a + b))) (pbu E G a) × (Fin a → Option (Fin (nV gr base E G)))) ×
      (Mon gr (loc (peu E (a + b) + 1)) (pbu E G b) × (Fin b → Option (Fin (nV gr base E G))))) :
    ℝ :=
  if q.2 = Fin.append p.1.2 p.2.2 ∧ q.1.1 = p.1.1.1 + p.2.1.1 then
    mw (a + b) ^ mdeg q.1.1 * splitCoef q.1.1 ![p.1.1.1, p.2.1.1] /
      (mw a ^ mdeg p.1.1.1 * mw b ^ mdeg p.2.1.1)
  else 0

/-- `Δ₂ = (Δ₂^*)^*`, from the two blocks to `𝓜_{a+b} ⊗ (V⁺)^{⊗(a+b)}`. -/
noncomputable def d2L (a b : ℕ) :
    EuclideanSpace ℝ
        ((Mon gr (loc (peu E (a + b))) (pbu E G a) × (Fin a → Option (Fin (nV gr base E G)))) ×
          (Mon gr (loc (peu E (a + b) + 1)) (pbu E G b) ×
            (Fin b → Option (Fin (nV gr base E G))))) →L[ℝ]
      Cod (nV gr base E G) (muT gr E G loc (a + b)) (a + b) :=
  matCLM (Matrix.of (d2Entry base a b))

/-- `L_{a,b} = (R̄_{a+b} ⊗ I) Δ₂` (line 653). -/
noncomputable def fLab (Rb : RbT gr E G loc) (a b : ℕ) :
    EuclideanSpace ℝ
        ((Mon gr (loc (peu E (a + b))) (pbu E G a) × (Fin a → Option (Fin (nV gr base E G)))) ×
          (Mon gr (loc (peu E (a + b) + 1)) (pbu E G b) ×
            (Fin b → Option (Fin (nV gr base E G))))) →L[ℝ]
      Cod (nV gr base E G) (muT gr E G loc (a + b)) (a + b) :=
  tensIdL (Rb (a + b)) ∘L d2L base a b

/-- The fields of `Heat.Factor` for the maps of the split `a + b` (lines 652–662, (3.3)). -/
def FactorFacts (Rb : RbT gr E G loc) (Pb : PbT gr E G loc) (a b : ℕ) : Prop :=
  ‖fLab base Rb a b‖ ≤ 1 ∧ ‖fU1 base Pb a b‖ ≤ 1 ∧ ‖fU2 base Pb a b‖ ≤ 1 ∧
    ‖fV1 base Pb a b‖ ≤ 1 ∧ ‖fV2 base Pb a b‖ ≤ 1 ∧
    ‖fU1 base Pb a b + fV1 base Pb a b‖ ≤ 1 ∧ ‖fU2 base Pb a b + fV2 base Pb a b‖ ≤ 1 ∧
    (∀ x, phiMap base Rb (a + b) x =
      fLab base Rb a b (kron (fU1 base Pb a b + fV1 base Pb a b)
        (fU2 base Pb a b + fV2 base Pb a b) (splitT x))) ∧
    (∀ x, ‖fV1 base Pb a b x‖ ≤ ‖phiMap base Rb a x‖) ∧
    (∀ y, ‖fV2 base Pb a b y‖ ≤ ‖phiMap base Rb b y‖)

/-- The `Heat.Factor` of the split `a + b`, from its fields. -/
noncomputable def mkFactor {Rb : RbT gr E G loc} {Pb : PbT gr E G loc} {a b : ℕ}
    (h : FactorFacts base Rb Pb a b) : Factor (muT gr E G loc) (phiMap base Rb) a b where
  ι₁ := Mon gr (loc (peu E (a + b))) (pbu E G a) × (Fin a → Option (Fin (nV gr base E G)))
  ι₂ := Mon gr (loc (peu E (a + b) + 1)) (pbu E G b) × (Fin b → Option (Fin (nV gr base E G)))
  U₁ := fU1 base Pb a b
  V₁ := fV1 base Pb a b
  U₂ := fU2 base Pb a b
  V₂ := fV2 base Pb a b
  Lab := fLab base Rb a b
  norm_Lab := h.1
  norm_U₁ := h.2.1
  norm_U₂ := h.2.2.1
  norm_V₁ := h.2.2.2.1
  norm_V₂ := h.2.2.2.2.1
  norm_UV₁ := h.2.2.2.2.2.1
  norm_UV₂ := h.2.2.2.2.2.2.1
  factor := h.2.2.2.2.2.2.2.1
  dom₁ := h.2.2.2.2.2.2.2.2.1
  dom₂ := h.2.2.2.2.2.2.2.2.2

end Moments

/-! ### The test of (iv), the exceptional set and the input of Lemma 4.1 -/

/-- The body of `Heat.testT` for explicit maps `U₁`, `U₂`, `Lab`. -/
noncomputable def testRaw {n : ℕ} {ι₁ ι₂ ν : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Fintype ν] {a b s' l' : ℕ} (U₁ : VT n a →L[ℝ] EuclideanSpace ℝ ι₁)
    (U₂ : VT n b →L[ℝ] EuclideanSpace ℝ ι₂)
    (Lab : EuclideanSpace ℝ (ι₁ × ι₂) →L[ℝ] EuclideanSpace ℝ ν) (Zs : VT n (a + s'))
    (Zl : VT n (b + l')) : EuclideanSpace ℝ (ν × ((Fin s' → Fin n) × (Fin l' → Fin n))) :=
  WithLp.toLp 2 fun q => ∑ p : (Fin a → Fin n) × (Fin b → Fin n),
    Lab (kron U₁ U₂ (EuclideanSpace.single p 1)) q.1 *
      Zs (Fin.append p.1 q.2.1) * Zl (Fin.append p.2 q.2.2)

theorem testT_mkFactor {gr : τ → ℕ} {base : Finset τ} {E G : ℕ} {loc : ℕ → Finset τ}
    {Rb : RbT gr E G loc} {Pb : PbT gr E G loc} {a b : ℕ} (h : FactorFacts base Rb Pb a b)
    {s' l' : ℕ} (Zs : VT (nV gr base E G) (a + s')) (Zl : VT (nV gr base E G) (b + l')) :
    testT (mkFactor base h) Zs Zl =
      testRaw (fU1 base Pb a b) (fU2 base Pb a b) (fLab base Rb a b) Zs Zl :=
  rfl

/-- The exceptional set of §4.6 (line 803): the columns at which some grid value of a test of
(iv) exceeds `L^{-11}`. -/
def heatExc {n : ℕ} {μ : ℕ → Type} [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)] {Y : Type*}
    (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b) (T : Y → ∀ s, VT n s) :
    Set Y :=
  {y | ∃ (a s' b l' : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : a + s' ≤ dD E) (hl : b + l' ≤ dD E),
    ∃ g : ℕ, g ≤ gridN E ∧
      (lL E ^ 11)⁻¹ < ‖testT (F a b ha hb (by omega))
        (heatZ E Φ (T y) (a + s') ((g : ℝ) / gridN E))
        (heatZ E Φ (T y) (b + l') ((g : ℝ) / gridN E))‖}

/-- The index set of `u_y = (T_1, …, T_D)/c₀`. -/
abbrev uIdx (n D : ℕ) : Type := Σ s : Fin D, (Fin (s.1 + 1) → Fin n)

/-- `u_y = (T_1(y), …, T_D(y))/c₀` (line 608). -/
noncomputable def uVec {n : ℕ} (E : ℕ) (T : ∀ s, VT n s) : EuclideanSpace ℝ (uIdx n (dD E)) :=
  WithLp.toLp 2 fun i => (c0 E)⁻¹ * T (i.1.1 + 1) i.2

/-- The conclusion of Lemma 4.1 for the (restricted) law `π` and the list `u`: for every
contraction `Q` on the tensor square, the independent bound `≤ 1/k` implies the repeated bound
`≤ k^{-1/1024}`. -/
def SampleProp {Y : Type*} [Fintype Y] {ι : Type} [Fintype ι] (π : FinDist Y)
    (u : Y → EuclideanSpace ℝ ι) (k : ℝ) : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (Q : EuclideanSpace ℝ (ι × ι) →L[ℝ] K), ‖Q‖ ≤ 1 →
    (∑ y, ∑ y', π.prob y * π.prob y' * ‖Q (tens (u y) (u y'))‖ ^ 2 ≤ k⁻¹) →
    ∑ y, π.prob y * ‖Q (tens (u y) (u y))‖ ^ 2 ≤ k ^ (-(1 / 1024 : ℝ))

end CommunicationComplexity.SubpolyRank.Construct
