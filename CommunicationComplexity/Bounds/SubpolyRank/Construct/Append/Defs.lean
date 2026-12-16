import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins
import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialPersistent

/-!
# The appends of one cycle (§4.4–§4.5): definitions

The objects of Luo §4.4 ("Simultaneous appends at all anchors", lines 663–707) and §4.5
("Testing two independent columns", lines 709–794) at a fixed regularization `ρ > 0`, in the
coordinate model of `Construct` (`Maps.lean`, `Cycle.lean`). They are used to state the parts of
`CycleValues` (`Append/Pins.lean`) and the assembly (`Append/Glue.lean`).

* `AKey E`: the array keys `(a, s', g)` with `1 ≤ a`, `a + s' ≤ D`, `g ≤ gridN`: an array of
  order `a` on the first `a` slots of `V^{⊗(a+s')}`, at the grid time `g / gridN` (line 664). The
  test of (iv) (`testRaw`) reads the first `a` slots, so the active subset is the first `a` slots.
* `AIdx`: the entries of an array of round `e + 1`: a moment monomial `ν` of order `a` in the local
  variables `loc e`, external factors `ω` in `V⁺` on the `a` active slots, the unused slots `κ`, and
  the column position `p < r` of the covariance factor (lines 681–683).
* `NIdx`, `dgrade`, `NameRel`: the names of all appended coordinates of the cycle; the name of an
  entry is a fresh variable of `room`, new at its round, of grade the sum of the moment and external
  grades (lines 681–686, §4.7 lines 846–856).
* `col`, `colMap`, `onFirst`: columns of arrays, `F ⊗ I`, and `F` on the first `a` slots.
* `Geom`: the fixed data of the appends (grades, base, `E`, `G`, `r`, local sets, names, points,
  `h`, `t_j`, `α`).
* `Geom.USp`: the unknowns of the fixed point: `G_{x,κ} = H_{x,s,t} C_{x,s}` (milestone-0 report
  F8) and the arrays `Y_{x,e,κ}` of every round (both in Frobenius balls).
* `Geom.pts`: the points after the appends, `p_i` plus `α Y_i` at the names.
* `evMat`, `ridgeP`, `yρ`, `sρ`: `L_{u,e}`, `P(s) = L (L^*L + s)^{-1} L^*`, `y_e = ρ^{4^{e_max-e}}`
  and `s_e = y_e²` (line 627).
* `Geom.Pr`, `Geom.Qr`: `P_{i,f}(y_f)` and `I - P_{u,e_u}(s_{e_u})` at an anchor.
* `heatOpG`, `Geom.gramOf`: the generator `A_s` of (3.4) computed from the Gram operators
  `Φ_u^* Φ_u = 𝒜_u^* (I - P) 𝒜_u` (no square root is needed at fixed `ρ`, F6).
* `Geom.Ψ`: the map of the fixed point: proposals `G ↦ e^{-t A_s} C` and arrays
  `Y_{x,e,κ} = P_{a,e}(y_e) 𝒜_a G_{x,κ}` ((4.6), lines 676–679).
* `qform`: `w ↦ ⟨(Q ⊗ I) w, w⟩ = ‖(Q^{1/2} ⊗ I) w‖²`, the squared norm after the residual.

`yρ` uses natural-number subtraction `pemax E - e`; it is used only for `e ≤ pemax E`, where it is
exact.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open Heat Heat.Initial CubeRootRank
open scoped InnerProductSpace

/-! ### Columns -/

section Col

variable {α β γ : Type*}

/-- The column `c` of an array `Y ∈ ℝ^{α × γ}`. -/
def col (Y : EuclideanSpace ℝ (α × γ)) (c : γ) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 fun a => Y (a, c)

@[simp] theorem col_apply (Y : EuclideanSpace ℝ (α × γ)) (c : γ) (a : α) : col Y c a = Y (a, c) :=
  rfl

theorem col_add (Y Y' : EuclideanSpace ℝ (α × γ)) (c : γ) : col (Y + Y') c = col Y c + col Y' c :=
  by ext a; simp [col]

theorem col_smul (t : ℝ) (Y : EuclideanSpace ℝ (α × γ)) (c : γ) : col (t • Y) c = t • col Y c := by
  ext a; simp [col]

variable [Fintype α] [Fintype β] [Fintype γ]

/-- `F ⊗ I`: the map `F` applied to every column. -/
noncomputable def colMap (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) :
    EuclideanSpace ℝ (α × γ) →L[ℝ] EuclideanSpace ℝ (β × γ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => WithLp.toLp 2 fun q => F (col Y q.2) q.1
      map_add' := fun Y Y' => by ext q; simp [col_add]
      map_smul' := fun t Y => by ext q; simp [col_smul] }

theorem colMap_apply (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (Y : EuclideanSpace ℝ (α × γ)) (q : β × γ) : colMap F Y q = F (col Y q.2) q.1 :=
  rfl

theorem col_colMap (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (Y : EuclideanSpace ℝ (α × γ)) (c : γ) : col (colMap F Y) c = F (col Y c) := by
  ext b; rfl

end Col

/-- `F` on the first `a` slots of `ι^{⊗(a+s')}`, the last `s'` slots carried along. -/
noncomputable def onFirst {ι β : Type*} [Fintype ι] [Fintype β] {a s' : ℕ}
    (F : TPow ι a →L[ℝ] EuclideanSpace ℝ β) :
    TPow ι (a + s') →L[ℝ] EuclideanSpace ℝ (β × (Fin s' → ι)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => WithLp.toLp 2 fun q =>
        F (WithLp.toLp 2 fun w : Fin a → ι => Z (Fin.append w q.2)) q.1
      map_add' := fun Z Z' => by
        ext q
        have : (WithLp.toLp 2 fun w : Fin a → ι => Z (Fin.append w q.2) + Z' (Fin.append w q.2) :
            TPow ι a) = (WithLp.toLp 2 fun w : Fin a → ι => Z (Fin.append w q.2)) +
              WithLp.toLp 2 fun w : Fin a → ι => Z' (Fin.append w q.2) := by ext w; simp
        simp [this]
      map_smul' := fun t Z => by
        ext q
        have : (WithLp.toLp 2 fun w : Fin a → ι => t * Z (Fin.append w q.2) : TPow ι a) =
            t • WithLp.toLp 2 fun w : Fin a → ι => Z (Fin.append w q.2) := by ext w; simp
        simp [this] }

theorem onFirst_apply {ι β : Type*} [Fintype ι] [Fintype β] {a s' : ℕ}
    (F : TPow ι a →L[ℝ] EuclideanSpace ℝ β) (Z : TPow ι (a + s')) (q : β × (Fin s' → ι)) :
    onFirst F Z q = F (WithLp.toLp 2 fun w : Fin a → ι => Z (Fin.append w q.2)) q.1 :=
  rfl

/-! ### Keys, array entries and names -/

/-- Array keys `(a, s', g)`: order `1 ≤ a`, unused slots `a + s' ≤ D`, grid index `g ≤ gridN`. -/
def AKey (E : ℕ) : Type :=
  {q : Fin (dD E + 1) × Fin (dD E + 1) × Fin (gridN E + 1) // 1 ≤ q.1.1 ∧ q.1.1 + q.2.1.1 ≤ dD E}

noncomputable instance (E : ℕ) : Fintype (AKey E) := by unfold AKey; infer_instance
noncomputable instance (E : ℕ) : DecidableEq (AKey E) := by unfold AKey; infer_instance

namespace AKey

variable {E : ℕ} (κ : AKey E)

/-- The order `a` (the number of active slots). -/
def ka : ℕ := κ.1.1.1
/-- The number `s'` of unused slots. -/
def ks : ℕ := κ.1.2.1.1
/-- The grid index `g`. -/
def kg : ℕ := κ.1.2.2.1
/-- The grid time `g / gridN`. -/
noncomputable def time : ℝ := (κ.kg : ℝ) / gridN E

theorem one_le_ka : 1 ≤ κ.ka := κ.2.1
theorem ka_add_ks_le : κ.ka + κ.ks ≤ dD E := κ.2.2
theorem kg_le : κ.kg ≤ gridN E := Nat.lt_succ_iff.mp κ.1.2.2.2

/-- The key `(a, s', g)`. -/
def mk' (a s' g : ℕ) (ha : 1 ≤ a) (hs : a + s' ≤ dD E) (hg : g ≤ gridN E) : AKey E :=
  ⟨(⟨a, by omega⟩, ⟨s', by omega⟩, ⟨g, by omega⟩), ha, hs⟩

@[simp] theorem mk'_ka (a s' g : ℕ) (ha hs hg) : (mk' (E := E) a s' g ha hs hg).ka = a := rfl
@[simp] theorem mk'_ks (a s' g : ℕ) (ha hs hg) : (mk' (E := E) a s' g ha hs hg).ks = s' := rfl
@[simp] theorem mk'_kg (a s' g : ℕ) (ha hs hg) : (mk' (E := E) a s' g ha hs hg).kg = g := rfl

end AKey

section Names

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-- The entries of an array of key `κ` with moments in the local set `S`: `((ν, ω), κ'), p`
with a moment monomial `ν` of order `a`, external factors `ω` on the active slots, the unused
slots `κ'`, and the column position `p < r`. -/
abbrev AIdx (gr : τ → ℕ) (base : Finset τ) (E G r : ℕ) (S : Finset τ) (κ : AKey E) : Type :=
  ((Mon gr S (pbu E G κ.ka) × (Fin κ.ka → Option (Fin (nV gr base E G)))) ×
    (Fin κ.ks → Fin (nV gr base E G))) × Fin r

/-- The appended entries of all rounds `e < e_max` (round `e + 1` uses the moments at `loc e`). -/
abbrev NIdx (gr : τ → ℕ) (base : Finset τ) (E G r : ℕ) (loc : ℕ → Finset τ) : Type :=
  Σ e : Fin (pemax E), Σ κ : AKey E, AIdx gr base E G r (loc e) κ

/-- The grade of an appended entry: the grade of its moment plus the grades of its external
monomials (line 685). -/
noncomputable def dgrade (gr : τ → ℕ) (base : Finset τ) (E G r : ℕ) (loc : ℕ → Finset τ)
    (d : NIdx gr base E G r loc) : ℕ :=
  mgrade gr d.2.2.1.1.1.1 + ∑ k, mgrade gr (omon gr base (g0 E G) (d.2.2.1.1.2 k)) +
    ∑ j, mgrade gr (bmon gr base (g0 E G) (d.2.2.1.2 j))

/-- The names of the appended entries: distinct variables of `room`, the name of an entry of
round `e + 1` new at index `e + 1` (not in `loc e`, in `loc (e + 1)`), of grade `dgrade`. -/
def NameRel (gr : τ → ℕ) (base room : Finset τ) (E G r : ℕ) (loc : ℕ → Finset τ)
    (nm : NIdx gr base E G r loc → τ) : Prop :=
  Function.Injective nm ∧
    ∀ d, nm d ∈ room ∧ nm d ∉ loc d.1 ∧ nm d ∈ loc ((d.1 : ℕ) + 1) ∧
      gr (nm d) = dgrade gr base E G r loc d

end Names

/-! ### Evaluation matrices and ridge projections -/

open Classical in
/-- `L`: the matrix whose column `i` is the moment evaluation at `z i` (line 627). -/
noncomputable def evMat {τ : Type} [Fintype τ] [DecidableEq τ] {X : Type*} [Fintype X]
    (gr : τ → ℕ) (S : Finset τ) (b : ℕ) (β : ℝ) (z : X → EuclideanSpace ℝ τ) :
    EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ (Mon gr S b) :=
  matCLM (Matrix.of fun ν i => momEvalV gr S b β (z i) ν)

/-- The ridge projection `P(s) = L (L^*L + s I)^{-1} L^*` (line 627). -/
noncomputable def ridgeP {α β : Type*} [Fintype α] [Fintype β]
    (L : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) (s : ℝ) :
    EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ β :=
  L ∘L Ring.inverse (ContinuousLinearMap.adjoint L ∘L L +
    s • (1 : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)) ∘L ContinuousLinearMap.adjoint L

/-- `y_e = ρ^{4^{e_max - e}}` (line 628; used for `e ≤ e_max`). -/
noncomputable def yρ (E : ℕ) (ρ : ℝ) (e : ℕ) : ℝ := ρ ^ (4 ^ (pemax E - e))

/-- `s_e = y_e²` (line 628). -/
noncomputable def sρ (E : ℕ) (ρ : ℝ) (e : ℕ) : ℝ := yρ E ρ e ^ 2

/-! ### The heat generator from Gram operators -/

/-- `A_s` of (3.4) from operators `Γ_u` standing for `Φ_u^* Φ_u`: the matrix with entries
`∑_{∅ ≠ I ⊆ [s]} λ_{|I|} ∑_ρ ⟨Γ_{|I|} (e_{κ'})_ρ, (e_κ)_ρ⟩`, where `(·)_ρ` is the slice on the slots
of `I` with the other slots fixed to `ρ`. For `Γ_u = Φ_u^* Φ_u` it is `heatOp E Φ s`. -/
noncomputable def heatOpG (E : ℕ) {n : ℕ} (Γ : ∀ u, VT n u →L[ℝ] VT n u) (s : ℕ) :
    VT n s →L[ℝ] VT n s :=
  matCLM (Matrix.of fun κ κ' : Fin s → Fin n =>
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin s))).filter (· ≠ ∅), lam E I.card *
      ∑ ρ : {r // r ∉ I} → Fin n,
        ⟪Γ I.card (sliceOn I (EuclideanSpace.single κ' 1) ρ),
          sliceOn I (EuclideanSpace.single κ 1) ρ⟫_ℝ)

/-- `⟨(Q ⊗ I) w, w⟩`: the squared norm of `w` after `Q^{1/2} ⊗ I`, for `w` with a first factor
`μ × ω` on which `Q` acts on `μ` (the moment). -/
noncomputable def qform {μ ω ξ : Type*} [Fintype μ] [Fintype ω] [Fintype ξ]
    (Q : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ) (w : EuclideanSpace ℝ ((μ × ω) × ξ)) : ℝ :=
  ⟪colMap (colMap Q) w, w⟫_ℝ

/-! ### The data of the appends -/

/-- The fixed data of the appends of one cycle: grades, base, `E`, `G = G_j`, the number `r` of
columns of the covariance factors, the local sets, the names, the points `p` before the cycle,
and the scales `h`, `t_j`, `α`. -/
structure Geom (X : Type*) (τ : Type) [Fintype τ] [DecidableEq τ] where
  gr : τ → ℕ
  base : Finset τ
  E : ℕ
  G : ℕ
  r : ℕ
  loc : ℕ → Finset τ
  nm : NIdx gr base E G r loc → τ
  p : X → EuclideanSpace ℝ τ
  h : ℝ
  tj : ℝ
  α : ℝ

namespace Geom

variable {X : Type*} [Fintype X] {τ : Type} [Fintype τ] [DecidableEq τ] (𝔤 : Geom X τ)

/-- `dim V`. -/
abbrev n : ℕ := nV 𝔤.gr 𝔤.base 𝔤.E 𝔤.G

/-- The entries of an array of round `e + 1` and key `κ`. -/
abbrev AI (e : ℕ) (κ : AKey 𝔤.E) : Type := AIdx 𝔤.gr 𝔤.base 𝔤.E 𝔤.G 𝔤.r (𝔤.loc e) κ

/-- The arrays of all rows, rounds and keys. -/
abbrev Arr : Type _ := X → ∀ e : Fin (pemax 𝔤.E), ∀ κ : AKey 𝔤.E, EuclideanSpace ℝ (𝔤.AI e κ)

/-- The proposals `G_{x,κ} = H_{x,a+s',t} C_{x,a+s'}`, as arrays with `r` columns. -/
abbrev GSp : Type _ :=
  X → ∀ κ : AKey 𝔤.E, EuclideanSpace ℝ ((Fin (κ.ka + κ.ks) → Fin 𝔤.n) × Fin 𝔤.r)

/-- The unknowns of the fixed point. -/
abbrev USp : Type _ := 𝔤.GSp × 𝔤.Arr

/-- The appended coordinates: `α Y_{i,d}` at the name of `d`, zero elsewhere. -/
noncomputable def appQ (Yv : 𝔤.Arr) (i : X) : EuclideanSpace ℝ τ :=
  WithLp.toLp 2 fun v => ∑ d : NIdx 𝔤.gr 𝔤.base 𝔤.E 𝔤.G 𝔤.r 𝔤.loc,
    if 𝔤.nm d = v then 𝔤.α * Yv i d.1 d.2.1 d.2.2 else 0

/-- The points after the appends. -/
noncomputable def pts (u : 𝔤.USp) : X → EuclideanSpace ℝ τ := fun i => 𝔤.p i + 𝔤.appQ u.2 i

/-- `L_{i,f}` at the anchor `x`: the moment evaluations of order `i` at index `f`, at the local
differences `√h (p_{i'} - p_x)/t_j` (line 627). -/
noncomputable def Lm (u : 𝔤.USp) (x : X) (i f : ℕ) :
    EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ (Mon 𝔤.gr (𝔤.loc f) (pbu 𝔤.E 𝔤.G i)) :=
  evMat 𝔤.gr (𝔤.loc f) (pbu 𝔤.E 𝔤.G i) (mw i) (stageZ 𝔤.h 𝔤.tj (𝔤.pts u) x)

/-- `P_{i,f}(y_f)` at the anchor `x`. -/
noncomputable def Pr (ρ : ℝ) (u : 𝔤.USp) (x : X) : PbT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc :=
  fun i f => ridgeP (𝔤.Lm u x i f) (yρ 𝔤.E ρ f)

/-- `I - P_{u,e_u}(s_{e_u})` at the anchor `x`: the square of the residual of `Φ_u`. -/
noncomputable def Qr (ρ : ℝ) (u : 𝔤.USp) (x : X) : RbT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc :=
  fun i => 1 - ridgeP (𝔤.Lm u x i (peu 𝔤.E i)) (sρ 𝔤.E ρ (peu 𝔤.E i))

/-- `𝒜_a` into the moments of order `a` in the local set `S` (line 631). -/
noncomputable def ana (S : Finset τ) (a : ℕ) :
    VT 𝔤.n a →L[ℝ] Cod 𝔤.n (Mon 𝔤.gr S (pbu 𝔤.E 𝔤.G a)) a :=
  anaM 𝔤.gr 𝔤.base (g0 𝔤.E 𝔤.G) S (pbu 𝔤.E 𝔤.G a) (mw a) a

/-- The Gram operators `𝒜_u^* (Q_u ⊗ I) 𝒜_u` for `1 ≤ u ≤ 2D`, and `0` otherwise. -/
noncomputable def gramOf
    (Qd : ∀ i : Fin (2 * dD 𝔤.E + 1), EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i) →L[ℝ]
      EuclideanSpace ℝ (muT 𝔤.gr 𝔤.E 𝔤.G 𝔤.loc i)) :
    ∀ u, VT 𝔤.n u →L[ℝ] VT 𝔤.n u :=
  fun u => if h : 1 ≤ u ∧ u < 2 * dD 𝔤.E + 1 then
    ContinuousLinearMap.adjoint (𝔤.ana (𝔤.loc (peu 𝔤.E u)) u) ∘L
      tensIdL (Qd ⟨u, h.2⟩) ∘L 𝔤.ana (𝔤.loc (peu 𝔤.E u)) u
  else 0

/-- The generator `A_s` at the anchor `x` at fixed `ρ` (F6: `Φ^*Φ = 𝒜^*(I - P)𝒜`). -/
noncomputable def genA (ρ : ℝ) (u : 𝔤.USp) (x : X) (s : ℕ) : VT 𝔤.n s →L[ℝ] VT 𝔤.n s :=
  heatOpG 𝔤.E (𝔤.gramOf fun i => 𝔤.Qr ρ u x i) s

/-- **The map of the fixed point** (§4.4, lines 674–691): the proposals go to `e^{-t A_s} C`
(`cv` the covariance factors) and the arrays of round `e + 1` to `P_{a,e}(y_e) 𝒜_a G` ((4.6)),
all computed from the points of `u`. -/
noncomputable def Ψ (cv : 𝔤.GSp) (ρ : ℝ) (u : 𝔤.USp) : 𝔤.USp :=
  (fun x κ => colMap (NormedSpace.exp (-(κ.time • 𝔤.genA ρ u x (κ.ka + κ.ks)))) (cv x κ),
    fun x e κ => colMap (onFirst (tensIdL (𝔤.Pr ρ u x κ.ka e) ∘L 𝔤.ana (𝔤.loc e) κ.ka))
      (u.1 x κ))

/-- The hypotheses on the data of the appends: `E ≥ 1`; the local sets and the names; the points
vanish on `room`, which is disjoint from the base; `h, t_j, α > 0`; and `𝒜_a` is a contraction
on the moments in the local sets `loc e`, `e ≤ e_max` (`AnaNorm`). -/
def Hyp (room : Finset τ) : Prop :=
  1 ≤ 𝔤.E ∧ LocRel 𝔤.E 𝔤.base room 𝔤.loc ∧
    NameRel 𝔤.gr 𝔤.base room 𝔤.E 𝔤.G 𝔤.r 𝔤.loc 𝔤.nm ∧ Disjoint 𝔤.base room ∧
    (∀ i, ∀ v ∈ room, 𝔤.p i v = 0) ∧ 0 < 𝔤.h ∧ 0 < 𝔤.tj ∧ 0 < 𝔤.α ∧
    ∀ e a, e ≤ pemax 𝔤.E → 1 ≤ a → a ≤ 2 * dD 𝔤.E → ‖𝔤.ana (𝔤.loc e) a‖ ≤ 1

end Geom

end CommunicationComplexity.SubpolyRank.Construct.Append
