import CommunicationComplexity.Bounds.SubpolyRank.Construct.Maps

/-!
# One cycle of a stage (§4.2–§4.5): data, relations and outcome

The objects of one cycle of stage `j = jp + 1` (`2 ≤ j ≤ m`) of Luo §4.2 (lines 532–576), at an
anchor `x` and a column `y`, and the relations between the parts of the proof.

The variables of the cycle are a finite set `τ` with grades `gr`. `base` (the final variables of
stage `jp`) ⊆ `old` (all variables so far), and `room` is a set of fresh names, disjoint from `old`,
on which the cycle appends coordinates (§4.4; the names are common to all anchors). The points are
`p : X → ℝ^τ`. The fits are scaled coefficient vectors (`Poly.lean`): `wprev x y` is the final
minimal fit `U_{j-1}` of stage `jp` (grade `G_{jp}`, base variables, scale `t_{jp}`), and
`wcur x y` the current minimal fit (grade `G_j`, variables `old`, scale `t_j`), of norm `a`.

* `wPoly`: `W(z) = U_{j-1}(t_j z)/(a t_j^E)`, i.e. coefficients `R^{E-|ν|} wprev_ν / a` (line 544);
* `Qualified`: `a ≥ T^{-1}` and `a_{j-1} ≤ 2a` (lines 541–542);
* `cycT`: `T_s = Δ_s W` in the damped basis for qualified columns and `0` otherwise (line 596);
* `CycleHyps`: what a cycle assumes: entries `±1` and rank at most `r`, grades, the variable sets,
  points vanishing on `room`, the coordinate counts of §4.7 (at most `r^{C g}` base variables of
  grade `g`, at least `r^{(C + cK E) g}` room names of each grade `g ≤ G_j`), and the two fits;
* `LocRel`: the local variable sets `loc e` of the rounds `e ≤ e_max` (line 615):
  `loc 0 = base`, increasing, inside `base ∪ room`;
* `LimitRel`: what §4.4 (lines 691–707) gives at an anchor `x` after the limit `ρ ↓ 0`, for the
  limits `R̄_u` of `(I - P_{u,e_u}(s_{e_u}))^{1/2}` and `P̄_{i,f}` of `P_{i,f}(y_f)`: self-adjoint
  contractions `R̄_u`; contractions `P̄` and `I - P̄`; the domination `(I - P̄_{i,f})² ⪯ R̄_i²` for
  `f < e_i` (lines 644–649); `R̄_u` annihilates the limiting moment evaluations (line 704); and
  `R̄_u` fixes base-supported moments orthogonal to these evaluations (line 834, "even before
  taking limits");
* `IndepRel`: (4.7) at the grid times (line 715), for a column law and tensors;
* `CycleOutcome`: what one cycle delivers to the stage process (§4.2–§4.6);
* `FinalFits`: what the stage process delivers: (4.4) for the surviving columns (§4.2, §4.7).
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open Heat
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

section Cycle

variable (gr : τ → ℕ) (base : Finset τ) (cs : ℝ) (r jp : ℕ)

/-- `W(z) = U_{j-1}(t_j z)/(a t_j^E)`: the coefficient at `ν` is `R^{E - |ν|} wprev_ν / a`
(`t_{j-1} = R t_j`), and `0` off the monomials of `wprev`. -/
noncomputable def wPoly (wprev : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) (a : ℝ) :
    (τ → ℕ) → ℝ :=
  fun ν => if h : ν ∈ monSet gr base (pG cs r jp) then
    rR (pE cs r) ^ ((pE cs r : ℤ) - mdeg ν) * wprev ⟨ν, h⟩ / a else 0

/-- A column is qualified when `a ≥ T^{-1}` and `a_{j-1} ≤ 2 a` (lines 541–542). -/
def Qualified (a ap : ℝ) : Prop := (pT cs r)⁻¹ ≤ a ∧ ap ≤ 2 * a

open Classical in
/-- The tensors `T_s = Δ_s W` of a qualified column, `0` otherwise (line 600). -/
noncomputable def cycT {old : Finset τ} (wprev : EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (wcur : EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))) (s : ℕ) :
    VT (nV gr base (pE cs r) (pG cs r (jp + 1))) s :=
  if Qualified cs r ‖wcur‖ ‖wprev‖ then
    tensT gr base (g0 (pE cs r) (pG cs r (jp + 1))) (wPoly gr base cs r jp wprev ‖wcur‖) s
  else 0

/-- The hypotheses of one cycle of stage `jp + 1`. -/
def CycleHyps {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → ℝ) (old room : Finset τ)
    (C : ℕ) (p : X → EuclideanSpace ℝ τ)
    (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))) : Prop :=
  (∀ i y, F i y = 1 ∨ F i y = -1) ∧ (Matrix.of F).rank ≤ r ∧
    (∀ v, 1 ≤ gr v) ∧ (∀ v ∈ base, gr v ≤ pG cs r jp) ∧ base ⊆ old ∧ Disjoint room old ∧
    (∀ i, ∀ v ∈ room, p i v = 0) ∧
    (∀ g : ℕ, 1 ≤ g → ((base.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (C * g)) ∧
    (∀ g : ℕ, 1 ≤ g → g ≤ pG cs r (jp + 1) →
      (r : ℝ) ^ ((C + cK (pE cs r)) * g) ≤ (room.filter (gr · = g)).card) ∧
    (∀ x y, IsMinFit gr base (pG cs r jp) (stageZ (ph cs r) (pt cs r jp) p x)
      (stageTgt (pγ cs r) (pt cs r jp) (pE cs r) F x y) (wprev x y)) ∧
    (∀ x y, IsMinFit gr old (pG cs r (jp + 1)) (stageZ (ph cs r) (pt cs r (jp + 1)) p x)
      (stageTgt (pγ cs r) (pt cs r (jp + 1)) (pE cs r) F x y) (wcur x y))

end Cycle

/-- The local variable sets of the rounds (line 625). -/
def LocRel (E : ℕ) (base room : Finset τ) (loc : ℕ → Finset τ) : Prop :=
  loc 0 = base ∧ (∀ e, e < pemax E → loc e ⊆ loc (e + 1)) ∧ loc (pemax E) ⊆ base ∪ room

section Limit

variable {gr : τ → ℕ} {E G : ℕ} {loc : ℕ → Finset τ}

/-- The relations of §4.4 at the anchor `x` in the limit `ρ ↓ 0`, for the limiting points `pq`
at scale `(h, t)`. -/
def LimitRel (base : Finset τ) (h t : ℝ) {X : Type*} (pq : X → EuclideanSpace ℝ τ) (x : X)
    (Rb : RbT gr E G loc) (Pb : PbT gr E G loc) : Prop :=
  (∀ u, 1 ≤ u → u ≤ 2 * dD E → IsSelfAdjoint (Rb u) ∧ ‖Rb u‖ ≤ 1) ∧
    (∀ i f, 1 ≤ i → i ≤ 2 * dD E → f ≤ pemax E → ‖Pb i f‖ ≤ 1 ∧ ‖1 - Pb i f‖ ≤ 1) ∧
    (∀ i f, 1 ≤ i → i ≤ 2 * dD E → f < peu E i →
      ∀ m, ‖(1 - Pb i f) m‖ ≤ ‖Rb i (transfer m)‖) ∧
    (∀ u, 1 ≤ u → u ≤ 2 * dD E → ∀ i,
      Rb u (momEvalV gr (loc (peu E u)) (pbu E G u) (mw u) (stageZ h t pq x i)) = 0) ∧
    (∀ u, 1 ≤ u → u ≤ 2 * dD E → ∀ m : EuclideanSpace ℝ (muT gr E G loc u),
      (∀ ν : muT gr E G loc u, (∃ v, v ∉ base ∧ ν.1 v ≠ 0) → m ν = 0) →
      (∀ i, ⟪m, momEvalV gr (loc (peu E u)) (pbu E G u) (mw u) (stageZ h t pq x i)⟫_ℝ = 0) →
      Rb u m = m)

/-- (4.7) at the grid times: for independent columns of the law `π`, the test of the split
`a + b` on `Z_{a+s'}(t; y)/c₀` and `Z_{b+l'}(t; y')/c₀` has mean square at most `1/k`. -/
def IndepRel (base : Finset τ) (k : ℝ) (Rb : RbT gr E G loc) (Pb : PbT gr E G loc)
    {Y : Type*} [Fintype Y] (π : FinDist Y) (T : Y → ∀ s, VT (nV gr base E G) s) : Prop :=
  ∀ a b s' l' : ℕ, 1 ≤ a → 1 ≤ b → a + s' ≤ dD E → b + l' ≤ dD E → ∀ g : ℕ, g ≤ gridN E →
    ∑ y, ∑ y', π.prob y * π.prob y' *
      ‖testRaw (fU1 base Pb a b) (fU2 base Pb a b) (fLab base Rb a b)
        ((c0 E)⁻¹ • heatZ E (phiMap base Rb) (T y) (a + s') ((g : ℝ) / gridN E))
        ((c0 E)⁻¹ • heatZ E (phiMap base Rb) (T y') (b + l') ((g : ℝ) / gridN E))‖ ^ 2 ≤ k⁻¹

end Limit

/-- **The outcome of one cycle of stage `jp + 1`** (§4.2–§4.6). For every cycle data satisfying
`CycleHyps` and every column law `π x` at every anchor, there are appended coordinates `q`
(supported on `room`, of squared norm at most `karr E · α²` per row) such that at every anchor
`x` some column set `S` (the set of Lemma 4.1, of mass at least `e^{-k ln(1+r)}`) and some
exceptional set (of conditional mass at most `1/4`) have: no column of `S` outside the exceptional
set is good (its new minimal fit `wnew` moves by at most `η a`), qualified and above `2^{-m}`.
This is the contradiction with Proposition 3.1 on a good cycle (lines 571–576, §4.6). -/
def CycleOutcome (cs : ℝ) (r jp : ℕ) {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → ℝ) :
    Prop :=
  ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (base old room : Finset τ) (C : ℕ)
    (p : X → EuclideanSpace ℝ τ) (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))) (π : X → FinDist Y),
    CycleHyps gr base cs r jp F old room C p wprev wcur →
    ∃ q : X → EuclideanSpace ℝ τ, (∀ i v, v ∉ room → q i v = 0) ∧
      (∀ i, ‖q i‖ ^ 2 ≤ karr (pE cs r) * alpha (pk cs r) ^ 2) ∧
      ∀ x, ∃ (S : Set Y) (hS : 0 < (π x).eventMass S) (Exc : Set Y),
        Real.exp (-(pk cs r * Real.log (1 + r))) ≤ (π x).eventMass S ∧
        ((π x).cond S hS).eventMass Exc ≤ 1 / 4 ∧
        ∀ y ∈ S, y ∉ Exc →
          ∀ wnew : EuclideanSpace ℝ (Mon gr (old ∪ room) (pG cs r (jp + 1))),
            IsMinFit gr (old ∪ room) (pG cs r (jp + 1))
              (stageZ (ph cs r) (pt cs r (jp + 1)) (p + q) x)
              (stageTgt (pγ cs r) (pt cs r (jp + 1)) (pE cs r) F x y) wnew →
            ‖transfer (wcur x y) - wnew‖ ≤ eta (pE cs r) * ‖wcur x y‖ →
            ¬ (Qualified cs r ‖wcur x y‖ ‖wprev x y‖ ∧ ((2 : ℝ) ^ pm cs r)⁻¹ < ‖wcur x y‖)

/-- **The final fits** (4.4) (§4.2 line 563 and §4.7): common points `P_i ∈ ℝ^{n₀}` of norm at most
two, with `ln n₀ ≤ k⁵`, and at every anchor a column set of `ν`-mass at least `e^{-k L^{10}}`
whose columns have fits at the final scale `t_m = 1` of norm at most `R^E 2^{1-m}` over the
monomials of grade at most `G_m`. -/
def FinalFits (cs : ℝ) (r : ℕ) {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → ℝ)
    (ν : FinDist Y) : Prop :=
  ∃ (n : ℕ) (gr : Fin n → ℕ) (P : X → EuclideanSpace ℝ (Fin n)),
    1 ≤ n ∧ Real.log n ≤ pk cs r ^ 5 ∧ (∀ v, 1 ≤ gr v) ∧ (∀ i, ‖P i‖ ≤ 2) ∧
    ∀ x, ∃ Es : Finset Y,
      Real.exp (-(pk cs r * lL (pE cs r) ^ 10)) ≤ ∑ y ∈ Es, ν.prob y ∧
      ∀ y ∈ Es, ∃ w : EuclideanSpace ℝ (Mon gr Finset.univ (pG cs r (pm cs r))),
        ‖w‖ ≤ 2 * rR (pE cs r) ^ pE cs r / 2 ^ pm cs r ∧
        ∀ i, ⟪w, evalV gr Finset.univ (pG cs r (pm cs r))
            (Real.sqrt (ph cs r) • (P i - P x))⟫_ℝ = pγ cs r * (F i y - F x y)

end CommunicationComplexity.SubpolyRank.Construct
