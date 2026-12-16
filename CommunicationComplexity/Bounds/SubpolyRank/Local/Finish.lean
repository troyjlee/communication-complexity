import CommunicationComplexity.Bounds.SubpolyRank.Local.Steps
import CommunicationComplexity.Bounds.CubeRootRank.AnchorInterpolation

/-!
# §6.3: clusters, constancy and the rectangle

The end of §6 (l.1306–1316), at the level of matrices, for `Local/Assembly.lean`.

* `cluster_iter`: (6.3) applied in turn at the anchors `x_1, …, x_m` to the available columns
  with their current conditional law, from `ClusterBound`: a set `T` of columns keeping a
  fraction `κ^m` of the mass with `‖J_{x_k,t}(v_y - v_{y'})‖ ≤ δ` on `T` for every `k`.
* `sq_row_le`: for `D = I + Λ ∑_k J_{x_k,t}^* J_{x_k,t}`,
  `(R_i^* u)² ≤ F_i(D) (‖u‖² + Λ m δ²)` when `‖J_{x_k,t} u‖ ≤ δ` for every anchor: the paper's
  `‖D^{-1/2} R_i‖² ≤ F_i(D)` (the `j = 0` term of the potential and the first claim of (6.2)) and
  `‖D^{1/2} u‖² ≤ ‖u‖² + Λ m δ²`, combined by Cauchy–Schwarz (`sq_dotProduct_le_mul_inv`).
* `rect_of_const`: rows constant on a nonempty set of columns give a monochromatic rectangle of
  half their product mass (the majority sign, l.1314).
-/

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

universe v

/-! ### Successive clusters -/

section Clusters

variable {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
  [DecidableEq κ] {Y : Type v} [Fintype Y] [DecidableEq Y]

/-- **Successive clusters** (l.1306–1307). Under the hypotheses of `ClusterBound` at every anchor
(with the bound `‖J_{x,h} v_y‖ ≤ |R|` on the columns `y ∈ E_x`), for every list of anchors `xs`
and every set `T₀` of positive mass inside all their `E_x`, some `T ⊆ T₀` keeps the fraction
`κ^{|xs|}` of the mass, `κ = 1/(300000 (r+1)^s)`, and has `‖J_{x,dh}(v_y - v_{y'})‖ ≤ δ` on `T`
for every anchor. -/
theorem cluster_iter (hCB : ClusterBound.{v}) {z : P → EuclideanSpace ℝ ι}
    (hz : Function.Injective z) (S : Matrix P κ ℝ) (vv : Y → κ → ℝ)
    (hsign : ∀ i y, (S *ᵥ vv y) i = 1 ∨ (S *ᵥ vv y) i = -1) (ν : FinDist Y) (E : P → Finset Y)
    {h : ℝ} {d : ℕ} {R δ : ℝ} {s : ℕ} (hh : 0 < h) (hd : Odd d) (hδ : 0 < δ)
    (hmk : 8 * (Fintype.card κ : ℝ) * (1 / 16 : ℝ) ^ d ≤ δ ^ 2)
    (hs : (Real.exp 1 - 1) * (16 * d * R ^ 2) + Real.log 2000 ≤ s)
    (hfit : ∀ x, ∀ y ∈ E x, vv y ⬝ᵥ (qmat h z S x *ᵥ vv y) ≤ R ^ 2) :
    ∀ (xs : List P) (T₀ : Finset Y), 0 < ∑ y ∈ T₀, ν.prob y → (∀ x ∈ xs, T₀ ⊆ E x) →
      ∃ T ⊆ T₀, (1 / (300000 * ((Fintype.card κ : ℝ) + 1) ^ s)) ^ xs.length *
          ∑ y ∈ T₀, ν.prob y ≤ ∑ y ∈ T, ν.prob y ∧
        ∀ x ∈ xs, ∀ y ∈ T, ∀ y' ∈ T,
          (vv y - vv y') ⬝ᵥ (qmat (d * h) z S x *ᵥ (vv y - vv y')) ≤ δ ^ 2 := by
  set κc : ℝ := 1 / (300000 * ((Fintype.card κ : ℝ) + 1) ^ s) with hκc
  intro xs
  induction xs with
  | nil =>
      intro T₀ _ _
      exact ⟨T₀, subset_rfl, by simp, by simp⟩
  | cons x xs ih =>
      intro T₀ hT₀ hsub
      set mT := ∑ y ∈ T₀, ν.prob y with hmT
      set q : Y → ℝ := fun y => if y ∈ T₀ then ν.prob y / mT else 0 with hq
      have hq0 : ∀ y, 0 ≤ q y := fun y => by
        simp only [hq]
        split_ifs
        · exact div_nonneg (ν.nonneg y) hT₀.le
        · exact le_rfl
      have hqsum : ∑ y, q y = 1 := by
        simp only [hq]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
          div_self hT₀.ne']
      have hqT : ∀ y, q y ≠ 0 → y ∈ T₀ := fun y hy => by
        by_contra h
        simp [hq, h] at hy
      have hxE : T₀ ⊆ E x := hsub x (List.mem_cons_self ..)
      obtain ⟨T₁, hT₁q, hT₁m, hT₁c⟩ := hCB z hz S vv hsign x h d R δ s hh hd hδ hmk hs q
        ⟨hq0, hqsum⟩ fun y hy => hfit x y (hxE (hqT y hy))
      have hT₁sub : T₁ ⊆ T₀ := fun y hy => hqT y (hT₁q y hy)
      have hT₁mass : κc * mT ≤ ∑ y ∈ T₁, ν.prob y := by
        have : ∑ y ∈ T₁, q y = (∑ y ∈ T₁, ν.prob y) / mT := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun y hy => by simp [hq, hT₁sub hy]
        rw [this, le_div_iff₀ hT₀] at hT₁m
        linarith
      have hκpos : 0 < κc := by positivity
      have hT₁pos : 0 < ∑ y ∈ T₁, ν.prob y := lt_of_lt_of_le (by positivity) hT₁mass
      obtain ⟨T, hTsub, hTmass, hTc⟩ := ih T₁ hT₁pos fun x' hx' =>
        hT₁sub.trans (hsub x' (List.mem_cons_of_mem _ hx'))
      refine ⟨T, hTsub.trans hT₁sub, ?_, ?_⟩
      · rw [List.length_cons, pow_succ, mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left hT₁mass (by positivity)) hTmass
      · intro x' hx' y hy y' hy'
        rcases List.mem_cons.1 hx' with rfl | hx'
        · exact hT₁c y (hTsub hy) y' (hTsub hy')
        · exact hTc x' hx' y hy y' hy'

end Clusters

/-! ### Constancy -/

section Constancy

variable {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
  [DecidableEq κ]

omit [Fintype P] [DecidableEq P] [DecidableEq κ] in
theorem trace_vecMulVec_mul (s : κ → ℝ) (M : Matrix κ κ ℝ) :
    (vecMulVec s s * M).trace = s ⬝ᵥ (M *ᵥ s) := by
  simp only [Matrix.trace, diag_apply, mul_apply, vecMulVec_apply, dotProduct, mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `R_i^* D⁻¹ R_i ≤ F_i(D)`: the `j = 0` term of the potential, with
`R_i R_i^* ⪯ J_{i,2t}^* J_{i,2t}`
(the first claim of (6.2)). -/
theorem row_inv_le_pot {z : P → EuclideanSpace ℝ ι} (hz : Function.Injective z)
    (S : Matrix P κ ℝ) {t : ℝ} {l : ℕ} (ht : 0 < t) (hl : 1 ≤ l) {D : Matrix κ κ ℝ}
    (hD : 1 ≤ D) (i : P) : S i ⬝ᵥ (D⁻¹ *ᵥ S i) ≤ pot t l z S D i := by
  have ha : 0 < scale t l 0 := by
    rw [scale]
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    simp only [CharP.cast_eq_zero, add_zero]
    positivity
  have hle : vecMulVec (S i) (S i) ≤ qmat (scale t l 0) z S i := by
    refine le_of_forall_dotProduct_mulVec_le (isHermitian_vecMulVec_self _)
      (qmat_posSemidef _ z S i).1 fun c => ?_
    rw [dotProduct_vecMulVec_mulVec]
    have := sq_le_dotProduct_qmat ha hz S i c
    rwa [dotProduct_comm, show S i ⬝ᵥ c = (S *ᵥ c) i from rfl]
  have htr := trace_mul_nonneg_of_posSemidef (Matrix.le_iff.1 hle) (inv_posSemidef_of_one_le hD)
  rw [Matrix.sub_mul, Matrix.trace_sub, trace_vecMulVec_mul] at htr
  have h0 : (qmat (scale t l 0) z S i * D⁻¹).trace ≤ pot t l z S D i := by
    rw [pot]
    have hmem : 0 ∈ Finset.range l := Finset.mem_range.2 (by omega)
    have := Finset.single_le_sum (f := fun j => (1 / 2 : ℝ) ^ j *
      (qmat (scale t l j) z S i * D⁻¹).trace)
      (fun j _ => mul_nonneg (by positivity) (trace_qmat_mul_inv_nonneg _ z S hD i)) hmem
    simpa using this
  linarith

omit [Fintype P] [DecidableEq P] in
theorem dotProduct_stateD (Λ t : ℝ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ)
    [Fintype P] [DecidableEq P] (u : κ → ℝ) (xs : List P) :
    u ⬝ᵥ (stateD Λ t z S xs *ᵥ u) =
      u ⬝ᵥ u + Λ * (xs.map fun x => u ⬝ᵥ (qmat t z S x *ᵥ u)).sum := by
  induction xs with
  | nil => simp [stateD]
  | cons x xs ih =>
      rw [stateD_cons, add_mulVec, dotProduct_add, ih, smul_mulVec, dotProduct_smul,
        List.map_cons, List.sum_cons, smul_eq_mul]
      ring

/-- **Constancy** (l.1308–1313): `(R_i^* u)² ≤ F_i(D) (‖u‖² + Λ |xs| δ²)` for
`D = I + Λ ∑_{x ∈ xs} J_{x,t}^* J_{x,t}`, when `‖J_{x,t} u‖ ≤ δ` at every anchor. -/
theorem sq_row_le {z : P → EuclideanSpace ℝ ι} (hz : Function.Injective z) (S : Matrix P κ ℝ)
    {t Λ : ℝ} {l : ℕ} (ht : 0 < t) (hl : 1 ≤ l) (hΛ : 0 ≤ Λ) (xs : List P) (i : P)
    (u : κ → ℝ) {δ : ℝ} (hu : ∀ x ∈ xs, u ⬝ᵥ (qmat t z S x *ᵥ u) ≤ δ ^ 2) :
    (S *ᵥ u) i ^ 2 ≤ pot t l z S (stateD Λ t z S xs) i * (u ⬝ᵥ u + Λ * xs.length * δ ^ 2) := by
  have hD := one_le_stateD hΛ t z S xs
  have hcs := sq_dotProduct_le_mul_inv (posDef_of_one_le hD) u (S i)
  have h1 : u ⬝ᵥ (stateD Λ t z S xs *ᵥ u) ≤ u ⬝ᵥ u + Λ * xs.length * δ ^ 2 := by
    rw [dotProduct_stateD, mul_assoc]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hΛ) _
    have : ∀ ys : List P, (∀ x ∈ ys, u ⬝ᵥ (qmat t z S x *ᵥ u) ≤ δ ^ 2) →
        (ys.map fun x => u ⬝ᵥ (qmat t z S x *ᵥ u)).sum ≤ ys.length * δ ^ 2 := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ih =>
          intro hys
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul,
            add_comm (_ * _)]
          exact add_le_add (hys y (List.mem_cons_self ..))
            (ih fun x hx => hys x (List.mem_cons_of_mem _ hx))
    exact this xs hu
  have h2 := row_inv_le_pot hz S ht hl hD i
  have hS : (S *ᵥ u) i = u ⬝ᵥ S i := by rw [dotProduct_comm]; rfl
  have hq0 : 0 ≤ u ⬝ᵥ (stateD Λ t z S xs *ᵥ u) := by
    have := (posDef_of_one_le hD).posSemidef.dotProduct_mulVec_nonneg u
    simpa using this
  have hp0 : 0 ≤ S i ⬝ᵥ ((stateD Λ t z S xs)⁻¹ *ᵥ S i) := by
    have := (inv_posSemidef_of_one_le hD).dotProduct_mulVec_nonneg (S i)
    simpa using this
  rw [hS]
  calc (u ⬝ᵥ S i) ^ 2 ≤ u ⬝ᵥ (stateD Λ t z S xs *ᵥ u) *
        (S i ⬝ᵥ ((stateD Λ t z S xs)⁻¹ *ᵥ S i)) := hcs
    _ ≤ (u ⬝ᵥ u + Λ * xs.length * δ ^ 2) * pot t l z S (stateD Λ t z S xs) i :=
        mul_le_mul h1 h2 hp0 (hq0.trans h1)
    _ = _ := mul_comm _ _

end Constancy

/-! ### The rectangle -/

/-- **The majority sign** (l.1314). Rows `A` constant on a nonempty set `T` of columns give a
monochromatic rectangle of mass at least `μ(A) ν(T)/2`. -/
theorem rect_of_const {P : Type*} {Y : Type*} [Fintype P] [Fintype Y] (f : P → Y → Bool)
    (μ : FinDist P) (ν : FinDist Y) (A : Finset P) (T : Finset Y) (hT : T.Nonempty)
    (hconst : ∀ i ∈ A, ∀ y ∈ T, ∀ y' ∈ T, f i y = f i y') :
    HasWeightedMonoRect f μ ν ((∑ i ∈ A, μ.prob i) * (∑ y ∈ T, ν.prob y) / 2) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hT
  have hsplit : ∑ i ∈ A, μ.prob i = ∑ i ∈ A.filter (fun i => f i y₀ = true), μ.prob i +
      ∑ i ∈ A.filter (fun i => ¬ f i y₀ = true), μ.prob i :=
    (Finset.sum_filter_add_sum_filter_not A _ _).symm
  obtain ⟨b, hb⟩ : ∃ b : Bool, (∑ i ∈ A, μ.prob i) / 2 ≤
      ∑ i ∈ A.filter (fun i => f i y₀ = b), μ.prob i := by
    by_contra hne
    push Not at hne
    have h1 := hne true
    have h2 := hne false
    simp only [Bool.not_eq_true] at hsplit
    linarith
  refine ⟨↑(A.filter fun i => f i y₀ = b), ↑T, b, ?_, ?_⟩
  · intro i hi y hy _
    rw [Finset.coe_filter] at hi
    simp only [Problem.total_value]
    rw [hconst i hi.1 y hy y₀ hy₀]
    exact hi.2
  · rw [FinDist.eventMass_coe_finset, FinDist.eventMass_coe_finset]
    have hT0 : 0 ≤ ∑ y ∈ T, ν.prob y := Finset.sum_nonneg fun y _ => ν.nonneg y
    calc (∑ i ∈ A, μ.prob i) * (∑ y ∈ T, ν.prob y) / 2
        = (∑ i ∈ A, μ.prob i) / 2 * ∑ y ∈ T, ν.prob y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb hT0

end CommunicationComplexity.SubpolyRank.Local
