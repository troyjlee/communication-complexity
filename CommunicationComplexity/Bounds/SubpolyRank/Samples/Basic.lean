import CommunicationComplexity.Bounds.SubpolyRank.Interfaces
import CommunicationComplexity.Bounds.CubeRootRank.SupportChange

/-!
# Lemma 4.1 (two samples): the objects of the proof

Definitions shared by the files of `Samples/`, which formalize Luo's Lemma 4.1 (§5 of
*A Subpolynomial Bound for the Log-Rank Problem*, Hexagon 2612.02635v1). All vectors are real
functions on finite index types and all operators are real matrices; the Euclidean spaces of the
pin `TwoSamples` are translated into this form in `Samples/Assembly.lean`.

* `quad M x = x^T M x`, and `IsContr M`: `0 ⪯ M ⪯ I`. A linear contraction `Q` enters only
  through its Gram matrix `M = Q^T Q` (§5 applies the contractions only through `‖Q x‖²`).
* `tv a b`: the tensor `(a ⊗ b)(p, q) = a_p b_q`.
* `Regular p v K`: the paper's inequality (5.1) for the law `p` and the list `v`: for every
  further event `B` of conditional cost `b = -ln p(B)` and every `0 ⪯ M ⪯ I`,
  `E_B[v^T M v] ≤ 2 E[v^T M v] + 2 (1 + b) / K`.
* `MgfBound p v K`: the exponential moment of (5.2): for every `0 ⪯ M ⪯ I` on the tensor square
  with independent mean `E_{i,j}[g] ≤ 1/K`, `g(i, j) = (v_i ⊗ v_j)^T M (v_i ⊗ v_j)`, one has
  `E_{i,j}[e^{K g / 64}] ≤ 2`.
* `dl κ = κ^{-1/128}`, the paper's `δ` (§5.2).
* `IsWitness δ P ξ υ C`: the witness (5.3) of one label: unit vectors `ξ`, `υ` and a matrix
  `C` with `C υ = ξ`, `C^T ξ = υ`, operator norm at most one, `‖C‖_HS² ≤ δ⁻¹` and
  `P vec(C) = vec(C)`.
* `pairResp P ξ υ = ‖P (ξ ⊗ υ)‖²`, the paper's `f(i, j)`, and `MomentBound`: the moment bound
  (5.4), `E_{π,π} f^l ≤ 2 δ^{-2} l! (64 δ^{-4} / κ)^l` for `l ≥ 1`.
* `Core κ N`: the data that §5.2 hands to §§5.3–5.5: a law `π` on labels, two finite index types
  with `|α| |β| ≤ N²` (the two spectral spaces), an orthogonal projection `P` on `ℝ^{α × β}`, and
  for each label of positive mass a witness (5.3), with the moment bound (5.4).
-/

namespace CommunicationComplexity.SubpolyRank.Samples

open Matrix

/-- The quadratic form `x^T M x`. -/
def quad {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) (x : κ → ℝ) : ℝ := x ⬝ᵥ M *ᵥ x

theorem quad_def {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    quad M x = x ⬝ᵥ M *ᵥ x := rfl

/-- `0 ⪯ M ⪯ I`. -/
def IsContr {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) : Prop :=
  M.PosSemidef ∧ (1 - M).PosSemidef

theorem isContr_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) :
    IsContr M ↔ M.PosSemidef ∧ (1 - M).PosSemidef := Iff.rfl

/-- The tensor `(a ⊗ b)(p, q) = a_p b_q`. -/
def tv {α β : Type*} (a : α → ℝ) (b : β → ℝ) : α × β → ℝ := fun q => a q.1 * b q.2

theorem tv_apply {α β : Type*} (a : α → ℝ) (b : β → ℝ) (q : α × β) : tv a b q = a q.1 * b q.2 :=
  rfl

section Defs

variable {Y κ : Type*} [Fintype Y] [Fintype κ] [DecidableEq κ]

/-- **(5.1)**, the regularity of a law: for every further event `B` of positive mass, with
conditional cost `b = -ln p(B)`, and every `0 ⪯ M ⪯ I`,
`E_{p(·|B)}[v^T M v] ≤ 2 E_p[v^T M v] + 2 (1 + b) / K`. -/
def Regular (p : FinDist Y) (v : Y → κ → ℝ) (K : ℝ) : Prop :=
  ∀ (B : Set Y) (hB : 0 < p.eventMass B) (M : Matrix κ κ ℝ), IsContr M →
    ∑ y, (p.cond B hB).prob y * quad M (v y) ≤
      2 * ∑ y, p.prob y * quad M (v y) + 2 * (1 - Real.log (p.eventMass B)) / K

theorem regular_iff (p : FinDist Y) (v : Y → κ → ℝ) (K : ℝ) :
    Regular p v K ↔
      ∀ (B : Set Y) (hB : 0 < p.eventMass B) (M : Matrix κ κ ℝ), IsContr M →
        ∑ y, (p.cond B hB).prob y * quad M (v y) ≤
          2 * ∑ y, p.prob y * quad M (v y) + 2 * (1 - Real.log (p.eventMass B)) / K :=
  Iff.rfl

/-- **(5.2)**, the exponential moment: for every `0 ⪯ M ⪯ I` on the tensor square whose
response `g(i, j) = (v_i ⊗ v_j)^T M (v_i ⊗ v_j)` has independent mean at most `1/K`,
`E_{i,j}[exp(K g(i, j) / 64)] ≤ 2`, the indices independent under `p`. -/
def MgfBound (p : FinDist Y) (v : Y → κ → ℝ) (K : ℝ) : Prop :=
  ∀ M : Matrix (κ × κ) (κ × κ) ℝ, IsContr M →
    ∑ y, ∑ y', p.prob y * p.prob y' * quad M (tv (v y) (v y')) ≤ K⁻¹ →
    ∑ y, ∑ y', p.prob y * p.prob y' * Real.exp (K * quad M (tv (v y) (v y')) / 64) ≤ 2

theorem mgfBound_iff (p : FinDist Y) (v : Y → κ → ℝ) (K : ℝ) :
    MgfBound p v K ↔
      ∀ M : Matrix (κ × κ) (κ × κ) ℝ, IsContr M →
        ∑ y, ∑ y', p.prob y * p.prob y' * quad M (tv (v y) (v y')) ≤ K⁻¹ →
        ∑ y, ∑ y', p.prob y * p.prob y' * Real.exp (K * quad M (tv (v y) (v y')) / 64) ≤ 2 :=
  Iff.rfl

end Defs

/-- `δ = κ^{-1/128}` (§5.2). -/
noncomputable def dl (κ : ℝ) : ℝ := κ ^ (-(1 / 128 : ℝ))

theorem dl_def (κ : ℝ) : dl κ = κ ^ (-(1 / 128 : ℝ)) := rfl

section Witness

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **(5.3)**, the witness of one label: `ξ`, `υ` are unit vectors, `C υ = ξ`, `C^T ξ = υ`,
`‖C‖_op ≤ 1`, `‖C‖_HS² ≤ δ⁻¹`, and `P vec(C) = vec(C)` with `vec(C)(a, b) = C_{ab}`. -/
structure IsWitness (δ : ℝ) (P : Matrix (α × β) (α × β) ℝ) (ξ : α → ℝ) (υ : β → ℝ)
    (C : Matrix α β ℝ) : Prop where
  xi_unit : ξ ⬝ᵥ ξ = 1
  ups_unit : υ ⬝ᵥ υ = 1
  map_ups : C *ᵥ υ = ξ
  map_xi : Cᵀ *ᵥ ξ = υ
  op_le : ∀ x : β → ℝ, (C *ᵥ x) ⬝ᵥ (C *ᵥ x) ≤ x ⬝ᵥ x
  frob_le : ∑ a, ∑ b, C a b ^ 2 ≤ δ⁻¹
  proj : P *ᵥ (fun q => C q.1 q.2) = fun q => C q.1 q.2

/-- `f(i, j) = ‖P (ξ_i ⊗ υ_j)‖²`. -/
def pairResp (P : Matrix (α × β) (α × β) ℝ) (ξ : α → ℝ) (υ : β → ℝ) : ℝ :=
  (P *ᵥ tv ξ υ) ⬝ᵥ (P *ᵥ tv ξ υ)

theorem pairResp_def (P : Matrix (α × β) (α × β) ℝ) (ξ : α → ℝ) (υ : β → ℝ) :
    pairResp P ξ υ = (P *ᵥ tv ξ υ) ⬝ᵥ (P *ᵥ tv ξ υ) := rfl

/-- **(5.4)**, the moment bound: `E_{π,π} f(i, j)^l ≤ 2 δ^{-2} l! (64 δ^{-4} / κ)^l` for every
`l ≥ 1`, with `δ = κ^{-1/128}`. -/
def MomentBound {Z : Type*} [Fintype Z] (κ : ℝ) (π : FinDist Z) (P : Matrix (α × β) (α × β) ℝ)
    (ξ : Z → α → ℝ) (υ : Z → β → ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l →
    ∑ i, ∑ j, π.prob i * π.prob j * pairResp P (ξ i) (υ j) ^ l ≤
      2 * (dl κ ^ 2)⁻¹ * l.factorial * (64 * (dl κ ^ 4)⁻¹ / κ) ^ l

theorem momentBound_iff {Z : Type*} [Fintype Z] (κ : ℝ) (π : FinDist Z)
    (P : Matrix (α × β) (α × β) ℝ) (ξ : Z → α → ℝ) (υ : Z → β → ℝ) :
    MomentBound κ π P ξ υ ↔
      ∀ l : ℕ, 1 ≤ l →
        ∑ i, ∑ j, π.prob i * π.prob j * pairResp P (ξ i) (υ j) ^ l ≤
          2 * (dl κ ^ 2)⁻¹ * l.factorial * (64 * (dl κ ^ 4)⁻¹ / κ) ^ l :=
  Iff.rfl

end Witness

/-- The data that §5.2 hands to §§5.3–5.5 (the paper's `π`, `P`, `ξ_i`, `υ_i`, `C_i`): a law
`π` on labels, the two spectral spaces as coordinate spaces `ℝ^α`, `ℝ^β` with
`|α| |β| ≤ N²`, an orthogonal projection `P` on `ℝ^{α × β}`, a witness (5.3) for every label
of positive mass, and the moment bound (5.4). -/
structure Core (κ N : ℝ) where
  /-- The labels. -/
  Z : Type
  [finZ : Fintype Z]
  /-- The law `π` on the labels. -/
  π : FinDist Z
  /-- Coordinates of the first spectral space. -/
  α : Type
  /-- Coordinates of the second spectral space. -/
  β : Type
  [finα : Fintype α]
  [finβ : Fintype β]
  [decα : DecidableEq α]
  [decβ : DecidableEq β]
  card_le : (Fintype.card α * Fintype.card β : ℝ) ≤ N ^ 2
  /-- The projection `P`. -/
  P : Matrix (α × β) (α × β) ℝ
  P_symm : Pᵀ = P
  P_idem : P * P = P
  /-- The left singular vectors `ξ_i`. -/
  ξ : Z → α → ℝ
  /-- The right singular vectors `υ_i`. -/
  υ : Z → β → ℝ
  /-- The normalized matrices `C_i`. -/
  C : Z → Matrix α β ℝ
  witness : ∀ i, 0 < π.prob i → IsWitness (dl κ) P (ξ i) (υ i) (C i)
  moment : MomentBound κ π P ξ υ

attribute [instance] Core.finZ Core.finα Core.finβ Core.decα Core.decβ

end CommunicationComplexity.SubpolyRank.Samples
