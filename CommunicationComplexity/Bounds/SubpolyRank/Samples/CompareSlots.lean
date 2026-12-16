import CommunicationComplexity.Bounds.SubpolyRank.Samples.CompareGram

/-!
# §5.5 (comparing the two experiments): tensors over the `2t` slots

The space of §§5.3–5.5 of Luo's *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon
2612.02635v1) is `(W^{⊗t}) ⊗ (W^{⊗t})`, `W = ℝ^{α × β}`, with coordinates
`κ = (κ₁, κ₂) ∈ (Fin t → α × β) × (Fin t → α × β)`. Slot `r` of the pair is `(κ₁ r, κ₂ r)`.

* `slotVec`, `slotMat`: product vectors and matrices over the `t` slot pairs; `slotMat_mulVec`
  and `dot_slotVec` factor `A v` and `⟨u, v⟩` over the slots (`sum_prod_slots`).
* `crossP P`: `P` applied between the first index of a group-one slot and the second index of
  the paired group-two slot (paper line 989), a contraction for an orthogonal projection `P`
  (`dot_crossP_le`), acting on separated vectors by `crossP_mulVec_sep`.
* `aMat l P`: the paper's `A` (line 990), `crossP P` on the first `l` slot pairs; `qvec` is a
  product vector (`qvec_eq_slotVec`) fixed by `A` (`aMat_mulVec_qvec`), with `⟨q, w⟩ = 1` and
  `‖q‖² ≤ ‖C‖_HS^{2l}` (the first two assertions of (5.5), line 995).
* `symmMat t`: the matrix of the symmetrizer `Π = symmT t` (`symmMat_mulVec`), which is
  self-adjoint (`dot_symmT`) and fixes `w = z^{⊗2t}` (`symmT_wvec`).
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Compare

open Matrix

section SlotSums

variable {t : ℕ}

/-- A product over slot pairs sums slot by slot. -/
theorem sum_prod_slots {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂] (F : Fin t → Y₁ × Y₂ → ℝ) :
    ∑ κ : (Fin t → Y₁) × (Fin t → Y₂), ∏ r, F r (κ.1 r, κ.2 r) = ∏ r, ∑ y, F r y := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm _ _ fun κ => rfl

variable {Y : Type*}

/-- The product vector `(slotVec v)(κ) = ∏_r v_r(κ₁ r, κ₂ r)`. -/
def slotVec (v : Fin t → Y × Y → ℝ) : (Fin t → Y) × (Fin t → Y) → ℝ :=
  fun κ => ∏ r, v r (κ.1 r, κ.2 r)

theorem slotVec_apply (v : Fin t → Y × Y → ℝ) (κ : (Fin t → Y) × (Fin t → Y)) :
    slotVec v κ = ∏ r, v r (κ.1 r, κ.2 r) := rfl

/-- The product matrix `(slotMat A)(κ, κ') = ∏_r A_r((κ₁ r, κ₂ r), (κ'₁ r, κ'₂ r))`. -/
def slotMat (A : Fin t → Matrix (Y × Y) (Y × Y) ℝ) :
    Matrix ((Fin t → Y) × (Fin t → Y)) ((Fin t → Y) × (Fin t → Y)) ℝ :=
  Matrix.of fun κ κ' => ∏ r, A r (κ.1 r, κ.2 r) (κ'.1 r, κ'.2 r)

theorem slotMat_apply (A : Fin t → Matrix (Y × Y) (Y × Y) ℝ)
    (κ κ' : (Fin t → Y) × (Fin t → Y)) :
    slotMat A κ κ' = ∏ r, A r (κ.1 r, κ.2 r) (κ'.1 r, κ'.2 r) := rfl

variable [Fintype Y]

theorem slotMat_mulVec (A : Fin t → Matrix (Y × Y) (Y × Y) ℝ) (v : Fin t → Y × Y → ℝ) :
    slotMat A *ᵥ slotVec v = slotVec fun r => A r *ᵥ v r := by
  ext κ
  simp only [mulVec, dotProduct, slotMat_apply, slotVec_apply, ← Finset.prod_mul_distrib]
  exact sum_prod_slots fun r y => A r (κ.1 r, κ.2 r) y * v r y

theorem dot_slotVec (u v : Fin t → Y × Y → ℝ) :
    slotVec u ⬝ᵥ slotVec v = ∏ r, u r ⬝ᵥ v r := by
  simp only [dotProduct, slotVec_apply, ← Finset.prod_mul_distrib]
  exact sum_prod_slots fun r y => u r y * v r y

omit [Fintype Y] in
theorem transpose_slotMat {A : Fin t → Matrix (Y × Y) (Y × Y) ℝ} (hA : ∀ r, (A r)ᵀ = A r) :
    (slotMat A)ᵀ = slotMat A := by
  ext κ κ'
  simp only [transpose_apply, slotMat_apply]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [← hA r, transpose_apply, hA r]

end SlotSums

section Tensor

variable {α β : Type*} [Fintype α] [Fintype β]

/-- `⟨a ⊗ b, c ⊗ d⟩ = ⟨a, c⟩ ⟨b, d⟩`. -/
theorem dot_tv (a c : α → ℝ) (b d : β → ℝ) : tv a b ⬝ᵥ tv c d = (a ⬝ᵥ c) * (b ⬝ᵥ d) := by
  simp only [dotProduct, tv_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- `‖ξ ⊗ υ‖ = 1` for unit `ξ`, `υ`. -/
theorem dot_tv_self {a : α → ℝ} {b : β → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    tv a b ⬝ᵥ tv a b = 1 := by
  rw [dot_tv, ha, hb, one_mul]

/-- `ψ((a₁, b₁), (a₂, b₂)) = ((a₁, b₂), (b₁, a₂))`: the tested pair of a slot first. -/
def crossEquiv (α β : Type*) : (α × β) × (α × β) ≃ (α × β) × (β × α) where
  toFun y := ((y.1.1, y.2.2), (y.1.2, y.2.1))
  invFun u := ((u.1.1, u.2.1), (u.2.2, u.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Summing over a slot pair through `ψ`. -/
theorem sum_crossEquiv (f : (α × β) × (α × β) → ℝ) :
    ∑ y, f y = ∑ u : (α × β) × (β × α), f ((u.1.1, u.2.1), (u.2.2, u.1.2)) :=
  Fintype.sum_equiv (crossEquiv α β) _ _ fun _ => rfl

/-- A separated sum over a slot pair. -/
theorem sum_sep (F : α × β → ℝ) (G : β × α → ℝ) :
    ∑ y : (α × β) × (α × β), F (y.1.1, y.2.2) * G (y.1.2, y.2.1) = (∑ u, F u) * ∑ v, G v := by
  rw [sum_crossEquiv, Fintype.sum_prod_type, Fintype.sum_mul_sum]

/-- A separated vector on a slot pair: `X` on the tested pair `(a₁, b₂)`, `b` on `b₁`, `c` on `a₂`. -/
def sep (X : α × β → ℝ) (b : β → ℝ) (c : α → ℝ) : (α × β) × (α × β) → ℝ :=
  fun y => X (y.1.1, y.2.2) * b y.1.2 * c y.2.1

omit [Fintype α] [Fintype β] in
theorem sep_apply (X : α × β → ℝ) (b : β → ℝ) (c : α → ℝ) (y : (α × β) × (α × β)) :
    sep X b c y = X (y.1.1, y.2.2) * b y.1.2 * c y.2.1 := rfl

theorem dot_sep (X X' : α × β → ℝ) (b b' : β → ℝ) (c c' : α → ℝ) :
    sep X b c ⬝ᵥ sep X' b' c' = (X ⬝ᵥ X') * ((b ⬝ᵥ b') * (c ⬝ᵥ c')) := by
  have hs : ∑ y : (α × β) × (α × β), X (y.1.1, y.2.2) * X' (y.1.1, y.2.2) *
      (b y.1.2 * b' y.1.2 * (c y.2.1 * c' y.2.1)) =
      (∑ u, X u * X' u) * ∑ v : β × α, b v.1 * b' v.1 * (c v.2 * c' v.2) :=
    sum_sep (fun u => X u * X' u) (fun v => b v.1 * b' v.1 * (c v.2 * c' v.2))
  rw [dotProduct]
  refine (Finset.sum_congr rfl fun y _ => by simp only [sep_apply]; ring).trans (hs.trans ?_)
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_mul_sum]

variable [DecidableEq α] [DecidableEq β]

/-- `P` applied between the first index of a group-one slot and the second index of the paired
group-two slot, the identity on the other two indices. -/
def crossP (P : Matrix (α × β) (α × β) ℝ) : Matrix ((α × β) × (α × β)) ((α × β) × (α × β)) ℝ :=
  Matrix.of fun y y' => P (y.1.1, y.2.2) (y'.1.1, y'.2.2) *
    if (y.1.2, y.2.1) = (y'.1.2, y'.2.1) then 1 else 0

omit [Fintype α] [Fintype β] in
theorem crossP_apply (P : Matrix (α × β) (α × β) ℝ) (y y' : (α × β) × (α × β)) :
    crossP P y y' = P (y.1.1, y.2.2) (y'.1.1, y'.2.2) *
      if (y.1.2, y.2.1) = (y'.1.2, y'.2.1) then 1 else 0 := rfl

theorem crossP_mulVec (P : Matrix (α × β) (α × β) ℝ) (v : (α × β) × (α × β) → ℝ)
    (y : (α × β) × (α × β)) :
    (crossP P *ᵥ v) y = ∑ u : α × β, P (y.1.1, y.2.2) u * v ((u.1, y.1.2), (y.2.1, u.2)) := by
  rw [mulVec, dotProduct, sum_crossEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [crossP_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

omit [Fintype α] [Fintype β] in
theorem transpose_crossP {P : Matrix (α × β) (α × β) ℝ} (hP : Pᵀ = P) :
    (crossP P)ᵀ = crossP P := by
  have hPs : ∀ a b, P a b = P b a := fun a b => congrFun (congrFun hP b) a
  ext y y'
  rw [transpose_apply, crossP_apply, crossP_apply, hPs]
  congr 1
  exact if_congr eq_comm rfl rfl

/-- `crossP P` is a contraction when `P` is an orthogonal projection. -/
theorem dot_crossP_le {P : Matrix (α × β) (α × β) ℝ} (hs : Pᵀ = P) (hi : P * P = P)
    (v : (α × β) × (α × β) → ℝ) : (crossP P *ᵥ v) ⬝ᵥ (crossP P *ᵥ v) ≤ v ⬝ᵥ v := by
  let vs : β × α → α × β → ℝ := fun u₂ u₁ => v ((u₁.1, u₂.1), (u₂.2, u₁.2))
  have h1 : (crossP P *ᵥ v) ⬝ᵥ (crossP P *ᵥ v) = ∑ u₂, (P *ᵥ vs u₂) ⬝ᵥ (P *ᵥ vs u₂) := by
    rw [dotProduct, sum_crossEquiv, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    rw [dotProduct]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [crossP_mulVec]
    rfl
  have h2 : v ⬝ᵥ v = ∑ u₂, vs u₂ ⬝ᵥ vs u₂ := by
    rw [dotProduct, sum_crossEquiv, Fintype.sum_prod_type_right]
    rfl
  rw [h1, h2]
  exact Finset.sum_le_sum fun u₂ _ => dot_mulVec_le_of_proj hs hi (vs u₂)

theorem crossP_mulVec_sep (P : Matrix (α × β) (α × β) ℝ) (X : α × β → ℝ) (b : β → ℝ)
    (c : α → ℝ) : crossP P *ᵥ sep X b c = sep (P *ᵥ X) b c := by
  ext y
  rw [crossP_mulVec, sep_apply, mulVec, dotProduct, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sep_apply]
  ring

end Tensor

section WVec

variable {W : Type*} {t : ℕ}

/-- The tensor `w = z^{⊗2t}` on the two groups of `t` slots. -/
def wvec (t : ℕ) (z : W → ℝ) : (Fin t → W) × (Fin t → W) → ℝ :=
  fun κ => tpowv t z κ.1 * tpowv t z κ.2

theorem wvec_eq_slotVec (z : W → ℝ) : wvec t z = slotVec fun _ => tv z z := by
  ext κ
  simp only [wvec, tpowv_apply, slotVec_apply, tv_apply, Finset.prod_mul_distrib]

end WVec

section Witness

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {t : ℕ}

/-- The slots of the paper's `q_i`: on a tested slot pair (`r < l`) the separated vector
`vec(C)` on `(a₁, b₂)`, `υ` on `b₁`, `ξ` on `a₂`; otherwise `(ξ ⊗ υ) ⊗ (ξ ⊗ υ)`. -/
def qslot (l : ℕ) (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ) (r : Fin t) :
    (α × β) × (α × β) → ℝ :=
  fun y => if (r : ℕ) < l then C y.1.1 y.2.2 * υ y.1.2 * ξ y.2.1
    else ξ y.1.1 * υ y.1.2 * (ξ y.2.1 * υ y.2.2)

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem qvec_eq_slotVec (l : ℕ) (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ) :
    qvec t l ξ υ C = slotVec (qslot l ξ υ C) := rfl

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem qslot_lt {l : ℕ} (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ) {r : Fin t}
    (hr : (r : ℕ) < l) : qslot l ξ υ C r = sep (fun u => C u.1 u.2) υ ξ := by
  ext y
  simp only [qslot, ite_eq_left hr, sep_apply]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem qslot_ge {l : ℕ} (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ) {r : Fin t}
    (hr : ¬ (r : ℕ) < l) : qslot l ξ υ C r = tv (tv ξ υ) (tv ξ υ) := by
  ext y
  simp only [qslot, ite_eq_right hr, tv_apply]

/-- The paper's `A`: `crossP P` on the first `l` slot pairs. -/
def aMat (l : ℕ) (P : Matrix (α × β) (α × β) ℝ) :
    Matrix ((Fin t → α × β) × (Fin t → α × β)) ((Fin t → α × β) × (Fin t → α × β)) ℝ :=
  slotMat fun r : Fin t => if (r : ℕ) < l then crossP P else 1

omit [Fintype α] [Fintype β] in
theorem transpose_aMat (l : ℕ) {P : Matrix (α × β) (α × β) ℝ} (hP : Pᵀ = P) :
    (aMat (t := t) l P)ᵀ = aMat l P := by
  refine transpose_slotMat fun r => ?_
  split_ifs
  · exact transpose_crossP hP
  · exact transpose_one

/-- `A q = q` (line 999), from `P vec(C) = vec(C)`. -/
theorem aMat_mulVec_qvec (l : ℕ) {P : Matrix (α × β) (α × β) ℝ} (ξ : α → ℝ) (υ : β → ℝ)
    {C : Matrix α β ℝ} (hC : P *ᵥ (fun q => C q.1 q.2) = fun q => C q.1 q.2) :
    aMat l P *ᵥ qvec t l ξ υ C = qvec t l ξ υ C := by
  rw [qvec_eq_slotVec, aMat, slotMat_mulVec]
  congr 1
  funext r
  by_cases hr : (r : ℕ) < l
  · rw [ite_eq_left hr, qslot_lt ξ υ C hr, crossP_mulVec_sep, hC]
  · rw [ite_eq_right hr, one_mulVec]

omit [DecidableEq α] [DecidableEq β] in
/-- `⟨q, w⟩ = (ξᵀ C υ)^l = 1` (first assertion of (5.5), line 995). -/
theorem dot_qvec_wvec (l : ℕ) {ξ : α → ℝ} {υ : β → ℝ} {C : Matrix α β ℝ}
    (hξ : ξ ⬝ᵥ ξ = 1) (hυ : υ ⬝ᵥ υ = 1) (hC : C *ᵥ υ = ξ) :
    qvec t l ξ υ C ⬝ᵥ wvec t (tv ξ υ) = 1 := by
  rw [qvec_eq_slotVec, wvec_eq_slotVec, dot_slotVec]
  refine Finset.prod_eq_one fun r _ => ?_
  by_cases hr : (r : ℕ) < l
  · rw [qslot_lt ξ υ C hr]
    have hw : tv (tv ξ υ) (tv ξ υ) = sep (tv ξ υ) υ ξ := by
      ext y
      simp only [tv_apply, sep_apply]
      ring
    rw [hw, dot_sep, hυ, hξ]
    have : (fun u : α × β => C u.1 u.2) ⬝ᵥ tv ξ υ = ξ ⬝ᵥ C *ᵥ υ := by
      simp only [dotProduct, tv_apply, mulVec, Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [this, hC, hξ]
    ring
  · rw [qslot_ge ξ υ C hr, dot_tv, dot_tv_self hξ hυ, one_mul]

omit [DecidableEq α] [DecidableEq β] in
/-- `‖q‖² ≤ X^l` for `‖C‖_HS² ≤ X` (second assertion of (5.5), line 995). -/
theorem dot_qvec_le (l : ℕ) (hl : l ≤ t) {ξ : α → ℝ} {υ : β → ℝ} {C : Matrix α β ℝ} {X : ℝ}
    (hξ : ξ ⬝ᵥ ξ = 1) (hυ : υ ⬝ᵥ υ = 1) (hX : ∑ a, ∑ b, C a b ^ 2 ≤ X) :
    qvec t l ξ υ C ⬝ᵥ qvec t l ξ υ C ≤ X ^ l := by
  rw [qvec_eq_slotVec, dot_slotVec]
  have hC : (fun u : α × β => C u.1 u.2) ⬝ᵥ (fun u : α × β => C u.1 u.2) =
      ∑ a, ∑ b, C a b ^ 2 := by
    simp only [dotProduct, Fintype.sum_prod_type, sq]
  have hslot : ∀ r : Fin t, qslot l ξ υ C r ⬝ᵥ qslot l ξ υ C r =
      if (r : ℕ) < l then ∑ a, ∑ b, C a b ^ 2 else 1 := fun r => by
    by_cases hr : (r : ℕ) < l
    · rw [ite_eq_left hr, qslot_lt ξ υ C hr, dot_sep, hC, hυ, hξ]
      ring
    · rw [ite_eq_right hr, qslot_ge ξ υ C hr, dot_tv, dot_tv_self hξ hυ, one_mul]
  simp only [hslot]
  have hX0 : 0 ≤ ∑ a, ∑ b, C a b ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∏ r : Fin t, (if (r : ℕ) < l then ∑ a, ∑ b, C a b ^ 2 else 1)
      ≤ ∏ r : Fin t, (if (r : ℕ) < l then X else 1) := by
        refine Finset.prod_le_prod₀ (fun r _ => ?_) fun r _ => ?_
        · split_ifs
          · exact hX0
          · exact zero_le_one
        · split_ifs
          · exact hX
          · exact le_rfl
    _ = X ^ l := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1
        have : (Finset.univ.filter fun r : Fin t => (r : ℕ) < l) =
            Finset.univ.filter fun r : Fin t => (r : ℕ) < l := rfl
        rw [Fin.card_filter_val_lt]
        omega

end Witness

section Symm

variable {W : Type*} [Fintype W] [DecidableEq W] {t : ℕ}

/-- Whole-slot permutations `κ ↦ (κ₁ ∘ σ, κ₂ ∘ τ)`. -/
def slotPerm (σ τ : Equiv.Perm (Fin t)) : (Fin t → W) × (Fin t → W) ≃ (Fin t → W) × (Fin t → W)
    where
  toFun κ := (κ.1 ∘ σ, κ.2 ∘ τ)
  invFun κ := (κ.1 ∘ σ.symm, κ.2 ∘ τ.symm)
  left_inv κ := by
    ext r <;> simp
  right_inv κ := by
    ext r <;> simp

omit [Fintype W] [DecidableEq W] in
theorem slotPerm_apply (σ τ : Equiv.Perm (Fin t)) (κ : (Fin t → W) × (Fin t → W)) :
    slotPerm σ τ κ = (κ.1 ∘ σ, κ.2 ∘ τ) := rfl

omit [Fintype W] [DecidableEq W] in
theorem symmT_eq (x : (Fin t → W) × (Fin t → W) → ℝ) (κ : (Fin t → W) × (Fin t → W)) :
    symmT t x κ = ((t.factorial : ℝ) ^ 2)⁻¹ *
      ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t), x (slotPerm σ τ κ) := rfl

/-- The matrix of the symmetrizer `Π`. -/
noncomputable def symmMat (t : ℕ) :
    Matrix ((Fin t → W) × (Fin t → W)) ((Fin t → W) × (Fin t → W)) ℝ :=
  Matrix.of fun κ κ' => ((t.factorial : ℝ) ^ 2)⁻¹ *
    ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t), if slotPerm σ τ κ = κ' then 1 else 0

theorem symmMat_mulVec (x : (Fin t → W) × (Fin t → W) → ℝ) : symmMat t *ᵥ x = symmT t x := by
  ext κ
  simp only [mulVec, dotProduct, symmMat, of_apply, symmT_eq, Finset.mul_sum, Finset.sum_mul,
    mul_assoc, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

omit [DecidableEq W] in
/-- `Π` is self-adjoint. -/
theorem dot_symmT (u x : (Fin t → W) × (Fin t → W) → ℝ) :
    symmT t u ⬝ᵥ x = u ⬝ᵥ symmT t x := by
  have swap3 : ∀ F : (Fin t → W) × (Fin t → W) → Equiv.Perm (Fin t) → Equiv.Perm (Fin t) → ℝ,
      ∑ κ, ∑ σ, ∑ τ, F κ σ τ = ∑ σ, ∑ τ, ∑ κ, F κ σ τ := fun F => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
  have hperm : ∀ σ τ : Equiv.Perm (Fin t),
      ∑ κ, ((t.factorial : ℝ) ^ 2)⁻¹ * u (slotPerm σ τ κ) * x κ =
        ∑ κ, ((t.factorial : ℝ) ^ 2)⁻¹ * u κ * x (slotPerm σ⁻¹ τ⁻¹ κ) := fun σ τ =>
    Fintype.sum_equiv (slotPerm σ τ) _ _ fun κ => by
      congr 2
      refine Prod.ext (funext fun r => ?_) (funext fun r => ?_) <;> simp [slotPerm_apply]
  have hinv : ∀ f : Equiv.Perm (Fin t) → Equiv.Perm (Fin t) → ℝ,
      ∑ σ, ∑ τ, f σ⁻¹ τ⁻¹ = ∑ σ, ∑ τ, f σ τ := fun f =>
    (Finset.sum_congr rfl fun σ _ => Fintype.sum_equiv (Equiv.inv _) _ _ fun τ => rfl).trans
      (Fintype.sum_equiv (Equiv.inv _) _ (fun σ => ∑ τ, f σ τ) fun σ => rfl)
  simp only [dotProduct, symmT_eq, Finset.mul_sum, Finset.sum_mul]
  rw [swap3, swap3]
  simp only [hperm]
  rw [hinv fun σ τ => ∑ κ, ((t.factorial : ℝ) ^ 2)⁻¹ * u κ * x (slotPerm σ τ κ)]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
    Finset.sum_congr rfl fun κ _ => by ring

/-- `∏_r f(σ r) = ∏_r f r` for a permutation. -/
theorem prod_perm (σ : Equiv.Perm (Fin t)) (f : Fin t → ℝ) : ∏ r, f (σ r) = ∏ r, f r :=
  Equiv.prod_comp σ f

omit [Fintype W] [DecidableEq W] in
/-- `Π w = w` for `w = z^{⊗2t}`. -/
theorem symmT_wvec (z : W → ℝ) : symmT t (fun κ => tpowv t z κ.1 * tpowv t z κ.2) =
    fun κ => tpowv t z κ.1 * tpowv t z κ.2 := by
  ext κ
  have h : ∀ σ τ : Equiv.Perm (Fin t),
      tpowv t z (slotPerm σ τ κ).1 * tpowv t z (slotPerm σ τ κ).2 =
        tpowv t z κ.1 * tpowv t z κ.2 := fun σ τ => by
    simp only [slotPerm_apply, tpowv_apply, Function.comp_apply]
    rw [prod_perm σ fun r => z (κ.1 r), prod_perm τ fun r => z (κ.2 r)]
  rw [symmT_eq]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have : ((t.factorial : ℝ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  field_simp

end Symm

end CommunicationComplexity.SubpolyRank.Samples.Compare
