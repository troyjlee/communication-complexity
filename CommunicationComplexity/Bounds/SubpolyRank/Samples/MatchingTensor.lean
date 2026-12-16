import CommunicationComplexity.Bounds.SubpolyRank.Samples.MatchingCount

/-!
# §5.3: the inner products of the permuted vectors `q`

The tensor half of the proof of `SymmBound` (§5.3 of Luo, *A Subpolynomial Bound for the
Log-Rank Problem*, Hexagon 2612.02635v1, the last bound of (5.5)), for the symmetrizer `symmT`
and the vector `qvec` of `Samples/Pins.lean`.

* `symmT_dotProduct_self`: `‖Π x‖² = (t!)^{-2} ∑_{σ,τ} ⟨x ∘ (σ, τ), x⟩` (`Π` is the average
  over a group of permutations, so `‖Π x‖² = ⟨Π x, x⟩`).
* `inner_qvec`: in `q` every slot of group one carries `υ` in its second index and every slot
  of group two carries `ξ` in its first, so a whole-slot permutation moves only the tested
  factors (the step the milestone-0 referee report notes the paper skips). Summing out the other
  indices, `⟨q ∘ (σ, τ), q⟩ = ∑_b ∏_j N_j(b(ρ j), b(j))` with `ρ = τ σ⁻¹`,
  `N_j = M_{σ⁻¹ j}^T M_j` (`nmat`), and `M_r = C` for `r < l`, `ξ υ^T` otherwise (`mslot`).
* `nmat_eq`: `N_j = υ υ^T + [j < l, σ⁻¹ j < l] F` with the residual `F = C^T C - υ υ^T`, using
  `C υ = ξ`, `C^T ξ = υ`.
* `exists_residual_eigen`: `F = U diag(λ) U^T` with orthonormal columns `U`, the columns of
  nonzero eigenvalue orthogonal to `υ`, `0 ≤ λ_k ≤ 1` (from `‖C‖_op ≤ 1`) and
  `∑_k λ_k = ‖C‖_HS² - 1`. The `λ_k` are the squared singular values of `C - ξ υ^T`.
* `sum_prod_expand`, `prod_mul_prod_inner`, `inner_qvec_eq_colorings`: expanding each `N_j` in
  the family `υ, u_k` (orthonormal on the colors of nonzero weight: `none` and the `k` with
  `λ_k ≠ 0`; `wvec_orth`) turns the trace along the cycles of `ρ` into a sum over the
  colorings of the positions that are fixed by `ρ`, weighted by `gw`. No cycle decomposition is
  used.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Matching

open Finset Matrix

/-! ### The squared norm of a symmetrized vector -/

section Symm

variable {W : Type*} [Fintype W]

omit [Fintype W] in
theorem symmT_comp (t : ℕ) (x : (Fin t → W) × (Fin t → W) → ℝ)
    (κ : (Fin t → W) × (Fin t → W)) (σ τ : Equiv.Perm (Fin t)) :
    symmT t x (κ.1 ∘ σ, κ.2 ∘ τ) = symmT t x κ := by
  simp only [symmT_apply]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  refine sum_congr rfl fun σ' _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  rfl

/-- Pull a constant and swap the sums: `∑_κ c ∑_σ ∑_τ g = c ∑_σ ∑_τ ∑_κ g`. -/
theorem sum_mul_sum_sum_comm {K P : Type*} [Fintype K] [Fintype P] (c : ℝ)
    (g : K → P → P → ℝ) :
    ∑ κ, c * ∑ σ, ∑ τ, g κ σ τ = c * ∑ σ, ∑ τ, ∑ κ, g κ σ τ := by
  rw [← mul_sum, sum_comm]
  congr 1
  exact sum_congr rfl fun σ _ => sum_comm

/-- `‖Π x‖² = ⟨x, Π x⟩ = (t!)^{-2} ∑_{σ,τ} ⟨x ∘ (σ, τ), x⟩`. -/
theorem symmT_dotProduct_self (t : ℕ) (x : (Fin t → W) × (Fin t → W) → ℝ) :
    symmT t x ⬝ᵥ symmT t x = ((t.factorial : ℝ) ^ 2)⁻¹ *
      ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t),
        ∑ κ : (Fin t → W) × (Fin t → W), x (κ.1 ∘ σ, κ.2 ∘ τ) * x κ := by
  set c : ℝ := ((t.factorial : ℝ) ^ 2)⁻¹ with hc
  have hf : c * (t.factorial : ℝ) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have hinv : ∀ σ τ : Equiv.Perm (Fin t),
      ∑ κ, symmT t x κ * x (κ.1 ∘ σ, κ.2 ∘ τ) = ∑ κ, symmT t x κ * x κ := by
    intro σ τ
    conv_rhs => rw [← Equiv.sum_comp ((precomp σ).prodCongr (precomp τ))]
    refine sum_congr rfl fun κ _ => ?_
    rw [show ((precomp σ).prodCongr (precomp τ)) κ = (κ.1 ∘ σ, κ.2 ∘ τ) from rfl, symmT_comp]
  have e1 : ∀ κ, symmT t x κ * symmT t x κ =
      c * ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t),
        symmT t x κ * x (κ.1 ∘ σ, κ.2 ∘ τ) := by
    intro κ
    nth_rewrite 2 [symmT_apply]
    rw [← hc, mul_left_comm, mul_sum]
    simp_rw [mul_sum]
  have e2 : ∀ κ, symmT t x κ * x κ =
      c * ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t), x (κ.1 ∘ σ, κ.2 ∘ τ) * x κ := by
    intro κ
    rw [symmT_apply, ← hc, mul_assoc, sum_mul]
    simp_rw [sum_mul]
  have hb : symmT t x ⬝ᵥ symmT t x = ∑ κ, symmT t x κ * x κ := by
    calc symmT t x ⬝ᵥ symmT t x = ∑ κ, symmT t x κ * symmT t x κ := rfl
      _ = c * ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t),
            ∑ κ, symmT t x κ * x (κ.1 ∘ σ, κ.2 ∘ τ) := by
          simp_rw [e1]
          exact sum_mul_sum_sum_comm c _
      _ = ∑ κ, symmT t x κ * x κ := by
          simp only [hinv, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          rw [← mul_assoc, ← mul_assoc, mul_assoc c, ← sq, hf, one_mul]
  rw [hb]
  simp_rw [e2]
  exact sum_mul_sum_sum_comm c _

end Symm

/-! ### The inner products of the permuted vectors `q` -/

section Qvec

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The matrix of slot `r`: `C` for the tested slots `r < l`, and `ξ υ^T` for the others. -/
def mslot (l : ℕ) (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ) {t : ℕ} (r : Fin t) (a : α)
    (b : β) : ℝ :=
  if (r : ℕ) < l then C a b else ξ a * υ b

/-- The factor of slot `r` of `q`: `M_r(a₁, b₂) υ(b₁) ξ(a₂)` at the pair of indices
`(a₁, b₁)` (group one) and `(a₂, b₂)` (group two). -/
def fslot (l : ℕ) (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ) {t : ℕ} (r : Fin t)
    (w₁ w₂ : α × β) : ℝ :=
  mslot l ξ υ C r w₁.1 w₂.2 * υ w₁.2 * ξ w₂.1

omit [Fintype α] [Fintype β] in
theorem qvec_eq_prod (t l : ℕ) (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ)
    (κ : (Fin t → α × β) × (Fin t → α × β)) :
    qvec t l ξ υ C κ = ∏ r, fslot l ξ υ C r (κ.1 r) (κ.2 r) := by
  rw [qvec_apply]
  refine prod_congr rfl fun r _ => ?_
  unfold fslot mslot
  split_ifs <;> ring

/-- `N_j(y, y') = ∑_a M_{σ⁻¹ j}(a, y) M_j(a, y')`, the matrix `M_{σ⁻¹ j}^T M_j`. -/
def nmat (l : ℕ) (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ) {t : ℕ} (σ : Equiv.Perm (Fin t))
    (j : Fin t) (y y' : β) : ℝ :=
  ∑ a, mslot l ξ υ C (σ⁻¹ j) a y * mslot l ξ υ C j a y'

theorem sum_arrow_prod {X : Type*} [Fintype X] [DecidableEq X] (F : (X → α × β) → ℝ) :
    ∑ κ, F κ = ∑ a : X → α, ∑ b : X → β, F (fun j => (a j, b j)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow X (fun _ => α) (fun _ => β)) _ _
    (fun κ => rfl)

/-- The sum over the indices of one slot of group one. -/
theorem sum_fslot_mul (l : ℕ) (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ) (hυ : υ ⬝ᵥ υ = 1)
    {t : ℕ} (r j : Fin t) (w' w'' : α × β) :
    ∑ w : α × β, fslot l ξ υ C r w w' * fslot l ξ υ C j w w'' =
      ξ w'.1 * ξ w''.1 * ∑ a, mslot l ξ υ C r a w'.2 * mslot l ξ υ C j a w''.2 := by
  rw [Fintype.sum_prod_type]
  calc ∑ a, ∑ b, fslot l ξ υ C r (a, b) w' * fslot l ξ υ C j (a, b) w''
      = ∑ a, ∑ b, (mslot l ξ υ C r a w'.2 * mslot l ξ υ C j a w''.2) * (υ b * υ b) *
          (ξ w'.1 * ξ w''.1) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        simp only [fslot]
        ring
    _ = (∑ a, mslot l ξ υ C r a w'.2 * mslot l ξ υ C j a w''.2) * (∑ b, υ b * υ b) *
          (ξ w'.1 * ξ w''.1) := by
        rw [sum_mul_sum, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_mul]
    _ = _ := by
        rw [show ∑ b, υ b * υ b = υ ⬝ᵥ υ from rfl, hυ]
        ring

/-- **The inner product of `q` with its permutation by `(σ, τ)`.** With `ρ = τ σ⁻¹`,
`⟨q ∘ (σ, τ), q⟩ = ∑_b ∏_j N_j(b(ρ j), b(j))`. -/
theorem inner_qvec (t l : ℕ) (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ) (hξ : ξ ⬝ᵥ ξ = 1)
    (hυ : υ ⬝ᵥ υ = 1) (σ τ : Equiv.Perm (Fin t)) :
    ∑ κ : (Fin t → α × β) × (Fin t → α × β),
        qvec t l ξ υ C (κ.1 ∘ σ, κ.2 ∘ τ) * qvec t l ξ υ C κ =
      ∑ b : Fin t → β, ∏ j, nmat l ξ υ C σ j (b ((τ * σ⁻¹) j)) (b j) := by
  set ρ := τ * σ⁻¹ with hρ
  have h1 : ∀ κ2 : Fin t → α × β, ∑ κ1 : Fin t → α × β,
      qvec t l ξ υ C (κ1 ∘ σ, κ2 ∘ τ) * qvec t l ξ υ C (κ1, κ2) =
      ∏ j, (ξ (κ2 (ρ j)).1 * ξ (κ2 j).1 * nmat l ξ υ C σ j (κ2 (ρ j)).2 (κ2 j).2) := by
    intro κ2
    have hre : ∀ κ1 : Fin t → α × β,
        qvec t l ξ υ C (κ1 ∘ σ, κ2 ∘ τ) * qvec t l ξ υ C (κ1, κ2) =
        ∏ j, (fslot l ξ υ C (σ⁻¹ j) (κ1 j) (κ2 (ρ j)) * fslot l ξ υ C j (κ1 j) (κ2 j)) := by
      intro κ1
      rw [qvec_eq_prod, qvec_eq_prod, prod_mul_distrib]
      congr 1
      rw [← Equiv.prod_comp σ (fun j => fslot l ξ υ C (σ⁻¹ j) (κ1 j) (κ2 (ρ j)))]
      refine prod_congr rfl fun r _ => ?_
      simp [hρ]
    simp_rw [hre]
    rw [← Fintype.prod_sum (fun j w => fslot l ξ υ C (σ⁻¹ j) w (κ2 (ρ j)) *
      fslot l ξ υ C j w (κ2 j))]
    refine prod_congr rfl fun j _ => ?_
    rw [sum_fslot_mul l ξ υ C hυ]
    rfl
  have h2 : ∀ κ2 : Fin t → α × β,
      ∏ j, (ξ (κ2 (ρ j)).1 * ξ (κ2 j).1 * nmat l ξ υ C σ j (κ2 (ρ j)).2 (κ2 j).2) =
      (∏ j, (ξ (κ2 j).1 * ξ (κ2 j).1)) * ∏ j, nmat l ξ υ C σ j (κ2 (ρ j)).2 (κ2 j).2 := by
    intro κ2
    rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib]
    congr 1
    congr 1
    exact Equiv.prod_comp ρ (fun j => ξ (κ2 j).1)
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [h1, h2]
  rw [sum_arrow_prod]
  dsimp only
  simp_rw [← mul_sum]
  rw [← sum_mul, ← Fintype.prod_sum (fun _ x => ξ x * ξ x)]
  simp only [show ∑ x, ξ x * ξ x = ξ ⬝ᵥ ξ from rfl, hξ, prod_const_one, one_mul]

end Qvec

/-! ### The slot matrices in terms of the residual -/

section Residual

variable {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype β] in
/-- `M_{σ⁻¹ j}^T M_j = υ υ^T + [j < l, σ⁻¹ j < l] F`, `F = C^T C - υ υ^T`: the three mixed
products `C^T (ξ υ^T)`, `(ξ υ^T)^T C`, `(ξ υ^T)^T (ξ υ^T)` all equal `υ υ^T`. -/
theorem nmat_eq (l : ℕ) (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ) (hξ : ξ ⬝ᵥ ξ = 1)
    (h2 : Cᵀ *ᵥ ξ = υ) {t : ℕ} (σ : Equiv.Perm (Fin t)) (j : Fin t) (y y' : β) :
    nmat l ξ υ C σ j y y' = υ y * υ y' +
      (if (j : ℕ) < l ∧ ((σ⁻¹ j : Fin t) : ℕ) < l then ∑ a, C a y * C a y' - υ y * υ y'
        else 0) := by
  have hC : ∀ y, ∑ a, C a y * ξ a = υ y := fun y => by
    have := congrFun h2 y
    simpa [mulVec, dotProduct] using this
  have hxi : ∑ a, ξ a * ξ a = 1 := hξ
  by_cases ha : ((σ⁻¹ j : Fin t) : ℕ) < l <;> by_cases hb : (j : ℕ) < l <;>
    simp only [nmat, mslot, ha, hb, ↓reduceIte, and_self, and_false, false_and]
  · ring
  · calc ∑ a, C a y * (ξ a * υ y') = (∑ a, C a y * ξ a) * υ y' := by
          rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
      _ = υ y * υ y' + 0 := by rw [hC]; ring
  · calc ∑ a, ξ a * υ y * C a y' = υ y * ∑ a, C a y' * ξ a := by
          rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
      _ = υ y * υ y' + 0 := by rw [hC]; ring
  · calc ∑ a, ξ a * υ y * (ξ a * υ y') = (∑ a, ξ a * ξ a) * (υ y * υ y') := by
          rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
      _ = υ y * υ y' + 0 := by rw [hxi]; ring

end Residual

/-! ### Expansion in an orthonormal family -/

section Expansion

/-- Expanding each edge matrix `N_j = ∑_o g_j(o) w_o w_o^T` turns the trace along the cycles of
`ρ` into a sum over colorings `c` of the positions:
`∑_b ∏_j N_j(b(ρ j), b(j)) = ∑_c ∏_j g_j(c_j) ∏_i ⟨w_{c(ρ⁻¹ i)}, w_{c(i)}⟩`. -/
theorem sum_prod_expand {J X : Type*} [Fintype J] [Fintype X] {t : ℕ}
    (ρ : Equiv.Perm (Fin t)) (g : Fin t → J → ℝ) (w : J → X → ℝ) :
    ∑ b : Fin t → X, ∏ j, (∑ o, g j o * w o (b (ρ j)) * w o (b j)) =
      ∑ c : Fin t → J, (∏ j, g j (c j)) * ∏ i, (∑ y, w (c (ρ⁻¹ i)) y * w (c i) y) := by
  have e1 : ∀ b : Fin t → X, ∏ j, (∑ o, g j o * w o (b (ρ j)) * w o (b j)) =
      ∑ c : Fin t → J, ∏ j, (g j (c j) * w (c j) (b (ρ j)) * w (c j) (b j)) :=
    fun b => Fintype.prod_sum (fun j o => g j o * w o (b (ρ j)) * w o (b j))
  rw [sum_congr rfl fun b _ => e1 b, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have e2 : ∀ b : Fin t → X, ∏ j, (g j (c j) * w (c j) (b (ρ j)) * w (c j) (b j)) =
      (∏ j, g j (c j)) * ∏ i, (w (c (ρ⁻¹ i)) (b i) * w (c i) (b i)) := by
    intro b
    rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, mul_assoc]
    congr 2
    rw [← Equiv.prod_comp ρ (fun i => w (c (ρ⁻¹ i)) (b i))]
    simp
  rw [sum_congr rfl fun b _ => e2 b, ← mul_sum,
    ← Fintype.prod_sum (fun i y => w (c (ρ⁻¹ i)) y * w (c i) y)]

/-- If the colors of nonzero weight form an orthonormal family, only the colorings fixed by `ρ`
survive. -/
theorem prod_mul_prod_inner {J X : Type*} [Fintype X] [DecidableEq J] {t : ℕ}
    (ρ : Equiv.Perm (Fin t)) (g : Fin t → J → ℝ) (w : J → X → ℝ) (c : Fin t → J)
    (horth : ∀ o o', (∃ j, g j o ≠ 0) → (∃ j, g j o' ≠ 0) →
      ∑ y, w o y * w o' y = if o = o' then 1 else 0) :
    (∏ j, g j (c j)) * ∏ i, (∑ y, w (c (ρ⁻¹ i)) y * w (c i) y) =
      if c ∘ ρ = c then ∏ j, g j (c j) else 0 := by
  by_cases h0 : ∏ j, g j (c j) = 0
  · rw [h0]
    simp
  · have hne : ∀ j, g j (c j) ≠ 0 := fun j hj => h0 (Finset.prod_eq_zero (mem_univ j) hj)
    have hi : ∀ i, ∑ y, w (c (ρ⁻¹ i)) y * w (c i) y = if c (ρ⁻¹ i) = c i then 1 else 0 :=
      fun i => horth _ _ ⟨ρ⁻¹ i, hne _⟩ ⟨i, hne _⟩
    rw [prod_congr rfl fun i _ => hi i, prod_ite_zero, prod_const_one]
    have hiff : (∀ i ∈ (univ : Finset (Fin t)), c (ρ⁻¹ i) = c i) ↔ c ∘ ρ = c := by
      constructor
      · intro h
        funext j
        have := h (ρ j) (mem_univ _)
        simp only [Function.comp_apply]
        simp at this
        exact this.symm
      · intro h i _
        have := congrFun h (ρ⁻¹ i)
        simp at this
        exact this.symm
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rw [mul_zero]

end Expansion

/-! ### The spectral decomposition of the residual -/

section Spectral

variable {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype α] in
/-- Cauchy–Schwarz against a unit vector: `(ξ · v)² ≤ v · v`. -/
theorem sq_dotProduct_le {ξ v : α → ℝ} [Fintype α] (hξ : ξ ⬝ᵥ ξ = 1) :
    (ξ ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v := by
  set s := ξ ⬝ᵥ v with hs
  have h0 : 0 ≤ ∑ a, (v a - s * ξ a) ^ 2 := sum_nonneg fun a _ => sq_nonneg _
  have hexp : ∀ a, (v a - s * ξ a) ^ 2 = v a * v a - 2 * s * (ξ a * v a) + s ^ 2 * (ξ a * ξ a) :=
    fun a => by ring
  rw [sum_congr rfl fun a _ => hexp a, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    at h0
  have e1 : ∑ a, v a * v a = v ⬝ᵥ v := rfl
  have e2 : ∑ a, ξ a * v a = s := rfl
  have e3 : ∑ a, ξ a * ξ a = 1 := hξ
  rw [e1, e2, e3] at h0
  nlinarith

/-- **The residual `F = C^T C - υ υ^T` in an orthonormal eigenbasis.** For a witness (unit `ξ`,
`υ`, `C υ = ξ`, `C^T ξ = υ`, `‖C‖_op ≤ 1`) there are orthonormal columns `U` and eigenvalues
`λ` with `F = U diag(λ) U^T`, the columns of nonzero eigenvalue orthogonal to `υ`,
`0 ≤ λ_k ≤ 1` and `∑_k λ_k = ‖C‖_HS² - 1`. -/
theorem exists_residual_eigen [DecidableEq β] (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ)
    (hξ : ξ ⬝ᵥ ξ = 1) (hυ : υ ⬝ᵥ υ = 1) (h1 : C *ᵥ υ = ξ) (h2 : Cᵀ *ᵥ ξ = υ)
    (hop : ∀ x : β → ℝ, (C *ᵥ x) ⬝ᵥ (C *ᵥ x) ≤ x ⬝ᵥ x) :
    ∃ (U : Matrix β β ℝ) (lam : β → ℝ), Uᵀ * U = 1 ∧
      (∀ y y', ∑ a, C a y * C a y' - υ y * υ y' = ∑ k, U y k * lam k * U y' k) ∧
      (∀ k, lam k ≠ 0 → ∑ y, U y k * υ y = 0) ∧
      (∀ k, 0 ≤ lam k) ∧ (∀ k, lam k ≤ 1) ∧ ∑ k, lam k = ∑ a, ∑ b, C a b ^ 2 - 1 := by
  set F : Matrix β β ℝ := Cᵀ * C - vecMulVec υ υ with hFdef
  have hFapp : ∀ y y', F y y' = ∑ a, C a y * C a y' - υ y * υ y' := by
    intro y y'
    simp [hFdef, Matrix.mul_apply, vecMulVec_apply]
  have hFsymm : F.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hFdef, transpose_sub,
      transpose_mul, transpose_transpose, transpose_vecMulVec]
  set U : Matrix β β ℝ := (hFsymm.eigenvectorUnitary : Matrix β β ℝ) with hUdef
  set lam := hFsymm.eigenvalues with hlam
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hU1 : Uᵀ * U = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self _
  have hFU : F = U * diagonal lam * Uᵀ := by
    have := hFsymm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← hstar]
    simpa using this
  have hentry : ∀ y y', F y y' = ∑ k, U y k * lam k * U y' k := by
    intro y y'
    rw [hFU, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hcol : ∀ k k', ∑ y, U y k * U y k' = if k = k' then 1 else 0 := by
    intro k k'
    have := congrFun (congrFun hU1 k) k'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hFU' : F * U = U * diagonal lam := by
    rw [hFU, Matrix.mul_assoc, hU1, Matrix.mul_one]
  -- the columns are eigenvectors
  have hFu : ∀ k, F *ᵥ (fun y => U y k) = lam k • (fun y => U y k) := by
    intro k
    funext y
    have := congrFun (congrFun hFU' y) k
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [this, mul_comm]
  -- `F υ = 0`
  have hCυ : ∀ a, ∑ y', C a y' * υ y' = ξ a := fun a => by
    simpa [mulVec, dotProduct] using congrFun h1 a
  have hCξ : ∀ y, ∑ a, C a y * ξ a = υ y := fun y => by
    simpa [mulVec, dotProduct] using congrFun h2 y
  have hFυ : ∀ y, ∑ y', F y y' * υ y' = 0 := by
    intro y
    simp_rw [hFapp, sub_mul, sum_sub_distrib]
    have e1 : ∑ y', (∑ a, C a y * C a y') * υ y' = υ y := by
      simp_rw [sum_mul]
      rw [sum_comm]
      simp_rw [mul_assoc, ← mul_sum, hCυ]
      exact hCξ y
    have e2 : ∑ y', υ y * υ y' * υ y' = υ y := by
      simp_rw [mul_assoc, ← mul_sum]
      rw [show ∑ y', υ y' * υ y' = υ ⬝ᵥ υ from rfl, hυ, mul_one]
    rw [e1, e2, sub_self]
  -- the columns of nonzero eigenvalue are orthogonal to `υ`
  have hperp : ∀ k, lam k ≠ 0 → ∑ y, U y k * υ y = 0 := by
    intro k hk
    have hz : lam k * ∑ y, U y k * υ y = 0 := by
      have hsymm : ∀ y y', F y y' = F y' y := fun y y' => by
        rw [hFapp, hFapp]
        simp only [mul_comm]
      calc lam k * ∑ y, U y k * υ y = ∑ y, (F *ᵥ (fun y => U y k)) y * υ y := by
            rw [hFu, mul_sum]
            exact sum_congr rfl fun y _ => by simp [mul_assoc]
        _ = ∑ y', U y' k * ∑ y, F y y' * υ y := by
            simp only [mulVec, dotProduct, sum_mul, mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun y' _ => sum_congr rfl fun y _ => by ring
        _ = 0 := by
            refine sum_eq_zero fun y' _ => ?_
            rw [show ∑ y, F y y' * υ y = ∑ y, F y' y * υ y from
              sum_congr rfl fun y _ => by rw [hsymm], hFυ, mul_zero]
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h hk
    · exact h
  -- the eigenvalues as quadratic forms
  have hquad : ∀ k, lam k = (C *ᵥ (fun y => U y k)) ⬝ᵥ (C *ᵥ (fun y => U y k)) -
      (υ ⬝ᵥ (fun y => U y k)) ^ 2 := by
    intro k
    set u : β → ℝ := fun y => U y k with hu
    have huu : u ⬝ᵥ u = 1 := by
      show ∑ y, U y k * U y k = 1
      simpa using hcol k k
    have hl : lam k = u ⬝ᵥ (F *ᵥ u) := by
      rw [hFu, dotProduct_smul, huu, smul_eq_mul, mul_one]
    have hsplit : F *ᵥ u = Cᵀ *ᵥ (C *ᵥ u) - (υ ⬝ᵥ u) • υ := by
      rw [hFdef, sub_mulVec, ← mulVec_mulVec]
      congr 1
      funext y
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [hl, hsplit, dotProduct_sub, dotProduct_mulVec, vecMul_transpose, dotProduct_smul,
      smul_eq_mul, dotProduct_comm u υ, sq]
  have hnorm : ∀ k, (fun y => U y k) ⬝ᵥ (fun y => U y k) = 1 := fun k => by
    show ∑ y, U y k * U y k = 1
    simpa using hcol k k
  refine ⟨U, lam, hU1, fun y y' => (hFapp y y').symm.trans (hentry y y'), hperp, ?_, ?_, ?_⟩
  · intro k
    rw [hquad k]
    have : υ ⬝ᵥ (fun y => U y k) = ξ ⬝ᵥ (C *ᵥ (fun y => U y k)) := by
      rw [← h2, mulVec_transpose, ← dotProduct_mulVec]
    rw [this]
    exact sub_nonneg.2 (sq_dotProduct_le hξ)
  · intro k
    rw [hquad k]
    have := hop (fun y => U y k)
    rw [hnorm k] at this
    nlinarith [sq_nonneg (υ ⬝ᵥ (fun y => U y k))]
  · have t1 : ∑ y, F y y = ∑ k, lam k := by
      simp_rw [hentry]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      have := hcol k k
      simp only [ite_true] at this
      calc ∑ y, U y k * lam k * U y k = lam k * ∑ y, U y k * U y k := by
            rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
        _ = lam k := by rw [this, mul_one]
    have t2 : ∑ y, F y y = ∑ a, ∑ b, C a b ^ 2 - 1 := by
      simp_rw [hFapp]
      rw [sum_sub_distrib, sum_comm, show ∑ y, υ y * υ y = υ ⬝ᵥ υ from rfl, hυ]
      simp [sq]
    rw [← t1, t2]

end Spectral

/-! ### The inner products as sums over colorings -/

section Colorings

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The family of the colors: `none ↦ υ`, `some k ↦` the column `k` of `U`. It is orthonormal
on the colors of nonzero weight (`none` and the `k` with `λ_k ≠ 0`; `wvec_orth`), not in general:
for `C = U = [1]` and `ξ = υ = [1]` the residual is zero and `none`, `some ()` give the same
vector. -/
def wvec (υ : β → ℝ) (U : Matrix β β ℝ) (o : Option β) (y : β) : ℝ :=
  o.elim (υ y) fun k => U y k

omit [Fintype β] in
theorem nmat_eq_sum (l : ℕ) (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ) (hξ : ξ ⬝ᵥ ξ = 1)
    (h2 : Cᵀ *ᵥ ξ = υ) [Fintype β] (U : Matrix β β ℝ) (lam : β → ℝ)
    (hF : ∀ y y', ∑ a, C a y * C a y' - υ y * υ y' = ∑ k, U y k * lam k * U y' k)
    {t : ℕ} (σ : Equiv.Perm (Fin t)) (j : Fin t) (y y' : β) :
    nmat l ξ υ C σ j y y' = ∑ o, gw l lam σ j o * wvec υ U o y * wvec υ U o y' := by
  rw [nmat_eq l ξ υ C hξ h2, Fintype.sum_option]
  simp only [gw, wvec, Option.elim, one_mul]
  congr 1
  split_ifs with h
  · rw [hF]
    exact sum_congr rfl fun k _ => by ring
  · simp

theorem wvec_orth [DecidableEq β] (υ : β → ℝ) (hυ : υ ⬝ᵥ υ = 1) (U : Matrix β β ℝ) (lam : β → ℝ)
    (hcol : ∀ k k', ∑ y, U y k * U y k' = if k = k' then 1 else 0)
    (hperp : ∀ k, lam k ≠ 0 → ∑ y, U y k * υ y = 0) (l : ℕ) {t : ℕ}
    (σ : Equiv.Perm (Fin t)) (o o' : Option β) (ho : ∃ j, gw l lam σ j o ≠ 0)
    (ho' : ∃ j, gw l lam σ j o' ≠ 0) :
    ∑ y, wvec υ U o y * wvec υ U o' y = if o = o' then 1 else 0 := by
  have hlam : ∀ k, (∃ j, gw l lam σ j (some k) ≠ 0) → lam k ≠ 0 := by
    rintro k ⟨j, hj⟩ hk
    apply hj
    simp [gw, hk]
  cases o with
  | none =>
    cases o' with
    | none => simpa [wvec] using (show ∑ y, υ y * υ y = 1 from hυ)
    | some k' =>
      simp only [wvec, Option.elim, reduceCtorEq, ↓reduceIte]
      rw [← hperp k' (hlam k' ho')]
      exact sum_congr rfl fun y _ => mul_comm _ _
  | some k =>
    cases o' with
    | none =>
      simp only [wvec, Option.elim, reduceCtorEq, ↓reduceIte]
      exact hperp k (hlam k ho)
    | some k' =>
      simp only [wvec, Option.elim, Option.some.injEq]
      exact hcol k k'

/-- **`⟨q ∘ (σ, τ), q⟩` as a sum over colorings.** Given the eigen-decomposition of the
residual `F = C^T C - υ υ^T`, the inner product of `q` with its permutation by `(σ, τ)` is the
sum, over the colorings `c` of the positions by `none` (for `υ`) and the eigenvectors `some k`
that are fixed by `τ σ⁻¹`, of `∏_j gw(c_j)`. -/
theorem inner_qvec_eq_colorings [DecidableEq β] (t l : ℕ) (ξ : α → ℝ) (υ : β → ℝ)
    (C : Matrix α β ℝ) (hξ : ξ ⬝ᵥ ξ = 1) (hυ : υ ⬝ᵥ υ = 1) (h2 : Cᵀ *ᵥ ξ = υ)
    (U : Matrix β β ℝ) (lam : β → ℝ)
    (hcol : ∀ k k', ∑ y, U y k * U y k' = if k = k' then 1 else 0)
    (hF : ∀ y y', ∑ a, C a y * C a y' - υ y * υ y' = ∑ k, U y k * lam k * U y' k)
    (hperp : ∀ k, lam k ≠ 0 → ∑ y, U y k * υ y = 0) (σ τ : Equiv.Perm (Fin t)) :
    ∑ κ : (Fin t → α × β) × (Fin t → α × β),
        qvec t l ξ υ C (κ.1 ∘ σ, κ.2 ∘ τ) * qvec t l ξ υ C κ =
      ∑ c : Fin t → Option β,
        if c ∘ (τ * σ⁻¹) = c then ∏ j, gw l lam σ j (c j) else 0 := by
  rw [inner_qvec t l ξ υ C hξ hυ σ τ]
  simp_rw [nmat_eq_sum l ξ υ C hξ h2 U lam hF σ]
  rw [sum_prod_expand]
  exact sum_congr rfl fun c _ => prod_mul_prod_inner _ _ _ c
    (fun o o' ho ho' => wvec_orth υ hυ U lam hcol hperp l σ o o' ho ho')

end Colorings

end CommunicationComplexity.SubpolyRank.Samples.Matching
