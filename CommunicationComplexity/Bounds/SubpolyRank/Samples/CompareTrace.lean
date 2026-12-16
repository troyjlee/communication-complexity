import CommunicationComplexity.Bounds.SubpolyRank.Samples.CompareSlots

/-!
# §5.5 (comparing the two experiments): the trace of `Σ B^* B`

The first line of (5.7) in Luo's *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon
2612.02635v1, lines 1059–1067): for `Σ = R_t ⊗ R_t` and `B = A Π`,
`tr(Σ B^* B) ≤ tr(Σ A) ≤ E_{π,π} (f(i, j) + 2ε)^l`.

We compute in the Gram decomposition of `Σ`: `R_t = ∑_{i,K} π_i G_K G_Kᵀ` (`mixPow_eq_gram`), so
`tr(B Σ Bᵀ) = ∑_{i,j} π_i π_j ∑_{K₁,K₂} ‖B (G^{(i)}_{K₁} ⊗ G^{(j)}_{K₂})‖²`.

* `sum_norm_symm_le`: averaging over the whole-slot permutations does not increase
  `∑_K ‖A G_K‖²` (the paper's `Π Σ Π ⪯ Σ`, since `Σ` is permutation invariant): Jensen's
  inequality for the squared norm, then a reindexing of `K`.
* `sum_norm_aMat_gpair_le`: `∑_K ‖A G_K‖² ≤ (f(i, j) + 2ε)^l`, slot by slot: an untested slot
  pair contributes `tr M_i tr M_j = 1`, and a tested one at most `(1 - ε)² f + 1 - (1 - ε)²`,
  since `crossP P` is a contraction and maps the unmixed term `(1 - ε) z_i ⊗ z_j` to a vector of
  squared norm `(1 - ε)² f(i, j)` ("mixing increases each success probability by at most
  `2ε`", line 1067).
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Compare

open Matrix

/-- Jensen's inequality for squares: `(∑_g a_g)² ≤ |G| ∑_g a_g²`. -/
theorem sq_sum_le_card_mul {G : Type*} [Fintype G] (a : G → ℝ) :
    (∑ g, a g) ^ 2 ≤ Fintype.card G * ∑ g, a g ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact h

/-- A product sum over a pair. -/
theorem sum_prod_mul {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    ∑ x : A × B, f x.1 * g x.2 = (∑ a, f a) * ∑ b, g b := by
  rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]

/-- Reordering a triple sum. -/
theorem sum_comm3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (F : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ c, ∑ a, F a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

section Symm

variable {W : Type*} [Fintype W] [DecidableEq W] {t : ℕ}

omit [DecidableEq W] in
/-- Averaging over the slot permutations: `‖A Π x‖² ≤ E_{σ,τ} ‖A (x ∘ (σ, τ))‖²`. -/
theorem norm_mulVec_symmT_le (A : Matrix ((Fin t → W) × (Fin t → W)) ((Fin t → W) × (Fin t → W)) ℝ)
    (x : (Fin t → W) × (Fin t → W) → ℝ) :
    (A *ᵥ symmT t x) ⬝ᵥ (A *ᵥ symmT t x) ≤ ((t.factorial : ℝ) ^ 2)⁻¹ *
      ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t),
        (A *ᵥ fun κ => x (slotPerm σ τ κ)) ⬝ᵥ (A *ᵥ fun κ => x (slotPerm σ τ κ)) := by
  set c : ℝ := ((t.factorial : ℝ) ^ 2)⁻¹ with hc
  have hN : (Fintype.card (Equiv.Perm (Fin t) × Equiv.Perm (Fin t)) : ℝ) = c⁻¹ := by
    rw [hc, inv_inv, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := by positivity
  have hcoord0 : ∀ j, (A *ᵥ symmT t x) j = c * ∑ σ : Equiv.Perm (Fin t),
      ∑ τ : Equiv.Perm (Fin t), (A *ᵥ fun κ => x (slotPerm σ τ κ)) j := fun j => by
    simp only [mulVec, dotProduct, symmT_eq, Finset.mul_sum]
    rw [sum_comm3]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
      Finset.sum_congr rfl fun κ _ => by ring
  have hcoord : ∀ j, (A *ᵥ symmT t x) j = c * ∑ g : Equiv.Perm (Fin t) × Equiv.Perm (Fin t),
      (A *ᵥ fun κ => x (slotPerm g.1 g.2 κ)) j := fun j => by
    rw [hcoord0, Fintype.sum_prod_type (fun g : Equiv.Perm (Fin t) × Equiv.Perm (Fin t) =>
      (A *ᵥ fun κ => x (slotPerm g.1 g.2 κ)) j)]
  calc (A *ᵥ symmT t x) ⬝ᵥ (A *ᵥ symmT t x)
      = ∑ j, (c * ∑ g : Equiv.Perm (Fin t) × Equiv.Perm (Fin t),
          (A *ᵥ fun κ => x (slotPerm g.1 g.2 κ)) j) ^ 2 := by
        rw [dotProduct]
        exact Finset.sum_congr rfl fun j _ => by rw [hcoord j, sq]
    _ ≤ ∑ j, c * ∑ g : Equiv.Perm (Fin t) × Equiv.Perm (Fin t),
          (A *ᵥ fun κ => x (slotPerm g.1 g.2 κ)) j ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_pow]
        calc c ^ 2 * (∑ g : Equiv.Perm (Fin t) × Equiv.Perm (Fin t),
              (A *ᵥ fun κ => x (slotPerm g.1 g.2 κ)) j) ^ 2
            ≤ c ^ 2 * (Fintype.card (Equiv.Perm (Fin t) × Equiv.Perm (Fin t)) *
              ∑ g : Equiv.Perm (Fin t) × Equiv.Perm (Fin t),
                (A *ᵥ fun κ => x (slotPerm g.1 g.2 κ)) j ^ 2) :=
              mul_le_mul_of_nonneg_left (sq_sum_le_card_mul _) (sq_nonneg c)
          _ = _ := by
              rw [hN]
              rcases hc0.lt_or_eq with h | h
              · field_simp
              · rw [← h]
                ring
    _ = c * ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t),
          (A *ᵥ fun κ => x (slotPerm σ τ κ)) ⬝ᵥ (A *ᵥ fun κ => x (slotPerm σ τ κ)) := by
        rw [← Finset.mul_sum, Finset.sum_comm, Fintype.sum_prod_type]
        refine congrArg (c * ·) (Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun τ _ => ?_)
        rw [dotProduct]
        exact Finset.sum_congr rfl fun j _ => sq _

/-- `G_K = G^{(i)}_{K₁} ⊗ G^{(j)}_{K₂}` on the two groups of `t` slots. -/
noncomputable def gpair (ε : ℝ) (z z' : W → ℝ) (K : (Fin t → Option W) × (Fin t → Option W)) :
    (Fin t → W) × (Fin t → W) → ℝ :=
  fun κ => gt ε z K.1 κ.1 * gt ε z' K.2 κ.2

theorem gpair_apply (ε : ℝ) (z z' : W → ℝ) (K : (Fin t → Option W) × (Fin t → Option W))
    (κ : (Fin t → W) × (Fin t → W)) : gpair ε z z' K κ = gt ε z K.1 κ.1 * gt ε z' K.2 κ.2 :=
  rfl

theorem gt_comp_perm (ε : ℝ) (z : W → ℝ) (K : Fin t → Option W) (σ : Equiv.Perm (Fin t))
    (κ : Fin t → W) : gt ε z K (κ ∘ σ) = gt ε z (K ∘ σ.symm) κ := by
  simp only [gt_apply, Function.comp_apply]
  rw [← prod_perm σ fun r => gv ε z (K (σ.symm r)) (κ r)]
  simp

theorem gpair_slotPerm (ε : ℝ) (z z' : W → ℝ) (K : (Fin t → Option W) × (Fin t → Option W))
    (σ τ : Equiv.Perm (Fin t)) (κ : (Fin t → W) × (Fin t → W)) :
    gpair ε z z' K (slotPerm σ τ κ) = gpair ε z z' ((slotPerm σ τ).symm K) κ := by
  simp only [gpair_apply, slotPerm_apply, gt_comp_perm]
  rfl

/-- **`Π Σ Π ⪯ Σ`, in the trace**: `∑_K ‖A Π G_K‖² ≤ ∑_K ‖A G_K‖²`. -/
theorem sum_norm_symm_le (A : Matrix ((Fin t → W) × (Fin t → W)) ((Fin t → W) × (Fin t → W)) ℝ)
    (ε : ℝ) (z z' : W → ℝ) :
    ∑ K, (A *ᵥ symmT t (gpair ε z z' K)) ⬝ᵥ (A *ᵥ symmT t (gpair ε z z' K)) ≤
      ∑ K, (A *ᵥ gpair ε z z' K) ⬝ᵥ (A *ᵥ gpair ε z z' K) := by
  have hre : ∀ σ τ : Equiv.Perm (Fin t),
      ∑ K, (A *ᵥ fun κ => gpair ε z z' K (slotPerm σ τ κ)) ⬝ᵥ
        (A *ᵥ fun κ => gpair ε z z' K (slotPerm σ τ κ)) =
      ∑ K, (A *ᵥ gpair ε z z' K) ⬝ᵥ (A *ᵥ gpair ε z z' K) := fun σ τ => by
    simp only [gpair_slotPerm]
    exact Fintype.sum_equiv (slotPerm σ τ).symm _
      (fun K => (A *ᵥ gpair ε z z' K) ⬝ᵥ (A *ᵥ gpair ε z z' K)) fun K => rfl
  calc ∑ K, (A *ᵥ symmT t (gpair ε z z' K)) ⬝ᵥ (A *ᵥ symmT t (gpair ε z z' K))
      ≤ ∑ K, ((t.factorial : ℝ) ^ 2)⁻¹ * ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t),
          (A *ᵥ fun κ => gpair ε z z' K (slotPerm σ τ κ)) ⬝ᵥ
            (A *ᵥ fun κ => gpair ε z z' K (slotPerm σ τ κ)) :=
        Finset.sum_le_sum fun K _ => norm_mulVec_symmT_le A _
    _ = ((t.factorial : ℝ) ^ 2)⁻¹ * ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t),
          ∑ K, (A *ᵥ fun κ => gpair ε z z' K (slotPerm σ τ κ)) ⬝ᵥ
            (A *ᵥ fun κ => gpair ε z z' K (slotPerm σ τ κ)) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    _ = ∑ K, (A *ᵥ gpair ε z z' K) ⬝ᵥ (A *ᵥ gpair ε z z' K) := by
        simp only [hre, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        have : ((t.factorial : ℝ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
        field_simp

end Symm

section Slots

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {t : ℕ}

/-- `∑_o ‖g_o‖² = tr M = (1 - ε)‖z‖² + ε`. -/
theorem sum_dot_gv [Nonempty (α × β)] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z : α × β → ℝ) :
    ∑ o, gv ε z o ⬝ᵥ gv ε z o = (1 - ε) * (z ⬝ᵥ z) + ε := by
  simp only [dotProduct]
  rw [Finset.sum_comm]
  simp only [gv_sum hε0 hε1, ite_true, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  rw [mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := α × β))]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

theorem gpair_eq_slotVec (ε : ℝ) (z z' : α × β → ℝ)
    (K : (Fin t → Option (α × β)) × (Fin t → Option (α × β))) :
    gpair ε z z' K = slotVec fun r => tv (gv ε z (K.1 r)) (gv ε z' (K.2 r)) := by
  ext κ
  simp only [gpair_apply, gt_apply, slotVec_apply, tv_apply, Finset.prod_mul_distrib]

/-- `∑_K ‖A G_K‖²` factors over the slot pairs. -/
theorem sum_norm_aMat_gpair (l : ℕ) (P : Matrix (α × β) (α × β) ℝ) (ε : ℝ)
    (z z' : α × β → ℝ) :
    ∑ K, (aMat (t := t) l P *ᵥ gpair ε z z' K) ⬝ᵥ (aMat l P *ᵥ gpair ε z z' K) =
      ∏ r : Fin t, ∑ o : Option (α × β) × Option (α × β),
        ((if (r : ℕ) < l then crossP P else 1) *ᵥ tv (gv ε z o.1) (gv ε z' o.2)) ⬝ᵥ
          ((if (r : ℕ) < l then crossP P else 1) *ᵥ tv (gv ε z o.1) (gv ε z' o.2)) := by
  simp only [gpair_eq_slotVec, aMat, slotMat_mulVec, dot_slotVec]
  exact sum_prod_slots fun r o =>
    ((if (r : ℕ) < l then crossP P else 1) *ᵥ tv (gv ε z o.1) (gv ε z' o.2)) ⬝ᵥ
      ((if (r : ℕ) < l then crossP P else 1) *ᵥ tv (gv ε z o.1) (gv ε z' o.2))

/-- An untested slot pair: `∑_o ‖g_{o₁} ⊗ g'_{o₂}‖² = tr M tr M' = 1` for unit `z`, `z'`. -/
theorem slot_untested [Nonempty (α × β)] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {z z' : α × β → ℝ}
    (hz : z ⬝ᵥ z = 1) (hz' : z' ⬝ᵥ z' = 1) :
    ∑ o : Option (α × β) × Option (α × β),
      ((1 : Matrix ((α × β) × (α × β)) ((α × β) × (α × β)) ℝ) *ᵥ tv (gv ε z o.1) (gv ε z' o.2)) ⬝ᵥ
        ((1 : Matrix ((α × β) × (α × β)) ((α × β) × (α × β)) ℝ) *ᵥ
          tv (gv ε z o.1) (gv ε z' o.2)) = 1 := by
  simp only [one_mulVec, dot_tv]
  refine (sum_prod_mul (fun o => gv ε z o ⬝ᵥ gv ε z o) (fun o => gv ε z' o ⬝ᵥ gv ε z' o)).trans ?_
  rw [sum_dot_gv hε0 hε1, sum_dot_gv hε0 hε1, hz, hz']
  ring

/-- A tested slot pair: `∑_o ‖crossP P (g_{o₁} ⊗ g'_{o₂})‖² ≤ f + 2ε`, `f = ‖P(ξ ⊗ υ')‖²`
("mixing increases each success probability by at most `2ε`", line 1067). -/
theorem slot_tested [Nonempty (α × β)] {P : Matrix (α × β) (α × β) ℝ} (hs : Pᵀ = P) (hi : P * P = P)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {ξ ξ' : α → ℝ} {υ υ' : β → ℝ}
    (hξ : ξ ⬝ᵥ ξ = 1) (hυ : υ ⬝ᵥ υ = 1) (hξ' : ξ' ⬝ᵥ ξ' = 1) (hυ' : υ' ⬝ᵥ υ' = 1) :
    ∑ o : Option (α × β) × Option (α × β),
      (crossP P *ᵥ tv (gv ε (tv ξ υ) o.1) (gv ε (tv ξ' υ') o.2)) ⬝ᵥ
        (crossP P *ᵥ tv (gv ε (tv ξ υ) o.1) (gv ε (tv ξ' υ') o.2)) ≤
      pairResp P ξ υ' + 2 * ε := by
  set G : Option (α × β) × Option (α × β) → (α × β) × (α × β) → ℝ :=
    fun o => tv (gv ε (tv ξ υ) o.1) (gv ε (tv ξ' υ') o.2) with hG
  have hmem : ((none, none) : Option (α × β) × Option (α × β)) ∈ Finset.univ :=
    Finset.mem_univ _
  -- the total mass
  have htot : ∑ o, G o ⬝ᵥ G o = 1 := by
    simp only [hG, dot_tv]
    refine (sum_prod_mul (fun o => gv ε (tv ξ υ) o ⬝ᵥ gv ε (tv ξ υ) o)
      (fun o => gv ε (tv ξ' υ') o ⬝ᵥ gv ε (tv ξ' υ') o)).trans ?_
    rw [sum_dot_gv hε0 hε1, sum_dot_gv hε0 hε1, dot_tv_self hξ hυ, dot_tv_self hξ' hυ']
    ring
  -- the unmixed term
  have hnn : G (none, none) = sep ((1 - ε) • tv ξ υ') υ ξ' := by
    ext y
    simp only [hG, tv_apply, gv_none, sep_apply, Pi.smul_apply, smul_eq_mul]
    have : Real.sqrt (1 - ε) * Real.sqrt (1 - ε) = 1 - ε := Real.mul_self_sqrt (by linarith)
    linear_combination (ξ y.1.1 * υ y.1.2 * (ξ' y.2.1 * υ' y.2.2)) * this
  have hGnn : G (none, none) ⬝ᵥ G (none, none) = (1 - ε) ^ 2 := by
    rw [hnn, dot_sep, smul_dotProduct, dotProduct_smul, dot_tv_self hξ hυ', hυ, hξ']
    simp only [smul_eq_mul]
    ring
  have hPnn : (crossP P *ᵥ G (none, none)) ⬝ᵥ (crossP P *ᵥ G (none, none)) =
      (1 - ε) ^ 2 * pairResp P ξ υ' := by
    rw [hnn, crossP_mulVec_sep, dot_sep, hυ, hξ', mulVec_smul, smul_dotProduct, dotProduct_smul,
      pairResp]
    simp only [smul_eq_mul]
    ring
  have hf : 0 ≤ pairResp P ξ υ' := dot_self_nonneg _
  have hrest : ∑ o ∈ Finset.univ.erase (none, none),
      (crossP P *ᵥ G o) ⬝ᵥ (crossP P *ᵥ G o) ≤
      ∑ o ∈ Finset.univ.erase (none, none), G o ⬝ᵥ G o :=
    Finset.sum_le_sum fun o _ => dot_crossP_le hs hi (G o)
  have h1 := Finset.add_sum_erase Finset.univ (fun o => (crossP P *ᵥ G o) ⬝ᵥ (crossP P *ᵥ G o))
    hmem
  have h2 := Finset.add_sum_erase Finset.univ (fun o => G o ⬝ᵥ G o) hmem
  rw [← h1, hPnn]
  rw [htot, hGnn] at h2
  have hε2 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- **`tr(Σ A)` for one pair of labels** (lines 1061 and 1066–1067):
`∑_K ‖A G_K‖² ≤ (f(i, j) + 2ε)^l`, `f(i, j) = ‖P(ξ_i ⊗ υ_j)‖²`. -/
theorem sum_norm_aMat_gpair_le [Nonempty (α × β)] (l : ℕ) (hl : l ≤ t) {P : Matrix (α × β) (α × β) ℝ}
    (hs : Pᵀ = P) (hi : P * P = P) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {ξ ξ' : α → ℝ}
    {υ υ' : β → ℝ} (hξ : ξ ⬝ᵥ ξ = 1) (hυ : υ ⬝ᵥ υ = 1) (hξ' : ξ' ⬝ᵥ ξ' = 1)
    (hυ' : υ' ⬝ᵥ υ' = 1) :
    ∑ K, (aMat (t := t) l P *ᵥ gpair ε (tv ξ υ) (tv ξ' υ') K) ⬝ᵥ
      (aMat l P *ᵥ gpair ε (tv ξ υ) (tv ξ' υ') K) ≤ (pairResp P ξ υ' + 2 * ε) ^ l := by
  rw [sum_norm_aMat_gpair]
  have hslot : ∀ r : Fin t, ∑ o : Option (α × β) × Option (α × β),
      ((if (r : ℕ) < l then crossP P else 1) *ᵥ tv (gv ε (tv ξ υ) o.1) (gv ε (tv ξ' υ') o.2))
        ⬝ᵥ ((if (r : ℕ) < l then crossP P else 1) *ᵥ
          tv (gv ε (tv ξ υ) o.1) (gv ε (tv ξ' υ') o.2)) ≤
      if (r : ℕ) < l then pairResp P ξ υ' + 2 * ε else 1 := fun r => by
    by_cases hr : (r : ℕ) < l
    · simp only [hr, ite_true]
      exact slot_tested hs hi hε0 hε1 hξ hυ hξ' hυ'
    · simp only [hr, ite_false]
      exact (slot_untested hε0 hε1 (dot_tv_self hξ hυ) (dot_tv_self hξ' hυ')).le
  have hf : 0 ≤ pairResp P ξ υ' := dot_self_nonneg _
  calc _ ≤ ∏ r : Fin t, (if (r : ℕ) < l then pairResp P ξ υ' + 2 * ε else 1) :=
        Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun o _ => dot_self_nonneg _)
          fun r _ => hslot r
    _ = (pairResp P ξ υ' + 2 * ε) ^ l := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          Fin.card_filter_val_lt]
        congr 1
        omega

end Slots

end CommunicationComplexity.SubpolyRank.Samples.Compare
