import CommunicationComplexity.Bounds.SubpolyRank.Heat.Pins
import CommunicationComplexity.Bounds.SubpolyRank.Heat.ProductRule

/-!
# Fock norms of polynomial vectors

Tools for the proof of (3.7) (Luo, §3.3, lines 345–373 of the source). The objects there are
polynomials with values in a coordinate space, `Y : K → Pol n`, measured by the Fock norm summed
over the coordinates (the Gaussian `L²` norm of a Hilbert-valued polynomial):
`pn Y = (∑_k ‖Y_k‖²)^{1/2}` (`pn`, `pn2`). A linear map `G` between coordinate spaces acts on
such a vector coefficientwise (`papp`); the coefficient of `g^α` of the result is `G` applied to
the coefficient slice `sl α Y` (`sl_papp`). Hence:

* `pn_add_le`, `pn_sum_le`, `pn_smul`: `pn` is a seminorm (the coefficient vectors, weighted by
  `√(α!)`, embed it isometrically into a Euclidean space, `pn_eq_norm_emb`);
* `pn2_le_of_sl`, `pn_le_of_sl`: an inequality between coefficient slices, uniform in `α`, gives
  the same inequality between Fock norms. This is the paper's remark that `V^* V ⪯ Φ^* Φ`
  survives tensoring with the Fock factor (milestone-0 report, `sec3-heat.md`, F5);
* `kron` bounds: `‖(F ⊗ G) y‖² ≤ ‖G‖² ∑_c ‖F y_{·c}‖²` and `≤ ‖F‖² ∑_a ‖G y_{a·}‖²`
  (`norm_kron_sq_le_left`, `norm_kron_sq_le_right`).
-/

namespace CommunicationComplexity.SubpolyRank.Heat.ErrorEst

open MvPolynomial Finset
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### Matrix entries -/

/-- A linear map between coordinate spaces in terms of its matrix entries. -/
theorem apply_eq_sum {K K' : Type*} [Fintype K] [DecidableEq K]
    (G : EuclideanSpace ℝ K →ₗ[ℝ] EuclideanSpace ℝ K') (x : EuclideanSpace ℝ K) (k' : K') :
    G x k' = ∑ k, G (EuclideanSpace.single k 1) k' * x k := by
  conv_lhs => rw [← (EuclideanSpace.basisFun K ℝ).sum_repr x]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem clm_apply_eq_sum {K K' : Type*} [Fintype K] [DecidableEq K] [Fintype K']
    (G : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K') (x : EuclideanSpace ℝ K) (k' : K') :
    G x k' = ∑ k, ent G k' k * x k :=
  apply_eq_sum (G : EuclideanSpace ℝ K →ₗ[ℝ] EuclideanSpace ℝ K') x k'

/-! ### Polynomial vectors and their Fock norm -/

section Vec

variable {K : Type*} [Fintype K]

/-- `‖Y‖₂² = ∑_k ‖Y_k‖²` for a polynomial vector `Y`. -/
noncomputable def pn2 (Y : K → Pol n) : ℝ := ∑ k, fockSq (Y k)

/-- `‖Y‖₂`. -/
noncomputable def pn (Y : K → Pol n) : ℝ := √(pn2 Y)

theorem pn2_nonneg (Y : K → Pol n) : 0 ≤ pn2 Y := sum_nonneg fun _ _ => fockSq_nonneg _

theorem pn_nonneg (Y : K → Pol n) : 0 ≤ pn Y := Real.sqrt_nonneg _

theorem pn_sq (Y : K → Pol n) : pn Y ^ 2 = pn2 Y := Real.sq_sqrt (pn2_nonneg Y)

/-- The coefficient slice `(Y_k)_α`, a vector of the coordinate space. -/
noncomputable def sl (α : Fin n →₀ ℕ) (Y : K → Pol n) : EuclideanSpace ℝ K :=
  WithLp.toLp 2 fun k => (Y k).coeff α

/-- All monomials occurring in `Y`. -/
noncomputable def supp (Y : K → Pol n) : Finset (Fin n →₀ ℕ) :=
  univ.biUnion fun k => (Y k).support

theorem subset_supp (Y : K → Pol n) (k : K) : (Y k).support ⊆ supp Y :=
  subset_biUnion_of_mem (fun k => (Y k).support) (mem_univ k)

theorem pn2_eq_sum {Y : K → Pol n} {S : Finset (Fin n →₀ ℕ)} (hS : ∀ k, (Y k).support ⊆ S) :
    pn2 Y = ∑ α ∈ S, (mfact α : ℝ) * ‖sl α Y‖ ^ 2 := by
  unfold pn2 fockSq
  simp_rw [fock_eq_left (hS _), EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun α _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [sl]
  ring

/-- The weighted coefficients `√(α!) (Y_k)_α`, `α ∈ S`. -/
noncomputable def emb (S : Finset (Fin n →₀ ℕ)) (Y : K → Pol n) : EuclideanSpace ℝ (S × K) :=
  WithLp.toLp 2 fun p => √(mfact p.1.1 : ℝ) * (Y p.2).coeff p.1.1

theorem norm_emb_sq {Y : K → Pol n} {S : Finset (Fin n →₀ ℕ)} (hS : ∀ k, (Y k).support ⊆ S) :
    ‖emb S Y‖ ^ 2 = pn2 Y := by
  rw [EuclideanSpace.real_norm_sq_eq, pn2_eq_sum hS, Fintype.sum_prod_type,
    ← Finset.sum_coe_sort S]
  refine sum_congr rfl fun α _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [emb, sl, mul_pow, Real.sq_sqrt (mfact_pos _).le]

theorem pn_eq_norm_emb {Y : K → Pol n} {S : Finset (Fin n →₀ ℕ)}
    (hS : ∀ k, (Y k).support ⊆ S) : pn Y = ‖emb S Y‖ := by
  rw [pn, ← norm_emb_sq hS, Real.sqrt_sq (norm_nonneg _)]

omit [Fintype K] in
theorem emb_add (S : Finset (Fin n →₀ ℕ)) (Y Y' : K → Pol n) :
    emb S (Y + Y') = emb S Y + emb S Y' := by
  ext p
  simp [emb, mul_add]

theorem pn_add_le (Y Y' : K → Pol n) : pn (Y + Y') ≤ pn Y + pn Y' := by
  classical
  have h1 : ∀ k, (Y k).support ⊆ supp Y ∪ supp Y' :=
    fun k => (subset_supp Y k).trans subset_union_left
  have h2 : ∀ k, (Y' k).support ⊆ supp Y ∪ supp Y' :=
    fun k => (subset_supp Y' k).trans subset_union_right
  have h3 : ∀ k, ((Y + Y') k).support ⊆ supp Y ∪ supp Y' := fun k =>
    support_add.trans (union_subset_union (subset_supp Y k) (subset_supp Y' k))
  rw [pn_eq_norm_emb h1, pn_eq_norm_emb h2, pn_eq_norm_emb h3, emb_add]
  exact norm_add_le _ _

theorem pn2_smul (c : ℝ) (Y : K → Pol n) : pn2 (c • Y) = c ^ 2 * pn2 Y := by
  unfold pn2 fockSq
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, fock_smul_left, fock_smul_right]
  ring

theorem pn_smul (c : ℝ) (Y : K → Pol n) : pn (c • Y) = |c| * pn Y := by
  rw [pn, pn2_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, pn]

@[simp] theorem pn2_zero : pn2 (0 : K → Pol n) = 0 := by
  simp [pn2, fockSq, fock]

@[simp] theorem pn_zero : pn (0 : K → Pol n) = 0 := by simp [pn]

theorem pn_sum_le {ι : Type*} (s : Finset ι) (Y : ι → K → Pol n) :
    pn (∑ i ∈ s, Y i) ≤ ∑ i ∈ s, pn (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (pn_add_le _ _).trans (by linarith)

theorem pn_neg (Y : K → Pol n) : pn (-Y) = pn Y := by
  rw [show -Y = (-1 : ℝ) • Y by simp, pn_smul]
  simp

theorem pn_sub_le (Y Y' : K → Pol n) : pn (Y - Y') ≤ pn Y + pn Y' := by
  rw [sub_eq_add_neg]
  exact (pn_add_le _ _).trans (by rw [pn_neg])

/-- Reindexing the coordinates does not change the norm. -/
theorem pn2_comp_equiv {K' : Type*} [Fintype K'] (e : K' ≃ K) (Y : K → Pol n) :
    pn2 (Y ∘ e) = pn2 Y :=
  Equiv.sum_comp e (fun k => fockSq (Y k))

/-- Slicewise comparison: if every coefficient slice of `Y` is bounded by `c` times the slices
of a family `Y'_j`, then so is the Fock norm. -/
theorem pn2_le_of_sl {K' J : Type*} [Fintype K'] [Fintype J] (Y : K → Pol n)
    (Y' : J → K' → Pol n) (c : ℝ)
    (h : ∀ α, ‖sl α Y‖ ^ 2 ≤ c * ∑ j, ‖sl α (Y' j)‖ ^ 2) :
    pn2 Y ≤ c * ∑ j, pn2 (Y' j) := by
  classical
  set S := supp Y ∪ univ.biUnion fun j => supp (Y' j)
  have h1 : ∀ k, (Y k).support ⊆ S := fun k => (subset_supp Y k).trans subset_union_left
  have h2 : ∀ j k, (Y' j k).support ⊆ S := fun j k =>
    (subset_supp (Y' j) k).trans ((subset_biUnion_of_mem (fun j => supp (Y' j)) (mem_univ j)).trans
      subset_union_right)
  rw [pn2_eq_sum h1]
  simp_rw [pn2_eq_sum (h2 _)]
  rw [Finset.sum_comm, mul_sum]
  refine sum_le_sum fun α _ => ?_
  calc (mfact α : ℝ) * ‖sl α Y‖ ^ 2 ≤ (mfact α : ℝ) * (c * ∑ j, ‖sl α (Y' j)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h α) (mfact_pos α).le
    _ = c * ∑ j, (mfact α : ℝ) * ‖sl α (Y' j)‖ ^ 2 := by
        rw [mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun j _ => by ring

theorem pn_le_of_sl {K' : Type*} [Fintype K'] (Y : K → Pol n) (Y' : K' → Pol n) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ α, ‖sl α Y‖ ≤ c * ‖sl α Y'‖) : pn Y ≤ c * pn Y' := by
  have h2 : pn2 Y ≤ c ^ 2 * ∑ _j : Unit, pn2 Y' := pn2_le_of_sl Y (fun _ => Y') (c ^ 2)
    fun α => by
      rw [Fintype.sum_unique, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h α) 2
  rw [Fintype.sum_unique] at h2
  rw [pn, pn, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt h2

/-! ### Linear maps acting on polynomial vectors -/

variable [DecidableEq K]

/-- `G Y`, coefficientwise: `(G Y)_{k'} = ∑_k G_{k' k} Y_k`. -/
noncomputable def papp {K' : Type*} (G : EuclideanSpace ℝ K →ₗ[ℝ] EuclideanSpace ℝ K')
    (Y : K → Pol n) : K' → Pol n :=
  fun k' => ∑ k, (G (EuclideanSpace.single k 1)) k' • Y k

theorem sl_papp {K' : Type*} (G : EuclideanSpace ℝ K →ₗ[ℝ] EuclideanSpace ℝ K')
    (α : Fin n →₀ ℕ) (Y : K → Pol n) : sl α (papp G Y) = G (sl α Y) := by
  ext k'
  simp only [sl, papp, coeff_sum, coeff_smul, smul_eq_mul]
  rw [apply_eq_sum G]

theorem papp_add_map {K' : Type*} (G G' : EuclideanSpace ℝ K →ₗ[ℝ] EuclideanSpace ℝ K')
    (Y : K → Pol n) : papp (G + G') Y = papp G Y + papp G' Y := by
  funext k'
  simp [papp, add_smul, sum_add_distrib]

theorem papp_sum {K' ι : Type*} (G : EuclideanSpace ℝ K →ₗ[ℝ] EuclideanSpace ℝ K')
    (s : Finset ι) (Y : ι → K → Pol n) : papp G (∑ i ∈ s, Y i) = ∑ i ∈ s, papp G (Y i) := by
  funext k'
  simp only [papp, Finset.sum_apply, smul_sum]
  exact sum_comm

theorem papp_smul {K' : Type*} (G : EuclideanSpace ℝ K →ₗ[ℝ] EuclideanSpace ℝ K')
    (c : ℝ) (Y : K → Pol n) : papp G (c • Y) = c • papp G Y := by
  funext k'
  simp only [papp, Pi.smul_apply, smul_sum]
  exact sum_congr rfl fun k _ => smul_comm _ _ _

end Vec

/-! ### Kronecker products -/

section Kron

variable {α β γ δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] [DecidableEq γ]
  [Fintype δ]

theorem kron_apply (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) (y : EuclideanSpace ℝ (α × γ))
    (q : β × δ) : kron F G y q = ∑ p, ent F q.1 p.1 * ent G q.2 p.2 * y p := rfl

/-- `F ⊗ G` as a linear map. -/
noncomputable def kronL (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) :
    EuclideanSpace ℝ (α × γ) →ₗ[ℝ] EuclideanSpace ℝ (β × δ) where
  toFun := kron F G
  map_add' x y := by
    ext q
    simp only [kron_apply, PiLp.add_apply, mul_add, sum_add_distrib]
  map_smul' c x := by
    ext q
    simp only [kron_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun p _ => by ring

theorem kronL_apply (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) (y : EuclideanSpace ℝ (α × γ)) :
    kronL F G y = kron F G y := rfl

theorem ent_add {α' β' : Type*} [Fintype α'] [DecidableEq α'] [Fintype β']
    (F F' : EuclideanSpace ℝ α' →L[ℝ] EuclideanSpace ℝ β') (b : β') (a : α') :
    ent (F + F') b a = ent F b a + ent F' b a := by
  simp [ent]

theorem kronL_add_left (F F' : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) :
    kronL (F + F') G = kronL F G + kronL F' G := by
  ext y q
  simp only [kronL_apply, LinearMap.add_apply, PiLp.add_apply, kron_apply, ent_add, add_mul,
    sum_add_distrib]

theorem kronL_add_right (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G G' : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) :
    kronL F (G + G') = kronL F G + kronL F G' := by
  ext y q
  simp only [kronL_apply, LinearMap.add_apply, PiLp.add_apply, kron_apply, ent_add, mul_add,
    add_mul, sum_add_distrib]

/-- The column `y_{·c}`. -/
noncomputable def col (c : γ) (y : EuclideanSpace ℝ (α × γ)) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 fun a => y (a, c)

/-- The row `y_{a·}`. -/
noncomputable def row (a : α) (y : EuclideanSpace ℝ (α × γ)) : EuclideanSpace ℝ γ :=
  WithLp.toLp 2 fun c => y (a, c)

theorem norm_sq_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (y : EuclideanSpace ℝ (ι × κ)) :
    ‖y‖ ^ 2 = ∑ i, ‖(WithLp.toLp 2 fun k => y (i, k) : EuclideanSpace ℝ κ)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [EuclideanSpace.real_norm_sq_eq]

theorem norm_sq_prod' {ι κ : Type*} [Fintype ι] [Fintype κ] (y : EuclideanSpace ℝ (ι × κ)) :
    ‖y‖ ^ 2 = ∑ k, ‖(WithLp.toLp 2 fun i => y (i, k) : EuclideanSpace ℝ ι)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right]
  simp only [EuclideanSpace.real_norm_sq_eq]

/-- `‖(F ⊗ G) y‖² ≤ ‖G‖² ∑_c ‖F y_{·c}‖²`. -/
theorem norm_kron_sq_le_left (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) (y : EuclideanSpace ℝ (α × γ)) :
    ‖kron F G y‖ ^ 2 ≤ ‖G‖ ^ 2 * ∑ c, ‖F (col c y)‖ ^ 2 := by
  set z : β → EuclideanSpace ℝ γ := fun b => WithLp.toLp 2 fun c => F (col c y) b
  have hz : ∀ b d, kron F G y (b, d) = G (z b) d := by
    intro b d
    rw [kron_apply, clm_apply_eq_sum G, Fintype.sum_prod_type, Finset.sum_comm]
    refine sum_congr rfl fun c _ => ?_
    simp only [z, clm_apply_eq_sum F, col, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [norm_sq_prod]
  simp_rw [hz]
  have : ∀ b, ‖(WithLp.toLp 2 fun d => G (z b) d : EuclideanSpace ℝ δ)‖ = ‖G (z b)‖ :=
    fun b => rfl
  simp_rw [this]
  calc ∑ b, ‖G (z b)‖ ^ 2 ≤ ∑ b, ‖G‖ ^ 2 * ‖z b‖ ^ 2 := sum_le_sum fun b _ => by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (G.le_opNorm _) 2
    _ = ‖G‖ ^ 2 * ∑ c, ‖F (col c y)‖ ^ 2 := by
        rw [← mul_sum]
        congr 1
        simp only [z, EuclideanSpace.real_norm_sq_eq]
        exact sum_comm

/-- `‖(F ⊗ G) y‖² ≤ ‖F‖² ∑_a ‖G y_{a·}‖²`. -/
theorem norm_kron_sq_le_right (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (G : EuclideanSpace ℝ γ →L[ℝ] EuclideanSpace ℝ δ) (y : EuclideanSpace ℝ (α × γ)) :
    ‖kron F G y‖ ^ 2 ≤ ‖F‖ ^ 2 * ∑ a, ‖G (row a y)‖ ^ 2 := by
  set z : δ → EuclideanSpace ℝ α := fun d => WithLp.toLp 2 fun a => G (row a y) d
  have hz : ∀ b d, kron F G y (b, d) = F (z d) b := by
    intro b d
    rw [kron_apply, clm_apply_eq_sum F, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [z, clm_apply_eq_sum G, row, mul_sum]
    exact sum_congr rfl fun c _ => by ring
  rw [norm_sq_prod']
  simp_rw [hz]
  have : ∀ d, ‖(WithLp.toLp 2 fun b => F (z d) b : EuclideanSpace ℝ β)‖ = ‖F (z d)‖ :=
    fun d => rfl
  simp_rw [this]
  calc ∑ d, ‖F (z d)‖ ^ 2 ≤ ∑ d, ‖F‖ ^ 2 * ‖z d‖ ^ 2 := sum_le_sum fun d _ => by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm _) 2
    _ = ‖F‖ ^ 2 * ∑ a, ‖G (row a y)‖ ^ 2 := by
        rw [← mul_sum]
        congr 1
        simp only [z, EuclideanSpace.real_norm_sq_eq]
        exact sum_comm

end Kron

end CommunicationComplexity.SubpolyRank.Heat.ErrorEst
