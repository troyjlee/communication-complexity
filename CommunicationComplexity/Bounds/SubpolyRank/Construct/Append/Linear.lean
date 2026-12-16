import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Pins

/-!
# Linear algebra for the appends: matrices, columns and continuity

Helper facts for `Append/Glue.lean`: entries of `matCLM`, continuity of maps into coordinate spaces
and into spaces of operators (through their entries), the column calculus of `colMap` (norms,
inner products, composition, adjoints; `tensIdL R = colMap R`), the norm of `onFirst`, and
positive square roots acting on fixed vectors.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open Heat Heat.Initial CubeRootRank
open scoped InnerProductSpace

section Mat

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]

theorem matCLM_apply (M : Matrix β α ℝ) (x : EuclideanSpace ℝ α) (b : β) :
    matCLM M x b = ∑ a, M b a * x a := by
  simp [matCLM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem ent_matCLM (M : Matrix β α ℝ) (b : β) (a : α) : ent (matCLM M) b a = M b a := by
  rw [ent, matCLM_apply]
  simp

theorem matCLM_ent (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) :
    matCLM (Matrix.of fun b a => ent F b a) = F := by
  ext x b
  rw [matCLM_apply, apply_eq_sum_ent F x b]
  rfl

theorem continuous_matCLM : Continuous (matCLM : Matrix β α ℝ → _) := by
  let Lm : Matrix β α ℝ →ₗ[ℝ] (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) :=
    (LinearMap.toContinuousLinearMap : (EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ β) ≃ₗ[ℝ]
      _).toLinearMap ∘ₗ (Matrix.toEuclideanLin : Matrix β α ℝ ≃ₗ[ℝ] _).toLinearMap
  exact Lm.continuous_of_finiteDimensional

variable {Z : Type*} [TopologicalSpace Z]

theorem continuous_euc {ι : Type*} [Fintype ι] {f : Z → EuclideanSpace ℝ ι}
    (h : ∀ i, Continuous fun z => f z i) : Continuous f :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi h)

theorem continuous_euc_apply {ι : Type*} [Fintype ι] {f : Z → EuclideanSpace ℝ ι}
    (hf : Continuous f) (i : ι) : Continuous fun z => f z i :=
  (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hf)

theorem continuous_ent (b : β) (a : α) :
    Continuous fun F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β => ent F b a :=
  continuous_euc_apply (continuous_eval_const _) b

theorem continuous_clm {f : Z → EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β}
    (h : ∀ b a, Continuous fun z => ent (f z) b a) : Continuous f := by
  have hf : f = fun z => matCLM (Matrix.of fun b a => ent (f z) b a) :=
    funext fun z => (matCLM_ent _).symm
  rw [hf]
  exact continuous_matCLM.comp (continuous_pi fun b => continuous_pi fun a => h b a)

end Mat

/-! ### Columns -/

section Col

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem norm_sq_eq_sum_col (Y : EuclideanSpace ℝ (α × γ)) : ‖Y‖ ^ 2 = ∑ c, ‖col Y c‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right]
  simp only [EuclideanSpace.real_norm_sq_eq, col_apply]

theorem inner_eq_sum_col (Y Y' : EuclideanSpace ℝ (α × γ)) :
    ⟪Y, Y'⟫_ℝ = ∑ c, ⟪col Y c, col Y' c⟫_ℝ := by
  simp only [PiLp.inner_apply, col_apply, Fintype.sum_prod_type_right]

theorem norm_colMap_le (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (Y : EuclideanSpace ℝ (α × γ)) : ‖colMap F Y‖ ≤ ‖F‖ * ‖Y‖ := by
  have h : ‖colMap F Y‖ ^ 2 ≤ (‖F‖ * ‖Y‖) ^ 2 := by
    rw [norm_sq_eq_sum_col, mul_pow, norm_sq_eq_sum_col Y, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [col_colMap, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

theorem opNorm_colMap_le (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) :
    ‖(colMap F : EuclideanSpace ℝ (α × γ) →L[ℝ] _)‖ ≤ ‖F‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_colMap_le F)

theorem colMap_comp {δ : Type*} [Fintype δ] (F : EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ δ)
    (G : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) :
    (colMap (F ∘L G) : EuclideanSpace ℝ (α × γ) →L[ℝ] _) = colMap F ∘L colMap G := by
  ext Y q
  simp only [colMap_apply, ContinuousLinearMap.comp_apply, col_colMap]

theorem inner_colMap_left (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β)
    (Y : EuclideanSpace ℝ (α × γ)) (Y' : EuclideanSpace ℝ (β × γ)) :
    ⟪colMap F Y, Y'⟫_ℝ = ⟪Y, colMap (ContinuousLinearMap.adjoint F) Y'⟫_ℝ := by
  rw [inner_eq_sum_col, inner_eq_sum_col]
  simp only [col_colMap, ContinuousLinearMap.adjoint_inner_right]

theorem colMap_adjoint (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) :
    ContinuousLinearMap.adjoint (colMap F : EuclideanSpace ℝ (α × γ) →L[ℝ] _) =
      colMap (ContinuousLinearMap.adjoint F) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro Y' Y
  rw [real_inner_comm, ← inner_colMap_left, real_inner_comm]

theorem colMap_zero :
    (colMap (0 : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) :
      EuclideanSpace ℝ (α × γ) →L[ℝ] _) = 0 := by
  ext Y q
  simp [colMap_apply]

theorem colMap_one :
    (colMap (1 : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α) :
      EuclideanSpace ℝ (α × γ) →L[ℝ] _) = 1 := by
  ext Y q
  simp [colMap_apply]

theorem colMap_sub (F G : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) :
    (colMap (F - G) : EuclideanSpace ℝ (α × γ) →L[ℝ] _) = colMap F - colMap G := by
  ext Y q
  simp [colMap_apply]

variable [DecidableEq α] [DecidableEq γ]

theorem continuous_colMap :
    Continuous fun F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β =>
      (colMap F : EuclideanSpace ℝ (α × γ) →L[ℝ] _) := by
  refine continuous_clm fun q q' => ?_
  simp only [ent, colMap_apply]
  exact continuous_euc_apply (continuous_eval_const _) q.1

omit [Fintype β] in
theorem tensIdL_eq_colMap (R : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α) :
    (tensIdL R : EuclideanSpace ℝ (α × γ) →L[ℝ] _) = colMap R := by
  ext w q
  rw [tensIdL, matCLM_apply, colMap_apply, apply_eq_sum_ent R, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single q.2]
  · simp [col]
  · intro c _ hc
    simp [Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ _) h

end Col

/-! ### `onFirst` -/

/-- Words on `a + s'` slots as pairs of words. -/
def appendEquiv (ι : Type*) (a s' : ℕ) : (Fin a → ι) × (Fin s' → ι) ≃ (Fin (a + s') → ι) where
  toFun p := Fin.append p.1 p.2
  invFun κ := (fun i => κ (Fin.castAdd s' i), fun j => κ (Fin.natAdd a j))
  left_inv p := by ext i <;> simp
  right_inv κ := Fin.append_castAdd_natAdd

theorem norm_onFirst_le {ι β : Type*} [Fintype ι] [Fintype β] {a s' : ℕ}
    (F : TPow ι a →L[ℝ] EuclideanSpace ℝ β) (Z : TPow ι (a + s')) :
    ‖onFirst F Z‖ ≤ ‖F‖ * ‖Z‖ := by
  have hZ : ‖Z‖ ^ 2 = ∑ ρ : Fin s' → ι,
      ‖(WithLp.toLp 2 fun w : Fin a → ι => Z (Fin.append w ρ) : TPow ι a)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← (appendEquiv ι a s').sum_comp,
      Fintype.sum_prod_type_right]
    simp only [EuclideanSpace.real_norm_sq_eq]
    rfl
  have h : ‖onFirst F Z‖ ^ 2 ≤ (‖F‖ * ‖Z‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right, mul_pow, hZ,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ _ => ?_
    have h1 := F.le_opNorm (WithLp.toLp 2 fun w : Fin a → ι => Z (Fin.append w ρ))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.real_norm_sq_eq] at h2
    rw [← mul_pow]
    exact h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

theorem opNorm_onFirst_le {ι β : Type*} [Fintype ι] [Fintype β] {a s' : ℕ}
    (F : TPow ι a →L[ℝ] EuclideanSpace ℝ β) :
    ‖(onFirst F : TPow ι (a + s') →L[ℝ] _)‖ ≤ ‖F‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_onFirst_le F)

/-! ### Positive square roots -/

section Sqrt

variable {ι : Type*} [Fintype ι]

/-- A symmetric operator `R ≥ 0` with `R² m = m` fixes `m`. -/
theorem fix_of_sq_fix {R : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hpos : ∀ v, 0 ≤ ⟪R v, v⟫_ℝ) {m : EuclideanSpace ℝ ι} (hm : R (R m) = m) : R m = m := by
  set w := R m - m with hw
  have h1 : R w + w = 0 := by
    simp only [hw, map_sub, hm]; abel
  have h2 : ⟪R w, w⟫_ℝ + ‖w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_add_left, h1, inner_zero_left]
  have h3 : ‖w‖ ^ 2 = 0 := by linarith [hpos w, sq_nonneg ‖w‖]
  have : w = 0 := by simpa using h3
  exact sub_eq_zero.mp this

/-- `‖R m‖² = ⟨R² m, m⟩` for symmetric `R`. -/
theorem norm_sq_eq_inner_sq {R : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hsym : ∀ v w, ⟪R v, w⟫_ℝ = ⟪v, R w⟫_ℝ) (m : EuclideanSpace ℝ ι) :
    ‖R m‖ ^ 2 = ⟪R (R m), m⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, hsym, real_inner_comm]

end Sqrt

end CommunicationComplexity.SubpolyRank.Construct.Append
