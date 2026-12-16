import CommunicationComplexity.Bounds.SubpolyRank.Construct.TensorNorm

/-!
# The span of the tensors of a cycle (§4.3, lines 606–611)

"Each component spans at most `r` dimensions by linearity of the preceding fit before columnwise
scaling and zeroing" (Luo §4.3, lines 610–611). At a fixed anchor `x` the points are common to
all columns `y`, so:

* the targets `γ (F_{iy} - F_{xy}) / t^E` are a fixed linear image of the column `F_{·y}`
  (`finrank_span_stageTgt_le`: their span has dimension at most `rank F`);
* a minimal fit (`IsMinFit`: it interpolates and lies in the span of the evaluations) is
  determined by its targets, and the evaluation map is injective on the span of the evaluations;
  so the minimal fits span no more dimensions than their targets (`finrank_span_minFit_le`). This
  is the linearity of lines 529–530 ("For fixed points the minimizing coefficients are linear in the
  target column"), in the form needed here, without constructing the linear map;
* `T_s(y) = cycT … s` is `c_y · Λ_s(wprev x y)` for a scalar `c_y` (`1/a` for a qualified column,
  `0` otherwise) and a linear map `Λ_s = tensLin s ∘ wLin` that does not depend on `y`
  (`cycT_eq_smul`); likewise `u_y = c_y · Λ(wprev x y)` with `Λ = uLin ∘ (tensLin ·) ∘ wLin`.

Hence both the `u_y` and each `T_s(y)` span at most `rank F ≤ r` dimensions
(`finrank_span_cycT_le`, `finrank_span_uVec_le`). As the milestone-0 report notes
(`sec4a-setup.md`, F31), this bounds the span of the whole list `u_y`, not only each component.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Tensor

open Heat
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-! ### Linear algebra -/

/-- Scalar multiples of linear images of a family span at most as many dimensions as the
family. -/
theorem finrank_span_smul_map_le {Y M N : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (f : M →ₗ[ℝ] N) (v : Y → M) (c : Y → ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun y => c y • f (v y))) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
  calc _ ≤ Module.finrank ℝ ((Submodule.span ℝ (Set.range v)).map f) := by
        apply Submodule.finrank_mono
        rw [Submodule.span_le]
        rintro _ ⟨y, rfl⟩
        show c y • f (v y) ∈ _
        rw [← map_smul]
        exact Submodule.mem_map_of_mem
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩))
    _ ≤ _ := Submodule.finrank_map_le f _

/-! ### Minimal fits and their targets -/

section Fit

variable {X : Type*}

/-- The evaluation map `w ↦ (⟨w, evalV (z i)⟩)_i`: the values at the points `z i` of the
polynomial with coefficients `w`. -/
noncomputable def evalMap (gr : τ → ℕ) (S : Finset τ) (b : ℕ) (z : X → EuclideanSpace ℝ τ) :
    EuclideanSpace ℝ (Mon gr S b) →ₗ[ℝ] (X → ℝ) where
  toFun w i := ⟪w, evalV gr S b (z i)⟫_ℝ
  map_add' w w' := by funext i; simp [inner_add_left]
  map_smul' c w := by funext i; simp [real_inner_smul_left]

/-- **Minimal fits are determined linearly by their targets** (lines 529–530): if each `w y` is the
minimal fit of the targets `c y` at common points `z`, the `w y` span at most as many dimensions
as the `c y`. (The evaluation map is injective on the span of the evaluations.) -/
theorem finrank_span_minFit_le {Y : Type*} (gr : τ → ℕ) (S : Finset τ) (b : ℕ)
    (z : X → EuclideanSpace ℝ τ) (c : Y → X → ℝ) (w : Y → EuclideanSpace ℝ (Mon gr S b))
    (hw : ∀ y, IsMinFit gr S b z (c y) (w y)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range w)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range c)) := by
  set P := Submodule.span ℝ (Set.range w) with hPdef
  set K := evalMap gr S b z with hKdef
  have hPS : P ≤ Submodule.span ℝ (Set.range fun i => evalV gr S b (z i)) :=
    Submodule.span_le.2 (by rintro _ ⟨y, rfl⟩; exact (hw y).2)
  have hinj : Function.Injective (K.domRestrict P) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : ∀ i, ⟪(v : EuclideanSpace ℝ (Mon gr S b)), evalV gr S b (z i)⟫_ℝ = 0 :=
      fun i => congrFun hv i
    have hmem : (v : EuclideanSpace ℝ (Mon gr S b)) ∈
        (ℝ ∙ (v : EuclideanSpace ℝ (Mon gr S b)))ᗮ := by
      refine (hPS.trans (Submodule.span_le.2 ?_)) v.2
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hv' i
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at hmem
    exact Subtype.ext hmem
  have hrange : LinearMap.range (K.domRestrict P) = Submodule.span ℝ (Set.range c) := by
    have hKw : ⇑K ∘ w = c := funext fun y => funext fun i => (hw y).1 i
    rw [LinearMap.range_domRestrict, hPdef, Submodule.map_span, ← Set.range_comp, hKw]
  rw [← LinearMap.finrank_range_of_inj hinj, hrange]

/-- The targets `γ (f_i - f_x) / t^E` as a linear map of the column `f`. -/
noncomputable def tgtLin (γ t : ℝ) (E : ℕ) (x : X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f i := γ * (f i - f x) / t ^ E
  map_add' f f' := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The targets of the columns at one anchor span at most `rank F` dimensions. -/
theorem finrank_span_stageTgt_le {Y : Type*} [Fintype X] [Fintype Y] (γ t : ℝ) (E : ℕ)
    (F : X → Y → ℝ) (x : X) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun y => stageTgt γ t E F x y)) ≤
      (Matrix.of F).rank := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have h := finrank_span_smul_map_le (tgtLin γ t E x) (Matrix.of F).col (fun _ => (1 : ℝ))
  have he : (fun y => stageTgt γ t E F x y) =
      fun y => (1 : ℝ) • tgtLin γ t E x ((Matrix.of F).col y) := by
    funext y
    rw [one_smul]
    rfl
  rw [he]
  exact h

end Fit

/-! ### `T_s` and `u_y` as scalar multiples of linear images of the preceding fit -/

section Lin

variable (gr : τ → ℕ) (base : Finset τ) (cs : ℝ) (r jp : ℕ)

/-- The coefficients `R^{E - |ν|} w_ν` (zero off the monomials of `w`): `W = wLin w / a`. -/
noncomputable def wLin : EuclideanSpace ℝ (Mon gr base (pG cs r jp)) →ₗ[ℝ] ((τ → ℕ) → ℝ) where
  toFun w ν := if h : ν ∈ monSet gr base (pG cs r jp) then
    rR (pE cs r) ^ ((pE cs r : ℤ) - mdeg ν) * w ⟨ν, h⟩ else 0
  map_add' w w' := by
    funext ν
    by_cases h : ν ∈ monSet gr base (pG cs r jp)
    · simp only [h, ↓reduceDIte, PiLp.add_apply, Pi.add_apply]; ring
    · simp only [h, ↓reduceDIte, Pi.add_apply]; ring
  map_smul' c w := by
    funext ν
    by_cases h : ν ∈ monSet gr base (pG cs r jp)
    · simp only [h, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
      ring
    · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zero]

theorem wPoly_eq_smul (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) (a : ℝ) :
    wPoly gr base cs r jp w a = a⁻¹ • wLin gr base cs r jp w := by
  funext ν
  by_cases h : ν ∈ monSet gr base (pG cs r jp)
  · simp only [wPoly, wLin, h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk]
    ring
  · simp only [wPoly, wLin, h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, mul_zero]

/-- `W ↦ T_s = Δ_s W` (in the damped basis) is linear. -/
noncomputable def tensLin (g s : ℕ) : ((τ → ℕ) → ℝ) →ₗ[ℝ] VT (nB gr base g) s where
  toFun W := tensT gr base g W s
  map_add' W W' := by
    ext κ
    simp only [tensT_apply, PiLp.add_apply, Pi.add_apply]
    ring
  map_smul' c W := by
    ext κ
    simp only [tensT_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `T ↦ u = (T_1, …, T_D)/c₀` is linear. -/
noncomputable def uLin (E n : ℕ) : (∀ s, VT n s) →ₗ[ℝ] EuclideanSpace ℝ (uIdx n (dD E)) where
  toFun T := uVec E T
  map_add' T T' := by
    ext i
    simp only [uVec, PiLp.toLp_apply, Pi.add_apply, PiLp.add_apply]
    ring
  map_smul' c T := by
    ext i
    simp only [uVec, PiLp.toLp_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- `T_s = c · Λ_s(wprev)`, with `c = 1/a` for a qualified column and `c = 0` otherwise, and
`Λ_s = tensLin s ∘ wLin` independent of the column. -/
theorem cycT_eq_smul {old : Finset τ} (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (w' : EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))) :
    ∃ c : ℝ, ∀ s, cycT gr base cs r jp w w' s =
      c • tensLin gr base (g0 (pE cs r) (pG cs r (jp + 1))) s (wLin gr base cs r jp w) := by
  classical
  by_cases hQ : Qualified cs r ‖w'‖ ‖w‖
  · refine ⟨‖w'‖⁻¹, fun s => ?_⟩
    simp only [cycT, hQ, ↓reduceIte]
    rw [wPoly_eq_smul]
    exact (tensLin gr base _ s).map_smul _ _
  · refine ⟨0, fun s => ?_⟩
    simp only [cycT, hQ, ↓reduceIte, zero_smul]

/-- `u_y = c · Λ(wprev)` with the same scalar `c` and a linear `Λ` independent of the column. -/
theorem uVec_cycT_eq_smul {old : Finset τ} (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (w' : EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))) :
    ∃ c : ℝ, uVec (pE cs r) (cycT gr base cs r jp w w') =
      c • (uLin (pE cs r) (nV gr base (pE cs r) (pG cs r (jp + 1))) ∘ₗ
        LinearMap.pi (fun s => tensLin gr base (g0 (pE cs r) (pG cs r (jp + 1))) s) ∘ₗ
          wLin gr base cs r jp) w := by
  obtain ⟨c, hc⟩ := cycT_eq_smul gr base cs r jp w w'
  refine ⟨c, ?_⟩
  have hfun : cycT gr base cs r jp w w' = c • fun s =>
      tensLin gr base (g0 (pE cs r) (pG cs r (jp + 1))) s (wLin gr base cs r jp w) := by
    funext s
    rw [hc s]
    rfl
  rw [hfun]
  exact (uLin (pE cs r) (nV gr base (pE cs r) (pG cs r (jp + 1)))).map_smul c _

end Lin

/-! ### The span bounds -/

section Span

variable (gr : τ → ℕ) (base : Finset τ) (cs : ℝ) (r jp : ℕ)

/-- At one anchor, the preceding minimal fits `wprev x y` span at most `rank F` dimensions. -/
theorem finrank_span_wprev_le {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → ℝ)
    (p : X → EuclideanSpace ℝ τ) (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (hfit : ∀ x y, IsMinFit gr base (pG cs r jp) (stageZ (ph cs r) (pt cs r jp) p x)
      (stageTgt (pγ cs r) (pt cs r jp) (pE cs r) F x y) (wprev x y)) (x : X) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (wprev x))) ≤ (Matrix.of F).rank :=
  (finrank_span_minFit_le gr base (pG cs r jp) (stageZ (ph cs r) (pt cs r jp) p x)
    (fun y => stageTgt (pγ cs r) (pt cs r jp) (pE cs r) F x y) (wprev x) (hfit x)).trans
    (finrank_span_stageTgt_le _ _ _ F x)

/-- **The span of each component** (lines 610–611): at one anchor, the tensors `T_s(y)` span at
most `rank F` dimensions. -/
theorem finrank_span_cycT_le {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → ℝ)
    {old : Finset τ} (p : X → EuclideanSpace ℝ τ)
    (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1))))
    (hfit : ∀ x y, IsMinFit gr base (pG cs r jp) (stageZ (ph cs r) (pt cs r jp) p x)
      (stageTgt (pγ cs r) (pt cs r jp) (pE cs r) F x y) (wprev x y)) (x : X) (s : ℕ) :
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun y => cycT gr base cs r jp (wprev x y) (wcur x y) s)) ≤
      (Matrix.of F).rank := by
  choose c hc using fun y => cycT_eq_smul gr base cs r jp (wprev x y) (wcur x y)
  have he : (fun y => cycT gr base cs r jp (wprev x y) (wcur x y) s) = fun y =>
      c y • (tensLin gr base (g0 (pE cs r) (pG cs r (jp + 1))) s ∘ₗ wLin gr base cs r jp)
        (wprev x y) := funext fun y => hc y s
  rw [he]
  exact (finrank_span_smul_map_le _ (wprev x) c).trans
    (finrank_span_wprev_le gr base cs r jp F p wprev hfit x)

/-- **The span of the list `u_y`** (lines 606–611): at one anchor, the `u_y` span at most
`rank F` dimensions. -/
theorem finrank_span_uVec_le {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → ℝ)
    {old : Finset τ} (p : X → EuclideanSpace ℝ τ)
    (wprev : X → Y → EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (wcur : X → Y → EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1))))
    (hfit : ∀ x y, IsMinFit gr base (pG cs r jp) (stageZ (ph cs r) (pt cs r jp) p x)
      (stageTgt (pγ cs r) (pt cs r jp) (pE cs r) F x y) (wprev x y)) (x : X) :
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun y => uVec (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y)))) ≤
      (Matrix.of F).rank := by
  choose c hc using fun y => uVec_cycT_eq_smul gr base cs r jp (wprev x y) (wcur x y)
  have he : (fun y => uVec (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y))) =
      fun y => c y • (uLin (pE cs r) (nV gr base (pE cs r) (pG cs r (jp + 1))) ∘ₗ
        LinearMap.pi (fun s => tensLin gr base (g0 (pE cs r) (pG cs r (jp + 1))) s) ∘ₗ
          wLin gr base cs r jp) (wprev x y) := funext hc
  rw [he]
  exact (finrank_span_smul_map_le _ (wprev x) c).trans
    (finrank_span_wprev_le gr base cs r jp F p wprev hfit x)

end Span

end CommunicationComplexity.SubpolyRank.Construct.Tensor
