import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Translate.Core

/-!
# The translation argument (§4.5): unpacking the test of (iv)

Coordinate facts relating the test `testRaw U₁ U₂ Δ₂ Zs Zl` of `FiniteTranslate` to the stage-free
estimate (`Core.lean`):

* `testRaw_apply_onFirst`: the test is `Lab` applied to the tensor product of `U₁` on the first `a`
  slots of `Zs` and `U₂` on the first `b` slots of `Zl`, the unused slots `q.2` fixed;
* `d2L_apply_append`: the entry of `Δ₂ = d2L` at external factors `ω₁ ++ ω₂` reads only the pairs of
  moments with external factors `ω₁`, `ω₂` (line 652: "retaining the external indices");
* `qform_eq_sum`: `⟨(Q ⊗ I) w, w⟩ = ∑ ‖R w_col‖²` for `Q = R²`, `R` symmetric;
* `slice`, `norm_sq_eq_sum_slice`: the slices of a tensor at fixed unused slots.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append.Translate

open Finset Heat Heat.Initial CubeRootRank
open scoped InnerProductSpace

/-- The slice `w ↦ Z(w ++ ρ)` of a tensor on `a + s'` slots at fixed last slots `ρ`. -/
noncomputable def slice {ι : Type*} [Fintype ι] {a s' : ℕ} (Z : TPow ι (a + s'))
    (ρ : Fin s' → ι) : TPow ι a :=
  WithLp.toLp 2 fun w => Z (Fin.append w ρ)

theorem onFirst_eq_slice {ι β : Type*} [Fintype ι] [Fintype β] {a s' : ℕ}
    (F : TPow ι a →L[ℝ] EuclideanSpace ℝ β) (Z : TPow ι (a + s')) (q : β × (Fin s' → ι)) :
    onFirst F Z q = F (slice Z q.2) q.1 :=
  rfl

/-- `‖Z‖² = ∑_ρ ‖Z(· ++ ρ)‖²`. -/
theorem norm_sq_eq_sum_slice {ι : Type*} [Fintype ι] {a s' : ℕ} (Z : TPow ι (a + s')) :
    ‖Z‖ ^ 2 = ∑ ρ : Fin s' → ι, ‖slice Z ρ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← (appendEquiv ι a s').sum_comp,
    Fintype.sum_prod_type_right]
  simp only [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- **The test through `onFirst`**: `testRaw U₁ U₂ Lab Zs Zl` at `(c, (ρ₁, ρ₂))` is `Lab` applied to
`(U₁ Zs(· ++ ρ₁)) ⊗ (U₂ Zl(· ++ ρ₂))`, at `c`. -/
theorem testRaw_apply_onFirst {n a b s' l' : ℕ} {ι₁ ι₂ ν : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype ν] (U₁ : VT n a →L[ℝ] EuclideanSpace ℝ ι₁)
    (U₂ : VT n b →L[ℝ] EuclideanSpace ℝ ι₂)
    (Lab : EuclideanSpace ℝ (ι₁ × ι₂) →L[ℝ] EuclideanSpace ℝ ν) (Zs : VT n (a + s'))
    (Zl : VT n (b + l')) (q : ν × ((Fin s' → Fin n) × (Fin l' → Fin n))) :
    testRaw U₁ U₂ Lab Zs Zl q =
      Lab (WithLp.toLp 2 fun pp => onFirst U₁ Zs (pp.1, q.2.1) * onFirst U₂ Zl (pp.2, q.2.2)) q.1 := by
  have hv : (WithLp.toLp 2 fun pp : ι₁ × ι₂ => onFirst U₁ Zs (pp.1, q.2.1) *
      onFirst U₂ Zl (pp.2, q.2.2) : EuclideanSpace ℝ (ι₁ × ι₂)) =
      ∑ p : (Fin a → Fin n) × (Fin b → Fin n),
        (Zs (Fin.append p.1 q.2.1) * Zl (Fin.append p.2 q.2.2)) •
          kron U₁ U₂ (EuclideanSpace.single p 1) := by
    ext pp
    simp only [onFirst_eq_slice, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Heat.clm_apply_eq_sum U₁, Heat.clm_apply_eq_sum U₂, sum_mul_sum, ← Fintype.sum_prod_type']
    refine sum_congr rfl fun p _ => ?_
    simp only [kron, PiLp.toLp_apply, slice]
    rw [sum_eq_single p]
    · simp only [PiLp.single_apply, ite_true]
      ring
    · intro p' _ hp'
      simp [hp']
    · intro h; exact absurd (mem_univ p) h
  rw [hv, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, testRaw,
    PiLp.toLp_apply]
  refine sum_congr rfl fun p _ => ?_
  ring

/-- A sum over `(α × β) × (γ × δ)` of terms vanishing off `β = b₀`, `δ = d₀`. -/
theorem sum_prod_prod_eq {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : (α × β) × (γ × δ) → ℝ) (b₀ : β) (d₀ : δ)
    (hf : ∀ pp : (α × β) × (γ × δ), (pp.1.2 ≠ b₀ ∨ pp.2.2 ≠ d₀) → f pp = 0) :
    ∑ pp, f pp = ∑ a, ∑ c, f ((a, b₀), (c, d₀)) := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single b₀]
  · refine sum_congr rfl fun c _ => ?_
    rw [sum_eq_single d₀]
    · intro d _ hd
      exact hf _ (Or.inr hd)
    · intro h; exact absurd (mem_univ d₀) h
  · intro b _ hb
    exact sum_eq_zero fun c _ => sum_eq_zero fun d _ => hf _ (Or.inl hb)
  · intro h; exact absurd (mem_univ b₀) h

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-- **The entries of `Δ₂`** at external factors `ω₁ ++ ω₂`. -/
theorem d2L_apply_append {gr : τ → ℕ} {E G : ℕ} {loc : ℕ → Finset τ} (base : Finset τ) (a b : ℕ)
    (v : EuclideanSpace ℝ
        ((Mon gr (loc (peu E (a + b))) (pbu E G a) × (Fin a → Option (Fin (nV gr base E G)))) ×
          (Mon gr (loc (peu E (a + b) + 1)) (pbu E G b) ×
            (Fin b → Option (Fin (nV gr base E G))))))
    (μ : muT gr E G loc (a + b)) (ω₁ : Fin a → Option (Fin (nV gr base E G)))
    (ω₂ : Fin b → Option (Fin (nV gr base E G))) :
    d2L (gr := gr) (E := E) (G := G) (loc := loc) base a b v (μ, Fin.append ω₁ ω₂) =
      ∑ ν₁ : Mon gr (loc (peu E (a + b))) (pbu E G a),
        ∑ ν₂ : Mon gr (loc (peu E (a + b) + 1)) (pbu E G b),
          if μ.1 = ν₁.1 + ν₂.1 then
            mw (a + b) ^ mdeg μ.1 * splitCoef μ.1 ![ν₁.1, ν₂.1] /
              (mw a ^ mdeg ν₁.1 * mw b ^ mdeg ν₂.1) * v ((ν₁, ω₁), (ν₂, ω₂))
          else 0 := by
  unfold d2L
  rw [matCLM_apply]
  simp only [Matrix.of_apply]
  rw [sum_prod_prod_eq _ ω₁ ω₂]
  · refine sum_congr rfl fun ν₁ _ => sum_congr rfl fun ν₂ _ => ?_
    unfold d2Entry
    simp only [true_and]
    split_ifs <;> simp
  · intro pp hpp
    unfold d2Entry
    rw [ite_eq_right fun h => ?_, zero_mul]
    have h1 := (appendEquiv (Option (Fin (nV gr base E G))) a b).injective
      (a₁ := (ω₁, ω₂)) (a₂ := (pp.1.2, pp.2.2)) h.1
    simp only [Prod.mk.injEq] at h1
    rcases hpp with h2 | h2
    · exact h2 h1.1.symm
    · exact h2 h1.2.symm

/-- `⟨(Q ⊗ I) w, w⟩ = ∑_{ξ, ω} ‖R w_{·, ω, ξ}‖²` for `Q = R²`, `R` symmetric. -/
theorem qform_eq_sum {μ ω ξ : Type*} [Fintype μ] [Fintype ω] [Fintype ξ]
    (R : EuclideanSpace ℝ μ →L[ℝ] EuclideanSpace ℝ μ) (hsym : ∀ v w, ⟪R v, w⟫_ℝ = ⟪v, R w⟫_ℝ)
    (w : EuclideanSpace ℝ ((μ × ω) × ξ)) :
    qform (R ∘L R) w = ∑ q, ∑ o, ‖R (WithLp.toLp 2 fun m => w ((m, o), q))‖ ^ 2 := by
  unfold qform
  rw [inner_eq_sum_col]
  refine sum_congr rfl fun q _ => ?_
  rw [col_colMap, inner_eq_sum_col]
  refine sum_congr rfl fun o _ => ?_
  rw [col_colMap, norm_sq_eq_inner_sq hsym]
  rfl

/-- Reordering six sums: `(p₁, p₂, (ρ₁, ρ₂), (ω₁, ω₂))` to `(((ω₁, ρ₁), p₁), ((ω₂, ρ₂), p₂))`. -/
theorem sum_reorder {P R₁ R₂ Ω₁ Ω₂ : Type*} [Fintype P] [Fintype R₁] [Fintype R₂] [Fintype Ω₁]
    [Fintype Ω₂] (g : (Ω₁ × R₁) × P → (Ω₂ × R₂) × P → ℝ) :
    ∑ p₁, ∑ p₂, ∑ q : R₁ × R₂, ∑ w : Ω₁ × Ω₂, g ((w.1, q.1), p₁) ((w.2, q.2), p₂) =
      ∑ A, ∑ B, g A B := by
  let e : (P × P) × ((R₁ × R₂) × (Ω₁ × Ω₂)) ≃ ((Ω₁ × R₁) × P) × ((Ω₂ × R₂) × P) :=
    { toFun := fun t => (((t.2.2.1, t.2.1.1), t.1.1), ((t.2.2.2, t.2.1.2), t.1.2))
      invFun := fun s => ((s.1.2, s.2.2), ((s.1.1.2, s.2.1.2), (s.1.1.1, s.2.1.1)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc ∑ p₁, ∑ p₂, ∑ q : R₁ × R₂, ∑ w : Ω₁ × Ω₂, g ((w.1, q.1), p₁) ((w.2, q.2), p₂)
      = ∑ p₁, ∑ p₂, ∑ y : (R₁ × R₂) × (Ω₁ × Ω₂),
          g ((y.2.1, y.1.1), p₁) ((y.2.2, y.1.2), p₂) := by
        refine sum_congr rfl fun p₁ _ => sum_congr rfl fun p₂ _ => ?_
        exact (Fintype.sum_prod_type (fun y : (R₁ × R₂) × (Ω₁ × Ω₂) =>
          g ((y.2.1, y.1.1), p₁) ((y.2.2, y.1.2), p₂))).symm
    _ = ∑ pp : P × P, ∑ y : (R₁ × R₂) × (Ω₁ × Ω₂),
          g ((y.2.1, y.1.1), pp.1) ((y.2.2, y.1.2), pp.2) :=
        (Fintype.sum_prod_type (fun pp : P × P => ∑ y : (R₁ × R₂) × (Ω₁ × Ω₂),
          g ((y.2.1, y.1.1), pp.1) ((y.2.2, y.1.2), pp.2))).symm
    _ = ∑ t : (P × P) × ((R₁ × R₂) × (Ω₁ × Ω₂)),
          g ((t.2.2.1, t.2.1.1), t.1.1) ((t.2.2.2, t.2.1.2), t.1.2) :=
        (Fintype.sum_prod_type (fun t : (P × P) × ((R₁ × R₂) × (Ω₁ × Ω₂)) =>
          g ((t.2.2.1, t.2.1.1), t.1.1) ((t.2.2.2, t.2.1.2), t.1.2))).symm
    _ = ∑ s : ((Ω₁ × R₁) × P) × ((Ω₂ × R₂) × P), g s.1 s.2 :=
        Fintype.sum_equiv e _ _ fun _ => rfl
    _ = ∑ A, ∑ B, g A B := Fintype.sum_prod_type (fun s => g s.1 s.2)

/-- **The test of (iv) as a sum over the external indices** (the joint contraction of F18): for
`R` symmetric, `∑_{p₁, p₂} ⟨(R² ⊗ I) T, T⟩` for the test `T` of the split `a + b` on the columns
`p₁`, `p₂` of `W₁`, `W₂` is `∑_{A, B} ‖R Δ₂(Y₁,A ⊗ Y₂,B)‖²`, where `A = ((ω₁, ρ₁), p₁)`,
`B = ((ω₂, ρ₂), p₂)` and `Y₁,A`, `Y₂,B` are the columns of `U₁`, `U₂` on the slices. -/
theorem sum_qform_test {gr : τ → ℕ} {E G : ℕ} {loc : ℕ → Finset τ} (base : Finset τ)
    {a b s' l' r : ℕ}
    (R : EuclideanSpace ℝ (muT gr E G loc (a + b)) →L[ℝ] EuclideanSpace ℝ (muT gr E G loc (a + b)))
    (hsym : ∀ v w, ⟪R v, w⟫_ℝ = ⟪v, R w⟫_ℝ)
    (U₁ : VT (nV gr base E G) a →L[ℝ]
      Cod (nV gr base E G) (Mon gr (loc (peu E (a + b))) (pbu E G a)) a)
    (U₂ : VT (nV gr base E G) b →L[ℝ]
      Cod (nV gr base E G) (Mon gr (loc (peu E (a + b) + 1)) (pbu E G b)) b)
    (W₁ : EuclideanSpace ℝ ((Fin (a + s') → Fin (nV gr base E G)) × Fin r))
    (W₂ : EuclideanSpace ℝ ((Fin (b + l') → Fin (nV gr base E G)) × Fin r))
    (Y₁ : ((Fin a → Option (Fin (nV gr base E G))) × (Fin s' → Fin (nV gr base E G))) × Fin r →
      EuclideanSpace ℝ (Mon gr (loc (peu E (a + b))) (pbu E G a)))
    (Y₂ : ((Fin b → Option (Fin (nV gr base E G))) × (Fin l' → Fin (nV gr base E G))) × Fin r →
      EuclideanSpace ℝ (Mon gr (loc (peu E (a + b) + 1)) (pbu E G b)))
    (hY₁ : ∀ A ν, onFirst U₁ (col W₁ A.2) ((ν, A.1.1), A.1.2) = Y₁ A ν)
    (hY₂ : ∀ B ν, onFirst U₂ (col W₂ B.2) ((ν, B.1.1), B.1.2) = Y₂ B ν) :
    ∑ p₁ : Fin r, ∑ p₂ : Fin r,
        qform (R ∘L R) (testRaw U₁ U₂ (d2L base a b) (col W₁ p₁) (col W₂ p₂)) =
      ∑ A, ∑ B, ‖R (d2M gr (loc (peu E (a + b))) (loc (peu E (a + b) + 1)) (pbu E G a)
        (pbu E G b) (pbu E G (a + b)) (mw a) (mw b) (mw (a + b)) (Y₁ A) (Y₂ B))‖ ^ 2 := by
  have hterm : ∀ p₁ p₂ ρ₁ ρ₂ ω₁ ω₂,
      (WithLp.toLp 2 fun m => testRaw U₁ U₂ (d2L base a b) (col W₁ p₁) (col W₂ p₂)
          ((m, Fin.append ω₁ ω₂), (ρ₁, ρ₂)) : EuclideanSpace ℝ (muT gr E G loc (a + b))) =
        d2M gr (loc (peu E (a + b))) (loc (peu E (a + b) + 1)) (pbu E G a) (pbu E G b)
          (pbu E G (a + b)) (mw a) (mw b) (mw (a + b)) (Y₁ ((ω₁, ρ₁), p₁)) (Y₂ ((ω₂, ρ₂), p₂)) := by
    intro p₁ p₂ ρ₁ ρ₂ ω₁ ω₂
    ext m
    rw [PiLp.toLp_apply, testRaw_apply_onFirst, d2L_apply_append]
    unfold d2M
    rw [matCLM_apply]
    simp only [Matrix.of_apply]
    rw [sum_comm]
    refine sum_congr rfl fun ν₂ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun ν₁ _ => ?_
    have h1 := hY₁ ((ω₁, ρ₁), p₁) ν₁
    have h2 := hY₂ ((ω₂, ρ₂), p₂) ν₂
    simp only at h1 h2
    rw [h1, h2]
    split_ifs <;> ring
  have hp : ∀ p₁ p₂, qform (R ∘L R) (testRaw U₁ U₂ (d2L base a b) (col W₁ p₁) (col W₂ p₂)) =
      ∑ q : (Fin s' → Fin (nV gr base E G)) × (Fin l' → Fin (nV gr base E G)),
        ∑ w : (Fin a → Option (Fin (nV gr base E G))) × (Fin b → Option (Fin (nV gr base E G))),
          ‖R (d2M gr (loc (peu E (a + b))) (loc (peu E (a + b) + 1)) (pbu E G a) (pbu E G b)
            (pbu E G (a + b)) (mw a) (mw b) (mw (a + b)) (Y₁ ((w.1, q.1), p₁))
            (Y₂ ((w.2, q.2), p₂)))‖ ^ 2 := by
    intro p₁ p₂
    rw [qform_eq_sum R hsym]
    refine sum_congr rfl fun q _ => ?_
    rw [← (appendEquiv (Option (Fin (nV gr base E G))) a b).sum_comp]
    refine sum_congr rfl fun w _ => ?_
    rw [← hterm p₁ p₂ q.1 q.2 w.1 w.2]
    rfl
  simp only [hp]
  exact sum_reorder (fun A B => ‖R (d2M gr (loc (peu E (a + b))) (loc (peu E (a + b) + 1))
    (pbu E G a) (pbu E G b) (pbu E G (a + b)) (mw a) (mw b) (mw (a + b)) (Y₁ A) (Y₂ B))‖ ^ 2)

end CommunicationComplexity.SubpolyRank.Construct.Append.Translate
