import CommunicationComplexity

/-!
# Sanity checks for the comparison step of the spectral floor

These examples test `CommunicationComplexity.Bounds.CubeRootRank.SpectralFloor`:

* the compression of a determinant for `T = 1`, `X = Y` reads `det X ≤ det X`;
* conditioning on the whole index set changes nothing, and the entropy bound is then sharp;
* the determinant ratio for `a = 1`, `b = ε`, `K = 1` reads `0 ≤ r ε / η`;
* the scalar inequalities at special values: `neg_sub_le_mul_log_sub_mul_log` at `δ = w`, where
  both sides are zero, and `neg_mul_log_le` at `δ = u`, where the two sides differ by `u > 0`;
* the weight on the small eigenvectors vanishes when there are none;
* **a concrete instance** of `floor_step_lt` in dimension one (`N = 1000`, one index,
  `z = N^{-30}`, so `B = N^{-60} < η`), which shows that its hypotheses can hold together. Only
  the hypothesis on `Φ - Φ'` is left as an assumption of the example.
-/

namespace CommunicationComplexityChecks.CubeRootRankSpectralFloor

open Matrix CommunicationComplexity.CubeRootRank

example {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.PosDef) {c : ℝ} (hc : 0 < c)
    (hfloor : (X - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef) :
    X.det * ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1).det *
      c ^ (Fintype.card (Fin 3) - Fintype.card (Fin 3)) ≤ X.det :=
  det_mul_det_gram_mul_pow_le hX hX hc hfloor (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (by intro x y hxy; simpa using hxy) (by simpa using PosSemidef.zero)

example {lam : Fin 4 → ℝ} (hlam : IsLaw lam) : condLaw lam Finset.univ = lam := by
  funext i
  rw [condLaw_of_mem lam (Finset.mem_univ i), hlam.2, div_one]

/-- For `E` the whole index set the entropy bound reads `KL ≤ KL`. -/
example {π lam : Fin 4 → ℝ} (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i ≤ 1) (hlam : IsLaw lam) :
    klSum (condLaw lam Finset.univ) π ≤ klSum lam π := by
  have h := klSum_condLaw_le hπ hπ1 hlam Finset.univ (by rw [hlam.2]; exact one_pos)
  rw [hlam.2] at h
  simpa using h

example {B U : Matrix (Fin 3) (Fin 3) ℝ} {β : Fin 3 → ℝ} (hU : U * Uᵀ = 1)
    (hB : B = U * diagonal β * Uᵀ) (hβ : ∀ j, 0 ≤ β j) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    (0 : ℝ) ≤ Fintype.card {j // ¬ β j < η} * (ε / η) := by
  have h := log_det_ratio_le hU hB hβ (a := 1) (b := ε) (K := 1) one_pos hε hε hη le_rfl
    (by rw [one_mul])
  simpa using h

example {w d : ℝ} (hw : 0 < w) (hwd : w ≤ d) :
    -(w - w) ≤ w * Real.log (d / w) - w * Real.log (d / w) :=
  neg_sub_le_mul_log_sub_mul_log hw le_rfl hwd

example {u : ℝ} (hu : 0 < u) : -(u * Real.log u) ≤ u - u * Real.log u :=
  neg_mul_log_le hu.le hu

example (U : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin 3 → ℝ) (η : ℝ) (h : ∀ j, η ≤ β j)
    (x : Fin 3 → ℝ) : smallWeight U β η x = 0 := by
  have : IsEmpty {j // β j < η} := ⟨fun j => absurd j.2 (not_lt.2 (h j.1))⟩
  simp [smallWeight]

/-! ### A concrete instance -/

/-- `1/N` for `N = 1000`. -/
noncomputable def x0 : ℝ := ((1000 : ℕ) : ℝ)⁻¹

/-- The single normalized vector `z = N^{-30}` in dimension one. -/
noncomputable def zw : Fin 1 → Fin 1 → ℝ := fun _ _ => x0 ^ 30

/-- Its coordinate in the subsupport. -/
def zw' : Fin 1 → Fin 1 → ℝ := fun _ _ => 1

/-- The transition `R = N^{-30}`. -/
noncomputable def Rw : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => x0 ^ 30

/-- The eigenvalue `N^{-60}` of `B`. -/
noncomputable def βw : Fin 1 → ℝ := fun _ => x0 ^ 60

/-- The law on one point. -/
def one1 : Fin 1 → ℝ := fun _ => 1

/-- A concrete instance of the comparison step: dimension one, one index, `N = 1000`,
`z = N^{-30}`, `B = N^{-60} < η`. All hypotheses of `floor_step_lt` except the one on
`Φ - Φ'` are proved, so they can hold together. -/
example {Φ Φ' : ℝ}
    (hΦ : 6 * ((Fintype.card (Fin 1) : ℝ) - Fintype.card (Fin 1)) *
          Real.log (2 * ((1000 : ℕ) : ℝ) + 2) +
        Fintype.card (Fin 1) * Real.log ((Fintype.card (Fin 1) : ℝ) / Fintype.card (Fin 1)) -
        Real.log (Rwᵀ * Rw).det ≤ Φ - Φ') :
    klSum (condLaw one1 (lowSupport 1 βw (x0 ^ 16) (x0 ^ 2) zw)) one1 +
        (regPot (x0 ^ 100) zw' (condLaw one1 (lowSupport 1 βw (x0 ^ 16) (x0 ^ 2) zw)) +
          2 * Φ') / 1 <
      klSum one1 one1 + (regPot (x0 ^ 100) zw one1 + 2 * Φ) / 1 := by
  have hx0 : 0 < x0 := by unfold x0; norm_num
  have hx1 : x0 < 1 := by unfold x0; norm_num
  have hlaw : IsLaw one1 := ⟨fun _ => zero_le_one, by simp [one1]⟩
  have hcard : Fintype.card (Fin 1) ≤ 1000 + 1 := by simp
  have hπ : ∀ i, 0 < one1 i := fun _ => one_pos
  have hπ1 : ∑ i, one1 i ≤ 1 := by simp [one1]
  have hV : (1 : ℝ) ≤ ((1000 : ℕ) : ℝ) := by norm_num
  have hKL : klSum one1 one1 ≤ ((1000 : ℕ) : ℝ) ^ 2 := by simp [klSum_def, one1]
  have hzz : ∀ i, zw i ⬝ᵥ zw i = x0 ^ 60 := by
    intro i; simp [dotProduct, zw]; ring
  have hR : Function.Injective Rw.mulVec := by
    refine injective_of_det_gram_ne_zero ?_
    rw [det_unique]
    simp [Matrix.mul_apply, Rw, hx0.ne']
  have hU1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 = 1 := by simp
  have hU2 : (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ = 1 := by simp
  have hB : moment one1 zw = 1 * diagonal βw * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ := by
    ext i j
    fin_cases i; fin_cases j
    simp [moment_def, vecMulVec_apply, one1, zw, βw]
    ring
  have hsmall : ∃ j, βw j < x0 ^ 16 :=
    ⟨0, pow_lt_pow_right_of_lt_one₀ hx0 hx1 (by norm_num)⟩
  have hnorm : ∀ i, zw i ⬝ᵥ zw i ≤ (Fintype.card (Fin 1) : ℝ) := by
    intro i
    rw [hzz i]
    simpa using pow_le_one₀ hx0.le hx1.le
  have hmem : ∀ i, i ∈ lowSupport 1 βw (x0 ^ 16) (x0 ^ 2) zw := by
    intro i
    classical
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    refine (smallWeight_le_dotProduct hU2 _ _ _).trans ?_
    rw [hzz i]
    exact pow_le_pow_of_le_one hx0.le hx1.le (by norm_num)
  have hτE : ∀ i, i ∉ lowSupport 1 βw (x0 ^ 16) (x0 ^ 2) zw → one1 i = 0 :=
    fun i hi => absurd (hmem i) hi
  have hz : ∀ i ∈ lowSupport 1 βw (x0 ^ 16) (x0 ^ 2) zw, zw i = Rw *ᵥ zw' i := by
    intro i _
    funext a
    simp [mulVec, dotProduct, zw, zw', Rw]
  have hτ1 : moment one1 zw' = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [moment_def, vecMulVec_apply, one1, zw']
  exact floor_step_lt (N := 1000) (ε := x0 ^ 100) (η := x0 ^ 16) (s := x0 ^ 2)
    (ℓ := Real.log (2 * ((1000 : ℕ) : ℝ) + 2)) (π := one1) (V := 1) (lam := one1) (τ := one1)
    (z := zw) (z' := zw') (R := Rw) (U := 1) (β := βw) le_rfl hcard rfl rfl rfl rfl hπ hπ1
    one_pos hV hlaw hKL hlaw hR hU1 hU2 hB hsmall hnorm hτE hz hτ1 hΦ

end CommunicationComplexityChecks.CubeRootRankSpectralFloor
