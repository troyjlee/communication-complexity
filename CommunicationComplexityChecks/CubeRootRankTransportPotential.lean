import CommunicationComplexity

/-!
# Sanity checks for the transport potential

These examples test `CommunicationComplexity.Bounds.CubeRootRank.TransportPotential` and
`TransportStep`:

* **one row** (the point `0` of `ℝ`, `S = U = (1)`, `μ = 1`, `t = 1`, so `d = 1`; all
  interpolation maps and projections are `(1)` and `r_j = 1`): concrete instances of the lower
  bound `log_two_mul_le_transportPot`, of the upper bounds `transportPot_le_scale` and
  `transportPot_le` (with `n = 1`, `R = 1`), and of the one-step decrease `transportPot_step`
  (with `D = U = 1`, `j = 0`), every hypothesis proved; the factors `U'_x` of the new state are
  produced by `exists_transportStep_factor`;
* **two rows `s = ±1` in dimension one** under the paper's hypotheses (`W = D = U = 1`, `t = 1`,
  `n = 1`, the uniform law, `R = 1`): `transportPot_anchor_bounds`, every hypothesis proved, and
  the operator bound `pot_levelGram_anchor_le_four`;
* **the operator bound cannot be dropped**: for one row and `U = (e^{100})` every other
  hypothesis of `transportPot_le` holds with `n = 1` and `R = 1`, the operator bound fails, and
  the conclusion `F ≤ 320 log² 2 + 1` fails (`F ≥ 200`);
* the matrix core `pot_log_det_drop` for `B = (1)`, `λ = 1`, `Q = (1)`, `Y = (2)`, and the
  invariance `transportPot_congr` for `U = (1)` and `V = (-1)`.
-/

namespace CommunicationComplexityChecks.CubeRootRankTransportPotential

open Matrix CommunicationComplexity.CubeRootRank
open scoped MatrixOrder

/-! ### One row -/

/-- The single point `0` of `ℝ`. -/
def z₀ : Fin 1 → ℝ := fun _ => 0

theorem interp_one (a : ℝ) (i : Fin 1) :
    interp a z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) i = 1 := by
  have hG : gaussGram a z₀ = 1 := by
    ext i j
    rw [gaussGram_apply, Subsingleton.elim i j]
    simp [z₀, gaussKernel_self]
  have hD : diagonal (fun h => gaussKernel a (z₀ h) (z₀ i)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [z₀, gaussKernel_self]
  rw [interp_def, gaussFeat_def, hG, CFC.sqrt_one, hD]
  simp

theorem levelGram_smul (a M : ℝ) (i : Fin 1) :
    levelGram a z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (M • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i =
      (M ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [levelGram, interp_one, Matrix.one_mul, transpose_smul, transpose_one, smul_mul_smul,
    Matrix.one_mul, sq]

theorem levelGram_one (a : ℝ) (i : Fin 1) :
    levelGram a z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) i = 1 := by
  have := levelGram_smul a 1 i
  rwa [one_smul, one_pow, one_smul] at this

theorem specProj_one {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≤ 1) :
    specProj (1 : Matrix n n ℝ) c = 1 := by
  rw [specProj, ← one_smul ℝ (1 : Matrix n n ℝ), ← Algebra.algebraMap_eq_smul_one,
    cfc_algebraMap]
  simp [hc]

theorem scaleLam_sq_le (j : ℕ) : scaleLam (Fintype.card (Fin 1)) j ^ 2 ≤ 1 := by
  have h1 : (1 / 8 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) ≤ (1 / 8) ^ j := by positivity
  have h3 : scaleLam (Fintype.card (Fin 1)) j = (1 / 8) ^ j / 16 := by
    simp [scaleLam]
  rw [h3]
  nlinarith

theorem scaleRank_one (t : ℝ) (j : ℕ) :
    scaleRank (fun _ : Fin 1 => (1 : ℝ)) t z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) j = 1 := by
  have h : ∀ i, scaleProj t z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) j i =
      1 := fun i => by
    rw [scaleProj, levelProj, levelGram_one, specProj_one (scaleLam_sq_le j)]
  simp [scaleRank, h]

theorem isLaw_one : IsLaw (fun _ : Fin 1 => (1 : ℝ)) :=
  ⟨fun _ => zero_le_one, by simp⟩

theorem one_le_four_smul_one {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℝ) ≤ (4 : ℝ) • (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff, show (4 : ℝ) • (1 : Matrix n n ℝ) - 1 = (3 : ℝ) • 1 by module]
  exact PosSemidef.one.smul (by norm_num)

theorem div_two_pow_le_one (l : ℕ) : (1 : ℝ) / 2 ^ l ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

/-- The lower bound for one row, at every level. -/
example {j : ℕ} (hj : j ≤ scaleL (Fintype.card (Fin 1))) :
    Real.log 2 * (scaleRank (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) j / 2 ^ j) ≤
      transportPot (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  log_two_mul_le_transportPot (fun _ => zero_le_one) 1 z₀ 1 1 hj

/-- The upper bound for one row, in terms of the scales, every hypothesis proved (`R = 1`). -/
example :
    transportPot (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
      ((scaleL (Fintype.card (Fin 1)) : ℝ) + 1) * (Real.log (1 + 4 / scaleLam
        (Fintype.card (Fin 1)) (scaleL (Fintype.card (Fin 1))) ^ 2) + 64 / 31) * 1 + 1 :=
  transportPot_le_scale (Function.injective_of_subsingleton _) 1 1 one_pos (by simp) isLaw_one
    (fun i => by rw [levelGram_one]; exact one_le_four_smul_one)
    (fun l _ => by rw [scaleRank_one]; exact div_two_pow_le_one l)

/-- The upper bound `F ≤ 320 log²(2n) R + 1` for one row with `n = 1`, `R = 1`, every hypothesis
proved. -/
example :
    transportPot (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 320 * Real.log (2 * ((1 : ℕ) : ℝ)) ^ 2 * 1 + 1 :=
  transportPot_le (Function.injective_of_subsingleton _) 1 1 one_pos le_rfl (by simp) (by simp)
    isLaw_one (fun i => by rw [levelGram_one]; exact one_le_four_smul_one)
    (fun l _ => by rw [scaleRank_one]; exact div_two_pow_le_one l)

/-- **The one-step decrease for one row**, every hypothesis of `transportPot_step` proved:
`D = U = 1`, `j = 0` maximizes `2^{-j} r_j = 2^{-j}`, `r_0 = 1 > 1/2`, and the factors `U'_x`
of `D'_x⁻¹` exist. -/
example : ∃ U' : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ,
    (∀ x, U' x * (U' x)ᵀ = (1 + (scaleLam (Fintype.card (Fin 1))
      (scaleL (Fintype.card (Fin 1))) ^ 2)⁻¹ •
        ((interp 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) x)ᵀ * interp 1 z₀ 1 x))⁻¹) ∧
    0 < scaleL (Fintype.card (Fin 1)) ∧
    ∑ x ∈ Finset.univ.filter (fun x : Fin 1 => 0 < (fun _ : Fin 1 => (1 : ℝ)) x),
        (fun _ : Fin 1 => (1 : ℝ)) x *
          transportPot (fun i => coupling (fun _ : Fin 1 => (1 : ℝ))
            (scaleA 1 (Fintype.card (Fin 1)) 0 * scaleA 1 (Fintype.card (Fin 1)) (0 + 1) /
              (scaleA 1 (Fintype.card (Fin 1)) 0 - scaleA 1 (Fintype.card (Fin 1)) (0 + 1)))
            z₀ i x / (fun _ : Fin 1 => (1 : ℝ)) x) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (U' x) ≤
      transportPot (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        scaleRank (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 / 2 ^ 0 / 20 := by
  obtain ⟨U', hU'⟩ := exists_transportStep_factor (X := Fin 1) (PosDef.one (n := Fin 1))
    (c := (scaleLam (Fintype.card (Fin 1)) (scaleL (Fintype.card (Fin 1))) ^ 2)⁻¹)
    (by positivity) 1 z₀ 1
  have h := transportPot_step (Function.injective_of_subsingleton z₀) 1 (PosDef.one (n := Fin 1))
    (U := 1) (by simp) one_pos isLaw_one (by rw [scaleRank_one]; norm_num) (Nat.zero_le _)
    (fun l _ => by
      rw [scaleRank_one, scaleRank_one, pow_zero, div_one]
      exact div_two_pow_le_one l) U' hU'
  exact ⟨U', hU', h.1, h.2.2⟩

/-! ### Two rows under the paper's hypotheses -/

theorem injective_rows : Function.Injective (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) := by
  intro i j h
  have h0 := congrFun h 0
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢ <;> norm_num at h0

theorem rows_unit (i : Fin 2) :
    (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) i ⬝ᵥ (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) i ≤ 1 := by
  fin_cases i <;> simp [dotProduct]

theorem isLaw_half : IsLaw (fun _ : Fin 2 => (1 / 2 : ℝ)) :=
  ⟨fun _ => by norm_num, by simp⟩

/-- `‖B_{ij}‖_op ≤ 2` for the two rows `±1`, `W = D = U = 1`, `a = 1`. -/
example (i : Fin 2) :
    levelGram 1 (anchorPts 1 !![1; -1]) !![1; -1] (1 : Matrix (Fin 1) (Fin 1) ℝ) i ≤
      (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  pot_levelGram_anchor_le_four le_rfl le_rfl injective_rows rows_unit (D := 1) le_rfl (by simp) i

/-- **Both bounds of the potential under the paper's hypotheses**, every hypothesis proved: two
distinct unit rows `±1` in dimension `d = 1`, `W = D = U = 1`, `t = 1`, `n = 1`, the uniform law
and `R = 1`. -/
example :
    (∀ j ≤ scaleL (Fintype.card (Fin 1)),
      Real.log 2 * (scaleRank (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 (anchorPts 1 !![1; -1])
          !![1; -1] (1 : Matrix (Fin 1) (Fin 1) ℝ) j / 2 ^ j) ≤
        transportPot (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 (anchorPts 1 !![1; -1]) !![1; -1]
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      transportPot (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 (anchorPts 1 !![1; -1]) !![1; -1]
          (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 320 * Real.log (2 * ((1 : ℕ) : ℝ)) ^ 2 * 1 + 1 :=
  transportPot_anchor_bounds le_rfl injective_rows rows_unit (D := 1) le_rfl (by simp) le_rfl
    le_rfl (by simp) (by simp) isLaw_half fun l _ => by
      have h := scaleRank_le_card isLaw_half 1 (anchorPts 1 !![1; -1]) !![1; -1]
        (1 : Matrix (Fin 1) (Fin 1) ℝ) l
      have h2 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
      have h0 := scaleRank_nonneg isLaw_half.1 1 (anchorPts 1 !![1; -1]) !![1; -1]
        (1 : Matrix (Fin 1) (Fin 1) ℝ) l
      simp only [Fintype.card_fin, Nat.cast_one] at h
      rw [div_le_one (by positivity)]
      linarith

/-! ### The operator bound cannot be dropped -/

theorem scaleRank_smul_le (M : ℝ) (l : ℕ) :
    scaleRank (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (M • (1 : Matrix (Fin 1) (Fin 1) ℝ)) l / 2 ^ l ≤ 1 := by
  have h := scaleRank_le_card isLaw_one 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (M • (1 : Matrix (Fin 1) (Fin 1) ℝ)) l
  have h0 := scaleRank_nonneg isLaw_one.1 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (M • (1 : Matrix (Fin 1) (Fin 1) ℝ)) l
  have h2 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  simp only [Fintype.card_fin, Nat.cast_one] at h
  rw [div_le_one (by positivity)]
  linarith

/-- **The operator bound cannot be dropped in `transportPot_le`.** One row, `U = (e^{100})`,
`n = 1`, `R = 1`: every hypothesis of `transportPot_le` except the operator bound holds (distinct
points, `t = 1 > 0`, `1 ≤ d = 1 ≤ n + 1`, a probability law, `2^{-l} r_l ≤ R`), the operator
bound fails, and so does the conclusion: the level-`0` term alone is
`log(1 + 256 e^{200}) ≥ 200 > 320 log² 2 + 1`. -/
example :
    (∀ l ≤ scaleL (Fintype.card (Fin 1)),
      scaleRank (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (Real.exp 100 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) l / 2 ^ l ≤ 1) ∧
    ¬ (levelGram 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (Real.exp 100 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 ≤
          (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    ¬ (transportPot (fun _ : Fin 1 => (1 : ℝ)) 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (Real.exp 100 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≤
          320 * Real.log (2 * ((1 : ℕ) : ℝ)) ^ 2 * 1 + 1) := by
  set M := Real.exp 100 with hM
  have hM2 : 200 ≤ M ^ 2 := by
    have : (101 : ℝ) ≤ Real.exp 100 := by
      have := Real.add_one_le_exp (100 : ℝ)
      linarith
    nlinarith
  refine ⟨fun l _ => scaleRank_smul_le M l, fun h => ?_, fun h => ?_⟩
  · rw [levelGram_smul, Matrix.le_iff, ← sub_smul] at h
    have := h.diag_nonneg (i := 0)
    simp at this
    linarith
  · -- the level-`0` term
    have hT : 200 ≤ transportLogDet (scaleA 1 (Fintype.card (Fin 1)) 0) z₀
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (M • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (scaleLam (Fintype.card (Fin 1)) 0) 0 := by
      have hlam : scaleLam (Fintype.card (Fin 1)) 0 = 1 / 16 := by simp [scaleLam]
      rw [transportLogDet, levelGram_smul, hlam, det_fin_one]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have h200 : Real.log (M ^ 2) = 200 := by
        rw [hM, ← Real.exp_nat_mul, Real.log_exp]
        norm_num
      rw [← h200]
      apply Real.log_le_log (by positivity)
      norm_num
      nlinarith
    have hrow : transportLogDet (scaleA 1 (Fintype.card (Fin 1)) 0) z₀
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (M • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (scaleLam (Fintype.card (Fin 1)) 0) 0 / 2 ^ 0 ≤
        transportRowPot 1 z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (M • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 :=
      Finset.single_le_sum (f := fun j => transportLogDet (scaleA 1 (Fintype.card (Fin 1)) j) z₀
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (M • (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (scaleLam (Fintype.card (Fin 1)) j) 0 / 2 ^ j)
        (fun j _ => div_nonneg (transportLogDet_scaleLam_nonneg _ _ _ _ _ _) (by positivity))
        (Finset.mem_range.2 (Nat.succ_pos _))
    rw [transportPot_eq_sum] at h
    simp only [Fin.sum_univ_one, one_mul] at h
    rw [pow_zero, div_one] at hrow
    have hl2 := Real.log_two_lt_d9
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : Real.log (2 * ((1 : ℕ) : ℝ)) = Real.log 2 := by norm_num
    rw [this] at h
    nlinarith

/-! ### The matrix core and the invariance -/

/-- The drop of one term for `B = (1)`, `λ = 1`, `Q = (1)`, `Y = (2) ⪰ 1 + Q`:
`log(3/2) ≤ log 2 - 1/4`. -/
example :
    Real.log (1 + ((1 : ℝ) ^ 2)⁻¹ • ((1 : Matrix (Fin 1) (Fin 1) ℝ) *
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ)).det ≤
      Real.log (1 + ((1 : ℝ) ^ 2)⁻¹ • ((1 : Matrix (Fin 1) (Fin 1) ℝ) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ)).det -
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) * specProj ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 ^ 2)).trace / 4 :=
  pot_log_det_drop 1 one_pos transpose_one (Matrix.mul_one 1) (by
    rw [Matrix.le_iff, show (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 + 1) = 0 by module]
    exact PosSemidef.zero)

/-- The potential depends on `U` only through `U U^T`: `U = (1)` and `V = (-1)`. -/
example (μ : Fin 1 → ℝ) (t : ℝ) :
    transportPot μ t z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      transportPot μ t z₀ (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  transportPot_congr μ t z₀ 1 (by simp)

end CommunicationComplexityChecks.CubeRootRankTransportPotential
