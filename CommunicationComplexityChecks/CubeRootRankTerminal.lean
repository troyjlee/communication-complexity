import CommunicationComplexity

/-!
# Sanity checks for the terminal stage of "From local predictions to a rectangle"

These examples test `CommunicationComplexity.Bounds.CubeRootRank.JointObservation`,
`PosteriorSelection` and `TerminalRectangle`. The data: one row (`X = Unit`), two columns
(`Y = Bool`) with the uniform law, `d = 1`, `s = 1`, `v_true = 1`, `v_false = -1` (so
`S_iy = ±1` and `E[v v^T] = I`), and the perfect observation `Z = Y` (information `log 2`,
posterior covariance `0`).

* the definitions: the sign error of the uniform law for a `±1` function is `1/2`, that of a
  point mass is `0`; the perfect observation has information `log 2` and posterior covariance
  zero in trace form; `λ_L = 1/1024` for `d = 1`;
* hypotheses that are needed: `termSignErr_le_sum_sq` fails for a function that is not
  `±1`-valued; `Terminal.neg_log_le_of_three_quarters_le` fails (the event gets mass zero) when
  `μ` is not positive; `Terminal.inv_sq_scaleLam_mul_le` fails for `n = 1`;
* **concrete instances with every hypothesis proved** of `mutualInfo_jointObs_le`,
  `trace_termD_mul_posteriorCov_jointObs_le`, `dotProduct_posteriorCov_jointObs_le` and
  `exists_posterior_good` (two perfect observations), of
  `Terminal.neg_log_le_of_three_quarters_le`, of `exists_terminal_rectangle_of_channels` and
  `exists_terminal_rectangle` (with `J = 4095/131072`, `n = 8`, `b = 1`, `U = 128/4097`, so
  that `U^T D U = I` and `‖U^T s‖ ≤ 1/16`), and of `exists_terminal_rectangle_of_scaleProj`
  (`W = 1`, `t = 1`, the interpolation map of one point, `U = 1/√(1 + 2^20)`, and `P_{i0} = 0`
  proved by `Terminal.specProj_eq_zero_of_dotProduct_le`). In each rectangle instance `G` is
  the only row; `terminal_instance` also derives that the row set `A` is nonempty.
-/

namespace CommunicationComplexityChecks.CubeRootRankTerminal

open Matrix CommunicationComplexity.CubeRootRank
open scoped MatrixOrder

/-! ### The data -/

/-- The uniform law on two columns. -/
noncomputable def μY : Bool → ℝ := fun _ => 1 / 2

/-- `v_true = 1`, `v_false = -1` in `ℝ^1`. -/
noncomputable def V : Bool → Unit → ℝ := fun y _ => if y then 1 else -1

/-- The single row `s = 1`. -/
def S : Matrix Unit Unit ℝ := fun _ _ => 1

/-- The perfect observation `Z = Y`. -/
noncomputable def perfect : Bool → Bool → ℝ := fun y z => if y = z then 1 / 2 else 0

theorem isLaw_μY : IsLaw μY :=
  ⟨fun _ => by norm_num [μY], by simp only [μY, Fintype.sum_bool]; norm_num⟩

theorem μY_pos (y : Bool) : 0 < μY y := by norm_num [μY]

theorem S_mul_V (i : Unit) (y : Bool) : S i ⬝ᵥ V y = 1 ∨ S i ⬝ᵥ V y = -1 := by
  cases y <;> simp [S, V, dotProduct]

theorem moment_V : moment μY V = 1 := by
  ext i j
  simp [moment, μY, V, vecMulVec_apply]
  norm_num

theorem perfect_nonneg (y z : Bool) : 0 ≤ perfect y z := by
  unfold perfect
  split_ifs <;> norm_num

theorem perfect_marg (y : Bool) : ∑ z, perfect y z = μY y := by
  cases y <;> simp [perfect, μY]

/-! ### The definitions -/

/-- The perfect observation has information `log 2`. -/
theorem mutualInfo_perfect : mutualInfo perfect = Real.log 2 := by
  simp only [mutualInfo, perfect, Fintype.sum_bool]
  norm_num
  ring

theorem mutualInfo_perfect_le : mutualInfo perfect ≤ 1 := by
  rw [mutualInfo_perfect]
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

/-- The perfect observation has conditional variance zero. -/
theorem condVar_perfect_le (f : Bool → ℝ) : condVar perfect f ≤ 0 := by
  refine (condVar_le perfect_nonneg f f).trans (le_of_eq ?_)
  simp [perfect]

/-- The perfect observation has averaged posterior covariance zero (in trace form). -/
theorem trace_perfect_le {R : Type} [Fintype R] (J : Matrix R Unit ℝ) :
    (J * posteriorCov perfect V * Jᵀ).trace ≤ 0 := by
  rw [trace_mul_posteriorCov_mul_transpose]
  exact Finset.sum_nonpos fun r _ => condVar_perfect_le _

/-- The sign error of the uniform law for a `±1` function taking both values is `1/2`. -/
example : termSignErr μY (fun y => S () ⬝ᵥ V y) = 1 / 2 := by
  simp [termSignErr, termMisMass, μY, S, V, dotProduct]
  norm_num

/-- The sign error of a point mass is `0`. -/
example : termSignErr (fun y : Bool => if y then (1 : ℝ) else 0) (fun y => S () ⬝ᵥ V y) = 0 := by
  simp [termSignErr, termMisMass, S, V, dotProduct]
  norm_num

theorem scaleL_one : scaleL 1 = 2 := by
  show Nat.clog 2 (4 * 1) = 2
  rw [show 4 * 1 = 2 ^ 2 by norm_num]
  exact Nat.clog_pow 2 2 (by norm_num)

/-- `λ_L = 1/1024` for `d = 1`. -/
theorem scaleLam_one : scaleLam 1 (scaleL 1) = 1 / 1024 := by
  rw [scaleL_one]
  norm_num [scaleLam]

/-! ### Hypotheses that are needed -/

/-- `termSignErr_le_sum_sq` needs a `±1`-valued function: for `f = 0` the sign error is `1` and
the mean squared deviation from `0` is `0`. -/
example : ¬ termSignErr (fun _ : Unit => (1 : ℝ)) (fun _ => 0) ≤
    ∑ _y : Unit, (1 : ℝ) * ((0 : ℝ) - 0) ^ 2 := by
  simp [termSignErr, termMisMass]

/-- `Terminal.neg_log_le_of_three_quarters_le` needs a positive law `μ`: for `ρ` the point
mass at `true`, `μ` the point mass at `false` and `E = {true}`, `ρ(E) = 1` but `μ(E) = 0`. -/
example : IsLaw (fun y : Bool => if y then (1 : ℝ) else 0) ∧
    IsLaw (fun y : Bool => if y then (0 : ℝ) else 1) ∧
    3 / 4 ≤ ∑ y ∈ ({true} : Finset Bool), (fun y : Bool => if y then (1 : ℝ) else 0) y ∧
    ¬ 0 < ∑ y ∈ ({true} : Finset Bool), (fun y : Bool => if y then (0 : ℝ) else 1) y := by
  refine ⟨⟨fun y => by cases y <;> norm_num, by simp⟩,
    ⟨fun y => by cases y <;> norm_num, by simp⟩, by norm_num, by simp⟩

/-- The numeric hypothesis of `Terminal.inv_sq_scaleLam_mul_le` is needed: for `d = m = 1` and
`n = 1` the left side is `2^24`. -/
example : ¬ (scaleLam 1 (scaleL 1) ^ 2)⁻¹ * ((1 : ℕ) * (16 * (1 : ℕ) / (1 : ℝ) ^ 10)) ≤ 1 := by
  rw [scaleLam_one]
  norm_num

/-! ### Instances of the intermediate theorems -/

/-- Two perfect observations, conditionally independent given `Y`. -/
noncomputable def twoPerfect : Bool → (Fin 2 → Bool) → ℝ :=
  jointObs μY (fun _ : Fin 2 => perfect)

/-- **`mutualInfo_jointObs_le`**, every hypothesis proved: `I(Y; Z_1, Z_2) ≤ 2 log 2`. -/
example : mutualInfo twoPerfect ≤ ∑ _k : Fin 2, mutualInfo perfect :=
  mutualInfo_jointObs_le isLaw_μY μY_pos (fun _ => perfect_nonneg) (fun _ => perfect_marg)

/-- **The trace bound** `tr[D C_*] ≤ d + 1` for two perfect observations, any `J` and `c = 1`. -/
example (J : Fin 2 → Matrix Unit Unit ℝ) :
    ((1 + (1 : ℝ) • ∑ k, (J k)ᵀ * J k) * posteriorCov twoPerfect V).trace ≤
      Fintype.card Unit + 1 :=
  trace_termD_mul_posteriorCov_jointObs_le μY_pos (fun _ => perfect_nonneg)
    (fun _ => perfect_marg) moment_V zero_le_one J (by
      rw [one_mul]
      exact (Finset.sum_nonpos fun k _ => trace_perfect_le (J k)).trans zero_le_one)

/-- **The row bound** for two perfect observations, `J = 0`, `U = 1`, `r = 1`. -/
example : S () ⬝ᵥ posteriorCov twoPerfect V *ᵥ S () ≤ 1 ^ 2 * (Fintype.card Unit + 1) :=
  dotProduct_posteriorCov_jointObs_le μY_pos (fun _ => perfect_nonneg) (fun _ => perfect_marg)
    moment_V zero_le_one (fun _ : Fin 2 => (0 : Matrix Unit Unit ℝ)) (by simp) (U := 1)
    (by simp) (by simp [S, dotProduct])

/-- **`Terminal.neg_log_le_of_three_quarters_le`**, every hypothesis proved: `ρ = μ` uniform
and `E = Y`. -/
example : 0 < ∑ y ∈ (Finset.univ : Finset Bool), μY y ∧
    -Real.log (∑ y ∈ (Finset.univ : Finset Bool), μY y) ≤ 4 / 3 * (klSum μY μY + Real.log 2) :=
  Terminal.neg_log_le_of_three_quarters_le isLaw_μY isLaw_μY μY_pos Finset.univ (by
    rw [isLaw_μY.2]
    norm_num)

/-- **`exists_posterior_good`** for two perfect observations, with `B = 0`. -/
example : ∃ z, 0 < ∑ y, twoPerfect y z ∧
    klSum (posteriorLaw twoPerfect z) μY ≤ 4 * mutualInfo twoPerfect + 1 ∧
    ∑ i ∈ (Finset.univ : Finset Unit), (1 : ℝ) *
      termSignErr (posteriorLaw twoPerfect z) (fun y => S i ⬝ᵥ V y) ≤ 4 * 0 :=
  exists_posterior_good isLaw_μY μY_pos
    (jointObs_nonneg (fun y => (μY_pos y).le) fun _ => perfect_nonneg)
    (fun y => sum_jointObs (μY_pos y).ne' fun _ => perfect_marg y) (fun _ => 1)
    (fun _ => zero_le_one) Finset.univ (fun i y => S i ⬝ᵥ V y) S_mul_V (by
      refine Finset.sum_nonpos fun i _ => ?_
      rw [one_mul]
      exact (condVar_jointObs_le μY_pos (fun _ => perfect_nonneg) (fun _ => perfect_marg) 0
        _).trans (condVar_perfect_le _))

/-! ### The terminal rectangle -/

/-- The interpolation coefficient: `1 + 2^20 j₀² = (4097/128)²`. -/
noncomputable def j0 : ℝ := 4095 / 131072

/-- The matrices `J_x`: the `1 × 1` matrix `j₀`. -/
noncomputable def Jc : Unit → Matrix Unit Unit ℝ := fun _ _ _ => j0

/-- `U = 128/4097`, so that `U^T D U = I` for `D = 1 + 2^20 j₀²`. -/
noncomputable def Uc : Matrix Unit Unit ℝ := fun _ _ => 128 / 4097

theorem hG_c (i : Unit) :
    (Ucᵀ *ᵥ S i) ⬝ᵥ (Ucᵀ *ᵥ S i) ≤ (1 / (16 * (Fintype.card Unit : ℝ))) ^ 2 := by
  simp [Uc, S, mulVec, dotProduct]
  norm_num

/-- **`exists_terminal_rectangle_of_channels`**, every hypothesis proved, one channel. -/
example : ∃ A ⊆ (Finset.univ : Finset Unit), ∃ Y' : Finset Bool,
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i ∈ A, ∀ y ∈ Y', S i ⬝ᵥ V y = σ) ∧
    7 / 16 * ∑ _i ∈ (Finset.univ : Finset Unit), (1 : ℝ) ≤ ∑ _i ∈ A, (1 : ℝ) ∧
    0 < ∑ y ∈ Y', μY y ∧
    -Real.log (∑ y ∈ Y', μY y) ≤ 16 / 3 * (Fintype.card Unit * 1 + 1) :=
  exists_terminal_rectangle_of_channels (K := Unit) (Z := fun _ => Bool) (fun _ => 1)
    (fun _ => zero_le_one) isLaw_μY μY_pos S V S_mul_V moment_V (fun _ => perfect)
    (fun _ => perfect_nonneg) (fun _ => perfect_marg) (fun _ => mutualInfo_perfect_le) Jc
    (n := 8) (by norm_num) (fun k => (trace_perfect_le _).trans (by positivity))
    (by simp only [Fintype.card_unit]; norm_num) Uc (by
      rw [Fintype.card_unit, scaleLam_one]
      ext i k
      simp [Uc, Jc, j0, Matrix.mul_apply]
      norm_num) Finset.univ fun i _ => hG_c i

/-- **`exists_terminal_rectangle`**, every hypothesis proved (one anchor, `m = 1`): a nonempty
monochromatic rectangle with `-log μ_Y(Y') ≤ 32/3`. -/
theorem terminal_instance : ∃ A : Finset Unit, ∃ Y' : Finset Bool, A.Nonempty ∧
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i ∈ A, ∀ y ∈ Y', S i ⬝ᵥ V y = σ) ∧
    0 < ∑ y ∈ Y', μY y ∧ -Real.log (∑ y ∈ Y', μY y) ≤ 32 / 3 := by
  obtain ⟨A, -, Y', hmono, hA, hY', hlog⟩ :=
    exists_terminal_rectangle (Zt := fun _ => Bool) (fun _ => 1) (fun _ => zero_le_one)
      isLaw_μY μY_pos S V S_mul_V moment_V (fun _ => perfect) Jc (m := 1) (fun _ => ())
      (fun _ => perfect_nonneg) (fun _ => perfect_marg) (b := 1)
      (fun _ => mutualInfo_perfect_le) (n := 8) (by norm_num)
      (fun _ => (trace_perfect_le _).trans (by positivity))
      (by simp only [Fintype.card_unit]; norm_num) Uc (by
        rw [Fintype.card_unit, scaleLam_one]
        ext i k
        simp [Uc, Jc, j0, Matrix.mul_apply]
        norm_num) Finset.univ fun i _ => hG_c i
  refine ⟨A, Y', ?_, hmono, hY', by norm_num at hlog; linarith⟩
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  norm_num [h] at hA

/-! ### The paper's form: interpolation maps and `P_{i0} = 0` -/

/-- For one point the interpolation map is the row itself. -/
theorem interp_unit (a : ℝ) (z : Unit → EuclideanSpace ℝ Unit) (S' : Matrix Unit Unit ℝ)
    (i : Unit) : interp a z S' i = S' := by
  have hG : gaussGram a z = 1 := by
    ext j k
    obtain rfl : j = k := Subsingleton.elim _ _
    simp [gaussGram_apply, gaussKernel_self]
  have hD : diagonal (fun h => gaussKernel a (z h) (z i)) = 1 := by
    ext j k
    obtain rfl : j = k := Subsingleton.elim _ _
    obtain rfl : j = i := Subsingleton.elim _ _
    simp [gaussKernel_self]
  rw [interp, gaussFeat, hG, CFC.sqrt_one, inv_one, Matrix.one_mul, hD, Matrix.one_mul]

/-- `D = 1 + 2^20 = 1048577` for the interpolation map `J = 1`. -/
noncomputable def Up : Matrix Unit Unit ℝ := fun _ _ => (Real.sqrt 1048577)⁻¹

theorem Up_sq : (Real.sqrt 1048577)⁻¹ * (Real.sqrt 1048577)⁻¹ = 1 / 1048577 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

/-- `P_{i0} = 0` for the single row: `B^T B = 1/1048577 < (1/16)² = λ_0²`. -/
theorem scaleProj_zero_eq_zero :
    scaleProj 1 (anchorPts 1 S) S Up 0 () = 0 := by
  refine Terminal.specProj_eq_zero_of_dotProduct_le (levelGram_posSemidef _ _ _ _ _)
    (c' := 1 / 1048577) (fun v => le_of_eq ?_) ?_
  · simp only [levelGram, interp_unit]
    simp [Up, S, mulVec, dotProduct, Matrix.mul_apply]
    ring_nf
    rw [show ((Real.sqrt 1048577)⁻¹ : ℝ) ^ 2 = 1 / 1048577 by rw [sq, Up_sq]]
  · simp [scaleLam]
    norm_num

/-- **`exists_terminal_rectangle_of_scaleProj`**, every hypothesis proved: `W = 1`, `t = 1`,
one anchor, `J_{x,1}` the interpolation map of the single point, `U = 1/√(1 + 2^20)` and
`G = {i : P_{i0} = 0}` the only row. -/
theorem terminal_scaleProj_instance : ∃ A ⊆ (Finset.univ : Finset Unit), ∃ Y' : Finset Bool,
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i ∈ A, ∀ y ∈ Y', S i ⬝ᵥ V y = σ) ∧
    7 / 16 * ∑ _i ∈ (Finset.univ : Finset Unit), (1 : ℝ) ≤ ∑ _i ∈ A, (1 : ℝ) ∧
    0 < ∑ y ∈ Y', μY y ∧ -Real.log (∑ y ∈ Y', μY y) ≤ 16 / 3 * ((1 : ℕ) * 1 + 1) :=
  exists_terminal_rectangle_of_scaleProj (Zt := fun _ => Bool) (fun _ => 1)
    (fun _ => zero_le_one) isLaw_μY μY_pos S (Function.injective_of_subsingleton S) V S_mul_V
    moment_V (W := 1) (by simp) (t := 1) one_pos (fun _ => perfect) (m := 1) (fun _ => ())
    (fun _ => perfect_nonneg) (fun _ => perfect_marg) (b := 1)
    (fun _ => mutualInfo_perfect_le) (n := 8) (by norm_num)
    (fun _ => (trace_perfect_le _).trans (by positivity))
    (by simp only [Fintype.card_unit]; norm_num) Up (by
      rw [Fintype.card_unit, scaleLam_one]
      simp only [interp_unit]
      ext i k
      simp [Up, S, Matrix.mul_apply]
      rw [show (1 : ℝ) + 1024 ^ 2 = 1048577 by norm_num]
      have hs : Real.sqrt 1048577 * Real.sqrt 1048577 = (1048577 : ℝ) :=
        Real.mul_self_sqrt (by norm_num)
      have hpos : 0 < Real.sqrt 1048577 := by positivity
      field_simp
      linarith) Finset.univ fun i _ => scaleProj_zero_eq_zero

end CommunicationComplexityChecks.CubeRootRankTerminal
