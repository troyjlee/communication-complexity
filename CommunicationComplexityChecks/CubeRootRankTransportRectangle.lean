import CommunicationComplexity

/-!
# Sanity checks for "From local predictions to a rectangle" (Lemma 3.11)

These examples test `CommunicationComplexity.Bounds.CubeRootRank.TransportRectangle`. The data
are those of `CubeRootRankTerminal`: one row (`X = Unit`) `s = 1` in dimension `d = 1`, two
columns (`Y = Bool`) with the uniform law, `v_true = 1`, `v_false = -1` (so `S_iy = ±1` and
`E[v v^T] = I`), the perfect observation `Z = Y` at the row (information `log 2 ≤ 1`, posterior
covariance `0`), `W = I`, `t = 1` and `C = 1` (`z = W s / 2 = 1/2`). For one row every
interpolation map is the row itself, so `B^T B = U^T U`, and `P_{ij} = I` whenever
`U^T U = I`.

* the glue, every hypothesis proved: `transport_posDef_of_one_le` and `transport_factor_iff`
  at `D = U = I`; `transport_count_le` and `transport_deletion_budget` at `n = 2`, `d = 3`;
  `transport_original_mass` with `ρ = 1`, `m = 0`; `abs_transportRowPot_le` at `D = U = I`; at
  the initial state (`D = U = I`, the point mass) `P_{i0} = I ≠ 0`, `r_j = 1` and `R = 1`
  (`transportRad_eq`), so `half_lt_scaleRank_of_running`, `transport_running_bounds` and
  `exists_transport_update` (with `n = 2`) apply;
* **`exists_transport_terminal_state` with every hypothesis proved** (`n = 2`), and **the
  iteration makes at least one update**: at a stopped state with `m = 0` anchors, `U^T U = I`
  would give `P_{i0} = I ≠ 0`, so `G = ∅` and `ν(G) = 0 < 1/2`;
* **`exists_transport_rectangle` (Lemma 3.11) with every hypothesis proved** (`n = 1024`,
  `b = 1`, the size condition `2^30 (105000 log³ 2048) ≤ 1024^10` checked through
  `log 2048 ≤ 2048`), and the rectangle has positive mass: `A` and `Y'` are nonempty;
* `transport_size_of_le` at the threshold `n = 2^130` (with `d = n + 1`), and
  `exists_transport_rectangle_of_le` for the same data at `n = 2^130`.
-/

namespace CommunicationComplexityChecks.CubeRootRankTransportRectangle

open Matrix CommunicationComplexity.CubeRootRank
open scoped MatrixOrder

/-- The `1 × 1` identity matrix. -/
local notation "I₁" => (1 : Matrix Unit Unit ℝ)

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

theorem mutualInfo_perfect_le : mutualInfo perfect ≤ 1 := by
  have e : mutualInfo perfect = Real.log 2 := by
    simp only [mutualInfo, perfect, Fintype.sum_bool]
    norm_num
    ring
  rw [e]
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

theorem S_eq_one : S = 1 := by
  ext i j
  obtain rfl : i = j := Subsingleton.elim _ _
  simp [S]

theorem S_injective : Function.Injective S := Function.injective_of_subsingleton S

theorem S_row (i : Unit) : S i ⬝ᵥ S i ≤ 1 := by simp [S, dotProduct]

/-- `z = W s / 2 = 1/2` for `W = I`, so `‖z‖ ≤ C/2` with `C = 1`. -/
theorem anchorPts_norm (i : Unit) : ‖anchorPts 1 S i‖ ≤ 1 / 2 := by
  rw [EuclideanSpace.norm_eq]
  simp [anchorPts_apply, S, mulVec, dotProduct]

theorem isLaw_one : IsLaw (fun _ : Unit => (1 : ℝ)) :=
  ⟨fun _ => zero_le_one, by simp⟩

/-! ### Interpolation maps and projections of one row -/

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

/-- `B^T B = U^T U` for the single row. -/
theorem levelGram_unit (a : ℝ) (U : Matrix Unit Unit ℝ) (i : Unit) :
    levelGram a (anchorPts 1 S) S U i = Uᵀ * U := by
  rw [levelGram, interp_unit, S_eq_one, Matrix.one_mul]

theorem specProj_one {c : ℝ} (hc : c ≤ 1) : specProj I₁ c = 1 := by
  rw [specProj, ← one_smul ℝ I₁, ← Algebra.algebraMap_eq_smul_one,
    cfc_algebraMap]
  simp [hc]

theorem scaleLam_sq_le (j : ℕ) : scaleLam (Fintype.card Unit) j ^ 2 ≤ 1 := by
  have h1 : (1 / 8 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) ≤ (1 / 8) ^ j := by positivity
  have h3 : scaleLam (Fintype.card Unit) j = (1 / 8) ^ j / 16 := by
    simp [scaleLam]
  rw [h3]
  nlinarith

/-- `P_{ij} = I` when `U^T U = I`. -/
theorem scaleProj_of_orth {U : Matrix Unit Unit ℝ} (hU : Uᵀ * U = 1) (t : ℝ) (j : ℕ)
    (i : Unit) : scaleProj t (anchorPts 1 S) S U j i = 1 := by
  rw [scaleProj, levelProj, levelGram_unit, hU, specProj_one (scaleLam_sq_le j)]

/-- `r_j = 1` at `U = I` for the point mass. -/
theorem scaleRank_one (t : ℝ) (j : ℕ) :
    scaleRank (fun _ : Unit => (1 : ℝ)) t (anchorPts 1 S) S I₁ j = 1 := by
  have h : ∀ i, scaleProj t (anchorPts 1 S) S I₁ j i = 1 := fun i =>
    scaleProj_of_orth (by simp) t j i
  simp [scaleRank, h]

/-- At `U = I` no row has `P_{i0} = 0`. -/
theorem filter_scaleProj_one (t : ℝ) :
    Finset.univ.filter (fun i => scaleProj t (anchorPts 1 S) S I₁ 0 i = 0) = ∅ := by
  ext i
  simp [scaleProj_of_orth (U := 1) (by simp) t 0 i]

/-! ### The glue -/

/-- `transport_posDef_of_one_le` and `transport_factor_iff` at `D = U = I`. -/
example : Matrix.PosDef I₁ ∧
    (I₁ * 1ᵀ = 1⁻¹ ↔ I₁ᵀ * 1 * 1 = 1) :=
  ⟨transport_posDef_of_one_le le_rfl, transport_factor_iff (transport_posDef_of_one_le le_rfl)⟩

/-- **The number of updates** at `n = 2`, `d = 3`. -/
example : 1 + 40 * (320 * Real.log (2 * ((2 : ℕ) : ℝ)) ^ 2 + 2) *
      Real.log (2 * (320 * Real.log (2 * ((2 : ℕ) : ℝ)) ^ 2 * ((3 : ℕ) : ℝ) + 1) / Real.log 2) ≤
    105000 * Real.log (2 * ((2 : ℕ) : ℝ)) ^ 3 :=
  transport_count_le le_rfl (by norm_num)

/-- **The deletion budget** at `n = 2`, `d = 3`. -/
example : 80 * (320 * Real.log (2 * ((2 : ℕ) : ℝ)) ^ 2 * ((3 : ℕ) : ℝ) + 1) *
      (12 / ((2 : ℕ) : ℝ) ^ 90 + 1 / ((2 : ℕ) : ℝ) ^ 40) ≤ 1 / 2 :=
  transport_deletion_budget le_rfl (by norm_num)

/-- **The transfer of the row mass** with `ρ = 1`, `m = 0`, one row of mass `1` and `Y' = Y`. -/
example : 0 < (∑ _i ∈ (Finset.univ : Finset Unit), (1 : ℝ)) * (∑ y ∈ Finset.univ, μY y) ∧
    -Real.log ((∑ _i ∈ (Finset.univ : Finset Unit), (1 : ℝ)) * (∑ y ∈ Finset.univ, μY y)) ≤
      ((0 : ℕ) : ℝ) * Real.log 1 + Real.log (32 / 7) + 16 / 3 * (((0 : ℕ) : ℝ) * 0 + 1) :=
  transport_original_mass (μ₀ := fun _ : Unit => (1 : ℝ)) (μf := fun _ => 1) (ρ := 1)
    one_pos (fun _ => by norm_num) Finset.univ Finset.univ Finset.univ (by norm_num)
    (by norm_num) (by rw [isLaw_μY.2]; norm_num) (by rw [isLaw_μY.2]; norm_num)

/-- **The per-row bound** at `W = D = U = I`, `t = 1`, `n = 1`. -/
example : |transportRowPot 1 (anchorPts 1 S) S I₁ ()| ≤
    320 * Real.log (2 * ((1 : ℕ) : ℝ)) ^ 2 * Fintype.card Unit + 1 :=
  abs_transportRowPot_le le_rfl le_rfl (by simp) S_injective S_row le_rfl le_rfl (by simp)
    (by simp) ()

/-- `R = 1` at the initial state with the point mass (all `r_j = 1`, maximized at `j = 0`). -/
example : transportRad (fun _ : Unit => (1 : ℝ)) 1 (anchorPts 1 S) S I₁ = 1 := by
  rw [transportRad_eq _ _ _ _ _ (Nat.zero_le _) fun l _ => by
    rw [scaleRank_one, scaleRank_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [pow_zero, one_mul, mul_one]
    exact one_le_pow₀ (by norm_num), scaleRank_one]
  norm_num

/-- **The running condition**: at the initial state `G = ∅`, so `r_0 > 1/2`. -/
example : 1 / 2 < scaleRank (fun _ : Unit => (1 : ℝ)) 1 (anchorPts 1 S) S I₁ 0 :=
  half_lt_scaleRank_of_running isLaw_one 1 _ S 1 (by rw [filter_scaleProj_one]; norm_num)

/-- **The bounds at the running initial state**, every hypothesis proved (`n = 1`). -/
example : 1 / 2 < transportRad (fun _ : Unit => (1 : ℝ)) 1 (anchorPts 1 S) S I₁ ∧
    Real.log 2 * transportRad (fun _ : Unit => (1 : ℝ)) 1 (anchorPts 1 S) S I₁ ≤
      transportPot (fun _ : Unit => (1 : ℝ)) 1 (anchorPts 1 S) S I₁ ∧
    transportPot (fun _ : Unit => (1 : ℝ)) 1 (anchorPts 1 S) S I₁ ≤
      320 * Real.log (2 * ((1 : ℕ) : ℝ)) ^ 2 *
        transportRad (fun _ : Unit => (1 : ℝ)) 1 (anchorPts 1 S) S I₁ + 1 :=
  transport_running_bounds le_rfl le_rfl (by simp) S_injective S_row le_rfl le_rfl (by simp)
    isLaw_one (by rw [scaleRank_one]; norm_num)

/-- **One update from the initial state**, every hypothesis of `exists_transport_update` proved
(`n = 2`, `C = 1`). -/
example : ∃ j < scaleL (Fintype.card Unit),
    (∀ l ≤ scaleL (Fintype.card Unit),
      scaleRank (fun _ : Unit => (1 : ℝ)) 1 (anchorPts 1 S) S I₁ l / 2 ^ l ≤
        scaleRank (fun _ : Unit => (1 : ℝ)) 1 (anchorPts 1 S) S I₁ j / 2 ^ j) ∧
    ∃ (x : Unit) (ν : Unit → ℝ) (U' : Matrix Unit Unit ℝ), 0 < (1 : ℝ) ∧ IsLaw ν ∧
      U' * U'ᵀ = (1 + (scaleLam (Fintype.card Unit) (scaleL (Fintype.card Unit)) ^ 2)⁻¹ •
        ((interp 1 (anchorPts 1 S) S x)ᵀ * interp 1 (anchorPts 1 S) S x))⁻¹ ∧
      (∀ i, ν i ≤ Real.exp (4800 * (1 + 1 ^ 2) * 1 * Real.log (2 * ((2 : ℕ) : ℝ)) ^ 2) * 1) ∧
      transportPot ν 1 (anchorPts 1 S) S U' ≤
        transportPot (fun _ : Unit => (1 : ℝ)) 1 (anchorPts 1 S) S I₁ -
          scaleRank (fun _ : Unit => (1 : ℝ)) 1 (anchorPts 1 S) S I₁ j / 2 ^ j / 40 :=
  exists_transport_update (C := 1) (n := 2) le_rfl le_rfl (by simp) S_injective S_row le_rfl
    anchorPts_norm le_rfl (by simp) isLaw_one (by rw [scaleRank_one]; norm_num)

/-! ### The iteration -/

/-- **`exists_transport_terminal_state` with every hypothesis proved** (`n = 2`), and the
iteration makes at least one update: with no anchor, `U^T U = I` would give `P_{i0} = I ≠ 0`,
so `G = ∅` and `ν(G) = 0 < 1/2`. -/
theorem terminal_state_instance : ∃ m : ℕ, 1 ≤ m ∧
    (m : ℝ) ≤ 105000 * Real.log (2 * ((2 : ℕ) : ℝ)) ^ 3 ∧
    ∃ (x : Fin m → Unit) (ν : Unit → ℝ) (U : Matrix Unit Unit ℝ), IsLaw ν ∧
      Uᵀ * (1 + (scaleLam (Fintype.card Unit) (scaleL (Fintype.card Unit)) ^ 2)⁻¹ •
        ∑ j, (interp 1 (anchorPts 1 S) S (x j))ᵀ * interp 1 (anchorPts 1 S) S (x j)) * U = 1 ∧
      1 / 2 ≤ ∑ i ∈ Finset.univ.filter (fun i => scaleProj 1 (anchorPts 1 S) S U 0 i = 0),
        ν i := by
  obtain ⟨m, x, ν, U, hν, hU, hG, hm, -⟩ :=
    exists_transport_terminal_state (W := 1) le_rfl S_injective S_row (t := 1) le_rfl (C := 1)
      anchorPts_norm (n := 2) le_rfl (by simp) (by simp) isLaw_one
  refine ⟨m, ?_, hm, x, ν, U, hν, hU, hG⟩
  by_contra h
  obtain rfl : m = 0 := by omega
  have hUU : Uᵀ * U = 1 := by simpa using hU
  have hfilter : Finset.univ.filter (fun i => scaleProj 1 (anchorPts 1 S) S U 0 i = 0) = ∅ := by
    ext i
    simp [scaleProj_of_orth hUU 1 0 i]
  rw [hfilter, Finset.sum_empty] at hG
  norm_num at hG

/-! ### Lemma 3.11 -/

/-- The size condition for `n = 1024`, `d = 1`: `2^30 (105000 log³ 2048) ≤ 1024^10`. -/
theorem size_1024 : 2 ^ 30 * (105000 * Real.log (2 * ((1024 : ℕ) : ℝ)) ^ 3) *
    (Fintype.card Unit : ℝ) ^ 9 ≤ ((1024 : ℕ) : ℝ) ^ 10 := by
  have h0 : 0 ≤ Real.log (2 * ((1024 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have h1 : Real.log (2 * ((1024 : ℕ) : ℝ)) ≤ 2048 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 * ((1024 : ℕ) : ℝ))
    norm_num at this ⊢
    linarith
  have h3 := pow_le_pow_left₀ h0 h1 3
  simp only [Fintype.card_unit, Nat.cast_one, one_pow, mul_one]
  calc 2 ^ 30 * (105000 * Real.log (2 * ((1024 : ℕ) : ℝ)) ^ 3) ≤
        2 ^ 30 * (105000 * 2048 ^ 3) := by gcongr
    _ ≤ ((1024 : ℕ) : ℝ) ^ 10 := by norm_num

/-- **`exists_transport_rectangle` (Lemma 3.11) with every hypothesis proved**: `n = 1024`,
`d = 1`, one row, `W = I`, `C = 1`, `t = 1`, the uniform column law, the perfect observation
with `b = 1`, and the row law `μ_X = 1`. The rectangle has positive mass (`A` and `Y'` are
nonempty), and its mass satisfies the bound of the lemma. -/
theorem rectangle_instance : ∃ A : Finset Unit, ∃ Y' : Finset Bool, A.Nonempty ∧ Y'.Nonempty ∧
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i ∈ A, ∀ y ∈ Y', S i ⬝ᵥ V y = σ) ∧
    0 < (∑ _i ∈ A, (1 : ℝ)) * (∑ y ∈ Y', μY y) ∧
    -Real.log ((∑ _i ∈ A, (1 : ℝ)) * (∑ y ∈ Y', μY y)) ≤
      504000000 * (1 + 1 ^ 2) * 1 * Real.log (2 * ((1024 : ℕ) : ℝ)) ^ 5 +
        560000 * 1 * Real.log (2 * ((1024 : ℕ) : ℝ)) ^ 3 + 8 := by
  obtain ⟨A, Y', hmono, hpos, hlog⟩ :=
    exists_transport_rectangle (Zt := fun _ => Bool) (n := 1024) (by norm_num) (by simp)
      S_injective S_row (W := 1) le_rfl (C := 1) anchorPts_norm (t := 1) le_rfl isLaw_μY
      μY_pos V S_mul_V moment_V (fun _ => perfect) (fun _ => perfect_nonneg)
      (fun _ => perfect_marg) (b := 1) (fun _ => mutualInfo_perfect_le)
      (fun _ => (trace_perfect_le _).trans (by positivity)) size_1024 isLaw_one
  refine ⟨A, Y', ?_, ?_, hmono, hpos, hlog⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hpos
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hpos

/-! ### The threshold `n ≥ 2^130` -/

/-- **`transport_size_of_le` at the threshold** `n = 2^130`, with the largest allowed
`d = n + 1`. -/
example : 2 ^ 30 * (105000 * Real.log (2 * ((2 ^ 130 : ℕ) : ℝ)) ^ 3) *
    ((2 ^ 130 + 1 : ℕ) : ℝ) ^ 9 ≤ ((2 ^ 130 : ℕ) : ℝ) ^ 10 :=
  transport_size_of_le le_rfl le_rfl

/-- **`exists_transport_rectangle_of_le`** for the same data at `n = 2^130`, every hypothesis
proved: the rectangle has positive mass. -/
example : ∃ A : Finset Unit, ∃ Y' : Finset Bool,
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i ∈ A, ∀ y ∈ Y', S i ⬝ᵥ V y = σ) ∧
    0 < (∑ _i ∈ A, (1 : ℝ)) * (∑ y ∈ Y', μY y) := by
  obtain ⟨A, Y', hmono, hpos, -⟩ :=
    exists_transport_rectangle_of_le (Zt := fun _ => Bool) (n := 2 ^ 130) le_rfl (by simp)
      S_injective S_row (W := 1) le_rfl (C := 1) anchorPts_norm (t := 1) le_rfl isLaw_μY
      μY_pos V S_mul_V moment_V (fun _ => perfect) (fun _ => perfect_nonneg)
      (fun _ => perfect_marg) (b := 1) (fun _ => mutualInfo_perfect_le)
      (fun _ => (trace_perfect_le _).trans (by positivity)) isLaw_one
  exact ⟨A, Y', hmono, hpos⟩

end CommunicationComplexityChecks.CubeRootRankTransportRectangle
