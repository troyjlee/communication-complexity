import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Translate.Poly

/-!
# The translation argument (§4.5): the shift, the split and the reindexing maps

Moment vectors of order `a` (index set `Mon gr S b_a`, weight `β_a`), of order `b` (index set
`Mon gr S' b_b`, weight `β_b`, with `S ⊆ S'` the local variables at the next index) and of order
`u = a + b` (`Mon gr S b_u`, weight `β_u`); the evaluations `ev(z) = (β^{|ν|} p_ν(z))_ν` are
`momEvalV`. The maps of the translation argument (Luo §4.5, lines 739–787; milestone-0 report
F17–F24):

* `shiftM w` (`S_w`): `(S_w y)_μ = ∑_{ν ≤ μ} β_u^{|μ|} splitCoef(μ; ν, μ - ν) β_a^{-|ν|} y_ν
  p_{μ-ν}(w)`. Reading `y` as the functional `Λ_y` (divide the degree-`d` coefficients by `β_a^d`),
  `⟨m, S_w y⟩ = Λ_y[P_m(w + ·) - P_m(w)]` for the polynomial `P_m` of a moment `m`. By the shift
  identity, `S_w ev_a(z) = ev_u(z + w) - ev_u(w)` (`shiftM_evA`; this is the translation of line
  741, `z_{i'i} + w_i = z_{i'x}`).
* `jM` (`J`): the term `ν = μ`, `J ev_a(z) = ev_u(z)` (`jM_evA`).
* `d2M y`: `Δ₂(y ⊗ ·)` with the coefficients of `d2L` (line 655). `Δ₂(y ⊗ ev_b(w)) = S_w y - J y`
  (`d2M_evB`): the split into two parts of positive degree is the full shift minus the term with
  no `w`.
* `kM nmA` (`K`): the reindexing of (4.9). If the coordinates `w_{nmA ν}` of new variables
  `nmA ν ∉ S` record `y_ν` (`y_ν = θ w_{nmA ν}`), then `S_w y = θ K ev_b(w)` (`shiftM_new`): the
  entry `μ` reads only the entries `e_{nmA ν} + (μ - ν)` of `ev_b(w)`, one new variable times an old
  monomial (line 778), with weight `β_u^{|μ|} splitCoef(μ; ν, μ - ν) β_a^{-|ν|}
  β_b^{-(|μ - ν| + 1)} nrm(μ - ν)/nrm(e_v + μ - ν)` (`kw`; the last factor is the insertion cost
  `1/√(|μ - ν| + 1)` of lines 778–782).
* `sum_norm_kM_sq_le`: for an injective family of names `nm A ν` outside `S`,
  `∑_A ‖K_A y‖² ≤ β_b^{-2} ‖y‖²`, when `β_u (β_a^{-1} + β_b^{-1}) ≤ 1`: by Cauchy–Schwarz in `ν`,
  the Vandermonde bound `∑_{ν ≤ μ} weight² ≤ β_b^{-2} (β_u(β_a^{-1} + β_b^{-1}))^{2|μ|}`
  (`sum_splitCoef_sq_le`), and the injectivity of `(A, μ, ν) ↦ e_{nm A ν} + (μ - ν)` (the entries of
  `y` used form a subarray without repetition, lines 776–779).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append.Translate

open Finset Heat CubeRootRank
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ] (gr : τ → ℕ) (S S' : Finset τ) (bA bB bU : ℕ)
  (βa βb βu : ℝ)

omit [Fintype τ] [DecidableEq τ] in
/-- The weight `β_u^{|μ|} splitCoef(μ; ν, μ - ν) / β_a^{|ν|}`. -/
noncomputable def scf (μ ν : τ → ℕ) : ℝ :=
  βu ^ mdeg μ * splitCoef μ ![ν, μ - ν] / βa ^ mdeg ν

/-- `S_w`: `(S_w y)_μ = ∑_{ν ≤ μ} scf(μ, ν) p_{μ-ν}(w) y_ν`. -/
noncomputable def shiftM (w : EuclideanSpace ℝ τ) :
    EuclideanSpace ℝ (Mon gr S bA) →L[ℝ] EuclideanSpace ℝ (Mon gr S bU) :=
  matCLM (Matrix.of fun μ ν => if ν.1 ≤ μ.1 then scf βa βu μ.1 ν.1 * pmon (μ.1 - ν.1) w else 0)

/-- `J`: `(J y)_μ = (β_u/β_a)^{|μ|} y_μ`. -/
noncomputable def jM : EuclideanSpace ℝ (Mon gr S bA) →L[ℝ] EuclideanSpace ℝ (Mon gr S bU) :=
  matCLM (Matrix.of fun μ ν => if μ.1 = ν.1 then (βu / βa) ^ mdeg μ.1 else 0)

/-- `Δ₂(y ⊗ ·)`, with the coefficients of `d2L` (line 655). -/
noncomputable def d2M (y : EuclideanSpace ℝ (Mon gr S bA)) :
    EuclideanSpace ℝ (Mon gr S' bB) →L[ℝ] EuclideanSpace ℝ (Mon gr S bU) :=
  matCLM (Matrix.of fun μ ν₂ => ∑ ν₁ : Mon gr S bA, if μ.1 = ν₁.1 + ν₂.1 then
    βu ^ mdeg μ.1 * splitCoef μ.1 ![ν₁.1, ν₂.1] / (βa ^ mdeg ν₁.1 * βb ^ mdeg ν₂.1) * y ν₁
    else 0)

/-- The weight of the reindexing `K` (4.9). -/
noncomputable def kw (μ ν : τ → ℕ) (v : τ) : ℝ :=
  scf βa βu μ ν / βb ^ (mdeg (μ - ν) + 1) *
    (Third.nrm (μ - ν) / Third.nrm ((Pi.single v 1 : τ → ℕ) + (μ - ν)))

/-- `K`: `(K y)_μ = ∑_{ν ≤ μ} kw(μ, ν) y_{e_{nmA ν} + (μ - ν)}`. -/
noncomputable def kM (nmA : Mon gr S bA → τ) :
    EuclideanSpace ℝ (Mon gr S' bB) →L[ℝ] EuclideanSpace ℝ (Mon gr S bU) :=
  matCLM (Matrix.of fun μ ρ => ∑ ν : Mon gr S bA, if ν.1 ≤ μ.1 then
    (if (Pi.single (nmA ν) 1 : τ → ℕ) + (μ.1 - ν.1) = ρ.1 then kw βa βb βu μ.1 ν.1 (nmA ν) else 0)
    else 0)

/-! ### Entries -/

variable {gr S S' bA bB bU βa βb βu}

theorem momEvalV_apply (b : ℕ) (β : ℝ) (z : EuclideanSpace ℝ τ) (ν : Mon gr S b) :
    momEvalV gr S b β z ν = β ^ mdeg ν.1 * pmon ν.1 z :=
  rfl

/-- `∑_ρ [t = ρ] f(ρ) = f(t)` if `t` is a monomial of the set, `0` otherwise. -/
theorem sum_mon_ite_eq' {b : ℕ} (t : τ → ℕ) (f : (τ → ℕ) → ℝ) :
    ∑ ρ : Mon gr S b, (if t = ρ.1 then f ρ.1 else 0) = if t ∈ monSet gr S b then f t else 0 := by
  by_cases h : t ∈ monSet gr S b
  · rw [ite_eq_left h, sum_eq_single ⟨t, h⟩, ite_eq_left rfl]
    · intro ρ _ hρ
      rw [ite_eq_right (fun e => hρ (Subtype.ext e.symm))]
    · intro hc; exact absurd (mem_univ _) hc
  · rw [ite_eq_right h]
    refine sum_eq_zero fun ρ _ => ?_
    rw [ite_eq_right (fun (e : t = ρ.1) => h (by rw [e]; exact ρ.2))]

theorem jM_apply (y : EuclideanSpace ℝ (Mon gr S bA)) (μ : Mon gr S bU) :
    jM gr S bA bU βa βu y μ = (βu / βa) ^ mdeg μ.1 * ext y μ.1 := by
  unfold jM
  rw [matCLM_apply]
  simp only [Matrix.of_apply]
  exact sum_mon_ite_eq y μ.1 _

theorem kM_apply (nmA : Mon gr S bA → τ) (y : EuclideanSpace ℝ (Mon gr S' bB)) (μ : Mon gr S bU) :
    kM gr S S' bA bB bU βa βb βu nmA y μ = ∑ ν : Mon gr S bA, if ν.1 ≤ μ.1 then
      kw βa βb βu μ.1 ν.1 (nmA ν) * ext y ((Pi.single (nmA ν) 1 : τ → ℕ) + (μ.1 - ν.1)) else 0 := by
  unfold kM
  rw [matCLM_apply]
  simp only [Matrix.of_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ν _ => ?_
  split_ifs with h
  · exact sum_mon_ite_eq y _ _
  · simp

/-! ### The identities -/

/-- `J ev_a(z) = ev_u(z)`. -/
theorem jM_evA (hAB : bU ≤ bA) (hβa : βa ≠ 0) (z : EuclideanSpace ℝ τ) :
    jM gr S bA bU βa βu (momEvalV gr S bA βa z) = momEvalV gr S bU βu z := by
  ext μ
  rw [jM_apply, ext_of_mem _ (mem_monSet_mono μ.2 subset_rfl hAB), momEvalV_apply,
    momEvalV_apply]
  simp only
  rw [div_pow]
  field_simp

/-- **The translation** (line 741): `S_w ev_a(z) = ev_u(z + w) - ev_u(w)`. -/
theorem shiftM_evA (hAB : bU ≤ bA) (hβa : βa ≠ 0) (z w : EuclideanSpace ℝ τ) :
    shiftM gr S bA bU βa βu w (momEvalV gr S bA βa z) =
      momEvalV gr S bU βu (z + w) - momEvalV gr S bU βu w := by
  ext μ
  unfold shiftM
  rw [matCLM_apply, PiLp.sub_apply, momEvalV_apply, momEvalV_apply]
  simp only [Matrix.of_apply, ite_mul, zero_mul, momEvalV_apply]
  rw [sum_mon_le_eq μ.2 hAB (fun ν => scf βa βu μ.1 ν * pmon (μ.1 - ν) w *
    (βa ^ mdeg ν * pmon ν z))]
  have h0 : (0 : τ → ℕ) ∈ Third.boxF μ.1 := Third.mem_boxF.2 fun _ => Nat.zero_le _
  have hsum := add_sum_erase (Third.boxF μ.1) (fun ν => scf βa βu μ.1 ν * pmon (μ.1 - ν) w *
    (βa ^ mdeg ν * pmon ν z)) h0
  have hF : ∀ ν, scf βa βu μ.1 ν * pmon (μ.1 - ν) w * (βa ^ mdeg ν * pmon ν z) =
      βu ^ mdeg μ.1 * (splitCoef μ.1 ![ν, μ.1 - ν] * pmon ν z * pmon (μ.1 - ν) w) := by
    intro ν
    unfold scf
    have : βa ^ mdeg ν ≠ 0 := pow_ne_zero _ hβa
    field_simp
  simp only [hF] at hsum ⊢
  have hsum2 : ∑ ν ∈ Third.boxF μ.1, βu ^ mdeg μ.1 *
      (splitCoef μ.1 ![ν, μ.1 - ν] * pmon ν z * pmon (μ.1 - ν) w) =
      βu ^ mdeg μ.1 * pmon μ.1 (z + w) := by
    rw [← mul_sum, ← pmon_add]
  rw [hsum2, splitCoef_zero_left, Second.pmon_zero, tsub_zero] at hsum
  linarith

/-- **The split** (F23): `Δ₂(y ⊗ ev_b(w)) = S_w y - J y`, for nonzero weights `β_a`, `β_b`. -/
theorem d2M_evB (hS : S ⊆ S') (hUB : bU ≤ bB) (hβa : βa ≠ 0) (hβb : βb ≠ 0)
    (y : EuclideanSpace ℝ (Mon gr S bA))
    (w : EuclideanSpace ℝ τ) :
    d2M gr S S' bA bB bU βa βb βu y (momEvalV gr S' bB βb w) =
      shiftM gr S bA bU βa βu w y - jM gr S bA bU βa βu y := by
  ext μ
  rw [PiLp.sub_apply]
  unfold d2M shiftM jM
  rw [matCLM_apply, matCLM_apply, matCLM_apply]
  simp only [Matrix.of_apply, sum_mul, momEvalV_apply]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun ν₁ _ => ?_
  have hcond : ∀ ν₂ : Mon gr S' bB, (μ.1 = ν₁.1 + ν₂.1) ↔ (ν₁.1 ≤ μ.1 ∧ μ.1 - ν₁.1 = ν₂.1) := by
    intro ν₂
    constructor
    · intro e; rw [e]; exact ⟨le_self_add, add_tsub_cancel_left _ _⟩
    · rintro ⟨hle, e⟩; rw [← e, add_tsub_cancel_of_le hle]
  have hL : ∑ ν₂ : Mon gr S' bB, (if μ.1 = ν₁.1 + ν₂.1 then βu ^ mdeg μ.1 *
        splitCoef μ.1 ![ν₁.1, ν₂.1] / (βa ^ mdeg ν₁.1 * βb ^ mdeg ν₂.1) * y ν₁ else 0) *
        (βb ^ mdeg ν₂.1 * pmon ν₂.1 w) =
      if ν₁.1 ≤ μ.1 then (if μ.1 - ν₁.1 ∈ monSet gr S' bB then
        scf βa βu μ.1 ν₁.1 * pmon (μ.1 - ν₁.1) w * y ν₁ else 0) else 0 := by
    by_cases hle : ν₁.1 ≤ μ.1
    · rw [ite_eq_left hle]
      calc _ = ∑ ν₂ : Mon gr S' bB, (if μ.1 - ν₁.1 = ν₂.1 then
            (fun t => scf βa βu μ.1 ν₁.1 * pmon t w * y ν₁) ν₂.1 else 0) := by
            refine sum_congr rfl fun ν₂ _ => ?_
            by_cases e : μ.1 - ν₁.1 = ν₂.1
            · rw [ite_eq_left ((hcond ν₂).2 ⟨hle, e⟩), ite_eq_left e, ← e]
              dsimp only
              unfold scf
              have : βb ^ mdeg (μ.1 - ν₁.1) ≠ 0 := pow_ne_zero _ hβb
              have : βa ^ mdeg ν₁.1 ≠ 0 := pow_ne_zero _ hβa
              field_simp
            · rw [ite_eq_right (fun h => e ((hcond ν₂).1 h).2), ite_eq_right e, zero_mul]
        _ = _ := sum_mon_ite_eq' (gr := gr) (S := S') (b := bB) (μ.1 - ν₁.1)
            (fun t => scf βa βu μ.1 ν₁.1 * pmon t w * y ν₁)
    · rw [ite_eq_right hle]
      refine sum_eq_zero fun ν₂ _ => ?_
      rw [ite_eq_right (fun h => hle ((hcond ν₂).1 h).1), zero_mul]
  rw [hL]
  by_cases heq : μ.1 = ν₁.1
  · have hm : μ.1 - ν₁.1 ∉ monSet gr S' bB := by
      rw [heq, tsub_self]; exact zero_not_mem_monSet gr S' bB
    rw [ite_eq_left (le_of_eq heq.symm), ite_eq_right hm, ite_eq_left (le_of_eq heq.symm),
      ite_eq_left heq]
    unfold scf
    rw [← heq, tsub_self, Second.pmon_zero, ← tsub_self μ.1, splitCoef_self, div_pow]
    ring
  · rw [ite_eq_right heq, zero_mul, sub_zero]
    by_cases hle : ν₁.1 ≤ μ.1
    · have hne : μ.1 - ν₁.1 ≠ 0 := by
        intro h0
        exact heq (le_antisymm (tsub_eq_zero_iff_le.mp h0) hle)
      have hm : μ.1 - ν₁.1 ∈ monSet gr S' bB :=
        mem_monSet_of_le (mem_monSet_mono μ.2 hS le_rfl) tsub_le_self hne hUB
      rw [ite_eq_left hle, ite_eq_left hm, ite_eq_left hle]
    · rw [ite_eq_right hle, ite_eq_right hle, zero_mul]

/-- **The reindexing** (4.9), F20–F21: if `y_ν = θ w_{nmA ν}` for new variables `nmA ν ∉ S`, then
`S_w y = θ K ev_b(w)`. -/
theorem shiftM_new (hβb : βb ≠ 0) (nmA : Mon gr S bA → τ) (hnS : ∀ ν, nmA ν ∉ S)
    (hgr : ∀ ν (μ : Mon gr S bU), ν.1 ≤ μ.1 →
      (Pi.single (nmA ν) 1 : τ → ℕ) + (μ.1 - ν.1) ∈ monSet gr S' bB)
    (θ : ℝ) (w : EuclideanSpace ℝ τ) (dy : EuclideanSpace ℝ (Mon gr S bA))
    (hdy : ∀ ν, dy ν = θ * w (nmA ν)) :
    shiftM gr S bA bU βa βu w dy =
      θ • kM gr S S' bA bB bU βa βb βu nmA (momEvalV gr S' bB βb w) := by
  ext μ
  rw [PiLp.smul_apply, kM_apply, smul_eq_mul, mul_sum]
  unfold shiftM
  rw [matCLM_apply]
  simp only [Matrix.of_apply]
  refine sum_congr rfl fun ν _ => ?_
  split_ifs with hle
  · rw [ext_of_mem _ (hgr ν μ hle), momEvalV_apply, hdy]
    simp only
    rw [mdeg_single_add]
    have hv : (μ.1 - ν.1) (nmA ν) = 0 := by
      rw [Pi.sub_apply, eq_zero_of_not_mem μ.2 (hnS ν), Nat.zero_sub]
    have hn1 := Third.nrm_pos (μ.1 - ν.1)
    have hn2 := Third.nrm_pos ((Pi.single (nmA ν) 1 : τ → ℕ) + (μ.1 - ν.1))
    have hp := pmon_single_add (v := nmA ν) (μ := μ.1 - ν.1) w
    unfold kw
    have hb : βb ^ (mdeg (μ.1 - ν.1) + 1) ≠ 0 := pow_ne_zero _ hβb
    field_simp
    linear_combination (-(scf βa βu μ.1 ν.1 * θ)) * hp
  · simp

/-! ### The norm of the reindexing -/

/-- The weight of `K` is at most the Vandermonde term. -/
theorem kw_sq_le (hβa : 0 < βa) (hβb : 0 < βb) {μ ν : τ → ℕ} {v : τ} (hv : (μ - ν) v = 0) :
    kw βa βb βu μ ν v ^ 2 ≤ βb⁻¹ ^ 2 * ((βu ^ mdeg μ) ^ 2 *
      (splitCoef μ ![ν, μ - ν] ^ 2 * (βa⁻¹ ^ mdeg ν * βb⁻¹ ^ mdeg (μ - ν)) ^ 2)) := by
  have hn1 := Third.nrm_pos (μ - ν)
  have hn2 := Third.nrm_pos ((Pi.single v 1 : τ → ℕ) + (μ - ν))
  have hle := nrm_le_nrm_single_add hv
  set r := Third.nrm (μ - ν) / Third.nrm ((Pi.single v 1 : τ → ℕ) + (μ - ν)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hn2).2 hle
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  unfold kw
  rw [← hr]
  set X := scf βa βu μ ν / βb ^ (mdeg (μ - ν) + 1) with hX
  have hX2 : X ^ 2 = βb⁻¹ ^ 2 * ((βu ^ mdeg μ) ^ 2 *
      (splitCoef μ ![ν, μ - ν] ^ 2 * (βa⁻¹ ^ mdeg ν * βb⁻¹ ^ mdeg (μ - ν)) ^ 2)) := by
    rw [hX]
    unfold scf
    simp only [inv_pow]
    have : βa ^ mdeg ν ≠ 0 := pow_ne_zero _ hβa.ne'
    have : βb ^ mdeg (μ - ν) ≠ 0 := pow_ne_zero _ hβb.ne'
    field_simp
    ring
  rw [mul_pow, ← hX2]
  nlinarith [sq_nonneg X]

/-- The weights of one row of `K` have squared sum at most `β_b^{-2}`. -/
theorem sum_kw_sq_le (hAB : bU ≤ bA) (hβa : 0 < βa) (hβb : 0 < βb) (hβu : 0 < βu)
    (hβ : βu * (βa⁻¹ + βb⁻¹) ≤ 1) (nmA : Mon gr S bA → τ) (hnS : ∀ ν, nmA ν ∉ S)
    (μ : Mon gr S bU) :
    ∑ ν : Mon gr S bA, (if ν.1 ≤ μ.1 then kw βa βb βu μ.1 ν.1 (nmA ν) else 0) ^ 2 ≤ βb⁻¹ ^ 2 := by
  set F : (τ → ℕ) → ℝ := fun ν => βb⁻¹ ^ 2 * ((βu ^ mdeg μ.1) ^ 2 *
    (splitCoef μ.1 ![ν, μ.1 - ν] ^ 2 * (βa⁻¹ ^ mdeg ν * βb⁻¹ ^ mdeg (μ.1 - ν)) ^ 2)) with hF
  have hF0 : ∀ ν, 0 ≤ F ν := fun ν => by rw [hF]; positivity
  calc ∑ ν : Mon gr S bA, (if ν.1 ≤ μ.1 then kw βa βb βu μ.1 ν.1 (nmA ν) else 0) ^ 2
      ≤ ∑ ν : Mon gr S bA, (if ν.1 ≤ μ.1 then F ν.1 else 0) := by
        refine sum_le_sum fun ν _ => ?_
        split_ifs with hle
        · have hv : (μ.1 - ν.1) (nmA ν) = 0 := by
            rw [Pi.sub_apply, eq_zero_of_not_mem μ.2 (hnS ν), Nat.zero_sub]
          exact kw_sq_le hβa hβb hv
        · simp
    _ = ∑ ν ∈ (Third.boxF μ.1).erase 0, F ν := sum_mon_le_eq μ.2 hAB F
    _ ≤ ∑ ν ∈ Third.boxF μ.1, F ν :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun ν _ _ => hF0 ν
    _ = βb⁻¹ ^ 2 * ((βu ^ mdeg μ.1) ^ 2 * ∑ ν ∈ Third.boxF μ.1,
          splitCoef μ.1 ![ν, μ.1 - ν] ^ 2 * (βa⁻¹ ^ mdeg ν * βb⁻¹ ^ mdeg (μ.1 - ν)) ^ 2) := by
        rw [hF, ← mul_sum, ← mul_sum]
    _ ≤ βb⁻¹ ^ 2 * ((βu ^ mdeg μ.1) ^ 2 * ((βa⁻¹ + βb⁻¹) ^ mdeg μ.1) ^ 2) := by
        gcongr
        exact sum_splitCoef_sq_le (inv_nonneg.2 hβa.le) (inv_nonneg.2 hβb.le) μ.1
    _ = βb⁻¹ ^ 2 * ((βu * (βa⁻¹ + βb⁻¹)) ^ mdeg μ.1) ^ 2 := by rw [mul_pow βu]; ring
    _ ≤ βb⁻¹ ^ 2 * 1 := by
        gcongr
        have h0 : 0 ≤ βu * (βa⁻¹ + βb⁻¹) := by positivity
        have h1 := pow_le_one₀ h0 hβ (n := mdeg μ.1)
        have h2 : 0 ≤ (βu * (βa⁻¹ + βb⁻¹)) ^ mdeg μ.1 := pow_nonneg h0 _
        nlinarith
    _ = βb⁻¹ ^ 2 := mul_one _

/-- **The norm of the reindexing** (4.9), F24–F25: for injective names outside `S`,
`∑_A ‖K_A y‖² ≤ β_b^{-2} ‖y‖²`. -/
theorem sum_norm_kM_sq_le {𝔄 : Type*} [Fintype 𝔄] (hAB : bU ≤ bA) (hβa : 0 < βa)
    (hβb : 0 < βb) (hβu : 0 < βu) (hβ : βu * (βa⁻¹ + βb⁻¹) ≤ 1) (nm : 𝔄 → Mon gr S bA → τ)
    (hinj : ∀ A A' ν ν', nm A ν = nm A' ν' → A = A' ∧ ν = ν') (hnS : ∀ A ν, nm A ν ∉ S)
    (hgr : ∀ A ν (μ : Mon gr S bU), ν.1 ≤ μ.1 →
      (Pi.single (nm A ν) 1 : τ → ℕ) + (μ.1 - ν.1) ∈ monSet gr S' bB)
    (y : EuclideanSpace ℝ (Mon gr S' bB)) :
    ∑ A, ‖kM gr S S' bA bB bU βa βb βu (nm A) y‖ ^ 2 ≤ βb⁻¹ ^ 2 * ‖y‖ ^ 2 := by
  classical
  set Φ : 𝔄 × Mon gr S bU × Mon gr S bA → τ → ℕ :=
    fun t => (Pi.single (nm t.1 t.2.2) 1 : τ → ℕ) + (t.2.1.1 - t.2.2.1) with hΦ
  set g : (τ → ℕ) → ℝ := fun s => ext y s ^ 2 with hg
  -- one row
  have hrow : ∀ A (μ : Mon gr S bU), (kM gr S S' bA bB bU βa βb βu (nm A) y μ) ^ 2 ≤
      βb⁻¹ ^ 2 * ∑ ν : Mon gr S bA, (if ν.1 ≤ μ.1 then g (Φ (A, μ, ν)) else 0) := by
    intro A μ
    rw [kM_apply]
    have hcs := sum_mul_sq_le_sq_mul_sq univ
      (fun ν : Mon gr S bA => if ν.1 ≤ μ.1 then kw βa βb βu μ.1 ν.1 (nm A ν) else 0)
      (fun ν : Mon gr S bA => if ν.1 ≤ μ.1 then
        ext y ((Pi.single (nm A ν) 1 : τ → ℕ) + (μ.1 - ν.1)) else 0)
    have he1 : ∀ ν : Mon gr S bA, (if ν.1 ≤ μ.1 then kw βa βb βu μ.1 ν.1 (nm A ν) else 0) *
        (if ν.1 ≤ μ.1 then ext y ((Pi.single (nm A ν) 1 : τ → ℕ) + (μ.1 - ν.1)) else 0) =
        if ν.1 ≤ μ.1 then kw βa βb βu μ.1 ν.1 (nm A ν) *
          ext y ((Pi.single (nm A ν) 1 : τ → ℕ) + (μ.1 - ν.1)) else 0 := by
      intro ν; split_ifs <;> simp
    have he2 : ∀ ν : Mon gr S bA, (if ν.1 ≤ μ.1 then
        ext y ((Pi.single (nm A ν) 1 : τ → ℕ) + (μ.1 - ν.1)) else 0) ^ 2 =
        if ν.1 ≤ μ.1 then g (Φ (A, μ, ν)) else 0 := by
      intro ν; split_ifs <;> simp [hg, hΦ]
    simp only [he1, he2] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_right
      (sum_kw_sq_le hAB hβa hβb hβu hβ (nm A) (hnS A) μ) (sum_nonneg fun ν _ => ?_))
    by_cases h : ν.1 ≤ μ.1 <;> simp [h, hg, sq_nonneg]
  -- the entries read form a subarray without repetition
  have hT : ∑ A, ∑ μ : Mon gr S bU, ∑ ν : Mon gr S bA, (if ν.1 ≤ μ.1 then g (Φ (A, μ, ν)) else 0)
      ≤ ‖y‖ ^ 2 := by
    set T := (univ : Finset (𝔄 × Mon gr S bU × Mon gr S bA)).filter
      (fun t => t.2.2.1 ≤ t.2.1.1) with hTdef
    have h1 : ∑ A, ∑ μ : Mon gr S bU, ∑ ν : Mon gr S bA,
        (if ν.1 ≤ μ.1 then g (Φ (A, μ, ν)) else 0) = ∑ t ∈ T, g (Φ t) := by
      rw [hTdef, sum_filter]
      simp only [Fintype.sum_prod_type]
    have hinjT : Set.InjOn Φ T := by
      intro t ht t' ht' he
      simp only [hTdef, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
      have hv := congrFun he (nm t.1 t.2.2)
      simp only [hΦ, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
        eq_zero_of_not_mem t.2.1.2 (hnS t.1 t.2.2),
        eq_zero_of_not_mem t'.2.1.2 (hnS t.1 t.2.2), Nat.zero_sub, add_zero] at hv
      have hnm : nm t.1 t.2.2 = nm t'.1 t'.2.2 := by
        by_contra hc
        rw [Pi.single_eq_of_ne hc] at hv
        exact one_ne_zero hv
      obtain ⟨hA, hν⟩ := hinj _ _ _ _ hnm
      have he' : t.2.1.1 - t.2.2.1 = t'.2.1.1 - t'.2.2.1 := by
        have := he
        simp only [hΦ, hnm] at this
        exact add_left_cancel this
      have hμ : t.2.1.1 = t'.2.1.1 := by
        rw [← add_tsub_cancel_of_le ht, ← add_tsub_cancel_of_le ht', he', hν]
      obtain ⟨A, μ, ν⟩ := t
      obtain ⟨A', μ', ν'⟩ := t'
      simp only at hA hν hμ
      subst hA hν
      rw [Subtype.ext hμ]
    have h2 : ∑ t ∈ T, g (Φ t) = ∑ s ∈ T.image Φ, g s := (sum_image hinjT).symm
    have h3 : ∑ s ∈ T.image Φ, g s ≤ ∑ s ∈ monSet gr S' bB, g s := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => sq_nonneg _
      intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
      simp only [hTdef, mem_filter, mem_univ, true_and] at ht
      exact hgr t.1 t.2.2 t.2.1 ht
    have h4 : ∑ s ∈ monSet gr S' bB, g s = ‖y‖ ^ 2 := by
      rw [← Finset.sum_coe_sort (monSet gr S' bB) g, EuclideanSpace.real_norm_sq_eq]
      refine sum_congr rfl fun ρ _ => ?_
      rw [hg]
      simp only
      rw [ext_val]
    rw [h1, h2]
    exact h3.trans h4.le
  calc ∑ A, ‖kM gr S S' bA bB bU βa βb βu (nm A) y‖ ^ 2
      = ∑ A, ∑ μ : Mon gr S bU, (kM gr S S' bA bB bU βa βb βu (nm A) y μ) ^ 2 := by
        simp only [EuclideanSpace.real_norm_sq_eq]
    _ ≤ ∑ A, ∑ μ : Mon gr S bU, βb⁻¹ ^ 2 *
          ∑ ν : Mon gr S bA, (if ν.1 ≤ μ.1 then g (Φ (A, μ, ν)) else 0) :=
        sum_le_sum fun A _ => sum_le_sum fun μ _ => hrow A μ
    _ = βb⁻¹ ^ 2 * ∑ A, ∑ μ : Mon gr S bU,
          ∑ ν : Mon gr S bA, (if ν.1 ≤ μ.1 then g (Φ (A, μ, ν)) else 0) := by
        rw [mul_sum]
        simp only [mul_sum]
    _ ≤ βb⁻¹ ^ 2 * ‖y‖ ^ 2 := by gcongr

end CommunicationComplexity.SubpolyRank.Construct.Append.Translate
