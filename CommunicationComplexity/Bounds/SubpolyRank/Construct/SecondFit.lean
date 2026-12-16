import CommunicationComplexity.Bounds.SubpolyRank.Construct.SecondMaps

/-!
# Hypothesis (ii) on a good cycle: the pairing, the bound, the parameters

* `pairing_eq`: the sign identity `⟨ψ, W⟩ = 1` of (4.3) (Luo §4.2, line 549). The current minimal
  fit `wcur` is a combination of the evaluations at the stage-`j` points, where `W` takes the
  values `target/a` because `t_{j-1} = R t_j`; so `⟨wcur, W⟩ = ⟨wcur, wcur⟩/a = a`.
* `norm_split_le`: the estimate of §4.6 (lines 816–827) for the entrywise vector of
  `norm_tensIdL_anaM_le`: if the coefficient functions `f` (the current fit over `a`) and `f'`
  (the new fit over `a`) differ by at most `ε` in `ℓ²`, `‖f‖ ≤ 1`, and every monomial reached by
  `𝒜_1` that carries `f` but is not a coordinate of `V` has degree above `N`, then the vector has
  norm at most `ε/4 + 4^{-N}`.
* The parameter facts of §4.1 and §4.3 used by the proof (those that need it assume `E ≥ 1`):
  `G_j = D^{10} G_{j-1}`, `g₀ = 256·10⁶ E⁸ G_{j-1}` (so `g₀ / G_{j-1} = D⁸/100`, line 819),
  `b_1 + g₀ ≤ G`, `t_{j-1} = R t_j`, and `L⁴ ≤ 4^{D⁸/100}`, i.e. `4^{-D⁸/100} ≤ η` (line 819,
  milestone-0 report F37).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Second

open Heat Finset
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-! ### The sign identity `⟨ψ, W⟩ = 1` -/

theorem inner_evalV {gr : τ → ℕ} {S : Finset τ} {b : ℕ} (w : EuclideanSpace ℝ (Mon gr S b))
    (z : EuclideanSpace ℝ τ) :
    ⟪w, evalV gr S b z⟫_ℝ = ∑ μ ∈ monSet gr S b, ext0 w μ * pmon μ z := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_coe_sort (monSet gr S b)]
  refine sum_congr rfl fun m _ => ?_
  rw [ext0_of_mem]
  simp [evalV, mul_comm]

omit [Fintype τ] [DecidableEq τ] in
/-- The points of stage scale `t` are `R` times those of scale `R t`. -/
theorem stageZ_eq_smul {X : Type*} (h t R : ℝ) (hR : R ≠ 0) (ht : t ≠ 0)
    (p : X → EuclideanSpace ℝ τ) (x i : X) : stageZ h t p x i = R • stageZ h (R * t) p x i := by
  unfold stageZ
  rw [smul_smul]
  congr 1
  field_simp

/-- **The sign identity** `⟨ψ, W⟩ = 1` ((4.3), line 549), for `ψ = wcur/a` and
`W_ν = R^{E-|ν|} wprev_ν / a`, where `wprev` interpolates at scale `R t` and `wcur` is the minimal
fit at scale `t`. -/
theorem pairing_eq {X Yt : Type*} [Fintype X] (gr : τ → ℕ) (base old : Finset τ) (Gp G E : ℕ)
    (R h t γ : ℝ) (hR : 0 < R) (ht : t ≠ 0) (F : X → Yt → ℝ) (p : X → EuclideanSpace ℝ τ) (x : X)
    (y : Yt) (wprev : EuclideanSpace ℝ (Mon gr base Gp)) (wcur : EuclideanSpace ℝ (Mon gr old G))
    (hsub : monSet gr base Gp ⊆ monSet gr old G)
    (hprev : ∀ i, ⟪wprev, evalV gr base Gp (stageZ h (R * t) p x i)⟫_ℝ =
      stageTgt γ (R * t) E F x y i)
    (hcur : IsMinFit gr old G (stageZ h t p x) (stageTgt γ t E F x y) wcur)
    (ha : 0 < ‖wcur‖) :
    ∑ μ ∈ monSet gr base Gp, ext0 wcur μ / ‖wcur‖ *
      (if hμ : μ ∈ monSet gr base Gp then
        R ^ ((E : ℤ) - mdeg μ) * wprev ⟨μ, hμ⟩ / ‖wcur‖ else 0) = 1 := by
  obtain ⟨hint, hspan⟩ := hcur
  obtain ⟨c, hc⟩ := exists_eq_sum_evalV hspan
  set a := ‖wcur‖ with ha_def
  have hR0 : R ≠ 0 := hR.ne'
  -- the coefficients of `wcur` on the base monomials
  have hcoef : ∀ μ ∈ monSet gr base Gp,
      ext0 wcur μ = ∑ i, c i * pmon μ (stageZ h t p x i) := by
    intro μ hμ
    rw [hc]
    exact ext0_sum_evalV _ c (hsub hμ)
  -- `W` at the points of stage scale `t`
  have hW : ∀ i, ∑ μ ∈ monSet gr base Gp, pmon μ (stageZ h t p x i) *
      (R ^ ((E : ℤ) - mdeg μ) * ext0 wprev μ) = stageTgt γ t E F x y i := by
    intro i
    have e1 : ∀ μ ∈ monSet gr base Gp, pmon μ (stageZ h t p x i) *
        (R ^ ((E : ℤ) - mdeg μ) * ext0 wprev μ) =
        R ^ E * (ext0 wprev μ * pmon μ (stageZ h (R * t) p x i)) := by
      intro μ _
      rw [stageZ_eq_smul h t R hR0 ht, pmon_smul, zpow_sub₀ hR0, zpow_natCast, zpow_natCast]
      field_simp
    rw [sum_congr rfl e1, ← mul_sum, ← inner_evalV, hprev i]
    unfold stageTgt
    rw [mul_pow]
    field_simp
  -- `⟨wcur, wcur⟩ = ∑ c_i target_i`
  have hsq : ∑ i, c i * stageTgt γ t E F x y i = a ^ 2 := by
    rw [ha_def, ← real_inner_self_eq_norm_sq]
    conv_rhs => rw [hc]
    rw [inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, ← hc, hint i]
  have hdite : ∀ μ ∈ monSet gr base Gp,
      ext0 wcur μ / a * (if hμ : μ ∈ monSet gr base Gp then
        R ^ ((E : ℤ) - mdeg μ) * wprev ⟨μ, hμ⟩ / a else 0) =
      (∑ i, c i * (pmon μ (stageZ h t p x i) * (R ^ ((E : ℤ) - mdeg μ) * ext0 wprev μ))) /
        a ^ 2 := by
    intro μ hμ
    rw [dite_eq_left hμ, hcoef μ hμ, ← ext0_of_mem wprev ⟨μ, hμ⟩]
    simp only
    rw [div_mul_div_comm, ← pow_two, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [sum_congr rfl hdite, ← sum_div, sum_comm]
  simp_rw [← mul_sum, hW, hsq]
  exact div_self (by positivity)

/-! ### The bound on the entrywise vector -/

/-- **The bound of §4.6** (lines 816–827) on the entrywise difference vector. -/
theorem norm_split_le (gr : τ → ℕ) (base : Finset τ) (g : ℕ) (S : Finset τ) (b : ℕ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ 8⁻¹) {T : Finset (τ → ℕ)}
    (hmaps : ∀ q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))), phq gr base g q ∈ T)
    (hT : ∀ μ ∈ T, 1 ≤ mdeg μ) (f f' : (τ → ℕ) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ)
    (h1 : ∑ μ ∈ T, (f μ - f' μ) ^ 2 ≤ ε ^ 2) (h2 : ∑ μ ∈ T, f μ ^ 2 ≤ 1)
    (htail : ∀ q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))),
      phq gr base g q ∉ monSet gr base g → f (phq gr base g q) ≠ 0 → N < mdeg (phq gr base g q)) :
    ‖(WithLp.toLp 2 fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) =>
        cq gr base g β q *
          ((if phq gr base g q ∈ monSet gr base g then f (phq gr base g q) else 0) -
            f' (phq gr base g q)) :
        EuclideanSpace ℝ (Mon gr S b × (Fin 1 → Option (Fin (nB gr base g)))))‖ ≤
      ε / 4 + ((4 : ℝ) ^ N)⁻¹ := by
  set k₁ : (τ → ℕ) → ℝ := fun μ => f μ - f' μ with hk₁
  set k₂ : (τ → ℕ) → ℝ := fun μ =>
    if N < mdeg μ then (if μ ∈ monSet gr base g then 0 else -f μ) else 0 with hk₂
  have hsplit : (WithLp.toLp 2 fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) =>
        cq gr base g β q *
          ((if phq gr base g q ∈ monSet gr base g then f (phq gr base g q) else 0) -
            f' (phq gr base g q)) :
        EuclideanSpace ℝ (Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))))) =
      (WithLp.toLp 2 fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) =>
        cq gr base g β q * k₁ (phq gr base g q)) +
      (WithLp.toLp 2 fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) =>
        cq gr base g β q * k₂ (phq gr base g q)) := by
    ext q
    simp only [PiLp.add_apply, hk₁, hk₂]
    by_cases hm : phq gr base g q ∈ monSet gr base g
    · simp only [hm, ite_true, ite_self]
      ring
    · by_cases hf : f (phq gr base g q) = 0
      · simp only [hm, hf, neg_zero, ite_self]
        ring
      · simp only [hm, ite_false, htail q hm hf, ite_true]
        ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hn := norm_sq_cq_le gr base g S b hβ0 hβ hmaps k₁
    have h3 : ∑ μ ∈ T, ((16 : ℝ) ^ mdeg μ)⁻¹ * k₁ μ ^ 2 ≤ (ε / 4) ^ 2 := by
      calc ∑ μ ∈ T, ((16 : ℝ) ^ mdeg μ)⁻¹ * k₁ μ ^ 2
          ≤ ∑ μ ∈ T, (16 : ℝ)⁻¹ * k₁ μ ^ 2 := by
            refine sum_le_sum fun μ hμ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) (by have := hT μ hμ; omega))
        _ = (16 : ℝ)⁻¹ * ∑ μ ∈ T, (f μ - f' μ) ^ 2 := by rw [mul_sum]
        _ ≤ (16 : ℝ)⁻¹ * ε ^ 2 := by gcongr
        _ = (ε / 4) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (hn.trans h3)
  · have hn := norm_sq_cq_le gr base g S b hβ0 hβ hmaps k₂
    have h4 : ((4 : ℝ) ^ N) ^ 2 = 16 ^ N := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h3 : ∑ μ ∈ T, ((16 : ℝ) ^ mdeg μ)⁻¹ * k₂ μ ^ 2 ≤ (((4 : ℝ) ^ N)⁻¹) ^ 2 := by
      calc ∑ μ ∈ T, ((16 : ℝ) ^ mdeg μ)⁻¹ * k₂ μ ^ 2
          ≤ ∑ μ ∈ T, ((16 : ℝ) ^ N)⁻¹ * f μ ^ 2 := by
            refine sum_le_sum fun μ _ => ?_
            simp only [hk₂]
            split_ifs with hN hm
            · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
              positivity
            · rw [neg_sq]
              exact mul_le_mul_of_nonneg_right
                (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hN.le)) (sq_nonneg _)
            · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
              positivity
        _ = ((16 : ℝ) ^ N)⁻¹ * ∑ μ ∈ T, f μ ^ 2 := by rw [mul_sum]
        _ ≤ ((16 : ℝ) ^ N)⁻¹ * 1 := by gcongr
        _ = (((4 : ℝ) ^ N)⁻¹) ^ 2 := by rw [mul_one, inv_pow, h4]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (hn.trans h3)

/-! ### The parameters -/

theorem pG_succ (cs : ℝ) (r j : ℕ) : pG cs r (j + 1) = dD (pE cs r) ^ 10 * pG cs r j := by
  unfold pG
  ring

theorem rR_pos {E : ℕ} (hE : 1 ≤ E) : 0 < rR E := by
  unfold rR dD
  have : (0 : ℝ) < ((20 * E : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 20 * E)
  positivity

theorem pt_pos {cs : ℝ} {r : ℕ} (hE : 1 ≤ pE cs r) (j : ℕ) : 0 < pt cs r j := by
  unfold pt pT
  have := rR_pos hE
  positivity

theorem pt_succ (cs : ℝ) (r j : ℕ) (hE : 1 ≤ pE cs r) :
    pt cs r j = rR (pE cs r) * pt cs r (j + 1) := by
  unfold pt
  have := rR_pos hE
  rw [pow_succ]
  field_simp

/-- `N₀ = D⁸/100 = 256·10⁶ E⁸`. -/
def nZero (E : ℕ) : ℕ := 256000000 * E ^ 8

/-- `g₀ = ⌊D^{10} G_{j-1}/(100 D²)⌋ = (D⁸/100) G_{j-1}`. -/
theorem g0_eq (E Gp : ℕ) (hE : 1 ≤ E) : g0 E (dD E ^ 10 * Gp) = nZero E * Gp := by
  unfold g0 nZero
  rw [show dD E ^ 10 * Gp = (100 * dD E ^ 2) * (256000000 * E ^ 8 * Gp) by unfold dD; ring]
  refine Nat.mul_div_cancel_left _ ?_
  unfold dD
  positivity

theorem one_le_nZero {E : ℕ} (hE : 1 ≤ E) : 1 ≤ nZero E := by
  unfold nZero
  have : 1 ≤ E ^ 8 := Nat.one_le_pow _ _ hE
  omega

theorem g0_le {E : ℕ} (hE : 1 ≤ E) (G : ℕ) : 2 * g0 E G ≤ G := by
  unfold g0
  have hD : 0 < dD E := by unfold dD; omega
  have h2 : 2 ≤ 100 * dD E ^ 2 := by
    have : 1 ≤ dD E ^ 2 := Nat.one_le_pow _ _ hD
    omega
  calc 2 * (G / (100 * dD E ^ 2)) ≤ 100 * dD E ^ 2 * (G / (100 * dD E ^ 2)) :=
        Nat.mul_le_mul_right _ h2
    _ ≤ G := Nat.mul_div_le G _

/-- `b_1 + g₀ ≤ G` (`b_1 ≤ ⌊G/2⌋` and `g₀ ≤ G/2`; line 825: `b_1 + g₀ ≤ G`). -/
theorem pbu_add_g0_le {E : ℕ} (hE : 1 ≤ E) (G : ℕ) : pbu E G 1 + g0 E G ≤ G := by
  have h1 : pbu E G 1 ≤ G / 2 := Nat.sub_le _ _
  have h2 := g0_le hE G
  omega

theorem peu_one_le (E : ℕ) : peu E 1 ≤ pemax E := by
  unfold peu pemax
  omega

/-- `L⁴ ≤ 4^{N₀}`: `η = L^{-4} ≥ 4^{-D⁸/100}` (milestone-0 report F37). -/
theorem lL_pow_four_le {E : ℕ} (hE : 1 ≤ E) : lL E ^ 4 ≤ (4 : ℝ) ^ nZero E := by
  have hnat : dD E ^ (10 ^ 6 * dD E * 4) ≤ 4 ^ nZero E := by
    have hD : dD E = 20 * E := rfl
    have h1 : dD E ≤ 2 ^ (E + 5) := by
      have := Nat.lt_two_pow_self (n := E)
      rw [hD, pow_add]
      omega
    have h2 : E ^ 2 ≤ E ^ 8 := Nat.pow_le_pow_right hE (by norm_num)
    have h3 : E ≤ E ^ 8 := by
      calc E = E ^ 1 := (pow_one E).symm
        _ ≤ E ^ 8 := Nat.pow_le_pow_right hE (by norm_num)
    have hexp : (E + 5) * (10 ^ 6 * dD E * 4) ≤ 2 * nZero E := by
      rw [hD]
      unfold nZero
      ring_nf
      nlinarith [h2, h3]
    calc dD E ^ (10 ^ 6 * dD E * 4) ≤ (2 ^ (E + 5)) ^ (10 ^ 6 * dD E * 4) :=
          Nat.pow_le_pow_left h1 _
      _ = 2 ^ ((E + 5) * (10 ^ 6 * dD E * 4)) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 * nZero E) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 4 ^ nZero E := by rw [pow_mul]; norm_num
  have hcast : lL E ^ 4 = ((dD E ^ (10 ^ 6 * dD E * 4) : ℕ) : ℝ) := by
    unfold lL rR
    push_cast
    rw [← pow_mul, ← pow_mul]
    ring_nf
  rw [hcast]
  exact_mod_cast hnat

theorem inv_four_pow_le_eta {E : ℕ} (hE : 1 ≤ E) : ((4 : ℝ) ^ nZero E)⁻¹ ≤ eta E := by
  unfold eta
  have : 0 < lL E ^ 4 := by
    unfold lL
    have := rR_pos hE
    positivity
  exact inv_anti₀ this (lL_pow_four_le hE)

omit [Fintype τ] [DecidableEq τ] in
/-- The local sets increase along the rounds. -/
theorem loc_subset {E : ℕ} {loc : ℕ → Finset τ} (h : ∀ e, e < pemax E → loc e ⊆ loc (e + 1)) :
    ∀ k e, e + k ≤ pemax E → loc e ⊆ loc (e + k)
  | 0, _, _ => subset_rfl
  | k + 1, e, he => (loc_subset h k e (by omega)).trans (h (e + k) (by omega))

/-! ### Support facts for the monomials of `𝒜_1` -/

theorem omon_zero_of_not_mem (gr : τ → ℕ) (base : Finset τ) (g : ℕ)
    (o : Option (Fin (nB gr base g))) {i : τ} (hi : i ∉ base) : omon gr base g o i = 0 := by
  cases o with
  | none => rfl
  | some k => exact (mem_monSet_iff.mp (bmon_mem gr base g k)).1 i hi

theorem mgrade_omon_le (gr : τ → ℕ) (base : Finset τ) (g : ℕ) (o : Option (Fin (nB gr base g))) :
    mgrade gr (omon gr base g o) ≤ g := by
  cases o with
  | none => simp [omon, mgrade]
  | some k => exact (mem_monSet_iff.mp (bmon_mem gr base g k)).2.2.2

end CommunicationComplexity.SubpolyRank.Construct.Second
