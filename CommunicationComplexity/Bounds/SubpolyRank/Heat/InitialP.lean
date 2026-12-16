import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialCoverId
import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialCoverNorm
import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialConst

/-!
# The initial value `P(0)` (second bound of (3.9))

Luo, §3.3, lines 422–437 of the source. Given the cover identity (`CoverIdentity`), condition
(iii) of Proposition 3.1 splits the order `s` coefficient of `P(0)` as
`C_s(T)|_{|I|,|J| ≤ D} = Φ_s^*(m_s ⊗ 1^{⊗s}) - 2θ T_s - (omitted covers)`.

* `P₁` collects `-2θ T_s` and the omitted covers (`|I| > D` or `|J| > D`). By (i) the omitted
  covers have norm at most `16^s B² R^{-9D/10}` (`norm_coverSumGt_le`, from
  `‖C_{I,J}(x, y)‖ ≤ 4^s ‖x‖ ‖y‖` and at most `4^s` covers), and `2θ T_s` has norm at most
  `2 L^{-10} B`.
* The rest is `𝓑^* M` exactly: `M` puts `(ζ^{s/2}/s!)/c_s · (m_s ⊗ 1^{⊗s})` on the
  degree-zero monomial of the component `s` of `G`, and `𝓑_s^*` of such a vector is
  `c_s ⟨Φ_s^*(m_s ⊗ 1^{⊗s}), g^{⊗s}⟩` (`adjoint_bH_pushLp`), because `∂_ι p` at the zero
  monomial is the Fock pairing `⟨g^ι, p⟩` (`fock_gw`). Since `c_s = √(λ_s/s!) ≥ L²/D^{4D}`,
  `‖M‖ ≤ 2D · D^{44D} L^{-2} (B² + 2B)`.

The paper bounds `‖K^{1/2} P(0)‖` with `K = (I + A)^{-1}`; the pinned `InitialPStep` asks
instead for the decomposition `P(0) = P₁ + 𝓑^* M` with `‖P₁‖ + ‖M‖ ≤ L^{-0.7}`, which is what the
argument of lines 432–437 produces before `K^{1/2}` is applied.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Initial

open Finset
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### Pushing a vector forward along an injection -/

/-- The vector `x` moved along the map `e` (zero off the range). -/
noncomputable def pushLp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (e : α → β)
    (x : EuclideanSpace ℝ α) : EuclideanSpace ℝ β :=
  WithLp.toLp 2 fun b => ∑ a, if b = e a then x a else 0

theorem inner_pushLp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (e : α → β)
    (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β) :
    ⟪pushLp e x, y⟫_ℝ = ∑ a, x a * y (e a) := by
  simp only [PiLp.inner_apply, pushLp, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
  ring

theorem norm_pushLp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {e : α → β}
    (he : Function.Injective e) (x : EuclideanSpace ℝ α) : ‖pushLp e x‖ = ‖x‖ := by
  have h : ‖pushLp e x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_pushLp]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine sum_congr rfl fun a _ => ?_
    simp only [pushLp, WithLp.ofLp_toLp]
    rw [Finset.sum_eq_single a (fun b _ hb => by
      have : ¬ e a = e b := fun h => hb (he h).symm
      simp [this]) (fun h => absurd (mem_univ a) h)]
    simp
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem pushLp_injective_sigma (E : ℕ) {μ : ℕ → Type} (u' : Fin (2 * dD E))
    (z : Mono n (2 * dD E - (u' + 1))) :
    Function.Injective (fun q : CodIdx n μ (u' + 1) => (⟨u', q, z⟩ : GIdx E n μ)) := by
  intro q q' h
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq, and_true] at h
  exact h

/-! ### The adjoint of `𝓑` on degree-zero vectors -/

/-- `∂_ι p` at the zero monomial is the Fock pairing `⟨g^ι, p⟩`. -/
theorem fock_gw : ∀ {h : ℕ} (ι : Fin h → Fin n) (p : Pol n), fock (gw ι) p = (dw ι p).coeff 0
  | 0, ι, p => by
    have : gw ι = 1 := by simp [gw]
    rw [this, fock_one_left, dw_zero]
  | h + 1, ι, p => by
    rw [← Fin.cons_self_tail ι, gw_cons, fock_X_mul, fock_gw, dw_cons, dw_pderiv]

theorem fock_monomial_right (p : Pol n) (β : Fin n →₀ ℕ) :
    fock p (MvPolynomial.monomial β 1) = (mfact β : ℝ) * p.coeff β := by
  classical
  rw [fock_eq_right (s := {β}) (MvPolynomial.support_monomial_subset), sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

/-- The adjoint identity of the normalized coordinates: `⟪[p], x⟫ = ⟨p, x̃⟩_Fock` for every
polynomial `p`. The coordinates keep only the monomials of degree at most `2D`, so they are an
isometry only on polynomials of degree at most `2D` (`Initial.norm_embH_sq`); for example, at
`E = 1` the monomial `X^41` maps to zero. -/
theorem inner_embH_left (E : ℕ) (p : Pol n) (x : EuclideanSpace ℝ (HIdx E n)) :
    ⟪embH E p, x⟫_ℝ = fock p (unembH E x) := by
  simp only [unembH, fock_sum_right, fock_smul_right, fock_monomial_right, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, embH]
  refine sum_congr rfl fun α _ => ?_
  have hpos := mfact_pos α.1
  have hs : √(mfact α.1 : ℝ) ^ 2 = mfact α.1 := Real.sq_sqrt hpos.le
  have hs0 : √(mfact α.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have key : ∀ y a c : ℝ, a ≠ 0 → y * (a * c) = y / a * (a ^ 2 * c) := by
    intro y a c ha; field_simp
  rw [key _ _ _ hs0, hs]

/-- `(F^* w)_ι = ∑_q F_{q ι} w_q`. -/
theorem adjoint_apply_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) (w : EuclideanSpace ℝ β) (a : α) :
    ContinuousLinearMap.adjoint F w a = ∑ q, ent F q a * w q := by
  have h := ContinuousLinearMap.adjoint_inner_right F (EuclideanSpace.single a 1) w
  rw [EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [h]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ent]
  exact sum_congr rfl fun q _ => by ring

/-- The degree-zero monomial in the component `u = u' + 1` of `G`. -/
def mono0 (E n : ℕ) (u' : Fin (2 * dD E)) : Mono n (2 * dD E - (u' + 1)) :=
  ⟨0, by simp⟩

open scoped Classical in
/-- **`𝓑^*` on a degree-zero vector**: `𝓑_u^*(w ⊗ 1) = c_u ⟨Φ_u^* w, g^{⊗u}⟩`. -/
theorem adjoint_bH_pushLp (E : ℕ) {μ : ℕ → Type} [∀ u, Fintype (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u' : Fin (2 * dD E))
    (w : Cod n (μ (u' + 1)) (u' + 1)) :
    ContinuousLinearMap.adjoint (bH E Φ)
        (pushLp (fun q : CodIdx n μ (u' + 1) => (⟨u', q, mono0 E n u'⟩ : GIdx E n μ)) w) =
      cB E (u' + 1) • embH E (ev (ContinuousLinearMap.adjoint (Φ (u' + 1)) w)) := by
  refine ext_inner_right ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_pushLp, real_inner_smul_left,
    inner_embH_left]
  have hb : ∀ q : CodIdx n μ (u' + 1), bH E Φ x ⟨u', q, mono0 E n u'⟩ =
      cB E (u' + 1) * ∑ ι : Fin (u' + 1) → Fin n,
        ent (Φ (u' + 1)) q ι * fock (gw ι) (unembH E x) := by
    intro q
    rw [bH_apply]
    simp only [embG, WithLp.ofLp_toLp, mono0, bOp, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_sum, smul_eq_mul, fock_gw]
    have : mfact (0 : Fin n →₀ ℕ) = 1 := by simp [mfact]
    rw [this]
    simp
  simp only [hb, ev, fock_sum_left, fock_smul_left, adjoint_apply_eq, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun ι _ => sum_congr rfl fun q _ => by ring

/-! ### Norms -/

theorem norm_oneT (n u : ℕ) : ‖oneT n u‖ = 1 := by
  have h : ‖oneT n u‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [oneT]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h

theorem norm_tensM {μ : Type} [Fintype μ] {u : ℕ} (m : EuclideanSpace ℝ μ) (w : VPT n u) :
    ‖tensM m w‖ = ‖m‖ * ‖w‖ := by
  have h : ‖tensM m w‖ ^ 2 = (‖m‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine sum_congr rfl fun p _ => ?_
    simp only [tensM, WithLp.ofLp_toLp]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

theorem norm_T_le_of_gt {E : ℕ} (hE : 1 ≤ E) {T : ∀ s, VT n s} (hi : CondI E T) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ 2 * dD E) (hD : dD E < k) :
    ‖T k‖ ≤ bB E * ((dD E : ℝ) ^ (900000 * dD E))⁻¹ := by
  rw [← rR_rpow_omit]
  have hB : 0 ≤ bB E := by rw [bB_eq]; positivity
  exact ((hi k hk1 hk).2 hD).trans (mul_le_mul_of_nonneg_left (rR_rpow_le hE hD.le) hB)

/-- **The omitted covers** (lines 430–431): by (i), `‖C_s(T)|_{|I| > D or |J| > D}‖ ≤
16^s B · B R^{-9D/10}`. -/
theorem norm_coverSumGt_le {E : ℕ} (hE : 1 ≤ E) (A : HeatAlg n) {T : ∀ s, VT n s}
    (hi : CondI E T) {s : ℕ} (hs : s ≤ 2 * dD E) :
    ‖coverSumGt E A T s‖ ≤
      16 ^ s * (bB E * (bB E * ((dD E : ℝ) ^ (900000 * dD E))⁻¹)) := by
  set K := bB E * (bB E * ((dD E : ℝ) ^ (900000 * dD E))⁻¹)
  have hB : 0 ≤ bB E := by rw [bB_eq]; positivity
  have hρ : ((dD E : ℝ) ^ (900000 * dD E))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_dD hE))
  have hterm : ∀ IJ ∈ (covers s).filter (fun IJ => ¬ (IJ.1.card ≤ dD E ∧ IJ.2.card ≤ dD E)),
      ‖coverT A IJ.1 IJ.2 (T IJ.1.card) (T IJ.2.card)‖ ≤ 4 ^ s * K := by
    intro IJ hIJ
    simp only [covers, mem_filter, mem_univ, true_and] at hIJ
    obtain ⟨⟨hI, hJ, -⟩, hgt⟩ := hIJ
    have hI1 : 1 ≤ IJ.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI)
    have hJ1 : 1 ≤ IJ.2.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ)
    have hI2 : IJ.1.card ≤ 2 * dD E :=
      (Finset.card_le_univ _).trans (by simp only [Fintype.card_fin]; exact hs)
    have hJ2 : IJ.2.card ≤ 2 * dD E :=
      (Finset.card_le_univ _).trans (by simp only [Fintype.card_fin]; exact hs)
    refine (norm_coverT_le A _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hTI := (hi _ hI1 hI2).1
    have hTJ := (hi _ hJ1 hJ2).1
    by_cases hIc : IJ.1.card ≤ dD E
    · have hJc : dD E < IJ.2.card := by
        by_contra h; exact hgt ⟨hIc, not_lt.mp h⟩
      exact mul_le_mul hTI (norm_T_le_of_gt hE hi hJ1 hJ2 hJc) (norm_nonneg _) hB
    · have hIc' : dD E < IJ.1.card := not_le.mp hIc
      calc ‖T IJ.1.card‖ * ‖T IJ.2.card‖ ≤
            (bB E * ((dD E : ℝ) ^ (900000 * dD E))⁻¹) * bB E :=
            mul_le_mul (norm_T_le_of_gt hE hi hI1 hI2 hIc') hTJ (norm_nonneg _)
              (by positivity)
        _ = K := by ring
  calc ‖coverSumGt E A T s‖ ≤ ∑ IJ ∈ (covers s).filter
          (fun IJ => ¬ (IJ.1.card ≤ dD E ∧ IJ.2.card ≤ dD E)),
          ‖coverT A IJ.1 IJ.2 (T IJ.1.card) (T IJ.2.card)‖ := norm_sum_le _ _
    _ ≤ ∑ _IJ ∈ (covers s).filter
          (fun IJ => ¬ (IJ.1.card ≤ dD E ∧ IJ.2.card ≤ dD E)), 4 ^ s * K := sum_le_sum hterm
    _ ≤ ∑ _IJ : Finset (Fin s) × Finset (Fin s), 4 ^ s * K :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = 16 ^ s * K := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          rw [← mul_assoc, ← mul_pow, ← mul_pow]; norm_num

/-! ### The constants in terms of `y = D^D` -/

theorem pow_dD_mul (E k : ℕ) : (dD E : ℝ) ^ (k * dD E) = ((dD E : ℝ) ^ dD E) ^ k := by
  rw [← pow_mul, mul_comm]

theorem lL_eq_y (E : ℕ) : lL E = ((dD E : ℝ) ^ dD E) ^ (10 ^ 6) := by
  rw [lL_eq, pow_dD_mul]

theorem bB_eq_y (E : ℕ) : bB E = 4 * ((dD E : ℝ) ^ dD E) ^ 50000 := by
  rw [bB_eq, ← pow_dD_mul, dD_eq]; ring_nf

theorem twenty_le_y {E : ℕ} (hE : 1 ≤ E) : (20 : ℝ) ≤ (dD E : ℝ) ^ dD E := by
  have hD := twenty_le_dD hE
  have h1 : 1 ≤ dD E := by rw [dD_eq]; omega
  calc (20 : ℝ) ≤ dD E := hD
    _ = (dD E : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h1

theorem two_dD_le_y {E : ℕ} (hE : 1 ≤ E) : (2 * dD E : ℝ) ≤ (dD E : ℝ) ^ dD E := by
  have hD := twenty_le_dD hE
  have h2 : 2 ≤ dD E := by rw [dD_eq]; omega
  calc (2 * dD E : ℝ) ≤ dD E * dD E := by nlinarith
    _ = (dD E : ℝ) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h2

theorem coef_le_y {E : ℕ} (hE : 1 ≤ E) {s : ℕ} (hs : s ≤ 2 * dD E) :
    (dD E : ℝ) ^ (20 * s) / s.factorial ≤ ((dD E : ℝ) ^ dD E) ^ 40 := by
  refine (coef_le hE hs).trans (le_of_eq ?_)
  rw [← pow_mul]; ring_nf

theorem sqrt_factorial_le_y {E : ℕ} (hE : 1 ≤ E) {s : ℕ} (hs : s ≤ 2 * dD E) :
    √(s.factorial : ℝ) ≤ ((dD E : ℝ) ^ dD E) ^ 4 := by
  refine (sqrt_factorial_le hE hs).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (one_le_dD hE) (by omega)

theorem sixteen_pow_le_y {E : ℕ} (hE : 1 ≤ E) {s : ℕ} (hs : s ≤ 2 * dD E) :
    (16 : ℝ) ^ s ≤ ((dD E : ℝ) ^ dD E) ^ 2 := by
  have hD := twenty_le_dD hE
  calc (16 : ℝ) ^ s ≤ (dD E : ℝ) ^ s := pow_le_pow_left₀ (by norm_num) (by linarith) s
    _ ≤ (dD E : ℝ) ^ (dD E * 2) := pow_le_pow_right₀ (by linarith) (by omega)
    _ = _ := pow_mul _ _ _

theorem cB_pos {E : ℕ} (hE : 1 ≤ E) (u : ℕ) : 0 < cB E u := by
  unfold cB
  exact Real.sqrt_pos.mpr (div_pos (lam_pos E u hE) (by exact_mod_cast Nat.factorial_pos u))

/-- `ζ^{u/2}/(u! c_u) ≤ D^{44 D} L^{-2}` for `u ≤ 2D`. -/
theorem coef_div_cB_le {E : ℕ} (hE : 1 ≤ E) {u : ℕ} (hu : u ≤ 2 * dD E) :
    (dD E : ℝ) ^ (20 * u) / u.factorial / cB E u ≤
      ((dD E : ℝ) ^ dD E) ^ 44 * ((((dD E : ℝ) ^ dD E) ^ 2000000)⁻¹) := by
  set y := (dD E : ℝ) ^ dD E with hy
  have hy1 : 1 ≤ y := by have := twenty_le_y hE; linarith
  have hcB := cB_pos hE u
  have hL : lL E ^ 2 = y ^ 2000000 := by rw [lL_eq_y, ← pow_mul, hy]; norm_num
  have hlam := lL_four_le_lam hE u
  have hfact : (u.factorial : ℝ) ≤ y ^ 8 := by
    have h := sqrt_factorial_le_y hE hu
    have h0 : (0 : ℝ) ≤ u.factorial := by positivity
    calc (u.factorial : ℝ) = √(u.factorial : ℝ) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ (y ^ 4) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      _ = y ^ 8 := by rw [← pow_mul]
  have hfpos : (0 : ℝ) < u.factorial := by exact_mod_cast Nat.factorial_pos u
  -- `c_u ≥ L² / y⁴`
  have hcB' : y ^ 2000000 / y ^ 4 ≤ cB E u := by
    unfold cB
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hfpos]
    calc (y ^ 2000000 / y ^ 4) ^ 2 * u.factorial ≤ (y ^ 2000000 / y ^ 4) ^ 2 * y ^ 8 := by
          gcongr
      _ = lL E ^ 4 := by
          rw [show lL E ^ 4 = (lL E ^ 2) ^ 2 by ring, hL]
          field_simp
      _ ≤ lam E u := hlam
  have hpos : 0 < y ^ 2000000 / y ^ 4 := by positivity
  calc (dD E : ℝ) ^ (20 * u) / u.factorial / cB E u ≤ y ^ 40 / cB E u :=
        div_le_div_of_nonneg_right (coef_le_y hE hu) hcB.le
    _ ≤ y ^ 40 / (y ^ 2000000 / y ^ 4) := div_le_div_of_nonneg_left (by positivity) hpos hcB'
    _ = y ^ 44 * (y ^ 2000000)⁻¹ := by
        field_simp

/-- `C y^a (y^b)⁻¹ ≤ (y^K)⁻¹` when `C ≤ y` and `a + 1 + K ≤ b`. -/
theorem small_of_exp {y : ℝ} (hy : 1 ≤ y) {C : ℝ} (hC : C ≤ y) {a b K : ℕ}
    (h : a + 1 + K ≤ b) : C * y ^ a * (y ^ b)⁻¹ ≤ (y ^ K)⁻¹ := by
  have hy0 : 0 < y := by linarith
  calc C * y ^ a * (y ^ b)⁻¹ ≤ y ^ (a + 1) * (y ^ (a + 1 + K))⁻¹ := by
        gcongr
        rw [pow_succ]; nlinarith [pow_pos hy0 a]
    _ = (y ^ K)⁻¹ := by
        rw [pow_add y (a + 1) K, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- `∑_{u' < N} F(u' + 1) = ∑_{s = 1}^{N} F(s)`. -/
theorem sum_fin_succ_eq_Icc {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → M) :
    ∑ u' : Fin N, F (u' + 1) = ∑ s ∈ Icc 1 N, F s := by
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1)) N, Finset.range_eq_Ico,
    Finset.sum_Ico_add' F 0 N 1]
  rfl

/-- The final arithmetic: `y (y⁴⁴(8y⁵⁰⁰⁰⁰ y^{-10⁷} + 16 y^{100002} y^{-900000}))
+ y (y⁴⁴ y^{-2·10⁶} · 24 y^{100000}) ≤ y^{-700000}` for `y ≥ 24`. -/
theorem final_arith {y : ℝ} (hy : 24 ≤ y) :
    y * (y ^ 44 * (8 * y ^ 50000 * (y ^ 10000000)⁻¹ + 16 * y ^ 100002 * (y ^ 900000)⁻¹)) +
      y * (y ^ 44 * (y ^ 2000000)⁻¹ * (24 * y ^ 100000)) ≤ (y ^ 700000)⁻¹ := by
  have hy1 : 1 ≤ y := by linarith
  have h1 : 8 * y ^ 50045 * (y ^ 10000000)⁻¹ ≤ (y ^ 700001)⁻¹ :=
    small_of_exp hy1 (by linarith) (by norm_num)
  have h2 : 16 * y ^ 100047 * (y ^ 900000)⁻¹ ≤ (y ^ 700001)⁻¹ :=
    small_of_exp hy1 (by linarith) (by norm_num)
  have h3 : 24 * y ^ 100045 * (y ^ 2000000)⁻¹ ≤ (y ^ 700001)⁻¹ :=
    small_of_exp hy1 (by linarith) (by norm_num)
  have e1 : y * (y ^ 44 * (8 * y ^ 50000 * (y ^ 10000000)⁻¹ +
      16 * y ^ 100002 * (y ^ 900000)⁻¹)) =
      8 * y ^ 50045 * (y ^ 10000000)⁻¹ + 16 * y ^ 100047 * (y ^ 900000)⁻¹ := by ring
  have e2 : y * (y ^ 44 * (y ^ 2000000)⁻¹ * (24 * y ^ 100000)) =
      24 * y ^ 100045 * (y ^ 2000000)⁻¹ := by ring
  have h4 : 3 * (y ^ 700001)⁻¹ ≤ (y ^ 700000)⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 3, mul_assoc]
    have hy0 : 0 < y ^ 700000 := by positivity
    have : 3 * y⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
    calc (y ^ 700000)⁻¹ * (3 * y⁻¹) ≤ (y ^ 700000)⁻¹ * 1 := by gcongr
      _ = _ := mul_one _
  rw [e1, e2]
  linarith

/-- **The second bound of (3.9), from the cover identity**: for symmetric `T_s` satisfying (i)
and (iii), `P(0) = P₁ + 𝓑^* M` with `‖P₁‖ + ‖M‖ ≤ L^{-0.7}`. -/
theorem initialPStep_of_coverIdentity (hC : CoverIdentity) : InitialPStep := by
  classical
  intro E hE n A μ _ Φ T hT hi hiii
  obtain ⟨θ, hθ, m, hm⟩ := hiii
  set y := (dD E : ℝ) ^ dD E with hy
  have hy20 : 20 ≤ y := twenty_le_y hE
  have hy1 : 1 ≤ y := by linarith
  have hB : bB E = 4 * y ^ 50000 := bB_eq_y E
  have hB0 : 0 ≤ bB E := by rw [hB]; positivity
  have hL10 : (lL E ^ 10)⁻¹ = (y ^ 10000000)⁻¹ := by rw [lL_eq_y, ← pow_mul, hy]; norm_num
  have hθ1 : |θ| ≤ 1 := hθ.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_lL hE)))
  have hρ : ((dD E : ℝ) ^ (900000 * dD E))⁻¹ = (y ^ 900000)⁻¹ := by rw [pow_dD_mul]
  set c : ℕ → ℝ := fun s => (dD E : ℝ) ^ (20 * s) / s.factorial with hc
  set w : ∀ u, Cod n (μ u) u := fun u => tensM (m u) (oneT n u) with hw
  let M : EuclideanSpace ℝ (GIdx E n μ) := ∑ u' : Fin (2 * dD E),
    (c (u' + 1) / cB E (u' + 1)) •
      pushLp (fun q : CodIdx n μ (u' + 1) => (⟨u', q, mono0 E n u'⟩ : GIdx E n μ)) (w (u' + 1))
  let P₁ : EuclideanSpace ℝ (HIdx E n) :=
    -embH E (∑ s ∈ Icc 1 (2 * dD E), c s • ev ((2 * θ) • T s + coverSumGt E A T s))
  refine ⟨P₁, M, ?_, ?_⟩
  · have hM : ContinuousLinearMap.adjoint (bH E Φ) M =
        embH E (∑ s ∈ Icc 1 (2 * dD E), c s • ev (ContinuousLinearMap.adjoint (Φ s) (w s))) := by
      simp only [M, map_sum, map_smul, adjoint_bH_pushLp, smul_smul, embH_sum, embH_smul]
      rw [← sum_fin_succ_eq_Icc (2 * dD E)
        (fun s => c s • embH E (ev (ContinuousLinearMap.adjoint (Φ s) (w s))))]
      refine sum_congr rfl fun u' _ => ?_
      rw [div_mul_cancel₀ _ (cB_pos hE _).ne']
    have hcov : ∀ s ∈ Icc 1 (2 * dD E), coverSumLe E A T s =
        ContinuousLinearMap.adjoint (Φ s) (w s) - ((2 * θ) • T s + coverSumGt E A T s) := by
      intro s hs
      rw [mem_Icc] at hs
      have h := (hm s hs.1 hs.2).2
      rw [coverSum_eq] at h
      rw [hw, ← h]
      abel
    rw [hM, pH, hC E n A μ Φ T hT, sum_congr rfl fun s hs => by rw [hcov s hs]]
    simp only [P₁, ev_sub, smul_sub, sum_sub_distrib, embH_sub]
    abel
  · -- `‖P₁‖`
    have hP : ‖P₁‖ ≤ y * (y ^ 44 * (8 * y ^ 50000 * (y ^ 10000000)⁻¹ +
        16 * y ^ 100002 * (y ^ 900000)⁻¹)) := by
      have hterm : ∀ s ∈ Icc 1 (2 * dD E),
          ‖embH E (c s • ev ((2 * θ) • T s + coverSumGt E A T s))‖ ≤
            y ^ 44 * (8 * y ^ 50000 * (y ^ 10000000)⁻¹ + 16 * y ^ 100002 * (y ^ 900000)⁻¹) := by
        intro s hs
        rw [mem_Icc] at hs
        have hc0 : 0 ≤ c s := coef_nonneg E s
        have hcs := coef_le_y hE hs.2
        have hsq := sqrt_factorial_le_y hE hs.2
        have h16 := sixteen_pow_le_y hE hs.2
        have hTs := (hi s hs.1 hs.2).1
        have hgt := norm_coverSumGt_le hE A hi hs.2
        rw [hρ, hB] at hgt
        rw [hB] at hTs
        have hv : ‖(2 * θ) • T s + coverSumGt E A T s‖ ≤
            8 * y ^ 50000 * (y ^ 10000000)⁻¹ + y ^ 2 * (4 * y ^ 50000 *
              (4 * y ^ 50000 * (y ^ 900000)⁻¹)) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ (hgt.trans ?_))
          · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
            have hθ' : |θ| ≤ (y ^ 10000000)⁻¹ := hθ.trans hL10.le
            calc 2 * |θ| * ‖T s‖ ≤ 2 * (y ^ 10000000)⁻¹ * (4 * y ^ 50000) := by gcongr
              _ = _ := by ring
          · gcongr
        rw [embH_smul, norm_smul, Real.norm_of_nonneg hc0]
        calc c s * ‖embH E (ev ((2 * θ) • T s + coverSumGt E A T s))‖ ≤
              c s * (√(s.factorial : ℝ) * ‖(2 * θ) • T s + coverSumGt E A T s‖) :=
              mul_le_mul_of_nonneg_left (norm_embH_ev_le E _) hc0
          _ ≤ y ^ 40 * (y ^ 4 * (8 * y ^ 50000 * (y ^ 10000000)⁻¹ + y ^ 2 * (4 * y ^ 50000 *
              (4 * y ^ 50000 * (y ^ 900000)⁻¹)))) := by gcongr
          _ = _ := by ring
      calc ‖P₁‖ = ‖∑ s ∈ Icc 1 (2 * dD E),
            embH E (c s • ev ((2 * θ) • T s + coverSumGt E A T s))‖ := by
            simp only [P₁, norm_neg, embH_sum]
        _ ≤ ∑ s ∈ Icc 1 (2 * dD E),
            ‖embH E (c s • ev ((2 * θ) • T s + coverSumGt E A T s))‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ Icc 1 (2 * dD E), y ^ 44 * (8 * y ^ 50000 * (y ^ 10000000)⁻¹ +
            16 * y ^ 100002 * (y ^ 900000)⁻¹) := sum_le_sum hterm
        _ ≤ _ := by
            rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
            gcongr
            have := two_dD_le_y hE
            simp only [add_tsub_cancel_right]
            push_cast
            linarith
    -- `‖M‖`
    have hMn : ‖M‖ ≤ y * (y ^ 44 * (y ^ 2000000)⁻¹ * (24 * y ^ 100000)) := by
      have hterm : ∀ u' : Fin (2 * dD E), ‖(c (u' + 1) / cB E (u' + 1)) •
          pushLp (fun q : CodIdx n μ (u' + 1) => (⟨u', q, mono0 E n u'⟩ : GIdx E n μ))
            (w (u' + 1))‖ ≤ y ^ 44 * (y ^ 2000000)⁻¹ * (24 * y ^ 100000) := by
        intro u'
        have hu1 : 1 ≤ (u' : ℕ) + 1 := by omega
        have hu2 : (u' : ℕ) + 1 ≤ 2 * dD E := by omega
        have hd0 : 0 ≤ c (u' + 1) / cB E (u' + 1) :=
          div_nonneg (coef_nonneg E _) (cB_pos hE _).le
        rw [norm_smul, Real.norm_of_nonneg hd0, norm_pushLp (pushLp_injective_sigma E u' _), hw]
        simp only
        rw [norm_tensM, norm_oneT, mul_one]
        have hmu := (hm _ hu1 hu2).1
        have hmu' : ‖m (u' + 1)‖ ≤ 24 * y ^ 100000 := by
          refine hmu.trans ?_
          rw [hB]
          have hy5 : y ^ 50000 ≤ y ^ 100000 := pow_le_pow_right₀ hy1 (by norm_num)
          calc (4 * y ^ 50000) ^ 2 + 2 * |θ| * (4 * y ^ 50000) ≤
                (4 * y ^ 50000) ^ 2 + 2 * 1 * (4 * y ^ 50000) := by gcongr
            _ = 16 * (y ^ 50000 * y ^ 50000) + 8 * y ^ 50000 := by ring
            _ = 16 * y ^ 100000 + 8 * y ^ 50000 := by rw [← pow_add]
            _ ≤ 24 * y ^ 100000 := by linarith
        exact mul_le_mul (coef_div_cB_le hE hu2) hmu' (norm_nonneg _) (by positivity)
      calc ‖M‖ ≤ ∑ u' : Fin (2 * dD E), ‖(c (u' + 1) / cB E (u' + 1)) •
            pushLp (fun q : CodIdx n μ (u' + 1) => (⟨u', q, mono0 E n u'⟩ : GIdx E n μ))
              (w (u' + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _u' : Fin (2 * dD E), y ^ 44 * (y ^ 2000000)⁻¹ * (24 * y ^ 100000) :=
            sum_le_sum fun u' _ => hterm u'
        _ ≤ _ := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            gcongr
            have := two_dD_le_y hE
            push_cast
            linarith
    rw [lL_rpow_p0, pow_dD_mul]
    have hy24 : 24 ≤ y := by
      have h2 := two_dD_le_y hE
      have hD := twenty_le_dD hE
      linarith
    exact (add_le_add hP hMn).trans (final_arith hy24)

end CommunicationComplexity.SubpolyRank.Heat.Initial
