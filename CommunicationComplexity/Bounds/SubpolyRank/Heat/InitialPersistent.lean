import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialFock
import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialConst
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The third bound of (3.9): `‖X(t)‖ ≥ ζ/4` on `[0, 1]`

Luo, §3.3, lines 439–444 of the source. By (ii) some `v` has `‖v‖ ≤ 1`, `⟨v, T_1⟩ = 1` and
`‖Φ_1 v‖ ≤ 3η`. The paper writes `|⟨v, Z_1(t)⟩| ≥ 1 - B ‖(I - e^{-tA_1}) v‖ ≥ 1/2` with
`(1 - e^{-x})² ≤ x`. We use instead the spectral-free route of the milestone-0 report (F30):

* `heat_inner_lower`: for a symmetric positive semidefinite `A`, `Ż = -A Z` and any `c > 0`,
  `⟨v, Z(t)⟩ ≥ ⟨v, Z(0)⟩ - c ⟨v, A v⟩/2 - ‖Z(0)‖²/(4c)` on `[0, 1]`: the function
  `⟨v, Z⟩ + c ⟨v, A v⟩ τ/2 - ‖Z‖²/(4c)` is monotone, its derivative being
  `-⟨v, A Z⟩ + c ⟨v, A v⟩/2 + ⟨Z, A Z⟩/(2c) ≥ 0`.
* `inner_heatOp_one`: `⟨v, A_1 v⟩ = λ_1 ‖Φ_1 v‖²` (the only nonempty `I ⊆ [1]` is `[1]`), from
  the slicing formula `phiOn_apply_eq` for `Φ_{|I|, I}`.
* With `c = L`: `⟨v, Z_1(t)⟩ ≥ 1 - 9 L λ_1 η²/2 - B²/(4L) ≥ 1/2`, so `‖Z_1(t)‖ ≥ 1/2`.
* `zeta_mul_le_fockSq`: the degree-one coefficients of `f(t)` are `ζ^{1/2} Z_1(t)`, so
  `‖f(t)‖² ≥ ζ ‖Z_1(t)‖² ≥ ζ/4`; then `‖X(t)‖² = ‖f²‖² ≥ ‖f‖⁴ ≥ ζ²/16` (`fockSq_sq_le`; the
  paper's `‖f‖_4² ≥ ‖f‖_2²`).

This uses only conditions (i) (for `‖T_1‖ ≤ B`) and (ii); the `Φ_u` need not be contractions.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Initial

open MvPolynomial Finset
open scoped InnerProductSpace

/-! ### The heat flow in an inner product space -/

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For symmetric positive semidefinite `A`, a solution of `Ż = -A Z` and `c > 0`, on `[0, 1]`:
`⟨v, Z(t)⟩ ≥ ⟨v, Z(0)⟩ - c ⟨v, A v⟩/2 - ‖Z(0)‖²/(4c)`. -/
theorem heat_inner_lower (A : H →L[ℝ] H) (hsymm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (Z : ℝ → H) (hZ : ∀ τ, HasDerivAt Z (-(A (Z τ))) τ)
    (v : H) {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ⟪v, Z 0⟫_ℝ - c * ⟪v, A v⟫_ℝ / 2 - ‖Z 0‖ ^ 2 / (4 * c) ≤ ⟪v, Z t⟫_ℝ := by
  set a := ⟪v, A v⟫_ℝ with ha
  set K : ℝ → ℝ := fun τ => ⟪v, Z τ⟫_ℝ + c * a * τ / 2 - ‖Z τ‖ ^ 2 / (4 * c) with hK
  have hKd : ∀ τ, HasDerivAt K
      ((⟪v, -(A (Z τ))⟫_ℝ + ⟪(0 : H), Z τ⟫_ℝ) + c * a / 2 -
        2 * ⟪Z τ, -(A (Z τ))⟫_ℝ / (4 * c)) τ := by
    intro τ
    have h1 := (hasDerivAt_const τ v).inner ℝ (hZ τ)
    have h2 := (hZ τ).norm_sq
    have h3 : HasDerivAt (fun t => c * a * t / 2) (c * a / 2) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (c * a)).div_const 2
    exact (h1.add h3).sub (h2.div_const (4 * c))
  have hmono : MonotoneOn K (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    · exact fun τ _ => (hKd τ).continuousAt.continuousWithinAt
    · exact fun τ _ => (hKd τ).hasDerivWithinAt
    · intro τ _
      have h0 := hpos (c • v - Z τ)
      have hs : ⟪Z τ, A v⟫_ℝ = ⟪v, A (Z τ)⟫_ℝ := by
        rw [← hsymm, real_inner_comm]
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hs] at h0
      simp only [inner_neg_right, inner_zero_left, add_zero]
      have : 0 ≤ (c ^ 2 * a - 2 * c * ⟪v, A (Z τ)⟫_ℝ + ⟪Z τ, A (Z τ)⟫_ℝ) / (2 * c) :=
        div_nonneg (by rw [ha]; nlinarith) (by positivity)
      convert this using 1
      field_simp
      ring
  have hK0t := hmono ⟨le_refl 0, zero_le_one⟩ ht ht.1
  simp only [hK, mul_zero, zero_div, add_zero] at hK0t
  have ha0 : 0 ≤ a := hpos v
  have hZt : 0 ≤ ‖Z t‖ ^ 2 / (4 * c) := by positivity
  have hcat : c * a * t / 2 ≤ c * a / 2 := by
    have : c * a * t ≤ c * a := by
      have := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hc.le ha0)
      linarith
    linarith
  linarith

end General

/-! ### The heat operator on `V^{⊗1}` -/

variable {n : ℕ}

theorem apply_eq_sum_ent {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (F : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) (x : EuclideanSpace ℝ α) (b : β) :
    F x b = ∑ a, ent F b a * x a := by
  conv_lhs => rw [← (EuclideanSpace.basisFun α ℝ).sum_repr x]
  simp [map_sum, ent, mul_comm]

/-- The word on `[s]` that is `w` (read through the increasing enumeration of `I`) on `I` and
`ρ` off `I`. -/
noncomputable def combine {s : ℕ} (I : Finset (Fin s)) (w : Fin I.card → Fin n)
    (ρ : {r // r ∉ I} → Fin n) : Fin s → Fin n :=
  fun r => if h : r ∈ I then w ((I.orderIsoOfFin rfl).symm ⟨r, h⟩) else ρ ⟨r, h⟩

/-- The slice of `x` with the slots off `I` fixed to `ρ`, as a tensor on the slots of `I`. -/
noncomputable def sliceOn {s : ℕ} (I : Finset (Fin s)) (x : VT n s)
    (ρ : {r // r ∉ I} → Fin n) : VT n I.card :=
  WithLp.toLp 2 fun w => x (combine I w ρ)

theorem orderIsoOfFin_symm_mk {s : ℕ} (I : Finset (Fin s)) (j : Fin I.card) (h) :
    (I.orderIsoOfFin rfl).symm ⟨(I.orderIsoOfFin rfl j : Fin s), h⟩ = j := by
  rw [Subtype.coe_eta, OrderIso.symm_apply_apply]

/-- Words on `[s]` as pairs (word on `I`, word off `I`). -/
noncomputable def splitEquiv {s : ℕ} (I : Finset (Fin s)) :
    (Fin s → Fin n) ≃ (Fin I.card → Fin n) × ({r // r ∉ I} → Fin n) where
  toFun κ := (fun j => κ (I.orderIsoOfFin rfl j), fun r => κ r.1)
  invFun p := combine I p.1 p.2
  left_inv κ := by
    funext r
    by_cases h : r ∈ I
    · simp only [combine, dite_eq_left h]
      rw [OrderIso.apply_symm_apply]
    · simp only [combine, dite_eq_right h]
  right_inv p := by
    ext j
    · simp only [combine, dite_eq_left (I.orderIsoOfFin rfl j).2, orderIsoOfFin_symm_mk]
    · simp only [combine, dite_eq_right j.2]

section Phi

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- **Slicing `Φ_{|I|,I}`**: `(Φ_{|I|,I} x)(q, ρ) = (Φ_{|I|} x_ρ)(q)`, where `x_ρ` is the slice
of `x` with the slots off `I` fixed to `ρ`. -/
theorem phiOn_apply_eq (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (I : Finset (Fin s))
    (x : VT n s) (q : (μ I.card × (Fin I.card → Option (Fin n))) × ({r // r ∉ I} → Fin n)) :
    phiOn Φ I x q = Φ I.card (sliceOn I x q.2) q.1 := by
  rw [apply_eq_sum_ent (Φ I.card)]
  change (∑ κ : Fin s → Fin n, (ent (Φ I.card) q.1 (fun j => κ (I.orderIsoOfFin rfl j)) *
      if (fun r : {r // r ∉ I} => κ r.1) = q.2 then 1 else 0) * x κ) = _
  rw [← (splitEquiv I).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single q.2]
  · refine Finset.sum_congr rfl fun w _ => ?_
    have h := (splitEquiv I).apply_symm_apply (w, q.2)
    simp only [splitEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.mk.injEq] at h
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, h.1, h.2, ite_true, mul_one, sliceOn,
      PiLp.toLp_apply]
  · intro ρ _ hρ
    refine Finset.sum_eq_zero fun w _ => ?_
    have h := (splitEquiv I).apply_symm_apply (w, ρ)
    simp only [splitEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.mk.injEq] at h
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, h.2, hρ, ite_false, mul_zero, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- `‖Φ_{|I|,I} x‖² = ∑_ρ ‖Φ_{|I|} x_ρ‖²`. -/
theorem norm_sq_phiOn (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (I : Finset (Fin s))
    (x : VT n s) :
    ‖phiOn Φ I x‖ ^ 2 = ∑ ρ : {r // r ∉ I} → Fin n, ‖Φ I.card (sliceOn I x ρ)‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [phiOn_apply_eq]

/-- Transport along `c = 1`. -/
theorem norm_Phi_cast (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {c : ℕ} (hc : c = 1)
    (y : VT n c) (v : VT n 1) (hy : ∀ w, y w = v (fun r => w (Fin.cast hc.symm r))) :
    ‖Φ c y‖ = ‖Φ 1 v‖ := by
  subst hc
  congr 2
  ext w
  rw [hy]
  rfl

theorem norm_phiOn_univ_one (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (v : VT n 1) :
    ‖phiOn Φ (univ : Finset (Fin 1)) v‖ = ‖Φ 1 v‖ := by
  have hU : Unique ({r // r ∉ (univ : Finset (Fin 1))} → Fin n) :=
    { default := fun r => absurd (mem_univ r.1) r.2
      uniq := fun f => funext fun r => absurd (mem_univ r.1) r.2 }
  have h := norm_sq_phiOn Φ (univ : Finset (Fin 1)) v
  rw [Fintype.sum_unique] at h
  have hc : (univ : Finset (Fin 1)).card = 1 := rfl
  rw [norm_Phi_cast Φ hc _ v] at h
  · exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  · intro w
    have hw : combine univ w default = fun r => w (Fin.cast hc.symm r) := by
      funext r
      simp only [combine, dite_eq_left (mem_univ r)]
      congr 1
      exact Fin.ext (by have := ((univ.orderIsoOfFin rfl).symm ⟨r, mem_univ r⟩).isLt
                        have := (Fin.cast hc.symm r).isLt
                        omega)
    simp only [sliceOn, PiLp.toLp_apply, hw]

theorem inner_heatOp (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (x y : VT n s) :
    ⟪heatOp E Φ s x, y⟫_ℝ =
      ∑ I ∈ (univ : Finset (Finset (Fin s))).filter (· ≠ ∅),
        lam E I.card * ⟪phiOn Φ I x, phiOn Φ I y⟫_ℝ := by
  simp [heatOp, sum_inner, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

theorem heatOp_symm (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (x y : VT n s) :
    ⟪heatOp E Φ s x, y⟫_ℝ = ⟪x, heatOp E Φ s y⟫_ℝ := by
  rw [inner_heatOp]
  conv_rhs => rw [real_inner_comm, inner_heatOp]
  exact sum_congr rfl fun I _ => by rw [real_inner_comm]

theorem heatOp_nonneg (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (x : VT n s) :
    0 ≤ ⟪x, heatOp E Φ s x⟫_ℝ := by
  rw [← heatOp_symm, inner_heatOp]
  refine sum_nonneg fun I _ => mul_nonneg ?_ real_inner_self_nonneg
  rw [lam_eq]; positivity

theorem filter_ne_empty_one : (univ : Finset (Finset (Fin 1))).filter (· ≠ ∅) = {univ} := by
  decide

/-- `⟨v, A_1 v⟩ = λ_1 ‖Φ_1 v‖²`. -/
theorem inner_heatOp_one (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (v : VT n 1) :
    ⟪v, heatOp E Φ 1 v⟫_ℝ = lam E 1 * ‖Φ 1 v‖ ^ 2 := by
  rw [← heatOp_symm, inner_heatOp, filter_ne_empty_one, sum_singleton, real_inner_self_eq_norm_sq,
    norm_phiOn_univ_one]
  rfl

theorem hasDerivAt_heatZ (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (s : ℕ) (t : ℝ) :
    HasDerivAt (heatZ E Φ T s) (-(heatOp E Φ s (heatZ E Φ T s t))) t := by
  have he := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-(heatOp E Φ s)) t).clm_apply
    (hasDerivAt_const t (T s))
  have hfun : heatZ E Φ T s = fun τ => (NormedSpace.exp (τ • -(heatOp E Φ s))) (T s) := by
    funext τ; simp only [heatZ, smul_neg]
  rw [hfun]
  convert he using 1
  simp only [smul_neg, map_zero, add_zero]
  rfl

end Phi

/-! ### The degree-one part of `f` -/

theorem gw_eq_monomial {s : ℕ} (ι : Fin s → Fin n) :
    gw ι = monomial (∑ r, Finsupp.single (ι r) 1) 1 := by
  rw [monomial_sum_one]; rfl

theorem coeff_ev {s : ℕ} (Y : VT n s) (α : Fin n →₀ ℕ) :
    (ev Y).coeff α = ∑ ι, Y ι * if ∑ r, Finsupp.single (ι r) 1 = α then 1 else 0 := by
  simp only [ev, coeff_sum, coeff_smul, gw_eq_monomial, coeff_monomial, smul_eq_mul]

theorem coeff_ev_single_of_ne {s : ℕ} (hs : s ≠ 1) (Y : VT n s) (i : Fin n) :
    (ev Y).coeff (Finsupp.single i 1) = 0 := by
  rw [coeff_ev]
  refine sum_eq_zero fun ι _ => ?_
  have hne : ∑ r, Finsupp.single (ι r) 1 ≠ Finsupp.single i 1 := by
    intro h
    have := congrArg Finsupp.degree h
    rw [map_sum, Finsupp.degree_single] at this
    simp only [Finsupp.degree_single, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at this
    exact hs this
  simp [hne]

theorem coeff_ev_one (Y : VT n 1) (i : Fin n) :
    (ev Y).coeff (Finsupp.single i 1) = Y (fun _ => i) := by
  rw [coeff_ev, Fintype.sum_eq_single (fun _ => i)]
  · simp
  · intro ι hι
    have hne : ¬ Finsupp.single (ι 0) 1 = Finsupp.single i 1 := by
      intro h
      rw [Finsupp.single_left_inj one_ne_zero] at h
      exact hι (funext fun r => by rw [Fin.fin_one_eq_zero r, h])
    simp [hne]

theorem mfact_single (i : Fin n) : mfact (Finsupp.single i 1) = 1 := by
  apply Finset.prod_eq_one
  intro j _
  rw [Finsupp.single_apply]
  split_ifs <;> rfl

/-- `∑_i p_{e_i}² ≤ ‖p‖²`. -/
theorem sum_sq_coeff_single_le (p : Pol n) :
    ∑ i, p.coeff (Finsupp.single i 1) ^ 2 ≤ fockSq p := by
  classical
  let e : Fin n ↪ (Fin n →₀ ℕ) := ⟨fun i => Finsupp.single i 1,
    Finsupp.single_left_injective one_ne_zero⟩
  have h1 : ∑ i, p.coeff (Finsupp.single i 1) ^ 2 =
      ∑ α ∈ univ.map e, (mfact α : ℝ) * p.coeff α * p.coeff α := by
    rw [sum_map]
    refine sum_congr rfl fun i _ => ?_
    simp only [e, Function.Embedding.coeFn_mk, mfact_single, Nat.cast_one, one_mul, sq]
  rw [h1, fockSq, fock_eq_left (s := p.support ∪ univ.map e) subset_union_left]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right fun α _ _ => by
    rw [mul_assoc]; exact mul_nonneg (mfact_pos α).le (mul_self_nonneg _)

section Flow

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- `‖f(t)‖² ≥ ζ ‖Z_1(t)‖²`: the degree-one coefficients of `f(t)` are `ζ^{1/2} Z_1(t)`. -/
theorem zeta_mul_le_fockSq {E : ℕ} (hE : 1 ≤ E) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) :
    zeta E * ‖heatZ E Φ T 1 t‖ ^ 2 ≤ fockSq (fFock E Φ T t) := by
  refine le_trans (le_of_eq ?_) (sum_sq_coeff_single_le _)
  have hc : ∀ i, (fFock E Φ T t).coeff (Finsupp.single i 1) =
      (dD E : ℝ) ^ 20 * heatZ E Φ T 1 t (fun _ => i) := by
    intro i
    rw [fFock, coeff_sum, sum_eq_single 1]
    · rw [coeff_smul, coeff_ev_one]; simp
    · intro s _ hs
      rw [coeff_smul, coeff_ev_single_of_ne hs, smul_zero]
    · intro h
      exact absurd (mem_Icc.mpr ⟨le_refl 1, by rw [dD_eq]; omega⟩) h
  simp only [hc, mul_pow, ← Finset.mul_sum]
  rw [zeta, ← pow_mul, EuclideanSpace.real_norm_sq_eq]
  congr 1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun ι => ?_
  have hι : (fun _ : Fin 1 => (Equiv.funUnique (Fin 1) (Fin n)) ι) = ι :=
    funext fun r => by rw [Fin.fin_one_eq_zero r]; rfl
  rw [hι]

end Flow

/-! ### The constants -/

/-- `9 L λ_1 η²/2 + B²/(4L) ≤ 1/2`. -/
theorem persist_const {E : ℕ} (hE : 1 ≤ E) :
    lL E * (lam E 1 * (3 * eta E) ^ 2) / 2 + bB E ^ 2 / (4 * lL E) ≤ 1 / 2 := by
  set D := dD E with hDdef
  set x : ℝ := (D : ℝ) with hx
  have hx20 : 20 ≤ x := twenty_le_dD hE
  have hx1 : 1 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  set N := 10 ^ 6 * D with hN
  have hL : lL E = x ^ N := lL_eq E
  have heta : eta E = (x ^ (4 * N))⁻¹ := by
    rw [eta, hL, ← pow_mul, mul_comm]
  have hlam : lam E 1 = x ^ (4 * N + 40 * (2 * D - 1)) := by
    rw [lam_eq]; congr 1; rw [hN]; ring
  have hB : bB E = 4 * x ^ (10 ^ 6 * E) := bB_eq E
  have h1 : lL E * (lam E 1 * (3 * eta E) ^ 2) / 2 ≤ 1 / 4 := by
    rw [hL, hlam, heta, mul_pow, inv_pow, ← pow_mul]
    have e : x ^ N * (x ^ (4 * N + 40 * (2 * D - 1)) * (3 ^ 2 * (x ^ (4 * N * 2))⁻¹)) / 2 =
        9 / 2 * (x ^ (5 * N + 40 * (2 * D - 1)) / x ^ (8 * N)) := by
      rw [show 5 * N + 40 * (2 * D - 1) = N + (4 * N + 40 * (2 * D - 1)) by ring, pow_add,
        show 8 * N = 4 * N * 2 by ring]
      field_simp
      ring
    rw [e]
    have hle : 18 * x ^ (5 * N + 40 * (2 * D - 1)) ≤ x ^ (8 * N) := by
      have h18 : 18 * x ^ (5 * N + 40 * (2 * D - 1)) ≤ x ^ (5 * N + 40 * (2 * D - 1) + 1) := by
        rw [pow_succ x]
        have h0 : 0 ≤ x ^ (5 * N + 40 * (2 * D - 1)) := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : (18 : ℝ) ≤ x) h0
        linarith
      exact h18.trans (pow_le_pow_of_le hx1 (by rw [hN, hDdef, dD_eq]; omega))
    have hpos : 0 < x ^ (8 * N) := by positivity
    have : x ^ (5 * N + 40 * (2 * D - 1)) / x ^ (8 * N) ≤ 1 / 18 := by
      rw [div_le_iff₀ hpos]; linarith
    linarith
  have h2 : bB E ^ 2 / (4 * lL E) ≤ 1 / 4 := by
    rw [hB, hL]
    have hpos : 0 < 4 * x ^ N := by positivity
    rw [div_le_iff₀ hpos]
    have hle : 16 * x ^ (2 * (10 ^ 6 * E)) ≤ x ^ N := by
      have h16 : 16 * x ^ (2 * (10 ^ 6 * E)) ≤ x ^ (2 * (10 ^ 6 * E) + 1) := by
        rw [pow_succ x]
        have h0 : 0 ≤ x ^ (2 * (10 ^ 6 * E)) := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : (16 : ℝ) ≤ x) h0
        linarith
      exact h16.trans (pow_le_pow_of_le hx1 (by rw [hN, hDdef, dD_eq]; omega))
    have : (4 * x ^ (10 ^ 6 * E)) ^ 2 = 16 * x ^ (2 * (10 ^ 6 * E)) := by
      rw [mul_pow, ← pow_mul, mul_comm (10 ^ 6 * E) 2]; norm_num
    calc (4 * x ^ (10 ^ 6 * E)) ^ 2 = 16 * x ^ (2 * (10 ^ 6 * E)) := this
      _ ≤ x ^ N := hle
      _ = 1 / 4 * (4 * x ^ N) := by ring
  linarith

/-! ### The bound -/

/-- **(3.9), third bound** (lines 439–444): under (i) and (ii), `‖X(t)‖ ≥ ζ/4` on `[0, 1]`. -/
theorem persistentStep_proof : PersistentStep := by
  intro E hE n μ _ Φ T hi hii t ht
  obtain ⟨v, hv1, hvT, hΦv⟩ := hii
  have hLpos : 0 < lL E := by have := one_le_lL hE; linarith
  -- `⟨v, Z_1(t)⟩ ≥ 1/2`
  have hZ1 : 1 / 2 ≤ ⟪v, heatZ E Φ T 1 t⟫_ℝ := by
    have h := heat_inner_lower (heatOp E Φ 1) (heatOp_symm E Φ) (heatOp_nonneg E Φ)
      (heatZ E Φ T 1) (hasDerivAt_heatZ E Φ T 1) v hLpos ht
    rw [heatZ_zero, hvT, inner_heatOp_one] at h
    have hT1 : ‖T 1‖ ≤ bB E := (hi 1 le_rfl (by rw [dD_eq]; omega)).1
    have ha : lam E 1 * ‖Φ 1 v‖ ^ 2 ≤ lam E 1 * (3 * eta E) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΦv 2) (lam_pos E 1 hE).le
    have hT2 : ‖T 1‖ ^ 2 / (4 * lL E) ≤ bB E ^ 2 / (4 * lL E) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hT1 2) (by positivity)
    have hLa : lL E * (lam E 1 * ‖Φ 1 v‖ ^ 2) / 2 ≤ lL E * (lam E 1 * (3 * eta E) ^ 2) / 2 := by
      have := mul_le_mul_of_nonneg_left ha hLpos.le
      linarith
    have := persist_const hE
    linarith
  -- `‖Z_1(t)‖ ≥ 1/2`
  have hZn : 1 / 2 ≤ ‖heatZ E Φ T 1 t‖ := by
    have h1 := real_inner_le_norm v (heatZ E Φ T 1 t)
    have h2 : ‖v‖ * ‖heatZ E Φ T 1 t‖ ≤ ‖heatZ E Φ T 1 t‖ := by
      have := mul_le_mul_of_nonneg_right hv1 (norm_nonneg (heatZ E Φ T 1 t))
      linarith
    linarith
  -- `‖f(t)‖² ≥ ζ/4`
  have hz0 : 0 ≤ zeta E := by unfold zeta; positivity
  have hf : zeta E / 4 ≤ fockSq (fFock E Φ T t) := by
    have h := zeta_mul_le_fockSq hE Φ T t
    have : 1 / 4 ≤ ‖heatZ E Φ T 1 t‖ ^ 2 := by nlinarith
    nlinarith
  -- `‖X(t)‖² = ‖f²‖² ≥ ‖f‖⁴ ≥ (ζ/4)²`
  have hx : (zeta E / 4) ^ 2 ≤ ‖xH E Φ T t‖ ^ 2 := by
    rw [xH, norm_embH_sq (totalDegree_xFock_le E Φ T t), xFock]
    exact (pow_le_pow_left₀ (by positivity) hf 2).trans (fockSq_sq_le _)
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hx

end CommunicationComplexity.SubpolyRank.Heat.Initial
