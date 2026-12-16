import CommunicationComplexity.Bounds.SubpolyRank.Construct.DampedBasic

/-!
# The damped algebra: the norm of the multiplication (§4.3)

Luo §4.3 (lines 587–593): "In ordinary symmetric coordinates multiplication of fixed homogeneous
degrees is symmetric projection. For output degree `l`, Cauchy–Schwarz bounds the squared operator
norm in the damped basis by
`∑_{i=0}^l (d_i d_{l-i}/d_l)² ≤ ∑_{i=0}^l ((1+i)^{-1} + (1+l-i)^{-1})² < 16`. Different total
degrees have orthogonal input spaces."

The proof here follows the same route, organized by output coordinate.

* `sum_sq_le_of_unique` (the Cauchy–Schwarz step): if every input coordinate `p` feeds at most
  one output coordinate and every output `k` has `∑_p c_{p,k}² ≤ C`, the map
  `x ↦ (∑_p x_p c_{p,k})_k` has squared norm at most `C ‖x‖²`. For `dc` each input pair `(a, b)`
  feeds only `ν_a + ν_b` (`dc_ne_zero`).
* `sum_prod_choose_fiber` (the "symmetric projection" step): the multivariate Vandermonde
  identity `∑_{μ ≤ ν, |μ| = i} ∏_t binom(ν_t, μ_t) = binom(|ν|, i)`, from the coefficients of
  `∏_t (X+1)^{ν_t} = (X+1)^{|ν|}`. With `mulCoef(μ, ν-μ)² = ∏_t binom(ν_t, μ_t) / binom(|ν|, |μ|)`
  it gives `∑_{|μ| = i} mulCoef(μ, ν-μ)² = 1` for each `i ≤ |ν|`.
* `sum_drat_sq_le`: `∑_{i=0}^l (d_i d_{l-i}/d_l)² ≤ 8`, from
  `d_i d_{l-i}/d_l = (1+l)/((1+i)(1+l-i)) ≤ (1+i)^{-1} + (1+l-i)^{-1}` and `∑_{j ≥ 1} j^{-2} ≤ 2`.
* `sum_dc_sq_le`: for every output `k`, `∑_{a,b} dc(a, b, k)² ≤ 8` (the unit terms `i = 0` and
  `i = l` are included in the sum).
* `dc_sum_sq_le`: `‖μ(x)‖² ≤ 8 ‖x‖²`; `dc_norm_mul_le`: the field `norm_mul_le` of
  `Heat.HeatAlg`, `‖μ(x)‖ ≤ 4 ‖x‖`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Damped

open Heat

/-! ### Cauchy–Schwarz for a map whose inputs each feed one output -/

/-- If each input `p` feeds at most one output `k` (`c p k ≠ 0` for at most one `k`) and each
output has `∑_p c_{p,k}² ≤ C`, then `∑_k (∑_p x_p c_{p,k})² ≤ C ∑_p x_p²`. -/
theorem sum_sq_le_of_unique {P K : Type*} [Fintype P] [Fintype K] (c : P → K → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (huniq : ∀ p k k', c p k ≠ 0 → c p k' ≠ 0 → k = k')
    (hcol : ∀ k, ∑ p, c p k ^ 2 ≤ C) (x : P → ℝ) :
    ∑ k, (∑ p, x p * c p k) ^ 2 ≤ C * ∑ p, x p ^ 2 := by
  classical
  have h1 : ∀ k, (∑ p, x p * c p k) ^ 2 ≤ C * ∑ p, (if c p k ≠ 0 then x p ^ 2 else 0) := by
    intro k
    have e : ∑ p, x p * c p k = ∑ p, (if c p k ≠ 0 then x p else 0) * c p k := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : c p k ≠ 0
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, not_not.1 h, mul_zero, mul_zero]
    have e2 : ∑ p, (if c p k ≠ 0 then x p else 0) ^ 2 =
        ∑ p, (if c p k ≠ 0 then x p ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : c p k ≠ 0
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
        ring
    rw [e]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [mul_comm, e2]
    exact mul_le_mul_of_nonneg_right (hcol k)
      (Finset.sum_nonneg fun p _ => by split_ifs <;> positivity)
  calc ∑ k, (∑ p, x p * c p k) ^ 2
      ≤ ∑ k, C * ∑ p, (if c p k ≠ 0 then x p ^ 2 else 0) :=
        Finset.sum_le_sum fun k _ => h1 k
    _ = C * ∑ p, ∑ k, (if c p k ≠ 0 then x p ^ 2 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ C * ∑ p, x p ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) hC
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter fun k => c p k ≠ 0).card ≤ 1 :=
          Finset.card_le_one.2 fun k hk k' hk' =>
            huniq p k k' (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 hk').2
        have hc : ((Finset.univ.filter fun k => c p k ≠ 0).card : ℝ) ≤ 1 := by
          exact_mod_cast hcard
        nlinarith [sq_nonneg (x p)]

/-! ### The multivariate Vandermonde identity -/

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-- The monomials below `ν`. -/
def below (ν : τ → ℕ) : Finset (τ → ℕ) := Fintype.piFinset fun t => Finset.range (ν t + 1)

theorem mem_below {ν μ : τ → ℕ} : μ ∈ below ν ↔ μ ≤ ν := by
  simp only [below, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff, Pi.le_def]

/-- **Vandermonde**: `∑_{μ ≤ ν, |μ| = i} ∏_t binom(ν_t, μ_t) = binom(|ν|, i)`. -/
theorem sum_prod_choose_fiber (ν : τ → ℕ) (i : ℕ) :
    ∑ μ ∈ (below ν).filter (fun μ => mdeg μ = i), ∏ t, ((ν t).choose (μ t) : ℝ) =
      ((mdeg ν).choose i : ℝ) := by
  classical
  have hpoly : ((Polynomial.X + 1 : Polynomial ℝ) ^ mdeg ν) =
      ∑ μ ∈ below ν, Polynomial.C (∏ t, ((ν t).choose (μ t) : ℝ)) * Polynomial.X ^ mdeg μ := by
    unfold below
    rw [mdeg, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [add_pow, one_pow, mul_one]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_comm, mdeg, map_prod]
    simp
  have h := congrArg (fun p => Polynomial.coeff p i) hpoly
  simp only [Polynomial.coeff_X_add_one_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow] at h
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : mdeg μ = i
  · rw [ite_eq_left hμ, ite_eq_left hμ.symm]
  · rw [ite_eq_right hμ, ite_eq_right (Ne.symm hμ)]

/-- `∑_{μ ≤ ν} f(|μ|) ∏_t binom(ν_t, μ_t) = ∑_{i ≤ |ν|} f(i) binom(|ν|, i)`. -/
theorem sum_below_prod_choose (ν : τ → ℕ) (f : ℕ → ℝ) :
    ∑ μ ∈ below ν, f (mdeg μ) * ∏ t, ((ν t).choose (μ t) : ℝ) =
      ∑ i ∈ Finset.range (mdeg ν + 1), f i * (mdeg ν).choose i := by
  classical
  have hmaps : ∀ μ ∈ below ν, mdeg μ ∈ Finset.range (mdeg ν + 1) := by
    intro μ hμ
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.sum_le_sum fun t _ => mem_below.1 hμ t
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_prod_choose_fiber ν i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [(Finset.mem_filter.1 hμ).2]

/-! ### The damped ratios -/

/-- `d_i d_{l-i} / d_l`. -/
noncomputable def drat (l i : ℕ) : ℝ := damp i * damp (l - i) / damp l

theorem drat_eq {l i : ℕ} (hi : i ≤ l) :
    drat l i = (1 + l) / ((1 + i) * (1 + ((l - i : ℕ) : ℝ))) := by
  have h8 : (8 : ℝ) ^ i * 8 ^ (l - i) = 8 ^ l := by rw [← pow_add, Nat.add_sub_cancel' hi]
  unfold drat damp
  rw [← h8]
  field_simp

theorem drat_le {l i : ℕ} (hi : i ≤ l) :
    drat l i ≤ 1 / (1 + (i : ℝ)) + 1 / (1 + ((l - i : ℕ) : ℝ)) := by
  rw [drat_eq hi]
  have hp1 : (0 : ℝ) < 1 + i := by positivity
  have hp2 : (0 : ℝ) < 1 + ((l - i : ℕ) : ℝ) := by positivity
  rw [div_add_div _ _ hp1.ne' hp2.ne']
  apply div_le_div_of_nonneg_right _ (mul_pos hp1 hp2).le
  have hcast : ((l - i : ℕ) : ℝ) = l - i := Nat.cast_sub hi
  rw [hcast]
  linarith

theorem sum_inv_sq_le (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), 1 / (1 + (i : ℝ)) ^ 2 + 1 / (1 + (m : ℝ)) ≤ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have key : 1 / (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 + 1 / (1 + ((m + 1 : ℕ) : ℝ)) ≤
        1 / (1 + (m : ℝ)) := by
      push_cast
      have hp1 : (0 : ℝ) < (1 + ((m : ℝ) + 1)) ^ 2 := by positivity
      have hp2 : (0 : ℝ) < 1 + ((m : ℝ) + 1) := by positivity
      have hp3 : (0 : ℝ) < 1 + (m : ℝ) := by positivity
      rw [div_add_div _ _ hp1.ne' hp2.ne', div_le_div_iff₀ (mul_pos hp1 hp2) hp3]
      nlinarith [sq_nonneg (m : ℝ)]
    linarith

/-- `∑_{i=0}^l (d_i d_{l-i}/d_l)² ≤ 8`. -/
theorem sum_drat_sq_le (l : ℕ) : ∑ i ∈ Finset.range (l + 1), drat l i ^ 2 ≤ 8 := by
  have hpt : ∀ i ∈ Finset.range (l + 1),
      drat l i ^ 2 ≤ 2 * (1 / (1 + (i : ℝ)) ^ 2) + 2 * (1 / (1 + ((l - i : ℕ) : ℝ)) ^ 2) := by
    intro i hi
    have hil : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := drat_le hil
    have h0 : 0 ≤ drat l i :=
      div_nonneg (mul_nonneg (damp_pos _).le (damp_pos _).le) (damp_pos _).le
    have ha : 0 ≤ 1 / (1 + (i : ℝ)) := by positivity
    have hb : 0 ≤ 1 / (1 + ((l - i : ℕ) : ℝ)) := by positivity
    have : drat l i ^ 2 ≤ (1 / (1 + (i : ℝ)) + 1 / (1 + ((l - i : ℕ) : ℝ))) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    rw [← one_div_pow, ← one_div_pow]
    nlinarith [sq_nonneg (1 / (1 + (i : ℝ)) - 1 / (1 + ((l - i : ℕ) : ℝ)))]
  have hrefl : ∑ i ∈ Finset.range (l + 1), 1 / (1 + ((l - i : ℕ) : ℝ)) ^ 2 =
      ∑ i ∈ Finset.range (l + 1), 1 / (1 + (i : ℝ)) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun i => 1 / (1 + (i : ℝ)) ^ 2) (l + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.add_sub_cancel]
  have hs := sum_inv_sq_le l
  have hpos : 0 ≤ 1 / (1 + (l : ℝ)) := by positivity
  calc ∑ i ∈ Finset.range (l + 1), drat l i ^ 2
      ≤ ∑ i ∈ Finset.range (l + 1),
          (2 * (1 / (1 + (i : ℝ)) ^ 2) + 2 * (1 / (1 + ((l - i : ℕ) : ℝ)) ^ 2)) :=
        Finset.sum_le_sum hpt
    _ = 2 * ∑ i ∈ Finset.range (l + 1), 1 / (1 + (i : ℝ)) ^ 2 +
          2 * ∑ i ∈ Finset.range (l + 1), 1 / (1 + ((l - i : ℕ) : ℝ)) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 8 := by rw [hrefl]; linarith

/-! ### One output coordinate -/

omit [DecidableEq τ] in
/-- `wt(μ, ν-μ)² = (d_i d_{l-i}/d_l)² · (i!(l-i)!/l!) · ∏_t binom(ν_t, μ_t)` for `μ ≤ ν`,
`i = |μ|`, `l = |ν|`. -/
theorem wt_sq_eq {μ ν : τ → ℕ} (hle : μ ≤ ν) :
    wt μ (ν - μ) ^ 2 = drat (mdeg ν) (mdeg μ) ^ 2 *
      ((mdeg μ).factorial * (mdeg ν - mdeg μ).factorial / (mdeg ν).factorial) *
        ∏ t, ((ν t).choose (μ t) : ℝ) := by
  have hadd : μ + (ν - μ) = ν := funext fun t => Nat.add_sub_cancel' (hle t)
  have hdeg : mdeg (ν - μ) = mdeg ν - mdeg μ := by
    have := mdeg_add μ (ν - μ)
    rw [hadd] at this
    omega
  have hprod : (∏ t, ((ν t).choose (μ t) : ℝ)) * mfact μ * mfact (ν - μ) = mfact ν := by
    unfold mfact
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [Pi.sub_apply]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hle t)
  have h1 := mfact_cast_ne_zero μ
  have h2 := mfact_cast_ne_zero (ν - μ)
  have h3 := fact_cast_ne_zero (mdeg ν)
  unfold wt drat mulCoef
  rw [hadd, hdeg, mul_pow, Real.sq_sqrt (by positivity), ← hprod]
  field_simp

/-- `∑_{μ ≤ ν} wt(μ, ν-μ)² = ∑_{i ≤ |ν|} (d_i d_{|ν|-i}/d_{|ν|})² ≤ 8`. -/
theorem sum_below_wt_sq_le (ν : τ → ℕ) : ∑ μ ∈ below ν, wt μ (ν - μ) ^ 2 ≤ 8 := by
  let F : ℕ → ℝ := fun i =>
    drat (mdeg ν) i ^ 2 * (i.factorial * (mdeg ν - i).factorial / (mdeg ν).factorial)
  have hF : ∀ i ∈ Finset.range (mdeg ν + 1), F i * (mdeg ν).choose i = drat (mdeg ν) i ^ 2 := by
    intro i hi
    have hil : i ≤ mdeg ν := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc : ((mdeg ν).choose i : ℝ) * i.factorial * (mdeg ν - i).factorial =
        (mdeg ν).factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hil
    have h3 := fact_cast_ne_zero (mdeg ν)
    have hch : ((mdeg ν).choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hil).ne'
    simp only [F]
    rw [← hc]
    field_simp
  calc ∑ μ ∈ below ν, wt μ (ν - μ) ^ 2
      = ∑ μ ∈ below ν, F (mdeg μ) * ∏ t, ((ν t).choose (μ t) : ℝ) :=
        Finset.sum_congr rfl fun μ hμ => wt_sq_eq (mem_below.1 hμ)
    _ = ∑ i ∈ Finset.range (mdeg ν + 1), F i * (mdeg ν).choose i := sum_below_prod_choose ν F
    _ = ∑ i ∈ Finset.range (mdeg ν + 1), drat (mdeg ν) i ^ 2 := Finset.sum_congr rfl hF
    _ ≤ 8 := sum_drat_sq_le (mdeg ν)

section Mon

variable (gr : τ → ℕ) (base : Finset τ) (g : ℕ)

theorem dc_ne_zero {a b k : Option (Fin (nB gr base g))} (h : dc gr base g a b k ≠ 0) :
    omon gr base g k = omon gr base g a + omon gr base g b := by
  rw [dc_eq] at h
  by_contra hk
  exact h (ite_eq_right hk)

/-- **One output coordinate**: `∑_{a,b} dc(a, b, k)² ≤ 8`. -/
theorem sum_dc_sq_le (k : Option (Fin (nB gr base g))) :
    ∑ p : Option (Fin (nB gr base g)) × Option (Fin (nB gr base g)),
      dc gr base g p.1 p.2 k ^ 2 ≤ 8 := by
  let om := omon gr base g
  let ν := om k
  have hinj := omon_injective gr base g
  -- for fixed `a`, at most one `b`, and it has `ν_b = ν - ν_a`
  have hrow : ∀ a, ∑ b, dc gr base g a b k ^ 2 ≤
      if om a ≤ ν then wt (om a) (ν - om a) ^ 2 else 0 := by
    intro a
    have e : ∀ b, dc gr base g a b k ^ 2 =
        if ν = om a + om b then wt (om a) (ν - om a) ^ 2 else 0 := by
      intro b
      rw [dc_eq]
      by_cases hb : ν = om a + om b
      · have hsub : ν - om a = om b := by
          rw [hb]
          funext t
          simp only [Pi.sub_apply, Pi.add_apply]
          omega
        rw [ite_eq_left hb, ite_eq_left hb, hsub]
      · rw [ite_eq_right hb, ite_eq_right hb]
        ring
    simp only [e]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun b => ν = om a + om b).card ≤ 1 := by
      refine Finset.card_le_one.2 fun b hb b' hb' => hinj ?_
      have h1 := (Finset.mem_filter.1 hb).2
      have h2 := (Finset.mem_filter.1 hb').2
      exact add_left_cancel (h1.symm.trans h2)
    by_cases ha : om a ≤ ν
    · rw [ite_eq_left ha]
      have hc : ((Finset.univ.filter fun b => ν = om a + om b).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      nlinarith [sq_nonneg (wt (om a) (ν - om a))]
    · rw [ite_eq_right ha]
      have hempty : (Finset.univ.filter fun b => ν = om a + om b) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun b _ hb => ha ?_
        rw [hb]
        exact fun t => Nat.le_add_right _ _
      simp [hempty]
  calc ∑ p : Option (Fin (nB gr base g)) × Option (Fin (nB gr base g)),
        dc gr base g p.1 p.2 k ^ 2
      = ∑ a, ∑ b, dc gr base g a b k ^ 2 := Fintype.sum_prod_type _
    _ ≤ ∑ a, (if om a ≤ ν then wt (om a) (ν - om a) ^ 2 else 0) :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = ∑ μ ∈ (Finset.univ.filter fun a => om a ≤ ν).image om, wt μ (ν - μ) ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_image fun a _ b _ h => hinj h]
    _ ≤ ∑ μ ∈ below ν, wt μ (ν - μ) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
        intro μ hμ
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hμ
        exact mem_below.2 (Finset.mem_filter.1 ha).2
    _ ≤ 8 := sum_below_wt_sq_le ν

/-- **The squared norm of the multiplication**: `‖μ(x)‖² ≤ 8 ‖x‖²` in coordinates. -/
theorem dc_sum_sq_le
    (x : EuclideanSpace ℝ (Option (Fin (nB gr base g)) × Option (Fin (nB gr base g)))) :
    ∑ k, (∑ p, x p * dc gr base g p.1 p.2 k) ^ 2 ≤ 8 * ∑ p, x p ^ 2 := by
  have h := sum_sq_le_of_unique (fun p k => dc gr base g p.1 p.2 k) (C := 8) (by norm_num)
    (fun p k k' hk hk' => by
      have e1 := dc_ne_zero gr base g (a := p.1) (b := p.2) (k := k) hk
      have e2 := dc_ne_zero gr base g (a := p.1) (b := p.2) (k := k') hk'
      exact omon_injective gr base g (e1.trans e2.symm))
    (fun k => sum_dc_sq_le gr base g k) (fun p => x p)
  exact h

/-- **The multiplication has norm at most four** (the field `norm_mul_le` of `Heat.HeatAlg`). -/
theorem dc_norm_mul_le
    (x : EuclideanSpace ℝ (Option (Fin (nB gr base g)) × Option (Fin (nB gr base g)))) :
    ‖(WithLp.toLp 2 (fun k => ∑ p, x p * dc gr base g p.1 p.2 k) :
        EuclideanSpace ℝ (Option (Fin (nB gr base g))))‖ ≤ 4 * ‖x‖ := by
  have hsq := dc_sum_sq_le gr base g x
  have hS : 0 ≤ ∑ p, x p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  calc Real.sqrt (∑ k, (∑ p, x p * dc gr base g p.1 p.2 k) ^ 2)
      ≤ Real.sqrt (16 * ∑ p, x p ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 4 * Real.sqrt (∑ p, x p ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

end Mon

end CommunicationComplexity.SubpolyRank.Construct.Damped
