import CommunicationComplexity.Bounds.SubpolyRank.Heat.ErrorSplit

/-!
# The error term `C` ((3.7))

Luo, §3.3, (3.7) (lines 345–373 of the source): on `[0, 1]`,
`‖C‖ ≤ o(1) ‖W‖ + L⁻⁴` and hence `‖W‖ ≤ ‖𝓑 X‖ + L⁻⁴`. This file proves the pinned
`ErrorStep` (`errorStep`), with `1/100` for `o(1)`; the proof gives `4 D^{-16}`.

The proof:

* **Masks.** By the Leibniz rule over masks (`dw_mul_self_sub`),
  `C_u = c_u Φ_u ∑_χ ∂_{χ} f ∂_{¬χ} f`, over the masks `χ : Fin u → Bool` with `0 < |χ| < u`
  (`cFock_eq`). Since `Φ_u` intertwines slot permutations, each placement has the norm of the
  placement with the first `|χ|` slots together (`pn_masked_eq`), and there are `binom(u, a)` masks
  with `|χ| = a` (`sum_nc`). So `‖C_u‖ ≤ c_u ∑_{0<a<u} binom(u,a) ‖Φ_u(∇^a f ⊗ ∇^{u-a} f)‖`
  (`pn_cFock_le`).
* **One split** (`split_bound`, `Heat/ErrorSplit.lean`): the factorization (3.3), the domination
  inequalities, condition (iv) and Lemma 3.2.
* **Constants.** `c_{a+b} binom(a+b, a) √((D)_b) ≤ 2 D^{-19} c_a` (`coef_le`; the paper's
  `λ_{a+b}/λ_a = ζ^{-b}`), and the retained terms are at most `D^{86D+2} L^{-8}` per split
  (`ret_le`). With at most `D³` splits, `‖C‖ ≤ 4 D^{-16} ‖W‖ + D^{86D+5} L^{-8}`
  (`norm_cH_le`).
* **Coordinates.** `‖cH‖² = ∑_u ‖C_u‖²` and `‖wH‖² = ∑_u ‖W_u‖²` (`norm_cH`, `norm_wH`), and
  `𝓑 X = 2 W + C` in the coordinates of `H` and `G` (`bx_eq`), which gives the second
  inequality. These coordinate facts follow the audit probe `Coordinates.lean.txt`
  (`audit-evidence/2026-12-16-fe9effc`).
-/

namespace CommunicationComplexity.SubpolyRank.Heat.ErrorEst

open MvPolynomial Finset

variable {n : ℕ}

/-! ### Coordinates -/

section Coords

/-- All exponents of degree at most `d`, as a finite set of exponents. -/
def monoEmb (n d : ℕ) : Mono n d ↪ (Fin n →₀ ℕ) :=
  ⟨Subtype.val, Subtype.val_injective⟩

theorem covered {d : ℕ} {p : Pol n} (h : p.totalDegree ≤ d) :
    p.support ⊆ univ.map (monoEmb n d) := by
  intro α hα
  exact mem_map.mpr ⟨⟨α, (le_totalDegree hα).trans h⟩, mem_univ _, rfl⟩

theorem norm_formula {d : ℕ} {p : Pol n} (h : p.totalDegree ≤ d) :
    ∑ α : Mono n d, (√(mfact α.val : ℝ) * p.coeff α.val) ^ 2 = fockSq p := by
  rw [fockSq, fock_eq_left (covered h), sum_map]
  refine sum_congr rfl fun α _ => ?_
  change _ = (mfact α.val : ℝ) * p.coeff α.val * p.coeff α.val
  rw [mul_pow, Real.sq_sqrt (mfact_pos _).le]
  ring

theorem recover {E : ℕ} {p : Pol n} (h : p.totalDegree ≤ 2 * dD E) :
    unembH E (embH E p) = p := by
  classical
  have hsum : ∑ α ∈ univ.map (monoEmb n (2 * dD E)), monomial α (p.coeff α) = p := by
    refine Eq.trans (sum_subset (covered h) ?_).symm (support_sum_monomial_coeff p)
    intro α _ hα
    rw [notMem_support_iff.mp hα, map_zero]
  rw [sum_map] at hsum
  refine Eq.trans (sum_congr rfl ?_) hsum
  intro α _
  change (√(mfact α.val : ℝ) * p.coeff α.val / √(mfact α.val : ℝ)) •
    monomial α.val (1 : ℝ) = monomial α.val (p.coeff α.val)
  have hn := (Real.sqrt_pos.mpr (mfact_pos α.val)).ne'
  rw [mul_div_cancel_left₀ _ hn, smul_monomial, smul_eq_mul, mul_one]

theorem totalDegree_dw {d : ℕ} {p : Pol n} (h : p.totalDegree ≤ d) {u : ℕ} (ι : Fin u → Fin n) :
    (dw ι p).totalDegree ≤ d - u := by
  apply Finset.sup_le
  exact fun α hα => Nat.le_of_lt_succ (degLT_dw_sub (degLT_of_totalDegree_le h) ι α hα)

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]
  (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (t : ℝ)

theorem totalDegree_xFock : (xFock E Φ T t).totalDegree ≤ 2 * dD E :=
  (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_fFock E Φ T t))

/-- The first equality of (3.6), `𝓑 X = 2 W + C`, in the coordinates of `H` and `G`. -/
theorem bx_eq : bH E Φ (xH E Φ T t) = (2 : ℝ) • wH E Φ T t + cH E Φ T t := by
  rw [xH, bH_apply, recover (totalDegree_xFock E Φ T t), wH, cH, ← embG_smul, ← embG_add]
  apply congrArg (embG E)
  funext u q
  simp only [Pi.add_apply, Pi.smul_apply, wFock, cFock]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
  ring

theorem totalDegree_bOp (u : ℕ) (q : CodIdx n μ u) {d : ℕ} {p : Pol n}
    (hp : p.totalDegree ≤ d) : (bOp E Φ u p q).totalDegree ≤ d - u := by
  refine (totalDegree_smul_le _ _).trans ?_
  apply totalDegree_finsetSum_le
  exact fun ι _ => (totalDegree_smul_le _ _).trans (totalDegree_dw hp ι)

theorem totalDegree_wFock (u : ℕ) (q : CodIdx n μ u) :
    (wFock E Φ T u t q).totalDegree ≤ 2 * dD E - u := by
  by_cases h : u ≤ dD E
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_fFock E Φ T t)
      (totalDegree_bOp E Φ u q (totalDegree_fFock E Φ T t))).trans (by omega))
  · have hh : DegLT (fFock E Φ T t) u :=
      (degLT_of_totalDegree_le (totalDegree_fFock E Φ T t)).mono (by omega)
    simp [wFock, bOp, dw_eq_zero hh]

theorem totalDegree_cFock (u : ℕ) (q : CodIdx n μ u) :
    (cFock E Φ T u t q).totalDegree ≤ 2 * dD E - u := by
  unfold cFock
  rw [two_mul]
  have hw := totalDegree_wFock E Φ T t u q
  exact (totalDegree_sub _ _).trans (max_le (totalDegree_bOp E Φ u q (totalDegree_xFock E Φ T t))
    ((totalDegree_add _ _).trans (max_le hw hw)))

omit [∀ u, Fintype (μ u)] in
theorem norm_embG [∀ u, Fintype (μ u)] (W : ∀ u, CodIdx n μ u → Pol n)
    (h : ∀ u q, (W u q).totalDegree ≤ 2 * dD E - u) :
    ‖embG E W‖ ^ 2 = ∑ i : Fin (2 * dD E), pn2 (W (i.val + 1)) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun q _ => norm_formula (h _ q)

/-- `‖C‖² = ∑_{u=1}^{2D} ‖C_u‖²`. -/
theorem norm_cH : ‖cH E Φ T t‖ ^ 2 = ∑ i : Fin (2 * dD E), pn2 (cFock E Φ T (i.val + 1) t) :=
  norm_embG E _ (totalDegree_cFock E Φ T t)

/-- `‖W‖² = ∑_{u=1}^{2D} ‖W_u‖²`. -/
theorem norm_wH : ‖wH E Φ T t‖ ^ 2 = ∑ i : Fin (2 * dD E), pn2 (wFock E Φ T (i.val + 1) t) :=
  norm_embG E _ (totalDegree_wFock E Φ T t)

/-- `‖W_a‖ ≤ ‖W‖` for `1 ≤ a ≤ 2D`. -/
theorem pn_wFock_le {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 2 * dD E) :
    pn (wFock E Φ T a t) ≤ ‖wH E Φ T t‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have h : pn2 (wFock E Φ T (k + 1) t) ≤ ‖wH E Φ T t‖ ^ 2 := by
    rw [norm_wH]
    exact Finset.single_le_sum (f := fun i : Fin (2 * dD E) => pn2 (wFock E Φ T (i.val + 1) t))
      (fun i _ => pn2_nonneg _) (mem_univ ⟨k, by omega⟩)
  rw [pn]
  calc √(pn2 (wFock E Φ T (k + 1) t)) ≤ √(‖wH E Φ T t‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = ‖wH E Φ T t‖ := Real.sqrt_sq (norm_nonneg _)

/-- `‖C‖ ≤ ∑_{u=1}^{2D} ‖C_u‖`. -/
theorem norm_cH_le_sum :
    ‖cH E Φ T t‖ ≤ ∑ i : Fin (2 * dD E), pn (cFock E Φ T (i.val + 1) t) := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (sum_nonneg fun _ _ => pn_nonneg _)
    two_ne_zero).mp ?_
  rw [norm_cH]
  simp only [← pn_sq]
  exact sum_sq_le_sq_sum_of_nonneg fun i _ => pn_nonneg _

end Coords

/-! ### The masks of `C_u` -/

section Masks

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- **Placement invariance**: since `Φ_u` intertwines slot permutations, a placement has the
norm of the placement with its first `|χ|` slots together. -/
theorem pn_masked_eq {E : ℕ} {Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u} (hI : Intertwines E Φ)
    {u : ℕ} (hu1 : 1 ≤ u) (hu : u ≤ 2 * dD E) (p : Pol n) (χ : Fin u → Bool) :
    pn (papp (Φ u).toLinearMap (masked p χ)) =
      pn (papp (Φ u).toLinearMap (masked p (stdM u (nc χ)))) := by
  obtain ⟨σ, hσ⟩ := exists_perm_std χ
  have hY : ∀ α, sl α (masked p χ) = permT σ (sl α (masked p (stdM u (nc χ)))) := by
    intro α
    ext ι
    simp only [sl, permT_apply, masked_perm p χ σ hσ ι]
  have h : ∀ α, ‖sl α (papp (Φ u).toLinearMap (masked p χ))‖ =
      ‖sl α (papp (Φ u).toLinearMap (masked p (stdM u (nc χ))))‖ := by
    intro α
    rw [sl_papp, sl_papp, hY]
    change ‖Φ u (permT σ _)‖ = ‖Φ u _‖
    rw [hI u hu1 hu, norm_permCod]
  apply le_antisymm
  · have := pn_le_of_sl (papp (Φ u).toLinearMap (masked p χ))
      (papp (Φ u).toLinearMap (masked p (stdM u (nc χ)))) zero_le_one
      fun α => by rw [one_mul, h]
    rwa [one_mul] at this
  · have := pn_le_of_sl (papp (Φ u).toLinearMap (masked p (stdM u (nc χ))))
      (papp (Φ u).toLinearMap (masked p χ)) zero_le_one fun α => by rw [one_mul, h]
    rwa [one_mul] at this

/-- `C_u = c_u Φ_u ∑_{0 < |χ| < u} ∂_χ f ∂_{¬χ} f`. -/
theorem cFock_eq (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (t : ℝ)
    {u : ℕ} (hu : 1 ≤ u) :
    cFock E Φ T u t = cB E u • papp (Φ u).toLinearMap
      (∑ χ : Fin u → Bool, if 0 < nc χ ∧ nc χ < u then masked (fFock E Φ T t) χ else 0) := by
  set f := fFock E Φ T t
  have h1 : (∑ χ : Fin u → Bool, if 0 < nc χ ∧ nc χ < u then masked f χ else 0) =
      fun ι => dw ι (f * f) - 2 * (f * dw ι f) := by
    funext ι
    rw [dw_mul_self_sub hu, Finset.sum_apply]
    refine sum_congr rfl fun χ _ => ?_
    split_ifs <;> rfl
  rw [h1]
  funext q
  simp only [cFock, xFock, wFock, bOp, papp, Pi.smul_apply, sq, smul_sub, sum_sub_distrib,
    ContinuousLinearMap.coe_coe, ent, mul_smul_comm, smul_sum, mul_sum]
  rfl

/-- `‖C_u‖ ≤ c_u ∑_{0<a<u} binom(u,a) ‖Φ_u(∇^a f ⊗ ∇^{u-a} f)‖`. -/
theorem pn_cFock_le {E : ℕ} {Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u} (hI : Intertwines E Φ)
    (T : ∀ s, VT n s) (t : ℝ) {u : ℕ} (hu1 : 1 ≤ u) (hu : u ≤ 2 * dD E) :
    pn (cFock E Φ T u t) ≤ ∑ a ∈ range (u + 1), cB E u * ((u.choose a : ℝ) *
      (if 0 < a ∧ a < u then pn (papp (Φ u).toLinearMap (masked (fFock E Φ T t) (stdM u a)))
        else 0)) := by
  set f := fFock E Φ T t
  have hc : 0 ≤ cB E u := Real.sqrt_nonneg _
  rw [cFock_eq E Φ T t hu1, pn_smul, abs_of_nonneg hc, papp_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ((pn_sum_le _ _).trans (le_of_eq ?_)) (Real.sqrt_nonneg _)
  have h2 : ∀ χ : Fin u → Bool,
      pn (papp (Φ u).toLinearMap (if 0 < nc χ ∧ nc χ < u then masked f χ else 0)) =
        if 0 < nc χ ∧ nc χ < u then
          pn (papp (Φ u).toLinearMap (masked f (stdM u (nc χ)))) else 0 := by
    intro χ
    split_ifs with hc
    · exact pn_masked_eq hI hu1 hu f χ
    · have : papp (Φ u).toLinearMap (0 : (Fin u → Fin n) → Pol n) = 0 := by
        funext q
        simp [papp]
      rw [this, pn, pn2_zero, Real.sqrt_zero]
  refine (Finset.sum_congr rfl fun χ _ => h2 χ).trans ?_
  have h3 := sum_nc u (fun a => if 0 < a ∧ a < u then
    pn (papp (Φ u).toLinearMap (masked f (stdM u a))) else 0)
  simp only [nsmul_eq_mul] at h3
  exact h3

end Masks

/-! ### Constants -/

section Const

variable {E : ℕ}

theorem lam_nonneg (E u : ℕ) : 0 ≤ lam E u := by
  unfold lam lL rR
  positivity

theorem cB_nonneg (E u : ℕ) : 0 ≤ cB E u := Real.sqrt_nonneg _

theorem cB_sq (E u : ℕ) : cB E u ^ 2 = lam E u / u.factorial :=
  Real.sq_sqrt (div_nonneg (lam_nonneg E u) (by positivity))

theorem lL_eq (E : ℕ) : lL E = (dD E : ℝ) ^ (10 ^ 6 * dD E) := by
  unfold lL rR
  rw [← pow_mul]

/-- `c_{a+b} binom(a+b, a) √((D)_b) ≤ 2 D^{-19} c_a`: the coefficient of `‖W_a‖` in the bound of
one split. -/
theorem coef_le (hE : 1 ≤ E) {a b : ℕ} (hb : 1 ≤ b) (hab : a + b ≤ 2 * dD E) :
    cB E (a + b) * ((a + b).choose a : ℝ) * √((dD E).descFactorial b : ℝ) ≤
      2 / (dD E : ℝ) ^ 19 * cB E a := by
  have hx20 : (20 : ℝ) ≤ dD E := twenty_le_dD hE
  have hx0 : (0 : ℝ) < dD E := by linarith
  have hla : lam E a = lam E (a + b) * (dD E : ℝ) ^ (40 * b) := by
    unfold lam
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  have hC : (0 : ℝ) < (a + b).choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hfact : ((a + b).factorial : ℝ) = (a + b).choose a * b.factorial * a.factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial b a
    rw [Nat.add_comm b a] at h
    exact_mod_cast h.symm
  have hCD : ((a + b).choose a : ℝ) * (dD E).descFactorial b ≤ (2 * (dD E : ℝ) ^ 2) ^ b := by
    have h1 : (a + b).choose a ≤ (2 * dD E) ^ b := by
      rw [Nat.choose_symm_add]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hab _)
    have h2 := Nat.descFactorial_le_pow (dD E) b
    have h3 : (a + b).choose a * (dD E).descFactorial b ≤ (2 * dD E) ^ b * dD E ^ b :=
      Nat.mul_le_mul h1 h2
    calc ((a + b).choose a : ℝ) * (dD E).descFactorial b
        ≤ (((2 * dD E) ^ b * dD E ^ b : ℕ) : ℝ) := by exact_mod_cast h3
      _ = (2 * (dD E : ℝ) ^ 2) ^ b := by push_cast; rw [← mul_pow]; ring
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hkey : (2 * (dD E : ℝ) ^ 2) ^ (c + 1) ≤
      4 / (dD E : ℝ) ^ 38 * (dD E : ℝ) ^ (40 * (c + 1)) := by
    have h1 : 2 * (dD E : ℝ) ^ 2 ≤ (dD E : ℝ) ^ 40 := by
      have : (dD E : ℝ) ^ 40 = (dD E : ℝ) ^ 38 * (dD E : ℝ) ^ 2 := by ring
      rw [this]
      have : (2 : ℝ) ≤ (dD E : ℝ) ^ 38 :=
        le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have e : 4 / (dD E : ℝ) ^ 38 * (dD E : ℝ) ^ (40 * (c + 1)) =
        ((dD E : ℝ) ^ 40) ^ c * (4 * (dD E : ℝ) ^ 2) := by
      rw [mul_add, pow_add, pow_mul]
      field_simp
    rw [e, pow_succ]
    have hsq : (0 : ℝ) ≤ (dD E : ℝ) ^ 2 := by positivity
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 c) (by linarith) (by positivity)
      (by positivity)
  have hL : 0 ≤ cB E (a + (c + 1)) * ((a + (c + 1)).choose a : ℝ) *
      √((dD E).descFactorial (c + 1) : ℝ) := by
    have := cB_nonneg E (a + (c + 1))
    positivity
  have hR : 0 ≤ 2 / (dD E : ℝ) ^ 19 * cB E a := by
    have := cB_nonneg E a
    positivity
  refine (pow_le_pow_iff_left₀ hL hR two_ne_zero).mp ?_
  have hb1 : (1 : ℝ) ≤ (c + 1).factorial := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (c + 1))
  have hlam := lam_nonneg E (a + (c + 1))
  have hDb : (0 : ℝ) ≤ (dD E).descFactorial (c + 1) := by positivity
  have hafact : (0 : ℝ) < a.factorial := by positivity
  rw [mul_pow, mul_pow, Real.sq_sqrt hDb, cB_sq, mul_pow, cB_sq, hla, hfact]
  calc lam E (a + (c + 1)) / (((a + (c + 1)).choose a : ℝ) * (c + 1).factorial * a.factorial) *
        ((a + (c + 1)).choose a : ℝ) ^ 2 * (dD E).descFactorial (c + 1)
      = lam E (a + (c + 1)) / a.factorial *
          (((a + (c + 1)).choose a : ℝ) * (dD E).descFactorial (c + 1)) / (c + 1).factorial := by
        field_simp
    _ ≤ lam E (a + (c + 1)) / a.factorial *
          (((a + (c + 1)).choose a : ℝ) * (dD E).descFactorial (c + 1)) :=
        div_le_self (by positivity) hb1
    _ ≤ lam E (a + (c + 1)) / a.factorial *
          (4 / (dD E : ℝ) ^ 38 * (dD E : ℝ) ^ (40 * (c + 1))) :=
        mul_le_mul_of_nonneg_left (hCD.trans hkey) (by positivity)
    _ = (2 / (dD E : ℝ) ^ 19) ^ 2 *
          (lam E (a + (c + 1)) * (dD E : ℝ) ^ (40 * (c + 1)) / a.factorial) := by
        field_simp
        ring

theorem cB_le (hE : 1 ≤ E) (u : ℕ) : cB E u ≤ lL E ^ 2 * (dD E : ℝ) ^ (40 * dD E) := by
  have hx1 : (1 : ℝ) ≤ dD E := le_trans (by norm_num) (twenty_le_dD hE)
  have hL := one_le_lL hE
  rw [cB, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ lL E ^ 2 * (dD E : ℝ) ^ (40 * dD E))]
  refine Real.sqrt_le_sqrt ?_
  have h1 : lam E u / u.factorial ≤ lam E u :=
    div_le_self (lam_nonneg E u) (by exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos u))
  refine h1.trans ?_
  unfold lam
  rw [mul_pow, ← pow_mul, ← pow_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by omega)) (by positivity)

theorem dco_le (hE : 1 ≤ E) {a s' : ℕ} (h : a + s' ≤ dD E) :
    dco E a s' ≤ (dD E : ℝ) ^ (20 * dD E) := by
  have hx1 : (1 : ℝ) ≤ dD E := le_trans (by norm_num) (twenty_le_dD hE)
  unfold dco
  have hd : ((a + s').descFactorial a : ℝ) ≤ (a + s').factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_right a s')
    have : (a + s').descFactorial a ≤ (a + s').factorial := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    exact_mod_cast this
  have hf : (0 : ℝ) < (a + s').factorial := by positivity
  calc (dD E : ℝ) ^ (20 * (a + s')) / (a + s').factorial * ((a + s').descFactorial a : ℝ)
      ≤ (dD E : ℝ) ^ (20 * (a + s')) / (a + s').factorial * (a + s').factorial :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (dD E : ℝ) ^ (20 * (a + s')) := by field_simp
    _ ≤ (dD E : ℝ) ^ (20 * dD E) := pow_le_pow_right₀ hx1 (by omega)

theorem sqrt_fact_le (hE : 1 ≤ E) {m : ℕ} (h : m ≤ 2 * dD E) :
    √(m.factorial : ℝ) ≤ (dD E : ℝ) ^ (4 * dD E) := by
  have hx20 : (20 : ℝ) ≤ dD E := twenty_le_dD hE
  have hx1 : (1 : ℝ) ≤ dD E := le_trans (by norm_num) hx20
  have h1 : (1 : ℝ) ≤ m.factorial := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos m)
  refine (Real.sqrt_le_self_iff.mpr (Or.inr h1)).trans ?_
  have h2 : (m.factorial : ℝ) ≤ ((2 * dD E : ℕ) : ℝ) ^ (2 * dD E) := by
    have hD : 0 < 2 * dD E := by unfold dD; omega
    have : m.factorial ≤ (2 * dD E) ^ (2 * dD E) :=
      (Nat.factorial_le_pow m).trans ((Nat.pow_le_pow_left h _).trans
        (Nat.pow_le_pow_right hD h))
    exact_mod_cast this
  refine h2.trans ?_
  have h3 : ((2 * dD E : ℕ) : ℝ) ≤ (dD E : ℝ) ^ 2 := by
    push_cast
    nlinarith
  calc ((2 * dD E : ℕ) : ℝ) ^ (2 * dD E) ≤ ((dD E : ℝ) ^ 2) ^ (2 * dD E) :=
        pow_le_pow_left₀ (by positivity) h3 _
    _ = (dD E : ℝ) ^ (4 * dD E) := by rw [← pow_mul]; ring_nf

theorem retB_le (hE : 1 ≤ E) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    retB E a b ≤ (dD E : ℝ) ^ (44 * dD E + 2) * (lL E ^ 10)⁻¹ := by
  have hx1 : (1 : ℝ) ≤ dD E := le_trans (by norm_num) (twenty_le_dD hE)
  set K : ℝ := (dD E : ℝ) ^ (20 * dD E) * (dD E : ℝ) ^ (20 * dD E) *
    (dD E : ℝ) ^ (4 * dD E) * (lL E ^ 10)⁻¹ with hK
  have hK0 : 0 ≤ K := by
    have := one_le_lL hE
    positivity
  have hterm : ∀ s' ∈ range (dD E + 1 - a), ∀ l' ∈ range (dD E + 1 - b),
      dco E a s' * dco E b l' * √((s' + l').factorial : ℝ) * (lL E ^ 10)⁻¹ ≤ K := by
    intro s' hs' l' hl'
    have hs := mem_range.mp hs'
    have hl := mem_range.mp hl'
    have hL : 0 ≤ (lL E ^ 10)⁻¹ := by have := one_le_lL hE; positivity
    refine mul_le_mul_of_nonneg_right ?_ hL
    refine mul_le_mul (mul_le_mul (dco_le hE (by omega)) (dco_le hE (by omega))
      (dco_nonneg _ _ _) (by positivity)) (sqrt_fact_le hE (by omega)) (Real.sqrt_nonneg _)
      (by positivity)
  have hsum : retB E a b ≤ ∑ _s' ∈ range (dD E + 1 - a), ∑ _l' ∈ range (dD E + 1 - b), K :=
    sum_le_sum fun s' hs' => sum_le_sum fun l' hl' => hterm s' hs' l' hl'
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have hc1 : ((dD E + 1 - a : ℕ) : ℝ) ≤ dD E := by exact_mod_cast (by omega : dD E + 1 - a ≤ dD E)
  have hc2 : ((dD E + 1 - b : ℕ) : ℝ) ≤ dD E := by exact_mod_cast (by omega : dD E + 1 - b ≤ dD E)
  calc ((dD E + 1 - a : ℕ) : ℝ) * (((dD E + 1 - b : ℕ) : ℝ) * K)
      ≤ (dD E : ℝ) * ((dD E : ℝ) * K) :=
        mul_le_mul hc1 (mul_le_mul_of_nonneg_right hc2 hK0) (by positivity) (by positivity)
    _ = (dD E : ℝ) ^ (44 * dD E + 2) * (lL E ^ 10)⁻¹ := by
        rw [hK]
        ring

/-- The retained terms of one split: `c_{a+b} binom(a+b, a) retB ≤ D^{86D+2} L^{-8}`. -/
theorem ret_le (hE : 1 ≤ E) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ 2 * dD E) :
    cB E (a + b) * ((a + b).choose a : ℝ) * retB E a b ≤
      (dD E : ℝ) ^ (86 * dD E + 2) * (lL E ^ 8)⁻¹ := by
  have hx20 : (20 : ℝ) ≤ dD E := twenty_le_dD hE
  have hx1 : (1 : ℝ) ≤ dD E := le_trans (by norm_num) hx20
  have hL := one_le_lL hE
  have hC : ((a + b).choose a : ℝ) ≤ (dD E : ℝ) ^ (2 * dD E) := by
    have h1 : (a + b).choose a ≤ 2 ^ (2 * dD E) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hab)
    calc ((a + b).choose a : ℝ) ≤ ((2 ^ (2 * dD E) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (2 : ℝ) ^ (2 * dD E) := by push_cast; ring
      _ ≤ (dD E : ℝ) ^ (2 * dD E) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hR0 : 0 ≤ retB E a b := by
    unfold retB
    refine sum_nonneg fun s' _ => sum_nonneg fun l' _ => ?_
    have := dco_nonneg E a s'
    have := dco_nonneg E b l'
    positivity
  calc cB E (a + b) * ((a + b).choose a : ℝ) * retB E a b
      ≤ (lL E ^ 2 * (dD E : ℝ) ^ (40 * dD E)) * (dD E : ℝ) ^ (2 * dD E) *
          ((dD E : ℝ) ^ (44 * dD E + 2) * (lL E ^ 10)⁻¹) :=
        mul_le_mul (mul_le_mul (cB_le hE _) hC (by positivity) (by positivity))
          (retB_le hE ha hb) hR0 (by positivity)
    _ = (dD E : ℝ) ^ (86 * dD E + 2) * (lL E ^ 8)⁻¹ := by
        have hL0 : lL E ≠ 0 := by linarith
        field_simp
        ring

end Const

/-! ### Assembly -/

section Assembly

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)] {E : ℕ} {Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u}
  {T : ∀ s, VT n s}

/-- `‖W_u‖ = c_u ‖f Φ_u ∇^u f‖`. -/
theorem pn_wFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (t : ℝ)
    (u : ℕ) : pn (wFock E Φ T u t) =
      cB E u * pn (fun q => fFock E Φ T t * Pf Φ u (fFock E Φ T t) q) := by
  rw [pn, pn2_wFock, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (cB_nonneg E u), pn]

/-- One split, with its constants: for `0 < a < u ≤ 2D`,
`c_u binom(u,a) ‖Φ_u(∇^a f ⊗ ∇^{u-a} f)‖ ≤ 4 D^{-19} ‖W‖ + D^{86D+2} L^{-8}`. -/
theorem term_le (hE : 1 ≤ E) (hI : Intertwines E Φ) (hT : SymmT E T)
    {F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b} (hiv : CondIV E Φ F T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {u a : ℕ} (hu : u ≤ 2 * dD E) (ha : 0 < a)
    (hau : a < u) :
    cB E u * ((u.choose a : ℝ) *
      pn (papp (Φ u).toLinearMap (masked (fFock E Φ T t) (stdM u a)))) ≤
      4 / (dD E : ℝ) ^ 19 * ‖wH E Φ T t‖ + (dD E : ℝ) ^ (86 * dD E + 2) * (lL E ^ 8)⁻¹ := by
  obtain ⟨b, rfl⟩ : ∃ b, u = a + b := ⟨u - a, by omega⟩
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := by omega
  set f := fFock E Φ T t
  set Pa := pn (fun q => f * Pf Φ a f q)
  set Pb := pn (fun q => f * Pf Φ b f q)
  have hsplit := split_bound hI hT hiv ht ha1 hb1 hu
  have hPa : cB E a * Pa ≤ ‖wH E Φ T t‖ := by
    rw [← pn_wFock]
    exact pn_wFock_le E Φ T t ha1 (by omega)
  have hPb : cB E b * Pb ≤ ‖wH E Φ T t‖ := by
    rw [← pn_wFock]
    exact pn_wFock_le E Φ T t hb1 (by omega)
  have hca := coef_le hE hb1 hu
  have hcb : cB E (a + b) * ((a + b).choose a : ℝ) * √((dD E).descFactorial a : ℝ) ≤
      2 / (dD E : ℝ) ^ 19 * cB E b := by
    have h := coef_le hE ha1 (by omega : b + a ≤ 2 * dD E)
    rwa [Nat.add_comm b a, ← Nat.choose_symm_add] at h
  have hret := ret_le hE ha1 hb1 hu
  have hcu := cB_nonneg E (a + b)
  have hC : (0 : ℝ) ≤ (a + b).choose a := by positivity
  have hPa0 : 0 ≤ Pa := pn_nonneg _
  have hPb0 : 0 ≤ Pb := pn_nonneg _
  have hx0 : (0 : ℝ) < (dD E : ℝ) ^ 19 := by
    have := twenty_le_dD hE
    positivity
  calc cB E (a + b) * (((a + b).choose a : ℝ) *
        pn (papp (Φ (a + b)).toLinearMap (masked f (stdM (a + b) a))))
      ≤ cB E (a + b) * (((a + b).choose a : ℝ) *
          (retB E a b + √((dD E).descFactorial b : ℝ) * Pa +
            √((dD E).descFactorial a : ℝ) * Pb)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit hC) hcu
    _ = cB E (a + b) * ((a + b).choose a : ℝ) * retB E a b +
          (cB E (a + b) * ((a + b).choose a : ℝ) * √((dD E).descFactorial b : ℝ)) * Pa +
          (cB E (a + b) * ((a + b).choose a : ℝ) * √((dD E).descFactorial a : ℝ)) * Pb := by
        ring
    _ ≤ (dD E : ℝ) ^ (86 * dD E + 2) * (lL E ^ 8)⁻¹ + (2 / (dD E : ℝ) ^ 19 * cB E a) * Pa +
          (2 / (dD E : ℝ) ^ 19 * cB E b) * Pb := by
        gcongr
    _ = (dD E : ℝ) ^ (86 * dD E + 2) * (lL E ^ 8)⁻¹ + 2 / (dD E : ℝ) ^ 19 * (cB E a * Pa) +
          2 / (dD E : ℝ) ^ 19 * (cB E b * Pb) := by ring
    _ ≤ (dD E : ℝ) ^ (86 * dD E + 2) * (lL E ^ 8)⁻¹ + 2 / (dD E : ℝ) ^ 19 * ‖wH E Φ T t‖ +
          2 / (dD E : ℝ) ^ 19 * ‖wH E Φ T t‖ := by
        gcongr
    _ = 4 / (dD E : ℝ) ^ 19 * ‖wH E Φ T t‖ + (dD E : ℝ) ^ (86 * dD E + 2) * (lL E ^ 8)⁻¹ := by
        ring

/-- **(3.7), first inequality, with explicit constants**:
`‖C‖ ≤ 4 D^{-16} ‖W‖ + D^{86D+5} L^{-8}`. -/
theorem norm_cH_le (hE : 1 ≤ E) (hI : Intertwines E Φ) (hT : SymmT E T)
    {F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b} (hiv : CondIV E Φ F T)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖cH E Φ T t‖ ≤
      4 / (dD E : ℝ) ^ 16 * ‖wH E Φ T t‖ + (dD E : ℝ) ^ (86 * dD E + 5) * (lL E ^ 8)⁻¹ := by
  have hx20 : (20 : ℝ) ≤ dD E := twenty_le_dD hE
  have hL := one_le_lL hE
  set K : ℝ := 4 / (dD E : ℝ) ^ 19 * ‖wH E Φ T t‖ +
    (dD E : ℝ) ^ (86 * dD E + 2) * (lL E ^ 8)⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  have hu : ∀ i : Fin (2 * dD E), pn (cFock E Φ T (i.val + 1) t) ≤ (2 * dD E + 1 : ℕ) * K := by
    intro i
    have hi := i.isLt
    refine (pn_cFock_le hI T t (by omega) (by omega)).trans ?_
    have h1 : ∀ a ∈ range (i.val + 1 + 1), cB E (i.val + 1) * (((i.val + 1).choose a : ℝ) *
        (if 0 < a ∧ a < i.val + 1 then
          pn (papp (Φ (i.val + 1)).toLinearMap (masked (fFock E Φ T t) (stdM (i.val + 1) a)))
          else 0)) ≤ K := by
      intro a _
      split_ifs with hc
      · exact term_le hE hI hT hiv ht (by omega) hc.1 hc.2
      · simpa using hK0
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i.val + 1 + 1 ≤ 2 * dD E + 1))
      hK0
  refine (norm_cH_le_sum E Φ T t).trans ((sum_le_sum fun i _ => hu i).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcount : ((2 * dD E : ℕ) : ℝ) * ((2 * dD E + 1 : ℕ) : ℝ) ≤ (dD E : ℝ) ^ 3 := by
    push_cast
    have h1 : 0 ≤ (dD E : ℝ) ^ 2 * ((dD E : ℝ) - 20) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ (dD E : ℝ) * (16 * (dD E : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  calc ((2 * dD E : ℕ) : ℝ) * (((2 * dD E + 1 : ℕ) : ℝ) * K)
      = ((2 * dD E : ℕ) : ℝ) * ((2 * dD E + 1 : ℕ) : ℝ) * K := by ring
    _ ≤ (dD E : ℝ) ^ 3 * K := mul_le_mul_of_nonneg_right hcount hK0
    _ = 4 / (dD E : ℝ) ^ 16 * ‖wH E Φ T t‖ + (dD E : ℝ) ^ (86 * dD E + 5) * (lL E ^ 8)⁻¹ := by
        rw [hK]
        have hx0 : (dD E : ℝ) ≠ 0 := by linarith
        rw [show 86 * dD E + 5 = (86 * dD E + 2) + 3 by ring, pow_add]
        field_simp
        ring

theorem final_consts (hE : 1 ≤ E) :
    4 / (dD E : ℝ) ^ 16 ≤ 1 / 100 ∧
      (dD E : ℝ) ^ (86 * dD E + 5) * (lL E ^ 8)⁻¹ ≤ (lL E ^ 4)⁻¹ := by
  have hx20 : (20 : ℝ) ≤ dD E := twenty_le_dD hE
  have hx1 : (1 : ℝ) ≤ dD E := le_trans (by norm_num) hx20
  have hL := one_le_lL hE
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (dD E : ℝ) ^ 2 ≤ (dD E : ℝ) ^ 16 := pow_le_pow_right₀ hx1 (by norm_num)
    nlinarith
  · have hD : 1 ≤ dD E := by unfold dD; omega
    have h1 : (dD E : ℝ) ^ (86 * dD E + 5) ≤ lL E ^ 4 := by
      rw [lL_eq, ← pow_mul]
      exact pow_le_pow_right₀ hx1 (by nlinarith)
    have hL4 : 0 < lL E ^ 4 := by positivity
    calc (dD E : ℝ) ^ (86 * dD E + 5) * (lL E ^ 8)⁻¹ ≤ lL E ^ 4 * (lL E ^ 8)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (lL E ^ 4)⁻¹ := by
          have hL0 : lL E ≠ 0 := by linarith
          field_simp

end Assembly

end CommunicationComplexity.SubpolyRank.Heat.ErrorEst

namespace CommunicationComplexity.SubpolyRank.Heat

open ErrorEst

/-- **(3.7)** (Luo, §3.3, lines 345–373): assuming that the `Φ_u` intertwine slot permutations,
that the `T_s` are symmetric and condition (iv), on `[0, 1]`:
`‖C‖ ≤ ‖W‖/100 + L⁻⁴` and `‖W‖ ≤ ‖𝓑 X‖ + L⁻⁴`.

The proof gives `‖C‖ ≤ 4 D^{-16} ‖W‖ + D^{86D+5} L^{-8}` (`ErrorEst.norm_cH_le`). -/
theorem errorStep : ErrorStep := by
  intro E hE n μ _ Φ hI F T hT hiv t ht
  obtain ⟨hc1, hc2⟩ := final_consts hE
  have hC := norm_cH_le hE hI hT hiv ht
  have hW := norm_nonneg (wH E Φ T t)
  have h1 : ‖cH E Φ T t‖ ≤ ‖wH E Φ T t‖ / 100 + (lL E ^ 4)⁻¹ := by
    have := mul_le_mul_of_nonneg_right hc1 hW
    linarith
  refine ⟨h1, ?_⟩
  have h2 : (2 : ℝ) * ‖wH E Φ T t‖ ≤ ‖bH E Φ (xH E Φ T t)‖ + ‖cH E Φ T t‖ := by
    have e : (2 : ℝ) • wH E Φ T t = bH E Φ (xH E Φ T t) - cH E Φ T t := by
      rw [bx_eq]
      abel
    calc (2 : ℝ) * ‖wH E Φ T t‖ = ‖(2 : ℝ) • wH E Φ T t‖ := by
          rw [norm_smul, Real.norm_two]
      _ = ‖bH E Φ (xH E Φ T t) - cH E Φ T t‖ := by rw [e]
      _ ≤ ‖bH E Φ (xH E Φ T t)‖ + ‖cH E Φ T t‖ := norm_sub_le _ _
  have hL : 0 ≤ (lL E ^ 4)⁻¹ := by
    have := one_le_lL hE
    positivity
  linarith

end CommunicationComplexity.SubpolyRank.Heat
