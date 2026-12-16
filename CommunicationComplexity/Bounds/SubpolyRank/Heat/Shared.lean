import CommunicationComplexity.Bounds.SubpolyRank.Heat.SharedNorm
import CommunicationComplexity.Bounds.SubpolyRank.Heat.SquareSlot

/-!
# (3.8): the derivative of the correction `S` lies in the range of `𝓑^*`

Luo, Proposition 3.1, (3.8) (source lines 388–414; milestone-0 report F23, the crux of §3):
under the intertwining hypothesis and the module property (3.2), `Ṡ = 𝓑^* N` with
`‖N‖ ≤ ‖W‖/100`.

The kernel is `N_u = -2 ∑_{h=1}^{D} ζ^{-h/2}/h! K^h_u` with `K^h_u = kE A h (𝓑_u f) f`
(`nK`, `kH`), and the argument is:

1. `Ṡ = sB(ḟ, f) + sB(f, ḟ) = 2 sB(ḟ, f)` (`hasDerivAt_sH`, `sig_symm`);
2. `ḟ = -∑_u 𝓑_u^* 𝓑_u f` (`fDot_eq`, from the heat flow `EvHeatOp`);
3. `Σ_h(𝓑_u^* G, f) = 𝓑_u^*(kE A h G f)` under (3.2) (`sig_bAdj`), so
   `Ṡ = ∑_u 𝓑_u^* N_u` (`sDot_eq`);
4. `N_u` has degree at most `2D - u`, so `∑_u 𝓑_u^* N_u = 𝓑^*(N)` in the coordinates of
   `Heat/FockModel.lean` (`adjoint_bH_embG`; line 405, no adjoint truncation);
5. `‖N‖ ≤ ‖W‖/100` (`norm_nK_le`) from the kernel bound
   `∑_q ‖K^h_q‖² ≤ (u+1)^{2h} 32^h D^{3h} ∑_q ‖(𝓑_u f)_q f‖²` (`sum_fockSq_kE_le`,
   `Heat/SharedNorm.lean`) and `∑_{h=1}^{D} 2 ζ^{-h/2}/h! (17 D³)^h ≤ 1/100`.

**The heat flow.** `EvHeatOp`, `⟨A_s Z, g^{⊗s}⟩ = ∑_u 𝓑_u^*𝓑_u⟨Z, g^{⊗s}⟩` (the milestone-0
report's F15), is stated as a Prop; `sharedStep_of_evHeatOp` derives `SharedStep` from it, and
`evHeatOp` proves it from `Square.fock_ev_heatOp` (`Heat/SquareSlot.lean`), the adjoint relation
`fock_bAdj` and nondegeneracy of the Fock form. `sharedStep : SharedStep` combines the two.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Shared

open MvPolynomial Finset

variable {n : ℕ}

/-! ### The heat flow: stated, then proved from `Heat/SquareSlot.lean` -/

/-- **The heat flow in the Fock model** (source lines 359–365, `ḟ = -𝓑^*𝓑 f`; milestone-0
report F15): under the intertwining hypothesis, `⟨A_s Z, g^{⊗s}⟩ = ∑_{u=1}^{2D} 𝓑_u^* 𝓑_u
⟨Z, g^{⊗s}⟩` for every `Z ∈ V^{⊗s}`, `1 ≤ s ≤ D`. -/
def EvHeatOp : Prop :=
  ∀ (E n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)] (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u),
    Intertwines E Φ → ∀ s, 1 ≤ s → s ≤ dD E → ∀ Z : VT n s,
      ev (heatOp E Φ s Z) = ∑ u ∈ Finset.Icc 1 (2 * dD E), bAdj E Φ u (bOp E Φ u (ev Z))

theorem evHeatOp_iff :
    EvHeatOp ↔
      ∀ (E n : ℕ) (μ : ℕ → Type) [∀ u, Fintype (μ u)] (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u),
        Intertwines E Φ → ∀ s, 1 ≤ s → s ≤ dD E → ∀ Z : VT n s,
          ev (heatOp E Φ s Z) = ∑ u ∈ Finset.Icc 1 (2 * dD E), bAdj E Φ u (bOp E Φ u (ev Z)) :=
  Iff.rfl

/-- The Fock form is nondegenerate: polynomials with the same pairing against every
polynomial are equal (pair against the monomials). -/
theorem eq_of_fock_eq {p q : Pol n} (h : ∀ r, fock p r = fock q r) : p = q := by
  ext β
  have hb := h (monomial β 1)
  rw [fock_monomial_right, fock_monomial_right] at hb
  exact mul_left_cancel₀ (by exact_mod_cast (mfact_pos β).ne') hb

/-- **The heat flow in the Fock model** (`EvHeatOp`, F15), from the sibling result
`Square.fock_ev_heatOp` (`⟨⟨A_s Z, g^{⊗s}⟩, r⟩ = ∑_u ⟨𝓑_u⟨Z, g^{⊗s}⟩, 𝓑_u r⟩`), the adjoint
relation `fock_bAdj`, and nondegeneracy of the Fock form. -/
theorem evHeatOp : EvHeatOp := by
  intro E n μ _ Φ hI s _ hs Z
  refine eq_of_fock_eq fun r => ?_
  rw [Square.fock_ev_heatOp E Φ hI (by omega) Z r, fock_sum_left]
  exact Finset.sum_congr rfl fun u _ => fock_bAdj E Φ u (bOp E Φ u (ev Z)) r

/-! ### Constants -/

theorem kconst_le {D x : ℝ} (hD : 1 ≤ D) (hx0 : 0 ≤ x) (hx : x ≤ 3 * D) (h : ℕ) :
    (x ^ h) ^ 2 * 32 ^ h * D ^ (3 * h) ≤ ((17 * D ^ 3) ^ h) ^ 2 := by
  have e1 : (x ^ h) ^ 2 * 32 ^ h * D ^ (3 * h) = (x ^ 2 * 32 * D ^ 3) ^ h := by ring
  have e2 : ((17 * D ^ 3) ^ h) ^ 2 = (289 * D ^ 6) ^ h := by
    rw [← pow_mul, mul_comm h 2, pow_mul]
    congr 1
    ring
  rw [e1, e2]
  refine pow_le_pow_left₀ (by positivity) ?_ h
  have hx2 : x ^ 2 ≤ 9 * D ^ 2 := by nlinarith
  have hD3 : 0 ≤ D ^ 3 := by positivity
  have h56 : D ^ 5 ≤ D ^ 6 := pow_le_pow_right₀ hD (by norm_num)
  calc x ^ 2 * 32 * D ^ 3 ≤ 9 * D ^ 2 * 32 * D ^ 3 := by gcongr
    _ = 288 * D ^ 5 := by ring
    _ ≤ 289 * D ^ 6 := by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ D) 5]

theorem coeff_le' {D : ℝ} (hD : 17 ≤ D) {h : ℕ} (hh : 1 ≤ h) :
    ((D ^ (20 * h) * h.factorial)⁻¹ : ℝ) * (17 * D ^ 3) ^ h ≤ (D ^ 16)⁻¹ := by
  have hD0 : 0 < D := by linarith
  have h1 : (17 * D ^ 3) ^ h ≤ (D ^ 4) ^ h := by
    refine pow_le_pow_left₀ (by positivity) ?_ h
    rw [show D ^ 4 = D * D ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right hD (by positivity)
  have hf : (1 : ℝ) ≤ h.factorial := by exact_mod_cast Nat.factorial_pos h
  calc ((D ^ (20 * h) * h.factorial)⁻¹ : ℝ) * (17 * D ^ 3) ^ h
      ≤ (D ^ (20 * h))⁻¹ * (D ^ 4) ^ h := by
        refine mul_le_mul ?_ h1 (by positivity) (by positivity)
        exact inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) hf)
    _ = (D ^ (16 * h))⁻¹ := by
        rw [← pow_mul, show 20 * h = 16 * h + 4 * h by ring, pow_add, mul_comm 4 h]
        field_simp
    _ ≤ (D ^ 16)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))

/-! ### The kernel `N` -/

section Kernel

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- The order-`h` part `K^h_u = kE A h (𝓑_u f) f` of the kernel. -/
noncomputable def kH (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) (h : ℕ) : ∀ u, CodIdx n μ u → Pol n :=
  fun u => kE A h (bOp E Φ u (fFock E Φ T t)) (fFock E Φ T t)

/-- **The kernel `N` of (3.8)**: `N_u = -2 ∑_{h=1}^{D} ζ^{-h/2}/h! K^h_u`. -/
noncomputable def nK (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) : ∀ u, CodIdx n μ u → Pol n :=
  ∑ h ∈ Finset.Icc 1 (dD E), (-(2 * cS E h)) • kH E A Φ T t h

theorem nK_apply (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) (u : ℕ) :
    nK E A Φ T t u = ∑ h ∈ Finset.Icc 1 (dD E),
      (-(2 * cS E h)) • kE A h (bOp E Φ u (fFock E Φ T t)) (fFock E Φ T t) := by
  simp only [nK, Finset.sum_apply, Pi.smul_apply, kH]

theorem totalDegree_kH (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) (h u : ℕ) (q : CodIdx n μ u) :
    (kH E A Φ T t h u q).totalDegree ≤ 2 * dD E - u := by
  have hf := totalDegree_fFock E Φ T t
  by_cases hD : u ≤ dD E
  · exact (totalDegree_kE A h (fun q => totalDegree_bOp E Φ u hf q) hf q).trans (by omega)
  · simp only [kH]
    rw [bOp_eq_zero E Φ u hf (by omega), kE_zero]
    simp

theorem totalDegree_nK (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) (u : ℕ) (q : CodIdx n μ u) :
    (nK E A Φ T t u q).totalDegree ≤ 2 * dD E - u := by
  rw [nK_apply, Finset.sum_apply]
  exact totalDegree_finsetSum_le fun h _ =>
    (totalDegree_smul_le _ _).trans (totalDegree_kH E A Φ T t h u q)

theorem totalDegree_wFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) (u : ℕ) (q : CodIdx n μ u) :
    (wFock E Φ T u t q).totalDegree ≤ 2 * dD E - u := by
  have hf := totalDegree_fFock E Φ T t
  by_cases hD : u ≤ dD E
  · exact (totalDegree_mul _ _).trans (by have := totalDegree_bOp E Φ u hf q; omega)
  · simp only [wFock]
    rw [bOp_eq_zero E Φ u hf (by omega)]
    simp

/-- `ḟ = -∑_u 𝓑_u^* 𝓑_u f`, from the heat flow `EvHeatOp`. -/
theorem fDot_eq (hH : EvHeatOp) (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (hI : Intertwines E Φ) (T : ∀ s, VT n s) (t : ℝ) :
    fDot E Φ T t = -∑ u ∈ Finset.Icc 1 (2 * dD E), bAdj E Φ u (bOp E Φ u (fFock E Φ T t)) := by
  rw [fDot]
  congr 1
  calc ∑ s ∈ Finset.Icc 1 (dD E), cF E s • ev (heatOp E Φ s (heatZ E Φ T s t))
      = ∑ s ∈ Finset.Icc 1 (dD E), ∑ u ∈ Finset.Icc 1 (2 * dD E),
          cF E s • bAdj E Φ u (bOp E Φ u (ev (heatZ E Φ T s t))) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' := Finset.mem_Icc.mp hs
        rw [hH E n μ Φ hI s hs'.1 hs'.2, Finset.smul_sum]
    _ = ∑ u ∈ Finset.Icc 1 (2 * dD E), bAdj E Φ u (bOp E Φ u (fFock E Φ T t)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [fFock, bOp_sum, bAdj_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [bOp_smul, bAdj_smul]
        rfl

theorem sig_neg_left (A : HeatAlg n) (h : ℕ) (P Q : Pol n) : sig A h (-P) Q = -sig A h P Q := by
  simpa using sig_smul_left A h (-1) P Q

/-- **(3.8), the identity**: `Ṡ = sB(ḟ, f) + sB(f, ḟ) = ∑_u 𝓑_u^* N_u`. -/
theorem sDot_eq (hH : EvHeatOp) (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (hI : Intertwines E Φ) (hM : ModuleProp E A Φ) (T : ∀ s, VT n s) (t : ℝ) :
    sB E A (fDot E Φ T t) (fFock E Φ T t) + sB E A (fFock E Φ T t) (fDot E Φ T t) =
      ∑ u ∈ Finset.Icc 1 (2 * dD E), bAdj E Φ u (nK E A Φ T t u) := by
  set f := fFock E Φ T t
  have e1 : ∀ h, sig A h (fDot E Φ T t) f =
      -∑ u ∈ Finset.Icc 1 (2 * dD E), bAdj E Φ u (kE A h (bOp E Φ u f) f) := by
    intro h
    rw [fDot_eq hH E Φ hI T t, sig_neg_left, sig_sum_left']
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' := Finset.mem_Icc.mp hu
    exact sig_bAdj E A Φ u (hM u hu'.1 hu'.2) h _ _
  rw [sB_apply, sB_apply, ← Finset.sum_add_distrib]
  simp only [nK_apply, bAdj_sum, bAdj_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [sig_symm A h f, ← add_smul, e1, ← Finset.smul_sum, smul_neg, ← neg_smul]
  congr 1
  ring

/-- `‖N‖ ≤ ‖W‖/100`, from the kernel bound `sum_fockSq_kE_le`. -/
theorem norm_nK_le (E : ℕ) (hE : 1 ≤ E) (A : HeatAlg n)
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (t : ℝ) :
    ‖embG E (nK E A Φ T t)‖ ≤ ‖wH E Φ T t‖ / 100 := by
  set f := fFock E Φ T t
  have hf := totalDegree_fFock E Φ T t
  have hD : (20 : ℝ) ≤ (dD E : ℝ) := twenty_le_dD' hE
  set D : ℝ := (dD E : ℝ) with hDdef
  have hW := norm_embG_sq E (fun u => wFock E Φ T u t)
    (fun u q => totalDegree_wFock E Φ T t (u + 1) q)
  have hkh : ∀ h ∈ Finset.Icc 1 (dD E),
      ‖embG E (kH E A Φ T t h)‖ ≤ (17 * D ^ 3) ^ h * ‖wH E Φ T t‖ := by
    intro h hh
    have hh' := Finset.mem_Icc.mp hh
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, wH, hW,
      norm_embG_sq E _ (fun u q => totalDegree_kH E A Φ T t h (u + 1) q), Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have hu : (u : ℕ) + 1 ≤ 2 * dD E := u.isLt
    have hk := sum_fockSq_kE_le A (u + 1) h (dD E) (bOp E Φ (u + 1) f) f hh'.2
      (fun q => (totalDegree_bOp E Φ (u + 1) hf q).trans (Nat.sub_le _ _)) hf
    refine hk.trans ?_
    have hx : ((((u : ℕ) + 1 : ℕ) : ℝ) + 1) ≤ 3 * D := by
      have : (((u : ℕ) + 1 : ℕ) : ℝ) ≤ 2 * D := by rw [hDdef]; exact_mod_cast hu
      linarith
    have hc := kconst_le (by linarith : (1 : ℝ) ≤ D) (by positivity) hx h
    rw [← hDdef]
    refine mul_le_mul hc (le_of_eq ?_) (Finset.sum_nonneg fun q _ => fockSq_nonneg _)
      (by positivity)
    exact Finset.sum_congr rfl fun q _ => by rw [mul_comm]; rfl
  have hsum : embG E (nK E A Φ T t) =
      ∑ h ∈ Finset.Icc 1 (dD E), (-(2 * cS E h)) • embG E (kH E A Φ T t h) := by
    change embGL E (nK E A Φ T t) = _
    rw [nK, map_sum]
    simp only [map_smul]
    rfl
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ h ∈ Finset.Icc 1 (dD E), ‖(-(2 * cS E h)) • embG E (kH E A Φ T t h)‖
      ≤ ∑ h ∈ Finset.Icc 1 (dD E), 2 * (D ^ 16)⁻¹ * ‖wH E Φ T t‖ := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hh' := Finset.mem_Icc.mp hh
        have hc : 0 ≤ cS E h := by unfold cS; positivity
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        calc 2 * cS E h * ‖embG E (kH E A Φ T t h)‖
            ≤ 2 * cS E h * ((17 * D ^ 3) ^ h * ‖wH E Φ T t‖) :=
              mul_le_mul_of_nonneg_left (hkh h hh) (by positivity)
          _ = 2 * (cS E h * (17 * D ^ 3) ^ h) * ‖wH E Φ T t‖ := by ring
          _ ≤ 2 * (D ^ 16)⁻¹ * ‖wH E Φ T t‖ := by
              gcongr
              exact coeff_le' (by linarith) hh'.1
    _ = D * (2 * (D ^ 16)⁻¹) * ‖wH E Φ T t‖ := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, ← hDdef]
        ring
    _ ≤ ‖wH E Φ T t‖ / 100 := by
        have h1 : D * (2 * (D ^ 16)⁻¹) ≤ 1 / 100 := by
          have hD0 : 0 < D := by linarith
          have h15 : (20 : ℝ) ^ 15 ≤ D ^ 15 := pow_le_pow_left₀ (by norm_num) hD 15
          rw [show D ^ 16 = D * D ^ 15 by ring]
          field_simp
          nlinarith
        have := norm_nonneg (wH E Φ T t)
        nlinarith

end Kernel

end CommunicationComplexity.SubpolyRank.Heat.Shared

namespace CommunicationComplexity.SubpolyRank.Heat

open Shared

/-- **(3.8)** from the heat flow `EvHeatOp` (the milestone-0 report's F15): under the
intertwining hypothesis and the module property (3.2), `Ṡ = 𝓑^* N` with `‖N‖ ≤ ‖W‖/100`,
`N = embG (nK …)`. The identity `Ṡ = ∑_u 𝓑_u^* N_u` (`Shared.sDot_eq`, built on
`Shared.sig_bAdj`) and the bound (`Shared.norm_nK_le`, built on `Shared.sum_fockSq_kE_le`) are
proved. -/
theorem sharedStep_of_evHeatOp (hH : EvHeatOp) : SharedStep := by
  intro E hE n A μ _ Φ hI hM T
  refine ⟨fun t => embG E (nK E A Φ T t), fun t => ⟨?_, norm_nK_le E hE A Φ T t⟩⟩
  have hd := hasDerivAt_sH E A Φ T t
  rw [sDot_eq hH E A Φ hI hM T t] at hd
  rw [adjoint_bH_embG E Φ _ (fun u q => totalDegree_nK E A Φ T t (u + 1) q)]
  exact hd

end CommunicationComplexity.SubpolyRank.Heat

namespace CommunicationComplexity.SubpolyRank.Heat

/-- **(3.8)** (source lines 388–414; milestone-0 report F23): under the intertwining
hypothesis and the module property (3.2), `Ṡ = 𝓑^* N` with `‖N‖ ≤ ‖W‖/100`. -/
theorem sharedStep : SharedStep := sharedStep_of_evHeatOp Shared.evHeatOp

end CommunicationComplexity.SubpolyRank.Heat
