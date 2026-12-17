import CommunicationComplexity.Bounds.SubpolyRank.Heat.SharedAlg

/-!
# The time derivative of `S` and the adjoint of `𝓑` in coordinates

Analytic and bookkeeping inputs to (3.8) (Luo, §3.3, source lines 388–405):

* `hasDerivAt_embH_bilin`: the derivative of `t ↦ B(F(t), F(t))` in normalized coordinates for a
  bilinear `B` and a curve `F(t) = ∑_i φ_i(t) p_i` with differentiable coefficients.
* `hasDerivAt_sH`: `Ṡ = sB(ḟ, f) + sB(f, ḟ)` where `S = sB(f, f)` and
  `ḟ = -∑_s ζ^{s/2}/s! ⟨A_s Z_s, g^{⊗s}⟩` (`fDot`), from `Ż_s = -A_s Z_s` (`hasDerivAt_heatZ`,
  `Heat/Common.lean`).
* `fock_bAdj`: `∑_q ⟨K_q, (𝓑_u p)_q⟩ = ⟨𝓑_u^* K, p⟩` in the Fock form, so `bAdj` of
  `Heat/SharedAlg.lean` is the adjoint (3.5) of `𝓑_u`.
* `adjoint_bH_embG` (line 405, "no adjoint truncation occurs"): if each component `K_u` has
  degree at most `2D - u`, then `bH^†(embG K) = embH(∑_{u=1}^{2D} 𝓑_u^* K_u)`.
* Linearity of `𝓑_u^*`, `embG`; degree bounds for `emul`, `dopt`, `kE`. The linearity and the
  degree bound of `𝓑_u` (`bOp_sum`, `totalDegree_bOp`), the coordinate pairings `inner_embH_left`
  and `inner_embG`, and `sum_fin_succ_eq_Icc` are in `Heat/Common.lean`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Shared

open MvPolynomial Finset
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### Time derivatives -/

section Deriv

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- `embH` as a linear map. -/
noncomputable def embHL (E : ℕ) : Pol n →ₗ[ℝ] EuclideanSpace ℝ (HIdx E n) where
  toFun := embH E
  map_add' := embH_add E
  map_smul' := embH_smul E

/-- The derivative of `t ↦ B(F(t), F(t))` in normalized coordinates, for a bilinear `B` and a
curve `F(t) = ∑_i φ_i(t) p_i` with differentiable coefficients. -/
theorem hasDerivAt_embH_bilin (E : ℕ) (B : Pol n →ₗ[ℝ] Pol n →ₗ[ℝ] Pol n) {ι : Type*}
    (I : Finset ι) (φ : ι → ℝ → ℝ) (φ' : ι → ℝ) (p : ι → Pol n) (t : ℝ)
    (hφ : ∀ i ∈ I, HasDerivAt (φ i) (φ' i) t) :
    HasDerivAt (fun t => embH E (B (∑ i ∈ I, φ i t • p i) (∑ i ∈ I, φ i t • p i)))
      (embH E (B (∑ i ∈ I, φ' i • p i) (∑ i ∈ I, φ i t • p i) +
        B (∑ i ∈ I, φ i t • p i) (∑ i ∈ I, φ' i • p i))) t := by
  have e : ∀ (a b : ι → ℝ), embH E (B (∑ i ∈ I, a i • p i) (∑ i ∈ I, b i • p i)) =
      ∑ i ∈ I, ∑ j ∈ I, (a i * b j) • embH E (B (p i) (p j)) := by
    intro a b
    change embHL E (B (∑ i ∈ I, a i • p i) (∑ i ∈ I, b i • p i)) = _
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [mul_comm (b j)]; rfl
  have hd : HasDerivAt (fun t => ∑ i ∈ I, ∑ j ∈ I, (φ i t * φ j t) • embH E (B (p i) (p j)))
      (∑ i ∈ I, ∑ j ∈ I, (φ' i * φ j t + φ i t * φ' j) • embH E (B (p i) (p j))) t := by
    have := HasDerivAt.sum (u := I) fun i hi => HasDerivAt.sum (u := I) fun j hj =>
      ((hφ i hi).mul (hφ j hj)).smul_const (embH E (B (p i) (p j)))
    convert this using 1
    funext t
    simp [Finset.sum_apply]
  convert hd using 1
  · funext t
    exact e (fun i => φ i t) (fun i => φ i t)
  · rw [embH_add, e, e, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [add_smul]

end Deriv

/-! ### The adjoint of `𝓑` in coordinates -/

section Coords

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- `∑_q ⟨K_q, (𝓑_u p)_q⟩ = ⟨𝓑_u^* K, p⟩` in the Fock form: (3.5) is the adjoint of `𝓑_u`. -/
theorem fock_bAdj (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ)
    (K : CodIdx n μ u → Pol n) (p : Pol n) :
    ∑ q, fock (K q) (bOp E Φ u p q) = fock (bAdj E Φ u K) p := by
  simp only [bOp, bAdj, ins, phiAdj, fock_smul_right, fock_smul_left, fock_sum_right,
    fock_sum_left, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun q _ => ?_
  rw [← fock_gw_mul, mul_smul_comm, fock_smul_left]

/-- **`𝓑^*` in coordinates** (source line 405, "no adjoint truncation occurs"): if each
component `K_u` (`1 ≤ u ≤ 2D`) has degree at most `2D - u`, the adjoint of `bH` maps the
coordinates of `K` to those of `∑_u 𝓑_u^* K_u`. -/
theorem adjoint_bH_embG (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (K : ∀ u, CodIdx n μ u → Pol n)
    (hK : ∀ u : Fin (2 * dD E), ∀ q, (K (u + 1) q).totalDegree ≤ 2 * dD E - (u + 1)) :
    ContinuousLinearMap.adjoint (bH E Φ) (embG E K) =
      embH E (∑ u ∈ Finset.Icc 1 (2 * dD E), bAdj E Φ u (K u)) := by
  refine ext_inner_right ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, bH_apply, inner_embG E K _ hK, inner_embH_left,
    fock_sum_left, ← sum_fin_succ_eq_Icc]
  exact Finset.sum_congr rfl fun u _ => fock_bAdj E Φ (u + 1) (K (u + 1)) (unembH E x)

end Coords

/-! ### Linearity and degrees -/

section Lin

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- `𝓑_u` as a linear map. -/
noncomputable def bOpL (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) :
    Pol n →ₗ[ℝ] (CodIdx n μ u → Pol n) where
  toFun := bOp E Φ u
  map_add' := bOp_add E Φ u
  map_smul' := bOp_smul E Φ u

theorem phiAdj_add {ν : Type} [Fintype ν] {u : ℕ} (F : VT n u →L[ℝ] Cod n ν u)
    (G G' : ν × (Fin u → Option (Fin n)) → Pol n) :
    phiAdj F (G + G') = phiAdj F G + phiAdj F G' := by
  funext ρ
  simp only [phiAdj, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem phiAdj_smul {ν : Type} [Fintype ν] {u : ℕ} (F : VT n u →L[ℝ] Cod n ν u) (c : ℝ)
    (G : ν × (Fin u → Option (Fin n)) → Pol n) :
    phiAdj F (c • G) = c • phiAdj F G := by
  funext ρ
  simp only [phiAdj, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => smul_comm _ _ _

/-- `𝓑_u^*` as a linear map. -/
noncomputable def bAdjL (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) :
    (CodIdx n μ u → Pol n) →ₗ[ℝ] Pol n where
  toFun := bAdj E Φ u
  map_add' G G' := by simp only [bAdj, phiAdj_add, ins_add, smul_add]
  map_smul' c G := by
    simp only [bAdj, phiAdj_smul, ins_smul, RingHom.id_apply]
    exact smul_comm _ _ _

theorem bAdj_sum (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) {ι : Type*}
    (s : Finset ι) (G : ι → CodIdx n μ u → Pol n) :
    bAdj E Φ u (∑ i ∈ s, G i) = ∑ i ∈ s, bAdj E Φ u (G i) :=
  map_sum (bAdjL E Φ u) G s

theorem bAdj_smul (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) (c : ℝ)
    (G : CodIdx n μ u → Pol n) : bAdj E Φ u (c • G) = c • bAdj E Φ u G :=
  map_smul (bAdjL E Φ u) c G

theorem bOp_eq_zero (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) {p : Pol n}
    {d : ℕ} (hp : p.totalDegree ≤ d) (hd : d < u) : bOp E Φ u p = 0 := by
  funext q
  simp [bOp, dw_eq_zero_of_lt hp hd]

end Lin

section KDeg

variable {ν : Type} [Fintype ν] {u : ℕ}

omit [Fintype ν] in
theorem totalDegree_emul (A : HeatAlg n) (k : Fin u → Option (Fin n))
    {G : ν × (Fin u → Option (Fin n)) → Pol n} {a : ℕ} (hG : ∀ q, (G q).totalDegree ≤ a)
    (q : ν × (Fin u → Option (Fin n))) : (emul A k G q).totalDegree ≤ a :=
  totalDegree_finsetSum_le fun _ _ => (totalDegree_smul_le _ _).trans (hG _)

theorem totalDegree_dopt : ∀ {u : ℕ} (k : Fin u → Option (Fin n)) {Q : Pol n} {b : ℕ},
    Q.totalDegree ≤ b → (dopt k Q).totalDegree ≤ b
  | 0, _, _, _, hQ => hQ
  | _ + 1, k, Q, b, hQ => by
    rw [dopt]
    refine totalDegree_dopt _ ?_
    split
    · exact hQ
    · exact (totalDegree_pderiv_le _ _).trans hQ

omit [Fintype ν] in
theorem totalDegree_kE (A : HeatAlg n) (h : ℕ) {G : ν × (Fin u → Option (Fin n)) → Pol n}
    {Q : Pol n} {a b : ℕ} (hG : ∀ q, (G q).totalDegree ≤ a) (hQ : Q.totalDegree ≤ b)
    (q : ν × (Fin u → Option (Fin n))) : (kE A h G Q q).totalDegree ≤ a + b := by
  refine totalDegree_finsetSum_le fun k _ => (totalDegree_smul_le _ _).trans ?_
  exact (totalDegree_sig A _ (totalDegree_emul A k hG q) (totalDegree_dopt k hQ)).trans
    (Nat.sub_le _ _)

omit [Fintype ν] in
theorem kE_zero (A : HeatAlg n) (h : ℕ) (Q : Pol n) :
    kE A h (0 : ν × (Fin u → Option (Fin n)) → Pol n) Q = 0 := by
  funext q
  simp [kE, emul, sig_zero_left]

end KDeg

/-- `‖embG K‖² = ∑_u ∑_q ‖K_u(q)‖²` when the degrees fit. -/
theorem norm_embG_sq {μ : ℕ → Type} [∀ u, Fintype (μ u)] (E : ℕ)
    (K : ∀ u, CodIdx n μ u → Pol n)
    (hK : ∀ u : Fin (2 * dD E), ∀ q, (K (u + 1) q).totalDegree ≤ 2 * dD E - (u + 1)) :
    ‖embG E K‖ ^ 2 = ∑ u : Fin (2 * dD E), ∑ q, fockSq (K (u + 1) q) := by
  rw [← real_inner_self_eq_norm_sq, inner_embG E K K hK]
  rfl

/-- `embG` as a linear map. -/
noncomputable def embGL {μ : ℕ → Type} [∀ u, Fintype (μ u)] (E : ℕ) :
    (∀ u, CodIdx n μ u → Pol n) →ₗ[ℝ] EuclideanSpace ℝ (GIdx E n μ) where
  toFun := embG E
  map_add' := embG_add E
  map_smul' := embG_smul E

/-! ### `S` as a quadratic form in `f` and its derivative -/

section SDeriv

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- `ζ^{s/2}/s!`, the weight of `Z_s` in `f`. -/
noncomputable def cF (E s : ℕ) : ℝ := (dD E : ℝ) ^ (20 * s) / s.factorial

/-- `ζ^{-h/2}/h!`, the weight of `Σ_h` in `S`. -/
noncomputable def cS (E h : ℕ) : ℝ := ((dD E : ℝ) ^ (20 * h) * h.factorial)⁻¹

/-- `Σ_h` as a bilinear map. -/
noncomputable def sigB (A : HeatAlg n) (h : ℕ) : Pol n →ₗ[ℝ] Pol n →ₗ[ℝ] Pol n :=
  LinearMap.mk₂ ℝ (sig A h) (sig_add_left A h) (sig_smul_left A h) (sig_add_right A h)
    (sig_smul_right A h)

/-- `(P, Q) ↦ ∑_{h=1}^{D} ζ^{-h/2}/h! Σ_h(P, Q)`, so that `S = sB(f, f)`. -/
noncomputable def sB (E : ℕ) (A : HeatAlg n) : Pol n →ₗ[ℝ] Pol n →ₗ[ℝ] Pol n :=
  ∑ h ∈ Finset.Icc 1 (dD E), cS E h • sigB A h

theorem sB_apply (E : ℕ) (A : HeatAlg n) (P Q : Pol n) :
    sB E A P Q = ∑ h ∈ Finset.Icc 1 (dD E), cS E h • sig A h P Q := by
  simp only [sB, LinearMap.sum_apply, LinearMap.smul_apply, sigB, LinearMap.mk₂_apply]

/-- The index set `{(s, κ) : 1 ≤ s ≤ D, κ ∈ [n]^s}` of the coefficients of `f`. -/
noncomputable def fIdx (E n : ℕ) : Finset (Σ s : ℕ, Fin s → Fin n) :=
  (Finset.Icc 1 (dD E)).sigma fun _ => Finset.univ

theorem fFock_eq_sum (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : fFock E Φ T t = ∑ i ∈ fIdx E n, (cF E i.1 * heatZ E Φ T i.1 t i.2) • gw i.2 := by
  rw [fIdx, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ev, Finset.smul_sum]
  exact Finset.sum_congr rfl fun κ _ => by rw [smul_smul]; rfl

theorem sH_eq (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) : sH E A Φ T = fun t =>
      embH E (sB E A (∑ i ∈ fIdx E n, (cF E i.1 * heatZ E Φ T i.1 t i.2) • gw i.2)
        (∑ i ∈ fIdx E n, (cF E i.1 * heatZ E Φ T i.1 t i.2) • gw i.2)) := by
  funext t
  rw [sH, sFock_eq, sB_apply, ← fFock_eq_sum]
  rfl

/-- `ḟ = -∑_s ζ^{s/2}/s! ⟨A_s Z_s, g^{⊗s}⟩`. -/
noncomputable def fDot (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : Pol n :=
  -∑ s ∈ Finset.Icc 1 (dD E), cF E s • ev (heatOp E Φ s (heatZ E Φ T s t))

theorem fDot_eq_sum (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : fDot E Φ T t = ∑ i ∈ fIdx E n,
      (cF E i.1 * (-heatOp E Φ i.1 (heatZ E Φ T i.1 t)) i.2) • gw i.2 := by
  rw [fIdx, Finset.sum_sigma, fDot, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ev, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [smul_smul, PiLp.neg_apply, mul_neg, neg_smul]

/-- **The derivative of `S`**: `Ṡ = sB(ḟ, f) + sB(f, ḟ)` in coordinates. -/
theorem hasDerivAt_sH (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) :
    HasDerivAt (sH E A Φ T) (embH E (sB E A (fDot E Φ T t) (fFock E Φ T t) +
      sB E A (fFock E Φ T t) (fDot E Φ T t))) t := by
  rw [sH_eq, fDot_eq_sum, fFock_eq_sum]
  refine hasDerivAt_embH_bilin E (sB E A) (fIdx E n) _ _ (fun i => gw i.2) t fun i _ => ?_
  have h := (EuclideanSpace.proj i.2 : VT n i.1 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_heatZ E Φ T i.1 t)
  exact h.const_mul (cF E i.1)

end SDeriv

end CommunicationComplexity.SubpolyRank.Heat.Shared
