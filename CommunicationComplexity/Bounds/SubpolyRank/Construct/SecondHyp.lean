import CommunicationComplexity.Bounds.SubpolyRank.Construct.SecondFit
import CommunicationComplexity.Bounds.SubpolyRank.Reduction

/-!
# Hypothesis (ii) of Proposition 3.1 on a good cycle (`SecondHyp`)

Luo §4.6, lines 815–827: at a qualified column whose cycle is good (the new minimal fit `wnew`
moves by at most `η a` from the current fit `wcur`, `a = ‖wcur‖`), hypothesis (ii) of
Proposition 3.1 holds for the limiting maps `Φ_u = (R̄_u ⊗ I) 𝒜_u` (`phiMap base Rb`) and the
tensors `T_s = Δ_s W` of the cycle (`cycT`):

  `∃ v, ‖v‖ ≤ 1 ∧ ⟨v, T_1⟩ = 1 ∧ ‖Φ_1 v‖ ≤ 3η`.

The vector is `v = dvec ψ`, the damped restriction of `ψ = wcur / a` to the base monomials of
grade at most `g₀` (line 815). Then
* `‖v‖ ≤ ‖ψ‖ = 1`, since the damping is at most one (`norm_dvec_le_one`);
* `⟨v, T_1⟩ = ⟨ψ, W⟩ = 1` by the sign identity (4.3) (`pairing_eq`; `W` lives on the base
  monomials of grade at most `G_{j-1} ≤ g₀`);
* `‖Φ_1 v‖ ≤ η/4 + η ≤ 3η` (`norm_phiMap_one_le`): the limiting `R̄_1` kills the limiting moment
  evaluations (`LimitRel`), so `R̄_1 ⊗ I` kills the entries of `𝒜_1` computed from the
  coefficients of `wnew / a`, a combination of evaluations at the limiting points `p + q`
  (`norm_tensIdL_anaM_le`). What remains is the entrywise difference between those entries for
  `ψ` restricted to `V` and for `wnew / a`. The part coming from `ψ - wnew / a` has norm at most
  `η/4`. The part coming from the base monomials of grade above `g₀` (degree above `D⁸/100`) has
  norm at most `4^{-D⁸/100} ≤ η` (`norm_split_le`, `inv_four_pow_le_eta`).

The paper gets `2η` for the same vector (milestone-0 report F38). The cruder fiber count of
`sum_fiber_le` gives `5η/4` here, within the `3η` that (ii) asks.

The proof uses only these hypotheses: grades at least one, base grades at most `G_{j-1}`,
`base ⊆ old`, `room ∩ old = ∅`, the interpolation identities of `wprev`, the minimal fit `wcur`,
`LocRel`, the first and fourth clauses of `LimitRel` (`‖R̄_1‖ ≤ 1` and the annihilation of the
moment evaluations), the fact that `wnew` lies in the span of the new evaluations, qualification
and goodness; and `E ≥ 1`, which holds for `r ≥ kThreshold c_*` (`two_le_kFloor`, Milestone 1).
-/

namespace CommunicationComplexity.SubpolyRank.Construct

universe u v

open Heat Finset
open scoped InnerProductSpace

namespace Second

variable {τ : Type} [Fintype τ] [DecidableEq τ]

theorem sum_sub_sq_eq_norm_transfer {gr : τ → ℕ} {S Z : Finset τ} {b G : ℕ}
    (w : EuclideanSpace ℝ (Mon gr S b)) (w' : EuclideanSpace ℝ (Mon gr Z G)) :
    ∑ μ ∈ monSet gr Z G, (ext0 w μ - ext0 w' μ) ^ 2 = ‖transfer w - w'‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort (monSet gr Z G)]
  refine sum_congr rfl fun m _ => ?_
  rw [PiLp.sub_apply, transfer_apply, ext0_of_mem w' m]

/-- `∑_{μ ∈ T} (w_μ / ‖w‖)² = 1` for any set of monomials `T` containing those of `w`. -/
theorem sum_ext0_div_sq {gr : τ → ℕ} {S : Finset τ} {b : ℕ} (w : EuclideanSpace ℝ (Mon gr S b))
    (hw : 0 < ‖w‖) {T : Finset (τ → ℕ)} (hT : monSet gr S b ⊆ T) :
    ∑ μ ∈ T, (ext0 w μ / ‖w‖) ^ 2 = 1 := by
  simp only [div_pow]
  rw [← sum_div, sum_ext0_sq_of_subset w hT, div_self (by positivity)]

/-- `‖v‖ ≤ 1` for the damped restriction `v` of `ψ = w / ‖w‖`. -/
theorem norm_dvec_le_one (gr : τ → ℕ) (base old : Finset τ) (g G : ℕ)
    (w : EuclideanSpace ℝ (Mon gr old G)) (hw : 0 < ‖w‖)
    (hsub : monSet gr base g ⊆ monSet gr old G) :
    ‖dvec gr base g (fun μ => ext0 w μ / ‖w‖)‖ ≤ 1 := by
  have h1 := norm_dvec_sq_le gr base g (fun μ => ext0 w μ / ‖w‖)
  have h2 : ∑ μ ∈ monSet gr base g, (ext0 w μ / ‖w‖) ^ 2 ≤ 1 := by
    calc ∑ μ ∈ monSet gr base g, (ext0 w μ / ‖w‖) ^ 2
        ≤ ∑ μ ∈ monSet gr old G, (ext0 w μ / ‖w‖) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = 1 := sum_ext0_div_sq w hw subset_rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
    (by simpa using h1.trans h2)

/-- **`‖Φ_1 v‖ ≤ 3η`** (§4.6, lines 816–827), for the damped restriction `v` of `wcur / a`. -/
theorem norm_phiMap_one_le {X : Type*} [Fintype X] (E G Gp : ℕ) (hE : 1 ≤ E)
    (hg0 : g0 E G = nZero E * Gp) (gr : τ → ℕ) (base old room : Finset τ) (loc : ℕ → Finset τ)
    (hgr : ∀ v, 1 ≤ gr v) (hbaseG : ∀ v ∈ base, gr v ≤ Gp) (hbo : base ⊆ old)
    (hdis : Disjoint room old) (hloc : LocRel E base room loc) (Rb : RbT gr E G loc)
    (hR1 : ‖Rb 1‖ ≤ 1) (z : X → EuclideanSpace ℝ τ)
    (hk1 : ∀ i, Rb 1 (momEvalV gr (loc (peu E 1)) (pbu E G 1) (mw 1) (z i)) = 0)
    (wcur : EuclideanSpace ℝ (Mon gr old G)) (wnew : EuclideanSpace ℝ (Mon gr (old ∪ room) G))
    (hnew : wnew ∈ Submodule.span ℝ (Set.range fun i => evalV gr (old ∪ room) G (z i)))
    (ha : 0 < ‖wcur‖) (hgood : ‖transfer wcur - wnew‖ ≤ eta E * ‖wcur‖) :
    ‖phiMap base Rb 1 (dvec gr base (g0 E G) (fun μ => ext0 wcur μ / ‖wcur‖))‖ ≤ 3 * eta E := by
  have hη : 0 ≤ eta E := by
    unfold eta lL
    have := Param.rR_pos hE
    positivity
  have hS : loc (peu E 1) ⊆ base ∪ room := by
    have hle := peu_one_le E
    have h1 := loc_subset hloc.2.1 (pemax E - peu E 1) (peu E 1) (by omega)
    rw [show peu E 1 + (pemax E - peu E 1) = pemax E by omega] at h1
    exact h1.trans hloc.2.2
  -- every monomial reached by `𝒜_1` is a monomial of the new fit
  have hmaps : ∀ q : Mon gr (loc (peu E 1)) (pbu E G 1) × (Fin 1 → Option (Fin (nV gr base E G))),
      phq gr base (g0 E G) q ∈ monSet gr (old ∪ room) G := by
    intro q
    have hm := mem_monSet_iff.mp q.1.2
    refine mem_monSet_of hgr (fun i hi => ?_) ?_ ?_
    · have h1 : q.1.1 i = 0 := hm.1 i fun h => by
        rcases mem_union.mp (hS h) with h' | h'
        · exact hi (mem_union_left _ (hbo h'))
        · exact hi (mem_union_right _ h')
      have h2 : omon gr base (g0 E G) (q.2 0) i = 0 :=
        omon_eq_zero_off gr base _ _ fun h => hi (mem_union_left _ (hbo h))
      simp only [phq, Pi.add_apply, h1, h2]
    · unfold phq
      rw [mdeg_add]
      have := hm.2.2.1
      omega
    · unfold phq
      rw [mgrade_add]
      have h1 := hm.2.2.2
      have h2 := mgrade_omon_le gr base (g0 E G) (q.2 0)
      have h3 := pbu_add_g0_le hE G
      omega
  -- `(R̄_1 ⊗ I)` kills the entries computed from `wnew / a`
  have hw' : ‖wcur‖⁻¹ • wnew ∈ Submodule.span ℝ (Set.range fun i =>
      evalV gr (old ∪ room) G (z i)) :=
    Submodule.smul_mem _ _ hnew
  refine (norm_tensIdL_anaM_le gr base (g0 E G) (loc (peu E 1)) (pbu E G 1) (mw 1) (Rb 1) hR1 z
    hk1 (‖wcur‖⁻¹ • wnew) hw' hmaps (fun μ => ext0 wcur μ / ‖wcur‖)).trans ?_
  have hsplit := norm_split_le gr base (g0 E G) (loc (peu E 1)) (pbu E G 1) mw_one_pos.le
    mw_one_le hmaps (fun μ hμ => mdeg_pos_of_mem hμ) (fun μ => ext0 wcur μ / ‖wcur‖)
    (ext0 (‖wcur‖⁻¹ • wnew)) hη (nZero E) ?_ ?_ ?_
  · refine hsplit.trans ?_
    have := inv_four_pow_le_eta hE
    linarith
  · -- the change of the fit is at most `η`
    have e1 : ∀ μ ∈ monSet gr (old ∪ room) G,
        (ext0 wcur μ / ‖wcur‖ - ext0 (‖wcur‖⁻¹ • wnew) μ) ^ 2 =
          (ext0 wcur μ - ext0 wnew μ) ^ 2 / ‖wcur‖ ^ 2 := by
      intro μ _
      rw [ext0_smul]
      field_simp
    rw [sum_congr rfl e1, ← sum_div, sum_sub_sq_eq_norm_transfer, div_le_iff₀ (by positivity)]
    calc ‖transfer wcur - wnew‖ ^ 2 ≤ (eta E * ‖wcur‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hgood 2
      _ = eta E ^ 2 * ‖wcur‖ ^ 2 := by ring
  · -- `‖ψ‖ = 1`
    exact (sum_ext0_div_sq wcur ha (monSet_mono subset_union_left le_rfl)).le
  · -- a monomial of `ψ` outside `V` has grade above `g₀`, hence degree above `D⁸/100`
    intro q hnot hne
    have hne' : ext0 wcur (phq gr base (g0 E G) q) ≠ 0 := fun h => hne (by simp [h])
    have hmem : phq gr base (g0 E G) q ∈ monSet gr old G := by
      by_contra h
      exact hne' (ext0_of_not_mem wcur h)
    have hsupp : ∀ i, i ∉ base → phq gr base (g0 E G) q i = 0 := by
      intro i hi
      by_cases hio : i ∈ old
      · have hir : i ∉ room := fun h => Finset.disjoint_left.mp hdis h hio
        have h1 : q.1.1 i = 0 := (mem_monSet_iff.mp q.1.2).1 i fun h => by
          rcases mem_union.mp (hS h) with h' | h'
          · exact hi h'
          · exact hir h'
        have h2 := omon_eq_zero_off gr base (g0 E G) (q.2 0) hi
        simp only [phq, Pi.add_apply, h1, h2]
      · exact (mem_monSet_iff.mp hmem).1 i hio
    have hpos := mdeg_pos_of_mem hmem
    have hgrade : nZero E * Gp < mgrade gr (phq gr base (g0 E G) q) := by
      rw [← hg0]
      by_contra hle
      exact hnot (mem_monSet_of hgr hsupp hpos (not_lt.mp hle))
    have hbound := mgrade_le_of_support hbaseG hsupp
    have hlt : nZero E * Gp < mdeg (phq gr base (g0 E G) q) * Gp := by
      rw [mul_comm (mdeg _)]
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt

/-- **(ii) on a good cycle**, with the hypotheses that the proof uses. -/
theorem condII_of_good (cs : ℝ) (r jp : ℕ) (hE : 1 ≤ pE cs r)
    {X : Type*} [Fintype X] {Yt : Type*} (F : X → Yt → ℝ) (gr : τ → ℕ)
    (base old room : Finset τ) (p q : X → EuclideanSpace ℝ τ) (loc : ℕ → Finset τ) (x : X)
    (y : Yt) (wprev : EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (wcur : EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1))))
    (wnew : EuclideanSpace ℝ (Mon gr (old ∪ room) (pG cs r (jp + 1))))
    (Rb : RbT gr (pE cs r) (pG cs r (jp + 1)) loc) (Pb : PbT gr (pE cs r) (pG cs r (jp + 1)) loc)
    (hgr : ∀ v, 1 ≤ gr v) (hbaseG : ∀ v ∈ base, gr v ≤ pG cs r jp) (hbo : base ⊆ old)
    (hdis : Disjoint room old)
    (hprev : ∀ i, ⟪wprev, evalV gr base (pG cs r jp) (stageZ (ph cs r) (pt cs r jp) p x i)⟫_ℝ =
      stageTgt (pγ cs r) (pt cs r jp) (pE cs r) F x y i)
    (hcur : IsMinFit gr old (pG cs r (jp + 1)) (stageZ (ph cs r) (pt cs r (jp + 1)) p x)
      (stageTgt (pγ cs r) (pt cs r (jp + 1)) (pE cs r) F x y) wcur)
    (hloc : LocRel (pE cs r) base room loc)
    (hlim : LimitRel base (ph cs r) (pt cs r (jp + 1)) (p + q) x Rb Pb)
    (hnew : wnew ∈ Submodule.span ℝ (Set.range fun i =>
      evalV gr (old ∪ room) (pG cs r (jp + 1)) (stageZ (ph cs r) (pt cs r (jp + 1)) (p + q) x i)))
    (hQ : Qualified cs r ‖wcur‖ ‖wprev‖)
    (hgood : ‖transfer wcur - wnew‖ ≤ eta (pE cs r) * ‖wcur‖) :
    CondII (pE cs r) (phiMap base Rb) (cycT gr base cs r jp wprev wcur) := by
  have hg0 : g0 (pE cs r) (pG cs r (jp + 1)) = nZero (pE cs r) * pG cs r jp := by
    rw [pG_succ]
    exact g0_eq _ _ hE
  have hGp_le : pG cs r jp ≤ g0 (pE cs r) (pG cs r (jp + 1)) := by
    rw [hg0]
    exact Nat.le_mul_of_pos_left _ (one_le_nZero hE)
  have hg0_le : g0 (pE cs r) (pG cs r (jp + 1)) ≤ pG cs r (jp + 1) := by
    have := g0_le hE (pG cs r (jp + 1))
    omega
  have hsub1 := monSet_mono (gr := gr) (subset_refl base) hGp_le
  have hsub2 := monSet_mono (gr := gr) hbo hg0_le
  have ha : 0 < ‖wcur‖ := by
    have hT : 0 < pT cs r := by
      unfold pT
      have := Param.rR_pos hE
      positivity
    exact (inv_pos.mpr hT).trans_le hQ.1
  have hT1 : cycT gr base cs r jp wprev wcur 1 =
      tensT gr base (g0 (pE cs r) (pG cs r (jp + 1))) (wPoly gr base cs r jp wprev ‖wcur‖) 1 := by
    unfold cycT
    rw [ite_eq_left hQ]
  refine ⟨dvec gr base (g0 (pE cs r) (pG cs r (jp + 1))) (fun μ => ext0 wcur μ / ‖wcur‖),
    norm_dvec_le_one gr base old _ _ wcur ha hsub2, ?_, ?_⟩
  · -- `⟨v, T_1⟩ = 1`
    rw [hT1, inner_dvec_tensT, ← sum_subset hsub1]
    · have hpt := pt_succ cs r jp hE
      exact pairing_eq gr base old (pG cs r jp) (pG cs r (jp + 1)) (pE cs r) (rR (pE cs r))
        (ph cs r) (pt cs r (jp + 1)) (pγ cs r) (Param.rR_pos hE) (pt_pos hE _).ne' F p x y wprev
        wcur (hsub1.trans hsub2) (fun i => by rw [← hpt]; exact hprev i) hcur ha
    · intro μ _ hμ
      simp [wPoly, hμ]
  · -- `‖Φ_1 v‖ ≤ 3η`
    obtain ⟨hRb, -, -, hkill, -⟩ := hlim
    have hD : 1 ≤ 2 * dD (pE cs r) := by
      unfold dD
      omega
    exact norm_phiMap_one_le (pE cs r) (pG cs r (jp + 1)) (pG cs r jp) hE hg0 gr base old room
      loc hgr hbaseG hbo hdis hloc Rb (hRb 1 le_rfl hD).2 _ (hkill 1 le_rfl hD) wcur wnew hnew ha
      hgood

end Second

/-- **Hypothesis (ii) on a good cycle** (Luo §4.6, lines 815–827): `SecondHyp`, proved. At a
qualified column whose new minimal fit moves by at most `η a`, the damped restriction of
`wcur / a` to `V` witnesses (ii) for the limiting maps `Φ_u = (R̄_u ⊗ I) 𝒜_u`. The regime is
`c_* ≤ 1` and `r ≥ kThreshold c_*`, used only for `E ≥ 1` (`two_le_kFloor`); the numerical
bound `4^{-D⁸/100} ≤ η` holds for every `E ≥ 1`. -/
theorem secondHyp : SecondHyp.{u, v} := by
  refine ⟨1, one_pos, fun cs hcs _ => ⟨kThreshold cs, fun r hr => ?_⟩⟩
  intro jp _ _ X Y _ _ F τ _ _ gr base old room C p wprev wcur hC loc q hloc _ x Rb Pb hlim
    y wnew hnew hQ hgood
  obtain ⟨-, -, hgr, hbaseG, hbo, hdis, -, -, -, hprev, hcur⟩ := hC
  have hE : 1 ≤ pE cs r := by
    have := two_le_kFloor hcs hr
    unfold pE
    omega
  exact Second.condII_of_good cs r jp hE F gr base old room p q loc x y (wprev x y)
    (wcur x y) wnew Rb Pb hgr hbaseG hbo hdis (hprev x y).1 (hcur x y) hloc hlim hnew.2 hQ hgood

end CommunicationComplexity.SubpolyRank.Construct
