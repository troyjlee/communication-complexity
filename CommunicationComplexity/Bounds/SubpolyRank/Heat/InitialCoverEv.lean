import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialSymm

/-!
# `⟨C_{I,J}(T_{|I|}, T_{|J|}), g^{⊗s}⟩` in canonical form

For the cover identity (Luo, §3.3, lines 422–426 of the source): for an ordered cover
`I ∪ J = [s]` with `|I \ J| = m`, `|J \ I| = m'`, `|I ∩ J| = h` and symmetric `T`,
`⟨C_{I,J}(T_{m+h}, T_{m'+h}), g^{⊗s}⟩` depends only on `(h, m, m')`:
it is the canonical form (`Qc`)
`∑_{κ, k, κ', k'} T_{m+h}(κ, k) T_{m'+h}(κ', k') g^κ g^{κ'} ∏_{j < h} μ₀(g_{k_j}, g_{k'_j})`,
where `μ₀(g_i, g_j) = ∑_l c_{ij}^l g_l` (`mP`). This is `ev_coverT_eq`.

The proof expands the product over slots (`ev_coverT_expand`), splits it over
`I \ J`, `J \ I` and `I ∩ J` (`prod_coverFac`), and re-indexes the words on `I` and on `J`
by `I \ J` followed by `I ∩ J` (`coverEquiv`), which the symmetry of `T` allows.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Initial

open MvPolynomial Finset

variable {n : ℕ}

/-- `μ₀(g_i, g_j) = ∑_l c_{ij}^l g_l`. -/
noncomputable def mP (A : HeatAlg n) (i j : Fin n) : Pol n :=
  ∑ l, C (A.c (some i) (some j) (some l)) * X l

/-- The canonical form of a cover term with `|I ∩ J| = h`, `|I \ J| = m`, `|J \ I| = m'`. -/
noncomputable def Qc (A : HeatAlg n) (h m m' : ℕ) (x : (Fin (m + h) → Fin n) → ℝ)
    (y : (Fin (m' + h) → Fin n) → ℝ) : Pol n :=
  ∑ κ : Fin m → Fin n, ∑ k : Fin h → Fin n, ∑ κ' : Fin m' → Fin n, ∑ k' : Fin h → Fin n,
    C (x (Fin.append κ k) * y (Fin.append κ' k')) * (gw κ * gw κ' * ∏ j, mP A (k j) (k' j))

section Slots

variable {s : ℕ}

/-- The `j`-th element of `K ⊆ [s]` in increasing order. -/
noncomputable abbrev emb (K : Finset (Fin s)) (j : Fin K.card) : Fin s := K.orderEmbOfFin rfl j

theorem emb_mem (K : Finset (Fin s)) (j : Fin K.card) : emb K j ∈ K :=
  K.orderEmbOfFin_mem rfl j

theorem emb_injective (K : Finset (Fin s)) : Function.Injective (emb K) :=
  (K.orderEmbOfFin rfl).injective

theorem pos_injective {S : Finset (Fin s)} {r r' : Fin s} {h : r ∈ S} {h' : r' ∈ S}
    (e : pos S r h = pos S r' h') : r = r' := by
  unfold pos at e
  exact congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective e)

theorem prod_finset_emb {M : Type*} [CommMonoid M] (K : Finset (Fin s)) (f : Fin s → M) :
    ∏ r ∈ K, f r = ∏ j, f (emb K j) := by
  conv_lhs => rw [← K.map_orderEmbOfFin_univ rfl]
  rw [prod_map]
  rfl

/-- `K` followed by `L`, enumerated inside `S = K ⊔ L`. -/
noncomputable def coverEquiv (S K L : Finset (Fin s)) (hK : K ⊆ S) (hL : L ⊆ S)
    (hKL : Disjoint K L) (hc : K.card + L.card = S.card) : Fin (K.card + L.card) ≃ Fin S.card :=
  Equiv.ofBijective
    (fun w => Fin.addCases (fun j => pos S (emb K j) (hK (emb_mem K j)))
      (fun j => pos S (emb L j) (hL (emb_mem L j))) w) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [hc]⟩
    intro w w' hw
    induction w using Fin.addCases with
    | left j =>
      induction w' using Fin.addCases with
      | left j' =>
        simp only [Fin.addCases_left] at hw
        rw [emb_injective K (pos_injective hw)]
      | right j' =>
        simp only [Fin.addCases_left, Fin.addCases_right] at hw
        exact absurd (pos_injective hw ▸ emb_mem K j)
          (Finset.disjoint_left.mp hKL (emb_mem K j) ∘ fun h => (pos_injective hw) ▸ emb_mem L j')
    | right j =>
      induction w' using Fin.addCases with
      | left j' =>
        simp only [Fin.addCases_left, Fin.addCases_right] at hw
        exact absurd (emb_mem L j)
          (fun h => Finset.disjoint_left.mp hKL ((pos_injective hw) ▸ emb_mem K j') h)
      | right j' =>
        simp only [Fin.addCases_right] at hw
        rw [emb_injective L (pos_injective hw)])

theorem coverEquiv_castAdd (S K L : Finset (Fin s)) (hK : K ⊆ S) (hL : L ⊆ S)
    (hKL : Disjoint K L) (hc : K.card + L.card = S.card) (j : Fin K.card) :
    pos S (emb K j) (hK (emb_mem K j)) = coverEquiv S K L hK hL hKL hc (Fin.castAdd L.card j) := by
  simp [coverEquiv]

theorem coverEquiv_natAdd (S K L : Finset (Fin s)) (hK : K ⊆ S) (hL : L ⊆ S)
    (hKL : Disjoint K L) (hc : K.card + L.card = S.card) (j : Fin L.card) :
    pos S (emb L j) (hL (emb_mem L j)) = coverEquiv S K L hK hL hKL hc (Fin.natAdd K.card j) := by
  simp [coverEquiv]

end Slots

/-- Re-indexing words on `[c]` by words on `[a + b]` through `ρ`. -/
theorem sum_words_reindex {M : Type*} [AddCommMonoid M] {a b c : ℕ} (ρ : Fin (a + b) ≃ Fin c)
    (G : (Fin c → Fin n) → M) :
    ∑ α, G α = ∑ κ : Fin a → Fin n, ∑ k : Fin b → Fin n,
      G (fun p => Fin.append κ k (ρ.symm p)) := by
  rw [← sum_append (fun w => G (fun p => w (ρ.symm p)))]
  exact Fintype.sum_equiv (Equiv.arrowCongr ρ.symm (Equiv.refl _)) _ _ fun α => by
    congr 1
    funext p
    simp [Equiv.arrowCongr_apply]

/-- A symmetric tensor is unchanged by re-indexing its slots through any bijection. -/
theorem T_transport {T : ∀ s, VT n s} {c c' : ℕ} (hc : c = c')
    (hT : ∀ σ : Equiv.Perm (Fin c'), permT σ (T c') = T c') (e : Fin c ≃ Fin c')
    (w : Fin c' → Fin n) : T c (fun p => w (e p)) = T c' w := by
  subst hc
  have := congrArg (fun z : VT n c => z w) (hT e)
  simp only [permT] at this
  exact this

/-- The factor of slot `r` in `C_{I,J}`, as in `coverT`. -/
noncomputable def coverFac (A : HeatAlg n) {s : ℕ} (I J : Finset (Fin s))
    (α : Fin I.card → Fin n) (β : Fin J.card → Fin n) (r : Fin s) (l : Fin n) : ℝ :=
  if hI : r ∈ I then
    if hJ : r ∈ J then A.c (some (α (pos I r hI))) (some (β (pos J r hJ))) (some l)
    else if α (pos I r hI) = l then 1 else 0
  else if hJ : r ∈ J then (if β (pos J r hJ) = l then 1 else 0) else 0

theorem ev_coverT_expand (A : HeatAlg n) {s : ℕ} (I J : Finset (Fin s)) (x : VT n I.card)
    (y : VT n J.card) :
    ev (coverT A I J x y) = ∑ α, ∑ β, C (x α * y β) *
      ∏ r, ∑ l, C (coverFac A I J α β r l) * X l := by
  classical
  have h1 : ∀ κ : Fin s → Fin n, coverT A I J x y κ • gw κ =
      ∑ α, ∑ β, C (x α * y β) * ∏ r, (C (coverFac A I J α β r (κ r)) * X (κ r)) := by
    intro κ
    rw [smul_eq_C_mul]
    change C (∑ α, ∑ β, x α * y β * ∏ r, coverFac A I J α β r (κ r)) * gw κ = _
    simp only [map_sum, map_mul, map_prod, Finset.sum_mul, gw, Finset.prod_mul_distrib,
      mul_assoc]
  unfold ev
  simp only [h1]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← Finset.mul_sum, Fintype.prod_sum]

theorem sum_C_ite_mul_X (i : Fin n) :
    ∑ l, C (if i = l then (1 : ℝ) else 0) * X l = (X i : Pol n) := by
  simp [apply_ite C]

/-- **Splitting the slots**: over a cover, the slot product is `g^{α|_{I\J}} g^{β|_{J\I}}`
times `∏_{r ∈ I ∩ J} μ₀(g_{α_r}, g_{β_r})`. -/
theorem prod_coverFac (A : HeatAlg n) {s : ℕ} (I J : Finset (Fin s)) (hIJ : I ∪ J = univ)
    (α : Fin I.card → Fin n) (β : Fin J.card → Fin n) :
    ∏ r, ∑ l, C (coverFac A I J α β r l) * X l =
      (∏ j, X (α (pos I (emb (I \ J) j) (sdiff_subset (emb_mem _ j))))) *
      (∏ j, X (β (pos J (emb (J \ I) j) (sdiff_subset (emb_mem _ j))))) *
      ∏ j, mP A (α (pos I (emb (I ∩ J) j) (inter_subset_left (emb_mem _ j))))
        (β (pos J (emb (I ∩ J) j) (inter_subset_right (emb_mem _ j)))) := by
  classical
  set H : Fin s → Pol n := fun r => ∑ l, C (coverFac A I J α β r l) * X l with hH
  have hsplit : ∏ r, H r = (∏ r ∈ I \ J, H r) * (∏ r ∈ J \ I, H r) * ∏ r ∈ I ∩ J, H r := by
    have hu : univ \ I = J \ I := by
      ext r
      simp only [mem_sdiff, mem_univ, true_and]
      constructor
      · intro hr
        have : r ∈ I ∪ J := hIJ ▸ mem_univ r
        exact ⟨(mem_union.mp this).resolve_left hr, hr⟩
      · exact fun h => h.2
    rw [← prod_sdiff (subset_univ I), hu, ← prod_inter_mul_prod_sdiff I J]
    ring
  rw [hsplit, prod_finset_emb (I \ J), prod_finset_emb (J \ I), prod_finset_emb (I ∩ J)]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h := emb_mem (I \ J) j
    rw [mem_sdiff] at h
    simp only [hH, coverFac, h.1, h.2, dite_true, dite_false]
    exact sum_C_ite_mul_X _
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h := emb_mem (J \ I) j
    rw [mem_sdiff] at h
    simp only [hH, coverFac, h.1, h.2, dite_true, dite_false]
    exact sum_C_ite_mul_X _
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h := emb_mem (I ∩ J) j
    rw [mem_inter] at h
    simp only [hH, coverFac, h.1, h.2, dite_true]
    rfl

/-- **The canonical form of a cover term**: for an ordered cover `I ∪ J = [s]` and symmetric
`T_{|I|}`, `T_{|J|}`, `⟨C_{I,J}(T_{|I|}, T_{|J|}), g^{⊗s}⟩ = Q_{h,m,m'}` with
`h = |I ∩ J|`, `m = |I \ J|`, `m' = |J \ I|`. -/
theorem ev_coverT_eq (A : HeatAlg n) {s : ℕ} (I J : Finset (Fin s)) (hIJ : I ∪ J = univ)
    (T : ∀ s, VT n s)
    (hTI : ∀ σ : Equiv.Perm (Fin ((I \ J).card + (I ∩ J).card)),
      permT σ (T ((I \ J).card + (I ∩ J).card)) = T ((I \ J).card + (I ∩ J).card))
    (hTJ : ∀ σ : Equiv.Perm (Fin ((J \ I).card + (I ∩ J).card)),
      permT σ (T ((J \ I).card + (I ∩ J).card)) = T ((J \ I).card + (I ∩ J).card)) :
    ev (coverT A I J (T I.card) (T J.card)) =
      Qc A (I ∩ J).card (I \ J).card (J \ I).card (fun w => T _ w) (fun w => T _ w) := by
  classical
  have hcI : (I \ J).card + (I ∩ J).card = I.card := card_sdiff_add_card_inter I J
  have hcJ : (J \ I).card + (I ∩ J).card = J.card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter J I
  let ρI := coverEquiv I (I \ J) (I ∩ J) sdiff_subset inter_subset_left
    (disjoint_sdiff_inter I J) hcI
  let ρJ := coverEquiv J (J \ I) (I ∩ J) sdiff_subset inter_subset_right
    (by rw [inter_comm]; exact disjoint_sdiff_inter J I) hcJ
  rw [ev_coverT_expand]
  simp only [prod_coverFac A I J hIJ]
  rw [sum_words_reindex ρI]
  refine sum_congr rfl fun κ _ => sum_congr rfl fun k _ => ?_
  rw [sum_words_reindex ρJ]
  refine sum_congr rfl fun κ' _ => sum_congr rfl fun k' _ => ?_
  have hx : T I.card (fun p => Fin.append κ k (ρI.symm p)) =
      T ((I \ J).card + (I ∩ J).card) (Fin.append κ k) :=
    T_transport hcI.symm hTI ρI.symm _
  have hy : T J.card (fun p => Fin.append κ' k' (ρJ.symm p)) =
      T ((J \ I).card + (I ∩ J).card) (Fin.append κ' k') :=
    T_transport hcJ.symm hTJ ρJ.symm _
  rw [hx, hy]
  congr 2
  congr 1
  · simp only [gw]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [coverEquiv_castAdd I (I \ J) (I ∩ J) sdiff_subset inter_subset_left
      (disjoint_sdiff_inter I J) hcI, Equiv.symm_apply_apply, Fin.append_left]
  · simp only [gw]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [coverEquiv_castAdd J (J \ I) (I ∩ J) sdiff_subset inter_subset_right
      (by rw [inter_comm]; exact disjoint_sdiff_inter J I) hcJ, Equiv.symm_apply_apply,
      Fin.append_left]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [coverEquiv_natAdd I (I \ J) (I ∩ J) sdiff_subset inter_subset_left
      (disjoint_sdiff_inter I J) hcI,
      coverEquiv_natAdd J (J \ I) (I ∩ J) sdiff_subset inter_subset_right
      (by rw [inter_comm]; exact disjoint_sdiff_inter J I) hcJ]
    beta_reduce
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Fin.append_right, Fin.append_right]

end CommunicationComplexity.SubpolyRank.Heat.Initial
