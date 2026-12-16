import CommunicationComplexity.Bounds.SubpolyRank.Samples.Pins

/-!
# §5.3: the permutation counting behind the matching bound

The combinatorial half of the proof of `SymmBound` (§5.3 of Luo, *A Subpolynomial Bound for the
Log-Rank Problem*, Hexagon 2612.02635v1, the last bound of (5.5)). The `t` positions `Fin t` are
colored by `Option ι`: `none` stands for the unit vector `υ` and `some k` for the eigenvector `k`
of the residual `C^T C - υ υ^T` (see `Samples/MatchingTensor.lean`). Nothing here mentions
tensors.

* `exists_perm_comp_eq`: two colorings with the same fiber sizes differ by a permutation.
* `sum_stab_mul_prod_owt_le` (the orbit bound): `∑_c |Stab c| μ^c ≤ t! ∏_k ∑_{n ≤ t} μ_k^n`,
  the color `none` having weight `1`. The pairs `(c, π)` with `c ∘ π = c` inject into
  (counts of the colors `some k`) × (permutations).
* `nfit_le` (the hypergeometric bound): `#{σ : σ⁻¹(S) ⊆ [l]} ≤ t! (l/t)^{|S|}`, from
  `C(t, m) #{σ : σ⁻¹(S) ⊆ [l]} = t! C(l, m)` (average over the `m`-subsets `S`) and
  `C(l, m) t^m ≤ C(t, m) l^m`.
* `factorial_mul_sum_inL` (symmetrization of the constraint "supported in the first `l`
  positions") and `sum_perm_perm_le`: the double sum over `σ, τ` of the colorings fixed by
  `τ σ⁻¹`, with the weights `gw` of `inner_qvec_eq_colorings`, is at most
  `(t!)² ∏_k ∑_{n ≤ t} ((l/t)² λ_k)^n`.

This replaces the paper's computation of `E x^Z` (the cycles `Z` of a union of two partial
matchings, counted with rising factorials) by the cycle-free route of the milestone-0 referee
report (§5.3, item 3.7); only the inequality is proved, not the exact closed form.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Matching

open Finset

/-! ### Colorings and permutations -/

section Orbit

/-- Two colorings with the same fiber sizes differ by a permutation of the positions. -/
theorem exists_perm_comp_eq {X J : Type*} [Fintype X] [DecidableEq J] (c d : X → J)
    (h : ∀ j, Fintype.card {x // c x = j} = Fintype.card {x // d x = j}) :
    ∃ σ : Equiv.Perm X, c ∘ σ = d := by
  let e : ∀ j, {x // d x = j} ≃ {x // c x = j} := fun j => Fintype.equivOfCardEq (h j).symm
  refine ⟨(Equiv.sigmaFiberEquiv d).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv c)), ?_⟩
  funext x
  exact (e (d x) ⟨x, rfl⟩).2

/-- Precomposition with a permutation, as an equivalence of function spaces. -/
def precomp {X J : Type*} (σ : Equiv.Perm X) : (X → J) ≃ (X → J) where
  toFun c := c ∘ σ
  invFun c := c ∘ σ.symm
  left_inv c := by funext i; simp
  right_inv c := by funext i; simp

@[simp] theorem precomp_apply {X J : Type*} (σ : Equiv.Perm X) (c : X → J) :
    precomp σ c = c ∘ σ := rfl

end Orbit

section Stab

variable {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of a color: `none ↦ 1`, `some k ↦ μ k`. -/
def owt (μ : ι → ℝ) (o : Option ι) : ℝ := o.elim 1 μ

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem owt_none (μ : ι → ℝ) : owt μ none = 1 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem owt_some (μ : ι → ℝ) (k : ι) : owt μ (some k) = μ k := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem owt_nonneg {μ : ι → ℝ} (hμ : ∀ k, 0 ≤ μ k) (o : Option ι) : 0 ≤ owt μ o := by
  cases o <;> simp [hμ]

/-- The number of permutations of the positions that fix a coloring. -/
def stab {J : Type*} [DecidableEq J] (c : Fin t → J) : ℕ :=
  #{π : Equiv.Perm (Fin t) | c ∘ π = c}

/-- The number of positions of color `some k`. -/
def cnt (c : Fin t → Option ι) (k : ι) : Fin (t + 1) :=
  ⟨#{i | c i = some k}, Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩

theorem prod_owt_eq (μ : ι → ℝ) (c : Fin t → Option ι) :
    ∏ i, owt μ (c i) = ∏ k, μ k ^ (cnt c k : ℕ) := by
  rw [← Finset.prod_fiberwise univ c (fun i => owt μ (c i)), Fintype.prod_option]
  have h : ∀ j, ∏ i ∈ univ with c i = j, owt μ (c i) = owt μ j ^ #{i | c i = j} := by
    intro j
    rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), prod_const]
  simp only [h, owt_none, one_pow, one_mul, owt_some]
  rfl

theorem card_fiber_eq_of_cnt_eq {c d : Fin t → Option ι} (h : cnt c = cnt d) (j : Option ι) :
    Fintype.card {x // c x = j} = Fintype.card {x // d x = j} := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have hk : ∀ k, #{i | c i = some k} = #{i | d i = some k} := fun k => by
    have := congrArg (fun f => ((f k : Fin (t + 1)) : ℕ)) h
    simpa [cnt] using this
  have tot : ∀ e : Fin t → Option ι, #{i | e i = none} + ∑ k, #{i | e i = some k} = t := by
    intro e
    have := Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := e)
      (fun _ _ => mem_univ _)
    rw [Fintype.sum_option] at this
    simpa using this.symm
  cases j with
  | none =>
    have h1 := tot c
    have h2 := tot d
    rw [Finset.sum_congr rfl (fun k _ => hk k)] at h1
    omega
  | some k => exact hk k

/-- A coloring with prescribed counts (any one, if there is one). -/
noncomputable def rep (n : ι → Fin (t + 1)) : Fin t → Option ι := by
  classical
  exact if h : ∃ d : Fin t → Option ι, cnt d = n then h.choose else fun _ => none

theorem cnt_rep (c : Fin t → Option ι) : cnt (rep (cnt c)) = cnt c := by
  have h : ∃ d : Fin t → Option ι, cnt d = cnt c := ⟨c, rfl⟩
  simp only [rep, h, ↓reduceDIte]
  exact h.choose_spec

theorem exists_sortPerm (c : Fin t → Option ι) :
    ∃ s : Equiv.Perm (Fin t), c ∘ s = rep (cnt c) :=
  exists_perm_comp_eq _ _ (card_fiber_eq_of_cnt_eq (cnt_rep c).symm)

/-- A permutation carrying a coloring to the chosen representative of its counts. -/
noncomputable def sortPerm (c : Fin t → Option ι) : Equiv.Perm (Fin t) :=
  (exists_sortPerm c).choose

theorem comp_sortPerm (c : Fin t → Option ι) : c ∘ sortPerm c = rep (cnt c) :=
  (exists_sortPerm c).choose_spec

/-- **The orbit bound.** For weights `μ ≥ 0` on the colors `some k` (and `1` on `none`),
`∑_c |Stab c| μ^c ≤ t! ∏_k ∑_{n ≤ t} μ_k^n`. -/
theorem sum_stab_mul_prod_owt_le (μ : ι → ℝ) (hμ : ∀ k, 0 ≤ μ k) :
    ∑ c : Fin t → Option ι, (stab c : ℝ) * ∏ i, owt μ (c i) ≤
      t.factorial * ∏ k, ∑ n ∈ range (t + 1), μ k ^ n := by
  classical
  set P : Finset ((Fin t → Option ι) × Equiv.Perm (Fin t)) :=
    univ.filter (fun p => p.1 ∘ p.2 = p.1) with hP
  set g : (ι → Fin (t + 1)) × Equiv.Perm (Fin t) → ℝ := fun y => ∏ k, μ k ^ (y.1 k : ℕ) with hg
  set Θ : (Fin t → Option ι) × Equiv.Perm (Fin t) → (ι → Fin (t + 1)) × Equiv.Perm (Fin t) :=
    fun p => (cnt p.1, p.2 * sortPerm p.1) with hΘ
  have hL : ∑ c : Fin t → Option ι, (stab c : ℝ) * ∏ i, owt μ (c i) = ∑ p ∈ P, g (Θ p) := by
    rw [hP, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [stab, Finset.natCast_card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs <;> simp [hg, hΘ, prod_owt_eq]
  have hinj : Set.InjOn Θ P := by
    rintro ⟨c, π⟩ hp ⟨c', π'⟩ hp' he
    simp only [hP, Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hp hp'
    simp only [hΘ, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have e1 : c ∘ (π * sortPerm c) = rep (cnt c) := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hp, comp_sortPerm]
    have e2 : c' ∘ (π' * sortPerm c') = rep (cnt c') := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hp', comp_sortPerm]
    rw [h2, h1] at e1
    have e3 := e1.trans e2.symm
    have hc : c = c' := by
      funext i
      have := congrFun e3 ((π' * sortPerm c').symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      exact this
    subst hc
    refine Prod.ext rfl ?_
    simpa using h2
  calc ∑ c : Fin t → Option ι, (stab c : ℝ) * ∏ i, owt μ (c i) = ∑ p ∈ P, g (Θ p) := hL
    _ = ∑ y ∈ P.image Θ, g y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y, g y := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun y _ _ => Finset.prod_nonneg fun k _ => pow_nonneg (hμ k) _)
    _ = t.factorial * ∏ k, ∑ n ∈ range (t + 1), μ k ^ n := by
      rw [Fintype.sum_prod_type]
      simp only [hg, Finset.sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [← Fin.sum_univ_eq_sum_range (fun n => μ _ ^ n) (t + 1)]
      rw [Fintype.prod_sum]

end Stab


section Hyper

variable {t : ℕ}

/-- The number of permutations `σ` with `σ⁻¹(S) ⊆ [l]`. -/
def nfit (l : ℕ) (S : Finset (Fin t)) : ℕ :=
  #{σ : Equiv.Perm (Fin t) | ∀ i, σ i ∈ S → (i : ℕ) < l}

theorem nfit_eq_of_card_eq (l : ℕ) {S S' : Finset (Fin t)} (h : #S = #S') :
    nfit l S = nfit l S' := by
  classical
  have hcard : ∀ T : Finset (Fin t), #{x | x ∈ T} + #{x | ¬ x ∈ T} = t := by
    intro T
    rw [Finset.card_filter_add_card_filter_not]
    simp
  obtain ⟨π, hπ⟩ := exists_perm_comp_eq (fun x => decide (x ∈ S)) (fun x => decide (x ∈ S'))
    (by
      intro b
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have h1 := hcard S
      have h2 := hcard S'
      have e1 : #{x | x ∈ S} = #S := by rw [Finset.filter_mem_eq_inter, univ_inter]
      have e2 : #{x | x ∈ S'} = #S' := by rw [Finset.filter_mem_eq_inter, univ_inter]
      cases b
      · simp only [decide_eq_false_iff_not]
        omega
      · simp only [decide_eq_true_eq]
        omega)
  have hπ' : ∀ x, π x ∈ S ↔ x ∈ S' := fun x => by simpa using congrFun hπ x
  unfold nfit
  rw [card_filter, card_filter, ← Equiv.sum_comp (Equiv.mulLeft π)]
  refine sum_congr rfl fun σ _ => ?_
  simp [Equiv.Perm.coe_mul, hπ']

theorem sum_nfit (l m : ℕ) (hl : l ≤ t) :
    ∑ S ∈ powersetCard m (univ : Finset (Fin t)), nfit l S = t.factorial * l.choose m := by
  classical
  unfold nfit
  simp_rw [card_filter]
  rw [sum_comm]
  have key : ∀ σ : Equiv.Perm (Fin t), ∑ S ∈ powersetCard m (univ : Finset (Fin t)),
      (if ∀ i, σ i ∈ S → (i : ℕ) < l then 1 else 0) = l.choose m := by
    intro σ
    rw [← card_filter]
    have hset : (powersetCard m (univ : Finset (Fin t))).filter
        (fun S => ∀ i, σ i ∈ S → (i : ℕ) < l) =
        powersetCard m ((univ.filter fun i : Fin t => (i : ℕ) < l).map σ.toEmbedding) := by
      ext S
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      constructor
      · rintro ⟨hc, h⟩
        refine ⟨fun j hj => ?_, hc⟩
        simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
        exact ⟨σ.symm j, h _ (by simpa using hj), by simp⟩
      · rintro ⟨hsub, hc⟩
        refine ⟨hc, fun i hi => ?_⟩
        have := hsub hi
        simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding] at this
        obtain ⟨i', hi', he⟩ := this
        rw [σ.injective he] at hi'
        exact hi'
    rw [hset, card_powersetCard, card_map, Fin.card_filter_val_lt, min_eq_right hl]
  rw [sum_congr rfl fun σ _ => key σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul]

theorem choose_mul_nfit (l : ℕ) (hl : l ≤ t) (S : Finset (Fin t)) :
    t.choose #S * nfit l S = t.factorial * l.choose #S := by
  rw [← sum_nfit l #S hl, sum_congr rfl fun S' hS' =>
    nfit_eq_of_card_eq l ((mem_powersetCard.1 hS').2.trans rfl), sum_const, card_powersetCard,
    card_univ, Fintype.card_fin, smul_eq_mul]

theorem descFactorial_mul_pow_le {l t : ℕ} (hl : l ≤ t) (m : ℕ) :
    l.descFactorial m * t ^ m ≤ t.descFactorial m * l ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h1 : (l - m) * t ≤ (t - m) * l := by
      rcases le_or_gt m l with h | h
      · have e1 : (l - m) * t + m * t = l * t := by rw [← add_mul, Nat.sub_add_cancel h]
        have e2 : (t - m) * l + m * l = t * l := by
          rw [← add_mul, Nat.sub_add_cancel (h.trans hl)]
        have e3 : m * l ≤ m * t := Nat.mul_le_mul_left m hl
        have e4 : l * t = t * l := Nat.mul_comm l t
        omega
      · rw [Nat.sub_eq_zero_of_le h.le]
        simp
    calc (l - m) * l.descFactorial m * (t ^ m * t)
        = (l.descFactorial m * t ^ m) * ((l - m) * t) := by ring
      _ ≤ (t.descFactorial m * l ^ m) * ((t - m) * l) := Nat.mul_le_mul ih h1
      _ = (t - m) * t.descFactorial m * (l ^ m * l) := by ring

theorem choose_mul_pow_le {l t : ℕ} (hl : l ≤ t) (m : ℕ) :
    l.choose m * t ^ m ≤ t.choose m * l ^ m := by
  have h := descFactorial_mul_pow_le hl m
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos m)

/-- **The hypergeometric bound.** `#{σ : σ⁻¹(S) ⊆ [l]} ≤ t! (l/t)^{|S|}`, that is
`Pr_σ[σ⁻¹(S) ⊆ [l]] ≤ (l/t)^{|S|}`. -/
theorem nfit_le (l : ℕ) (hl : l ≤ t) (ht : 0 < t) (S : Finset (Fin t)) :
    (nfit l S : ℝ) ≤ t.factorial * ((l : ℝ) / t) ^ #S := by
  have h1 := choose_mul_nfit l hl S
  have h2 := choose_mul_pow_le hl #S
  have hS : #S ≤ t := by simpa using card_le_univ S
  have hc : (0 : ℝ) < t.choose #S := by exact_mod_cast Nat.choose_pos hS
  have h1' : (t.choose #S : ℝ) * nfit l S = t.factorial * l.choose #S := by exact_mod_cast h1
  have h2' : (l.choose #S : ℝ) * (t : ℝ) ^ #S ≤ t.choose #S * (l : ℝ) ^ #S := by
    exact_mod_cast h2
  have htpos : (0 : ℝ) < (t : ℝ) ^ #S := by positivity
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ htpos]
  have : (t.choose #S : ℝ) * (nfit l S * (t : ℝ) ^ #S) ≤
      (t.choose #S : ℝ) * (t.factorial * (l : ℝ) ^ #S) := by
    calc (t.choose #S : ℝ) * (nfit l S * (t : ℝ) ^ #S)
        = t.factorial * ((l.choose #S : ℝ) * (t : ℝ) ^ #S) := by rw [← mul_assoc, h1']; ring
      _ ≤ t.factorial * (t.choose #S * (l : ℝ) ^ #S) := by gcongr
      _ = (t.choose #S : ℝ) * (t.factorial * (l : ℝ) ^ #S) := by ring
  exact le_of_mul_le_mul_left this hc

end Hyper

section Average

variable {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coloring is supported in the first `l` positions. -/
def inL (l : ℕ) (c : Fin t → Option ι) : Prop := ∀ i, c i ≠ none → (i : ℕ) < l

instance (l : ℕ) : DecidablePred (inL (t := t) (ι := ι) l) := fun c => by
  unfold inL; infer_instance

/-- The number of permutations `σ` with `c ∘ σ` supported in the first `l` positions. -/
def lcount (l : ℕ) (c : Fin t → Option ι) : ℕ := #{σ : Equiv.Perm (Fin t) | inL l (c ∘ σ)}

omit [Fintype ι] [DecidableEq ι] in
theorem lcount_eq_nfit (l : ℕ) (c : Fin t → Option ι) :
    lcount l c = nfit l {i | c i ≠ none} := by
  unfold lcount nfit
  refine congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)
  simp [inL]

omit [Fintype ι] [DecidableEq ι] in
theorem lcount_le (l : ℕ) (hl : l ≤ t) (ht : 0 < t) (c : Fin t → Option ι) :
    (lcount l c : ℝ) ≤ t.factorial * ((l : ℝ) / t) ^ #{i | c i ≠ none} := by
  rw [lcount_eq_nfit]
  exact nfit_le l hl ht _

omit [Fintype ι] [DecidableEq ι] in
theorem stab_comp {J : Type*} [DecidableEq J] (c : Fin t → J) (π : Equiv.Perm (Fin t)) :
    stab (c ∘ π) = stab c := by
  unfold stab
  rw [card_filter, card_filter, ← Equiv.sum_comp ((Equiv.mulLeft π⁻¹).trans (Equiv.mulRight π))]
  refine sum_congr rfl fun ρ _ => ?_
  have : (c ∘ ⇑π) ∘ ⇑((Equiv.mulLeft π⁻¹).trans (Equiv.mulRight π) ρ) = c ∘ ⇑π ↔
      c ∘ ρ = c := by
    constructor
    · intro h
      funext y
      have := congrFun h (π⁻¹ y)
      simpa using this
    · intro h
      funext x
      have := congrFun h (π x)
      simpa using this
  simp only [this]

omit [Fintype ι] [DecidableEq ι] in
theorem lcount_comp (l : ℕ) (c : Fin t → Option ι) (π : Equiv.Perm (Fin t)) :
    lcount l (c ∘ π) = lcount l c := by
  unfold lcount
  rw [card_filter, card_filter, ← Equiv.sum_comp (Equiv.mulLeft π⁻¹)]
  refine sum_congr rfl fun σ _ => ?_
  have : (c ∘ ⇑π) ∘ ⇑((Equiv.mulLeft π⁻¹) σ) = c ∘ σ := by
    funext i
    simp
  simp only [this]

omit [DecidableEq ι] in
/-- **Symmetrization.** For a weight `H` invariant under permutations of the positions,
`t! ∑_{c supported in [l]} H(c) = ∑_c H(c) A(c)` with `A(c)` the number of `σ` putting the
support of `c ∘ σ` in `[l]`. -/
theorem factorial_mul_sum_inL (l : ℕ) (H : (Fin t → Option ι) → ℝ)
    (hH : ∀ c (π : Equiv.Perm (Fin t)), H (c ∘ π) = H c) :
    (t.factorial : ℝ) * ∑ c, (if inL l c then H c else 0) = ∑ c, H c * lcount l c := by
  have h1 : ∀ σ : Equiv.Perm (Fin t), ∑ c, (if inL l c then H c else 0) =
      ∑ c, (if inL l (c ∘ σ) then H c else 0) := by
    intro σ
    rw [← Equiv.sum_comp (precomp σ)]
    refine sum_congr rfl fun c _ => ?_
    simp [hH]
  calc (t.factorial : ℝ) * ∑ c, (if inL l c then H c else 0)
      = ∑ σ : Equiv.Perm (Fin t), ∑ c, (if inL l c then H c else 0) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin t), ∑ c, (if inL l (c ∘ σ) then H c else 0) :=
        sum_congr rfl fun σ _ => h1 σ
    _ = ∑ c, ∑ σ : Equiv.Perm (Fin t), (if inL l (c ∘ σ) then H c else 0) := sum_comm
    _ = ∑ c, H c * lcount l c := by
        refine sum_congr rfl fun c _ => ?_
        rw [lcount, natCast_card_filter, mul_sum]
        refine sum_congr rfl fun σ _ => ?_
        split_ifs <;> simp

/-- The weight of a color at position `j` after the permutation `σ` of the first group: `1` for
`none`, and for `some k` the eigenvalue `λ_k` if `j < l` and `σ⁻¹ j < l`, else `0`. -/
def gw (l : ℕ) (lam : ι → ℝ) (σ : Equiv.Perm (Fin t)) (j : Fin t) (o : Option ι) : ℝ :=
  o.elim 1 fun k => if (j : ℕ) < l ∧ ((σ⁻¹ j : Fin t) : ℕ) < l then lam k else 0

omit [Fintype ι] [DecidableEq ι] in
theorem prod_gw (l : ℕ) (lam : ι → ℝ) (σ : Equiv.Perm (Fin t)) (c : Fin t → Option ι) :
    ∏ j, gw l lam σ j (c j) =
      if inL l c ∧ inL l (c ∘ σ) then ∏ j, owt lam (c j) else 0 := by
  have h : ∀ j, gw l lam σ j (c j) =
      if (c j = none ∨ ((j : ℕ) < l ∧ ((σ⁻¹ j : Fin t) : ℕ) < l)) then owt lam (c j) else 0 := by
    intro j
    cases hc : c j with
    | none => simp [gw]
    | some k => simp [gw]
  rw [prod_congr rfl fun j _ => h j, prod_ite_zero]
  congr 1
  apply propext
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rcases h i (mem_univ _) with h' | h'
      · exact absurd h' hi
      · exact h'.1
    · rcases h (σ i) (mem_univ _) with h' | h'
      · exact absurd h' hi
      · simpa using h'.2
  · rintro ⟨h1, h2⟩ j _
    by_cases hj : c j = none
    · exact Or.inl hj
    · refine Or.inr ⟨h1 j hj, h2 (σ⁻¹ j) (by simpa using hj)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem prod_owt_mul (x : ℝ) (lam : ι → ℝ) (c : Fin t → Option ι) :
    ∏ j, owt (fun k => x * lam k) (c j) = (∏ j, owt lam (c j)) * x ^ #{i | c i ≠ none} := by
  have h : ∀ j, owt (fun k => x * lam k) (c j) =
      owt lam (c j) * (if c j ≠ none then x else 1) := by
    intro j
    cases c j <;> simp [mul_comm]
  rw [prod_congr rfl fun j _ => h j, prod_mul_distrib, ← prod_filter, prod_const]

/-- **The sum over the two groups.** The double sum over `σ, τ` of the colorings fixed by
`τ σ⁻¹`, weighted by `gw`, is at most `(t!)² ∏_k ∑_{n ≤ t} ((l/t)² λ_k)^n`. -/
theorem sum_perm_perm_le (l : ℕ) (hlt : l < t) (lam : ι → ℝ) (h0 : ∀ k, 0 ≤ lam k) :
    ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t), ∑ c : Fin t → Option ι,
      (if c ∘ (τ * σ⁻¹) = c then ∏ j, gw l lam σ j (c j) else 0) ≤
    (t.factorial : ℝ) ^ 2 * ∏ k, ∑ n ∈ range (t + 1), (((l : ℝ) / t) ^ 2 * lam k) ^ n := by
  have ht : 0 < t := by omega
  set W : (Fin t → Option ι) → ℝ := fun c => ∏ j, owt lam (c j) with hW
  have hW0 : ∀ c, 0 ≤ W c := fun c => prod_nonneg fun j _ => owt_nonneg h0 _
  -- the sum over `τ`
  have step1 : ∀ (σ : Equiv.Perm (Fin t)) (c : Fin t → Option ι),
      ∑ τ : Equiv.Perm (Fin t), (if c ∘ (τ * σ⁻¹) = c then ∏ j, gw l lam σ j (c j) else 0) =
        (if inL l c ∧ inL l (c ∘ σ) then W c else 0) * stab c := by
    intro σ c
    rw [← Equiv.sum_comp (Equiv.mulRight σ), prod_gw, stab, natCast_card_filter, mul_sum]
    refine sum_congr rfl fun ρ _ => ?_
    simp only [Equiv.coe_mulRight, mul_inv_cancel_right]
    split_ifs <;> simp [hW]
  have step2 : ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t), ∑ c : Fin t → Option ι,
      (if c ∘ (τ * σ⁻¹) = c then ∏ j, gw l lam σ j (c j) else 0) =
      ∑ c, (if inL l c then W c * stab c * lcount l c else 0) := by
    calc _ = ∑ σ : Equiv.Perm (Fin t), ∑ c : Fin t → Option ι, ∑ τ : Equiv.Perm (Fin t),
          (if c ∘ (τ * σ⁻¹) = c then ∏ j, gw l lam σ j (c j) else 0) :=
          sum_congr rfl fun σ _ => sum_comm
      _ = ∑ σ : Equiv.Perm (Fin t), ∑ c : Fin t → Option ι,
          (if inL l c ∧ inL l (c ∘ σ) then W c else 0) * stab c :=
          sum_congr rfl fun σ _ => sum_congr rfl fun c _ => step1 σ c
      _ = ∑ c : Fin t → Option ι, ∑ σ : Equiv.Perm (Fin t),
          (if inL l c ∧ inL l (c ∘ σ) then W c else 0) * stab c := sum_comm
      _ = _ := by
          refine sum_congr rfl fun c _ => ?_
          by_cases hc : inL l c
          · simp only [hc, ↓reduceIte, true_and]
            rw [lcount, natCast_card_filter, mul_sum]
            refine sum_congr rfl fun σ _ => ?_
            split_ifs <;> simp_all
          · simp [hc]
  -- symmetrization
  have hH : ∀ c (π : Equiv.Perm (Fin t)),
      W (c ∘ π) * stab (c ∘ π) * lcount l (c ∘ π) = W c * stab c * lcount l c := by
    intro c π
    rw [stab_comp, lcount_comp]
    congr 2
    exact Equiv.prod_comp π (fun j => owt lam (c j))
  have step3 := factorial_mul_sum_inL l (fun c => W c * stab c * lcount l c) hH
  -- the bound on `lcount`
  set x : ℝ := ((l : ℝ) / t) ^ 2 with hx
  have step4 : ∑ c : Fin t → Option ι, W c * stab c * lcount l c * lcount l c ≤
      (t.factorial : ℝ) ^ 2 * ∑ c : Fin t → Option ι,
        (stab c : ℝ) * ∏ j, owt (fun k => x * lam k) (c j) := by
    rw [mul_sum]
    refine sum_le_sum fun c _ => ?_
    have hb := lcount_le l hlt.le ht c
    have hl0 : (0 : ℝ) ≤ lcount l c := Nat.cast_nonneg _
    have hsq : (lcount l c : ℝ) * lcount l c ≤
        (t.factorial * ((l : ℝ) / t) ^ #{i | c i ≠ none}) ^ 2 := by
      rw [← sq]
      exact pow_le_pow_left₀ hl0 hb 2
    rw [prod_owt_mul]
    calc W c * stab c * lcount l c * lcount l c
        = (W c * stab c) * (lcount l c * lcount l c) := by ring
      _ ≤ (W c * stab c) * (t.factorial * ((l : ℝ) / t) ^ #{i | c i ≠ none}) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (hW0 c) (Nat.cast_nonneg _))
      _ = (t.factorial : ℝ) ^ 2 * (stab c * (W c * x ^ #{i | c i ≠ none})) := by
          rw [hx, mul_pow, ← pow_mul, ← pow_mul, mul_comm (#{i | c i ≠ none}) 2]
          ring
  have step5 := sum_stab_mul_prod_owt_le (t := t) (fun k => x * lam k)
    (fun k => mul_nonneg (by positivity) (h0 k))
  have hf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  rw [step2]
  have key : (t.factorial : ℝ) * ∑ c, (if inL l c then W c * stab c * lcount l c else 0) ≤
      (t.factorial : ℝ) * ((t.factorial : ℝ) ^ 2 *
        ∏ k, ∑ n ∈ range (t + 1), (x * lam k) ^ n) := by
    rw [step3]
    calc ∑ c, W c * stab c * lcount l c * lcount l c
        ≤ (t.factorial : ℝ) ^ 2 * ∑ c : Fin t → Option ι,
            (stab c : ℝ) * ∏ j, owt (fun k => x * lam k) (c j) := step4
      _ ≤ (t.factorial : ℝ) ^ 2 * (t.factorial * ∏ k, ∑ n ∈ range (t + 1), (x * lam k) ^ n) :=
          mul_le_mul_of_nonneg_left step5 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hf

end Average

end CommunicationComplexity.SubpolyRank.Samples.Matching
