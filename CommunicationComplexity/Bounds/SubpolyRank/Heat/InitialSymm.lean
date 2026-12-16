import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialFock

/-!
# Derivatives of `⟨T, g^{⊗a}⟩` for symmetric `T`

For the cover identity behind (3.9) (Luo, §3.3, lines 422–426 of the source) we need the
derivatives of `f(0) = ∑_a ζ^{a/2}/a! ⟨T_a, g^{⊗a}⟩` with symmetric `T_a`. Here:

* `IsSymmW y`: a function of words that depends only on the multiset of letters. A tensor that
  is invariant under all slot permutations has this property (`isSymmW_of_perm`, via a
  permutation matching two words with the same letters, `exists_perm_of_wm_eq`).
* `pderiv_evf`: `∂_i ⟨y, g^{⊗(m+1)}⟩ = (m + 1) ⟨y(i, ·), g^{⊗m}⟩` for symmetric `y`.
* `dw_evf`: for `a = m + h` and a word `k` of length `h`,
  `∂_k ⟨y, g^{⊗a}⟩ = a!/m! ⟨y(·, k), g^{⊗m}⟩`; and `dw_evf_of_lt`: it vanishes when `a < h`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Initial

open MvPolynomial Finset

variable {n : ℕ}

/-! ### Words up to rearrangement -/

/-- The multiset of letters of a word. -/
def wm {a : ℕ} (κ : Fin a → Fin n) : Multiset (Fin n) := Multiset.map κ Finset.univ.val

theorem wm_append {a b : ℕ} (u : Fin a → Fin n) (v : Fin b → Fin n) :
    wm (Fin.append u v) = wm u + wm v := by
  simp only [wm, Fin.univ_val_map, List.ofFn_fin_append, Multiset.coe_add]

theorem wm_cons {a : ℕ} (i : Fin n) (u : Fin a → Fin n) :
    wm (Fin.cons i u : Fin (a + 1) → Fin n) = i ::ₘ wm u := by
  simp only [wm, Fin.univ_val_map, List.ofFn_cons, Multiset.cons_coe]

theorem wm_zero (u : Fin 0 → Fin n) : wm u = 0 := by
  simp [wm]

theorem wm_comp_equiv {a b : ℕ} (κ : Fin b → Fin n) (e : Fin a ≃ Fin b) : wm (κ ∘ e) = wm κ := by
  simp only [wm]
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem wm_cast {a b : ℕ} (h : a = b) (κ : Fin b → Fin n) :
    wm (fun r : Fin a => κ (Fin.cast h r)) = wm κ :=
  wm_comp_equiv κ (finCongr h)

/-- A function of words that depends only on the multiset of letters. -/
def IsSymmW {a : ℕ} (y : (Fin a → Fin n) → ℝ) : Prop :=
  ∀ κ κ' : Fin a → Fin n, wm κ = wm κ' → y κ = y κ'

theorem card_fiber_eq_count {a : ℕ} (κ : Fin a → Fin n) (l : Fin n) :
    Fintype.card {r // κ r = l} = Multiset.count l (wm κ) := by
  classical
  rw [wm, Multiset.count_map, Fintype.card_subtype]
  simp only [Finset.card, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun r _ => eq_comm

/-- Two words with the same letters differ by a permutation of the slots. -/
theorem exists_perm_of_wm_eq {a : ℕ} {κ κ' : Fin a → Fin n} (h : wm κ = wm κ') :
    ∃ σ : Equiv.Perm (Fin a), κ' = κ ∘ σ := by
  have hc : ∀ l, Fintype.card {r // κ' r = l} = Fintype.card {r // κ r = l} := fun l => by
    rw [card_fiber_eq_count, card_fiber_eq_count, h]
  let e : ∀ l, {r // κ' r = l} ≃ {r // κ r = l} := fun l => Fintype.equivOfCardEq (hc l)
  refine ⟨(Equiv.sigmaFiberEquiv κ').symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv κ)), funext fun r => ?_⟩
  exact ((e (κ' r)) ⟨r, rfl⟩).2.symm

theorem isSymmW_of_perm {a : ℕ} {y : (Fin a → Fin n) → ℝ}
    (hy : ∀ σ : Equiv.Perm (Fin a), ∀ κ, y (κ ∘ σ) = y κ) : IsSymmW y := by
  intro κ κ' h
  obtain ⟨σ, rfl⟩ := exists_perm_of_wm_eq h
  exact (hy σ κ).symm

/-! ### `⟨y, g^{⊗a}⟩` and its derivatives -/

/-- `⟨y, g^{⊗a}⟩ = ∑_κ y(κ) g^κ` for a function `y` of words. -/
noncomputable def evf {a : ℕ} (y : (Fin a → Fin n) → ℝ) : Pol n := ∑ κ, y κ • gw κ

theorem ev_eq_evf {a : ℕ} (T : VT n a) : ev T = evf (fun κ => T κ) := rfl

theorem evf_succ {a : ℕ} (y : (Fin (a + 1) → Fin n) → ℝ) :
    evf y = ∑ j, X j * evf (fun κ => y (Fin.cons j κ)) := by
  unfold evf
  rw [sum_words_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [gw_cons, mul_smul_comm]

theorem evf_zero_eq (y : (Fin 0 → Fin n) → ℝ) : evf y = C (y Fin.elim0) := by
  unfold evf
  rw [sum_words_zero, gw_elim0, smul_eq_C_mul, mul_one]

theorem isSymmW_cons {a : ℕ} {y : (Fin (a + 1) → Fin n) → ℝ} (hy : IsSymmW y) (j : Fin n) :
    IsSymmW (fun κ : Fin a → Fin n => y (Fin.cons j κ)) :=
  fun κ κ' h => hy _ _ (by rw [wm_cons, wm_cons, h])

/-- `∂_i ⟨y, g^{⊗(m+1)}⟩ = (m + 1) ⟨y(i, ·), g^{⊗m}⟩` for symmetric `y`. -/
theorem pderiv_evf : ∀ (m : ℕ) (y : (Fin (m + 1) → Fin n) → ℝ), IsSymmW y → ∀ i : Fin n,
    pderiv i (evf y) = ((m + 1 : ℕ) : ℝ) • evf (fun κ => y (Fin.cons i κ))
  | 0, y, _, i => by
    rw [evf_succ, map_sum]
    simp only [Derivation.leibniz, pderiv_X, evf_zero_eq, pderiv_C, zero_add, smul_eq_mul]
    simp [Pi.single_apply]
  | m + 1, y, hy, i => by
    rw [evf_succ, map_sum]
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul]
    have hih : ∀ j, pderiv i (evf (fun κ : Fin (m + 1) → Fin n => y (Fin.cons j κ))) =
        ((m + 1 : ℕ) : ℝ) • evf (fun κ : Fin m → Fin n => y (Fin.cons i (Fin.cons j κ))) := by
      intro j
      rw [pderiv_evf m _ (isSymmW_cons hy j) i]
      congr 2
      funext κ
      exact hy _ _ (by simp only [wm_cons, Multiset.cons_swap])
    simp only [hih, Finset.sum_add_distrib]
    have h1 : ∑ j, X j * (((m + 1 : ℕ) : ℝ) • evf (fun κ : Fin m → Fin n =>
        y (Fin.cons i (Fin.cons j κ)))) =
        ((m + 1 : ℕ) : ℝ) • evf (fun κ => y (Fin.cons i κ)) := by
      rw [evf_succ (fun κ => y (Fin.cons i κ)), Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm]
    have h2 : ∑ j, evf (fun κ : Fin (m + 1) → Fin n => y (Fin.cons j κ)) *
        (Pi.single (M := fun _ : Fin n => Pol n) i 1 j) = evf (fun κ => y (Fin.cons i κ)) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
        (fun h => absurd (mem_univ i) h)]
      simp
    rw [h1, h2]
    push_cast
    simp only [add_smul, one_smul]

theorem isSymmW_append_cast {a m h : ℕ} (ha : a = m + h) {y : (Fin a → Fin n) → ℝ}
    (hy : IsSymmW y) (k : Fin h → Fin n) :
    IsSymmW (fun κ : Fin m → Fin n => y (fun r => Fin.append κ k (Fin.cast ha r))) :=
  fun κ κ' hκ => hy _ _ (by rw [wm_cast, wm_cast, wm_append, wm_append, hκ])

/-- **Derivatives of a symmetric form**: for `a = m + h` and `k ∈ [n]^h`,
`∂_k ⟨y, g^{⊗a}⟩ = a!/m! ⟨y(·, k), g^{⊗m}⟩`. -/
theorem dw_evf : ∀ (h m a : ℕ) (ha : a = m + h) (y : (Fin a → Fin n) → ℝ), IsSymmW y →
    ∀ k : Fin h → Fin n,
      dw k (evf y) = ((a.descFactorial h : ℕ) : ℝ) •
        evf (fun κ : Fin m → Fin n => y (fun r => Fin.append κ k (Fin.cast ha r)))
  | 0, m, a, ha, y, hy, k => by
    have ha' : a = m := by omega
    subst ha'
    rw [dw_zero, Nat.descFactorial_zero, Nat.cast_one, one_smul]
    unfold evf
    refine Finset.sum_congr rfl fun κ _ => ?_
    congr 1
    exact hy _ _ (by rw [wm_cast, wm_append, wm_zero, add_zero])
  | h + 1, m, a, ha, y, hy, k => by
    rw [dw_succ, dw_evf h (m + 1) a (by omega) y hy (Fin.tail k), Derivation.map_smul,
      pderiv_evf m _ (isSymmW_append_cast (by omega) hy _) (k 0), smul_smul]
    congr 1
    · rw [Nat.descFactorial_succ, show a - h = m + 1 by omega]
      push_cast; ring
    · congr 1
      funext κ
      refine hy _ _ ?_
      rw [wm_cast, wm_cast, wm_append, wm_append, wm_cons, ← Fin.cons_self_tail k, wm_cons,
        Multiset.cons_add, Multiset.add_cons]
      rfl

theorem dw_evf_of_lt {a h : ℕ} (hlt : a < h) (y : (Fin a → Fin n) → ℝ) (k : Fin h → Fin n) :
    dw k (evf y) = 0 :=
  dw_eq_zero ((degLT_ev (WithLp.toLp 2 y)).mono (by omega)) k

end CommunicationComplexity.SubpolyRank.Heat.Initial
