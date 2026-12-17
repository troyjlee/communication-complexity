import CommunicationComplexity.Bounds.SubpolyRank.Heat.FockModel
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Lemma 3.2: the product rule estimate in the Fock model

Lemma 3.2 of Luo (§3.2, lines 287–313 of the source), proved for real polynomials with the
Fock form `⟨g^α, g^β⟩ = α! [α = β]` of `Heat/FockModel.lean` (`fock`, `fockSq`), which is the
Gaussian `L²` form of the paper restricted to polynomials; no Gaussian measure is used.

* `fock_X_mul`: `∂_i^* = M_{g_i}`. `dop r` is `r(∂) = ∑_α r_α ∂^α`, defined on the monomial
  basis, and `fock_mul_dop` is `M_r^* = r(∂)` (the paper's `M_p^* = \bar p(∂)`; over `ℝ` there is
  no conjugation).
* `fock_mul_mul_expand`: the normal ordering `M_r^* M_q = ∑_h (1/h!) ∑_{ι ∈ [n]^h}
  M_{∂_ι q} M^*_{∂_ι r}`, in polarized form and indexed by ordered words `ι` instead of
  multi-indices (a multi-index `γ` with `|γ| = h` is the type of `h!/γ!` words). It is proved
  by induction on `r`, from the commutator `[r(∂), M_{g_i}] = (∂_i r)(∂)` (`dop_X_mul`) and the
  Leibniz rule for words (`dw_mul_X`). `fockSq_mul_expand` is the paper's
  `‖p q‖² = ∑_α w_α`.
* `sum_fockSq_pderiv_mul_le`: `∑_i ‖(∂_i p) q‖² ≤ d ‖p q‖²` for `deg p ≤ d`. Instead of the
  multiplicity count `(|α|)_h` of the paper (lines 309–312) it uses the recursion of the
  milestone-0 report (F11): one derivative multiplies the order-`k` part of the expansion
  by `k ≤ d`. Iterating gives `sum_fockSq_dw_mul_le` with the falling factorial `(d)_h`.
* `lemma32`: Lemma 3.2 for finite families (the Hilbert-space values of the paper, summed over
  component pairs), with `h` derivatives on the first factor and `j` on the second, in squared
  form.
-/

namespace CommunicationComplexity.SubpolyRank.Heat

open MvPolynomial Finset

variable {n : ℕ}

/-! ### The Fock form -/

theorem mfact_pos (α : Fin n →₀ ℕ) : 0 < (mfact α : ℝ) := by
  have : 0 < mfact α := Finset.prod_pos fun i _ => Nat.factorial_pos _
  exact_mod_cast this

/-- The Fock form as a sum over any finite set containing the support of `p`. -/
theorem fock_eq_left {p q : Pol n} {s : Finset (Fin n →₀ ℕ)} (hs : p.support ⊆ s) :
    fock p q = ∑ α ∈ s, (mfact α : ℝ) * p.coeff α * q.coeff α := by
  unfold fock
  have h1 : ∑ α ∈ p.support ∪ q.support, (mfact α : ℝ) * p.coeff α * q.coeff α =
      ∑ α ∈ p.support, (mfact α : ℝ) * p.coeff α * q.coeff α := by
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro α _ hα
    simp [notMem_support_iff.mp hα]
  have h2 : ∑ α ∈ s, (mfact α : ℝ) * p.coeff α * q.coeff α =
      ∑ α ∈ p.support, (mfact α : ℝ) * p.coeff α * q.coeff α := by
    symm
    apply Finset.sum_subset hs
    intro α _ hα
    simp [notMem_support_iff.mp hα]
  rw [h1, h2]

theorem fock_comm (p q : Pol n) : fock p q = fock q p := by
  unfold fock
  rw [Finset.union_comm]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- The Fock form as a sum over any finite set containing the support of `q`. -/
theorem fock_eq_right {p q : Pol n} {s : Finset (Fin n →₀ ℕ)} (hs : q.support ⊆ s) :
    fock p q = ∑ α ∈ s, (mfact α : ℝ) * p.coeff α * q.coeff α := by
  rw [fock_comm, fock_eq_left hs]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem fock_add_left (p p' q : Pol n) : fock (p + p') q = fock p q + fock p' q := by
  rw [fock_eq_right (s := q.support) subset_rfl, fock_eq_right (s := q.support) subset_rfl,
    fock_eq_right (s := q.support) subset_rfl, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by simp; ring

theorem fock_add_right (p q q' : Pol n) : fock p (q + q') = fock p q + fock p q' := by
  rw [fock_comm, fock_add_left, fock_comm q, fock_comm q']

theorem fock_smul_left (c : ℝ) (p q : Pol n) : fock (c • p) q = c * fock p q := by
  rw [fock_eq_right (s := q.support) subset_rfl, fock_eq_right (s := q.support) subset_rfl,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by simp; ring

theorem fock_smul_right (c : ℝ) (p q : Pol n) : fock p (c • q) = c * fock p q := by
  rw [fock_comm, fock_smul_left, fock_comm]

@[simp] theorem fock_zero_left (q : Pol n) : fock 0 q = 0 := by
  simp [fock]

@[simp] theorem fock_zero_right (p : Pol n) : fock p 0 = 0 := by
  rw [fock_comm, fock_zero_left]

theorem fock_neg_left (p q : Pol n) : fock (-p) q = -fock p q := by
  rw [show -p = (-1 : ℝ) • p by simp, fock_smul_left]; ring

theorem fock_sub_left (p p' q : Pol n) : fock (p - p') q = fock p q - fock p' q := by
  rw [sub_eq_add_neg, fock_add_left, fock_neg_left]; ring

theorem fock_sum_left {ι : Type*} (s : Finset ι) (p : ι → Pol n) (q : Pol n) :
    fock (∑ i ∈ s, p i) q = ∑ i ∈ s, fock (p i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, fock_add_left, ih]

theorem fock_sum_right {ι : Type*} (s : Finset ι) (p : Pol n) (q : ι → Pol n) :
    fock p (∑ i ∈ s, q i) = ∑ i ∈ s, fock p (q i) := by
  rw [fock_comm, fock_sum_left]
  exact Finset.sum_congr rfl fun i _ => fock_comm _ _

theorem fockSq_nonneg (p : Pol n) : 0 ≤ fockSq p := by
  unfold fockSq fock
  exact Finset.sum_nonneg fun α _ => by
    have := mfact_pos α
    rw [mul_assoc]
    exact mul_nonneg this.le (mul_self_nonneg _)

/-- `α! (α_i + 1) = (α + e_i)!`. -/
theorem mfact_add_single_nat (α : Fin n →₀ ℕ) (i : Fin n) :
    mfact (α + Finsupp.single i 1) = mfact α * (α i + 1) := by
  unfold mfact
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (α j).factorial) (Finset.mem_univ i)]
  have h1 : ∏ j ∈ univ.erase i, ((α + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial =
      ∏ j ∈ univ.erase i, (α j).factorial := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  rw [h1, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  ring

theorem mfact_add_single (α : Fin n →₀ ℕ) (i : Fin n) :
    (mfact (α + Finsupp.single i 1) : ℝ) = mfact α * (α i + 1) := by
  rw [mfact_add_single_nat]; push_cast; ring

/-- `∂_i^* = M_{g_i}` for the Fock form: `⟨g_i a, b⟩ = ⟨a, ∂_i b⟩`. -/
theorem fock_X_mul (i : Fin n) (a b : Pol n) : fock (X i * a) b = fock a (pderiv i b) := by
  classical
  rw [fock_eq_left (s := a.support.map (addRightEmbedding (Finsupp.single i 1)))
    (by rw [mul_comm, support_mul_X]), fock_eq_left (s := a.support) subset_rfl,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [addRightEmbedding_apply]
  rw [mul_comm (X i) a, coeff_mul_X, coeff_pderiv, mfact_add_single]
  ring

theorem fock_mul_X (i : Fin n) (a b : Pol n) : fock (a * X i) b = fock a (pderiv i b) := by
  rw [mul_comm, fock_X_mul]

/-! ### Partial derivatives along words -/

theorem pderiv_comm (i j : Fin n) (p : Pol n) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext m
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv,
    add_right_comm m (Finsupp.single i 1) (Finsupp.single j 1)]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases hij : i = j
  · subst hij; ring
  · simp [hij, Ne.symm hij]; ring

@[simp] theorem dw_zero (ι : Fin 0 → Fin n) (p : Pol n) : dw ι p = p := rfl

theorem dw_cons {h : ℕ} (i : Fin n) (ι : Fin h → Fin n) (p : Pol n) :
    dw (Fin.cons i ι : Fin (h + 1) → Fin n) p = pderiv i (dw ι p) := by
  simp [dw, dwL]

theorem dw_succ {h : ℕ} (ι : Fin (h + 1) → Fin n) (p : Pol n) :
    dw ι p = pderiv (ι 0) (dw (Fin.tail ι) p) := by
  simp [dw, dwL]

theorem dw_add {h : ℕ} (ι : Fin h → Fin n) (p q : Pol n) : dw ι (p + q) = dw ι p + dw ι q :=
  map_add _ _ _

theorem dw_smul {h : ℕ} (ι : Fin h → Fin n) (c : ℝ) (p : Pol n) : dw ι (c • p) = c • dw ι p :=
  map_smul _ _ _

@[simp] theorem dw_zero_poly {h : ℕ} (ι : Fin h → Fin n) : dw ι (0 : Pol n) = 0 := map_zero _

theorem dw_pderiv {h : ℕ} (ι : Fin h → Fin n) (i : Fin n) (p : Pol n) :
    dw ι (pderiv i p) = pderiv i (dw ι p) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [dw_succ, dw_succ, ih, pderiv_comm]

theorem dw_insertNth {h : ℕ} (m : Fin (h + 1)) (i : Fin n) (ι : Fin h → Fin n) (p : Pol n) :
    dw (Fin.insertNth m i ι : Fin (h + 1) → Fin n) p = dw ι (pderiv i p) := by
  induction h with
  | zero =>
    have hm : m = 0 := Fin.fin_one_eq_zero m
    subst hm
    rw [Fin.insertNth_zero', dw_cons]
    rfl
  | succ h ih =>
    refine Fin.cases ?_ (fun m' => ?_) m
    · rw [Fin.insertNth_zero', dw_cons, dw_pderiv]
    · rw [← Fin.cons_self_tail ι, Fin.insertNth_succ_cons, dw_cons, ih, dw_cons]

theorem removeNth_succ_cons {α : Type*} {h : ℕ} (m : Fin (h + 1)) (j : α)
    (ι : Fin (h + 1) → α) :
    Fin.removeNth m.succ (Fin.cons j ι : Fin (h + 2) → α) = Fin.cons j (Fin.removeNth m ι) := by
  funext k
  refine Fin.cases ?_ (fun k' => ?_) k
  · simp [Fin.removeNth_apply]
  · simp [Fin.removeNth_apply, Fin.succ_succAbove_succ]

/-- The Leibniz rule for `∂_ι (p g_i)`: the derivatives either all hit `p`, or one of them
(at a position `m` with `ι_m = i`) hits `g_i`. -/
theorem dw_mul_X {h : ℕ} (ι : Fin (h + 1) → Fin n) (i : Fin n) (p : Pol n) :
    dw ι (p * X i) = dw ι p * X i +
      ∑ m : Fin (h + 1), if ι m = i then dw (Fin.removeNth m ι) p else 0 := by
  classical
  induction h with
  | zero =>
    rw [dw_succ, dw_succ, Fin.sum_univ_one]
    simp only [dw_zero, Derivation.leibniz, pderiv_X, smul_eq_mul]
    by_cases hi : ι 0 = i
    · subst hi; simp; ring
    · simp [hi, Ne.symm hi]; ring
  | succ h ih =>
    rw [← Fin.cons_self_tail ι]
    set j := ι 0
    set ι' := Fin.tail ι
    rw [dw_cons, ih, dw_cons, map_add, map_sum, Derivation.leibniz, pderiv_X]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [smul_eq_mul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_succ,
      removeNth_succ_cons, dw_cons]
    have : ∀ m : Fin (h + 1), pderiv j (if ι' m = i then dw (Fin.removeNth m ι') p else 0) =
        if ι' m = i then pderiv j (dw (Fin.removeNth m ι') p) else 0 := fun m => by
      split_ifs <;> simp
    simp only [this]
    by_cases hji : j = i
    · rw [hji]; simp; ring
    · simp [hji, Ne.symm hji]; ring

/-! ### Degree bounds -/

/-- Every monomial of `p` has degree less than `N`. -/
def DegLT (p : Pol n) (N : ℕ) : Prop := ∀ α ∈ p.support, α.degree < N

theorem DegLT.mono {p : Pol n} {N N' : ℕ} (h : DegLT p N) (hN : N ≤ N') : DegLT p N' :=
  fun α hα => (h α hα).trans_le hN

theorem DegLT.eq_zero {p : Pol n} (h : DegLT p 0) : p = 0 := by
  by_contra hp
  obtain ⟨α, hα⟩ := support_nonempty.mpr hp
  exact Nat.not_lt_zero _ (h α hα)

theorem DegLT.pderiv {p : Pol n} {N : ℕ} (h : DegLT p (N + 1)) (i : Fin n) :
    DegLT (pderiv i p) N := by
  intro α hα
  rw [mem_support_iff, coeff_pderiv] at hα
  have h1 : p.coeff (α + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hα
  have := h _ (mem_support_iff.mpr h1)
  rw [map_add, Finsupp.degree_single] at this
  omega

theorem DegLT.dw {p : Pol n} {N h : ℕ} (hp : DegLT p (N + h)) (ι : Fin h → Fin n) :
    DegLT (dw ι p) N := by
  induction h generalizing N with
  | zero => exact hp
  | succ h ih =>
    rw [dw_succ]
    exact (ih (N := N + 1) (by rw [show N + 1 + h = N + (h + 1) by omega]; exact hp) _).pderiv _

theorem dw_eq_zero {p : Pol n} {h : ℕ} (hp : DegLT p h) (ι : Fin h → Fin n) : dw ι p = 0 :=
  (DegLT.dw (N := 0) (by simpa using hp) ι).eq_zero

theorem degLT_zero (N : ℕ) : DegLT (0 : Pol n) N := by
  intro α hα; simp at hα

theorem DegLT.add {p q : Pol n} {N : ℕ} (hp : DegLT p N) (hq : DegLT q N) : DegLT (p + q) N :=
  fun α hα => by
    classical
    rcases Finset.mem_union.mp (support_add hα) with h | h
    · exact hp α h
    · exact hq α h

theorem DegLT.smul {p : Pol n} {N : ℕ} (hp : DegLT p N) (c : ℝ) : DegLT (c • p) N :=
  fun α hα => hp α (support_smul hα)

theorem degLT_sum {ι : Type*} (s : Finset ι) {p : ι → Pol n} {N : ℕ}
    (h : ∀ i ∈ s, DegLT (p i) N) : DegLT (∑ i ∈ s, p i) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degLT_zero N
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem degLT_monomial_of_mem {p : Pol n} {N : ℕ} (hp : DegLT p N) {α : Fin n →₀ ℕ}
    (hα : α ∈ p.support) (c : ℝ) : DegLT (monomial α c) N := by
  intro β hβ
  classical
  rw [support_monomial] at hβ
  split_ifs at hβ
  · simp at hβ
  · rw [Finset.mem_singleton.mp hβ]; exact hp α hα

theorem DegLT.of_mul_X {p : Pol n} {N : ℕ} {i : Fin n} (h : DegLT (p * X i) (N + 1)) :
    DegLT p N := by
  intro α hα
  have : α + Finsupp.single i 1 ∈ (p * X i).support := by
    rw [mem_support_iff, coeff_mul_X]; exact mem_support_iff.mp hα
  have := h _ this
  rw [map_add, Finsupp.degree_single] at this
  omega

/-! ### The adjoint of multiplication: `r(∂)` -/

/-- `∏_i γ_i! / (γ_i - α_i)!`, zero unless `α ≤ γ`. -/
def mdesc (γ α : Fin n →₀ ℕ) : ℕ := ∏ i, (γ i).descFactorial (α i)

/-- `∂^α` as a linear map: `g^γ ↦ (γ!/(γ-α)!) g^{γ-α}`. -/
noncomputable def dmono (α : Fin n →₀ ℕ) : Pol n →ₗ[ℝ] Pol n :=
  (basisMonomials (Fin n) ℝ).constr ℝ fun γ => (mdesc γ α : ℝ) • monomial (γ - α) 1

theorem dmono_monomial (α γ : Fin n →₀ ℕ) (c : ℝ) :
    dmono α (monomial γ c) = (c * mdesc γ α) • monomial (γ - α) 1 := by
  have : monomial γ c = c • (basisMonomials (Fin n) ℝ) γ := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, dmono, Module.Basis.constr_basis, smul_smul]

theorem pol_linearMap_ext {f g : Pol n →ₗ[ℝ] Pol n}
    (h : ∀ γ, f (monomial γ 1) = g (monomial γ 1)) : f = g :=
  (basisMonomials (Fin n) ℝ).ext fun γ => by rw [coe_basisMonomials]; exact h γ

theorem dmono_zero : dmono (0 : Fin n →₀ ℕ) = LinearMap.id := by
  refine pol_linearMap_ext fun γ => ?_
  rw [dmono_monomial]
  simp [mdesc]

theorem mdesc_add_single (γ α : Fin n →₀ ℕ) (i : Fin n) :
    mdesc γ (α + Finsupp.single i 1) = (γ i - α i) * mdesc γ α := by
  unfold mdesc
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (γ j).descFactorial (α j)) (Finset.mem_univ i)]
  have h1 : ∏ j ∈ univ.erase i, (γ j).descFactorial ((α + Finsupp.single i 1 : Fin n →₀ ℕ) j) =
      ∏ j ∈ univ.erase i, (γ j).descFactorial (α j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  rw [h1, Finsupp.add_apply, Finsupp.single_eq_same, Nat.descFactorial_succ]
  ring

/-- `∂_i ∘ ∂^α = ∂^{α + e_i}`. -/
theorem pderiv_dmono (α : Fin n →₀ ℕ) (i : Fin n) (q : Pol n) :
    pderiv i (dmono α q) = dmono (α + Finsupp.single i 1) q := by
  have := pol_linearMap_ext (f := (pderiv (R := ℝ) i).toLinearMap ∘ₗ dmono α)
    (g := dmono (α + Finsupp.single i 1)) fun γ => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Derivation.coeFn_coe]
      rw [dmono_monomial, dmono_monomial, Derivation.map_smul, pderiv_monomial, mdesc_add_single,
        smul_monomial, smul_monomial]
      simp only [Finsupp.tsub_apply, smul_eq_mul, one_mul, mul_one]
      rw [tsub_add_eq_tsub_tsub]
      push_cast
      ring_nf
  exact LinearMap.congr_fun this q

/-- `∂^α ∘ ∂_i = ∂^{α + e_i}`. -/
theorem dmono_pderiv (α : Fin n →₀ ℕ) (i : Fin n) (q : Pol n) :
    dmono α (pderiv i q) = dmono (α + Finsupp.single i 1) q := by
  have := pol_linearMap_ext (f := dmono α ∘ₗ (pderiv (R := ℝ) i).toLinearMap)
    (g := dmono (α + Finsupp.single i 1)) fun γ => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Derivation.coeFn_coe]
      rw [pderiv_monomial, dmono_monomial, dmono_monomial]
      by_cases hγ : γ i = 0
      · have h0 : mdesc γ (α + Finsupp.single i 1) = 0 := by
          rw [mdesc_add_single, hγ, Nat.zero_sub, zero_mul]
        simp [hγ, h0]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hγ
        have hmd : mdesc γ (α + Finsupp.single i 1) =
            γ i * mdesc (γ - Finsupp.single i 1) α := by
          unfold mdesc
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ (fun j => ((γ - Finsupp.single i 1 : Fin n →₀ ℕ) j).descFactorial
              (α j)) (Finset.mem_univ i)]
          have h1 : ∏ j ∈ univ.erase i,
              (γ j).descFactorial ((α + Finsupp.single i 1 : Fin n →₀ ℕ) j) =
              ∏ j ∈ univ.erase i, ((γ - Finsupp.single i 1 : Fin n →₀ ℕ) j).descFactorial (α j) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            rw [Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero, Nat.sub_zero]
          rw [h1, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, hk,
            Nat.succ_descFactorial_succ, Nat.succ_sub_one]
          simp only [Nat.succ_eq_add_one]
          ring
        rw [hmd, tsub_add_eq_tsub_tsub_swap]
        push_cast
        ring_nf
  exact LinearMap.congr_fun this q

theorem pderiv_dmono_comm (α : Fin n →₀ ℕ) (i : Fin n) (q : Pol n) :
    pderiv i (dmono α q) = dmono α (pderiv i q) := by
  rw [pderiv_dmono, dmono_pderiv]

/-- `r(∂) = ∑_α r_α ∂^α`, the Fock adjoint of multiplication by `r`. -/
noncomputable def dop (r : Pol n) : Pol n →ₗ[ℝ] Pol n :=
  ∑ α ∈ r.support, r.coeff α • dmono α

theorem dop_eq_sum {r : Pol n} {s : Finset (Fin n →₀ ℕ)} (hs : r.support ⊆ s) :
    dop r = ∑ α ∈ s, r.coeff α • dmono α := by
  unfold dop
  apply Finset.sum_subset hs
  intro α _ hα
  simp [notMem_support_iff.mp hα]

theorem dop_add (r r' : Pol n) : dop (r + r') = dop r + dop r' := by
  classical
  rw [dop_eq_sum (s := r.support ∪ r'.support) support_add,
    dop_eq_sum (s := r.support ∪ r'.support) subset_union_left,
    dop_eq_sum (s := r.support ∪ r'.support) subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by simp [add_smul]

theorem dop_smul (c : ℝ) (r : Pol n) : dop (c • r) = c • dop r := by
  rw [dop_eq_sum (s := r.support) (support_smul), dop_eq_sum (s := r.support) subset_rfl,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ => by simp [smul_smul]

@[simp] theorem dop_zero : dop (0 : Pol n) = 0 := by simp [dop]

theorem dop_C (c : ℝ) : dop (C c : Pol n) = c • LinearMap.id := by
  classical
  rw [dop_eq_sum (s := {0}) (by
    intro α hα; rw [mem_support_iff, coeff_C] at hα; split_ifs at hα with h
    · exact Finset.mem_singleton.mpr h.symm
    · exact absurd rfl hα), Finset.sum_singleton, coeff_zero_C, dmono_zero]

theorem dop_mul_X (r : Pol n) (i : Fin n) (q : Pol n) :
    dop (r * X i) q = dop r (pderiv i q) := by
  classical
  rw [dop_eq_sum (s := r.support.map (addRightEmbedding (Finsupp.single i 1)))
    (by rw [support_mul_X]), dop_eq_sum (s := r.support) subset_rfl, Finset.sum_map]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, addRightEmbedding_apply, coeff_mul_X,
    dmono_pderiv]

theorem pderiv_dop (r : Pol n) (i : Fin n) (q : Pol n) :
    pderiv i (dop r q) = dop r (pderiv i q) := by
  simp only [dop, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, Derivation.map_smul,
    pderiv_dmono_comm]

/-- **`M_r^* = r(∂)`** for the Fock form: `⟨r s, q⟩ = ⟨s, r(∂) q⟩`. -/
theorem fock_mul_dop (r s q : Pol n) : fock (r * s) q = fock s (dop r q) := by
  induction r using MvPolynomial.induction_on generalizing s with
  | C c =>
    rw [dop_C, C_mul', fock_smul_left]
    simp [fock_smul_right]
  | add r r' hr hr' =>
    rw [add_mul, fock_add_left, hr, hr', dop_add, LinearMap.add_apply, fock_add_right]
  | mul_X r i hr =>
    rw [show r * X i * s = r * (X i * s) by ring, hr, fock_X_mul, pderiv_dop, dop_mul_X]

theorem dop_sum {ι : Type*} (s : Finset ι) (f : ι → Pol n) :
    dop (∑ i ∈ s, f i) = ∑ i ∈ s, dop (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, dop_add, ih]

/-- The commutator `[r(∂), M_{g_i}] = (∂_i r)(∂)`. -/
theorem dop_X_mul (f : Pol n) (i : Fin n) (a : Pol n) :
    dop f (X i * a) = X i * dop f a + dop (pderiv i f) a := by
  classical
  induction f using MvPolynomial.induction_on generalizing a with
  | C c => simp [dop_C]
  | add f g hf hg =>
    rw [dop_add, LinearMap.add_apply, hf, hg, map_add, dop_add, LinearMap.add_apply,
      LinearMap.add_apply]
    ring
  | mul_X f j hf =>
    rw [dop_mul_X, dop_mul_X]
    by_cases hij : i = j
    · subst hij
      have e1 : pderiv i (X i * a) = X i * pderiv i a + a := by
        rw [Derivation.leibniz, pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one]
      have e2 : pderiv i (f * X i) = pderiv i f * X i + f := by
        rw [Derivation.leibniz, pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one]; ring
      rw [e1, e2, map_add, hf, dop_add, LinearMap.add_apply, dop_mul_X]
      ring
    · have e1 : pderiv j (X i * a) = X i * pderiv j a := by
        rw [Derivation.leibniz, pderiv_X_of_ne hij, smul_eq_mul, smul_zero, add_zero]
      have e2 : pderiv i (f * X j) = pderiv i f * X j := by
        rw [Derivation.leibniz, pderiv_X_of_ne (Ne.symm hij), smul_eq_mul, mul_zero, zero_add,
          smul_eq_mul, mul_comm]
      rw [e1, e2, hf, dop_mul_X]

/-! ### Normal ordering of `M_r^* M_q` -/

theorem degLT_C (c : ℝ) : DegLT (C c : Pol n) 1 := by
  intro α hα
  classical
  rw [mem_support_iff, coeff_C] at hα
  split_ifs at hα with h
  · rw [← h, map_zero]; exact Nat.one_pos
  · exact absurd rfl hα

theorem sum_words_zero {M : Type*} [AddCommMonoid M] (F : (Fin 0 → Fin n) → M) :
    ∑ ι : Fin 0 → Fin n, F ι = F Fin.elim0 := by
  rw [Fintype.sum_unique]
  congr 1

/-- Splitting a function on `Fin (d + 1)` into its value at `0` and its tail. -/
theorem sum_fun_succ {M : Type*} [AddCommMonoid M] {α : Type*} [Fintype α] {d : ℕ}
    (F : (Fin (d + 1) → α) → M) :
    ∑ a, F a = ∑ a₀, ∑ a' : Fin d → α, F (Fin.cons a₀ a') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => α)) _ _ fun x => rfl).symm

/-- Splitting a word of length `h + 1` into its first letter and the rest. -/
theorem sum_words_succ {M : Type*} [AddCommMonoid M] {h : ℕ}
    (F : (Fin (h + 1) → Fin n) → M) :
    ∑ ι : Fin (h + 1) → Fin n, F ι = ∑ i, ∑ ι : Fin h → Fin n, F (Fin.cons i ι) :=
  sum_fun_succ F

/-- Inserting the letter `i` at position `m`. -/
theorem sum_words_insertNth {M : Type*} [AddCommMonoid M] {h : ℕ} (m : Fin (h + 1))
    (F : (Fin (h + 1) → Fin n) → M) :
    ∑ ι : Fin (h + 1) → Fin n, F ι = ∑ i, ∑ ι : Fin h → Fin n, F (Fin.insertNth m i ι) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => Fin n) m) _ _ fun x => rfl).symm

/-- The Leibniz terms of `∂_ι (r g_i)` paired against `(∂_ι q)(∂) a`: each of the `h + 1`
positions carrying the letter `i` contributes the same sum over words of length `h`. -/
theorem sum_words_mul_X (q r a b : Pol n) (i : Fin n) (h : ℕ) :
    ∑ ι : Fin (h + 1) → Fin n, fock (dop (dw ι q) a) (dop (dw ι (r * X i)) b) =
      ∑ ι : Fin (h + 1) → Fin n, fock (dop (dw ι q) a) (dop (dw ι r * X i) b) +
      (h + 1 : ℝ) * ∑ ι : Fin h → Fin n,
        fock (dop (dw ι (pderiv i q)) a) (dop (dw ι r) b) := by
  classical
  simp only [dw_mul_X, dop_add, LinearMap.add_apply, fock_add_right, Finset.sum_add_distrib,
    dop_sum, LinearMap.sum_apply, fock_sum_right]
  congr 1
  rw [Finset.sum_comm]
  have hm : ∀ m : Fin (h + 1), ∑ ι : Fin (h + 1) → Fin n,
      fock (dop (dw ι q) a) (dop (if ι m = i then dw (Fin.removeNth m ι) r else 0) b) =
      ∑ ι : Fin h → Fin n, fock (dop (dw ι (pderiv i q)) a) (dop (dw ι r) b) := by
    intro m
    rw [sum_words_insertNth m]
    simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth, dw_insertNth]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [Finset.sum_congr rfl fun m _ => hm m, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **Normal ordering of `M_r^* M_q`** (paper, proof of Lemma 3.2), polarized:
if every monomial of `q` has degree at most `H`, then for all `r, a, b`,
`⟨r a, q b⟩ = ∑_{h ≤ H} (1/h!) ∑_{ι ∈ [n]^h} ⟨(∂_ι q)(∂) a, (∂_ι r)(∂) b⟩`. -/
theorem fock_mul_mul_expand {q : Pol n} {H : ℕ} (hq : DegLT q (H + 1)) (r a b : Pol n) :
    fock (r * a) (q * b) = ∑ h ∈ range (H + 1), ((h.factorial : ℝ))⁻¹ *
      ∑ ι : Fin h → Fin n, fock (dop (dw ι q) a) (dop (dw ι r) b) := by
  induction r using MvPolynomial.induction_on generalizing a b with
  | C c =>
    rw [Finset.sum_eq_single 0]
    · rw [sum_words_zero, C_mul', fock_smul_left, fock_comm, fock_mul_dop, dw_zero, dw_zero,
        dop_C, LinearMap.smul_apply, LinearMap.id_apply, fock_smul_right, fock_comm]
      simp
    · intro h _ h0
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ι _ => ?_)
      rw [dw_eq_zero ((degLT_C c).mono (Nat.one_le_iff_ne_zero.mpr h0)), dop_zero,
        LinearMap.zero_apply, fock_zero_right]
    · intro h; simp at h
  | add r r' hr hr' =>
    rw [add_mul, fock_add_left, hr, hr', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [dw_add, dop_add, LinearMap.add_apply, fock_add_right]
  | mul_X r i hr =>
    rw [show r * X i * a = r * (X i * a) by ring, hr]
    simp only [dop_X_mul, fock_add_left, fock_X_mul, pderiv_dop, ← dop_mul_X, ← dw_pderiv,
      Finset.sum_add_distrib, mul_add]
    -- the `T`-terms: drop the vanishing top term
    have hT : ∑ ι : Fin H → Fin n, fock (dop (dw ι (pderiv i q)) a) (dop (dw ι r) b) = 0 :=
      Finset.sum_eq_zero fun ι _ => by
        rw [dw_eq_zero (hq.pderiv i) ι, dop_zero, LinearMap.zero_apply, fock_zero_left]
    rw [Finset.sum_range_succ (fun h => ((h.factorial : ℝ))⁻¹ * ∑ ι : Fin h → Fin n,
        fock (dop (dw ι (pderiv i q)) a) (dop (dw ι r) b)), hT, mul_zero, add_zero]
    -- the target: split off `h = 0`
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun h => ((h.factorial : ℝ))⁻¹ *
        ∑ ι : Fin h → Fin n, fock (dop (dw ι q) a) (dop (dw ι (r * X i)) b))]
    simp only [sum_words_mul_X, mul_add, Finset.sum_add_distrib]
    have hc : ∀ h : ℕ, (((h + 1).factorial : ℕ) : ℝ)⁻¹ * ((h + 1 : ℝ) *
        ∑ ι : Fin h → Fin n, fock (dop (dw ι (pderiv i q)) a) (dop (dw ι r) b)) =
        ((h.factorial : ℝ))⁻¹ *
        ∑ ι : Fin h → Fin n, fock (dop (dw ι (pderiv i q)) a) (dop (dw ι r) b) := by
      intro h
      rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc, mul_inv_rev, mul_assoc _ _ (h + 1 : ℝ)]
      rw [show ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 by push_cast; ring,
        inv_mul_cancel₀ (by positivity), mul_one]
    simp only [hc]
    simp only [dw_zero]
    ring

/-- `‖p q‖² = ∑_{h ≤ H} (1/h!) ∑_{ι ∈ [n]^h} ‖(∂_ι p)(∂) q‖²` when `deg p ≤ H`; this is the
identity `‖p q‖² = ∑_α w_α` of the proof of Lemma 3.2, written with ordered words. -/
theorem fockSq_mul_expand {p : Pol n} {H : ℕ} (hp : DegLT p (H + 1)) (q : Pol n) :
    fockSq (p * q) = ∑ h ∈ range (H + 1), ((h.factorial : ℝ))⁻¹ *
      ∑ ι : Fin h → Fin n, fockSq (dop (dw ι p) q) :=
  fock_mul_mul_expand hp p q q

/-! ### The estimate -/

/-- One derivative: `∑_i ‖(∂_i p) q‖² ≤ d ‖p q‖²` when `deg p ≤ d`. -/
theorem sum_fockSq_pderiv_mul_le {p : Pol n} {d : ℕ} (hp : DegLT p (d + 1)) (q : Pol n) :
    ∑ i, fockSq (pderiv i p * q) ≤ d * fockSq (p * q) := by
  set A : ℕ → ℝ := fun k => ∑ ι : Fin k → Fin n, fockSq (dop (dw ι p) q) with hA
  have hA0 : ∀ k, 0 ≤ A k := fun k => Finset.sum_nonneg fun ι _ => fockSq_nonneg _
  have hAd : A (d + 1) = 0 := Finset.sum_eq_zero fun ι _ => by
    rw [dw_eq_zero hp ι, dop_zero, LinearMap.zero_apply]; simp [fockSq]
  have h1 : ∑ i, fockSq (pderiv i p * q) =
      ∑ h ∈ range (d + 1), ((h.factorial : ℝ))⁻¹ * A (h + 1) := by
    rw [Finset.sum_congr rfl fun i _ => fockSq_mul_expand ((hp.pderiv i).mono d.le_succ) q,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm, hA]
    simp only
    rw [sum_words_succ, Finset.sum_comm]
    simp only [dw_cons, dw_pderiv]
  have h2 : ∑ h ∈ range (d + 1), ((h.factorial : ℝ))⁻¹ * A (h + 1) =
      ∑ k ∈ range (d + 1), (k : ℝ) * (((k.factorial : ℝ))⁻¹ * A k) := by
    have e := Finset.sum_range_succ' (fun k => (k : ℝ) * (((k.factorial : ℝ))⁻¹ * A k)) (d + 1)
    rw [Finset.sum_range_succ, hAd, mul_zero, mul_zero, add_zero] at e
    rw [e]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
    have : ((h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h1, h2, fockSq_mul_expand hp q, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : (k : ℝ) ≤ d := by
    have := Finset.mem_range.mp hk
    exact_mod_cast Nat.lt_succ_iff.mp this
  exact mul_le_mul_of_nonneg_right hk'
    (mul_nonneg (inv_nonneg.mpr (by positivity)) (hA0 k))

theorem degLT_dw_sub {p : Pol n} {d : ℕ} (hp : DegLT p (d + 1)) {h : ℕ} (ι : Fin h → Fin n) :
    DegLT (dw ι p) (d - h + 1) := by
  by_cases hh : h ≤ d
  · exact DegLT.dw (by rw [show d - h + 1 + h = d + 1 by omega]; exact hp) ι
  · rw [dw_eq_zero (hp.mono (by omega)) ι]
    exact degLT_zero _

/-- `h` derivatives on one factor: `∑_{ι ∈ [n]^h} ‖(∂_ι p) q‖² ≤ (d)_h ‖p q‖²`. -/
theorem sum_fockSq_dw_mul_le {p : Pol n} {d : ℕ} (hp : DegLT p (d + 1)) (q : Pol n) (h : ℕ) :
    ∑ ι : Fin h → Fin n, fockSq (dw ι p * q) ≤ (d.descFactorial h : ℝ) * fockSq (p * q) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_words_succ, Finset.sum_comm]
    simp only [dw_cons]
    calc ∑ ι : Fin h → Fin n, ∑ i, fockSq (pderiv i (dw ι p) * q)
        ≤ ∑ ι : Fin h → Fin n, ((d - h : ℕ) : ℝ) * fockSq (dw ι p * q) :=
          Finset.sum_le_sum fun ι _ => sum_fockSq_pderiv_mul_le (degLT_dw_sub hp ι) q
      _ = ((d - h : ℕ) : ℝ) * ∑ ι : Fin h → Fin n, fockSq (dw ι p * q) := by
          rw [Finset.mul_sum]
      _ ≤ ((d - h : ℕ) : ℝ) * ((d.descFactorial h : ℝ) * fockSq (p * q)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (d.descFactorial (h + 1) : ℝ) * fockSq (p * q) := by
          rw [Nat.descFactorial_succ, Nat.cast_mul]; ring

theorem degLT_of_totalDegree_le {p : Pol n} {d : ℕ} (hp : p.totalDegree ≤ d) :
    DegLT p (d + 1) := fun _ hα => Nat.lt_succ_of_le ((le_totalDegree hα).trans hp)

/-- **Lemma 3.2**, the product rule estimate, in the Fock model over `ℝ` and in the form
the proof of Proposition 3.1 uses (referee note F9): for finite families `P_k`, `Q_{k'}` of
real polynomials of total degree at most `d` and `e`, and all `h, j`,
`∑_{k,k'} ∑_{ι ∈ [n]^h, ι' ∈ [n]^j} ‖∂_ι P_k · ∂_{ι'} Q_{k'}‖² ≤ (d)_h (e)_j ∑_{k,k'} ‖P_k Q_{k'}‖²`.
The families play the role of the Hilbert-space values in the paper (sum over component
pairs); the paper's statement is the square root of this one. -/
theorem lemma32 {κ κ' : Type*} [Fintype κ] [Fintype κ'] (P : κ → Pol n) (Q : κ' → Pol n)
    {d e : ℕ} (hP : ∀ k, (P k).totalDegree ≤ d) (hQ : ∀ k', (Q k').totalDegree ≤ e)
    (h j : ℕ) :
    ∑ k, ∑ k', ∑ ι : Fin h → Fin n, ∑ ι' : Fin j → Fin n, fockSq (dw ι (P k) * dw ι' (Q k')) ≤
      (d.descFactorial h * e.descFactorial j : ℝ) * ∑ k, ∑ k', fockSq (P k * Q k') := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k' _ => ?_
  calc ∑ ι : Fin h → Fin n, ∑ ι' : Fin j → Fin n, fockSq (dw ι (P k) * dw ι' (Q k'))
      = ∑ ι : Fin h → Fin n, ∑ ι' : Fin j → Fin n, fockSq (dw ι' (Q k') * dw ι (P k)) := by
        simp only [mul_comm]
    _ ≤ ∑ ι : Fin h → Fin n, (e.descFactorial j : ℝ) * fockSq (Q k' * dw ι (P k)) :=
        Finset.sum_le_sum fun ι _ =>
          sum_fockSq_dw_mul_le (degLT_of_totalDegree_le (hQ k')) _ j
    _ = (e.descFactorial j : ℝ) * ∑ ι : Fin h → Fin n, fockSq (dw ι (P k) * Q k') := by
        rw [Finset.mul_sum]; simp only [mul_comm (Q k')]
    _ ≤ (e.descFactorial j : ℝ) * ((d.descFactorial h : ℝ) * fockSq (P k * Q k')) :=
        mul_le_mul_of_nonneg_left
          (sum_fockSq_dw_mul_le (degLT_of_totalDegree_le (hP k)) _ h) (by positivity)
    _ = (d.descFactorial h * e.descFactorial j : ℝ) * fockSq (P k * Q k') := by ring

end CommunicationComplexity.SubpolyRank.Heat
