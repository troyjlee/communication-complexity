import CommunicationComplexity.Bounds.SubpolyRank.Heat.SharedFlow

/-!
# The norm of the kernel of (3.8)

Luo, §3.3, source lines 406–414 (milestone-0 report F23–F25): the kernel
`K = kE A h G Q`, `K_q = ∑_k (h)_{|k|} Σ_{h-|k|}((G · e_k)_q, ∂_k Q)`, satisfies
`∑_q ‖K_q‖² ≤ (u+1)^{2h} 32^h D^{3h} ∑_q ‖G_q Q‖²` when `h ≤ D` and `G`, `Q` have degree at
most `D` (`sum_fockSq_kE_le`).

The proof groups the assignments `k` by their derivative pattern `b` (the slots `r` with
`k r ∈ V`, `mask`):

* only patterns with `|b| ≤ h` contribute, and there are at most `(u+1)^h` of them
  (`card_masks_le`); Cauchy–Schwarz over patterns (`fockSq_sum_le_card`) costs this factor
  twice;
* for one pattern (`sum_fockSq_tM_le`), `Σ_{h'}` (`h' = h - |b|`) is written as an insertion
  `∑_ι g^ι Z_ι` (`sM_eq`), whose squared norm is at most `(2D)^{h'} ∑_ι ‖Z_ι‖²`
  (`fockSq_ins_le`); `Z` is
  the image of the family `∂_{k₁} G · ∂_{k₂} ∂_k Q` under a matrix that is slot multiplication on
  the `|b|` exposed external slots, the identity on the other external slots, and `μ₀` on the
  `h'` slots of `Σ_{h'}` (`mS`), whose squared operator norm is at most `16^{|b|} 16^{h'}`
  (`sqBound_emask`,
  `sqBound_unitSlot`, `SqBound.prod`); Lemma 3.2 (`lemma32`) and its one-sided iterate
  (`sum_fockSq_dopt_le`) then bound the family by `D^{2h'} D^{|b|} ∑_q ‖G_q Q‖²`.

The paper counts the assignments by `(1+u)^h` without spelling out the operator norms; here the
unit slots must have squared-norm bound exactly `1` (not `16`), since `u` can be as large as
`2D`. All the constants `16` below are upper bounds on squared operator norms (`SqBound`), not
norms.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Shared

open MvPolynomial Finset

variable {n : ℕ}

/-! ### Generic estimates -/

theorem fockSq_smul (c : ℝ) (p : Pol n) : fockSq (c • p) = c ^ 2 * fockSq p := by
  simp only [fockSq, fock_smul_left, fock_smul_right]
  ring

theorem fockSq_sum_le_card {ι : Type*} (s : Finset ι) (x : ι → Pol n) :
    fockSq (∑ i ∈ s, x i) ≤ s.card * ∑ i ∈ s, fockSq (x i) := by
  classical
  set t : Finset (Fin n →₀ ℕ) := s.biUnion fun i => (x i).support
  have ht : ∀ i ∈ s, (x i).support ⊆ t := fun i hi =>
    Finset.subset_biUnion_of_mem (fun i => (x i).support) hi
  have ht' : (∑ i ∈ s, x i).support ⊆ t := MvPolynomial.support_sum
  rw [fockSq_eq_sum ht', Finset.sum_congr rfl fun i hi => fockSq_eq_sum (ht i hi),
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [coeff_sum, ← Finset.mul_sum, mul_left_comm]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => (x i).coeff α)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cs
  exact mul_le_mul_of_nonneg_left cs (by exact_mod_cast (mfact_pos α).le)

/-- Tensor product of two matrices. -/
theorem SqBound.prod {β γ β' γ' : Type*} [Fintype β] [Fintype γ] [Fintype β'] [Fintype γ']
    {M : β → γ → ℝ} {M' : β' → γ' → ℝ} {c c' : ℝ} (hM : SqBound M c) (hM' : SqBound M' c')
    (hc : 0 ≤ c) :
    SqBound (fun (b : β × β') (g : γ × γ') => M b.1 g.1 * M' b.2 g.2) (c * c') := by
  intro x
  set y : β → γ' → ℝ := fun b g' => ∑ b', M' b' g' * x (b, b')
  have e : ∀ g : γ × γ', ∑ b : β × β', M b.1 g.1 * M' b.2 g.2 * x b = ∑ b, M b g.1 * y b g.2 :=
    fun g => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ => by ring
  simp only [e]
  calc ∑ g : γ × γ', (∑ b, M b g.1 * y b g.2) ^ 2
      = ∑ g' : γ', ∑ g : γ, (∑ b, M b g * y b g') ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ ∑ g' : γ', c * ∑ b, y b g' ^ 2 := Finset.sum_le_sum fun g' _ => hM fun b => y b g'
    _ = c * ∑ b, ∑ g', (∑ b', M' b' g' * x (b, b')) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ c * ∑ b, c' * ∑ b', x (b, b') ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hM' fun b' => x (b, b')) hc
    _ = c * c' * ∑ b : β × β', x b ^ 2 := by
        rw [Fintype.sum_prod_type, ← Finset.mul_sum, mul_assoc]

/-- The unit slot: `(x, none) ↦ x` has norm `1`. -/
theorem sqBound_unitSlot (A : HeatAlg n) :
    SqBound (fun (p : Option (Fin n) × Option (Fin n)) (z : Option (Fin n)) =>
      if p.2.isSome = false then A.c p.1 p.2 z else 0) 1 := by
  classical
  intro x
  have e : ∀ z, ∑ p : Option (Fin n) × Option (Fin n),
      (if p.2.isSome = false then A.c p.1 p.2 z else 0) * x p = x (z, none) := by
    intro z
    rw [Finset.sum_eq_single (z, none)]
    · simp [unit_left]
    · intro p _ hp
      rcases p with ⟨a, _ | k⟩
      · simp only [Option.isSome_none, unit_left]
        have : a ≠ z := fun h => hp (by rw [h])
        simp [this]
      · simp
    · simp
  simp only [e, one_mul]
  let f : Option (Fin n) ↪ Option (Fin n) × Option (Fin n) :=
    ⟨fun z => (z, none), fun a b h => (Prod.mk.inj h).1⟩
  calc ∑ z, x (z, none) ^ 2 = ∑ p ∈ Finset.univ.map f, x p ^ 2 := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ p, x p ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun p _ _ => sq_nonneg _

/-- A slot with mask bit `bb`: multiplication by `e_k`, `k ∈ V` (bit `true`, squared operator
norm at most `16`) or by the unit (bit `false`, squared operator norm at most `1`). -/
theorem sqBound_slot (A : HeatAlg n) (bb : Bool) :
    SqBound (fun (p : Option (Fin n) × Option (Fin n)) (z : Option (Fin n)) =>
      if p.2.isSome = bb then A.c p.1 p.2 z else 0) (if bb then 16 else 1) := by
  cases bb
  · exact sqBound_unitSlot A
  · exact (sqBound_mul A).mask (by norm_num) _

/-- The slots hit by a derivative. -/
def mask {u : ℕ} (k : Fin u → Option (Fin n)) : Fin u → Bool := fun r => (k r).isSome

/-- The number of `true` bits. -/
def cnt {u : ℕ} (b : Fin u → Bool) : ℕ := ∑ r, if b r then 1 else 0

theorem wt_eq_cnt {u : ℕ} (k : Fin u → Option (Fin n)) : wt k = cnt (mask k) := rfl

/-- The indicator of the mask `b`. -/
noncomputable def ind {u : ℕ} (b : Fin u → Bool) (k : Fin u → Option (Fin n)) : ℝ :=
  if mask k = b then 1 else 0

theorem prod_ite_mask {u : ℕ} (b : Fin u → Bool) (f : Fin u → ℝ)
    (k : Fin u → Option (Fin n)) :
    ∏ r, (if (k r).isSome = b r then f r else 0) = ind b k * ∏ r, f r := by
  classical
  rw [Finset.prod_ite_zero, ind]
  by_cases h : mask k = b
  · have h' : ∀ i ∈ (Finset.univ : Finset (Fin u)), (k i).isSome = b i :=
      fun r _ => congrFun h r
    rw [ite_eq_left h', ite_eq_left h, one_mul]
  · have h' : ¬ ∀ i ∈ (Finset.univ : Finset (Fin u)), (k i).isSome = b i :=
      fun h' => h (funext fun r => h' r (Finset.mem_univ r))
    rw [ite_eq_right h', ite_eq_right h, zero_mul]

theorem prod_slot_const {u : ℕ} (b : Fin u → Bool) :
    ∏ r, (if b r then (16 : ℝ) else 1) = 16 ^ cnt b := by
  rw [cnt, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun r _ => by split_ifs <;> simp

/-- Slot multiplication on the external indices, restricted to the mask `b`, has squared
operator norm at most `16^{|b|}`. -/
theorem sqBound_emask (A : HeatAlg n) {u : ℕ} (b : Fin u → Bool) :
    SqBound (fun (p : (Fin u → Option (Fin n)) × (Fin u → Option (Fin n)))
      (κ' : Fin u → Option (Fin n)) => ind b p.2 * ∏ r, A.c (p.1 r) (p.2 r) (κ' r))
      (16 ^ cnt b) := by
  have h := sqBound_pi (fun r => fun (p : Option (Fin n) × Option (Fin n)) z =>
    if p.2.isSome = b r then A.c p.1 p.2 z else 0) (fun r => if b r then 16 else 1)
    (fun r => sqBound_slot A (b r)) (fun r => by split_ifs <;> norm_num)
  rw [prod_slot_const] at h
  have h2 := h.equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm
  intro x
  convert h2 x using 4 with κ' _ p _
  simp only
  rw [← prod_ite_mask]
  rfl

theorem ind_mul_self {u : ℕ} (b : Fin u → Bool) (k : Fin u → Option (Fin n)) :
    ind b k * ind b k = ind b k := by
  unfold ind; split_ifs <;> norm_num

theorem ind_nonneg {u : ℕ} (b : Fin u → Bool) (k : Fin u → Option (Fin n)) : 0 ≤ ind b k := by
  unfold ind; split_ifs <;> norm_num

theorem ind_cons {u : ℕ} (b : Fin (u + 1) → Bool) (a : Option (Fin n))
    (k : Fin u → Option (Fin n)) :
    ind b (Fin.cons a k : Fin (u + 1) → Option (Fin n)) =
      (if a.isSome = b 0 then 1 else 0) * ind (Fin.tail b) k := by
  have e : mask (Fin.cons a k : Fin (u + 1) → Option (Fin n)) = Fin.cons a.isSome (mask k) := by
    funext r
    refine Fin.cases rfl (fun r => rfl) r
  have hiff : mask (Fin.cons a k : Fin (u + 1) → Option (Fin n)) = b ↔
      a.isSome = b 0 ∧ mask k = Fin.tail b := by
    rw [e]
    constructor
    · intro h
      exact ⟨by simpa using congrFun h 0, funext fun r => by simpa [Fin.tail] using congrFun h r.succ⟩
    · rintro ⟨h1, h2⟩
      rw [← Fin.cons_self_tail b, h1, h2]
  unfold ind
  by_cases h1 : a.isSome = b 0 <;> by_cases h2 : mask k = Fin.tail b <;> simp [hiff, h1, h2]

theorem cnt_cons {u : ℕ} (b : Fin (u + 1) → Bool) :
    cnt b = (if b 0 then 1 else 0) + cnt (Fin.tail b) := by
  simp only [cnt, Fin.sum_univ_succ]
  rfl

/-- `∑_{k with mask b} ‖P ∂_k Q‖² ≤ D^{|b|} ‖P Q‖²` (Lemma 3.2 with one factor, iterated). -/
theorem sum_fockSq_dopt_le : ∀ {u : ℕ} (b : Fin u → Bool) (P Q : Pol n) {D : ℕ},
    Q.totalDegree ≤ D →
      ∑ k : Fin u → Option (Fin n), ind b k * fockSq (P * dopt k Q) ≤
        (D : ℝ) ^ cnt b * fockSq (P * Q)
  | 0, b, P, Q, D, _ => by
    rw [Fintype.sum_unique]
    have : ∀ k : Fin 0 → Option (Fin n), ind b k = 1 := fun k => by
      unfold ind; rw [ite_eq_left (Subsingleton.elim _ _)]
    rw [this, one_mul]
    simp only [cnt, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul]
    exact le_rfl
  | u + 1, b, P, Q, D, hQ => by
    rw [sum_fun_succ, Fintype.sum_option, cnt_cons]
    simp only [ind_cons, dopt_cons_none, dopt_cons_some, Option.isSome_none, Option.isSome_some]
    have ih := fun Q' (hQ' : Q'.totalDegree ≤ D) =>
      sum_fockSq_dopt_le (Fin.tail b) P Q' hQ'
    cases hb : b 0
    · simp only [ite_true, one_mul, Bool.true_eq_false, ite_false, zero_mul,
        Finset.sum_const_zero, add_zero]
      simpa using ih Q hQ
    · simp only [Bool.false_eq_true, ite_false, zero_mul, Finset.sum_const_zero, zero_add,
        ite_true, one_mul]
      calc ∑ i, ∑ k, ind (Fin.tail b) k * fockSq (P * dopt k (pderiv i Q))
          ≤ ∑ i, (D : ℝ) ^ cnt (Fin.tail b) * fockSq (P * pderiv i Q) :=
            Finset.sum_le_sum fun i _ => ih _ ((totalDegree_pderiv_le Q i).trans hQ)
        _ = (D : ℝ) ^ cnt (Fin.tail b) * ∑ i, fockSq (pderiv i Q * P) := by
            rw [Finset.mul_sum]; simp only [mul_comm P]
        _ ≤ (D : ℝ) ^ cnt (Fin.tail b) * (D * fockSq (Q * P)) :=
            mul_le_mul_of_nonneg_left
              (sum_fockSq_pderiv_mul_le (degLT_of_totalDegree_le hQ) P) (by positivity)
        _ = (D : ℝ) ^ (1 + cnt (Fin.tail b)) * fockSq (P * Q) := by
            rw [mul_comm Q P, pow_add]; ring

/-- At most `(u+1)^h` masks have at most `h` bits. -/
theorem card_masks_le : ∀ (u h : ℕ),
    (∑ b : Fin u → Bool, if cnt b ≤ h then (1 : ℝ) else 0) ≤ ((u : ℝ) + 1) ^ h
  | 0, h => by simp [cnt]
  | u + 1, h => by
    rw [sum_fun_succ, Fintype.sum_bool]
    simp only [cnt_cons, Fin.cons_zero, Fin.tail_cons, ite_true, Bool.false_eq_true, ite_false,
      zero_add]
    push_cast
    cases h with
    | zero =>
      have h0 := card_masks_le u 0
      have e : ∀ b' : Fin u → Bool, (if 1 + cnt b' ≤ 0 then (1 : ℝ) else 0) = 0 := fun b' => by
        rw [ite_eq_right (by omega)]
      simp only [e, Finset.sum_const_zero, zero_add, pow_zero] at h0 ⊢
      exact h0
    | succ h =>
      have h1 := card_masks_le u h
      have h2 := card_masks_le u (h + 1)
      have e : ∀ b' : Fin u → Bool, (if 1 + cnt b' ≤ h + 1 then (1 : ℝ) else 0) =
          if cnt b' ≤ h then 1 else 0 := fun b' => by
        by_cases hb : cnt b' ≤ h
        · rw [ite_eq_left (by omega), ite_eq_left hb]
        · rw [ite_eq_right (by omega), ite_eq_right hb]
      simp only [e]
      have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      calc (∑ b' : Fin u → Bool, if cnt b' ≤ h then (1 : ℝ) else 0) +
            ∑ b' : Fin u → Bool, (if cnt b' ≤ h + 1 then (1 : ℝ) else 0)
          ≤ ((u : ℝ) + 1) ^ h + ((u : ℝ) + 1) ^ (h + 1) := add_le_add h1 h2
        _ = ((u : ℝ) + 2) * ((u : ℝ) + 1) ^ h := by ring
        _ ≤ ((u : ℝ) + 2) * ((u : ℝ) + 2) ^ h := by gcongr; linarith
        _ = ((u : ℝ) + 1 + 1) ^ (h + 1) := by ring

/-! ### One derivative pattern -/

section Mask

variable {ν : Type} [Fintype ν] {u : ℕ}

/-- The part of `kE A h G Q` whose derivative pattern (the slots `r` with `k r ∈ V`) is `b`. -/
noncomputable def tM (A : HeatAlg n) (h : ℕ) (b : Fin u → Bool)
    (G : ν × (Fin u → Option (Fin n)) → Pol n) (Q : Pol n) (q : ν × (Fin u → Option (Fin n))) :
    Pol n :=
  ∑ k, (ind b k * (h.descFactorial (wt k) : ℝ)) • sig A (h - wt k) (emul A k G q) (dopt k Q)

omit [Fintype ν] in
theorem kE_eq_sum_tM (A : HeatAlg n) (h : ℕ) (G : ν × (Fin u → Option (Fin n)) → Pol n)
    (Q : Pol n) (q : ν × (Fin u → Option (Fin n))) :
    kE A h G Q q = ∑ b, tM A h b G Q q := by
  classical
  simp only [kE, tM]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_mul]
  have : ∑ b, ind b k = 1 := by
    simp only [ind]
    rw [Finset.sum_ite_eq Finset.univ (mask k) (fun _ => (1 : ℝ))]
    simp
  rw [this, one_mul]

omit [Fintype ν] in
theorem tM_eq_zero (A : HeatAlg n) {h : ℕ} {b : Fin u → Bool} (hb : h < cnt b)
    (G : ν × (Fin u → Option (Fin n)) → Pol n) (Q : Pol n) (q : ν × (Fin u → Option (Fin n))) :
    tM A h b G Q q = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : mask k = b
  · rw [wt_eq_cnt, hk, Nat.descFactorial_eq_zero_iff_lt.mpr hb]
    simp
  · simp [ind, hk]

omit [Fintype ν] in
theorem tM_eq (A : HeatAlg n) (h : ℕ) (b : Fin u → Bool)
    (G : ν × (Fin u → Option (Fin n)) → Pol n) (Q : Pol n) (q : ν × (Fin u → Option (Fin n))) :
    tM A h b G Q q = (h.descFactorial (cnt b) : ℝ) •
      ∑ k, ind b k • sig A (h - cnt b) (emul A k G q) (dopt k Q) := by
  rw [tM, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : mask k = b
  · rw [wt_eq_cnt, hk, smul_smul, mul_comm]
  · simp [ind, hk]

/-- The inputs `((κ, k), (k₁, k₂))` of the slice: an external index, a derivative pattern
assignment, and the two derivative words of `Σ_{h'}`. -/
abbrev SIn (n u h' : ℕ) :=
  ((Fin u → Option (Fin n)) × (Fin u → Option (Fin n))) × ((Fin h' → Fin n) × (Fin h' → Fin n))

/-- The matrix of the slice: slot multiplication restricted to the pattern `b`, tensored with
`μ₀^{⊗h'}`. -/
noncomputable def mS (A : HeatAlg n) (b : Fin u → Bool) (h' : ℕ) :
    SIn n u h' → (Fin u → Option (Fin n)) × (Fin h' → Fin n) → ℝ :=
  fun β g => (ind b β.1.2 * ∏ r, A.c (β.1.1 r) (β.1.2 r) (g.1 r)) *
    ∏ r, A.c (some (β.2.1 r)) (some (β.2.2 r)) (some (g.2 r))

/-- The family of the slice: `∂_{k₁} G_{(m, κ)} · ∂_{k₂} ∂_k Q` on the pattern `b`. -/
noncomputable def fS (b : Fin u → Bool) (h' : ℕ) (G : ν × (Fin u → Option (Fin n)) → Pol n)
    (Q : Pol n) : SIn n u h' → ν → Pol n :=
  fun β m => ind b β.1.2 • (dw β.2.1 (G (m, β.1.1)) * dw β.2.2 (dopt β.1.2 Q))

theorem dw_sum_smul {h : ℕ} (ι : Fin h → Fin n) {κ : Type*} (s : Finset κ) (c : κ → ℝ)
    (p : κ → Pol n) : dw ι (∑ i ∈ s, c i • p i) = ∑ i ∈ s, c i • dw ι (p i) := by
  simp only [dw, map_sum, map_smul]

omit [Fintype ν] in
theorem sM_eq (A : HeatAlg n) (b : Fin u → Bool) (h' : ℕ)
    (G : ν × (Fin u → Option (Fin n)) → Pol n) (Q : Pol n) (q : ν × (Fin u → Option (Fin n))) :
    ∑ k, ind b k • sig A h' (emul A k G q) (dopt k Q) =
      ∑ ι : Fin h' → Fin n, gw ι * ∑ β, mS A b h' β (q.2, ι) • fS b h' G Q β q.1 := by
  simp only [sig_eq_ins, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have e1 : ∀ k : Fin u → Option (Fin n), ∀ X : Pol n, ind b k • (gw ι * X) =
      gw ι * (ind b k • X) := fun k X => (mul_smul_comm _ _ _).symm
  simp only [e1, ← Finset.mul_sum]
  congr 1
  simp only [mS, fS, Fintype.sum_prod_type, smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← sum_comm3]
  simp only [emul, dw_sum_smul, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
    Finset.sum_congr rfl fun κ _ => ?_
  congr 1
  have hi := ind_mul_self b k
  linear_combination (-((∏ r, A.c (κ r) (k r) (q.2 r)) *
    ∏ r, A.c (some (k1 r)) (some (k2 r)) (some (ι r)))) * hi

end Mask

section MaskBound

variable {ν : Type} [Fintype ν] {u : ℕ}

/-- The slice matrix has squared operator norm at most `16^{|b|} 16^{h'}`. -/
theorem sqBound_mS (A : HeatAlg n) (b : Fin u → Bool) (h' : ℕ) :
    SqBound (mS A b h') (16 ^ cnt b * 16 ^ h') := by
  have h16 : (0 : ℝ) ≤ 16 ^ cnt b := by positivity
  have h := (sqBound_emask A b).prod (sqBound_mu0_pow A h') h16
  exact h

/-- The inputs of the slice, by Lemma 3.2 and `sum_fockSq_dopt_le`. -/
theorem sum_fockSq_fS_le (b : Fin u → Bool) (h' D : ℕ)
    (G : ν × (Fin u → Option (Fin n)) → Pol n) (Q : Pol n)
    (hG : ∀ q, (G q).totalDegree ≤ D) (hQ : Q.totalDegree ≤ D) :
    ∑ β, ∑ m, fockSq (fS b h' G Q β m) ≤
      (D.descFactorial h' * D.descFactorial h' : ℝ) * (D : ℝ) ^ cnt b *
        ∑ q, fockSq (G q * Q) := by
  set C : ℝ := (D.descFactorial h' * D.descFactorial h' : ℝ) with hCdef
  have hC : 0 ≤ C := by positivity
  have e1 : ∑ β, ∑ m, fockSq (fS b h' G Q β m) = ∑ k, ind b k *
      ∑ q, ∑ _w : Unit, ∑ k1 : Fin h' → Fin n, ∑ k2 : Fin h' → Fin n,
        fockSq (dw k1 (G q) * dw k2 (dopt k Q)) := by
    simp only [fS, fockSq_smul, sq, ind_mul_self, Fintype.sum_prod_type, Fintype.sum_unique,
      Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (Finset.sum_congr rfl fun κ _ => sum_comm3 _).trans Finset.sum_comm
  have e2 : ∀ k : Fin u → Option (Fin n),
      ∑ q, ∑ _w : Unit, ∑ k1 : Fin h' → Fin n, ∑ k2 : Fin h' → Fin n,
        fockSq (dw k1 (G q) * dw k2 (dopt k Q)) ≤ C * ∑ q, fockSq (G q * dopt k Q) := by
    intro k
    have := lemma32 G (fun _ : Unit => dopt k Q) hG (fun _ => totalDegree_dopt k hQ) h' h'
    simpa only [Fintype.sum_unique] using this
  rw [e1]
  calc ∑ k, ind b k * ∑ q, ∑ _w : Unit, ∑ k1 : Fin h' → Fin n, ∑ k2 : Fin h' → Fin n,
        fockSq (dw k1 (G q) * dw k2 (dopt k Q))
      ≤ ∑ k, ind b k * (C * ∑ q, fockSq (G q * dopt k Q)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (e2 k) (ind_nonneg b k)
    _ = C * ∑ q, ∑ k, ind b k * fockSq (G q * dopt k Q) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => by ring
    _ ≤ C * ∑ q, (D : ℝ) ^ cnt b * fockSq (G q * Q) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun q _ => sum_fockSq_dopt_le b (G q) Q hQ) hC
    _ = C * (D : ℝ) ^ cnt b * ∑ q, fockSq (G q * Q) := by
        rw [← Finset.mul_sum, hCdef]
        ring

/-- **The bound for one derivative pattern** `b` with `|b| ≤ h ≤ D`:
`∑_q ‖T_b(q)‖² ≤ 32^h D^{3h} ∑_q ‖G_q Q‖²`. -/
theorem sum_fockSq_tM_le (A : HeatAlg n) {h D : ℕ} (b : Fin u → Bool) (hb : cnt b ≤ h)
    (hhD : h ≤ D) (G : ν × (Fin u → Option (Fin n)) → Pol n) (Q : Pol n)
    (hG : ∀ q, (G q).totalDegree ≤ D) (hQ : Q.totalDegree ≤ D) :
    ∑ q, fockSq (tM A h b G Q q) ≤ 32 ^ h * (D : ℝ) ^ (3 * h) * ∑ q, fockSq (G q * Q) := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le hb
  set j := cnt b with hj
  have hsub : j + h' - j = h' := Nat.add_sub_cancel_left j h'
  set Z : ν × (Fin u → Option (Fin n)) → (Fin h' → Fin n) → Pol n :=
    fun q ι => ∑ β, mS A b h' β (q.2, ι) • fS b h' G Q β q.1
  have e1 : ∀ q, tM A (j + h') b G Q q =
      ((j + h').descFactorial j : ℝ) • ∑ ι, gw ι * Z q ι := fun q => by
    rw [tM_eq, ← hj, hsub, sM_eq]
  have hdeg : ∀ q, (∑ ι, gw ι * Z q ι).totalDegree ≤ 2 * D := fun q => by
    simp only [Z]
    rw [← sM_eq]
    refine totalDegree_finsetSum_le fun k _ => (totalDegree_smul_le _ _).trans ?_
    exact (totalDegree_sig A h' (totalDegree_emul A k hG q) (totalDegree_dopt k hQ)).trans
      (by omega)
  have e2 : ∑ q, ∑ ι, fockSq (Z q ι) =
      ∑ g : (Fin u → Option (Fin n)) × (Fin h' → Fin n), ∑ m,
        fockSq (∑ β, mS A b h' β g • fS b h' G Q β m) := by
    simp only [Z, Fintype.sum_prod_type]
    exact (sum_comm3 _).symm
  have hslice := sum_fockSq_apply_le (sqBound_mS A b h') (fS b h' G Q)
  have hF := sum_fockSq_fS_le b h' D G Q hG hQ
  set S := ∑ q, fockSq (G q * Q)
  have hS : 0 ≤ S := Finset.sum_nonneg fun q _ => fockSq_nonneg _
  set d := (j + h').descFactorial j
  set e := D.descFactorial h'
  have hd : (d : ℝ) ≤ (D : ℝ) ^ j := by
    exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hhD j)
  have he : (e : ℝ) ≤ (D : ℝ) ^ h' := by exact_mod_cast Nat.descFactorial_le_pow D h'
  have h2 : (2 : ℝ) ^ h' ≤ 2 ^ (j + h') := pow_le_pow_right₀ (by norm_num) (by omega)
  calc ∑ q, fockSq (tM A (j + h') b G Q q)
      = (d : ℝ) ^ 2 * ∑ q, fockSq (∑ ι, gw ι * Z q ι) := by
        simp only [e1, fockSq_smul, Finset.mul_sum]
    _ ≤ (d : ℝ) ^ 2 * ∑ q, ((2 * D : ℕ) : ℝ) ^ h' * ∑ ι, fockSq (Z q ι) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => fockSq_ins_le _ (hdeg q))
          (by positivity)
    _ = (d : ℝ) ^ 2 * ((2 * D : ℕ) : ℝ) ^ h' * ∑ q, ∑ ι, fockSq (Z q ι) := by
        rw [mul_assoc, ← Finset.mul_sum]
    _ ≤ (d : ℝ) ^ 2 * ((2 * D : ℕ) : ℝ) ^ h' *
          (16 ^ j * 16 ^ h' * ((e * e : ℝ) * (D : ℝ) ^ j * S)) := by
        rw [e2]
        refine mul_le_mul_of_nonneg_left (hslice.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hF (by positivity)
    _ ≤ ((D : ℝ) ^ j) ^ 2 * (2 ^ (j + h') * (D : ℝ) ^ h') *
          (16 ^ j * 16 ^ h' * (((D : ℝ) ^ h' * (D : ℝ) ^ h') * (D : ℝ) ^ j * S)) := by
        have e3 : ((2 * D : ℕ) : ℝ) ^ h' = 2 ^ h' * (D : ℝ) ^ h' := by push_cast; ring
        rw [e3]
        gcongr
    _ = 32 ^ (j + h') * (D : ℝ) ^ (3 * (j + h')) * S := by
        rw [show (32 : ℝ) ^ (j + h') = 2 ^ (j + h') * 16 ^ (j + h') by
          rw [← mul_pow]; norm_num]
        ring

end MaskBound

/-- **The kernel bound of (3.8)** (source lines 406–414; milestone-0 report F23–F25): for
`h ≤ D` and `G`, `Q` of degree at most `D`,
`∑_q ‖(kE A h G Q)_q‖² ≤ (u+1)^{2h} 32^h D^{3h} ∑_q ‖G_q Q‖²`. The kernel splits by derivative
pattern `b` (at most `(u+1)^h` patterns with `|b| ≤ h` contribute); each pattern is bounded by
the insertion estimate, the bound `16` on the squared operator norm of slot multiplication on
`|b|` external slots and on the `h - |b|` slots of `μ₀`, and Lemma 3.2. -/
theorem sum_fockSq_kE_le (A : HeatAlg n) {ν : Type} [Fintype ν] (u h D : ℕ)
    (G : ν × (Fin u → Option (Fin n)) → Pol n) (Q : Pol n) (hhD : h ≤ D)
    (hG : ∀ q, (G q).totalDegree ≤ D) (hQ : Q.totalDegree ≤ D) :
    ∑ q, fockSq (kE A h G Q q) ≤
      ((u + 1 : ℝ) ^ h) ^ 2 * 32 ^ h * (D : ℝ) ^ (3 * h) * ∑ q, fockSq (G q * Q) := by
  classical
  set B := Finset.univ.filter fun b : Fin u → Bool => cnt b ≤ h
  have hB : (B.card : ℝ) ≤ ((u : ℝ) + 1) ^ h := by
    have hc : (B.card : ℝ) = ∑ b : Fin u → Bool, if cnt b ≤ h then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [hc]
    exact card_masks_le u h
  have e : ∀ q, kE A h G Q q = ∑ b ∈ B, tM A h b G Q q := by
    intro q
    rw [kE_eq_sum_tM, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rfl
    · exact tM_eq_zero A (by omega) G Q q
  set S := ∑ q, fockSq (G q * Q)
  have hS : 0 ≤ S := Finset.sum_nonneg fun q _ => fockSq_nonneg _
  set K : ℝ := 32 ^ h * (D : ℝ) ^ (3 * h) * S
  have hK : 0 ≤ K := by positivity
  calc ∑ q, fockSq (kE A h G Q q) = ∑ q, fockSq (∑ b ∈ B, tM A h b G Q q) := by simp only [e]
    _ ≤ ∑ q, (B.card : ℝ) * ∑ b ∈ B, fockSq (tM A h b G Q q) :=
        Finset.sum_le_sum fun q _ => fockSq_sum_le_card B _
    _ = (B.card : ℝ) * ∑ b ∈ B, ∑ q, fockSq (tM A h b G Q q) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (B.card : ℝ) * ∑ b ∈ B, K := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb => ?_) (by positivity)
        exact sum_fockSq_tM_le A b (Finset.mem_filter.mp hb).2 hhD G Q hG hQ
    _ = (B.card : ℝ) * (B.card : ℝ) * K := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ((u : ℝ) + 1) ^ h * ((u : ℝ) + 1) ^ h * K := by gcongr
    _ = ((u + 1 : ℝ) ^ h) ^ 2 * 32 ^ h * (D : ℝ) ^ (3 * h) * S := by ring

end CommunicationComplexity.SubpolyRank.Heat.Shared
