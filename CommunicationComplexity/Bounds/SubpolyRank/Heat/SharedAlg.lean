import CommunicationComplexity.Bounds.SubpolyRank.Heat.SharedBasic

/-!
# The algebraic identity behind (3.8)

The identity `Σ_h(𝓑_u^* G, Q) = 𝓑_u^* K` that turns the time derivative of the correction `S`
into an element of the range of `𝓑^*` (Luo, §3.3, source lines 391–405; the milestone-0 report's
F23, which the report calls the crux of §3 and checks only numerically for small `u, h`).

* `sig_X_mul`: the Leibniz rule of `Σ_h` against one linear factor `g_i`: a derivative that hits
  `g_i` leaves `m_{ib}` outside and moves a derivative `∂_b` onto the second argument.
* `kV A h Y Q`: for a `V^{⊗u}`-valued family `Y`, the kernel
  `K_ρ = ∑_k (h)_{|k|} Σ_{h-|k|}((R_k Y)_ρ, ∂_k Q)`, where `k` assigns to each slot either
  nothing or a basis vector `e_b` of `V`, `R_k` multiplies the slots by these vectors, `∂_k` is
  the derivative along them (`dopt`), and `|k|` counts them (`wt`). These are the paper's
  assignments of derivatives to explicit Gaussian factors: `(h)_{|k|}` counts the ordered choices
  of the derivative positions, and the factor `m` of each such position multiplies the exposed
  slot back (lines 393–398).
* `sig_ins` (**the insertion identity**): `Σ_h(⟨g^{⊗u}, Y⟩, Q) = ⟨g^{⊗u}, kV A h Y Q⟩` for every
  `Y`, by induction on `u` (peeling the first slot with `sig_X_mul`). Unlike the paper's
  argument it needs neither symmetry nor the module property.
* `slotMul_assoc`, `incl_rmulV`, `rmulV_adjoint`: slotwise multiplication is associative, `V`
  is an ideal, and the module property (3.2) moves slot multiplications through `Φ_u^*` onto the
  external indices: `R_k(Φ_u^* y) = Φ_u^*(y · e_k)` (the report's F4).
* `kE A h G Q`: the same kernel for a family `G` indexed by `𝓜_u ⊗ (V⁺)^{⊗u}`, with the slot
  multiplications on the external indices (`emul`); `kV_phiAdj`: `kV (Φ_u^* G) = Φ_u^* (kE G)`.
* `bAdj E Φ u G = 𝓑_u^* G = √(λ_u/u!) ⟨g^{⊗u}, Φ_u^* G⟩` ((3.5)), and `sig_bAdj`:
  `Σ_h(𝓑_u^* G, Q) = 𝓑_u^*(kE A h G Q)` under (3.2) for `Φ_u`. The adjoint property of `bAdj`
  is proved in `Heat/SharedFlow.lean`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Shared

open MvPolynomial Finset

variable {n : ℕ}

/-! ### One linear factor -/

theorem sum_comm3 {M α β γ : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem sig_zero (A : HeatAlg n) (P Q : Pol n) : sig A 0 P Q = P * Q := by
  simp [sig]

/-- The Leibniz rule for `Σ_h` against one linear factor: a derivative that hits `g_i` leaves
`m_{ik}` outside, paired with a derivative `∂_k` of the second argument. -/
theorem sig_sum_left' (A : HeatAlg n) (h : ℕ) {ι : Type*} (s : Finset ι) (P : ι → Pol n)
    (Q : Pol n) : sig A h (∑ i ∈ s, P i) Q = ∑ i ∈ s, sig A h (P i) Q := by
  simpa using sig_sum_left A h s (fun _ => 1) P Q

theorem sig_X_mul (A : HeatAlg n) (h : ℕ) (i : Fin n) (P Q : Pol n) :
    sig A (h + 1) (X i * P) Q =
      X i * sig A (h + 1) P Q + ((h + 1 : ℕ) : ℝ) • ∑ b, mlin A i b * sig A h P (pderiv b Q) := by
  classical
  have hj : ∀ j : Fin (h + 1), ∑ k : Fin (h + 1) → Fin n, ∑ k' : Fin (h + 1) → Fin n,
      (∏ r, mlin A (k r) (k' r)) *
        ((if k j = i then dw (Fin.removeNth j k) P else 0) * dw k' Q) =
      ∑ b, mlin A i b * sig A h P (pderiv b Q) := by
    intro j
    rw [sum_words_insertNth j]
    have e1 : ∀ (a : Fin n) (κ : Fin h → Fin n), ∑ k' : Fin (h + 1) → Fin n,
        (∏ r, mlin A ((Fin.insertNth j a κ : Fin (h + 1) → Fin n) r) (k' r)) *
          ((if (Fin.insertNth j a κ : Fin (h + 1) → Fin n) j = i then
            dw (Fin.removeNth j (Fin.insertNth j a κ : Fin (h + 1) → Fin n)) P else 0) * dw k' Q) =
        if a = i then ∑ b, ∑ κ' : Fin h → Fin n, mlin A i b *
          ((∏ r, mlin A (κ r) (κ' r)) * (dw κ P * dw κ' (pderiv b Q))) else 0 := by
      intro a κ
      rw [sum_words_insertNth j]
      simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
      split_ifs with ha
      · subst ha
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun κ' _ => ?_
        rw [Fin.prod_univ_succAbove _ j]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, dw_insertNth]
        ring
      · simp
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [sig, Finset.mul_sum]
  calc sig A (h + 1) (X i * P) Q
      = ∑ k : Fin (h + 1) → Fin n, ∑ k' : Fin (h + 1) → Fin n,
          ((∏ r, mlin A (k r) (k' r)) * (dw k P * dw k' Q) * X i +
            ∑ j : Fin (h + 1), (∏ r, mlin A (k r) (k' r)) *
              ((if k j = i then dw (Fin.removeNth j k) P else 0) * dw k' Q)) := by
        simp only [sig, mul_comm (X i) P, dw_mul_X, add_mul, mul_add, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
        ring
    _ = X i * sig A (h + 1) P Q + ∑ j : Fin (h + 1), ∑ k : Fin (h + 1) → Fin n,
          ∑ k' : Fin (h + 1) → Fin n, (∏ r, mlin A (k r) (k' r)) *
            ((if k j = i then dw (Fin.removeNth j k) P else 0) * dw k' Q) := by
        rw [Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        · simp only [sig, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
        · rw [sum_comm3]
    _ = _ := by
        simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_smul_eq_nsmul ℝ]

/-! ### Insertion of `u` slots and the slot-multiplied kernel -/

/-- `ins Y = ⟨g^{⊗u}, Y⟩ = ∑_ρ g^ρ Y_ρ` for a family `Y` of polynomials indexed by words. -/
noncomputable def ins {u : ℕ} (Y : (Fin u → Fin n) → Pol n) : Pol n := ∑ ρ, gw ρ * Y ρ

/-- The number of slots `r` with `k r ≠ none`. -/
def wt {u : ℕ} (k : Fin u → Option (Fin n)) : ℕ := ∑ r, if (k r).isSome then 1 else 0

/-- `∂` along the entries `k r = some i` (the slots that a derivative hit). -/
noncomputable def dopt : {u : ℕ} → (Fin u → Option (Fin n)) → Pol n → Pol n
  | 0, _, p => p
  | _ + 1, k, p => dopt (Fin.tail k) (match k 0 with | none => p | some i => pderiv i p)

/-- Slot multiplication of a `V^{⊗u}`-valued family: slot `r` is multiplied by `e_{k r}`
(by the unit when `k r = none`). -/
noncomputable def rmul (A : HeatAlg n) {u : ℕ} (k : Fin u → Option (Fin n))
    (Y : (Fin u → Fin n) → Pol n) : (Fin u → Fin n) → Pol n :=
  fun ρ' => ∑ ρ, (∏ r, A.c (some (ρ r)) (k r) (some (ρ' r))) • Y ρ

/-- The kernel `K` of (3.8) for a `V^{⊗u}`-valued family `Y`:
`K_ρ = ∑_{k} (h)_{|k|} Σ_{h-|k|}((R_k Y)_ρ, ∂_k Q)`, the sum over all `k : [u] → V⁺`-basis
indices; `|k| = wt k` slots are exposed by a derivative and multiplied back by `e_{k r}`.
The terms with `|k| > h` carry the factor `(h)_{|k|} = 0`, so the truncated subtraction `h - |k|`
never contributes. -/
noncomputable def kV (A : HeatAlg n) (h : ℕ) {u : ℕ} (Y : (Fin u → Fin n) → Pol n) (Q : Pol n) :
    (Fin u → Fin n) → Pol n :=
  fun ρ => ∑ k : Fin u → Option (Fin n),
    (h.descFactorial (wt k) : ℝ) • sig A (h - wt k) (rmul A k Y ρ) (dopt k Q)

theorem gw_cons {u : ℕ} (i : Fin n) (ρ : Fin u → Fin n) :
    gw (Fin.cons i ρ : Fin (u + 1) → Fin n) = X i * gw ρ := by
  simp only [gw, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem ins_zero (Y : (Fin 0 → Fin n) → Pol n) : ins Y = Y Fin.elim0 := by
  simp only [ins, sum_words_zero, gw, Finset.univ_eq_empty, Finset.prod_empty, one_mul]

theorem ins_cons {u : ℕ} (Y : (Fin (u + 1) → Fin n) → Pol n) :
    ins Y = ∑ i, X i * ins (fun ρ => Y (Fin.cons i ρ)) := by
  simp only [ins, sum_words_succ, gw_cons, Finset.mul_sum, mul_assoc]

theorem ins_add {u : ℕ} (Y Y' : (Fin u → Fin n) → Pol n) :
    ins (Y + Y') = ins Y + ins Y' := by
  simp only [ins, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ins_smul {u : ℕ} (c : ℝ) (Y : (Fin u → Fin n) → Pol n) :
    ins (c • Y) = c • ins Y := by
  simp only [ins, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

theorem ins_add' {u : ℕ} (Y Y' : (Fin u → Fin n) → Pol n) :
    ins (fun ρ => Y ρ + Y' ρ) = ins Y + ins Y' := ins_add Y Y'

theorem ins_smul' {u : ℕ} (c : ℝ) (Y : (Fin u → Fin n) → Pol n) :
    ins (fun ρ => c • Y ρ) = c • ins Y := ins_smul c Y

theorem ins_sum {u : ℕ} {ι : Type*} (s : Finset ι) (Y : ι → (Fin u → Fin n) → Pol n) :
    ins (fun ρ => ∑ i ∈ s, Y i ρ) = ∑ i ∈ s, ins (Y i) := by
  simp only [ins, Finset.mul_sum]
  exact Finset.sum_comm

theorem ins_mul_left {u : ℕ} (a : Pol n) (Y : (Fin u → Fin n) → Pol n) :
    ins (fun ρ => a * Y ρ) = a * ins Y := by
  simp only [ins, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => by ring

theorem wt_cons {u : ℕ} (a : Option (Fin n)) (k : Fin u → Option (Fin n)) :
    wt (Fin.cons a k : Fin (u + 1) → Option (Fin n)) = (if a.isSome then 1 else 0) + wt k := by
  simp only [wt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem dopt_cons_none {u : ℕ} (k : Fin u → Option (Fin n)) (p : Pol n) :
    dopt (Fin.cons none k : Fin (u + 1) → Option (Fin n)) p = dopt k p := by
  simp [dopt]

theorem dopt_cons_some {u : ℕ} (i : Fin n) (k : Fin u → Option (Fin n)) (p : Pol n) :
    dopt (Fin.cons (some i) k : Fin (u + 1) → Option (Fin n)) p = dopt k (pderiv i p) := by
  simp [dopt]

theorem unit_left (A : HeatAlg n) (i k : Option (Fin n)) :
    A.c i none k = if i = k then 1 else 0 := by
  rw [A.comm, A.unit_mul]

theorem rmul_cons (A : HeatAlg n) {u : ℕ} (a : Option (Fin n)) (k : Fin u → Option (Fin n))
    (Y : (Fin (u + 1) → Fin n) → Pol n) (ι' : Fin n) (ρ : Fin u → Fin n) :
    rmul A (Fin.cons a k) Y (Fin.cons ι' ρ) =
      ∑ ι₀, A.c (some ι₀) a (some ι') • rmul A k (fun ρ'' => Y (Fin.cons ι₀ ρ'')) ρ := by
  simp only [rmul, sum_words_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.smul_sum, smul_smul]

theorem rmul_cons_none (A : HeatAlg n) {u : ℕ} (k : Fin u → Option (Fin n))
    (Y : (Fin (u + 1) → Fin n) → Pol n) (ι' : Fin n) (ρ : Fin u → Fin n) :
    rmul A (Fin.cons none k) Y (Fin.cons ι' ρ) = rmul A k (fun ρ'' => Y (Fin.cons ι' ρ'')) ρ := by
  rw [rmul_cons]
  simp only [unit_left, Option.some.injEq, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem descFactorial_cons (h w : ℕ) (b : Bool) :
    ((h + 1).descFactorial ((if b then 1 else 0) + w) : ℝ) =
      if b then ((h + 1 : ℕ) : ℝ) * (h.descFactorial w : ℝ) else ((h + 1).descFactorial w : ℝ) := by
  cases b
  · simp
  · show ((h + 1).descFactorial (1 + w) : ℝ) = ((h + 1 : ℕ) : ℝ) * (h.descFactorial w : ℝ)
    rw [add_comm 1 w, Nat.succ_descFactorial_succ]
    push_cast; ring

/-- The recursion of the kernel in the first slot. -/
theorem kV_cons (A : HeatAlg n) (h : ℕ) {u : ℕ} (Y : (Fin (u + 1) → Fin n) → Pol n)
    (Q : Pol n) (ι' : Fin n) (ρ : Fin u → Fin n) :
    kV A (h + 1) Y Q (Fin.cons ι' ρ) =
      kV A (h + 1) (fun ρ'' => Y (Fin.cons ι' ρ'')) Q ρ +
        ((h + 1 : ℕ) : ℝ) • ∑ b, ∑ ι₀, A.c (some ι₀) (some b) (some ι') •
          kV A h (fun ρ'' => Y (Fin.cons ι₀ ρ'')) (pderiv b Q) ρ := by
  simp only [kV]
  rw [sum_cons, Fintype.sum_option]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [wt_cons, rmul_cons_none, dopt_cons_none]
    simp
  · simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wt_cons, descFactorial_cons, dopt_cons_some, rmul_cons, sig_sum_left]
    simp only [Option.isSome_some, ite_true, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun ι₀ _ => ?_
    congr 1
    · ring
    · congr 1
      omega

theorem kV_zero (A : HeatAlg n) {u : ℕ} (Y : (Fin u → Fin n) → Pol n) (Q : Pol n) :
    kV A 0 Y Q = fun ρ => Y ρ * Q := by
  classical
  funext ρ
  simp only [kV]
  rw [Finset.sum_eq_single (fun _ => none)]
  · have h0 : wt (fun _ : Fin u => (none : Option (Fin n))) = 0 := by simp [wt]
    have hd : ∀ {v : ℕ} (p : Pol n), dopt (fun _ : Fin v => (none : Option (Fin n))) p = p := by
      intro v p
      induction v with
      | zero => rfl
      | succ v ih =>
        have : (fun _ : Fin (v + 1) => (none : Option (Fin n))) =
            Fin.cons none (fun _ : Fin v => (none : Option (Fin n))) := by
          funext r; refine Fin.cases rfl (fun r => rfl) r
        rw [this, dopt_cons_none, ih]
    have hr : rmul A (fun _ => none) Y ρ = Y ρ := by
      simp only [rmul, unit_left, Option.some.injEq]
      rw [Finset.sum_eq_single ρ]
      · simp
      · intro ρ' _ hρ
        have : ∃ r, ρ' r ≠ ρ r := by
          by_contra hc
          exact hρ (funext fun r => by by_contra h'; exact hc ⟨r, h'⟩)
        obtain ⟨r, hr⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr]), zero_smul]
      · simp
    rw [h0, hd, hr, sig_zero]
    simp
  · intro k _ hk
    have : 1 ≤ wt k := by
      have : ∃ r, (k r).isSome := by
        by_contra hc
        exact hk (funext fun r => Option.not_isSome_iff_eq_none.mp fun h' => hc ⟨r, h'⟩)
      obtain ⟨r, hr⟩ := this
      unfold wt
      exact le_trans (by simp [hr]) (Finset.single_le_sum (f := fun r => if (k r).isSome then 1 else 0)
        (fun _ _ => by positivity) (Finset.mem_univ r))
    rw [Nat.descFactorial_of_lt (by omega)]
    simp
  · simp

/-- **The insertion identity behind (3.8)**: `Σ_h(⟨g^{⊗u}, Y⟩, Q) = ⟨g^{⊗u}, K⟩` with the kernel
`K = kV A h Y Q`, for every family `Y` (no module property is needed here). -/
theorem sig_ins (A : HeatAlg n) : ∀ (u h : ℕ) (Y : (Fin u → Fin n) → Pol n) (Q : Pol n),
    sig A h (ins Y) Q = ins (kV A h Y Q) := by
  intro u
  induction u with
  | zero =>
    intro h Y Q
    rw [ins_zero, ins_zero]
    simp only [kV, wt, Finset.univ_eq_empty, Finset.sum_empty,
      Nat.descFactorial_zero, Nat.cast_one, one_smul, Nat.sub_zero]
    simp only [rmul, Finset.univ_eq_empty, Finset.prod_empty, one_smul, Fintype.sum_unique]
    rw [Subsingleton.elim (default : Fin 0 → Fin n) Fin.elim0]
    rfl
  | succ u ih =>
    intro h Y Q
    cases h with
    | zero =>
      rw [kV_zero, sig_zero]
      simp only [ins, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    | succ h =>
      set Yi : Fin n → (Fin u → Fin n) → Pol n := fun i ρ => Y (Fin.cons i ρ) with hYi
      have L : sig A (h + 1) (ins Y) Q = ∑ i, (X i * ins (kV A (h + 1) (Yi i) Q) +
          ((h + 1 : ℕ) : ℝ) • ∑ b, mlin A i b * ins (kV A h (Yi i) (pderiv b Q))) := by
        rw [ins_cons, sig_sum_left']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sig_X_mul, ih]
        simp only [ih]
        rfl
      have R : ins (kV A (h + 1) Y Q) = ∑ ι', (X ι' * ins (kV A (h + 1) (Yi ι') Q) +
          X ι' * (((h + 1 : ℕ) : ℝ) • ∑ b, ∑ ι₀, A.c (some ι₀) (some b) (some ι') •
            ins (kV A h (Yi ι₀) (pderiv b Q)))) := by
        rw [ins_cons]
        refine Finset.sum_congr rfl fun ι' _ => ?_
        simp only [kV_cons]
        rw [← mul_add]
        congr 1
        rw [ins_add', ins_smul', ins_sum]
        congr 2
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [ins_sum]
        exact Finset.sum_congr rfl fun ι₀ _ => ins_smul' _ _
      rw [L, R, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      simp only [mul_smul_comm, ← Finset.smul_sum]
      congr 1
      have e1 : ∀ i b, mlin A i b * ins (kV A h (Yi i) (pderiv b Q)) =
          ∑ ι', A.c (some i) (some b) (some ι') • (X ι' * ins (kV A h (Yi i) (pderiv b Q))) := by
        intro i b
        simp only [mlin, Finset.sum_mul, smul_mul_assoc]
      have e2 : ∀ ι', X ι' * ∑ b, ∑ ι₀, A.c (some ι₀) (some b) (some ι') •
            ins (kV A h (Yi ι₀) (pderiv b Q)) =
          ∑ b, ∑ ι₀, A.c (some ι₀) (some b) (some ι') •
            (X ι' * ins (kV A h (Yi ι₀) (pderiv b Q))) := by
        intro ι'
        simp only [Finset.mul_sum, mul_smul_comm]
      simp only [e1, e2]
      rw [sum_comm3]
      exact Finset.sum_congr rfl fun ι' _ => Finset.sum_comm

/-! ### The module property moves slot multiplications to the external indices -/

section Module

variable {u : ℕ} {ν : Type} [Fintype ν]

theorem slotMul_apply (A : HeatAlg n) (x y : VPT n u) (κ : Fin u → Option (Fin n)) :
    slotMul A x y κ = ∑ ι, ∑ ι', x ι * y ι' * ∏ r, A.c (ι r) (ι' r) (κ r) := rfl

/-- Slotwise multiplication is associative (from `HeatAlg.assoc`). -/
theorem slotMul_assoc (A : HeatAlg n) (x y z : VPT n u) :
    slotMul A (slotMul A x y) z = slotMul A x (slotMul A y z) := by
  classical
  ext κ
  have hL : ∀ a b d : Fin u → Option (Fin n), ∑ ι : Fin u → Option (Fin n),
      (∏ r, A.c (a r) (b r) (ι r)) * ∏ r, A.c (ι r) (d r) (κ r) =
      ∏ r, ∑ m, A.c (a r) (b r) m * A.c m (d r) (κ r) := by
    intro a b d
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun ι _ => (Finset.prod_mul_distrib).symm
  have hR : ∀ a b d : Fin u → Option (Fin n), ∑ ι : Fin u → Option (Fin n),
      (∏ r, A.c (b r) (d r) (ι r)) * ∏ r, A.c (a r) (ι r) (κ r) =
      ∏ r, ∑ m, A.c (a r) (b r) m * A.c m (d r) (κ r) := by
    intro a b d
    rw [Finset.prod_congr rfl fun r _ => A.assoc (a r) (b r) (d r) (κ r), Fintype.prod_sum]
    exact Finset.sum_congr rfl fun ι _ => Finset.prod_mul_distrib.symm
  have hl : slotMul A (slotMul A x y) z κ = ∑ a, ∑ b, ∑ d, x a * y b * z d *
      ∏ r, ∑ m, A.c (a r) (b r) m * A.c m (d r) (κ r) := by
    simp only [slotMul_apply, Finset.sum_mul]
    rw [sum_comm3]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_comm3]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hL a b d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ι _ => by ring
  have hr : slotMul A x (slotMul A y z) κ = ∑ a, ∑ b, ∑ d, x a * y b * z d *
      ∏ r, ∑ m, A.c (a r) (b r) m * A.c m (d r) (κ r) := by
    simp only [slotMul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_comm3]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← hR a b d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ι _ => by ring
  rw [hl, hr]

theorem slotMul_single_apply (A : HeatAlg n) (x : VPT n u) (k κ : Fin u → Option (Fin n)) :
    slotMul A x (EuclideanSpace.single k 1) κ = ∑ ι, x ι * ∏ r, A.c (ι r) (k r) (κ r) := by
  classical
  rw [slotMul_apply]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro ι' _ h; simp [h]
  · simp

theorem incl_apply_some (x : VT n u) (ρ : Fin u → Fin n) :
    incl x (fun r => some (ρ r)) = x ρ := by
  classical
  simp only [incl, PiLp.toLp_apply]
  rw [Finset.sum_eq_single ρ]
  · simp
  · intro ρ' _ h
    have : (fun r => some (ρ r)) ≠ (fun r => some (ρ' r)) := fun e =>
      h (funext fun r => (Option.some.inj (congrFun e r)).symm)
    simp [this]
  · simp

theorem incl_injective : Function.Injective (incl : VT n u → VPT n u) := by
  intro x y h
  ext ρ
  rw [← incl_apply_some x ρ, ← incl_apply_some y ρ, h]

theorem incl_add (x y : VT n u) : incl (x + y) = incl x + incl y := by
  ext κ; simp only [incl, PiLp.toLp_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ι _ => by split_ifs <;> simp

theorem incl_sum {ι : Type*} (s : Finset ι) (x : ι → VT n u) :
    incl (∑ i ∈ s, x i) = ∑ i ∈ s, incl (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext κ; simp [incl]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, incl_add, ih]

theorem slotMul_add_left (A : HeatAlg n) (x x' y : VPT n u) :
    slotMul A (x + x') y = slotMul A x y + slotMul A x' y := by
  ext κ
  simp only [slotMul_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

theorem slotMul_sum_left (A : HeatAlg n) {ι : Type*} (s : Finset ι) (x : ι → VPT n u)
    (y : VPT n u) : slotMul A (∑ i ∈ s, x i) y = ∑ i ∈ s, slotMul A (x i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => ext κ; simp [slotMul_apply]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, slotMul_add_left, ih]

/-- Slot multiplication on `V^{⊗u}`, as a vector map. -/
noncomputable def rmulV (A : HeatAlg n) (k : Fin u → Option (Fin n)) (x : VT n u) : VT n u :=
  WithLp.toLp 2 fun ρ' => ∑ ρ, (∏ r, A.c (some (ρ r)) (k r) (some (ρ' r))) * x ρ

/-- Slot multiplication of the external slots of `𝓜 ⊗ (V⁺)^{⊗u}`, as a vector map. -/
noncomputable def emulV (A : HeatAlg n) (k : Fin u → Option (Fin n)) (y : Cod n ν u) :
    Cod n ν u :=
  WithLp.toLp 2 fun q => ∑ κ, (∏ r, A.c (κ r) (k r) (q.2 r)) * y (q.1, κ)

/-- `V` is an ideal, so slot multiplication of `V^{⊗u}` is the restriction of that of
`(V⁺)^{⊗u}`. -/
theorem incl_rmulV (A : HeatAlg n) (k : Fin u → Option (Fin n)) (x : VT n u) :
    incl (rmulV A k x) = slotMul A (incl x) (EuclideanSpace.single k 1) := by
  classical
  ext κ
  rw [slotMul_single_apply]
  simp only [incl, rmulV, PiLp.toLp_apply]
  -- both sides are sums over words of `V`
  have hR : ∑ ι, (∑ ρ, if ι = (fun r => some (ρ r)) then x ρ else 0) *
      ∏ r, A.c (ι r) (k r) (κ r) =
      ∑ ρ, x ρ * ∏ r, A.c (some (ρ r)) (k r) (κ r) := by
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_ite_eq']
    simp
  rw [hR]
  by_cases hκ : ∃ ρ' : Fin u → Fin n, κ = fun r => some (ρ' r)
  · obtain ⟨ρ', rfl⟩ := hκ
    rw [Finset.sum_eq_single ρ']
    · simp only [ite_true]
      exact Finset.sum_congr rfl fun ρ _ => by ring
    · intro ρ'' _ h
      have : (fun r => some (ρ' r)) ≠ (fun r => some (ρ'' r)) := fun e =>
        h (funext fun r => (Option.some.inj (congrFun e r)).symm)
      simp [this]
    · simp
  · have hn : ∃ r, κ r = none := by
      by_contra hc
      exact hκ ⟨fun r => (κ r).get (Option.isSome_iff_ne_none.mpr fun h => hc ⟨r, h⟩),
        funext fun r => by simp⟩
    obtain ⟨r, hr⟩ := hn
    have h0 : ∀ ρ' : Fin u → Fin n, ¬ κ = fun r => some (ρ' r) := fun ρ' h => hκ ⟨ρ', h⟩
    rw [Finset.sum_eq_zero (fun ρ' _ => by simp [h0 ρ'])]
    refine (Finset.sum_eq_zero fun ρ _ => ?_).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hr]; exact A.ideal _ _), mul_zero]

theorem emulV_tensM (A : HeatAlg n) (k : Fin u → Option (Fin n)) (m : EuclideanSpace ℝ ν)
    (w : VPT n u) :
    emulV A k (tensM m w) = tensM m (slotMul A w (EuclideanSpace.single k 1)) := by
  ext q
  simp only [emulV, tensM, PiLp.toLp_apply, slotMul_single_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun κ _ => by ring

/-- Every `y ∈ 𝓜 ⊗ (V⁺)^{⊗u}` is `∑_a e_a ⊗ y_a`. -/
theorem eq_sum_tensM [DecidableEq ν] (y : Cod n ν u) :
    y = ∑ a, tensM (EuclideanSpace.single a 1) (WithLp.toLp 2 fun κ => y (a, κ) : VPT n u) := by
  ext q
  simp only [tensM, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single q.1]
  · simp
  · intro a _ h; simp [Ne.symm h]
  · simp

/-- The module property (3.2) for one map. -/
def ModuleAt (A : HeatAlg n) (F : VT n u →L[ℝ] Cod n ν u) : Prop :=
  ∀ m w, incl (ContinuousLinearMap.adjoint F (tensM m w)) =
    slotMul A (incl (ContinuousLinearMap.adjoint F (tensM m (oneT n u)))) w

/-- **Moving slot multiplications through `Φ_u^*`** (milestone-0 report, F4): by (3.2) and
associativity, `R_k(Φ_u^* y) = Φ_u^*(y · e_k)`. -/
theorem rmulV_adjoint (A : HeatAlg n) (F : VT n u →L[ℝ] Cod n ν u) (hF : ModuleAt A F)
    (k : Fin u → Option (Fin n)) (y : Cod n ν u) :
    rmulV A k (ContinuousLinearMap.adjoint F y) =
      ContinuousLinearMap.adjoint F (emulV A k y) := by
  classical
  apply incl_injective
  rw [incl_rmulV]
  conv_lhs => rw [eq_sum_tensM y]
  conv_rhs => rw [eq_sum_tensM y]
  simp only [map_sum, incl_sum, slotMul_sum_left]
  have hlin : ∀ a, emulV A k (tensM (EuclideanSpace.single a 1)
      (WithLp.toLp 2 fun κ => y (a, κ) : VPT n u)) = tensM (EuclideanSpace.single a 1)
        (slotMul A (WithLp.toLp 2 fun κ => y (a, κ)) (EuclideanSpace.single k 1)) :=
    fun a => emulV_tensM A k _ _
  have hsum : emulV A k (∑ a, tensM (EuclideanSpace.single a 1)
      (WithLp.toLp 2 fun κ => y (a, κ) : VPT n u)) =
      ∑ a, emulV A k (tensM (EuclideanSpace.single a 1)
        (WithLp.toLp 2 fun κ => y (a, κ) : VPT n u)) := by
    ext q
    simp only [emulV, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum, map_sum, incl_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hlin, hF (EuclideanSpace.single a 1) (WithLp.toLp 2 fun κ => y (a, κ)),
    hF (EuclideanSpace.single a 1)
      (slotMul A (WithLp.toLp 2 fun κ => y (a, κ)) (EuclideanSpace.single k 1)), slotMul_assoc]

end Module

/-! ### The kernel on the external indices, and the identity (3.8) for one `u` and one `h` -/

section Kernel

variable {u : ℕ} {ν : Type} [Fintype ν]

/-- `(Φ^* G)_ρ = ∑_q Φ_{qρ} G_q` for a family `G` of polynomials indexed by `𝓜 ⊗ (V⁺)^{⊗u}`. -/
noncomputable def phiAdj (F : VT n u →L[ℝ] Cod n ν u) (G : ν × (Fin u → Option (Fin n)) → Pol n) :
    (Fin u → Fin n) → Pol n :=
  fun ρ => ∑ q, ent F q ρ • G q

/-- Slot multiplication of the external slots: slot `r` of `G` is multiplied by `e_{k r}`. -/
noncomputable def emul (A : HeatAlg n) (k : Fin u → Option (Fin n))
    (G : ν × (Fin u → Option (Fin n)) → Pol n) : ν × (Fin u → Option (Fin n)) → Pol n :=
  fun q => ∑ κ, (∏ r, A.c (κ r) (k r) (q.2 r)) • G (q.1, κ)

/-- **The kernel `N` of (3.8), before the scalars** (the milestone-0 report's `K^{h,J,π}`,
summed): `K_q = ∑_k (h)_{|k|} Σ_{h-|k|}((G · e_k)_q, ∂_k Q)`, where `k` ranges over all
assignments of `V⁺`-basis indices to the `u` external slots, `|k|` of them in `V`. As for `kV`,
the terms with `|k| > h` vanish (`(h)_{|k|} = 0`). -/
noncomputable def kE (A : HeatAlg n) (h : ℕ) (G : ν × (Fin u → Option (Fin n)) → Pol n)
    (Q : Pol n) : ν × (Fin u → Option (Fin n)) → Pol n :=
  fun q => ∑ k : Fin u → Option (Fin n),
    (h.descFactorial (wt k) : ℝ) • sig A (h - wt k) (emul A k G q) (dopt k Q)

theorem adjoint_apply (F : VT n u →L[ℝ] Cod n ν u) (y : Cod n ν u) (ρ : Fin u → Fin n) :
    ContinuousLinearMap.adjoint F y ρ = ∑ q, ent F q ρ * y q := by
  have h := ContinuousLinearMap.adjoint_inner_right F (EuclideanSpace.single ρ 1) y
  rw [EuclideanSpace.inner_single_left] at h
  simp only [map_one, one_mul] at h
  rw [h]
  simp [ent, PiLp.inner_apply, mul_comm]

theorem phiAdj_coeff (F : VT n u →L[ℝ] Cod n ν u) (G : ν × (Fin u → Option (Fin n)) → Pol n)
    (ρ : Fin u → Fin n) (α : Fin n →₀ ℕ) :
    (phiAdj F G ρ).coeff α =
      ContinuousLinearMap.adjoint F (WithLp.toLp 2 fun q => (G q).coeff α) ρ := by
  rw [adjoint_apply]
  simp [phiAdj]

theorem rmul_phiAdj (A : HeatAlg n) (F : VT n u →L[ℝ] Cod n ν u) (hF : ModuleAt A F)
    (k : Fin u → Option (Fin n)) (G : ν × (Fin u → Option (Fin n)) → Pol n) :
    rmul A k (phiAdj F G) = phiAdj F (emul A k G) := by
  funext ρ'
  ext α
  rw [phiAdj_coeff]
  have e : (WithLp.toLp 2 fun q => (emul A k G q).coeff α : Cod n ν u) =
      emulV A k (WithLp.toLp 2 fun q => (G q).coeff α) := by
    ext q
    simp [emul, emulV]
  rw [e, ← rmulV_adjoint A F hF]
  simp only [rmul, rmulV, coeff_sum, coeff_smul, smul_eq_mul, PiLp.toLp_apply, phiAdj_coeff]

theorem kV_phiAdj (A : HeatAlg n) (F : VT n u →L[ℝ] Cod n ν u) (hF : ModuleAt A F) (h : ℕ)
    (G : ν × (Fin u → Option (Fin n)) → Pol n) (Q : Pol n) :
    kV A h (phiAdj F G) Q = phiAdj F (kE A h G Q) := by
  funext ρ
  simp only [kV, rmul_phiAdj A F hF, kE, phiAdj, sig_sum_left, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => smul_comm _ _ _

end Kernel

section Adj

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- (3.5): `𝓑_u^* G = √(λ_u/u!) ⟨g^{⊗u}, Φ_u^* G⟩`, the Fock adjoint of `𝓑_u` (`bOp`). -/
noncomputable def bAdj (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ)
    (G : CodIdx n μ u → Pol n) : Pol n :=
  cB E u • ins (phiAdj (Φ u) G)

/-- **The identity behind (3.8)** (source lines 391–405; milestone-0 report F23): for one `u`
and one order `h`, `Σ_h(𝓑_u^* G, Q) = 𝓑_u^* K` with `K = kE A h G Q`, using the module
property (3.2) of `Φ_u`. -/
theorem sig_bAdj (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ)
    (hF : ModuleAt A (Φ u)) (h : ℕ) (G : CodIdx n μ u → Pol n) (Q : Pol n) :
    sig A h (bAdj E Φ u G) Q = bAdj E Φ u (kE A h G Q) := by
  rw [bAdj, sig_smul_left, sig_ins, kV_phiAdj A (Φ u) hF, bAdj]

end Adj

end CommunicationComplexity.SubpolyRank.Heat.Shared
