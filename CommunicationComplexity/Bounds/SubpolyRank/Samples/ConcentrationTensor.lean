import CommunicationComplexity.Bounds.SubpolyRank.Samples.Pins

/-!
# §5.4: the slot structure of `R_s`

The matrix facts of §5.4 of Luo's *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon
2612.02635v1) about `R_s = E_{i∼π} M_i^{⊗s}`, `M_i = (1 - ε) z_i z_i^T + ε I/n` (`mixPow`), as
matrices indexed by `Fin s → W`. Löwner comparisons are stated through quadratic forms
`quad M w = w^T M w`; no functional calculus is used.

* `pk M`: the tensor product `⊗_r M_r` of a family of matrices, with `pk_mul`, `pk_transpose`,
  `pk_one`, `pk_mulVec`; `pk_psd`: a tensor product of positive semidefinite matrices is positive
  semidefinite (through factorizations `M_r = B_r B_r^T` from the spectral theorem); `pk_mono`:
  the tensor product is monotone in each slot.
* `quad_mixPow_ge`: `R_s ⪰ (ε/n)^s I`, so `R_s` is positive definite.
* `slotProj y j = P_j`, the projection onto `y` in slot `j`, and `slotY π z ε j = Y = I_j ⊗ R_{s-1}`
  (the identity in slot `j`). `quad_mixPow_le_slotY` and `quad_slotY_le` are the paper's
  `e^{-L₀} Y ⪯ R_s ⪯ Y` (with `e^{L₀} = n/ε`), and `slotY_mul_slotProj` is `[Y, P_j] = 0`.
* `quad_proj_le`: if `R ⪯ Y ⪯ c R`, `Y ⪰ 0` and `[Y, P] = 0` for an orthogonal projection `P`,
  then `P R P ⪯ c R`. With the facts above this gives `P_j R_s P_j ⪯ e^{L₀} R_s`, the only form in
  which the comparison with `Y` is used (`ConcentrationAnalytic.lean`).
* `slotProj_tpowv`: `P_j v = v` for `v = y^{⊗s}`, and `sub_sq_le_sum_slotProj`:
  `I - v v^T ⪯ ∑_j (I - P_j)` for a unit vector `y` (the `P_j` commute and their product is
  `v v^T`).
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Concentration

open Matrix

/-! ### Quadratic forms -/

section Quad

variable {W : Type*} [Fintype W]

theorem dot_self_nonneg (w : W → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun a _ => mul_self_nonneg (w a)

theorem quad_add (M N : Matrix W W ℝ) (w : W → ℝ) : quad (M + N) w = quad M w + quad N w := by
  simp [quad, add_mulVec, dotProduct_add]

theorem quad_sub (M N : Matrix W W ℝ) (w : W → ℝ) : quad (M - N) w = quad M w - quad N w := by
  simp [quad, sub_mulVec, dotProduct_sub]

theorem quad_smul (c : ℝ) (M : Matrix W W ℝ) (w : W → ℝ) : quad (c • M) w = c * quad M w := by
  simp [quad, smul_mulVec, dotProduct_smul]

theorem quad_sum {ι : Type*} (S : Finset ι) (M : ι → Matrix W W ℝ) (w : W → ℝ) :
    quad (∑ i ∈ S, M i) w = ∑ i ∈ S, quad (M i) w := by
  simp [quad, sum_mulVec, dotProduct_sum]

theorem quad_one [DecidableEq W] (w : W → ℝ) : quad 1 w = w ⬝ᵥ w := by
  simp [quad]

/-- `w^T (A^T M A) w = (A w)^T M (A w)`. -/
theorem quad_conj (A M : Matrix W W ℝ) (w : W → ℝ) : quad (Aᵀ * M * A) w = quad M (A *ᵥ w) := by
  simp only [quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- `w^T (B B^T) w = ‖B^T w‖²`. -/
theorem quad_mul_transpose (B : Matrix W W ℝ) (w : W → ℝ) :
    quad (B * Bᵀ) w = (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) := by
  simp only [quad, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- For a symmetric idempotent `P`, `w^T P w = ‖P w‖²`. -/
theorem quad_of_idem [DecidableEq W] {P : Matrix W W ℝ} (hs : Pᵀ = P) (hi : P * P = P)
    (w : W → ℝ) : quad P w = (P *ᵥ w) ⬝ᵥ (P *ᵥ w) := by
  have e : P = Pᵀ * 1 * P := by rw [mul_one, hs, hi]
  conv_lhs => rw [e]
  rw [quad_conj, quad_one]

/-- A symmetric idempotent is a contraction. -/
theorem dot_mulVec_le_of_idem {P : Matrix W W ℝ} [DecidableEq W] (hs : Pᵀ = P) (hi : P * P = P)
    (w : W → ℝ) : (P *ᵥ w) ⬝ᵥ (P *ᵥ w) ≤ w ⬝ᵥ w := by
  have h1 : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hs]
  have h2 : (1 - P) * (1 - P) = 1 - P := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hi]; abel
  have := dot_self_nonneg ((1 - P) *ᵥ w)
  rw [← quad_of_idem h1 h2, quad_sub, quad_one, quad_of_idem hs hi] at this
  linarith

/-- Symmetric with nonnegative quadratic form (positive semidefinite). -/
def Psd (M : Matrix W W ℝ) : Prop := Mᵀ = M ∧ ∀ w, 0 ≤ quad M w

theorem psd_iff (M : Matrix W W ℝ) : Psd M ↔ Mᵀ = M ∧ ∀ w, 0 ≤ quad M w := Iff.rfl

theorem Psd.add {M N : Matrix W W ℝ} (hM : Psd M) (hN : Psd N) : Psd (M + N) :=
  ⟨by rw [transpose_add, hM.1, hN.1], fun w => by rw [quad_add]; linarith [hM.2 w, hN.2 w]⟩

theorem Psd.smul {M : Matrix W W ℝ} (hM : Psd M) {c : ℝ} (hc : 0 ≤ c) : Psd (c • M) :=
  ⟨by rw [transpose_smul, hM.1], fun w => by rw [quad_smul]; exact mul_nonneg hc (hM.2 w)⟩

theorem psd_zero : Psd (0 : Matrix W W ℝ) := ⟨transpose_zero, fun w => by simp [quad]⟩

theorem psd_one [DecidableEq W] : Psd (1 : Matrix W W ℝ) :=
  ⟨transpose_one, fun w => by rw [quad_one]; exact dot_self_nonneg w⟩

theorem quad_vecMulVec (y w : W → ℝ) : quad (vecMulVec y y) w = (y ⬝ᵥ w) ^ 2 := by
  simp only [quad, vecMulVec_mulVec]
  simp [dotProduct_smul, dotProduct_comm w y, sq]

theorem psd_vecMulVec (y : W → ℝ) : Psd (vecMulVec y y) :=
  ⟨transpose_vecMulVec y y, fun w => by rw [quad_vecMulVec]; positivity⟩

/-- A positive semidefinite matrix factors as `B B^T` (from the spectral theorem). -/
theorem Psd.exists_factor [DecidableEq W] {M : Matrix W W ℝ} (h : Psd M) :
    ∃ B : Matrix W W ℝ, M = B * Bᵀ := by
  have hH : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact h.1
  have hP : M.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => by
    simpa [quad] using h.2 x
  set U : Matrix W W ℝ := ((hH.eigenvectorUnitary : unitaryGroup W ℝ) : Matrix W W ℝ)
  refine ⟨U * diagonal fun k => √(hH.eigenvalues k), ?_⟩
  rw [transpose_mul, diagonal_transpose, mul_assoc, ← mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  have hd : (fun k => √(hH.eigenvalues k) * √(hH.eigenvalues k)) = hH.eigenvalues := by
    funext k; exact Real.mul_self_sqrt (hP.eigenvalues_nonneg k)
  rw [hd]
  conv_lhs => rw [hH.spectral_theorem]
  simp [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, mul_assoc]

end Quad

/-! ### Tensor products over slots -/

section PiKron

variable {ι : Type*} [Fintype ι] {W K K' : Type*}

/-- The tensor product `⊗_r M_r` of a family of matrices, indexed by functions `ι → W`. -/
def pk (M : ι → Matrix W K ℝ) : Matrix (ι → W) (ι → K) ℝ :=
  Matrix.of fun κ κ' => ∏ r, M r (κ r) (κ' r)

theorem pk_apply (M : ι → Matrix W K ℝ) (κ : ι → W) (κ' : ι → K) :
    pk M κ κ' = ∏ r, M r (κ r) (κ' r) := rfl

theorem pk_mul [DecidableEq ι] [Fintype K] (M : ι → Matrix W K ℝ) (N : ι → Matrix K K' ℝ) :
    pk M * pk N = pk fun r => M r * N r := by
  ext κ κ'
  simp only [pk, mul_apply, of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.prod_mul_distrib]

theorem pk_transpose (M : ι → Matrix W K ℝ) : (pk M)ᵀ = pk fun r => (M r)ᵀ := by
  ext κ κ'
  rfl

theorem pk_one [DecidableEq W] : pk (fun _ : ι => (1 : Matrix W W ℝ)) = 1 := by
  ext κ κ'
  simp only [pk, of_apply, one_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]

theorem pk_mulVec [DecidableEq ι] [Fintype K] (M : ι → Matrix W K ℝ) (g : ι → K → ℝ) :
    pk M *ᵥ (fun κ => ∏ r, g r (κ r)) = fun κ => ∏ r, (M r *ᵥ g r) (κ r) := by
  ext κ
  simp only [mulVec, dotProduct, pk, of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.prod_mul_distrib]

theorem pk_smul_all (c : ℝ) (M : ι → Matrix W K ℝ) :
    pk (fun r => c • M r) = c ^ Fintype.card ι • pk M := by
  ext κ κ'
  simp [pk, Finset.prod_mul_distrib, Finset.prod_const]

/-- Splitting off slot `j`. -/
theorem pk_ite_apply [DecidableEq ι] (j : ι) (A : Matrix W K ℝ) (M : ι → Matrix W K ℝ) (κ : ι → W)
    (κ' : ι → K) :
    pk (fun r => if r = j then A else M r) κ κ' = A (κ j) (κ' j) * ∏ r ∈ {j}ᶜ, M r (κ r) (κ' r) := by
  simp only [pk, of_apply]
  rw [Fintype.prod_eq_mul_prod_compl j]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun r hr => ?_
    have hr' : r ≠ j := by simpa using hr
    simp [hr']

theorem pk_ite_sub [DecidableEq ι] (j : ι) (A B : Matrix W K ℝ) (M : ι → Matrix W K ℝ) :
    pk (fun r => if r = j then A - B else M r) =
      pk (fun r => if r = j then A else M r) - pk (fun r => if r = j then B else M r) := by
  ext κ κ'
  simp only [Matrix.sub_apply, pk_ite_apply]
  ring

theorem pk_ite_smul [DecidableEq ι] (j : ι) (c : ℝ) (A : Matrix W K ℝ) (M : ι → Matrix W K ℝ) :
    pk (fun r => if r = j then c • A else M r) = c • pk (fun r => if r = j then A else M r) := by
  ext κ κ'
  simp only [Matrix.smul_apply, pk_ite_apply, smul_eq_mul]
  ring

/-- A tensor product of positive semidefinite matrices is positive semidefinite. -/
theorem pk_psd [DecidableEq ι] [Fintype W] [DecidableEq W] {M : ι → Matrix W W ℝ} (h : ∀ r, Psd (M r)) : Psd (pk M) := by
  choose B hB using fun r => (h r).exists_factor
  have e : pk M = pk B * (pk B)ᵀ := by
    rw [pk_transpose, pk_mul]
    congr 1
    funext r
    exact hB r
  refine ⟨?_, fun w => ?_⟩
  · rw [pk_transpose]
    congr 1
    funext r
    exact (h r).1
  · rw [e, quad_mul_transpose]
    exact dot_self_nonneg _

/-- The tensor product is monotone in the Löwner order, slot by slot. -/
theorem pk_mono [DecidableEq ι] [Fintype W] [DecidableEq W] {M M' : ι → Matrix W W ℝ} (h' : ∀ r, Psd (M' r))
    (h : ∀ r, Psd (M r - M' r)) (w : (ι → W) → ℝ) : quad (pk M') w ≤ quad (pk M) w := by
  have hM : ∀ r, Psd (M r) := fun r => by
    have := (h' r).add (h r)
    rwa [add_sub_cancel] at this
  have key : ∀ S : Finset ι, ∀ w, quad (pk fun r => if r ∈ S then M' r else M r) w ≤
      quad (pk M) w := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro w; simp
    | insert a S ha ih =>
      intro w
      set F : ι → Matrix W W ℝ := fun r => if r ∈ S then M' r else M r with hF
      have hF' : ∀ r, Psd (F r) := fun r => by
        simp only [hF]; split_ifs
        · exact h' r
        · exact hM r
      have e1 : (fun r => if r ∈ insert a S then M' r else M r) =
          fun r => if r = a then M' a else F r := by
        funext r
        by_cases hr : r = a
        · subst hr; simp
        · simp [hr, hF]
      have e2 : F = fun r => if r = a then M a else F r := by
        funext r
        by_cases hr : r = a
        · subst hr; simp [hF, ha]
        · simp [hr]
      have hdiff : Psd (pk fun r => if r = a then M a - M' a else F r) := by
        refine pk_psd fun r => ?_
        split_ifs
        · exact h a
        · exact hF' r
      have := hdiff.2 w
      rw [pk_ite_sub, quad_sub, ← e2] at this
      rw [e1]
      exact (sub_nonneg.1 this).trans (ih w)
  have := key Finset.univ w
  simpa using this

end PiKron

/-! ### The objects of §5.4 -/

section Slots

variable {W : Type*} [Fintype W] [DecidableEq W] {s : ℕ}

/-- One factor `M = (1 - ε) t t^T + ε I/n` of `R_s`, `n = |W|`. -/
noncomputable def mixSlot (t : W → ℝ) (ε : ℝ) : Matrix W W ℝ :=
  Matrix.of fun a b => (1 - ε) * t a * t b + if a = b then ε / Fintype.card W else 0

theorem mixSlot_eq (t : W → ℝ) (ε : ℝ) :
    mixSlot t ε = (1 - ε) • vecMulVec t t + (ε / Fintype.card W) • (1 : Matrix W W ℝ) := by
  ext a b
  simp only [mixSlot, of_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, one_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- `R_s = ∑_i π_i M_i^{⊗s}`. -/
theorem mixPow_eq {Z : Type*} [Fintype Z] (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (s : ℕ) :
    mixPow π z ε s = ∑ i, π.prob i • pk (fun _ : Fin s => mixSlot (z i) ε) := by
  ext κ κ'
  simp [mixPow_apply, Matrix.sum_apply, pk, mixSlot]

variable {ε : ℝ}

theorem psd_mixSlot (t : W → ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : Psd (mixSlot t ε) := by
  rw [mixSlot_eq]
  exact ((psd_vecMulVec t).smul (by linarith)).add (psd_one.smul (by positivity))

theorem psd_mixSlot_sub (t : W → ℝ) (hε1 : ε ≤ 1) :
    Psd (mixSlot t ε - (ε / Fintype.card W) • (1 : Matrix W W ℝ)) := by
  rw [mixSlot_eq, add_sub_cancel_right]
  exact (psd_vecMulVec t).smul (by linarith)

theorem psd_one_sub_mixSlot [Nonempty W] (t : W → ℝ) (ht : t ⬝ᵥ t ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) : Psd (1 - mixSlot t ε) := by
  refine ⟨by rw [transpose_sub, transpose_one, (psd_mixSlot t hε0 hε1).1], fun w => ?_⟩
  have hn : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast Fintype.card_pos
  rw [quad_sub, quad_one, mixSlot_eq, quad_add, quad_smul, quad_smul, quad_vecMulVec, quad_one]
  have hcs : (t ⬝ᵥ w) ^ 2 ≤ (t ⬝ᵥ t) * (w ⬝ᵥ w) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t w
    simpa [dotProduct, sq] using this
  have hw := dot_self_nonneg w
  have h1 : (t ⬝ᵥ w) ^ 2 ≤ w ⬝ᵥ w := hcs.trans (by nlinarith)
  have h2 : ε / Fintype.card W ≤ ε := div_le_self hε0 hn
  nlinarith

theorem psd_smul_mixSlot_sub_one [Nonempty W] (t : W → ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Psd ((Fintype.card W / ε) • mixSlot t ε - 1) := by
  have hn : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have e : (Fintype.card W / ε) • mixSlot t ε - 1 =
      ((Fintype.card W / ε) * (1 - ε)) • vecMulVec t t +
        ((Fintype.card W / ε) * (ε / Fintype.card W) - 1) • (1 : Matrix W W ℝ) := by
    rw [mixSlot_eq, smul_add, smul_smul, smul_smul, sub_smul, one_smul]
    abel
  rw [e, show (Fintype.card W / ε) * (ε / Fintype.card W) - 1 = 0 by field_simp; ring,
    zero_smul, add_zero]
  exact (psd_vecMulVec t).smul (mul_nonneg (by positivity) (by linarith))

/-- `R_s ⪰ (ε/n)^s I`: `R_s` is positive definite. -/
theorem quad_mixPow_ge [Nonempty W] {Z : Type*} [Fintype Z] (π : FinDist Z) (z : Z → W → ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (w : (Fin s → W) → ℝ) :
    (ε / Fintype.card W) ^ s * (w ⬝ᵥ w) ≤ quad (mixPow π z ε s) w := by
  rw [mixPow_eq, quad_sum]
  have e0 : (ε / Fintype.card W) ^ s * (w ⬝ᵥ w) =
      ∑ i, π.prob i * ((ε / Fintype.card W) ^ s * (w ⬝ᵥ w)) := by
    rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
  rw [e0]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [quad_smul]
  refine mul_le_mul_of_nonneg_left ?_ (π.nonneg i)
  have e : quad (pk fun _ : Fin s => (ε / Fintype.card W) • (1 : Matrix W W ℝ)) w =
      (ε / Fintype.card W) ^ s * (w ⬝ᵥ w) := by
    rw [pk_smul_all, pk_one, quad_smul, quad_one, Fintype.card_fin]
  rw [← e]
  exact pk_mono (fun _ => psd_one.smul (by positivity)) (fun _ => psd_mixSlot_sub _ hε1.le) w

omit [DecidableEq W] in
/-- `y y^T` is idempotent for a unit vector `y`. -/
theorem vecMulVec_idem {y : W → ℝ} (hy : y ⬝ᵥ y = 1) :
    vecMulVec y y * vecMulVec y y = vecMulVec y y := by
  ext a b
  simp only [mul_apply, vecMulVec_apply]
  have hy' : ∑ t, y t * y t = 1 := hy
  calc ∑ t, y a * y t * (y t * y b) = y a * y b * ∑ t, y t * y t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = y a * y b := by rw [hy', mul_one]

omit [DecidableEq W] in
theorem vecMulVec_mulVec_self {y : W → ℝ} (hy : y ⬝ᵥ y = 1) : vecMulVec y y *ᵥ y = y := by
  ext a
  simp only [mulVec, dotProduct, vecMulVec_apply]
  have hy' : ∑ t, y t * y t = 1 := hy
  calc ∑ t, y a * y t * y t = y a * ∑ t, y t * y t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = y a := by rw [hy', mul_one]

/-- `P_j`, the orthogonal projection onto `y` in slot `j`. -/
noncomputable def slotProj (y : W → ℝ) (j : Fin s) : Matrix (Fin s → W) (Fin s → W) ℝ :=
  pk fun r => if r = j then vecMulVec y y else 1

/-- `Y = I_j ⊗ R_{s-1}`: `R_s` with the identity in slot `j`. -/
noncomputable def slotY {Z : Type*} [Fintype Z] (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ)
    (j : Fin s) : Matrix (Fin s → W) (Fin s → W) ℝ :=
  ∑ i, π.prob i • pk fun r => if r = j then 1 else mixSlot (z i) ε

/-- `P_S = ∏_{j ∈ S} P_j`, the projection onto `y` in the slots of `S`. -/
noncomputable def partProj (y : W → ℝ) (S : Finset (Fin s)) : Matrix (Fin s → W) (Fin s → W) ℝ :=
  pk fun r => if r ∈ S then vecMulVec y y else 1

omit [Fintype W] in
theorem slotProj_transpose (y : W → ℝ) (j : Fin s) : (slotProj y j)ᵀ = slotProj y j := by
  unfold slotProj
  rw [pk_transpose]
  congr 1
  funext r
  split_ifs <;> simp

theorem slotProj_idem {y : W → ℝ} (hy : y ⬝ᵥ y = 1) (j : Fin s) :
    slotProj y j * slotProj y j = slotProj y j := by
  unfold slotProj
  rw [pk_mul]
  congr 1
  funext r
  split_ifs <;> simp [vecMulVec_idem hy]

/-- `P_j v = v` for `v = y^{⊗s}`. -/
theorem slotProj_tpowv {y : W → ℝ} (hy : y ⬝ᵥ y = 1) (j : Fin s) :
    slotProj y j *ᵥ tpowv s y = tpowv s y := by
  have := pk_mulVec (fun r : Fin s => if r = j then vecMulVec y y else (1 : Matrix W W ℝ))
    (fun _ => y)
  refine this.trans ?_
  funext κ
  simp only [tpowv]
  refine Finset.prod_congr rfl fun r _ => ?_
  split_ifs <;> simp [vecMulVec_mulVec_self hy]

/-- `[Y, P_j] = 0`. -/
theorem slotY_mul_slotProj {Z : Type*} [Fintype Z] (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ)
    (y : W → ℝ) (j : Fin s) : slotY π z ε j * slotProj y j = slotProj y j * slotY π z ε j := by
  unfold slotY slotProj
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, pk_mul, pk_mul]
  congr 2
  funext r
  split_ifs <;> simp

theorem quad_slotY_nonneg {Z : Type*} [Fintype Z] (π : FinDist Z) (z : Z → W → ℝ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (j : Fin s) (w : (Fin s → W) → ℝ) : 0 ≤ quad (slotY π z ε j) w := by
  rw [slotY, quad_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [quad_smul]
  refine mul_nonneg (π.nonneg i) ((pk_psd fun r => ?_).2 w)
  split_ifs
  · exact psd_one
  · exact psd_mixSlot _ hε0.le hε1.le

/-- `R_s ⪯ Y`. -/
theorem quad_mixPow_le_slotY [Nonempty W] {Z : Type*} [Fintype Z] (π : FinDist Z)
    (z : Z → W → ℝ) (hz : ∀ i, 0 < π.prob i → z i ⬝ᵥ z i ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (j : Fin s) (w : (Fin s → W) → ℝ) : quad (mixPow π z ε s) w ≤ quad (slotY π z ε j) w := by
  rw [mixPow_eq, slotY, quad_sum, quad_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [quad_smul, quad_smul]
  rcases (π.nonneg i).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ h.le
    refine pk_mono (fun _ => psd_mixSlot _ hε0.le hε1.le) (fun r => ?_) w
    split_ifs
    · exact psd_one_sub_mixSlot _ (hz i h) hε0.le hε1.le
    · rw [sub_self]; exact psd_zero

/-- `Y ⪯ e^{L₀} R_s` with `e^{L₀} = n/ε`. -/
theorem quad_slotY_le [Nonempty W] {Z : Type*} [Fintype Z] (π : FinDist Z) (z : Z → W → ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (j : Fin s) (w : (Fin s → W) → ℝ) :
    quad (slotY π z ε j) w ≤ (Fintype.card W / ε) * quad (mixPow π z ε s) w := by
  rw [mixPow_eq, slotY, quad_sum, quad_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [quad_smul, quad_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (π.nonneg i)
  have e : pk (fun _ : Fin s => mixSlot (z i) ε) =
      pk fun r => if r = j then mixSlot (z i) ε else mixSlot (z i) ε := by simp
  rw [e, ← quad_smul, ← pk_ite_smul]
  refine pk_mono (fun r => ?_) (fun r => ?_) w
  · split_ifs
    · exact psd_one
    · exact psd_mixSlot _ hε0.le hε1.le
  · split_ifs
    · exact psd_smul_mixSlot_sub_one _ hε0 hε1.le
    · rw [sub_self]; exact psd_zero

end Slots

/-! ### Two lemmas on projections -/

section Proj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `R ⪯ Y ⪯ c R`, `Y ⪰ 0` and `Y` commutes with the orthogonal projection `P`, then
`P R P ⪯ c R`. -/
theorem quad_proj_le {R Y P : Matrix V V ℝ} {c : ℝ} (hPs : Pᵀ = P) (hPi : P * P = P)
    (hYP : Y * P = P * Y) (hY : ∀ w, 0 ≤ quad Y w) (h1 : ∀ w, quad R w ≤ quad Y w)
    (h2 : ∀ w, quad Y w ≤ c * quad R w) (w : V → ℝ) : quad R (P *ᵥ w) ≤ c * quad R w := by
  have hPY : P * Y = Y * P := hYP.symm
  have e : Y - Pᵀ * Y * P = (1 - P)ᵀ * Y * (1 - P) := by
    rw [transpose_sub, transpose_one, hPs]
    have e1 : (1 - P) * Y * (1 - P) = Y - P * Y - Y * P + P * Y * P := by noncomm_ring
    rw [e1, hPY, mul_assoc Y P P, hPi]
    abel
  have key : quad Y (P *ᵥ w) ≤ quad Y w := by
    have := hY ((1 - P) *ᵥ w)
    rw [← quad_conj, ← e, quad_sub, quad_conj] at this
    linarith
  linarith [h1 (P *ᵥ w), h2 w]

/-- For commuting orthogonal projections `A`, `B`: `w^T A w - w^T A B w ≤ w^T (I - B) w`. -/
theorem quad_sub_quad_mul_le {A B : Matrix V V ℝ} (hAs : Aᵀ = A) (hAi : A * A = A)
    (hBs : Bᵀ = B) (hBi : B * B = B) (hAB : A * B = B * A) (w : V → ℝ) :
    quad A w - quad (A * B) w ≤ quad (1 - B) w := by
  have h1 : (1 - B) * (1 - A) = (1 - A) * (1 - B) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hAB]; abel
  have hA' : (1 - A) * (1 - A) = 1 - A := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hAi]; abel
  have hB' : (1 - B) * (1 - B) = 1 - B := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hBi]; abel
  have hEs : ((1 - A) * (1 - B))ᵀ = (1 - A) * (1 - B) := by
    rw [transpose_mul, transpose_sub, transpose_sub, transpose_one, hAs, hBs, h1]
  have hEi : (1 - A) * (1 - B) * ((1 - A) * (1 - B)) = (1 - A) * (1 - B) := by
    calc (1 - A) * (1 - B) * ((1 - A) * (1 - B))
        = (1 - A) * ((1 - B) * (1 - A)) * (1 - B) := by simp only [mul_assoc]
      _ = (1 - A) * ((1 - A) * (1 - B)) * (1 - B) := by rw [h1]
      _ = ((1 - A) * (1 - A)) * ((1 - B) * (1 - B)) := by simp only [mul_assoc]
      _ = (1 - A) * (1 - B) := by rw [hA', hB']
  have hE : quad ((1 - A) * (1 - B)) w = quad (1 - B) w - quad A w + quad (A * B) w := by
    have : (1 - A) * (1 - B) = 1 - B - A + A * B := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
    rw [this, quad_add, quad_sub, quad_sub]
  have := dot_self_nonneg (((1 - A) * (1 - B)) *ᵥ w)
  rw [← quad_of_idem hEs hEi, hE] at this
  linarith

end Proj

section Product

variable {W : Type*} [Fintype W] [DecidableEq W] {s : ℕ}

omit [Fintype W] in
theorem partProj_empty (y : W → ℝ) : partProj y (∅ : Finset (Fin s)) = 1 := by
  simp [partProj, pk_one]

omit [Fintype W] in
theorem partProj_univ (y : W → ℝ) :
    partProj y (Finset.univ : Finset (Fin s)) = vecMulVec (tpowv s y) (tpowv s y) := by
  ext κ κ'
  simp [partProj, pk, vecMulVec_apply, tpowv, Finset.prod_mul_distrib]

theorem partProj_insert (y : W → ℝ) {a : Fin s} {S : Finset (Fin s)} (ha : a ∉ S) :
    partProj y (insert a S) = partProj y S * slotProj y a := by
  unfold partProj slotProj
  rw [pk_mul]
  congr 1
  funext r
  by_cases hr : r = a
  · subst hr; simp [ha]
  · simp [hr]

theorem slotProj_mul_partProj (y : W → ℝ) (a : Fin s) (S : Finset (Fin s)) :
    slotProj y a * partProj y S = partProj y S * slotProj y a := by
  unfold partProj slotProj
  rw [pk_mul, pk_mul]
  congr 1
  funext r
  split_ifs <;> simp

omit [Fintype W] in
theorem partProj_transpose (y : W → ℝ) (S : Finset (Fin s)) : (partProj y S)ᵀ = partProj y S := by
  unfold partProj
  rw [pk_transpose]
  congr 1
  funext r
  split_ifs <;> simp

theorem partProj_idem {y : W → ℝ} (hy : y ⬝ᵥ y = 1) (S : Finset (Fin s)) :
    partProj y S * partProj y S = partProj y S := by
  unfold partProj
  rw [pk_mul]
  congr 1
  funext r
  split_ifs <;> simp [vecMulVec_idem hy]

/-- `I - v v^T ⪯ ∑_j (I - P_j)` for `v = y^{⊗s}`, `y` a unit vector: the `P_j` are commuting
orthogonal projections with product `v v^T`. -/
theorem sub_sq_le_sum_slotProj {y : W → ℝ} (hy : y ⬝ᵥ y = 1) (w : (Fin s → W) → ℝ) :
    w ⬝ᵥ w - (tpowv s y ⬝ᵥ w) ^ 2 ≤ ∑ j, quad (1 - slotProj y j) w := by
  have key : ∀ S : Finset (Fin s),
      w ⬝ᵥ w - quad (partProj y S) w ≤ ∑ j ∈ S, quad (1 - slotProj y j) w := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [partProj_empty, quad_one]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, partProj_insert y ha]
      have := quad_sub_quad_mul_le (partProj_transpose y S) (partProj_idem hy S)
        (slotProj_transpose y a) (slotProj_idem hy a) (slotProj_mul_partProj y a S).symm w
      linarith
  have := key Finset.univ
  rwa [partProj_univ, quad_vecMulVec] at this

end Product


end CommunicationComplexity.SubpolyRank.Samples.Concentration
