import CommunicationComplexity.NOF.DisjRand.LamHist

/-!
# The law of the pattern counts of `λ_{k,m}` ([She13] Algorithm 2, Proposition 4.4)

Stage 7 of `NOF_DISJ_RAND_PLAN.md` (§2.2.1, §4 Stage 7). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005), p. 35.
Helpers live in `CommunicationComplexity.NOF.DisjRand.St`.

Instances of the generic `St.L_eq_sum` (`NOF/DisjRand/LamHist.lean`) for the two matrices of a
`λ_{k,m}` sample, given the bits `f, f'`:

* `A`: the block values `gaVal` (`oneVal` above `1^{k−1}`, `regVal (2m)` elsewhere), the block
  laws `qLA` (`qOne` above `1^{k−1}`, `hypBeta (2m − 1)` elsewhere) and the ranges `rangeA`;
  `blockDataA` checks the hypotheses, and `lamA_eq` is the pattern-count form of `lamA`.
* `B`: `regVal m` with `hypBeta (m − 1)` above every `z` (`blockDataB`, `lamB_eq`).
* `sum_lamA`, `sum_lamB` and `sum_lam`: `λ_{k,m}` is a probability distribution (`k, m ≥ 1`).

The block laws are `hypBeta` exactly ([She13] Lemma 4.9: "`a_{λ,z} ∼ β_{2m−1}`,
`b_{λ,z} ∼ β_{m−1}`"),
for the count of the pattern `(e_z, e'_z)` with `e_z = eBit f z` (the pattern printed in (4.16)
needs the bars, outline §9 item 2).
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace St

open P1

variable {k : ℕ}

/-! ### Sums over `Fin n` of laws supported on `{1, …, M + 2}` -/

/-- A sum over `Fin (M + 3)` is the value at `0` plus the sum over `{1, …, M + 2}`. -/
theorem sum_fin_eq (M n : ℕ) (hn : n = M + 3) (f : ℕ → ℝ) :
    ∑ j : Fin n, f j = f 0 + ∑ j ∈ Icc 1 (M + 2), f j := by
  subst hn
  rw [Fin.sum_univ_eq_sum_range (fun j => f j), Finset.sum_range_succ',
    An.sum_Icc_one_eq_sum_range]
  ring

theorem hypBeta_zero (M : ℕ) : hypBeta M 0 = 0 := by simp [hypBeta]

theorem sum_fin_hypBeta (M n : ℕ) (hn : n = M + 3) : ∑ j : Fin n, hypBeta M j = 1 := by
  rw [sum_fin_eq M n hn, hypBeta_zero, sum_hypBeta, zero_add]

theorem hypBeta_ne_zero {M j : ℕ} (h : hypBeta M j ≠ 0) : 1 ≤ j ∧ j ≤ M + 2 := by
  unfold hypBeta at h
  split_ifs at h with h1
  · refine ⟨h1, ?_⟩
    by_contra h2
    rw [Nat.choose_eq_zero_of_lt (by omega)] at h
    simp at h
  · simp at h

theorem hypBeta_nonneg (M j : ℕ) : 0 ≤ hypBeta M j := by
  unfold hypBeta; split_ifs <;> positivity

theorem eBit_allOnes (f : Bool) (j : ℕ) : eBit f (allOnes j) = f := by
  simp [eBit, allOnes]

/-! ### The matrix `A` -/

/-- The block values of `A`: `oneVal` above `1^{k−1}`, `regVal (2m)` elsewhere. -/
def gaVal (k m : ℕ) (f f' : Bool) (z : Col (k - 1)) (j : ℕ) (x y : Bool) : ℕ :=
  if z = allOnes (k - 1) then oneVal m f f' j x y else regVal (2 * m) (eBit f z) (eBit f' z) j x y

theorem gaVal_def (k m : ℕ) (f f' : Bool) (z : Col (k - 1)) (j : ℕ) (x y : Bool) :
    gaVal k m f f' z j x y = if z = allOnes (k - 1) then oneVal m f f' j x y
      else regVal (2 * m) (eBit f z) (eBit f' z) j x y :=
  rfl

/-- **The histogram of `A` given `f, f'` and the pattern counts `c`.** -/
def GA (k m : ℕ) (f f' : Bool) (c : Col (k - 1) → ℕ) : Col (k + 1) → ℕ :=
  Gof (gaVal k m f f') c

theorem GA_def (k m : ℕ) (f f' : Bool) (c : Col (k - 1) → ℕ) :
    GA k m f f' c = Gof (gaVal k m f f') c :=
  rfl

/-- The law of the pattern count of block `z` of `A` under `λ` given `f, f'`. -/
noncomputable def qLA (k m : ℕ) (f f' : Bool) (z : Col (k - 1)) (j : ℕ) : ℝ :=
  if z = allOnes (k - 1) then qOne m f f' j else hypBeta (2 * m - 1) j

theorem qLA_def (k m : ℕ) (f f' : Bool) (z : Col (k - 1)) (j : ℕ) :
    qLA k m f f' z j = if z = allOnes (k - 1) then qOne m f f' j else hypBeta (2 * m - 1) j :=
  rfl

/-- The range of the pattern count of block `z` of `A`. -/
def rangeA (k m : ℕ) (f f' : Bool) (z : Col (k - 1)) (j : ℕ) : Prop :=
  if z = allOnes (k - 1) then j ≤ (f && f').toNat else 1 ≤ j ∧ j ≤ 2 * m + 1

theorem rangeA_def (k m : ℕ) (f f' : Bool) (z : Col (k - 1)) (j : ℕ) :
    rangeA k m f f' z j =
      if z = allOnes (k - 1) then j ≤ (f && f').toNat else 1 ≤ j ∧ j ≤ 2 * m + 1 :=
  rfl

/-- The pattern read off block `z` of `A`: `(1, 1)` above `1^{k−1}`, `(e_z, e'_z)` elsewhere. -/
def pxA (f : Bool) (z : Col (k - 1)) : Bool := if z = allOnes (k - 1) then true else eBit f z

theorem pxA_def (f : Bool) (z : Col (k - 1)) :
    pxA f z = if z = allOnes (k - 1) then true else eBit f z :=
  rfl

theorem qOne_ne_zero {m j : ℕ} {f f' : Bool} (h : qOne m f f' j ≠ 0) : j ≤ (f && f').toNat := by
  unfold qOne at h
  by_cases hf : f = true ∧ f' = true
  · obtain ⟨rfl, rfl⟩ := hf
    simp only [and_self, ↓reduceIte] at h
    simp only [Bool.and_self, Bool.toNat_true]
    by_contra hj
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
    exact h rfl
  · rw [ite_eq_right hf] at h
    have : j = 0 := by
      by_contra hj
      rw [ite_eq_right hj] at h
      exact h rfl
    omega

theorem gammaHist_col2_one (hk : 1 ≤ k) (m : ℕ) (f x : Bool) :
    gammaHist k (2 * m) f (col2 (allOnes (k - 1)) x) = oneRow m f x := by
  rw [gammaHist_col2 hk, eBit_allOnes]
  simp [oneRow]

theorem gammaHist_col2_reg (hk : 1 ≤ k) (m : ℕ) (f : Bool) {z : Col (k - 1)}
    (hz : z ≠ allOnes (k - 1)) (x : Bool) :
    gammaHist k (2 * m) f (col2 z x) = (if x = eBit f z then 1 else 0) + 2 * m := by
  rw [gammaHist_col2 hk]
  simp [hz]

/-- The hypotheses of `L_eq_sum` for `A`. -/
theorem blockDataA (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) :
    BlockData (R := 2 * m + 2) (gammaHist k (2 * m) f) (gammaHist k (2 * m) f')
      (gaVal k m f f') (qLA k m f f') (rangeA k m f f') (pxA f) (pxA f') where
  q_ne z j h := by
    unfold qLA at h; unfold rangeA
    split_ifs at h ⊢ with hz
    · exact qOne_ne_zero h
    · have := hypBeta_ne_zero h; omega
  lt z j h := by
    unfold rangeA at h
    split_ifs at h
    · have : (f && f').toNat ≤ 1 := by cases f <;> cases f' <;> simp
      omega
    · omega
  cons z j h := by
    unfold rangeA at h
    by_cases hz : z = allOnes (k - 1)
    · subst hz
      rw [ite_eq_left rfl] at h
      simp only [gaVal, ↓reduceIte, gammaHist_col2_one hk]
      exact oneVal_cons hm h
    · rw [ite_eq_right hz] at h
      simp only [gaVal, hz, ↓reduceIte, gammaHist_col2_reg hk m _ hz]
      exact regVal_cons _ _ h.1 h.2
  marg z a h1 h2 := by
    by_cases hz : z = allOnes (k - 1)
    · subst hz
      simp only [gammaHist_col2_one hk] at h1 h2
      simp only [rangeA, pxA, gaVal, ↓reduceIte]
      exact one_of_marg h1 h2
    · simp only [gammaHist_col2_reg hk m _ hz] at h1 h2
      simp only [rangeA, pxA, gaVal, hz, ↓reduceIte]
      have := reg_of_marg h1 h2
      exact ⟨⟨this.1.1, by omega⟩, this.2⟩
  read z j := by
    by_cases hz : z = allOnes (k - 1)
    · subst hz; simp [gaVal, pxA, oneVal]
    · simp only [gaVal, pxA, hz, ↓reduceIte, regVal_read]
  ratio z j h := by
    rw [topMarg_gammaHist hk]
    by_cases hz : z = allOnes (k - 1)
    · subst hz
      rw [rangeA, ite_eq_left rfl] at h
      simp only [gammaHist_col2_one hk, gaVal, qLA, topA, ↓reduceIte]
      exact one_ratio hm h
    · rw [rangeA, ite_eq_right hz] at h
      simp only [gammaHist_col2_reg hk m _ hz, gaVal, qLA, topA, hz, ↓reduceIte]
      rw [prod_row_fact, prod_row_fact, prod_regVal_fact,
        show 4 * m + 1 = 2 * (2 * m) + 1 by ring]
      exact reg_ratio (by omega) h.1 h.2

/-- **The pattern-count form of the `A` factor of `λ_{k,m}`** ([She13] Algorithm 2): given
`f, f'`, the pattern counts of the blocks of `A` are independent with laws `qLA` (`hypBeta (2m−1)`
for `z ≠ 1^{k−1}`), and `A` is a uniform arrangement of `GA f f' c`. -/
theorem lamA_eq (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool)
    (X : Fin (k + 1) → Fin (gammaLen k (2 * m)) → Bool) :
    lamA k m f f' X = ∑ c : Col (k - 1) → Fin (2 * m + 2),
      (∏ z, qLA k m f f' z (c z)) * arrW (GA k m f f' fun z => (c z : ℕ)) X := by
  rw [lamA, ← topMarg_gammaHist hk m f]
  exact L_eq_sum hk (size_gammaHist hk _ _) (size_gammaHist hk _ _) (blockDataA hk hm f f') X

theorem sum_fin_qOne (m n : ℕ) (hn : n = 2 * m + 2) (f f' : Bool) :
    ∑ j : Fin n, qOne m f f' j = 1 := by
  subst hn
  rw [Fin.sum_univ_eq_sum_range (fun j => qOne m f f' j), Finset.sum_range_succ',
    Finset.sum_range_succ']
  have h0 : ∑ j ∈ range (2 * m), qOne m f f' (j + 1 + 1) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [qOne]
  rw [h0]
  have hpos : (0 : ℝ) < 2 * m + 1 := by positivity
  cases f <;> cases f' <;> simp [qOne]
  field_simp
  ring

theorem sum_fin_qLA (m : ℕ) (hm : 1 ≤ m) (f f' : Bool) (z : Col (k - 1)) :
    ∑ j : Fin (2 * m + 2), qLA k m f f' z j = 1 := by
  unfold qLA
  split_ifs
  · exact sum_fin_qOne m _ rfl f f'
  · exact sum_fin_hypBeta (2 * m - 1) _ (by omega)

theorem sum_lamA (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) :
    ∑ X : Fin (k + 1) → Fin (gammaLen k (2 * m)) → Bool, lamA k m f f' X = 1 := by
  simp only [lamA, ← topMarg_gammaHist hk m f]
  rw [sum_L hk (size_gammaHist hk _ _) (size_gammaHist hk _ _) (blockDataA hk hm f f')]
  exact Finset.prod_eq_one fun z _ => sum_fin_qLA m hm f f' z

/-! ### The matrix `B` -/

/-- **The histogram of `B` given `f, f'` and the pattern counts `c`.** -/
def GB (k m : ℕ) (f f' : Bool) (c : Col (k - 1) → ℕ) : Col (k + 1) → ℕ :=
  Gof (fun z => regVal m (eBit f z) (eBit f' z)) c

theorem GB_def (k m : ℕ) (f f' : Bool) (c : Col (k - 1) → ℕ) :
    GB k m f f' c = Gof (fun z => regVal m (eBit f z) (eBit f' z)) c :=
  rfl

/-- The hypotheses of `L_eq_sum` for `B`. -/
theorem blockDataB (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) :
    BlockData (R := m + 2) (bHist k m f) (bHist k m f')
      (fun z => regVal m (eBit f z) (eBit f' z)) (fun _ j => hypBeta (m - 1) j)
      (fun _ j => 1 ≤ j ∧ j ≤ m + 1) (fun z => eBit f z) (fun z => eBit f' z) where
  q_ne z j h := by have := hypBeta_ne_zero h; omega
  lt z j h := by omega
  cons z j h := by
    simp only [bHist_col2 hk]
    exact regVal_cons _ _ h.1 h.2
  marg z a h1 h2 := by
    simp only [bHist_col2 hk] at h1 h2
    exact reg_of_marg h1 h2
  read z j := regVal_read _ _ _ _
  ratio z j h := by
    rw [topMarg_bHist hk]
    simp only [bHist_col2 hk, topB]
    rw [prod_row_fact, prod_row_fact, prod_regVal_fact]
    exact reg_ratio hm h.1 h.2

/-- **The pattern-count form of the `B` factor of `λ_{k,m}`**: given `f, f'`, the pattern
counts of the blocks of `B` are independent with law `hypBeta (m − 1)`. -/
theorem lamB_eq (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool)
    (Y : Fin (k + 1) → Fin (bLen k m) → Bool) :
    lamB k m f f' Y = ∑ c : Col (k - 1) → Fin (m + 2),
      (∏ _z : Col (k - 1), hypBeta (m - 1) (c _z)) * arrW (GB k m f f' fun z => (c z : ℕ)) Y := by
  rw [lamB, ← topMarg_bHist hk m f]
  exact L_eq_sum hk (size_bHist hk _ _) (size_bHist hk _ _) (blockDataB hk hm f f') Y

theorem sum_lamB (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) :
    ∑ Y : Fin (k + 1) → Fin (bLen k m) → Bool, lamB k m f f' Y = 1 := by
  simp only [lamB, ← topMarg_bHist hk m f]
  rw [sum_L hk (size_bHist hk _ _) (size_bHist hk _ _) (blockDataB hk hm f f')]
  exact Finset.prod_eq_one fun z _ => sum_fin_hypBeta (m - 1) _ (by omega)

/-! ### `λ_{k,m}` is a probability distribution -/

theorem lamA_nonneg (k m : ℕ) (f f' : Bool) (X : Fin (k + 1) → Fin (gammaLen k (2 * m)) → Bool) :
    0 ≤ lamA k m f f' X :=
  mul_nonneg (mul_nonneg (arrW_nonneg _ _) (arrW_nonneg _ _)) (Nat.cast_nonneg _)

theorem lamB_nonneg (k m : ℕ) (f f' : Bool) (Y : Fin (k + 1) → Fin (bLen k m) → Bool) :
    0 ≤ lamB k m f f' Y :=
  mul_nonneg (mul_nonneg (arrW_nonneg _ _) (arrW_nonneg _ _)) (Nat.cast_nonneg _)

/-- **`λ_{k,m}` is a probability distribution** (`k, m ≥ 1`). -/
theorem sum_lam (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) : ∑ x : LamSpace k m, lam k m x = 1 := by
  simp only [lam_eq hk]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun f _ => Finset.sum_comm).trans ?_
  have h4 : ∀ f f' : Bool,
      ∑ x : LamSpace k m, lamA k m f f' x.1 * lamB k m f f' x.2 / 4 = 1 / 4 := by
    intro f f'
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_lamA hk hm, sum_lamB hk hm]
    norm_num
  simp only [h4, Fintype.sum_bool]
  norm_num

end St

end CommunicationComplexity.NOF.DisjRand
