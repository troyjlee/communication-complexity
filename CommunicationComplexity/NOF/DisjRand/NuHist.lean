import CommunicationComplexity.NOF.DisjRand.LamLaw

/-!
# `ν^i_{k,m}` on histograms ([She13] Algorithms 3–4, Proposition 4.5)

Stage 7 of `NOF_DISJ_RAND_PLAN.md` (§2.2.1, §4 Stage 7). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005),
pp. 36–37. Helpers live in `CommunicationComplexity.NOF.DisjRand.St`.

`P1.nu i k m` (Stage 5) is Algorithm 3 on histograms: fair bits `f, f'`, hypergeometric counts
`J z` (law `hypW (2m − 1)`, with `J (1^{k−1}) = 0`) and `J' z` (law `hypW (m − 1)`), and uniform
arrangements of `nuCountA k m f f' J` and `nuCountB i k m f f' J'`.

* `nu_eq`: `ν(x) = ¼ Σ_{f,f'} nuA f f' x.1 · nuB i f f' x.2`.
* **Proposition 4.5** (`nuCountA_eq_nuHistA`, `nuCountB_eq_nuHistB`, `nu_eq_sum_nuP`): for every
  `f, f'`, `nuCountA k m f f' J = nuHistA k (Pof i k m J J') f f'` and likewise for `B`, where
  `Pof` reads off [She13]'s `P_1, …, P_8` (outline §2.5): `P_1 = P_2 = 2m − 1 − J`, `P_3 = J`,
  `P_4 = J + 1` above `z ≠ 1^{k−1}`, `P_1 = P_2 = P_4 = 0` and `P_3 = 2m − 1` above `1^{k−1}`;
  `P_5 = P_6 = m − 1 − J'`, `P_7 = J' + [i = 1]`, `P_8 = J' + [i = 0]`. Hence
  `ν^i_{k,m} = Σ_{J,J'} w(J, J') ν^i_{k,P(J,J')}` with the Algorithm 3 weights `w ≥ 0`, `Σ w = 1`
  (`sum_wJ`). `P_1, P_2, P_4` have no all-ones column (`Pof_allOnes`), and every `P(J, J')` has
  the widths of `λ_{k,m}` (`size_nuCountA`, `size_nuCountB`).
* **The pattern-count form** (`nuA_eq`, `nuB_eq`), for Lemma 4.9: Algorithm 3's histograms are
  `GA f f' (kapA J)` and `GB f f' (kapB J')` (`nuCountA_eq_GA`, `nuCountB_eq_GB`), with the count
  of the pattern `(e_z, e'_z)` equal to `J z + j` or `2m − J z` (`kapA`). Its law is
  `hypAlpha (2m − 1) (jA f f' z)` (`fiber_kapA`; `jA ∈ {1, 2}` is the number of fixed tail columns
  of that pattern), resp. `hypAlpha (m − 1) (jB i f f' z)`, and the reindexing from `J` to pattern
  counts is `sum_reindex`. So `ν` and `λ` are mixtures of the same uniform arrangements
  `GA f f' c`, `GB f f' c'` with product weights over the blocks.
* `sum_nu`: `ν^i_{k,m}` is a probability distribution.

Natural subtraction: `2m − 1 − J z` with `J z ≤ 2m − 1` (`J z : Fin (2m)`), `m − 1 − J' z` with
`J' z ≤ m − 1`, and `2m − J z ≥ 1`; `hypW r j` is only evaluated at `j ≤ r`.
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace St

open P1

variable {k : ℕ}

/-! ### Algorithm 3 given its bits -/

/-- The weight of `J z` in Algorithm 3 (`J (1^{k−1}) = 0`). -/
noncomputable def wA (k m : ℕ) (z : Col (k - 1)) (j : ℕ) : ℝ :=
  if z = allOnes (k - 1) then (if j = 0 then 1 else 0) else hypW (2 * m - 1) j

theorem wA_def (k m : ℕ) (z : Col (k - 1)) (j : ℕ) :
    wA k m z j = if z = allOnes (k - 1) then (if j = 0 then 1 else 0) else hypW (2 * m - 1) j :=
  rfl

/-- The `A` part of Algorithm 3 given `f, f'`. -/
noncomputable def nuA (k m : ℕ) (f f' : Bool) (X : Fin (k + 1) → Fin (gammaLen k (2 * m)) → Bool) :
    ℝ :=
  ∑ J : Col (k - 1) → Fin (2 * m), (∏ z, wA k m z (J z)) *
    arrW (nuCountA k m f f' fun z => (J z : ℕ)) X

theorem nuA_def (k m : ℕ) (f f' : Bool) (X : Fin (k + 1) → Fin (gammaLen k (2 * m)) → Bool) :
    nuA k m f f' X = ∑ J : Col (k - 1) → Fin (2 * m), (∏ z, wA k m z (J z)) *
      arrW (nuCountA k m f f' fun z => (J z : ℕ)) X :=
  rfl

/-- The `B` part of Algorithm 3 given `f, f'`. -/
noncomputable def nuB (i : Bool) (k m : ℕ) (f f' : Bool) (Y : Fin (k + 1) → Fin (bLen k m) → Bool) :
    ℝ :=
  ∑ J' : Col (k - 1) → Fin m, (∏ z, hypW (m - 1) (J' z)) *
    arrW (nuCountB i k m f f' fun z => (J' z : ℕ)) Y

theorem nuB_def (i : Bool) (k m : ℕ) (f f' : Bool) (Y : Fin (k + 1) → Fin (bLen k m) → Bool) :
    nuB i k m f f' Y = ∑ J' : Col (k - 1) → Fin m, (∏ z, hypW (m - 1) (J' z)) *
      arrW (nuCountB i k m f f' fun z => (J' z : ℕ)) Y :=
  rfl

theorem nu_eq (i : Bool) {m : ℕ} (x : LamSpace k m) :
    nu i k m x = ∑ f : Bool, ∑ f' : Bool, nuA k m f f' x.1 * nuB i k m f f' x.2 / 4 := by
  unfold nu nuA nuB
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun J' _ => ?_
  simp only [wA]
  ring

theorem hypW_nonneg (r j : ℕ) : 0 ≤ hypW r j := by unfold hypW; positivity

theorem wA_nonneg (k m : ℕ) (z : Col (k - 1)) (j : ℕ) : 0 ≤ wA k m z j := by
  unfold wA; split_ifs <;> first | exact hypW_nonneg _ _ | norm_num

theorem nuA_nonneg (k m : ℕ) (f f' : Bool) (X : Fin (k + 1) → Fin (gammaLen k (2 * m)) → Bool) :
    0 ≤ nuA k m f f' X :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => wA_nonneg _ _ _ _)
    (arrW_nonneg _ _)

theorem nuB_nonneg (i : Bool) (k m : ℕ) (f f' : Bool) (Y : Fin (k + 1) → Fin (bLen k m) → Bool) :
    0 ≤ nuB i k m f f' Y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => hypW_nonneg _ _)
    (arrW_nonneg _ _)

/-! ### Algorithm 3's histograms as pattern-count histograms -/

/-- The count of the pattern `(e_z, e'_z)` in block `z` of Algorithm 3's `A`: random part
`(J, 2m−1−J, 2m−1−J, J)` for `(11, 10, 01, 00)` plus the tail `(1,1), (e_z,0), (0,e'_z)`; at
`1^{k−1}` the count of `(1, 1)`, which is `0`. -/
def kapA (k m : ℕ) (f f' : Bool) (J : Col (k - 1) → ℕ) (z : Col (k - 1)) : ℕ :=
  if z = allOnes (k - 1) then 0
  else if eBit f z = eBit f' z then J z + (if eBit f z = true then 1 else 2) else 2 * m - J z

theorem kapA_def (k m : ℕ) (f f' : Bool) (J : Col (k - 1) → ℕ) (z : Col (k - 1)) :
    kapA k m f f' J z = if z = allOnes (k - 1) then 0
      else if eBit f z = eBit f' z then J z + (if eBit f z = true then 1 else 2)
        else 2 * m - J z :=
  rfl

/-- The count of the pattern `(e_z, e'_z)` in block `z` of Algorithm 3's `B`: random part
`(J', m−1−J', m−1−J', J')` plus the tail `(ī, ī), (e_z, i), (i, e'_z)`. -/
def kapB (i : Bool) (k m : ℕ) (f f' : Bool) (J : Col (k - 1) → ℕ) (z : Col (k - 1)) : ℕ :=
  if eBit f z = eBit f' z then J z + (if eBit f z = i then 2 else 1) else m - J z

theorem kapB_def (i : Bool) (k m : ℕ) (f f' : Bool) (J : Col (k - 1) → ℕ) (z : Col (k - 1)) :
    kapB i k m f f' J z =
      if eBit f z = eBit f' z then J z + (if eBit f z = i then 2 else 1) else m - J z :=
  rfl

/-- Algorithm 3's `A` histogram is the pattern-count histogram `GA f f' (kapA J)`. -/
theorem nuCountA_eq_GA (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) {J : Col (k - 1) → ℕ}
    (hJ : ∀ z, J z ≤ 2 * m - 1) : nuCountA k m f f' J = GA k m f f' (kapA k m f f' J) := by
  refine funext_col3 hk fun z x y => ?_
  rw [GA, Gof_colOf hk]
  simp only [nuCountA, topC_colOf, rowA_colOf, rowB_colOf hk, gaVal, kapA]
  by_cases hz : z = allOnes (k - 1)
  · simp only [hz, ↓reduceIte]
    cases x <;> cases y <;> cases f <;> cases f' <;> simp [oneVal] <;> omega
  · simp only [hz, ↓reduceIte, regVal]
    have := hJ z
    cases x <;> cases y <;> cases h1 : eBit f z <;> cases h2 : eBit f' z <;> simp <;> omega

/-- Algorithm 3's `B` histogram is the pattern-count histogram `GB f f' (kapB J')`. -/
theorem nuCountB_eq_GB (hk : 1 ≤ k) (i : Bool) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool)
    {J : Col (k - 1) → ℕ} (hJ : ∀ z, J z ≤ m - 1) :
    nuCountB i k m f f' J = GB k m f f' (kapB i k m f f' J) := by
  refine funext_col3 hk fun z x y => ?_
  rw [GB, Gof_colOf hk]
  simp only [nuCountB, topC_colOf, rowA_colOf, rowB_colOf hk, kapB, regVal]
  have := hJ z
  cases x <;> cases y <;> cases i <;> cases h1 : eBit f z <;> cases h2 : eBit f' z <;> simp <;>
    omega

theorem kapA_range (k : ℕ) {m : ℕ} (f f' : Bool) {J : Col (k - 1) → ℕ}
    (hJ : ∀ z, J z ≤ 2 * m - 1) (hm : 1 ≤ m) (z : Col (k - 1)) :
    rangeA k m f f' z (kapA k m f f' J z) := by
  have := hJ z
  unfold rangeA kapA
  split_ifs <;> omega

theorem kapB_range (i : Bool) (k : ℕ) {m : ℕ} (f f' : Bool) {J : Col (k - 1) → ℕ}
    (hJ : ∀ z, J z ≤ m - 1) (hm : 1 ≤ m) (z : Col (k - 1)) :
    1 ≤ kapB i k m f f' J z ∧ kapB i k m f f' J z ≤ m + 1 := by
  have := hJ z
  unfold kapB
  split_ifs <;> omega

/-- Every Algorithm 3 histogram of `A` has `gammaLen k (2m)` columns. -/
theorem size_nuCountA (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) {J : Col (k - 1) → ℕ}
    (hJ : ∀ z, J z ≤ 2 * m - 1) : size (nuCountA k m f f' J) = gammaLen k (2 * m) := by
  rw [nuCountA_eq_GA hk hm f f' hJ, GA, size_Gof hk (blockDataA hk hm f f')
    (kapA_range k f f' hJ hm), size_gammaHist hk]

/-- Every Algorithm 3 histogram of `B` has `bLen k m` columns. -/
theorem size_nuCountB (hk : 1 ≤ k) (i : Bool) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool)
    {J : Col (k - 1) → ℕ} (hJ : ∀ z, J z ≤ m - 1) :
    size (nuCountB i k m f f' J) = bLen k m := by
  rw [nuCountB_eq_GB hk i hm f f' hJ, GB, size_Gof hk (blockDataB hk hm f f')
    (kapB_range i k f f' hJ hm), size_bHist hk]

/-! ### The laws of the pattern counts under `ν` -/

/-- The number of fixed tail columns of the pattern `(e_z, e'_z)` in block `z` of `A`. -/
def jA (f f' : Bool) (z : Col (k - 1)) : ℕ :=
  if eBit f z = eBit f' z ∧ eBit f z = false then 2 else 1

theorem jA_def (f f' : Bool) (z : Col (k - 1)) :
    jA f f' z = if eBit f z = eBit f' z ∧ eBit f z = false then 2 else 1 :=
  rfl

/-- The number of fixed tail columns of the pattern `(e_z, e'_z)` in block `z` of `B`. -/
def jB (i f f' : Bool) (z : Col (k - 1)) : ℕ :=
  if eBit f z = eBit f' z ∧ eBit f z = i then 2 else 1

theorem jB_def (i f f' : Bool) (z : Col (k - 1)) :
    jB i f f' z = if eBit f z = eBit f' z ∧ eBit f z = i then 2 else 1 :=
  rfl

/-- The law of the pattern count of block `z` of `A` under `ν` given `f, f'`. -/
noncomputable def qNA (k m : ℕ) (f f' : Bool) (z : Col (k - 1)) (j : ℕ) : ℝ :=
  if z = allOnes (k - 1) then (if j = 0 then 1 else 0) else hypAlpha (2 * m - 1) (jA f f' z) j

theorem qNA_def (k m : ℕ) (f f' : Bool) (z : Col (k - 1)) (j : ℕ) :
    qNA k m f f' z j = if z = allOnes (k - 1) then (if j = 0 then 1 else 0)
      else hypAlpha (2 * m - 1) (jA f f' z) j :=
  rfl

/-- The law of the pattern count of block `z` of `B` under `ν^i` given `f, f'`. -/
noncomputable def qNB (i : Bool) (m : ℕ) (f f' : Bool) (z : Col (k - 1)) (j : ℕ) : ℝ :=
  hypAlpha (m - 1) (jB i f f' z) j

theorem qNB_def (i : Bool) (m : ℕ) (f f' : Bool) (z : Col (k - 1)) (j : ℕ) :
    qNB i m f f' z j = hypAlpha (m - 1) (jB i f f' z) j :=
  rfl

/-- `hypW r j = C(r, j)² / C(2r, r)` for `j ≤ r`. -/
theorem hypW_eq {r j : ℕ} (hj : j ≤ r) :
    hypW r j = ((r.choose j : ℝ) ^ 2) / ((2 * r).choose r : ℝ) := by
  rw [hypW, Nat.choose_symm hj, sq]

theorem hypAlpha_of_lt {M j c : ℕ} (h : c < j) : hypAlpha M j c = 0 := by
  simp [hypAlpha, show ¬ j ≤ c by omega]

theorem hypAlpha_of_gt {M j c : ℕ} (h : M + j < c) : hypAlpha M j c = 0 := by
  rw [hypAlpha, ite_eq_left (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- The fiber sums of `J ↦ J + j` (`J ≤ M`) are `hypAlpha M j`. -/
theorem fiber_shift (M j c : ℕ) :
    ∑ J ∈ univ.filter (fun J : Fin (M + 1) => (J : ℕ) + j = c), hypW M J = hypAlpha M j c := by
  by_cases h1 : j ≤ c
  · by_cases h2 : c - j ≤ M
    · rw [Finset.sum_eq_single ⟨c - j, by omega⟩]
      · rw [hypW_eq h2, hypAlpha, ite_eq_left h1]
      · intro J hJ hne
        simp only [mem_filter, mem_univ, true_and] at hJ
        exact absurd (Fin.ext (by simp only; omega)) hne
      · intro h; simp at h; omega
    · rw [hypAlpha_of_gt (by omega)]
      refine Finset.sum_eq_zero fun J hJ => ?_
      simp only [mem_filter, mem_univ, true_and] at hJ
      have := J.isLt; omega
  · rw [hypAlpha_of_lt (by omega)]
    refine Finset.sum_eq_zero fun J hJ => ?_
    simp only [mem_filter, mem_univ, true_and] at hJ
    omega

/-- The fiber sums of `J ↦ M + 1 − J` (`J ≤ M`) are `hypAlpha M 1`. -/
theorem fiber_refl (M c : ℕ) :
    ∑ J ∈ univ.filter (fun J : Fin (M + 1) => M + 1 - (J : ℕ) = c), hypW M J =
      hypAlpha M 1 c := by
  by_cases h1 : 1 ≤ c
  · by_cases h2 : c ≤ M + 1
    · rw [Finset.sum_eq_single ⟨M + 1 - c, by omega⟩]
      · show hypW M (M + 1 - c) = hypAlpha M 1 c
        rw [hypW, hypAlpha, ite_eq_left h1, show M - (M + 1 - c) = c - 1 by omega,
          show M + 1 - c = M - (c - 1) by omega, Nat.choose_symm (show c - 1 ≤ M by omega), sq]
      · intro J hJ hne
        simp only [mem_filter, mem_univ, true_and] at hJ
        exact absurd (Fin.ext (by simp only; omega)) hne
      · intro h; simp at h; omega
    · rw [hypAlpha_of_gt (by omega)]
      refine Finset.sum_eq_zero fun J hJ => ?_
      simp only [mem_filter, mem_univ, true_and] at hJ
      omega
  · rw [hypAlpha_of_lt (by omega)]
    refine Finset.sum_eq_zero fun J hJ => ?_
    simp only [mem_filter, mem_univ, true_and] at hJ
    have := J.isLt; omega

/-- **Reindexing a product mixture** along per-coordinate maps `κ i`: the weights of the image
are the per-coordinate fiber sums. -/
theorem sum_reindex {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ℕ} (κ : ι → Fin a → Fin b)
    (w : ι → Fin a → ℝ) (F : (ι → Fin b) → ℝ) :
    ∑ J : ι → Fin a, (∏ i, w i (J i)) * F (fun i => κ i (J i)) =
      ∑ c : ι → Fin b, (∏ i, ∑ j ∈ univ.filter (fun j => κ i j = c i), w i j) * F c := by
  simp_rw [Finset.prod_univ_sum, Finset.sum_mul]
  have hpi : ∀ c : ι → Fin b,
      Fintype.piFinset (fun i => univ.filter (fun j => κ i j = c i)) =
        univ.filter (fun J : ι → Fin a => (fun i => κ i (J i)) = c) := by
    intro c
    ext J
    simp [Fintype.mem_piFinset, funext_iff]
  simp_rw [hpi, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The map `J z ↦ kapA` as a map into `Fin (2m + 2)`. -/
def kapAF (k m : ℕ) (hm : 1 ≤ m) (f f' : Bool) (z : Col (k - 1)) (J : Fin (2 * m)) :
    Fin (2 * m + 2) :=
  ⟨kapA k m f f' (fun _ => (J : ℕ)) z, by
    have := J.isLt; unfold kapA; dsimp only; split_ifs <;> omega⟩

/-- The fiber sums of `kapA` are the laws `qNA`. -/
theorem fiber_kapA (k m : ℕ) (hm : 1 ≤ m) (f f' : Bool) (z : Col (k - 1)) (c : Fin (2 * m + 2)) :
    ∑ j ∈ univ.filter (fun j => kapAF k m hm f f' z j = c), wA k m z j = qNA k m f f' z c := by
  obtain ⟨M, hM⟩ : ∃ M, 2 * m = M + 1 := ⟨2 * m - 1, by omega⟩
  have hMe : 2 * m - 1 = M := by omega
  have hfilt : ∀ P : ℕ → Prop, [DecidablePred P] →
      ∑ j ∈ univ.filter (fun j : Fin (2 * m) => P j), wA k m z j =
        ∑ j ∈ univ.filter (fun j : Fin (M + 1) => P j), wA k m z j := by
    intro P _
    rw [hM]
  simp only [kapAF, Fin.ext_iff]
  rw [hfilt (fun j => kapA k m f f' (fun _ => j) z = (c : ℕ))]
  unfold qNA wA kapA
  by_cases hz : z = allOnes (k - 1)
  · simp only [hz, ↓reduceIte]
    by_cases hc : (c : ℕ) = 0
    · simp only [hc, ↓reduceIte, Finset.filter_true_of_mem (fun _ _ => trivial)]
      rw [Finset.sum_eq_single (0 : Fin (M + 1))]
      · simp
      · intro b _ hb
        rw [ite_eq_right]
        intro h; exact hb (Fin.ext h)
      · simp
    · simp only [hc, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hj
      exact absurd hj.symm hc
  · simp only [hz, ↓reduceIte, hMe]
    unfold jA
    by_cases he : eBit f z = eBit f' z
    · by_cases h0 : eBit f z = true
      · rw [← he]
        simp only [h0, ↓reduceIte, and_false, Bool.true_eq_false]
        exact fiber_shift M 1 c
      · rw [← he]
        simp only [Bool.not_eq_true] at h0
        simp only [h0, ↓reduceIte, and_self, Bool.false_eq_true]
        exact fiber_shift M 2 c
    · simp only [he, ↓reduceIte, false_and]
      have hf : univ.filter (fun j : Fin (M + 1) => 2 * m - (j : ℕ) = c) =
          univ.filter (fun j : Fin (M + 1) => M + 1 - (j : ℕ) = c) := by
        ext j; simp [hM]
      rw [hf]
      exact fiber_refl M c

/-- The map `J' z ↦ kapB` as a map into `Fin (m + 2)`. -/
def kapBF (i : Bool) (k m : ℕ) (f f' : Bool) (z : Col (k - 1)) (J : Fin m) :
    Fin (m + 2) :=
  ⟨kapB i k m f f' (fun _ => (J : ℕ)) z, by
    have := J.isLt; unfold kapB; dsimp only; split_ifs <;> omega⟩

/-- The fiber sums of `kapB` are the laws `qNB`. -/
theorem fiber_kapB (i : Bool) (k m : ℕ) (hm : 1 ≤ m) (f f' : Bool) (z : Col (k - 1))
    (c : Fin (m + 2)) :
    ∑ j ∈ univ.filter (fun j => kapBF i k m f f' z j = c), hypW (m - 1) j =
      qNB i m f f' z c := by
  obtain ⟨M, hM⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  subst hM
  simp only [kapBF, Fin.ext_iff, Nat.add_sub_cancel]
  unfold qNB kapB jB
  simp only [Nat.add_sub_cancel]
  by_cases he : eBit f z = eBit f' z
  · by_cases h0 : eBit f z = i
    · rw [← he]
      simp only [h0, ↓reduceIte, and_self]
      exact fiber_shift M 2 c
    · rw [← he]
      simp only [h0, ↓reduceIte, and_false]
      exact fiber_shift M 1 c
  · simp only [he, ↓reduceIte, false_and]
    exact fiber_refl M c

/-- **The pattern-count form of Algorithm 3's `A`**: given `f, f'`, a mixture of the uniform
arrangements `GA f f' c` with independent block laws `qNA` (`hypAlpha (2m − 1) (jA f f' z)` for
`z ≠ 1^{k−1}`, the point mass at `0` for `1^{k−1}`). -/
theorem nuA_eq (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool)
    (X : Fin (k + 1) → Fin (gammaLen k (2 * m)) → Bool) :
    nuA k m f f' X = ∑ c : Col (k - 1) → Fin (2 * m + 2),
      (∏ z, qNA k m f f' z (c z)) * arrW (GA k m f f' fun z => (c z : ℕ)) X := by
  have h1 : ∀ J : Col (k - 1) → Fin (2 * m), arrW (nuCountA k m f f' fun z => (J z : ℕ)) X =
      arrW (GA k m f f' fun z => ((kapAF k m hm f f' z (J z) : Fin (2 * m + 2)) : ℕ)) X := by
    intro J
    rw [nuCountA_eq_GA hk hm f f' (fun z => by have := (J z).isLt; omega)]
    rfl
  rw [nuA]
  simp only [h1]
  rw [sum_reindex (κ := kapAF k m hm f f') (w := fun z j => wA k m z j)
    (F := fun c => arrW (GA k m f f' fun z => (c z : ℕ)) X)]
  simp only [fiber_kapA]

/-- **The pattern-count form of Algorithm 3's `B`**: given `f, f'`, a mixture of the uniform
arrangements `GB f f' c` with independent block laws `qNB = hypAlpha (m − 1) (jB i f f' z)`. -/
theorem nuB_eq (hk : 1 ≤ k) (i : Bool) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool)
    (Y : Fin (k + 1) → Fin (bLen k m) → Bool) :
    nuB i k m f f' Y = ∑ c : Col (k - 1) → Fin (m + 2),
      (∏ z, qNB i m f f' z (c z)) * arrW (GB k m f f' fun z => (c z : ℕ)) Y := by
  have h1 : ∀ J : Col (k - 1) → Fin m, arrW (nuCountB i k m f f' fun z => (J z : ℕ)) Y =
      arrW (GB k m f f' fun z => ((kapBF i k m f f' z (J z) : Fin (m + 2)) : ℕ)) Y := by
    intro J
    rw [nuCountB_eq_GB hk i hm f f' (fun z => by have := (J z).isLt; omega)]
    rfl
  rw [nuB]
  simp only [h1]
  rw [sum_reindex (κ := kapBF i k m f f') (w := fun _ j => hypW (m - 1) j)
    (F := fun c => arrW (GB k m f f' fun z => (c z : ℕ)) Y)]
  simp only [fiber_kapB i k m hm]

/-! ### Proposition 4.5 -/

/-- [She13]'s `P_1, …, P_8` (indices `0, …, 7`) read off Algorithm 4 from `J, J'`. -/
def Pof (i : Bool) (k m : ℕ) (J J' : Col (k - 1) → ℕ) : Fin 8 → Col (k - 1) → ℕ :=
  ![fun z => if z = allOnes (k - 1) then 0 else 2 * m - 1 - J z,
    fun z => if z = allOnes (k - 1) then 0 else 2 * m - 1 - J z,
    fun z => if z = allOnes (k - 1) then 2 * m - 1 else J z,
    fun z => if z = allOnes (k - 1) then 0 else J z + 1,
    fun z => m - 1 - J' z,
    fun z => m - 1 - J' z,
    fun z => J' z + (if i = true then 1 else 0),
    fun z => J' z + (if i = true then 0 else 1)]

theorem Pof_def (i : Bool) (k m : ℕ) (J J' : Col (k - 1) → ℕ) :
    Pof i k m J J' =
      ![fun z => if z = allOnes (k - 1) then 0 else 2 * m - 1 - J z,
        fun z => if z = allOnes (k - 1) then 0 else 2 * m - 1 - J z,
        fun z => if z = allOnes (k - 1) then 2 * m - 1 else J z,
        fun z => if z = allOnes (k - 1) then 0 else J z + 1,
        fun z => m - 1 - J' z,
        fun z => m - 1 - J' z,
        fun z => J' z + (if i = true then 1 else 0),
        fun z => J' z + (if i = true then 0 else 1)] :=
  rfl

/-- `P_1, P_2, P_4` contain no all-ones column. -/
theorem Pof_allOnes (i : Bool) (k m : ℕ) (J J' : Col (k - 1) → ℕ) :
    Pof i k m J J' 0 (allOnes (k - 1)) = 0 ∧ Pof i k m J J' 1 (allOnes (k - 1)) = 0 ∧
      Pof i k m J J' 3 (allOnes (k - 1)) = 0 := by
  simp [Pof]

/-- `T_{k−1}` at `z` (`M_1 = T_{k−1}` iff `f = 1`) is `[e_z = 1]`: `M_1 = {z | e_z = 1}`. -/
theorem tfHist_eq_eBit (j : ℕ) (f : Bool) (z : Col j) :
    tfHist j f z = if eBit f z = true then 1 else 0 := by
  have hs := Finset.card_filter_add_card_filter_not (s := univ) (fun p => z p = true)
  simp only [card_univ, Fintype.card_fin] at hs
  have h0 : (univ.filter fun p => z p = false) = univ.filter fun p => ¬ z p = true := by
    ext; simp
  unfold tfHist eBit
  rw [h0]
  set s := (univ.filter fun p => z p = true).card
  set s0 := (univ.filter fun p => ¬ z p = true).card
  cases f <;> by_cases h1 : s % 2 = j % 2 <;> by_cases h2 : s0 % 2 = 1 <;> simp_all <;> omega

theorem barH_tfHist_eq_eBit {j : ℕ} (hj : 1 ≤ j) (f : Bool) (z : Col j) :
    barH (tfHist j f) z = if eBit f z = true then 0 else 1 := by
  rw [barH_tfHist hj, tfHist_eq_eBit]
  cases f <;> simp [eBit] <;> split_ifs <;> omega

/-- **[She13] Proposition 4.5, `A`**: Algorithm 3's histogram of `A` is `nuHistA` of `P(J, J')`
with `M_1 = M_f`, `M_2 = M_{f'}`. -/
theorem nuCountA_eq_nuHistA (hk : 2 ≤ k) (i : Bool) {m : ℕ} (f f' : Bool)
    {J : Col (k - 1) → ℕ} (hJ : ∀ z, J z ≤ 2 * m - 1) (J' : Col (k - 1) → ℕ) :
    nuCountA k m f f' J = nuHistA k (Pof i k m J J') f f' := by
  have hk1 : 1 ≤ k := by omega
  refine funext_col3 hk1 fun z x y => ?_
  simp only [nuCountA, nuHistA, topC_colOf, rowA_colOf, rowB_colOf hk1]
  have hJz := hJ z
  by_cases hz : z = allOnes (k - 1)
  · subst hz
    cases x <;> cases y <;> cases f <;> cases f' <;>
      simp [nuValA, Pof, tfHist_eq_eBit, barH_tfHist_eq_eBit (show 1 ≤ k - 1 by omega),
        eBit_allOnes] <;> omega
  · cases x <;> cases y <;> cases h1 : eBit f z <;> cases h2 : eBit f' z <;>
      simp [nuValA, Pof, tfHist_eq_eBit, barH_tfHist_eq_eBit (show 1 ≤ k - 1 by omega),
        hz, h1, h2] <;> omega

/-- **[She13] Proposition 4.5, `B`**. -/
theorem nuCountB_eq_nuHistB (hk : 2 ≤ k) (i : Bool) {m : ℕ} (f f' : Bool)
    (J : Col (k - 1) → ℕ) {J' : Col (k - 1) → ℕ} (hJ : ∀ z, J' z ≤ m - 1) :
    nuCountB i k m f f' J' = nuHistB i k (Pof i k m J J') f f' := by
  have hk1 : 1 ≤ k := by omega
  refine funext_col3 hk1 fun z x y => ?_
  simp only [nuCountB, nuHistB, topC_colOf, rowA_colOf, rowB_colOf hk1]
  have hJz := hJ z
  cases i <;> cases x <;> cases y <;> cases h1 : eBit f z <;> cases h2 : eBit f' z <;>
    simp [nuValB, Pof, tfHist_eq_eBit, barH_tfHist_eq_eBit (show 1 ≤ k - 1 by omega), h1, h2] <;>
    omega

theorem sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (g : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ c, ∑ d, ∑ a, ∑ b, g a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ a, ∑ c, ∑ b, ∑ d, g a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, g a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, g a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, g a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- The Algorithm 3 weight of `(J, J')`. -/
noncomputable def wJ (k m : ℕ) (J : Col (k - 1) → Fin (2 * m)) (J' : Col (k - 1) → Fin m) : ℝ :=
  (∏ z, wA k m z (J z)) * ∏ z, hypW (m - 1) (J' z)

theorem wJ_def (k m : ℕ) (J : Col (k - 1) → Fin (2 * m)) (J' : Col (k - 1) → Fin m) :
    wJ k m J J' = (∏ z, wA k m z (J z)) * ∏ z, hypW (m - 1) (J' z) :=
  rfl

theorem wJ_nonneg (k m : ℕ) (J : Col (k - 1) → Fin (2 * m)) (J' : Col (k - 1) → Fin m) :
    0 ≤ wJ k m J J' :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => wA_nonneg _ _ _ _)
    (Finset.prod_nonneg fun _ _ => hypW_nonneg _ _)

/-- **[She13] Proposition 4.5** (Algorithm 4): `ν^i_{k,m} = Σ_{J,J'} w(J, J') ν^i_{k,P(J,J')}`. -/
theorem nu_eq_sum_nuP (hk : 2 ≤ k) (i : Bool) {m : ℕ} (x : LamSpace k m) :
    nu i k m x = ∑ J : Col (k - 1) → Fin (2 * m), ∑ J' : Col (k - 1) → Fin m,
      wJ k m J J' * nuP i k m (Pof i k m (fun z => J z) (fun z => J' z)) x := by
  unfold nu nuP wJ
  have hA : ∀ (f f' : Bool) (J : Col (k - 1) → Fin (2 * m)) (J' : Col (k - 1) → Fin m),
      nuHistA k (Pof i k m (fun z => J z) (fun z => J' z)) f f' =
        nuCountA k m f f' (fun z => (J z : ℕ)) := fun f f' J J' =>
    (nuCountA_eq_nuHistA hk i f f' (fun z => by have := (J z).isLt; omega) _).symm
  have hB : ∀ (f f' : Bool) (J : Col (k - 1) → Fin (2 * m)) (J' : Col (k - 1) → Fin m),
      nuHistB i k (Pof i k m (fun z => J z) (fun z => J' z)) f f' =
        nuCountB i k m f f' (fun z => (J' z : ℕ)) := fun f f' J J' =>
    (nuCountB_eq_nuHistB hk i f f' _ (fun z => by have := (J' z).isLt; omega)).symm
  simp only [hA, hB, Finset.mul_sum]
  rw [sum_comm4]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ =>
    Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => ?_
  simp only [wA]
  ring

/-! ### Total masses -/

theorem sum_fin_hypW (r n : ℕ) (hn : n = r + 1) : ∑ j : Fin n, hypW r j = 1 := by
  subst hn
  rw [Fin.sum_univ_eq_sum_range (fun j => hypW r j)]
  have hc : (0 : ℝ) < ((2 * r).choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hv : ∑ j ∈ range (r + 1), ((r.choose j : ℝ) * (r.choose (r - j) : ℝ)) =
      ((2 * r).choose r : ℝ) := by
    have := An.vandermonde r r r
    rw [show r + r = 2 * r by ring] at this
    exact_mod_cast this
  simp only [hypW, ← Finset.sum_div, hv, div_self hc.ne']

theorem sum_fin_wA (k m : ℕ) (hm : 1 ≤ m) (z : Col (k - 1)) :
    ∑ j : Fin (2 * m), wA k m z j = 1 := by
  unfold wA
  split_ifs
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj
      rw [ite_eq_right]
      intro h; exact hj (Fin.ext h)
    · simp
  · exact sum_fin_hypW (2 * m - 1) _ (by omega)

/-- The Algorithm 3 weights add up to `1`. -/
theorem sum_wJ (k m : ℕ) (hm : 1 ≤ m) :
    ∑ J : Col (k - 1) → Fin (2 * m), ∑ J' : Col (k - 1) → Fin m, wJ k m J J' = 1 := by
  simp only [wJ, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun z (j : Fin (2 * m)) => wA k m z j),
    ← Fintype.prod_sum (fun _ (j : Fin m) => hypW (m - 1) j)]
  rw [Finset.prod_eq_one fun z _ => sum_fin_wA k m hm z,
    Finset.prod_eq_one fun z _ => sum_fin_hypW (m - 1) m (by omega), one_mul]

theorem sum_nuA (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) :
    ∑ X : Fin (k + 1) → Fin (gammaLen k (2 * m)) → Bool, nuA k m f f' X = 1 := by
  unfold nuA
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_arrW]
  have hs : ∀ J : Col (k - 1) → Fin (2 * m),
      size (nuCountA k m f f' fun z => (J z : ℕ)) = gammaLen k (2 * m) := fun J =>
    size_nuCountA hk hm f f' (fun z => by have := (J z).isLt; omega)
  simp only [hs, ↓reduceIte, mul_one]
  rw [← Fintype.prod_sum (fun z (j : Fin (2 * m)) => wA k m z j)]
  exact Finset.prod_eq_one fun z _ => sum_fin_wA k m hm z

theorem sum_nuB (hk : 1 ≤ k) (i : Bool) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) :
    ∑ Y : Fin (k + 1) → Fin (bLen k m) → Bool, nuB i k m f f' Y = 1 := by
  unfold nuB
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_arrW]
  have hs : ∀ J : Col (k - 1) → Fin m,
      size (nuCountB i k m f f' fun z => (J z : ℕ)) = bLen k m := fun J =>
    size_nuCountB hk i hm f f' (fun z => by have := (J z).isLt; omega)
  simp only [hs, ↓reduceIte, mul_one]
  rw [← Fintype.prod_sum (fun _ (j : Fin m) => hypW (m - 1) j)]
  exact Finset.prod_eq_one fun z _ => sum_fin_hypW (m - 1) m (by omega)

/-- **`ν^i_{k,m}` is a probability distribution** (`k, m ≥ 1`). -/
theorem sum_nu (hk : 1 ≤ k) (i : Bool) {m : ℕ} (hm : 1 ≤ m) :
    ∑ x : LamSpace k m, nu i k m x = 1 := by
  simp only [nu_eq]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun f _ => Finset.sum_comm).trans ?_
  have h4 : ∀ f f' : Bool,
      ∑ x : LamSpace k m, nuA k m f f' x.1 * nuB i k m f f' x.2 / 4 = 1 / 4 := by
    intro f f'
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_nuA hk hm, sum_nuB hk i hm]
    norm_num
  simp only [h4, Fintype.sum_bool]
  norm_num

end St

end CommunicationComplexity.NOF.DisjRand
