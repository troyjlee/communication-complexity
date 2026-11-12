import CommunicationComplexity.NOF.DisjRand.Interfaces
import CommunicationComplexity.NOF.Cylinder

/-!
# Column histograms, uniform arrangements and lists of matrices

Stage 5 of `NOF_DISJ_RAND_PLAN.md` (plan §1.3 "column histograms", "lists of matrices as one
matrix"; §2.2.1). Source: [She13] A. Sherstov, *Communication lower bounds using directional
derivatives*, STOC 2013 (ECCC TR13-005), §4.1, pp. 33–34.

Every distribution of [She13] §4 is a uniform column permutation (`↻`) of a matrix whose column
multiset is fixed or depends on a few random bits. A column multiset of a `k`-row Boolean matrix
is a *histogram* `h : Col k → ℕ` (`h v` copies of the column `v`). Histograms add pointwise
(concatenation of matrices), and `h ≤ h'` pointwise is [She13]'s domination `⊑` for matrices with
the same rows. A uniform column permutation of a matrix with histogram `h` is the *uniform
arrangement* of `h`: the uniform distribution on the matrices `y` with `hist y = h`.

## Histograms of [She13] p. 33

* `tfHist k true` is `T_k` (the columns of the parity of `1^k`), `tfHist k false` is `F_k`;
  `hcube k` is `H_k` (every column once), `hcube' k` is `H'_k` (every column except `1^k`), and
  `H_{k,m} = m • hcube k`, `H'_{k,m} = m • hcube' k`.
* `gammaHist k t b = tfHist k b + t • hcube' k` (`gammaHist_eq`): the histogram of `π_{k,t} = γ`.
* `bHist k m b = tfHist k b + m • hcube k`: the histogram of `[M H_{k,m}]`, the `B` half of
  `μ_{k,m}`, of size `bLen k m = 2^{k−1} + m 2^k`.
* `colBar` complements the first row (row `0`) of a column, and `barH h = h ∘ colBar` is the
  histogram of the first-row complement `Ā`. (4.6)–(4.10): `barH_barH`, `barH_add`,
  `barH_smul_hcube` (`H̄_{k,m} = H_{k,m}`), `barH_tfHist` (`T̄_k = F_k`, `F̄_k = T_k`, for `k ≥ 1`).
  `matBar` is the bar on matrices and `hist_matBar : hist (matBar y) = barH (hist y)`; `concat`
  is horizontal concatenation and `hist_concat : hist (concat y₁ y₂) = hist y₁ + hist y₂`.
* `size h = Σ_v h v`, with `size_tfHist` (`2^{k−1}`), `size_hcube'` (`2^k − 1`), `size_gammaHist`
  (`gammaLen k t`) and `size_bHist` (`bLen k m`), for `k ≥ 1`.

## Uniform arrangements

* `arrSet w h`: the `k × w` matrices with histogram `h`; `arrSet_nonempty` when `size h = w`
  (`card_arrSet_pos`), and `arrSet_eq_empty` otherwise (`sum_hist`: a `k × w` matrix has `w`
  columns).
* `arrW h y`: the weight of `y` under the uniform arrangement of `h`, `1 / |arrSet w h|` on
  `arrSet w h` and `0` elsewhere. The division is only evaluated on `arrSet w h`, which then
  contains `y`, so its size is positive. `sum_arrW`: the total weight is `1` if `size h = w` and
  `0` otherwise.
* `gamma_eq_arrW`: `γ = (arrW (gammaHist k t true) + arrW (gammaHist k t false)) / 2`.

## Lists of matrices as one input (plan §1.3)

A list of `k`-row matrices indexed by a finite type `E`, entry `e` of width `w e`, is one
player-major input `x : LInp k w = Fin k → LCol w → Bool` over the sigma-type column index
`LCol w = Σ e, Fin (w e)`. Row `p` of the input is row `p` of every entry, so the library's
`IsCylIntersection` on `LInp k w` is exactly a `k`-dimensional cylinder intersection on the list
([She13] §2.7). `entry x e` is the `e`-th matrix.

* `listArrW h x = ∏_e arrW (h e) (entry x e)`: independent uniform arrangements of the histograms
  `h e`, i.e. [She13]'s `σ` applied to a list whose entries have the histograms `h e`.
  `sum_entry_prod` factorizes a sum of entry-wise products over the entries, and `sum_listArrW`
  shows the total weight is `1` when every `h e` has size `w e`.
* `isCylIntersection_preimage_rowwise`: precomposing a cylinder intersection with a row-wise map
  (row `p` of the image depends only on row `p`) gives a cylinder intersection; this is the
  deterministic core of [She13] Proposition 4.14 (plan §1.3 "one simulation lemma").
* `isCylIntersection_one`: for one player a cylinder intersection is `∅` or everything.

Helpers live in `CommunicationComplexity.NOF.DisjRand.P1`.
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace P1

variable {k : ℕ}

/-! ### Basic histograms -/

/-- The all-ones column `1^k`. -/
def allOnes (k : ℕ) : Col k := fun _ => true

theorem allOnes_def (k : ℕ) : allOnes k = fun _ => true :=
  rfl

/-- `tfHist k true` is the column set of `T_k` (the columns `v` with `|v| ≡ k (mod 2)`, which
include `1^k`), and `tfHist k false` that of `F_k` (the other parity class) [She13, p. 33]. -/
def tfHist (k : ℕ) (b : Bool) (v : Col k) : ℕ :=
  if decide ((univ.filter fun p => v p = true).card % 2 = k % 2) = b then 1 else 0

theorem tfHist_def (k : ℕ) (b : Bool) (v : Col k) :
    tfHist k b v =
      if decide ((univ.filter fun p => v p = true).card % 2 = k % 2) = b then 1 else 0 :=
  rfl

/-- `H_k`: every column of `{0,1}^k` once. -/
def hcube (k : ℕ) : Col k → ℕ := fun _ => 1

theorem hcube_def (k : ℕ) : hcube k = fun _ => 1 :=
  rfl

/-- `H'_k`: every column except `1^k` once. -/
def hcube' (k : ℕ) : Col k → ℕ := fun v => if v = allOnes k then 0 else 1

theorem hcube'_def (k : ℕ) : hcube' k = fun v => if v = allOnes k then 0 else 1 :=
  rfl

/-- The histogram of `γ = π_{k,t}` given its bit: `M + H'_{k,t}` with `M = T_k` or `F_k`. -/
theorem gammaHist_eq (k t : ℕ) (b : Bool) : gammaHist k t b = tfHist k b + t • hcube' k := by
  funext v
  simp only [gammaHist, tfHist, hcube', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold allOnes
  split_ifs <;> simp

/-- The length `2^{k−1} + m 2^k` of `[M H_{k,m}]`. -/
def bLen (k m : ℕ) : ℕ := 2 ^ (k - 1) + m * 2 ^ k

theorem bLen_def (k m : ℕ) : bLen k m = 2 ^ (k - 1) + m * 2 ^ k :=
  rfl

/-- The histogram of `[M H_{k,m}]` (the `B` half of `μ_{k,m}`), with `M = T_k` for `b = true`
and `M = F_k` for `b = false`. -/
def bHist (k m : ℕ) (b : Bool) : Col k → ℕ := tfHist k b + m • hcube k

theorem bHist_def (k m : ℕ) (b : Bool) : bHist k m b = tfHist k b + m • hcube k :=
  rfl

theorem tfHist_le_one (b : Bool) (v : Col k) : tfHist k b v ≤ 1 := by
  unfold tfHist; split_ifs <;> simp

/-- Every column is in exactly one of `T_k`, `F_k`. -/
theorem tfHist_add_not (b : Bool) (v : Col k) : tfHist k b v + tfHist k (!b) v = 1 := by
  unfold tfHist
  cases b <;> cases h : decide ((univ.filter fun p => v p = true).card % 2 = k % 2) <;> simp

/-- `1^k ∈ T_k` and `1^k ∉ F_k`. -/
theorem tfHist_allOnes (b : Bool) : tfHist k b (allOnes k) = if b then 1 else 0 := by
  cases b <;> simp [tfHist, allOnes]

/-! ### The first-row complement -/

/-- Complement the first row (row `0`) of a column. -/
def colBar (v : Col k) : Col k := fun p => if p.val = 0 then !v p else v p

theorem colBar_def (v : Col k) : colBar v = fun p => if p.val = 0 then !v p else v p :=
  rfl

@[simp] theorem colBar_colBar (v : Col k) : colBar (colBar v) = v := by
  funext p; unfold colBar; split_ifs <;> simp

/-- The histogram of the first-row complement `Ā` of a matrix with histogram `h`. -/
def barH (h : Col k → ℕ) : Col k → ℕ := fun v => h (colBar v)

theorem barH_def (h : Col k → ℕ) : barH h = fun v => h (colBar v) :=
  rfl

/-- (4.6): `Ā̄ = A`. -/
@[simp] theorem barH_barH (h : Col k → ℕ) : barH (barH h) = h := by
  funext v; simp [barH]

/-- (4.7): the bar commutes with concatenation. -/
theorem barH_add (h₁ h₂ : Col k → ℕ) : barH (h₁ + h₂) = barH h₁ + barH h₂ :=
  rfl

theorem barH_smul (t : ℕ) (h : Col k → ℕ) : barH (t • h) = t • barH h :=
  rfl

/-- (4.8): `H̄_{k,m} =↻ H_{k,m}`. -/
theorem barH_smul_hcube (m : ℕ) : barH (m • hcube k) = m • hcube k :=
  rfl

/-- The number of ones of `colBar v` and of `v` have different parities (`k ≥ 1`). -/
theorem card_colBar_add (hk : 1 ≤ k) (v : Col k) :
    ((univ.filter fun p => colBar v p = true).card +
      (univ.filter fun p => v p = true).card) % 2 = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : ∀ u : Col (j + 1), (univ.filter fun p => u p = true).card =
      (if u 0 = true then 1 else 0) + ∑ p : Fin j, if u p.succ = true then 1 else 0 := by
    intro u
    rw [Finset.card_filter, Fin.sum_univ_succ]
  rw [h1, h1]
  have hs : ∀ p : Fin j, colBar v p.succ = v p.succ := by
    intro p; simp [colBar]
  have h0 : colBar v 0 = !v 0 := by simp [colBar]
  simp only [hs, h0]
  cases v 0 <;> simp <;> omega

/-- (4.9)–(4.10): `T̄_k =↻ F_k` and `F̄_k =↻ T_k` (`k ≥ 1`). -/
theorem barH_tfHist (hk : 1 ≤ k) (b : Bool) : barH (tfHist k b) = tfHist k (!b) := by
  funext v
  have h := card_colBar_add hk v
  simp only [barH, tfHist]
  cases b <;> by_cases h1 : (univ.filter fun p => v p = true).card % 2 = k % 2 <;>
    by_cases h2 : (univ.filter fun p => colBar v p = true).card % 2 = k % 2 <;>
    simp [h1, h2] <;> omega

/-! ### Sizes -/

/-- The number of columns of a histogram. -/
def size (h : Col k → ℕ) : ℕ := ∑ v, h v

theorem size_def (h : Col k → ℕ) : size h = ∑ v, h v :=
  rfl

theorem size_add (h₁ h₂ : Col k → ℕ) : size (h₁ + h₂) = size h₁ + size h₂ := by
  simp [size, Finset.sum_add_distrib]

theorem size_smul (t : ℕ) (h : Col k → ℕ) : size (t • h) = t * size h := by
  simp [size, Finset.mul_sum]

theorem size_barH (h : Col k → ℕ) : size (barH h) = size h := by
  unfold size barH
  exact Fintype.sum_equiv ⟨colBar, colBar, colBar_colBar, colBar_colBar⟩ _ _ fun _ => rfl

theorem size_hcube : size (hcube k) = 2 ^ k := by
  simp [size, hcube]

theorem size_hcube' : size (hcube' k) = 2 ^ k - 1 := by
  have h : size (hcube' k) + 1 = 2 ^ k := by
    rw [← size_hcube (k := k), size, size, ← Finset.add_sum_erase _ _ (mem_univ (allOnes k)),
      ← Finset.add_sum_erase _ _ (mem_univ (allOnes k))]
    have : ∑ v ∈ univ.erase (allOnes k), hcube' k v = ∑ v ∈ univ.erase (allOnes k), hcube k v :=
      Finset.sum_congr rfl fun v hv => by
        simp [hcube', hcube, (Finset.mem_erase.mp hv).1]
    rw [this]; simp [hcube', hcube]; omega
  omega

/-- `T_k` and `F_k` have `2^{k−1}` columns each (`k ≥ 1`). -/
theorem size_tfHist (hk : 1 ≤ k) (b : Bool) : size (tfHist k b) = 2 ^ (k - 1) := by
  have hsw : ∀ b, size (tfHist k b) = size (tfHist k (!b)) := fun b => by
    rw [← barH_tfHist hk, size_barH]
  have htot : size (tfHist k b) + size (tfHist k (!b)) = 2 ^ k := by
    rw [← size_add, ← size_hcube (k := k)]
    unfold size
    exact Finset.sum_congr rfl fun v _ => tfHist_add_not b v
  have : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [← hsw b] at htot
  omega

/-- `γ`'s histogram has `gammaLen k t` columns (`k ≥ 1`). -/
theorem size_gammaHist (hk : 1 ≤ k) (t : ℕ) (b : Bool) :
    size (gammaHist k t b) = gammaLen k t := by
  rw [gammaHist_eq, size_add, size_smul, size_tfHist hk, size_hcube', gammaLen]

/-- `[M H_{k,m}]` has `bLen k m` columns (`k ≥ 1`). -/
theorem size_bHist (hk : 1 ≤ k) (m : ℕ) (b : Bool) : size (bHist k m b) = bLen k m := by
  rw [bHist, size_add, size_smul, size_tfHist hk, size_hcube, bLen]

/-! ### Matrices: histograms, bar and concatenation -/

variable {w w₁ w₂ : ℕ}

/-- A `k × w` matrix has `w` columns: its histogram has size `w`. -/
theorem sum_hist (y : Fin k → Fin w → Bool) : size (hist y) = w := by
  unfold size hist
  rw [← Finset.card_eq_sum_card_fiberwise (fun u _ => mem_univ _), card_univ, Fintype.card_fin]

/-- The first-row complement of a matrix. -/
def matBar (y : Fin k → Fin w → Bool) : Fin k → Fin w → Bool :=
  fun p u => if p.val = 0 then !y p u else y p u

theorem matBar_def (y : Fin k → Fin w → Bool) :
    matBar y = fun p u => if p.val = 0 then !y p u else y p u :=
  rfl

theorem hist_matBar (y : Fin k → Fin w → Bool) : hist (matBar y) = barH (hist y) := by
  funext v
  simp only [hist, barH]
  congr 1
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; subst h; funext p; simp only [matBar, colBar]; split_ifs <;> simp
  · intro h; rw [← colBar_colBar v, ← h]; funext p; simp only [matBar, colBar]

/-- Horizontal concatenation `[y₁ y₂]`. -/
def concat (y₁ : Fin k → Fin w₁ → Bool) (y₂ : Fin k → Fin w₂ → Bool) :
    Fin k → Fin (w₁ + w₂) → Bool :=
  fun p => Fin.append (y₁ p) (y₂ p)

theorem concat_def (y₁ : Fin k → Fin w₁ → Bool) (y₂ : Fin k → Fin w₂ → Bool) :
    concat y₁ y₂ = fun p => Fin.append (y₁ p) (y₂ p) :=
  rfl

theorem hist_concat (y₁ : Fin k → Fin w₁ → Bool) (y₂ : Fin k → Fin w₂ → Bool) :
    hist (concat y₁ y₂) = hist y₁ + hist y₂ := by
  funext v
  simp only [hist, Pi.add_apply]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  simp [concat, Fin.append_left, Fin.append_right]

/-! ### Uniform arrangements -/

/-- The `k × w` matrices with histogram `h`: the support of the uniform arrangement of `h`. -/
def arrSet (w : ℕ) (h : Col k → ℕ) : Finset (Fin k → Fin w → Bool) :=
  univ.filter fun y => hist y = h

theorem arrSet_def (w : ℕ) (h : Col k → ℕ) : arrSet w h = univ.filter fun y => hist y = h :=
  rfl

theorem mem_arrSet {h : Col k → ℕ} {y : Fin k → Fin w → Bool} : y ∈ arrSet w h ↔ hist y = h := by
  simp [arrSet]

/-- A histogram of size `w` has an arrangement as a `k × w` matrix. -/
theorem arrSet_nonempty {h : Col k → ℕ} (hs : size h = w) : (arrSet w h).Nonempty := by
  have hc : Fintype.card (Σ v : Col k, Fin (h v)) = w := by
    rw [Fintype.card_sigma]; simpa [size] using hs
  let e : Fin w ≃ Σ v : Col k, Fin (h v) := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun p u => (e u).1 p, mem_arrSet.mpr ?_⟩
  funext v
  simp only [hist]
  have h1 : (univ.filter fun u : Fin w => (e u).1 = v).card =
      (univ.filter fun s : Σ v : Col k, Fin (h v) => s.1 = v).card :=
    Finset.card_bij (fun u _ => e u) (by simp) (fun _ _ _ _ h => e.injective h)
      (fun s hs => ⟨e.symm s, by simpa using hs, by simp⟩)
  have h2 : (univ.filter fun s : Σ v : Col k, Fin (h v) => s.1 = v).card = h v := by
    rw [← Fintype.card_fin (h v)]
    refine Finset.card_bij' (fun s hs => (Fin.cast (by rw [(mem_filter.mp hs).2]) s.2))
      (fun i _ => ⟨v, i⟩) (by simp) (by simp) ?_ (by simp)
    rintro ⟨v', i⟩ hs
    simp only [mem_filter, mem_univ, true_and] at hs
    subst hs
    rfl
  exact h1.trans h2

theorem card_arrSet_pos {h : Col k → ℕ} (hs : size h = w) : 0 < (arrSet w h).card :=
  (arrSet_nonempty hs).card_pos

/-- A histogram whose size is not `w` has no arrangement as a `k × w` matrix. -/
theorem arrSet_eq_empty {h : Col k → ℕ} (hs : size h ≠ w) : arrSet w h = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun y hy => hs ?_
  rw [← mem_arrSet.mp hy]
  exact sum_hist y

/-- The weight of `y` under the uniform arrangement of `h` (a uniform column permutation of a
matrix with histogram `h`): `1 / |arrSet w h|` on `arrSet w h`, else `0`. The division is
evaluated only when `y ∈ arrSet w h`, so the denominator is positive. -/
noncomputable def arrW (h : Col k → ℕ) (y : Fin k → Fin w → Bool) : ℝ :=
  if hist y = h then 1 / ((arrSet w h).card : ℝ) else 0

theorem arrW_def (h : Col k → ℕ) (y : Fin k → Fin w → Bool) :
    arrW h y = if hist y = h then 1 / ((arrSet w h).card : ℝ) else 0 :=
  rfl

theorem arrW_nonneg (h : Col k → ℕ) (y : Fin k → Fin w → Bool) : 0 ≤ arrW h y := by
  unfold arrW; split_ifs <;> positivity

theorem arrW_eq_zero {h : Col k → ℕ} {y : Fin k → Fin w → Bool} (hy : hist y ≠ h) :
    arrW h y = 0 := by
  simp [arrW, hy]

/-- The uniform arrangement of `h` has total weight `1` if `size h = w`, and `0` otherwise. -/
theorem sum_arrW (h : Col k → ℕ) :
    ∑ y : Fin k → Fin w → Bool, arrW h y = if size h = w then 1 else 0 := by
  unfold arrW
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change ((arrSet w h).card : ℝ) * _ = _
  split_ifs with hs
  · have := card_arrSet_pos hs
    field_simp
  · simp [arrSet_eq_empty hs]

theorem sum_arrW_le_one (h : Col k → ℕ) : ∑ y : Fin k → Fin w → Bool, arrW h y ≤ 1 := by
  rw [sum_arrW]; split_ifs <;> norm_num

theorem arrW_le_one (h : Col k → ℕ) (y : Fin k → Fin w → Bool) : arrW h y ≤ 1 :=
  (Finset.single_le_sum (fun y _ => arrW_nonneg h y) (mem_univ y)).trans (sum_arrW_le_one h)

/-- `gamma` normalizes each class by its own count: `γ` is the average of the uniform
arrangements of the two histograms. -/
theorem gamma_eq_arrW (k t : ℕ) (y : Fin k → Fin (gammaLen k t) → Bool) :
    gamma k t y = (arrW (gammaHist k t true) y + arrW (gammaHist k t false) y) / 2 := by
  have hb : ∀ b : Bool, (if hist y = gammaHist k t b then
      1 / (2 * ((univ.filter fun x' : Fin k → Fin (gammaLen k t) → Bool =>
        hist x' = gammaHist k t b).card : ℝ)) else 0) = arrW (gammaHist k t b) y / 2 := by
    intro b
    unfold arrW arrSet
    split_ifs with h
    · have : 0 < (univ.filter fun y' : Fin k → Fin (gammaLen k t) → Bool =>
          hist y' = gammaHist k t b).card := Finset.card_pos.mpr ⟨y, by simp [h]⟩
      field_simp
    · simp
  rw [gamma, Fintype.sum_bool, hb, hb, add_div]

/-- The two histograms of `γ` differ (at the all-ones column). -/
theorem gammaHist_true_ne_false (k t : ℕ) : gammaHist k t true ≠ gammaHist k t false := by
  intro h
  have := congrFun h (allOnes k)
  rw [gammaHist_eq, gammaHist_eq] at this
  simp [tfHist_allOnes] at this

/-- `disjSign` is `1` on the class `b = true` and `−1` on the class `b = false`. -/
theorem disjSign_of_hist {t : ℕ} {b : Bool} {y : Fin k → Fin (gammaLen k t) → Bool}
    (hy : hist y = gammaHist k t b) : disjSign y = if b then 1 else -1 := by
  have h1 : hist y (allOnes k) = if b then 1 else 0 := by
    rw [hy, gammaHist_eq]; simp [tfHist_allOnes, hcube']
  have hc : (∃ u, ∀ p, y p u = true) ↔ 0 < hist y (allOnes k) := by
    rw [hist, Finset.card_pos]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, by simp only [mem_filter, mem_univ, true_and]; exact funext hu⟩
    · rintro ⟨u, hu⟩
      simp only [mem_filter, mem_univ, true_and] at hu
      exact ⟨u, fun p => congrFun hu p⟩
  rw [h1] at hc
  unfold disjSign
  cases b
  · have : ¬ ∃ u, ∀ p, y p u = true := fun h => by simpa using hc.mp h
    simp only [this, ↓reduceIte, Bool.false_eq_true]
  · have : ∃ u, ∀ p, y p u = true := hc.mpr (by simp)
    simp only [this, ↓reduceIte]

/-! ### Lists of matrices as one input -/

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The column index of a list of matrices with widths `w : E → ℕ`: entry `e`'s columns are the
`⟨e, u⟩` with `u : Fin (w e)`. -/
abbrev LCol (w : E → ℕ) := Σ e, Fin (w e)

/-- A list of `k`-row matrices with widths `w`, as one player-major input: player `p` holds row
`p` of every entry. -/
abbrev LInp (k : ℕ) (w : E → ℕ) := Fin k → LCol w → Bool

/-- The `e`-th matrix of a list. -/
def entry {w : E → ℕ} (x : LInp k w) (e : E) : Fin k → Fin (w e) → Bool :=
  fun p u => x p ⟨e, u⟩

omit [Fintype E] [DecidableEq E] in
theorem entry_def {w : E → ℕ} (x : LInp k w) (e : E) : entry x e = fun p u => x p ⟨e, u⟩ :=
  rfl

/-- A list is the tuple of its entries. -/
def entryEquiv (k : ℕ) (w : E → ℕ) : LInp k w ≃ ∀ e, Fin k → Fin (w e) → Bool where
  toFun x e := entry x e
  invFun y p c := y c.1 p c.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- A sum over lists of a product of entry-wise factors is the product of the per-entry sums. -/
theorem sum_entry_prod {w : E → ℕ} (g : ∀ e, (Fin k → Fin (w e) → Bool) → ℝ) :
    ∑ x : LInp k w, ∏ e, g e (entry x e) = ∏ e, ∑ y, g e y := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (entryEquiv k w) _ _ fun x => rfl

/-- **Independent uniform arrangements of a list of histograms** (`σ · enc` in [She13] §4.3):
the weight of the list `x` when entry `e` is a uniform arrangement of `h e`, independently. -/
noncomputable def listArrW {w : E → ℕ} (h : E → Col k → ℕ) (x : LInp k w) : ℝ :=
  ∏ e, arrW (h e) (entry x e)

omit [DecidableEq E] in
theorem listArrW_def {w : E → ℕ} (h : E → Col k → ℕ) (x : LInp k w) :
    listArrW h x = ∏ e, arrW (h e) (entry x e) :=
  rfl

omit [DecidableEq E] in
theorem listArrW_nonneg {w : E → ℕ} (h : E → Col k → ℕ) (x : LInp k w) : 0 ≤ listArrW h x :=
  Finset.prod_nonneg fun _ _ => arrW_nonneg _ _

/-- The total weight of `listArrW h` is `1` when every `h e` has size `w e`. -/
theorem sum_listArrW {w : E → ℕ} {h : E → Col k → ℕ} (hs : ∀ e, size (h e) = w e) :
    ∑ x : LInp k w, listArrW h x = 1 := by
  unfold listArrW
  rw [sum_entry_prod]
  exact Finset.prod_eq_one fun e _ => by simp [sum_arrW, hs e]

theorem sum_listArrW_le_one {w : E → ℕ} (h : E → Col k → ℕ) :
    ∑ x : LInp k w, listArrW h x ≤ 1 := by
  unfold listArrW
  rw [sum_entry_prod]
  exact Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg fun _ _ => arrW_nonneg _ _)
    fun _ _ => sum_arrW_le_one _

/-! ### Cylinder intersections -/

/-- **Row-wise maps preserve cylinder intersections.** If row `p` of `F x` depends only on row
`p` of `x`, the preimage of a cylinder intersection under `F` is a cylinder intersection. -/
theorem isCylIntersection_preimage_rowwise {ι : Type*} {X Y : ι → Type*}
    (f : ∀ i, X i → Y i) {C : Set (∀ i, Y i)} (hC : IsCylIntersection C) :
    IsCylIntersection ((fun x i => f i (x i)) ⁻¹' C) := by
  obtain ⟨S, hS, rfl⟩ := hC
  refine ⟨fun i => (fun x i => f i (x i)) ⁻¹' S i, fun i x y hxy => ?_, by
    ext x; simp⟩
  exact hS i _ _ fun j hj => by simp only [hxy j hj]

/-- For one player, a cylinder intersection is `∅` or everything. -/
theorem isCylIntersection_one {X : Fin 1 → Type*} {C : Set (∀ i, X i)}
    (hC : IsCylIntersection C) : C = ∅ ∨ C = Set.univ := by
  obtain ⟨S, hS, rfl⟩ := hC
  have hall : ∀ x y : ∀ i, X i, (x ∈ S 0 ↔ y ∈ S 0) := fun x y =>
    hS 0 x y fun j hj => absurd (Subsingleton.elim j 0) hj
  have hI : (⋂ i, S i) = S 0 := by
    ext x; simp only [Set.mem_iInter]
    exact ⟨fun h => h 0, fun h i => by rwa [Subsingleton.elim i 0]⟩
  rw [hI]
  by_cases h : ∃ x, x ∈ S 0
  · obtain ⟨x, hx⟩ := h
    right; ext y; simp [(hall y x).mpr hx]
  · left; ext y; simp only [Set.mem_empty_iff_false, iff_false]; exact fun hy => h ⟨y, hy⟩

end P1

end CommunicationComplexity.NOF.DisjRand
