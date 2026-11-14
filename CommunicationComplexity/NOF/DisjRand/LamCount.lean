import CommunicationComplexity.NOF.DisjRand.Dists
import CommunicationComplexity.NOF.DisjRand.SymCount
import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Counting arrangements and the top-row marginal of `μ_{k,m}`

Stage 7 of `NOF_DISJ_RAND_PLAN.md` (§2.2.2, §4 Stage 7), first part: the counting tools behind
[She13] Proposition 4.4 (A. Sherstov, *Communication lower bounds using directional
derivatives*, STOC 2013, ECCC TR13-005, pp. 34–36). Helpers live in
`CommunicationComplexity.NOF.DisjRand.St`.

* **Multinomial count** (`card_arrSet_mul_prod`): a histogram `h` of size `w` has
  `|arrSet w h| · ∏_v (h v)! = w!` arrangements. Proof: the orbit–stabilizer count of Stage 3
  (`Sym.card_perm_comp_mul_card`) and Mathlib's `DomMulAct.stabilizer_card` (the permutations
  fixing a map are the products of permutations of its fibers).
* **Columns.** A `k`-row column is `col2 z e` (top `k − 1` entries `z`, last entry `e`), and a
  `(k+1)`-row column is `P1.colOf z e e'`; `sum_col`, `prod_col`, `sum_col3`, `prod_col3` reindex
  sums and products over columns (`k ≥ 1`).
* **Histograms of row selections** (`hist_comp_rows`): the histogram of a matrix made of some of
  the rows of `X` is the pushforward of `hist X`. Instances: `hist_view₁`, `hist_view₂` (the two
  `k`-row views of a `(k+1)`-row matrix used by `λ_{k,m}`) and `hist_rowsTop` (the top `k − 1`
  rows: `topMarg`).
* **Evaluations** (`tfHist_col2`, `gammaHist_col2`, `bHist_col2`): `T_k ∋ (z, e)` iff
  `e = e_z := eBit f z`; so the top histograms of `γ`'s and `B`'s columns do not depend on the bit
  (`topMarg_gammaHist`, `topMarg_bHist`): `4m + 1` columns above each `z ≠ 1^{k−1}`, `2m + 1`
  above `1^{k−1}` (`topA`), and `2m + 1` above every `z` for `B` (`topB`).
* **The marginal of a uniform arrangement on the top rows** (`sum_topEq_arrW`): it is the uniform
  arrangement of `topMarg h`. The fibers of `A ↦ rowsTop A` over the arrangements of `topMarg h`
  all have the same size (a column permutation carries one onto another, `card_fiber_eq`), so
  `|arrSet h| = |arrSet (topMarg h)| · |fiber|`.
* **`muTop_eq`**: `μ_top(A, B) = arrW topA (rowsTop A) · arrW topB (rowsTop B)`: the top `k − 1`
  rows of a `μ_{k,m}` sample are independent uniform arrangements of fixed histograms, whatever the
  bit ([She13] p. 35, the first step of Algorithms 1–2).
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace St

open P1

variable {k : ℕ}

/-! ### The multinomial count -/

/-- **Multinomial count**: `|arrSet w h| · ∏_v (h v)! = w!` for a histogram `h` of size `w`. -/
theorem card_arrSet_mul_prod {w : ℕ} {h : Col k → ℕ} (hs : size h = w) :
    (arrSet w h).card * ∏ v, (h v).factorial = w.factorial := by
  obtain ⟨y, hy⟩ := arrSet_nonempty hs
  have hyh : hist y = h := mem_arrSet.mp hy
  have hc := Sym.card_perm_comp_mul_card (Function.swap y) (Function.swap y)
  simp only [Fintype.card_fin, ↓reduceIte] at hc
  have h1 : (univ.filter fun g' : Fin w → Col k =>
      Sym.fib g' = Sym.fib (Function.swap y)).card = (arrSet w h).card := by
    rw [← Sym.card_hist_class y, arrSet, hyh]
  have h2 : (univ.filter fun σ : Equiv.Perm (Fin w) =>
      Function.swap y ∘ σ = Function.swap y).card = ∏ v, (h v).factorial := by
    rw [← Fintype.card_subtype, DomMulAct.stabilizer_card]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← hyh, Fintype.card_subtype]
    rfl
  rw [h1, h2] at hc
  rw [mul_comm]
  exact hc

/-- The multinomial count over `ℝ`: `|arrSet w h| = w! / ∏_v (h v)!`. -/
theorem card_arrSet_eq {w : ℕ} {h : Col k → ℕ} (hs : size h = w) :
    ((arrSet w h).card : ℝ) = (w.factorial : ℝ) / ∏ v, ((h v).factorial : ℝ) := by
  have hpos : (0 : ℝ) < ∏ v, ((h v).factorial : ℝ) :=
    Finset.prod_pos fun v _ => by exact_mod_cast Nat.factorial_pos _
  rw [eq_div_iff hpos.ne']
  exact_mod_cast card_arrSet_mul_prod hs

/-! ### Columns -/

/-- The `k`-row column `(z, e)`: top `k − 1` entries `z` and last entry `e`. -/
def col2 (z : Col (k - 1)) (e : Bool) : Col k :=
  fun p => if h : p.val < k - 1 then z ⟨p.val, h⟩ else e

theorem col2_def (z : Col (k - 1)) (e : Bool) :
    col2 z e = fun p : Fin k => if h : p.val < k - 1 then z ⟨p.val, h⟩ else e :=
  rfl

/-- `(z, e) ↦ col2 z e` is a bijection `Col (k − 1) × Bool ≃ Col k` for `k ≥ 1`. -/
def col2Equiv (hk : 1 ≤ k) : Col (k - 1) × Bool ≃ Col k where
  toFun q := col2 q.1 q.2
  invFun u := (fun p => u ⟨p.val, by have := p.isLt; omega⟩, u ⟨k - 1, by omega⟩)
  left_inv q := by
    obtain ⟨z, e⟩ := q
    simp only [col2, Prod.mk.injEq]
    refine ⟨funext fun p => by simp [p.isLt], by simp⟩
  right_inv u := by
    funext p
    simp only [col2]
    split_ifs with h
    · rfl
    · congr 1; ext; simp only; omega

theorem col2_injective (hk : 1 ≤ k) {z z' : Col (k - 1)} {e e' : Bool}
    (h : col2 z e = col2 z' e') : z = z' ∧ e = e' := by
  have := (col2Equiv hk).injective (a₁ := (z, e)) (a₂ := (z', e')) h
  simpa using this

theorem col2_eq_allOnes_iff (hk : 1 ≤ k) (z : Col (k - 1)) (e : Bool) :
    col2 z e = allOnes k ↔ z = allOnes (k - 1) ∧ e = true := by
  have h1 : allOnes k = col2 (allOnes (k - 1)) true := by
    funext p; simp only [allOnes, col2]; split_ifs <;> rfl
  rw [h1]
  constructor
  · exact col2_injective hk
  · rintro ⟨rfl, rfl⟩; rfl

/-- `(z, e, e') ↦ colOf z e e'` is a bijection `Col (k − 1) × Bool × Bool ≃ Col (k + 1)`. -/
def colEquiv (hk : 1 ≤ k) : Col (k - 1) × Bool × Bool ≃ Col (k + 1) where
  toFun q := colOf q.1 q.2.1 q.2.2
  invFun v := (topC v, rowA v, rowB v)
  left_inv q := by
    obtain ⟨z, e, e'⟩ := q
    simp [topC_colOf, rowA_colOf, rowB_colOf hk]
  right_inv v := colOf_topC hk v

theorem colOf_injective (hk : 1 ≤ k) {z z' : Col (k - 1)} {e e' d d' : Bool}
    (h : colOf z e d = colOf z' e' d') : z = z' ∧ e = e' ∧ d = d' := by
  have := (colEquiv hk).injective (a₁ := (z, e, d)) (a₂ := (z', e', d')) h
  simpa using this

theorem sum_col (hk : 1 ≤ k) {M : Type*} [AddCommMonoid M] (F : Col k → M) :
    ∑ u, F u = ∑ z, ∑ e, F (col2 z e) := by
  rw [← (col2Equiv hk).sum_comp, Fintype.sum_prod_type]
  rfl

theorem prod_col (hk : 1 ≤ k) {M : Type*} [CommMonoid M] (F : Col k → M) :
    ∏ u, F u = ∏ z, ∏ e, F (col2 z e) := by
  rw [← (col2Equiv hk).prod_comp, Fintype.prod_prod_type]
  rfl

theorem sum_col3 (hk : 1 ≤ k) {M : Type*} [AddCommMonoid M] (F : Col (k + 1) → M) :
    ∑ v, F v = ∑ z, ∑ e, ∑ e', F (colOf z e e') := by
  rw [← (colEquiv hk).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem prod_col3 (hk : 1 ≤ k) {M : Type*} [CommMonoid M] (F : Col (k + 1) → M) :
    ∏ v, F v = ∏ z, ∏ e, ∏ e', F (colOf z e e') := by
  rw [← (colEquiv hk).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [Fintype.prod_prod_type]
  rfl

/-- Two histograms on `Col (k + 1)` agree iff they agree at every `colOf z e e'`. -/
theorem funext_col3 (hk : 1 ≤ k) {f g : Col (k + 1) → ℕ}
    (h : ∀ z e e', f (colOf z e e') = g (colOf z e e')) : f = g := by
  funext v
  rw [← colOf_topC hk v]
  exact h _ _ _

/-- Two histograms on `Col k` agree iff they agree at every `col2 z e`. -/
theorem funext_col2 (hk : 1 ≤ k) {f g : Col k → ℕ} (h : ∀ z e, f (col2 z e) = g (col2 z e)) :
    f = g := by
  funext u
  have := (col2Equiv hk).apply_symm_apply u
  rw [← this]
  exact h _ _

/-- Splitting a sum over `Fin k` into the first `k − 1` indices and the last one. -/
theorem sum_fin_split (hk : 1 ≤ k) {M : Type*} [AddCommMonoid M] (g : Fin k → M) :
    ∑ p, g p = ∑ p : Fin (k - 1), g ⟨p.val, by have := p.isLt; omega⟩ +
      g ⟨k - 1, by omega⟩ := by
  have h : k - 1 + 1 = k := by omega
  rw [← (finCongr h).sum_comp, Fin.sum_univ_castSucc]
  rfl

/-- The number of ones of `col2 z e`. -/
theorem card_col2 (hk : 1 ≤ k) (z : Col (k - 1)) (e : Bool) :
    (univ.filter fun p => col2 z e p = true).card =
      (univ.filter fun p => z p = true).card + (if e then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, sum_fin_split hk]
  have h1 : ∀ p : Fin (k - 1), col2 z e ⟨p.val, by have := p.isLt; omega⟩ = z p := by
    intro p; simp [col2, p.isLt]
  have h2 : col2 z e ⟨k - 1, by omega⟩ = e := by simp [col2]
  simp only [h1, h2]

/-! ### `T_k`, `γ` and `B` at the columns `(z, e)` -/

/-- `(z, e) ∈ T_k` (`M = T_k` iff `f = true`) iff `e = e_z = f ⊕ (number of zeros of z mod 2)`. -/
theorem tfHist_col2 (hk : 1 ≤ k) (b : Bool) (z : Col (k - 1)) (e : Bool) :
    tfHist k b (col2 z e) = if e = eBit b z then 1 else 0 := by
  have hc := card_col2 hk z e
  have hs := Finset.card_filter_add_card_filter_not (s := univ) (fun p => z p = true)
  simp only [card_univ, Fintype.card_fin] at hs
  have h0 : (univ.filter fun p => z p = false) = univ.filter fun p => ¬ z p = true := by
    ext; simp
  unfold tfHist eBit
  rw [hc, h0]
  set s := (univ.filter fun p => z p = true).card
  set s0 := (univ.filter fun p => ¬ z p = true).card
  cases e <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero,
    decide_eq_false_iff_not, decide_eq_true_eq, Bool.false_xor, Bool.true_xor] <;>
    by_cases h1 : s % 2 = k % 2 <;> by_cases h2 : s0 % 2 = 1 <;> simp_all <;> omega

/-- The histogram of `γ = π_{k,t}` at `(z, e)`: `[e = e_z] + t`, except `t` is dropped at the
all-ones column `(1^{k−1}, 1)`. -/
theorem gammaHist_col2 (hk : 1 ≤ k) (t : ℕ) (b : Bool) (z : Col (k - 1)) (e : Bool) :
    gammaHist k t b (col2 z e) =
      (if e = eBit b z then 1 else 0) + (if z = allOnes (k - 1) ∧ e = true then 0 else t) := by
  rw [gammaHist_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tfHist_col2 hk, hcube',
    col2_eq_allOnes_iff hk]
  split_ifs <;> simp

/-- The histogram of `[M H_{k,m}]` at `(z, e)`: `[e = e_z] + m`. -/
theorem bHist_col2 (hk : 1 ≤ k) (m : ℕ) (b : Bool) (z : Col (k - 1)) (e : Bool) :
    bHist k m b (col2 z e) = (if e = eBit b z then 1 else 0) + m := by
  simp [bHist, tfHist_col2 hk, hcube]

/-! ### Histograms of row selections -/

/-- **Histograms of row selections**: the histogram of the matrix whose row `q` is row `ψ q` of
`X` is the pushforward of `hist X` along `v ↦ v ∘ ψ`. -/
theorem hist_comp_rows {a b N : ℕ} (X : Fin a → Fin N → Bool) (ψ : Fin b → Fin a) (u : Col b) :
    hist (fun q => X (ψ q)) u =
      ∑ v : Col a, if (fun q => v (ψ q)) = u then hist X v else 0 := by
  unfold hist
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p r => X r p) (t := univ)
    (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; refine ⟨?_, h⟩; rw [← hv, ← h]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hp'
    simp only [mem_filter, mem_univ, true_and] at hp
    apply hv
    rw [← hp, ← hp']

/-- The top `k − 1` rows of a `k`-row matrix. -/
def rowsTop {N : ℕ} (Y : Fin k → Fin N → Bool) : Fin (k - 1) → Fin N → Bool :=
  fun p => Y ⟨p.val, by have := p.isLt; omega⟩

theorem rowsTop_def {N : ℕ} (Y : Fin k → Fin N → Bool) :
    rowsTop Y = fun p : Fin (k - 1) => Y ⟨p.val, by have := p.isLt; omega⟩ :=
  rfl

/-- The histogram of the top `k − 1` rows of a matrix with histogram `h`. -/
def topMarg (h : Col k → ℕ) (z : Col (k - 1)) : ℕ := ∑ e, h (col2 z e)

theorem topMarg_def (h : Col k → ℕ) (z : Col (k - 1)) : topMarg h z = ∑ e, h (col2 z e) :=
  rfl

theorem size_topMarg (hk : 1 ≤ k) (h : Col k → ℕ) : size (topMarg h) = size h := by
  unfold size topMarg
  rw [sum_col hk]

theorem hist_rowsTop (hk : 1 ≤ k) {N : ℕ} (Y : Fin k → Fin N → Bool) :
    hist (rowsTop Y) = topMarg (hist Y) := by
  funext z
  have := hist_comp_rows Y (fun p : Fin (k - 1) => (⟨p.val, by have := p.isLt; omega⟩ : Fin k)) z
  rw [show rowsTop Y = fun q : Fin (k - 1) => Y ⟨q.val, by have := q.isLt; omega⟩ from rfl,
    this, sum_col hk, topMarg]
  have hz : ∀ z' e, (fun q : Fin (k - 1) => col2 z' e ⟨q.val, by have := q.isLt; omega⟩) = z' :=
    fun z' e => funext fun q => by simp [col2, q.isLt]
  simp only [hz]
  rw [Finset.sum_eq_single z]
  · simp
  · intro z' _ hz'
    exact Finset.sum_eq_zero fun e _ => ite_eq_right hz'
  · simp

/-- `colOf z e e'` restricted to rows `0, …, k − 1` is `col2 z e`. -/
theorem colOf_castSucc (z : Col (k - 1)) (e e' : Bool) :
    (fun q : Fin k => colOf z e e' q.castSucc) = col2 z e := by
  funext q
  simp only [colOf, col2, Fin.val_castSucc]
  split_ifs with h1 h2 <;> first | rfl | omega

/-- The histogram of `view₁ X = [A; a]`. -/
theorem hist_view₁ (hk : 1 ≤ k) {N : ℕ} (X : Fin (k + 1) → Fin N → Bool) (z : Col (k - 1))
    (e : Bool) : hist (view₁ X) (col2 z e) = ∑ e', hist X (colOf z e e') := by
  rw [show view₁ X = fun q : Fin k => X q.castSucc from rfl, hist_comp_rows, sum_col3 hk]
  simp only [colOf_castSucc]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single e]
    · simp
    · intro e₁ _ he₁
      exact Finset.sum_eq_zero fun e' _ => by
        rw [ite_eq_right]; intro h; exact he₁ (col2_injective hk h).2
    · simp
  · intro z₁ _ hz₁
    exact Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e' _ => by
      rw [ite_eq_right]; intro h; exact hz₁ (col2_injective hk h).1
  · simp

/-- The row selection of `view₂`: rows `0, …, k − 2` and `k`. -/
def psi₂ (q : Fin k) : Fin (k + 1) := if q.val + 1 = k then Fin.last k else q.castSucc

theorem view₂_eq {N : ℕ} (X : Fin (k + 1) → Fin N → Bool) :
    view₂ X = fun q => X (psi₂ q) := by
  funext q
  simp only [view₂, psi₂]
  split_ifs <;> rfl

/-- `colOf z e e'` restricted to the rows of `view₂` is `col2 z e'`. -/
theorem colOf_psi₂ (hk : 1 ≤ k) (z : Col (k - 1)) (e e' : Bool) :
    (fun q : Fin k => colOf z e e' (psi₂ q)) = col2 z e' := by
  funext q
  have hq := q.isLt
  simp only [psi₂]
  split_ifs with h
  · rw [show colOf z e e' (Fin.last k) = rowB (colOf z e e') from rfl, rowB_colOf hk]
    simp only [col2]
    rw [dite_eq_right (by omega)]
  · simp only [colOf, col2, Fin.val_castSucc]
    split_ifs with h1 h2 <;> first | rfl | omega

/-- The histogram of `view₂ X = [A; a']`. -/
theorem hist_view₂ (hk : 1 ≤ k) {N : ℕ} (X : Fin (k + 1) → Fin N → Bool) (z : Col (k - 1))
    (e' : Bool) : hist (view₂ X) (col2 z e') = ∑ e, hist X (colOf z e e') := by
  rw [view₂_eq, hist_comp_rows, sum_col3 hk]
  simp only [colOf_psi₂ hk]
  rw [Finset.sum_eq_single z]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single e']
    · simp
    · intro e₁ _ he₁
      rw [ite_eq_right]; intro h; exact he₁ (col2_injective hk h).2
    · simp
  · intro z₁ _ hz₁
    exact Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e' _ => by
      rw [ite_eq_right]; intro h; exact hz₁ (col2_injective hk h).1
  · simp

/-- The top rows of the two views coincide. -/
theorem rowsTop_view₂ {N : ℕ} (X : Fin (k + 1) → Fin N → Bool) :
    rowsTop (view₂ X) = rowsTop (view₁ X) := by
  funext p
  have hp := p.isLt
  simp only [rowsTop, view₂, view₁]
  rw [ite_eq_right (show ¬ (p.val + 1 = k) by omega)]

/-! ### The top histograms of `μ_{k,m}` -/

/-- The histogram of the top `k − 1` rows of `γ`'s matrix with `t = 2m`: `2m + 1` columns above
`1^{k−1}` and `4m + 1` above every other `z`. -/
def topA (k m : ℕ) (z : Col (k - 1)) : ℕ := if z = allOnes (k - 1) then 2 * m + 1 else 4 * m + 1

theorem topA_def (k m : ℕ) (z : Col (k - 1)) :
    topA k m z = if z = allOnes (k - 1) then 2 * m + 1 else 4 * m + 1 :=
  rfl

/-- The histogram of the top `k − 1` rows of `B`: `2m + 1` columns above every `z`. -/
def topB (k m : ℕ) (_z : Col (k - 1)) : ℕ := 2 * m + 1

theorem topB_def (k m : ℕ) (z : Col (k - 1)) : topB k m z = 2 * m + 1 :=
  rfl

theorem sum_ite_eq_eBit (b : Bool) (z : Col (k - 1)) :
    ∑ e : Bool, (if e = eBit b z then 1 else 0 : ℕ) = 1 := by
  cases eBit b z <;> simp

theorem topMarg_gammaHist (hk : 1 ≤ k) (m : ℕ) (b : Bool) :
    topMarg (gammaHist k (2 * m) b) = topA k m := by
  funext z
  simp only [topMarg, gammaHist_col2 hk, Finset.sum_add_distrib, sum_ite_eq_eBit, topA]
  split_ifs with h <;> simp [h] <;> ring

theorem topMarg_bHist (hk : 1 ≤ k) (m : ℕ) (b : Bool) : topMarg (bHist k m b) = topB k m := by
  funext z
  simp only [topMarg, bHist_col2 hk, Finset.sum_add_distrib, sum_ite_eq_eBit, topB]
  simp; ring

/-! ### The marginal of a uniform arrangement on the top rows -/

theorem topEq_iff {N : ℕ} (Y Y' : Fin k → Fin N → Bool) : TopEq Y Y' ↔ rowsTop Y = rowsTop Y' := by
  constructor
  · intro h; funext p; exact h _ (by have := p.isLt; simp only; omega)
  · intro h p hp
    have := congrFun h ⟨p.val, by omega⟩
    simpa [rowsTop] using this

section Fiber

variable {N : ℕ} (h : Col k → ℕ)

/-- The arrangements of `h` with given top rows `T`. -/
def topFiber (T : Fin (k - 1) → Fin N → Bool) : Finset (Fin k → Fin N → Bool) :=
  (arrSet N h).filter fun A => rowsTop A = T

/-- Fibers over top rows with the same histogram have the same size (a column permutation
carries one onto the other). -/
theorem card_topFiber_eq {T T' : Fin (k - 1) → Fin N → Bool} (hT : hist T' = hist T) :
    (topFiber h T).card = (topFiber h T').card := by
  obtain ⟨τ, hτ⟩ := Sym.exists_perm_of_fib_eq (f := Function.swap T) (g := Function.swap T') hT
  have hT' : T' = Sym.colPerm T τ := by
    funext p u; exact congrFun (congrFun hτ u) p
  refine Finset.card_nbij' (fun A => Sym.colPerm A τ) (fun A => Sym.colPerm A τ⁻¹) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [topFiber, coe_filter, mem_arrSet, Set.mem_ofPred_eq] at hA ⊢
    refine ⟨by rw [Sym.hist_colPerm]; exact hA.1, ?_⟩
    rw [hT', ← hA.2]; rfl
  · intro A hA
    simp only [topFiber, coe_filter, mem_arrSet, Set.mem_ofPred_eq] at hA ⊢
    refine ⟨by rw [Sym.hist_colPerm]; exact hA.1, ?_⟩
    rw [show rowsTop (Sym.colPerm A τ⁻¹) = Sym.colPerm (rowsTop A) τ⁻¹ from rfl, hA.2, hT']
    funext p u
    simp [Sym.colPerm]
  · intro A _
    funext p u; simp [Sym.colPerm]
  · intro A _
    funext p u; simp [Sym.colPerm]

theorem topFiber_eq_empty (hk : 1 ≤ k) {T : Fin (k - 1) → Fin N → Bool}
    (hT : hist T ≠ topMarg h) : topFiber h T = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun A hA => hT ?_
  simp only [topFiber, mem_filter, mem_arrSet] at hA
  rw [← hA.2, hist_rowsTop hk, hA.1]

/-- `|arrSet h| = |arrSet (topMarg h)| · |fiber over T|` for any `T` with the top histogram. -/
theorem card_arrSet_eq_mul (hk : 1 ≤ k) {T : Fin (k - 1) → Fin N → Bool}
    (hT : hist T = topMarg h) :
    (arrSet N h).card = (arrSet N (topMarg h)).card * (topFiber h T).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := rowsTop) (t := univ) (fun _ _ => mem_univ _)]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun T' => hist T' = topMarg h)]
  have h0 : ∑ T' ∈ univ.filter (fun T' : Fin (k - 1) → Fin N → Bool => ¬ hist T' = topMarg h),
      ((arrSet N h).filter fun A => rowsTop A = T').card = 0 :=
    Finset.sum_eq_zero fun T' hT' => by
      rw [mem_filter] at hT'
      exact Finset.card_eq_zero.mpr (topFiber_eq_empty h hk hT'.2)
  rw [h0, add_zero]
  calc ∑ T' ∈ univ.filter (fun T' : Fin (k - 1) → Fin N → Bool => hist T' = topMarg h),
        ((arrSet N h).filter fun A => rowsTop A = T').card
      = ∑ T' ∈ univ.filter (fun T' : Fin (k - 1) → Fin N → Bool => hist T' = topMarg h),
          (topFiber h T).card :=
        Finset.sum_congr rfl fun T' hT' => (card_topFiber_eq h (T := T) (T' := T')
          (by rw [(mem_filter.mp hT').2, hT])).symm
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]; rfl

/-- **The marginal of a uniform arrangement on the top `k − 1` rows** is the uniform arrangement
of the top histogram. -/
theorem sum_topEq_arrW (hk : 1 ≤ k) (hs : size h = N) (A : Fin k → Fin N → Bool) :
    ∑ A' : Fin k → Fin N → Bool, (if TopEq A A' then arrW h A' else 0) =
      arrW (topMarg h) (rowsTop A) := by
  have hrw : ∑ A' : Fin k → Fin N → Bool, (if TopEq A A' then arrW h A' else 0) =
      ((topFiber h (rowsTop A)).card : ℝ) / (arrSet N h).card := by
    have hF : topFiber h (rowsTop A) =
        univ.filter (fun A' => hist A' = h ∧ rowsTop A' = rowsTop A) := by
      rw [topFiber, arrSet, Finset.filter_filter]
    rw [div_eq_mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const, hF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A' _ => ?_
    simp only [arrW, topEq_iff]
    by_cases h1 : rowsTop A = rowsTop A' <;> by_cases h2 : hist A' = h <;>
      simp [h1, h2, eq_comm]
  rw [hrw]
  by_cases hT : hist (rowsTop A) = topMarg h
  · have hc := card_arrSet_eq_mul h hk hT
    have hpos : 0 < (topFiber h (rowsTop A)).card := by
      rcases Nat.eq_zero_or_pos (topFiber h (rowsTop A)).card with h0 | h0
      · have := card_arrSet_pos (w := N) hs
        rw [hc, h0, mul_zero] at this
        exact absurd this (lt_irrefl 0)
      · exact h0
    rw [hc, arrW, ite_eq_left hT]
    push_cast
    have : (0 : ℝ) < (topFiber h (rowsTop A)).card := by exact_mod_cast hpos
    field_simp
  · rw [topFiber_eq_empty h hk hT, arrW, ite_eq_right hT]
    simp

end Fiber

/-- **The top `k − 1` rows of `μ_{k,m}`** are independent uniform arrangements of `topA k m` and
`topB k m`, whatever the bit: `μ_top(A, B) = arrW topA (rowsTop A) · arrW topB (rowsTop B)`. -/
theorem muTop_eq (hk : 1 ≤ k) {m : ℕ} (y : MuSpace k m) :
    muTop k m y = arrW (topA k m) (rowsTop y.1) * arrW (topB k m) (rowsTop y.2) := by
  have hsplit : muTop k m y = ∑ b : Bool,
      (∑ A' : Fin k → Fin (gammaLen k (2 * m)) → Bool,
        (if TopEq y.1 A' then arrW (gammaHist k (2 * m) b) A' else 0)) *
      (∑ B' : Fin k → Fin (bLen k m) → Bool,
        (if TopEq y.2 B' then arrW (bHist k m b) B' else 0)) / 2 := by
    have hpt : ∀ (A' : Fin k → Fin (gammaLen k (2 * m)) → Bool)
        (B' : Fin k → Fin (bLen k m) → Bool),
        (if TopEq y.1 A' ∧ TopEq y.2 B' then mu k m (A', B') else 0) =
          ∑ b : Bool, (if TopEq y.1 A' then arrW (gammaHist k (2 * m) b) A' else 0) *
            (if TopEq y.2 B' then arrW (bHist k m b) B' else 0) / 2 := by
      intro A' B'
      by_cases h1 : TopEq y.1 A' <;> by_cases h2 : TopEq y.2 B' <;> simp [h1, h2, mu]
    rw [muTop, Fintype.sum_prod_type]
    simp only [hpt, Finset.sum_mul_sum, Finset.sum_div]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A' _ => Finset.sum_comm
  rw [hsplit]
  simp only [sum_topEq_arrW _ hk (size_gammaHist hk _ _), sum_topEq_arrW _ hk (size_bHist hk _ _),
    topMarg_gammaHist hk, topMarg_bHist hk, Fintype.sum_bool]
  ring

end St

end CommunicationComplexity.NOF.DisjRand
