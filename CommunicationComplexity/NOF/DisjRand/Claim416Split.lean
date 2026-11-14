import CommunicationComplexity.NOF.DisjRand.Claim416Reduce

/-!
# [She13] Claim 4.16, Step I: splitting by the bottom two rows

Stage 9b of `NOF_DISJ_RAND_PLAN.md` (§2.2 item 4, §4 Stage 9). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005), proof of
Claim 4.16, Step I, pp. 51–53 ((4.39)–(4.43)).

## Blocks

A column of a `(k+1)`-row matrix is `colOf z ε ε'` with `z : Col (k − 1)` (rows `0, …, k − 2`) and
the bottom rows `ε` (row `k − 1`) and `ε'` (row `k`). The **block** `C416.blk h ε ε'` of a
histogram `h : Col (k + 1) → ℕ` is `z ↦ h (colOf z ε ε')`: the columns of [She13]'s submatrix
`M^{εε'}`, with the bottom rows removed. `C416.colEquiv` is the bijection
`Col (k − 1) × Bool × Bool ≃ Col (k + 1)` (`k ≥ 1`), so the four block sizes add up to the size
(`C416.sum_size_blk`). For `k ≥ 2` row `0` is a top row, so the bar commutes with taking blocks
(`C416.blk_barH`).

## Step I

A list of `(k+1)`-row matrices with widths `w : E → ℕ` whose blocks have sizes
`s : E × Bool × Bool → ℕ` (independent of the random bits: [She13] never says this, it is what
makes Step I valid, outline §9 item 9) is assembled from a list of `(k−1)`-row blocks
`y : P1.LInp (k − 1) s` along a fixed layout `ψ e : (Σ (ε, ε'), Fin (s (e, ε, ε'))) ≃ Fin (w e)`
(`C416.Layout`): `C416.asm ψ y` places block `(e, ε, ε')` in the columns `ψ e ⟨(ε, ε'), ·⟩` of
entry `e`, with bottom rows `ε, ε'`. Its top rows are `Sim.colMap (C416.topMap ψ) y` and its bottom
rows are the fixed rows `C416.botA ψ`, `C416.botB ψ` (`C416.asm` is `P1.glue` of these).

* `C416.hist_entry_asm`: the histogram of entry `e` of `asm ψ y` at `colOf z ε ε'` is that of
  block `(e, ε, ε')` of `y` at `z`.
* `C416.stepI` ([She13] (4.39)–(4.42)): independent uniform arrangements of histograms `H e` are
  the uniformly permuted assemblies `υ · asm ψ y` of independent uniform arrangements `y` of the
  blocks (`Sim.sum_mul_sum_listPerm`); `C416.sum_indicator_stepI` is the same for the sums over a
  set `χ`.
* `C416.isCylIntersection_asm` ([She13] (4.43)): for a set `χ` that is a `(k−1)`-dimensional
  cylinder intersection for every fixed value of the bottom two rows (`P1.IsCylSlices`), and every
  outer permutation `υ`, `{y | υ · asm ψ y ∈ χ}` is a `(k−1)`-dimensional cylinder intersection:
  the bottom rows of `υ · asm ψ y` are fixed and its top rows are a row-wise image of `y`.

Helpers live in `CommunicationComplexity.NOF.DisjRand.C416`.
-/

namespace CommunicationComplexity.NOF.DisjRand.C416

open Finset P1

variable {k : ℕ}

/-! ### Blocks of a `(k+1)`-row histogram -/

/-- **Block `(ε, ε')`** of a `(k+1)`-row histogram: the number of columns `colOf z ε ε'`, as a
histogram of the top `k − 1` rows `z` ([She13]'s `M^{εε'}`). -/
def blk (h : Col (k + 1) → ℕ) (ε ε' : Bool) : Col (k - 1) → ℕ := fun z => h (colOf z ε ε')

theorem blk_def (h : Col (k + 1) → ℕ) (ε ε' : Bool) : blk h ε ε' = fun z => h (colOf z ε ε') :=
  rfl

theorem blk_add (h₁ h₂ : Col (k + 1) → ℕ) (ε ε' : Bool) :
    blk (h₁ + h₂) ε ε' = blk h₁ ε ε' + blk h₂ ε ε' :=
  rfl

/-- `Col (k − 1) × Bool × Bool ≃ Col (k + 1)` (`k ≥ 1`). -/
def colEquiv (hk : 1 ≤ k) : Col (k - 1) × Bool × Bool ≃ Col (k + 1) where
  toFun x := colOf x.1 x.2.1 x.2.2
  invFun v := (topC v, rowA v, rowB v)
  left_inv x := by
    obtain ⟨z, e, e'⟩ := x
    simp only [topC_colOf, rowA_colOf, rowB_colOf hk]
  right_inv v := colOf_topC hk v

theorem colOf_inj (hk : 1 ≤ k) {z z' : Col (k - 1)} {e e' η η' : Bool} :
    colOf z e e' = colOf z' η η' ↔ z = z' ∧ e = η ∧ e' = η' := by
  constructor
  · intro h
    have h1 := congrArg topC h
    have h2 := congrArg rowA h
    have h3 := congrArg rowB h
    simp only [topC_colOf, rowA_colOf, rowB_colOf hk] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The four block sizes add up to the size of the histogram. -/
theorem sum_size_blk (hk : 1 ≤ k) (h : Col (k + 1) → ℕ) :
    ∑ p : Bool × Bool, size (blk h p.1 p.2) = size h := by
  unfold size blk
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (colEquiv hk) _ _ fun x => rfl

/-- For `k ≥ 2` the complemented row `0` is a top row. -/
theorem colBar_colOf (hk : 2 ≤ k) (z : Col (k - 1)) (e e' : Bool) :
    colBar (colOf z e e') = colOf (colBar z) e e' := by
  funext p
  simp only [colBar, colOf]
  by_cases h0 : p.val = 0
  · have h1 : 0 < k - 1 := by omega
    simp only [h0, h1, dite_true, ite_true]
  · simp only [h0, ite_false]

/-- **The bar commutes with taking blocks** (`k ≥ 2`). -/
theorem blk_barH (hk : 2 ≤ k) (h : Col (k + 1) → ℕ) (e e' : Bool) :
    blk (barH h) e e' = barH (blk h e e') := by
  funext z
  simp only [blk, barH, colBar_colOf hk]

/-! ### Assembling a list of blocks -/

variable {E : Type*} {w : E → ℕ} {s : E × Bool × Bool → ℕ}

/-- A fixed **layout** of the entries: the columns of entry `e` as the columns of its four
blocks. -/
abbrev Layout (w : E → ℕ) (s : E × Bool × Bool → ℕ) :=
  ∀ e, (Σ p : Bool × Bool, Fin (s (e, p))) ≃ Fin (w e)

/-- The block column feeding column `c` of the assembled list. -/
def topMap (ψ : Layout w s) : LCol w → LCol s :=
  fun c => ⟨(c.1, ((ψ c.1).symm c.2).1), ((ψ c.1).symm c.2).2⟩

theorem topMap_def (ψ : Layout w s) (c : LCol w) :
    topMap ψ c = ⟨(c.1, ((ψ c.1).symm c.2).1), ((ψ c.1).symm c.2).2⟩ :=
  rfl

/-- The fixed row `k − 1` of the assembled list. -/
def botA (ψ : Layout w s) : LCol w → Bool := fun c => ((ψ c.1).symm c.2).1.1

theorem botA_def (ψ : Layout w s) (c : LCol w) : botA ψ c = ((ψ c.1).symm c.2).1.1 :=
  rfl

/-- The fixed row `k` of the assembled list. -/
def botB (ψ : Layout w s) : LCol w → Bool := fun c => ((ψ c.1).symm c.2).1.2

theorem botB_def (ψ : Layout w s) (c : LCol w) : botB ψ c = ((ψ c.1).symm c.2).1.2 :=
  rfl

/-- **The assembled list**: block `(e, ε, ε')` of `y`, with bottom rows `ε, ε'`, in the columns
`ψ e ⟨(ε, ε'), ·⟩` of entry `e`. -/
def asm (ψ : Layout w s) (y : LInp (k - 1) s) : LInp (k + 1) w :=
  glue (Sim.colMap (topMap ψ) y) (botA ψ) (botB ψ)

theorem asm_def (ψ : Layout w s) (y : LInp (k - 1) s) :
    asm ψ y = glue (Sim.colMap (topMap ψ) y) (botA ψ) (botB ψ) :=
  rfl

/-- A column of `glue y r r'` is `colOf` of the column of `y` and the two bits. -/
theorem glue_col {C : Type*} (y : Fin (k - 1) → C → Bool) (r r' : C → Bool) (c : C) :
    (fun p => glue y r r' p c) = colOf (fun q => y q c) (r c) (r' c) := by
  funext p
  simp only [glue, colOf]
  split_ifs <;> rfl

/-- **The histogram of an assembled entry**: at `colOf z ε ε'` it is the histogram of block
`(e, ε, ε')` at `z`. -/
theorem hist_entry_asm (hk : 1 ≤ k) (ψ : Layout w s) (y : LInp (k - 1) s) (e : E)
    (z : Col (k - 1)) (ε ε' : Bool) :
    hist (entry (asm ψ y) e) (colOf z ε ε') = hist (entry y (e, ε, ε')) z := by
  have hcol : ∀ u : Fin (w e), (fun p => entry (asm ψ y) e p u) =
      colOf (fun q => y q ⟨(e, ((ψ e).symm u).1), ((ψ e).symm u).2⟩)
        ((ψ e).symm u).1.1 ((ψ e).symm u).1.2 := fun u => glue_col _ _ _ (⟨e, u⟩ : LCol w)
  simp only [hist, card_filter, hcol]
  refine ((ψ e).symm.sum_comp (fun σ : (Σ p : Bool × Bool, Fin (s (e, p))) =>
    if colOf (fun q => y q ⟨(e, σ.1), σ.2⟩) σ.1.1 σ.1.2 = colOf z ε ε' then 1 else 0)).trans ?_
  rw [Fintype.sum_sigma, Fintype.sum_eq_single (ε, ε')]
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp only [colOf_inj hk, and_true]
    rfl
  · intro p hp
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [colOf_inj hk]
    rw [ite_eq_right]
    rintro ⟨-, h1, h2⟩
    exact hp (Prod.ext h1 h2)

/-- On the support of independent uniform arrangements of the blocks of `H`, the assembled list
has the histograms `H`. -/
theorem hist_entry_asm_eq [Fintype E] (hk : 1 ≤ k) (ψ : Layout w s) (H : E → Col (k + 1) → ℕ)
    (y : LInp (k - 1) s)
    (hy : listArrW (fun f : E × Bool × Bool => blk (H f.1) f.2.1 f.2.2) y ≠ 0) (e : E) :
    hist (entry (asm ψ y) e) = H e := by
  funext v
  rw [← colOf_topC hk v, hist_entry_asm hk, Sim.hist_entry_of_listArrW_ne_zero hy]
  rfl

/-- **[She13] Claim 4.16, Step I** ((4.39)–(4.42)): if the blocks of the histograms `H e` have
the sizes `s` of the layout, independent uniform arrangements of the `H e` are the uniformly
permuted assemblies of independent uniform arrangements of the blocks. -/
theorem stepI [Fintype E] [DecidableEq E] (hk : 1 ≤ k) (ψ : Layout w s) (H : E → Col (k + 1) → ℕ)
    (hs : ∀ f : E × Bool × Bool, size (blk (H f.1) f.2.1 f.2.2) = s f) (y : LInp (k + 1) w) :
    (∏ e, ((w e).factorial : ℝ)) * listArrW H y =
      ∑ υ : (∀ e, Equiv.Perm (Fin (w e))), ∑ y' : LInp (k - 1) s,
        if listPerm υ (asm ψ y') = y then
          listArrW (fun f : E × Bool × Bool => blk (H f.1) f.2.1 f.2.2) y' else 0 := by
  have key := Sim.sum_mul_sum_listPerm
    (listArrW (fun f : E × Bool × Bool => blk (H f.1) f.2.1 f.2.2)) (asm (k := k) ψ) H
    (fun y' hy' e => hist_entry_asm_eq hk ψ H y' hy' e)
    (fun x => if x = y then (1 : ℝ) else 0)
  rw [sum_listArrW hs, one_mul] at key
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  rw [← key]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun υ _ => Finset.sum_congr rfl fun y' _ => ?_
  split_ifs <;> simp

/-- **Step I for cylinder-intersection sums** ([She13] (4.42)): the sum of a uniform arrangement
of the `H e` over `χ` is the average over the outer permutations `υ` of the sums of independent
uniform arrangements of the blocks over `{y | υ · asm ψ y ∈ χ}`. -/
theorem sum_indicator_stepI [Fintype E] [DecidableEq E] (hk : 1 ≤ k) (ψ : Layout w s)
    (H : E → Col (k + 1) → ℕ)
    (hs : ∀ f : E × Bool × Bool, size (blk (H f.1) f.2.1 f.2.2) = s f)
    (χ : Set (LInp (k + 1) w)) :
    ∑ y, χ.indicator (listArrW H) y = (1 / ∏ e, ((w e).factorial : ℝ)) *
      ∑ υ : (∀ e, Equiv.Perm (Fin (w e))), ∑ y' : LInp (k - 1) s,
        {y' : LInp (k - 1) s | listPerm υ (asm ψ y') ∈ χ}.indicator
          (listArrW (fun f : E × Bool × Bool => blk (H f.1) f.2.1 f.2.2)) y' := by
  set N := ∏ e, ((w e).factorial : ℝ) with hN
  have hNpos : 0 < N := Finset.prod_pos fun e _ => by exact_mod_cast Nat.factorial_pos _
  set L' := listArrW (fun f : E × Bool × Bool => blk (H f.1) f.2.1 f.2.2) with hL'
  have hL : ∀ y, listArrW H y = 1 / N * ∑ υ : (∀ e, Equiv.Perm (Fin (w e))),
      ∑ y' : LInp (k - 1) s, if listPerm υ (asm ψ y') = y then L' y' else 0 := by
    intro y
    rw [← stepI hk ψ H hs y, ← hN]
    field_simp
  have h1 : ∀ y, χ.indicator (listArrW H) y = 1 / N * ∑ υ : (∀ e, Equiv.Perm (Fin (w e))),
      ∑ y' : LInp (k - 1) s,
        if listPerm υ (asm ψ y') = y then χ.indicator (fun _ => L' y') y else 0 := by
    intro y
    by_cases hy : y ∈ χ
    · simp only [Set.indicator_of_mem hy, hL y]
    · simp only [Set.indicator_of_notMem hy, ite_self, Finset.sum_const_zero, mul_zero]
  rw [Finset.sum_congr rfl fun y _ => h1 y, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun υ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Fintype.sum_ite_eq]
  by_cases hy : listPerm υ (asm ψ y') ∈ χ
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y' ∈ {y' : LInp (k - 1) s |
      listPerm υ (asm ψ y') ∈ χ} from hy)]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y' ∉ {y' : LInp (k - 1) s |
      listPerm υ (asm ψ y') ∈ χ} from hy)]

/-- Re-permuting the entries commutes with `glue`: the bottom rows are re-permuted too. -/
theorem listPerm_glue {E' : Type*} {w' : E' → ℕ} (υ : ∀ e, Equiv.Perm (Fin (w' e)))
    (y : LInp (k - 1) w') (r r' : LCol w' → Bool) :
    listPerm υ (glue y r r') =
      glue (listPerm υ y) (fun c => r ⟨c.1, υ c.1 c.2⟩) (fun c => r' ⟨c.1, υ c.1 c.2⟩) := by
  funext p c
  simp only [listPerm, glue]
  split_ifs <;> rfl

/-- **[She13] (4.43)**: for `χ` a `(k−1)`-dimensional cylinder intersection for every fixed value
of the bottom two rows and an outer permutation `υ`, the blocks `y` with `υ · asm ψ y ∈ χ` form a
`(k−1)`-dimensional cylinder intersection. -/
theorem isCylIntersection_asm [Fintype E] [DecidableEq E] (ψ : Layout w s)
    {χ : Set (LInp (k + 1) w)} (hχ : IsCylSlices χ) (υ : ∀ e, Equiv.Perm (Fin (w e))) :
    IsCylIntersection {y : LInp (k - 1) s | listPerm υ (asm ψ y) ∈ χ} := by
  have h := Sim.isCylIntersection_preimage_colMap (r := k - 1) (topMap ψ)
    (Sim.isCylIntersection_preimage_listPerm υ
      (hχ (fun c => botA ψ ⟨c.1, υ c.1 c.2⟩) (fun c => botB ψ ⟨c.1, υ c.1 c.2⟩)))
  convert h using 1
  ext y
  simp only [Set.mem_preimage, asm, listPerm_glue]
  rfl

end CommunicationComplexity.NOF.DisjRand.C416
