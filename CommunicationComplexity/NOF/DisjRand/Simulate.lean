import CommunicationComplexity.NOF.DisjRand.PartOneInterfaces
import CommunicationComplexity.NOF.DisjRand.SymCount

/-!
# The simulation layer of part 1

Stage 8 of `NOF_DISJ_RAND_PLAN.md` (§1.3 "one simulation lemma", §2.2.3–4, §4 Stage 8). Source:
[She13] A. Sherstov, *Communication lower bounds using directional derivatives*, STOC 2013 (ECCC
TR13-005), §4.2 (Definition 4.13, Proposition 4.14) and §4.3 (the definition of `Γ` on p. 47, the
first part of the proof of Lemma 4.15, Claim 4.16 Step I). This is the API used by Stages 9a, 9b
and 10; the monotonicity of `Γ` in `m` is in `NOF/DisjRand/GammaMono.lean`.

## Uniform column permutations and their splitting

* `Sim.hist_comp_equiv`, `Sim.hist_cast`: the column histogram is invariant under relabeling the
  columns by a bijection (in particular a `Fin.cast`).
* `P1.sum_colPerm_eq_sum_arrW`: `Σ_σ g(σ y₀) = w! · Σ_x arrW (hist y₀) x · g x`, i.e. a uniformly
  permuted fixed matrix is the uniform arrangement of its histogram (from Stage 3's
  `Sym.sum_colPerm`, regrouped by the value of `σ y₀`).
* `P1.sum_arrW_add` ([She13] Claim 4.16, Step I, for one matrix): a uniform arrangement of
  `h₁ + h₂` is a uniformly permuted `[y₁ y₂]` with `y₁, y₂` independent uniform arrangements of
  `h₁, h₂` (on the supports `hist [y₁ y₂] = h₁ + h₂` by `hist_concat`, and `Σ arrW = 1`).
* `P1.listPerm σ x` (`σ · x`, an independent column permutation of every entry) and
  `P1.sum_listPerm_eq_sum_listArrW`: re-permuting a fixed list gives independent uniform
  arrangements of its entries' histograms; the `σ` with `σ · x₀ = x` factor over the entries.
* **The list-level splitting lemmas** (for Stages 9b and 10): `Sim.sum_mul_sum_listPerm` (a
  weighted family of lists whose entries have fixed histograms, re-permuted),
  `Sim.sum_listArrW_append` (independent uniform arrangements of `h e + hist (F e)` are uniformly
  permuted `[x_e F_e]` with `x ∼ listArrW h` and fixed `F`), its pointwise form
  `Sim.listArrW_append_eq`, and `Sim.sum_listArrW_add` (the list form of `P1.sum_arrW_add`, with
  independent second parts). The widths are related by explicit equalities
  `w₂ e = w₁ e + W e` and the cast `Sim.castCols`, not by rewriting types.

## [She13] Proposition 4.14

`P1.abs_sum_indicator_le_of_pushforward` is Proposition 4.14 in one lemma: if
`fY(y) = Σ_r π_r Σ_x 1[G_r(x) = y] fX(x)` with weights `π_r ≥ 0`, `Σ π_r ≤ 1`, and every `G_r`
row-wise (row `i` of `G_r(x)` depends only on row `i` of `x`), then every cylinder-intersection
sum of `fY` is bounded by the largest one of `fX`. Proof: exchange the sums,
`Σ_y 1_C fY = Σ_r π_r Σ_x 1_{G_r⁻¹ C} fX`, each preimage is a cylinder intersection
(`P1.isCylIntersection_preimage_rowwise`), and the bound `B` is `≥ 0` since `univ` is a cylinder
intersection.

`Sim.IsRowwise Φ` (`Φ x p = Φ (fun _ => x p) p`) is the same condition for a map of whole inputs;
it is closed under composition (`Sim.IsRowwise.comp`), preimages of cylinder intersections under
such maps are cylinder intersections (`Sim.IsRowwise.isCylIntersection_preimage`), and
`Sim.abs_sum_indicator_le_of_pushforward_rowwise` is Proposition 4.14 for random row-wise maps
`Φ ρ` of inputs.

The row-wise building blocks, each a map on lists `P1.LInp r w` with
`isCylIntersection_preimage_*` (preimages of cylinder intersections are cylinder
intersections) and `isRowwise_*`:
* `Sim.colMap φ`: selecting, duplicating and reordering entries and columns along a map `φ` of
  column indices (`Sim.castCols`, a relabeling of widths, is a special case);
* `Sim.colMapFill φ A`: copying along `φ` where it is defined and filling in fixed bits `A`
  elsewhere (appending fixed entries);
* `Sim.appendCols F`: appending fixed columns `F e` to every entry `e`;
* `Sim.listXor A`: adding a fixed list; `Sim.barEntries s`: complementing row `0` of the chosen
  entries (`matBar`), the case of `listXor` that [She13]'s bar needs;
* `P1.listPerm σ`: permuting columns (`Sim.isCylIntersection_preimage_listPerm`);
* `Sim.listConcat`: entrywise concatenation of two lists (row-wise in the pair).

[She13] Definition 4.13's operations are instances (a chain `X ⇝ X' ⇝ X''` is handled by
applying the lemma once per step, or once for the composite map with the product weights):
* (i) dropping `X₁`, (ii) duplicating `X₁`, (iii) reordering the `X_i`: `Sim.colMap` (with `π`
  the point mass);
* (iv) fixed column permutations: `P1.listPerm σ` for a fixed `σ`;
* (v) appending `σ X₁` with `σ` uniform: `P1.listPerm σ ∘ Sim.colMap` (duplicate, then permute
  the copy), averaged over `σ` with `π_σ = 1 / w!` in `P1.abs_sum_indicator_le_of_pushforward`;
* (vi) appending a fixed matrix: `Sim.colMapFill`;
* (vii) `[X_i A_i]`: `Sim.appendCols`;
* (viii) `X_i ⊕ A_i`: `Sim.listXor`;
* (ix) appending `σ [X₁ A]`: `Sim.colMap`, `Sim.appendCols` and `P1.listPerm σ`, averaged over
  `σ` as in (v).

## The Cauchy–Schwarz step of Lemma 4.15

* `P1.rowsA X = [A; a]` and `P1.rowsB X = [A; a']` for `X = [A; a; a']` (`P1.view₁`, `P1.view₂`
  by `rfl` on `Fin N` columns); `Sim.rowsA_glue`, `Sim.rowsB_glue`: on `P1.glue y a a'` they are
  `y` with the row `a`, resp. `a'`, appended (`Sim.appendRow`); `Sim.rowsA_listPerm`,
  `Sim.rowsB_listPerm`: they commute with re-permuting the entries.
* `P1.exists_cylSlices_split`: with `χ = ⋂ S_i`, `S = S_{k−1}` and `χ' = ⋂_{i ≠ k−1} S_i`; for fixed
  last rows `a, a'`, `{y | appendRow y a ∈ S_i ∧ appendRow y a' ∈ S_i}` is a cylinder in direction
  `i` of `Fin (k − 1)` for `i < k − 1`. At `k = 1` the slices are `univ` (no directions).

## `enc` on matrices

* `P1.encMat k m Z x`: [She13]'s `enc` on pairs of `r`-row matrices (p. 46): `A_a`;
  `[B_z B_{z'}]`, cast from width `bLen k m + bLen k m` to `2 · bLen k m`; and `[B̄_z B_{z'}]`,
  where only `B_z` has its first row complemented (`matBar`), cast likewise.
* `P1.hist_entry_encMat`: the entry histograms are `P1.encH` of the pair histograms;
  `P1.encMat_rowSel`: `enc` commutes with selecting rows when row `0` goes to row `0`, with
  `Sim.rowsA_encMat` and `Sim.rowsB_encMat` (`r ≥ 2`).
* `Sim.sum_listPerm_encMat`: `σ · enc(pairs)` is `P1.listArrW (P1.encH …)`.
* `P1.corr_eq_sum_mu`: `corr` as an expectation over i.i.d. `μ_{k,m}` samples (expand `μ` over a
  bit per pair; on the support of the bits `b`, the pair histograms are `gammaHist`/`bHist` of `b`,
  `disjSign = bitSign b`, and the arrangements sum to `1`). `Sim.corr_eq_sum_mu_listPerm` is then
  [She13]'s formula on p. 47 verbatim, with `enc = P1.encMat`.

Helpers live in `CommunicationComplexity.NOF.DisjRand.Sim`.
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

/-! ### One matrix: column relabelings and uniform column permutations -/

namespace Sim

open P1

variable {r w w' : ℕ}

/-- The column histogram is invariant under relabeling the columns by a bijection. -/
theorem hist_comp_equiv (y : Fin r → Fin w → Bool) (e : Fin w' ≃ Fin w) :
    hist (fun p u => y p (e u)) = hist y := by
  funext v
  simp only [hist, Finset.card_filter]
  exact Equiv.sum_comp e (fun u => if (fun p => y p u) = v then 1 else 0)

/-- The column histogram is invariant under a cast of the column index. -/
theorem hist_cast (y : Fin r → Fin w → Bool) (h : w' = w) :
    hist (fun p u => y p (Fin.cast h u)) = hist y :=
  hist_comp_equiv y (finCongr h)

/-- A sum of `g ∘ φ` regrouped by the values of `φ`. -/
theorem sum_comp_eq_sum_count {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] (φ : Ω → α)
    (g : α → ℝ) : ∑ ω, g (φ ω) = ∑ x, (∑ ω, if φ ω = x then (1 : ℝ) else 0) * g x := by
  simp only [Finset.sum_mul, boole_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ω _ => (Fintype.sum_ite_eq (φ ω) g).symm

/-- The number of column permutations carrying `y₀` to `x` is `w!` times the weight of `x` under
the uniform arrangement of `hist y₀` (`Sym.sum_colPerm`). -/
theorem sum_colPerm_ite (y₀ x : Fin r → Fin w → Bool) :
    (∑ σ : Equiv.Perm (Fin w), if Sym.colPerm y₀ σ = x then (1 : ℝ) else 0) =
      (w.factorial : ℝ) * arrW (hist y₀) x := by
  rw [Sym.sum_colPerm, arrW]
  split_ifs
  · rw [mul_one_div]; rfl
  · rw [mul_zero]

/-- Two lists are equal iff all their entries are. -/
theorem eq_iff_entry_eq {E : Type*} {w : E → ℕ} {x y : LInp r w} :
    x = y ↔ ∀ e, entry x e = entry y e := by
  constructor
  · rintro rfl e; rfl
  · intro h
    funext p c
    exact congrFun (congrFun (h c.1) p) c.2

end Sim

namespace P1

variable {k m d n : ℕ}

/-- **Averaging over the column permutations of a fixed matrix is the uniform arrangement of its
histogram**: `Σ_σ g(σ y₀) = w! · 𝔼_{x ∼ arr(hist y₀)} g(x)`. -/
theorem sum_colPerm_eq_sum_arrW {r w : ℕ} (y₀ : Fin r → Fin w → Bool)
    (g : (Fin r → Fin w → Bool) → ℝ) :
    ∑ σ : Equiv.Perm (Fin w), g (Sym.colPerm y₀ σ) =
      (w.factorial : ℝ) * ∑ x, arrW (hist y₀) x * g x := by
  rw [Sim.sum_comp_eq_sum_count, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Sim.sum_colPerm_ite, mul_assoc]

/-- **Splitting a uniform arrangement along a fixed partition of its columns** ([She13] Claim 4.16,
Step I): a uniform arrangement of `h₁ + h₂` is a uniformly permuted concatenation of independent
uniform arrangements of `h₁` and `h₂`. -/
theorem sum_arrW_add {r w₁ w₂ : ℕ} {h₁ h₂ : Col r → ℕ} (hs₁ : size h₁ = w₁)
    (hs₂ : size h₂ = w₂) (g : (Fin r → Fin (w₁ + w₂) → Bool) → ℝ) :
    ((w₁ + w₂).factorial : ℝ) * ∑ x, arrW (h₁ + h₂) x * g x =
      ∑ σ : Equiv.Perm (Fin (w₁ + w₂)), ∑ y₁, ∑ y₂,
        arrW h₁ y₁ * arrW h₂ y₂ * g (Sym.colPerm (concat y₁ y₂) σ) := by
  set L := ((w₁ + w₂).factorial : ℝ) * ∑ x, arrW (h₁ + h₂) x * g x
  have h : ∀ (y₁ : Fin r → Fin w₁ → Bool) (y₂ : Fin r → Fin w₂ → Bool),
      arrW h₁ y₁ * arrW h₂ y₂ * ∑ σ, g (Sym.colPerm (concat y₁ y₂) σ) =
        arrW h₁ y₁ * arrW h₂ y₂ * L := by
    intro y₁ y₂
    by_cases hy₁ : hist y₁ = h₁
    · by_cases hy₂ : hist y₂ = h₂
      · rw [sum_colPerm_eq_sum_arrW, hist_concat, hy₁, hy₂]
      · rw [arrW_eq_zero hy₂, mul_zero, zero_mul, zero_mul]
    · rw [arrW_eq_zero hy₁, zero_mul, zero_mul, zero_mul]
  symm
  calc ∑ σ : Equiv.Perm (Fin (w₁ + w₂)), ∑ y₁, ∑ y₂,
        arrW h₁ y₁ * arrW h₂ y₂ * g (Sym.colPerm (concat y₁ y₂) σ)
      = ∑ y₁, ∑ y₂, arrW h₁ y₁ * arrW h₂ y₂ * ∑ σ, g (Sym.colPerm (concat y₁ y₂) σ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = ∑ y₁, ∑ y₂, arrW h₁ y₁ * arrW h₂ y₂ * L :=
        Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => h y₁ y₂
    _ = (∑ y₁, arrW h₁ y₁) * (∑ y₂, arrW h₂ y₂) * L := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    _ = L := by rw [sum_arrW, sum_arrW]; simp [hs₁, hs₂]

/-- **`σ · x`**, an independent column permutation of every entry of a list: column `u` of entry
`e` of `listPerm σ x` is column `σ e u` of entry `e` of `x` (as `Sym.colPerm`). -/
def listPerm {E : Type*} {r : ℕ} {w : E → ℕ} (σ : ∀ e, Equiv.Perm (Fin (w e)))
    (x : LInp r w) : LInp r w :=
  fun p c => x p ⟨c.1, σ c.1 c.2⟩

theorem listPerm_def {E : Type*} {r : ℕ} {w : E → ℕ} (σ : ∀ e, Equiv.Perm (Fin (w e)))
    (x : LInp r w) : listPerm σ x = fun p c => x p ⟨c.1, σ c.1 c.2⟩ :=
  rfl

/-- **`𝔼_σ g(σ · x₀)` is the expectation of `g` under independent uniform arrangements of the
entries' histograms.** -/
theorem sum_listPerm_eq_sum_listArrW {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    {w : E → ℕ} (x₀ : LInp r w) (g : LInp r w → ℝ) :
    ∑ σ : (∀ e, Equiv.Perm (Fin (w e))), g (listPerm σ x₀) =
      (∏ e, ((w e).factorial : ℝ)) * ∑ x, listArrW (fun e => hist (entry x₀ e)) x * g x := by
  have hcount : ∀ x : LInp r w,
      (∑ σ : (∀ e, Equiv.Perm (Fin (w e))), if listPerm σ x₀ = x then (1 : ℝ) else 0) =
        (∏ e, ((w e).factorial : ℝ)) * listArrW (fun e => hist (entry x₀ e)) x := by
    intro x
    have h1 : ∀ σ : (∀ e, Equiv.Perm (Fin (w e))), (if listPerm σ x₀ = x then (1 : ℝ) else 0) =
        ∏ e, if Sym.colPerm (entry x₀ e) (σ e) = entry x e then (1 : ℝ) else 0 := by
      intro σ
      rw [Finset.prod_boole]
      simp only [Finset.mem_univ, true_implies]
      exact if_congr Sim.eq_iff_entry_eq rfl rfl
    rw [Finset.sum_congr rfl fun σ _ => h1 σ,
      ← Fintype.prod_sum (fun e (τ : Equiv.Perm (Fin (w e))) =>
        if Sym.colPerm (entry x₀ e) τ = entry x e then (1 : ℝ) else 0)]
    simp only [Sim.sum_colPerm_ite, Finset.prod_mul_distrib, listArrW]
  rw [Sim.sum_comp_eq_sum_count, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hcount, mul_assoc]

/-- **[She13] Proposition 4.14, in one lemma**: if the signed weight `fY` is the push-forward of
`fX` under a random (weights `π`) row-wise map `G`, every cylinder-intersection correlation of
`fY` is bounded by the largest one of `fX`. -/
theorem abs_sum_indicator_le_of_pushforward {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {R : Type*} [Fintype R] (π : R → ℝ) (hπ : ∀ r, 0 ≤ π r) (hπ1 : ∑ r, π r ≤ 1)
    (G : R → ∀ i, X i → Y i) (fX : (∀ i, X i) → ℝ) (fY : (∀ i, Y i) → ℝ)
    (hY : ∀ y, fY y = ∑ r, π r * ∑ x, if (fun i => G r i (x i)) = y then fX x else 0)
    {B : ℝ} (hB : ∀ C : Set (∀ i, X i), IsCylIntersection C → |∑ x, C.indicator fX x| ≤ B)
    (C : Set (∀ i, Y i)) (hC : IsCylIntersection C) :
    |∑ y, C.indicator fY y| ≤ B := by
  classical
  set Φ : R → (∀ i, X i) → (∀ i, Y i) := fun r x i => G r i (x i)
  have key : ∑ y, C.indicator fY y = ∑ r, π r * ∑ x, (Φ r ⁻¹' C).indicator fX x := by
    have h1 : ∀ y, C.indicator fY y =
        ∑ r, π r * ∑ x, if Φ r x = y then C.indicator (fun _ => fX x) y else 0 := by
      intro y
      by_cases hy : y ∈ C
      · simp only [Set.indicator_of_mem hy, hY]
        rfl
      · simp [Set.indicator_of_notMem hy]
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_ite_eq]
    simp only [Set.indicator, Set.mem_preimage]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB Set.univ isCylIntersection_univ)
  rw [key]
  calc |∑ r, π r * ∑ x, (Φ r ⁻¹' C).indicator fX x|
      ≤ ∑ r, |π r * ∑ x, (Φ r ⁻¹' C).indicator fX x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, π r * B := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul, abs_of_nonneg (hπ r)]
        exact mul_le_mul_of_nonneg_left
          (hB _ (isCylIntersection_preimage_rowwise (G r) hC)) (hπ r)
    _ = (∑ r, π r) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hπ1 hB0
    _ = B := one_mul B

/-! ### The Cauchy–Schwarz step of Lemma 4.15 -/

/-- Rows `0, …, r − 1` of an `(r+1)`-row input (`[A; a]` from `[A; a; a']`); equal to `view₁` by
`rfl` when the columns are `Fin N`. -/
def rowsA {r : ℕ} {C : Type*} (X : Fin (r + 1) → C → Bool) : Fin r → C → Bool :=
  fun p => X p.castSucc

theorem rowsA_def {r : ℕ} {C : Type*} (X : Fin (r + 1) → C → Bool) :
    rowsA X = fun p => X p.castSucc :=
  rfl

/-- Rows `0, …, r − 2` and `r` (`[A; a']`); equal to `view₂` by `rfl` on `Fin N`. -/
def rowsB {r : ℕ} {C : Type*} (X : Fin (r + 1) → C → Bool) : Fin r → C → Bool :=
  fun p => if p.val + 1 = r then X (Fin.last r) else X p.castSucc

theorem rowsB_def {r : ℕ} {C : Type*} (X : Fin (r + 1) → C → Bool) :
    rowsB X = fun p => if p.val + 1 = r then X (Fin.last r) else X p.castSucc :=
  rfl

end P1

namespace Sim

open P1

variable {k : ℕ}

/-- `y` (rows `0, …, k − 2`) with the row `b` appended as row `k − 1`. -/
def appendRow {C : Type*} (y : Fin (k - 1) → C → Bool) (b : C → Bool) : Fin k → C → Bool :=
  fun p => if h : p.val < k - 1 then y ⟨p.val, h⟩ else b

theorem appendRow_def {C : Type*} (y : Fin (k - 1) → C → Bool) (b : C → Bool) :
    appendRow y b = fun p : Fin k => if h : p.val < k - 1 then y ⟨p.val, h⟩ else b :=
  rfl

/-- `[A; a]` of `[A; a; a']`. -/
theorem rowsA_glue {C : Type*} (y : Fin (k - 1) → C → Bool) (a a' : C → Bool) :
    rowsA (glue y a a') = appendRow y a := by
  funext p
  simp only [rowsA, glue, appendRow, Fin.val_castSucc]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact absurd (by have := p.isLt; omega) h2

/-- `[A; a']` of `[A; a; a']`. -/
theorem rowsB_glue {C : Type*} (y : Fin (k - 1) → C → Bool) (a a' : C → Bool) :
    rowsB (glue y a a') = appendRow y a' := by
  funext p
  simp only [rowsB, glue, appendRow, Fin.val_castSucc, Fin.val_last]
  split_ifs <;> first | rfl | omega

/-- If `y, y'` agree off row `j`, then `appendRow y b` and `appendRow y' b` agree off row `j`. -/
theorem appendRow_eq_of_ne {C : Type*} (b : C → Bool) (j : Fin (k - 1))
    {y y' : Fin (k - 1) → C → Bool} (hyy' : ∀ j', j' ≠ j → y j' = y' j') (i : Fin k)
    (hi : i ≠ ⟨j.val, by omega⟩) : appendRow y b i = appendRow y' b i := by
  simp only [appendRow]
  split_ifs with h
  · exact hyy' _ fun hj => hi (Fin.ext (by rw [← hj]))
  · rfl

end Sim

namespace P1

variable {k m d n : ℕ}

/-- **The Cauchy–Schwarz step of [She13] Lemma 4.15**: a `k`-dimensional cylinder intersection is
`S ∩ χ'` with `S` independent of the last row (player `k − 1`'s cylinder), and
`{[A; a; a'] | [A; a] ∈ χ' ∧ [A; a'] ∈ χ'}` is a `(k−1)`-dimensional cylinder intersection for
every fixed value of the last two rows. -/
theorem exists_cylSlices_split {C : Type*} (hk : 1 ≤ k) {χ : Set (Fin k → C → Bool)}
    (hχ : IsCylIntersection χ) :
    ∃ S χ' : Set (Fin k → C → Bool), IsCylinder (⟨k - 1, by omega⟩ : Fin k) S ∧ χ = S ∩ χ' ∧
      IsCylSlices {X : Fin (k + 1) → C → Bool | rowsA X ∈ χ' ∧ rowsB X ∈ χ'} := by
  obtain ⟨T, hT, rfl⟩ := hχ
  set i₀ : Fin k := ⟨k - 1, by omega⟩ with hi₀
  have hlt : ∀ i : Fin k, i ≠ i₀ → i.val < k - 1 := fun i hi => by
    have h1 := i.isLt
    have h2 : i.val ≠ k - 1 := fun h => hi (Fin.ext h)
    omega
  refine ⟨T i₀, {x | ∀ i, i ≠ i₀ → x ∈ T i}, hT i₀, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨h i₀, fun i _ => h i⟩
    · rintro ⟨h0, h⟩ i
      by_cases hi : i = i₀
      · rw [hi]; exact h0
      · exact h i hi
  · intro a a'
    refine ⟨fun j => {y | Sim.appendRow y a ∈ T ⟨j.val, by omega⟩ ∧
      Sim.appendRow y a' ∈ T ⟨j.val, by omega⟩}, fun j y y' hyy' => ?_, ?_⟩
    · exact and_congr (hT _ _ _ (Sim.appendRow_eq_of_ne a j hyy'))
        (hT _ _ _ (Sim.appendRow_eq_of_ne a' j hyy'))
    · ext y
      simp only [Set.mem_iInter]
      change (rowsA (glue y a a') ∈ _ ∧ rowsB (glue y a a') ∈ _) ↔ _
      rw [Sim.rowsA_glue, Sim.rowsB_glue]
      constructor
      · rintro ⟨h1, h2⟩ j
        have hj : (⟨j.val, by omega⟩ : Fin k) ≠ i₀ := fun h => by
          have := congrArg Fin.val h
          simp only [hi₀] at this
          omega
        exact ⟨h1 _ hj, h2 _ hj⟩
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · exact (h ⟨i.val, hlt i hi⟩).1
        · exact (h ⟨i.val, hlt i hi⟩).2

/-! ### `enc` on matrices -/

/-- **[She13]'s `enc` on matrices** (p. 46), for any number `r` of rows: entry `inl a` is the `A`
of the pair at `a`; entry `inr (q, false)` is the concatenation `[B_{q.fst} B_{q.snd}]` (width
`2 · bLen k m`, via a cast of `bLen k m + bLen k m`); entry `inr (q, true)` is
`[B̄_{q.fst} B_{q.snd}]`, where only `B_{q.fst}` has its first row complemented (`matBar`), cast
likewise. -/
def encMat (k m : ℕ) {r : ℕ} (Z : Fin n → Finset (Fin d → Bool))
    (x : AIdx Z → (Fin r → Fin (gammaLen k (2 * m)) → Bool) × (Fin r → Fin (bLen k m) → Bool)) :
    LInp r (encWidth k m Z) :=
  fun p c => match c with
    | ⟨.inl a, u⟩ => (x a).1 p u
    | ⟨.inr (q, false), u⟩ =>
      concat (x q.fst).2 (x q.snd).2 p (Fin.cast (two_mul (bLen k m)) u)
    | ⟨.inr (q, true), u⟩ =>
      concat (matBar (x q.fst).2) (x q.snd).2 p (Fin.cast (two_mul (bLen k m)) u)

theorem encMat_def (k m : ℕ) {r : ℕ} (Z : Fin n → Finset (Fin d → Bool))
    (x : AIdx Z → (Fin r → Fin (gammaLen k (2 * m)) → Bool) × (Fin r → Fin (bLen k m) → Bool)) :
    encMat k m Z x = fun p c => match c with
      | ⟨.inl a, u⟩ => (x a).1 p u
      | ⟨.inr (q, false), u⟩ =>
        concat (x q.fst).2 (x q.snd).2 p (Fin.cast (two_mul (bLen k m)) u)
      | ⟨.inr (q, true), u⟩ =>
        concat (matBar (x q.fst).2) (x q.snd).2 p (Fin.cast (two_mul (bLen k m)) u) :=
  rfl

theorem hist_entry_encMat (k m : ℕ) {r : ℕ} (Z : Fin n → Finset (Fin d → Bool))
    (x : AIdx Z → (Fin r → Fin (gammaLen k (2 * m)) → Bool) × (Fin r → Fin (bLen k m) → Bool))
    (e : EIdx Z) :
    hist (entry (encMat k m Z x) e) = encH Z (fun a => hist (x a).1) (fun a => hist (x a).2) e := by
  rcases e with a | ⟨q, _ | _⟩
  · rfl
  · exact (Sim.hist_cast (concat (x q.fst).2 (x q.snd).2) (two_mul (bLen k m))).trans
      (hist_concat _ _)
  · exact (Sim.hist_cast (concat (matBar (x q.fst).2) (x q.snd).2) (two_mul (bLen k m))).trans
      ((hist_concat _ _).trans (congrArg (· + hist (x q.snd).2) (hist_matBar _)))

/-- **`enc` commutes with selecting rows**, provided row `0` goes to row `0` (the bar complements
row `0`). -/
theorem encMat_rowSel (k m : ℕ) {r r' : ℕ} (Z : Fin n → Finset (Fin d → Bool))
    (f : Fin r' → Fin r) (hf : ∀ p, p.val = 0 ↔ (f p).val = 0)
    (x : AIdx Z → (Fin r → Fin (gammaLen k (2 * m)) → Bool) × (Fin r → Fin (bLen k m) → Bool)) :
    encMat k m Z (fun a => (fun p => (x a).1 (f p), fun p => (x a).2 (f p))) =
      fun p => encMat k m Z x (f p) := by
  funext p c
  rcases c with ⟨a | ⟨q, _ | _⟩, u⟩
  · rfl
  · rfl
  · simp only [encMat, concat, matBar_def, hf p]

/-! ### `corr` as an expectation over `μ_{k,m}` samples -/

/-- **`corr` as an expectation over i.i.d. `μ_{k,m}` samples** ([She13]'s definition of
`Γ(k, m, d, Z)`, p. 47): the bridge from the histogram form of `corr` to matrices. -/
theorem corr_eq_sum_mu (hk : 1 ≤ k) (Z : Fin n → Finset (Fin d → Bool))
    (C : Set (LInp k (encWidth k m Z))) :
    corr k m d Z C = ∑ x : AIdx Z → MuSpace k m, (∏ a, mu k m (x a) * disjSign (x a).1) *
      ∑ y, C.indicator (listArrW (encH Z (fun a => hist (x a).1) (fun a => hist (x a).2))) y := by
  set W : Bool → MuSpace k m → ℝ :=
    fun β z => arrW (gammaHist k (2 * m) β) z.1 * arrW (bHist k m β) z.2 with hW
  set S : (AIdx Z → MuSpace k m) → ℝ := fun x =>
    ∑ y, C.indicator (listArrW (encH Z (fun a => hist (x a).1) (fun a => hist (x a).2))) y
    with hS
  set S' : (AIdx Z → Bool) → ℝ := fun b => ∑ y, C.indicator (listArrW (encHist k m Z b)) y
    with hS'
  have hmu : ∀ z : MuSpace k m, mu k m z * disjSign z.1 = ∑ β : Bool, bitSign β / 2 * W β z := by
    intro z
    rw [mu, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases h : hist z.1 = gammaHist k (2 * m) β
    · rw [disjSign_of_hist h]
      simp only [hW, bitSign]
      ring
    · simp only [hW, arrW_eq_zero h]
      ring
  have hSb : ∀ (b : AIdx Z → Bool) (x : AIdx Z → MuSpace k m),
      (∏ a, W (b a) (x a)) * S x = (∏ a, W (b a) (x a)) * S' b := by
    intro b x
    by_cases hx : ∀ a, hist (x a).1 = gammaHist k (2 * m) (b a) ∧ hist (x a).2 = bHist k m (b a)
    · have h1 : (fun a => hist (x a).1) = fun a => gammaHist k (2 * m) (b a) :=
        funext fun a => (hx a).1
      have h2 : (fun a => hist (x a).2) = fun a => bHist k m (b a) := funext fun a => (hx a).2
      simp only [hS, hS', h1, h2, encHist]
    · push Not at hx
      obtain ⟨a, ha⟩ := hx
      have h0 : W (b a) (x a) = 0 := by
        by_cases h1 : hist (x a).1 = gammaHist k (2 * m) (b a)
        · simp only [hW, arrW_eq_zero (ha h1), mul_zero]
        · simp only [hW, arrW_eq_zero h1, zero_mul]
      rw [Finset.prod_eq_zero (Finset.mem_univ a) h0, zero_mul, zero_mul]
  have hW1 : ∀ β : Bool, ∑ z : MuSpace k m, W β z = 1 := by
    intro β
    rw [Fintype.sum_prod_type]
    simp only [hW, ← Finset.mul_sum, sum_arrW, size_gammaHist hk,
      size_bHist hk, ite_true, mul_one]
  have hW2 : ∀ b : AIdx Z → Bool, ∑ x : AIdx Z → MuSpace k m, ∏ a, W (b a) (x a) = 1 := by
    intro b
    rw [← Fintype.prod_sum (fun a z => W (b a) z)]
    simp only [hW1, Finset.prod_const_one]
  symm
  calc ∑ x : AIdx Z → MuSpace k m, (∏ a, mu k m (x a) * disjSign (x a).1) * S x
      = ∑ x : AIdx Z → MuSpace k m,
          (∑ b : AIdx Z → Bool, (∏ a, bitSign (b a) / 2) * ∏ a, W (b a) (x a)) * S x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.prod_congr rfl fun a _ => hmu (x a), Fintype.prod_sum]
        simp only [Finset.prod_mul_distrib]
    _ = ∑ b : AIdx Z → Bool, (∏ a, bitSign (b a) / 2) *
          ∑ x : AIdx Z → MuSpace k m, (∏ a, W (b a) (x a)) * S x := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ b : AIdx Z → Bool, (∏ a, bitSign (b a) / 2) * S' b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_congr rfl fun x _ => hSb b x, ← Finset.sum_mul, hW2, one_mul]
    _ = corr k m d Z C := rfl

end P1

/-! ### `enc`: rows and re-permutation -/

namespace Sim

open P1

variable {k m d n : ℕ}

/-- `[A; a]` of an encoded list of `(r+1)`-row pairs is the encoded list of the `[A; a]`. -/
theorem rowsA_encMat (k m : ℕ) {r : ℕ} (Z : Fin n → Finset (Fin d → Bool))
    (x : AIdx Z → (Fin (r + 1) → Fin (gammaLen k (2 * m)) → Bool) ×
      (Fin (r + 1) → Fin (bLen k m) → Bool)) :
    rowsA (encMat k m Z x) = encMat k m Z (fun a => (rowsA (x a).1, rowsA (x a).2)) :=
  (encMat_rowSel k m Z Fin.castSucc (fun _ => Iff.rfl) x).symm

/-- `[A; a']` of an encoded list of `(r+1)`-row pairs is the encoded list of the `[A; a']`, when
`r ≥ 2` (so that row `0`, which the bar complements, is not the replaced row). -/
theorem rowsB_encMat (k m : ℕ) {r : ℕ} (hr : 2 ≤ r) (Z : Fin n → Finset (Fin d → Bool))
    (x : AIdx Z → (Fin (r + 1) → Fin (gammaLen k (2 * m)) → Bool) ×
      (Fin (r + 1) → Fin (bLen k m) → Bool)) :
    rowsB (encMat k m Z x) = encMat k m Z (fun a => (rowsB (x a).1, rowsB (x a).2)) := by
  set f : Fin r → Fin (r + 1) := fun p => if p.val + 1 = r then Fin.last r else p.castSucc
    with hf
  have hrows : ∀ {N : ℕ} (X : Fin (r + 1) → Fin N → Bool), rowsB X = fun p => X (f p) := by
    intro N X
    funext p
    simp only [rowsB, hf]
    split_ifs <;> rfl
  have hf0 : ∀ p, p.val = 0 ↔ (f p).val = 0 := by
    intro p
    simp only [hf]
    split_ifs with h
    · simp only [Fin.val_last]; omega
    · simp only [Fin.val_castSucc]
  have h1 : rowsB (encMat k m Z x) = fun p => encMat k m Z x (f p) := by
    funext p
    simp only [rowsB, hf]
    split_ifs <;> rfl
  rw [h1, ← encMat_rowSel k m Z f hf0 x]
  simp only [hrows]

/-- **`σ · enc` for fixed pairs** ([She13] §4.3): re-permuting every entry of the encoded list of
fixed pairs gives independent uniform arrangements of the entry histograms
(`P1.sum_listPerm_eq_sum_listArrW` with `P1.hist_entry_encMat`). -/
theorem sum_listPerm_encMat (k m : ℕ) {r : ℕ} (Z : Fin n → Finset (Fin d → Bool))
    (x : AIdx Z → (Fin r → Fin (gammaLen k (2 * m)) → Bool) × (Fin r → Fin (bLen k m) → Bool))
    (g : LInp r (encWidth k m Z) → ℝ) :
    ∑ σ : (∀ e, Equiv.Perm (Fin (encWidth k m Z e))), g (listPerm σ (encMat k m Z x)) =
      (∏ e, ((encWidth k m Z e).factorial : ℝ)) *
        ∑ y, listArrW (encH Z (fun a => hist (x a).1) (fun a => hist (x a).2)) y * g y := by
  rw [sum_listPerm_eq_sum_listArrW]
  simp only [hist_entry_encMat]

/-- **`corr` is [She13]'s formula** (p. 47):
`𝔼_{(A,B) ∼ μ^{⊗}} 𝔼_σ χ(σ · enc(A, B)) ∏ DISJ(A)`, with `enc = P1.encMat` and `σ` uniform over
independent column permutations of the entries. -/
theorem corr_eq_sum_mu_listPerm (hk : 1 ≤ k) (Z : Fin n → Finset (Fin d → Bool))
    (C : Set (LInp k (encWidth k m Z))) :
    P1.corr k m d Z C = ∑ x : AIdx Z → MuSpace k m, (∏ a, mu k m (x a) * disjSign (x a).1) *
      ((1 / ∏ e, ((encWidth k m Z e).factorial : ℝ)) *
        ∑ σ : (∀ e, Equiv.Perm (Fin (encWidth k m Z e))),
          C.indicator (fun _ => (1 : ℝ)) (listPerm σ (encMat k m Z x))) := by
  have hN : (0 : ℝ) < ∏ e, ((encWidth k m Z e).factorial : ℝ) :=
    Finset.prod_pos fun e _ => by exact_mod_cast Nat.factorial_pos _
  rw [corr_eq_sum_mu hk]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [sum_listPerm_encMat, ← mul_assoc, one_div_mul_cancel hN.ne', one_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ C
  · simp only [Set.indicator_of_mem hy, mul_one]
  · simp only [Set.indicator_of_notMem hy, mul_zero]

end Sim

/-! ### Row-wise maps and Proposition 4.14 for maps of inputs -/

namespace Sim

open P1

/-- A map of player-major inputs is **row-wise** if row `p` of the image depends only on row `p`
of the argument: `Φ x p = Φ (fun _ => x p) p`. -/
def IsRowwise {ι α β : Type*} (Φ : (ι → α) → (ι → β)) : Prop :=
  ∀ x p, Φ (fun _ => x p) p = Φ x p

theorem IsRowwise_def {ι α β : Type*} (Φ : (ι → α) → (ι → β)) :
    IsRowwise Φ = ∀ x p, Φ (fun _ => x p) p = Φ x p :=
  rfl

/-- Preimages of cylinder intersections under row-wise maps are cylinder intersections. -/
theorem IsRowwise.isCylIntersection_preimage {ι α β : Type*} {Φ : (ι → α) → (ι → β)}
    (hΦ : IsRowwise Φ) {C : Set (ι → β)} (hC : IsCylIntersection C) :
    IsCylIntersection (Φ ⁻¹' C) := by
  have h := isCylIntersection_preimage_rowwise (X := fun _ => α) (Y := fun _ => β)
    (fun p a => Φ (fun _ => a) p) hC
  have hfun : (fun x p => Φ (fun _ => x p) p) = Φ := funext fun x => funext fun p => hΦ x p
  rw [hfun] at h
  exact h

theorem IsRowwise.comp {ι α β γ : Type*} {Φ₁ : (ι → α) → (ι → β)} {Φ₂ : (ι → β) → (ι → γ)}
    (h₁ : IsRowwise Φ₁) (h₂ : IsRowwise Φ₂) : IsRowwise (Φ₂ ∘ Φ₁) := by
  intro x p
  simp only [Function.comp]
  rw [← h₂ (Φ₁ (fun _ => x p)) p, h₁ x p, h₂ (Φ₁ x) p]

/-- **[She13] Proposition 4.14 for random row-wise maps of inputs**
(`P1.abs_sum_indicator_le_of_pushforward` with `G ρ p a = Φ ρ (fun _ => a) p`): if `fY` is the
push-forward of `fX` under the row-wise maps `Φ ρ` with weights `π ρ`, every
cylinder-intersection sum of `fY` is bounded by any bound on those of `fX`. -/
theorem abs_sum_indicator_le_of_pushforward_rowwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {R : Type*} [Fintype R] (π : R → ℝ)
    (hπ : ∀ ρ, 0 ≤ π ρ) (hπ1 : ∑ ρ, π ρ ≤ 1) (Φ : R → (ι → α) → (ι → β))
    (hΦ : ∀ ρ, IsRowwise (Φ ρ)) (fX : (ι → α) → ℝ) (fY : (ι → β) → ℝ)
    (hY : ∀ y, fY y = ∑ ρ, π ρ * ∑ x, if Φ ρ x = y then fX x else 0) {B : ℝ}
    (hB : ∀ C : Set (ι → α), IsCylIntersection C → |∑ x, C.indicator fX x| ≤ B)
    (C : Set (ι → β)) (hC : IsCylIntersection C) : |∑ y, C.indicator fY y| ≤ B := by
  have hfun : ∀ ρ x, (fun p => Φ ρ (fun _ => x p) p) = Φ ρ x := fun ρ x => funext (hΦ ρ x)
  refine abs_sum_indicator_le_of_pushforward (X := fun _ => α) (Y := fun _ => β) π hπ hπ1
    (fun ρ p a => Φ ρ (fun _ => a) p) fX fY (fun y => ?_) hB C hC
  rw [hY y]
  simp only [hfun]

end Sim

/-! ### Row-wise building blocks ([She13] Definition 4.13) -/

namespace Sim

open P1

variable {E E' : Type*} {r : ℕ}

/-- **Selecting, duplicating and reordering entries and columns** along a map `φ` of column
indices: column `c` of the output is column `φ c` of the input. -/
def colMap {w : E → ℕ} {w' : E' → ℕ} (φ : LCol w' → LCol w) (x : LInp r w) : LInp r w' :=
  fun p c => x p (φ c)

theorem colMap_def {w : E → ℕ} {w' : E' → ℕ} (φ : LCol w' → LCol w) (x : LInp r w) :
    colMap φ x = fun p c => x p (φ c) :=
  rfl

theorem isCylIntersection_preimage_colMap {w : E → ℕ} {w' : E' → ℕ} (φ : LCol w' → LCol w)
    {C : Set (LInp r w')} (hC : IsCylIntersection C) : IsCylIntersection (colMap φ ⁻¹' C) :=
  isCylIntersection_preimage_rowwise (fun (_ : Fin r) (row : LCol w → Bool) c => row (φ c)) hC

/-- **Copying or filling**: column `c` of the output is column `c'` of the input if
`φ c = some c'`, and the fixed bit `A p c` if `φ c = none`. With `φ` the inclusion of the old
entries, this appends fixed entries. -/
def colMapFill {w : E → ℕ} {w' : E' → ℕ} (φ : LCol w' → Option (LCol w)) (A : LInp r w')
    (x : LInp r w) : LInp r w' :=
  fun p c => (φ c).elim (A p c) (x p)

theorem colMapFill_def {w : E → ℕ} {w' : E' → ℕ} (φ : LCol w' → Option (LCol w))
    (A : LInp r w') (x : LInp r w) : colMapFill φ A x = fun p c => (φ c).elim (A p c) (x p) :=
  rfl

theorem isCylIntersection_preimage_colMapFill {w : E → ℕ} {w' : E' → ℕ}
    (φ : LCol w' → Option (LCol w)) (A : LInp r w') {C : Set (LInp r w')}
    (hC : IsCylIntersection C) : IsCylIntersection (colMapFill φ A ⁻¹' C) :=
  isCylIntersection_preimage_rowwise
    (fun (p : Fin r) (row : LCol w → Bool) c => (φ c).elim (A p c) row) hC

/-- **Appending fixed columns** `F e` to every entry `e`: entry `e` of the output is
`[x_e F_e]`. -/
def appendCols {w W : E → ℕ} (F : ∀ e, Fin r → Fin (W e) → Bool) (x : LInp r w) :
    LInp r (fun e => w e + W e) :=
  fun p c => Fin.append (fun u => x p ⟨c.1, u⟩) (F c.1 p) c.2

theorem appendCols_def {w W : E → ℕ} (F : ∀ e, Fin r → Fin (W e) → Bool) (x : LInp r w) :
    appendCols F x = fun p c => Fin.append (fun u => x p ⟨c.1, u⟩) (F c.1 p) c.2 :=
  rfl

theorem isCylIntersection_preimage_appendCols {w W : E → ℕ} (F : ∀ e, Fin r → Fin (W e) → Bool)
    {C : Set (LInp r (fun e => w e + W e))} (hC : IsCylIntersection C) :
    IsCylIntersection (appendCols (w := w) F ⁻¹' C) :=
  isCylIntersection_preimage_rowwise
    (fun (p : Fin r) (row : LCol w → Bool) (c : LCol fun e => w e + W e) =>
      Fin.append (fun u => row ⟨c.1, u⟩) (F c.1 p) c.2) hC

theorem entry_appendCols {w W : E → ℕ} (F : ∀ e, Fin r → Fin (W e) → Bool) (x : LInp r w)
    (e : E) : entry (appendCols F x) e = concat (entry x e) (F e) :=
  rfl

theorem hist_entry_appendCols {w W : E → ℕ} (F : ∀ e, Fin r → Fin (W e) → Bool) (x : LInp r w)
    (e : E) : hist (entry (appendCols F x) e) = hist (entry x e) + hist (F e) :=
  hist_concat (entry x e) (F e)

/-- **Relabeling the widths** along equalities `w₂ e = w₁ e` (a special case of `colMap`). -/
def castCols {w₁ w₂ : E → ℕ} (hw : ∀ e, w₂ e = w₁ e) (x : LInp r w₁) : LInp r w₂ :=
  fun p c => x p ⟨c.1, Fin.cast (hw c.1) c.2⟩

theorem castCols_def {w₁ w₂ : E → ℕ} (hw : ∀ e, w₂ e = w₁ e) (x : LInp r w₁) :
    castCols hw x = fun p c => x p ⟨c.1, Fin.cast (hw c.1) c.2⟩ :=
  rfl

theorem castCols_eq_colMap {w₁ w₂ : E → ℕ} (hw : ∀ e, w₂ e = w₁ e) (x : LInp r w₁) :
    castCols hw x = colMap (fun c => ⟨c.1, Fin.cast (hw c.1) c.2⟩) x :=
  rfl

theorem isCylIntersection_preimage_castCols {w₁ w₂ : E → ℕ} (hw : ∀ e, w₂ e = w₁ e)
    {C : Set (LInp r w₂)} (hC : IsCylIntersection C) :
    IsCylIntersection (castCols (r := r) hw ⁻¹' C) :=
  isCylIntersection_preimage_colMap _ hC

theorem hist_entry_castCols {w₁ w₂ : E → ℕ} (hw : ∀ e, w₂ e = w₁ e) (x : LInp r w₁) (e : E) :
    hist (entry (castCols hw x) e) = hist (entry x e) :=
  hist_cast (entry x e) (hw e)

/-- **Adding a fixed list** `A` (entrywise exclusive or). -/
def listXor {w : E → ℕ} (A : LInp r w) (x : LInp r w) : LInp r w :=
  fun p c => xor (x p c) (A p c)

theorem listXor_def {w : E → ℕ} (A : LInp r w) (x : LInp r w) :
    listXor A x = fun p c => xor (x p c) (A p c) :=
  rfl

theorem isCylIntersection_preimage_listXor {w : E → ℕ} (A : LInp r w) {C : Set (LInp r w)}
    (hC : IsCylIntersection C) : IsCylIntersection (listXor A ⁻¹' C) :=
  isCylIntersection_preimage_rowwise
    (fun (p : Fin r) (row : LCol w → Bool) c => xor (row c) (A p c)) hC

/-- **Complementing row `0` of the chosen entries** (`s e = true`), i.e. `matBar` on them; the
special case of `listXor` with `A` the indicator of row `0` of the chosen entries. -/
def barEntries {w : E → ℕ} (s : E → Bool) (x : LInp r w) : LInp r w :=
  fun p c => if s c.1 = true ∧ p.val = 0 then !x p c else x p c

theorem barEntries_def {w : E → ℕ} (s : E → Bool) (x : LInp r w) :
    barEntries s x = fun p c => if s c.1 = true ∧ p.val = 0 then !x p c else x p c :=
  rfl

theorem isCylIntersection_preimage_barEntries {w : E → ℕ} (s : E → Bool) {C : Set (LInp r w)}
    (hC : IsCylIntersection C) : IsCylIntersection (barEntries s ⁻¹' C) :=
  isCylIntersection_preimage_rowwise
    (fun (p : Fin r) (row : LCol w → Bool) (c : LCol w) =>
      if s c.1 = true ∧ p.val = 0 then !row c else row c) hC

theorem entry_barEntries {w : E → ℕ} (s : E → Bool) (x : LInp r w) (e : E) :
    entry (barEntries s x) e = if s e = true then matBar (entry x e) else entry x e := by
  funext p u
  cases h : s e <;> simp [barEntries, entry, matBar, h]

theorem hist_entry_barEntries {w : E → ℕ} (s : E → Bool) (x : LInp r w) (e : E) :
    hist (entry (barEntries s x) e) =
      if s e = true then barH (hist (entry x e)) else hist (entry x e) := by
  rw [entry_barEntries]
  split_ifs
  · exact hist_matBar _
  · rfl

/-- **Permuting columns** (`P1.listPerm`, for a fixed `σ`) is row-wise. -/
theorem isCylIntersection_preimage_listPerm {w : E → ℕ} (σ : ∀ e, Equiv.Perm (Fin (w e)))
    {C : Set (LInp r w)} (hC : IsCylIntersection C) : IsCylIntersection (listPerm σ ⁻¹' C) :=
  isCylIntersection_preimage_rowwise
    (fun (_ : Fin r) (row : LCol w → Bool) (c : LCol w) => row ⟨c.1, σ c.1 c.2⟩) hC

theorem entry_listPerm {w : E → ℕ} (σ : ∀ e, Equiv.Perm (Fin (w e))) (x : LInp r w) (e : E) :
    entry (listPerm σ x) e = Sym.colPerm (entry x e) (σ e) :=
  rfl

theorem hist_entry_listPerm {w : E → ℕ} (σ : ∀ e, Equiv.Perm (Fin (w e))) (x : LInp r w)
    (e : E) : hist (entry (listPerm σ x) e) = hist (entry x e) :=
  Sym.hist_colPerm (entry x e) (σ e)

/-- **Concatenating two lists entrywise**: entry `e` is `[x₁_e x₂_e]` (row-wise in the pair). -/
def listConcat {w₁ w₂ : E → ℕ} (x₁ : LInp r w₁) (x₂ : LInp r w₂) :
    LInp r (fun e => w₁ e + w₂ e) :=
  fun p c => Fin.append (fun u => x₁ p ⟨c.1, u⟩) (fun u => x₂ p ⟨c.1, u⟩) c.2

theorem listConcat_def {w₁ w₂ : E → ℕ} (x₁ : LInp r w₁) (x₂ : LInp r w₂) :
    listConcat x₁ x₂ =
      fun p c => Fin.append (fun u => x₁ p ⟨c.1, u⟩) (fun u => x₂ p ⟨c.1, u⟩) c.2 :=
  rfl

theorem hist_entry_listConcat {w₁ w₂ : E → ℕ} (x₁ : LInp r w₁) (x₂ : LInp r w₂) (e : E) :
    hist (entry (listConcat x₁ x₂) e) = hist (entry x₁ e) + hist (entry x₂ e) :=
  hist_concat (entry x₁ e) (entry x₂ e)

/-- The building blocks are row-wise (`IsRowwise`), so they compose and can be fed to
`Sim.abs_sum_indicator_le_of_pushforward_rowwise`. -/
theorem isRowwise_colMap {w : E → ℕ} {w' : E' → ℕ} (φ : LCol w' → LCol w) :
    IsRowwise (colMap (r := r) φ) :=
  fun _ _ => rfl

theorem isRowwise_colMapFill {w : E → ℕ} {w' : E' → ℕ} (φ : LCol w' → Option (LCol w))
    (A : LInp r w') : IsRowwise (colMapFill φ A) :=
  fun _ _ => rfl

theorem isRowwise_appendCols {w W : E → ℕ} (F : ∀ e, Fin r → Fin (W e) → Bool) :
    IsRowwise (appendCols (w := w) F) :=
  fun _ _ => rfl

theorem isRowwise_castCols {w₁ w₂ : E → ℕ} (hw : ∀ e, w₂ e = w₁ e) :
    IsRowwise (castCols (r := r) hw) :=
  fun _ _ => rfl

theorem isRowwise_listXor {w : E → ℕ} (A : LInp r w) : IsRowwise (listXor A) :=
  fun _ _ => rfl

theorem isRowwise_barEntries {w : E → ℕ} (s : E → Bool) :
    IsRowwise (barEntries (r := r) (w := w) s) :=
  fun _ _ => rfl

theorem isRowwise_listPerm {w : E → ℕ} (σ : ∀ e, Equiv.Perm (Fin (w e))) :
    IsRowwise (listPerm (r := r) σ) :=
  fun _ _ => rfl

/-- `[A; a]` commutes with re-permuting the entries. -/
theorem rowsA_listPerm {w : E → ℕ} (σ : ∀ e, Equiv.Perm (Fin (w e))) (X : LInp (r + 1) w) :
    rowsA (listPerm σ X) = listPerm σ (rowsA X) :=
  rfl

/-- `[A; a']` commutes with re-permuting the entries. -/
theorem rowsB_listPerm {w : E → ℕ} (σ : ∀ e, Equiv.Perm (Fin (w e))) (X : LInp (r + 1) w) :
    rowsB (listPerm σ X) = listPerm σ (rowsB X) := by
  funext p c
  show rowsB (listPerm σ X) p c = rowsB X p ⟨c.1, σ c.1 c.2⟩
  by_cases h : p.val + 1 = r
  · simp only [rowsB, h, ↓reduceIte]
    rfl
  · simp only [rowsB, h, ↓reduceIte]
    rfl

/-! ### Splitting uniform arrangements of lists ([She13] Claim 4.16, Step I) -/

/-- On the support of `listArrW h`, every entry has its prescribed histogram. -/
theorem hist_entry_of_listArrW_ne_zero [Fintype E] {w : E → ℕ} {h : E → Col r → ℕ}
    {x : LInp r w} (hx : listArrW h x ≠ 0) (e : E) : hist (entry x e) = h e := by
  by_contra hne
  exact hx (Finset.prod_eq_zero (Finset.mem_univ e) (arrW_eq_zero hne))

/-- **Re-permuting a weighted family of lists** whose entries have the fixed histograms `H` (on
the support of the weights): the result is the family's total weight times the independent
uniform arrangements of `H`. -/
theorem sum_mul_sum_listPerm [Fintype E] [DecidableEq E] {w : E → ℕ} {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (x₀ : Ω → LInp r w) (H : E → Col r → ℕ)
    (hH : ∀ ω, μ ω ≠ 0 → ∀ e, hist (entry (x₀ ω) e) = H e) (g : LInp r w → ℝ) :
    ∑ ω, μ ω * ∑ σ : (∀ e, Equiv.Perm (Fin (w e))), g (listPerm σ (x₀ ω)) =
      (∑ ω, μ ω) * ((∏ e, ((w e).factorial : ℝ)) * ∑ y, listArrW H y * g y) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : μ ω = 0
  · rw [h, zero_mul, zero_mul]
  · rw [sum_listPerm_eq_sum_listArrW, show (fun e => hist (entry (x₀ ω) e)) = H from
      funext (hH ω h)]

/-- **Splitting a list of uniform arrangements, fixed second parts** (the list form of
`P1.sum_arrW_add` with a fixed arrangement of `h₂`): independent uniform arrangements of
`h e + hist (F e)` are, up to the relabeling `w₂ e = w₁ e + W e`, the uniformly permuted lists
`[x_e F_e]` with `x` drawn from independent uniform arrangements of `h`. -/
theorem sum_listArrW_append [Fintype E] [DecidableEq E] {w₁ W w₂ : E → ℕ}
    (hw : ∀ e, w₂ e = w₁ e + W e) {h : E → Col r → ℕ} (hs : ∀ e, size (h e) = w₁ e)
    (F : ∀ e, Fin r → Fin (W e) → Bool) (g : LInp r w₂ → ℝ) :
    (∏ e, ((w₂ e).factorial : ℝ)) * ∑ y, listArrW (fun e => h e + hist (F e)) y * g y =
      ∑ σ : (∀ e, Equiv.Perm (Fin (w₂ e))), ∑ x, listArrW h x *
        g (listPerm σ (castCols hw (appendCols F x))) := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [sum_mul_sum_listPerm (listArrW h) (fun x => castCols hw (appendCols F x))
    (fun e => h e + hist (F e)) (fun x hx e => ?_) g, sum_listArrW hs, one_mul]
  rw [hist_entry_castCols, hist_entry_appendCols, hist_entry_of_listArrW_ne_zero hx e]

/-- **Splitting a list of uniform arrangements** (the list form of `P1.sum_arrW_add`):
independent uniform arrangements of `h₁ e + h₂ e` are, up to the relabeling
`w e = w₁ e + w₂ e`, the uniformly permuted entrywise concatenations of independent uniform
arrangements of `h₁` and of `h₂`. -/
theorem sum_listArrW_add [Fintype E] [DecidableEq E] {w₁ w₂ w : E → ℕ}
    (hw : ∀ e, w e = w₁ e + w₂ e) {h₁ h₂ : E → Col r → ℕ} (hs₁ : ∀ e, size (h₁ e) = w₁ e)
    (hs₂ : ∀ e, size (h₂ e) = w₂ e) (g : LInp r w → ℝ) :
    (∏ e, ((w e).factorial : ℝ)) * ∑ y, listArrW (h₁ + h₂) y * g y =
      ∑ σ : (∀ e, Equiv.Perm (Fin (w e))), ∑ x₁, ∑ x₂, listArrW h₁ x₁ * listArrW h₂ x₂ *
        g (listPerm σ (castCols hw (listConcat x₁ x₂))) := by
  have hμ : ∑ ω : LInp r w₁ × LInp r w₂, listArrW h₁ ω.1 * listArrW h₂ ω.2 = 1 := by
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, sum_listArrW hs₁, sum_listArrW hs₂, one_mul]
  have key := sum_mul_sum_listPerm (fun ω : LInp r w₁ × LInp r w₂ =>
      listArrW h₁ ω.1 * listArrW h₂ ω.2) (fun ω => castCols hw (listConcat ω.1 ω.2)) (h₁ + h₂)
    (fun ω hω e => by
      have h1 : listArrW h₁ ω.1 ≠ 0 := left_ne_zero_of_mul hω
      have h2 : listArrW h₂ ω.2 ≠ 0 := right_ne_zero_of_mul hω
      rw [hist_entry_castCols, hist_entry_listConcat, hist_entry_of_listArrW_ne_zero h1 e,
        hist_entry_of_listArrW_ne_zero h2 e]
      rfl) g
  rw [hμ, one_mul, Fintype.sum_prod_type] at key
  rw [← key]
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]

/-- `sum_listArrW_append` pointwise: the weight of `y` under independent uniform arrangements of
`h e + hist (F e)` is the average over `σ` of the weight of the `x` with
`σ · [x F] = y`. -/
theorem listArrW_append_eq [Fintype E] [DecidableEq E] {w₁ W w₂ : E → ℕ}
    (hw : ∀ e, w₂ e = w₁ e + W e) {h : E → Col r → ℕ} (hs : ∀ e, size (h e) = w₁ e)
    (F : ∀ e, Fin r → Fin (W e) → Bool) (y : LInp r w₂) :
    listArrW (fun e => h e + hist (F e)) y =
      ∑ σ : (∀ e, Equiv.Perm (Fin (w₂ e))), (1 / ∏ e, ((w₂ e).factorial : ℝ)) *
        ∑ x, if listPerm σ (castCols hw (appendCols F x)) = y then listArrW h x else 0 := by
  have hN : (0 : ℝ) < ∏ e, ((w₂ e).factorial : ℝ) :=
    Finset.prod_pos fun e _ => by exact_mod_cast Nat.factorial_pos _
  have key := sum_listArrW_append hw hs F (fun y' => if y' = y then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  rw [← Finset.mul_sum, ← key]
  field_simp

end Sim

end CommunicationComplexity.NOF.DisjRand
