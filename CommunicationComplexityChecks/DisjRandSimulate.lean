import CommunicationComplexity

/-!
# Sanity checks for the simulation layer (Stage 8 of `NOF_DISJ_RAND_PLAN.md`)

These examples test `NOF/DisjRand/Simulate.lean` and `NOF/DisjRand/GammaMono.lean`:

* **uniform column permutations**: `P1.sum_colPerm_eq_sum_arrW` at `r = 1`, `w = 2` on the matrix
  `[1 0]` with `g` testing the first column (`Σ_σ g(σ y₀) = 1` by `decide`, hence
  `Σ_x arrW (hist y₀) x · g x = 1/2`, matched with the direct count `|arrSet| = 2`), and
  `P1.sum_arrW_add` at `w₁ = w₂ = 1` (`[1]` and `[0]`) with the same `g`;
* **the row-wise building blocks** on concrete lists (one or two entries, by `decide` or `rfl`):
  reordering, duplicating and dropping entries and selecting columns (`Sim.colMap`), appending a
  fixed entry (`Sim.colMapFill`), appending fixed columns (`Sim.appendCols`), adding a fixed list
  (`Sim.listXor`), complementing row `0` of one entry (`Sim.barEntries`), permuting columns
  (`P1.listPerm`); and each preimage lemma on a concrete cylinder intersection;
* **Proposition 4.14** (`P1.abs_sum_indicator_le_of_pushforward`): the hypotheses are satisfiable
  (two row-wise maps, the identity and negation, with weights `1/2`; `B = Σ |fX|`); a composite of
  building blocks is `Sim.IsRowwise` and a row swap is not; the row-wise form
  `Sim.abs_sum_indicator_le_of_pushforward_rowwise` with two maps;
* **the Cauchy–Schwarz step** (`P1.exists_cylSlices_split`) at `k = 2` on the concrete cylinder
  intersection `{x | x₀ = 1, x₁ = 1}` (the slices are `1`-dimensional, so `∅` or everything),
  and at `k = 1` (the slices are everything);
* `P1.rowsA X = P1.view₁ X` and `P1.rowsB X = P1.view₂ X` by `rfl` on `Fin N` columns;
* **`enc`**: at `d = 1`, `Z = {0, 1}` (one pair of neighbours, in both orders), `k = 2`, `m = 0`,
  the histograms of the three kinds of entries (`P1.hist_entry_encMat`), checked against a direct
  computation (`decide`); `P1.encMat_rowSel` for the row selection `(0, 1, 1)`, and a row swap
  violates its hypothesis;
* **the bar is on `B_{t,z}` only** ([She13] p. 46 (iii)): at `k = 2`, `m = 1`, `Z = {0, 1}` and
  samples of positive `μ_{2,1}`-weight, the entry `[B̄_0 B_1]` of `encMat` has `3` all-ones columns
  and histogram `barH (bHist 2 1 b) + bHist 2 1 b'` (`= encHist`), which differs from
  `barH (bHist 2 1 b + bHist 2 1 b')` (`2` all-ones columns);
* **`corr`** as an expectation over `μ` samples (`P1.corr_eq_sum_mu`) at `k = 2`, and [She13]'s
  formula with `σ · encMat` (`Sim.corr_eq_sum_mu_listPerm`);
* **`Gamma_antitone`**: `Γ(k, m+1, d, ℓ) ≤ Γ(k, m, d, ℓ)`, `Γ(k, m, d, ℓ) ≤ Γ(k, 0, d, ℓ)`, and the
  conclusion at the empty list (`Γ = 1` on both sides).
-/

namespace CommunicationComplexityChecks.DisjRandSimulate

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjRand
  CommunicationComplexity.NOF.DisjRand.P1 Finset

/-! ### Uniform column permutations -/

/-- The `1 × 2` matrix `[1 0]`. -/
def y10 : Fin 1 → Fin 2 → Bool := fun _ u => decide (u = 0)

/-- `g` tests whether the first column is `1`. -/
noncomputable def gFirst (x : Fin 1 → Fin 2 → Bool) : ℝ := if x 0 0 = true then 1 else 0

/-- Of the two column permutations of `[1 0]`, one keeps a `1` in the first column. -/
theorem sum_gFirst_colPerm : ∑ σ : Equiv.Perm (Fin 2), gFirst (Sym.colPerm y10 σ) = 1 := by
  simp only [gFirst]
  rw [Finset.sum_boole]
  have h : (univ.filter fun σ : Equiv.Perm (Fin 2) => Sym.colPerm y10 σ 0 0 = true).card = 1 := by
    decide
  rw [h, Nat.cast_one]

/-- `sum_colPerm_eq_sum_arrW` turns the count into the expectation under the uniform arrangement:
`Pr[first column = 1] = 1/2`. -/
example : ∑ x, arrW (hist y10) x * gFirst x = 1 / 2 := by
  have h := sum_colPerm_eq_sum_arrW y10 gFirst
  rw [sum_gFirst_colPerm] at h
  norm_num at h
  linarith

/-- The direct count: `[1 0]` has two arrangements, `[1 0]` and `[0 1]`. -/
example : (arrSet 2 (hist y10)).card = 2 := by decide

/-- `sum_arrW_add` at `w₁ = w₂ = 1`: `[1 0]` split as `[1]` and `[0]`. The left side is
`2! · 1/2 = 1`. -/
example : ∑ σ : Equiv.Perm (Fin (1 + 1)), ∑ y₁ : Fin 1 → Fin 1 → Bool, ∑ y₂ : Fin 1 → Fin 1 → Bool,
    arrW (hist (fun _ _ => true : Fin 1 → Fin 1 → Bool)) y₁ *
      arrW (hist (fun _ _ => false : Fin 1 → Fin 1 → Bool)) y₂ *
        gFirst (Sym.colPerm (concat y₁ y₂) σ) = 1 := by
  rw [← sum_arrW_add (sum_hist _) (sum_hist _)]
  have hh : hist (fun _ _ => true : Fin 1 → Fin 1 → Bool) +
      hist (fun _ _ => false : Fin 1 → Fin 1 → Bool) = hist y10 := by decide
  have h := sum_colPerm_eq_sum_arrW y10 gFirst
  rw [sum_gFirst_colPerm] at h
  rw [hh]
  exact h.symm

/-! ### The row-wise building blocks on concrete lists -/

/-- A list of two `2 × 2` matrices: entry `e`, row `p`, column `u` is `p + e = u`. -/
def xc : LInp 2 (fun _ : Fin 2 => 2) := fun p c => decide (p.val + c.1.val = c.2.val)

/-- Reordering the two entries. -/
def φswap : LCol (fun _ : Fin 2 => 2) → LCol (fun _ : Fin 2 => 2) := fun c => ⟨c.1.rev, c.2⟩

example : entry (Sim.colMap φswap xc) 0 = entry xc 1 ∧
    entry (Sim.colMap φswap xc) 1 = entry xc 0 := ⟨rfl, rfl⟩

example : Sim.colMap φswap xc 0 ⟨0, 1⟩ = true ∧ Sim.colMap φswap xc 0 ⟨1, 1⟩ = false := by
  decide

/-- Duplicating entry `0` of a one-entry list. -/
example : entry (Sim.colMap (fun c : LCol (fun _ : Fin 2 => 2) => (⟨0, c.2⟩ :
    LCol (fun _ : Fin 1 => 2))) (fun p c => xc p ⟨0, c.2⟩)) 1 = entry xc 0 := rfl

/-- Dropping entry `0`. -/
example : entry (Sim.colMap (fun c : LCol (fun _ : Fin 1 => 2) => (⟨1, c.2⟩ :
    LCol (fun _ : Fin 2 => 2))) xc) 0 = entry xc 1 := rfl

/-- Selecting column `0` of every entry, three times. -/
example : Sim.colMap (fun c : LCol (fun _ : Fin 2 => 3) => (⟨c.1, 0⟩ :
    LCol (fun _ : Fin 2 => 2))) xc = fun p c => xc p ⟨c.1, 0⟩ := rfl

/-- Appending a fixed all-ones entry to a one-entry list (`colMapFill`). -/
example : entry (Sim.colMapFill (fun c : LCol (fun _ : Fin 2 => 2) =>
      if c.1 = 0 then some (⟨0, c.2⟩ : LCol (fun _ : Fin 1 => 2)) else none)
      (fun _ _ => true) (fun p c => xc p ⟨0, c.2⟩)) 1 = (fun _ _ => true) ∧
    entry (Sim.colMapFill (fun c : LCol (fun _ : Fin 2 => 2) =>
      if c.1 = 0 then some (⟨0, c.2⟩ : LCol (fun _ : Fin 1 => 2)) else none)
      (fun _ _ => true) (fun p c => xc p ⟨0, c.2⟩)) 0 = entry xc 0 := by
  decide

/-- Appending one fixed all-ones column to both entries. -/
example : Sim.appendCols (W := fun _ => 1) (fun _ _ _ => true) xc 1 ⟨0, 2⟩ = true ∧
    Sim.appendCols (W := fun _ => 1) (fun _ _ _ => true) xc 1 ⟨0, 1⟩ = xc 1 ⟨0, 1⟩ := by
  decide

example : entry (Sim.appendCols (W := fun _ => 1) (fun _ _ _ => true) xc) 1 =
    concat (entry xc 1) (fun _ _ => true) := rfl

/-- Adding the all-ones list complements everything. -/
example : Sim.listXor (fun _ _ => true) xc = fun p c => !xc p c := by decide

/-- Complementing row `0` of entry `1` only. -/
example : entry (Sim.barEntries (fun e => decide (e = 1)) xc) 1 = matBar (entry xc 1) ∧
    entry (Sim.barEntries (fun e => decide (e = 1)) xc) 0 = entry xc 0 := by
  decide

example : Sim.barEntries (fun e => decide (e = 1)) xc 0 ⟨1, 1⟩ = !xc 0 ⟨1, 1⟩ ∧
    Sim.barEntries (fun e => decide (e = 1)) xc 1 ⟨1, 1⟩ = xc 1 ⟨1, 1⟩ := by
  decide

/-- Swapping the two columns of every entry. -/
example : listPerm (fun _ => Equiv.swap 0 1) xc 0 ⟨0, 0⟩ = xc 0 ⟨0, 1⟩ ∧
    listPerm (fun _ => Equiv.swap 0 1) xc 1 ⟨1, 1⟩ = xc 1 ⟨1, 0⟩ := by
  decide

/-- A two-player set `{x | P (x 0) ∧ Q (x 1)}` is a cylinder intersection. -/
theorem isCylIntersection_two {X : Type*} (P Q : X → Prop) :
    IsCylIntersection {x : Fin 2 → X | P (x 0) ∧ Q (x 1)} := by
  refine ⟨fun i => if i = 0 then {x | Q (x 1)} else {x | P (x 0)}, fun i x y hxy => ?_, ?_⟩
  · fin_cases i
    · show Q (x 1) ↔ Q (y 1)
      rw [hxy 1 (by decide)]
    · show P (x 0) ↔ P (y 0)
      rw [hxy 0 (by decide)]
  · ext x
    simp only [Set.mem_iInter]
    constructor
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact h1
      · exact h0
    · intro h
      exact ⟨h 1, h 0⟩

/-- A concrete cylinder intersection of two-entry lists. -/
def Cc : Set (LInp 2 (fun _ : Fin 2 => 2)) := {x | x 0 ⟨0, 0⟩ = true ∧ x 1 ⟨1, 0⟩ = false}

theorem isCylIntersection_Cc : IsCylIntersection Cc :=
  isCylIntersection_two (fun r : LCol (fun _ : Fin 2 => 2) → Bool => r ⟨0, 0⟩ = true)
    (fun r => r ⟨1, 0⟩ = false)

example : IsCylIntersection (Sim.colMap φswap ⁻¹' Cc) ∧
    IsCylIntersection (listPerm (fun _ => Equiv.swap 0 1) ⁻¹' Cc) ∧
    IsCylIntersection (Sim.listXor (fun _ _ => true) ⁻¹' Cc) ∧
    IsCylIntersection (Sim.barEntries (fun e => decide (e = 1)) ⁻¹' Cc) ∧
    IsCylIntersection (Sim.colMapFill (w := fun _ : Fin 2 => 2) (fun c => some c)
      (fun _ _ => true) ⁻¹' Cc) :=
  ⟨Sim.isCylIntersection_preimage_colMap _ isCylIntersection_Cc,
    Sim.isCylIntersection_preimage_listPerm _ isCylIntersection_Cc,
    Sim.isCylIntersection_preimage_listXor _ isCylIntersection_Cc,
    Sim.isCylIntersection_preimage_barEntries _ isCylIntersection_Cc,
    Sim.isCylIntersection_preimage_colMapFill _ _ isCylIntersection_Cc⟩

example : IsCylIntersection (Sim.appendCols (w := fun _ : Fin 2 => 1) (W := fun _ => 1)
    (fun _ _ _ => true) ⁻¹' Cc) :=
  Sim.isCylIntersection_preimage_appendCols _ isCylIntersection_Cc

/-! ### Proposition 4.14 -/

/-- The hypotheses of `abs_sum_indicator_le_of_pushforward` are satisfiable: two row-wise maps
(identity and negation of every row), each with weight `1/2`, and the trivial bound
`B = Σ |fX|`. -/
example (fX : (Fin 2 → Bool) → ℝ) (C : Set (Fin 2 → Bool)) (hC : IsCylIntersection C) :
    |∑ y, C.indicator (fun y => ∑ r : Bool, (1 / 2 : ℝ) * ∑ x,
      if (fun i => (if r then x i else !x i)) = y then fX x else 0) y| ≤ ∑ x, |fX x| :=
  abs_sum_indicator_le_of_pushforward (X := fun _ => Bool) (Y := fun _ => Bool)
    (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => by norm_num) (by norm_num)
    (fun r _ b => if r then b else !b) fX _ (fun _ => rfl)
    (fun C' _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => by
      by_cases hx : x ∈ C'
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg _)) C hC

/-- Row-wise maps of inputs: a composite of building blocks is row-wise, and swapping the two rows
is not. -/
example : Sim.IsRowwise (Sim.barEntries (fun e => decide (e = 1)) ∘
    listPerm (fun _ => Equiv.swap 0 1) ∘ Sim.colMap φswap : LInp 2 (fun _ : Fin 2 => 2) → _) :=
  ((Sim.isRowwise_colMap φswap).comp (Sim.isRowwise_listPerm _)).comp
    (Sim.isRowwise_barEntries _)

example : ¬ Sim.IsRowwise (fun x : Fin 2 → Bool => fun p => x p.rev) :=
  fun h => absurd (h (fun i => decide (i = 0)) 0) (by decide)

/-- `abs_sum_indicator_le_of_pushforward_rowwise` with the two row-wise maps identity and
"complement row `0` of entry `1`", each with weight `1/2`. -/
example (fX : LInp 2 (fun _ : Fin 2 => 2) → ℝ) {B : ℝ}
    (hB : ∀ C, IsCylIntersection C → |∑ x, C.indicator fX x| ≤ B)
    (C : Set (LInp 2 (fun _ : Fin 2 => 2))) (hC : IsCylIntersection C) :
    |∑ y, C.indicator (fun y => ∑ r : Bool, (1 / 2 : ℝ) * ∑ x,
      if Sim.barEntries (fun e => r && decide (e = 1)) x = y then fX x else 0) y| ≤ B :=
  Sim.abs_sum_indicator_le_of_pushforward_rowwise (fun _ => 1 / 2) (fun _ => by norm_num)
    (by norm_num) (fun r => Sim.barEntries (fun e => r && decide (e = 1)))
    (fun _ => Sim.isRowwise_barEntries _) fX _ (fun _ => rfl) hB C hC

/-! ### The Cauchy–Schwarz step -/

example {N : ℕ} {k : ℕ} (X : Fin (k + 1) → Fin N → Bool) : rowsA X = view₁ X := rfl

example {N : ℕ} {k : ℕ} (X : Fin (k + 1) → Fin N → Bool) : rowsB X = view₂ X := rfl

/-- At `k = 2`: `{x | x₀ = 1 ∧ x₁ = 1}` (one column) splits, and the slices of the doubled
cylinder intersection are `1`-dimensional cylinder intersections, i.e. `∅` or everything. -/
example : ∃ S χ' : Set (Fin 2 → Fin 1 → Bool), IsCylinder (1 : Fin 2) S ∧
    {x : Fin 2 → Fin 1 → Bool | x 0 0 = true ∧ x 1 0 = true} = S ∩ χ' ∧
    ∀ r r' : Fin 1 → Bool,
      {y : Fin 1 → Fin 1 → Bool | glue y r r' ∈ {X | rowsA X ∈ χ' ∧ rowsB X ∈ χ'}} = ∅ ∨
      {y : Fin 1 → Fin 1 → Bool | glue y r r' ∈ {X | rowsA X ∈ χ' ∧ rowsB X ∈ χ'}} =
        Set.univ := by
  obtain ⟨S, χ', hS, hχ, hsl⟩ := exists_cylSlices_split (k := 2) (by norm_num)
    (isCylIntersection_two (fun r : Fin 1 → Bool => r 0 = true) (fun r => r 0 = true))
  exact ⟨S, χ', hS, hχ, fun r r' => isCylIntersection_one (hsl r r')⟩

/-- At `k = 1` the slices are everything (there are no directions left). -/
example (χ : Set (Fin 1 → Fin 3 → Bool)) (hχ : IsCylIntersection χ) :
    ∃ S χ' : Set (Fin 1 → Fin 3 → Bool), IsCylinder (0 : Fin 1) S ∧ χ = S ∩ χ' ∧
      ∀ r r' : Fin 3 → Bool,
        {y : Fin 0 → Fin 3 → Bool | glue y r r' ∈ {X | rowsA X ∈ χ' ∧ rowsB X ∈ χ'}} =
          Set.univ := by
  obtain ⟨S, χ', hS, hχ', hsl⟩ := exists_cylSlices_split (k := 1) le_rfl hχ
  refine ⟨S, χ', hS, hχ', fun r r' => ?_⟩
  obtain ⟨T, _, hT⟩ := hsl r r'
  rw [hT]
  ext y
  simp only [Set.mem_iInter, Set.mem_univ, iff_true]
  intro i
  exact absurd i.isLt (by norm_num)

/-! ### `enc` at `d = 1`, `Z = {0, 1}`, `k = 2`, `m = 0` -/

/-- One instance whose index set is all of `{0,1}^1`: the two points are neighbours. -/
def Z1 : Fin 1 → Finset (Fin 1 → Bool) := fun _ => univ

/-- The point `0`. -/
def a0 : AIdx Z1 := ⟨0, ⟨fun _ => false, mem_univ _⟩⟩

/-- The point `1`. -/
def a1 : AIdx Z1 := ⟨0, ⟨fun _ => true, mem_univ _⟩⟩

/-- The ordered pair of neighbours `(0, 1)`. -/
def q01 : BIdx Z1 := ⟨0, ⟨(a0.2, a1.2), by decide⟩⟩

theorem q01_fst : q01.fst = a0 := rfl

theorem q01_snd : q01.snd = a1 := rfl

/-- Concrete pairs `(A_z, B_z)` of `2`-row matrices (`gammaLen 2 0 = bLen 2 0 = 2`). -/
def pairs :
    AIdx Z1 → (Fin 2 → Fin (gammaLen 2 (2 * 0)) → Bool) × (Fin 2 → Fin (bLen 2 0) → Bool) :=
  fun a => (fun p u => decide (p.val = u.val) || a.2.1 0,
    fun p u => decide (p.val ≤ u.val) && !a.2.1 0)

/-- The three kinds of entries have the histograms of `encH`. -/
example : hist (entry (encMat 2 0 Z1 pairs) (.inl a1)) = hist (pairs a1).1 ∧
    hist (entry (encMat 2 0 Z1 pairs) (.inr (q01, false))) =
      hist (pairs a0).2 + hist (pairs a1).2 ∧
    hist (entry (encMat 2 0 Z1 pairs) (.inr (q01, true))) =
      barH (hist (pairs a0).2) + hist (pairs a1).2 :=
  ⟨hist_entry_encMat 2 0 Z1 pairs _, hist_entry_encMat 2 0 Z1 pairs _,
    hist_entry_encMat 2 0 Z1 pairs _⟩

/-- The same histograms computed directly: `B_0` has rows `[1 1]`, `[0 1]` and `B_1 = 0`, so
`[B_0 B_1]` has the columns `10, 11, 00, 00` (row `0` first), and `[B̄_0 B_1]` (only `B_0` barred)
has `00, 01, 00, 00`. -/
example : hist (entry (encMat 2 0 Z1 pairs) (.inr (q01, false))) ![true, true] = 1 ∧
    hist (entry (encMat 2 0 Z1 pairs) (.inr (q01, false))) ![true, false] = 1 ∧
    hist (entry (encMat 2 0 Z1 pairs) (.inr (q01, false))) ![false, false] = 2 ∧
    hist (entry (encMat 2 0 Z1 pairs) (.inr (q01, true))) ![false, false] = 3 ∧
    hist (entry (encMat 2 0 Z1 pairs) (.inr (q01, true))) ![false, true] = 1 ∧
    hist (entry (encMat 2 0 Z1 pairs) (.inr (q01, true))) ![true, false] = 0 := by
  decide

/-- The `A` entry at `z = 1` is `A_1`, which is all ones: two columns `11`. -/
example : hist (entry (encMat 2 0 Z1 pairs) (.inl a1)) ![true, true] = 2 := by
  decide

/-- The row selection `f = (0, 1, 1)` (row `0` stays row `0`, row `1` is duplicated) satisfies the
hypothesis of `encMat_rowSel`, so `enc` commutes with it. -/
example : encMat 2 0 Z1 (fun a => (fun p => (pairs a).1 ((![0, 1, 1] : Fin 3 → Fin 2) p),
      fun p => (pairs a).2 ((![0, 1, 1] : Fin 3 → Fin 2) p))) =
    fun p => encMat 2 0 Z1 pairs ((![0, 1, 1] : Fin 3 → Fin 2) p) :=
  encMat_rowSel 2 0 Z1 ![0, 1, 1] (by decide) pairs

/-- Swapping the two rows moves row `0`, so it violates the hypothesis of `encMat_rowSel` (the
bar would move to row `1`). -/
example : ¬ ∀ p : Fin 2, p.val = 0 ↔ (Fin.rev p).val = 0 := by decide

/-! ### The bar is on `B_{t,z}` only ([She13] p. 46 (iii)), at `k = 2`, `m = 1` -/

/-- An `A` on the support of `μ_{2,1}` with `M = T_2`: histogram `T_2 + 2 H'_2`. -/
def Apos : Fin 2 → Fin (gammaLen 2 (2 * 1)) → Bool := fun p u =>
  if u.val < 3 then false else if u.val < 5 then decide (p = 0)
  else if u.val < 7 then decide (p = 1) else true

/-- A `B` on the support of `μ_{2,1}` with `M = T_2`: histogram `T_2 + H_2`. -/
def Bpos : Fin 2 → Fin (bLen 2 1) → Bool := fun p u =>
  if u.val < 2 then false else if u.val = 2 then decide (p = 0)
  else if u.val = 3 then decide (p = 1) else true

theorem hist_Apos : hist Apos = gammaHist 2 (2 * 1) true := by decide

theorem hist_Bpos : hist Bpos = bHist 2 1 true := by decide

/-- `(Apos, Bpos)` has positive `μ_{2,1}`-weight. -/
theorem mu_pos : 0 < mu 2 1 (Apos, Bpos) := by
  have hpos : ∀ {w : ℕ} {h : Col 2 → ℕ} {y : Fin 2 → Fin w → Bool}, hist y = h → 0 < arrW h y := by
    intro w h y hy
    have hc : (0 : ℝ) < ((arrSet w h).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨y, mem_arrSet.mpr hy⟩
    rw [arrW, ite_eq_left hy]
    exact div_pos zero_lt_one hc
  simp only [mu, Fintype.sum_bool]
  exact add_pos_of_pos_of_nonneg
    (div_pos (mul_pos (hpos hist_Apos) (hpos hist_Bpos)) (by norm_num))
    (div_nonneg (mul_nonneg (arrW_nonneg _ _) (arrW_nonneg _ _)) (by norm_num))

/-- The barred entry `[B̄_0 B_1]` of `enc` at these samples has `3` all-ones columns. -/
example :
    hist (entry (encMat 2 1 Z1 (fun _ => (Apos, Bpos))) (.inr (q01, true))) (allOnes 2) = 3 := by
  decide

/-- Its histogram is `barH (bHist 2 1 b_0) + bHist 2 1 b_1` (here `b_0 = b_1 = true`), as given by
`encHist`, and it differs from `barH (bHist 2 1 b_0 + bHist 2 1 b_1)`, which has `2` all-ones
columns: complementing the whole concatenation would give a different distribution. -/
example : hist (entry (encMat 2 1 Z1 (fun _ => (Apos, Bpos))) (.inr (q01, true))) =
      encHist 2 1 Z1 (fun _ => true) (.inr (q01, true)) ∧
    encHist 2 1 Z1 (fun _ => true) (.inr (q01, true)) =
      barH (bHist 2 1 true) + bHist 2 1 true ∧
    barH (bHist 2 1 true) + bHist 2 1 true ≠ barH (bHist 2 1 true + bHist 2 1 true) := by
  refine ⟨?_, rfl, fun h => ?_⟩
  · rw [hist_entry_encMat]
    simp only [encHist, encH, hist_Bpos]
  · have h1 := congrFun h (allOnes 2)
    have h2 : (barH (bHist 2 1 true) + bHist 2 1 true) (allOnes 2) = 3 := by decide
    have h3 : barH (bHist 2 1 true + bHist 2 1 true) (allOnes 2) = 2 := by decide
    omega

/-! ### `corr` as an expectation over `μ` samples -/

example (C : Set (LInp 2 (encWidth 2 1 Z1))) :
    corr 2 1 1 Z1 C = ∑ x : AIdx Z1 → MuSpace 2 1, (∏ a, mu 2 1 (x a) * disjSign (x a).1) *
      ∑ y, C.indicator (listArrW (encH Z1 (fun a => hist (x a).1) (fun a => hist (x a).2))) y :=
  corr_eq_sum_mu (by norm_num) Z1 C

example (C : Set (LInp 2 (encWidth 2 1 Z1))) :
    corr 2 1 1 Z1 C = ∑ x : AIdx Z1 → MuSpace 2 1, (∏ a, mu 2 1 (x a) * disjSign (x a).1) *
      ((1 / ∏ e, ((encWidth 2 1 Z1 e).factorial : ℝ)) *
        ∑ σ : (∀ e, Equiv.Perm (Fin (encWidth 2 1 Z1 e))),
          C.indicator (fun _ => (1 : ℝ)) (listPerm σ (encMat 2 1 Z1 x))) :=
  Sim.corr_eq_sum_mu_listPerm (by norm_num) Z1 C

/-! ### `Gamma_antitone` -/

example (m d n : ℕ) (ℓ : Fin n → ℕ) : Gamma 2 (m + 1) d ℓ ≤ Gamma 2 m d ℓ :=
  Gamma_antitone (by norm_num) (Nat.le_succ m) ℓ

example (k m d n : ℕ) (hk : 1 ≤ k) (ℓ : Fin n → ℕ) : Gamma k m d ℓ ≤ Gamma k 0 d ℓ :=
  Gamma_antitone hk (Nat.zero_le m) ℓ

/-- On the empty list both sides are `1`. -/
example (m d n : ℕ) :
    Gamma 3 (m + 5) d (fun _ : Fin n => 0) = Gamma 3 m d (fun _ : Fin n => 0) ∧
      Gamma 3 (m + 5) d (fun _ : Fin n => 0) ≤ Gamma 3 m d (fun _ : Fin n => 0) :=
  ⟨by rw [Gamma_zero, Gamma_zero], Gamma_antitone (by norm_num) (by omega) _⟩

example (k m₁ m₂ d n : ℕ) (hk : 1 ≤ k) (h : m₁ ≤ m₂) (Z : Fin n → Finset (Fin d → Bool)) :
    gammaZ k m₂ d Z ≤ gammaZ k m₁ d Z :=
  Sim.gammaZ_antitone hk h Z

end CommunicationComplexityChecks.DisjRandSimulate
