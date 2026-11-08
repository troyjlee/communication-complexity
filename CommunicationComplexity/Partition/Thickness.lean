import CommunicationComplexity.Partition.Interfaces

/-!
# The Thickness Lemma

This file proves `thicknessLemma : ThicknessLemma`, Lemma 6 of Göös, Pitassi and Watson,
*Deterministic Communication vs. Partition Number*, in the cardinality form pinned in
`Partition/Interfaces.lean`: if `AvgDeg_i(A_I) ≥ d > 0` for every `i ∈ I`, then some `A' ⊆ A` is
`d / (2 |I|)`-thick on `I` and has `|A_I| ≤ 2 |A'_I|`.

## Route (`PARTITION_PLAN.md` §2.3)

This is the paper's Algorithm 2, with its termination count turned into a potential. Let
`n = |I|`, `τ = d / (2n)` and `S(A') = ∑_{i ∈ I} |A'_{I∖{i}}|` (`Thick.potential`).

* **Claim** (`Thick.exists_thick_subset`). For every `τ`, every `A'` contains a `τ`-thick `A''`
  with `S(A'') ≤ S(A')` and `|A'_I| ≤ |A''_I| + τ (S(A') − S(A''))`. The proof is by strong
  induction on `S(A')`. If `A'` is thick, take `A'' = A'`. Otherwise some `i ∈ I` and `x ∈ A'`
  have `|fiberVals I i A' x| < τ`; delete the right node `r = x|_{I∖{i}}`, i.e. pass to
  `A'₁ = {x' ∈ A' | x'|_{I∖{i}} ≠ r}` (`Thick.deleteNode`). Then
  - `|A'_I| = |A'₁_I| + |fiberVals I i A' x|` (`Thick.card_proj_eq_card_proj_deleteNode_add`):
    the points of `A'_I` over `r` are `r[i ↦ a]` for `a ∈ fiberVals I i A' x`
    (`Thick.card_proj_filter_eq_card_fiberVals`);
  - `S(A'₁) < S(A')` (`Thick.potential_deleteNode_lt`): no projection grows, and `r` leaves
    `A'_{I∖{i}}`.
* **Conclusion.** For `A` nonempty, `|A_{I∖{i}}| > 0`, so `d ≤ avgDeg I i A` says
  `d |A_{I∖{i}}| ≤ |A_I|`, and `d S(A) ≤ n |A_I|`. Applying the claim to `A` gives
  `|A_I| ≤ |A''_I| + τ S(A) ≤ |A''_I| + |A_I| / 2`.

## Degenerate cases

* `I = ∅`: the hypotheses and thickness are vacuous, and `A' = A` (the value `d / (2 · 0)` is
  never used).
* `A = ∅`: `A' = A = ∅` is thick (there is no point to check) and `0 ≤ 2 · 0`. The hypothesis
  `d ≤ avgDeg I i ∅ = 0 / 0` is never used, so no argument relies on `x / 0 = 0`.

The helpers live in the namespace `CommunicationComplexity.Partition.Thick`.
-/

namespace CommunicationComplexity.Partition

namespace Thick

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- The potential `S(A) = ∑_{i ∈ I} |A_{I∖{i}}|` of `PARTITION_PLAN.md` §2.3: the total number
of right nodes of the graphs `Graph_i(A_I)`, `i ∈ I`. -/
def potential (I : Finset ι) (A : Finset (ι → β)) : ℕ :=
  ∑ i ∈ I, (proj (I.erase i) A).card

/-- Deleting the right node `x|_{I∖{i}}` of `Graph_i(A_I)`: the points of `A` that disagree with
`x` somewhere on `I ∖ {i}`. -/
def deleteNode (I : Finset ι) (i : ι) (A : Finset (ι → β)) (x : ι → β) : Finset (ι → β) :=
  A.filter fun x' => restrictTo (I.erase i) x' ≠ restrictTo (I.erase i) x

theorem deleteNode_subset (I : Finset ι) (i : ι) (A : Finset (ι → β)) (x : ι → β) :
    deleteNode I i A x ⊆ A :=
  Finset.filter_subset _ _

omit [Fintype ι] [DecidableEq β] in
/-- A restriction to `J ⊆ I` is determined by the restriction to `I`. -/
theorem restrictTo_eq_of_subset {I J : Finset ι} (hJ : J ⊆ I) {x y : ι → β}
    (h : restrictTo I x = restrictTo I y) : restrictTo J x = restrictTo J y := by
  funext j
  by_cases hj : j ∈ J
  · have := congrFun h j
    simpa [restrictTo, hj, hJ hj] using this
  · simp [restrictTo, hj]

omit [Fintype ι] [DecidableEq β] in
/-- For `i ∈ I`, the restriction to `I` is the restriction to `I ∖ {i}` extended by the value at
`i`. -/
theorem restrictTo_eq_update {I : Finset ι} {i : ι} (hi : i ∈ I) (x : ι → β) :
    restrictTo I x = Function.update (restrictTo (I.erase i) x) i (some (x i)) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [restrictTo, hi]
  · simp [restrictTo, hj]

/-- **The points of `A_I` over a right node.** For `i ∈ I`, the points of `A_I` over the right
node `x|_{I∖{i}}` of `Graph_i(A_I)` are in bijection with its neighbours `fiberVals I i A x`. -/
theorem card_proj_filter_eq_card_fiberVals {I : Finset ι} {i : ι} (hi : i ∈ I)
    (A : Finset (ι → β)) (x : ι → β) :
    (proj I (A.filter fun x' => restrictTo (I.erase i) x' = restrictTo (I.erase i) x)).card =
      (fiberVals I i A x).card := by
  have himage : proj I (A.filter fun x' => restrictTo (I.erase i) x' = restrictTo (I.erase i) x) =
      (fiberVals I i A x).image
        (fun a => Function.update (restrictTo (I.erase i) x) i (some a)) := by
    rw [proj, fiberVals, Finset.image_image]
    apply Finset.image_congr
    intro x' hx'
    rw [Finset.mem_coe, Finset.mem_filter] at hx'
    rw [Function.comp_apply, restrictTo_eq_update hi, hx'.2]
  rw [himage, Finset.card_image_of_injective]
  intro a b h
  have := congrFun h i
  simpa using this

/-- **Deleting a right node removes exactly its edges**: `|A_I| = |A₁_I| + |fiberVals I i A x|`
for `A₁ = deleteNode I i A x` and `i ∈ I`. -/
theorem card_proj_eq_card_proj_deleteNode_add {I : Finset ι} {i : ι} (hi : i ∈ I)
    (A : Finset (ι → β)) (x : ι → β) :
    (proj I A).card = (proj I (deleteNode I i A x)).card + (fiberVals I i A x).card := by
  rw [← card_proj_filter_eq_card_fiberVals hi A x, ← Finset.card_union_of_disjoint]
  · rw [proj, proj, proj, ← Finset.image_union, deleteNode, Finset.union_comm,
      Finset.filter_union_filter_not_eq]
  · rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨y', hy', hyy'⟩ := Finset.mem_image.1 hp'
    rw [deleteNode, Finset.mem_filter] at hy
    rw [Finset.mem_filter] at hy'
    exact hy.2 (hy'.2 ▸ restrictTo_eq_of_subset (Finset.erase_subset i I) hyy').symm

/-- **The potential drops** when a right node `x|_{I∖{i}}` with `x ∈ A`, `i ∈ I` is deleted. -/
theorem potential_deleteNode_lt {I : Finset ι} {i : ι} (hi : i ∈ I) {A : Finset (ι → β)}
    {x : ι → β} (hx : x ∈ A) : potential I (deleteNode I i A x) < potential I A := by
  apply Finset.sum_lt_sum
  · intro j _
    exact Finset.card_le_card (Finset.image_subset_image (deleteNode_subset I i A x))
  · refine ⟨i, hi, Finset.card_lt_card ?_⟩
    rw [proj, proj,
      Finset.ssubset_iff_of_subset (Finset.image_subset_image (deleteNode_subset I i A x))]
    refine ⟨restrictTo (I.erase i) x, Finset.mem_image_of_mem _ hx, ?_⟩
    simp [deleteNode]

/-- **The claim of `PARTITION_PLAN.md` §2.3.** Every `A` contains a `τ`-thick `A'` with
`S(A') ≤ S(A)` and `|A_I| ≤ |A'_I| + τ (S(A) − S(A'))`, i.e. `|A_I| − |A'_I| ≤ τ (S(A) − S(A'))`
in subtraction-free form (the difference `S(A) − S(A')` is taken in `ℝ`). -/
theorem exists_thick_subset (τ : ℝ) (I : Finset ι) (A : Finset (ι → β)) :
    ∃ A' ⊆ A, IsThick τ I A' ∧ potential I A' ≤ potential I A ∧
      ((proj I A).card : ℝ) ≤ (proj I A').card + τ * ((potential I A : ℝ) - potential I A') := by
  obtain ⟨n, hn⟩ : ∃ n, potential I A = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  by_cases hA : IsThick τ I A
  · exact ⟨A, subset_rfl, hA, le_rfl, by simp⟩
  · simp only [IsThick, MinDegGe, not_forall, not_le] at hA
    obtain ⟨i, hi, x, hx, hlt⟩ := hA
    have hpot := potential_deleteNode_lt hi hx
    obtain ⟨A', hsub, hthick, hpot', hcard⟩ := ih _ (hn ▸ hpot) (deleteNode I i A x) rfl
    refine ⟨A', hsub.trans (deleteNode_subset I i A x), hthick, hpot'.trans hpot.le, ?_⟩
    have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
    have hone : (1 : ℝ) ≤ (potential I A : ℝ) - potential I (deleteNode I i A x) := by
      have : ((potential I (deleteNode I i A x) + 1 : ℕ) : ℝ) ≤ potential I A := by
        exact_mod_cast hpot
      push_cast at this
      linarith
    have hstep := mul_le_mul_of_nonneg_left hone hτ.le
    rw [card_proj_eq_card_proj_deleteNode_add hi A x]
    push_cast
    linarith

end Thick

open Thick in
/-- **Lemma 6 (Thickness Lemma)** of Göös–Pitassi–Watson, in the cardinality form of
`ThicknessLemma`: if `AvgDeg_i(A_I) ≥ d > 0` for every `i ∈ I`, then some `A' ⊆ A` is
`d / (2 |I|)`-thick on `I` and has `|A_I| ≤ 2 |A'_I|`. The cases `I = ∅` and `A = ∅` are handled
separately (`A' = A`); see the module docstring. -/
theorem thicknessLemma : ThicknessLemma := by
  intro ι β _ _ _ I A d hd hdeg
  -- `I = ∅`: thickness is vacuous; take `A' = A`.
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact ⟨A, subset_rfl, fun i hi => absurd hi (Finset.notMem_empty i), by omega⟩
  -- `A = ∅`: take `A' = A = ∅`; the hypothesis on `avgDeg I i ∅ = 0 / 0` is not used.
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, subset_rfl, fun _ _ x hx => absurd hx (Finset.notMem_empty x), by omega⟩
  obtain ⟨A', hsub, hthick, -, hcard⟩ := exists_thick_subset (d / (2 * I.card)) I A
  refine ⟨A', hsub, hthick, ?_⟩
  have hn : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  -- `d |A_{I∖{i}}| ≤ |A_I|`, a genuine division since `A_{I∖{i}}` is nonempty.
  have hdeg' : ∀ i ∈ I, d * ((proj (I.erase i) A).card : ℝ) ≤ (proj I A).card := by
    intro i hi
    have hpos : (0 : ℝ) < (proj (I.erase i) A).card := by
      exact_mod_cast (hA.image (restrictTo (I.erase i))).card_pos
    have h := hdeg i hi
    rw [avgDeg, le_div_iff₀ hpos] at h
    exact h
  -- `d S(A) ≤ n |A_I|`.
  have hkey : d * (potential I A : ℝ) ≤ I.card * (proj I A).card := by
    calc d * (potential I A : ℝ) = ∑ i ∈ I, d * ((proj (I.erase i) A).card : ℝ) := by
          rw [potential, Nat.cast_sum, Finset.mul_sum]
      _ ≤ ∑ _i ∈ I, ((proj I A).card : ℝ) := Finset.sum_le_sum hdeg'
      _ = I.card * (proj I A).card := by rw [Finset.sum_const, nsmul_eq_mul]
  -- `τ (S(A) − S(A')) ≤ τ S(A) ≤ |A_I| / 2`.
  have hτ : 0 ≤ d / (2 * I.card) := by positivity
  have hbound : d / (2 * I.card) * ((potential I A : ℝ) - potential I A') ≤
      (proj I A).card / 2 := by
    calc d / (2 * I.card) * ((potential I A : ℝ) - potential I A')
        ≤ d / (2 * I.card) * (potential I A : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (potential I A')]) hτ
      _ = d * (potential I A : ℝ) / (2 * I.card) := by ring
      _ ≤ I.card * (proj I A).card / (2 * I.card) := by gcongr
      _ = (proj I A).card / 2 := by field_simp
  have hreal : ((proj I A).card : ℝ) ≤ 2 * (proj I A').card := by linarith
  exact_mod_cast hreal

end CommunicationComplexity.Partition
