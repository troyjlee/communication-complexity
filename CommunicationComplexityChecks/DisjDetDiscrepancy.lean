import CommunicationComplexity

/-!
# Sanity checks for the block discrepancy bound

These examples test Stage 4 of `NOF_DISJ_DET_PLAN.md` (`NOF/DisjDet/Discrepancy.lean`). Here `p`
is the number of constrained players of `DisjBlockDiscBound` (`Inp p U`); in the induction step
the larger instance has `p + 1` constrained players and the smaller one `p`.

* **The key lemma** (`Disc.fiber_eq_image`) at `p = 1` (the larger instance has the constrained
  players `some 0`, `some 1`), one block `B = Fin 3`, default `false`: `S₀ = {0, 1}`,
  `S₁ = {0, 2}`, free set empty, replacement `s = {1, 2}`. The common element moves from `0` to
  `2` (`Z = 1`), `Q = {0}`, `Q' = {2}`, and `1 ∈ S₀ ∩ s` is not common to the other players, as
  the proof needs. The class, computed from the definitions of `classKey` and `pairs` by
  `decide +kernel` (the kernel evaluates the irreducible `pairs`), has `4` pairs, and so has the
  predicted `validSet B' o` (the free player's bits on `0` and `2`); the key lemma itself gives
  the same count. With `s = {0}` the common element stays (`Z = 0`), there are no new blocks,
  and the class is the single pair.
* **The bound is not vacuous** at `p = 1`, one block of size `2`: for the rectangle "the free
  player's set is empty", `Σ_V 1_C σ = −2`, so the instance of
  `disjBlockDiscBound_of blockPairEstimate` reads `8 ≤ 64`.
* **Edge cases:** `p = 0` with one block of size `1` (`Σ_V σ = 0`, both sides `0`) and with no
  block (both sides `1`, so the bound is an equality); `I` empty at `p = 1` (both sides `1`); an
  empty block (no valid input, both sides `0`).
-/

namespace CommunicationComplexityChecks.DisjDetDiscrepancy

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjDet
  Finset
open scoped BigOperators

/-! ### The key lemma on a concrete instance -/

/-- One block, the whole universe `Fin 3`. -/
def B3 : Unit → Finset (Fin 3) := fun _ => univ

/-- The default: every set empty. -/
def y3 : Inp (1 + 1) (Fin 3) := fun _ _ => false

/-- `S₀ = {0, 1}`, `S₁ = {0, 2}`, free set empty: the common element is `0`. -/
def x3 : Inp (1 + 1) (Fin 3) := fun j u =>
  Option.elim j false fun k => if k = 0 then decide (u ≠ 2) else decide (u ≠ 1)

/-- The replacement `s = {1, 2}`: the common element moves to `2`. -/
def s3 : Fin 3 → Bool := fun u => decide (u ≠ 0)

/-- The replacement `{0}`: the common element stays `0`. -/
def s3' : Fin 3 → Bool := fun u => decide (u = 0)

theorem pairwise_B3 : Pairwise fun i i' => Disjoint (B3 i) (B3 i') :=
  fun i i' h => absurd (Subsingleton.elim i i') h

/-- `(x3, s3)` is a summed pair. -/
theorem mem_pairs_x3 : (x3, s3) ∈ Disc.pairs B3 y3 := by
  decide +kernel

/-- The common element moves (`Z = 1`); `Q = {0}`, `Q' = {2}`, and `1 ∈ S₀ ∩ s`. -/
example : Disc.zPat B3 x3 s3 () = true ∧ Disc.qSet univ (x3 (some 0)) s3 = {0} ∧
    Disc.qSet univ s3 (x3 (some 0)) = {2} ∧ x3 (some 0) 1 = true ∧ s3 1 = true := by
  decide

/-- The predicted part: `4` valid inputs of the smaller instance (the free player's bits on `0`
and `2`; player `some 1` must hold both). -/
theorem card_newValid_x3 :
    (validSet (Disc.newBlocks B3 (x3 (some 0)) s3 (Disc.zPat B3 x3 s3))
      (Disc.normal B3 (x3 (some 0)) s3 (Disc.zPat B3 x3 s3) (drop x3))).card = 4 := by
  decide

/-- The class of `(x3, s3)`, computed from the definitions: `4` summed pairs. -/
theorem card_class_x3 : ((Disc.pairs B3 y3).filter fun xs : Inp (1 + 1) (Fin 3) × (Fin 3 → Bool) =>
    Disc.classKey B3 xs.1 xs.2 = Disc.classKey B3 x3 s3).card = 4 := by
  decide +kernel

/-- The key lemma at this instance: the class is the image of the predicted `validSet`, and the
two counts agree. -/
example : ((Disc.pairs B3 y3).filter fun xs : Inp (1 + 1) (Fin 3) × (Fin 3 → Bool) =>
      Disc.classKey B3 xs.1 xs.2 = Disc.classKey B3 x3 s3) =
      (validSet (Disc.newBlocks B3 (x3 (some 0)) s3 (Disc.zPat B3 x3 s3))
        (Disc.normal B3 (x3 (some 0)) s3 (Disc.zPat B3 x3 s3) (drop x3))).image
          (fun z' => (insert0 (x3 (some 0)) z', s3)) ∧
    ((Disc.pairs B3 y3).filter fun xs : Inp (1 + 1) (Fin 3) × (Fin 3 → Bool) =>
      Disc.classKey B3 xs.1 xs.2 = Disc.classKey B3 x3 s3).card = 4 := by
  have h := Disc.fiber_eq_image pairwise_B3 mem_pairs_x3
  refine ⟨h, ?_⟩
  rw [h, card_image_of_injective _ fun z₁ z₂ he => by
    simpa using congrArg (fun xs : Inp (1 + 1) (Fin 3) × (Fin 3 → Bool) => drop xs.1) he]
  exact card_newValid_x3

/-- With `s = {0}` the common element stays (`Z = 0`): no new block, and the class of
`(x3, {0})` is the single pair, as is the predicted `validSet` (no block: only the default). -/
example : Disc.zPat B3 x3 s3' () = false ∧
    ((Disc.pairs B3 y3).filter fun xs : Inp (1 + 1) (Fin 3) × (Fin 3 → Bool) =>
      Disc.classKey B3 xs.1 xs.2 = Disc.classKey B3 x3 s3').card = 1 ∧
    (validSet (Disc.newBlocks B3 (x3 (some 0)) s3' (Disc.zPat B3 x3 s3'))
      (Disc.normal B3 (x3 (some 0)) s3' (Disc.zPat B3 x3 s3') (drop x3))).card = 1 := by
  refine ⟨by decide, by decide +kernel, by decide⟩

/-! ### The bound is not vacuous: `p = 1`, one block of size `2` -/

/-- One block, the whole universe `Fin 2`. -/
def B2 : Unit → Finset (Fin 2) := fun _ => univ

/-- The default for two players: every set empty. -/
def y2 : Inp 1 (Fin 2) := fun _ _ => false

/-- The rectangle "the free player's set is empty". -/
def C2 : Set (Inp 1 (Fin 2)) := {x | x none = fun _ => false}

theorem pairwise_B2 : Pairwise fun i i' => Disjoint (B2 i) (B2 i') :=
  fun i i' h => absurd (Subsingleton.elim i i') h

/-- `C2` is a cylinder in direction `some 0`, hence a cylinder intersection. -/
theorem isCylIntersection_C2 : IsCylIntersection C2 := by
  refine ⟨fun j => if j = some 0 then C2 else Set.univ, fun j x x' hxx' => ?_, ?_⟩
  · by_cases hj : j = some 0
    · subst hj
      simp only [ite_true]
      change x none = _ ↔ x' none = _
      rw [hxx' none (by simp)]
    · simp [hj]
  · ext x
    rw [Set.mem_iInter]
    constructor
    · intro hx j
      by_cases hj : j = some 0
      · rw [hj, ite_eq_left rfl]
        exact hx
      · rw [ite_eq_right hj]
        exact Set.mem_univ x
    · intro hx
      have h := hx (some 0)
      rwa [ite_eq_left rfl] at h

/-- On `C2` every block is disjoint, so `1_C σ = −[x ∈ C2]`; two valid inputs lie in `C2` (the
common element is `0` or `1`). -/
theorem sum_C2 : ∑ x ∈ validSet B2 y2, C2.indicator (blockSign B2) x = -2 := by
  have h : ∀ x : Inp 1 (Fin 2), C2.indicator (blockSign B2) x =
      if x none = (fun _ => false) then -1 else 0 := by
    intro x
    by_cases hx : x none = fun _ => false
    · rw [Set.indicator_of_mem (show x ∈ C2 from hx), ite_eq_left hx, blockSign_def]
      have hno : ¬ ∃ u ∈ B2 (), ∀ j, x j u = true := by
        rintro ⟨u, -, hu⟩
        have h0 := hu none
        rw [hx] at h0
        exact Bool.false_ne_true h0
      simp [hno]
    · rw [Set.indicator_of_notMem (show x ∉ C2 from hx), ite_eq_right hx]
  have hc : ((validSet B2 y2).filter fun x => x none = fun _ => false).card = 2 := by
    decide
  rw [sum_congr rfl fun x _ => h x, sum_ite, sum_const_zero, add_zero, sum_const, hc]
  norm_num

/-- **The bound is not vacuous**: at `p = 1`, the instance of
`disjBlockDiscBound_of blockPairEstimate` for `C2` reads `(−2)² · 2 = 8 ≤ 64 = 8² · 1`. -/
example : (∑ x ∈ validSet B2 y2, C2.indicator (blockSign B2) x) ^ 2 * ∏ i, ((B2 i).card : ℝ) ≤
      ((validSet B2 y2).card : ℝ) ^ 2 * ((2 : ℝ) ^ 1 - 1) ^ (2 * Fintype.card Unit) ∧
    (∑ x ∈ validSet B2 y2, C2.indicator (blockSign B2) x) ^ 2 * ∏ i, ((B2 i).card : ℝ) = 8 ∧
    ((validSet B2 y2).card : ℝ) ^ 2 * ((2 : ℝ) ^ 1 - 1) ^ (2 * Fintype.card Unit) = 64 := by
  have hV : (validSet B2 y2).card = 8 := by decide
  refine ⟨disjBlockDiscBound_of blockPairEstimate 1 B2 y2 C2 pairwise_B2 isCylIntersection_C2,
    ?_, ?_⟩
  · rw [sum_C2]
    simp [B2]
    norm_num
  · rw [hV]
    norm_num

/-! ### Edge cases -/

/-- `p = 0`, one block of size `1`, `C = univ`: `Σ_V σ = 0`, and the factor `(2^0 − 1)^2` is
`0`, so both sides are `0`. -/
example : (∑ x ∈ validSet (fun _ : Unit => (univ : Finset (Fin 1))) (fun _ _ => false : Inp 0 _),
      (Set.univ : Set (Inp 0 (Fin 1))).indicator
        (blockSign fun _ : Unit => (univ : Finset (Fin 1))) x) ^ 2 *
        ∏ i : Unit, (((fun _ : Unit => (univ : Finset (Fin 1))) i).card : ℝ) ≤
      ((validSet (fun _ : Unit => (univ : Finset (Fin 1))) (fun _ _ => false : Inp 0 _)).card :
        ℝ) ^ 2 * ((2 : ℝ) ^ 0 - 1) ^ (2 * Fintype.card Unit) ∧
    ∑ x ∈ validSet (fun _ : Unit => (univ : Finset (Fin 1))) (fun _ _ => false : Inp 0 _),
      (Set.univ : Set (Inp 0 (Fin 1))).indicator
        (blockSign fun _ : Unit => (univ : Finset (Fin 1))) x = 0 := by
  refine ⟨disjBlockDiscBound_of blockPairEstimate 0 _ _ _
    (fun i i' h => absurd (Subsingleton.elim i i') h) isCylIntersection_univ, ?_⟩
  rw [Set.indicator_univ]
  exact sum_validSet_blockSign (fun i i' h => absurd (Subsingleton.elim i i') h) _

/-- With no block, `σ ≡ 1` and `validSet` is the default alone. -/
theorem sum_noBlock {p : ℕ} (y : Inp p (Fin 1)) (hV : (validSet Empty.elim y).card = 1) :
    (∑ x ∈ validSet Empty.elim y, (Set.univ : Set (Inp p (Fin 1))).indicator
      (blockSign (Empty.elim : Empty → Finset (Fin 1))) x) = 1 := by
  have hσ : ∀ x : Inp p (Fin 1), blockSign (Empty.elim : Empty → Finset (Fin 1)) x = 1 :=
    fun x => by rw [blockSign_def, univ_eq_empty, prod_empty]
  rw [Set.indicator_univ, sum_congr rfl fun x _ => hσ x, sum_const, hV]
  norm_num

/-- `p = 0`, no block: both sides are `1` (`0^0 = 1`), so the bound is an equality. -/
example : (∑ x ∈ validSet Empty.elim (fun _ _ => false : Inp 0 (Fin 1)),
      (Set.univ : Set (Inp 0 (Fin 1))).indicator
        (blockSign (Empty.elim : Empty → Finset (Fin 1))) x) ^ 2 *
        ∏ i : Empty, ((Empty.elim i : Finset (Fin 1)).card : ℝ) = 1 ∧
    ((validSet Empty.elim (fun _ _ => false : Inp 0 (Fin 1))).card : ℝ) ^ 2 *
        ((2 : ℝ) ^ 0 - 1) ^ (2 * Fintype.card Empty) = 1 := by
  have hV : (validSet Empty.elim (fun _ _ => false : Inp 0 (Fin 1))).card = 1 := by decide
  refine ⟨?_, ?_⟩
  · rw [sum_noBlock _ hV]
    simp
  · rw [hV]
    simp

/-- `I` empty at `p = 1`: both sides are `1`, and the instance of the theorem holds. -/
example : (∑ x ∈ validSet Empty.elim (fun _ _ => false : Inp 1 (Fin 1)),
      (Set.univ : Set (Inp 1 (Fin 1))).indicator
        (blockSign (Empty.elim : Empty → Finset (Fin 1))) x) ^ 2 *
        ∏ i : Empty, ((Empty.elim i : Finset (Fin 1)).card : ℝ) ≤
      ((validSet Empty.elim (fun _ _ => false : Inp 1 (Fin 1))).card : ℝ) ^ 2 *
        ((2 : ℝ) ^ 1 - 1) ^ (2 * Fintype.card Empty) ∧
    (∑ x ∈ validSet Empty.elim (fun _ _ => false : Inp 1 (Fin 1)),
      (Set.univ : Set (Inp 1 (Fin 1))).indicator
        (blockSign (Empty.elim : Empty → Finset (Fin 1))) x) = 1 := by
  have hV : (validSet Empty.elim (fun _ _ => false : Inp 1 (Fin 1))).card = 1 := by decide
  exact ⟨disjBlockDiscBound_of blockPairEstimate 1 _ _ _ (fun i => i.elim)
    isCylIntersection_univ, sum_noBlock _ hV⟩

/-- An empty block at `p = 1`: no valid input, both sides are `0`. -/
example : (validSet (fun _ : Unit => (∅ : Finset (Fin 2))) (fun _ _ => false : Inp 1 _)) = ∅ ∧
    (∑ x ∈ validSet (fun _ : Unit => (∅ : Finset (Fin 2))) (fun _ _ => false : Inp 1 _),
      C2.indicator (blockSign fun _ : Unit => (∅ : Finset (Fin 2))) x) ^ 2 *
        ∏ i : Unit, (((fun _ : Unit => (∅ : Finset (Fin 2))) i).card : ℝ) ≤
      ((validSet (fun _ : Unit => (∅ : Finset (Fin 2))) (fun _ _ => false : Inp 1 _)).card :
        ℝ) ^ 2 * ((2 : ℝ) ^ 1 - 1) ^ (2 * Fintype.card Unit) := by
  refine ⟨by decide, disjBlockDiscBound_of blockPairEstimate 1 _ _ _
    (fun i i' h => absurd (Subsingleton.elim i i') h) isCylIntersection_C2⟩

end CommunicationComplexityChecks.DisjDetDiscrepancy
