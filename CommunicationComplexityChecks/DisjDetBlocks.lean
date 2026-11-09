import CommunicationComplexity

/-!
# Sanity checks for the block toolkit

These examples test Stage 2 of `NOF_DISJ_DET_PLAN.md` (`NOF/DisjDet/Blocks.lean`):

* **one block**: `card_blockValid` against `decide` on the actual `Finset` for `p ∈ {0, 1, 2}` and
  `ℓ ∈ {1, 2, 3}` (`2, 0, 0`; `2, 8, 24`; `2, 24, 216`), and for a block that is not the whole
  universe (`8` at `p = 1`, `ℓ = 2`, as in Stage 1); half of the configurations are disjoint
  (`two_mul_card_blockValid_disjoint`, `12` of `24`);
* **two blocks** (`U = Fin 4`, blocks `{0, 1}` and `{2}`, a default that is `true` on the
  coordinate `3` off the blocks, `p = 1`): `|V| = 16 = 8 · 2` (`card_validSet`); the
  factorization `sum_boxSet_prod` for a concrete product (`24 = 8 · 3` on both sides); `Σ_V σ = 0`
  (as many inputs with an even number of disjoint blocks as with an odd number); `4` of the `16`
  valid inputs are all-disjoint (`card_validSet_allDisjoint`);
* **replacements for player `some 0`** (`p = 1`, `U = Fin 5`, blocks `{0, 1, 2}` and `{3}`):
  `card_globalChoices` gives `4 = 4 · 1`, and `0` when the other players' common part misses a
  block; the regrouping `sum_validSet_eq_sum_drop` counts `V` by fibers (`16` at `p = 0`); with
  `Φ ≡ 1`, `sum_pairs_prod` gives back `|V| = ∏ᵢ |𝒱(Bᵢ)|`, so its weights are not vacuous;
* **edge cases**: `I` empty (`validSet = {y}`, and `Σ_V σ = 1`, so `sum_validSet_blockSign`
  needs a block); `p = 0` (`common x B = B`; one block of size `1`);
* **Cauchy–Schwarz**: `sq_sum_fiber_le` at concrete values, with equality in one case;
* **cylinders**: the pullback of `isCylIntersection_split` on a concrete rectangle with three
  players (`p = 2`): fixing player `some 0` to `{0}` and to `∅` gives a rectangle of the
  two-player game; `isCylIntersection_zero`, which shows that `{x | x none 0 = true}` is not a
  cylinder intersection at `p = 0`.
-/

namespace CommunicationComplexityChecks.DisjDetBlocks

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjDet
  Finset
open scoped BigOperators

/-! ### One block -/

/-- `p = 0`, `ℓ = 1`: the free player's set is arbitrary. -/
example : (blockValid (univ : Finset (Fin 1)) : Finset (Inp 0 (Fin 1))).card = 2 := by
  decide

example : (blockValid (univ : Finset (Fin 1)) : Finset (Inp 0 (Fin 1))).card = 2 := by
  rw [card_blockValid]
  decide

/-- `p = 0`, `ℓ = 2, 3`: the common part of no sets is the whole block, so nothing is valid. -/
example : (blockValid (univ : Finset (Fin 2)) : Finset (Inp 0 (Fin 2))).card = 0 := by
  decide

example : (blockValid (univ : Finset (Fin 2)) : Finset (Inp 0 (Fin 2))).card = 0 := by
  rw [card_blockValid]
  decide

example : (blockValid (univ : Finset (Fin 3)) : Finset (Inp 0 (Fin 3))).card = 0 := by
  decide

example : (blockValid (univ : Finset (Fin 3)) : Finset (Inp 0 (Fin 3))).card = 0 := by
  rw [card_blockValid]
  decide

/-- `p = 1`, `ℓ = 1, 2, 3`: `2`, `2 · 1 · 4 = 8`, `3 · 1 · 8 = 24`. -/
example : (blockValid (univ : Finset (Fin 1)) : Finset (Inp 1 (Fin 1))).card = 2 := by
  decide

example : (blockValid (univ : Finset (Fin 1)) : Finset (Inp 1 (Fin 1))).card = 2 := by
  rw [card_blockValid]
  decide

example : (blockValid (univ : Finset (Fin 2)) : Finset (Inp 1 (Fin 2))).card = 8 := by
  decide

example : (blockValid (univ : Finset (Fin 2)) : Finset (Inp 1 (Fin 2))).card = 8 := by
  rw [card_blockValid]
  decide

example : (blockValid (univ : Finset (Fin 3)) : Finset (Inp 1 (Fin 3))).card = 24 := by
  decide

example : (blockValid (univ : Finset (Fin 3)) : Finset (Inp 1 (Fin 3))).card = 24 := by
  rw [card_blockValid]
  decide

/-- `p = 2`, `ℓ = 1, 2, 3`: `2`, `2 · 3 · 4 = 24`, `3 · 9 · 8 = 216`. -/
example : (blockValid (univ : Finset (Fin 1)) : Finset (Inp 2 (Fin 1))).card = 2 := by
  decide

example : (blockValid (univ : Finset (Fin 1)) : Finset (Inp 2 (Fin 1))).card = 2 := by
  rw [card_blockValid]
  decide

example : (blockValid (univ : Finset (Fin 2)) : Finset (Inp 2 (Fin 2))).card = 24 := by
  decide

example : (blockValid (univ : Finset (Fin 2)) : Finset (Inp 2 (Fin 2))).card = 24 := by
  rw [card_blockValid]
  decide

example : (blockValid (univ : Finset (Fin 3)) : Finset (Inp 2 (Fin 3))).card = 216 := by
  set_option maxRecDepth 10000 in decide

example : (blockValid (univ : Finset (Fin 3)) : Finset (Inp 2 (Fin 3))).card = 216 := by
  rw [card_blockValid]
  decide

/-- A block that is not the whole universe: every set is `false` off the block. `8`, as in the
Stage 1 check of `validSet`. -/
example : (blockValid ({0, 1} : Finset (Fin 3)) : Finset (Inp 1 (Fin 3))).card = 8 := by
  decide

example : (blockValid ({0, 1} : Finset (Fin 3)) : Finset (Inp 1 (Fin 3))).card = 8 := by
  rw [card_blockValid]
  decide

/-- Half of the `24` configurations at `p = 1`, `ℓ = 3` are disjoint. -/
example : ((blockValid (univ : Finset (Fin 3)) : Finset (Inp 1 (Fin 3))).filter
    fun x => ¬ ∃ u ∈ (univ : Finset (Fin 3)), ∀ j, x j u = true).card = 12 := by
  decide

example : 2 * ((blockValid (univ : Finset (Fin 3)) : Finset (Inp 1 (Fin 3))).filter
    fun x => ¬ ∃ u ∈ (univ : Finset (Fin 3)), ∀ j, x j u = true).card = 24 :=
  (two_mul_card_blockValid_disjoint (p := 1) (univ : Finset (Fin 3))).trans (by decide)

/-! ### Two blocks -/

/-- Blocks `{0, 1}` and `{2}` of `Fin 4`; the coordinate `3` is off the blocks. -/
def B2 : Fin 2 → Finset (Fin 4) := fun i => if i = 0 then {0, 1} else {2}

/-- A default that puts the coordinate `3` in every player's set. -/
def y2 : Inp 1 (Fin 4) := fun _ u => decide (u = 3)

theorem B2_disjoint : Pairwise fun i i' => Disjoint (B2 i) (B2 i') := by
  unfold Pairwise
  decide

/-- `|V| = 16`, by enumeration. -/
example : (validSet B2 y2).card = 16 := by
  decide

/-- `|V| = |𝒱({0, 1})| · |𝒱({2})| = 8 · 2`, by `card_validSet`. -/
example : (validSet B2 y2).card = 16 := by
  rw [card_validSet B2_disjoint]
  decide

/-- A block-local factor: one more than the number of elements of `B2 i` in `f`. -/
def F2 (i : Fin 2) (f : Fin 4 → Bool) : ℕ := ((B2 i).filter fun u => f u = true).card + 1

theorem F2_local (i : Fin 2) (f f' : Fin 4 → Bool) (h : ∀ u ∈ B2 i, f u = f' u) :
    F2 i f = F2 i f' := by
  unfold F2
  rw [filter_congr fun u hu => by rw [h u hu]]

/-- The two sides of the factorization, by enumeration: `24` and `8 · 3`. -/
example : ∑ f ∈ boxSet B2 (fun u => decide (u = 3)), ∏ i, F2 i f = 24 := by
  decide

example : ∏ i, ∑ f ∈ boxSet (fun _ : Unit => B2 i) (fun u => decide (u = 3)), F2 i f = 24 := by
  decide

/-- `sum_boxSet_prod` applies to this instance. -/
example : ∑ f ∈ boxSet B2 (fun u => decide (u = 3)), ∏ i, (F2 i f : ℝ) =
    ∏ i, ∑ f ∈ boxSet (fun _ : Unit => B2 i) (fun u => decide (u = 3)), (F2 i f : ℝ) :=
  sum_boxSet_prod B2_disjoint _ (fun i f => (F2 i f : ℝ)) fun i f f' h => by
    rw [F2_local i f f' h]

/-- `Σ_V σ = 0`, counted: `8` valid inputs have an even number of disjoint blocks and `8` an odd
number. -/
example : ((validSet B2 y2).filter fun x =>
    ((univ.filter fun i => ¬ ∃ u ∈ B2 i, ∀ j, x j u = true).card) % 2 = 0).card = 8 ∧
    ((validSet B2 y2).filter fun x =>
    ((univ.filter fun i => ¬ ∃ u ∈ B2 i, ∀ j, x j u = true).card) % 2 = 1).card = 8 := by
  decide

example : ∑ x ∈ validSet B2 y2, blockSign B2 x = 0 :=
  sum_validSet_blockSign B2_disjoint y2

/-- `4` of the `16` valid inputs are all-disjoint: `2² · 4 = 16`. -/
example : ((validSet B2 y2).filter fun x => ∀ i, ¬ ∃ u ∈ B2 i, ∀ j, x j u = true).card = 4 := by
  decide

example : 2 ^ Fintype.card (Fin 2) *
    ((validSet B2 y2).filter fun x => ∀ i, ¬ ∃ u ∈ B2 i, ∀ j, x j u = true).card = 16 :=
  (card_validSet_allDisjoint B2_disjoint y2).trans (by decide)

/-! ### Replacements for player `some 0` -/

/-- Blocks `{0, 1, 2}` and `{3}` of `Fin 5`; the coordinate `4` is off the blocks. -/
def B5 : Fin 2 → Finset (Fin 5) := fun i => if i = 0 then {0, 1, 2} else {3}

theorem B5_disjoint : Pairwise fun i i' => Disjoint (B5 i) (B5 i') := by
  unfold Pairwise
  decide

/-- Player `some 1` holds `{0, 1, 3}`; the others hold `{4}`. -/
def x5 : Inp 2 (Fin 5) := fun j u =>
  if j = some 1 then decide (u = 0 ∨ u = 1 ∨ u = 3) else decide (u = 4)

/-- The default puts `4` in every set. -/
def y5 : Inp 2 (Fin 5) := fun _ u => decide (u = 4)

/-- `w₀ = {0, 1}`: `|A₀| = 2 · 2^{3−2} = 4`; `w₁ = {3}`: `|A₁| = 1`. -/
example : (globalChoices B5 y5 x5).card = 4 := by
  decide

example : ∏ i, (firstChoices x5 (B5 i)).card = 4 := by
  decide

example : (globalChoices B5 y5 x5).card = ∏ i, (firstChoices x5 (B5 i)).card :=
  card_globalChoices B5_disjoint y5 x5

/-- When the other players' common part misses a block, there is no replacement: both sides are
`0`. -/
example : (globalChoices B5 y5 y5).card = 0 ∧ ∏ i, (firstChoices y5 (B5 i)).card = 0 := by
  decide

/-- The default at `p = 0` (players `none` and `some 0`). -/
def y1 : Inp 1 (Fin 4) := fun _ u => decide (u = 3)

/-- The regrouping of `sum_validSet_eq_sum_drop`, counted at `p = 0`: `16` valid inputs. -/
example : (validSet B2 y1).card = 16 ∧ ∑ z ∈ (validSet B2 y1).image drop,
    (globalChoices B2 y1 (insert0 (y1 (some 0)) z)).card = 16 := by
  decide

/-- With `F ≡ 1`, `sum_validSet_eq_sum_drop` counts `V` by fibers. -/
example {p : ℕ} {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] (B : I → Finset U)
    (y : Inp (p + 1) U) :
    ((validSet B y).card : ℝ) = ∑ z ∈ (validSet B y).image drop,
      ((globalChoices B y (insert0 (y (some 0)) z)).card : ℝ) := by
  simpa using sum_validSet_eq_sum_drop B y fun _ => (1 : ℝ)

/-- With `Φ ≡ 1`, both sides of `sum_pairs_prod` are counts: the weights `1/|A(x)|` sum to `1`
over each fiber, and `sum_pairs_prod` gives back `|V| = ∏ᵢ |𝒱(Bᵢ)|`. -/
example {p : ℕ} {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp (p + 1) U) :
    ((validSet B y).card : ℝ) = ∏ i, ((blockValid (B i) : Finset (Inp (p + 1) U)).card : ℝ) := by
  have h := sum_pairs_prod hB y (fun _ _ _ => 1) fun _ _ _ _ _ _ _ => rfl
  have hl : ∀ x ∈ validSet B y, ∑ s ∈ globalChoices B y x,
      (∏ _i : I, (1 : ℝ)) / ((globalChoices B y x).card : ℝ) = 1 := fun x hx => by
    have hpos : (0 : ℝ) < (globalChoices B y x).card := by
      exact_mod_cast card_pos.mpr ⟨_, self_mem_globalChoices hx⟩
    rw [prod_const_one, sum_const, nsmul_eq_mul, mul_one_div_cancel hpos.ne']
  have hr : ∀ i, ∀ x ∈ (blockValid (B i) : Finset (Inp (p + 1) U)),
      ∑ s ∈ firstChoices x (B i), (1 : ℝ) / ((firstChoices x (B i)).card : ℝ) = 1 :=
    fun i x hx => by
      rw [blockValid_def, mem_validSet] at hx
      have hpos : (0 : ℝ) < (firstChoices x (B i)).card := by
        exact_mod_cast Blocks.card_firstChoices_pos (hx.2 ())
      rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hpos.ne']
  rw [sum_congr rfl hl, prod_congr rfl fun i _ => sum_congr rfl (hr i)] at h
  simpa using h

/-! ### Edge cases -/

/-- `I` empty: the only valid input is the default. -/
example : validSet (fun _ : Empty => (∅ : Finset (Fin 2))) (fun _ _ => true : Inp 1 (Fin 2)) =
    {fun _ _ => true} := by
  decide

/-- `I` empty: `Σ_V σ` is the empty product `1`, so `sum_validSet_blockSign` needs a block. -/
example : ∑ x ∈ validSet (fun _ : Empty => (∅ : Finset (Fin 2))) (fun _ _ => true : Inp 1 (Fin 2)),
    blockSign (fun _ : Empty => (∅ : Finset (Fin 2))) x = 1 := by
  have h : validSet (fun _ : Empty => (∅ : Finset (Fin 2))) (fun _ _ => true : Inp 1 (Fin 2)) =
      {fun _ _ => true} := by
    decide
  rw [h, sum_singleton, blockSign_def, univ_eq_empty, prod_empty]

/-- `I` empty: `card_validSet` and `card_validSet_allDisjoint` read `1 = 1`. -/
example : (validSet (fun _ : Empty => (∅ : Finset (Fin 2))) (fun _ _ => true :
    Inp 1 (Fin 2))).card = 1 := by
  rw [card_validSet (fun i => i.elim)]
  simp

/-- `p = 0`: the common part of no sets is the whole block. -/
example {U : Type} (x : Inp 0 U) (B : Finset U) : common x B = B := by
  ext u
  simp [common_def]

/-- `p = 0`, one block of size `1`: two valid inputs, one of each sign. -/
example : ∑ x ∈ validSet (fun _ : Unit => (univ : Finset (Fin 1))) (fun _ _ => false :
    Inp 0 (Fin 1)), blockSign (fun _ : Unit => (univ : Finset (Fin 1))) x = 0 :=
  sum_validSet_blockSign (fun i i' h => absurd (Subsingleton.elim i i') h) _

/-! ### Cauchy–Schwarz -/

/-- Fibers of size `2`, weights `1` and `1/2`, `h ≡ 1`: `9 ≤ 4 · (2 + 2) = 16`. -/
example : (∑ i : Fin 2, (if i = 0 then (1 : ℝ) else 1 / 2) *
      ∑ _a ∈ (univ : Finset (Fin 2)), (1 : ℝ)) ^ 2 ≤
    (∑ _i : Fin 2, ((univ : Finset (Fin 2)).card : ℝ)) *
      ∑ _i : Fin 2, (∑ _a ∈ (univ : Finset (Fin 2)), ∑ _a' ∈ (univ : Finset (Fin 2)),
        (1 : ℝ) * 1) / ((univ : Finset (Fin 2)).card : ℝ) := by
  refine sq_sum_fiber_le univ (fun _ => univ) (fun i => if i = 0 then 1 else 1 / 2)
    (fun _ _ => 1) (fun i _ => ?_) fun _ _ => univ_nonempty
  split_ifs <;> norm_num

example : (∑ i : Fin 2, (if i = 0 then (1 : ℝ) else 1 / 2) *
      ∑ _a ∈ (univ : Finset (Fin 2)), (1 : ℝ)) ^ 2 = 9 ∧
    (∑ _i : Fin 2, ((univ : Finset (Fin 2)).card : ℝ)) *
      ∑ _i : Fin 2, (∑ _a ∈ (univ : Finset (Fin 2)), ∑ _a' ∈ (univ : Finset (Fin 2)),
        (1 : ℝ) * 1) / ((univ : Finset (Fin 2)).card : ℝ) = 16 := by
  simp [Fin.sum_univ_two]
  norm_num

/-- One fiber of size `2`, weight `1`, `h ≡ 1`: equality, `4 = 2 · 4/2`. -/
example : (∑ _i : Fin 1, (1 : ℝ) * ∑ _a ∈ (univ : Finset (Fin 2)), (1 : ℝ)) ^ 2 =
    (∑ _i : Fin 1, ((univ : Finset (Fin 2)).card : ℝ)) *
      ∑ _i : Fin 1, (∑ _a ∈ (univ : Finset (Fin 2)), ∑ _a' ∈ (univ : Finset (Fin 2)),
        (1 : ℝ) * 1) / ((univ : Finset (Fin 2)).card : ℝ) := by
  simp
  norm_num

/-! ### Cylinders -/

/-- A rectangle with three players (`p = 2`) and `U = Fin 1`: the cylinder in direction `none`,
which ignores the free player. -/
def Snone : Set (Inp 2 (Fin 1)) := {x | x (some 0) 0 = true ∨ x (some 1) 0 = true}

/-- The cylinder in direction `some 0`. -/
def Szero : Set (Inp 2 (Fin 1)) := {x | x none 0 = true}

/-- The cylinder in direction `some 1`. -/
def Sone : Set (Inp 2 (Fin 1)) := {x | x none 0 = true ∨ x (some 0) 0 = true}

/-- The cylinder intersection `Snone ∩ Szero ∩ Sone`. -/
def C3 : Set (Inp 2 (Fin 1)) := Snone ∩ Szero ∩ Sone

theorem isCylIntersection_C3 : IsCylIntersection C3 := by
  refine ⟨fun j => match j with
    | none => Snone
    | some j => if j = 0 then Szero else Sone, fun j => ?_, ?_⟩
  · intro x x' h
    match j with
    | none =>
      change x (some 0) 0 = true ∨ x (some 1) 0 = true ↔
        x' (some 0) 0 = true ∨ x' (some 1) 0 = true
      rw [h (some 0) (by simp), h (some 1) (by simp)]
    | some j =>
      by_cases hj : j = 0
      · subst hj
        change x none 0 = true ↔ x' none 0 = true
        rw [h none (by simp)]
      · have hj1 : j = 1 := by omega
        subst hj1
        change x none 0 = true ∨ x (some 0) 0 = true ↔
          x' none 0 = true ∨ x' (some 0) 0 = true
        rw [h none (by simp), h (some 0) (by simp)]
  · ext x
    simp only [C3, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ j
      match j with
      | none => exact h1
      | some j =>
        by_cases hj : j = 0
        · simpa [hj] using h2
        · simpa [hj] using h3
    · intro h
      exact ⟨⟨h none, by simpa using h (some 0)⟩, by simpa using h (some 1)⟩

/-- The split of `isCylIntersection_split`: `S₀ = {z | z none 0 = true}` (the cylinder in
direction `some 0`, read on the other players' inputs) and `R = Snone ∩ Sone`. -/
example : ∀ x : Inp 2 (Fin 1), x ∈ C3 ↔
    drop x ∈ ({z | z none 0 = true} : Set (Inp 1 (Fin 1))) ∧ x ∈ Snone ∩ Sone := by
  unfold C3 Snone Szero Sone
  decide

/-- **The pullback**: fixing player `some 0`'s set to `{0}` and to `∅` in `R = Snone ∩ Sone`
gives the rectangle `{z | z none 0 = true ∧ z (some 0) 0 = true}` of the two-player game. -/
example : ∀ z : Inp 1 (Fin 1), (insert0 (fun _ => true) z ∈ Snone ∩ Sone ∧
    insert0 (fun _ => false) z ∈ Snone ∩ Sone) ↔ (z none 0 = true ∧ z (some 0) 0 = true) := by
  unfold Snone Sone
  decide

/-- Fixing player `some 0` to `{0}` twice gives the whole two-player game. -/
example : ∀ z : Inp 1 (Fin 1), insert0 (fun _ => true) z ∈ Snone ∩ Sone := by
  unfold Snone Sone
  decide

/-- `isCylIntersection_split` applies to the rectangle. -/
example : ∃ (S₀ : Set (Inp 1 (Fin 1))) (R : Set (Inp 2 (Fin 1))),
    (∀ x, x ∈ C3 ↔ drop x ∈ S₀ ∧ x ∈ R) ∧
      ∀ a b : Fin 1 → Bool, IsCylIntersection {z : Inp 1 (Fin 1) | insert0 a z ∈ R ∧
        insert0 b z ∈ R} :=
  isCylIntersection_split isCylIntersection_C3

/-- At `p = 0`, `{x | x none 0 = true}` is neither empty nor everything, so it is not a cylinder
intersection. -/
example : ¬ IsCylIntersection ({x | x none 0 = true} : Set (Inp 0 (Fin 1))) := by
  intro h
  rcases isCylIntersection_zero h with h0 | h0
  · have : (fun _ _ => true : Inp 0 (Fin 1)) ∈ ({x | x none 0 = true} : Set (Inp 0 (Fin 1))) :=
      rfl
    rw [h0] at this
    exact this
  · have : (fun _ _ => false : Inp 0 (Fin 1)) ∈ ({x | x none 0 = true} : Set (Inp 0 (Fin 1))) := by
      rw [h0]
      exact Set.mem_univ _
    exact Bool.false_ne_true this

end CommunicationComplexityChecks.DisjDetBlocks
