import CommunicationComplexity
import CommunicationComplexityChecks.PartitionInterfaces

/-!
# Sanity checks for the Projection Lemma

These examples test Stage 5 of `PARTITION_PLAN.md` (`Partition/Sampling.lean`,
`Partition/Projection.lean`):

* the explicit threshold `N₀ = 5`: the constants of `Partition/Sampling.lean` at `N = 5`, and the
  failure of Claim 9's threshold `24 s (K + 2s) ≤ m` at `N = 4`;
* Claim 10 and Claim 9 at `m = 2`: the bad set and the hitting samples of small families;
* the lemma applies to the full sets with `I = ι` for every `N ≥ 5` and `|ι| ≤ N` (its hypotheses
  are satisfiable), and its conclusion is not vacuous: the produced `U` meets the values of `A`
  at `i` (so it is nonempty), and `B^{i,V}` is nonempty (so `V` is nonempty);
* the case `|I| = 1` (`I ∖ {i} = ∅`) for every `N ≥ 5` and at `N = 5`, for
  `A = {x | x () < N^17}` (thick, but with a `N^{−3}` fraction of the values): the lemma produces
  a set `U` that meets the `N^17` allowed values;
* the case `I = ∅` is vacuous (the lemma needs `i ∈ I`).
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Partition
  CommunicationComplexity.Partition.Proj Finset

/-! ### The explicit threshold -/

/-- The lemma holds with `N₀ = 5`. -/
example : ProjectionLemma :=
  ⟨5, fun N hN _ _ _ I hI A B _ hthick hB i hi b =>
    projectionLemma_of_five_le N hN I hI A B hthick hB i hi b⟩

/-- Claim 9 at `m = 5^20`, `s = 5^7`, `K = 5^11` needs `24 s (K + 2s) ≤ m`. -/
example : 24 * 5 ^ 7 * (5 ^ 11 + 2 * 5 ^ 7) ≤ 5 ^ 20 := twentyfour_mul_le le_rfl

/-- The union bound at `N = 5`. -/
example : 8 * 2 ^ 5 ^ 2 * (5 ^ 20) ^ 5 < 2 ^ 5 ^ 4 := eight_mul_two_pow_mul_lt le_rfl

/-- Claim 9's threshold fails at `N = 4`, which is why `N₀ = 5`. -/
example : ¬ 24 * 4 ^ 7 * (4 ^ 11 + 2 * 4 ^ 7) ≤ 4 ^ 20 := by norm_num

/-- `8 · 2^{N²} ≤ 2^{N^11}` at `N = 2`, but not at `N = 1`. -/
example : 8 * 2 ^ 2 ^ 2 ≤ 2 ^ 2 ^ 11 := eight_mul_two_pow_le le_rfl
example : ¬ 8 * 2 ^ 1 ^ 2 ≤ 2 ^ 1 ^ 11 := by norm_num

/-! ### Claim 10 at `m = 2` -/

/-- In the full cube every index takes the value `b` on exactly half of the columns, so no index
is bad, as Claim 10 requires for deficiency `0`. -/
example : badSet true (univ : Finset (Fin 2 → Bool)) = ∅ := by decide

example (b : Bool) : (badSet b (univ : Finset (Fin 2 → Bool))).card ≤ 0 :=
  card_badSet_le b univ_nonempty (K := 0) (by simp)

/-- A single column that is never `true` makes both indices bad: `|Bad(W)| = 2 ≤ 6 · 2`, with
deficiency `2`. -/
example : badSet true ({fun _ => false} : Finset (Fin 2 → Bool)) = univ := by decide

example : (badSet true ({fun _ => false} : Finset (Fin 2 → Bool))).card ≤ 6 * 2 :=
  card_badSet_le true (singleton_nonempty _) (K := 2) (by simp)

/-- Claim 10 in its real form, with `log₂ |W|`. -/
example (b : Bool) :
    ((badSet b (univ : Finset (Fin 2 → Bool))).card : ℝ) ≤
      6 * (2 - Real.logb 2 (univ : Finset (Fin 2 → Bool)).card) :=
  card_badSet_le_real b univ_nonempty

/-! ### Claim 9 at `m = 2` -/

/-- The column `w = (true, false)` equals `true` on the sample `j` iff `j 0 = 0`. -/
example : (hitSet true 1 ({![true, false]} : Finset (Fin 2 → Bool))).card = 1 := by decide

/-- The constant column `b` is hit by every sample. -/
example (b : Bool) : (hitSet b 3 ({fun _ => b} : Finset (Fin 2 → Bool))).card = 2 ^ 3 := by
  have : hitSet b 3 ({fun _ => b} : Finset (Fin 2 → Bool)) = univ := by
    ext j
    simp [hitSet]
  rw [this, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Conditioning on the first sample, at a small size. -/
example : (hitSet true 2 ({![true, false]} : Finset (Fin 2 → Bool))).card =
    ∑ a : Fin 2, (hitSet true 1 (fixAt true {![true, false]} a)).card :=
  card_hitSet_succ true 1 _

/-- Claim 9 with deficiency `K = 1` for the family of the two columns with `w 0 = true`. -/
example : 2 ^ (1 + 1) ≤ 2 * (hitSet true 1 ({![true, false], ![true, true]} :
    Finset (Fin 2 → Bool))).card + 6 * 1 * (1 + 2 * 1) * 2 ^ 1 :=
  pow_succ_le_hitSet true 1 _ 1 (insert_nonempty _ _) (by decide)

/-! ### The full sets -/

/-- Property (0) forces `U` to meet the values of `A` at `i`. -/
private theorem exists_mem_of_proj_filter_eq {ι β : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] {J : Finset ι} {i : ι} {A : Finset (ι → β)} {U : Finset β}
    (hA : A.Nonempty) (h0 : proj J (A.filter fun x => x i ∈ U) = proj J A) :
    ∃ x ∈ A, x i ∈ U := by
  have hne : (proj J (A.filter fun x => x i ∈ U)).Nonempty := h0 ▸ hA.image _
  obtain ⟨p, hp⟩ := hne
  obtain ⟨x, hx, -⟩ := mem_image.1 hp
  exact ⟨x, (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩

/-- Property (3) forces `B^{i,V}` to be nonempty when `B` is. -/
private theorem filter_nonempty_of_card_le {ι γ : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq γ] {I J : Finset ι} {i : ι} {B : Finset (ι → γ)} {V : Finset γ} {c : ℕ}
    (hB : B.Nonempty) (h3 : (proj I B).card ≤ c * (proj J (B.filter fun y => y i ∈ V)).card) :
    (B.filter fun y => y i ∈ V).Nonempty := by
  have h1 : 0 < (proj I B).card := card_pos.2 (hB.image _)
  have h2 : 0 < (proj J (B.filter fun y => y i ∈ V)).card := by
    rcases Nat.eq_zero_or_pos (proj J (B.filter fun y => y i ∈ V)).card with h | h
    · rw [h, mul_zero] at h3
      omega
    · exact h
  exact image_nonempty.1 (card_pos.1 h2)

/-- **The lemma applies to the full sets**, with `I = ι`, for every `N ≥ 5` and `|ι| ≤ N`, and its
conclusion is not vacuous: `U` meets the values of `A` at `i`, so it is nonempty, and `B^{i,V}`
is nonempty, so `V` is nonempty. -/
example (N : ℕ) (hN : 5 ≤ N) {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ N)
    (i : ι) (b : Bool) :
    ∃ (U : Finset (Fin (N ^ 20))) (V : Finset (Fin (N ^ 20) → Bool)),
      (∀ a ∈ U, ∀ w ∈ V, w a = b) ∧ U.Nonempty ∧ V.Nonempty := by
  have hm : 0 < N ^ 20 := pow_pos (by omega) 20
  have hA : (univ : Finset (ι → Fin (N ^ 20))).Nonempty := univ_nonempty_iff.2 ⟨fun _ => ⟨0, hm⟩⟩
  have hthick : IsThick ((N : ℝ) ^ 17) univ (univ : Finset (ι → Fin (N ^ 20))) := by
    intro j hj x hx
    refine le_trans ?_ (isThick_univ j hj x hx)
    rw [Fintype.card_fin]
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have hB : (2 ^ N ^ 20) ^ (univ : Finset ι).card ≤
      2 ^ N ^ 2 * (proj univ (univ : Finset (ι → Fin (N ^ 20) → Bool))).card := by
    simp only [card_proj_univ, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  obtain ⟨U, V, hUV, h0, -, h3⟩ := projectionLemma_of_five_le N hN univ
    (by rw [card_univ]; exact hι) univ univ hthick hB i (mem_univ i) b
  obtain ⟨x, -, hx⟩ := exists_mem_of_proj_filter_eq hA h0
  obtain ⟨y, hy⟩ := filter_nonempty_of_card_le univ_nonempty h3
  exact ⟨U, V, hUV, ⟨x i, hx⟩, ⟨y i, (mem_filter.1 hy).2⟩⟩

/-! ### The case `|I| = 1` -/

/-- The values below `N^17`, as a subset of `[N^20]`. -/
private def lowVals (N : ℕ) (hN : 1 ≤ N) : Finset (Fin (N ^ 20)) :=
  (univ : Finset (Fin (N ^ 17))).map (Fin.castLEEmb (Nat.pow_le_pow_right hN (by norm_num)))

private theorem card_lowVals (N : ℕ) (hN : 1 ≤ N) : (lowVals N hN).card = N ^ 17 := by
  rw [lowVals, card_map, card_univ, Fintype.card_fin]

/-- **`|I| = 1`.** With one coordinate, `I ∖ {i} = ∅`, and `A = {x | x () ∈ lowVals}` is
`N^17`-thick: the only right node has the `N^17` neighbours `lowVals`, a `N^{−3}` fraction of
`[N^20]`. The lemma produces a set `U` that meets `lowVals`, as property (0) requires, and a
nonempty `V`. -/
private theorem exists_of_card_eq_one (N : ℕ) (hN : 5 ≤ N) (b : Bool) :
    ∃ (U : Finset (Fin (N ^ 20))) (V : Finset (Fin (N ^ 20) → Bool)),
      (∀ a ∈ U, ∀ w ∈ V, w a = b) ∧ (∃ a ∈ U, a ∈ lowVals N (by omega)) ∧ V.Nonempty := by
  have hN1 : 1 ≤ N := by omega
  set A : Finset (Unit → Fin (N ^ 20)) := univ.filter fun x => x () ∈ lowVals N hN1 with hAdef
  have hfib : ∀ x, fiberVals univ () A x = lowVals N hN1 := by
    intro x
    ext a
    rw [mem_fiberVals]
    constructor
    · rintro ⟨x', hx', -, rfl⟩
      exact (mem_filter.1 hx').2
    · intro ha
      refine ⟨fun _ => a, mem_filter.2 ⟨mem_univ _, ha⟩, ?_, rfl⟩
      funext k
      simp [restrictTo]
  have hthick : IsThick ((N : ℝ) ^ 17) univ A := by
    intro j _ x _
    rw [hfib, card_lowVals]
    push_cast
    exact le_rfl
  have hB : (2 ^ N ^ 20) ^ (univ : Finset Unit).card ≤
      2 ^ N ^ 2 * (proj univ (univ : Finset (Unit → Fin (N ^ 20) → Bool))).card := by
    simp only [card_proj_univ, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_unit]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  obtain ⟨U, V, hUV, h0, -, h3⟩ := projectionLemma_of_five_le N hN univ
    (by rw [card_univ, Fintype.card_unit]; omega) A univ hthick hB () (mem_univ _) b
  have hm : 0 < N ^ 17 := pow_pos (by omega) 17
  have hA : A.Nonempty := ⟨fun _ => Fin.castLE (Nat.pow_le_pow_right hN1 (by norm_num)) ⟨0, hm⟩,
    mem_filter.2 ⟨mem_univ _, mem_map.2 ⟨⟨0, hm⟩, mem_univ _, rfl⟩⟩⟩
  obtain ⟨x, hxA, hx⟩ := exists_mem_of_proj_filter_eq hA h0
  obtain ⟨y, hy⟩ := filter_nonempty_of_card_le univ_nonempty h3
  exact ⟨U, V, hUV, ⟨x (), hx, (mem_filter.1 hxA).2⟩, ⟨y (), (mem_filter.1 hy).2⟩⟩

/-- The case `|I| = 1` at `N = 5`. -/
example (b : Bool) :
    ∃ (U : Finset (Fin (5 ^ 20))) (V : Finset (Fin (5 ^ 20) → Bool)),
      (∀ a ∈ U, ∀ w ∈ V, w a = b) ∧ (∃ a ∈ U, a ∈ lowVals 5 (by norm_num)) ∧ V.Nonempty :=
  exists_of_card_eq_one 5 le_rfl b

end CommunicationComplexityChecks
