import CommunicationComplexity

/-!
# Sanity checks for the partition-number targets

These examples test the definitions and targets of Stage 1 of `PARTITION_PLAN.md`
(`Query/DecisionTree.lean`, `Query/Certificate.lean`, `Rectangle/Partition.lean`,
`Partition/Interfaces.lean`):

* query complexity: a constant function needs no query, a dictator needs one;
* unambiguous certificates: two overlapping certificates of `OR` are not unambiguous;
* partition numbers of a constant problem, and Yao's bound `log₂ χ ≤ D + 1`, which makes an
  exponent-`1` version of Theorems 1 and 2 trivial;
* the pointer function on small matrices, including the rule that the *first* non-null pointer
  of the column is followed, and `AND ∘` pointer;
* the hypotheses of the Projection Lemma are satisfiable: the full sets with `I = ι` are thick
  and have `β = 0`;
* the conclusions of the Thickness and Projection Lemmas cannot be met by an empty `A'` (resp. an
  empty pruned set `A^{i,U}`) when `A` is nonempty; at `I = ∅` and `A = ∅` the Thickness Lemma
  is met by `A' = ∅`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Partition Real

/-! ### Decision trees -/

/-- A constant function needs no query. -/
example (b : Bool) : queryComplexity (fun _ : Fin 3 → Bool => b) = 0 :=
  Nat.eq_zero_of_le_zero (queryComplexity_le ⟨DTree.leaf b, by simp, fun _ => rfl⟩)

/-- A tree of depth `0` is a leaf. -/
theorem dtree_eq_leaf_of_depth_eq_zero {ι α O : Type} [Fintype α] (T : DTree ι α O)
    (h : T.depth = 0) : ∃ o, T = DTree.leaf o := by
  cases T with
  | leaf o => exact ⟨o, rfl⟩
  | query i next => simp [DTree.depth_query] at h

/-- A dictator needs exactly one query. -/
example : queryComplexity (fun z : Fin 2 → Bool => z 0) = 1 := by
  apply le_antisymm
  · exact queryComplexity_le
      ⟨DTree.query 0 fun a => DTree.leaf a, DTree.depth_query_le fun _ => by simp, fun _ => rfl⟩
  · by_contra h
    obtain ⟨T, hT, hc⟩ := hasDTree_queryComplexity (fun z : Fin 2 → Bool => z 0)
    obtain ⟨o, rfl⟩ := dtree_eq_leaf_of_depth_eq_zero T (by omega)
    have h1 := hc fun _ => true
    have h2 := hc fun _ => false
    simp only [DTree.eval_leaf] at h1 h2
    exact Bool.false_ne_true (h2.symm.trans h1)

/-! ### Unambiguous certificates -/

/-- The certificates `x₀ = 1` and `x₁ = 1` cover `OR`, but `(1, 1)` is consistent with both, so
they are not unambiguous. -/
example : ¬ IsUnambCerts (fun z : Fin 2 → Bool => z 0 || z 1) true
    {fun i => if i = 0 then some true else none, fun i => if i = 1 then some true else none} 1 := by
  rintro ⟨-, -, hu⟩
  obtain ⟨ρ, -, huniq⟩ := hu (fun _ => true) rfl
  have h0 := huniq (fun i => if i = 0 then some true else none)
    ⟨by simp, fun i a h => by fin_cases i <;> simp_all⟩
  have h1 := huniq (fun i => if i = 1 then some true else none)
    ⟨by simp, fun i a h => by fin_cases i <;> simp_all⟩
  have := congrFun (h0.trans h1.symm) 0
  simp at this

/-! ### Partition numbers -/

/-- The constant `true` problem on one input has `χ₀ = 0`. -/
example : partitionNumber (Problem.total fun (_ : Unit) (_ : Unit) => true) false = 0 :=
  Nat.eq_zero_of_le_zero (partitionNumber_le
    ⟨fun i => i.elim0, ⟨⟨fun i => i.elim0, fun _ _ _ h => by simp at h⟩, fun i => i.elim0⟩⟩)

/-- … and `χ₁ = 1`. -/
example : partitionNumber (Problem.total fun (_ : Unit) (_ : Unit) => true) true = 1 := by
  apply le_antisymm
  · exact partitionNumber_le ⟨fun _ => (Set.univ, Set.univ),
      ⟨⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => ⟨0, trivial, trivial⟩⟩,
        fun i j hij => (hij (Subsingleton.elim i j)).elim⟩⟩
  · by_contra h
    obtain ⟨R, hR, -⟩ := hasPartition_partitionNumber
      (Problem.total fun (_ : Unit) (_ : Unit) => true) true
    obtain ⟨i, -⟩ := hR.covers () () trivial rfl
    have : partitionNumber (Problem.total fun (_ : Unit) (_ : Unit) => true) true = 0 := by omega
    exact (this ▸ i).elim0

/-- **Yao's bound**: `log₂ χ(F) ≤ D(F) + 1`. So `c (log₂ χ)^1 ≤ D + 1` holds for every `F`, and
Theorem 1 asks for the exponent `3/2`, Theorem 2 for the exponent `2` (with `χ₁ ≤ χ`). -/
example {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → Bool)
    (h : 0 < fullPartitionNumber (Problem.total F)) :
    logb 2 (fullPartitionNumber (Problem.total F)) ≤ detComplexity (Problem.total F) + 1 := by
  have hle := fullPartitionNumber_le_two_pow (Problem.total F)
  have hpos : (0 : ℝ) < fullPartitionNumber (Problem.total F) := by exact_mod_cast h
  calc logb 2 (fullPartitionNumber (Problem.total F))
      ≤ logb 2 ((2 : ℝ) ^ (detComplexity (Problem.total F) + 1)) :=
        logb_le_logb_of_le one_lt_two hpos (by exact_mod_cast hle)
    _ = detComplexity (Problem.total F) + 1 := by
        rw [logb_pow, logb_self_eq_one one_lt_two]
        push_cast
        ring

/-! ### The pointer function -/

/-- For `k = 1` the only `1`-input is the single cell `(1, p)` with `p ≠ ⊥`. -/
example : pointerFn 1 (fun _ => (true, some (0, 0))) = true := by decide
example : pointerFn 1 (fun _ => (true, none)) = false := by decide
example : pointerFn 1 (fun _ => (false, some (0, 0))) = false := by decide

/-- Column `0` is all ones, its first non-null pointer (row `0`) points to the cell `(1, 1)` of
bit `0`, and the walk of `k − 1 = 1` step covers the other column. -/
def ptrYes : Fin 2 × Fin 2 → PtrSym 2 := fun c =>
  if c = (0, 0) then (true, some (1, 1)) else if c = (1, 1) then (false, none) else (true, none)

example : pointerFn 2 ptrYes = true := by decide

/-- The same with the pointer in row `1` instead: the first non-null pointer is still followed. -/
example : pointerFn 2 (fun c => if c = (1, 0) then (true, some (1, 1))
    else if c = (1, 1) then (false, none) else (true, none)) = true := by decide

/-- The first non-null pointer of column `0` (row `0`) points to `(0, 1)`, of bit `1`. The later
pointer of row `1` to the good cell `(1, 1)` does not count, so the value is `0`. -/
example : pointerFn 2 (fun c => if c = (0, 0) then (true, some (0, 1))
    else if c = (1, 0) then (true, some (1, 1))
    else if c = (1, 1) then (false, none) else (true, none)) = false := by decide

/-- No pointer at all: value `0`. -/
example : pointerFn 2 (fun _ => (true, none)) = false := by decide

/-- A walk that stays in column `0` misses column `1`: value `0`. -/
example : pointerFn 2 (fun c => if c = (0, 0) then (true, some (1, 0)) else (true, none)) = false := by
  decide

/-- `AND_2 ∘ f` for `k = 1`. -/
example : andPointer 2 1 (fun _ => (true, some (0, 0))) = true := by decide
example : andPointer 2 1 (fun c => if c.1 = 0 then (true, some (0, 0)) else (true, none)) = false := by
  decide

/-! ### The vocabulary of the simulation -/

example : restrictTo ({0} : Finset (Fin 2)) (fun i : Fin 2 => i) =
    fun i => if i = 0 then some 0 else none := by decide

/-- On all coordinates the restriction is injective, so `|A_ι| = |A|`. -/
theorem card_proj_univ {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (A : Finset (ι → β)) : (proj Finset.univ A).card = A.card := by
  apply Finset.card_image_of_injective
  intro x x' h
  funext i
  have := congrFun h i
  simpa [restrictTo] using this

/-- The full set is thick: with `I = ι`, every right node of `Graph_i` has all of `β` as its
neighbours. -/
theorem isThick_univ {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] :
    IsThick (Fintype.card β) Finset.univ (Finset.univ : Finset (ι → β)) := by
  intro i _ x _
  have : fiberVals Finset.univ i Finset.univ x = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    refine mem_fiberVals.2 ⟨Function.update x i a, Finset.mem_univ _, ?_, by simp⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simp [restrictTo]
    · simp [restrictTo, hj]
  rw [this, Finset.card_univ]

/-- **The hypotheses of the Projection Lemma are satisfiable**: for `N ≥ 1` and every finite `ι`,
the full sets with `I = ι` are nonempty, `N^17`-thick, and have `β(B_ι) = 0`. -/
example (N : ℕ) (hN : 1 ≤ N) {ι : Type} [Fintype ι] [DecidableEq ι] :
    (Finset.univ : Finset (ι → Fin (N ^ 20))).Nonempty ∧
      IsThick ((N : ℝ) ^ 17) Finset.univ (Finset.univ : Finset (ι → Fin (N ^ 20))) ∧
      (2 ^ N ^ 20) ^ (Finset.univ : Finset ι).card ≤
        2 ^ N ^ 2 * (proj Finset.univ (Finset.univ : Finset (ι → Fin (N ^ 20) → Bool))).card := by
  have hm : 0 < N ^ 20 := pow_pos (by omega) 20
  refine ⟨Finset.univ_nonempty_iff.2 ⟨fun _ => ⟨0, hm⟩⟩, ?_, ?_⟩
  · intro i hi x hx
    refine le_trans ?_ (isThick_univ i hi x hx)
    rw [Fintype.card_fin]
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast hN) (by norm_num)
  · simp only [card_proj_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

/-- The Thickness Lemma's conclusion `|A_I| ≤ 2 |A'_I|` forces `A'` to be nonempty when `A` is. -/
example {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β] (I : Finset ι)
    (A A' : Finset (ι → β)) (hA : A.Nonempty) (h : (proj I A).card ≤ 2 * (proj I A').card) :
    A'.Nonempty := by
  have h1 : 0 < (proj I A).card := Finset.card_pos.2 (hA.image _)
  have h2 : 0 < (proj I A').card := by omega
  exact Finset.image_nonempty.1 (Finset.card_pos.1 h2)

/-- The Projection Lemma's property (0) forces `U` to meet the values of `A` at `i`, so `U` is
nonempty when `A` is; property (3) forces `B^{i,V}` to be nonempty when `B_I` is. -/
example {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β] (I : Finset ι) (i : ι)
    (A : Finset (ι → β)) (U : Finset β) (hA : A.Nonempty)
    (h0 : proj (I.erase i) (A.filter fun x => x i ∈ U) = proj (I.erase i) A) :
    ∃ x ∈ A, x i ∈ U := by
  have hne : (proj (I.erase i) (A.filter fun x => x i ∈ U)).Nonempty := h0 ▸ hA.image _
  obtain ⟨p, hp⟩ := hne
  obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hp
  exact ⟨x, (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩

end CommunicationComplexityChecks
