import CommunicationComplexity

/-!
# Sanity checks for the NOF model basics

These examples test Stage 2 of `NOF_PLAN.md` (`NOF/Protocol.lean`, `NOF/Cylinder.lean`,
`NOF/TwoParty.lean`, `NOF/Randomized.lean`, `NOF/Equality.lean`):

* **the bridge on equality**: with two players, `nofEq 2 n` needs at least `n` bits (through the
  two-party bridge and two-party equality), and the trivial protocol gives `n + 1`, so
  `n ≤ nofDetComplexity (nofEq 2 n) ≤ n + 1`; in particular two bits do not suffice for `n = 3`,
  while they do for three players;
* **the trivial protocol** on `gip 3 2`: cost `3`;
* **a nonempty fiber that is a cylinder intersection but not a box** (`k = 3`): the fiber of the
  transcript `[true, true]` of the two-bit equality protocol on three bits;
* **no players**: the partition bound produces exactly one piece, the whole input space; and the
  star lemma really needs its hypothesis that the transcript is attained; the partition bound
  also applies to an empty input space;
* **relabeling along `Fin 2 ≃ Option (Fin 1)`** on the pattern tensor `patternOR 1 2 2`, whose
  players have different input types: the relabeled problem has the same answers and the same
  deterministic and public-coin costs;
* **the discrepancy method** on a one-player example: every cylinder intersection has bias `0`
  under the uniform distribution, so every public-coin protocol, of any cost, errs with
  probability at least `1/2` on the identity function (and a fair coin achieves `1/2`, see
  `NOFInterfaces.lean`);
* the combinators run as specified on a small instance.
-/

namespace CommunicationComplexityChecks.NOFModel

open CommunicationComplexity CommunicationComplexity.NOF Finset
open scoped BigOperators

/-! ### The two-party bridge on equality -/

/-- **Two players, equality on `3` bits, cannot be done with `2` bits.** -/
example : ¬ HasNOFProtocol (nofEq 2 3) 2 := fun h => by
  have := nofEquality.2 3 2 h
  omega

/-- **Three players do it with two bits**, for every length. -/
example (n : ℕ) : HasNOFProtocol (nofEq 3 n) 2 :=
  nofEquality.1 3 n le_rfl

/-- The trivial protocol for two-player equality: player `0` writes `x 1` in `n` bits, player
`1` writes the answer. -/
theorem nofEq_two_trivial (n : ℕ) : HasNOFProtocol (nofEq 2 n) (n + 1) :=
  hasNOFProtocol_of_card_le _ (i := 1) (j := 0) (by decide) (by simp)

/-- **The two-player equality complexity is `n` or `n + 1`.** -/
example (n : ℕ) : n ≤ nofDetComplexity (nofEq 2 n) ∧ nofDetComplexity (nofEq 2 n) ≤ n + 1 :=
  ⟨le_of_hasNOFProtocol_nofEq_two (hasNOFProtocol_nofDetComplexity _),
    nofDetComplexity_le (nofEq_two_trivial n)⟩

/-- The bridge itself, instantiated: two-player NOF equality and two-party equality have the same
deterministic costs. -/
example (n c : ℕ) :
    HasNOFProtocol (nofEq 2 n) c ↔ HasProtocol (Examples.equality n) c := by
  rw [hasNOFProtocol_iff_hasProtocol]
  constructor
  · exact fun h => h.of_reduction (Model.equalityReduction n)
  · intro h
    refine h.of_reduction ⟨id, id, fun _ _ _ => Set.mem_univ _, fun a b _ => ?_⟩
    exact (Model.equalityReduction n).value_eq a b (Set.mem_univ _) |>.symm

/-! ### The trivial protocol -/

/-- **Trivial protocol on a small instance**: `gip 3 2` has a protocol of cost `3`, since a row
has `4 = 2^2` values. -/
example : HasNOFProtocol (gip 3 2) 3 :=
  hasNOFProtocol_of_card_le _ (i := 0) (j := 1) (by decide) (b := 2) (by simp)

example : nofDetComplexity (gip 3 2) ≤ 3 :=
  (nofDetComplexity_le_clog_card_add_one (gip 3 2) (i := 0) (j := 1) (by decide)).trans <| by
    rw [show Fintype.card (Fin 2 → Bool) = 2 ^ 2 by simp, Nat.clog_pow _ _ Nat.one_lt_two]

/-! ### A fiber that is a cylinder intersection but not a box -/

/-- The two-bit equality protocol for three players with one bit each. -/
def eq3 : NOFProtocol (fun _ : Fin 3 => Bool) Bool :=
  .speak 0 (fun x => decide (x 1 = x 2))
    (fun x y h => by simp only [h 1 (by decide), h 2 (by decide)]) fun b₀ =>
  .speak 1 (fun x => decide (x 0 = x 2))
    (fun x y h => by simp only [h 0 (by decide), h 2 (by decide)]) fun b₁ =>
  .output (b₀ && b₁)

example : eq3.transcript ![true, true, true] = [true, true] := by decide
example : eq3.transcript ![false, false, false] = [true, true] := by decide
example : eq3.transcript ![true, false, false] = [true, false] := by decide

/-- **A nonempty fiber that is a cylinder intersection but not a box.** The fiber of
`[true, true]` is `{(0,0,0), (1,1,1)}`: a cylinder intersection by `isCylIntersection_fiber`,
but a box containing both points would contain `(1,0,0)`. -/
example : IsCylIntersection (eq3.fiber [true, true]) ∧
    ¬ ∃ A : Fin 3 → Set Bool, eq3.fiber [true, true] = Set.univ.pi A := by
  have hf0 : ![false, false, false] ∈ eq3.fiber [true, true] :=
    (by decide : eq3.transcript ![false, false, false] = [true, true])
  have hf1 : ![true, true, true] ∈ eq3.fiber [true, true] :=
    (by decide : eq3.transcript ![true, true, true] = [true, true])
  refine ⟨eq3.isCylIntersection_fiber ⟨_, hf0⟩, ?_⟩
  rintro ⟨A, hA⟩
  have h0 : ![false, false, false] ∈ Set.univ.pi A := hA ▸ hf0
  have h1 : ![true, true, true] ∈ Set.univ.pi A := hA ▸ hf1
  have hmix : ![true, false, false] ∈ Set.univ.pi A := by
    intro i _
    fin_cases i
    · exact h1 0 (Set.mem_univ _)
    · exact h0 1 (Set.mem_univ _)
    · exact h0 2 (Set.mem_univ _)
  rw [← hA, NOFProtocol.mem_fiber] at hmix
  exact absurd hmix (by decide)

/-! ### No players -/

/-- **The partition bound with no players** produces exactly one piece, the whole (one-point)
input space. -/
example : ∀ (r : ℕ) (C : Fin r → Set (Empty → Unit)), r ≤ 2 ^ 0 →
    (∀ t, IsCylIntersection (C t)) → (⋃ t, C t) = Set.univ → r = 1 ∧ ∀ t, C t = Set.univ := by
  intro r C hr hC hcov
  have hr1 : r = 1 := by
    rcases Nat.lt_or_ge r 1 with h | h
    · have hx : (Empty.elim : Empty → Unit) ∈ ⋃ t, C t := hcov ▸ Set.mem_univ _
      obtain ⟨t, -⟩ := Set.mem_iUnion.1 hx
      exact absurd t.2 (by omega)
    · simp at hr
      omega
  refine ⟨hr1, fun t => ?_⟩
  obtain ⟨S, -, hS⟩ := hC t
  rw [hS]
  simp

/-- The hypotheses of the partition bound are satisfiable with no players. -/
example : ∃ (r : ℕ) (C : Fin r → Set (Empty → Unit)), r ≤ 2 ^ 0 ∧
    (∀ t, IsCylIntersection (C t)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      (⋃ t, C t) = Set.univ ∧
        ∀ t, ∃ b : Bool, ∀ x ∈ C t,
          x ∈ (NOFProblem.total fun _ => true : NOFProblem (fun _ : Empty => Unit)).domain →
            (NOFProblem.total fun _ => true : NOFProblem (fun _ : Empty => Unit)).value x = b :=
  nofPartitionBound _ 0 ⟨.output true, le_rfl, fun _ _ => rfl⟩

/-- **An empty input space**: the partition bound still applies (the partition produced has no
nonempty piece, so `r = 0` would do). -/
example : ∃ (r : ℕ) (C : Fin r → Set (Fin 2 → Empty)), r ≤ 2 ^ 0 ∧
    (∀ t, IsCylIntersection (C t)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      (⋃ t, C t) = Set.univ ∧
        ∀ t, ∃ b : Bool, ∀ x ∈ C t,
          x ∈ (NOFProblem.total fun _ => true : NOFProblem (fun _ : Fin 2 => Empty)).domain →
            (NOFProblem.total fun _ => true : NOFProblem (fun _ : Fin 2 => Empty)).value x = b :=
  nofPartitionBound _ 0 ⟨.output true, le_rfl, fun _ _ => rfl⟩

/-- **The star lemma needs an attained transcript.** With no players its other hypothesis is
vacuous, but `[true]` is not the transcript of the only input. -/
example : (∀ i : Empty, ∃ x : Empty → Unit,
      (NOFProtocol.output () : NOFProtocol (fun _ : Empty => Unit) Unit).transcript x = [true] ∧
        ∀ j, j ≠ i → x j = Empty.elim j) ∧
    (NOFProtocol.output () : NOFProtocol (fun _ : Empty => Unit) Unit).transcript Empty.elim ≠
      [true] :=
  ⟨fun i => i.elim, by simp⟩

/-! ### Relabeling along `Fin 2 ≃ Option (Fin 1)` -/

/-- Table holder `none`, pointer holder `some 0`, in the order `0 ↦ none`, `1 ↦ some 0`. -/
abbrev relabelEquiv : Fin 2 ≃ Option (Fin 1) := finSuccEquiv 1

/-- A pattern-tensor input: the table is `1` only at row `0`, column `1`; the pointers are
`(1, 0)`. -/
def patW2 : ∀ i, PatIn 1 2 2 i
  | none => fun t s => decide (t = 0 ∧ s 0 = 1)
  | some _ => ![1, 0]

/-- The relabeled problem has the same answer on the transported input. -/
example : ((patternOR 1 2 2).relabel relabelEquiv).value
    ((Equiv.piCongrLeft (PatIn 1 2 2) relabelEquiv).symm patW2) = true := by
  rw [NOFProblem.relabel_value, Equiv.apply_symm_apply]
  decide

/-- Player `0` of the relabeled problem holds the table, player `1` the pointers. -/
example : ((Equiv.piCongrLeft (PatIn 1 2 2) relabelEquiv).symm patW2) 1 = ![1, 0] := rfl

/-- **Relabeling preserves deterministic and public-coin costs.** -/
example (c : ℕ) (ε : ℝ) :
    (HasNOFProtocol ((patternOR 1 2 2).relabel relabelEquiv) c ↔
        HasNOFProtocol (patternOR 1 2 2) c) ∧
      (HasNOFPublicCoinProtocol ((patternOR 1 2 2).relabel relabelEquiv) ε c ↔
        HasNOFPublicCoinProtocol (patternOR 1 2 2) ε c) :=
  ⟨hasNOFProtocol_relabel_iff _, hasNOFPublicCoinProtocol_relabel_iff _⟩

/-- A concrete transfer: the trivial protocol for `patternOR 1 2 2` (the table holder writes the
pointers, `4 = 2^2` values, and the pointer holder answers) moves to the relabeled problem. -/
example : HasNOFProtocol ((patternOR 1 2 2).relabel relabelEquiv) 3 :=
  (hasNOFProtocol_relabel_iff _).2 <|
    hasNOFProtocol_of_card_le (patternOR 1 2 2) (i := some 0) (j := none) (by decide)
      (b := 2) (by rw [Fintype.card_congr' (patIn_some 1 2 2 0)]; simp)

/-! ### The discrepancy method on a one-player example -/

/-- One player holding one bit; the answer is the bit. The only player sees nothing. -/
def idBit : NOFProblem (fun _ : Unit => Bool) := NOFProblem.total fun x => x ()

/-- The uniform distribution on the two inputs. -/
noncomputable def unifBit : FinDist (Unit → Bool) :=
  FinDist.uniform Finset.univ Finset.univ_nonempty

theorem sum_sgn_idBit : ∑ x : Unit → Bool, sgn (x ()) = 0 := by
  rw [Fintype.sum_equiv (Equiv.funUnique Unit Bool) (fun x => sgn (x ())) (fun b => sgn b)
    (fun _ => rfl)]
  simp [sgn]

/-- **With one player, every cylinder intersection has bias `0`**: membership cannot depend on
the only coordinate, so a cylinder intersection is `∅` or everything. -/
theorem cylDiscBound_idBit : CylDiscBound idBit unifBit 0 := by
  intro C ⟨S, hS, hC⟩
  have hconst : ∀ x y : Unit → Bool, x ∈ C ↔ y ∈ C := fun x y => by
    rw [hC, Set.mem_iInter, Set.mem_iInter]
    exact ⟨fun h i => (hS i x y fun j hj => absurd rfl hj).1 (h i),
      fun h i => (hS i x y fun j hj => absurd rfl hj).2 (h i)⟩
  have hprob : ∀ x, unifBit.prob x = 1 / 2 := fun x => by
    simp [unifBit, FinDist.uniform_prob]
  rw [cylBias]
  by_cases h : (fun _ => true : Unit → Bool) ∈ C
  · have hind : ∀ x, C.indicator (fun x => sgn (idBit.value x)) x = sgn (x ()) := fun x => by
      rw [Set.indicator_of_mem ((hconst _ _).1 h)]
      rfl
    simp only [hind, hprob, ← Finset.mul_sum, sum_sgn_idBit, mul_zero, abs_zero, le_refl]
  · have hind : ∀ x, C.indicator (fun x => sgn (idBit.value x)) x = 0 := fun x =>
      Set.indicator_of_notMem (fun hx => h ((hconst _ _).1 hx)) _
    simp [hind]

/-- **The discrepancy method, one player**: every public-coin protocol of every cost errs with
probability at least `1/2` somewhere. -/
example (ε : ℝ) (c : ℕ) (h : HasNOFPublicCoinProtocol idBit ε c) : 1 / 2 ≤ ε := by
  have := nofDiscrepancyMethod idBit unifBit 0 ε c (fun _ _ => Set.mem_univ _)
    cylDiscBound_idBit h
  linarith

/-- The same through the generalized method, with `ψ = ν · sgn P`, correlation `1`. -/
example (ε : ℝ) (c : ℕ) (h : HasNOFPublicCoinProtocol idBit ε c) : 1 / 2 ≤ ε := by
  have := nofGeneralizedDiscrepancy idBit (fun x => unifBit.prob x * sgn (idBit.value x))
    1 0 ε c (fun _ _ => Set.mem_univ _) ?_ ?_ (fun C hC => ?_) h
  · linarith
  · simp only [abs_mul, abs_sgn, mul_one, abs_of_nonneg (unifBit.nonneg _)]
    exact unifBit.sum_eq_one
  · have hsq : ∀ b : Bool, sgn b * sgn b = 1 := fun b => by cases b <;> norm_num [sgn]
    simp only [mul_assoc, hsq, mul_one, unifBit.sum_eq_one, le_refl]
  · rw [← cylBias_eq_cylMass]
    exact cylDiscBound_idBit C hC

/-! ### Combinators -/

/-- Player `0` writes the two bits of `x 1`, then player `1` writes whether `x 0` equals them;
the output is that bit. Cost `3`. -/
def sendThenCompare : NOFProtocol (fun _ : Fin 2 => Fin 2 → Bool) Bool :=
  NOFProtocol.sendBits 0 2 (fun x => x 1)
    (blind_apply (X := fun _ : Fin 2 => Fin 2 → Bool) (i := 0) (j := 1) (by decide)) fun w =>
    .speak 1 (fun x => decide (x 0 = w))
      ((blind_apply (X := fun _ : Fin 2 => Fin 2 → Bool) (i := 1) (j := 0) (by decide)).comp
        fun a => decide (a = w)) fun b => .output b

example (x : Fin 2 → Fin 2 → Bool) : sendThenCompare.run x = decide (x 0 = x 1) := by
  simp [sendThenCompare]

example : sendThenCompare.depth ≤ 3 := by
  unfold sendThenCompare
  exact NOFProtocol.depth_sendBits_le (d := 1) _ _ _ _ _ fun _ => by simp

/-- `bind` adds depths and runs the continuation on the first output. -/
example (π : NOFProtocol (fun _ : Fin 2 => Fin 2 → Bool) Bool) (x : Fin 2 → Fin 2 → Bool) :
    (π.bind fun b => .output (!b)).run x = !π.run x ∧
      (π.bind fun b => .output (!b)).depth ≤ π.depth + 0 :=
  ⟨by simp, NOFProtocol.depth_bind_le _ _ fun _ => le_rfl⟩

/-- Complementing the answer of `nofEq 2 n` does not change its cost. -/
example (n c : ℕ) : HasNOFProtocol (nofEq 2 n).compl c ↔ HasNOFProtocol (nofEq 2 n) c :=
  hasNOFProtocol_compl_iff

end CommunicationComplexityChecks.NOFModel
