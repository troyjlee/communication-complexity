import CommunicationComplexity

/-!
# Sanity checks for Theorems 1 and 2 (Stage 7 of `PARTITION_PLAN.md`)

These examples test `Partition/Main.lean`:

* `partitionTargets` projects onto each of the seven targets, and `gpwTheorem1`, `gpwTheorem2`
  and `simulationTheorem` prove the pinned statements, restated verbatim;
* `simulation_lowerBound` and `simulationTheorem` at the concrete index set `ι = Fin 5`; the lower
  bound is not vacuous there: the lifted dictator has `0 < (1/2) log₂ 5 ≤ D`, and the upper half
  bounds the same `D` by `⌈log₂ 5^20⌉ + 1`;
* the sizes of the families: `|PtrSym k| = 2 (k² + 1)`; `s_1 = 2`, `s_2 = 4`, `s_3 = 5` and
  `s_8 = 8` bits per symbol (`k = 8 = 2^3` is the least `k` used by the theorems, and
  `s_{2^j} ≤ 2j + 2` is attained there); `|PtrBitIdx 2| = 16`, `|AndBitIdx 2| = 32`, and
  `N = 512`, `N = 4096` at `k = 8`;
* the Boolean functions `f₂` and `f₁` of the families are nonconstant for every `k ≥ 1` (with a
  surjective decoding, which exists), and `F₂`, `F₁` are total problems of the form required by
  the targets (`pointerLift_eq_total`, `andPointerLift_eq_total`);
* the explicit constants `c = 1/2` (Theorem 3), `1/200000` (Theorem 2) and `1/20000`
  (Theorem 1) are positive, and the explicit bounds hold at `j = 3` (`k = 8`);
* Yao's bound `log₂ χ ≤ D + 1` for the families (`log₂ χ₁(F₂) ≤ D(F₂) + 1`,
  `log₂ χ(F₁) ≤ D(F₁) + 1`), so exponent-`1` versions of Theorems 1 and 2 are trivial for them
  and the targets ask for more; and the families' partition numbers are large: `log₂ χ₁(F₂)`,
  `log₂ χ(F₁) ≥ 20 log₂ N`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Partition Real

/-! ### The targets -/

example : ThicknessLemma := partitionTargets.1
example : ProjectionLemma := partitionTargets.2.1
example : SimulationTheorem := partitionTargets.2.2.1
example : PointerBounds := partitionTargets.2.2.2.1
example : AndPointerBounds := partitionTargets.2.2.2.2.1
example : GpwTheorem1 := partitionTargets.2.2.2.2.2.1
example : GpwTheorem2 := partitionTargets.2.2.2.2.2.2

/-- `gpwTheorem2` proves the pinned statement of Theorem 2, verbatim. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (F : X → Y → Bool), K ≤ logb 2 (partitionNumber (Problem.total F) true) ∧
      c * logb 2 (partitionNumber (Problem.total F) true) ^ 2 ≤
        detComplexity (Problem.total F) *
          logb 2 (logb 2 (partitionNumber (Problem.total F) true)) ^ 3 :=
  gpwTheorem2_iff.mp gpwTheorem2

/-- `gpwTheorem1` proves the pinned statement of Theorem 1, verbatim. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (F : X → Y → Bool), K ≤ logb 2 (fullPartitionNumber (Problem.total F)) ∧
      c * logb 2 (fullPartitionNumber (Problem.total F)) ^ (3 / 2 : ℝ) ≤
        detComplexity (Problem.total F) *
          logb 2 (logb 2 (fullPartitionNumber (Problem.total F))) ^ 2 :=
  gpwTheorem1_iff.mp gpwTheorem1

/-- `simulationTheorem` proves the pinned statement of Theorem 3, verbatim. -/
example : ∃ (N₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
    N₀ ≤ Fintype.card ι → ∀ f : (ι → Bool) → Bool,
      c * queryComplexity f * logb 2 (Fintype.card ι) ≤
          detComplexity (liftIndex (Fintype.card ι ^ 20) f) ∧
        detComplexity (liftIndex (Fintype.card ι ^ 20) f) ≤
          queryComplexity f * (Nat.clog 2 (Fintype.card ι ^ 20) + 1) :=
  simulationTheorem_iff.mp simulationTheorem

/-! ### Theorem 3 at `ι = Fin 5` -/

/-- The explicit lower bound applies at `N = 5`, the threshold `N₀`. -/
example (f : (Fin 5 → Bool) → Bool) :
    (1 / 2 : ℝ) * queryComplexity f * logb 2 (Fintype.card (Fin 5)) ≤
      detComplexity (liftIndex (Fintype.card (Fin 5) ^ 20) f) :=
  simulation_lowerBound (by simp) f

/-- `simulationTheorem` applies to `Fin 5`, with some positive `c`. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, N₀ ≤ Fintype.card (Fin (N₀ + 5)) ∧
    ∀ f : (Fin (N₀ + 5) → Bool) → Bool,
      c * queryComplexity f * logb 2 (Fintype.card (Fin (N₀ + 5))) ≤
        detComplexity (liftIndex (Fintype.card (Fin (N₀ + 5)) ^ 20) f) := by
  obtain ⟨N₀, c, hc, H⟩ := simulationTheorem
  exact ⟨c, hc, N₀, by simp, fun f => (H (by simp) f).1⟩

/-- The dictator on `Fin 5` needs a query. -/
theorem main_one_le_queryComplexity_dict : 1 ≤ queryComplexity (fun z : Fin 5 → Bool => z 0) := by
  by_contra hlt
  obtain ⟨T, hT, hc⟩ := hasDTree_queryComplexity (fun z : Fin 5 → Bool => z 0)
  cases T with
  | leaf o =>
    have h1 := hc fun _ => true
    have h2 := hc fun _ => false
    simp only [DTree.eval_leaf] at h1 h2
    exact Bool.false_ne_true (h2.symm.trans h1)
  | query i next =>
    have := DTree.depth_query (O := Bool) i next
    omega

/-- **The lower bound is not vacuous**: the lifted dictator on `N = 5` variables has
`0 < (1/2) log₂ 5 ≤ D`, and the upper half bounds the same `D` by `⌈log₂ 5^20⌉ + 1`. -/
example :
    0 < (1 / 2 : ℝ) * logb 2 (Fintype.card (Fin 5)) ∧
      (1 / 2 : ℝ) * logb 2 (Fintype.card (Fin 5)) ≤
        detComplexity (liftIndex (Fintype.card (Fin 5) ^ 20) fun z : Fin 5 → Bool => z 0) ∧
      detComplexity (liftIndex (Fintype.card (Fin 5) ^ 20) fun z : Fin 5 → Bool => z 0) ≤
        queryComplexity (fun z : Fin 5 → Bool => z 0) *
          (Nat.clog 2 (Fintype.card (Fin 5) ^ 20) + 1) := by
  have hpos : 0 < logb 2 (Fintype.card (Fin 5) : ℝ) :=
    logb_pos one_lt_two (by simp)
  have hq : (1 : ℝ) ≤ queryComplexity (fun z : Fin 5 → Bool => z 0) := by
    exact_mod_cast main_one_le_queryComplexity_dict
  refine ⟨by positivity, le_trans ?_ (simulation_lowerBound (by simp) _),
    liftIndex_detComplexity_le _ _⟩
  nlinarith

/-! ### The sizes of the families -/

/-- `⌈log₂ n⌉ = s` from `2^{s−1} < n ≤ 2^s`. -/
theorem main_clog_eq {n s : ℕ} (hs : 1 ≤ s) (h1 : 2 ^ (s - 1) < n) (h2 : n ≤ 2 ^ s) :
    Nat.clog 2 n = s := by
  have hlo := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 h1
  have hhi := (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 h2
  omega

example (k : ℕ) : Fintype.card (PtrSym k) = 2 * (k ^ 2 + 1) := card_ptrSym k

/-- `s_1 = ⌈log₂ 4⌉ = 2`. -/
theorem main_ptrBits_one : ptrBits 1 = 2 := by
  rw [ptrBits, card_ptrSym]
  exact main_clog_eq (by norm_num) (by norm_num) (by norm_num)

/-- `s_2 = ⌈log₂ 10⌉ = 4`. -/
theorem main_ptrBits_two : ptrBits 2 = 4 := by
  rw [ptrBits, card_ptrSym]
  exact main_clog_eq (by norm_num) (by norm_num) (by norm_num)

/-- `s_3 = ⌈log₂ 20⌉ = 5`. -/
example : ptrBits 3 = 5 := by
  rw [ptrBits, card_ptrSym]
  exact main_clog_eq (by norm_num) (by norm_num) (by norm_num)

/-- `s_8 = ⌈log₂ 130⌉ = 8 = 2 · 3 + 2`: the bound `s_{2^j} ≤ 2j + 2` is attained at `j = 3`. -/
theorem main_ptrBits_eight : ptrBits 8 = 8 := by
  rw [ptrBits, card_ptrSym]
  exact main_clog_eq (by norm_num) (by norm_num) (by norm_num)

example : ptrBits (2 ^ 3) = 2 * 3 + 2 := main_ptrBits_eight

example : Fintype.card (PtrBitIdx 2) = 16 := by
  rw [card_ptrBitIdx, main_ptrBits_two]; norm_num

example : Fintype.card (AndBitIdx 2) = 32 := by
  rw [card_andBitIdx, main_ptrBits_two]; norm_num

/-- At `k = 8`, `F₂` has `N = 64 · 8 = 512` variables. -/
example : Fintype.card (PtrBitIdx 8) = 512 := by
  rw [card_ptrBitIdx, main_ptrBits_eight]; norm_num

/-- At `k = 8`, `F₁` has `N = 512 · 8 = 4096` variables. -/
example : Fintype.card (AndBitIdx 8) = 4096 := by
  rw [card_andBitIdx, main_ptrBits_eight]; norm_num

/-- The families start at `k = 2`, where `N ≥ 5`; at `k = 1` there are only `N = 2` bits. -/
example : Fintype.card (PtrBitIdx 1) = 2 ∧ 5 ≤ Fintype.card (PtrBitIdx 2) :=
  ⟨by rw [card_ptrBitIdx, main_ptrBits_one]; norm_num, five_le_card_ptrBitIdx le_rfl⟩

/-! ### The families are nonconstant, total problems -/

/-- `f₂` is nonconstant for every `k ≥ 1`, for some surjective decoding. -/
example (k : ℕ) (hk : 1 ≤ k) : ∃ h : (Fin (ptrBits k) → Bool) → PtrSym k,
    Function.Surjective h ∧
      ∃ z z', bitEncode h (pointerFn k) z ≠ bitEncode h (pointerFn k) z' := by
  obtain ⟨h, hh⟩ : ∃ h : (Fin (ptrBits k) → Bool) → PtrSym k, Function.Surjective h :=
    exists_surjective_bits _
  exact ⟨h, hh, pointerBits_nonconst hk hh⟩

/-- `f₁` is nonconstant for every `k ≥ 1`, for some surjective decoding. -/
example (k : ℕ) (hk : 1 ≤ k) : ∃ h : (Fin (ptrBits k) → Bool) → PtrSym k,
    Function.Surjective h ∧
      ∃ z z', bitEncode h (andPointer k k) z ≠ bitEncode h (andPointer k k) z' := by
  obtain ⟨h, hh⟩ : ∃ h : (Fin (ptrBits k) → Bool) → PtrSym k, Function.Surjective h :=
    exists_surjective_bits _
  exact ⟨h, hh, andPointerBits_nonconst hk hh⟩

/-- `F₂` is the total problem `(x, y) ↦ f₂ (i ↦ y_i(x_i))`, by definition. -/
example (k : ℕ) (h : (Fin (ptrBits k) → Bool) → PtrSym k) :
    Problem.total (fun x y => bitEncode h (pointerFn k) fun i => y i (x i)) =
      pointerLift k h :=
  rfl

/-- `F₁` is the total problem `(x, y) ↦ f₁ (i ↦ y_i(x_i))`, by definition. -/
example (k : ℕ) (h : (Fin (ptrBits k) → Bool) → PtrSym k) :
    Problem.total (fun x y => bitEncode h (andPointer k k) fun i => y i (x i)) =
      andPointerLift k h :=
  rfl

/-! ### The constants -/

example : (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 / 200000 ∧ (0 : ℝ) < 1 / 20000 := by norm_num

/-- Theorem 2 at `j = 3` (`k = 8`, `N = 512`), with `c = 1/200000`. -/
example {h : (Fin (ptrBits (2 ^ 3)) → Bool) → PtrSym (2 ^ 3)} (hh : Function.Surjective h) :
    (3 : ℝ) ≤ logb 2 (partitionNumber (pointerLift (2 ^ 3) h) true) ∧
      1 / 200000 * logb 2 (partitionNumber (pointerLift (2 ^ 3) h) true) ^ 2 ≤
        detComplexity (pointerLift (2 ^ 3) h) *
          logb 2 (logb 2 (partitionNumber (pointerLift (2 ^ 3) h) true)) ^ 3 := by
  exact_mod_cast pointerLift_explicit le_rfl hh

/-- Theorem 1 at `j = 3` (`k = 8`, `N = 4096`), with `c = 1/20000`. -/
example {h : (Fin (ptrBits (2 ^ 3)) → Bool) → PtrSym (2 ^ 3)} (hh : Function.Surjective h) :
    (3 : ℝ) ≤ logb 2 (fullPartitionNumber (andPointerLift (2 ^ 3) h)) ∧
      1 / 20000 * logb 2 (fullPartitionNumber (andPointerLift (2 ^ 3) h)) ^ (3 / 2 : ℝ) ≤
        detComplexity (andPointerLift (2 ^ 3) h) *
          logb 2 (logb 2 (fullPartitionNumber (andPointerLift (2 ^ 3) h))) ^ 2 := by
  exact_mod_cast andPointerLift_explicit le_rfl hh

/-! ### Yao's bound for the families -/

/-- `log₂ χ_b(P) ≤ D(P)` for `χ_b(P) > 0`, from `χ_b ≤ 2^D`. -/
theorem main_logb_partitionNumber_le {X Y : Type} [Fintype X] [Fintype Y] (P : Problem X Y)
    (b : Bool) (hP : 0 < partitionNumber P b) :
    logb 2 (partitionNumber P b) ≤ detComplexity P := by
  have hle := partitionNumber_le_two_pow_detComplexity P b
  have hpos : (0 : ℝ) < partitionNumber P b := by exact_mod_cast hP
  calc logb 2 (partitionNumber P b : ℝ) ≤ logb 2 ((2 : ℝ) ^ detComplexity P) :=
        logb_le_logb_of_le one_lt_two hpos (by exact_mod_cast hle)
    _ = detComplexity P := by rw [logb_pow, logb_self_eq_one one_lt_two, mul_one]

/-- `log₂ χ(P) ≤ D(P) + 1` for `χ(P) > 0`, from `χ ≤ 2^{D+1}`. -/
theorem main_logb_fullPartitionNumber_le {X Y : Type} [Fintype X] [Fintype Y] (P : Problem X Y)
    (hP : 0 < fullPartitionNumber P) :
    logb 2 (fullPartitionNumber P) ≤ detComplexity P + 1 := by
  have hle := fullPartitionNumber_le_two_pow P
  have hpos : (0 : ℝ) < fullPartitionNumber P := by exact_mod_cast hP
  calc logb 2 (fullPartitionNumber P : ℝ) ≤ logb 2 ((2 : ℝ) ^ (detComplexity P + 1)) :=
        logb_le_logb_of_le one_lt_two hpos (by exact_mod_cast hle)
    _ = detComplexity P + 1 := by
        rw [logb_pow, logb_self_eq_one one_lt_two]
        push_cast
        ring

/-- **Yao's bound for `F₂`**, and its large partition number:
`20 log₂ N ≤ log₂ χ₁(F₂) ≤ D(F₂)`. So `c log₂ χ₁ ≤ D` holds for every `c ≤ 1`, and Theorem 2
asks for the square. -/
example (k : ℕ) (hk : 1 ≤ k) {h : (Fin (ptrBits k) → Bool) → PtrSym k}
    (hh : Function.Surjective h) :
    20 * logb 2 (Fintype.card (PtrBitIdx k) : ℝ) ≤
        logb 2 (partitionNumber (pointerLift k h) true) ∧
      logb 2 (partitionNumber (pointerLift k h) true) ≤ detComplexity (pointerLift k h) :=
  ⟨le_logb_pointerLift hk hh, main_logb_partitionNumber_le _ _
    (Final.partitionNumber_pos (pointerBits_nonconst hk hh) true
      (by rw [card_ptrBitIdx]; have := two_le_ptrBits hk; positivity))⟩

/-- **Yao's bound for `F₁`**, and its large partition number:
`20 log₂ N ≤ log₂ χ(F₁) ≤ D(F₁) + 1`. Theorem 1 asks for the exponent `3/2`. -/
example (k : ℕ) (hk : 1 ≤ k) {h : (Fin (ptrBits k) → Bool) → PtrSym k}
    (hh : Function.Surjective h) :
    20 * logb 2 (Fintype.card (AndBitIdx k) : ℝ) ≤
        logb 2 (fullPartitionNumber (andPointerLift k h)) ∧
      logb 2 (fullPartitionNumber (andPointerLift k h)) ≤
        detComplexity (andPointerLift k h) + 1 := by
  have hpos := Final.partitionNumber_pos (andPointerBits_nonconst hk hh) true
    (by rw [card_andBitIdx]; have := two_le_ptrBits hk; positivity)
  refine ⟨le_logb_andPointerLift hk hh, main_logb_fullPartitionNumber_le _ ?_⟩
  rw [fullPartitionNumber]
  exact Nat.add_pos_right _ hpos

end CommunicationComplexityChecks
