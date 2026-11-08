import CommunicationComplexity.Partition.AndPointer
import CommunicationComplexity.Partition.LiftUpper
import CommunicationComplexity.Partition.Projection
import CommunicationComplexity.Partition.Simulation
import CommunicationComplexity.Partition.Thickness
import CommunicationComplexity.Query.Encoding

/-!
# Deterministic communication vs. partition number: the unconditional theorems

Stage 7 of `PARTITION_PLAN.md` (route in §2.6). This file proves the last three targets of
`Partition/Interfaces.lean`, `SimulationTheorem`, `GpwTheorem1` and `GpwTheorem2` (Theorems 3, 1
and 2 of Göös, Pitassi and Watson, *Deterministic Communication vs. Partition Number*), and
collects all seven targets in `partitionTargets`. The other four are proved in their own files:
`thicknessLemma` (`Partition/Thickness.lean`), `projectionLemma` (`Partition/Projection.lean`),
`pointerBounds` (`Partition/Pointer.lean`) and `andPointerBounds` (`Partition/AndPointer.lean`).
No statement here assumes a target.

## Theorem 3

* `simulation_lowerBound`: for `N = |ι| ≥ 5`, `(1/2) P^dt(f) log₂ N ≤ D(f ∘ g^N)` with
  `m = N^20`. This is the simulation of Stage 6 (`Sim.lowerBound_core`) run with
  `thicknessLemma` and the Projection Lemma at `N ≥ 5` (`Proj.projectionLemma_of_five_le`).
* `simulationTheorem`, with `N₀ = 5` and `c = 1/2`; the upper half is
  `liftIndex_detComplexity_le`.

## The two families

`ptrBits k = ⌈log₂ |PtrSym k|⌉ = ⌈log₂ (2k² + 2)⌉` (`card_ptrSym`) is the number of bits per
symbol of the pointer alphabet; `ptrBits k ≤ 2⌈log₂ k⌉ + 2` (`ptrBits_le`), so
`ptrBits (2^j) ≤ 2j + 2`, and `ptrBits k ≥ 2` for `k ≥ 1`. For a surjective decoding
`h : {0,1}^{s_k} → PtrSym k` (one exists by `exists_surjective_bits`), with `s_k = ptrBits k`:

* `pointerLift k h` is `F₂ = f₂ ∘ g^N` for the Boolean pointer function
  `f₂ = bitEncode h (pointerFn k)` on the `N = k² s_k` bits `PtrBitIdx k`, with `m = N^20`;
* `andPointerLift k h` is `F₁ = f₁ ∘ g^N` for `f₁ = bitEncode h (andPointer k k)` on the
  `N = k³ s_k` bits `AndBitIdx k`.

For `k ≥ 2` (so `N ≥ 5`):

* `pointerLift_detComplexity_ge`: `D(F₂) ≥ (1/2) k² log₂ N`, since
  `P^dt(f₂) ≥ P^dt(pointerFn k) = k²` (`queryComplexity_le_bitEncode`, `pointerBounds`);
* `pointerLift_partitionNumber_le`: `χ₁(F₂) ≤ (2N·N^20 + 1)^{s_k (2k − 1)}`, by
  `liftIndex_partitionNumber_le` with `UP^dt(f₂) ≤ s_k (2k − 1)`
  (`unambCertWidth_bitEncode_le`); in logarithms (`logb_pointerLift_le`),
  `log₂ χ₁(F₂) ≤ s_k (2k − 1) · 22 log₂ N`, from `2N^21 + 1 ≤ N^22`;
* `le_logb_pointerLift` (for `k ≥ 1`): `20 log₂ N ≤ log₂ χ₁(F₂)`. The function `f₂` is not
  constant, because a constant function has query complexity `0`
  (`Final.exists_ne_of_queryComplexity_pos`), so `χ₁(F₂) ≥ m = N^20`
  (`le_liftIndex_partitionNumber`). In particular `χ₁(F₂) > 0` before any logarithm is taken;
* the same for `F₁` (`andPointerLift_detComplexity_ge`, `andPointerLift_partitionNumber_le`,
  `logb_andPointerLift_le`, `le_logb_andPointerLift`): `D(F₁) ≥ (1/2) k³ log₂ N`; both
  `UP^dt(f₁) ≤ s_k k (2k − 1)` and `coUP^dt(f₁) ≤ s_k ((k − 1)(2k − 1) + k²)` are at most
  `3k² s_k`, so `χ_b(F₁) ≤ (2N·N^20 + 1)^{3k² s_k}` for both `b` and
  `log₂ χ(F₁) ≤ 1 + 3k² s_k · 22 log₂ N`; and `20 log₂ N ≤ log₂ χ₁(F₁) ≤ log₂ χ(F₁)`.

## Theorems 1 and 2

Take `k = 2^j` with `j ≥ 3`. Then `log₂ k = j` and `s_k ≤ 2j + 2 ≤ min(4j, 2^j)`, so
`N ≤ k³` for `F₂` and `N ≤ k⁴` for `F₁`. Write `t = log₂ χ₁(F₂)` (resp. `t = log₂ χ(F₁)`) and
`L = log₂ N`; then `2j ≤ L ≤ 3j` (resp. `3j ≤ L ≤ 4j`) and `t ≥ 20 L ≥ 2`, so
`log₂ t ≥ 1`.

* `pointerLift_explicit`: `j ≤ t` and `(1/200000) t² ≤ D(F₂) (log₂ t)³`.
* `andPointerLift_explicit`: `j ≤ t` and `(1/20000) t^{3/2} ≤ D(F₁) (log₂ t)²`.
* `gpwTheorem2` (`c = 1/200000`) and `gpwTheorem1` (`c = 1/20000`) take `j = max 3 ⌈K⌉₊`.

The last step is the arithmetic of `Final.pointer_arith` and `Final.andPointer_arith`. The
plan bounds `t ↦ t² / (log t)³` through its monotonicity; here a case split does the same job.
* If `t ≤ k` (resp. `t ≤ k²`), then `t² ≤ k² ≤ D` (resp. `t^{3/2} ≤ k³ ≤ D`), because
  `L ≥ 2`, and `(log₂ t)³ ≥ 1`.
* Otherwise `log₂ t ≥ log₂ k = j` (resp. `≥ 2j`), and the upper bound on `t` gives
  `t ≤ 176 j k L` (resp. `t ≤ 1072 j² k²`, so `√t ≤ 33 j k`); compare with
  `D ≥ (1/2) k² L` (resp. `D ≥ (1/2) k³ L` and `L ≥ j`).

Logarithms are taken only of positive numbers: `χ₁(F₂)`, `χ(F₁) ≥ N^20 ≥ 1`, `N ≥ 5`, and
`t ≥ 2`. The only natural subtractions are the widths `2k − 1` and `(k − 1)(2k − 1)` of
`PointerBounds` and `AndPointerBounds`, which are bounded above by `2k` and `2k²` (true for every
`k`). Helpers live in `CommunicationComplexity.Partition.Final`.
-/

namespace CommunicationComplexity.Partition

open CommunicationComplexity Real

/-! ### Theorem 3 -/

/-- **Theorem 3, lower half, explicitly**: for every set `ι` of `N ≥ 5` variables and every
`f`, `(1/2) · P^dt(f) · log₂ N ≤ D(f ∘ g^N)` for the index gadget on `m = N^20` values. The
simulation of Stage 6 (`Sim.lowerBound_core`), run with `thicknessLemma` and the Projection Lemma
at `N` (`Proj.projectionLemma_of_five_le`, which holds for every `N ≥ 5`).
`simulation_lowerBound_of thicknessLemma projectionLemma` gives the same bound with its
threshold hidden in an existential. -/
theorem simulation_lowerBound {ι : Type} [Fintype ι] [DecidableEq ι] (hN : 5 ≤ Fintype.card ι)
    (f : (ι → Bool) → Bool) :
    (1 / 2 : ℝ) * queryComplexity f * logb 2 (Fintype.card ι) ≤
      detComplexity (liftIndex (Fintype.card ι ^ 20) f) :=
  Sim.lowerBound_core thicknessLemma (fun I hI A B _ hthick hB i hi b =>
    Proj.projectionLemma_of_five_le _ hN I hI A B hthick hB i hi b) rfl (by omega) f

/-- **Theorem 3 (Simulation Theorem, Raz–McKenzie)**, with `N₀ = 5` and `c = 1/2`:
`(1/2) P^dt(f) log₂ N ≤ D(f ∘ g^N) ≤ P^dt(f) (⌈log₂ N^20⌉ + 1)`. -/
theorem simulationTheorem : SimulationTheorem :=
  ⟨5, 1 / 2, by norm_num, fun hN f =>
    ⟨simulation_lowerBound hN f, liftIndex_detComplexity_le _ f⟩⟩

namespace Final

/-! ### Logarithms -/

/-- `log₂ 2^n = n`. -/
theorem logb_two_pow (n : ℕ) : logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- `2^n ≤ N` gives `n ≤ log₂ N`. -/
theorem le_logb_of_two_pow_le {n N : ℕ} (h : 2 ^ n ≤ N) : (n : ℝ) ≤ logb 2 N := by
  have h' : (2 : ℝ) ^ n ≤ N := by exact_mod_cast h
  calc (n : ℝ) = logb 2 ((2 : ℝ) ^ n) := (logb_two_pow n).symm
    _ ≤ logb 2 N := Real.logb_le_logb_of_le one_lt_two (by positivity) h'

/-- `0 < N ≤ 2^n` gives `log₂ N ≤ n`. -/
theorem logb_le_of_le_two_pow {n N : ℕ} (hN : 0 < N) (h : N ≤ 2 ^ n) :
    logb 2 (N : ℝ) ≤ n := by
  have h' : (N : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h
  calc logb 2 (N : ℝ) ≤ logb 2 ((2 : ℝ) ^ n) :=
        Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hN) h'
    _ = n := logb_two_pow n

/-- `t ≥ 2` gives `log₂ t ≥ 1`. -/
theorem one_le_logb {t : ℝ} (ht : 2 ≤ t) : 1 ≤ logb 2 t := by
  have := Real.logb_le_logb_of_le one_lt_two (by norm_num) ht
  rwa [Real.logb_self_eq_one one_lt_two] at this

/-- `t^{3/2} = (√t)³` for `t ≥ 0`. -/
theorem rpow_three_halves {t : ℝ} (ht : 0 ≤ t) : t ^ (3 / 2 : ℝ) = √t ^ 3 := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ht]
  norm_num

/-- `2j + 2 ≤ 2^j` for `j ≥ 3`: the bits per symbol of `PtrSym (2^j)` are at most `2^j`. -/
theorem two_mul_add_two_le_two_pow : ∀ j : ℕ, 3 ≤ j → 2 * j + 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    omega

/-! ### The final arithmetic -/

/-- **The arithmetic of Theorem 2.** Let `k = 2^j` with `j ≥ 1`, `s ≤ 4j`, `2 ≤ L ≤ 3j`, and
`2 ≤ t ≤ s · 2k · 22 L` and `(1/2) k² L ≤ D`. Then `(1/200000) t² ≤ D (log₂ t)³`.
* If `t ≤ k`: `t² ≤ k² ≤ D` (as `L ≥ 2`) and `(log₂ t)³ ≥ 1`.
* If `t > k`: `log₂ t ≥ j`, and `t ≤ 176 j k L`, so
  `(1/200000) t² ≤ (30976/200000) j² L · k² L ≤ (1/2) j³ k² L ≤ D j³`, using `L ≤ 3j`. -/
theorem pointer_arith {j : ℕ} {s L t D : ℝ} (hj : 1 ≤ j) (hs : s ≤ 4 * j)
    (hL2 : 2 ≤ L) (hL : L ≤ 3 * j) (ht2 : 2 ≤ t) (ht : t ≤ s * (2 * 2 ^ j) * (22 * L))
    (hD : 1 / 2 * ((2 : ℝ) ^ j) ^ 2 * L ≤ D) :
    1 / 200000 * t ^ 2 ≤ D * logb 2 t ^ 3 := by
  have hk : (0 : ℝ) < 2 ^ j := by positivity
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlog1 : 1 ≤ logb 2 t := one_le_logb ht2
  have hk2D : ((2 : ℝ) ^ j) ^ 2 ≤ D := by nlinarith [sq_nonneg ((2 : ℝ) ^ j)]
  have hD0 : 0 ≤ D := le_trans (by positivity) hk2D
  rcases le_or_gt t (2 ^ j) with htk | htk
  · -- `t ≤ k`: `t² ≤ k² ≤ D ≤ D (log₂ t)³`.
    have h1 : t ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (by linarith) htk 2
    have h2 : D ≤ D * logb 2 t ^ 3 := le_mul_of_one_le_right hD0 (one_le_pow₀ hlog1)
    nlinarith [sq_nonneg t]
  · -- `t > k`: `log₂ t ≥ log₂ k = j`.
    have hlogj : (j : ℝ) ≤ logb 2 t := by
      rw [← logb_two_pow j]
      exact Real.logb_le_logb_of_le one_lt_two hk htk.le
    have hT : t ≤ 176 * j * 2 ^ j * L := by
      calc t ≤ s * (2 * 2 ^ j) * (22 * L) := ht
        _ ≤ (4 * j) * (2 * 2 ^ j) * (22 * L) := by gcongr
        _ = 176 * j * 2 ^ j * L := by ring
    have hj3 : (j : ℝ) ^ 3 ≤ logb 2 t ^ 3 := pow_le_pow_left₀ (by positivity) hlogj 3
    have hL0 : 0 ≤ L := by linarith
    calc 1 / 200000 * t ^ 2 ≤ 1 / 200000 * (176 * j * 2 ^ j * L) ^ 2 := by gcongr
      _ = (30976 / 200000 * L) * ((j : ℝ) ^ 2 * (((2 : ℝ) ^ j) ^ 2 * L)) := by ring
      _ ≤ (1 / 2 * j) * ((j : ℝ) ^ 2 * (((2 : ℝ) ^ j) ^ 2 * L)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 2 * ((2 : ℝ) ^ j) ^ 2 * L) * (j : ℝ) ^ 3 := by ring
      _ ≤ D * logb 2 t ^ 3 := by gcongr

/-- **The arithmetic of Theorem 1.** Let `k = 2^j` with `j ≥ 1`, `1 ≤ s ≤ 4j`,
`max(j, 2) ≤ L ≤ 4j`, `2 ≤ t ≤ 1 + 3k² s · 22 L` and `(1/2) k³ L ≤ D`. Then
`(1/20000) t^{3/2} ≤ D (log₂ t)²`. Write `t^{3/2} = (√t)³`.
* If `t ≤ k²`: `(√t)³ ≤ k³ ≤ D` (as `L ≥ 2`) and `(log₂ t)² ≥ 1`.
* If `t > k²`: `log₂ t ≥ 2j`, and `t ≤ 67 k² s L ≤ 1072 j² k² ≤ (33 j k)²`, so
  `(1/20000) (√t)³ ≤ (35937/20000) j³ k³ ≤ 2 j³ k³ ≤ (1/2) k³ L · 4j² ≤ D (log₂ t)²`, using
  `L ≥ j`. -/
theorem andPointer_arith {j : ℕ} {s L t D : ℝ} (hj : 1 ≤ j) (hs1 : 1 ≤ s) (hs : s ≤ 4 * j)
    (hLj : j ≤ L) (hL2 : 2 ≤ L) (hL : L ≤ 4 * j) (ht2 : 2 ≤ t)
    (ht : t ≤ 1 + 3 * ((2 : ℝ) ^ j) ^ 2 * s * (22 * L))
    (hD : 1 / 2 * ((2 : ℝ) ^ j) ^ 3 * L ≤ D) :
    1 / 20000 * t ^ (3 / 2 : ℝ) ≤ D * logb 2 t ^ 2 := by
  have hk : (0 : ℝ) < 2 ^ j := by positivity
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlog1 : 1 ≤ logb 2 t := one_le_logb ht2
  have hk3D : ((2 : ℝ) ^ j) ^ 3 ≤ D := by nlinarith [pow_pos hk 3]
  have hD0 : 0 ≤ D := le_trans (by positivity) hk3D
  rw [rpow_three_halves (by linarith)]
  have hu0 : 0 ≤ √t := sqrt_nonneg t
  rcases le_or_gt t (((2 : ℝ) ^ j) ^ 2) with htk | htk
  · -- `t ≤ k²`: `t^{3/2} ≤ k³ ≤ D ≤ D (log₂ t)²`.
    have hu : √t ≤ 2 ^ j := (sqrt_le_left hk.le).2 htk
    have h1 : √t ^ 3 ≤ ((2 : ℝ) ^ j) ^ 3 := pow_le_pow_left₀ hu0 hu 3
    have h2 : D ≤ D * logb 2 t ^ 2 := le_mul_of_one_le_right hD0 (one_le_pow₀ hlog1)
    nlinarith [pow_nonneg hu0 3]
  · -- `t > k²`: `log₂ t ≥ log₂ k² = 2j`.
    have hlogj : 2 * (j : ℝ) ≤ logb 2 t := by
      have : logb 2 (((2 : ℝ) ^ j) ^ 2) = 2 * j := by
        rw [← pow_mul, logb_two_pow]
        push_cast
        ring
      rw [← this]
      exact Real.logb_le_logb_of_le one_lt_two (by positivity) htk.le
    have hT : t ≤ (33 * j * 2 ^ j) ^ 2 := by
      have hone : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 * s * L := by
        have : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
        have hsL : (1 : ℝ) ≤ s * L := by nlinarith
        nlinarith
      calc t ≤ 1 + 3 * ((2 : ℝ) ^ j) ^ 2 * s * (22 * L) := ht
        _ ≤ 67 * (((2 : ℝ) ^ j) ^ 2 * s * L) := by nlinarith
        _ ≤ 67 * (((2 : ℝ) ^ j) ^ 2 * (4 * j) * (4 * j)) := by gcongr
        _ ≤ (33 * j * 2 ^ j) ^ 2 := by nlinarith [sq_nonneg ((j : ℝ) * 2 ^ j)]
    have hu : √t ≤ 33 * j * 2 ^ j := (sqrt_le_left (by positivity)).2 hT
    have h1 : √t ^ 3 ≤ (33 * j * 2 ^ j) ^ 3 := pow_le_pow_left₀ hu0 hu 3
    have hj2 : 4 * (j : ℝ) ^ 2 ≤ logb 2 t ^ 2 := by
      nlinarith [pow_le_pow_left₀ (by positivity) hlogj 2]
    calc 1 / 20000 * √t ^ 3 ≤ 1 / 20000 * (33 * j * 2 ^ j) ^ 3 := by gcongr
      _ = 35937 / 20000 * (j : ℝ) ^ 3 * ((2 : ℝ) ^ j) ^ 3 := by ring
      _ ≤ 2 * (j : ℝ) ^ 3 * ((2 : ℝ) ^ j) ^ 3 := by gcongr; norm_num
      _ ≤ (1 / 2 * ((2 : ℝ) ^ j) ^ 3 * L) * (4 * (j : ℝ) ^ 2) := by
          have : (j : ℝ) ^ 3 ≤ L * j ^ 2 := by nlinarith [sq_nonneg (j : ℝ)]
          nlinarith [pow_pos hk 3]
      _ ≤ D * logb 2 t ^ 2 := by gcongr

/-! ### Lifted functions -/

/-- A function with positive query complexity is not constant: a constant function is
computed by a leaf. -/
theorem exists_ne_of_queryComplexity_pos {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    {f : (ι → α) → Bool} (h : 0 < queryComplexity f) : ∃ z z', f z ≠ f z' := by
  by_contra hc
  push Not at hc
  obtain ⟨a⟩ := ‹Nonempty α›
  have : queryComplexity f ≤ 0 :=
    queryComplexity_le ⟨DTree.leaf (f fun _ => a), by simp, fun z => hc _ _⟩
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool}

/-- For nonconstant `f`, `χ_b(f ∘ g^N) ≥ m = N^20 > 0`. -/
theorem partitionNumber_pos (hf : ∃ z z', f z ≠ f z') (b : Bool) (hN : 0 < Fintype.card ι) :
    0 < partitionNumber (liftIndex (Fintype.card ι ^ 20) f) b :=
  lt_of_lt_of_le (pow_pos hN 20) (le_liftIndex_partitionNumber _ hf b)

/-- For nonconstant `f`, `20 log₂ N ≤ log₂ χ_b(f ∘ g^N)`, from `χ_b ≥ m = N^20`. -/
theorem le_logb_partitionNumber (hf : ∃ z z', f z ≠ f z') (b : Bool)
    (hN : 0 < Fintype.card ι) :
    20 * logb 2 (Fintype.card ι : ℝ) ≤
      logb 2 (partitionNumber (liftIndex (Fintype.card ι ^ 20) f) b : ℝ) := by
  have hle : ((Fintype.card ι : ℝ)) ^ 20 ≤
      partitionNumber (liftIndex (Fintype.card ι ^ 20) f) b := by
    exact_mod_cast le_liftIndex_partitionNumber (Fintype.card ι ^ 20) hf b
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 20 := by positivity
  calc 20 * logb 2 (Fintype.card ι : ℝ) = logb 2 ((Fintype.card ι : ℝ) ^ 20) := by
        rw [Real.logb_pow]
        norm_num
    _ ≤ _ := Real.logb_le_logb_of_le one_lt_two hpos hle

/-- `2N · N^20 + 1 ≤ N^22` for `N ≥ 3`. -/
theorem two_mul_pow_add_one_le {N : ℕ} (hN : 3 ≤ N) : 2 * N * N ^ 20 + 1 ≤ N ^ 22 := by
  have h1 : 1 ≤ N ^ 21 := Nat.one_le_pow _ _ (by omega)
  have e1 : N ^ 22 = N * N ^ 21 := by ring
  have e2 : 2 * N * N ^ 20 = 2 * N ^ 21 := by ring
  rw [e1, e2]
  nlinarith

/-- An unambiguous `b`-family of width `w` gives `χ_b(f ∘ g^N) ≤ (2Nm + 1)^w ≤ (N^22)^w` for
`m = N^20` and `N ≥ 3`. -/
theorem partitionNumber_le_pow {b : Bool} {w : ℕ} (hw : HasUnambCerts f b w)
    (hN : 3 ≤ Fintype.card ι) :
    partitionNumber (liftIndex (Fintype.card ι ^ 20) f) b ≤ (Fintype.card ι ^ 22) ^ w :=
  (liftIndex_partitionNumber_le _ hw).trans
    (Nat.pow_le_pow_left (two_mul_pow_add_one_le hN) w)

/-- `log₂ χ_b(f ∘ g^N) ≤ w · 22 log₂ N` for an unambiguous `b`-family of width `w`, nonconstant
`f` (so that `χ_b > 0`) and `N ≥ 3`. -/
theorem logb_partitionNumber_le {b : Bool} {w : ℕ} (hw : HasUnambCerts f b w)
    (hf : ∃ z z', f z ≠ f z') (hN : 3 ≤ Fintype.card ι) :
    logb 2 (partitionNumber (liftIndex (Fintype.card ι ^ 20) f) b : ℝ) ≤
      w * (22 * logb 2 (Fintype.card ι : ℝ)) := by
  have hpos : (0 : ℝ) < partitionNumber (liftIndex (Fintype.card ι ^ 20) f) b := by
    exact_mod_cast partitionNumber_pos hf b (by omega)
  have hle : (partitionNumber (liftIndex (Fintype.card ι ^ 20) f) b : ℝ) ≤
      ((Fintype.card ι : ℝ) ^ 22) ^ w := by
    exact_mod_cast partitionNumber_le_pow hw hN
  calc logb 2 (partitionNumber (liftIndex (Fintype.card ι ^ 20) f) b : ℝ)
      ≤ logb 2 (((Fintype.card ι : ℝ) ^ 22) ^ w) :=
        Real.logb_le_logb_of_le one_lt_two hpos hle
    _ = w * (22 * logb 2 (Fintype.card ι : ℝ)) := by
        rw [Real.logb_pow, Real.logb_pow]
        norm_num

/-- `log₂ χ(f ∘ g^N) ≤ 1 + W · 22 log₂ N` when both values have unambiguous families of width
`W`, for nonconstant `f` and `N ≥ 3`: `χ = χ₀ + χ₁ ≤ 2 (N^22)^W`. -/
theorem logb_fullPartitionNumber_le {W : ℕ} (h0 : HasUnambCerts f false W)
    (h1 : HasUnambCerts f true W) (hf : ∃ z z', f z ≠ f z') (hN : 3 ≤ Fintype.card ι) :
    logb 2 (fullPartitionNumber (liftIndex (Fintype.card ι ^ 20) f) : ℝ) ≤
      1 + W * (22 * logb 2 (Fintype.card ι : ℝ)) := by
  have hpos : (0 : ℝ) < fullPartitionNumber (liftIndex (Fintype.card ι ^ 20) f) := by
    have := partitionNumber_pos hf true (by omega)
    rw [fullPartitionNumber]
    exact_mod_cast (by omega :
      0 < partitionNumber (liftIndex (Fintype.card ι ^ 20) f) false +
        partitionNumber (liftIndex (Fintype.card ι ^ 20) f) true)
  have hle : (fullPartitionNumber (liftIndex (Fintype.card ι ^ 20) f) : ℝ) ≤
      2 * ((Fintype.card ι : ℝ) ^ 22) ^ W := by
    have := partitionNumber_le_pow h0 hN
    have := partitionNumber_le_pow h1 hN
    have : fullPartitionNumber (liftIndex (Fintype.card ι ^ 20) f) ≤
        2 * (Fintype.card ι ^ 22) ^ W := by
      rw [fullPartitionNumber]
      omega
    exact_mod_cast this
  have hN0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  calc logb 2 (fullPartitionNumber (liftIndex (Fintype.card ι ^ 20) f) : ℝ)
      ≤ logb 2 (2 * ((Fintype.card ι : ℝ) ^ 22) ^ W) :=
        Real.logb_le_logb_of_le one_lt_two hpos hle
    _ = 1 + W * (22 * logb 2 (Fintype.card ι : ℝ)) := by
        rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two,
          Real.logb_pow, Real.logb_pow]
        norm_num

/-- For nonconstant `f`, `20 log₂ N ≤ log₂ χ₁(f ∘ g^N) ≤ log₂ χ(f ∘ g^N)`. -/
theorem le_logb_fullPartitionNumber (hf : ∃ z z', f z ≠ f z') (hN : 0 < Fintype.card ι) :
    20 * logb 2 (Fintype.card ι : ℝ) ≤
      logb 2 (fullPartitionNumber (liftIndex (Fintype.card ι ^ 20) f) : ℝ) := by
  refine (le_logb_partitionNumber hf true hN).trans
    (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast partitionNumber_pos hf true hN) ?_)
  rw [fullPartitionNumber]
  exact_mod_cast Nat.le_add_left _ _

end Final

open Final

/-! ### The pointer alphabet in bits -/

/-- The number of bits per symbol of the pointer alphabet: `s_k = ⌈log₂ |PtrSym k|⌉`. -/
def ptrBits (k : ℕ) : ℕ :=
  Nat.clog 2 (Fintype.card (PtrSym k))

/-- `|PtrSym k| = |{0,1} × ([k] × [k] ∪ {⊥})| = 2 (k² + 1)`. -/
theorem card_ptrSym (k : ℕ) : Fintype.card (PtrSym k) = 2 * (k ^ 2 + 1) := by
  simp [Fintype.card_prod, Fintype.card_option, sq]

/-- `s_k ≤ 2 ⌈log₂ k⌉ + 2`, since `2 (k² + 1) ≤ 4 · 4^{⌈log₂ k⌉}`. -/
theorem ptrBits_le (k : ℕ) : ptrBits k ≤ 2 * Nat.clog 2 k + 2 := by
  rw [ptrBits, Nat.clog_le_iff_le_pow Nat.one_lt_two, card_ptrSym]
  have hk := Nat.le_pow_clog Nat.one_lt_two k
  have h1 : 1 ≤ 2 ^ Nat.clog 2 k := Nat.one_le_two_pow
  calc 2 * (k ^ 2 + 1) ≤ 2 * ((2 ^ Nat.clog 2 k) ^ 2 + (2 ^ Nat.clog 2 k) ^ 2) := by
        gcongr
        nlinarith
    _ = 2 ^ (2 * Nat.clog 2 k + 2) := by ring

/-- `s_{2^j} ≤ 2j + 2`. -/
theorem ptrBits_two_pow_le (j : ℕ) : ptrBits (2 ^ j) ≤ 2 * j + 2 := by
  simpa [Nat.clog_pow 2 j Nat.one_lt_two] using ptrBits_le (2 ^ j)

/-- `s_k ≥ 2` for `k ≥ 1`, since `|PtrSym k| ≥ 4 > 2`. -/
theorem two_le_ptrBits {k : ℕ} (hk : 1 ≤ k) : 2 ≤ ptrBits k := by
  by_contra h
  have h1 : ptrBits k ≤ 1 := by omega
  rw [ptrBits, Nat.clog_le_iff_le_pow Nat.one_lt_two, card_ptrSym] at h1
  nlinarith

/-! ### The two families -/

/-- The variables of the Boolean pointer function: bit `t` of the symbol in cell `c`, as
`(c, t)`. -/
abbrev PtrBitIdx (k : ℕ) : Type :=
  (Fin k × Fin k) × Fin (ptrBits k)

/-- `N = |PtrBitIdx k| = k² s_k`. -/
theorem card_ptrBitIdx (k : ℕ) : Fintype.card (PtrBitIdx k) = k ^ 2 * ptrBits k := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- The variables of the Boolean `AND_k ∘ pointer`: bit `t` of the symbol in cell `c` of block
`b`, as `((b, c), t)`. -/
abbrev AndBitIdx (k : ℕ) : Type :=
  (Fin k × (Fin k × Fin k)) × Fin (ptrBits k)

/-- `N = |AndBitIdx k| = k³ s_k`. -/
theorem card_andBitIdx (k : ℕ) : Fintype.card (AndBitIdx k) = k ^ 3 * ptrBits k := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- **The function `F₂` of Theorem 2**: the Boolean pointer function
`f₂ = bitEncode h (pointerFn k)` on the `N = k² s_k` bits `PtrBitIdx k`, lifted with the index
gadget on `m = N^20` values. -/
abbrev pointerLift (k : ℕ) (h : (Fin (ptrBits k) → Bool) → PtrSym k) :
    Problem (PtrBitIdx k → Fin (Fintype.card (PtrBitIdx k) ^ 20))
      (PtrBitIdx k → Fin (Fintype.card (PtrBitIdx k) ^ 20) → Bool) :=
  liftIndex (Fintype.card (PtrBitIdx k) ^ 20) (bitEncode h (pointerFn k))

/-- `F₂` is the total problem `(x, y) ↦ f₂ (i ↦ y_i(x_i))`, as in `GpwTheorem2`. -/
theorem pointerLift_eq_total (k : ℕ) (h : (Fin (ptrBits k) → Bool) → PtrSym k) :
    pointerLift k h = Problem.total fun x y => bitEncode h (pointerFn k) fun i => y i (x i) :=
  rfl

/-- **The function `F₁` of Theorem 1**: the Boolean `AND_k ∘ pointer`,
`f₁ = bitEncode h (andPointer k k)` on the `N = k³ s_k` bits `AndBitIdx k`, lifted with the
index gadget on `m = N^20` values. -/
abbrev andPointerLift (k : ℕ) (h : (Fin (ptrBits k) → Bool) → PtrSym k) :
    Problem (AndBitIdx k → Fin (Fintype.card (AndBitIdx k) ^ 20))
      (AndBitIdx k → Fin (Fintype.card (AndBitIdx k) ^ 20) → Bool) :=
  liftIndex (Fintype.card (AndBitIdx k) ^ 20) (bitEncode h (andPointer k k))

/-- `F₁` is the total problem `(x, y) ↦ f₁ (i ↦ y_i(x_i))`, as in `GpwTheorem1`. -/
theorem andPointerLift_eq_total (k : ℕ) (h : (Fin (ptrBits k) → Bool) → PtrSym k) :
    andPointerLift k h =
      Problem.total fun x y => bitEncode h (andPointer k k) fun i => y i (x i) :=
  rfl

/-- `N = k² s_k ≥ 5` for `k ≥ 2`. -/
theorem five_le_card_ptrBitIdx {k : ℕ} (hk : 2 ≤ k) : 5 ≤ Fintype.card (PtrBitIdx k) := by
  rw [card_ptrBitIdx]
  have := two_le_ptrBits (by omega : 1 ≤ k)
  have : 4 ≤ k ^ 2 := by nlinarith
  nlinarith

/-- `N = k³ s_k ≥ 5` for `k ≥ 2`. -/
theorem five_le_card_andBitIdx {k : ℕ} (hk : 2 ≤ k) : 5 ≤ Fintype.card (AndBitIdx k) := by
  rw [card_andBitIdx]
  have := two_le_ptrBits (by omega : 1 ≤ k)
  have : 8 ≤ k ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
  nlinarith

section Families

variable {k : ℕ} {h : (Fin (ptrBits k) → Bool) → PtrSym k}

/-- `P^dt(f₂) ≥ P^dt(pointerFn k) = k²` (Theorem 5 and the encoding). -/
theorem le_queryComplexity_pointerBits (hk : 1 ≤ k) (hh : Function.Surjective h) :
    k ^ 2 ≤ queryComplexity (bitEncode h (pointerFn k)) := by
  rw [← (pointerBounds k hk).1]
  exact queryComplexity_le_bitEncode hh _

/-- `UP^dt(f₂) ≤ s_k (2k − 1)` (Theorem 5 and the encoding). -/
theorem unambCertWidth_pointerBits_le (hk : 1 ≤ k) :
    unambCertWidth (bitEncode h (pointerFn k)) true ≤ ptrBits k * (2 * k - 1) :=
  (unambCertWidth_bitEncode_le h _ true).trans (Nat.mul_le_mul_left _ (pointerBounds k hk).2)

/-- `P^dt(f₁) ≥ P^dt(AND_k ∘ pointer) = k · k² = k³` (Theorem 4 and the encoding). -/
theorem le_queryComplexity_andPointerBits (hk : 1 ≤ k) (hh : Function.Surjective h) :
    k ^ 3 ≤ queryComplexity (bitEncode h (andPointer k k)) := by
  have : k ^ 3 = queryComplexity (andPointer k k) := by
    rw [(andPointerBounds k k hk hk).1]
    ring
  rw [this]
  exact queryComplexity_le_bitEncode hh _

/-- Both `UP^dt(f₁) ≤ s_k · k (2k − 1)` and `coUP^dt(f₁) ≤ s_k ((k − 1)(2k − 1) + k²)` are at
most `3k² s_k` (Theorem 4 and the encoding). -/
theorem unambCertWidth_andPointerBits_le (hk : 1 ≤ k) (b : Bool) :
    unambCertWidth (bitEncode h (andPointer k k)) b ≤ 3 * k ^ 2 * ptrBits k := by
  refine (unambCertWidth_bitEncode_le h _ b).trans ?_
  rw [mul_comm (3 * k ^ 2)]
  refine Nat.mul_le_mul_left _ ?_
  obtain ⟨-, h1, h0⟩ := andPointerBounds k k hk hk
  have e : k * (2 * k) + k ^ 2 = 3 * k ^ 2 := by ring
  cases b
  · refine h0.trans ?_
    have := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le (2 * k) 1)
    omega
  · refine h1.trans ?_
    have := Nat.mul_le_mul_left k (Nat.sub_le (2 * k) 1)
    omega

/-- `f₂` is not constant, since `P^dt(f₂) ≥ k² ≥ 1`. -/
theorem pointerBits_nonconst (hk : 1 ≤ k) (hh : Function.Surjective h) :
    ∃ z z', bitEncode h (pointerFn k) z ≠ bitEncode h (pointerFn k) z' :=
  exists_ne_of_queryComplexity_pos
    (lt_of_lt_of_le (by positivity) (le_queryComplexity_pointerBits hk hh))

/-- `f₁` is not constant, since `P^dt(f₁) ≥ k³ ≥ 1`. -/
theorem andPointerBits_nonconst (hk : 1 ≤ k) (hh : Function.Surjective h) :
    ∃ z z', bitEncode h (andPointer k k) z ≠ bitEncode h (andPointer k k) z' :=
  exists_ne_of_queryComplexity_pos
    (lt_of_lt_of_le (by positivity) (le_queryComplexity_andPointerBits hk hh))

/-! #### The function `F₂` of Theorem 2 -/

/-- **`D(F₂) ≥ (1/2) k² log₂ N`** for `k ≥ 2`, with `N = k² s_k`. -/
theorem pointerLift_detComplexity_ge (hk : 2 ≤ k) (hh : Function.Surjective h) :
    (1 / 2 : ℝ) * k ^ 2 * logb 2 (Fintype.card (PtrBitIdx k) : ℝ) ≤
      detComplexity (pointerLift k h) := by
  refine le_trans ?_ (simulation_lowerBound (five_le_card_ptrBitIdx hk) _)
  have hq : ((k ^ 2 : ℕ) : ℝ) ≤ queryComplexity (bitEncode h (pointerFn k)) := by
    exact_mod_cast le_queryComplexity_pointerBits (by omega) hh
  have hN : (1 : ℝ) ≤ Fintype.card (PtrBitIdx k) := by
    exact_mod_cast (by have := five_le_card_ptrBitIdx hk; omega)
  have hL : 0 ≤ logb 2 (Fintype.card (PtrBitIdx k) : ℝ) := Real.logb_nonneg one_lt_two hN
  push_cast at hq
  gcongr

/-- **`χ₁(F₂) ≤ (2N·N^20 + 1)^{s_k (2k − 1)}`** for `k ≥ 1`. -/
theorem pointerLift_partitionNumber_le (hk : 1 ≤ k) :
    partitionNumber (pointerLift k h) true ≤
      (2 * Fintype.card (PtrBitIdx k) * Fintype.card (PtrBitIdx k) ^ 20 + 1) ^
        (ptrBits k * (2 * k - 1)) :=
  liftIndex_partitionNumber_le _
    ((hasUnambCerts_unambCertWidth _ true).mono (unambCertWidth_pointerBits_le hk))

/-- **`log₂ χ₁(F₂) ≤ s_k (2k − 1) · 22 log₂ N`** for `k ≥ 2`. -/
theorem logb_pointerLift_le (hk : 2 ≤ k) (hh : Function.Surjective h) :
    logb 2 (partitionNumber (pointerLift k h) true : ℝ) ≤
      (ptrBits k * (2 * k - 1) : ℕ) * (22 * logb 2 (Fintype.card (PtrBitIdx k) : ℝ)) :=
  logb_partitionNumber_le
    ((hasUnambCerts_unambCertWidth _ true).mono (unambCertWidth_pointerBits_le (by omega)))
    (pointerBits_nonconst (by omega) hh) (le_trans (by norm_num) (five_le_card_ptrBitIdx hk))

/-- **`20 log₂ N ≤ log₂ χ₁(F₂)`** for `k ≥ 1`: `f₂` is not constant, so `χ₁(F₂) ≥ N^20`. -/
theorem le_logb_pointerLift (hk : 1 ≤ k) (hh : Function.Surjective h) :
    20 * logb 2 (Fintype.card (PtrBitIdx k) : ℝ) ≤
      logb 2 (partitionNumber (pointerLift k h) true : ℝ) :=
  le_logb_partitionNumber (pointerBits_nonconst hk hh) true
    (by rw [card_ptrBitIdx]; have := two_le_ptrBits hk; positivity)

/-! #### The function `F₁` of Theorem 1 -/

/-- **`D(F₁) ≥ (1/2) k³ log₂ N`** for `k ≥ 2`, with `N = k³ s_k`. -/
theorem andPointerLift_detComplexity_ge (hk : 2 ≤ k) (hh : Function.Surjective h) :
    (1 / 2 : ℝ) * k ^ 3 * logb 2 (Fintype.card (AndBitIdx k) : ℝ) ≤
      detComplexity (andPointerLift k h) := by
  refine le_trans ?_ (simulation_lowerBound (five_le_card_andBitIdx hk) _)
  have hq : ((k ^ 3 : ℕ) : ℝ) ≤ queryComplexity (bitEncode h (andPointer k k)) := by
    exact_mod_cast le_queryComplexity_andPointerBits (by omega) hh
  have hN : (1 : ℝ) ≤ Fintype.card (AndBitIdx k) := by
    exact_mod_cast (by have := five_le_card_andBitIdx hk; omega)
  have hL : 0 ≤ logb 2 (Fintype.card (AndBitIdx k) : ℝ) := Real.logb_nonneg one_lt_two hN
  push_cast at hq
  gcongr

/-- **`χ_b(F₁) ≤ (2N·N^20 + 1)^{3k² s_k}`** for both values `b` and `k ≥ 1`. -/
theorem andPointerLift_partitionNumber_le (hk : 1 ≤ k) (b : Bool) :
    partitionNumber (andPointerLift k h) b ≤
      (2 * Fintype.card (AndBitIdx k) * Fintype.card (AndBitIdx k) ^ 20 + 1) ^
        (3 * k ^ 2 * ptrBits k) :=
  liftIndex_partitionNumber_le _
    ((hasUnambCerts_unambCertWidth _ b).mono (unambCertWidth_andPointerBits_le hk b))

/-- **`log₂ χ(F₁) ≤ 1 + 3k² s_k · 22 log₂ N`** for `k ≥ 2`. -/
theorem logb_andPointerLift_le (hk : 2 ≤ k) (hh : Function.Surjective h) :
    logb 2 (fullPartitionNumber (andPointerLift k h) : ℝ) ≤
      1 + (3 * k ^ 2 * ptrBits k : ℕ) * (22 * logb 2 (Fintype.card (AndBitIdx k) : ℝ)) :=
  logb_fullPartitionNumber_le
    ((hasUnambCerts_unambCertWidth _ false).mono
      (unambCertWidth_andPointerBits_le (by omega) false))
    ((hasUnambCerts_unambCertWidth _ true).mono
      (unambCertWidth_andPointerBits_le (by omega) true))
    (andPointerBits_nonconst (by omega) hh) (le_trans (by norm_num) (five_le_card_andBitIdx hk))

/-- **`20 log₂ N ≤ log₂ χ(F₁)`** for `k ≥ 1`: `f₁` is not constant, so
`χ(F₁) ≥ χ₁(F₁) ≥ N^20`. -/
theorem le_logb_andPointerLift (hk : 1 ≤ k) (hh : Function.Surjective h) :
    20 * logb 2 (Fintype.card (AndBitIdx k) : ℝ) ≤
      logb 2 (fullPartitionNumber (andPointerLift k h) : ℝ) :=
  le_logb_fullPartitionNumber (andPointerBits_nonconst hk hh)
    (by rw [card_andBitIdx]; have := two_le_ptrBits hk; positivity)

end Families

/-! ### Theorems 1 and 2 at `k = 2^j` -/

/-- **Theorem 2 for the family, explicitly.** For `k = 2^j` with `j ≥ 3` and any surjective
decoding `h`, the function `F₂ = pointerLift k h` has `j ≤ log₂ χ₁(F₂)` and
`(1/200000) (log₂ χ₁(F₂))² ≤ D(F₂) (log₂ log₂ χ₁(F₂))³`. Here `N = k² s_k` has
`2j ≤ log₂ N ≤ 3j` (as `s_k ≤ 2j + 2 ≤ 2^j`), so `log₂ χ₁ ≥ 20 log₂ N ≥ 40j`; the rest is
`Final.pointer_arith`. -/
theorem pointerLift_explicit {j : ℕ} (hj : 3 ≤ j)
    {h : (Fin (ptrBits (2 ^ j)) → Bool) → PtrSym (2 ^ j)} (hh : Function.Surjective h) :
    (j : ℝ) ≤ logb 2 (partitionNumber (pointerLift (2 ^ j) h) true) ∧
      1 / 200000 * logb 2 (partitionNumber (pointerLift (2 ^ j) h) true) ^ 2 ≤
        detComplexity (pointerLift (2 ^ j) h) *
          logb 2 (logb 2 (partitionNumber (pointerLift (2 ^ j) h) true)) ^ 3 := by
  have hk1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hk2 : 2 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj)
  have hs := ptrBits_two_pow_le j
  have hs2 := two_le_ptrBits hk1
  have hsj := two_mul_add_two_le_two_pow j hj
  have hcard := card_ptrBitIdx (2 ^ j)
  have hLlo : ((2 * j : ℕ) : ℝ) ≤ logb 2 (Fintype.card (PtrBitIdx (2 ^ j)) : ℝ) := by
    refine le_logb_of_two_pow_le ?_
    rw [hcard]
    calc 2 ^ (2 * j) = (2 ^ j) ^ 2 * 1 := by ring
      _ ≤ (2 ^ j) ^ 2 * ptrBits (2 ^ j) := Nat.mul_le_mul_left _ (by omega)
  have hLhi : logb 2 (Fintype.card (PtrBitIdx (2 ^ j)) : ℝ) ≤ ((3 * j : ℕ) : ℝ) := by
    refine logb_le_of_le_two_pow (by rw [hcard]; positivity) ?_
    rw [hcard]
    calc (2 ^ j) ^ 2 * ptrBits (2 ^ j) ≤ (2 ^ j) ^ 2 * 2 ^ j :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (3 * j) := by ring
  have hD := pointerLift_detComplexity_ge hk2 hh
  have hup := logb_pointerLift_le hk2 hh
  have hlo := le_logb_pointerLift hk1 hh
  set L := logb 2 (Fintype.card (PtrBitIdx (2 ^ j)) : ℝ) with hL
  set t := logb 2 (partitionNumber (pointerLift (2 ^ j) h) true : ℝ) with ht
  push_cast at hLlo hLhi hD
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hw : ((ptrBits (2 ^ j) * (2 * 2 ^ j - 1) : ℕ) : ℝ) ≤
      (ptrBits (2 ^ j) : ℝ) * (2 * 2 ^ j) := by
    have : ptrBits (2 ^ j) * (2 * 2 ^ j - 1) ≤ ptrBits (2 ^ j) * (2 * 2 ^ j) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact_mod_cast this
  refine ⟨by linarith,
    pointer_arith (s := ptrBits (2 ^ j)) (by omega) ?_ (by linarith) hLhi (by linarith) ?_ hD⟩
  · have : ptrBits (2 ^ j) ≤ 4 * j := by omega
    exact_mod_cast this
  · exact hup.trans (mul_le_mul_of_nonneg_right hw (by linarith))

/-- **Theorem 1 for the family, explicitly.** For `k = 2^j` with `j ≥ 3` and any surjective
decoding `h`, the function `F₁ = andPointerLift k h` has `j ≤ log₂ χ(F₁)` and
`(1/20000) (log₂ χ(F₁))^{3/2} ≤ D(F₁) (log₂ log₂ χ(F₁))²`. Here `N = k³ s_k` has
`3j ≤ log₂ N ≤ 4j`, so `log₂ χ ≥ 20 log₂ N ≥ 60j`; the rest is `Final.andPointer_arith`. -/
theorem andPointerLift_explicit {j : ℕ} (hj : 3 ≤ j)
    {h : (Fin (ptrBits (2 ^ j)) → Bool) → PtrSym (2 ^ j)} (hh : Function.Surjective h) :
    (j : ℝ) ≤ logb 2 (fullPartitionNumber (andPointerLift (2 ^ j) h)) ∧
      1 / 20000 * logb 2 (fullPartitionNumber (andPointerLift (2 ^ j) h)) ^ (3 / 2 : ℝ) ≤
        detComplexity (andPointerLift (2 ^ j) h) *
          logb 2 (logb 2 (fullPartitionNumber (andPointerLift (2 ^ j) h))) ^ 2 := by
  have hk1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hk2 : 2 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj)
  have hs := ptrBits_two_pow_le j
  have hs2 := two_le_ptrBits hk1
  have hsj := two_mul_add_two_le_two_pow j hj
  have hcard := card_andBitIdx (2 ^ j)
  have hLlo : ((3 * j : ℕ) : ℝ) ≤ logb 2 (Fintype.card (AndBitIdx (2 ^ j)) : ℝ) := by
    refine le_logb_of_two_pow_le ?_
    rw [hcard]
    calc 2 ^ (3 * j) = (2 ^ j) ^ 3 * 1 := by ring
      _ ≤ (2 ^ j) ^ 3 * ptrBits (2 ^ j) := Nat.mul_le_mul_left _ (by omega)
  have hLhi : logb 2 (Fintype.card (AndBitIdx (2 ^ j)) : ℝ) ≤ ((4 * j : ℕ) : ℝ) := by
    refine logb_le_of_le_two_pow (by rw [hcard]; positivity) ?_
    rw [hcard]
    calc (2 ^ j) ^ 3 * ptrBits (2 ^ j) ≤ (2 ^ j) ^ 3 * 2 ^ j :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (4 * j) := by ring
  have hD := andPointerLift_detComplexity_ge hk2 hh
  have hup := logb_andPointerLift_le hk2 hh
  have hlo := le_logb_andPointerLift hk1 hh
  set L := logb 2 (Fintype.card (AndBitIdx (2 ^ j)) : ℝ) with hL
  set t := logb 2 (fullPartitionNumber (andPointerLift (2 ^ j) h) : ℝ) with ht
  push_cast at hLlo hLhi hD hup
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hs4 : (ptrBits (2 ^ j) : ℝ) ≤ 4 * j := by
    have : ptrBits (2 ^ j) ≤ 4 * j := by omega
    exact_mod_cast this
  have hs1 : (1 : ℝ) ≤ ptrBits (2 ^ j) := by exact_mod_cast (by omega : 1 ≤ ptrBits (2 ^ j))
  refine ⟨by linarith, andPointer_arith (by omega) hs1 hs4 (by linarith) (by linarith) hLhi
    (by linarith) ?_ hD⟩
  linarith

/-- **Theorem 2** (`D(F) ≥ Ω̃(log² χ₁(F))`), with `c = 1/200000`: for `K`, take
`F₂ = pointerLift (2^j) h` with `j = max 3 ⌈K⌉₊` and a surjective decoding `h`
(`pointerLift_explicit`). -/
theorem gpwTheorem2 : GpwTheorem2 := by
  refine ⟨1 / 200000, by norm_num, fun K => ?_⟩
  obtain ⟨j, hj3, hjK⟩ : ∃ j : ℕ, 3 ≤ j ∧ K ≤ j :=
    ⟨max 3 ⌈K⌉₊, le_max_left _ _, (Nat.le_ceil K).trans (by exact_mod_cast le_max_right _ _)⟩
  obtain ⟨h, hh⟩ : ∃ h : (Fin (ptrBits (2 ^ j)) → Bool) → PtrSym (2 ^ j),
      Function.Surjective h :=
    exists_surjective_bits _
  obtain ⟨h1, h2⟩ := pointerLift_explicit hj3 hh
  -- `Problem.total F` is `pointerLift (2 ^ j) h` by definition (`pointerLift_eq_total`).
  refine ⟨PtrBitIdx (2 ^ j) → Fin (Fintype.card (PtrBitIdx (2 ^ j)) ^ 20),
    PtrBitIdx (2 ^ j) → Fin (Fintype.card (PtrBitIdx (2 ^ j)) ^ 20) → Bool,
    inferInstance, inferInstance,
    fun x y => bitEncode h (pointerFn (2 ^ j)) fun i => y i (x i), ?_⟩
  exact ⟨hjK.trans h1, h2⟩

/-- **Theorem 1** (`D(F) ≥ Ω̃(log^{1.5} χ(F))`), with `c = 1/20000`: for `K`, take
`F₁ = andPointerLift (2^j) h` with `j = max 3 ⌈K⌉₊` and a surjective decoding `h`
(`andPointerLift_explicit`). -/
theorem gpwTheorem1 : GpwTheorem1 := by
  refine ⟨1 / 20000, by norm_num, fun K => ?_⟩
  obtain ⟨j, hj3, hjK⟩ : ∃ j : ℕ, 3 ≤ j ∧ K ≤ j :=
    ⟨max 3 ⌈K⌉₊, le_max_left _ _, (Nat.le_ceil K).trans (by exact_mod_cast le_max_right _ _)⟩
  obtain ⟨h, hh⟩ : ∃ h : (Fin (ptrBits (2 ^ j)) → Bool) → PtrSym (2 ^ j),
      Function.Surjective h :=
    exists_surjective_bits _
  obtain ⟨h1, h2⟩ := andPointerLift_explicit hj3 hh
  -- `Problem.total F` is `andPointerLift (2 ^ j) h` by definition (`andPointerLift_eq_total`).
  refine ⟨AndBitIdx (2 ^ j) → Fin (Fintype.card (AndBitIdx (2 ^ j)) ^ 20),
    AndBitIdx (2 ^ j) → Fin (Fintype.card (AndBitIdx (2 ^ j)) ^ 20) → Bool,
    inferInstance, inferInstance,
    fun x y => bitEncode h (andPointer (2 ^ j) (2 ^ j)) fun i => y i (x i), ?_⟩
  exact ⟨hjK.trans h1, h2⟩

/-! ### The targets -/

/-- Every target of `Partition/Interfaces.lean`, without hypotheses. -/
theorem partitionTargets :
    ThicknessLemma ∧ ProjectionLemma ∧ SimulationTheorem ∧ PointerBounds ∧ AndPointerBounds ∧
      GpwTheorem1 ∧ GpwTheorem2 :=
  ⟨thicknessLemma, projectionLemma, simulationTheorem, pointerBounds, andPointerBounds,
    gpwTheorem1, gpwTheorem2⟩

end CommunicationComplexity.Partition
