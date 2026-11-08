import CommunicationComplexity

/-!
# Sanity checks for the simulation (Stage 6 of `PARTITION_PLAN.md`)

These examples test `Partition/Simulation.lean`:

* the required statement of `simulation_lowerBound_of`, restated verbatim (with `open Real`, as in
  `Partition/Interfaces.lean`);
* the hypotheses are used as pinned: `Sim.ProjAt` is the body of `ProjectionLemma` (`Iff.rfl`),
  and `simulation_lowerBound_of` composes with any proofs of `ThicknessLemma` and
  `ProjectionLemma` and an upper bound into `SimulationTheorem`; it also applies to `ι = Fin N`;
* the invariants at the root, for a concrete instance (`ι = Fin 4`, `N = 4`, a protocol of depth
  `1`): the full set is `N^17`-thick, the root budget holds (with equality when `depth π = k`),
  and the root state satisfies `Sim.Inv` (also for every `ι` with `|ι| ≥ 1` and every protocol
  of depth `≤ k`), so the induction's hypotheses are satisfiable;
* the `I = ∅` base case: `|A_∅| = 1`, and `Sim.goal_of_empty` at a concrete state (no thickness
  or `d / (2|I|)` comparison is involved);
* the claim `Sim.Goal` is not vacuous: with `ρ` undefined everywhere it gives a tree computing `f`;
* the extended execution's hypotheses hold at the root (`I = ι`, full sets, every `ι` with
  `|ι| ≥ 1`, any Projection Lemma at `N = |ι|`);
* the arithmetic: the thickness threshold `N^17 ≤ (N^19 / 2) / (2|I|)` at `N = 4` for `|I| = 1`
  and `|I| = N`, one budget step, the Projection Lemma's budget, the deep-protocol bound at
  `N = 4`, `k = 14` (the least `k` with `k + N > N² + 1`), and the last step
  `N^q ≤ 4^k ⇒ (1/2) q log₂ N ≤ k`, which is tight at `N = 4`, `q = k`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Partition Real

/-! ### The required statement and its use -/

/-- The required statement, verbatim. -/
example (hT : ThicknessLemma) (hP : ProjectionLemma) :
    ∃ N₀ : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι], N₀ ≤ Fintype.card ι →
      ∀ f : (ι → Bool) → Bool,
        (1 / 2 : ℝ) * queryComplexity f * logb 2 (Fintype.card ι) ≤
          detComplexity (liftIndex (Fintype.card ι ^ 20) f) :=
  simulation_lowerBound_of hT hP

/-- `Sim.ProjAt` is the body of `ProjectionLemma`, so the simulation uses the pinned statement. -/
example : ProjectionLemma ↔ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Sim.ProjAt ι N :=
  Iff.rfl

/-- With the upper bound of Stage 3, the lower bound gives `SimulationTheorem` with `c = 1/2`. -/
example (hT : ThicknessLemma) (hP : ProjectionLemma)
    (hup : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      detComplexity (liftIndex (Fintype.card ι ^ 20) f) ≤
        queryComplexity f * (Nat.clog 2 (Fintype.card ι ^ 20) + 1)) :
    SimulationTheorem := by
  obtain ⟨N₀, h⟩ := simulation_lowerBound_of hT hP
  exact ⟨N₀, 1 / 2, by norm_num, fun hN f => ⟨h hN f, hup f⟩⟩

/-- The bound for `N` variables `Fin N`. -/
example (hT : ThicknessLemma) (hP : ProjectionLemma) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ f : (Fin N → Bool) → Bool,
      (1 / 2 : ℝ) * queryComplexity f * logb 2 N ≤ detComplexity (liftIndex (N ^ 20) f) := by
  obtain ⟨N₀, h⟩ := simulation_lowerBound_of hT hP
  refine ⟨N₀, fun N hN f => ?_⟩
  have := h (ι := Fin N) (by rw [Fintype.card_fin]; exact hN) f
  rw [Fintype.card_fin] at this
  exact this

/-! ### The root state, at `ι = Fin 4` and `N = 4` -/

/-- A protocol of depth `1` on `Fin 4` variables with `m = 4^20`: Alice announces whether
`x 0 = 0`. -/
def simRootProt : Protocol (Fin 4 → Fin (4 ^ 20)) (Fin 4 → Fin (4 ^ 20) → Bool) Bool :=
  .alice (fun x => decide (x 0 = 0)) fun b => .output b

theorem simRootProt_depth : simRootProt.depth = 1 := rfl

/-- The full set is `N^17`-thick (its minimum degree is `m = N^20`). -/
example : IsThick ((4 : ℝ) ^ 17) Finset.univ (Finset.univ : Finset (Fin 4 → Fin (4 ^ 20))) :=
  Sim.isThick_mono (by rw [Fintype.card_fin]; norm_num) Sim.isThick_univ

/-- The full set of Bob's inputs projects onto `(2^m)^N` points. -/
example : (proj Finset.univ (Finset.univ : Finset (Fin 4 → Fin (4 ^ 20) → Bool))).card =
    (2 ^ 4 ^ 20) ^ 4 := by
  rw [Sim.card_proj_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin]

/-- The root budget `(2^m)^N · 2^{depth π + N} ≤ 2^{k+N} · (2^m)^N` is an equality when
`depth π = k`. -/
example (N k : ℕ) : (2 ^ N ^ 20) ^ N * 2 ^ (k + N) = 2 ^ (k + N) * (2 ^ N ^ 20) ^ N := by
  ring

/-- The root state satisfies the invariants, here with `k = depth π = 1`. -/
example : Sim.Inv 4 1 simRootProt simRootProt Finset.univ Finset.univ Finset.univ fun _ => none :=
  Sim.inv_root (Fintype.card_fin 4) (by norm_num) simRootProt (by rw [simRootProt_depth])

/-- The root state satisfies the invariants for every protocol of depth at most `k`, and every
`N ≥ 1` with `N = |ι|`. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) (hN : 1 ≤ Fintype.card ι)
    (p : Protocol (ι → Fin (Fintype.card ι ^ 20)) (ι → Fin (Fintype.card ι ^ 20) → Bool) Bool)
    (hk : p.depth ≤ k) :
    Sim.Inv (Fintype.card ι) k p p Finset.univ Finset.univ Finset.univ fun _ => none :=
  Sim.inv_root rfl hN p hk

/-! ### The base case `I = ∅` -/

/-- `|A_∅| = 1` for nonempty `A`. -/
example : (proj (∅ : Finset (Fin 4)) ({fun _ => 0, fun _ => 1} : Finset (Fin 4 → Fin 2))).card =
    1 :=
  Sim.card_proj_empty ⟨fun _ => 0, by simp⟩

/-- The base case at a concrete state: `ρ` fixes every coordinate, and a leaf computes `f`. -/
example (f : (Fin 4 → Bool) → Bool) :
    Sim.Goal 4 f simRootProt ∅ {fun _ => 0} (fun _ => some true) :=
  Sim.goal_of_empty (B := {fun _ _ => true}) ⟨_, Finset.mem_singleton_self _⟩
    ⟨_, Finset.mem_singleton_self _⟩ (by simp)

/-- The claim is not vacuous: with `ρ` undefined everywhere (as at the root), it gives a tree
that computes `f`, so its depth bounds `P^dt(f)`. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (f : (ι → Bool) → Bool)
    (v : Protocol (ι → Fin (N ^ 20)) (ι → Fin (N ^ 20) → Bool) Bool)
    (A : Finset (ι → Fin (N ^ 20))) (h : Sim.Goal N f v Finset.univ A fun _ => none) :
    ∃ T : DTree ι Bool Bool, T.Computes f ∧ queryComplexity f ≤ T.depth := by
  obtain ⟨T, hT, -⟩ := h
  have hc : T.Computes f := fun z => hT z fun _ _ h => by simp at h
  exact ⟨T, hc, queryComplexity_le ⟨T, le_rfl, hc⟩⟩

/-! ### The extended execution at the root -/

/-- At the root (`I = ι`, full sets), the extended execution's hypotheses hold for every `ι` with
`N = |ι| ≥ 1` and any Projection Lemma at `N`, and it realizes every `z`. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (hN : 1 ≤ Fintype.card ι)
    (hPA : Sim.ProjAt ι (Fintype.card ι)) (z : ι → Bool) :
    ∃ x ∈ (Finset.univ : Finset (ι → Fin (Fintype.card ι ^ 20))),
      ∃ y ∈ (Finset.univ : Finset (ι → Fin (Fintype.card ι ^ 20) → Bool)), ∀ i ∈ Finset.univ,
        y i (x i) = z i := by
  refine Sim.extended_execution hPA rfl z _ _ _ _ rfl
    (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, pow_pos hN 20⟩⟩)
    (Sim.isThick_mono ?_ Sim.isThick_univ) ?_
  · rw [Fintype.card_fin]
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast hN) (by norm_num)
  · rw [Sim.card_proj_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, mul_comm (2 ^ (_ + 1))]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

/-! ### Arithmetic -/

/-- The thickness threshold after the Thickness Lemma, at `N = 4`, `|I| = 1`. -/
example : ((4 : ℕ) : ℝ) ^ 17 ≤ ((4 : ℕ) : ℝ) ^ 19 / 2 / (2 * ((1 : ℕ) : ℝ)) :=
  Sim.pow_seventeen_le le_rfl le_rfl (by norm_num)

/-- The thickness threshold at `N = |I| = 4`, where it is tight: `4^19 / 16 = 4^17`. -/
example : ((4 : ℕ) : ℝ) ^ 17 ≤ ((4 : ℕ) : ℝ) ^ 19 / 2 / (2 * ((4 : ℕ) : ℝ)) :=
  Sim.pow_seventeen_le le_rfl (by norm_num) le_rfl

example : ((4 : ℕ) : ℝ) ^ 19 / 2 / (2 * ((4 : ℕ) : ℝ)) = (4 : ℝ) ^ 17 := by norm_num

/-- One budget step at small numbers: `P = 2`, one coordinate and one bit removed. -/
example : 2 ^ 1 * 2 ^ 1 ≤ 4 * 1 :=
  Sim.budget_step (P := 2) (c := 1) (e := 1) (K := 4) (X := 4) (Y := 1) (by norm_num)
    (by norm_num) (by norm_num)

/-- The Projection Lemma's budget from the simulation's budget with one coordinate left. -/
example : 3 ^ 1 ≤ 2 ^ 1 * 2 :=
  Sim.budget_proj (P := 3) (c := 1) (e := 1) le_rfl (by norm_num)

/-- Deep protocols at `N = 4`: `k = 14` is the least depth with `k + N > N² + 1`. -/
example (q : ℕ) (hq : q ≤ 4) : (1 / 2 : ℝ) * q * logb 2 ((4 : ℕ) : ℝ) ≤ ((14 : ℕ) : ℝ) :=
  Sim.half_mul_logb_le_of_deep le_rfl hq (by norm_num)

example : 13 + 4 ≤ 4 ^ 2 + 1 ∧ ¬ 14 + 4 ≤ 4 ^ 2 + 1 := by norm_num

/-- The last step, tight at `N = 4`, `q = k = 3`: `(1/2) · 3 · log₂ 4 = 3`. -/
example : (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) * logb 2 ((4 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ) :=
  Sim.half_mul_logb_le_of_pow_le (by norm_num) le_rfl

example : (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) * logb 2 ((4 : ℕ) : ℝ) = 3 := by
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  norm_num

end CommunicationComplexityChecks
