import CommunicationComplexity

/-!
# Sanity checks for Lemma 5.3

These examples test `GraphConnectivity/AlmostMonoEntropy.lean`:

* `lemma53` discharges the target statement `Lemma53`, and so does `lemma53_of` applied to the
  weighted Lemma 4.6 and equation (5);
* the weighted Lemma 4.6 with `K₄₆ = 4` is an instance of `AlmostMono.Weighted46Bound`, the
  hypothesis of `lemma53_core`;
* `lemma53_bound` applies with `δ = Δ(μ ⊗ ν)`, for arbitrary `μ, ν` and for the concrete
  uniform distribution on `Perm (Fin 3)`;
* the trivial regime: with `δ = 1`, the bound holds with `K = 1` for every pair of distributions,
  with no assumption on `Δ(μ ⊗ ν)`;
* if `Δ(μ ⊗ ν) = 0`, the good event for `δ = 0` has full mass.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.GraphConnectivity Equiv

/-! ### The target statement -/

example : Lemma53 := lemma53

example : Lemma53 := lemma53_of lemma46Weighted shrinkFiberBound

example : AlmostMono.Weighted46Bound 4 := fun _ hn _ _ hA _ hμ => lemma46Weighted_bound hn hA hμ

/-! ### `δ = Δ(μ ⊗ ν)` -/

/-- Lemma 5.3 with `K = 7` and `δ = Δ(μ ⊗ ν)`, for arbitrary distributions. -/
example {n : ℕ} (hn : 1 ≤ n) (μ ν : FinDist (Perm (Fin (n + 1)))) :
    (∑ u : Fin (n + 1), FinDist.condEntropy (μ.prod ν) (fun p => p.2)
        (fun p => (p.1 u, shrink u (p.1 u) p.2))) / ((n : ℝ) + 1) ≤
      Real.logb 2 ((n : ℝ) + 1) - μ.entropy / (2 * ((n : ℝ) + 1)) +
        7 * (logLogError (n + 1) +
          Real.sqrt (rejectMass μ ν) * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1)) :=
  lemma53_bound hn (FinDist.eventMass_nonneg _ _) le_rfl

/-- The uniform distribution on `Perm (Fin 3)`. -/
noncomputable def unifPerm3 : FinDist (Perm (Fin 3)) :=
  FinDist.uniform Finset.univ Finset.univ_nonempty

/-- A concrete instance: `μ = ν` uniform on `Perm (Fin 3)` (so `n = 2`), with
`δ = Δ(μ ⊗ ν)`. -/
example :
    (∑ u : Fin 3, FinDist.condEntropy (unifPerm3.prod unifPerm3) (fun p => p.2)
        (fun p => (p.1 u, shrink u (p.1 u) p.2))) / ((2 : ℕ) + 1 : ℝ) ≤
      Real.logb 2 ((2 : ℕ) + 1 : ℝ) - unifPerm3.entropy / (2 * ((2 : ℕ) + 1 : ℝ)) +
        7 * (logLogError (2 + 1) + Real.sqrt (rejectMass unifPerm3 unifPerm3) *
          ((2 : ℕ) + 1 : ℝ) ^ 3 * Real.logb 2 ((2 : ℕ) + 1 : ℝ)) :=
  lemma53_bound (n := 2) (by norm_num) (FinDist.eventMass_nonneg _ _) le_rfl

/-! ### The trivial regime -/

/-- With `δ = 1` we have `2 √δ (n+1)³ ≥ 1`, so the bound holds with `K = 1` for all `μ, ν`,
whatever `Δ(μ ⊗ ν)` is. -/
example {n : ℕ} (μ ν : FinDist (Perm (Fin (n + 1)))) :
    (∑ u : Fin (n + 1), FinDist.condEntropy (μ.prod ν) (fun p => p.2)
        (fun p => (p.1 u, shrink u (p.1 u) p.2))) / ((n : ℝ) + 1) ≤
      Real.logb 2 ((n : ℝ) + 1) - μ.entropy / (2 * ((n : ℝ) + 1)) +
        1 * (logLogError (n + 1) +
          Real.sqrt 1 * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1)) := by
  refine lemma53_trivialRegime shrinkFiberBound le_rfl ?_ μ ν
  have h : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  rw [Real.sqrt_one, one_mul]
  linarith

/-! ### The bad event -/

/-- If `Δ(μ ⊗ ν) = 0`, then for `δ = 0` the complement of the good event is a null event. -/
example {n : ℕ} (μ ν : FinDist (Perm (Fin (n + 1)))) (h : rejectMass μ ν = 0) :
    (μ.prod ν).eventMass (AlmostMono.goodEvent μ ν 0)ᶜ = 0 := by
  have hle := AlmostMono.eventMass_goodEvent_compl_le μ ν 0 shrinkFiberBound le_rfl h.le
  rw [Real.sqrt_zero, mul_zero, add_zero] at hle
  exact le_antisymm hle (FinDist.eventMass_nonneg _ _)

end CommunicationComplexityChecks
