import CommunicationComplexity

/-!
# Sanity checks for Lemma 5.2

These examples test `GraphConnectivity/RandomizedRecurrence.lean`:

* `lemma52` discharges the target statement `Lemma52`, and so does `lemma52_of_lemma53` applied
  to `lemma53`; `lemma52_core` turns Lemma 5.3 with the constant `7` into Lemma 5.2 with `7`;
* the shape of `S'`: the values at `δ = 0` and `δ = 1/4` differ by `R_n / 2`, and
  `connRecBound_mono` compares them;
* the Jensen step with two weights `1/2`;
* `lemma52_bound` applies with `δ = Δ(μ ⊗ ν)`, for arbitrary `μ, ν` and for the uniform
  distribution on `Perm (Fin 3)`; at `n = 1` it forces entropy `0`;
* swapping the factors does not change `Δ` or the entropy.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.GraphConnectivity Equiv

/-! ### The target statement -/

example : Lemma52 := lemma52

example : Lemma52 := lemma52_of_lemma53 lemma53

example : ConnRec.Lemma52Bound 7 :=
  lemma52_core (by norm_num) fun _ hn _ hδ _ _ hΔ => lemma53_bound hn hδ hΔ

/-! ### The shape of `S'_{n,δ}` -/

/-- `√(1/4) = 1/2`, so `S'_{n,1/4} = S'_{n,0} + R_n / 2`. -/
example (K : ℝ) (n : ℕ) :
    connRecBound K (1 / 4) n = connRecBound K 0 n + connRecSlope K n / 2 := by
  have h : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [connRecBound_eq_add_sqrt_mul K (1 / 4) n, h]
  ring

/-- Monotonicity from `δ = 0` to `δ = 1/4`. -/
example (n : ℕ) : connRecBound 7 0 n ≤ connRecBound 7 (1 / 4) n :=
  connRecBound_mono (by norm_num) le_rfl (by norm_num) n

/-- The slope is nonnegative, so `S'_{n,δ} ≥ S'_{n,0}` for every `δ ≥ 0`. -/
example (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : connRecBound 7 0 n ≤ connRecBound 7 δ n :=
  connRecBound_mono (by norm_num) le_rfl hδ n

/-- The Jensen step with the two weights `1/2` on `δ ∈ {1/4, 0}`. -/
example (n : ℕ) :
    1 / 2 * connRecBound 7 (1 / 4) n + 1 / 2 * connRecBound 7 0 n ≤ connRecBound 7 (1 / 8) n := by
  have h := sum_mul_connRecBound_le (K := 7) (by norm_num) (Finset.univ : Finset Bool)
    (fun _ => 1 / 2) (fun b => if b then 1 / 4 else 0) (fun _ _ => by norm_num)
    (by rw [Fintype.sum_bool]; norm_num) (fun b _ => by cases b <;> norm_num) n
  rw [Fintype.sum_bool, Fintype.sum_bool] at h
  norm_num at h ⊢
  exact h

/-! ### `δ = Δ(μ ⊗ ν)` -/

/-- Lemma 5.2 with `K = 7` and `δ = Δ(μ ⊗ ν)`, for arbitrary distributions. -/
example {n : ℕ} (hn : 1 ≤ n) (μ ν : FinDist (Perm (Fin n))) :
    (μ.prod ν).entropy ≤ connRecBound 7 (rejectMass μ ν) n :=
  lemma52_bound hn (FinDist.eventMass_nonneg _ _) le_rfl

/-- A concrete instance: `μ = ν` uniform on `Perm (Fin 3)`, with `δ = Δ(μ ⊗ ν)`. -/
example :
    ((FinDist.uniform (Finset.univ : Finset (Perm (Fin 3))) Finset.univ_nonempty).prod
        (FinDist.uniform (Finset.univ : Finset (Perm (Fin 3))) Finset.univ_nonempty)).entropy ≤
      connRecBound 7
        (rejectMass (FinDist.uniform (Finset.univ : Finset (Perm (Fin 3))) Finset.univ_nonempty)
          (FinDist.uniform (Finset.univ : Finset (Perm (Fin 3))) Finset.univ_nonempty)) 3 :=
  lemma52_bound (by norm_num) (FinDist.eventMass_nonneg _ _) le_rfl

/-- At `n = 1`, `S'_{1,δ} = 0`, so every product distribution has entropy `0`. -/
example (μ ν : FinDist (Perm (Fin 1))) : (μ.prod ν).entropy = 0 := by
  have h := lemma52_bound le_rfl (FinDist.eventMass_nonneg _ _) (le_refl (rejectMass μ ν))
  rw [connRecBound_one] at h
  exact le_antisymm h (FinDist.entropy_nonneg _)

/-! ### Swapping the factors -/

example {n : ℕ} (μ ν : FinDist (Perm (Fin n))) : rejectMass ν μ = rejectMass μ ν :=
  ConnRec.rejectMass_comm μ ν

example {n : ℕ} (μ ν : FinDist (Perm (Fin n))) : (ν.prod μ).entropy = (μ.prod ν).entropy :=
  ConnRec.entropy_prod_comm μ ν

end CommunicationComplexityChecks
