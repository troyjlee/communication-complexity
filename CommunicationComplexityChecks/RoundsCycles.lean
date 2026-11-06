import CommunicationComplexity

/-!
# Sanity checks for cycles and collision bounds

These examples test `Rounds/Cycles.lean`:

* `card_fixedVectors` against direct counts on `Fin 3`: the identity fixes all `8` bit vectors
  and the transposition `(0 1)` fixes `4`, so `cycleCount 1 = 3` and `cycleCount (swap 0 1) = 2`;
* the generating function on `S_3`: `∑_σ 2^{cyc(σ)} = 2 · 3 · 4`;
* the tail bound for `n = 2`, `m = 1`, `t = 1`, where it reads `1 ≤ 8`;
* the hypotheses of `collision_step` and `bias_final` hold for uniform `P` (or `f`) and uniform
  `Q`, with `φ = d = 0`, and both inequalities apply to them.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Rounds Equiv Finset

/-! ### Fixed bit vectors and cycle counts -/

/-- The identity of `Fin 3` fixes all `8` bit vectors. -/
theorem card_fixed_one_three :
    (univ.filter fun w : Fin 3 → Bool => permAct (1 : Perm (Fin 3)) w = w).card = 8 := by
  decide

/-- The transposition `(0 1)` fixes the `4` bit vectors with `w 0 = w 1`. -/
theorem card_fixed_swap_three :
    (univ.filter fun w : Fin 3 → Bool => permAct (swap (0 : Fin 3) 1) w = w).card = 4 := by
  decide

/-- With `card_fixedVectors`, the direct count gives `cycleCount 1 = 3` on `Fin 3`. -/
example : cycleCount (1 : Perm (Fin 3)) = 3 := by
  have h := card_fixedVectors (1 : Perm (Fin 3))
  rw [card_fixed_one_three] at h
  exact Nat.pow_right_injective le_rfl (h.symm.trans (by norm_num : 8 = 2 ^ 3))

/-- A transposition of `Fin 3` has two cycles, `{0, 1}` and `{2}`. -/
example : cycleCount (swap (0 : Fin 3) 1) = 2 := by
  have h := card_fixedVectors (swap (0 : Fin 3) 1)
  rw [card_fixed_swap_three] at h
  exact Nat.pow_right_injective le_rfl (h.symm.trans (by norm_num : 4 = 2 ^ 2))

/-! ### Counting by cycles -/

/-- `∑_{σ ∈ S_3} 2^{cyc(σ)} = 2 · 3 · 4`: one permutation with `3` cycles, three with `2`, two
with `1`. -/
example : ∑ σ : Perm (Fin 3), 2 ^ cycleCount σ = 24 := by
  rw [sum_pow_cycleCount]
  decide

/-- The tail bound for `n = 2`, `m = 1`, `t = 1`: only the identity has more than one cycle,
and the bound is `2^2 · 2^{2 − 1} = 8`. -/
example : ((univ.filter fun τ : Fin 1 → Perm (Fin 2) =>
    (1 : ℝ) < ∑ i, (cycleCount (τ i) : ℝ)).card : ℝ) ≤ 8 := by
  refine (card_cycleCount_tail_le (n := 2) (by norm_num) 1 1).trans (le_of_eq ?_)
  norm_num

/-! ### The hypotheses of the step and final inequalities are satisfiable -/

/-- The uniform law on `({0,1}^n)²` has `4^n ∑ P² = 1 = 2^0`. -/
theorem uniform_pairs_hyp (n : ℕ) :
    (4 : ℝ) ^ n * ∑ _u : (Fin n → Bool) × (Fin n → Bool), ((1 : ℝ) / 4 ^ n) ^ 2 ≤ 2 ^ (0 : ℝ) := by
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Real.rpow_zero]
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  push_cast
  rw [← h4]
  have : (0 : ℝ) < 4 ^ n := by positivity
  field_simp
  rfl

/-- The uniform law on pairs of permutations has `(n!)² Q(p) = 1 = 2^0`. -/
theorem uniform_perms_hyp (n : ℕ) (p : Perm (Fin n) × Perm (Fin n)) :
    (n.factorial : ℝ) ^ 2 * (FinDist.unif (Perm (Fin n) × Perm (Fin n))).prob p ≤ 2 ^ (0 : ℝ) := by
  rw [FinDist.unif_prob, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Real.rpow_zero]
  have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  push_cast
  field_simp
  rfl

/-- The step inequality for uniform `P` and `Q`. -/
example (n : ℕ) (hn : 2 ≤ n) :
    ∑ _u ∈ univ.filter (fun u : (Fin n → Bool) × (Fin n → Bool) =>
        (2 : ℝ) ^ (0 + (0 + 6 * n) / Real.logb 2 n) <
          4 ^ n * ∑ v, (((FinDist.unif (Perm (Fin n) × Perm (Fin n))).law
            fun p => (permAct p.1 u.1, permAct p.2 u.2)).prob v) ^ 2),
      (1 : ℝ) / 4 ^ n ≤ (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) :=
  collision_step hn (fun _ => (1 : ℝ) / 4 ^ n) (uniform_pairs_hyp n) _ (uniform_perms_hyp n)

/-- The final inequality for uniform `f` and `Q`: the bias of `⟨a w, b z⟩` is at most
`2^{(−n + 2n / log₂ n) / 2}`. -/
example (n : ℕ) (hn : 2 ≤ n) :
    |∑ w : Fin n → Bool, ∑ z : Fin n → Bool, (1 : ℝ) / 4 ^ n *
        ∑ p, (FinDist.unif (Perm (Fin n) × Perm (Fin n))).prob p *
          (if Examples.dot (permAct p.1 w) (permAct p.2 z) = 0 then (1 : ℝ) else -1)| ≤
      (2 : ℝ) ^ ((-(n : ℝ) + 0 + (0 + 2 * n) / Real.logb 2 n) / 2) :=
  bias_final hn (fun _ => (1 : ℝ) / 4 ^ n) (uniform_pairs_hyp n) _ (uniform_perms_hyp n)

end CommunicationComplexityChecks
