import CommunicationComplexity.Probability.Independent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-!
# Bad steps of a process driven by independent seeds

A process on a state space `S` moves by `s_{i+1} = F s_i ω_i`, where the seeds
`ω = (ω_0, …, ω_{T-1})` are independent draws from `μ` (`FinDist.pi`). A predicate `B s ω₀`
marks a step from state `s` with seed `ω₀` as *bad*. If from every state a fresh seed makes the
step bad with probability at most `p`, then the number of bad steps has a geometric tail:

* `runSteps F T s ω`: the state after `T` steps, started at `s`;
* `badCount F B T s ω`: the number of bad steps among the first `T`;
* `sum_pi_two_pow_badCount_le`: the exponential moment `E[2 ^ #bad] ≤ (1 + p) ^ T`;
* `sum_pi_badCount_ge_le`: the tail bound `Pr[#bad ≥ k] ≤ (1 + p) ^ T / 2 ^ k` (Markov);
* `sum_pi_mul_apply`: the marginal of one coordinate of independent draws.

The moment bound is proved by induction on `T`, generalizing the start state: a seed tuple of
length `T + 1` splits as a first seed `a` and the rest (`Fin.consEquiv`), the factor `2 ^ [B s a]`
of the first step separates, and the rest is a process of length `T` started at `F s a`, to which
the induction hypothesis applies. The seeds of later steps are fresh, so no conditioning is
needed. This is the tail bound of `GREATER_THAN_PLAN.md` §2.3, used for the noisy binary search.
-/

namespace CommunicationComplexity

namespace FinDist

variable {S Ω : Type*}

/-- The state of the process `s_{i+1} = F s_i (ω i)` after `T` steps, started at `s`. -/
def runSteps (F : S → Ω → S) : (T : ℕ) → S → (Fin T → Ω) → S
  | 0, s, _ => s
  | T + 1, s, ω => runSteps F T (F s (ω 0)) (Fin.tail ω)

/-- The number of bad steps of the process `s_{i+1} = F s_i (ω i)` started at `s`. -/
def badCount (F : S → Ω → S) (B : S → Ω → Prop) [∀ s ω, Decidable (B s ω)] :
    (T : ℕ) → S → (Fin T → Ω) → ℕ
  | 0, _, _ => 0
  | T + 1, s, ω => (if B s (ω 0) then 1 else 0) + badCount F B T (F s (ω 0)) (Fin.tail ω)

@[simp] theorem runSteps_zero (F : S → Ω → S) (s : S) (ω : Fin 0 → Ω) : runSteps F 0 s ω = s :=
  rfl

theorem runSteps_succ (F : S → Ω → S) (T : ℕ) (s : S) (ω : Fin (T + 1) → Ω) :
    runSteps F (T + 1) s ω = runSteps F T (F s (ω 0)) (Fin.tail ω) :=
  rfl

@[simp] theorem badCount_zero (F : S → Ω → S) (B : S → Ω → Prop) [∀ s ω, Decidable (B s ω)]
    (s : S) (ω : Fin 0 → Ω) : badCount F B 0 s ω = 0 :=
  rfl

theorem badCount_succ (F : S → Ω → S) (B : S → Ω → Prop) [∀ s ω, Decidable (B s ω)] (T : ℕ)
    (s : S) (ω : Fin (T + 1) → Ω) :
    badCount F B (T + 1) s ω =
      (if B s (ω 0) then 1 else 0) + badCount F B T (F s (ω 0)) (Fin.tail ω) :=
  rfl

variable [Fintype Ω]

/-- The probability of a tuple `Fin.cons a ω` is the product of the probabilities of its first
seed and of the rest. -/
theorem pi_prob_cons (μ : FinDist Ω) (T : ℕ) (a : Ω) (ω : Fin T → Ω) :
    (μ.pi (T + 1)).prob (Fin.cons a ω) = μ.prob a * (μ.pi T).prob ω := by
  simp only [pi_prob, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Sums over seed tuples of length `T + 1` split into a sum over the first seed and a sum over
the rest. -/
theorem sum_pi_succ (T : ℕ) (f : (Fin (T + 1) → Ω) → ℝ) :
    ∑ ω, f ω = ∑ a, ∑ ω : Fin T → Ω, f (Fin.cons a ω) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (T + 1) => Ω) f).symm

/-- **Marginals of independent draws.** The expectation of a function of one coordinate of `k`
independent draws from `μ` is its expectation under `μ`. -/
theorem sum_pi_mul_apply (μ : FinDist Ω) (k : ℕ) (i : Fin k) (g : Ω → ℝ) :
    ∑ ω, (μ.pi k).prob ω * g (ω i) = ∑ a, μ.prob a * g a := by
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Ω))
    fun r a => μ.prob a * (if r = i then g a else 1)
  rw [Fintype.piFinset_univ] at h
  have hlhs : ∀ ω : Fin k → Ω, (μ.pi k).prob ω * g (ω i) =
      ∏ r, μ.prob (ω r) * (if r = i then g (ω r) else 1) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun r => g (ω r)]
    simp [pi_prob]
  have hfactor : ∀ r, ∑ a, μ.prob a * (if r = i then g a else 1) =
      if r = i then ∑ a, μ.prob a * g a else 1 := by
    intro r
    split_ifs
    · rfl
    · simp [μ.sum_eq_one]
  simp only [hlhs, ← h, hfactor]
  rw [Finset.prod_ite_eq' Finset.univ i fun _ => ∑ a, μ.prob a * g a]
  simp

/-- **Exponential moment of the bad steps.** If from every state a fresh seed makes the step bad
with probability at most `p`, then `E[2 ^ #bad] ≤ (1 + p) ^ T`. -/
theorem sum_pi_two_pow_badCount_le (μ : FinDist Ω) (F : S → Ω → S) (B : S → Ω → Prop)
    [∀ s ω, Decidable (B s ω)] {p : ℝ}
    (hp : ∀ s, ∑ ω, μ.prob ω * (if B s ω then 1 else 0) ≤ p) (T : ℕ) (s : S) :
    ∑ ω, (μ.pi T).prob ω * (2 : ℝ) ^ badCount F B T s ω ≤ (1 + p) ^ T := by
  have hp0 : 0 ≤ p := le_trans (Finset.sum_nonneg fun ω _ =>
    mul_nonneg (μ.nonneg ω) (by split_ifs <;> norm_num)) (hp s)
  induction T generalizing s with
  | zero => simpa using (μ.pi 0).prob_le_one _
  | succ T ih =>
    rw [sum_pi_succ]
    -- The first step contributes the factor `2 ^ [B s a]`.
    have hfirst : ∀ a, ∑ ω : Fin T → Ω, (μ.pi (T + 1)).prob (Fin.cons a ω) *
        (2 : ℝ) ^ badCount F B (T + 1) s (Fin.cons a ω) =
        μ.prob a * (1 + if B s a then 1 else 0) *
          ∑ ω, (μ.pi T).prob ω * (2 : ℝ) ^ badCount F B T (F s a) ω := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [pi_prob_cons, badCount_succ, Fin.cons_zero, Fin.tail_cons, pow_add]
      split_ifs <;> ring
    simp only [hfirst]
    calc ∑ a, μ.prob a * (1 + if B s a then 1 else 0) *
          ∑ ω, (μ.pi T).prob ω * (2 : ℝ) ^ badCount F B T (F s a) ω
        ≤ ∑ a, μ.prob a * (1 + if B s a then 1 else 0) * (1 + p) ^ T :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih (F s a))
            (mul_nonneg (μ.nonneg a) (by split_ifs <;> norm_num))
      _ = (1 + ∑ a, μ.prob a * (if B s a then 1 else 0)) * (1 + p) ^ T := by
          rw [← Finset.sum_mul]
          congr 1
          simp only [mul_add, mul_one, Finset.sum_add_distrib, μ.sum_eq_one]
      _ ≤ (1 + p) * (1 + p) ^ T :=
          mul_le_mul_of_nonneg_right (by linarith [hp s]) (pow_nonneg (by linarith) T)
      _ = (1 + p) ^ (T + 1) := by ring

/-- **Tail bound for the bad steps** (Markov's inequality applied to `2 ^ #bad`):
`Pr[#bad ≥ k] ≤ (1 + p) ^ T / 2 ^ k`. -/
theorem sum_pi_badCount_ge_le (μ : FinDist Ω) (F : S → Ω → S) (B : S → Ω → Prop)
    [∀ s ω, Decidable (B s ω)] {p : ℝ}
    (hp : ∀ s, ∑ ω, μ.prob ω * (if B s ω then 1 else 0) ≤ p) (T : ℕ) (s : S) (k : ℕ) :
    ∑ ω, (μ.pi T).prob ω * (if k ≤ badCount F B T s ω then 1 else 0) ≤ (1 + p) ^ T / 2 ^ k := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  calc ∑ ω, (μ.pi T).prob ω * (if k ≤ badCount F B T s ω then 1 else 0)
      ≤ ∑ ω, (μ.pi T).prob ω * ((2 : ℝ) ^ badCount F B T s ω / 2 ^ k) := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ ((μ.pi T).nonneg ω)
        split_ifs with h
        · rw [le_div_iff₀ hk, one_mul]
          exact pow_le_pow_right₀ (by norm_num) h
        · positivity
    _ = (∑ ω, (μ.pi T).prob ω * (2 : ℝ) ^ badCount F B T s ω) / 2 ^ k := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ (1 + p) ^ T / 2 ^ k :=
        div_le_div_of_nonneg_right (sum_pi_two_pow_badCount_le μ F B hp T s) hk.le

end FinDist

end CommunicationComplexity
