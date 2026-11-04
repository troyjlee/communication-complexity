import CommunicationComplexity.Probability.Finite

/-!
# Independent repetition

`FinDist.pi μ k` is the law of `k` independent draws from `μ`, on `Fin k → α`. The expectation of
a product of functions of distinct coordinates factors (`sum_pi_mul_prod`). Amplification and
Newman's theorem use it.
-/

namespace CommunicationComplexity

namespace FinDist

variable {α : Type*} [Fintype α]

/-- `k` independent draws from `μ`. -/
noncomputable def pi (μ : FinDist α) (k : ℕ) : FinDist (Fin k → α) where
  prob s := ∏ i, μ.prob (s i)
  nonneg s := Finset.prod_nonneg fun i _ => μ.nonneg _
  sum_eq_one := by
    have := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset α)) fun _ a => μ.prob a
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp [μ.sum_eq_one]

theorem pi_prob (μ : FinDist α) (k : ℕ) (s : Fin k → α) :
    (μ.pi k).prob s = ∏ i, μ.prob (s i) := rfl

/-- A tuple of positive probability has every coordinate of positive probability. -/
theorem pi_prob_ne_zero (μ : FinDist α) {k : ℕ} {s : Fin k → α} (h : (μ.pi k).prob s ≠ 0)
    (i : Fin k) : μ.prob (s i) ≠ 0 :=
  Finset.prod_ne_zero_iff.1 (by rwa [pi_prob] at h) i (Finset.mem_univ i)

/-- **Independence.** The expectation of `∏ᵢ g (s i)` over `k` independent draws is the `k`-th
power of the expectation of `g`. -/
theorem sum_pi_mul_prod (μ : FinDist α) (k : ℕ) (g : α → ℝ) :
    ∑ s, (μ.pi k).prob s * ∏ i, g (s i) = (∑ a, μ.prob a * g a) ^ k := by
  have := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset α))
    fun _ a => μ.prob a * g a
  rw [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [this]
  simp [pi_prob, Finset.prod_mul_distrib]

end FinDist

end CommunicationComplexity
