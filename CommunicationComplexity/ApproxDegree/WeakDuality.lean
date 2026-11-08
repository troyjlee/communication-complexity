import CommunicationComplexity.ApproxDegree.Basic
import Mathlib.Tactic.Linarith

/-!
# Weak duality for approximate degree

Ported from the approximate-degree library `ApproxDegOr` (`~/TEX/APPROX/lean`, commit `22c5777`,
file `ApproxDegOr/Cube.lean`, "Part A"), for Stage 8 of `NOF_PLAN.md` (§2.7).

* `Approximates p f ε`: the polynomial `p` approximates `f` within `ε` pointwise on the cube.
* `no_approx_of_dualWitness`: a `DualWitness f ε d` rules out every such approximation of total
  degree at most `d`. This is weak duality, a one-line Hölder estimate: no strong duality is
  needed for a lower bound.

**Changes from the source.** The definitions `toReal`, `evalB`, `ORf` and `DualWitness` of
`Cube.lean` live in `ApproxDegree/Basic.lean` and are not repeated here. The namespace is
`CommunicationComplexity.ApproxDegree` (the source file has none), `import Mathlib` is replaced by
the import of `ApproxDegree/Basic.lean`, and the source's closing remarks on where the rest of the
proof lives are dropped. The proof of `no_approx_of_dualWitness` is unchanged.
-/

namespace CommunicationComplexity.ApproxDegree

open scoped BigOperators

variable {n : ℕ}

/-- `p` approximates `f` within `ε` pointwise on the Boolean cube. -/
def Approximates (p : MvPolynomial (Fin n) ℝ) (f : (Fin n → Bool) → ℝ) (ε : ℝ) : Prop :=
  ∀ x, |evalB p x - f x| ≤ ε

/-- **Weak duality.** A dual witness rules out every polynomial `ε`-approximation of `f` of total
degree at most `d`: `ε ‖ψ‖₁ < ⟨ψ, f⟩ = ⟨ψ, f − p⟩ ≤ ε ‖ψ‖₁`. -/
theorem no_approx_of_dualWitness {n : ℕ} {f : (Fin n → Bool) → ℝ} {ε : ℝ} {d : ℕ}
    (W : DualWitness f ε d) :
    ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d → ¬ Approximates p f ε := by
  intro p hp happrox
  -- ∑ ψ·(f − p̂) = ∑ ψ·f − ∑ ψ·p̂ = ∑ ψ·f  (orthogonality kills the p̂ term).
  have hsplit : ∑ x, W.ψ x * (f x - evalB p x) = ∑ x, W.ψ x * f x := by
    have horth := W.orth p hp
    calc ∑ x, W.ψ x * (f x - evalB p x)
        = ∑ x, (W.ψ x * f x - W.ψ x * evalB p x) := by
            refine Finset.sum_congr rfl ?_; intro x _; ring
      _ = (∑ x, W.ψ x * f x) - ∑ x, W.ψ x * evalB p x := Finset.sum_sub_distrib _ _
      _ = ∑ x, W.ψ x * f x := by rw [horth, sub_zero]
  -- |∑ ψ·(f − p̂)| ≤ ∑ |ψ|·|f − p̂| ≤ ε · ∑ |ψ|.
  have hbound : ∑ x, W.ψ x * (f x - evalB p x) ≤ ε * ∑ x, |W.ψ x| := by
    calc ∑ x, W.ψ x * (f x - evalB p x)
        ≤ ∑ x, |W.ψ x * (f x - evalB p x)| := Finset.sum_le_sum (fun x _ => le_abs_self _)
      _ = ∑ x, |W.ψ x| * |f x - evalB p x| := by
            refine Finset.sum_congr rfl ?_; intro x _; rw [abs_mul]
      _ ≤ ∑ x, |W.ψ x| * ε := by
            refine Finset.sum_le_sum ?_; intro x _
            have hx : |f x - evalB p x| ≤ ε := by
              rw [abs_sub_comm]; exact happrox x
            exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ = ε * ∑ x, |W.ψ x| := by rw [← Finset.sum_mul, mul_comm]
  -- ε·‖ψ‖₁ < ∑ ψ·f = ∑ ψ·(f − p̂) ≤ ε·‖ψ‖₁ : contradiction.
  have hcorr := W.wellCorrelated
  rw [← hsplit] at hcorr
  linarith

end CommunicationComplexity.ApproxDegree
