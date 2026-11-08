import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-!
# Dual witnesses for approximate degree

Definitions from the approximate-degree library `ApproxDegOr` (`~/TEX/APPROX/lean`, commit
`22c5777`, file `ApproxDegOr/Cube.lean`), moved here so that `NOF/Interfaces.lean` can state the
target `OrDualWitness`. Stage 8 of `NOF_PLAN.md` ports the rest of the chain that constructs the
witness for `OR`. The definitions are unchanged apart from the namespace.

* `toReal x`: the Boolean point `x` as a 0/1 vector in `ℝⁿ`.
* `evalB q x`: the real multivariate polynomial `q` evaluated at the Boolean point `x`.
* `ORf`: the 0/1-valued `OR` function on `{0,1}ⁿ`.
* `DualWitness f ε d`: a function `ψ` on the cube that is orthogonal to every polynomial of total
  degree at most `d` and correlates with `f` beyond the `ε`-fraction of its `ℓ¹` mass. By weak
  duality it certifies that no polynomial of degree at most `d` approximates `f` within `ε`
  pointwise. Its normalization `∑ |ψ| = 1` is not forced; it is folded into the correlation
  inequality.
-/

namespace CommunicationComplexity.ApproxDegree

open MvPolynomial

variable {n : ℕ}

/-- The Boolean point `x` as a 0/1 vector in `ℝⁿ`. -/
def toReal (x : Fin n → Bool) : Fin n → ℝ := fun i => if x i then 1 else 0

theorem toReal_def (x : Fin n → Bool) : toReal x = fun i => if x i then 1 else 0 :=
  rfl

/-- A real multivariate polynomial evaluated at a Boolean point of the cube. -/
noncomputable def evalB (q : MvPolynomial (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  MvPolynomial.eval (toReal x) q

theorem evalB_def (q : MvPolynomial (Fin n) ℝ) (x : Fin n → Bool) :
    evalB q x = MvPolynomial.eval (toReal x) q :=
  rfl

/-- The 0/1-valued `OR` function on the cube. -/
def ORf (x : Fin n → Bool) : ℝ := if ∃ i, x i then 1 else 0

theorem ORf_def (x : Fin n → Bool) : ORf x = if ∃ i, x i then 1 else 0 :=
  rfl

/-- **A dual witness** certifying that no polynomial of total degree at most `d` approximates `f`
within `ε` pointwise on the cube: `ψ` is orthogonal to every polynomial of total degree at most
`d`, and it correlates with `f` beyond the `ε`-fraction of its `ℓ¹` mass. -/
structure DualWitness (f : (Fin n → Bool) → ℝ) (ε : ℝ) (d : ℕ) where
  /-- The witness. -/
  ψ : (Fin n → Bool) → ℝ
  /-- `ψ` is orthogonal to every polynomial of total degree at most `d`. -/
  orth : ∀ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ d → ∑ x, ψ x * evalB q x = 0
  /-- `ψ` correlates with `f` beyond the `ε`-fraction of its `ℓ¹` mass. -/
  wellCorrelated : ε * (∑ x, |ψ x|) < ∑ x, ψ x * f x

theorem nonempty_dualWitness_iff (f : (Fin n → Bool) → ℝ) (ε : ℝ) (d : ℕ) :
    Nonempty (DualWitness f ε d) ↔
      ∃ ψ : (Fin n → Bool) → ℝ,
        (∀ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ d → ∑ x, ψ x * evalB q x = 0) ∧
          ε * (∑ x, |ψ x|) < ∑ x, ψ x * f x :=
  ⟨fun ⟨W⟩ => ⟨W.ψ, W.orth, W.wellCorrelated⟩, fun ⟨ψ, h₁, h₂⟩ => ⟨⟨ψ, h₁, h₂⟩⟩⟩

end CommunicationComplexity.ApproxDegree
