import CommunicationComplexity.NOF.Interfaces
import CommunicationComplexity.ApproxDegree.OrWitness

/-!
# The dual witness for `OR`, in character form

Stage 8 of `NOF_PLAN.md` (§2.7, steps 3–4). The witness itself is ported from the
approximate-degree library `ApproxDegOr` into `ApproxDegree/` (see `ApproxDegree/OrWitness.lean`);
this file restates it for the disjointness argument of Stages 9–10.

* `orDualWitness`: discharges the pinned target `OrDualWitness`, by
  `ApproxDegree.exists_dualWitness_OR`.
* `sum_mul_chi_eq_zero_of_dualWitness`: a dual witness of degree `d` is orthogonal to every Walsh
  character `chi T` with `|T| ≤ d`, because `chi T` is `evalB` of the polynomial
  `∏_{t ∈ T} (1 − 2 X_t)` (`OrWit.chiPoly`), of total degree at most `|T|`.
* `sum_mul_sgn_or_of_dualWitness`: a dual witness for `ORf` at error `ε` has correlation more
  than `2ε ‖ψ‖₁` with `sgn ∘ OR`. Orthogonality to the constant `1` gives `∑ ψ = 0`, and
  `sgn (OR z) = 2 ORf z − 1`, so `∑ ψ · sgn(OR) = 2 ∑ ψ · ORf > 2ε ‖ψ‖₁`.

The plan names this file `Characters.lean`; it is `NOF/OrWitness.lean`.
-/

namespace CommunicationComplexity.NOF

open CommunicationComplexity Finset MvPolynomial
open scoped BigOperators

/-- **The dual witness for `OR`** (`OrDualWitness`): for `m ≥ 1` and `0 < ε < 1/2` there is a
dual witness for `ORf` on `{0,1}ᵐ` at error `ε` and degree `⌊(1 − 2ε)/(10(1 − ε)) √m⌋₊`. -/
theorem orDualWitness : OrDualWitness :=
  fun m ε hm hε hε' => ApproxDegree.exists_dualWitness_OR m hm ε hε hε'

namespace OrWit

/-- The Walsh character `chi T` as a real polynomial: `∏_{t ∈ T} (1 − 2 X_t)`. -/
noncomputable def chiPoly {m : ℕ} (T : Finset (Fin m)) : MvPolynomial (Fin m) ℝ :=
  ∏ t ∈ T, (1 - 2 • X t)

/-- On the cube, `chiPoly T` evaluates to the character `chi T`. -/
theorem chi_eq_evalB {m : ℕ} (T : Finset (Fin m)) (z : Fin m → Bool) :
    chi T z = ApproxDegree.evalB (chiPoly T) z := by
  rw [chi, ApproxDegree.evalB, chiPoly, map_prod]
  refine prod_congr rfl fun t _ => ?_
  rw [map_sub, map_one, map_nsmul, eval_X, ApproxDegree.toReal]
  cases z t <;> norm_num

/-- `chiPoly T` has total degree at most `|T|`: each factor has degree at most `1`. -/
theorem totalDegree_chiPoly_le {m : ℕ} (T : Finset (Fin m)) :
    (chiPoly T).totalDegree ≤ T.card := by
  have h1 : ∀ t, (1 - 2 • X t : MvPolynomial (Fin m) ℝ).totalDegree ≤ 1 := fun t =>
    (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega)
      ((totalDegree_smul_le _ _).trans (totalDegree_X t).le))
  calc (chiPoly T).totalDegree ≤ ∑ t ∈ T, (1 - 2 • X t : MvPolynomial (Fin m) ℝ).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ _t ∈ T, 1 := sum_le_sum fun t _ => h1 t
    _ = T.card := by rw [sum_const, smul_eq_mul, mul_one]

/-- A dual witness has total mass `0`: it is orthogonal to the constant polynomial `1`. -/
theorem sum_psi_eq_zero {m : ℕ} {f : (Fin m → Bool) → ℝ} {ε : ℝ} {d : ℕ}
    (W : ApproxDegree.DualWitness f ε d) : ∑ z, W.ψ z = 0 := by
  have h := W.orth 1 (by rw [totalDegree_one]; exact Nat.zero_le d)
  simpa [ApproxDegree.evalB] using h

/-- `OR` in signs is `2 ORf − 1`. -/
theorem sgn_or_eq {m : ℕ} (z : Fin m → Bool) :
    sgn (decide (∃ t, z t = true)) = 2 * ApproxDegree.ORf z - 1 := by
  by_cases h : ∃ t, z t = true <;> norm_num [sgn, ApproxDegree.ORf, h]

end OrWit

/-- **A dual witness is orthogonal to the low-degree characters**: if `W` is a dual witness of
degree `d`, then `∑_z ψ(z) chi_T(z) = 0` for every `T` with `|T| ≤ d`. -/
theorem sum_mul_chi_eq_zero_of_dualWitness {m : ℕ} {f : (Fin m → Bool) → ℝ} {ε : ℝ} {d : ℕ}
    (W : ApproxDegree.DualWitness f ε d) (T : Finset (Fin m)) (hT : T.card ≤ d) :
    ∑ z, W.ψ z * chi T z = 0 := by
  simp only [OrWit.chi_eq_evalB]
  exact W.orth _ ((OrWit.totalDegree_chiPoly_le T).trans hT)

/-- **Correlation with `OR` in signs**: a dual witness for `ORf` at error `ε` has correlation more
than `2ε ‖ψ‖₁` with `sgn ∘ OR`. -/
theorem sum_mul_sgn_or_of_dualWitness {m : ℕ} {ε : ℝ} {d : ℕ}
    (W : ApproxDegree.DualWitness (ApproxDegree.ORf : (Fin m → Bool) → ℝ) ε d) :
    2 * ε * ∑ z, |W.ψ z| < ∑ z, W.ψ z * sgn (decide (∃ t, z t = true)) := by
  have hsum : ∑ z, W.ψ z * sgn (decide (∃ t, z t = true)) =
      2 * ∑ z, W.ψ z * ApproxDegree.ORf z - ∑ z, W.ψ z := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [OrWit.sgn_or_eq]
    ring
  have hc := W.wellCorrelated
  rw [hsum, OrWit.sum_psi_eq_zero W]
  linarith

end CommunicationComplexity.NOF
