import CommunicationComplexity

/-!
# Sanity checks for the hypercube dual witness for `OR`

These checks test `ApproxDegree/CubeReduction.lean` and the files it ports with it
(`BestApprox`, `Alternation`, `PropExact`, `Sharp`, `SharpPhase`):

* at error `255/512`, the value used by `ArthurMerlin.Rows.exists_rowLaws`, the degree
  `⌊√((1 − 2ε)/2)·√m⌋₊` of `exists_dualWitness_OR_sqrt` is `⌊√(m/512)⌋₊`, which is `3` at
  `m = 4608 = 512·3²`, so the witness is not of degree zero;
* the main declarations use only the standard axioms.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.ApproxDegree

/-- At error `255/512` and `m = 4608` the degree of `exists_dualWitness_OR_sqrt` is `3`. -/
example : ⌊Real.sqrt ((1 - 2 * (255 / 512 : ℝ)) / 2) * Real.sqrt ((4608 : ℕ) : ℝ)⌋₊ = 3 := by
  rw [← Real.sqrt_mul (by norm_num),
    show (1 - 2 * (255 / 512 : ℝ)) / 2 * ((4608 : ℕ) : ℝ) = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- So there is a dual witness of degree `3` for `OR` on `4608` bits at error `255/512`. -/
example : Nonempty (DualWitness (ORf : (Fin 4608 → Bool) → ℝ) (255 / 512) 3) := by
  have h := exists_dualWitness_OR_sqrt 4608 (by norm_num) (255 / 512) (by norm_num) (by norm_num)
  rwa [← Real.sqrt_mul (by norm_num),
    show (1 - 2 * (255 / 512 : ℝ)) / 2 * ((4608 : ℕ) : ℝ) = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), show ⌊(3 : ℝ)⌋₊ = 3 by norm_num] at h

/-- info: 'CommunicationComplexity.ApproxDegree.exists_dualWitness_OR_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ApproxDegree.exists_dualWitness_OR_sqrt

/-- info: 'CommunicationComplexity.ApproxDegree.dualWitness_OR_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ApproxDegree.dualWitness_OR_tail

/-- info: 'CommunicationComplexity.ApproxDegree.dualWitness_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ApproxDegree.dualWitness_of_lower

/-- info: 'CommunicationComplexity.ApproxDegree.cubeCert_orth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ApproxDegree.cubeCert_orth

/-- info: 'CommunicationComplexity.ApproxDegree.cubeCert_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ApproxDegree.cubeCert_corr

/-- info: 'CommunicationComplexity.ApproxDegree.exists_univariate_of_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ApproxDegree.exists_univariate_of_cube

/-- info: 'CommunicationComplexity.ApproxDegree.exists_cube_of_univariate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ApproxDegree.exists_cube_of_univariate

/-- info: 'CommunicationComplexity.ApproxDegree.prop_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ApproxDegree.prop_exact

/-- info: 'CommunicationComplexity.ApproxDegree.cheb_lower_bound_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.ApproxDegree.cheb_lower_bound_tail

end CommunicationComplexityChecks
