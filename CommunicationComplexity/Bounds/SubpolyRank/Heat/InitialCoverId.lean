import CommunicationComplexity.Bounds.SubpolyRank.Heat.Pins

/-!
# The cover identity for `P(0)`

Luo, §3.3, proof of (3.9), lines 422–426 of the source: "In the convention `ζ^{s/2}/s!`, the
order `s` coefficient of `P(0)` is `C_s(T)` restricted to input orders at most `D`." Here
`C_s(T) = ∑_{I ∪ J = [s]} C_{I,J}(T_{|I|}, T_{|J|})` is the sum over ordered covers of `[s]` by
two nonempty sets (`coverSum`), and the restriction keeps the covers with `|I|, |J| ≤ D`
(`coverSumLe`). The identity needs the `T_s` to be symmetric (the paper's standing convention,
pinned as `SymmT`).

This file defines the two halves `coverSumLe` and `coverSumGt` of `coverSum` and states the
identity as the `Prop` `CoverIdentity`; it is proved in `Heat/InitialCovers.lean`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Initial

open Finset

variable {n : ℕ}

/-- The ordered covers `I ∪ J = [s]` by nonempty sets, as in `coverSum`. -/
def covers (s : ℕ) : Finset (Finset (Fin s) × Finset (Fin s)) :=
  (Finset.univ : Finset (Finset (Fin s) × Finset (Fin s))).filter
    (fun IJ => IJ.1 ≠ ∅ ∧ IJ.2 ≠ ∅ ∧ IJ.1 ∪ IJ.2 = Finset.univ)

/-- `C_s(T)` restricted to the covers with `|I| ≤ D` and `|J| ≤ D`. -/
noncomputable def coverSumLe (E : ℕ) (A : HeatAlg n) (T : ∀ s, VT n s) (s : ℕ) : VT n s :=
  ∑ IJ ∈ (covers s).filter (fun IJ => IJ.1.card ≤ dD E ∧ IJ.2.card ≤ dD E),
    coverT A IJ.1 IJ.2 (T IJ.1.card) (T IJ.2.card)

/-- The omitted covers: `|I| > D` or `|J| > D`. -/
noncomputable def coverSumGt (E : ℕ) (A : HeatAlg n) (T : ∀ s, VT n s) (s : ℕ) : VT n s :=
  ∑ IJ ∈ (covers s).filter (fun IJ => ¬ (IJ.1.card ≤ dD E ∧ IJ.2.card ≤ dD E)),
    coverT A IJ.1 IJ.2 (T IJ.1.card) (T IJ.2.card)

theorem coverSum_eq (E : ℕ) (A : HeatAlg n) (T : ∀ s, VT n s) (s : ℕ) :
    coverSum A T s = coverSumLe E A T s + coverSumGt E A T s :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- **The cover identity** (lines 422–426): for symmetric `T_s`, the order `s` coefficient of
`P(0) = X(0) + S(0)`, in the convention `ζ^{s/2}/s! = D^{20 s}/s!`, is `C_s(T)` restricted to
covers with `|I|, |J| ≤ D`. -/
def CoverIdentity : Prop :=
  ∀ (E n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s), SymmT E T →
    pFock E A Φ T 0 =
      ∑ s ∈ Finset.Icc 1 (2 * dD E),
        ((dD E : ℝ) ^ (20 * s) / s.factorial) • ev (coverSumLe E A T s)

theorem coverIdentity_iff :
    CoverIdentity ↔
      ∀ (E n : ℕ) (A : HeatAlg n) (μ : ℕ → Type) [∀ u, Fintype (μ u)]
        (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s), SymmT E T →
        pFock E A Φ T 0 =
          ∑ s ∈ Finset.Icc 1 (2 * dD E),
            ((dD E : ℝ) ^ (20 * s) / s.factorial) • ev (coverSumLe E A T s) :=
  Iff.rfl

end CommunicationComplexity.SubpolyRank.Heat.Initial
