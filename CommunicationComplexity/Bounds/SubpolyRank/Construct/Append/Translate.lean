import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Translate.Assemble

/-!
# The translation estimate at fixed `ρ` (`FiniteTranslate`)

Luo, "A Subpolynomial Bound for the Log-Rank Problem", §4.5 (lines 709–794, (4.7)–(4.9)), in the
form of the milestone-0 report (`sec4b-construction.md`, F14–F28): at a fixed point of `Ψ` with
proposals in the unit balls, the test of the split `a + b` on the proposals at the anchor `x`,
after the residual `(I - P_{a+b,e}(s_e))^{1/2}`, has squared Frobenius norm at most
`(10⁶ D² t_j/(α√h) + n y_{e+1})²` (`e = e_{a+b}`, `n = |X|`).

The proof is split as follows.

* `Translate/Poly.lean`: the binomial expansion `p_μ(z + w) = ∑_ν splitCoef(μ; ν, μ - ν) p_ν(z)
  p_{μ-ν}(w)` (`pmon_add`) and the Vandermonde bound on the squared split coefficients
  (`sum_splitCoef_sq_le`).
* `Translate/Shift.lean`: the moment matrices `S_w` (translation), `J` (rescaling), `Δ₂(y ⊗ ·)`
  (`d2M`) and `K` (the new variables), with `Δ₂(y ⊗ ev_b(w)) = S_w y - J y` (`d2M_evB`),
  `S_w ev_a(z) = ev_u(z + w) - ev_u(w)` (`shiftM_evA`), `J ev_a(z) = ev_u(z)` (`jM_evA`),
  `S_w Δ = θ K ev_b(w)` for arrays `Δ` recorded in new coordinates (`shiftM_new`), and
  `∑_A ‖K_A y‖² ≤ β_b^{-2} ‖y‖²` (`sum_norm_kM_sq_le`).
* `Translate/Core.lean`: the stage-free estimate `core_bound`.
* `Translate/Test.lean`: the test as a sum over the external indices (`sum_qform_test`).
* `Translate/Assemble.lean`: the data of the appends and the assembly `translate_bound`.

Compared with the paper's sketch, the external index is contracted jointly (F18: Frobenius norms
throughout, so no factor `√dim` as in F27 appears), and the constant of the new-variable term is
`β_b^{-1} = 10⁶ b² ≤ 10⁶ D²` (sharper than the `2·10⁶ D³` of F25, through the Vandermonde bound with
squares). The hypothesis `κ₁.kg = κ₂.kg` of `FiniteTranslate` is not needed.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

universe u

/-- **The translation estimate at fixed `ρ`** (§4.5, lines 709–794, (4.8), (4.9); milestone-0
report F14–F28): `FiniteTranslate` holds. Proof: `Translate.translate_bound`. -/
theorem finiteTranslate : FiniteTranslate.{u} := by
  intro X _ τ _ _ 𝔤 room cv hyp ρ hρ0 hρ1 u hu hfix x κ₁ κ₂ _
  exact Translate.translate_bound 𝔤 cv hyp hρ0 hρ1 u hu hfix x κ₁ κ₂

end CommunicationComplexity.SubpolyRank.Construct.Append
