import CommunicationComplexity.Bounds.SubpolyRank.Construct.BridgeFeature
import CommunicationComplexity.Bounds.SubpolyRank.Construct.BridgeGram
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins

/-!
# From a polynomial fit to the Gram form (§4.7)

Luo §4.7, lines 861–865: "Undoing the multiplier `γ` gives ordinary coefficient norm at most
`R^E 2^{1-m}/γ ≤ 2kR^{2E}`. Taking `a = hG_m` in (2.1) multiplies degree `l` coefficients by
`√(l!)/G_m^{l/2} ≤ 1`." This file proves the pinned part `FitBridge`: a fit of the targets
`γ c_i` by a polynomial `∑_ν w_ν p_ν` (monomials of positive degree and grade at most `G`, every
variable of grade at least one) at the points `√h (P_i - P_x)`, with `‖w‖ ≤ N`, gives
`HasExpFit (h G) P x c (N/γ)`.

Proof. With `a = hG`, the feature map `q_a(z) = ⊕_l (√(a^l/l!) p_ν(z))_{|ν| = l}` has kernel
`exp(a ⟨z, z'⟩)` (`Bridge.inner_featQ`, by the multinomial theorem). Since
`p_ν(√h z) = h^{|ν|/2} p_ν(z)`, the polynomial is `⟨V, q_a(·)⟩` for `V` with coefficients
`w_ν √(|ν|!/G^{|ν|})` (`Bridge.inner_vecV_featQ`), and `|ν| ≤ grade(ν) ≤ G` gives
`|ν|! ≤ G^{|ν|}`, so `‖V‖ ≤ ‖w‖ ≤ N` (`Bridge.norm_vecV_le`). Projecting `V` onto the span of the
features `q_a(P_i - P_x)` gives `β` (`Bridge.hasExpFit_of_feature`), and dividing by `γ`
gives the targets `c` and the bound `N/γ` (`Bridge.hasExpFit_scale`).
-/

namespace CommunicationComplexity.SubpolyRank.Construct

universe u

/-- **From a polynomial fit to the Gram form** (§4.7, lines 861–865). -/
theorem fitBridge : FitBridge.{u} := by
  intro X _ n gr G P h γ N x c w hgr hG hh hγ hN hfit
  have ha : 0 ≤ h * (G : ℝ) := mul_nonneg hh.le (Nat.cast_nonneg G)
  refine Bridge.hasExpFit_scale hγ ?_
  refine Bridge.hasExpFit_of_feature (φ := fun i => Bridge.featQ ha (P i - P x))
    (v := Bridge.vecV gr G w) (fun i j => Bridge.inner_featQ ha _ _) (fun i => ?_)
    ((Bridge.norm_vecV_le hgr hG w).trans hN)
  rw [Bridge.inner_vecV_featQ hgr hG hh]
  exact hfit i

end CommunicationComplexity.SubpolyRank.Construct
