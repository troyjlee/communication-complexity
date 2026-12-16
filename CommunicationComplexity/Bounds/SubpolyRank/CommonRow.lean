import CommunicationComplexity.Bounds.SubpolyRank.Construct.Outcome

/-!
# Proposition 2.2 from the parts of §4

`commonRowRepr_of_parts`: the twelve parts of `Construct/Pins.lean` give Proposition 2.2
(`CommonRowRepr`) with exponent `C = 5`. Lemma 4.1 and Proposition 3.1 enter through
`cycleOutcome_of_parts`.

The assembly (Luo §4.7, lines 858–866): in the regime, take `r = rank`; `MaxDetBasis` gives the
initial basis, `cycleOutcome_of_parts` the outcome of every cycle, `StageProcess` the final fits
(4.4) at the final scale `t_m = 1`, and `FitBridge` turns each into the Gram form with
`a = h G_m`, `M = 2 R^E 2^{-m} / γ`, `c = e^{-k L^{10}}`; `ParamBounds` bounds `a`, `M`,
`ln(1/c) = k L^{10}` by `k⁵`, and `StageProcess` bounds `ln n₀`.

The final theorem `commonRowRepr : CommonRowRepr` is not proved here: the parts are pinned, not
proved.
-/

namespace CommunicationComplexity.SubpolyRank

universe u v

open Construct Heat

/-- **Proposition 2.2 from the parts of §4.** -/
theorem commonRowRepr_of_parts (hPB : ParamBounds) (hMD : MaxDetBasis.{u, v})
    (hFB : FitBridge.{u}) (hDA : DampedAlgebra) (hSM : StructuralMaps)
    (hTB : TensorBounds.{u, v}) (hSH : SecondHyp.{u, v}) (hTH : ThirdHyp.{u, v})
    (hGA : GridToAll) (hEM : ExcMass.{v}) (hCV : CycleValues.{u, v})
    (hSP : StageProcess.{u, v}) : CommonRowRepr.{u, v} := by
  obtain ⟨cs, hcs, r₀, hr₀⟩ :=
    (((hPB 0 0).and (cycleOutcome_of_parts hPB hDA hSM hTB hSH hTH hGA hEM hCV)).and hSP).exists
  refine ⟨cs, 5, max r₀ 1, hcs, by norm_num, fun X Y _ _ f hr ν => ?_⟩
  obtain ⟨⟨hP, hCO⟩, hS⟩ := hr₀ (signMatrix f).rank (le_trans (le_max_left _ _) hr)
  obtain ⟨-, hE1, -, hk1, -, -, hG1, hh0, ha1, hak, hγ0, hMk, hck⟩ := hP
  have hr1 : 1 ≤ (signMatrix f).rank := le_trans (le_max_right _ _) hr
  obtain ⟨col, w, hw, hcol⟩ := hMD X Y f hr1
  obtain ⟨n, gr, P, hn, hlogn, hgr, hP2, hfits⟩ :=
    hS X Y f rfl ν ⟨col, w, hw, hcol⟩ (fun jp h1 h2 => hCO jp h1 h2 X Y _)
  have hk5 : kParam cs (signMatrix f).rank ^ (5 : ℝ) = pk cs (signMatrix f).rank ^ 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rfl
  have hR : 0 ≤ rR (pE cs (signMatrix f).rank) := by unfold rR; positivity
  have hL : 1 ≤ lL (pE cs (signMatrix f).rank) := one_le_lL hE1
  refine ⟨n, P, ph cs (signMatrix f).rank * pG cs (signMatrix f).rank (pm cs (signMatrix f).rank),
    2 * rR (pE cs (signMatrix f).rank) ^ pE cs (signMatrix f).rank /
      2 ^ pm cs (signMatrix f).rank / pγ cs (signMatrix f).rank,
    Real.exp (-(pk cs (signMatrix f).rank * lL (pE cs (signMatrix f).rank) ^ 10)),
    hn, hP2, ha1, ?_, Real.exp_pos _, ?_, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · exact div_nonneg (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hR _)) (by positivity))
      hγ0.le
  · rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  · rw [hk5]; exact hak
  · rw [hk5]; exact hMk
  · rw [hk5]; exact hlogn
  · rw [hk5, one_div, Real.log_inv, Real.log_exp, neg_neg]; exact hck
  · obtain ⟨Es, hEs, hfy⟩ := hfits x
    refine ⟨Es, hEs, fun y hy => ?_⟩
    obtain ⟨wv, hwn, hwfit⟩ := hfy y hy
    exact hFB X n gr (pG cs (signMatrix f).rank (pm cs (signMatrix f).rank)) P
      (ph cs (signMatrix f).rank) (pγ cs (signMatrix f).rank) _ x
      (fun i => signMatrix f i y - signMatrix f x y) wv hgr hG1 hh0 hγ0 hwn hwfit

end CommunicationComplexity.SubpolyRank
