import CommunicationComplexity.Bounds.SubpolyRank.Construct.Stages.Final
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Stages.Variables
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins

/-!
# The stage process from the parameter facts

`StageParams cs r` collects every fact about the parameters at `(c_*, r)` that the stage process
uses: those of the loop (`LoopParams`), those of the names (`NameParams`), the total mass
`e^{-k L^{10}} ≤ ρ^{N_* m}` with `ρ = e^{-k ln(1 + r)}/4` (§4.7, lines 840–841: the cost of every
cycle is `k ln(1 + r) + ln 4`), the total radius `1 + N_* m · karr α² ≤ 4` (lines 842–845), and
`ln nBound ≤ k⁵` (lines 856–857).

`stageProcess_of_params`: if `StageParams` holds in the regime, `StageProcess` holds.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Stages

open Heat

universe u v

/-- The parameter facts used by the stage process. -/
structure StageParams (cs : ℝ) (r : ℕ) : Prop where
  loop : LoopParams cs r
  names : NameParams cs r
  mass : Real.exp (-(pk cs r * lL (pE cs r) ^ 10)) ≤ massF cs r ^ (nStar (pE cs r) * pm cs r)
  rad : 1 + ((nStar (pE cs r) * pm cs r : ℕ) : ℝ) * radF cs r ≤ 4
  log_nBound : Real.log (nBound cs r) ≤ pk cs r ^ 5

/-- **The stage process from the parameter facts.** -/
theorem stageProcess_of_params (h : Regime StageParams) : StageProcess.{u, v} := by
  refine h.mono fun cs r hP => ?_
  intro X Y _ _ f hrank ν ⟨col, wb, hwb, hcol⟩ hCO
  obtain ⟨n, Λ, hn, hnB⟩ := exists_layout hP.names
  have hF : ∀ i y, signMatrix f i y = 1 ∨ signMatrix f i y = -1 := by
    intro i y; rw [signMatrix_apply]; split_ifs <;> simp
  have hlog : Real.log n ≤ pk cs r ^ 5 := by
    have h1 : (n : ℝ) ≤ (nBound cs r : ℝ) := by exact_mod_cast hnB
    exact le_trans (Real.log_le_log (by exact_mod_cast hn) h1) hP.log_nBound
  exact finalFits_of_layout hP.loop hF (le_of_eq hrank) hwb hcol hCO hP.mass hP.rad Λ hn hlog

end CommunicationComplexity.SubpolyRank.Construct.Stages
