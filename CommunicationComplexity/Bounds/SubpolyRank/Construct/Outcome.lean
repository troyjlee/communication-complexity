import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Lift
import CommunicationComplexity.Bounds.SubpolyRank.HeatEstimate
import CommunicationComplexity.Bounds.SubpolyRank.TwoSamples

/-!
# The outcome of a cycle, from the parts

`cycleOutcome_of_parts`: the cycle parts of `Pins.lean` give `CycleOutcome` in the regime. This is
the argument of Luo §4.3–§4.6 around the four hypotheses:

1. `TensorBounds` gives `‖u_y‖ ≤ 1` and the span bound, so Lemma 4.1 (`twoSamples`, through
   `twoSamples_lift`) applies at every anchor with `ln(2 + 2d₀) ≤ ln(2 + 2r) ≤ 10⁻⁸ (ln k)²`; it
   gives the column set `S` and `SampleProp` for the conditioned law (lines 606–608).
2. `CycleValues`, applied to the conditioned laws, gives the appended coordinates and, at every
   anchor, the limiting operators with `LimitRel` and (4.7).
3. `StructuralMaps` gives the hypotheses of Proposition 3.1 on `Φ_u` and the factorizations
   (`mkFactor`), which define the exceptional set `heatExc`; `ExcMass` bounds its mass by `1/4`.
4. On a column of `S` outside the exceptional set that is good, qualified and above `2^{-m}`:
   `DampedAlgebra` gives the algebra, `TensorBounds` symmetry and (i), `SecondHyp` (ii),
   `ThirdHyp` (iii), and `GridToAll` (iv) from the grid. Proposition 3.1 (`Heat.heatEstimate`, at
   `E ≥ E₀` by `ParamBounds`) excludes this.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

universe u v

open Heat
open scoped InnerProductSpace

/-- **The outcome of every cycle**, from the parts: in the regime, `CycleOutcome` holds at every
stage `2 ≤ jp + 1 ≤ m` for every matrix. Lemma 4.1 and Proposition 3.1 are applied here. -/
theorem cycleOutcome_of_parts (hPB : ParamBounds) (hDA : DampedAlgebra) (hSM : StructuralMaps)
    (hTB : TensorBounds.{u, v}) (hSH : SecondHyp.{u, v}) (hTH : ThirdHyp.{u, v})
    (hGA : GridToAll) (hEM : ExcMass.{v}) (hCV : CycleValues.{u, v}) :
    Regime fun cs r => ∀ jp : ℕ, 1 ≤ jp → jp + 1 ≤ pm cs r →
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (F : X → Y → ℝ),
        CycleOutcome cs r jp F := by
  obtain ⟨E₀, hE₀⟩ := heatEstimate_iff_conds.mp heatEstimate
  obtain ⟨k₀, hk₀⟩ := twoSamples_lift.{v} twoSamples
  refine (((hPB E₀ k₀).and hTB).and ((hSH.and hTH).and hCV)).mono ?_
  rintro cs r ⟨⟨hP, hT⟩, ⟨hS2, hS3⟩, hC⟩ jp hjp hjm X Y _ _ F τ _ _ gr base old room C p wprev
    wcur π hcyc
  obtain ⟨hE0, hE1, hk0, hk1, hlogk, hexc, -⟩ := hP
  have hTx := hT jp hjp hjm X Y F τ gr base old room C p wprev wcur hcyc
  -- Lemma 4.1 at every anchor
  have hsamp : ∀ x, ∃ (S : Set Y) (hS : 0 < (π x).eventMass S),
      Real.exp (-(pk cs r * Real.log (1 + r))) ≤ (π x).eventMass S ∧
      SampleProp ((π x).cond S hS)
        (fun y => uVec (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y))) (pk cs r) := by
    intro x
    obtain ⟨-, -, hu, hspan, -⟩ := hTx x
    have hd : (Module.finrank ℝ (Submodule.span ℝ (Set.range fun y =>
        uVec (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y)))) : ℝ) ≤ r := by
      exact_mod_cast hspan
    have hd0 : (0 : ℝ) ≤ (Module.finrank ℝ (Submodule.span ℝ (Set.range fun y =>
        uVec (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y)))) : ℝ) := Nat.cast_nonneg _
    have hlog : Real.log (2 + 2 * (Module.finrank ℝ (Submodule.span ℝ (Set.range fun y =>
        uVec (pE cs r) (cycT gr base cs r jp (wprev x y) (wcur x y)))) : ℝ)) ≤
        1e-8 * Real.log (pk cs r) ^ 2 :=
      le_trans (Real.log_le_log (by linarith) (by linarith)) hlogk
    obtain ⟨S, hS, hm, hsp⟩ := hk₀ (pk cs r) hk0 Y (π x) _ _ hu hlog
    refine ⟨S, hS, le_trans ?_ hm, hsp⟩
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith)
  choose S hS hSm hSp using hsamp
  -- the appended coordinates, for the conditioned laws
  obtain ⟨loc, q, hloc, hqroom, hqrad, hRP⟩ :=
    hC jp hjp hjm X Y F τ gr base old room C p wprev wcur hcyc
      (fun x => (π x).cond (S x) (hS x))
      (fun x y => cycT gr base cs r jp (wprev x y) (wcur x y))
      (fun x y s h1 h2 => ((hTx x).2.1 y s h1 h2).1) (fun x => (hTx x).2.2.2.2)
  refine ⟨q, hqroom, hqrad, fun x => ?_⟩
  obtain ⟨Rb, Pb, hLim, hInd⟩ := hRP x
  obtain ⟨hΦn, hInt, hMod, hFac⟩ :=
    hSM (pE cs r) (pG cs r (jp + 1)) τ gr base loc Rb Pb hE1 hloc.1 hloc.2.1
      (fun u h1 h2 => (hLim.1 u h1 h2).2) hLim.2.1 hLim.2.2.1
  let Fct : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD (pE cs r) →
      Factor (muT gr (pE cs r) (pG cs r (jp + 1)) loc) (phiMap base Rb) a b :=
    fun a b ha hb hab => mkFactor base (hFac a b ha hb hab)
  refine ⟨S x, hS x, heatExc (pE cs r) (phiMap base Rb) Fct
    (fun y => cycT gr base cs r jp (wprev x y) (wcur x y)), hSm x, ?_, ?_⟩
  · -- the exceptional set is small
    exact hEM (pE cs r) hE1 (pk cs r) (by linarith) hexc _ _ (phiMap base Rb) Fct Y
      ((π x).cond (S x) (hS x)) (fun y => cycT gr base cs r jp (wprev x y) (wcur x y)) (hSp x)
      (fun a s' b l' ha hb hs hl g hg => hInd a b s' l' ha hb hs hl g hg)
  · -- a good kept column contradicts Proposition 3.1
    intro y _ hyE wnew hwnew hgood ⟨hqual, hbig⟩
    obtain ⟨A, hA⟩ := hDA τ gr base (g0 (pE cs r) (pG cs r (jp + 1)))
    have h1 := (hTx x).2.1 y
    have hsym := (hTx x).1 y
    have h2 := hS2 jp hjp hjm X Y F τ gr base old room C p wprev wcur hcyc loc q hloc hqroom x
      Rb Pb hLim y wnew hwnew hqual hgood
    have h3 := hS3 jp hjp hjm X Y F τ gr base old room C p wprev wcur hcyc loc q hloc hqroom x
      Rb Pb hLim y hqual hbig A hA
    have h4 : CondIV (pE cs r) (phiMap base Rb) Fct
        (cycT gr base cs r jp (wprev x y) (wcur x y)) := by
      intro a s' b l' ha hb hs hl t ht
      refine hGA (pE cs r) hE1 _ _ (phiMap base Rb) hΦn
        (cycT gr base cs r jp (wprev x y) (wcur x y)) (fun s h1' h2' => (h1 s h1' h2').1)
        a b s' l' (Fct a b ha hb (by omega)) ha hb hs hl (fun g hg => ?_) t ht
      by_contra hcon
      exact hyE ⟨a, s', b, l', ha, hb, hs, hl, g, hg, lt_of_not_ge hcon⟩
    have hStruct : StructHyp (pE cs r) A (phiMap base Rb) := ⟨hΦn, hInt, hMod A hA⟩
    exact hE₀ (pE cs r) hE0 _ A _ (phiMap base Rb) hStruct Fct
      (cycT gr base cs r jp (wprev x y) (wcur x y)) hsym ⟨h1, h2, h3, h4⟩

end CommunicationComplexity.SubpolyRank.Construct
