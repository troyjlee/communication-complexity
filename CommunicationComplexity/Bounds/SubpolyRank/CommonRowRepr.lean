import CommunicationComplexity.Bounds.SubpolyRank.Construct.Remaining
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Translate

/-!
# Proposition 2.2 of Luo: the common row representation

`commonRowRepr : CommonRowRepr` proves Proposition 2.2 as pinned in `Interfaces.lean`, through
`commonRowRepr_of_finiteTranslate` (`Construct/Remaining.lean`) and the translation estimate
`Construct.Append.finiteTranslate` (§4.5).

The proof of §4 is split as follows.

* `CommonRow.lean`: `commonRowRepr_of_parts`, from twelve parts pinned in `Construct/Pins.lean`,
  and the contradiction on a good cycle (`Construct.cycleOutcome_of_parts`, which applies
  Proposition 3.1 and Lemma 4.1).
* `Construct/`: eleven of the parts, namely `paramBounds`, `maxDetBasis`, `fitBridge`,
  `dampedAlgebra`, `structuralMaps`, `tensorBounds`, `secondHyp`, `thirdHyp`, `gridToAll`,
  `excMass` and `stageProcess`.
* `Construct/Append/`: the twelfth part, `CycleValues`. Its glue applies Brouwer's fixed-point
  theorem at each `ρ > 0` and passes to the limit `ρ ↓ 0` (`Construct.cycleValues_of_parts`).
  Its parts are proved there, and include the names of the appended coordinates
  (`Append.appendNames`) and the translation estimate (`Append.finiteTranslate`).
-/

namespace CommunicationComplexity.SubpolyRank

universe u v

/-- **Proposition 2.2** (§4): `CommonRowRepr` holds. -/
theorem commonRowRepr : CommonRowRepr.{u, v} :=
  commonRowRepr_of_finiteTranslate Construct.Append.finiteTranslate

end CommunicationComplexity.SubpolyRank
