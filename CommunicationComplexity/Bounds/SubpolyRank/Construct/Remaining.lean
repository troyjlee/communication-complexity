import CommunicationComplexity.Bounds.SubpolyRank.CommonRow
import CommunicationComplexity.Bounds.SubpolyRank.Construct.ParamBounds
import CommunicationComplexity.Bounds.SubpolyRank.Construct.MaxDet
import CommunicationComplexity.Bounds.SubpolyRank.Construct.FitBridge
import CommunicationComplexity.Bounds.SubpolyRank.Construct.DampedAlgebra
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Structural
import CommunicationComplexity.Bounds.SubpolyRank.Construct.TensorBounds
import CommunicationComplexity.Bounds.SubpolyRank.Construct.SecondHyp
import CommunicationComplexity.Bounds.SubpolyRank.Construct.ThirdHyp
import CommunicationComplexity.Bounds.SubpolyRank.Construct.GridToAll
import CommunicationComplexity.Bounds.SubpolyRank.Construct.ExcMass
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Stages
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Reduce
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Names

/-!
# Proposition 2.2 from the parts of §4.4–4.5

Eleven of the twelve parts of `commonRowRepr_of_parts` are proved (`paramBounds`, `maxDetBasis`,
`fitBridge`, `dampedAlgebra`, `structuralMaps`, `tensorBounds`, `secondHyp`, `thirdHyp`,
`gridToAll`, `excMass`, `stageProcess`), and the twelfth, `CycleValues`, is proved from
`StructuralMaps`, `Append.AppendNames` and `Append.FiniteTranslate` by
`Append.cycleValues_of_remaining`: the glue there applies Brouwer's fixed-point theorem at each
`ρ > 0` and passes to the limit `ρ ↓ 0`.

`commonRowRepr_of_remaining` is the intermediate reduction to `Append.AppendNames` (the naming and
counting of the appended variables, §4.4 lines 681–686 and §4.7 lines 846–856) and
`Append.FiniteTranslate` (the translation argument at fixed `ρ`, §4.5 lines 709–794).
`AppendNames` is proved (`Append.appendNames`), so `commonRowRepr_of_finiteTranslate` proves
`CommonRowRepr` from `FiniteTranslate`, which is proved in `Append/Translate.lean`; the final
theorem `commonRowRepr` is in `Bounds/SubpolyRank/CommonRowRepr.lean`.
-/

namespace CommunicationComplexity.SubpolyRank

universe u v

open Construct in
/-- **Proposition 2.2 from the parts `AppendNames` and `FiniteTranslate`** (an intermediate
reduction; `AppendNames` is proved, see `commonRowRepr_of_finiteTranslate`). -/
theorem commonRowRepr_of_remaining (hN : Append.AppendNames) (hT : Append.FiniteTranslate.{u}) :
    CommonRowRepr.{u, v} :=
  commonRowRepr_of_parts paramBounds maxDetBasis fitBridge dampedAlgebra structuralMaps
    tensorBounds secondHyp thirdHyp gridToAll excMass
    (Append.cycleValues_of_remaining hN structuralMaps hT) stageProcess

open Construct in
/-- **Proposition 2.2 from the translation argument** `FiniteTranslate` alone: `AppendNames` is
proved (`Construct.Append.appendNames`). -/
theorem commonRowRepr_of_finiteTranslate (hT : Append.FiniteTranslate.{u}) :
    CommonRowRepr.{u, v} :=
  commonRowRepr_of_remaining Append.appendNames hT

end CommunicationComplexity.SubpolyRank
