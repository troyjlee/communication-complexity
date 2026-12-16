import CommunicationComplexity.Bounds.SubpolyRank.Samples.Assembly
import CommunicationComplexity.Bounds.SubpolyRank.Samples.LowRank
import CommunicationComplexity.Bounds.SubpolyRank.Samples.Matching
import CommunicationComplexity.Bounds.SubpolyRank.Samples.Concentration
import CommunicationComplexity.Bounds.SubpolyRank.Samples.Compare

/-!
# Lemma 4.1 of Luo: two samples

`twoSamples : TwoSamples` proves Lemma 4.1 as pinned in `Interfaces.lean`, by
`Samples.twoSamples_of_parts` from the four parts of §5:

* `Samples.lowRankProjection` (§5.2, the data (5.3)–(5.4));
* `Samples.symmBound` (§5.3, the last bound of (5.5));
* `Samples.tailBound` (§5.4, (5.6));
* `Samples.comparison` (§5.5, (5.7)).

§5.1 (the restriction by entropy and the bound (5.2)) enters through `twoSamples_of_parts`.
-/

namespace CommunicationComplexity.SubpolyRank

/-- **Lemma 4.1** (two samples), as pinned in `TwoSamples`. -/
theorem twoSamples : TwoSamples :=
  Samples.twoSamples_of_parts Samples.lowRankProjection Samples.symmBound Samples.tailBound
    Samples.comparison

end CommunicationComplexity.SubpolyRank
