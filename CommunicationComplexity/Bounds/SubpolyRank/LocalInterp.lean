import CommunicationComplexity.Bounds.SubpolyRank.Local.Assembly
import CommunicationComplexity.Bounds.SubpolyRank.Local.SignBasis
import CommunicationComplexity.Bounds.SubpolyRank.Local.FitBridge
import CommunicationComplexity.Bounds.SubpolyRank.Local.Selection
import CommunicationComplexity.Bounds.SubpolyRank.Local.TraceIneq
import CommunicationComplexity.Bounds.SubpolyRank.Local.Level
import CommunicationComplexity.Bounds.SubpolyRank.Local.Drop
import CommunicationComplexity.Bounds.SubpolyRank.Local.TensorRep
import CommunicationComplexity.Bounds.SubpolyRank.Local.Commutator
import CommunicationComplexity.Bounds.SubpolyRank.Local.Cluster

/-!
# Lemma 2.1 of Luo: local interpolation gives a rectangle

`localInterpBound : LocalInterpBound` proves Lemma 2.1 as pinned in `Interfaces.lean`, by
`Local.localInterpBound_of_leaves` from the nine leaves of §6:

* `Local.signBasis` (a sign factorization constructed from a maximum-volume column basis, with
  coefficients at most one) and `Local.fitBridge`
  (the third claim of (6.2): a fit at the points `p_i` bounds the interpolant at
  `z_i = (p_i, R_i/√r)`);
* `Local.selection` (choosing the anchors, l.1288–1304);
* `Local.traceIneq` ((6.5)), `Local.levelStep` and `Local.dropStep` (the potential drop for (6.6));
* `Local.tensorRep`, `Local.commutatorBound` and `Local.clusterStep` (the cluster bound (6.3)).

The coupling mass (6.1) (`Local.couplingMass`), the merging of equal rows and the assembly of
§6.3 enter through `localInterpBound_of_leaves`.
-/

namespace CommunicationComplexity.SubpolyRank

universe u v

/-- **Lemma 2.1** (local interpolation), as pinned in `LocalInterpBound`. -/
theorem localInterpBound : LocalInterpBound.{u, v} :=
  Local.localInterpBound_of_leaves Local.signBasis Local.fitBridge Local.selection
    Local.traceIneq Local.levelStep Local.dropStep Local.tensorRep Local.commutatorBound
    Local.clusterStep

end CommunicationComplexity.SubpolyRank
