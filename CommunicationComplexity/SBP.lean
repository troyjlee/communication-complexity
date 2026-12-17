import CommunicationComplexity.SBP.Certificates
import CommunicationComplexity.SBP.Classes
import CommunicationComplexity.SBP.CommunicationClasses
import CommunicationComplexity.SBP.Weight.Query

/-!
# Small bounded-error probability

* `HasSBPQuery` charges query depth at any positive common threshold.
* `HasSBPProtocol` charges communication and the log inverse threshold.
* `SBP.Counting.query_separation` gives one query versus order `√m`
  queries for the AND of two copies of a promise problem on `m` bits.
* `SBP.Counting.total_separation` gives four queries versus a polynomial
  lower bound for a total function at every sufficiently large length.
* `SBP.Weight.query_bounds` gives six queries versus Ω(√(N/log³ N)) for
  the AND of two copies of a total function on N bits.
* `SBP.not_closed_under_intersection` is the query class separation.
* `SBP.Index.cost` lifts a two-copy witness to communication.
* `HasMAProtocol.sbp_copies` turns MA verification into two-copy SBP.
* `SBP.communication_separation` gives a total communication problem with
  logarithmic SBP cost, polynomial two-copy cost and an MA product bound.
* `SBP.communication_not_closed_under_intersection` and
  `SBP.exists_inSBP_not_inMA` give both communication class separations.

See `docs/plans/SBP_QUERY_PLAN.md`, `docs/plans/SBP_WEIGHT_PLAN.md` and
`docs/plans/SBP_COMMUNICATION_PLAN.md`.
-/
