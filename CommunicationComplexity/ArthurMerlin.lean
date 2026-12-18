import CommunicationComplexity.ArthurMerlin.Verifier

/-!
# Arthur–Merlin versus Merlin–Arthur communication

* `ArthurMerlin.exists_inAM_not_inMA` proves the separation on total functions.
* `ArthurMerlin.total_separation` gives the explicit finite bound for every
  sufficiently large number of input bits per party.
* `ArthurMerlin.total_discrepancy` and `ArthurMerlin.total_product_bound`
  preserve the discrepancy estimate and asymmetric MA bound on bit strings.
* `ArthurMerlin.total_bounds` states the AM protocol, the discrepancy estimate
  and both MA bounds for a single function.
* `ArthurMerlin.inAM_iff_verifier` and `ArthurMerlin.total_separation_verifier`
  express the result with interactive verification for both classes.
* `HasMAProtocol.cost_of_discrepancy` bounds the product of the proof and
  verification costs. `HasAMCover.totalize` transfers any AM cover using
  certificates of failed checks.
* `ArthurMerlin.Rows.Certificate.promise_iff` expresses the row promise by
  quadratic equations. `Rows.Certificate.finite_bounds` compiles them to a
  private four-bit layout and proves the communication bounds.

See `docs/plans/AM_TOTAL_PLAN.md` for the proof and model conventions.
-/
