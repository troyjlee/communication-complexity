import CommunicationComplexity.QMA.Protocol
import CommunicationComplexity.QMA.Separation
import CommunicationComplexity.QMA.Lengths
import CommunicationComplexity.QMA.Weight

/-!
# Quantum Merlin–Arthur communication

* `QMA.Run.protocol` and `QMA.Run.protocol_flip` expand a sequence of qubit
  transmissions with a shared prior into a `HasQMAProtocol` witness.
* `QMA.ip_lower` proves the combined cost lower bound for exact private
  encodings of the approximate counting promise under inner-product lifting.
* `QMA.counting_ip` specializes this to the graph certificate at the
  block width used in the research draft.
* `QMA.communication_bounds` and `QMA.exists_inSBP_not_inQMA` give the
  quantitative and class separations on total functions, unconditionally.
* `QMA.Encodings.bounds` translates encoding sizes into communication bounds.
* `QMA.weight_bounds` and `QMA.weight_communication_bounds` give logarithmic
  SBP cost and QMA cost Ω((N/log² N)^(1/4)) using the private weight encoding.

See `docs/plans/SBP_QMA_PLAN.md` and `docs/plans/SBP_WEIGHT_PLAN.md`.
-/
