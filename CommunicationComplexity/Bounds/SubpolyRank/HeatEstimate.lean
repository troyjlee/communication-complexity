import CommunicationComplexity.Bounds.SubpolyRank.Heat.Pins
import CommunicationComplexity.Bounds.SubpolyRank.Heat.Square
import CommunicationComplexity.Bounds.SubpolyRank.Heat.Error
import CommunicationComplexity.Bounds.SubpolyRank.Heat.SharedSmall
import CommunicationComplexity.Bounds.SubpolyRank.Heat.Shared
import CommunicationComplexity.Bounds.SubpolyRank.Heat.Initial

/-!
# Proposition 3.1 of Luo: the heat estimate

`Heat.heatEstimate : Heat.HeatEstimate` proves Proposition 3.1 as pinned in `Interfaces.lean`, with
`E₀ = 1`, by `Heat.heatEstimate_of_steps` from the seven steps of §3.3:

* `Heat.squareStep` ((3.6), the derivative of `X = f²`);
* `Heat.errorStep` ((3.7), the error term `C = 𝓑X − 2W`);
* `Heat.sharedSmallStep` and `Heat.sharedStep` ((3.8), the shared part `S`, which uses the module
  property (3.2));
* `Heat.initialXStep`, `Heat.initialPStep` and `Heat.persistentStep` ((3.9), the initial values
  and the lower bound on `‖X‖`).

Lemma 3.2 (`Heat.lemma32`) and the energy lemma (`Heat.energy_lemma`) enter through these steps
and through `heatEstimate_of_steps`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat

/-- **Proposition 3.1** (the heat estimate), as pinned in `HeatEstimate`. -/
theorem heatEstimate : HeatEstimate :=
  heatEstimate_of_steps squareStep errorStep sharedSmallStep sharedStep initialXStep
    initialPStep persistentStep

end CommunicationComplexity.SubpolyRank.Heat
