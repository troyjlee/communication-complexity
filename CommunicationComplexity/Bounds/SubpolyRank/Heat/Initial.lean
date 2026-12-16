import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialX
import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialP
import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialCovers
import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialPersistent

/-!
# The bounds (3.9): two initial norms and a persistent lower bound

Luo, §3.3, "Two initial norms and a persistent lower bound", lines 416–444 of the source.
The three pinned steps of `Heat/Pins.lean`:

* `initialXStep`: under (i), `‖X(0)‖ ≤ L^{3/25}` (`Heat/InitialX.lean`).
* `initialPStep`: under (i), (iii) and symmetric `T_s`, `P(0) = P₁ + 𝓑^* M` with
  `‖P₁‖ + ‖M‖ ≤ L^{-7/10}` (`Heat/InitialP.lean`, from the cover identity of lines 422–426,
  `Heat/InitialCovers.lean`).
* `persistentStep`: under (i) and (ii), `‖X(t)‖ ≥ ζ/4` for `t ∈ [0, 1]`
  (`Heat/InitialPersistent.lean`).
-/

namespace CommunicationComplexity.SubpolyRank.Heat

/-- **(3.9), first bound** (lines 427–428): under (i), `‖X(0)‖ ≤ L^{3/25}`. -/
theorem initialXStep : InitialXStep := Initial.initialXStep_proof

/-- **(3.9), second bound** (lines 422–437): under (i), (iii) and symmetric `T_s`,
`P(0) = P₁ + 𝓑^* M` with `‖P₁‖ + ‖M‖ ≤ L^{-7/10}`. -/
theorem initialPStep : InitialPStep :=
  Initial.initialPStep_of_coverIdentity Initial.coverIdentity_proof

/-- **(3.9), third bound** (lines 439–444): under (i) and (ii), `‖X(t)‖ ≥ ζ/4` on `[0, 1]`. -/
theorem persistentStep : PersistentStep := Initial.persistentStep_proof

end CommunicationComplexity.SubpolyRank.Heat
