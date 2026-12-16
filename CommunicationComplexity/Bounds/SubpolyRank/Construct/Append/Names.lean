import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Pins
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Names.Build
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Names.Regime

/-!
# The names of the appended coordinates (`AppendNames`)

Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), §4.4, lines
681–686 (the coordinates appended at round `e + 1`, their common names and their grades, between
one and `b_a + D g₀ ≤ G`), and §4.7, lines 846–856 (the count of the coordinates: the exponent `C`
grows by an absolute constant per round). This file proves the pinned part `AppendNames`
(`Append/Pins.lean`).

* `Names/Count.lean`: the entries of one round with moments in a set with at most `r^{c g}`
  variables of grade `g` number at most `r^{(c+1) g} (D + 1)² (gridN + 1) 9^{D+1} r` in grade `g`
  (`Names.card_fiber_le`, by a weight `∑ r^{-(c+1) grade}`), and their grades lie in `[1, G]`;
* `Names/Build.lean`: the recursion on the rounds (`Names.locSeq`, `Names.nmSeq`) and its
  invariant: at most `r^{(C + 6e) g}` variables of grade `g` in `loc e` (`Names.invariant`), so the
  room, with `r^{(C + 6 e_max) g} = r^{(C + cK E) g}` names of each grade, never runs out
  (`Names.names_of_counts`);
* `Names/Regime.lean`: in the regime, `r ≥ 2` and `(D + 1)² (gridN + 1) 9^{D+1} ≤ r³`
  (`Names.names_regime`, from `ParamBounds`' threshold).

The hypotheses `1 ≤ jp`, `jp + 1 ≤ m`, `base ⊆ old` and `Disjoint room old` of `AppendNames` are
not used: the names avoid `loc e ⊇ base` by construction, and the count needs only `r ≥ 2`,
`(D + 1)² (gridN + 1) 9^{D+1} ≤ r³`, grades at least one, and the base and room counts.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append

open Heat

/-- **`AppendNames` holds** (§4.4, lines 681–686; §4.7, lines 846–856): in the regime, the local
sets `Names.locSeq` and the names `Names.nmSeq` satisfy `LocRel` and `NameRel`. -/
theorem appendNames : AppendNames := by
  refine Names.names_regime.mono fun cs r ⟨hr, hK⟩ => ?_
  intro jp _ _ τ _ _ gr base old room C hgr _ _ hbase hroom
  obtain ⟨hloc, hname⟩ := Names.names_of_counts (G := pG cs r (jp + 1)) hgr C hr hK hbase hroom
  exact ⟨_, hloc, _, hname⟩

end CommunicationComplexity.SubpolyRank.Construct.Append
