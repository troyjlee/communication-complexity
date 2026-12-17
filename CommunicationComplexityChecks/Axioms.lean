import CommunicationComplexity

/-!
# Axiom checks

Each headline theorem below depends on exactly `propext`, `Classical.choice` and `Quot.sound`,
the axioms of ordinary classical mathematics in Lean. `#guard_msgs` turns any change, such as a
new axiom or a `sorry` (`sorryAx`), into a build error. The `…Targets` theorems collect the target
statements of the `Interfaces.lean` files.
-/

/-- info: 'CommunicationComplexity.GraphConnectivity.theorem41' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GraphConnectivity.theorem41

/-- info: 'CommunicationComplexity.GraphConnectivity.lemma46' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GraphConnectivity.lemma46

/-- info: 'CommunicationComplexity.GraphConnectivity.bconn_lowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GraphConnectivity.bconn_lowerBound

/-- info: 'CommunicationComplexity.GraphConnectivity.conn_lowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GraphConnectivity.conn_lowerBound

/-- info: 'CommunicationComplexity.GraphConnectivity.conn_upperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GraphConnectivity.conn_upperBound

/-- info: 'CommunicationComplexity.GraphConnectivity.conn_certComplexity_isTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GraphConnectivity.conn_certComplexity_isTheta

/-- info: 'CommunicationComplexity.GraphConnectivity.conn_lowerBound_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GraphConnectivity.conn_lowerBound_threshold

/-- info: 'CommunicationComplexity.GraphConnectivity.bconnRandomizedLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GraphConnectivity.bconnRandomizedLowerBound

/-- info: 'CommunicationComplexity.GraphConnectivity.connRandomizedLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GraphConnectivity.connRandomizedLowerBound

/-- info: 'CommunicationComplexity.GraphConnectivity.conn_publicCoin_lowerBound_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GraphConnectivity.conn_publicCoin_lowerBound_inv

/-- info: 'CommunicationComplexity.Rounds.ipPcLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Rounds.ipPcLowerBound

/-- info: 'CommunicationComplexity.Rounds.connRoundLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Rounds.connRoundLowerBound

/-- info: 'CommunicationComplexity.Rounds.bipartiteRoundLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Rounds.bipartiteRoundLowerBound

/-- info: 'CommunicationComplexity.Rounds.acyclicRoundLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Rounds.acyclicRoundLowerBound

/-- info: 'CommunicationComplexity.Rounds.eulerianRoundLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Rounds.eulerianRoundLowerBound

/-- info: 'CommunicationComplexity.Rounds.hamiltonianRoundLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Rounds.hamiltonianRoundLowerBound

/-- info: 'CommunicationComplexity.Rounds.streamingConnLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Rounds.streamingConnLowerBound

/-- info: 'CommunicationComplexity.Rounds.roundsTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Rounds.roundsTargets

/-- info: 'CommunicationComplexity.Examples.disjointness_detComplexity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Examples.disjointness_detComplexity

/-- info: 'CommunicationComplexity.Examples.disjointness_publicCoin_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Examples.disjointness_publicCoin_linear

/-- info: 'CommunicationComplexity.disjInformationLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.disjInformationLowerBound

/-- info: 'CommunicationComplexity.indexOneWayLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.indexOneWayLowerBound

/-- info: 'CommunicationComplexity.index_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.index_separation

/-- info: 'CommunicationComplexity.exists_hasProtocol_sqrt_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.exists_hasProtocol_sqrt_rank

/-- info: 'CommunicationComplexity.GreaterThan.gt_publicCoin_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GreaterThan.gt_publicCoin_theta

/-- info: 'CommunicationComplexity.GreaterThan.gt_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GreaterThan.gt_separation

/-- info: 'CommunicationComplexity.GreaterThan.gtTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.GreaterThan.gtTargets

/-- info: 'CommunicationComplexity.Partition.gpwTheorem1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Partition.gpwTheorem1

/-- info: 'CommunicationComplexity.Partition.gpwTheorem2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Partition.gpwTheorem2

/-- info: 'CommunicationComplexity.Partition.simulationTheorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Partition.simulationTheorem

/-- info: 'CommunicationComplexity.Partition.partitionTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Partition.partitionTargets

/-- info: 'CommunicationComplexity.NOF.gip_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.gip_bounds

/-- info: 'CommunicationComplexity.NOF.nofDisj_lowerBound_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.nofDisj_lowerBound_explicit

/-- info: 'CommunicationComplexity.NOF.exactNLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.exactNLowerBound

/-- info: 'CommunicationComplexity.NOF.exactNUpperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.exactNUpperBound

/-- info: 'CommunicationComplexity.NOF.nofEquality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.nofEquality

/-- info: 'CommunicationComplexity.NOF.nofTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.nofTargets

/-- info: 'CommunicationComplexity.NOF.nofDisjDetLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.nofDisjDetLowerBound

/-- info: 'CommunicationComplexity.NOF.nofDisjDet_lowerBound_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.nofDisjDet_lowerBound_explicit

/-- info: 'CommunicationComplexity.NOF.disjDetTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.disjDetTargets

/-- info: 'CommunicationComplexity.NOF.nofDisjRandLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.nofDisjRandLowerBound

/-- info: 'CommunicationComplexity.NOF.nofDisjRand_lowerBound_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.nofDisjRand_lowerBound_explicit

/-- info: 'CommunicationComplexity.NOF.nofDisj_explicit_lt_rand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.nofDisj_explicit_lt_rand

/-- info: 'CommunicationComplexity.NOF.disjRandTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.disjRandTargets

/-- info: 'CommunicationComplexity.NOF.disjRandPartOneTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.NOF.disjRandPartOneTargets

/-- info: 'CommunicationComplexity.CubeRootRank.mainBound_of_weightedRectBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mainBound_of_weightedRectBound

/-- info: 'CommunicationComplexity.CubeRootRank.mainBound_of_preparedRectBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mainBound_of_preparedRectBound

/-- info: 'CommunicationComplexity.CubeRootRank.hasWeightedMonoRect_of_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.hasWeightedMonoRect_of_rank

/-- info: 'CommunicationComplexity.CubeRootRank.gramExpansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.gramExpansion

/-- info: 'CommunicationComplexity.CubeRootRank.hasProtocol_depth_of_forall_hasWeightedMonoRect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.hasProtocol_depth_of_forall_hasWeightedMonoRect

/-- info: 'CommunicationComplexity.CubeRootRank.gaussGram_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.gaussGram_posDef

/-- info: 'CommunicationComplexity.CubeRootRank.interp_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.interp_factor

/-- info: 'CommunicationComplexity.CubeRootRank.interp_gram_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.interp_gram_antitone

/-- info: 'CommunicationComplexity.CubeRootRank.interp_le_of_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.interp_le_of_affine

/-- info: 'CommunicationComplexity.CubeRootRank.vecMulVec_le_gaussGram_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.vecMulVec_le_gaussGram_quadratic

/-- info: 'CommunicationComplexity.CubeRootRank.trace_compress_gaussGram_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.trace_compress_gaussGram_le

/-- info: 'CommunicationComplexity.CubeRootRank.sum_sq_sqrt_weighted_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_sq_sqrt_weighted_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_isDetMax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_isDetMax

/-- info: 'CommunicationComplexity.CubeRootRank.IsDetMax.posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsDetMax.posDef

/-- info: 'CommunicationComplexity.CubeRootRank.IsDetMax.dotProduct_inv_mulVec_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsDetMax.dotProduct_inv_mulVec_le

/-- info: 'CommunicationComplexity.CubeRootRank.one_le_det_compress_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.one_le_det_compress_mul

/-- info: 'CommunicationComplexity.CubeRootRank.exists_latticeCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_latticeCoords

/-- info: 'CommunicationComplexity.CubeRootRank.LatticeCoords.exists_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.LatticeCoords.exists_transition

/-- info: 'CommunicationComplexity.CubeRootRank.LatticeCoords.card_eq_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.LatticeCoords.card_eq_finrank

/-- info: 'CommunicationComplexity.CubeRootRank.phi_sub_phi_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.phi_sub_phi_ge

/-- info: 'CommunicationComplexity.CubeRootRank.LatticeCoords.phi_sub_phi_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.LatticeCoords.phi_sub_phi_ge

/-- info: 'CommunicationComplexity.CubeRootRank.LatticeCoords.phi_sub_phi_ge_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.LatticeCoords.phi_sub_phi_ge_trace

/-- info: 'CommunicationComplexity.CubeRootRank.log_det_sub_log_det_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.log_det_sub_log_det_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_isObjMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_isObjMin

/-- info: 'CommunicationComplexity.CubeRootRank.IsObjMin.pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsObjMin.pos

/-- info: 'CommunicationComplexity.CubeRootRank.IsObjMin.log_div_add_lev_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsObjMin.log_div_add_lev_eq

/-- info: 'CommunicationComplexity.CubeRootRank.IsObjMin.log_div_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsObjMin.log_div_le

/-- info: 'CommunicationComplexity.CubeRootRank.IsObjMin.trace_sub_log_det_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsObjMin.trace_sub_log_det_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_spectral_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_spectral_sums

/-- info: 'CommunicationComplexity.CubeRootRank.IsObjMin.trace_inv_mul_moment_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsObjMin.trace_inv_mul_moment_sq_le

/-- info: 'CommunicationComplexity.CubeRootRank.IsObjMin.variance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsObjMin.variance_le

/-- info: 'CommunicationComplexity.CubeRootRank.IsObjMin.trace_mul_sub_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsObjMin.trace_mul_sub_two_le

/-- info: 'CommunicationComplexity.CubeRootRank.det_mul_det_gram_mul_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.det_mul_det_gram_mul_pow_le

/-- info: 'CommunicationComplexity.CubeRootRank.log_det_gram_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.log_det_gram_le

/-- info: 'CommunicationComplexity.CubeRootRank.klSum_condLaw_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.klSum_condLaw_le

/-- info: 'CommunicationComplexity.CubeRootRank.regPot_condLaw_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.regPot_condLaw_sub_le

/-- info: 'CommunicationComplexity.CubeRootRank.corrected_potential_drop_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.corrected_potential_drop_le

/-- info: 'CommunicationComplexity.CubeRootRank.floor_step_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.floor_step_lt

/-- info: 'CommunicationComplexity.CubeRootRank.exists_supportFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_supportFrame

/-- info: 'CommunicationComplexity.CubeRootRank.exists_isSupportMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_isSupportMin

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.isObjMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.isObjMin

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.pos

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.posSemidef_moment_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.posSemidef_moment_sub

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.posSemidef_moment_restrict_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.posSemidef_moment_restrict_sub

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.variance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.variance_le

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.trace_mul_sub_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.trace_mul_sub_two_le

/-- info: 'CommunicationComplexity.CubeRootRank.SupportFrame.vec_dotProduct_vec_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SupportFrame.vec_dotProduct_vec_le

/-- info: 'CommunicationComplexity.CubeRootRank.SupportFrame.dim_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SupportFrame.dim_le_card

/-- info: 'CommunicationComplexity.CubeRootRank.SupportFrame.six_mul_le_pot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SupportFrame.six_mul_le_pot

/-- info: 'CommunicationComplexity.CubeRootRank.SupportFrame.pot_le_of_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SupportFrame.pot_le_of_sign

/-- info: 'CommunicationComplexity.CubeRootRank.SupportFrame.pot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SupportFrame.pot_le

/-- info: 'CommunicationComplexity.CubeRootRank.regPot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.regPot_le

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.klSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.klSum_le

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.log_div_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.log_div_le

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.klSum_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.klSum_le_sq

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.posSemidef_moment_sub_of_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.posSemidef_moment_sub_of_sign

/-- info: 'CommunicationComplexity.CubeRootRank.SupportFrame.evalMat_transpose_mulVec_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SupportFrame.evalMat_transpose_mulVec_vec

/-- info: 'CommunicationComplexity.CubeRootRank.dotProduct_transpose_mulVec_le_of_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.dotProduct_transpose_mulVec_le_of_floor

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.spanEval_dotProduct_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.spanEval_dotProduct_le

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.spanEval_variance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.spanEval_variance_le

/-- info: 'CommunicationComplexity.CubeRootRank.IsSupportMin.spanEval_trace_mul_sub_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsSupportMin.spanEval_trace_mul_sub_two_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_spanning_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_spanning_columns

/-- info: 'CommunicationComplexity.CubeRootRank.exists_isRegularMarginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_isRegularMarginal

/-- info: 'CommunicationComplexity.CubeRootRank.SingularCoords.sum_sigma_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SingularCoords.sum_sigma_sq

/-- info: 'CommunicationComplexity.CubeRootRank.SingularCoords.sum_sigma_mul_u_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SingularCoords.sum_sigma_mul_u_sq

/-- info: 'CommunicationComplexity.CubeRootRank.SingularCoords.mixed_identity_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SingularCoords.mixed_identity_single

/-- info: 'CommunicationComplexity.CubeRootRank.SingularCoords.mixed_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SingularCoords.mixed_identity

/-- info: 'CommunicationComplexity.CubeRootRank.exists_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_polar

/-- info: 'CommunicationComplexity.CubeRootRank.nuclearNorm_eq_trace_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.nuclearNorm_eq_trace_sqrt

/-- info: 'CommunicationComplexity.CubeRootRank.exists_mem_quadForm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_mem_quadForm_le

/-- info: 'CommunicationComplexity.CubeRootRank.AnchorFamily.false_of_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.AnchorFamily.false_of_joint

/-- info: 'CommunicationComplexity.CubeRootRank.exists_family_of_not_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_family_of_not_good

/-- info: 'CommunicationComplexity.CubeRootRank.exists_joint_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_joint_family

/-- info: 'CommunicationComplexity.CubeRootRank.exists_goodAnchors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_goodAnchors

/-- info: 'CommunicationComplexity.CubeRootRank.GoodAnchor.of_fintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.GoodAnchor.of_fintype

/-- info: 'CommunicationComplexity.CubeRootRank.goodAnchor_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.goodAnchor_of_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_singularCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_singularCoords

/-- info: 'CommunicationComplexity.CubeRootRank.SingularCoords.u_eq_spanEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SingularCoords.u_eq_spanEval

/-- info: 'CommunicationComplexity.CubeRootRank.interp_anchor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.interp_anchor_le

/-- info: 'CommunicationComplexity.CubeRootRank.interp_anchor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.interp_anchor_bounds

/-- info: 'CommunicationComplexity.CubeRootRank.smul_interp_mul_eq_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.smul_interp_mul_eq_factor

/-- info: 'CommunicationComplexity.CubeRootRank.interp_mul_gram_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.interp_mul_gram_antitone

/-- info: 'CommunicationComplexity.CubeRootRank.trace_transpose_mul_mul_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.trace_transpose_mul_mul_sq_le

/-- info: 'CommunicationComplexity.CubeRootRank.signMat_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.signMat_transpose

/-- info: 'CommunicationComplexity.CubeRootRank.signMat_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.signMat_mul_self

/-- info: 'CommunicationComplexity.CubeRootRank.trace_sub_mul_sub_le_trace_signMat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.trace_sub_mul_sub_le_trace_signMat_mul

/-- info: 'CommunicationComplexity.CubeRootRank.exists_sign_trace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_sign_trace_le

/-- info: 'CommunicationComplexity.CubeRootRank.frob_sub_half_le_frob_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.frob_sub_half_le_frob_compress

/-- info: 'CommunicationComplexity.CubeRootRank.overlap_ge_of_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.overlap_ge_of_factor

/-- info: 'CommunicationComplexity.CubeRootRank.smul_specProj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.smul_specProj_le

/-- info: 'CommunicationComplexity.CubeRootRank.compress_one_sub_specProj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.compress_one_sub_specProj_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_mul_eq_specProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_mul_eq_specProj

/-- info: 'CommunicationComplexity.CubeRootRank.sum_coupling_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_coupling_right

/-- info: 'CommunicationComplexity.CubeRootRank.sum_coupling_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_coupling_left

/-- info: 'CommunicationComplexity.CubeRootRank.levelProj_overlap_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.levelProj_overlap_ge

/-- info: 'CommunicationComplexity.CubeRootRank.trace_compress_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.trace_compress_le_sum

/-- info: 'CommunicationComplexity.CubeRootRank.trace_specProj_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.trace_specProj_mono

/-- info: 'CommunicationComplexity.CubeRootRank.inv_scaleLam_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.inv_scaleLam_le

/-- info: 'CommunicationComplexity.CubeRootRank.half_lt_scaleRank_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.half_lt_scaleRank_zero

/-- info: 'CommunicationComplexity.CubeRootRank.scaleProj_overlap_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.scaleProj_overlap_ge

/-- info: 'CommunicationComplexity.CubeRootRank.exists_scale_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_scale_overlap

/-- info: 'CommunicationComplexity.CubeRootRank.sum_obsCoupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_obsCoupling

/-- info: 'CommunicationComplexity.CubeRootRank.sum_obsCoupling_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_obsCoupling_left

/-- info: 'CommunicationComplexity.CubeRootRank.condVar_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.condVar_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_mulVec_eq_of_vecMulVec_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_mulVec_eq_of_vecMulVec_le_sq

/-- info: 'CommunicationComplexity.CubeRootRank.sum_sq_commutator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_sq_commutator_le

/-- info: 'CommunicationComplexity.CubeRootRank.sum_obsCoupling_sq_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_obsCoupling_sq_sub_le

/-- info: 'CommunicationComplexity.CubeRootRank.condVar_obsCoupling_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.condVar_obsCoupling_le

/-- info: 'CommunicationComplexity.CubeRootRank.obsCoupling_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.obsCoupling_smul

/-- info: 'CommunicationComplexity.CubeRootRank.sum_binCoupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_binCoupling

/-- info: 'CommunicationComplexity.CubeRootRank.sum_binCoupling_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_binCoupling_left

/-- info: 'CommunicationComplexity.CubeRootRank.condVar_binCoupling_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.condVar_binCoupling_le

/-- info: 'CommunicationComplexity.CubeRootRank.excMass_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.excMass_le_exp

/-- info: 'CommunicationComplexity.CubeRootRank.mutualInfo_obsCoupling_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mutualInfo_obsCoupling_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_proj_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_proj_low

/-- info: 'CommunicationComplexity.CubeRootRank.mutualInfo_obsCoupling_le_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mutualInfo_obsCoupling_le_of_bound

/-- info: 'CommunicationComplexity.CubeRootRank.mutualInfo_binCoupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mutualInfo_binCoupling

/-- info: 'CommunicationComplexity.CubeRootRank.mutualInfo_binCoupling_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mutualInfo_binCoupling_le

/-- info: 'CommunicationComplexity.CubeRootRank.dyadicBin_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.dyadicBin_spec

/-- info: 'CommunicationComplexity.CubeRootRank.mutualInfo_dyadic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mutualInfo_dyadic_le

/-- info: 'CommunicationComplexity.CubeRootRank.mutualInfo_fiberCompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mutualInfo_fiberCompose

/-- info: 'CommunicationComplexity.CubeRootRank.condVar_fiberCompose_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.condVar_fiberCompose_le

/-- info: 'CommunicationComplexity.CubeRootRank.condVar_refineObs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.condVar_refineObs_le

/-- info: 'CommunicationComplexity.CubeRootRank.condVar_refineObs_next_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.condVar_refineObs_next_le

/-- info: 'CommunicationComplexity.CubeRootRank.mutualInfo_refineObs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mutualInfo_refineObs_le

/-- info: 'CommunicationComplexity.CubeRootRank.mutualInfo_recObs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mutualInfo_recObs_le

/-- info: 'CommunicationComplexity.CubeRootRank.condVar_recObs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.condVar_recObs_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_proj_leastSquares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_proj_leastSquares

/-- info: 'CommunicationComplexity.CubeRootRank.dotProduct_inv_mulVec_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.dotProduct_inv_mulVec_anti

/-- info: 'CommunicationComplexity.CubeRootRank.IsAnchorRec.nonneg_and_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsAnchorRec.nonneg_and_le

/-- info: 'CommunicationComplexity.CubeRootRank.IsAnchorRec.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsAnchorRec.unique

/-- info: 'CommunicationComplexity.CubeRootRank.IsAnchorRec.exists_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsAnchorRec.exists_step

/-- info: 'CommunicationComplexity.CubeRootRank.IsAnchorRec.recObs_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsAnchorRec.recObs_bounds

/-- info: 'CommunicationComplexity.CubeRootRank.recursivePrediction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.recursivePrediction

/-- info: 'CommunicationComplexity.CubeRootRank.recursivePrediction_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.recursivePrediction_sqrt

/-- info: 'CommunicationComplexity.CubeRootRank.inv_diagonal_eq_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.inv_diagonal_eq_of_ne_zero

/-- info: 'CommunicationComplexity.CubeRootRank.residCost_eq_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.residCost_eq_of_ne_zero

/-- info: 'CommunicationComplexity.CubeRootRank.residCost_eq_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.residCost_eq_of_pos

/-- info: 'CommunicationComplexity.CubeRootRank.exists_anchorStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_anchorStep

/-- info: 'CommunicationComplexity.CubeRootRank.exists_isAnchorRec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_isAnchorRec

/-- info: 'CommunicationComplexity.CubeRootRank.obsKernel_eq_couplingKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.obsKernel_eq_couplingKernel

/-- info: 'CommunicationComplexity.CubeRootRank.obsCoupling_eq_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.obsCoupling_eq_coupling

/-- info: 'CommunicationComplexity.CubeRootRank.transportPot_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transportPot_eq_sum

/-- info: 'CommunicationComplexity.CubeRootRank.log_two_mul_le_transportPot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.log_two_mul_le_transportPot

/-- info: 'CommunicationComplexity.CubeRootRank.transportPot_le_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transportPot_le_scale

/-- info: 'CommunicationComplexity.CubeRootRank.transportPot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transportPot_le

/-- info: 'CommunicationComplexity.CubeRootRank.pot_levelGram_anchor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.pot_levelGram_anchor_le

/-- info: 'CommunicationComplexity.CubeRootRank.pot_levelGram_anchor_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.pot_levelGram_anchor_le_four

/-- info: 'CommunicationComplexity.CubeRootRank.transportPot_anchor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transportPot_anchor_bounds

/-- info: 'CommunicationComplexity.CubeRootRank.pot_inv_le_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.pot_inv_le_inv

/-- info: 'CommunicationComplexity.CubeRootRank.pot_log_det_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.pot_log_det_drop

/-- info: 'CommunicationComplexity.CubeRootRank.transportLogDet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transportLogDet_eq

/-- info: 'CommunicationComplexity.CubeRootRank.transportPot_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transportPot_congr

/-- info: 'CommunicationComplexity.CubeRootRank.pot_mul_inv_mul_transpose_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.pot_mul_inv_mul_transpose_eq

/-- info: 'CommunicationComplexity.CubeRootRank.transportLogDet_le_of_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transportLogDet_le_of_mul_transpose

/-- info: 'CommunicationComplexity.CubeRootRank.transportPot_step_of_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transportPot_step_of_factor

/-- info: 'CommunicationComplexity.CubeRootRank.transportPot_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transportPot_step

/-- info: 'CommunicationComplexity.CubeRootRank.exists_transportStep_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_transportStep_factor

/-- info: 'CommunicationComplexity.CubeRootRank.exists_transportPot_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_transportPot_step

/-- info: 'CommunicationComplexity.CubeRootRank.truncExcMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.truncExcMass_le

/-- info: 'CommunicationComplexity.CubeRootRank.sum_sub_truncMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_sub_truncMass_le

/-- info: 'CommunicationComplexity.CubeRootRank.truncCond_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.truncCond_le

/-- info: 'CommunicationComplexity.CubeRootRank.isLaw_truncCond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.isLaw_truncCond

/-- info: 'CommunicationComplexity.CubeRootRank.transport_expect_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_expect_eq

/-- info: 'CommunicationComplexity.CubeRootRank.exists_anchor_bounded_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_anchor_bounded_ratio

/-- info: 'CommunicationComplexity.CubeRootRank.trunc_proj_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.trunc_proj_exists

/-- info: 'CommunicationComplexity.CubeRootRank.exists_anchor_bounded_ratio_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_anchor_bounded_ratio_coupling

/-- info: 'CommunicationComplexity.CubeRootRank.transport_potential_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_potential_le_pow

/-- info: 'CommunicationComplexity.CubeRootRank.transport_iterations_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_iterations_le

/-- info: 'CommunicationComplexity.CubeRootRank.transport_law_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_law_le_pow

/-- info: 'CommunicationComplexity.CubeRootRank.transport_logRatio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_logRatio_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_transport_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_transport_stop

/-- info: 'CommunicationComplexity.CubeRootRank.transport_coupling_scale_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_coupling_scale_le

/-- info: 'CommunicationComplexity.CubeRootRank.transport_scaleL_le_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_scaleL_le_log

/-- info: 'CommunicationComplexity.CubeRootRank.trunc_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.trunc_tail_le

/-- info: 'CommunicationComplexity.CubeRootRank.trunc_log_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.trunc_log_ratio_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_anchor_bounded_ratio_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_anchor_bounded_ratio_paper

/-- info: 'CommunicationComplexity.CubeRootRank.exists_transport_stop_logRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_transport_stop_logRatio

/-- info: 'CommunicationComplexity.CubeRootRank.mutualInfo_jointObs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mutualInfo_jointObs_le

/-- info: 'CommunicationComplexity.CubeRootRank.condVar_jointObs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.condVar_jointObs_le

/-- info: 'CommunicationComplexity.CubeRootRank.trace_termD_mul_posteriorCov_jointObs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.trace_termD_mul_posteriorCov_jointObs_le

/-- info: 'CommunicationComplexity.CubeRootRank.dotProduct_posteriorCov_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.dotProduct_posteriorCov_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_posterior_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_posterior_good

/-- info: 'CommunicationComplexity.CubeRootRank.Terminal.mul_neg_log_sub_log_two_le_klSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.Terminal.mul_neg_log_sub_log_two_le_klSum

/-- info: 'CommunicationComplexity.CubeRootRank.Terminal.neg_log_le_of_three_quarters_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.Terminal.neg_log_le_of_three_quarters_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_rect_of_termSignErr_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_rect_of_termSignErr_le

/-- info: 'CommunicationComplexity.CubeRootRank.dotProduct_le_of_scaleProj_zero_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.dotProduct_le_of_scaleProj_zero_eq_zero

/-- info: 'CommunicationComplexity.CubeRootRank.Terminal.specProj_eq_zero_of_dotProduct_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.Terminal.specProj_eq_zero_of_dotProduct_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_terminal_rectangle_of_channels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_terminal_rectangle_of_channels

/-- info: 'CommunicationComplexity.CubeRootRank.exists_terminal_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_terminal_rectangle

/-- info: 'CommunicationComplexity.CubeRootRank.exists_terminal_rectangle_of_scaleProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_terminal_rectangle_of_scaleProj

/-- info: 'CommunicationComplexity.CubeRootRank.dotProduct_posteriorCov_jointObs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.dotProduct_posteriorCov_jointObs_le

/-- info: 'CommunicationComplexity.CubeRootRank.transport_posDef_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_posDef_of_one_le

/-- info: 'CommunicationComplexity.CubeRootRank.transport_factor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_factor_iff

/-- info: 'CommunicationComplexity.CubeRootRank.le_transportRad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.le_transportRad

/-- info: 'CommunicationComplexity.CubeRootRank.exists_eq_transportRad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_eq_transportRad

/-- info: 'CommunicationComplexity.CubeRootRank.transportRad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transportRad_eq

/-- info: 'CommunicationComplexity.CubeRootRank.half_lt_scaleRank_of_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.half_lt_scaleRank_of_running

/-- info: 'CommunicationComplexity.CubeRootRank.abs_transportRowPot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.abs_transportRowPot_le

/-- info: 'CommunicationComplexity.CubeRootRank.transport_running_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_running_bounds

/-- info: 'CommunicationComplexity.CubeRootRank.transport_deletion_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_deletion_budget

/-- info: 'CommunicationComplexity.CubeRootRank.exists_transport_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_transport_update

/-- info: 'CommunicationComplexity.CubeRootRank.transport_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_count_le

/-- info: 'CommunicationComplexity.CubeRootRank.transport_original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_original_mass

/-- info: 'CommunicationComplexity.CubeRootRank.exists_transport_terminal_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_transport_terminal_state

/-- info: 'CommunicationComplexity.CubeRootRank.exists_transport_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_transport_rectangle

/-- info: 'CommunicationComplexity.CubeRootRank.transport_size_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.transport_size_of_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_transport_rectangle_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_transport_rectangle_of_le

/-- info: 'CommunicationComplexity.CubeRootRank.diffVec_eq_anchorVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.diffVec_eq_anchorVec

/-- info: 'CommunicationComplexity.CubeRootRank.GoodAnchor.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.GoodAnchor.comp

/-- info: 'CommunicationComplexity.CubeRootRank.anchorRec_trace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.anchorRec_trace_le

/-- info: 'CommunicationComplexity.CubeRootRank.mutualInfo_signObs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mutualInfo_signObs_le

/-- info: 'CommunicationComplexity.CubeRootRank.posteriorCov_signObs_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.posteriorCov_signObs_mulVec

/-- info: 'CommunicationComplexity.CubeRootRank.dotProduct_posteriorCov_signObs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.dotProduct_posteriorCov_signObs_le

/-- info: 'CommunicationComplexity.CubeRootRank.trace_interp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.trace_interp_le

/-- info: 'CommunicationComplexity.CubeRootRank.card_le_two_pow_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.card_le_two_pow_rank

/-- info: 'CommunicationComplexity.CubeRootRank.card_le_two_pow_rank_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.card_le_two_pow_rank_swap

/-- info: 'CommunicationComplexity.CubeRootRank.SingularCoords.le_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SingularCoords.le_rank

/-- info: 'CommunicationComplexity.CubeRootRank.exists_preparedCoords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_preparedCoords

/-- info: 'CommunicationComplexity.CubeRootRank.anchorW_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.anchorW_mul_self

/-- info: 'CommunicationComplexity.CubeRootRank.one_le_anchorW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.one_le_anchorW

/-- info: 'CommunicationComplexity.CubeRootRank.sum_div_sq_le_anchorW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_div_sq_le_anchorW

/-- info: 'CommunicationComplexity.CubeRootRank.sum_filter_anchorW_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_filter_anchorW_le

/-- info: 'CommunicationComplexity.CubeRootRank.isLaw_classLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.isLaw_classLaw

/-- info: 'CommunicationComplexity.CubeRootRank.sum_filter_exists_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.sum_filter_exists_eq

/-- info: 'CommunicationComplexity.CubeRootRank.cube_trace_param_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.cube_trace_param_le

/-- info: 'CommunicationComplexity.CubeRootRank.cubeScale_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.cubeScale_le

/-- info: 'CommunicationComplexity.CubeRootRank.cube_final_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.cube_final_le

/-- info: 'CommunicationComplexity.CubeRootRank.exists_rect_of_rowAnchors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_rect_of_rowAnchors

/-- info: 'CommunicationComplexity.CubeRootRank.preparedRectBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.preparedRectBound

/-- info: 'CommunicationComplexity.CubeRootRank.mainBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mainBound

/-- info: 'CommunicationComplexity.CubeRootRank.SingularCoords.rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SingularCoords.rank_le

/-- info: 'CommunicationComplexity.CubeRootRank.SingularCoords.eq_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.SingularCoords.eq_rank

/-- info: 'CommunicationComplexity.CubeRootRank.exists_singularCoords_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_singularCoords_rank

/-- info: 'CommunicationComplexity.CubeRootRank.klSum_prod_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.klSum_prod_chain

/-- info: 'CommunicationComplexity.CubeRootRank.klSum_prod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.klSum_prod_eq

/-- info: 'CommunicationComplexity.CubeRootRank.mutualInfo_eq_entropy_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mutualInfo_eq_entropy_sub

/-- info: 'CommunicationComplexity.CubeRootRank.mutualInfo_law_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.mutualInfo_law_eq

/-- info: 'CommunicationComplexity.CubeRootRank.exists_isGaussFeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.exists_isGaussFeat

/-- info: 'CommunicationComplexity.CubeRootRank.IsGaussFeat.inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsGaussFeat.inner_eq

/-- info: 'CommunicationComplexity.CubeRootRank.inner_featMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.inner_featMap

/-- info: 'CommunicationComplexity.CubeRootRank.featMap_col' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.featMap_col

/-- info: 'CommunicationComplexity.CubeRootRank.isMinNormInterp_interpH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.isMinNormInterp_interpH

/-- info: 'CommunicationComplexity.CubeRootRank.IsMinNormInterp.eq_interpH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsMinNormInterp.eq_interpH

/-- info: 'CommunicationComplexity.CubeRootRank.inner_interpH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.inner_interpH

/-- info: 'CommunicationComplexity.CubeRootRank.IsMinNormInterp.inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.IsMinNormInterp.inner_eq

/-- info: 'CommunicationComplexity.CubeRootRank.interpH_anchor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.interpH_anchor_bounds

/-- info: 'CommunicationComplexity.CubeRootRank.norm_sq_interpH_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.norm_sq_interpH_antitone

/-- info: 'CommunicationComplexity.SubpolyRank.mainBound_of_local_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.mainBound_of_local_common

/-- info: 'CommunicationComplexity.SubpolyRank.mainBound_of_forall_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.mainBound_of_forall_rect

/-- info: 'CommunicationComplexity.SubpolyRank.exists_forall_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.exists_forall_rect

/-- info: 'CommunicationComplexity.SubpolyRank.hasProtocol_logDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.hasProtocol_logDepth

/-- info: 'CommunicationComplexity.SubpolyRank.kParam_le_subRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.kParam_le_subRate

/-- info: 'CommunicationComplexity.SubpolyRank.subRate_le_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.subRate_le_rpow

/-- info: 'CommunicationComplexity.SubpolyRank.subRate_le_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.subRate_le_rate

/-- info: 'CommunicationComplexity.SubpolyRank.mainBound_boolRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.mainBound_boolRank
/-- info: 'CommunicationComplexity.SubpolyRank.brouwerBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.brouwerBall

/-- info: 'CommunicationComplexity.Brouwer.exists_fixedPoint_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Brouwer.exists_fixedPoint_closedBall

/-- info: 'CommunicationComplexity.Brouwer.exists_fixedPoint_closedBall_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Brouwer.exists_fixedPoint_closedBall_one

/-- info: 'CommunicationComplexity.Brouwer.exists_fixedPoint_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Brouwer.exists_fixedPoint_of_parts

/-- info: 'CommunicationComplexity.Brouwer.smoothApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Brouwer.smoothApprox

/-- info: 'CommunicationComplexity.Brouwer.c1RetractionOfFixedPointFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Brouwer.c1RetractionOfFixedPointFree

/-- info: 'CommunicationComplexity.Brouwer.noC1Retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Brouwer.noC1Retraction

/-- info: 'CommunicationComplexity.Brouwer.exists_contDiff_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Brouwer.exists_contDiff_near

/-- info: 'CommunicationComplexity.Brouwer.integral_eq_of_eq_on_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Brouwer.integral_eq_of_eq_on_Ioc

/-- info: 'CommunicationComplexity.Brouwer.image_closedBall_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Brouwer.image_closedBall_add_smul

/-- info: 'CommunicationComplexity.Brouwer.exists_fixedPoint_closedBall_of_normedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Brouwer.exists_fixedPoint_closedBall_of_normedSpace
/-- info: 'CommunicationComplexity.SubpolyRank.Samples.entropyRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.entropyRestriction

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.exists_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.exists_regular

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.regular_of_isMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.regular_of_isMin

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.klein_package' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.klein_package

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.klein_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.klein_coords

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.mgfOfRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.mgfOfRegular

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.mgfBound_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.mgfBound_of_regular

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.tail_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.tail_of_regular

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.twoSamples_of_pins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.twoSamples_of_pins

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.twoSamples_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.twoSamples_of_core

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.twoSamples_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.twoSamples_of_parts
/-- info: 'CommunicationComplexity.SubpolyRank.Heat.scalar_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.scalar_energy

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.energy_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.energy_lemma

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.heatEstimate_iff_conds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.heatEstimate_iff_conds

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.not_energySystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.not_energySystem

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.heatEstimate_of_fockEnergySystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.heatEstimate_of_fockEnergySystem

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.fockEnergySystem_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.fockEnergySystem_of_steps

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.heatEstimate_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.heatEstimate_of_steps

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.fock_mul_dop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.fock_mul_dop

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.fock_mul_mul_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.fock_mul_mul_expand

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.sum_fockSq_dw_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.sum_fockSq_dw_mul_le

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.lemma32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.lemma32

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.tailBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.tailBound

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Concentration.eigen_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Concentration.eigen_tail

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Concentration.variance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Concentration.variance_le

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Concentration.commutator_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Concentration.commutator_bound

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Concentration.norm_expSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Concentration.norm_expSum_le

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Concentration.tail_of_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Concentration.tail_of_variance

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Concentration.sub_sq_le_sum_slotProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Concentration.sub_sq_le_sum_slotProj

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Concentration.quad_proj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Concentration.quad_proj_le

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.symmBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.symmBound

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Matching.sum_perm_perm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Matching.sum_perm_perm_le

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Matching.inner_qvec_eq_colorings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Matching.inner_qvec_eq_colorings

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.lowRankProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.lowRankProjection

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.LowRank.core_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.LowRank.core_of_window

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.LowRank.core_of_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.LowRank.core_of_spread

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.comparison

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Compare.core_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Compare.core_false

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Compare.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Compare.upper_bound

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Compare.lower_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Compare.lower_label

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Compare.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Compare.select

/-- info: 'CommunicationComplexity.SubpolyRank.Samples.Compare.eventually_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Samples.Compare.eventually_good

/-- info: 'CommunicationComplexity.SubpolyRank.twoSamples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.twoSamples
/-- info: 'CommunicationComplexity.SubpolyRank.Heat.squareStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.squareStep

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.Square.fock_ev_heatOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.Square.fock_ev_heatOp

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.Square.hasDerivAt_xH_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.Square.hasDerivAt_xH_eq

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.ErrorEst.symmC_heatZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.ErrorEst.symmC_heatZ

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.ErrorEst.split_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.ErrorEst.split_bound

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.ErrorEst.norm_cH_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.ErrorEst.norm_cH_le

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.errorStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.errorStep

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.sharedSmallStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.sharedSmallStep

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.sharedStep_of_evHeatOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.sharedStep_of_evHeatOp

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.Shared.sig_bAdj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.Shared.sig_bAdj

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.Shared.sum_fockSq_kE_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.Shared.sum_fockSq_kE_le

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.Shared.sDot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.Shared.sDot_eq

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.Shared.norm_nK_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.Shared.norm_nK_le

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.Shared.adjoint_bH_embG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.Shared.adjoint_bH_embG

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.Shared.hasDerivAt_sH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.Shared.hasDerivAt_sH




/-- info: 'CommunicationComplexity.SubpolyRank.Heat.Shared.evHeatOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.Shared.evHeatOp

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.sharedStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.sharedStep

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.initialXStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.initialXStep

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.initialPStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.initialPStep

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.persistentStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.persistentStep

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.Initial.coverIdentity_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.Initial.coverIdentity_proof

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.heatEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.heatEstimate

/-- info: 'CommunicationComplexity.SubpolyRank.Local.localInterpBound_of_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.localInterpBound_of_leaves

/-- info: 'CommunicationComplexity.SubpolyRank.Local.localInterpBound_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.localInterpBound_of_parts

/-- info: 'CommunicationComplexity.SubpolyRank.Local.matrixRect_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.matrixRect_of_parts

/-- info: 'CommunicationComplexity.SubpolyRank.Local.localInterpBound_of_matrixRect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.localInterpBound_of_matrixRect

/-- info: 'CommunicationComplexity.SubpolyRank.Local.couplingMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.couplingMass

/-- info: 'CommunicationComplexity.SubpolyRank.Local.signBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.signBasis

/-- info: 'CommunicationComplexity.SubpolyRank.Local.fitBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.fitBridge

/-- info: 'CommunicationComplexity.SubpolyRank.Local.tensorRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.tensorRep

/-- info: 'CommunicationComplexity.SubpolyRank.Local.commutatorBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.commutatorBound

/-- info: 'CommunicationComplexity.SubpolyRank.Local.clusterStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.clusterStep

/-- info: 'CommunicationComplexity.SubpolyRank.Local.levelStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.levelStep

/-- info: 'CommunicationComplexity.SubpolyRank.Local.dropStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.dropStep

/-- info: 'CommunicationComplexity.SubpolyRank.Local.traceIneq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.traceIneq

/-- info: 'CommunicationComplexity.SubpolyRank.Local.selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Local.selection

/-- info: 'CommunicationComplexity.SubpolyRank.localInterpBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.localInterpBound
/-- info: 'CommunicationComplexity.SubpolyRank.Construct.twoSamples_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.twoSamples_lift

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.cycleOutcome_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.cycleOutcome_of_parts

/-- info: 'CommunicationComplexity.SubpolyRank.commonRowRepr_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.commonRowRepr_of_parts

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.paramBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.paramBounds

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.maxDetBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.maxDetBasis

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.gridToAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.gridToAll

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.excMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.excMass

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.fitBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.fitBridge

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.dampedAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.dampedAlgebra

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Tensor.norm_tensT_wPoly_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Tensor.norm_tensT_wPoly_le

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Tensor.finrank_span_minFit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Tensor.finrank_span_minFit_le

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.tensorBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.tensorBounds

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.structuralMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.structuralMaps

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Structural.norm_anaM_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Structural.norm_anaM_le_one

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Structural.norm_d2G_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Structural.norm_d2G_le_one

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Structural.anaM_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Structural.anaM_split

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Structural.phiMap_module' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Structural.phiMap_module

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.secondHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.secondHyp

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.stageProcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.stageProcess

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.thirdHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.thirdHyp

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.cycleValues_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.cycleValues_of_parts

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.psdSqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.psdSqrt

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.testAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.testAlgebra

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.covFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.covFactor

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.heatGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.heatGram

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.fixedPointCont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.fixedPointCont

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.finiteRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.finiteRel

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.appendRegime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.appendRegime

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.anaNorm_of_structuralMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.anaNorm_of_structuralMaps

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.cycleValues_of_remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.cycleValues_of_remaining

/-- info: 'CommunicationComplexity.SubpolyRank.commonRowRepr_of_remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.commonRowRepr_of_remaining

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.appendNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.appendNames

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.Names.names_of_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.Names.names_of_counts

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.Names.names_regime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.Names.names_regime

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.Names.card_fiber_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.Names.card_fiber_le

/-- info: 'CommunicationComplexity.SubpolyRank.commonRowRepr_of_finiteTranslate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.commonRowRepr_of_finiteTranslate

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.finiteTranslate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.finiteTranslate

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.Translate.translate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.Translate.translate_bound

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Append.Translate.core_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Append.Translate.core_bound

/-- info: 'CommunicationComplexity.SubpolyRank.commonRowRepr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.commonRowRepr

/-- info: 'CommunicationComplexity.SubpolyRank.mainBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.mainBound

/-- info: 'CommunicationComplexity.SubpolyRank.mainBound_boolMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.mainBound_boolMatrix

/-- info: 'CommunicationComplexity.SubpolyRank.detComplexity_le_mul_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.detComplexity_le_mul_rpow

/-- info: 'CommunicationComplexity.SubpolyRank.hasExpFit_iff_feature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.hasExpFit_iff_feature
