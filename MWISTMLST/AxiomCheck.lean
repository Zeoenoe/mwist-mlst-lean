module

public import MWISTMLST.Upgrade.FromInput
public import MWISTMLST.Upgrade.MassBits
public import MWISTMLST.Upgrade.CompletionDet
public import MWISTMLST.Upgrade.CoreCount
public import MWISTMLST.Upgrade.AuxiliaryGroups
public import MWISTMLST.Upgrade.TightChain
public import MWISTMLST.Upgrade.ForceForest
public import MWISTMLST.Upgrade.OrderRepair
public import MWISTMLST.Upgrade.ExpandTree
public import MWISTMLST.Upgrade.PieceOpt
public import MWISTMLST.Upgrade.TwoClaims
public import MWISTMLST.Upgrade.ColumnOrder
public import MWISTMLST.Upgrade.OrdinaryScores
public import MWISTMLST.Upgrade.HarmonicTree
public import MWISTMLST.Upgrade.ExactLeaves
public import MWISTMLST.Upgrade.ReducedProof
public import MWISTMLST.Upgrade.PriceComparison
public import MWISTMLST.MLST.Compression
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! # Kernel dependency checks for the MWIST rounding and MLST candidate estimates

The build fails if a listed declaration depends on an unapproved axiom.
-/

@[expose] public section
open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for theoremName in #[``MWISTMLST.Upgrade.Internal.scalarBound,
      ``MWISTMLST.Upgrade.Internal.exists_stationary_point,
      ``MWISTMLST.Upgrade.Internal.exists_extreme_stationary,
      ``MWISTMLST.Upgrade.Internal.positiveSupport_spec,
      ``MWISTMLST.Upgrade.Internal.eligibleWeight_eq,
      ``MWISTMLST.Upgrade.Internal.normalizedOptLower,
      ``MWISTMLST.Upgrade.Internal.twoTreeCover_of_forests,
      ``MWISTMLST.Upgrade.Internal.tight_union_inter,
      ``MWISTMLST.Upgrade.Internal.tight_block,
      ``MWISTMLST.Upgrade.Internal.restricted_tight_block_count,
      ``MWISTMLST.Upgrade.Internal.bernoulliFactors,
      ``MWISTMLST.Upgrade.Internal.degreeLaw_of_splits,
      ``MWISTMLST.Upgrade.Internal.weighted_matrix_tree,
      ``MWISTMLST.Upgrade.Internal.completionDet_eq,
      ``MWISTMLST.Upgrade.Internal.conditionalExpectation_det_queries,
      ``MWISTMLST.Upgrade.Internal.marked_gram_det_ne_zero,
      ``MWISTMLST.Upgrade.Internal.excessPGF_splits,
      ``MWISTMLST.Upgrade.Internal.weightedTreeDegreeLaw,
      ``MWISTMLST.Upgrade.Internal.matchingPasses_parameter_bits,
      ``MWISTMLST.Upgrade.Internal.matchingBranch_bits,
      ``MWISTMLST.Upgrade.Internal.manuscript_matching_fuel,
      ``MWISTMLST.Upgrade.Leaf.forceDisjointStars,
      ``MWISTMLST.Upgrade.Leaf.forceFourArms_on_optimum,
      ``MWISTMLST.Upgrade.Leaf.PieceOrder.ofCover,
      ``MWISTMLST.Upgrade.Leaf.GroupTree.routedPartition,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.comparisonCover,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.attained_opt_comparison,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.first_probability,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.two_stage,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.assigned_mean,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.mark_mean,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.within_lower,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.column_large,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.column_two,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.high_mass_score,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.medium_harmonic,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.attainable_repair,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.net_harmonic,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.optimal_lp_and_tree,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.joint_sum,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.double_probability,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.double_witness,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.three_split,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.Race.three,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.Quad.monotone,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.four_exact,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.Quad.triple_eval,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.four_targets,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.singleWin_le,
      ``MWISTMLST.Upgrade.Leaf.PieceRace.extend_four,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.pay_three,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.pay_four,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.base_all,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.expected_score,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.repaired_score,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.graph_lp_gain,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.cycle_local,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.priced_run,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.mixed_moments,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.cubic_mass,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.priced_comparison,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.priced_dominates,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.PriceInstance.bound,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.core_comparison,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.mixed_comparison,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.portfolio_exists,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.Portfolio.bounds,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.CycleData.gains,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.Completion.bound,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.ReducedInputs.gain,
      ``MWISTMLST.Upgrade.Leaf.PieceLP.select_reduced,
      ``MWISTMLST.Upgrade.Leaf.PieceOrder.repair,
      ``MWISTMLST.Upgrade.Leaf.PieceOrder.gateScore_le,
      ``MWISTMLST.Upgrade.Leaf.PieceOrder.scoredCandidate,
      ``MWISTMLST.Upgrade.Leaf.PieceOrder.scoredCandidate_mean,
      ``MWISTMLST.Upgrade.Leaf.PieceOrder.labeledRepairWithWitnesses,
      ``MWISTMLST.Upgrade.Leaf.expandQuotientTree,
      ``MWISTMLST.Upgrade.Leaf.PieceOrder.expandedCandidate,
      ``MWISTMLST.Upgrade.Internal.rounding_of_forest_partition,
      ``MWISTMLST.Upgrade.Leaf.exactLeaves_spec, ``MWISTMLST.Upgrade.Leaf.selectLeaves_spec,
      ``MWISTMLST.Upgrade.Leaf.opt_core_lower, ``MWISTMLST.exists_connected_compression,
      ``MWISTMLST.Upgrade.Leaf.GroupTree.cut_spec, ``MWISTMLST.Upgrade.Leaf.GroupTree.fullPieceCount,
      ``MWISTMLST.Upgrade.Leaf.rootedGroups_of_tree, ``MWISTMLST.Upgrade.Leaf.GroupTree.cut_spanning_tree,
      ``MWISTMLST.Upgrade.Internal.roundMatched_guarantee,
      ``MWISTMLST.Upgrade.Leaf.triangleExpansion, ``MWISTMLST.Upgrade.Leaf.squareExpansion,
      ``MWISTMLST.Upgrade.Leaf.badSquareCharge, ``MWISTMLST.Upgrade.Leaf.triangleCharge,
      ``MWISTMLST.Upgrade.Leaf.twoChildPrice, ``MWISTMLST.Upgrade.Leaf.ringPrice,
      ``MWISTMLST.Upgrade.Leaf.threeEndpoint, ``MWISTMLST.Upgrade.Leaf.largeArity,
      ``MWISTMLST.Upgrade.Leaf.repairedSurplus, ``MWISTMLST.Upgrade.Leaf.attachmentLeaves,
      ``MWISTMLST.Upgrade.Leaf.bestTree_of_candidate_estimates] do
    for dependency in ← collectAxioms theoremName do
      unless allowed.contains dependency do
        throwError "{theoremName} depends on the unapproved kernel constant {dependency}"

