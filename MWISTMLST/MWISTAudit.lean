module

public import MWISTMLST.Upgrade.MWISTCost
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit of the real and rational input theorems, search, and cost bounds. -/
open Lean Elab Command MWISTMLST.Upgrade.Internal in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``inSTPoly_of_rank, ``restricted_tight_rows, ``extreme_column_kernel,
      ``support_sparsity, ``support_rank, ``sparse_cancellation, ``round_extreme,
      ``normalizedRun_spec, ``rescale_opt, ``mwist_seven_tenths,
      ``gradient_accuracy, ``edge_accuracy, ``phi_lower, ``fw_progress,
      ``fw_gain, ``fw_polynomial, ``ratFW_cast, ``prefix_width,
      ``rootedLP_of_poly, ``poly_of_rootedLP, ``coord_extreme, ``lp_calls,
      ``coordinate_dimensions, ``gram_grid, ``lp_output_width, ``all_pins,
      ``rational_point, ``point_width, ``slope_width, ``oracle_width,
      ``packed_spec, ``packed_det, ``evalBird_spec, ``modBird_spec,
      ``massQuery_exact, ``residue_product, ``mass_gate_bound, ``query_width,
      ``queries_bound, ``round_exact, ``decision_bits, ``decision_gate_bound,
      ``wordRound_exact, ``wordTail_exact, ``grid_match, ``ratOut_eq,
      ``treeOracle_exists, ``valueOracle_exists, ``rationalRun_ratio,
      ``paidMain_spec, ``costed_ratio, ``polynomial_ratio, ``word_ratio,
      ``charges_compose, ``mwist_oracle_run, ``rankTree_spec, ``max_tree,
      ``input_bounds, ``rank_charges, ``mwist_cost_certificate] do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on the unapproved kernel constant {dep}"
