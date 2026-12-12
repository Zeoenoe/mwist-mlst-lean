module

public import MWISTMLST.Upgrade.InputGuarantee
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Independent check of the input-level theorem and its structural lemmas. -/
open Lean Elab Command MWISTMLST.Upgrade.Internal in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``inSTPoly_of_rank, ``restricted_tight_rows, ``extreme_column_kernel,
      ``support_sparsity, ``support_rank, ``sparse_cancellation, ``round_extreme,
      ``normalizedRun_spec, ``rescale_opt, ``mwist_seven_tenths] do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on the unapproved kernel constant {dep}"
