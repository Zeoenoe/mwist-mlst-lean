module

public import MWISTMLST.Upgrade.Matched
public import MWISTMLST.Upgrade.Candidates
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

