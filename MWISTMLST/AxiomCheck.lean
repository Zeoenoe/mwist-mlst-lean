module

public import MWISTMLST.MWIST.Derandomization
public import MWISTMLST.MLST.MainTheorem
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! # Kernel dependency checks for Theorems 1 and 2

Lean checks both declaration names during elaboration. For each theorem the
build fails if its transitive dependencies exceed the permitted foundations.
-/

@[expose] public section
open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for theoremName in #[``MWISTMLST.mwistRound_guarantee, ``MWISTMLST.MLST.thm_mlst_main] do
    for dependency in ← collectAxioms theoremName do
      unless allowed.contains dependency do
        throwError "{theoremName} depends on the unapproved kernel constant {dependency}"

