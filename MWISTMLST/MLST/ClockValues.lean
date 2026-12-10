module

public import MWISTMLST.MLST.ClockBoundsDefs
import Mathlib.Tactic

/-! # Explicit evaluations of the retained-clock formulas used in Appendix A.4 -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset

local macro "clock_eval" : tactic => `(tactic|
  (norm_num [clockP,clockH,clockF,localP3,localP4,localH4,Finset.sum_filter,
      Finset.sum_range_succ,Nat.choose] <;> ring_nf))

theorem clockF_two (a : ℝ) : clockF 2 a = 1 / (2 - a) := by clock_eval

theorem clockH_four (a s : ℝ) : clockH 4 a s = localH4 a s := by clock_eval

theorem clockP_three (a b : ℝ) : clockP 3 a b = localP3 a b := by clock_eval

theorem clockP_four (a b : ℝ) : clockP 4 a b = localP4 a b := by clock_eval

end MWISTMLST.MLST

