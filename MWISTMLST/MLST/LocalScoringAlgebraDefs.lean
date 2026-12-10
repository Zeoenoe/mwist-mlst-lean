module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field

/-! # Rational clock and gate bounds used in Appendix A.4 -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section

/-- The three-child pair-overlap integral after termwise integration. -/
def localP3 (a b : ℝ) := 2/(2-a) + 1/(2-b) - 1/(3-a-b)

/-- The three-child bound retaining the one-miss clock of each child. -/
def localWithin3 (a : ℝ) (s : Fin 3 → ℝ) :=
  (∑ i, 1/(2-a-s i)) - 1/(3-2*a-∑ i, s i)

/-- Four-child one-miss clock bound with averaged one-miss masses. -/
def localH4 (a s : ℝ) := 6/(2-a-s/2) - 4/(3-2*a-5*s/4) + 1/(4-3*a-2*s)

/-- Four-child pair-clock bound with one retained overlap. -/
def localP4 (a b : ℝ) :=
  5/(2-a) + 1/(2-b) - 2/(3-2*a) - 2/(3-a-b) + 1/(4-2*a-b)

/-- Cross-piece score for one-miss pieces and pieces with at least two misses. -/
def localCross3 (a d : ℝ) (s : Fin 3 → ℝ) :=
  let rest := d-a-∑ i, s i
  (∑ i, s i / (2+rest+s i)) + rest * (2/(2-a+d) - 2/(3*(5/2+d-2*a)))

/-- Four-child gate bound, including the incremental gain on two misses. -/
def localCross4 (a s b d : ℝ) :=
  (d-a)/(2+d)+(d-a-s)*(1/(2+d)-1/((2-b)*(3+d-b)))

end
end MWISTMLST.MLST
