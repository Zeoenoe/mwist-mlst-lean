module

public import MWISTMLST.MLST.LocalScoringAlgebraDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Section 7.1. Cardinality formulas for the three retained-clock bounds -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset

noncomputable def oneMissRate {V : Type*} (J I : Finset V) (a : ℝ) (s : V → ℝ) :=
  a + (∑ j ∈ J, s j) + ∑ i ∈ I, (1-a-(∑ j ∈ J, s j)+s i)

noncomputable def clockF (k : ℕ) (a : ℝ) :=
  ∑ j ∈ (range (k+1)).filter (fun j => 2 ≤ j),
    (-1 : ℝ)^j * (k.choose j : ℝ) / ((j : ℝ) - (j-1 : ℝ)*a)

noncomputable def clockH (k : ℕ) (a s : ℝ) :=
  ∑ j ∈ (range (k+1)).filter (fun j => 2 ≤ j),
    (-1 : ℝ)^j * (k.choose j : ℝ) / (a+s+(j : ℝ)*(1-a-(1-1/(k : ℝ))*s))

noncomputable def clockP (k : ℕ) (a b : ℝ) :=
  clockF k a + ∑ j ∈ range (k-2+1), (-1 : ℝ)^j * ((k-2).choose j : ℝ) *
    (1 / (2-b+(j : ℝ)*(1-a)) - 1 / (2-a+(j : ℝ)*(1-a)))

end MWISTMLST.MLST
