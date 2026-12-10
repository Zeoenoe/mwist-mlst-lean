module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal

theorem splitDomain {P : ℝ → Prop} {a m b : ℝ}
    (hl : ∀ s ∈ Set.Icc a m, P s) (hr : ∀ s ∈ Set.Icc m b, P s) :
    ∀ s ∈ Set.Icc a b, P s := by
  intro s hs
  rcases le_total s m with h | h
  · exact hl s ⟨hs.1, h⟩
  · exact hr s ⟨h, hs.2⟩

end MWISTMLST.Upgrade.Internal
