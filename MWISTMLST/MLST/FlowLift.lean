module

public import MWISTMLST.MLST.BinaryFlow
import Mathlib.Tactic

/-! # Lifting weighted derivations to the flow formulation, Appendix A.3 -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section

namespace RuleTree
variable {Q I : Type*} [DecidableEq Q] [Fintype I] [DecidableEq I]

/-- Total occurrences of a rule in a derivation. -/
def uses (d : RuleTree I) (i : I) := d.tally (fun j => if j = i then 1 else 0)

omit [Fintype I] in
theorem uses_nonneg (d : RuleTree I) (i : I) : 0 ≤ d.uses i := by
  induction d with
  | tip a => simp [uses,tally]; split <;> norm_num
  | fork a l t il ir =>
    change 0 ≤ (if a = i then (1 : ℝ) else 0) + l.uses i + t.uses i
    exact add_nonneg (add_nonneg (by split <;> norm_num) il) ir

theorem sum_uses (d : RuleTree I) (f : I → ℝ) : ∑ i, d.uses i * f i = d.tally f := by
  induction d with
  | tip a => simp [uses,tally,ite_mul]
  | fork a l t il ir =>
    simp only [uses,tally,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul] at *
    simp [il,ir]

omit [Fintype I] [DecidableEq I] in
/-- The state-flow equation for one derivation. Every nonsource
node is produced as the child of its unique parent rule occurrence. -/
theorem balance {g : BinaryGrammar Q I} {s : Q} {d : RuleTree I} (hd : d.Valid g s) (a : Q) :
    d.tally (fun i => if g.head i = a then 1 else 0) =
      (if s = a then 1 else 0) +
        d.tally (fun i => g.childSum i (fun t => if t = a then 1 else 0)) := by
  induction d generalizing s with
  | tip i =>
    obtain ⟨hs,hkids⟩ := hd
    simp [tally,BinaryGrammar.childSum,hkids,hs]
  | fork i l t il ir =>
    obtain ⟨hs,u,v,hkids,hl,hr⟩ := hd
    have hL := il hl
    have hR := ir hr
    simp only [tally,hL,hR,hs,BinaryGrammar.childSum,hkids]
    ring

end RuleTree

namespace BinaryGrammar
variable {Q I F : Type*} [Fintype Q] [Fintype I] [Fintype F] [DecidableEq Q]
variable {g : BinaryGrammar Q I}

/-- Send the mass of each labelled piece through its chosen derivation. This
preserves the sum of sources and the moment of every rule statistic. -/
theorem lift_derivations (y : F → ℝ) (hy : ∀ f, 0 ≤ y f) (s : F → Q)
    (d : F → RuleTree I) (hd : ∀ f, (d f).Valid g (s f)) :
    ∃ (η : Q → ℝ) (ξ : I → ℝ), g.Flow η ξ ∧
      (∀ a, η a = ∑ f, if s f = a then y f else 0) ∧
      (∑ a, η a) = ∑ f, y f ∧
      ∀ m : I → ℝ, ∑ i, ξ i * m i = ∑ f, y f * (d f).tally m := by
  classical
  let η (a : Q) := ∑ f, if s f = a then y f else 0
  let ξ (i : I) := ∑ f, y f * (d f).uses i
  have moment (m : I → ℝ) : ∑ i, ξ i * m i = ∑ f, y f * (d f).tally m := by
    simp only [ξ,sum_mul]
    rw [sum_comm]
    simp only [mul_assoc,← mul_sum,RuleTree.sum_uses]
  refine ⟨η,ξ,⟨?_,?_,?_⟩,fun _ => rfl,?_,moment⟩
  · intro a
    exact sum_nonneg fun f _ => by split <;> simp [hy]
  · intro i
    exact sum_nonneg fun f _ => mul_nonneg (hy f) ((d f).uses_nonneg i)
  · intro a
    have hout : g.out ξ a = ∑ i, ξ i * (if g.head i = a then 1 else 0) := by
      simp [out,mul_ite]
    rw [hout,moment,incoming,moment]
    simp only [RuleTree.balance (hd _),mul_add,sum_add_distrib,η,mul_ite,mul_one,mul_zero]
  · unfold η
    rw [sum_comm]
    simp

end BinaryGrammar
end
end MWISTMLST.MLST

