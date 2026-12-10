module

public import MWISTMLST.MLST.FlowLift
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! # Sparse residual-flow extraction for Appendix A.3

An iteration grows one derivation along positive rules and subtracts its
largest feasible multiple. At least one positive source or rule vanishes.
-/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section

private theorem bottleneck {J : Type*} [Fintype J] (z a : J → ℝ)
    (hz : ∀ j, 0 ≤ z j) (ha : ∀ j, 0 ≤ a j)
    (active : ∃ j, 0 < a j) (pos : ∀ j, 0 < a j → 0 < z j) :
    ∃ t : ℝ, 0 < t ∧ (∀ j, 0 ≤ z j - t * a j) ∧
      (univ.filter (fun j => 0 < z j - t * a j)).card <
        (univ.filter (fun j => 0 < z j)).card := by
  classical
  let S := univ.filter (fun j => 0 < a j)
  have hn : S.Nonempty := by
    obtain ⟨j,hj⟩ := active
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨b,hb,hmin⟩ := S.exists_min_image (fun j => z j / a j) hn
  have ab := (mem_filter.mp hb).2
  let t := z b / a b
  have tp : 0 < t := div_pos (pos b ab) ab
  refine ⟨t,tp,?_,?_⟩
  · intro j
    by_cases h : 0 < a j
    · exact sub_nonneg.mpr ((le_div_iff₀ h).mp (hmin j (mem_filter.mpr ⟨mem_univ _,h⟩)))
    · simp [le_antisymm (le_of_not_gt h) (ha j),hz]
  · apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _,by
        have := (mem_filter.mp hj).2
        have := mul_nonneg tp.le (ha j)
        linarith⟩
    · intro he
      have hb' : b ∈ univ.filter (fun j => 0 < z j) := mem_filter.mpr ⟨mem_univ _,pos b ab⟩
      rw [← he] at hb'
      have := (mem_filter.mp hb').2
      simp [t,div_mul_cancel₀ _ ab.ne'] at this

namespace BinaryGrammar
variable {Q I : Type*} [Fintype I] [DecidableEq Q] [DecidableEq I]
variable {g : BinaryGrammar Q I}

/-- Grow one derivation by choosing a positive outgoing rule at each node. -/
theorem positive_derivation {η : Q → ℝ} {ξ : I → ℝ} (h : g.Flow η ξ) (s : Q)
    (hs : 0 < g.out ξ s) : ∃ d : RuleTree I, d.Valid g s ∧ ∀ i, 0 < d.uses i → 0 < ξ i := by
  have chooseRule : ∃ i, g.head i = s ∧ 0 < ξ i := by
    by_contra! no
    exact hs.not_ge (sum_nonpos fun i _ => by split <;> simp_all)
  obtain ⟨i,hi,hpos⟩ := chooseRule
  cases hk : g.kids i with
  | none =>
    refine ⟨.tip i,⟨hi,hk⟩,?_⟩
    intro j hj
    by_cases he : i = j
    · exact he ▸ hpos
    · simp [RuleTree.uses,RuleTree.tally,he] at hj
  | some p =>
    obtain ⟨l,r⟩ := p
    have hp := out_pos_children h hpos hk
    obtain ⟨u,hu,pu⟩ := positive_derivation h l hp.1
    obtain ⟨v,hv,pv⟩ := positive_derivation h r hp.2
    refine ⟨.fork i u v,⟨hi,l,r,hk,hu,hv⟩,?_⟩
    intro j hj
    by_cases he : i = j
    · exact he ▸ hpos
    · change 0 < (if i = j then (1 : ℝ) else 0) + u.uses j + v.uses j at hj
      simp only [he,ite_false,zero_add] at hj
      by_cases pu' : 0 < u.uses j
      · exact pu j pu'
      · exact pv j (by linarith)
termination_by g.rank s
decreasing_by all_goals have h' := g.lower i l r hk; rw [hi] at h'; omega

/-- Source indicator and rule multiplicities of a single derivation. -/
def profile (g : BinaryGrammar Q I) (d : RuleTree I) : Q ⊕ I → ℝ :=
  Sum.elim (fun s => if g.head d.top = s then 1 else 0) d.uses

omit [Fintype I] in
private theorem profile_nonneg (d : RuleTree I) (j : Q ⊕ I) : 0 ≤ g.profile d j := by
  cases j with
  | inl s => change 0 ≤ if _ then (1 : ℝ) else 0; split <;> norm_num
  | inr i => exact d.uses_nonneg i

private theorem profile_flow {s : Q} {d : RuleTree I} (hd : d.Valid g s) :
    g.Flow (fun q => g.profile d (.inl q)) (fun i => g.profile d (.inr i)) := by
  refine ⟨fun q => profile_nonneg d (.inl q),fun i => profile_nonneg d (.inr i),?_⟩
  intro q
  change (∑ i, if g.head i = q then d.uses i else 0) =
    (if g.head d.top = q then 1 else 0) +
      ∑ i, d.uses i * g.childSum i (fun p => if p = q then 1 else 0)
  rw [d.sum_uses,RuleTree.Valid_head hd,← MWISTMLST.MLST.RuleTree.balance hd]
  simpa [mul_ite] using d.sum_uses (fun i => if g.head i = q then 1 else 0)

omit [DecidableEq I] in
private theorem residual_flow (z a : Q ⊕ I → ℝ) (t : ℝ)
    (h : g.Flow (fun s => z (.inl s)) (fun i => z (.inr i)))
    (u : g.Flow (fun s => a (.inl s)) (fun i => a (.inr i)))
    (nonneg : ∀ j, 0 ≤ z j - t * a j) :
    g.Flow (fun s => z (.inl s) - t * a (.inl s)) (fun i => z (.inr i) - t * a (.inr i)) := by
  refine ⟨fun s => nonneg (.inl s),fun i => nonneg (.inr i),?_⟩
  intro s
  have out' : g.out (fun i => z (.inr i) - t * a (.inr i)) s =
      g.out (fun i => z (.inr i)) s - t * g.out (fun i => a (.inr i)) s := by
    simp only [out,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp_all
  rw [out',h.balance,u.balance]
  simp only [incoming,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  ring

variable [Fintype Q]

/-- The residual algorithm extracts at most one positive weighted derivation
per positive state-source or rule variable. Its output reproduces every
source mass and rule multiplicity exactly. -/
theorem residual_extract (z : Q ⊕ I → ℝ)
    (h : g.Flow (fun s => z (.inl s)) (fun i => z (.inr i))) :
    ∃ L : Mixture (RuleTree I), L.length ≤ (univ.filter (fun j => 0 < z j)).card ∧
      (∀ p ∈ L, 0 < p.1 ∧ p.2.Valid g (g.head p.2.top) ∧ 0 < z (.inl (g.head p.2.top))) ∧
      ∀ j, Mixture.moment L (fun d => g.profile d j) = z j := by
  classical
  have hz (j : Q ⊕ I) : 0 ≤ z j := by cases j with
    | inl s => exact h.source_nonneg s
    | inr i => exact h.rule_nonneg i
  by_cases active : ∃ s, 0 < z (.inl s)
  · obtain ⟨s,hs⟩ := active
    obtain ⟨d,hd,pos⟩ := positive_derivation h s (h.out_pos_source hs)
    have top : g.head d.top = s := RuleTree.Valid_head hd
    have src : g.profile d (.inl s) = 1 := by simp [profile,top]
    have valid (j : Q ⊕ I) (hj : 0 < g.profile d j) : 0 < z j := by
      cases j with
      | inr i => exact pos i hj
      | inl q =>
        by_cases e : s = q
        · exact e ▸ hs
        · simp [profile,top,e] at hj
    obtain ⟨t,tp,hn,hlt⟩ := bottleneck z (g.profile d) hz (profile_nonneg d)
      ⟨.inl s,by rw [src]; norm_num⟩ valid
    let z' (j : Q ⊕ I) := z j - t * g.profile d j
    obtain ⟨L,len,good,rows⟩ := residual_extract z' (residual_flow z (g.profile d) t h
      (profile_flow hd) hn)
    refine ⟨(t,d)::L,?_,?_,?_⟩
    · change L.length + 1 ≤ _
      exact Nat.succ_le_of_lt (len.trans_lt hlt)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨tp,top ▸ hd,top ▸ hs⟩
      · obtain ⟨w,ok,old⟩ := good p hp
        refine ⟨w,ok,?_⟩
        dsimp only [z'] at old
        have := mul_nonneg tp.le (profile_nonneg (g := g) d (.inl (g.head p.2.top)))
        linarith
    · intro j
      rw [Mixture.moment_cons,rows]
      dsimp only [z']
      ring
  · push Not at active
    have zero (s : Q) : z (.inl s) = 0 := le_antisymm (active s) (hz _)
    have empty : g.extract (fun s => z (.inl s)) (fun i => z (.inr i)) = [] := by
      simp [extract,Mixture.bind,Mixture.index,zero]
    refine ⟨[],by simp,by simp,?_⟩
    intro j
    cases j with
    | inl s => simp [zero]
    | inr i =>
      have row := extract_usages h (fun j => if j = i then 1 else 0)
      simpa [empty,mul_ite] using row
termination_by (univ.filter (fun j => 0 < z j)).card
decreasing_by exact hlt

private theorem moment_rows {D J : Type*} [Fintype J] (L : Mixture D)
    (a : J → D → ℝ) (u : J → ℝ) :
    Mixture.moment L (fun d => ∑ j, a j d * u j) =
      ∑ j, Mixture.moment L (a j) * u j := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨c,d⟩ := p
    simp only [Mixture.moment_cons,ih,mul_sum,add_mul,sum_add_distrib,mul_assoc]

omit [DecidableEq I] in
/-- The bounded extraction reproduces all source and rule moments. -/
theorem residual_moments {η : Q → ℝ} {ξ : I → ℝ} (h : g.Flow η ξ) :
    ∃ L : Mixture (RuleTree I), L.length ≤ Fintype.card Q + Fintype.card I ∧
      (∀ p ∈ L, 0 < p.1 ∧ p.2.Valid g (g.head p.2.top) ∧ 0 < η (g.head p.2.top)) ∧
      (∀ u : Q → ℝ, Mixture.moment L (fun d => u (g.head d.top)) = ∑ s, η s * u s) ∧
      (∀ u : I → ℝ, Mixture.moment L (RuleTree.tally u) = ∑ i, ξ i * u i) := by
  classical
  let z : Q ⊕ I → ℝ := Sum.elim η ξ
  obtain ⟨L,hlen,valid,rows⟩ := residual_extract z h
  refine ⟨L,hlen.trans (by simpa using card_le_univ (univ.filter (fun j => 0 < z j))),
    valid,?_,?_⟩
  · intro u
    calc
      _ = Mixture.moment L (fun d => ∑ s, g.profile d (.inl s) * u s) := by
        congr 1
        funext d
        simp [profile,ite_mul]
      _ = _ := (moment_rows L (fun s d => g.profile d (.inl s)) u).trans (by simp [rows,z])
  · intro u
    calc
      _ = Mixture.moment L (fun d => ∑ i, g.profile d (.inr i) * u i) := by
        congr 1
        funext d
        exact (d.sum_uses u).symm
      _ = _ := (moment_rows L (fun i d => g.profile d (.inr i)) u).trans (by simp [rows,z])

end BinaryGrammar
end
end MWISTMLST.MLST
