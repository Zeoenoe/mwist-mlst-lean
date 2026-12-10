module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-! # Appendix A.3. Extraction for finite acyclic binary production rules

At a positive state, normalized outgoing usages give a distribution of
productions. Expanding both children independently yields a finite mixture
of derivations. Summing their contributions against the source masses
cancels the child terms by the flow equations.
-/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section

abbrev Mixture (D : Type*) := List (ℝ × D)

namespace Mixture
variable {D E : Type*}
def moment (L : Mixture D) (f : D → ℝ) := (L.map (fun a => a.1 * f a.2)).sum
def scaled (q : ℝ) (L : Mixture D) : Mixture D := L.map fun a => (q*a.1, a.2)
def bind (L : Mixture D) (F : D → Mixture E) : Mixture E := L.flatMap fun a => scaled a.1 (F a.2)
def pure (d : D) : Mixture D := [(1,d)]

@[simp] theorem moment_nil (f : D → ℝ) : moment [] f = 0 := rfl
@[simp] theorem moment_cons (q : ℝ) (d : D) (L : Mixture D) (f : D → ℝ) :
    moment ((q,d)::L) f = q*f d + moment L f := rfl
@[simp] theorem moment_pure (d : D) (f : D → ℝ) : moment (pure d) f = f d := by simp [pure]
@[simp] theorem moment_append (L M : Mixture D) (f : D → ℝ) :
    moment (L++M) f = moment L f + moment M f := by simp [moment]
@[simp] theorem moment_scaled (q : ℝ) (L : Mixture D) (f : D → ℝ) :
    moment (scaled q L) f = q * moment L f := by
  induction L with
  | nil => simp [scaled]
  | cons a L ih =>
    obtain ⟨u,d⟩ := a
    change (q*u)*f d + moment (scaled q L) f = _
    rw [ih, moment_cons, mul_add, mul_assoc]
@[simp] theorem moment_bind (L : Mixture D) (F : D → Mixture E) (f : E → ℝ) :
    moment (bind L F) f = moment L (fun d => moment (F d) f) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨u,d⟩ := a
    change moment (scaled u (F d) ++ bind L F) f = _
    rw [moment_append, moment_scaled, ih, moment_cons]
theorem moment_add (L : Mixture D) (f g : D → ℝ) :
    moment L (fun d => f d + g d) = moment L f + moment L g := by
  induction L with
  | nil => simp
  | cons a L ih => obtain ⟨u,d⟩ := a; simp [ih]; ring
theorem moment_const (L : Mixture D) (c : ℝ) :
    moment L (fun _ => c) = c * moment L (fun _ => 1) := by
  induction L with
  | nil => simp
  | cons a L ih => obtain ⟨u,d⟩ := a; simp [ih]; ring

/-- Mixture of objects indexed by a finite set, with specified weights. -/
def index [DecidableEq D] (S : Finset D) (w : D → ℝ) : Mixture D := S.toList.map (fun i => (w i,i))
theorem moment_index [DecidableEq D] (S : Finset D) (w f : D → ℝ) :
    moment (index S w) f = ∑ i ∈ S, w i * f i := by
  simp [moment, index, Function.comp_def ]

theorem bind_valid {L : Mixture D} {F : D → Mixture E} {P : E → Prop}
    (h : ∀ p ∈ L, 0 ≤ p.1 ∧ ∀ q ∈ F p.2, 0 ≤ q.1 ∧ P q.2) :
    ∀ s ∈ bind L F, 0 ≤ s.1 ∧ P s.2 := by
  intro s hs
  obtain ⟨p,hp,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact ⟨mul_nonneg (h p hp).1 ((h p hp).2 q hq).1, ((h p hp).2 q hq).2⟩

end Mixture

/-- Each rule has zero or two children. The rank strictly decreases at either child. -/
structure BinaryGrammar (Q I : Type*) where
  head : I → Q
  kids : I → Option (Q × Q)
  rank : Q → ℕ
  lower : ∀ i a b, kids i = some (a,b) → rank a < rank (head i) ∧ rank b < rank (head i)

inductive RuleTree (I : Type*) where
  | tip (i : I)
  | fork (i : I) (left right : RuleTree I)

namespace RuleTree
variable {I Q : Type*}
def top : RuleTree I → I
  | .tip i | .fork i _ _ => i

def tally (f : I → ℝ) : RuleTree I → ℝ
  | .tip i => f i
  | .fork i l r => f i + tally f l + tally f r

def Valid (g : BinaryGrammar Q I) (s : Q) : RuleTree I → Prop
  | .tip i => g.head i = s ∧ g.kids i = none
  | .fork i l r => g.head i = s ∧ ∃ a b, g.kids i = some (a,b) ∧ Valid g a l ∧ Valid g b r
end RuleTree

namespace BinaryGrammar
open Mixture
variable {Q I : Type*} [Fintype I] [DecidableEq Q]
variable (g : BinaryGrammar Q I)

def out (w : I → ℝ) (s : Q) := ∑ i, if g.head i = s then w i else 0
def childSum (i : I) (v : Q → ℝ) : ℝ :=
  match g.kids i with
  | none => 0
  | some (a,b) => v a + v b

def incoming (w : I → ℝ) (s : Q) :=
  ∑ i, w i * g.childSum i (fun t => if t = s then 1 else 0)

/-- The exact flow-conservation equations and nonnegative rule and source variables. -/
structure Flow (η : Q → ℝ) (w : I → ℝ) : Prop where
  source_nonneg : ∀ s, 0 ≤ η s
  rule_nonneg : ∀ i, 0 ≤ w i
  balance : ∀ s, g.out w s = η s + g.incoming w s

variable {g}
omit [Fintype I] in
private lemma child_nonneg (i : I) (s : Q) :
    0 ≤ g.childSum i (fun t => if t = s then 1 else 0) := by
  unfold childSum
  cases g.kids i with
  | none => rfl
  | some p => obtain ⟨a,b⟩ := p; dsimp; split_ifs <;> norm_num

theorem Flow.out_pos_source {η : Q → ℝ} {w : I → ℝ} (h : g.Flow η w) {s}
    (hs : 0 < η s) : 0 < g.out w s := by
  rw [h.balance]
  exact add_pos_of_pos_of_nonneg hs
    (sum_nonneg fun i _ => mul_nonneg (h.rule_nonneg i) (child_nonneg i s))

theorem out_pos_children {η : Q → ℝ} {w : I → ℝ} (h : g.Flow η w) {i : I}
    (hi : 0 < w i) {a b : Q} (hk : g.kids i = some (a, b)) :
    0 < g.out w a ∧ 0 < g.out w b := by
  have aux (s : Q) (hs : s = a ∨ s = b) : 0 < g.out w s := by
    rw [h.balance]
    apply add_pos_of_nonneg_of_pos (h.source_nonneg s)
    apply Finset.sum_pos' (fun j _ => mul_nonneg (h.rule_nonneg j) (child_nonneg j s))
    refine ⟨i,mem_univ _,mul_pos hi ?_⟩
    rcases hs with rfl | rfl <;> simp [childSum,hk] <;> split_ifs <;> norm_num
  exact ⟨aux a (.inl rfl),aux b (.inr rfl)⟩

def choices (g : BinaryGrammar Q I) (w : I → ℝ) (s : Q) :=
  univ.filter (fun i => g.head i = s ∧ 0 < w i)

private theorem choice_sum {η : Q → ℝ} {w : I → ℝ} (h : g.Flow η w) (s : Q) (f : I → ℝ) :
    (∑ i ∈ choices g w s, w i * f i) = ∑ i, if g.head i = s then w i * f i else 0 := by
  rw [choices, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hw : 0 < w i
  · simp [hw]
  · simp [le_antisymm (le_of_not_gt hw) (h.rule_nonneg i)]

def makeBranch (i : I) (L R : Mixture (RuleTree I)) : Mixture (RuleTree I) :=
  Mixture.bind L (fun l => Mixture.bind R (fun r => pure (.fork i l r)))

variable [DecidableEq I]

/-- Expand the finite DAG with one unit entering state s. -/
def expansion (g : BinaryGrammar Q I) (w : I → ℝ) (s : Q) : Mixture (RuleTree I) :=
  Mixture.bind (index (choices g w s).attach (fun i => w i.1 / g.out w s)) fun j =>
    match _hk : g.kids j.1 with
    | none => pure (.tip j.1)
    | some (a,b) => makeBranch j.1 (expansion g w a) (expansion g w b)
termination_by g.rank s
decreasing_by
  all_goals
    have hh := (mem_filter.mp j.2).2.1
    have hl := g.lower j.1 a b _hk
    rw [hh] at hl
    first | exact hl.1 | exact hl.2

def expandedRule (i : I) (L : Q → Mixture (RuleTree I)) (k : Option (Q × Q)) :=
  match k with
  | none => pure (RuleTree.tip i)
  | some (a,b) => makeBranch i (L a) (L b)

theorem expansion_step (g : BinaryGrammar Q I) (w : I → ℝ) (s : Q) (f : RuleTree I → ℝ) :
    moment (g.expansion w s) f =
    ∑ i ∈ choices g w s, w i / g.out w s *
      moment (expandedRule i (g.expansion w) (g.kids i)) f := by
  conv_lhs => rw [expansion]
  rw [moment_bind, moment_index]
  convert (Finset.sum_attach (choices g w s) (fun i => w i / g.out w s *
    moment (expandedRule i (g.expansion w) (g.kids i)) f)) using 1
  apply sum_congr rfl
  intro i _
  cases g.kids i.1 <;> simp [expandedRule]

theorem expansion_one {η : Q → ℝ} {w : I → ℝ} (h : g.Flow η w) (s : Q)
    (hs : 0 < g.out w s) : moment (g.expansion w s) (fun _ => 1) = 1 := by
  rw [expansion_step]
  have one (i : I) (hi : i ∈ choices g w s) :
      moment (expandedRule i (g.expansion w) (g.kids i)) (fun _ => 1) = 1 := by
    obtain ⟨hh,hw⟩ := (mem_filter.mp hi).2
    cases hk : g.kids i with
    | none => simp [expandedRule]
    | some p =>
      obtain ⟨a,b⟩ := p
      have hp := out_pos_children h hw hk
      have hl := expansion_one h a hp.1
      have hr := expansion_one h b hp.2
      simp [expandedRule,makeBranch,hl,hr]
  trans ∑ i ∈ choices g w s, w i / g.out w s
  · exact sum_congr rfl (fun i hi => by rw [one i hi, mul_one])
  · rw [← Finset.sum_div]
    have hc : (∑ i ∈ choices g w s, w i) = g.out w s := by
      simpa [out] using choice_sum h s (fun _ => 1)
    rw [hc, div_self hs.ne']
termination_by g.rank s
decreasing_by
  all_goals
    have hl := g.lower i a b hk
    rw [hh] at hl
    first | exact hl.1 | exact hl.2


theorem expansion_valid {η : Q → ℝ} {w : I → ℝ} (h : g.Flow η w) (s : Q) :
    ∀ p ∈ g.expansion w s, 0 ≤ p.1 ∧ p.2.Valid g s := by
  rw [expansion]
  apply bind_valid
  intro p hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hh,hw⟩ := (mem_filter.mp j.2).2
  have ho : 0 ≤ g.out w s := sum_nonneg (fun i _ => by split <;> simp [h.rule_nonneg])
  refine ⟨div_nonneg hw.le ho, ?_⟩
  cases hk : g.kids j.1 with
  | none =>
    intro p hp
    have e : p = (1, RuleTree.tip j.1) := List.mem_singleton.mp hp
    subst p
    exact ⟨zero_le_one,hh,hk⟩
  | some z =>
    obtain ⟨a,b⟩ := z
    apply bind_valid
    intro l hl
    have lv := expansion_valid h a l hl
    refine ⟨lv.1, bind_valid ?_⟩
    intro r hr
    have rv := expansion_valid h b r hr
    refine ⟨rv.1, ?_⟩
    intro p hp
    have e : p = (1, RuleTree.fork j.1 l.2 r.2) := List.mem_singleton.mp hp
    subst p
    exact ⟨zero_le_one, hh, a, b, hk, lv.2, rv.2⟩
termination_by g.rank s
decreasing_by
  all_goals
    have hl := g.lower j.1 a b hk
    rw [hh] at hl
    first | exact hl.1 | exact hl.2

/-- Distribute each source over the actual rule derivations of its state. -/
def extract (g : BinaryGrammar Q I) [Fintype Q] (η : Q → ℝ) (w : I → ℝ) :
    Mixture (RuleTree I) :=
  Mixture.bind (index (univ.filter fun s => 0 < η s) η) (g.expansion w)

omit [Fintype I] [DecidableEq Q] [DecidableEq I] in
theorem RuleTree.Valid_head {d : RuleTree I} {s : Q} (h : d.Valid g s) : g.head d.top = s := by
  cases d <;> exact h.1

variable [Fintype Q]

theorem extract_valid {η : Q → ℝ} {w : I → ℝ} (h : g.Flow η w) :
    ∀ p ∈ g.extract η w, 0 ≤ p.1 ∧ p.2.Valid g (g.head p.2.top) ∧ 0 < η (g.head p.2.top) := by
  unfold extract
  apply bind_valid (L := index (univ.filter (fun s => 0 < η s)) η) (F := g.expansion w)
    (P := fun d : RuleTree I => d.Valid g (g.head d.top) ∧ 0 < η (g.head d.top))
  intro p hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
  have hs' := (mem_filter.mp (Finset.mem_toList.mp hs)).2
  refine ⟨h.source_nonneg _, fun d hd => ?_⟩
  have hv := expansion_valid h s d hd
  simpa only [RuleTree.Valid_head hv.2] using And.intro hv.1 (And.intro hv.2 hs')

private theorem moment_extract {η : Q → ℝ} {w : I → ℝ} (h : g.Flow η w) (f : RuleTree I → ℝ) :
    moment (g.extract η w) f = ∑ s, η s * moment (g.expansion w s) f := by
  rw [extract, moment_bind, moment_index, sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases hs : 0 < η s
  · simp [hs]
  · simp [le_antisymm (le_of_not_gt hs) (h.source_nonneg s)]

theorem extract_sources {η : Q → ℝ} {w : I → ℝ} (h : g.Flow η w) (u : Q → ℝ) :
    moment (g.extract η w) (fun d => u (g.head d.top)) = ∑ s, η s * u s := by
  rw [moment_extract h]
  apply sum_congr rfl
  intro s _
  by_cases hs : 0 < η s
  · congr 1
    have he : moment (g.expansion w s) (fun d => u (g.head d.top)) =
        moment (g.expansion w s) (fun _ => u s) := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      dsimp only
      rw [RuleTree.Valid_head (expansion_valid h s p hp).2]
    rw [he, moment_const, expansion_one h s (h.out_pos_source hs), mul_one]
  · simp [le_antisymm (le_of_not_gt hs) (h.source_nonneg s)]

omit [Fintype I] [DecidableEq I] in
private theorem branch_tally (i : I) (L R : Mixture (RuleTree I)) (f : I → ℝ)
    (hl : moment L (fun _ => 1) = 1) (hr : moment R (fun _ => 1) = 1) :
    moment (makeBranch i L R) (RuleTree.tally f) =
      f i + moment L (RuleTree.tally f) + moment R (RuleTree.tally f) := by
  simp only [makeBranch, moment_bind, moment_pure, RuleTree.tally]
  have hR (l : RuleTree I) :
      moment R (fun r => f i + RuleTree.tally f l + RuleTree.tally f r) =
        (f i + RuleTree.tally f l) + moment R (RuleTree.tally f) := by
    rw [moment_add, moment_const, hr, mul_one]
  simp_rw [hR]
  rw [moment_add, moment_add, moment_const L, moment_const L (moment R (RuleTree.tally f)), hl]
  ring

omit [Fintype Q] in
private theorem weighted_state {η : Q → ℝ} {w : I → ℝ} (h : g.Flow η w) (s : Q) (f : I → ℝ) :
    let v := fun t => moment (g.expansion w t) (RuleTree.tally f)
    g.out w s * v s = ∑ i, if g.head i = s then w i * (f i + g.childSum i v) else 0 := by
  dsimp only
  rw [expansion_step, mul_sum, ← choice_sum h]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hh,hw⟩ := (mem_filter.mp hi).2
  have ho : 0 < g.out w s := by
    apply sum_pos' (fun j _ => by split <;> simp [h.rule_nonneg])
    exact ⟨i,mem_univ _,by simp [hh, hw]⟩
  rw [← mul_assoc, show g.out w s * (w i / g.out w s) = w i by field_simp]
  congr 1
  cases hk : g.kids i with
  | none => simp [expandedRule, childSum, hk, RuleTree.tally]
  | some p =>
    obtain ⟨a,b⟩ := p
    have hp := out_pos_children h hw hk
    simpa [expandedRule, childSum, hk, add_assoc] using
      branch_tally i _ _ f (expansion_one h a hp.1) (expansion_one h b hp.2)

omit [DecidableEq I] in
theorem sum_incoming (w : I → ℝ) (u : Q → ℝ) :
    (∑ s, g.incoming w s * u s) = ∑ i, w i * g.childSum i u := by
  simp only [incoming, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases hk : g.kids i with
  | none => simp [childSum,hk]
  | some p =>
    obtain ⟨a,b⟩ := p
    simp [childSum,hk,mul_add,add_mul,mul_ite,ite_mul,sum_add_distrib]

/-- Conservation telescopes over states: the extracted derivations reproduce
every linear statistic of the original rule variables, including their multiplicities. -/
theorem extract_usages {η : Q → ℝ} {w : I → ℝ} (h : g.Flow η w) (f : I → ℝ) :
    moment (g.extract η w) (RuleTree.tally f) = ∑ i, w i * f i := by
  let v := fun t => moment (g.expansion w t) (RuleTree.tally f)
  have h1 : (∑ s, g.out w s * v s) = ∑ i, w i * (f i + g.childSum i v) := by
    simp_rw [show ∀ s, g.out w s * v s =
      ∑ i, if g.head i = s then w i * (f i + g.childSum i v) else 0 from
        fun s => weighted_state h s f]
    rw [sum_comm]
    simp
  have h2 : (∑ s, g.out w s * v s) = (∑ s, η s * v s) + ∑ s, g.incoming w s * v s := by
    simp_rw [h.balance, add_mul, sum_add_distrib]
  rw [sum_incoming] at h2
  simp_rw [mul_add, sum_add_distrib] at h1
  rw [moment_extract h]
  change (∑ s, η s * v s) = _
  linarith

end BinaryGrammar
end
end MWISTMLST.MLST
