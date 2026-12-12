module

public import MWISTMLST.Upgrade.HarmonicScore
public import MWISTMLST.Upgrade.ColumnOrder
public import MWISTMLST.Upgrade.PieceOpt
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
open Finset
noncomputable section
namespace PieceRace
variable {I J : Type*} [DecidableEq I]

theorem gate_at_first (A : Finset I) (f : I) (l : List I) (i : Fin l.length)
    (hit : l.get i ∈ A) (prior : ∀ k < i, l.get k ∉ A) :
    gate A f (fun _ => 1) l = if l.get i = f then 1 else 0 := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x l ih =>
    cases i using Fin.cases with
    | zero =>
      change x ∈ A at hit
      by_cases eq : x = f
      · subst x; simp [gate,hit]
      · simp [gate,hit,eq]
    | succ i =>
      have no := prior 0 (show (0 : Fin (l.length+1)) < i.succ from Nat.succ_pos _)
      change x ∉ A at no
      rw [gate,if_neg no]
      exact ih i hit (fun k hk => prior k.succ (Fin.succ_lt_succ_iff.mpr hk))

theorem won_at_first (C : J → Finset I) (f : I) (j : J) (l : List I) (i : Fin l.length)
    (hit : l.get i ∈ C j) (prior : ∀ k < i, l.get k ∉ C j) :
    won C f j l = true ↔ l.get i = f := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x l ih =>
    cases i using Fin.cases with
    | zero => change x ∈ C j at hit; simp [won,hit]
    | succ i =>
      have no := prior 0 (show (0 : Fin (l.length+1)) < i.succ from Nat.succ_pos _)
      change x ∉ C j at no
      simp only [won,if_neg no]
      exact ih i hit (fun k hk => prior k.succ (Fin.succ_lt_succ_iff.mpr hk))
end PieceRace
namespace PieceLP
open PieceRace
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem surplusSum {α : Type*} (s : Finset α) (m : α → ℕ) :
    (∑ a ∈ s, (m a-1)) ≤ (∑ a ∈ s, m a)-1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp only [sum_insert h]; omega

def realizedBranching (S : Finset (Col V)) (v : V) (l : List (Col V)) :=
  (((∑ c ∈ S, (winners (fun e : V × V => covers S e.1) c
    (c.2.filter fun e => e.2 = v) l).card)-1 : ℕ) : ℝ)

/-- Realize any payoff bounded by full branching minus the mark penalty.
The first-cover injection is independent of the particular witnesses. -/
theorem repair_payoff {r : V} {B : ℕ} {y : Col V → ℝ} (conn : G.Connected)
    (hn : 2 ≤ Fintype.card V) (feas : Feasible (columns G r B) r B y)
    (pay : List (Col V) → ℝ)
    (bound : let S := support (columns G r B) y
             ∀ l, pay l ≤ 1 + (∑ v, realizedBranching S v l) -
               2 * ∑ v ∈ ({r}ᶜ : Finset V), mark S v l) :
    ∃ T ∈ trees G, mean y (support (columns G r B) y) pay ≤ (leaves T).card := by
  classical
  let S := support (columns G r B) y
  let O := ({r}ᶜ : Finset V)
  obtain ⟨l,_,full,mean_le,o,root,cov,parent,T,ht,_,repair⟩ := attainable_repair hn conn feas pay
  change l.toFinset = S at full
  have listed (k : Fin l.length) : l.get k ∈ S := by rw [← full]; exact List.mem_toFinset.mpr (List.get_mem ..)
  have inCov (k : Fin l.length) (v) : l.get k ∈ covers S v ↔ o.covers k v := by
    simp only [covers,mem_filter,listed,true_and,cov]
  let C := fun e : V × V => covers S e.1
  let win := fun (v : V) (c : Col V) => winners C c (c.2.filter fun e => e.2 = v) l
  have realized (v : V) (c : Col V) (hc : c ∈ S) (e) (he : e ∈ win v c) :
      e.1 ∈ o.children v ∧ l.get (o.first e.1) = c ∧ e.2 = v := by
    obtain ⟨within,won'⟩ := mem_filter.mp he
    obtain ⟨edge,parEq⟩ := mem_filter.mp within
    have leg := (mem_columns.mp (mem_filter.mp hc).1).1
    have nr : e.1 ≠ r := fun eq => leg.2.1 (eq ▸ mem_image_of_mem Prod.fst edge)
    have eq := (won_at_first C c e l (o.first e.1)
      ((inCov _ _).mpr (o.covered _ nr))
      (fun k hk h => (not_le_of_gt hk) (o.earliest _ k nr ((inCov _ _).mp h)))).mp won'
    have ep := parent _ _ (o.covered _ nr)
    rw [eq] at ep
    have same := leg.2.2.2.1 _ _ _ ep edge
    refine ⟨mem_filter.mpr ⟨by simpa [O] using nr,?_⟩,eq,parEq⟩
    exact same.trans parEq
  have per (v : V) : (∑ c ∈ S, (win v c).card)-1 ≤ (o.children v).card-1 := by
    apply Nat.sub_le_sub_right
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun a => a.2.1)
    · intro a ha
      obtain ⟨hc,he⟩ := mem_sigma.mp ha; exact (realized v _ hc _ he).1
    · intro ⟨c,e⟩ h ⟨b,f⟩ h' eq
      obtain ⟨hc,he⟩ := mem_sigma.mp h
      obtain ⟨hb,hf⟩ := mem_sigma.mp h'
      change e.1 = f.1 at eq
      obtain ⟨_,cEq,ev⟩ := realized v c hc e he
      obtain ⟨_,bEq,fv⟩ := realized v b hb f hf
      rw [eq,bEq] at cEq
      subst c
      cases Prod.ext eq (ev.trans fv.symm)
      rfl
  have wBound : (∑ v, realizedBranching S v l) ≤ ((∑ v, ((o.children v).card-1) : ℕ) : ℝ) := by
    unfold realizedBranching
    exact_mod_cast (sum_le_sum (s := univ) (fun v _ => per v))
  have markBound (v) (hv : v ∈ O) :
      (if v ∈ o.marks then (1:ℝ) else 0) ≤ mark S v l := by
    let A := roots S v ∪ covers S v
    let hits := univ.filter fun k : Fin l.length => l.get k ∈ A
    have nr : v ≠ r := by simpa [O] using hv
    have ne : hits.Nonempty := ⟨o.first v,mem_filter.mpr ⟨mem_univ _,
      mem_union_right _ ((inCov _ _).mpr (o.covered _ nr))⟩⟩
    let k := hits.min' ne
    have hit : l.get k ∈ A := (mem_filter.mp (hits.min'_mem ne)).2
    have eq (c) := gate_at_first A c l k hit (fun i hi h =>
      (not_le_of_gt hi) (hits.min'_le _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
    change _ ≤ ∑ c ∈ roots S v, gate A c (fun _ => 1) l
    simp_rw [eq]
    by_cases marked : v ∈ o.marks
    · obtain ⟨_,j,lt,rt⟩ := (mem_filter.mp marked).2
      have jr : l.get j ∈ roots S v := mem_filter.mpr ⟨listed j,(root j).symm.trans rt⟩
      have early := hits.min'_le j (mem_filter.mpr ⟨mem_univ _,mem_union_left _ jr⟩)
      have no : l.get k ∉ covers S v := fun h =>
        (not_le_of_gt (early.trans_lt lt)) (o.earliest _ k nr ((inCov _ _).mp h))
      have kr : l.get k ∈ roots S v := (mem_union.mp hit).resolve_right no
      simp only [List.get_eq_getElem] at kr
      simp [marked,kr]
    · simp [marked]; positivity
  have marks : (o.marks.card : ℝ) ≤ ∑ v ∈ O, mark S v l := by
    have hs := sum_le_sum markBound
    have sub : o.marks ⊆ O := fun v hv => by simpa [O] using (mem_filter.mp hv).2.1
    have eq : O.filter (fun v => v ∈ o.marks) = o.marks := by
      ext v; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    simpa only [sum_boole,eq] using hs
  have rr : (1:ℝ)+((∑ v, ((o.children v).card-1) : ℕ):ℝ) ≤
      (leaves T).card + 2*(o.marks.card : ℝ) := by exact_mod_cast repair
  refine ⟨T,ht,mean_le.trans ((bound l).trans ?_)⟩
  change 1+(∑ v, realizedBranching S v l)-2*∑ v ∈ O,mark S v l ≤ _
  linarith only [rr,wBound,marks]

theorem harmonic_tree {r : V} {B : ℕ} {y : Col V → ℝ} (conn : G.Connected)
    (hn : 2 ≤ Fintype.card V) (feas : Feasible (columns G r B) r B y) :
    let D := columns G r B; let S := support D y
    ∃ T ∈ trees G,
      1 + (∑ v : V, ∑ c ∈ S, y c*((fan c v : ℝ)-harmonic (fan c v))) -
        2*total D y (away r) ≤ (leaves T).card := by
  intro D S
  let pay := fun l => 1 + withinScore S l - 2*∑ v ∈ ({r}ᶜ : Finset V), mark S v l
  have h (l) : withinScore S l ≤ ∑ v, realizedBranching S v l := by
    unfold withinScore realizedBranching
    refine sum_le_sum fun v _ => ?_
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (surplusSum S (fun c => (winners (fun e : V × V => covers S e.1)
      c (c.2.filter fun e => e.2 = v) l).card))
  obtain ⟨T,ht,le⟩ := repair_payoff conn hn feas pay (fun l =>
    sub_le_sub (add_le_add le_rfl (h l)) le_rfl)
  exact ⟨T,ht,(net_harmonic feas).trans le⟩

/-- Both certified bounds use one and the same maximizing LP vector.
The objective lower bound is *not* substituted for the harmonic payoff. -/
theorem optimal_lp_and_tree (conn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {B : ℕ} (hB : 0 < B) :
    ∃ Topt ∈ trees G, (leaves Topt).card = optLeaf G ∧ ∃ r : V, ∃ y,
      let D := columns G r B; let S := support D y
      Feasible D r B y ∧ (∀ q, Feasible D r B q → ordinary r D q ≤ ordinary r D y) ∧
      (2/3 : ℝ)*optLeaf G + 2/9 + (branchExcess Topt : ℝ)/1800 -
        2*(Topt.card : ℝ)/B ≤ ordinary r D y ∧
      ∃ Tout ∈ trees G,
        1 + (∑ v : V, ∑ c ∈ S, y c*((fan c v : ℝ)-harmonic (fan c v))) -
          2*total D y (away r) ≤ (leaves Tout).card := by
  obtain ⟨T,ht,eq,r,y,fy,best,lower⟩ := attained_opt_comparison conn hn hB
  exact ⟨T,ht,eq,r,y,fy,best,lower,harmonic_tree conn (by omega) fy⟩

end PieceLP
end
end MWISTMLST.Upgrade.Leaf
