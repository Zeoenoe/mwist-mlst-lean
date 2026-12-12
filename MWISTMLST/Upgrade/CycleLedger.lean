module

public import MWISTMLST.Upgrade.Completion
public import MWISTMLST.Upgrade.PriceComparison
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace Classical
noncomputable section

inductive Kind where
  | good | bad | triangle
  deriving DecidableEq

/-- Counts after the exchanges at a single cycle. -/
structure Record where
  kind : Kind
  b : ℕ
  a : ℕ
  d : ℕ
  good : kind = .good → b = 2 ∧ a = 0 ∧ 2 ≤ d
  bad : kind = .bad → (b = 0 ∨ b = 1) ∧ a ≤ 3 ∧ (b = 1 → a ≤ 1) ∧ d+a ≤ 4
  tri : kind = .triangle → (b = 0 ∨ b = 1) ∧ a ≤ 2 ∧ (b = 1 → a = 0) ∧ d+a ≤ 3

def Record.flag (r : Record) (k : Kind) : ℝ := if r.kind = k then 1 else 0
def Record.cost (r : Record) : ℝ := (r.b:ℝ)+r.a
def Record.ports (r : Record) : ℝ := 2-(r.d:ℝ)
def Record.twos (r : Record) : ℝ := if r.kind = .good then (r.d:ℝ)-2 else 0
def Record.len (r : Record) : ℝ := if r.kind = .triangle then 3 else 4

theorem Record.local_port (r : Record) :
    1-2/3*r.cost+r.ports/9+r.flag .good/2 ≥
      1/6-19/18*r.flag .bad-7/18*r.flag .triangle-r.twos/9 := by
  cases h : r.kind with
  | good =>
    obtain ⟨b,a,_⟩ := r.good h
    norm_num [cost,ports,flag,twos,h,b,a]; linarith
  | bad =>
    obtain ⟨b,a,ba,d⟩ := r.bad h
    have p := badSquareCharge b a ba d
    norm_num [cost,ports,flag,twos,h]; linarith
  | triangle =>
    obtain ⟨b,a,ba,d⟩ := r.tri h
    have p := triangleCharge b a ba d
    norm_num [cost,ports,flag,twos,h]; linarith

theorem Record.local_price (r : Record) :
    r.flag .bad + r.flag .triangle/2 - 4*(1/150) ≤
      r.len/2 - (r.b:ℝ) - r.len/150 := by
  cases h : r.kind with
  | good => norm_num [len,flag,h,(r.good h).1]
  | bad => rcases (r.bad h).1 with b|b <;> norm_num [len,flag,h,b]
  | triangle => rcases (r.tri h).1 with b|b <;> norm_num [len,flag,h,b]

variable {s : ℕ}

/-- The price run on the simple core. Its cycles are disjoint vertex
sets; branch counts refer to this very comparison tree. -/
structure PriceInstance (row : Fin s → Record) (Klow u t L : ℝ) where
  n : ℕ
  Q : SimpleGraph (Fin n)
  hn : 2 ≤ Fintype.card (Fin n)
  size : (Fintype.card (Fin n):ℝ)/budget ≤ t
  T : Finset (Sym2 (Fin n))
  tree : T ∈ trees Q
  retained : Klow ≤ (leaves T).card
  r : Fin n
  root : 2 ≤ degree T r
  cycle : Fin s → Finset (Fin n)
  separate : (↑(univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint cycle
  length : ∀ i, ((cycle i).card:ℝ) = (row i).len
  cubic : ∀ v ∈ univ.biUnion cycle, Q.degree v = 3
  branches : ∀ i, ((cycle i).filter (fun v => degree T v = 3)).card = (row i).b
  twos : (((univ.biUnion cycle).filter (fun v => degree T v = 2)).card:ℝ) ≤ u
  y : Col (Fin n) → ℝ
  feasible : Feasible (columns Q r cap) r cap y
  best : ∀ q, Feasible (columns Q r cap) r cap q →
    priced Q r cap (univ.biUnion cycle) q ≤ priced Q r cap (univ.biUnion cycle) y
  U : Finset (Sym2 (Fin n))
  output : U ∈ trees Q
  repair : let S := support (columns Q r cap) y
           mean y S (realizedScore r S) ≤ (leaves U).card
  lift : ((leaves U).card:ℝ) ≤ L

theorem PriceInstance.bound {row : Fin s → Record} {Klow u t L : ℝ}
    (a : PriceInstance row Klow u t L) :
    2/3*Klow + price*((∑ i, ((row i).len/2-((row i).b:ℝ)-(row i).len/150))-u-1)-3*t ≤ L := by
  let P := univ.biUnion a.cycle
  have size : (P.card:ℝ) = ∑ i, (row i).len := by
    unfold P
    rw [card_biUnion a.separate,Nat.cast_sum]
    exact sum_congr rfl fun i _ => a.length i
  let b := fun i => (a.cycle i).filter (fun v => degree a.T v = 3)
  have sub : P \ leaves a.T ⊆ (univ.biUnion b) ∪ P.filter (fun v => degree a.T v = 2) := by
    intro v hv
    obtain ⟨h,hl⟩ := mem_sdiff.mp hv
    have le : degree a.T v ≤ degree (edges a.Q) v :=
      card_le_card (filter_subset_filter _ (tree_subset a.tree))
    rw [degree_edges,a.cubic v h] at le
    have pos := tree_degree_pos a.tree a.hn v
    simp only [leaves,mem_filter,mem_univ,true_and] at hl
    by_cases two : degree a.T v = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨h,two⟩)
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp h
    exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hv,by omega⟩⟩)
  have inside : ((P \ leaves a.T).card:ℝ) ≤ (∑ i, ((row i).b:ℝ)) + u := by
    have h := (card_le_card sub).trans (card_union_le _ _)
    have j : (univ.biUnion b).card ≤ ∑ i, (row i).b :=
      (card_biUnion_le).trans_eq (sum_congr rfl fun i _ => a.branches i)
    refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
    rw [Nat.cast_add,← Nat.cast_sum]
    exact add_le_add (Nat.cast_le.mpr j) a.twos
  obtain ⟨q,fq,lo⟩ := priced_comparison a.tree a.hn a.root (by decide : 0 < cap) a.cubic
  have upper := lo.trans ((a.best q fq).trans
    ((priced_expected a.feasible a.cubic).trans (a.repair.trans a.lift)))
  rw [cap_eq,size] at upper
  have time : (a.T.card:ℝ)/budget ≤ t := by
    rw [tree_card a.tree]
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
      (by norm_num [budget])) a.size
  have tn := le_trans (by unfold budget; positivity : (0:ℝ) ≤ (a.T.card:ℝ)/budget) time
  rw [sum_sub_distrib,sum_sub_distrib,← sum_div,← sum_div]
  unfold P at inside
  unfold price at *
  linarith only [upper,a.retained,inside,time,tn]

/-- The two LP comparisons use the same cycle records and the same
comparison-tree counts. No final cycle inequality is a field. -/
structure CycleData (s : ℕ) (Klow u t L : ℝ) where
  row : Fin s → Record
  y : ℝ
  witness : ℝ
  branches : ℝ
  child : ℝ
  nonneg : 0 ≤ t
  away : y ≤ t
  lost : (∑ i, (row i).twos) ≤ u
  exterior : Klow - 2 - (∑ i, (row i).cost) ≤ branches
  childSum : (∑ i, (row i).ports) - 2 ≤ child
  parity : (∑ i, (row i).flag .good) - 1 - t ≤ witness
  contracted : 1+(s:ℝ)+2/3*branches+child/9+witness/2-4*y ≤ L
  run : PriceInstance row Klow u t L

theorem CycleData.gains {Klow u t L : ℝ} (a : CycleData s Klow u t L) :
    ∃ e j : ℝ, 0 ≤ j ∧ price*(e+j/2-4*(1/150)*s-u-1)-3*t ≤ L-2/3*Klow ∧
      s/6-(19/18)*e-(7/18)*j-u/9-2-5*t ≤ L-2/3*Klow := by
  refine ⟨∑ i, (a.row i).flag .bad,∑ i, (a.row i).flag .triangle,
    sum_nonneg (fun i _ => by unfold Record.flag; split <;> norm_num),?_,?_⟩
  · have h := sum_le_sum (s := univ) (fun i _ => (a.row i).local_price)
    rw [sum_sub_distrib,sum_add_distrib,← sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have priced := a.run.bound
    unfold price at *
    linarith only [h,priced]
  · have h := sum_le_sum (s := univ) (fun i _ => (a.row i).local_port)
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_div,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    linarith only [h,a.lost,a.exterior,a.childSum,a.parity,a.contracted,a.away,a.nonneg]

end
end MWISTMLST.Upgrade.Leaf.PieceLP
