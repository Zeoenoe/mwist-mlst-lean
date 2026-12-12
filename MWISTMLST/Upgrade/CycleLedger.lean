module

public import MWISTMLST.Upgrade.Completion
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset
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

/-- The two LP comparisons use the same cycle records and the same
comparison-tree counts. No final cycle inequality is a field. -/
structure CycleData (s : ℕ) (Klow u t L : ℝ) where
  row : Fin s → Record
  y : ℝ
  witness : ℝ
  branches : ℝ
  child : ℝ
  coreBonus : ℝ
  nonneg : 0 ≤ t
  away : y ≤ t
  lost : (∑ i, (row i).twos) ≤ u
  exterior : Klow - 2 - (∑ i, (row i).cost) ≤ branches
  childSum : (∑ i, (row i).ports) - 2 ≤ child
  parity : (∑ i, (row i).flag .good) - 1 - t ≤ witness
  contracted : 1+(s:ℝ)+2/3*branches+child/9+witness/2-4*y ≤ L
  cyclePrice : (∑ i, ((row i).len/2-((row i).b:ℝ)-(row i).len/150))-u-1 ≤ coreBonus
  priced : 2/3*Klow+price*coreBonus-3*t ≤ L

theorem CycleData.gains {Klow u t L : ℝ} (a : CycleData s Klow u t L) :
    ∃ e j : ℝ, 0 ≤ j ∧ price*(e+j/2-4*(1/150)*s-u-1)-3*t ≤ L-2/3*Klow ∧
      s/6-(19/18)*e-(7/18)*j-u/9-2-5*t ≤ L-2/3*Klow := by
  refine ⟨∑ i, (a.row i).flag .bad,∑ i, (a.row i).flag .triangle,
    sum_nonneg (fun i _ => by unfold Record.flag; split <;> norm_num),?_,?_⟩
  · have h := sum_le_sum (s := univ) (fun i _ => (a.row i).local_price)
    rw [sum_sub_distrib,sum_add_distrib,← sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have priced := a.priced
    unfold price at *
    linarith only [h,a.cyclePrice,priced]
  · have h := sum_le_sum (s := univ) (fun i _ => (a.row i).local_port)
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_div,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    linarith only [h,a.lost,a.exterior,a.childSum,a.parity,a.contracted,a.away,a.nonneg]

end
end MWISTMLST.Upgrade.Leaf.PieceLP
