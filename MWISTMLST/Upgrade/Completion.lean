module

public import MWISTMLST.Upgrade.StarSystem
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def excess (U : Finset (Sym2 V)) (D : Finset V) := ∑ v ∈ D, (degree U v - 2)

/-- Data still required from the component construction. The per-component
estimate refers to *completed* graphs, not to the input graph. -/
structure Completion (P : StarSystem G) (T U : Finset (Sym2 V)) (s : ℕ) where
  hit : ℕ
  removed : ℕ
  initial : ℕ
  c : ℕ
  part : Fin c → Finset V
  attached : Fin c → ℕ
  completedLeaves : Fin c → ℕ
  inGadget : (i : Fin c) → Fin (attached i) → ℕ
  twos : (i : Fin c) → Fin (attached i) → ℕ
  threes : (i : Fin c) → Fin (attached i) → ℕ
  cover : (∑ i, (part i).card) + P.X.card = (coreSet G).card
  disjoint : ∀ v, {i | v ∈ part i}.Subsingleton
  count : c ≤ 1 + P.N.card
  small : hit ≤ P.N.card + 2*(lowLeaves G T).card + 8*s
  charge : removed ≤ 3*hit
  deficit : initial ≤ 2*(lowLeaves G T).card + 3*P.N.card
  account : ∑ i, attached i = initial + 2*removed
  vertices : ∀ i j, inGadget i j + twos i j + threes i j = 11
  degrees : ∀ i j, inGadget i j + 2*twos i j + 3*threes i j = 21
  completed : ∀ i, 2*((part i).card + 11*attached i)+4 ≤ 5*completedLeaves i
  transfer : ∀ i, 2 ≤ (part i).card →
    completedLeaves i ≤ 2 + excess U (part i) + ∑ j, inGadget i j

theorem Completion.component {P : StarSystem G} {T U : Finset (Sym2 V)} {s : ℕ}
    (a : Completion P T U s) (i : Fin a.c) :
    2*(a.part i).card ≤ 5*excess U (a.part i) + 8*a.attached i + 10 := by
  by_cases h : 2 ≤ (a.part i).card
  · have total := sum_le_sum (s := univ) fun j _ =>
      attachmentLeaves (a.vertices i j) (a.degrees i j)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
    have := a.transfer i h
    have := a.completed i
    omega
  · omega

theorem Completion.bound {P : StarSystem G} {T U : Finset (Sym2 V)} {s : ℕ}
    (a : Completion P T U s) (hu : U ∈ trees G) (hn : 2 ≤ Fintype.card V) :
    (2:ℝ)/5*((coreSet G).card-(P.X.card:ℝ)) -
      8/5*(14*((lowLeaves G T).card:ℝ)+9*P.N.card+48*s)-2*(1+(P.N.card:ℝ))
      ≤ (leaves U).card := by
  have le : ∑ i, excess U (a.part i) ≤ ∑ v, (degree U v - 2) := by
    have eq (i : Fin a.c) : excess U (a.part i) =
        ∑ v, if v ∈ a.part i then degree U v - 2 else 0 := by
      rw [← sum_filter]
      simp [excess]
    simp_rw [eq]
    rw [sum_comm]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_filter,sum_const,smul_eq_mul]
    have one : (univ.filter fun i => v ∈ a.part i).card ≤ 1 :=
      card_le_one.mpr (fun i hi j hj => a.disjoint v (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    exact (Nat.mul_le_mul_right _ one).trans (by simp)
  have total := sum_le_sum (s := univ) fun i _ => a.component i
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
  have cnt := a.count
  have cv := a.cover
  have defic := a.deficit
  have ch := a.charge
  have hit := a.small
  have eq := a.account
  have tree := leaf_count_eq_two_add_sum_excess hu hn
  have nat : 2*(coreSet G).card ≤ 2*P.X.card +
      8*(14*(lowLeaves G T).card+9*P.N.card+48*s)+10*(1+P.N.card)+5*(leaves U).card := by omega
  have real : (2:ℝ)*(coreSet G).card ≤ 2*(P.X.card:ℝ) +
      8*(14*((lowLeaves G T).card:ℝ)+9*P.N.card+48*s)+10*(1+(P.N.card:ℝ))+5*(leaves U).card :=
    by exact_mod_cast nat
  linarith only [real]

end
end MWISTMLST.Upgrade.Leaf.PieceLP
