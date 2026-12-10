module

public import MWISTMLST.Upgrade.PieceRace
public import MWISTMLST.Upgrade.PieceComparison
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
open Finset
noncomputable section
namespace PieceRace
variable {I J : Type*} [DecidableEq I]

theorem mean_sum (w : I → ℝ) (S : Finset I) (pos : ∀ i ∈ S, 0 < w i)
    (J' : Finset J) (f : J → List I → ℝ) :
    mean w S (fun l => ∑ j ∈ J', f j l) = ∑ j ∈ J', mean w S (f j) := by
  classical
  induction J' using Finset.induction_on with
  | empty => simp [mean_const w S pos]
  | insert j J' hj ih => simp only [sum_insert hj]; rw [mean_add,ih]
end PieceRace

namespace PieceLP
open PieceRace
variable {V : Type*} [Fintype V] [DecidableEq V]

def support (D : Finset (Col V)) (y : Col V → ℝ) := D.filter fun c => 0 < y c
def covers (S : Finset (Col V)) (u : V) := S.filter fun c => u ∈ tails c
def roots (S : Finset (Col V)) (v : V) := S.filter fun c => c.1 = v

theorem cover_mass {D : Finset (Col V)} {y : Col V → ℝ} {r : V} {B : ℕ}
    (feas : Feasible D r B y) {u : V} (nr : u ≠ r) :
    ∑ c ∈ covers (support D y) u, y c = 1 := by
  rw [← feas.cover u nr]
  simp only [covers,support,sum_filter,total]
  exact sum_congr rfl fun c hc => by
    by_cases h : 0 < y c
    · by_cases hv : u ∈ tails c <;> simp [h,hv]
    · have hz := (feas.pos c hc).antisymm' (le_of_not_gt h)
      simp [hz]

def firstClaim (S : Finset (Col V)) (u : V) (c : Col V) :=
  gate (covers S u) c (fun _ => 1)

theorem firstClaim_mean {D : Finset (Col V)} {y : Col V → ℝ} {r u : V} {B : ℕ}
    (feas : Feasible D r B y) (nr : u ≠ r) {c : Col V} (hc : c ∈ support D y)
    (hu : u ∈ tails c) :
    mean y (support D y) (firstClaim (support D y) u c) = y c := by
  rw [firstClaim, first_probability y _ (covers (support D y) u) (mem_filter.mpr ⟨hc,hu⟩)
    (filter_subset _ _) (fun j hj => (mem_filter.mp hj).2), cover_mass feas nr,div_one]

/-- Count the children assigned to v by their first covering piece. -/
def assigned (S : Finset (Col V)) (v : V) (l : List (Col V)) : ℝ :=
  ∑ c ∈ S, ∑ e ∈ c.2.filter (fun e => e.2 = v), firstClaim S e.1 c l

theorem assigned_mean {G : SimpleGraph V} {r v : V} {B : ℕ} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) :
    let D := columns G r B; let S := support D y
    mean y S (assigned S v) = total D y (fun c => fan c v) := by
  classical
  intro D S
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  unfold assigned
  rw [mean_sum _ _ pos]
  have per (c : Col V) (hc : c ∈ S) :
      mean y S (fun l => ∑ e ∈ c.2.filter (fun e => e.2 = v), firstClaim S e.1 c l) =
        y c * fan c v := by
    rw [mean_sum _ _ pos]
    have leg := (mem_columns.mp (mem_filter.mp hc).1).1
    have eq (e) (he : e ∈ c.2.filter (fun e => e.2 = v)) :
        mean y S (firstClaim S e.1 c) = y c := by
      have hu : e.1 ∈ tails c := mem_image_of_mem _ (mem_filter.mp he).1
      exact firstClaim_mean feas (fun h => leg.2.1 (h ▸ hu)) hc hu
    rw [sum_congr rfl eq]
    simp [fan,mul_comm]
  rw [sum_congr rfl per]
  simp only [S,support,sum_filter,total]
  exact sum_congr rfl fun c hc => by
    by_cases h : 0 < y c
    · simp [h]
    · simp [(feas.pos c hc).antisymm' (le_of_not_gt h)]

/-- A nonroot vertex is marked if a piece rooted there precedes every
piece covering the vertex. The alternatives have distinct first pieces. -/
def mark (S : Finset (Col V)) (v : V) (l : List (Col V)) : ℝ :=
  ∑ c ∈ roots S v, gate (roots S v ∪ covers S v) c (fun _ => 1) l

theorem mark_mean {G : SimpleGraph V} {r v : V} {B : ℕ} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) (nr : v ≠ r) :
    let S := support (columns G r B) y; let mass := ∑ c ∈ roots S v, y c
    mean y S (mark S v) = mass/(mass+1) := by
  classical
  intro S mass
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  have dis : Disjoint (roots S v) (covers S v) := by
    apply disjoint_left.mpr
    intro c h k
    obtain ⟨hc,eq⟩ := mem_filter.mp h
    have legal := (mem_columns.mp (mem_filter.mp hc).1).1
    exact legal.2.2.1 (eq ▸ (mem_filter.mp k).2)
  have unionMass : ∑ c ∈ roots S v ∪ covers S v, y c = mass+1 := by
    rw [sum_union dis,cover_mass feas nr]
  unfold mark
  rw [mean_sum _ _ pos]
  have h (c) (hc : c ∈ roots S v) :=
    first_probability y S _ (mem_union_left (covers S v) hc)
      (union_subset (filter_subset _ _) (filter_subset _ _)) pos
  rw [sum_congr rfl h,unionMass,sum_div]

end PieceLP
end
end MWISTMLST.Upgrade.Leaf
