module

public import MWISTMLST.MLST.Leaves
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! # Radius-three neighborhoods of degree-two graphs (Lemma 6) -/
@[expose] public section
namespace MWISTMLST
open Finset SimpleGraph

open Classical in
/-- The closed radius-three ball, written as Mathlib's open radius-four
ball in the integer-valued extended graph metric, contains at most seven
vertices. This applies to each component of the residual graph. -/
theorem radius_three_ball_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hd : ∀ v, G.degree v ≤ 2) (r : V) : (G.ball r 4).ncard ≤ 7 := by
  classical
  let forward := fun u v => (G.neighborFinset v).erase u
  have cf {u v} (h : G.Adj u v) : (forward u v).card ≤ 1 := by
    change ((G.neighborFinset v).erase u).card ≤ 1
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr h.symm)]
    have := hd v
    rw [← card_neighborFinset_eq_degree] at this
    omega
  let arm := fun v => insert v ((forward r v).biUnion (fun w => insert w (forward v w)))
  let B := insert r ((G.neighborFinset r).biUnion arm)
  have one {v} (h : G.Adj r v) : v ∈ B :=
    mem_insert_of_mem (mem_biUnion.mpr ⟨v,(G.mem_neighborFinset ..).mpr h,mem_insert_self ..⟩)
  have inArm {v w x} (h : G.Adj r v) (h' : G.Adj v w) (hne : w ≠ r)
      (hx : x ∈ insert w (forward v w)) : x ∈ B :=
    mem_insert_of_mem (mem_biUnion.mpr ⟨v,(G.mem_neighborFinset ..).mpr h,
      mem_insert_of_mem (mem_biUnion.mpr
        ⟨w,mem_erase.mpr ⟨hne,(G.mem_neighborFinset ..).mpr h'⟩,hx⟩)⟩)
  have cover {v : V} (p : G.Walk r v) (hp : p.length ≤ 3) : v ∈ B := by
    cases p with
    | nil => exact mem_insert_self ..
    | @cons _ u _ h q =>
      cases q with
      | nil => exact one h
      | @cons _ w _ h' q =>
        cases q with
        | nil =>
          by_cases he : v = r
          · subst v; exact mem_insert_self ..
          · exact inArm h h' he (mem_insert_self ..)
        | @cons _ t _ h'' q =>
          cases q with
          | nil =>
            by_cases he : w = r
            · subst w; exact one h''
            by_cases he' : v = u
            · subst v; exact one h
            · exact inArm h h' he (mem_insert_of_mem
                (mem_erase.mpr ⟨he',(G.mem_neighborFinset ..).mpr h''⟩))
          | cons => simp [Walk.length_cons] at hp; omega
  have ballSub : G.ball r 4 ⊆ (B : Set V) := by
    intro v hv
    have hvr := SimpleGraph.mem_ball.mp hv
    have hr : G.Reachable v r := SimpleGraph.mem_ball_top.mp ((SimpleGraph.ball_mono le_top) hv)
    obtain ⟨p,he⟩ := hr.exists_walk_length_eq_edist
    apply cover p.reverse
    rw [Walk.length_reverse]
    have hlen : (p.length : ℕ∞) < 4 := by rwa [he]
    have : p.length < 4 := by exact_mod_cast hlen
    omega
  have count {v} (hv : v ∈ G.neighborFinset r) : (arm v).card ≤ 3 := by
    have h := cf ((G.mem_neighborFinset ..).mp hv)
    calc
      _ ≤ ((forward r v).biUnion (fun w => insert w (forward v w))).card + 1 :=
        card_insert_le ..
      _ ≤ (∑ w ∈ forward r v, (insert w (forward v w)).card) + 1 :=
        Nat.add_le_add_right card_biUnion_le _
      _ ≤ (∑ _w ∈ forward r v, 2) + 1 := by
        apply Nat.add_le_add_right
        exact sum_le_sum (fun w hw => (card_insert_le ..).trans (by
          have := cf ((G.mem_neighborFinset ..).mp (mem_erase.mp hw).2)
          omega))
      _ ≤ 3 := by simp; omega
  have final : B.card ≤ 7 := by
    calc
      _ ≤ ((G.neighborFinset r).biUnion arm).card + 1 := card_insert_le ..
      _ ≤ (∑ v ∈ G.neighborFinset r, (arm v).card) + 1 := Nat.add_le_add_right card_biUnion_le _
      _ ≤ (∑ _v ∈ G.neighborFinset r, 3) + 1 :=
        Nat.add_le_add_right (sum_le_sum fun _ hv => count hv) _
      _ ≤ 7 := by have := hd r; simp; omega
  exact (Set.ncard_le_ncard ballSub).trans (by simpa using final)

end MWISTMLST
