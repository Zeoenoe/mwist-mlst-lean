module

public import MWISTMLST.MLST.LocalScoreBasic
import Mathlib.Tactic

/-! # Common clocks, one-miss clocks and two-miss witnesses (Section 7) -/

@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section

theorem gateMass_mono {X : Type*} {y : X → ℝ} {A B : Finset X} (hs : A ⊆ B)
    (hy : ∀ x ∈ B, 0 ≤ y x) : gateMass y A ≤ gateMass y B :=
  sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => hy i hi)

theorem gateMass_union_add_inter {X : Type*} [DecidableEq X] (y : X → ℝ) (A B : Finset X) :
    gateMass y (A ∪ B) + gateMass y (A ∩ B) = gateMass y A + gateMass y B :=
  sum_union_inter

theorem gateMass_union_le {X : Type*} [DecidableEq X] {y : X → ℝ} (hy : ∀ x, 0 ≤ y x)
    (A B : Finset X) : gateMass y (A ∪ B) ≤ gateMass y A + gateMass y B := by
  have h := gateMass_union_add_inter y A B
  have : 0 ≤ gateMass y (A ∩ B) := sum_nonneg fun x _ => hy x
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

def manyMissGate (S : Finset P) (v : V) (J : Finset V) :=
  (activePieces S v).filter (fun g => 2 ≤ (J \ g.covered).card)

def missGate (S : Finset P) (v : V) (i : V) :=
  (activePieces S v).filter (fun g => i ∉ g.covered)

theorem active_gate_mass {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ) (v : V) :
    gateMass y (activePieces (positivePieces y) v) = activeMass y v := by
  classical
  simp only [gateMass,activePieces,positivePieces,activeMass,sum_filter]
  apply sum_congr rfl
  intro f _
  by_cases h : 0 < y f
  · simp [h]
  · simp [le_antisymm (le_of_not_gt h) (hf.nonneg f)]

theorem cover_gate_mass {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ) {i : V}
    (hi : i ≠ r) : gateMass y (covering (positivePieces y) i) = 1 :=
  (sum_positive_cover hf i).trans (hf.coverage i hi)

theorem commonAt_nonneg {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    (S : Finset P) (v : V) (J : Finset V) : 0 ≤ commonAt y S v J :=
  sum_nonneg fun f _ => hf.nonneg f

theorem oneMissAt_nonneg {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    (S : Finset P) (v : V) (J : Finset V) (i : V) : 0 ≤ oneMissAt y S v J i :=
  sum_nonneg fun f _ => hf.nonneg f

omit [Fintype V] in
/-- Counting by the unique missing child gives a disjoint partition of the active mass. -/
theorem miss_mass_partition (y : P → ℝ) (S : Finset P) (v : V) (J : Finset V) :
    commonAt y S v J + (∑ i ∈ J, oneMissAt y S v J i) + gateMass y (manyMissGate S v J) =
      gateMass y (activePieces S v) := by
  classical
  simp only [commonAt,oneMissAt,manyMissGate,gateMass,sum_filter]
  rw [sum_comm (s := J),← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  by_cases hem : J \ g.covered = ∅
  · have hsub := sdiff_eq_empty_iff_subset.mp hem
    simp [hem,hsub]
  have hsub := mt sdiff_eq_empty_iff_subset.mpr hem
  by_cases h : (J \ g.covered).card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    have hm : i ∈ J := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).1
    simp [hsub,hi,hm]
  · have htwo : 2 ≤ (J \ g.covered).card := by
      have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hem)
      omega
    have hall (i : V) : ¬ J \ g.covered = {i} := fun hh => h (by simp [hh])
    simp [hsub,hall,htwo]

theorem miss_gate_le {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ) (S : Finset P)
    (v : V) {J : Finset V} {i : V} (hi : i ∈ J) :
    gateMass y (missGate S v i) ≤ gateMass y (manyMissGate S v J) + oneMissAt y S v J i := by
  classical
  let A := (activePieces S v).filter (fun g => J \ g.covered = {i})
  have sub : missGate S v i ⊆ manyMissGate S v J ∪ A := by
    intro g hg
    obtain ⟨hg,hno⟩ := mem_filter.mp hg
    have hm := mem_sdiff.mpr ⟨hi,hno⟩
    by_cases h : 2 ≤ (J \ g.covered).card
    · exact mem_union_left _ (mem_filter.mpr ⟨hg,h⟩)
    · have hc : (J \ g.covered).card = 1 := by
        have := card_pos.mpr (show (J \ g.covered).Nonempty from ⟨i,hm⟩)
        omega
      obtain ⟨z,hz⟩ := card_eq_one.mp hc
      have he : i = z := mem_singleton.mp (hz ▸ hm)
      exact mem_union_right _ (mem_filter.mpr ⟨hg,he ▸ hz⟩)
  exact (gateMass_mono sub (fun g _ => hf.nonneg g)).trans (gateMass_union_le hf.nonneg ..)

theorem active_minus_common {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    (v : V) (J : Finset V) :
    gateMass y ((activePieces (positivePieces y) v).filter (fun g => ¬ J ⊆ g.covered)) =
      activeMass y v - commonAt y (positivePieces y) v J := by
  classical
  rw [← active_gate_mass hf]
  unfold commonAt gateMass
  linarith [sum_filter_add_sum_filter_not (activePieces (positivePieces y) v)
    (fun g => J ⊆ g.covered) y]

end
end MWISTMLST.MLST
