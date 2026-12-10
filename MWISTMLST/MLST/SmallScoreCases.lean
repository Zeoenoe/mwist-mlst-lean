module

public import MWISTMLST.MLST.CrossClasses
public import MWISTMLST.MLST.ThreeClockValue
public import MWISTMLST.MLST.LocalFour
import Mathlib.Tactic

/-! # Combining within-piece estimates with the actual witness score -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
variable {y : Piece G r B → ℝ} {θ : V → ℝ} {f : Piece G r B} {v : V} {J : Finset V}
local notation "F" => positivePieces y
local notation "A" => commonAt y F v J
local notation "T" => oneMissAt y F v J
local notation "D" => activeMass y v
local notation "W" => withinScore y F f J

private theorem common_le_pair (h : PieceFeasible y θ) {i j : V} (hi : i ∈ J) (hj : j ∈ J) :
    A ≤ overlapAt y F i j := by
  apply gateMass_mono _ (fun g _ => h.nonneg g)
  intro g hg
  obtain ⟨hg,sub⟩ := mem_filter.mp hg
  have hs := (mem_filter.mp hg).1
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨hs,sub hi⟩,mem_filter.mpr ⟨hs,sub hj⟩⟩

private theorem common_oneMiss_le_active (h : PieceFeasible y θ) :
    A + ∑ j ∈ J, T j ≤ D := by
  have part := miss_mass_partition y F v J
  rw [active_gate_mass h v] at part
  have hm : 0 ≤ gateMass y (manyMissGate F v J) := sum_nonneg (fun g _ => h.nonneg g)
  linarith only [hm,part]

/-- The explicit three-child inequalities applied at a feasible piece cover. -/
theorem score_three_of_within (h : PieceFeasible y θ) (h0 : 0 < D) (h1 : D < 1)
    (hf : f ∈ activePieces F v) (hJ : J ⊆ f.children v) (card : J.card = 3)
    (pair : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → localP3 A (overlapAt y F i j) ≤ W)
    (single : ∀ e : Fin 3 ≃ ↥J, localWithin3 A (fun i => T (e i)) ≤ W) :
    5/3 ≤ normalizedScore y F v f J + 1/(9*D) := by
  classical
  obtain ⟨i,hi,j,hj,ne,big⟩ := exists_max_overlap y F J (by omega)
  let b := overlapAt y F i j
  have small₁ : b ≤ 1 := (overlapAt_bounds h
    (i := i) (j := j) (fun eq => f.no_root
      ((congrArg (fun w => w ∈ f.covered) eq).mp (mem_filter.mp (hJ hi)).1))).2
  have ca : 0 ≤ A := commonAt_nonneg h F v J
  have ab : A ≤ b := common_le_pair h hi hj
  have tot := common_oneMiss_le_active (v := v) (J := J) h
  have ts := sum_nonneg (s := J) (fun k _ => oneMissAt_nonneg h F v J k)
  by_cases large : 1/2 ≤ b
  · apply local_three_large h0 h1.le ca (by linarith) ab small₁ large
    exact add_le_add (pair i hi j hj ne) (crossScore_single h hf hJ)
  · let e := (Fintype.equivFinOfCardEq (α := ↥J) (by simpa using card)).symm
    have hi2 (u) (hu : u ∈ J) (w) (hw : w ∈ J) (ne' : u ≠ w) :
        overlapAt y F u w ≤ 1/2 := (big u hu w hw ne').trans (le_of_not_ge large)
    have cm := common_oneMiss_sum_le (v := v) h (by omega : 3 ≤ J.card) hi2
    rw [card] at cm
    norm_num at cm
    have tr := three_cross y h hf hJ hi2 (ab.trans (le_of_not_ge large))
    have sums := sum_three_children J e T
    dsimp only at tr
    rw [sums] at cm tot tr
    have tr' : localCross3 A D (fun i => T (e i)) ≤ crossScore y F v f J := by
      dsimp only [localCross3]
      rw [← sum_three_children J e (fun i => T i/(2+(D-A-∑ j : Fin 3, T (e j))+T i))]
      exact tr
    exact local_three_small h0 h1.le ca (fun k => oneMissAt_nonneg h F v J (e k)) tot cm
      (add_le_add (single e) tr')

/-- The four-child convex combination uses the same maximum-overlap pair
that supplies the two-witness bound. -/
theorem score_four_of_within (h : PieceFeasible y θ) (h0 : 0 < D) (h1 : D < 1)
    (hf : f ∈ activePieces F v) (hJ : J ⊆ f.children v) (card : J.card = 4)
    (pair : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → localP4 A (overlapAt y F i j) ≤ W)
    (single : localH4 A (∑ i ∈ J, T i) ≤ W) :
    22/9 ≤ normalizedScore y F v f J + 1/(9*D) := by
  classical
  obtain ⟨i,hi,j,hj,ne,big⟩ := exists_max_overlap y F J (by omega)
  have hb : overlapAt y F i j ≤ 1 := (overlapAt_bounds h
    (i := i) (j := j) (fun eq => f.no_root
      ((congrArg (fun w => w ∈ f.covered) eq).mp (mem_filter.mp (hJ hi)).1))).2
  apply local_four h0 h1.le (commonAt_nonneg h F v J)
    (sum_nonneg fun k _ => oneMissAt_nonneg h F v J k) (common_oneMiss_le_active h)
    (common_le_pair h hi hj) hb single (pair i hi j hj ne)
  exact add_le_add le_rfl (four_cross y h hf hJ big hb)

end
end MWISTMLST.MLST
