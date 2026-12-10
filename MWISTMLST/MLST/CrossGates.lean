module

public import MWISTMLST.MLST.LocalScoreFull
public import MWISTMLST.MLST.WitnessClasses
public import MWISTMLST.MLST.GateAlgebra
import Mathlib.Tactic

/-! # Exact and uniform probabilities for two witness gates (Section 7) -/

@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B
local notation:max "𝓕[" y "]" => positivePieces y
variable {y : Piece G r B → ℝ} {θ : V → ℝ}

def witnessGate (F : Finset P) (v j i : V) := activePieces F v ∪ covering F j ∪ covering F i

omit [Fintype V] in
theorem witnessGate_sub (F : Finset P) (v j i : V) : witnessGate F v j i ⊆ F :=
  union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..)

theorem single_witness_probability (hf : PieceFeasible y θ) {v j i : V} {g f : P}
    (hg : g ∈ activePieces 𝓕[y] v) (hi : f ∈ covering 𝓕[y] i) (hno : i ∉ g.covered) :
    plProb y 𝓕[y] (witnessEvent 𝓕[y] v j i g f) =
      y g * y f / gateMass y (witnessGate 𝓕[y] v j i) := by
  have hnr : i ≠ r := fun e => f.no_root (e ▸ (mem_filter.mp hi).2)
  have hgate : g ∈ witnessGate 𝓕[y] v j i \ covering 𝓕[y] i :=
    mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ hg),fun h => hno (mem_filter.mp h).2⟩
  have h := pl_twoStage (fun a (ha : a ∈ 𝓕[y]) => (mem_filter.mp ha).2)
    (witnessGate_sub 𝓕[y] v j i) subset_union_right hgate hi
  change _ = y g / gateMass y (witnessGate 𝓕[y] v j i) * (y f / gateMass y (covering 𝓕[y] i)) at h
  rw [cover_gate_mass hf hnr,div_one] at h
  exact h.trans (by ring)

theorem double_witness_probability (hf : PieceFeasible y θ) {v j i k : V} {g f : P}
    (hg : g ∈ activePieces 𝓕[y] v) (hi : f ∈ covering 𝓕[y] i) (hk : f ∈ covering 𝓕[y] k)
    (hni : i ∉ g.covered) (hnk : k ∉ g.covered) :
    let A := witnessGate 𝓕[y] v j i
    let B' := witnessGate 𝓕[y] v j k
    plProb y 𝓕[y] (witnessUnion 𝓕[y] v g f (j,{i,k})) / (y g * y f) =
      1 / gateMass y A + 1 / gateMass y B' -
        1 / ((2 - overlapAt y 𝓕[y] i k) * gateMass y (A ∪ B')) := by
  classical
  let A := witnessGate 𝓕[y] v j i
  let D := witnessGate 𝓕[y] v j k
  let H := covering 𝓕[y] i ∪ covering 𝓕[y] k
  have hsv := union_subset (witnessGate_sub 𝓕[y] v j i) (witnessGate_sub 𝓕[y] v j k)
  have hHA : H ⊆ A ∪ D := union_subset_union subset_union_right subset_union_right
  have hmem : g ∈ (A ∪ D) \ H := mem_sdiff.mpr ⟨mem_union_left _
    (mem_union_left _ (mem_union_left _ hg)),fun hh => (mem_union.mp hh).elim
      (fun h => hni (mem_filter.mp h).2) (fun h => hnk (mem_filter.mp h).2)⟩
  have bound := pl_twoStage (fun a (ha : a ∈ 𝓕[y]) => (mem_filter.mp ha).2) hsv hHA hmem
    (mem_union_left _ hi)
  have hp := witness_union_probability y 𝓕[y] 𝓕[y] [] v j i k g f hg hi hk
  simp only [List.nil_append] at hp
  rw [show plProb y 𝓕[y] (fun t => witnessEvent 𝓕[y] v j i g f t) = _ from
    single_witness_probability hf hg hi hni, single_witness_probability hf hg hk hnk] at hp
  change _ = y g * y f / gateMass y A + y g * y f / gateMass y D -
    plProb y 𝓕[y] (fun π => twoStage π (A ∪ D) H g f) at hp
  rw [bound] at hp
  have hm := gateMass_union_add_inter y (covering 𝓕[y] i) (covering 𝓕[y] k)
  rw [cover_gate_mass hf (fun e => f.no_root (e ▸ (mem_filter.mp hi).2)),
    cover_gate_mass hf (fun e => f.no_root (e ▸ (mem_filter.mp hk).2))] at hm
  have hH : gateMass y H = 2 - overlapAt y 𝓕[y] i k := by
    unfold H overlapAt; linarith
  change _ = y g * y f / gateMass y A + y g * y f / gateMass y D -
    y g / gateMass y (A ∪ D) * (y f / gateMass y H) at hp
  rw [hH] at hp
  have pg := (mem_filter.mp (mem_filter.mp hg).1).2
  have pf := (mem_filter.mp (mem_filter.mp hi).1).2
  dsimp only
  apply (div_eq_iff (mul_pos pg pf).ne').mpr
  exact hp.trans (by simp [A,D,div_eq_mul_inv]; ring)

/-- The part of the first gate outside the two covering families consists
only of active pieces missing the proposed witness. -/
theorem witnessGate_mass_le (hf : PieceFeasible y θ) {v j i : V}
    (hj : j ≠ r) (hi : i ≠ r) :
    gateMass y (witnessGate 𝓕[y] v j i) ≤ 2 + gateMass y (missGate 𝓕[y] v i) := by
  have sub : witnessGate 𝓕[y] v j i ⊆
      (covering 𝓕[y] j ∪ covering 𝓕[y] i) ∪ missGate 𝓕[y] v i := by
    rintro g hg
    rcases mem_union.mp hg with hh|hc
    · rcases mem_union.mp hh with ha|hc
      · by_cases h : i ∈ g.covered
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp ha).1,h⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
      · exact mem_union_left _ (mem_union_left _ hc)
    · exact mem_union_left _ (mem_union_right _ hc)
  have h := (gateMass_mono sub fun g _ => hf.nonneg g).trans (gateMass_union_le hf.nonneg ..)
  have h' := gateMass_union_le hf.nonneg (covering 𝓕[y] j) (covering 𝓕[y] i)
  rw [cover_gate_mass hf hj,cover_gate_mass hf hi] at h'
  linarith

theorem double_witness_uniform (hf : PieceFeasible y θ) {v j i k : V} {g f : P}
    (hg : g ∈ activePieces 𝓕[y] v) (hi : f ∈ covering 𝓕[y] i) (hk : f ∈ covering 𝓕[y] k)
    (hj : j ≠ r) (hni : i ∉ g.covered) (hnk : k ∉ g.covered)
    {q b : ℝ} (hqi : gateMass y (witnessGate 𝓕[y] v j i) ≤ q)
    (hqk : gateMass y (witnessGate 𝓕[y] v j k) ≤ q) (hb : overlapAt y 𝓕[y] i k ≤ b) (hb1 : b ≤ 1) :
    2 / q - 1 / ((2-b) * max q (2*q-activeMass y v-1-b)) ≤
      plProb y 𝓕[y] (witnessUnion 𝓕[y] v g f (j,{i,k})) / (y g * y f) := by
  let A := witnessGate 𝓕[y] v j i
  let D := witnessGate 𝓕[y] v j k
  have pos (l : V) : 0 < gateMass y (witnessGate 𝓕[y] v j l) := by
    apply sum_pos' (fun t _ => hf.nonneg t)
    exact ⟨g,mem_union_left _ (mem_union_left _ hg),(mem_filter.mp (mem_filter.mp hg).1).2⟩
  have sub : A ∩ D ⊆
      (activePieces 𝓕[y] v ∪ covering 𝓕[y] j) ∪ (covering 𝓕[y] i ∩ covering 𝓕[y] k) := by
    intro x hx
    rcases mem_inter.mp hx with ⟨ha,hd⟩
    simpa only [A,D,witnessGate,mem_union,mem_inter] using
      (show x ∈ (activePieces 𝓕[y] v ∪ covering 𝓕[y] j) ∨
        x ∈ covering 𝓕[y] i ∧ x ∈ covering 𝓕[y] k from by
        simp only [A,D,witnessGate,mem_union] at ha hd
        simp only [mem_union]
        tauto)
  have h := (gateMass_mono sub fun x _ => hf.nonneg x).trans (gateMass_union_le hf.nonneg ..)
  have h' := gateMass_union_le hf.nonneg (activePieces 𝓕[y] v) (covering 𝓕[y] j)
  rw [active_gate_mass hf,cover_gate_mass hf hj] at h'
  have eq := gateMass_union_add_inter y A D
  rw [double_witness_probability hf hg hi hk hni hnk]
  apply two_gate_uniform_bound (pos i) (pos k) hqi hqk
    (gateMass_mono subset_union_left fun x _ => hf.nonneg x)
    (gateMass_mono subset_union_right fun x _ => hf.nonneg x) _ hb hb1
  change gateMass y A + gateMass y D - _ - 1 - gateMass y _ ≤ gateMass y (A ∪ D)
  linarith

end
end MWISTMLST.MLST
