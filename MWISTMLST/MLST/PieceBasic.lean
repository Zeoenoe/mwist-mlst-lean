module

public import MWISTMLST.MWIST.LP
import Mathlib.Tactic

/-! # The rooted tree-piece linear program (Section 5.2) -/

@[expose] public section
namespace MWISTMLST.MLST

open Finset Function
noncomputable section

variable {V : Type*}

/-- A rooted subtree is encoded by its nonroot vertices and their parents.
The parent map fixes the complement; finite iteration reaches the unique root.
The final two conditions are the pinning restrictions at the global root. -/
structure Piece (G : SimpleGraph V) (r : V) (B : ℕ) where
  root : V
  covered : Finset V
  parent : V → V
  root_notMem : root ∉ covered
  parent_outside : ∀ v, v ∉ covered → parent v = v
  parent_mem : ∀ v ∈ covered, parent v = root ∨ parent v ∈ covered
  reaches : ∀ v ∈ covered, ∃ k : ℕ, parent^[k] v = root
  adj : ∀ v ∈ covered, G.Adj (parent v) v
  nonempty : covered.Nonempty
  size_le : covered.card ≤ 2 * B
  no_root : r ∉ covered
  pinned : ∀ v ∈ covered, G.Adj r v → parent v = r

variable {G : SimpleGraph V} {r : V} {B : ℕ}

instance [Finite V] : Finite (Piece G r B) :=
  Finite.of_injective (fun f : Piece G r B => (f.root, f.covered, f.parent)) (by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
    simpa using h)

noncomputable instance [Fintype V] : Fintype (Piece G r B) := Fintype.ofFinite _

/-- The children of `v` in the directed piece. -/
def Piece.children [DecidableEq V] (f : Piece G r B) (v : V) : Finset V :=
  f.covered.filter (fun i => f.parent i = v)

theorem Piece.root_active [DecidableEq V] (f : Piece G r B) : (f.children f.root).Nonempty := by
  classical
  obtain ⟨v,hv⟩ := f.nonempty
  obtain ⟨k,hk⟩ := f.reaches v hv
  induction k generalizing v with
  | zero => exact False.elim (f.root_notMem (hk ▸ hv))
  | succ k ih =>
    by_cases h : f.parent v = f.root
    · exact ⟨v, mem_filter.mpr ⟨hv,h⟩⟩
    · exact ih _ ((f.parent_mem _ hv).resolve_left h) (by simpa [iterate_succ_apply] using hk)

theorem Piece.globalRoot_active_iff [DecidableEq V] (f : Piece G r B) :
    (f.children r).Nonempty ↔ f.root = r := by
  refine ⟨?_, fun h => by simpa only [h] using f.root_active⟩
  rintro ⟨i,hi⟩
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  have := f.parent_mem i hi
  rw [hp] at this
  exact (this.resolve_right f.no_root).symm

variable [Fintype V]
def budget (B : ℕ) : ℝ := ((Fintype.card V - 1 : ℕ) : ℝ) / B

def totalMass (y : Piece G r B → ℝ) := ∑ f, y f

def coverMass (y : Piece G r B → ℝ) (v : V) : ℝ := by
  classical exact ∑ f, if v ∈ f.covered then y f else 0

def activeMass [DecidableEq V] (y : Piece G r B → ℝ) (v : V) : ℝ := by
  classical exact ∑ f, if (f.children v).Nonempty then y f else 0

def pieceValue [DecidableEq V] (y : Piece G r B → ℝ) :=
  ∑ v, ∑ f, (((f.children v).card - 1 : ℕ) : ℝ) * y f

/-- Constraints (18)–(22). -/
structure PieceFeasible [DecidableEq V] (y : Piece G r B → ℝ) (θ : V → ℝ) : Prop where
  coverage : ∀ i, i ≠ r → coverMass y i = 1
  mass_le : totalMass y ≤ 1 + budget (V := V) B
  active_le : ∀ v, activeMass y v ≤ 1 + θ v
  excess_le : ∑ v, θ v ≤ budget (V := V) B
  nonneg : ∀ f, 0 ≤ y f
  theta_nonneg : ∀ v, 0 ≤ θ v

/-- `W_LP`, the supremum over the actual tree-piece covers. -/
def pieceOptimum [DecidableEq V] (G : SimpleGraph V) (r : V) (B : ℕ) :=
  sSup {q : ℝ | ∃ (y : Piece G r B → ℝ) (θ : V → ℝ), PieceFeasible y θ ∧ pieceValue y = q}

theorem root_active_mass_ge_one [DecidableEq V] {y : Piece G r B → ℝ} {θ : V → ℝ}
    (hf : PieceFeasible y θ) {i : V} (hi : G.Adj r i) : 1 ≤ activeMass y r := by
  classical
  rw [← hf.coverage i hi.ne.symm]
  apply sum_le_sum
  intro f _
  by_cases h : i ∈ f.covered
  · have h' : (f.children r).Nonempty := ⟨i, mem_filter.mpr ⟨h, f.pinned i h hi⟩⟩
    simp [h,h']
  · simp [h]
    split <;> simp [hf.nonneg]

theorem piece_child_count [DecidableEq V] (f : Piece G r B) :
    (∑ v, (f.children v).card) = f.covered.card := by
  classical
  exact (card_eq_sum_card_fiberwise (f := f.parent) (t := univ) (by simp)).symm

theorem pieceValue_identity [DecidableEq V] {y : Piece G r B → ℝ} {θ : V → ℝ}
    (hf : PieceFeasible y θ) :
    pieceValue y = ((Fintype.card V - 1 : ℕ) : ℝ) - ∑ v, activeMass y v := by
  classical
  have each (f : Piece G r B) (v : V) :
      (((f.children v).card - 1 : ℕ) : ℝ) * y f +
        (if (f.children v).Nonempty then y f else 0) = (f.children v).card * y f := by
    by_cases h : (f.children v).Nonempty
    · simp [h, Nat.cast_sub (card_pos.mpr h), sub_mul]
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hpart : pieceValue y + ∑ v, activeMass y v = ∑ f, (f.covered.card : ℝ) * y f := by
    simp only [pieceValue, activeMass, ← sum_add_distrib, each]
    rw [sum_comm]
    exact sum_congr rfl (fun f _ => by rw [← sum_mul, ← Nat.cast_sum, piece_child_count])
  have hcov : (∑ v, coverMass y v) = ∑ f, (f.covered.card : ℝ) * y f := by
    unfold coverMass
    rw [sum_comm]
    exact sum_congr rfl fun f _ => by simp [Finset.univ_inter]
  have he : coverMass y r = 0 := by simp [coverMass, Piece.no_root]
  have ht : (∑ v, coverMass y v) = ((Fintype.card V - 1 : ℕ) : ℝ) := by
    rw [← sum_erase_add _ _ (mem_univ r), he, add_zero]
    calc
      _ = ∑ _v ∈ univ.erase r, (1 : ℝ) :=
        sum_congr rfl (fun v hv => hf.coverage _ (mem_erase.mp hv).1)
      _ = _ := by simp
  linarith

end
end MWISTMLST.MLST

