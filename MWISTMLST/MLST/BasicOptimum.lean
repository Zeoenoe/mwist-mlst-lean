module

public import MWISTMLST.MLST.Sparse
public import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic

/-! # Proposition 4. A basic optimum on a prescribed optimal support -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B
local notation "X" => (P → ℝ) × (V → ℝ)

private theorem pieceValue_combo (a b : ℝ) (x y : P → ℝ) :
    pieceValue (a • x + b • y) = a * pieceValue x + b * pieceValue y := by
  unfold pieceValue
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro v _ <;> apply sum_congr rfl <;> intro f _ <;> ring

/-- An optimal solution can be replaced by an extreme point of the full
feasible region, including its slack coordinates, using a subset of its pieces. -/
theorem extreme_piece_optimum {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    (hopt : pieceValue y = pieceOptimum G r B) :
    ∃ (y' : P → ℝ) (θ' : V → ℝ), PieceFeasible y' θ' ∧
      pieceValue y' = pieceOptimum G r B ∧
      (y', θ') ∈ Set.extremePoints ℝ {p : X | PieceFeasible p.1 p.2} ∧
      (univ.filter (fun f => 0 < y' f)) ⊆ univ.filter (fun f => 0 < y f) := by
  classical
  let feasible := {p : X | PieceFeasible p.1 p.2}
  let optimal := {p : X | pieceValue p.1 = pieceOptimum G r B}
  let zeros := ⋂ f : {f : P // y f = 0}, {p : X | p.1 f.val = 0}
  let face := feasible ∩ optimal ∩ zeros
  have compact : IsCompact face :=
    (isCompact_pieceFeasible.inter_right
      (isClosed_eq (by unfold pieceValue; fun_prop) continuous_const)).inter_right
        (isClosed_iInter fun f => isClosed_eq (by fun_prop) continuous_const)
  have extreme : IsExtreme ℝ feasible face := by
    refine ⟨fun _ h => h.1.1, ?_⟩
    intro p hp q hq z hz hseg
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    obtain ⟨⟨_, hmax⟩, hzero⟩ := hz
    have hval : a * pieceValue p.1 + b * pieceValue q.1 = pieceOptimum G r B :=
      (pieceValue_combo a b p.1 q.1).symm.trans hmax
    have hpopt := pieceValue_le_optimum hp
    have hqopt := pieceValue_le_optimum hq
    refine ⟨⟨hp, le_antisymm hpopt ?_⟩, Set.mem_iInter.mpr ?_⟩
    · by_contra! hlt
      have hstrict := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
        (mul_le_mul_of_nonneg_left hqopt hb.le)
      rw [← add_mul, hab, one_mul] at hstrict
      exact hstrict.ne hval
    · intro f
      have hcoord : a * p.1 f.val + b * q.1 f.val = 0 := Set.mem_iInter.mp hzero f
      have hz := (add_eq_zero_iff_of_nonneg
        (mul_nonneg ha.le (hp.nonneg f)) (mul_nonneg hb.le (hq.nonneg f))).mp hcoord
      exact (mul_eq_zero.mp hz.1).resolve_left ha.ne'
  have start : (y, θ) ∈ face := ⟨⟨hf, hopt⟩, Set.mem_iInter.mpr fun f => f.prop⟩
  obtain ⟨⟨y', θ'⟩, he⟩ := compact.extremePoints_nonempty ⟨_, start⟩
  obtain ⟨⟨hf', ho⟩, hz⟩ := he.1
  refine ⟨y', θ', hf', ho, extreme.extremePoints_subset_extremePoints he, ?_⟩
  intro f hpos
  refine mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (hf.nonneg f) ?_⟩
  intro h
  have zero : y' f = 0 := Set.mem_iInter.mp hz ⟨f, h.symm⟩
  exact (mem_filter.mp hpos).2.ne' zero

end
end MWISTMLST.MLST
