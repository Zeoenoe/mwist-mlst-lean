module

public import MWISTMLST.MLST.GlobalAssembly
public import MWISTMLST.MLST.RoundConstruction
public import MWISTMLST.MLST.LocalScoreFull
import Mathlib.Tactic

/-! # From local scores to a leaf count, Section 7.3 -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

/-- Equation (37) at a parent of active mass strictly between zero and one. -/
theorem low_vertex_sum {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ)
    (v : V) (h0 : 0 < activeMass y v) (h1 : activeMass y v < 1)
    (localBound : ∀ f ∈ activePieces (positivePieces y) v,
      (7 * ((f.children v).card : ℝ) - 6) / 9 ≤
        normalizedScore y (positivePieces y) v f (f.children v) + 1 / (9 * activeMass y v)) :
    7/9 * localLoad y v - 2/3 * activeMass y v - 1/9 ≤
      plMean y (positivePieces y) (localScore y (positivePieces y) v) := by
  classical
  let S := positivePieces y
  let D := activePieces S v
  let d := activeMass y v
  have rate : ∑ f ∈ D, y f = d := active_sum h v
  rw [← normalizedScore_full (S := positivePieces y) (fun _ hg => (mem_filter.mp hg).2) h0 h1]
  calc
    _ = ∑ f ∈ D, (7/9 * ((f.children v).card * y f) - 2/3 * y f - y f / (9*d)) := by
      rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← sum_div,rate]
      change _ = 7/9 * localLoad y v - 2/3 * d - d/(9*d)
      have dz : d ≠ 0 := h0.ne'
      field_simp
      rfl
    _ ≤ _ := by
      apply sum_le_sum
      intro f hf
      have hh := mul_le_mul_of_nonneg_left (localBound f hf) (h.nonneg f)
      change y f * _ ≤ y f * (_ + 1/(9*d)) at hh
      rw [mul_add, mul_one_div] at hh
      linarith only [hh]

theorem reduced_leaf_estimate {B : ℕ} (run : ReducedRun G B) (hG : G.Connected)
    (hB : 0 < B)
    (score : 2 / 3 * pieceValue run.mass - (1 + budget (V := V) B) / 9 +
      2 * (degree (edges G) run.root - 1 : ℝ) / 9 ≤
        plMean run.mass (positivePieces run.mass) (totalScore run.mass (positivePieces run.mass))) :
    2 / 3 * optLeaf G + 2 * (degree (edges G) run.root - 3 : ℝ) / 9 -
      25 * budget (V := V) B / 9 ≤ (leaves run.tree).card := by
  classical
  have hd := run.branch
  rw [degree_edges,← G.card_neighborFinset_eq_degree] at hd
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset run.root).card)
  have adj := (G.mem_neighborFinset run.root j).mp hj
  obtain ⟨hm,hu,hb⟩ := expected_marks run.feasible adj
  have lp := prop_mlst_piece_value hG hB ⟨j,adj⟩
  rw [← run.optimal] at lp
  let S := positivePieces run.mass
  let π := mlstGreedyOrder run.mass S (repairScore run.mass)
  have greedy := (lem_mlst_conditional run.mass).2.2
  have val : plMean run.mass S (repairScore run.mass) =
      plMean run.mass S (totalScore run.mass S) -
        2 * plMean run.mass S (fun t => ((marks S t).card : ℝ)) := by
    unfold repairScore
    rw [mean_sub,mean_mul]
  change plMean run.mass S (repairScore run.mass) ≤ repairScore run.mass π at greedy
  rw [val] at greedy
  have repaired : 1 + repairScore run.mass π ≤ (leaves run.tree).card := run.repaired.2.2.2.2.2
  change plMean run.mass S _ = _ at hm
  change _ ≤ plMean run.mass S (totalScore run.mass S) at score
  linarith

/-- The size bound on the compressed graph and upward rounding of the
piece budget absorb its additive loss. -/
theorem budget_loss {n K : ℕ} {ε : ℝ} (hε : 0 < ε) (dens : n ≤ 25 * K) :
    25 * ((n - 1 : ℕ) : ℝ) / (9 * (pieceBudget ε : ℝ)) ≤ ε * K := by
  have hB : 0 < (pieceBudget ε : ℝ) := by exact_mod_cast pieceBudget_pos hε
  have budget_ge : 625 / (9 * ε) ≤ (pieceBudget ε : ℝ) := Nat.le_ceil _
  have hb := (div_le_iff₀ (by positivity : 0 < 9 * ε)).mp budget_ge
  have hd : ((n - 1 : ℕ) : ℝ) ≤ 25 * K := by
    exact_mod_cast (Nat.sub_le n 1).trans dens
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hd, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg K)]

end
end MWISTMLST.MLST

