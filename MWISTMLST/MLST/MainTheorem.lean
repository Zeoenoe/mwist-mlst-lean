module

public import MWISTMLST.MLST.Approximation
public import MWISTMLST.MLST.LocalScoring
import Mathlib.Tactic

/-! # The deterministic maximum-leaf spanning tree guarantee, Theorem 2 -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}

/-- Section 7.3, Equation (37) summed over all parents. Pinning the root
contributes the extra two ninths of its degree surplus. -/
theorem mlst_global_score {y : Piece G r B → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ)
    (nbr : ∃ i, G.Adj r i) :
    2 / 3 * pieceValue y - (1 + budget (V := V) B) / 9 + 2 * (degree (edges G) r - 1 : ℝ) / 9 ≤
      plMean y (positivePieces y) (totalScore y (positivePieces y)) := by
  apply global_score_of_vertex_bounds h nbr
  intro v h0 h1
  apply low_vertex_sum h v h0 h1
  intro f hf
  exact lem_mlst_local_scoring h h0 h1 hf Subset.rfl (mem_filter.mp hf).2

/-- Equation (37) for each parent of any feasible piece cover, including a
parent with zero active mass. -/
theorem mlst_vertex_score {y : Piece G r B → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) (v : V) :
    2 / 3 * localBranch y v + (localLoad y v - activationCharge (activeMass y v)) / 9 ≤
      plMean y (positivePieces y) (localScore y (positivePieces y) v) := by
  apply vertex_score_of_low h v
  intro h0 h1
  apply low_vertex_sum h v h0 h1
  intro f hf
  exact lem_mlst_local_scoring h h0 h1 hf Subset.rfl (mem_filter.mp hf).2

/-- The piece-by-piece form of Equation (37), with the paper's
`d_v = min 1 (activeMass y v)` and the sum over positive active pieces. -/
theorem mlst_vertex_score_sum {y : Piece G r B → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) (v : V) :
    (∑ f ∈ activePieces (positivePieces y) v, y f *
      (2 / 3 * ((f.children v).card - 1 : ℝ) +
        1 / 9 * ((f.children v).card - 1 / min 1 (activeMass y v) : ℝ))) ≤
      plMean y (positivePieces y) (localScore y (positivePieces y) v) := by
  let D := activePieces (positivePieces y) v
  let c := activeMass y v
  have charge : activationCharge c = c / min 1 c := by
    by_cases hz : c = 0
    · simp [hz,activationCharge]
    · apply charge_eq
      have hn : 0 ≤ c := (sum_nonneg (fun f _ => h.nonneg f)).trans_eq (active_sum h v)
      exact hn.lt_of_ne (Ne.symm hz)
  apply le_trans _ (mlst_vertex_score h v)
  apply le_of_eq
  rw [branch_load h]
  change (∑ f ∈ D, _) = 2 / 3 * (localLoad y v - c) + (localLoad y v - activationCharge c) / 9
  calc
    _ = ∑ f ∈ D, (7/9 * ((f.children v).card * y f) - 2/3*y f - y f / min 1 c / 9) :=
      sum_congr rfl fun f _ => by dsimp only [c]; ring
    _ = _ := by
      rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← sum_div,← sum_div,active_sum h v]
      change 7/9 * localLoad y v - 2/3 * c - c / min 1 c / 9 = _
      rw [charge]
      ring

/-- The basic optimum and the greedy order give the approximation on the
compressed graph before its leaf-preserving expansion. -/
theorem compressed_guarantee (ε : ℝ) (hε : 0 < ε) (hG : G.Connected)
    (run : ReducedRun G (pieceBudget ε)) (hn : Fintype.card V ≤ 25 * optLeaf G) :
    (2/3 - ε) * optLeaf G ≤ (leaves run.tree).card := by
  classical
  have hd := run.branch
  have hnbr : ∃ i, G.Adj run.root i := by
    rw [degree_edges,← G.card_neighborFinset_eq_degree] at hd
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset run.root).card)
    exact ⟨i,(G.mem_neighborFinset run.root i).mp hi⟩
  have lower := reduced_leaf_estimate run hG (pieceBudget_pos hε)
    (mlst_global_score run.feasible hnbr)
  have loss := budget_loss hε hn
  have fee : 25 * budget (V := V) (pieceBudget ε) / 9 ≤ ε * optLeaf G := by
    convert loss using 1
    unfold budget
    ring
  have root : (3 : ℝ) ≤ degree (edges G) run.root := by exact_mod_cast hd
  linarith only [lower,fee,root]

/-- Theorem 2. On every finite connected simple graph the deterministic
MLST-Round selection is a spanning tree with the claimed number of leaves. -/
theorem thm_mlst_main (G : SimpleGraph V) (hG : G.Connected) (ε : ℝ) (hε : 0 < ε) :
    mlstRound G hG ε hε ∈ trees G ∧
      (2 / 3 - ε) * optLeaf G ≤ (leaves (mlstRound G hG ε hε)).card := by
  classical
  by_cases br : ∃ v, 3 ≤ degree (edges G) v
  · let run := roundAndExpand hG br (pieceBudget_pos hε)
    have small : Fintype.card (Fin run.n) ≤ 25 * optLeaf run.reduced := by
      simpa [run.sameOpt] using run.density
    have bound := compressed_guarantee ε hε run.connected run.run small
    rw [run.sameOpt,← run.restored] at bound
    simpa only [mlstRound,dite_eq_left br] using And.intro run.isTree bound
  · let T := (trees_nonempty hG).choose
    have tree : T ∈ trees G := (trees_nonempty hG).choose_spec
    have opt := direct_optimal hG (fun v => by
      have hn : ¬ 3 ≤ degree (edges G) v := fun h => br ⟨v,h⟩
      omega) tree
    have cmp : (2/3 - ε) * optLeaf G ≤ (leaves T).card := by
      rw [opt]
      simpa using (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)/3-ε ≤ 1)
        (show (0:ℝ) ≤ optLeaf G from Nat.cast_nonneg _))
    simpa only [mlstRound,dite_eq_right br] using And.intro tree cmp

end
end MWISTMLST.MLST

