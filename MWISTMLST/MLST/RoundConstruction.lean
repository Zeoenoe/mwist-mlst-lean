module

public import MWISTMLST.MLST.ChainExpansion
public import MWISTMLST.MLST.PieceLP
public import MWISTMLST.MLST.RepairSelection
import Mathlib.Tactic

/-! # MLST-Round on all connected input graphs (Section 7.3) -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def pieceBudget (ε : ℝ) : ℕ := ⌈625 / (9 * ε)⌉₊

theorem pieceBudget_pos {ε : ℝ} (hε : 0 < ε) : 0 < pieceBudget ε :=
  Nat.ceil_pos.mpr (by positivity)

/-- The rounded tree on the reduced graph, together with its maximum-degree
root, basic optimal cover and one marked deletion per directed cycle. -/
structure ReducedRun (G : SimpleGraph V) (B : ℕ) where
  root : V
  maximal : ∀ v, degree (edges G) v ≤ degree (edges G) root
  branch : 3 ≤ degree (edges G) root
  mass : Piece G root B → ℝ
  slack : V → ℝ
  feasible : PieceFeasible mass slack
  optimal : pieceValue mass = pieceOptimum G root B
  basic : (mass,slack) ∈ Set.extremePoints ℝ
    {p : (Piece G root B → ℝ) × (V → ℝ) | PieceFeasible p.1 p.2}
  sparse : (positivePieces mass).card ≤ 2 * Fintype.card V + 2
  cut : Finset V
  tree : Finset (Sym2 V)
  isTree : tree ∈ trees G
  repaired :
    let S := positivePieces mass
    let π := mlstGreedyOrder mass S (repairScore mass)
    let p := assignedParent π S
    cut.card = (parentCycles p root).card ∧ cut ⊆ marks S π ∧
      (∀ C ∈ parentCycles p root, (C ∩ cut).card = 1) ∧
      (arcGraph p (univ.erase root \ cut)).IsAcyclic ∧
      arcEdges p (univ.erase root \ cut) ⊆ tree ∧
      1 + repairScore mass π ≤ (leaves tree).card

/-- Select a maximum-degree root and a basic LP optimum. The greedy order
determines the parent arcs before any marked tail or spanning extension is chosen. -/
def roundReduced {B : ℕ} (hG : G.Connected) (branch : ∃ v, 3 ≤ degree (edges G) v)
    (hB : 0 < B) : ReducedRun G B := by
  classical
  let r := (exists_maximum_root branch).choose
  have rootSpec := (exists_maximum_root branch).choose_spec
  have deg : 3 ≤ degree (edges G) r := rootSpec.2.1
  have nbr : ∃ j, G.Adj r j := rootSpec.2.2
  let y := (exists_basic_piece_optimum hG hB nbr).choose
  have optSpec := (exists_basic_piece_optimum hG hB nbr).choose_spec
  let θ := optSpec.choose
  have hf : PieceFeasible y θ := optSpec.choose_spec.1
  let S := positivePieces y
  let π := mlstGreedyOrder y S (repairScore y)
  have he : π.toFinset = S := (lem_mlst_conditional y).2.1
  have hn : 2 ≤ Fintype.card V := by
    rw [degree_edges] at deg
    have := G.degree_lt_card_verts r
    omega
  let repair := selectRepair hf hG hn π
    (fun f hf => List.mem_toFinset.mp (he ▸ hf))
  exact ⟨r,rootSpec.1,deg,y,θ,hf,optSpec.choose_spec.2.1,optSpec.choose_spec.2.2.1,
    optSpec.choose_spec.2.2.2,repair.cut,repair.tree,repair.isTree,repair.repaired⟩

/-- In the direct branch any spanning tree is optimal. This includes paths,
cycles, and the singleton, whose unique tree has no leaves. -/
theorem direct_optimal (hG : G.Connected) (low : ∀ v, degree (edges G) v ≤ 2)
    {T : Finset (Sym2 V)} (ht : T ∈ trees G) : (leaves T).card = optLeaf G := by
  obtain ⟨U,hU,hbest⟩ := exists_optLeaf hG
  by_cases hn : 2 ≤ Fintype.card V
  · have pair (F : Finset (Sym2 V)) (hF : F ∈ trees G) : (leaves F).card = 2 := by
      rw [leaf_count_eq_two_add_sum_excess hF hn]
      have hd (v : V) : degree F v - 2 = 0 := by
        have sub : incident F v ⊆ incident (edges G) v :=
          filter_subset_filter _ (tree_subset hF)
        exact Nat.sub_eq_zero_of_le ((card_le_card sub).trans (low v))
      simp [hd]
    exact (pair T ht).trans ((pair U hU).symm.trans hbest)
  · rw [tree_eq_edges_of_small ht (by omega),tree_eq_edges_of_small hU (by omega)] at *
    exact hbest

/-- A direct-branch tree discards at most one edge. Thus it retains a path
and breaks a cycle by deleting a single edge. -/
theorem direct_omissions (low : ∀ v, degree (edges G) v ≤ 2)
    {T : Finset (Sym2 V)} (ht : T ∈ trees G) : ((edges G) \ T).card ≤ 1 := by
  classical
  have hs := sum_le_sum (s := univ) (fun v _ => low v)
  simp only [degree_edges, sum_const, card_univ, smul_eq_mul] at hs
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  rw [card_sdiff_of_subset (tree_subset ht),tree_card ht]
  change (G.edgeFinset.card - _) ≤ 1
  omega

/-- On a path (indeed, on any graph which is already a tree), the spanning
tree selected by the direct case is the input graph. -/
theorem direct_tree_result (hg : G.IsTree) {T : Finset (Sym2 V)} (ht : T ∈ trees G) :
    T = edges G := by
  classical
  have hc : (edges G).card + 1 = Fintype.card V := hg.card_edgeFinset
  exact eq_of_subset_of_card_le (tree_subset ht) (by rw [tree_card ht]; omega)

/-- The cycle branch deletes exactly one input edge. -/
theorem direct_cycle_result (low : ∀ v, degree (edges G) v ≤ 2) (cycle : ¬G.IsTree)
    {T : Finset (Sym2 V)} (ht : T ∈ trees G) : ∃ e ∈ edges G, T = (edges G).erase e := by
  classical
  have hb := direct_omissions low ht
  have sub := tree_subset ht
  have hne : edges G \ T ≠ ∅ := by
    intro h
    have eq := Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) sub
    obtain ⟨H,_,tree,edges_eq⟩ := mem_trees.mp ht
    have same : H = G := SimpleGraph.edgeFinset_inj.mp (edges_eq.trans eq.symm)
    exact cycle (same ▸ tree)
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  obtain ⟨e,he⟩ := card_eq_one.mp (show (edges G \ T).card = 1 by omega)
  have mem : e ∈ edges G \ T := he ▸ mem_singleton_self _
  refine ⟨e,(mem_sdiff.mp mem).1,?_⟩
  ext a
  constructor
  · intro ha
    exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp mem).2 (eq ▸ ha),sub ha⟩
  · intro ha
    by_contra absent
    have m := mem_sdiff.mpr ⟨(mem_erase.mp ha).2,absent⟩
    exact (mem_erase.mp ha).1 (mem_singleton.mp (he ▸ m))

/-- Compression data with the leaf-preserving restoration of the computed
tree on the reduced graph. -/
structure ExpandedRun (G : SimpleGraph V) (B : ℕ) where
  n : ℕ
  reduced : SimpleGraph (Fin n)
  connected : reduced.Connected
  sameOpt : optLeaf reduced = optLeaf G
  density : n ≤ 25 * optLeaf G
  run : ReducedRun reduced B
  tree : Finset (Sym2 V)
  isTree : tree ∈ trees G
  restored : (leaves tree).card = (leaves run.tree).card

/-- Apply the stored chain extensions, in reverse order, to the particular
tree obtained by rounding on the reduced graph. -/
def roundAndExpand {B : ℕ} (hG : G.Connected) (branch : ∃ v, 3 ≤ degree (edges G) v)
    (hB : 0 < B) : ExpandedRun G B :=
  let compression := compressForMLST G hG branch
  let run := roundReduced compression.connected compression.branch hB
  let result := compression.restore run.tree run.isTree
  ⟨compression.n, compression.reduced, compression.connected, compression.sameOpt,
    compression.density, run, result.val, result.property.1, result.property.2⟩

open Classical in
/-- The deterministic selection in MLST-Round. All tie choices are fixed by
choice. The branch graph is compressed, rounded and restored with the same
leaf count. In the direct branch every spanning tree gives the path answer. -/
def mlstRound (G : SimpleGraph V) (hG : G.Connected) (ε : ℝ) (hε : 0 < ε) : Finset (Sym2 V) :=
  if br : ∃ v, 3 ≤ degree (edges G) v then
    (roundAndExpand hG br (pieceBudget_pos hε)).tree
  else (trees_nonempty hG).choose

end
end MWISTMLST.MLST

