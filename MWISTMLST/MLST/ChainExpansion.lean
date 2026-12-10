module

public import MWISTMLST.MLST.Compression
import Mathlib.Tactic

/-! # Restoring the rounded tree through the chain reductions

Each reduction remembers the old core and the two ports. Restoration along
an isomorphism relabels the supplied tree. Restoration along a shortening
extends that tree's fixed core and ports using only interior path edges.
-/
@[expose] public section
namespace MWISTMLST
open Finset SimpleGraph
noncomputable section

namespace ChainExpansion

/-- A spanning subgraph carrying its leaf count through the reduction sequence. -/
structure TreeWithLeaves {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) where
  tree : SimpleGraph V
  isTree : tree.IsTree
  subgraph : tree ≤ G
  leafCount : (leaves (edges tree)).card = d

def TreeWithLeaves.relabel {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (e : G ≃g H) (t : TreeWithLeaves G d) : TreeWithLeaves H d where
  tree := t.tree.map e.toEquiv.toEmbedding
  isTree := (Iso.map e.toEquiv t.tree).isTree_iff.mp t.isTree
  subgraph := (map_subgraph_leaf_count e t.tree t.subgraph).1
  leafCount := (map_subgraph_leaf_count e t.tree t.subgraph).2.trans t.leafCount

def TreeWithLeaves.expand {V : Type*} [Fintype V] [DecidableEq V]
    {C : SimpleGraph V} {a b : V} {d : ℕ} (t : TreeWithLeaves (chainGraph C a b 0) d) :
    TreeWithLeaves (chainGraph C a b 1) d :=
  let extension := transferChainTree C a b 0 1 t.tree t.isTree t.subgraph
  ⟨extension.1,extension.2.1,extension.2.2.1,extension.2.2.2.1.trans t.leafCount⟩

structure ChainPlan {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  n : ℕ
  reduced : SimpleGraph (Fin n)
  card_le : n ≤ Fintype.card V
  short : ¬ LongDegreeTwoRun reduced
  spectrum : ∀ d, LeafSpectrum G d ↔ LeafSpectrum reduced d
  restore : ∀ {d}, TreeWithLeaves reduced d → TreeWithLeaves G d

structure RunCoordinates {m : ℕ} (A : SimpleGraph (Fin m)) where
  keep : Finset (Fin m)
  core : SimpleGraph keep
  left : keep
  right : keep
  iso : chainGraph core left right 1 ≃g A

/-- Choose a presentation of one three-interior segment in this graph. -/
def chooseRun {m : ℕ} (A : SimpleGraph (Fin m)) (h : LongDegreeTwoRun A) :
    RunCoordinates A :=
  Classical.choice (by
    obtain ⟨S,C,a,b,⟨e⟩⟩ := run_presentation A h
    exact ⟨⟨S,C,a,b,e⟩⟩)

def chainPlanOnFin (m : ℕ) : (A : SimpleGraph (Fin m)) → ChainPlan A :=
  m.strongRecOn (motive := fun j => (A : SimpleGraph (Fin j)) → ChainPlan A) fun m ih A => by
    classical
    by_cases hasRun : LongDegreeTwoRun A
    · let p := chooseRun A hasRun
      let D := chainGraph p.core p.left p.right 0
      let σ := Fintype.equivFin (ChainVertex p.keep 0)
      let t := Fintype.card (ChainVertex p.keep 0)
      have ht : t < m := by
        have eq := Fintype.card_congr p.iso.toEquiv
        simp [ChainVertex] at eq
        dsimp [t,ChainVertex]
        simp
        omega
      let rest := ih t ht (D.map σ.toEmbedding)
      refine ⟨rest.n,rest.reduced,?_,rest.short,?_,?_⟩
      · have hn := rest.card_le
        simpa using (show rest.n ≤ m from (by simpa using hn : rest.n ≤ t).trans ht.le)
      · intro d
        exact ((leafSpectrum_iso p.iso d).symm.trans
          (lem_mlst_compression p.core p.left p.right 1 d)).trans
            ((leafSpectrum_iso (Iso.map σ D) d).trans (rest.spectrum d))
      · intro d tree
        let onShort := (rest.restore tree).relabel (Iso.map σ D).symm
        exact onShort.expand.relabel p.iso
    · exact ⟨m,A,by simp,hasRun,fun _ => Iff.rfl,fun t => t⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

def chainPlan (G : SimpleGraph V) : ChainPlan G :=
  let σ := Fintype.equivFin V
  let p := chainPlanOnFin _ (G.map σ.toEmbedding)
  { n := p.n
    reduced := p.reduced
    card_le := by simpa using p.card_le
    short := p.short
    spectrum := fun d => (leafSpectrum_iso (Iso.map σ G) d).trans (p.spectrum d)
    restore := fun t => (p.restore t).relabel (Iso.map σ G).symm }

omit [Fintype V] [DecidableEq V] in
/-- For both returning and open chains, the two frame bounds fix the
entire core subgraph and independently preserve both port edges. -/
theorem chainFrame_preserves_edges (a b : V) {k j : ℕ}
    {T : SimpleGraph (ChainVertex V k)} {U : SimpleGraph (ChainVertex V j)}
    (lo : chainFrame a b T False j ≤ U) (hi : U ≤ chainFrame a b T True j) :
    U.comap Sum.inl = T.comap Sum.inl ∧
    (U.Adj (.inl a) (.inr 0) ↔ T.Adj (.inl a) (.inr 0)) ∧
    (U.Adj (.inl b) (.inr (Fin.last (j + 1))) ↔ T.Adj (.inl b) (.inr (Fin.last (k + 1)))) := by
  have ends : Fin.last (j+1) ≠ (0 : Fin (j+2)) := by
    intro h
    have eq := congrArg Fin.val h
    simp at eq
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · ext u v
    exact ⟨fun h => hi (show U.Adj (.inl u) (.inl v) from h), fun h => lo h⟩
  · intro h
    rcases hi h with ⟨_,_,h'⟩ | ⟨_,contra,_⟩
    · exact h'
    · exact (ends contra.symm).elim
  · intro h
    exact lo (Or.inl ⟨rfl,rfl,h⟩)
  · intro h
    rcases hi h with ⟨_,contra,_⟩ | ⟨_,_,h'⟩
    · exact (ends contra).elim
    · exact h'
  · intro h
    exact lo (Or.inr ⟨rfl,rfl,h⟩)

/-- The canonical graph of the supplied edge set (including isolated vertices). -/
def readTree {G : SimpleGraph V} (U : Finset (Sym2 V)) (hU : U ∈ trees G) :
    TreeWithLeaves G (leaves U).card := by
  let T := fromEdgeSet (U : Set (Sym2 V))
  have cert : T.IsTree ∧ T ≤ G ∧ edges T = U := by
    obtain ⟨H,hHG,ht,he⟩ := mem_trees.mp hU
    have eq : T = H := by
      change fromEdgeSet (U : Set (Sym2 V)) = H
      rw [← he]
      classical
      change fromEdgeSet (H.edgeFinset : Set (Sym2 V)) = H
      rw [coe_edgeFinset,fromEdgeSet_edgeSet]
    exact eq ▸ ⟨ht,hHG,he⟩
  exact ⟨T,cert.1,cert.2.1,by rw [cert.2.2]⟩

end ChainExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The compressed graph and the restoration function used by MLST-Round. -/
structure CompressionMap (G : SimpleGraph V) where
  n : ℕ
  reduced : SimpleGraph (Fin n)
  card_le : n ≤ Fintype.card V
  short : ¬ LongDegreeTwoRun reduced
  connected : reduced.Connected
  branch : ∃ v, 3 ≤ degree (edges reduced) v
  sameOpt : optLeaf reduced = optLeaf G
  density : n ≤ 25 * optLeaf G
  restore : (U : Finset (Sym2 (Fin n))) → U ∈ trees reduced →
    {T : Finset (Sym2 V) // T ∈ trees G ∧ (leaves T).card = (leaves U).card}

open ChainExpansion in
/-- Compress and retain the lifts for this input graph. Applying `restore`
starts from the actual rounded tree and undoes each local reduction in reverse order. -/
def compressForMLST (G : SimpleGraph V) (hG : G.Connected) (br : ∃ v, 3 ≤ degree (edges G) v) :
    CompressionMap G := by
  classical
  let p := chainPlan G
  have h := compression_properties hG (by simpa only [degree_edges] using br) p.short p.spectrum
  refine ⟨p.n,p.reduced,p.card_le,p.short,h.1,?_,h.2.2.1,h.2.2.2,?_⟩
  · simpa only [degree_edges] using h.2.1
  · intro U hU
    let old := p.restore (readTree U hU)
    exact ⟨edges old.tree,mem_trees.mpr ⟨old.tree,old.subgraph,old.isTree,rfl⟩,old.leafCount⟩

end
end MWISTMLST
