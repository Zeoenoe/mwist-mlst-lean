module

public import MWISTMLST.MLST.PieceBasic

/-! # Appendix A.3. Binary decompositions of rooted trees -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
variable {V : Type*}

/-- The join attaches the right root as a new child of the left root. -/
inductive ColorTree (V : Type*) where
  | leaf (v : V)
  | join (left right : ColorTree V)
  deriving DecidableEq

namespace ColorTree
def root : ColorTree V → V
  | leaf v => v
  | join l _ => l.root

def vertices [DecidableEq V] : ColorTree V → Finset V
  | leaf v => {v}
  | join l t => l.vertices ∪ t.vertices

def arcs [DecidableEq V] : ColorTree V → Finset (V × V)
  | leaf _ => ∅
  | join l t => insert (l.root,t.root) (l.arcs ∪ t.arcs)

/-- The global-root pinning restrictions on one parent-to-child rule. -/
def Allowed (G : SimpleGraph V) (r u v : V) : Prop :=
  G.Adj u v ∧ v ≠ r ∧ (G.Adj r v → u = r)

def Valid [DecidableEq V] (G : SimpleGraph V) (r : V) : ColorTree V → Prop
  | leaf _ => True
  | join l t => l.Valid G r ∧ t.Valid G r ∧ Disjoint l.vertices t.vertices ∧
      Allowed G r l.root t.root

theorem root_mem [DecidableEq V] (t : ColorTree V) : t.root ∈ t.vertices := by
  induction t with
  | leaf v => simp [vertices,root]
  | join l t hl _ => exact mem_union_left _ hl
end ColorTree
end MWISTMLST.MLST
