module

public import MWISTMLST.MLST.ColorTree
public import MWISTMLST.MLST.BinaryFlow
import Mathlib.Tactic

/-! # Appendix A.3. The actual colorful-state grammar -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V C D : Type*} [DecidableEq V] [DecidableEq C]
variable {G : SimpleGraph V} {r : V} {col : D → V → C} {k : ℕ}

abbrev Palette (C : Type*) (k : ℕ) := {A : Finset C // A.card ≤ k}
abbrev ColorState (D V C : Type*) (k : ℕ) := D × V × Palette C k

/-- One binary production, retaining the coloring, oriented edge and the
two disjoint palettes. Both child roots have their colors in their own palettes. -/
structure ColorJoin (G : SimpleGraph V) (r : V) (col : D → V → C) (k : ℕ) where
  id : D
  u : V
  v : V
  L : Finset C
  R : Finset C
  allowed : ColorTree.Allowed G r u v
  left_mem : col id u ∈ L
  right_mem : col id v ∈ R
  disjoint : Disjoint L R
  size_le : (L ∪ R).card ≤ k

namespace ColorJoin
variable (j : ColorJoin G r col k)
def left : ColorState D V C k :=
  (j.id,j.u,⟨j.L,(card_le_card subset_union_left).trans j.size_le⟩)
def right : ColorState D V C k :=
  (j.id,j.v,⟨j.R,(card_le_card subset_union_right).trans j.size_le⟩)
def head : ColorState D V C k := (j.id,j.u,⟨j.L ∪ j.R,j.size_le⟩)

instance [Finite D] [Finite V] [Finite C] : Finite (ColorJoin G r col k) :=
  Finite.of_injective (fun j : ColorJoin G r col k => (j.id,j.u,j.v,j.L,j.R)) (by
    rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ h
    simpa using h)
noncomputable instance [Fintype D] [Fintype V] [Fintype C] : Fintype (ColorJoin G r col k) :=
  Fintype.ofFinite _
end ColorJoin

abbrev ColorRule (G : SimpleGraph V) (r : V) (col : D → V → C) (k : ℕ) :=
  (D × V) ⊕ ColorJoin G r col k

def colorGrammar (G : SimpleGraph V) (r : V) (col : D → V → C) (k : ℕ) (hk : 0 < k) :
    BinaryGrammar (ColorState D V C k) (ColorRule G r col k) where
  head := Sum.elim (fun (d,v) => (d,v,⟨{col d v},by simp only [card_singleton]; omega⟩))
    ColorJoin.head
  kids := Sum.elim (fun _ => none) (fun j => some (j.left,j.right))
  rank := fun t => t.2.2.1.card
  lower := by
    intro i a b h
    cases i with
    | inl p => cases h
    | inr j =>
      cases h
      change j.L.card < (j.L ∪ j.R).card ∧ j.R.card < (j.L ∪ j.R).card
      rw [card_union_of_disjoint j.disjoint]
      have ha := card_pos.mpr (show j.L.Nonempty from ⟨_,j.left_mem⟩)
      have hb := card_pos.mpr (show j.R.Nonempty from ⟨_,j.right_mem⟩)
      omega

def colorDecode : RuleTree (ColorRule G r col k) → ColorTree V
  | .tip (.inl (_,v)) => .leaf v
  | .tip (.inr j) => .leaf j.u
  | .fork _ l t => .join (colorDecode l) (colorDecode t)

/-- A valid derivation has precisely its declared root and palette, and is
injectively colored on its vertices. -/
theorem decode_spec (hk : 0 < k) {s : ColorState D V C k} {t : RuleTree (ColorRule G r col k)}
    (h : t.Valid (colorGrammar G r col k hk) s) :
    (colorDecode t).Valid G r ∧ (colorDecode t).root = s.2.1 ∧
      (colorDecode t).vertices.image (col s.1) = s.2.2.1 ∧
      Set.InjOn (col s.1) (colorDecode t).vertices := by
  induction t generalizing s with
  | tip i =>
    obtain ⟨hs,hk'⟩ := h
    cases i with
    | inl p => obtain ⟨d,v⟩ := p; subst s
               simp [colorGrammar,colorDecode,ColorTree.Valid,ColorTree.vertices,ColorTree.root]
    | inr j => cases hk'
  | fork i l t il ir =>
    obtain ⟨hh,a,b,hab,hl,hr⟩ := h
    cases i with
    | inl _ => cases hab
    | inr j =>
      cases hab
      subst s
      obtain ⟨vl,rl,cl,il⟩ := il hl
      obtain ⟨vr,rr,cr,ir⟩ := ir hr
      change _ = j.u at rl
      change _ = j.v at rr
      change (colorDecode l).vertices.image (col j.id) = j.L at cl
      change (colorDecode t).vertices.image (col j.id) = j.R at cr
      change Set.InjOn (col j.id) _ at il ir
      have different (x y : V) (hx : x ∈ (colorDecode l).vertices)
          (hy : y ∈ (colorDecode t).vertices) : col j.id x ≠ col j.id y := by
        intro he
        exact disjoint_left.mp j.disjoint (cl ▸ mem_image_of_mem _ hx)
          (he ▸ cr ▸ mem_image_of_mem _ hy)
      have dis : Disjoint (colorDecode l).vertices (colorDecode t).vertices :=
        disjoint_left.mpr fun x hx hy => different x x hx hy rfl
      refine ⟨⟨vl,vr,dis,by simpa [rl,rr] using j.allowed⟩,rl,?_,?_⟩
      · change ((colorDecode l).vertices ∪ (colorDecode t).vertices).image (col j.id) = j.L ∪ j.R
        rw [image_union,cl,cr]
      · intro x hx y hy he
        rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
        · exact il hx hy he
        · exact (different x y hx hy he).elim
        · exact (different y x hy hx he.symm).elim
        · exact ir hx hy he

/-- Every colorful rooted tree has a derivation in the dynamic program.
The two children of a join receive their exact, disjoint palettes. -/
theorem encode_colorTree (hk : 0 < k) (d : D) (t : ColorTree V) (hv : t.Valid G r)
    (hinj : Set.InjOn (col d) t.vertices) (hsize : t.vertices.card ≤ k) :
    ∃ q : RuleTree (ColorRule G r col k), colorDecode q = t ∧
      q.Valid (colorGrammar G r col k hk)
        (d,t.root,⟨t.vertices.image (col d),card_image_le.trans hsize⟩) := by
  induction t with
  | leaf v =>
    refine ⟨.tip (.inl (d,v)),rfl,?_,rfl⟩
    simp [colorGrammar,ColorTree.vertices,ColorTree.root]
  | join l t il ir =>
    obtain ⟨vl,vr,vd,allowed⟩ := hv
    have lh := il vl (hinj.mono (show (l.vertices : Set V) ⊆ _ from subset_union_left))
      ((card_le_card subset_union_left).trans hsize)
    have rh := ir vr (hinj.mono (show (t.vertices : Set V) ⊆ _ from subset_union_right))
      ((card_le_card subset_union_right).trans hsize)
    obtain ⟨ql,el,hl⟩ := lh
    obtain ⟨qr,er,hr⟩ := rh
    have hd : Disjoint (l.vertices.image (col d)) (t.vertices.image (col d)) := by
      apply disjoint_left.mpr
      intro c hc hc'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
      obtain ⟨y,hy,he⟩ := mem_image.mp hc'
      have eq := hinj (mem_union_right _ hy) (mem_union_left _ hx) he
      exact disjoint_left.mp vd hx (eq ▸ hy)
    let j : ColorJoin G r col k :=
      ⟨d,l.root,t.root,_,_,allowed,mem_image_of_mem _ l.root_mem,mem_image_of_mem _ t.root_mem,
        hd,by rw [← image_union]; exact card_image_le.trans hsize⟩
    refine ⟨.fork (.inr j) ql qr, by simp [colorDecode,el,er], ?_,j.left,j.right,rfl,hl,hr⟩
    simp [colorGrammar,ColorJoin.head,j,ColorTree.root,ColorTree.vertices,image_union]

end
end MWISTMLST.MLST
