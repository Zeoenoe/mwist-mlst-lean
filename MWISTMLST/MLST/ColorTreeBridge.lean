module

public import MWISTMLST.MLST.ColorTree
import Mathlib.Tactic

/-! # The exact correspondence between binary derivations and rooted pieces -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset Function Relation
noncomputable section
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}

namespace ColorTree

/-- Equality of the labelled, oriented piece represented by a derivation. -/
structure Represents (t : ColorTree V) (f : Piece G r B) : Prop where
  root_eq : t.root = f.root
  vertices_eq : t.vertices = insert f.root f.covered
  arcs_iff : ∀ u v, (u, v) ∈ t.arcs ↔ v ∈ f.covered ∧ f.parent v = u

private theorem endpoints {t : ColorTree V} {u v : V} (h : (u, v) ∈ t.arcs) :
    u ∈ t.vertices ∧ v ∈ t.vertices := by
  induction t with
  | leaf q => simp [arcs] at h
  | join a b ia ib =>
    simp only [arcs,mem_insert,Prod.mk.injEq,mem_union] at h
    rcases h with ⟨rfl,rfl⟩ | h | h
    · exact ⟨mem_union_left _ a.root_mem,mem_union_right _ b.root_mem⟩
    · exact ⟨mem_union_left _ (ia h).1,mem_union_left _ (ia h).2⟩
    · exact ⟨mem_union_right _ (ib h).1,mem_union_right _ (ib h).2⟩

private def Down (t : ColorTree V) (u v : V) := (u, v) ∈ t.arcs

private structure ArcLaws (t : ColorTree V) (G : SimpleGraph V) (r : V) : Prop where
  allowed : ∀ u v, t.Down u v → Allowed G r u v
  nonroot : ∀ u v, t.Down u v → v ≠ t.root
  unique_parent : ∀ u w v, t.Down u v → t.Down w v → u = w
  reach : ∀ v ∈ t.vertices, ReflTransGen t.Down t.root v

private theorem laws {t : ColorTree V} (ht : t.Valid G r) : ArcLaws t G r := by
  induction t with
  | leaf q =>
    refine ⟨by simp [Down,arcs],by simp [Down,arcs],by simp [Down,arcs],?_⟩
    intro v hv
    obtain rfl := mem_singleton.mp hv
    exact .refl
  | join a b ia ib =>
    obtain ⟨ha,hb,hd,he⟩ := ht
    have la := ia ha
    have lb := ib hb
    have dis := Finset.disjoint_left.mp hd
    have pr {u v : V} : (join a b).Down u v ↔
        u = a.root ∧ v = b.root ∨ a.Down u v ∨ b.Down u v := by
      simp [Down,arcs]
    have e : (join a b).Down a.root b.root := pr.mpr (Or.inl ⟨rfl,rfl⟩)
    refine ⟨?_,?_,?_,?_⟩
    · intro u v h
      rcases pr.mp h with ⟨rfl,rfl⟩ | h | h
      · exact he
      · exact la.allowed _ _ h
      · exact lb.allowed _ _ h
    · intro u v h
      rcases pr.mp h with ⟨rfl,rfl⟩ | h | h
      · exact fun eq => dis a.root_mem (eq ▸ b.root_mem)
      · exact la.nonroot _ _ h
      · exact fun eq => dis a.root_mem (eq ▸ (endpoints h).2)
    · intro u w v orig₁ orig₂
      rcases pr.mp orig₁ with ⟨rfl,rfl⟩ | hu | hu <;> rcases pr.mp orig₂ with ⟨rfl,hw⟩ | hw | hw
      · rfl
      · exact False.elim (dis (endpoints hw).2 b.root_mem)
      · exact False.elim (lb.nonroot _ _ hw rfl)
      · exact False.elim (dis (endpoints hu).2 (hw ▸ b.root_mem))
      · exact la.unique_parent _ _ _ hu hw
      · exact False.elim (dis (endpoints hu).2 (endpoints hw).2)
      · exact False.elim (lb.nonroot _ _ hu hw)
      · exact False.elim (dis (endpoints hw).2 (endpoints hu).2)
      · exact lb.unique_parent _ _ _ hu hw
    · intro v hv
      rcases mem_union.mp hv with hv | hv
      · exact ReflTransGen.mono (fun _ _ h => pr.mpr (Or.inr (Or.inl h))) _ _ (la.reach v hv)
      · exact (ReflTransGen.single e).trans
          (ReflTransGen.mono (fun _ _ h => pr.mpr (Or.inr (Or.inr h))) _ _ (lb.reach v hv))

/-- The arcs of each nonsingleton derivation determine a genuine admissible piece. -/
theorem exists_piece {t : ColorTree V} (ht : t.Valid G r) (hlo : 2 ≤ t.vertices.card)
    (hhi : t.vertices.card ≤ 2 * B + 1) : ∃ f : Piece G r B, t.Represents f := by
  classical
  let C := t.vertices.erase t.root
  have hl := laws ht
  have parent_exists (v : V) (hv : v ∈ C) : ∃ u, t.Down u v := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hv
    have h := hl.reach v hm
    cases h with
    | refl => contradiction
    | tail h e => exact ⟨_,e⟩
  let p (v : V) := if hv : v ∈ C then Classical.choose (parent_exists v hv) else v
  have parc {v : V} (hv : v ∈ C) : t.Down (p v) v := by
    simpa [p,hv] using Classical.choose_spec (parent_exists v hv)
  have down_iff (u v : V) : t.Down u v ↔ v ∈ C ∧ p v = u := by
    constructor
    · intro he
      have hc : v ∈ C := mem_erase.mpr ⟨hl.nonroot _ _ he,(endpoints he).2⟩
      exact ⟨hc,hl.unique_parent _ _ _ (parc hc) he⟩
    · rintro ⟨hv,rfl⟩
      exact parc hv
  have climb (v : V) (hv : v ∈ t.vertices) : ∃ k, p^[k] v = t.root := by
    have reach := hl.reach v hv
    clear hv
    induction reach with
    | refl => exact ⟨0,rfl⟩
    | tail hs he ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k+1,by rw [iterate_succ_apply,(down_iff _ _).mp he |>.2,hk]⟩
  have hc : C.card = t.vertices.card - 1 := card_erase_of_mem t.root_mem
  let f : Piece G r B :=
    { root := t.root
      covered := C
      parent := p
      root_notMem := by simp [C]
      parent_outside := fun i hi => by simp [p,hi]
      parent_mem := fun i hi => by
        by_cases h : p i = t.root
        · exact Or.inl h
        · exact Or.inr (mem_erase.mpr ⟨h,(endpoints (parc hi)).1⟩)
      reaches := fun v hv => climb v (mem_erase.mp hv).2
      adj := fun i hi => (hl.allowed _ _ (parc hi)).1
      nonempty := card_pos.mp (by omega)
      size_le := by omega
      no_root := fun hv => (hl.allowed _ _ (parc hv)).2.1 rfl
      pinned := fun i hi => (hl.allowed _ _ (parc hi)).2.2 }
  exact ⟨f,rfl,(insert_erase t.root_mem).symm,down_iff⟩

/-- Attach one fresh leaf at an arbitrary vertex of a derivation, keeping the
order of all other grafts and all their parent arcs. -/
private theorem attach {t : ColorTree V} (ht : t.Valid G r) {p i : V}
    (hp : p ∈ t.vertices) (hi : i ∉ t.vertices) (ha : Allowed G r p i) :
    ∃ s : ColorTree V, s.Valid G r ∧ s.root = t.root ∧
      s.vertices = insert i t.vertices ∧ s.arcs = insert (p,i) t.arcs := by
  classical
  induction t with
  | leaf a =>
    obtain rfl := mem_singleton.mp hp
    refine ⟨join (leaf p) (leaf i),⟨trivial,trivial,?_,ha⟩,rfl,?_,?_⟩
    · simpa [vertices,Finset.disjoint_singleton_right,ne_comm] using hi
    · ext; simp [vertices,or_comm]
    · simp [arcs,root]
  | join a b ia ib =>
    obtain ⟨hA,hB,hd,he⟩ := ht
    have hia : i ∉ a.vertices := fun h => hi (mem_union_left _ h)
    have hib : i ∉ b.vertices := fun h => hi (mem_union_right _ h)
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨s,hs,hr,hv,harc⟩ := ia hA hp hia
      refine ⟨join s b,⟨hs,hB,?_,by simpa only [hr] using he⟩,hr,?_,?_⟩
      · simpa [hv,hib] using hd
      · simp [vertices,hv]
      · simp [arcs,harc,hr,Finset.insert_comm]
    · obtain ⟨s,hs,hr,hv,harc⟩ := ib hB hp hib
      refine ⟨join a s,⟨hA,hs,?_,by simpa only [hr] using he⟩,rfl,?_,?_⟩
      · simpa [hv,hia] using hd
      · ext; simp [vertices,hv]
      · ext; simp [arcs,harc,hr,or_left_comm]

end ColorTree

/-- Construct a derivation from the piece by repeatedly attaching a fresh
vertex whose proposed parent has already been inserted. -/
theorem Piece.exists_colorTree (f : Piece G r B) :
    ∃ t : ColorTree V, t.Valid G r ∧ t.Represents f := by
  classical
  let Good (S : Finset V) := ∃ t : ColorTree V, t.Valid G r ∧ t.root = f.root ∧
    t.vertices = insert f.root S ∧ ∀ u v, (u, v) ∈ t.arcs ↔ v ∈ S ∧ f.parent v = u
  have seed : Good ∅ := ⟨.leaf f.root,trivial,rfl,by simp [ColorTree.vertices],
    fun _ _ => by simp [ColorTree.arcs]⟩
  have grow (S : Finset V) (hsub : S ⊆ f.covered) (hs : Good S) (missing : S ≠ f.covered) :
      ∃ i ∈ f.covered, i ∉ S ∧ Good (insert i S) := by
    have nextChild (v : V) (hv : v ∈ f.covered) (hn : v ∉ S) (k : ℕ)
        (hk : f.parent^[k] v = f.root) :
        ∃ i ∈ f.covered, i ∉ S ∧ f.parent i ∈ insert f.root S := by
      induction k generalizing v with
      | zero => exact False.elim (f.root_notMem (hk ▸ hv))
      | succ k ih =>
        by_cases h : f.parent v ∈ insert f.root S
        · exact ⟨v,hv,hn,h⟩
        · have hf := f.parent_mem v hv
          exact ih _ (hf.resolve_left (fun he => h (mem_insert.mpr (Or.inl he))))
            (fun hp => h (mem_insert_of_mem hp)) (by simpa [iterate_succ_apply] using hk)
    have hnsub : ¬ f.covered ⊆ S := fun h => missing (Subset.antisymm hsub h)
    obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp hnsub
    obtain ⟨k,hk⟩ := f.reaches v hv
    obtain ⟨i,hi,hni,hpi⟩ := nextChild v hv hn k hk
    obtain ⟨t,ht,hr,htv,harc⟩ := hs
    have ha : ColorTree.Allowed G r (f.parent i) i :=
      ⟨f.adj i hi,fun he => f.no_root (he ▸ hi),f.pinned i hi⟩
    obtain ⟨s,hsv,hsr,hsvs,hsa⟩ := ColorTree.attach ht (htv ▸ hpi)
      (by simpa [htv,hni] using (show i ≠ f.root from fun h => f.root_notMem (h ▸ hi))) ha
    refine ⟨i,hi,hni,s,hsv,hsr.trans hr,by simp [hsvs,htv,insert_comm],?_⟩
    intro u v
    simp only [hsa,mem_insert,Prod.mk.injEq,harc]
    grind
  let rec finish (S : Finset V) (hsub : S ⊆ f.covered) (hs : Good S) : Good f.covered := by
    by_cases done_ : S = f.covered
    · exact done_ ▸ hs
    · obtain ⟨i,hi,hn,hnew⟩ := grow S hsub hs done_
      exact finish (insert i S) (insert_subset hi hsub) hnew
    termination_by f.covered.card - S.card
    decreasing_by
      rw [card_insert_of_notMem hn]
      have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,done_⟩)
      omega
  obtain ⟨t,ht,hr,hv,ha⟩ := finish ∅ (empty_subset _) seed
  exact ⟨t,ht,hr,hv,ha⟩

end
end MWISTMLST.MLST

