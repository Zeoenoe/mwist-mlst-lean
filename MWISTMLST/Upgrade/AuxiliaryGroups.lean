module

public import MWISTMLST.Upgrade.RootedGroups
public import MWISTMLST.Upgrade.GroupedCut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
open Finset Sym2
namespace GroupTree
variable {E : Type*}

private def nodeList (g : List E) (hg : g.length ≤ 16) (ts : List (GroupTree E))
    (ht : ts.length ≤ 17) : GroupTree E :=
  .node g (by simpa using hg) ⟨ts.length,by omega⟩ ts.get

private theorem nodeList_contents (g : List E) (hg : g.length ≤ 16) (ts : List (GroupTree E))
    (ht : ts.length ≤ 17) : (nodeList g hg ts ht).contents = (g : Multiset E) +
      (ts.map contents).sum := by
  unfold nodeList contents
  congr 1
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map ts contents)

/-- Pack the branches of one parent into a chain of groups. A terminal empty
node has no label and cannot become an emitted piece at a positive cutoff. -/
private def pack (l : List (E × GroupTree E)) : GroupTree E :=
  if l.length = 0 then nodeList [] (by simp) [] (by simp) else
    nodeList ((l.take 16).map Prod.fst) (by simp)
      (pack (l.drop 16) :: (l.take 16).map Prod.snd) (by simp)
termination_by l.length
decreasing_by simp; omega

private def branchMass (x : E × GroupTree E) : Multiset E := {x.1} + x.2.contents

private theorem batchMass (l : List (E × GroupTree E)) :
    (l.map branchMass).sum = ((l.map Prod.fst : List E) : Multiset E) +
      (l.map fun x => x.2.contents).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih,branchMass]
    change _ = (({a.1} : Multiset E) + ↑(l.map Prod.fst)) + _
    ac_rfl

private theorem pack_contents (l : List (E × GroupTree E)) :
    (pack l).contents = (l.map branchMass).sum := by
  rw [pack]; split
  · rename_i h; simp [List.length_eq_zero_iff.mp h,nodeList_contents]
  · rw [nodeList_contents]
    have tail := pack_contents (l.drop 16)
    have decomp := congrArg (fun s : List (E × GroupTree E) => (s.map branchMass).sum)
      (List.take_append_drop 16 l)
    simp only [List.map_append,List.sum_append] at decomp
    rw [← decomp, batchMass (l.take 16)]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,tail]
    ac_rfl
termination_by l.length
decreasing_by simp; omega

variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section

private def atVertex (ch : V → Finset V) (rank : V → ℕ)
    (smaller : ∀ v u, u ∈ ch v → rank u < rank v) (edge : V → E) (v : V) : GroupTree E :=
  pack ((ch v).attach.toList.map fun u => (edge u.val, atVertex ch rank smaller edge u.val))
termination_by rank v
decreasing_by exact smaller _ _ u.property

private theorem atVertex_contents (ch : V → Finset V) (rank : V → ℕ)
    (smaller : ∀ v u, u ∈ ch v → rank u < rank v) (edge : V → E) (v : V) :
    (atVertex ch rank smaller edge v).contents =
      ∑ u ∈ ch v, ({edge u} + (atVertex ch rank smaller edge u).contents : Multiset E) := by
  conv_lhs => rw [atVertex,pack_contents]
  simp only [List.map_map,Function.comp_def,branchMass,Finset.sum_map_toList]
  exact Finset.sum_attach (ch v) (fun u => ({edge u} : Multiset E) + (atVertex ch rank smaller edge u).contents)

/-- All endpoints of P can be reached from its anchor using only P:
the property holds in every graph that contains the edges of P. -/
def anchored (v : V) (P : Multiset (Sym2 V)) : Prop :=
  ∀ (K : SimpleGraph V), (∀ e ∈ P, e ∈ K.edgeSet) →
    ∀ e ∈ P, ∀ u ∈ e, K.Reachable v u

private def attached (v : V) : GroupTree (Sym2 V) → Prop
  | .node g _ _ c => anchored v g ∧ ∀ i, ∃ u,
      (u = v ∨ ∃ e ∈ g, u ∈ e) ∧ attached u (c i)

private theorem anchored_cut (v : V) (t : GroupTree (Sym2 V)) (ht : attached v t) (B : ℕ) :
    anchored v (t.cut B).2 ∧ ∀ P ∈ (t.cut B).1, ∃ u, anchored u P := by
  induction t generalizing v with
  | node g hg n c ih =>
    obtain ⟨hg',hc⟩ := ht
    choose u hu hchild using hc
    have hrec := fun i => ih i (u i) (hchild i)
    let new := g + ∑ i, ((c i).cut B).2
    have reach : anchored v new := by
      intro K hK e he a ha
      have incg : ∀ f ∈ g, f ∈ K.edgeSet := fun f hf => hK _ (Multiset.mem_add.mpr (.inl hf))
      rcases Multiset.mem_add.mp he with h|h
      · exact hg' K incg e h a ha
      · obtain ⟨i,-,hei⟩ := Multiset.mem_sum.mp h
        have left : K.Reachable v (u i) := by
          rcases hu i with eq|⟨f,hf,mem⟩
          · rw [eq]
          · exact hg' K incg _ hf _ mem
        apply left.trans
        apply (hrec i).1 K _ e hei a ha
        intro f hf; exact hK _ (Multiset.mem_add.mpr (.inr (Multiset.mem_sum.mpr ⟨i,mem_univ _,hf⟩)))
    have old : ∀ P ∈ (∑ i, ((c i).cut B).1), ∃ u, anchored u P := by
      intro P hp; obtain ⟨i,-,hi⟩ := Multiset.mem_sum.mp hp
      exact (hrec i).2 P hi
    simp only [cut]
    split
    · refine ⟨by simp [anchored],?_⟩
      intro P hp; rcases Multiset.mem_cons.mp hp with rfl|hp
      · exact ⟨v,reach⟩
      · exact old P hp
    · exact ⟨reach,old⟩

private theorem pack_attached (v : V) (l : List (Sym2 V × GroupTree (Sym2 V)))
    (hl : ∀ x ∈ l, ∃ u, x.1 = s(u,v) ∧ attached u x.2) : attached v (pack l) := by
  rw [pack]; split
  · simp [nodeList, attached, anchored]
  · let g := l.take 16
    have hgroup : ∀ x ∈ g, ∃ u, x.1 = s(u,v) ∧ attached u x.2 :=
      fun x hx => hl x (List.mem_of_mem_take hx)
    constructor
    · intro K hk e he a ha
      have mem : e ∈ g.map Prod.fst := he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      obtain ⟨u,eq,-⟩ := hgroup x hx
      have heK := hk _ he
      rw [eq] at heK
      have adj : K.Adj u v := heK
      rw [eq, Sym2.mem_iff] at ha
      rcases ha with rfl|rfl
      · exact adj.symm.reachable
      · exact SimpleGraph.Reachable.refl _
    · intro i
      let children := pack (l.drop 16) :: g.map Prod.snd
      have hi := children.get_mem i
      rcases List.mem_cons.mp hi with he|he
      · refine ⟨v,.inl rfl,?_⟩
        change attached v (children.get i)
        rw [he]
        exact pack_attached v _ (fun x h => hl _ (List.mem_of_mem_drop h))
      · obtain ⟨x,hx,eq⟩ := List.mem_map.mp he
        obtain ⟨u,hu,ht⟩ := hgroup x hx
        refine ⟨u,.inr ⟨x.1,List.mem_map.mpr ⟨x,hx,rfl⟩,by simp [hu]⟩,?_⟩
        change attached u (children.get i)
        rw [← eq]; exact ht
termination_by l.length
decreasing_by simp; omega

private theorem atVertex_attached (ch : V → Finset V) (rank : V → ℕ)
    (smaller : ∀ v u, u ∈ ch v → rank u < rank v) (p : V → V)
    (parent : ∀ v u, u ∈ ch v → p u = v) (v : V) :
    attached v (atVertex ch rank smaller (fun u => s(u,p u)) v) := by
  rw [atVertex]
  apply pack_attached
  intro x hx
  obtain ⟨u,-,eq⟩ := List.mem_map.mp hx
  subst x
  exact ⟨u.val,by simp [parent v u.val u.property],
    atVertex_attached ch rank smaller p parent u.val⟩
termination_by rank v
decreasing_by exact smaller _ _ u.property

/-- Construct the bounded-arity auxiliary tree from a rooted *spanning tree*
of G. Its payload multiset is exactly T, including multiplicities. -/
private theorem make_from_tree {G : SimpleGraph V} {T : Finset (Sym2 V)} (hT : T ∈ trees G)
    (r : V) : ∃ t : GroupTree (Sym2 V), attached r t ∧ t.contents = T.val := by
  classical
  obtain ⟨p,depth,_,hp,himage,-⟩ := rootedGroups_of_tree hT r
  let other := ({r}ᶜ : Finset V)
  let ch := fun v => other.filter fun u => p u = v
  let rank := fun u => univ.sup depth - depth u
  have smaller : ∀ v u, u ∈ ch v → rank u < rank v := by
    intro v u hu
    obtain ⟨hne,eq⟩ := mem_filter.mp hu
    have hlt := (hp u (by simpa [other] using hne)).2
    have hb : depth u ≤ univ.sup depth := le_sup (mem_univ u)
    change p u = v at eq
    rw [eq] at hlt
    dsimp [rank]; omega
  let edge := fun u => s(u,p u)
  let t := atVertex ch rank smaller edge
  refine ⟨t r,atVertex_attached ch rank smaller p (fun _ _ h => (mem_filter.mp h).2) r,?_⟩
  have inj : Set.InjOn edge (other : Set V) := by
    intro u hu v hv h
    obtain (h|h) := Sym2.eq_iff.mp h
    · exact h.1
    · have a := (hp u (by simpa [other] using hu)).2
      have b := (hp v (by simpa [other] using hv)).2
      rw [h.2] at a; rw [← h.1] at b; omega
  have sumEq : (∑ v, (t v).contents) =
      ∑ u ∈ other, ({edge u} + (t u).contents : Multiset (Sym2 V)) := by
    calc
      _ = ∑ v, ∑ u ∈ other with p u = v, ({edge u} + (t u).contents : Multiset _) :=
        sum_congr rfl fun v _ => atVertex_contents ch rank smaller edge v
      _ = _ := by simp only [Finset.sum_filter]; rw [Finset.sum_comm]; simp
  have rest : other = univ.erase r := by ext u; simp [other]
  rw [← Finset.sum_erase_add _ _ (mem_univ r), ← rest, sum_add_distrib, add_comm] at sumEq
  have eq := add_right_cancel sumEq
  rw [← himage]
  change (t r).contents = (other.image edge).val
  rw [eq, ← Finset.sum_image inj]
  simp

theorem from_spanning_tree {G : SimpleGraph V} {T : Finset (Sym2 V)} (hT : T ∈ trees G)
    (r : V) : ∃ t : GroupTree (Sym2 V), t.contents = T.val := by
  obtain ⟨t,-,he⟩ := make_from_tree hT r
  exact ⟨t,he⟩

/-- The actual cut of the constructed auxiliary tree counts every input
edge once, with the residual and full-piece capacities of the manuscript. -/
theorem cut_spanning_tree {G : SimpleGraph V} {T : Finset (Sym2 V)}
    (hT : T ∈ trees G) (r : V) {B : ℕ} (hB : 0 < B) :
    ∃ t : GroupTree (Sym2 V), (t.cut B).1.sum + (t.cut B).2 = T.val ∧
      (t.cut B).2.card < B ∧ B*(t.cut B).1.card ≤ T.card ∧
      anchored r (t.cut B).2 ∧
      ∀ P ∈ (t.cut B).1, B ≤ P.card ∧ P.card ≤ 16+17*(B-1) ∧ ∃ u, anchored u P := by
  obtain ⟨t,ha,eq⟩ := make_from_tree hT r
  obtain ⟨hm,hr,hp⟩ := t.cut_spec hB
  obtain ⟨ar,ap⟩ := anchored_cut r t ha B
  exact ⟨t,hm.trans eq,hr,by simpa [eq] using t.fullPieceCount hB,ar,
    fun P h => ⟨(hp P h).1,(hp P h).2,ap P h⟩⟩

end
end GroupTree
end MWISTMLST.Upgrade.Leaf
