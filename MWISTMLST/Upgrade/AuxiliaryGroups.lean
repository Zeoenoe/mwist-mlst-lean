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

/-- With the child itself as the edge label, each block is oriented toward
its anchor, including the residual block at a chain continuation. -/
private def routed (p : V → V) (v : V) : GroupTree V → Prop
  | .node g _ _ c => (∀ x ∈ g, p x = v) ∧
      ∀ i, ∃ u, (u = v ∨ u ∈ g) ∧ routed p u (c i)

private theorem pack_routed (p : V → V) (v : V) (l : List (V × GroupTree V))
    (hl : ∀ x ∈ l, p x.1 = v ∧ routed p x.1 x.2) : routed p v (pack l) := by
  rw [pack]; split
  · simp [nodeList,routed]
  · let g := l.take 16
    have good : ∀ x ∈ g, p x.1 = v ∧ routed p x.1 x.2 :=
      fun x hx => hl x (List.mem_of_mem_take hx)
    constructor
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (show x ∈ g.map Prod.fst from hx)
      exact (good y hy).1
    · intro i
      let kids := pack (l.drop 16) :: g.map Prod.snd
      have hi := kids.get_mem i
      rcases List.mem_cons.mp hi with he|he
      · refine ⟨v,Or.inl rfl,?_⟩
        change routed p v (kids.get i)
        rw [he]; exact pack_routed p v _ (fun x hx => hl x (List.mem_of_mem_drop hx))
      · obtain ⟨x,hx,eq⟩ := List.mem_map.mp he
        refine ⟨x.1,Or.inr (List.mem_map.mpr ⟨x,hx,rfl⟩),?_⟩
        change routed p x.1 (kids.get i)
        rw [← eq]; exact (good x hx).2
termination_by l.length
decreasing_by simp; omega

private theorem atVertex_routed (ch : V → Finset V) (rank : V → ℕ)
    (smaller : ∀ v u, u ∈ ch v → rank u < rank v) (p : V → V)
    (h : ∀ v u, u ∈ ch v → p u = v) (v : V) :
    routed p v (atVertex ch rank smaller id v) := by
  rw [atVertex]; apply pack_routed
  intro x hx
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨h v u u.property, atVertex_routed ch rank smaller p h u⟩
termination_by rank v
decreasing_by exact smaller _ _ u.property

def pointsTo (p : V → V) (v : V) (P : Multiset V) : Prop :=
  ∀ u ∈ P, p u = v ∨ p u ∈ P

private theorem routed_cut (p : V → V) (v : V) (t : GroupTree V)
    (ht : routed p v t) (B : ℕ) :
    pointsTo p v (t.cut B).2 ∧ ∀ P ∈ (t.cut B).1, ∃ u, pointsTo p u P := by
  induction t generalizing v with
  | node g hg n c ih =>
    obtain ⟨hg',hc⟩ := ht
    choose u hu hchild using hc
    have subcut := fun i => ih i (u i) (hchild i)
    let new := g + ∑ i, ((c i).cut B).2
    have fromG {x} (h : x ∈ g) : x ∈ new := Multiset.mem_add.mpr (Or.inl h)
    have fromC {x} (i) (h : x ∈ ((c i).cut B).2) : x ∈ new :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_sum.mpr ⟨i,mem_univ _,h⟩))
    have good : pointsTo p v new := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx|hx
      · exact Or.inl (hg' _ hx)
      obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hx
      rcases (subcut i).1 _ hi with eq|hin
      · rw [eq]; exact (hu i).imp_right fromG
      · exact Or.inr (fromC i hin)
    have old : ∀ P ∈ ∑ i, ((c i).cut B).1, ∃ u, pointsTo p u P := by
      intro P hp; obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hp
      exact (subcut i).2 _ hi
    simp only [cut]; split
    · refine ⟨by simp [pointsTo],?_⟩
      intro P hp; rcases Multiset.mem_cons.mp hp with rfl|hp
      · exact ⟨v,good⟩
      · exact old _ hp
    · exact ⟨good,old⟩

def credit (s k : ℕ) := if 16 ≤ k then k else k-s
def pieceValue (p : V → V) (v : V) (s : ℕ) (P : Multiset V) :=
  credit s (P.countP fun u => p u = v)

private def value (f : Multiset E → ℕ) : GroupTree E → ℕ
  | .node g _ _ c => f g + ∑ i, value f (c i)

private theorem value_cut (f : Multiset E → ℕ) (zero : f 0 = 0)
    (merge : ∀ x y, f x + f y ≤ f (x+y)) (B : ℕ) (t : GroupTree E) :
    value f t ≤ (((t.cut B).1).map f).sum + f (t.cut B).2 := by
  have merges {I : Type} (S : Finset I) (g : I → Multiset E) :
      (∑ i ∈ S, f (g i)) ≤ f (∑ i ∈ S, g i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [zero]
    | insert i S hi ih => simpa [hi] using (Nat.add_le_add_left ih (f (g i))).trans (merge _ _)
  induction t with
  | node g hg n c ih =>
    let done := ∑ i, ((c i).cut B).1
    let new := g + ∑ i, ((c i).cut B).2
    have doneEq : (done.map f).sum = ∑ i, ((((c i).cut B).1).map f).sum :=
      map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)) _ _
    have grow := (Nat.add_le_add_left (merges univ (fun i => ((c i).cut B).2)) (f g)).trans (merge _ _)
    have hs := sum_le_sum (s := univ) (fun i _ => ih i)
    rw [sum_add_distrib,← doneEq] at hs
    have fin : f g + (∑ i, value f (c i)) ≤ (done.map f).sum + f new := by
      change f g + (∑ i, value f (c i)) ≤ (done.map f).sum + f (g + ∑ i, ((c i).cut B).2)
      omega
    change f g + (∑ i, value f (c i)) ≤ _
    simp only [cut]; split <;> simp only [Multiset.map_cons,Multiset.sum_cons,zero,Nat.add_zero]
    · simpa only [new,done,add_comm (f (g + _))] using fin
    · exact fin

private theorem value_nodeList (f : Multiset E → ℕ) (g : List E) (hg) (ts : List (GroupTree E)) (ht) :
    value f (nodeList g hg ts ht) = f g + (ts.map (value f)).sum := by
  unfold nodeList value
  congr 1
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map ts (value f))

private theorem pack_value (p : V → V) (v w : V) (s : ℕ) (l : List (V × GroupTree V))
    (h : ∀ x ∈ l, p x.1 = v) :
    (if v = w then l.length-s else 0) + (l.map (fun x => value (pieceValue p w s) x.2)).sum ≤
      value (pieceValue p w s) (pack l) := by
  rw [pack]; by_cases he : l.length = 0
  · simp [List.length_eq_zero_iff.mp he,nodeList,value,pieceValue,credit]
  · rw [ite_eq_right_iff.mpr (fun h => (he h).elim)]
    let g := l.take 16
    let tail := l.drop 16
    let next := fun x : V × GroupTree V => value (pieceValue p w s) x.2
    have ih := pack_value p v w s tail (fun x hx => h x (List.mem_of_mem_drop hx))
    have listEq : (l.map next).sum = (g.map next).sum + (tail.map next).sum := by
      rw [← List.sum_append,← List.map_append,List.take_append_drop]
    change (if v = w then l.length-s else 0) + (l.map next).sum ≤ _
    rw [listEq,value_nodeList]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
    change _ ≤ pieceValue p w s (g.map Prod.fst) + (value (pieceValue p w s) (pack tail) + (g.map next).sum)
    change (if v = w then tail.length - s else 0) + (tail.map next).sum ≤ _ at ih
    by_cases eq : v = w
    · subst w
      have cnt : (g.map Prod.fst : Multiset V).countP (fun u => p u = v) = g.length := by
        rw [Multiset.countP_eq_card.mpr]
        · simp
        · intro u hu; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (show u ∈ g.map Prod.fst from hu)
          exact h x (List.mem_of_mem_take hx)
      have gl : g.length = min 16 l.length := List.length_take
      have tl : tail.length = l.length-16 := List.length_drop
      simp only [pieceValue,cnt,credit,ite_true,gl] at ⊢
      simp only [ite_true,tl] at ih
      split_ifs <;> omega
    · simp [eq] at ih ⊢; omega
termination_by l.length
decreasing_by simp [tail]; omega

/-- Grouped decomposition with child labels. Flattening produces precisely
the nonroot vertices, not just the total number of parent assignments. -/
theorem routedPartition {G : SimpleGraph V} {T : Finset (Sym2 V)} (hT : T ∈ trees G)
    (r : V) {B : ℕ} (hB : 0 < B) :
    ∃ (p : V → V) (level : V → ℕ) (t : GroupTree V),
      (∀ u, u ≠ r → G.Adj u (p u) ∧ level (p u) < level u) ∧
      (({r}ᶜ : Finset V).image fun u => s(u,p u)) = T ∧
      (t.cut B).1.sum + (t.cut B).2 = ({r}ᶜ : Finset V).val ∧
      (t.cut B).2.card < B ∧ B*(t.cut B).1.card ≤ T.card ∧
      pointsTo p r (t.cut B).2 ∧
      (∀ P ∈ (t.cut B).1, B ≤ P.card ∧ P.card ≤ 16+17*(B-1) ∧ ∃ u, pointsTo p u P) ∧
      ∀ v s, ((({r}ᶜ : Finset V).filter fun u => p u = v).card - s) ≤
        (((t.cut B).1).map (pieceValue p v s)).sum + pieceValue p v s (t.cut B).2 := by
  classical
  obtain ⟨p,d,_,hp,himage,_⟩ := rootedGroups_of_tree hT r
  let other := ({r}ᶜ : Finset V)
  let ch := fun v => other.filter fun u => p u = v
  let rank := fun u => univ.sup d - d u
  have smaller : ∀ v u, u ∈ ch v → rank u < rank v := by
    intro v u hu; obtain ⟨hn,eq⟩ := mem_filter.mp hu
    have hd := (hp u (by simpa [other] using hn)).2
    have hb : d u ≤ univ.sup d := le_sup (mem_univ u)
    change p u = v at eq; rw [eq] at hd; dsimp [rank]; omega
  let t := atVertex ch rank smaller id
  have sumEq : (∑ v, (t v).contents) = ∑ u ∈ other, ({u} + (t u).contents : Multiset V) := by
    calc
      _ = ∑ v, ∑ u ∈ other with p u = v, ({u} + (t u).contents : Multiset V) :=
        sum_congr rfl fun v _ => atVertex_contents ch rank smaller id v
      _ = _ := by simp only [Finset.sum_filter]; rw [Finset.sum_comm]; simp
  have rest : other = univ.erase r := by ext u; simp [other]
  rw [← Finset.sum_erase_add _ _ (mem_univ r), ← rest, sum_add_distrib, add_comm] at sumEq
  have contents : (t r).contents = other.val := by simpa using add_right_cancel sumEq
  have ⟨hm,hr,hp'⟩ := (t r).cut_spec hB
  have ⟨rr,ff⟩ := routed_cut p r (t r) (atVertex_routed ch rank smaller p
    (fun _ _ h => (mem_filter.mp h).2) r) B
  refine ⟨p,d,t r,hp,himage,hm.trans contents,hr,?_,rr,?_,?_⟩
  · simpa [contents,other,Finset.card_compl,tree_card hT] using (t r).fullPieceCount hB
  · exact fun P h => ⟨(hp' P h).1,(hp' P h).2,ff P h⟩
  · intro w s
    let f := pieceValue p w s
    have localBound (v : V) : (if v = w then (ch v).card-s else 0) +
        (∑ u ∈ ch v, value f (t u)) ≤ value f (t v) := by
      let l := (ch v).attach.toList.map fun u => (u.val,t u.val)
      have hh (x) (hx : x ∈ l) : p x.1 = v := by
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx; exact (mem_filter.mp u.property).2
      have h := pack_value p v w s l hh
      have tv : t v = pack l := by
        change atVertex ch rank smaller id v = _
        rw [atVertex]; rfl
      rw [tv]
      have ls : l.length = (ch v).card := by simp [l]
      have es : (l.map (fun x => value (pieceValue p w s) x.2)).sum = ∑ u ∈ ch v, value f (t u) := by
        simp only [l,List.map_map,Function.comp_def,Finset.sum_map_toList]
        exact Finset.sum_attach (ch v) (fun u => value f (t u))
      rwa [ls,es] at h
    have sumAll := sum_le_sum (s := univ) (fun v _ => localBound v)
    rw [sum_add_distrib] at sumAll
    have exch : ∑ v, ∑ u ∈ ch v, value f (t u) = ∑ u ∈ other, value f (t u) := by
      simp only [ch,Finset.sum_filter]; rw [Finset.sum_comm]; simp
    rw [exch] at sumAll
    simp only [Finset.sum_ite_eq',mem_univ,ite_true] at sumAll
    rw [← Finset.sum_erase_add _ (fun v => value f (t v)) (mem_univ r),← rest] at sumAll
    have merge (x y : Multiset V) : f x + f y ≤ f (x+y) := by
      simp only [f,pieceValue,Multiset.countP_add,credit]; split_ifs <;> omega
    have hl := value_cut f (by simp [f,pieceValue,credit]) merge B (t r)
    change (ch w).card - s ≤ _
    exact (show (ch w).card - s ≤ value f (t r) by omega).trans hl

end
end GroupTree
end MWISTMLST.Upgrade.Leaf
