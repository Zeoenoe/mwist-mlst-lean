module

public import MWISTMLST.Upgrade.CoreCount
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Force a forest while retaining selected leaves of a given comparison
tree. Each protected vertex has at most one prescribed neighbor and that
neighbor must be unprotected. No exchange oracle or output tree is supplied. -/
theorem forceForest_keepLeaves {G : SimpleGraph V} {T : Finset (Sym2 V)}
    (hT : T ∈ trees G) (A : SimpleGraph V) (hA : A ≤ G) (acyc : A.IsAcyclic)
    (L : Finset V) (hL : L ⊆ leaves T) (r : V) (hr : r ∉ L)
    (single : ∀ u ∈ L, (A.neighborSet u).Subsingleton)
    (outside : ∀ u ∈ L, ∀ v, A.Adj u v → v ∉ L) :
    ∃ R ∈ trees G, edges A ⊆ R ∧ L ⊆ leaves R := by
  classical
  obtain ⟨K,hKG,kt,rfl⟩ := mem_trees.mp hT
  have orig (v) (hv : v ∈ L) : (K.neighborSet v).Subsingleton := by
    have h := (Finset.mem_filter.mp (hL hv)).2
    rw [degree_edges] at h
    obtain ⟨a,-,ha⟩ := degree_eq_one_iff_existsUnique_adj.mp h
    exact fun x hx y hy => (ha x hx).trans (ha y hy).symm
  have attachOutside (u) (hu : u ∈ L) : ∃ a, K.Adj u a ∧ a ∉ L := by
    let S : Set V := {v | v = u ∨ v ∉ L}
    have pc : (K.induce S).Preconnected := kt.connected.preconnected.induce_of_degree_eq_one
      (fun v h => orig v (by by_contra hn; exact h (Or.inr hn)))
    let a : S := ⟨u,Or.inl rfl⟩
    let b : S := ⟨r,Or.inr hr⟩
    obtain ⟨walk⟩ := pc a b
    have hn : a ≠ b := by
      intro he
      have eq : u = r := congrArg Subtype.val he
      exact hr (eq ▸ hu)
    have edge := walk.adj_snd (SimpleGraph.Walk.not_nil_of_ne hn)
    have adj : K.Adj u walk.snd.val := edge
    exact ⟨_,adj,walk.snd.property.resolve_left (Ne.symm adj.ne)⟩
  have chooseNeighbor (u : V) (hu : u ∈ L) : ∃ a, G.Adj u a ∧ a ∉ L ∧ ∀ v, A.Adj u v → v = a := by
    by_cases has : ∃ v, A.Adj u v
    · obtain ⟨a,ha⟩ := has
      exact ⟨a,hA ha,outside u hu a ha,fun v hv => single u hu hv ha⟩
    · obtain ⟨a,ha,ho⟩ := attachOutside u hu
      exact ⟨a,hKG ha,ho,fun v h => (has ⟨v,h⟩).elim⟩
  let p := fun u => if h : u ∈ L then (chooseNeighbor u h).choose else r
  have hp (u) (hu : u ∈ L) : G.Adj u (p u) ∧ p u ∉ L ∧ ∀ v, A.Adj u v → v = p u := by
    simpa [p,hu] using (chooseNeighbor u hu).choose_spec
  let H : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ (u ∈ L → v = p u) ∧ (v ∈ L → u = p v)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have sub : A ≤ H := fun {u v} h =>
    ⟨hA h,fun hu => (hp u hu).2.2 _ h,fun hv => (hp v hv).2.2 _ h.symm⟩
  let S : Set V := {v | v ∉ L}
  have pc : (K.induce S).Preconnected := kt.connected.preconnected.induce_of_degree_eq_one
    (fun v h => orig v (by simpa [S] using h))
  let emb : K.induce S →g H := {
    toFun := Subtype.val
    map_rel' := fun {a b} h => ⟨hKG h,fun h => (a.property h).elim,fun h => (b.property h).elim⟩ }
  have toCore (u : V) : ∃ a : S, H.Reachable u a.val := by
    by_cases h : u ∈ L
    · obtain ⟨ha,ho,-⟩ := hp u h
      exact ⟨⟨p u,ho⟩,(show H.Adj u (p u) from ⟨ha,fun _ => rfl,fun he => (ho he).elim⟩).reachable⟩
    · exact ⟨⟨u,h⟩,.refl _⟩
  have hH : H.Connected := by
    letI : Nonempty V := ⟨r⟩
    constructor
    intro u v
    obtain ⟨a,ha⟩ := toCore u
    obtain ⟨b,hb⟩ := toCore v
    exact ha.trans (((pc a b).map emb).trans hb.symm)
  obtain ⟨J,hAJ,hJH,jt⟩ := hH.exists_isTree_le_of_le_of_isAcyclic sub acyc
  refine ⟨edges J,mem_trees.mpr ⟨J,hJH.trans (fun {u v} h => h.1),jt,rfl⟩,
    SimpleGraph.edgeFinset_mono hAJ,?_⟩
  intro u hu
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [degree_edges,degree_eq_one_iff_existsUnique_adj]
  obtain ⟨walk⟩ := jt.connected u r
  have edge := walk.adj_snd (SimpleGraph.Walk.not_nil_of_ne (by intro eq; exact hr (eq ▸ hu)))
  exact ⟨_,edge,fun v hv => ((hJH hv).2.1 hu).trans ((hJH edge).2.1 hu).symm⟩

private theorem arm_bridge (A : SimpleGraph V) {u v : V} (hadj : A.Adj u v)
    (one : (A.neighborSet u).Subsingleton) : A.IsBridge s(u,v) := by
  rw [isBridge_iff]
  rintro ⟨walk⟩
  have hs := deleteEdges_adj.mp (walk.adj_snd (SimpleGraph.Walk.not_nil_of_ne hadj.ne))
  have eq : walk.snd = v := one hs.1 hadj
  exact hs.2 (by simp [eq])

/-- Force any disjoint family of stars, including the manuscript's four-arm
stars. Only centers which were themselves leaves can cost an original leaf.
The center/arm conditions, not an assumed forest partition, imply acyclicity. -/
theorem forceDisjointStars {G : SimpleGraph V} {T : Finset (Sym2 V)} (hT : T ∈ trees G)
    (A : SimpleGraph V) (sub : A ≤ G) (C : Finset V) (nonempty : C.Nonempty)
    (shape : ∀ {u v}, A.Adj u v → (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C))
    (one : ∀ u ∉ C, (A.neighborSet u).Subsingleton) :
    ∃ R ∈ trees G, edges A ⊆ R ∧ leaves T \ C ⊆ leaves R ∧
      (leaves T).card ≤ (leaves R).card + ((leaves T) ∩ C).card := by
  classical
  have acyc : A.IsAcyclic := by
    apply isAcyclic_iff_forall_adj_isBridge.mpr
    intro u v h
    rcases shape h with hc|hc
    · rw [Sym2.eq_swap]; exact arm_bridge A h.symm (one _ hc.2)
    · exact arm_bridge A h (one _ hc.2)
  obtain ⟨r,hr⟩ := nonempty
  obtain ⟨R,hR,hA,hL⟩ := forceForest_keepLeaves hT A sub acyc (leaves T \ C)
    sdiff_subset r (by simp [hr]) (fun u hu => one _ (mem_sdiff.mp hu).2) (by
      intro u hu v h hv
      rcases shape h with hc|hc
      · exact (mem_sdiff.mp hu).2 hc.1
      · exact (mem_sdiff.mp hv).2 hc.1)
  refine ⟨R,hR,hA,hL,?_⟩
  have hc := Finset.card_sdiff_add_card_inter (leaves T) C
  have := Finset.card_le_card hL
  omega

/-- Four forced arms at each originally nonleaf center give one unit of
excess branching per center on a tree that is still globally optimal. -/
theorem forceFourArms_on_optimum {G : SimpleGraph V} {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (opt : (leaves T).card = optLeaf G) (A : SimpleGraph V) (sub : A ≤ G)
    (C : Finset V) (nonempty : C.Nonempty) (keep : Disjoint (leaves T) C)
    (shape : ∀ {u v}, A.Adj u v → (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C))
    (one : ∀ u ∉ C, (A.neighborSet u).Subsingleton) (four : ∀ u ∈ C, 4 ≤ degree (edges A) u) :
    ∃ R ∈ trees G, edges A ⊆ R ∧ (leaves R).card = optLeaf G ∧ C.card ≤ branchExcess R := by
  classical
  obtain ⟨R,hR,inc,-,hcard⟩ := forceDisjointStars ht A sub C nonempty shape one
  rw [Finset.disjoint_iff_inter_eq_empty.mp keep,Finset.card_empty,Nat.add_zero,opt] at hcard
  refine ⟨R,hR,inc,(leaf_count_le_optLeaf hR).antisymm hcard,?_⟩
  have h (v : V) : (if v ∈ C then 1 else 0) ≤ degree R v - 3 := by
    split_ifs with h
    · have hd : degree (edges A) v ≤ degree R v := card_le_card (filter_subset_filter _ inc)
      have hv := four v h
      omega
    · exact Nat.zero_le _
  simpa [branchExcess] using (sum_le_sum (s := (univ : Finset V)) (fun v _ => h v))

end
end MWISTMLST.Upgrade.Leaf
