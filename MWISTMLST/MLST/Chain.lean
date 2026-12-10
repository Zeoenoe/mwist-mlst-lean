module

public import MWISTMLST.MLST.Leaves
import Mathlib.Tactic

/-! # Replacing a degree-two chain (Section 5.1)

The two ports of the chain are kept distinct even when they attach to the
same vertex of the remaining graph. The finite index counts the interior
vertices in excess of the two retained by the reduction.
-/

@[expose] public section
namespace MWISTMLST
open SimpleGraph Finset
noncomputable section

abbrev ChainVertex (V : Type*) (k : ℕ) := V ⊕ Fin (k + 2)

def ports {V : Type*} (a b : V) (P Q : Prop) (k : ℕ)
    (u : V) (i : Fin (k + 2)) : Prop :=
  (u = a ∧ i = 0 ∧ P) ∨ (u = b ∧ i = Fin.last (k + 1) ∧ Q)

def chainState {V : Type*} (C : SimpleGraph V) (a b : V) (P Q I : Prop) (k : ℕ) :
    SimpleGraph (ChainVertex V k) where
  Adj
    | .inl u, .inl v => C.Adj u v
    | .inl u, .inr i | .inr i, .inl u => ports a b P Q k u i
    | .inr i, .inr j => I ∧ (pathGraph (k + 2)).Adj i j
  symm := ⟨by rintro (u|i) (v|j) h <;> first | exact h | exact h.symm | exact ⟨h.1,h.2.symm⟩⟩
  loopless := ⟨by rintro (v|i) <;> simp⟩

/-- Glue a path of `k + 2` fresh interior vertices to two specified vertices
of the core. This includes a chain returning to the same core vertex. -/
def chainGraph {V : Type*} (C : SimpleGraph V) (a b : V) (k : ℕ) :
    SimpleGraph (ChainVertex V k) := chainState C a b True True True k

private def relocate {V : Type*} (k j : ℕ) : ChainVertex V k → ChainVertex V j
  | .inl v => .inl v
  | .inr i => .inr (if i = 0 then 0 else Fin.last (j + 1))

private lemma last_ne_zero (k : ℕ) : Fin.last (k + 1) ≠ (0 : Fin (k + 2)) := by
  intro h
  have := congrArg Fin.val h
  simp at this

private lemma transportReach {A B : Type*} {H : SimpleGraph A} {K : SimpleGraph B} (f : A → B)
    (h : ∀ {u v}, H.Adj u v → K.Reachable (f u) (f v)) {u v} (huv : H.Reachable u v) :
    K.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => rfl
  | cons he _ ih => exact (h he).trans ih

private theorem interior_reachable {V : Type*} (C : SimpleGraph V) (a b : V) (P Q : Prop) (k : ℕ)
    (i j : Fin (k + 2)) :
    (chainState C a b P Q True k).Reachable (.inr i) (.inr j) :=
  transportReach Sum.inr (fun {u v} he =>
    (show (chainState C a b P Q True k).Adj (.inr u) (.inr v) from
    ⟨trivial, he⟩).reachable) (preconnected_pathGraph _ i j)

private theorem acyclic_of_retract_edges {A B : Type*} {H : SimpleGraph A} {K : SimpleGraph B}
    (f : H →g K) (g : B → A) (hg : ∀ {u v}, H.Adj u v → g (f u) = u) (hk : K.IsAcyclic) :
    H.IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v huv
  rw [isBridge_iff]
  intro hreach
  have hbridge := isAcyclic_iff_forall_adj_isBridge.mp hk (f.map_adj huv)
  apply isBridge_iff.mp hbridge
  apply transportReach f _ hreach
  intro x y hxy
  obtain ⟨ha, hb⟩ := deleteEdges_adj.mp hxy
  apply Adj.reachable
  apply deleteEdges_adj.mpr
  refine ⟨f.map_adj ha, ?_⟩
  intro he
  apply hb
  have := congrArg (Sym2.map g) (Set.mem_singleton_iff.mp he)
  exact Set.mem_singleton_iff.mpr (by
    simpa [hg ha, hg ha.symm, hg huv, hg huv.symm] using this)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma ports_shift {a b v : V} {P Q : Prop} {k : ℕ} {i : Fin (k + 2)}
    (h : ports a b P Q k v i) (j : ℕ) :
    ports a b P Q j v (if i = 0 then 0 else Fin.last (j + 1)) := by
  rcases h with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ <;> simp [ports, h]

private theorem degree_sum_indicator {A : Type*} [Fintype A] (H : SimpleGraph A)
    [DecidableRel H.Adj] (x : A) :
    H.degree x = ∑ y, if H.Adj x y then 1 else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← Finset.sum_filter]
  simp [SimpleGraph.neighborFinset_eq_filter]

open Classical in
private lemma core_degree {C : SimpleGraph V} (a b : V) (P Q I : Prop) (k : ℕ)
    (T : SimpleGraph (ChainVertex V k)) [DecidableRel C.Adj] [DecidableRel T.Adj]
    (lo : chainState C a b P Q False k ≤ T) (hi : T ≤ chainState C a b P Q I k) (v : V) :
    T.degree (.inl v) = C.degree v + (if v = a ∧ P then 1 else 0) +
      (if v = b ∧ Q then 1 else 0) := by
  classical
  have row (u : ChainVertex V k) : T.Adj (.inl v) u ↔
      (chainState C a b P Q False k).Adj (.inl v) u := by
    cases u <;> exact ⟨fun h => hi h, fun h => lo h⟩
  have hc : (∑ u : V, if T.Adj (.inl v) (.inl u) then 1 else 0 : ℕ) = C.degree v := by
    rw [degree_sum_indicator C]
    apply sum_congr rfl
    intro u _
    have h : T.Adj (.inl v) (.inl u) ↔ C.Adj v u := row _
    by_cases ha : C.Adj v u <;> simp [h,ha]
  have each (i : Fin (k + 2)) :
      (if ports a b P Q k v i then 1 else 0 : ℕ) =
        (if i = 0 then (if v = a ∧ P then 1 else 0) else 0) +
        (if i = Fin.last (k + 1) then (if v = b ∧ Q then 1 else 0) else 0) := by
    unfold ports
    have := last_ne_zero k
    split_ifs <;> grind
  have hs : (∑ i : Fin (k + 2), if T.Adj (.inl v) (.inr i) then 1 else 0 : ℕ) =
      (∑ i : Fin (k + 2), if ports a b P Q k v i then 1 else 0) := by
    apply sum_congr rfl
    intro i _
    have h : T.Adj (.inl v) (.inr i) ↔ ports a b P Q k v i := row _
    by_cases ha : ports a b P Q k v i <;> simp [h,ha]
  rw [degree_sum_indicator T, Fintype.sum_sum_type, hc, hs]
  simp_rw [each]
  simp [sum_add_distrib, Nat.add_assoc]

omit [DecidableEq V] in
private lemma interior_degree_le (C : SimpleGraph V) (a b : V) (P Q : Prop) (k : ℕ)
    (T : SimpleGraph (ChainVertex V k)) [DecidableRel T.Adj]
    (hi : T ≤ chainState C a b P Q True k) (i : Fin (k + 2)) : T.degree (.inr i) ≤ 2 := by
  classical
  let left : ChainVertex V k := if h : 0 < i.val then .inr ⟨i.val - 1,by omega⟩ else .inl a
  let right : ChainVertex V k := if h : i.val + 1 < k + 2 then .inr ⟨i.val + 1,h⟩ else .inl b
  have hs : T.neighborFinset (.inr i) ⊆ {left, right} := by
    intro u hu
    have ha := hi ((T.mem_neighborFinset _ _).mp hu)
    simp only [mem_insert, mem_singleton]
    cases u with
    | inl v =>
      rcases ha with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
      · exact Or.inl (by simp [left])
      · exact Or.inr (by simp [right])
    | inr j =>
      rcases pathGraph_adj.mp ha.2 with hj | hj
      · right
        have h : i.val + 1 < k + 2 := by omega
        simp [right, hj]
      · left
        have h : 0 < i.val := by omega
        simp [left, h, Fin.ext_iff]
        omega
  exact (Finset.card_le_card hs).trans (Finset.card_le_two)

/-- Fix the core and both port incidences of the particular input tree.
Only interior-to-interior edges vary between the lower and upper bounds. -/
def chainFrame (a b : V) {k : ℕ} (T : SimpleGraph (ChainVertex V k)) (interior : Prop) (j : ℕ) :=
  chainState (T.comap Sum.inl) a b (T.Adj (.inl a) (.inr 0))
    (T.Adj (.inl b) (.inr (Fin.last (k + 1)))) interior j

/-- Complete the fixed forest using only admissible interior edges.
Every such completion preserves the leaf count of the input tree. -/
theorem chain_completion (C : SimpleGraph V) (a b : V) (k j : ℕ)
    (T : SimpleGraph (ChainVertex V k)) (ht : T.IsTree) (hle : T ≤ chainGraph C a b k) :
    (∃ U : SimpleGraph (ChainVertex V j), U.IsTree ∧ U ≤ chainGraph C a b j ∧
      chainFrame a b T False j ≤ U ∧ U ≤ chainFrame a b T True j) ∧
    ∀ U : SimpleGraph (ChainVertex V j), U.IsTree → chainFrame a b T False j ≤ U →
      U ≤ chainFrame a b T True j → (leaves (edges U)).card = (leaves (edges T)).card := by
  classical
  let C' := T.comap Sum.inl
  let P := T.Adj (.inl a) (.inr 0)
  let Q := T.Adj (.inl b) (.inr (Fin.last (k + 1)))
  have bound : T ≤ chainState C' a b P Q True k := by
    rintro (u|i) (v|j) h
    · exact h
    · rcases hle h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
      · exact Or.inl ⟨rfl,rfl,h⟩
      · exact Or.inr ⟨rfl,rfl,h⟩
    · rcases hle h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
      · exact Or.inl ⟨rfl,rfl,h.symm⟩
      · exact Or.inr ⟨rfl,rfl,h.symm⟩
    · exact hle h
  have forced : chainState C' a b P Q False k ≤ T := by
    rintro (u|i) (v|j) h
    · exact h
    · rcases h with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ <;> exact h
    · rcases h with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ <;> exact h.symm
    · exact h.1.elim
  let L := chainState C' a b P Q False j
  let H := chainState C' a b P Q True j
  let hop (m n : ℕ) : chainState C' a b P Q False m →g chainState C' a b P Q False n :=
    ⟨relocate m n, by
      rintro (u|i) (v|w) h
      · exact h
      · exact ports_shift h _
      · exact ports_shift h _
      · exact h.1.elim⟩
  have hacy : L.IsAcyclic := by
    apply acyclic_of_retract_edges (hop j k) (relocate k j) _ (ht.isAcyclic.anti forced)
    rintro (u|i) (v|w) h
    · rfl
    · rfl
    · rcases h with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> simp [hop, relocate]
    · exact h.1.elim
  have forward : ∀ {u v}, T.Adj u v → H.Reachable (relocate k j u) (relocate k j v) := by
    rintro (u|i) (v|w) h
    · exact (show H.Adj (.inl u) (.inl v) from h).reachable
    · apply Adj.reachable
      exact ports_shift (bound h) j
    · apply Adj.reachable
      exact ports_shift (bound h) j
    · exact interior_reachable .. 
  have back (u : ChainVertex V j) : H.Reachable (relocate k j (relocate j k u)) u := by
    cases u with
    | inl => rfl
    | inr i => exact interior_reachable .. 
  have hconn : H.Connected := by
    have : Nonempty (ChainVertex V j) := ⟨.inr 0⟩
    exact ⟨fun u v => (back u).symm.trans
      ((transportReach _ forward (ht.connected.preconnected _ _)).trans (back v))⟩
  have ll : L ≤ H := by
    rintro (u|i) (v|w) h <;> first | exact h | exact h.1.elim
  obtain ⟨U,hL,hU,htree⟩ := hconn.exists_isTree_le_of_le_of_isAcyclic ll hacy
  have hC' : C' ≤ C := fun _ _ h => hle (show T.Adj (.inl _) (.inl _) from h)
  have hupper : H ≤ chainGraph C a b j := by
    rintro (u|i) (v|w) h
    · exact hC' h
    · rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> simp [chainGraph,chainState,ports]
    · rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> simp [chainGraph,chainState,ports]
    · exact h
  refine ⟨⟨U,htree,hU.trans hupper,hL,hU⟩,?_⟩
  intro E hE hEL hEU
  have aux {m : ℕ} (S : SimpleGraph (ChainVertex V m)) (hS : S.IsTree)
      (lo : chainState C' a b P Q False m ≤ S) (hi : S ≤ chainState C' a b P Q True m) :
      (leaves (edges S)).card = 2 + ∑ v : V,
        ((C'.degree v + (if v = a ∧ P then 1 else 0) + (if v = b ∧ Q then 1 else 0)) - 2) := by
    have hh : edges S ∈ trees S := mem_trees.mpr ⟨S, le_rfl,hS,rfl⟩
    have hn : 2 ≤ Fintype.card (ChainVertex V m) := by simp [ChainVertex]; omega
    rw [leaf_count_eq_two_add_sum_excess hh hn, Fintype.sum_sum_type]
    simp_rw [degree_edges, core_degree a b P Q True m S lo hi]
    simp [Nat.sub_eq_zero_of_le (interior_degree_le C' a b P Q m S hi _)]
  exact (aux E hE hEL hEU).trans (aux T ht forced bound).symm

/-- Shorten or expand the input tree. The extension is chosen from fixed
core and port constraints. Leaf preservation follows for every such choice. -/
def transferChainTree (C : SimpleGraph V) (a b : V) (k j : ℕ)
    (T : SimpleGraph (ChainVertex V k)) (ht : T.IsTree) (hle : T ≤ chainGraph C a b k) :
    {U : SimpleGraph (ChainVertex V j) // U.IsTree ∧ U ≤ chainGraph C a b j ∧
      (leaves (edges U)).card = (leaves (edges T)).card ∧
      chainFrame a b T False j ≤ U ∧ U ≤ chainFrame a b T True j} :=
  let facts := chain_completion C a b k j T ht hle
  let U := facts.1.choose
  let h := facts.1.choose_spec
  ⟨U,h.1,h.2.1,facts.2 U h.1 h.2.2.1 h.2.2.2,h.2.2⟩

/-- Lemma 5. Replacing `k + 2` chain interiors by two, or restoring the old
chain, realizes exactly the same leaf counts in genuine spanning trees. -/
theorem lem_mlst_compression (C : SimpleGraph V) (a b : V) (k : ℕ) (d : ℕ) :
    (∃ T ∈ trees (chainGraph C a b k), (leaves T).card = d) ↔
    (∃ U ∈ trees (chainGraph C a b 0), (leaves U).card = d) := by
  have convert (m n : ℕ) (h : ∃ T ∈ trees (chainGraph C a b m), (leaves T).card = d) : 
      ∃ U ∈ trees (chainGraph C a b n), (leaves U).card = d := by
    obtain ⟨T,ht,hd⟩ := h
    obtain ⟨H,hH,hT,rfl⟩ := mem_trees.mp ht
    obtain ⟨U,hu,hle,hcount,_,_⟩ := transferChainTree C a b m n H hT hH
    exact ⟨edges U, mem_trees.mpr ⟨U,hle,hu,rfl⟩, hcount.trans hd⟩
  exact ⟨convert k 0, convert 0 k⟩

theorem compression_optLeaf (C : SimpleGraph V) (a b : V) (k : ℕ) :
    optLeaf (chainGraph C a b k) = optLeaf (chainGraph C a b 0) := by
  apply Nat.le_antisymm <;> apply Finset.sup_le
  · intro T ht
    obtain ⟨U,hU,he⟩ := (lem_mlst_compression C a b k _).mp ⟨T,ht,rfl⟩
    exact he ▸ leaf_count_le_optLeaf hU
  · intro T ht
    obtain ⟨U,hU,he⟩ := (lem_mlst_compression C a b k _).mpr ⟨T,ht,rfl⟩
    exact he ▸ leaf_count_le_optLeaf hU

end
end MWISTMLST
