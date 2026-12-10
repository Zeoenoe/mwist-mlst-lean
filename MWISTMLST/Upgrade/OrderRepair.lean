module

public import MWISTMLST.Upgrade.CoreCount
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private def arcs (A : Finset V) (p : V → V) :=
  SimpleGraph.fromRel fun u v => u ∈ A ∧ p u = v

omit [Fintype V] [DecidableEq V] in
private theorem arcs_mono {A B : Finset V} (h : A ⊆ B) (p : V → V) :
    arcs A p ≤ arcs B p := by
  intro u v adj
  obtain ⟨ne,h'|h'⟩ := (fromRel_adj _ _ _).mp adj
  · exact (fromRel_adj _ _ _).mpr ⟨ne,Or.inl ⟨h h'.1,h'.2⟩⟩
  · exact (fromRel_adj _ _ _).mpr ⟨ne,Or.inr ⟨h h'.1,h'.2⟩⟩

omit [Fintype V] in
/-- In a functional digraph with strictly descending retained arcs, the
underlying graph is a forest. Delete a highest tail; it has no retained child. -/
private theorem descendingForest (A : Finset V) (p : V → V) (rank : V → ℕ)
    (desc : ∀ u ∈ A, rank (p u) < rank u) : (arcs A p).IsAcyclic := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ne
    · have eq : arcs (∅ : Finset V) p = ⊥ := by ext; simp [arcs,fromRel_adj]
      simp [eq]
    obtain ⟨u,hu,top⟩ := A.exists_max_image rank ne
    let B := A.erase u
    have hu' := desc u hu
    have neq : u ≠ p u := by intro he; simp [← he] at hu'
    have forest := ih B (erase_ssubset hu) (fun w hw => desc w (mem_of_mem_erase hw))
    have isolated (v : V) : ¬ (arcs B p).Adj u v := by
      intro hv
      rcases (fromRel_adj _ _ _).mp hv with ⟨_,h|h⟩
      · exact (notMem_erase u A) h.1
      · have hm := mem_of_mem_erase h.1
        have lt := desc v hm
        rw [h.2] at lt
        exact (not_lt_of_ge (top v hm)) lt
    have nr : ¬ (arcs B p).Reachable u (p u) := by
      rintro ⟨w⟩
      exact isolated _ (w.adj_snd (Walk.not_nil_of_ne neq))
    apply (forest.sup_edge_of_not_reachable nr).anti
    have inc : edge u (p u) ≤ arcs B p ⊔ edge u (p u) := le_sup_right
    have ed : (arcs B p ⊔ edge u (p u)).Adj u (p u) :=
      inc ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,neq⟩)
    have keep {x y : V} (hx : x ∈ A) (hy : p x = y) (nxy : x ≠ y) :
        (arcs B p ⊔ edge u (p u)).Adj x y := by
      by_cases eq : x = u
      · subst x; subst y; exact ed
      · exact Or.inl ((fromRel_adj _ _ _).mpr ⟨nxy,Or.inl ⟨mem_erase.mpr ⟨eq,hx⟩,hy⟩⟩)
    intro x y adj
    obtain ⟨nxy,h|h⟩ := (fromRel_adj _ _ _).mp adj
    · exact keep h.1 h.2 nxy
    · exact (keep h.1 h.2 nxy.symm).symm

/-- A fixed order of rooted pieces. The first cover of each nonroot supplies
its parent. The global root need not be selected by any of its neighbors. -/
structure PieceOrder (G : SimpleGraph V) (r : V) (k : ℕ) where
  covers : Fin k → V → Prop
  root : Fin k → V
  parent : Fin k → V → V
  depth : Fin k → V → ℕ
  first : V → Fin k
  covered : ∀ v, v ≠ r → covers (first v) v
  earliest : ∀ v i, v ≠ r → covers i v → first v ≤ i
  edge : ∀ i v, covers i v → G.Adj v (parent i v)
  upstream : ∀ i v, covers i v →
    parent i v = root i ∨ covers i (parent i v)
  descends : ∀ i v, covers i v → depth i (parent i v) < depth i v

namespace PieceOrder
variable {r : V} {k : ℕ} (o : PieceOrder G r k)

/-- Number the pieces in order. Only coverage, not the winning piece
or its marginal probability, is required from the caller. -/
def ofCover [NeZero k] (covers : Fin k → V → Prop) (root : Fin k → V)
    (parent : Fin k → V → V) (depth : Fin k → V → ℕ)
    (cover : ∀ v, v ≠ r → ∃ i, covers i v)
    (edge : ∀ i v, covers i v → G.Adj v (parent i v))
    (up : ∀ i v, covers i v → parent i v = root i ∨ covers i (parent i v))
    (down : ∀ i v, covers i v → depth i (parent i v) < depth i v) : PieceOrder G r k := by
  classical
  let C := fun v => (univ : Finset (Fin k)).filter fun i => covers i v
  have ne (v) (h : v ≠ r) : (C v).Nonempty := by
    obtain ⟨i,hi⟩ := cover v h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let first := fun v => if h : v ≠ r then (C v).min' (ne v h) else 0
  refine ⟨covers,root,parent,depth,first,?_,?_,edge,up,down⟩
  · intro v h
    simpa [first,h] using (mem_filter.mp ((C v).min'_mem (ne v h))).2
  · intro v i h hi
    simpa [first,h] using (C v).min'_le i (mem_filter.mpr ⟨mem_univ _,hi⟩)

def par (v : V) := o.parent (o.first v) v
def marks : Finset V := by
  classical exact univ.filter fun v => v ≠ r ∧ ∃ i < o.first v, o.root i = v
def children (v : V) : Finset V := ({r}ᶜ : Finset V).filter fun u => o.par u = v

/-- Retain every unmarked proposal, then extend the forest in the input
graph. The ordinary-vertex bound holds simultaneously for every subset O. -/
theorem repair (conn : G.Connected) :
    ∃ T ∈ trees G, (∀ u, u ≠ r → u ∉ o.marks → s(u,o.par u) ∈ T) ∧
      (∀ u v, u ≠ r → u ∉ o.marks → v ≠ r → v ∉ o.marks →
        s(u,o.par u) = s(v,o.par v) → u = v) ∧
      ∀ O : Finset V, (∑ v ∈ O, ((o.children v).card - 1)) ≤
        (∑ v ∈ O, (degree T v - 2)) + 2 * o.marks.card + 1 := by
  classical
  let A := ({r}ᶜ : Finset V) \ o.marks
  have hA (v : V) : v ∈ A ↔ v ≠ r ∧ v ∉ o.marks := by simp [A]
  let scale := (univ : Finset V).sup (fun u => o.depth (o.first u) u) + 1
  let rank := fun u => if u ∈ A then (o.first u).val * scale + o.depth (o.first u) u + 1 else 0
  have desc (u) (hu : u ∈ A) : rank (o.par u) < rank u := by
    have hc := o.covered u ((hA u).mp hu).1
    by_cases hv : o.par u ∈ A
    · have ⟨nr,nm⟩ := (hA _).mp hv
      have le : o.first (o.par u) ≤ o.first u := by
        rcases o.upstream _ _ hc with eq|cv
        · by_contra! lt
          exact nm (mem_filter.mpr ⟨mem_univ _,nr,o.first u,lt,eq.symm⟩)
        · exact o.earliest _ _ nr cv
      simp [rank,hv,hu]
      rcases lt_or_eq_of_le le with lt|eq
      · have ht : (o.first (o.par u)).val + 1 ≤ (o.first u).val := lt
        have hm := Nat.mul_le_mul_right scale ht
        rw [Nat.add_mul,one_mul] at hm
        have hd := Finset.le_sup (s := (univ : Finset V))
          (f := fun v => o.depth (o.first v) v) (mem_univ (o.par u))
        have hs : o.depth (o.first (o.par u)) (o.par u) < scale := Nat.lt_succ_of_le hd
        omega
      · rw [eq]
        have hd := o.descends _ _ hc
        change o.depth (o.first u) (o.par u) < o.depth (o.first u) u at hd
        omega
    · simp [rank,hv,hu]
  have adj (u) (hu : u ∈ A) : G.Adj u (o.par u) :=
    o.edge _ _ (o.covered _ ((hA _).mp hu).1)
  let P := arcs ({r}ᶜ : Finset V) o.par
  have sub : P ≤ G := by
    intro u v h
    obtain ⟨_,a|a⟩ := (fromRel_adj _ _ _).mp h
    · exact a.2 ▸ o.edge _ _ (o.covered _ (by simpa using a.1))
    · exact a.2 ▸ (o.edge _ _ (o.covered _ (by simpa using a.1))).symm
  -- First span each proposal component; only then use other input edges.
  obtain ⟨F,hF,hP,acyc,_⟩ := P.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
    (arcs_mono (show A ⊆ {r}ᶜ from sdiff_subset) o.par)
    (descendingForest A o.par rank desc)
  obtain ⟨K,hFK,hG,ht⟩ := conn.exists_isTree_le_of_le_of_isAcyclic (hP.trans sub) acyc
  have keeps (u) (hu : u ∈ A) : K.Adj u (o.par u) :=
    hFK (hF ((fromRel_adj _ _ _).mpr ⟨(adj _ hu).ne,Or.inl ⟨hu,rfl⟩⟩))
  refine ⟨edges K,mem_trees.mpr ⟨K,hG,ht,rfl⟩,
    fun u nr nm => mem_edgeFinset.mpr (keeps u ((hA _).mpr ⟨nr,nm⟩)),?_,?_⟩
  · intro u v un um vn vm he
    rcases Sym2.eq_iff.mp he with same|swap
    · exact same.1
    · have a := desc u ((hA _).mpr ⟨un,um⟩)
      have b := desc v ((hA _).mpr ⟨vn,vm⟩)
      rw [swap.2] at a
      rw [← swap.1] at b
      omega
  intro O
  let lost := fun v => o.marks.filter fun u => o.par u = v
  let kept := fun v => A.filter fun u => o.par u = v
  have point (v : V) : (o.children v).card - 1 ≤ K.degree v - 2 +
      (lost v).card + (if v ∈ insert r o.marks then 1 else 0) := by
    have partition : o.children v ⊆ kept v ∪ lost v := by
      intro u hu
      obtain ⟨nr,eq⟩ := mem_filter.mp hu
      by_cases hm : u ∈ o.marks
      · exact mem_union_right _ (mem_filter.mpr ⟨hm,eq⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨nr,hm⟩,eq⟩)
    have hc := (card_le_card partition).trans (card_union_le _ _)
    have inc : kept v ⊆ K.neighborFinset v := by
      intro u hu
      obtain ⟨ha,eq⟩ := mem_filter.mp hu
      exact (K.mem_neighborFinset _ _).mpr (eq ▸ (keeps _ ha).symm)
    by_cases hv : v ∈ insert r o.marks
    · have h := card_le_card inc
      rw [card_neighborFinset_eq_degree] at h
      simp [hv]; omega
    · have ha : v ∈ A := (hA _).mpr (by simpa using hv)
      have hnot : o.par v ∉ kept v := by
        intro he
        obtain ⟨hh,eq⟩ := mem_filter.mp he
        have x := desc _ hh
        rw [eq] at x
        exact (not_lt_of_ge (desc _ ha).le) x
      have inc' : insert (o.par v) (kept v) ⊆ K.neighborFinset v :=
        insert_subset ((K.mem_neighborFinset _ _).mpr (keeps _ ha)) inc
      have h := card_le_card inc'
      rw [card_insert_of_notMem hnot,card_neighborFinset_eq_degree] at h
      simp [hv]; omega
  have s := Finset.sum_le_sum (s := O) (fun v _ => point v)
  simp only [sum_add_distrib] at s
  have lostBound : (∑ v ∈ O, (lost v).card) ≤ o.marks.card := by
    rw [show (∑ v ∈ O, (lost v).card) = _ from sum_card_fiberwise_eq_card_filter o.marks O o.par]
    exact card_filter_le _ _
  have rootBound : (∑ v ∈ O, if v ∈ insert r o.marks then 1 else 0) ≤ o.marks.card + 1 := by
    calc
      _ = (O.filter fun v => v ∈ insert r o.marks).card := by simp
      _ ≤ (insert r o.marks).card := card_le_card (fun v hv => (mem_filter.mp hv).2)
      _ ≤ _ := card_insert_le _ _
  simp only [degree_edges]
  omega

/-- The designated pair (j,i) succeeds when g is the first active piece,
g precedes f, and both children actually take their edges from g and f.
The caller supplies g and the preselected pairs; the bound holds for any
such choices. Count a second piece only once, even if both gates succeed. -/
def gateScore (v : V) (g : Fin k) (pairs : Fin k → Finset (V × V)) : ℕ := by
  classical
  let C := o.children v
  let cross := (univ : Finset (Fin k)).filter fun f => g < f ∧
    ∃ a ∈ pairs f, a.1 ∈ C ∧ o.first a.1 = g ∧ a.2 ∈ C ∧ o.first a.2 = f
  exact (∑ f : Fin k, ((C.filter fun u => o.first u = f).card - 1)) + cross.card

theorem gateScore_le (v : V) (g : Fin k) (pairs : Fin k → Finset (V × V)) :
    o.gateScore v g pairs ≤ (o.children v).card - 1 := by
  classical
  let C := o.children v
  let B := C.image o.first
  let m := fun f => (C.filter fun u => o.first u = f).card
  let cross := (univ : Finset (Fin k)).filter fun f => g < f ∧
    ∃ a ∈ pairs f, a.1 ∈ C ∧ o.first a.1 = g ∧ a.2 ∈ C ∧ o.first a.2 = f
  change (∑ f, (m f - 1)) + cross.card ≤ C.card - 1
  have hm : (∑ f, m f) = C.card := by
    simpa [m] using sum_card_fiberwise_eq_card_filter C univ o.first
  have pos (f) : 0 < m f ↔ f ∈ B := by
    simp [m,B,Finset.card_pos,Finset.Nonempty, Finset.mem_image]
  have row (f) : m f - 1 + (if f ∈ B then 1 else 0) = m f := by
    by_cases hf : f ∈ B
    · have hp := (pos f).mpr hf
      simp [hf]; omega
    · have hz : m f = 0 := Nat.eq_zero_of_not_pos (fun hp => hf ((pos f).mp hp))
      simp [hf,hz]
  have hs := sum_congr (s₁ := (univ : Finset (Fin k))) rfl (fun f _ => row f)
  simp only [sum_add_distrib,hm] at hs
  have cnt : (∑ f : Fin k, if f ∈ B then 1 else 0) = B.card := by simp
  rw [cnt] at hs
  rcases cross.eq_empty_or_nonempty with eq|⟨f,hf⟩
  · simp [eq]
    by_cases hb : B.Nonempty
    · have := card_pos.mpr hb; omega
    · have he : C = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu; exact hb ⟨_,mem_image_of_mem _ hu⟩
      simp [he,m]
  · have get (i) (hi : i ∈ cross) : i ≠ g ∧ g ∈ B ∧ i ∈ B := by
      obtain ⟨lt,a,_,hj,ej,hi,ei⟩ := (mem_filter.mp hi).2
      exact ⟨lt.ne',mem_image.mpr ⟨_,hj,ej⟩,mem_image.mpr ⟨_,hi,ei⟩⟩
    have sub : insert g cross ⊆ B := insert_subset (get f hf).2.1 (fun i hi => (get i hi).2.2)
    have c := card_le_card sub
    rw [card_insert_of_notMem (by intro hg; exact (get g hg).1 rfl)] at c
    omega

/-- For a fixed order, its within- and across-piece score is realized up
to the mark penalty by an actual spanning tree, not by an abstract count. -/
theorem scoredCandidate (conn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (g : V → Fin k) (pairs : V → Fin k → Finset (V × V)) (light : Finset V) :
    ∃ T ∈ trees G, 1 + (∑ v, if v ∈ light then o.gateScore v (g v) (pairs v)
      else (o.children v).card - 1) ≤ (leaves T).card + 2 * o.marks.card := by
  classical
  obtain ⟨T,ht,_,_,ho⟩ := o.repair conn
  refine ⟨T,ht,?_⟩
  have h := ho univ
  have l := leaf_count_eq_two_add_sum_excess ht hn
  have s := sum_le_sum (s := (univ : Finset V)) (fun v _ =>
    show (if v ∈ light then o.gateScore v (g v) (pairs v) else (o.children v).card - 1)
      ≤ (o.children v).card - 1 from by split <;> first | exact o.gateScore_le .. | rfl)
  omega

/-- Take the best positive-mass order for the *net* score (not separate
orders for the score and the penalty). No candidate tree is an input. -/
theorem scoredCandidate_mean {I : Type*} [Fintype I]
    (orders : I → PieceOrder G r k) (mass : I → ℝ)
    (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i = 1)
    (conn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (firstActive : I → V → Fin k) (pairs : I → V → Fin k → Finset (V × V))
    (light : Finset V) :
    let score := fun i => (1 : ℝ) + ((∑ v, if v ∈ light then
      (orders i).gateScore v (firstActive i v) (pairs i v)
      else ((orders i).children v).card - 1 : ℕ) : ℝ) - 2 * (orders i).marks.card
    ∃ i, 0 < mass i ∧ ∃ T ∈ trees G, (∑ j, mass j * score j) ≤ score i ∧
      score i ≤ (leaves T).card := by
  classical
  intro score
  let B := univ.filter fun i => 0 < mass i
  have ne : B.Nonempty := by
    by_contra h
    have zero (i) : mass i = 0 := (nonneg i).antisymm' (le_of_not_gt (fun hi =>
      h ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩))
    simp [zero] at total
  obtain ⟨i,hi,best⟩ := B.exists_max_image score ne
  obtain ⟨T,ht,hl⟩ := (orders i).scoredCandidate conn hn (firstActive i) (pairs i) light
  refine ⟨i,(mem_filter.mp hi).2,T,ht,?_,?_⟩
  · calc
      _ ≤ ∑ j, mass j * score i := sum_le_sum (fun j _ => by
        by_cases hj : 0 < mass j
        · exact mul_le_mul_of_nonneg_left (best _ (mem_filter.mpr ⟨mem_univ _,hj⟩)) (nonneg j)
        · simp [(nonneg j).antisymm' (le_of_not_gt hj)])
      _ = _ := by rw [← sum_mul,total,one_mul]
  · unfold score
    apply sub_le_iff_le_add.mpr
    exact_mod_cast hl

/-- A witness at v needs both the parent edge at v and its selected
child's edge. At most two marked endpoints per discarded proposal can
spoil witnesses. Both edges of each surviving witness occur in the SAME
tree used for the ordinary-vertex estimate. -/
theorem labeledRepairWithWitnesses {L : Type*} (ends : L → Sym2 V) (proposal : V → L)
    (labels : ∀ e ∈ edges G, ∃ a, ends a = e)
    (correct : ∀ u, u ≠ r → ends (proposal u) = s(u,o.par u))
    (conn : G.Connected) (W : Finset V) (child : V → V)
    (nonroot : r ∉ W) (wins : ∀ v ∈ W, child v ∈ o.children v) :
    ∃ T ∈ trees G, ∃ pick : Sym2 V → L, (∀ e ∈ T, ends (pick e) = e) ∧
      ∃ alive ⊆ W, W.card ≤ alive.card + 2 * o.marks.card ∧
      (∀ v ∈ alive, s(v,o.par v) ∈ T ∧ s(child v,v) ∈ T ∧
        pick s(v,o.par v) = proposal v ∧ pick s(child v,v) = proposal (child v)) ∧
      ∀ O : Finset V, (∑ v ∈ O, ((o.children v).card - 1)) ≤
        (∑ v ∈ O, (degree T v - 2)) + 2 * o.marks.card + 1 := by
  classical
  obtain ⟨T,ht,keep,inj,hO⟩ := o.repair conn
  let source := fun e : Sym2 V => ∃ u, u ≠ r ∧ u ∉ o.marks ∧ s(u,o.par u) = e
  let offered := fun e : Sym2 V => ∃ u, u ≠ r ∧ s(u,o.par u) = e
  let pick := fun e => if h : source e then proposal h.choose
    else if b : offered e then proposal b.choose
    else if h' : e ∈ T then (labels e (tree_subset ht h')).choose else proposal r
  have picks (u) (nr : u ≠ r) (nm : u ∉ o.marks) : pick s(u,o.par u) = proposal u := by
    have h : source s(u,o.par u) := ⟨u,nr,nm,rfl⟩
    have spec := h.choose_spec
    simp only [pick,dite_eq_left h]
    exact congrArg proposal (inj _ _ spec.1 spec.2.1 nr nm spec.2.2)
  let lost := o.marks ∪ o.marks.image o.par
  refine ⟨T,ht,pick,?_,W \ lost,sdiff_subset,?_,?_,hO⟩
  · intro e he
    by_cases h : source e
    · simp only [pick,dite_eq_left h]
      exact (correct _ h.choose_spec.1).trans h.choose_spec.2.2
    · by_cases b : offered e
      · simpa [pick,h,b] using (correct _ b.choose_spec.1).trans b.choose_spec.2
      · simpa [pick,h,b,he] using (labels e (tree_subset ht he)).choose_spec
  · have h := card_sdiff_add_card_inter W lost
    have i : (W ∩ lost).card ≤ lost.card := card_le_card inter_subset_right
    have j : lost.card ≤ o.marks.card + (o.marks.image o.par).card := card_union_le ..
    have k := card_image_le (s := o.marks) (f := o.par)
    omega
  · intro v hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    obtain ⟨hc,eq⟩ := mem_filter.mp (wins _ hv)
    have nc : child v ∉ o.marks := fun hc => hn (mem_union_right _ (mem_image.mpr ⟨_,hc,eq⟩))
    have nr : v ≠ r := fun he => nonroot (he ▸ hv)
    have nm : v ∉ o.marks := fun hm => hn (mem_union_left _ hm)
    have nr' : child v ≠ r := by simpa using hc
    exact ⟨keep v nr nm,by simpa only [eq] using keep (child v) nr' nc,
      picks v nr nm,by simpa only [eq] using picks (child v) nr' nc⟩

end PieceOrder
end
end MWISTMLST.Upgrade.Leaf
