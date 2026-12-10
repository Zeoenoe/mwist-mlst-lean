module

public import MWISTMLST.Upgrade.OrderRepair

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
open Finset SimpleGraph
noncomputable section

private def joinForest {X E : Type*} (F : SimpleGraph X) (a b : E → X) (A : Finset E) :=
  F ⊔ SimpleGraph.fromRel (fun x y => ∃ e ∈ A, a e = x ∧ b e = y)

private theorem carry {X Y : Type*} {H : SimpleGraph X} {K : SimpleGraph Y} (f : X → Y)
    (step : ∀ x y, H.Adj x y → K.Reachable (f x) (f y)) {u v} (h : H.Reachable u v) :
    K.Reachable (f u) (f v) := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => exact .refl _
  | cons ed _ ih => exact (step _ _ ed).trans ih

/-- Expand a quotient tree into an actual tree using exactly the specified
physical edges. F is the union of the chosen internal paths (more generally,
any forest whose components are the contraction fibers). No expanded tree or
degree bound for an output tree is assumed. -/
theorem expandQuotientTree {V X : Type*} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] {Q : SimpleGraph V} {G : SimpleGraph X}
    {T : Finset (Sym2 V)} (tree : T ∈ trees Q)
    (q : X → V) (onto : Function.Surjective q)
    (F : SimpleGraph X) (inside : F ≤ G) (forest : F.IsAcyclic)
    (fiber : ∀ x y, F.Reachable x y ↔ q x = q y)
    (a b : Sym2 V → X) (edge : ∀ e ∈ T, G.Adj (a e) (b e))
    (label : ∀ e ∈ T, s(q (a e),q (b e)) = e) :
    edges F ∪ T.image (fun e => s(a e,b e)) ∈ trees G := by
  classical
  obtain ⟨K,_,kt,rfl⟩ := mem_trees.mp tree
  let J := joinForest F a b
  have splitAdj {A : Finset (Sym2 V)} {x y : X} (h : (J A).Adj x y) :
      F.Adj x y ∨ ∃ e ∈ A, (a e = x ∧ b e = y) ∨ (a e = y ∧ b e = x) := by
    rcases h with h|h
    · exact Or.inl h
    · obtain ⟨_,⟨e,he,eq⟩|⟨e,he,eq⟩⟩ := (fromRel_adj _ _ _).mp h
      · exact Or.inr ⟨e,he,Or.inl eq⟩
      · exact Or.inr ⟨e,he,Or.inr eq⟩
  have link {A : Finset (Sym2 V)} {e} (he : e ∈ A) (ne : a e ≠ b e) :
      (J A).Adj (a e) (b e) := Or.inr ((fromRel_adj _ _ _).mpr
        ⟨ne,Or.inl ⟨e,he,rfl,rfl⟩⟩)
  have project {e} (he : e ∈ edges K) : K.Adj (q (a e)) (q (b e)) := by
    exact mem_edgeFinset.mp (show s(q (a e),q (b e)) ∈ edges K by rwa [label _ he])
  have sub : J (edges K) ≤ G := by
    intro x y h
    rcases splitAdj h with h|⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact inside h
    · exact edge e he
    · exact (edge e he).symm
  have acyc (A : Finset (Sym2 V)) (subA : A ⊆ edges K) : (J A).IsAcyclic := by
    induction A using Finset.induction_on with
    | empty =>
      exact forest.anti (fun {_ _} h => (splitAdj h).resolve_right (by simp))
    | @insert e A fresh ih =>
      have he := subA (mem_insert_self ..)
      have sub' : A ⊆ edges K := (subset_insert _ _).trans subA
      have bridge := isAcyclic_iff_forall_adj_isBridge.mp kt.isAcyclic (project he)
      let D := K.deleteEdges ({e} : Set (Sym2 V))
      have proj' {f} (hf : f ∈ A) : D.Adj (q (a f)) (q (b f)) := by
        apply deleteEdges_adj.mpr
        refine ⟨project (sub' hf),?_⟩
        rw [label _ (sub' hf)]
        exact fun eq => fresh ((Set.mem_singleton_iff.mp eq) ▸ hf)
      have nr : ¬ (J A).Reachable (a e) (b e) := by
        intro h
        have ph : D.Reachable (q (a e)) (q (b e)) := carry q (fun x y ed => by
          rcases splitAdj ed with ed|⟨f,hf,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
          · rw [(fiber x y).mp ed.reachable]
          · exact (proj' hf).reachable
          · exact (proj' hf).symm.reachable) h
        apply isBridge_iff.mp bridge
        simpa [D,label _ he] using ph
      apply ((ih sub').sup_edge_of_not_reachable nr).anti
      have add {f} (hf : f ∈ insert e A) :
          (J A ⊔ SimpleGraph.edge (a e) (b e)).Adj (a f) (b f) := by
        rcases mem_insert.mp hf with rfl|old
        · exact Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,(edge _ he).ne⟩)
        · exact Or.inl (link old (edge _ (sub' old)).ne)
      intro x y ed
      rcases splitAdj ed with ed|⟨f,hf,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact Or.inl (Or.inl ed)
      · exact add hf
      · exact (add hf).symm
  let H := J (edges K)
  have insideH : F ≤ H := le_sup_left
  have reach {x y} (eq : q x = q y) : H.Reachable x y := ((fiber _ _).mpr eq).mono insideH
  let rep := fun v => (onto v).choose
  have sec' (v) : q (rep v) = v := (onto v).choose_spec
  have step (u v) (h : K.Adj u v) : H.Reachable (rep u) (rep v) := by
    have he : s(u,v) ∈ edges K := mem_edgeFinset.mpr h
    have hlink : H.Reachable (a s(u,v)) (b s(u,v)) := (link he (edge _ he).ne).reachable
    rcases Sym2.eq_iff.mp (label _ he) with eq|eq
    · exact (reach ((sec' u).trans eq.1.symm)).trans (hlink.trans (reach (eq.2.trans (sec' v).symm)))
    · exact (reach ((sec' u).trans eq.2.symm)).trans (hlink.symm.trans (reach (eq.1.trans (sec' v).symm)))
  have conn : H.Connected := by
    let : Nonempty X := kt.nonempty.map rep
    constructor
    intro x y
    exact (reach (sec' _).symm).trans ((carry rep step (kt.connected (q x) (q y))).trans (reach (sec' _)))
  suffices heq : edges H = edges F ∪ (edges K).image (fun e => s(a e,b e)) by
    exact heq ▸ (mem_trees.mpr ⟨H,sub,⟨conn,acyc _ Subset.rfl⟩,rfl⟩ : edges H ∈ trees G)
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    constructor
    · intro h
      rcases splitAdj (mem_edgeFinset.mp h) with ed|⟨f,hf,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact mem_union_left _ (mem_edgeFinset.mpr ed)
      · exact mem_union_right _ (mem_image.mpr ⟨f,hf,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨f,hf,Sym2.eq_swap⟩)
    · intro h
      rcases mem_union.mp h with ed|ed
      · exact mem_edgeFinset.mpr (insideH (mem_edgeFinset.mp ed))
      · obtain ⟨f,hf,eq⟩ := mem_image.mp ed
        exact eq ▸ (show s(a f,b f) ∈ edges H from mem_edgeFinset.mpr (link hf (edge _ hf).ne))

private theorem liftDegree {X V : Type*} [DecidableEq X] [DecidableEq V]
    (T : Finset (Sym2 V)) (U : Finset (Sym2 X)) (q : X → V) (a b : Sym2 V → X)
    (inc : ∀ e ∈ T, s(a e,b e) ∈ U) (label : ∀ e ∈ T, s(q (a e),q (b e)) = e)
    {v : V} {x : X} (single : ∀ y, q y = v → y = x) :
    degree T v ≤ degree U x := by
  classical
  apply card_le_card_of_injOn (fun e => s(a e,b e))
  · intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨inc _ he,?_⟩
    rw [← label e he] at hv
    rcases Sym2.mem_iff.mp hv with h|h
    · exact Sym2.mem_iff.mpr (Or.inl (single _ h.symm).symm)
    · exact Sym2.mem_iff.mpr (Or.inr (single _ h.symm).symm)
  · intro e he f hf eq
    have h := congrArg (Sym2.map q) eq
    simpa [label e (mem_filter.mp he).1,label f (mem_filter.mp hf).1] using h

/-- The candidate in the physical input graph, not just the quotient:
the same tree retains both ports of each surviving witness and has the
leaf bound with the actual degrees outside the ordinary singleton fibers. -/
theorem PieceOrder.expandedCandidate {V X L : Type*} [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X] {Q : SimpleGraph V} {G : SimpleGraph X} {r k}
    (o : PieceOrder Q r k) (conn : Q.Connected) (hn : 2 ≤ Fintype.card X)
    (q : X → V) (rep : V → X) (section' : ∀ v, q (rep v) = v)
    (F : SimpleGraph X) (inside : F ≤ G) (forest : F.IsAcyclic)
    (fiber : ∀ x y, F.Reachable x y ↔ q x = q y)
    (a b : L → X) (edge : ∀ l, G.Adj (a l) (b l))
    (labels : ∀ e ∈ edges Q, ∃ l, s(q (a l),q (b l)) = e)
    (proposal : V → L) (valid : ∀ u, u ≠ r →
      s(q (a (proposal u)),q (b (proposal u))) = s(u,o.par u))
    (W : Finset V) (child : V → V) (nr : r ∉ W) (wins : ∀ v ∈ W, child v ∈ o.children v)
    (O : Finset V) (single : ∀ v ∈ O, ∀ x, q x = v → x = rep v) :
    ∃ U ∈ trees G, edges F ⊆ U ∧ ∃ alive ⊆ W,
      W.card ≤ alive.card + 2 * o.marks.card ∧
      (∀ v ∈ alive, s(a (proposal v),b (proposal v)) ∈ U ∧
        s(a (proposal (child v)),b (proposal (child v))) ∈ U) ∧
      1 + (∑ v ∈ O, ((o.children v).card - 1)) +
        (∑ x ∈ (univ \ O.image rep), (degree U x - 2)) ≤ (leaves U).card + 2 * o.marks.card := by
  classical
  obtain ⟨T,ht,pick,hp,A,hA,loss,kept,ordinary⟩ :=
    o.labeledRepairWithWitnesses _ proposal labels valid conn W child nr wins
  let lift := fun e => s(a (pick e),b (pick e))
  let U := edges F ∪ T.image lift
  have hu : U ∈ trees G := expandQuotientTree ht q (fun v => ⟨rep v,section' v⟩)
    F inside forest fiber (a ∘ pick) (b ∘ pick) (fun e _ => edge (pick e)) hp
  have inc (e) (he : e ∈ T) : lift e ∈ U := mem_union_right _ (mem_image_of_mem _ he)
  refine ⟨U,hu,subset_union_left,?_⟩
  refine ⟨A,hA,loss,?_,?_⟩
  · intro v hv
    obtain ⟨h1,h2,e1,e2⟩ := kept v hv
    exact ⟨by simpa only [lift,e1] using inc _ h1,by simpa only [lift,e2] using inc _ h2⟩
  · have hd (v) (hv : v ∈ O) : degree T v ≤ degree U (rep v) :=
      liftDegree T U q (a ∘ pick) (b ∘ pick) inc hp (single v hv)
    have hs := sum_le_sum (s := O) (fun v hv => Nat.sub_le_sub_right (hd v hv) 2)
    have inj : Function.Injective rep := Function.LeftInverse.injective section'
    have hj := sum_sdiff (s₂ := univ) (s₁ := O.image rep)
      (f := fun x => degree U x - 2) (subset_univ _)
    rw [sum_image (fun _ _ _ _ he => inj he)] at hj
    have total := leaf_count_eq_two_add_sum_excess hu hn
    have ord := ordinary O
    omega

end
end MWISTMLST.Upgrade.Leaf
