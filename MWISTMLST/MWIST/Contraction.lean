module

public import MWISTMLST.External
public import MWISTMLST.MWIST.Conditional

/-! # Deleting forbidden edges and contracting a forced forest

Section 4.3 retains original edge labels after contraction. The vertices of the
contracted graph are the connected components of the forced edges.
-/

@[expose] public section
namespace MWISTMLST
open SimpleGraph Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices after contracting the connected components of the forced edges. -/
abbrev ForcedComponent (F : Finset (Sym2 V)) := (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent

noncomputable instance (F : Finset (Sym2 V)) : Fintype (ForcedComponent F) := Fintype.ofFinite _

private theorem liftReach {A B : Type*} {H : SimpleGraph A} {K : SimpleGraph B} (f : A → B)
    (h : ∀ {u v}, H.Adj u v → K.Reachable (f u) (f v)) {u v : A}
    (huv : H.Reachable u v) : K.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (h ha).trans ih

omit [Fintype V] [DecidableEq V] in
private theorem edge_reachable (U : Finset (Sym2 V)) {a b : V} (h : s(a, b) ∈ U) :
    (fromEdgeSet (U : Set (Sym2 V))).Reachable a b := by
  classical
  by_cases hab : a = b
  · subst b; rfl
  · exact (show (fromEdgeSet (U : Set (Sym2 V))).Adj a b from ⟨h, hab⟩).reachable

omit [Fintype V] in
/-- Contracting `F` preserves connectivity when the remaining edges are `R`.
Edges projecting to loops can be omitted from a walk. A walk in the contracted
graph lifts by connecting consecutive lifted endpoints within their forced component. -/
theorem connected_contraction_iff (F R : Finset (Sym2 V)) [Nonempty V] :
    let q := (fromEdgeSet (F : Set (Sym2 V))).connectedComponentMk
    (fromEdgeSet ((Sym2.map q) '' (R : Set (Sym2 V)))).Connected ↔
      (fromEdgeSet ((F ∪ R : Finset (Sym2 V)) : Set (Sym2 V))).Connected := by
  classical
  let H := fromEdgeSet (F : Set (Sym2 V))
  let q := H.connectedComponentMk
  let A := fromEdgeSet ((F ∪ R : Finset (Sym2 V)) : Set (Sym2 V))
  let B := fromEdgeSet ((Sym2.map q) '' (R : Set (Sym2 V)))
  change B.Connected ↔ A.Connected
  have hHA : H ≤ A := fromEdgeSet_mono (Finset.coe_subset.mpr subset_union_left)
  have within {a b : V} (h : q a = q b) : A.Reachable a b :=
    (ConnectedComponent.exact h).mono hHA
  have surv : Function.Surjective q := fun c => c.ind (fun u => ⟨u, rfl⟩)
  choose rep hrep using surv
  constructor
  · intro hB
    have liftEdge {c d : H.ConnectedComponent} (h : B.Adj c d) :
        A.Reachable (rep c) (rep d) := by
      obtain ⟨e, he, eq⟩ := h.1
      induction e using Sym2.inductionOn with | _ a b
      have hab : A.Reachable a b := edge_reachable (F ∪ R) (mem_union_right _ he)
      rcases Sym2.eq_iff.mp eq with ⟨hc, hd⟩ | ⟨hd, hc⟩
      · exact (within ((hrep c).trans hc.symm)).trans (hab.trans (within (hd.trans (hrep d).symm)))
      · exact (within ((hrep c).trans hc.symm)).trans
          (hab.symm.trans (within (hd.trans (hrep d).symm)))
    refine ⟨fun u v => ?_⟩
    have hmid := liftReach rep (@liftEdge) (hB.preconnected (q u) (q v))
    exact (within (hrep (q u)).symm).trans (hmid.trans (within (hrep (q v))))
  · intro hA
    have projectEdge {a b : V} (h : A.Adj a b) : B.Reachable (q a) (q b) := by
      rcases mem_union.mp h.1 with he | he
      · have hq : q a = q b := ConnectedComponent.sound (edge_reachable F he)
        rw [hq]
      · by_cases hq : q a = q b
        · rw [hq]
        · exact (show B.Adj (q a) (q b) from ⟨⟨s(a, b), he, rfl⟩, hq⟩).reachable
    refine ⟨fun c d => ?_⟩
    simpa only [hrep] using liftReach q (@projectEdge) (hA.preconnected (rep c) (rep d))

omit [DecidableEq V] in
private theorem component_rank {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : F ⊆ edges G) (hforest : (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic) :
    F.card + Fintype.card (ForcedComponent F) = Fintype.card V := by
  classical
  have hs : (F : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    simpa [edges] using hF he
  have hf := hforest.ncard_edgeSet_add_card_connectedComponent
  have heq : (fromEdgeSet (F : Set (Sym2 V))).edgeSet = F := by
    rw [edgeSet_fromEdgeSet]
    exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun _ he => G.not_isDiag_of_mem_edgeSet (hs he))
  simpa only [heq, Set.ncard_coe_finset, Nat.card_eq_fintype_card] using hf

/-- The multigraph after forcing `F` and forbidding `D`. The label is the original
unordered pair, even when several edges have identical contracted endpoints. -/
def contractedGraph (G : SimpleGraph V) (F D : Finset (Sym2 V)) :
    LabelledMultigraph (ForcedComponent F) (Sym2 V) :=
  ⟨edges G \ (F ∪ D), Sym2.map (fromEdgeSet (F : Set (Sym2 V))).connectedComponentMk⟩

private theorem tree_rows {G : SimpleGraph V} {T : Finset (Sym2 V)} :
    T ∈ trees G ↔ T ⊆ edges G ∧ (fromEdgeSet (T : Set (Sym2 V))).Connected ∧
      T.card + 1 = Fintype.card V := by
  rw [← LabelledMultigraph.spanningTrees_ofSimple, LabelledMultigraph.mem_spanningTrees,
    LabelledMultigraph.underlying_ofSimple]
  rfl

/-- The map `T ↦ T \ F` bijects the feasible completions and the contracted trees.
Its inverse is `R ↦ F ∪ R`. The result includes empty tree families. -/
theorem completion_image_eq_contracted [Nonempty V] {G : SimpleGraph V} {F D : Finset (Sym2 V)}
    (hF : F ⊆ edges G) (hFD : Disjoint F D)
    (hforest : (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic) :
    (completions (trees G) F D).image (fun T => T \ F) = (contractedGraph G F D).spanningTrees := by
  classical
  have hrank := component_rank hF hforest
  ext R
  rw [Finset.mem_image, LabelledMultigraph.mem_spanningTrees]
  change _ ↔ R ⊆ edges G \ (F ∪ D) ∧ _ ∧ _
  constructor
  · rintro ⟨T, ht, rfl⟩
    obtain ⟨hT, hFT, hTD⟩ := mem_filter.mp ht
    obtain ⟨hsub, hconn, hcard⟩ := tree_rows.mp hT
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨heT, hne⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨hsub heT, fun h => (mem_union.mp h).elim hne
        (Finset.disjoint_left.mp hTD heT)⟩
    · apply (connected_contraction_iff F (T \ F)).mpr
      rwa [union_sdiff_of_subset hFT]
    · rw [card_sdiff_of_subset hFT]
      have := Finset.card_le_card hFT
      omega
  · rintro ⟨hR, hconn, hcard⟩
    have awayF : Disjoint F R := Finset.disjoint_left.mpr fun e he heR =>
      (mem_sdiff.mp (hR heR)).2 (mem_union_left _ he)
    have awayD : Disjoint R D := Finset.disjoint_left.mpr fun e he heD =>
      (mem_sdiff.mp (hR he)).2 (mem_union_right _ heD)
    refine ⟨F ∪ R, mem_filter.mpr ⟨tree_rows.mpr ⟨?_, ?_, ?_⟩, subset_union_left,
      disjoint_union_left.mpr ⟨hFD, awayD⟩⟩, union_sdiff_cancel_left awayF⟩
    · exact union_subset hF (fun _ h => (mem_sdiff.mp (hR h)).1)
    · exact (connected_contraction_iff F R).mp hconn
    · rw [card_union_of_disjoint awayF]
      omega

/-- Section 4.3, conditional partition function. The contracted mass is multiplied by
the product of the weights of all forced edges. -/
theorem conditionalMass_contracted [Nonempty V] {G : SimpleGraph V} {F D : Finset (Sym2 V)}
    (l : Sym2 V → ℝ) (hF : F ⊆ edges G) (hFD : Disjoint F D)
    (hforest : (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic) :
    conditionalMass (trees G) l F D =
      treeWeight l F * treeMass (contractedGraph G F D).spanningTrees l := by
  rw [conditionalMass, completion_mass_factor, completion_image_eq_contracted hF hFD hforest]

end
end MWISTMLST
