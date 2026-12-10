module

public import MWISTMLST.MWIST.LP
import Mathlib.Tactic

/-! # Repair of a finite parent map

In a functional digraph a directed cycle is a minimal nonempty set closed
under the parent map. This describes two-cycles even though their two
arcs project to the same undirected edge.
-/

@[expose] public section
namespace MWISTMLST.MLST
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def ParentClosed (p : V → V) (C : Finset V) : Prop := ∀ i ∈ C, p i ∈ C

def ParentCycle (p : V → V) (C : Finset V) : Prop :=
  C.Nonempty ∧ ParentClosed p C ∧ ∀ D ⊆ C, D.Nonempty → ParentClosed p D → C ⊆ D

omit [Fintype V] [DecidableEq V] in
/-- The minimal closed sets are exactly the strongly connected directed
cycles of the functional graph, with directed paths measured by iteration. -/
theorem parentCycle_iff_iterate {p : V → V} {C : Finset V} :
    ParentCycle p C ↔ C.Nonempty ∧ ParentClosed p C ∧
      ∀ a ∈ C, ∀ b ∈ C, ∃ k : ℕ, p^[k] a = b := by
  classical
  constructor
  · rintro ⟨hne,hc,hmin⟩
    refine ⟨hne,hc,?_⟩
    intro a ha b hb
    let D := C.filter (fun x => ∃ k : ℕ, p^[k] a = x)
    have hD : ParentClosed p D := by
      intro x hx
      obtain ⟨hx,k,rfl⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hc _ hx,k+1,Function.iterate_succ_apply' ..⟩
    exact (mem_filter.mp (hmin D (filter_subset ..) ⟨a,mem_filter.mpr ⟨ha,0,rfl⟩⟩ hD hb)).2
  · rintro ⟨hne,hc,hpaths⟩
    refine ⟨hne,hc,?_⟩
    intro D hs hD hclosed b hb
    obtain ⟨a,ha⟩ := hD
    obtain ⟨k,rfl⟩ := hpaths a (hs ha) b hb
    have stay (n : ℕ) : p^[n] a ∈ D := by
      induction n with
      | zero => exact ha
      | succ n ih => simpa only [Function.iterate_succ_apply'] using hclosed _ ih
    exact stay k

/-- Cycles exclude the distinguished sink, whose totalized parent is itself. -/
def parentCycles (p : V → V) (r : V) : Finset (Finset V) := by
  classical exact univ.filter (fun C => r ∉ C ∧ ParentCycle p C)

theorem mem_parentCycles {p : V → V} {r : V} {C : Finset V} :
    C ∈ parentCycles p r ↔ r ∉ C ∧ ParentCycle p C := by classical simp [parentCycles]

omit [Fintype V] [DecidableEq V] in
private theorem cycle_in_closed {p : V → V} {S : Finset V} (hS : S.Nonempty)
    (hc : ParentClosed p S) : ∃ C ⊆ S, ParentCycle p C := by
  classical
  let fam := S.powerset.filter (fun T => T.Nonempty ∧ ParentClosed p T)
  have hmem : S ∈ fam := by simp [fam, hS, hc]
  obtain ⟨C, hC, hmin⟩ := fam.exists_min_image card ⟨_, hmem⟩
  obtain ⟨hsub, hne, hcl⟩ := mem_filter.mp hC
  refine ⟨C, mem_powerset.mp hsub, hne, hcl, ?_⟩
  intro D hD hd hdcl
  have hh := hmin D (mem_filter.mpr ⟨mem_powerset.mpr (hD.trans (mem_powerset.mp hsub)), hd, hdcl⟩)
  exact (Finset.eq_of_subset_of_card_le hD hh).ge

omit [Fintype V] [DecidableEq V] in
theorem parentCycles_disjoint {p : V → V} {C D : Finset V} (hc : ParentCycle p C)
    (hd : ParentCycle p D) (hne : C ≠ D) : Disjoint C D := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hcl : ParentClosed p (C ∩ D) := fun x hx => by
    obtain ⟨h₁, h₂⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hc.2.1 x h₁, hd.2.1 x h₂⟩
  have hinh : (C ∩ D).Nonempty := ⟨i, mem_inter.mpr ⟨hi, hj⟩⟩
  exact hne (Subset.antisymm ((hc.2.2 _ inter_subset_left hinh hcl).trans inter_subset_right)
    ((hd.2.2 _ inter_subset_right hinh hcl).trans inter_subset_left))

def arcEdges (p : V → V) (D : Finset V) : Finset (Sym2 V) := D.image (fun i => s(i, p i))

def arcGraph (p : V → V) (D : Finset V) : SimpleGraph V :=
  fromEdgeSet (arcEdges p D : Set (Sym2 V))

private theorem arcEdges_eq {p : V → V} {D : Finset V} (hne : ∀ i ∈ D, i ≠ p i) :
    edges (arcGraph p D) = arcEdges p D := by
  classical
  apply Finset.coe_injective
  rw [show (edges (arcGraph p D) : Set (Sym2 V)) = (arcGraph p D).edgeSet from
    SimpleGraph.coe_edgeFinset _]
  apply (SimpleGraph.edgeSet_eq_iff _ _).2
  refine ⟨rfl, Set.disjoint_left.mpr ?_⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact hne i hi

omit [Fintype V] in
private theorem arcGraph_acyclic (p : V → V) (D : Finset V)
    (hsub : ∀ C ⊆ D, C.Nonempty → ¬ ParentClosed p C) : (arcGraph p D).IsAcyclic := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : D.Nonempty
    · have hx : ∃ x ∈ D, ∀ i ∈ D, p i ≠ x := by
        by_contra! hn
        have hinc : D ⊆ D.image p := by
          intro x hx
          obtain ⟨i, hi, he⟩ := hn x hx
          exact mem_image.mpr ⟨i,hi,he⟩
        have eqD := eq_of_subset_of_card_le hinc card_image_le
        exact hsub D Subset.rfl h (fun i hi => eqD ▸ mem_image_of_mem p hi)
      obtain ⟨x,hx,hno⟩ := hx
      have hsmall := ih (D.erase x) (erase_ssubset hx)
        (fun C hC => hsub C (hC.trans (erase_subset _ _)))
      have hiso : ∀ u, ¬ (arcGraph p (D.erase x)).Adj x u := by
        intro u hu
        obtain ⟨i, hi, hiu⟩ := mem_image.mp hu.1
        rcases Sym2.eq_iff.mp hiu with h | h
        · exact (mem_erase.mp hi).1 h.1
        · exact hno i (mem_erase.mp hi).2 h.2
      have hnr : ¬ (arcGraph p (D.erase x)).Reachable x (p x) := by
        rintro ⟨w⟩
        exact hiso _ (w.adj_snd (Walk.not_nil_of_ne (hno x hx).symm))
      have heq : arcGraph p D = arcGraph p (D.erase x) ⊔ edge x (p x) := by
        calc
          _ = arcGraph p (insert x (D.erase x)) := congrArg (arcGraph p) (insert_erase hx).symm
          _ = _ := by
            unfold arcGraph arcEdges SimpleGraph.edge
            rw [image_insert, coe_insert, ← Set.singleton_union, fromEdgeSet_union, sup_comm]
      rw [heq]
      exact hsmall.sup_edge_of_not_reachable hnr
    · simp [not_nonempty_iff_eq_empty.mp h, arcGraph, arcEdges]

omit [Fintype V] in
private theorem arcEdges_card {p : V → V} {D : Finset V}
    (hsub : ∀ C ⊆ D, C.Nonempty → ¬ ParentClosed p C) : (arcEdges p D).card = D.card := by
  apply card_image_of_injOn
  intro x hx y hy h
  rcases Sym2.eq_iff.mp h with h | h
  · exact h.1
  · exfalso
    apply hsub {x,y} (by simpa [insert_subset_iff] using And.intro hx hy) (by simp)
    intro z hz
    simp only [mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl
    · exact Or.inr h.2
    · exact Or.inl h.1.symm

/-- `surplus` counts children beyond the first for each parent. -/
def parentSurplus (p : V → V) (r : V) :=
  ∑ v, (((univ.erase r).filter (fun i => p i = v)).card - 1)

private theorem surplus_eq_childless (p : V → V) (r : V) :
    1 + parentSurplus p r = (univ.filter (fun v => ∀ i ≠ r, p i ≠ v)).card := by
  classical
  let N := fun v => ((univ.erase r).filter (fun i => p i = v)).card
  have hs : ∑ v, N v = (univ.erase r).card := by
    exact (Finset.card_eq_sum_card_fiberwise (f := p) (t := univ) (by simp)).symm
  have hterm (v : V) : N v + (if N v = 0 then 1 else 0) = (N v - 1) + 1 := by
    split <;> omega
  have hsum := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hterm v)
  simp only [sum_add_distrib, hs, sum_const, smul_eq_mul, mul_one, ← sum_filter,
    card_erase_of_mem (mem_univ r), card_univ] at hsum
  have hiff (v : V) : N v = 0 ↔ ∀ i ≠ r, p i ≠ v := by
    simp [N, filter_eq_empty_iff]
  simp_rw [hiff] at hsum
  change 1 + (∑ v, (N v - 1)) = _
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-- Choose one marked tail independently in each directed cycle. -/
def selectCycleTails (p : V → V) (r : V) (M : Finset V)
    (hmark : ∀ C ∈ parentCycles p r, (C ∩ M).Nonempty) : Finset V :=
  (parentCycles p r).image fun C => if h : C ∈ parentCycles p r then (hmark C h).choose else r

theorem selectCycleTails_spec (p : V → V) (r : V) (M : Finset V)
    (hmark : ∀ C ∈ parentCycles p r, (C ∩ M).Nonempty) :
    let cut := selectCycleTails p r M hmark
    cut.card = (parentCycles p r).card ∧ cut ⊆ M ∧
      (∀ C ∈ parentCycles p r, (C ∩ cut).card = 1) ∧ cut ⊆ univ.erase r ∧
      ∀ C ⊆ univ.erase r \ cut, C.Nonempty → ¬ParentClosed p C := by
  classical
  let fam := parentCycles p r
  let pick (C : Finset V) := if h : C ∈ fam then (hmark C h).choose else r
  have hp {C} (hC : C ∈ fam) : pick C ∈ C ∧ pick C ∈ M := by
    simpa [pick, hC] using mem_inter.mp (hmark C hC).choose_spec
  have hinj {C D} (hc : C ∈ fam) (hd : D ∈ fam) (h : pick C ∈ D) : C = D := by
    by_contra hne
    exact disjoint_left.mp (parentCycles_disjoint (mem_parentCycles.mp hc).2
      (mem_parentCycles.mp hd).2 hne) (hp hc).1 h
  let cut := fam.image pick
  have hsize : cut.card = fam.card := card_image_of_injOn (fun _ hC _ hD eq =>
    hinj hC hD (eq ▸ (hp hD).1))
  have hcut : cut ⊆ M := by rintro _ h; obtain ⟨C,hC,rfl⟩ := mem_image.mp h; exact (hp hC).2
  refine ⟨hsize, hcut, ?_, ?_⟩
  · intro C hC
    apply card_eq_one.mpr
    use pick C
    ext i
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hi,hk⟩
      obtain ⟨D,hD,rfl⟩ := mem_image.mp hk
      exact congrArg pick (hinj hD hC hi)
    · rintro rfl
      exact ⟨(hp hC).1, mem_image_of_mem _ hC⟩
  let D := (univ.erase r) \ cut
  have hD : ∀ C ⊆ D, C.Nonempty → ¬ ParentClosed p C := by
    intro S hs hne hc
    obtain ⟨C,hCS,hC⟩ := cycle_in_closed hne hc
    have hfr : C ∈ fam := mem_parentCycles.mpr ⟨fun hr =>
      (mem_erase.mp (mem_sdiff.mp (hs (hCS hr))).1).1 rfl, hC⟩
    exact (mem_sdiff.mp (hs (hCS (hp hfr).1))).2 (mem_image_of_mem pick hfr)
  have hcutr : cut ⊆ univ.erase r := by
    intro i hi
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨fun he => (mem_parentCycles.mp hC).1 (he ▸ (hp hC).1), mem_univ _⟩
  exact ⟨hcutr, hD⟩

/-- Any forest left by cutting parent arcs extends to a spanning tree. -/
theorem parent_extension_exists {G : SimpleGraph V} (hG : G.Connected) (p : V → V)
    (r : V) (cut : Finset V) (hpar : ∀ i ≠ r, G.Adj i (p i))
    (hD : ∀ C ⊆ univ.erase r \ cut, C.Nonempty → ¬ParentClosed p C) :
    (arcGraph p (univ.erase r \ cut)).IsAcyclic ∧
      ∃ T ∈ trees G, arcEdges p (univ.erase r \ cut) ⊆ T := by
  classical
  let D := univ.erase r \ cut
  have hacy := arcGraph_acyclic p D hD
  have hne (i) (hi : i ∈ D) := (hpar i (mem_erase.mp (mem_sdiff.mp hi).1).1).ne
  have hE := arcEdges_eq (p := p) hne
  have hle : arcGraph p D ≤ G := by
    apply SimpleGraph.edgeFinset_subset_edgeFinset.mp
    change edges (arcGraph p D) ⊆ edges G
    rw [hE]
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact G.mem_edgeFinset.mpr (hpar i (mem_erase.mp (mem_sdiff.mp hi).1).1)
  obtain ⟨K,hinc,hKG,hK⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hle hacy
  have hT : edges K ∈ trees G := mem_trees.mpr ⟨K,hKG,hK,rfl⟩
  have hET : arcEdges p D ⊆ edges K := hE ▸ SimpleGraph.edgeFinset_mono hinc
  exact ⟨hacy, edges K, hT, hET⟩

/-- Every spanning extension of the surviving parent arcs has the leaf bound.
No optimization over spanning extensions is involved. -/
theorem parent_extension_leaves {G : SimpleGraph V} {p : V → V} {r : V} {cut : Finset V}
    (hn : 2 ≤ Fintype.card V) (hcutr : cut ⊆ univ.erase r)
    (hD : ∀ C ⊆ univ.erase r \ cut, C.Nonempty → ¬ParentClosed p C)
    {T : Finset (Sym2 V)} (hT : T ∈ trees G) (hET : arcEdges p (univ.erase r \ cut) ⊆ T) :
    1 + parentSurplus p r ≤ (leaves T).card + 2 * cut.card := by
  classical
  let D := univ.erase r \ cut
  let added := T \ arcEdges p D
  have hadd : added.card = cut.card := by
    have hcutle := card_le_card hcutr
    simp only [card_erase_of_mem (mem_univ r), card_univ] at hcutle
    simp only [added, card_sdiff_of_subset hET, arcEdges_card hD, tree_card hT, D,
      card_sdiff_of_subset hcutr, card_erase_of_mem (mem_univ r), card_univ]
    omega
  let bad := added.biUnion Sym2.toFinset
  have hbad : bad.card ≤ 2 * cut.card := calc
    _ ≤ ∑ e ∈ added, e.toFinset.card := card_biUnion_le
    _ ≤ ∑ _e ∈ added, 2 := sum_le_sum (fun e _ => by rw [Sym2.card_toFinset]; split <;> decide)
    _ = _ := by simp [hadd, Nat.mul_comm]
  let zero := univ.filter (fun v => ∀ i ≠ r, p i ≠ v)
  have hz : zero ⊆ leaves (T) ∪ bad := by
    intro v hv
    by_cases hb : v ∈ bad
    · exact mem_union_right _ hb
    apply mem_union_left
    have hi : incident (T) v ⊆ {s(v, p v)} := by
      intro e he
      obtain ⟨het,hve⟩ := mem_filter.mp he
      have hea : e ∈ arcEdges p D := by
        by_contra hn
        exact hb (mem_biUnion.mpr ⟨e, mem_sdiff.mpr ⟨het,hn⟩, Sym2.mem_toFinset.mpr hve⟩)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hea
      rcases Sym2.mem_iff.mp hve with h | h
      · simp [h]
      · exact False.elim ((mem_filter.mp hv).2 i (mem_erase.mp (mem_sdiff.mp hi).1).1 h.symm)
    have hcard := card_le_card hi
    simp only [card_singleton] at hcard
    have hpos := tree_degree_pos hT hn v
    exact mem_filter.mpr ⟨mem_univ _, Nat.le_antisymm hcard hpos⟩
  have := (card_le_card hz).trans (card_union_le ..)
  rw [surplus_eq_childless]
  change zero.card ≤ (leaves (T)).card + 2 * cut.card
  omega

/-- Lemma 8, graph-theoretic repair. One tail per cycle is deleted. The
remaining arcs form a forest, which embeds in the returned spanning tree.
Each new edge can spoil at most two vertices that initially had no children. -/
theorem parent_forest_repair {G : SimpleGraph V} (hG : G.Connected) (r : V) (p : V → V)
    (hpar : ∀ i ≠ r, G.Adj i (p i)) (hn : 2 ≤ Fintype.card V)
    (M : Finset V) (hmark : ∀ C ∈ parentCycles p r, (C ∩ M).Nonempty) :
    (parentCycles p r).card ≤ M.card ∧
    ∃ cut : Finset V, cut.card = (parentCycles p r).card ∧ cut ⊆ M ∧
      (∀ C ∈ parentCycles p r, (C ∩ cut).card = 1) ∧
      (arcGraph p ((univ.erase r) \ cut)).IsAcyclic ∧
      ∃ T ∈ trees G, arcEdges p ((univ.erase r) \ cut) ⊆ T ∧
        1 + parentSurplus p r ≤ (leaves T).card + 2 * (parentCycles p r).card := by
  let cut := selectCycleTails p r M hmark
  obtain ⟨hc, hsub, hone, hroot, hD⟩ := selectCycleTails_spec p r M hmark
  obtain ⟨hacy, T, hT, hinc⟩ := parent_extension_exists hG p r cut hpar hD
  refine ⟨hc ▸ card_le_card hsub, cut, hc, hsub, hone, hacy, T, hT, hinc, ?_⟩
  exact (parent_extension_leaves hn hroot hD hT hinc).trans_eq (by rw [hc])

end
end MWISTMLST.MLST
