module

public import MWISTMLST.MLST.DensityLayers
import Mathlib.Tactic

/-! # Packing disjoint three-edge stars (Lemma 6) -/
@[expose] public section
namespace MWISTMLST
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Add one chosen attachment edge from each vertex of `A`. -/
private def attachSet (F : SimpleGraph V) (A : Finset V) (p : V → V) : SimpleGraph V where
  Adj u v := F.Adj u v ∨ ((u ∈ A ∧ p u = v) ∨ (v ∈ A ∧ p v = u)) ∧ u ≠ v
  symm := ⟨by grind [adj_comm]⟩
  loopless := ⟨by simp⟩

omit [Fintype V] [DecidableEq V] in
private theorem attach_acyclic (F : SimpleGraph V) (hF : F.IsAcyclic) (A : Finset V) (p : V → V)
    (away : ∀ x ∈ A, p x ∉ A) (isol : ∀ x ∈ A, ∀ v, ¬F.Adj x v) : (attachSet F A p).IsAcyclic := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa [show attachSet F ∅ p = F by ext; simp [attachSet]] using hF
  | @insert x A hx ih =>
    have ha (u : V) (hu : u ∈ A) : p u ∉ insert x A := away u (mem_insert_of_mem hu)
    have hpx := away x (mem_insert_self ..)
    have hle : (attachSet F A p).IsAcyclic := ih
      (fun u hu h => ha u hu (mem_insert_of_mem h))
      (fun u hu => isol u (mem_insert_of_mem hu))
    have iso (u : V) : ¬(attachSet F A p).Adj x u := by
      rintro (h|⟨h,_⟩)
      · exact isol x (mem_insert_self ..) u h
      · rcases h with ⟨h,_⟩ | ⟨h,he⟩
        · exact hx h
        · exact ha u h (by simp [he])
    have hn : ¬(attachSet F A p).Reachable x (p x) := by
      rintro ⟨w⟩
      have hne : x ≠ p x := by rintro h; exact hpx (by simp [← h])
      exact iso _ (w.adj_snd (fun h => hne h.eq))
    have eq : attachSet F (insert x A) p = attachSet F A p ⊔ edge x (p x) := by
      ext u v
      simp only [attachSet,sup_adj,edge_adj,mem_insert]
      grind
    rw [eq]
    exact hle.sup_edge_of_not_reachable hn

/-- The inductive constructors list a family of disjoint three-edge stars.
The indices are its union of vertices and its number of stars. -/
inductive StarPacking (G : SimpleGraph V) : Finset V → ℕ → Prop
  | empty : StarPacking G ∅ 0
  | push {X : Finset V} {l : ℕ} (s : StarPacking G X l) (c : V) (L : Finset V)
      (hc : c ∉ X) (hd : Disjoint L X) (hL : L.card = 3) (ha : ∀ u ∈ L, G.Adj u c) :
      StarPacking G (insert c (L ∪ X)) (l+1)

omit [Fintype V] in
theorem StarPacking.card {X : Finset V} {l : ℕ} (s : StarPacking G X l) : X.card = 4*l := by
  induction s with
  | empty => simp
  | @push X l _ c L hc hd hL ha ih =>
    have h : c ∉ L := fun h => (ha c h).ne rfl
    rw [card_insert_of_notMem (by simp [h,hc]), card_union_of_disjoint hd, hL, ih]
    omega

open Classical in
private theorem StarPacking.forest {X : Finset V} {l : ℕ} (s : StarPacking G X l) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧
      (∀ ⦃u v⦄, F.Adj u v → u ∈ X) ∧
      6*l ≤ ∑ v ∈ X, F.degree v ∧ l ≤ ∑ v ∈ X, (F.degree v - 2) := by
  classical
  induction s with
  | empty => exact ⟨⊥,bot_le,isAcyclic_bot,by simp,by simp,by simp⟩
  | @push X l s c L hc hd hL ha ih =>
    obtain ⟨F,hle,hacy,hs,hdeg,hex⟩ := ih
    let H := attachSet F L (fun _ => c)
    have hcL : c ∉ L := fun h => (ha c h).ne rfl
    have fh : F ≤ H := fun _ _ h => Or.inl h
    have hh : H ≤ G := by
      rintro u v (h|⟨h,_⟩)
      · exact hle h
      · rcases h with ⟨hu,rfl⟩|⟨hv,rfl⟩
        · exact ha _ hu
        · exact (ha _ hv).symm
    have edgeH (u : V) (hu : u ∈ L) : H.Adj u c :=
      Or.inr ⟨Or.inl ⟨hu,rfl⟩,(ha _ hu).ne⟩
    have hsub : L ⊆ H.neighborFinset c :=
      fun u hu => (H.mem_neighborFinset _ _).mpr (edgeH u hu).symm
    have hc3 : 3 ≤ H.degree c := hL ▸ card_le_card hsub
    have hL3 : 3 ≤ ∑ v ∈ L, H.degree v := by
      calc
        _ = ∑ _v ∈ L, 1 := by simp [hL]
        _ ≤ _ := sum_le_sum fun v hv => (edgeH v hv).degree_pos_left
    have hCX : c ∉ L ∪ X := by simp [hcL,hc]
    refine ⟨H,hh,attach_acyclic F hacy L _ (fun _ _ => hcL)
      (fun x hx _ h => disjoint_left.mp hd hx (hs h)),?_,?_,?_⟩
    · rintro u v (h|⟨h,_⟩)
      · exact mem_insert_of_mem (mem_union_right _ (hs h))
      · rcases h with ⟨hu,_⟩|⟨_,rfl⟩
        · exact mem_insert_of_mem (mem_union_left _ hu)
        · exact mem_insert_self ..
    · rw [sum_insert hCX,sum_union hd]
      have hmono := Finset.sum_le_sum (s := X) (fun v _ => F.degree_le_of_le (v := v) fh)
      omega
    · rw [sum_insert hCX,sum_union hd]
      have hmono := Finset.sum_le_sum (s := X) (fun v _ =>
        Nat.sub_le_sub_right (F.degree_le_of_le (v := v) fh) 2)
      omega

open Classical in
/-- The maximal packing leaves residual degree at most two everywhere. -/
theorem maximal_star_packing (G : SimpleGraph V) :
    ∃ X l, StarPacking G X l ∧
      ∀ v ∉ X, (univ.filter (fun u => G.Adj v u ∧ u ∉ X)).card ≤ 2 := by
  classical
  let P : Finset (Finset V) := univ.filter (fun X => ∃ l, StarPacking G X l)
  have hP : P.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,0,.empty⟩⟩
  obtain ⟨X,hX,hmax⟩ := P.exists_max_image Finset.card hP
  obtain ⟨l,hs⟩ := (mem_filter.mp hX).2
  refine ⟨X,l,hs,?_⟩
  intro c hc
  by_contra! hbad
  obtain ⟨L,hl,hL⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from hbad)
  have hd : Disjoint L X := disjoint_left.mpr fun u hu => (mem_filter.mp (hl hu)).2.2
  have ha : ∀ u ∈ L, G.Adj u c := fun u hu => (mem_filter.mp (hl hu)).2.1.symm
  have hs' := hs.push c L hc hd hL ha
  have hmem : insert c (L ∪ X) ∈ P := mem_filter.mpr ⟨mem_univ _,_,hs'⟩
  have := hmax _ hmem
  rw [hs'.card,hs.card] at this
  omega

open Classical in
/-- The forest containing the stars and one attachment for every external
neighbor extends to a spanning tree. The two degree counts control both
the number of stars and their vertex boundary. -/
theorem StarPacking.leaf_bounds {X : Finset V} {l : ℕ} (s : StarPacking G X l)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    l + 2 ≤ optLeaf G ∧ (outerBoundary G X).card ≤ 3 * optLeaf G := by
  classical
  obtain ⟨F,hle,hacy,hs,hdeg,hex⟩ := s.forest
  let Z := outerBoundary G X
  have hz {v} (hv : v ∈ Z) : v ∉ X ∧ ∃ u ∈ X, G.Adj v u := (mem_filter.mp hv).2
  let p (v : V) := if h : v ∈ Z then (hz h).2.choose else v
  have hp {v : V} (hv : v ∈ Z) : p v ∈ X ∧ G.Adj v (p v) := by
    simpa [p,hv] using (hz hv).2.choose_spec
  let H := attachSet F Z p
  have hg : H ≤ G := by
    rintro u v (h|⟨h,_⟩)
    · exact hle h
    · rcases h with ⟨hu,rfl⟩ | ⟨hv,rfl⟩
      · exact (hp hu).2
      · exact (hp hv).2.symm
  have hacyH : H.IsAcyclic := attach_acyclic F hacy Z p
    (fun v hv h => (hz h).1 (hp hv).1) (fun v hv _ ha => (hz hv).1 (hs ha))
  obtain ⟨T,hHT,hTG,ht⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hg hacyH
  have hentry : edges T ∈ trees G := mem_trees.mpr ⟨T,hTG,ht,rfl⟩
  have hbound := leaf_count_le_optLeaf hentry
  rw [leaf_count_eq_two_add_sum_excess hentry hn] at hbound
  simp_rw [degree_edges] at hbound
  have fT : F ≤ T := fun _ _ h => hHT (Or.inl h)
  have hexT : ∑ v ∈ X, (F.degree v - 2) ≤ ∑ v, (T.degree v - 2) := by
    apply le_trans (Finset.sum_le_sum
      (fun v _ => Nat.sub_le_sub_right (F.degree_le_of_le (v := v) fT) 2))
    exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum (v : V) : F.degree v + (Z.filter (fun u => p u = v)).card ≤ T.degree v := by
    let S := Z.filter (fun u => p u = v)
    have dis : Disjoint (F.neighborFinset v) S := disjoint_left.mpr fun u hu hS =>
      (hz (mem_filter.mp hS).1).1 (hs ((F.mem_neighborFinset _ _).mp hu).symm)
    have sub : F.neighborFinset v ∪ S ⊆ T.neighborFinset v := by
      intro u hu
      apply (T.mem_neighborFinset _ _).mpr
      rcases mem_union.mp hu with hu|hu
      · exact fT ((F.mem_neighborFinset _ _).mp hu)
      · change u ∈ Z.filter (fun x => p x = v) at hu
        obtain ⟨hZ,he⟩ := mem_filter.mp hu
        rw [← he]
        exact (hHT (show H.Adj u (p u) from Or.inr ⟨Or.inl ⟨hZ,rfl⟩,(hp hZ).2.ne⟩)).symm
    simpa only [card_union_of_disjoint dis,card_neighborFinset_eq_degree] using card_le_card sub
  have total := Finset.sum_le_sum (s := X) (fun v _ => hsum v)
  rw [sum_add_distrib, ← Finset.card_eq_sum_card_fiberwise (fun u hu => (hp hu).1)] at total
  have hplus := Finset.sum_le_sum (s := X) (fun v _ =>
    show T.degree v ≤ 2 + (T.degree v - 2) by omega)
  rw [sum_add_distrib] at hplus
  simp only [sum_const, smul_eq_mul, s.card] at hplus
  have hXex : ∑ v ∈ X, (T.degree v - 2) ≤ ∑ v, (T.degree v - 2) :=
    sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  change _ ∧ Z.card ≤ _
  omega

end
end MWISTMLST
