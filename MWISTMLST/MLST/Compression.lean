module

public import MWISTMLST.MLST.Chain
public import MWISTMLST.MLST.RadiusThree
public import MWISTMLST.MLST.StarPacking
import Mathlib.Tactic

/-! # Chain compression and leaf density (Section 5.1) -/

@[expose] public section
namespace MWISTMLST
open SimpleGraph Finset
noncomputable section
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- A maximal chain with more than one interior, in coordinates separating
the interior from the rest of the graph. The boundary has degree different
from two. The boundary vertices may be equal. -/
structure MaximalChain (G : SimpleGraph V) (W : Type*) (k : ℕ) where
  core : SimpleGraph W
  left : W
  right : W
  iso : chainGraph core left right k ≃g G
  left_maximal : (G.neighborSet (iso (.inl left))).ncard ≠ 2
  right_maximal : (G.neighborSet (iso (.inl right))).ncard ≠ 2

/-- The spectrum records all attainable leaf counts, retaining both
directions of the tree-conversion result when compressions are composed. -/
def LeafSpectrum (G : SimpleGraph V) (d : ℕ) := ∃ T ∈ trees G, (leaves T).card = d

private theorem optLeaf_le_of_spectrum {G : SimpleGraph V} {H : SimpleGraph W}
    (h : ∀ d, LeafSpectrum G d → LeafSpectrum H d) : optLeaf G ≤ optLeaf H := by
  apply Finset.sup_le_iff.mpr
  intro T ht
  obtain ⟨U,hU,hL⟩ := h _ ⟨T,ht,rfl⟩
  exact hL ▸ leaf_count_le_optLeaf hU

/-- Equality of all attainable leaf counts implies equality of their maxima,
including the empty tree families of disconnected inputs. -/
theorem optLeaf_eq_of_leafSpectrum {G : SimpleGraph V} {H : SimpleGraph W}
    (h : ∀ d, LeafSpectrum G d ↔ LeafSpectrum H d) : optLeaf G = optLeaf H :=
  le_antisymm (optLeaf_le_of_spectrum fun d => (h d).mp)
    (optLeaf_le_of_spectrum fun d => (h d).mpr)

/-- Relabel the edges of the given subgraph and its leaves along an isomorphism. -/
theorem map_subgraph_leaf_count {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : SimpleGraph V) (hF : F ≤ G) :
    F.map e.toEquiv.toEmbedding ≤ H ∧
      (leaves (edges (F.map e.toEquiv.toEmbedding))).card = (leaves (edges F)).card := by
  classical
  let σ := e.toEquiv
  let F' := F.map σ.toEmbedding
  have hh : F' ≤ H := by
    rintro u v hu
    obtain ⟨u', v',ha,rfl,rfl⟩ := (SimpleGraph.map_adj σ.toEmbedding F _ _).mp hu
    exact e.map_adj_iff.mpr (hF ha)
  refine ⟨hh,?_⟩
  have eq : (leaves (edges F)).map σ.toEmbedding = leaves (edges F') := by
    ext w
    obtain ⟨v,rfl⟩ := σ.surjective w
    simp only [mem_map,leaves,mem_filter,mem_univ,true_and,degree_edges]
    constructor
    · rintro ⟨u,hu,he⟩
      have : u = v := σ.injective he
      subst u
      exact (degree_map_apply F σ.toEmbedding v).trans hu
    · intro hv
      refine ⟨v,?_,rfl⟩
      exact (degree_map_apply F σ.toEmbedding v).symm.trans hv
  rw [← eq,card_map]

private theorem spectrum_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ)
    (h : LeafSpectrum G d) : LeafSpectrum H d := by
  obtain ⟨_,ht,hd⟩ := h
  obtain ⟨F,hF,hT,rfl⟩ := mem_trees.mp ht
  obtain ⟨hle,count⟩ := map_subgraph_leaf_count e F hF
  exact ⟨_,mem_trees.mpr ⟨_,hle,(Iso.map e.toEquiv F).isTree_iff.mp hT,rfl⟩,count.trans hd⟩

theorem leafSpectrum_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ) :
    LeafSpectrum G d ↔ LeafSpectrum H d := ⟨spectrum_map e d,spectrum_map e.symm d⟩

/-- The two-way conversion on the original labels of a presented maximal chain. -/
theorem MaximalChain.leafSpectrum {G : SimpleGraph V} {k : ℕ} (C : MaximalChain G W k) (d : ℕ) :
    LeafSpectrum G d ↔ LeafSpectrum (chainGraph C.core C.left C.right 0) d :=
  (leafSpectrum_iso C.iso d).symm.trans (lem_mlst_compression ..)

omit [DecidableEq V] in
/-- Split a concrete run of three consecutive interiors from the rest of the
graph. Every adjacency, including those at a repeated boundary, is preserved. -/
theorem run_presentation (G : SimpleGraph V) (h : LongDegreeTwoRun G) :
    ∃ (S : Finset V) (C : SimpleGraph S) (a b : S),
      Nonempty (chainGraph C a b 1 ≃g G) := by
  classical
  obtain ⟨a,b,c,d,e,hab,hbc,hcd,hde,hac,had,hbd,hbe,hce,db,dc,dd⟩ := h
  have hb := hab.ne
  have hc := hbc.ne
  have hd := hcd.ne
  have he := hde.ne
  let X : Finset V := {b,c,d}
  let S := Xᶜ
  have ma : a ∈ S := by simp [S,X,hb,hac,had]
  have me : e ∈ S := by simp [S,X,hbe.symm,hce.symm,he.symm]
  let C := G.induce (S : Set V)
  let point (i : Fin 3) : V := ![b,c,d] i
  let f : ChainVertex S 1 → V := Sum.elim Subtype.val point
  have inside (i : Fin 3) : point i ∈ X := by fin_cases i <;> simp [point,X]
  have inj : Function.Injective f := by
    rintro (u|i) (v|j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change u.val = point j at h
      exact False.elim ((mem_compl.mp u.2) (h.symm ▸ inside j))
    · change point i = v.val at h
      exact False.elim ((mem_compl.mp v.2) (h ▸ inside i))
    · fin_cases i <;> fin_cases j <;> simp_all [f,point]
  have surj : Function.Surjective f := by
    intro u
    by_cases hu : u ∈ S
    · exact ⟨.inl ⟨u,hu⟩,rfl⟩
    · have hx : u ∈ X := by simpa [S] using hu
      simp only [X,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨.inr 0,rfl⟩
      · exact ⟨.inr 1,rfl⟩
      · exact ⟨.inr 2,rfl⟩
  let σ := Equiv.ofBijective f ⟨inj,surj⟩
  have pair {v x y : V} (h1 : G.Adj v x) (h2 : G.Adj v y) (hne : x ≠ y) (hdeg : G.degree v = 2) :
      ∀ z, G.Adj v z ↔ z = x ∨ z = y := by
    have eq : ({x,y} : Finset V) = G.neighborFinset v := by
      apply eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff, h1, h2]
      · simp [hdeg,hne]
    intro z
    rw [← G.mem_neighborFinset, ← eq]
    simp
  have nb := pair hab.symm hbc hac db
  have nc := pair hbc.symm hcd hbd dc
  have nd := pair hcd.symm hde hce dd
  have old (v : S) : v.val ≠ b ∧ v.val ≠ c ∧ v.val ≠ d := by
    simpa [S,X,not_or] using v.property
  refine ⟨S,C,⟨a,ma⟩,⟨e,me⟩,⟨{ toEquiv := σ, map_rel_iff' := ?_ }⟩⟩
  rintro (u|i) (v|j)
  · rfl
  · change G.Adj u.val (point j) ↔ ports _ _ _ _ _ _ _
    rw [adj_comm]
    obtain ⟨ub,uc,ud⟩ := old u
    fin_cases j <;> simp [point,ports,nb,nc,nd,ub,uc,ud,Subtype.ext_iff]
  · change G.Adj (point i) v.val ↔ ports _ _ _ _ _ _ _
    obtain ⟨vb,vc,vd⟩ := old v
    fin_cases i <;> simp [point,ports,nb,nc,nd,vb,vc,vd,Subtype.ext_iff]
  · change G.Adj (point i) (point j) ↔ True ∧ (pathGraph 3).Adj i j
    fin_cases i <;> fin_cases j <;> simp_all [point,SimpleGraph.pathGraph_adj]; grind

/-- Repeatedly shorten a three-interior segment. Each iteration removes a
vertex and retains the entire leaf spectrum. The terminal test detects
both open and returning chains. -/
theorem exists_chain_compression (G : SimpleGraph V) :
    ∃ n ≤ Fintype.card V, ∃ H : SimpleGraph (Fin n),
      ¬LongDegreeTwoRun H ∧ ∀ d, LeafSpectrum G d ↔ LeafSpectrum H d := by
  classical
  have reduce (m : ℕ) (A : SimpleGraph (Fin m)) :
      ∃ n ≤ m, ∃ H : SimpleGraph (Fin n),
        ¬LongDegreeTwoRun H ∧ ∀ d, LeafSpectrum A d ↔ LeafSpectrum H d := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases h : LongDegreeTwoRun A
      · obtain ⟨S,C,a,b,⟨iso⟩⟩ := run_presentation A h
        let D := chainGraph C a b 0
        let t := Fintype.card (ChainVertex S 0)
        let σ := Fintype.equivFin (ChainVertex S 0)
        have eq := Fintype.card_congr iso.toEquiv
        simp [ChainVertex] at eq
        have ht : t < m := by dsimp [t,ChainVertex]; simp; omega
        obtain ⟨n,hn,H,hH,spec⟩ := ih t ht (D.map σ.toEmbedding)
        refine ⟨n,hn.trans ht.le,H,hH,fun d => ?_⟩
        exact ((leafSpectrum_iso iso d).symm.trans
          (lem_mlst_compression C a b 1 d)).trans
            ((leafSpectrum_iso (Iso.map σ D) d).trans (spec d))
      · exact ⟨m,le_rfl,A,h,fun _ => Iff.rfl⟩
  let σ := Fintype.equivFin V
  obtain ⟨n,hn,H,hH,spec⟩ := reduce _ (G.map σ.toEmbedding)
  exact ⟨n,hn,H,hH,fun d => (leafSpectrum_iso (Iso.map σ G) d).trans (spec d)⟩

open Classical in
private theorem three_le_optLeaf_of_branch {G : SimpleGraph V} (hG : G.Connected)
    (v : V) (hv : 3 ≤ G.degree v) : 3 ≤ optLeaf G := by
  classical
  have hn : 2 ≤ Fintype.card V := by have := G.degree_lt_card_verts v; omega
  obtain ⟨L,hs,hL⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (G.neighborFinset v).card from hv)
  have s := (StarPacking.empty (G := G)).push v L (notMem_empty _) (by simp) hL
    (fun u hu => ((G.mem_neighborFinset ..).mp (hs hu)).symm)
  exact (s.leaf_bounds hG hn).1

open Classical in
/-- Lemma 6. A reduced connected graph containing a branching vertex has
at most twenty-five times as many vertices as its maximum tree leaf count. -/
theorem lem_mlst_density (G : SimpleGraph V) (hG : G.Connected)
    (branch : ∃ v, 3 ≤ G.degree v) (short : ¬LongDegreeTwoRun G) :
    Fintype.card V ≤ 25 * optLeaf G := by
  classical
  obtain ⟨v,hv⟩ := branch
  obtain ⟨X,l,s,residual⟩ := maximal_star_packing G
  have hX : X.Nonempty := by
    by_contra! hx
    have h := residual v (by simp [hx])
    have eq : univ.filter (fun u => G.Adj v u ∧ u ∉ X) = G.neighborFinset v := by
      ext u
      simp [hx]
    rw [eq,card_neighborFinset_eq_degree] at h
    omega
  have hn : 2 ≤ Fintype.card V := by have := G.degree_lt_card_verts v; omega
  obtain ⟨hl,hz⟩ := s.leaf_bounds hG hn
  have h := radius_three_count hG hX short residual
  rw [s.card] at h
  omega

open Classical in
/-- Connectivity, branching and density at the terminal graph of a reduction. -/
theorem compression_properties {G : SimpleGraph V} (hG : G.Connected)
    (branch : ∃ v, 3 ≤ G.degree v) {n : ℕ} {H : SimpleGraph (Fin n)}
    (short : ¬LongDegreeTwoRun H) (spec : ∀ d, LeafSpectrum G d ↔ LeafSpectrum H d) :
    H.Connected ∧ (∃ v, 3 ≤ H.degree v) ∧ optLeaf H = optLeaf G ∧ n ≤ 25 * optLeaf G := by
  classical
  have eq := optLeaf_eq_of_leafSpectrum spec
  obtain ⟨T,hT,hL⟩ := (spec _).mp (exists_optLeaf hG)
  obtain ⟨F,hFH,hF,rfl⟩ := mem_trees.mp hT
  have hH := hF.connected.mono hFH
  obtain ⟨v,hv⟩ := branch
  have hk := three_le_optLeaf_of_branch hG v hv
  have hN : 2 ≤ Fintype.card (Fin n) := by
    have := Finset.card_le_univ (leaves (edges F))
    omega
  have br : ∃ v, 3 ≤ H.degree v := by
    by_contra! hd
    have low (u : Fin n) : degree (edges F) u - 2 = 0 := by
      rw [degree_edges]
      have := F.degree_le_of_le (v := u) hFH
      have := hd u
      omega
    rw [leaf_count_eq_two_add_sum_excess hT hN] at hL
    simp [low] at hL
    omega
  refine ⟨hH,br,eq.symm,?_⟩
  simpa [eq] using lem_mlst_density H hH br short

open Classical in
/-- The result of all reductions is connected, admits precisely the original
leaf counts and has at most twenty-five vertices per optimal leaf. -/
theorem exists_connected_compression (G : SimpleGraph V) (hG : G.Connected)
    (branch : ∃ v, 3 ≤ G.degree v) :
    ∃ n ≤ Fintype.card V, ∃ H : SimpleGraph (Fin n), H.Connected ∧
      (∃ v, 3 ≤ H.degree v) ∧ ¬LongDegreeTwoRun H ∧
      (∀ d, LeafSpectrum G d ↔ LeafSpectrum H d) ∧ optLeaf H = optLeaf G ∧ n ≤ 25 * optLeaf G := by
  obtain ⟨n,hn,H,short,spec⟩ := exists_chain_compression G
  obtain ⟨hH,br,eq,dens⟩ := compression_properties hG branch short spec
  exact ⟨n,hn,H,hH,br,short,spec,eq,dens⟩

end
end MWISTMLST
