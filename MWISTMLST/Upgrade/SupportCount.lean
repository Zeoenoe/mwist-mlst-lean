module

public import MWISTMLST.Upgrade.ExtremeKernel
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-! The degree rows on a nonempty vertex set have one redundancy modulo
the tight total mass. Counting the remaining rows gives the support bound. -/
@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem handshaking (G : SimpleGraph V) (d : Sym2 V → ℝ) :
    ∑ v, ∑ e ∈ incident (edges G) v, d e = 2 * ∑ e ∈ edges G, d e := by
  simp only [incident, sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hh : u ≠ v := (G.mem_edgeSet.mp (inEdges.mp he)).ne
    have hi : (univ.filter fun w : V => w ∈ s(u,v)) = {u,v} := by
      ext w; simp [Sym2.mem_iff]
    rw [← sum_filter,hi,sum_pair hh,two_mul]

private def columns (J : Finset (Sym2 V)) (d : J → ℝ) (e : Sym2 V) :=
  if h : e ∈ J then d ⟨e,h⟩ else 0

private def rowMap (G : SimpleGraph V) (J : Finset (Sym2 V))
    (P : Finset (Finset (Sym2 V))) (W : Finset V) :
    (J → ℝ) →ₗ[ℝ] ((P → ℝ) × (W → ℝ)) where
  toFun d := (fun I => ∑ e ∈ I.val, columns J d e,
    fun v => ∑ e ∈ incident (edges G) v.val, columns J d e)
  map_add' a b := by
    have h (e) : columns J (a+b) e = columns J a e + columns J b e := by
      by_cases he : e ∈ J <;> simp [columns,he]
    simp only [h,sum_add_distrib]; rfl
  map_smul' t a := by
    have h (e) : columns J (t • a) e = t * columns J a e := by
      by_cases he : e ∈ J <;> simp [columns,he]
    simp only [h,← mul_sum]; rfl

theorem restricted_column_count {G : SimpleGraph V} (hc : G.Connected)
    {x y : Sym2 V → ℝ} (hy : y ∈ (degreeSlice G x).extremePoints ℝ)
    {J : Finset (Sym2 V)} (hj : J ⊆ edges (positiveSupport G y))
    {U : Finset V} (hu : U.Nonempty) (inside : ∀ e ∈ J, ∀ v ∈ e, v ∈ U) :
    J.card + 1 ≤ gRank J + U.card := by
  classical
  obtain ⟨a,ha⟩ := hu
  have hP : InSTPoly G y := hy.1.1
  obtain ⟨P,hcard,hrows⟩ := restricted_tight_rows hc hP hj
  let L := rowMap G J P (U.erase a)
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    let z := columns J d
    have hs : ∀ e, e ∉ J → z e = 0 := by intro e he; simp [z,columns,he]
    have outside : ∀ e, e ∉ edges G → z e = 0 :=
      fun e he => hs e fun hj' => he (edge_positive_iff.mp (hj hj')).1
    have ht := hrows z hs (fun I hi => congrFun (congrArg Prod.fst hd) ⟨I,hi⟩)
    have tot := ht _ (Subset.refl _) (rank_total hc hP)
    let D (v : V) := ∑ e ∈ incident (edges G) v, z e
    have hD (v : V) (hv : v ≠ a) : D v = 0 := by
      by_cases hm : v ∈ U
      · exact congrFun (congrArg Prod.snd hd) ⟨v,mem_erase.mpr ⟨hv,hm⟩⟩
      exact sum_eq_zero fun e he => hs e fun h => hm (inside e h v (mem_filter.mp he).2)
    have allD (v : V) : D v = 0 := by
      by_cases h : v = a
      · rw [h,← Fintype.sum_eq_single a hD]
        exact (handshaking G z).trans (by rw [tot,mul_zero])
      exact hD v h
    have hz := extreme_column_kernel hc hy z outside ht allD
    funext e
    simpa [z,columns,e.property] using congrFun hz e.val
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe,card_erase_of_mem ha] at h
  have : 0 < U.card := card_pos.mpr ⟨a,ha⟩
  omega

omit [Fintype V] [DecidableEq V] in
theorem rank_on_vertices [Finite V] {U : Finset V} (hu : U.Nonempty) {J : Finset (Sym2 V)}
    (inside : ∀ e ∈ J, ∀ v ∈ e, v ∈ U) : gRank J + 1 ≤ U.card := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨F,hf,ha,hc⟩ := rank_witness J
  let W : Set V := U
  have nw : Nonempty W := (show W.Nonempty from hu).to_subtype
  have lower : F.edgeSet ⊆ Sym2.map (Subtype.val : W → V) '' (F.induce W).edgeSet := by
    intro e he
    have h := inside e (hf (inEdges.mpr he))
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact ⟨s(⟨u,h u (by simp)⟩,⟨v,h v (by simp)⟩),by
        rw [SimpleGraph.edgeSet_induce]; exact he,rfl⟩
  have h := Set.ncard_le_ncard lower
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at h
  have hF : (edges F).card = F.edgeSet.ncard := by
    rw [edges,SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  rw [← hc,hF]
  have hk := (ha.induce W).ncard_edgeSet_add_one_le_card
  have heq : Nat.card W = U.card := by simp [W]
  omega

/-- The manuscript's support sparsity lemma, also for a subset of the induced edges. -/
theorem support_sparsity {G : SimpleGraph V} (hc : G.Connected)
    {x y : Sym2 V → ℝ} (hy : y ∈ (degreeSlice G x).extremePoints ℝ)
    {J : Finset (Sym2 V)} (hj : J ⊆ edges (positiveSupport G y))
    {U : Finset V} (hu : U.Nonempty) (inside : ∀ e ∈ J, ∀ v ∈ e, v ∈ U) :
    J.card + 2 ≤ 2 * U.card := by
  have := restricted_column_count hc hy hj hu inside
  have := rank_on_vertices hu inside
  omega

/-- Apply the induced bound separately to each component of the edge restriction.
The subtraction of two per component is essential for the rank inequality. -/
theorem support_rank {G : SimpleGraph V} (hc : G.Connected)
    {x y : Sym2 V → ℝ} (hy : y ∈ (degreeSlice G x).extremePoints ℝ)
    {J : Finset (Sym2 V)} (hj : J ⊆ edges (positiveSupport G y)) :
    J.card ≤ 2 * gRank J := by
  classical
  let K := edgeGraph J
  let _ := Fintype.ofFinite K.ConnectedComponent
  have hK : edges K = J := edgeGraph_exact hj
  have localBound (W : Set V) (hw : W.Nonempty) :
      (K.induce W).edgeSet.ncard + 2 ≤ 2 * W.ncard := by
    let A := Sym2.map (Subtype.val : W → V) '' (K.induce W).edgeSet
    have hA : A.toFinset ⊆ edges (positiveSupport G y) := by
      intro e he
      obtain ⟨f,hf,rfl⟩ := Set.mem_toFinset.mp he
      apply hj
      rw [← hK,inEdges]
      rw [SimpleGraph.edgeSet_induce] at hf
      exact hf
    have hw' : W.toFinset.Nonempty := by
      obtain ⟨v,hv⟩ := hw
      exact ⟨v,Set.mem_toFinset.mpr hv⟩
    have hin : ∀ e ∈ A.toFinset, ∀ v ∈ e, v ∈ W.toFinset := by
      intro e he v hv
      obtain ⟨f,_,rfl⟩ := Set.mem_toFinset.mp he
      induction f using Sym2.inductionOn with
      | _ a b =>
        change v ∈ s(a.val,b.val) at hv
        rcases Sym2.mem_iff.mp hv with rfl|rfl
        · exact Set.mem_toFinset.mpr a.property
        · exact Set.mem_toFinset.mpr b.property
    have h := support_sparsity hc hy hA hw' hin
    rw [← Set.ncard_eq_toFinset_card',← Set.ncard_eq_toFinset_card'] at h
    unfold A at h
    rwa [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at h
  have h := sum_le_sum (s := univ) (fun c _ => localBound c.supp c.nonempty_supp :
    ∀ c ∈ (univ : Finset K.ConnectedComponent), c.toSimpleGraph.edgeSet.ncard + 2 ≤ 2*c.supp.ncard)
  change (∑ c : K.ConnectedComponent, (c.toSimpleGraph.edgeSet.ncard + 2)) ≤
    ∑ c : K.ConnectedComponent, 2 * c.supp.ncard at h
  rw [sum_add_distrib,K.sum_connectedComponent_ncard_edgeSet,← mul_sum,
    K.sum_connectedComponent_ncard_supp,sum_const,card_univ,smul_eq_mul,
    ← Nat.card_eq_fintype_card] at h
  have hd : K.edgeSet.ncard = J.card := by
    rw [← hK,edges,SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  change J.card ≤ 2 * (Nat.card V - Nat.card K.ConnectedComponent)
  omega

end
end MWISTMLST.Upgrade.Internal
