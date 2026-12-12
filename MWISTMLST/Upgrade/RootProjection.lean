module

public import MWISTMLST.Upgrade.InputGuarantee
public import MWISTMLST.Upgrade.RootedGroups
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Sym2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x : Sym2 V → ℝ}

/-- One incoming flow variable per root, endpoint and edge. The zeros
off the incidence relation allow dense, fixed-size indexing. -/
def rootedLP (G : SimpleGraph V) (x : Sym2 V → ℝ) : Prop :=
  (∀ e, e ∉ edges G → x e = 0) ∧
  ∃ y : V → V → Sym2 V → ℝ,
    (∀ r v e, e ∈ edges G → 0 ≤ y r v e) ∧
    (∀ r v e, v ∉ e → y r v e = 0) ∧
    (∀ r e, e ∈ edges G → ∑ v, y r v e = x e) ∧
    ∀ r v, ∑ e ∈ edges G, y r v e = if v = r then 0 else 1

private theorem tree_flow {T : Finset (Sym2 V)} (ht : T ∈ trees G) (r : V) :
    ∃ y : V → Sym2 V → ℝ,
      (∀ v e, 0 ≤ y v e) ∧ (∀ v e, v ∉ e → y v e = 0) ∧
      (∀ e, ∑ v, y v e = chi T e) ∧
      ∀ v, ∑ e ∈ edges G, y v e = if v = r then 0 else 1 := by
  obtain ⟨p,_,_,_,im,_⟩ := Leaf.rootedGroups_of_tree ht r
  let A : Finset V := {r}ᶜ
  let f := fun v => s(v,p v)
  have eq : A.image f = T := im
  have inj : Set.InjOn f A := by
    apply card_image_iff.mp
    rw [eq,tree_card ht]
    simp [A,card_compl]
  let y := fun v e => if v ∈ A ∧ f v = e then (1:ℝ) else 0
  refine ⟨y,fun v e => by unfold y; split <;> norm_num,?_,?_,?_⟩
  · intro v e h
    exact if_neg (fun j => h (by rw [← j.2]; simp [f]))
  · intro e
    by_cases he : e ∈ T
    · have hh := he
      rw [← eq] at hh
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
      rw [sum_eq_single v]
      · simp [y,hv,chi,he]
      · intro u _ ne
        exact if_neg (fun j => ne (inj j.1 hv j.2))
      · simp
    · have z (v : V) : y v e = 0 := if_neg (fun h => he (eq ▸ mem_image.mpr ⟨v,h⟩))
      simp [z,chi,he]
  · intro v
    by_cases hv : v = r
    · subst v; simp [y,A]
    have ha : v ∈ A := by simp [A,hv]
    have he := tree_subset ht (show f v ∈ T by rw [← eq]; exact mem_image_of_mem _ ha)
    simp [y,ha,he,hv]

theorem rootedLP_of_poly (hx : InSTPoly G x) : rootedLP G x := by
  classical
  obtain ⟨a,pos,mass,decomp⟩ := hx
  have flow (T : Finset (Sym2 V)) (r : V) := fun h : T ∈ trees G => tree_flow h r
  let y := fun T r => if h : T ∈ trees G then (flow T r h).choose else fun _ _ => 0
  have spec (T) (h : T ∈ trees G) (r) :
      (∀ v e, 0 ≤ y T r v e) ∧ (∀ v e, v ∉ e → y T r v e = 0) ∧
      (∀ e, ∑ v, y T r v e = chi T e) ∧
      ∀ v, ∑ e ∈ edges G, y T r v e = if v = r then 0 else 1 := by
    simpa only [y,dif_pos h] using (flow T r h).choose_spec
  refine ⟨?_,fun r v e => ∑ T ∈ trees G, a T*y T r v e,?_,?_,?_,?_⟩
  · intro e he
    rw [decomp]
    exact sum_eq_zero fun T hT => by simp [chi,show e ∉ T from fun h => he (tree_subset hT h)]
  · intro r v e _
    exact sum_nonneg fun T ht => mul_nonneg (pos _ ht) ((spec T ht r).1 v e)
  · intro r v e h
    exact sum_eq_zero fun T ht => by rw [(spec T ht r).2.1 v e h,mul_zero]
  · intro r e _
    rw [decomp,sum_comm]
    exact sum_congr rfl fun T ht => by rw [← mul_sum,(spec T ht r).2.2.1]
  · intro r v
    rw [sum_comm]
    calc
      _ = ∑ T ∈ trees G, a T * (if v = r then (0:ℝ) else 1) :=
        sum_congr rfl fun T ht => by rw [← mul_sum,(spec T ht r).2.2.2]
      _ = _ := by rw [← sum_mul,mass,one_mul]

theorem poly_of_rootedLP (hc : G.Connected) (hx : rootedLP G x) : InSTPoly G x := by
  classical
  obtain ⟨out,y,pos,off,col,row⟩ := hx
  apply inSTPoly_of_rank hc out
  · obtain ⟨r⟩ := hc.nonempty
    rw [gRank_graph hc]
    calc
      _ = ∑ e ∈ edges G, ∑ v, y r v e := sum_congr rfl fun e he => (col r e he).symm
      _ = ∑ v, if v = r then (0:ℝ) else 1 := by rw [sum_comm]; simp_rw [row]
      _ = _ := by
        have eq (v : V) : (if v = r then (0:ℝ) else 1) = if v ≠ r then 1 else 0 := by split <;> simp_all
        simp_rw [eq]
        rw [← sum_filter,show univ.filter (fun v => v ≠ r) = ({r}ᶜ : Finset V) by ext; simp]
        simp [card_compl]
  intro J hj
  let K := edgeGraph J
  letI := Fintype.ofFinite K.ConnectedComponent
  have rep (c : K.ConnectedComponent) : ∃ v, K.connectedComponentMk v = c := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => exact ⟨v,rfl⟩
  choose a ha using rep
  let root := fun v => a (K.connectedComponentMk v)
  have onEdge (e : Sym2 V) (he : e ∈ J) :
      x e = ∑ v, y (root v) v e := by
    induction e using Sym2.inductionOn with
    | _ u w =>
      have h : K.Adj u w := by
        change s(u,w) ∈ K.edgeSet
        rw [← inEdges,show edges K = J from edgeGraph_exact hj]
        exact he
      have eq : root u = root w := congrArg a
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h)
      rw [← col (root u) _ (hj he)]
      apply sum_congr rfl
      intro v _
      by_cases mem : v ∈ s(u,w)
      · rcases Sym2.mem_iff.mp mem with rfl|rfl
        · rfl
        · rw [eq]
      · rw [off _ _ _ mem,off _ _ _ mem]
  let R := univ.image a
  have inj : Function.Injective a := Function.LeftInverse.injective
    (show Function.LeftInverse K.connectedComponentMk a from ha)
  have count : R.card = Nat.card K.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]; unfold R; rw [card_image_of_injective _ inj,card_univ]
  have mem (v : V) : v ∈ R ↔ v = root v := by
    constructor
    · intro h
      obtain ⟨c,_,rfl⟩ := mem_image.mp h
      simp [root,ha]
    · intro h; exact mem_image.mpr ⟨_,mem_univ _,h.symm⟩
  calc
    _ = ∑ v, ∑ e ∈ J, y (root v) v e := by
      rw [sum_comm]; exact sum_congr rfl onEdge
    _ ≤ ∑ v, if v ∈ R then (0:ℝ) else 1 := by
      apply sum_le_sum
      intro v _
      rw [← show (∑ e ∈ edges G, y (root v) v e) = if v ∈ R then 0 else 1 by
        rw [row]; simp only [mem]]
      exact sum_le_sum_of_subset_of_nonneg hj (fun e he _ => pos _ _ e he)
    _ = _ := by
      have eq (v : V) : (if v ∈ R then (0:ℝ) else 1) = if v ∉ R then 1 else 0 := by
        by_cases h : v ∈ R <;> simp [h]
      simp_rw [eq]
      rw [← sum_filter,show univ.filter (fun v => v ∉ R) = Rᶜ by ext; simp]
      simp only [sum_const,nsmul_eq_mul,mul_one,card_compl,count]
      rw [gRank,Nat.card_eq_fintype_card (α := V)]

end
end MWISTMLST.Upgrade.Internal
