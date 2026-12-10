module

public import MWISTMLST.MLST.LocalScoreBasic
public import MWISTMLST.MLST.GlobalAssembly
import Mathlib.Tactic

/-! # The six-vertex instance attaining equality in Lemma 10 (Remark 2) -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
namespace SixVertex
abbrev V := Fin 6
def edgeList : Finset (Sym2 V) := {s(0,1),s(0,2),s(0,3),s(1,4),s(1,5),s(2,4),s(3,5)}

def graph : SimpleGraph V where
  Adj i j := s(i,j) ∈ edgeList
  symm := ⟨fun _ _ h => Sym2.eq_swap .. ▸ h⟩
  loopless := ⟨by intro i; fin_cases i <;> decide⟩

instance : DecidableRel graph.Adj := fun i j => inferInstanceAs (Decidable (s(i,j) ∈ edgeList))

abbrev P := Piece graph 0 2

def proposed : Fin 3 → Finset V := ![{1,2,4,5},{2,3,4},{1,3,5}]
def parent : Fin 3 → V → V := ![![0,0,0,3,1,1],![0,1,0,0,2,5],![0,0,2,0,4,3]]

def piece (i : Fin 3) : P where
  root := 0
  covered := proposed i
  parent := parent i
  root_notMem := by fin_cases i <;> decide
  parent_outside := by fin_cases i <;> decide
  parent_mem := by fin_cases i <;> decide
  reaches := fun v hv => ⟨2,by
    fin_cases i <;> fin_cases v <;> first | rfl | exact absurd hv (by decide)⟩
  adj := by fin_cases i <;> decide
  nonempty := by fin_cases i <;> decide
  size_le := by fin_cases i <;> decide
  no_root := by fin_cases i <;> decide
  pinned := by fin_cases i <;> decide

noncomputable section
def support : Finset P := univ.image piece
def mass (f : P) : ℝ := if f ∈ support then 1/2 else 0
def slack (v : V) : ℝ := if v = 0 then 1/2 else 0

theorem piece_inj : Function.Injective piece := by
  intro i j h
  have eq := congrArg Piece.covered h
  change proposed i = proposed j at eq
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd eq (by decide)

theorem piece_mem (i : Fin 3) : piece i ∈ support := mem_image_of_mem piece (mem_univ i)

theorem support_card : support.card = 3 := by
  rw [support,card_image_of_injective _ piece_inj]
  decide

theorem graph_connected : graph.Connected := by
  have reaches (i : V) : graph.Reachable 0 i := by
    fin_cases i
    · rfl
    · exact (show graph.Adj 0 1 by decide).reachable
    · exact (show graph.Adj 0 2 by decide).reachable
    · exact (show graph.Adj 0 3 by decide).reachable
    · exact (show graph.Adj 0 1 by decide).reachable.trans (show graph.Adj 1 4 by decide).reachable
    · exact (show graph.Adj 0 1 by decide).reachable.trans (show graph.Adj 1 5 by decide).reachable
  exact ⟨fun u v => (reaches u).symm.trans (reaches v)⟩

theorem max_degree_root (v : V) : graph.degree v ≤ graph.degree 0 := by
  fin_cases v <;> decide

theorem positive_eq : positivePieces mass = support := by
  classical
  ext f
  by_cases h : f ∈ support <;> simp [positivePieces,mass,h]

private theorem on_support (u : P → ℝ) : (∑ f, u f * mass f) = ∑ i, u (piece i) / 2 := by
  classical
  simp only [mass,mul_ite,mul_zero,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter,support,sum_image piece_inj.injOn]
  exact sum_congr rfl (fun i _ => by ring)

theorem cover_row (v : V) : coverMass mass v = if v = 0 then 0 else 1 := by
  classical
  have h := on_support (fun f => if v ∈ f.covered then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at h
  calc
    _ = ∑ f, if v ∈ f.covered then mass f else 0 := by
      unfold coverMass
      apply sum_congr rfl
      intro f _
      by_cases hv : v ∈ f.covered <;> simp [hv]
    _ = _ := h
    _ = _ := by
      rw [Fin.sum_univ_three]
      fin_cases v <;> norm_num +decide [piece,proposed]

theorem active_row (v : V) :
    activeMass mass v = ![(3:ℝ)/2,1/2,1/2,1/2,0,0] v := by
  classical
  have h := on_support (fun f => if (f.children v).Nonempty then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at h
  rw [show activeMass mass v = _ from h,Fin.sum_univ_three]
  fin_cases v <;>
    norm_num +decide [piece,Piece.children,proposed,parent,filter_insert,filter_singleton]

theorem feasible : PieceFeasible mass slack := by
  classical
  have hm := on_support (fun _ => 1)
  simp only [one_mul, Fin.sum_univ_three] at hm
  refine ⟨fun v hv => by simp [cover_row,hv],?_,?_,?_,?_,?_⟩
  · change (∑ f, mass f) ≤ _
    rw [hm]
    norm_num [budget,V]
  · intro v
    rw [active_row]
    fin_cases v <;> norm_num [slack]
  · norm_num [slack, budget,V,Finset.sum_ite_eq']
  · intro f
    unfold mass
    split <;> norm_num
  · intro v
    unfold slack
    split <;> norm_num

theorem active_one : activePieces support 1 = {piece 0} := by
  classical
  ext f
  simp only [activePieces,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hf,ha⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    fin_cases i <;> first | rfl | exact absurd ha (by decide)
  · rintro rfl
    exact ⟨piece_mem _,by decide⟩

theorem root_one_children : (piece 0).children 1 = {4,5} := by decide

theorem local_branch : localBranch mass 1 = 1/2 := by
  rw [localBranch,on_support,Fin.sum_univ_three]
  rw [show ((piece 0).children 1).card = 2 by decide,
    show ((piece 1).children 1).card = 0 by decide,
    show ((piece 2).children 1).card = 0 by decide]
  norm_num

/-- Parent labels decrease for every permissible first claim. -/
theorem order_acyclic (π : List P) : parentCycles (assignedParent π support) 0 = ∅ := by
  classical
  have dec (v : V) (hv : v ≠ 0) : assignedParent π support v < v := by
    cases h : claimant π support v with
    | none => simpa [assignedParent,h] using (Fin.pos_iff_ne_zero.mpr hv)
    | some f =>
      obtain ⟨hf,hv'⟩ := mem_filter.mp (firstIn_mem_set (A := covering support v) h)
      obtain ⟨i,_,rfl⟩ := mem_image.mp hf
      simp only [assignedParent,h,Option.map_some,Option.getD_some]
      fin_cases i <;> fin_cases v <;> first | decide | exact absurd hv' (by decide)
  apply eq_empty_iff_forall_notMem.mpr
  intro C hC
  obtain ⟨hroot,hne,hcl,_⟩ := mem_parentCycles.mp hC
  let v := C.min' hne
  have hv : v ∈ C := min'_mem _ _
  exact (dec v (fun e => hroot (e ▸ hv))).not_ge (min'_le _ _ (hcl v hv))

private theorem cover_union : ({4,5} : Finset V).biUnion (covering support) = support := by
  classical
  apply Subset.antisymm (biUnion_subset.mpr fun _ _ => filter_subset ..)
  intro g hg
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  fin_cases i
  · exact mem_biUnion.mpr ⟨4,by decide,mem_filter.mpr ⟨piece_mem _,by decide⟩⟩
  · exact mem_biUnion.mpr ⟨4,by decide,mem_filter.mpr ⟨piece_mem _,by decide⟩⟩
  · exact mem_biUnion.mpr ⟨5,by decide,mem_filter.mpr ⟨piece_mem _,by decide⟩⟩

private theorem first_probability :
    plProb mass support (fun π => firstIn π support (piece 0)) = 1 / 3 := by
  rw [pl_first (fun f hf => by simp [mass,hf]) (Subset.rfl) (piece_mem 0)]
  have sum : (∑ f ∈ support, mass f) = 3 / 2 := by
    rw [support,sum_image piece_inj.injOn,Fin.sum_univ_three]
    norm_num [mass,piece_mem]
  rw [sum]
  norm_num [mass,piece_mem]

theorem within_mean :
    plMean mass support (fun π => (((claimedCount π support 1 (piece 0)) - 1 : ℕ) : ℝ)) = 1/3 := by
  have h := within_conditional mass support support [] 1 (piece 0) (piece_mem 0)
  have hs : (({4,5} : Finset V).powerset.filter (fun I => 2 ≤ I.card)) = {{4,5}} := by decide
  have hc : covering support 4 ∪ covering support 5 = support := by simpa using cover_union
  simpa [root_one_children,hs,hc,first_probability] using h

theorem expected_branch :
    plMean mass support (fun π => (((childCount π support 1) - 1 : ℕ) : ℝ)) = 1/3 := by
  rw [← within_mean]
  apply sum_congr rfl
  intro π hπ
  have ex (i : V) (hi : i ≠ 0) : ∃ f, claimant π support i = some f := by
    apply claimant_exists (fun f hf => List.mem_toFinset.mp ((mem_orders.mp hπ).2 ▸ hf))
    rw [← positive_eq]
    exact covering_nonempty feasible hi
  dsimp only
  rw [childCount_eq_sum ex,active_one,sum_singleton]

theorem normalized_pair :
    normalizedScore mass support 1 (piece 0) {4,5} = 2/3 := by
  have within : withinScore mass support (piece 0) {4,5} = 2/3 := by
    rw [← root_one_children]
    change (plMean mass support (fun π => ((claimedCount π support 1 (piece 0) - 1 : ℕ) : ℝ))) /
      mass (piece 0) = _
    rw [within_mean]
    norm_num [mass,piece_mem]
  simp [normalizedScore,within,crossScore,active_one,witnessValue]

end
end SixVertex

open SixVertex in
/-- Remark 2. Exact equality in the two-child inequality on the six-vertex
graph with the three half-mass pieces listed in the paper. -/
theorem rem_mlst_tightness :
    graph.Connected ∧ (∀ v, graph.degree v ≤ graph.degree 0) ∧
    (positivePieces mass).card = 3 ∧ (∀ i, mass (piece i) = 1 / 2) ∧ PieceFeasible mass slack ∧
    (∀ π, parentCycles (assignedParent π support) 0 = ∅) ∧
    localBranch mass 1 = 1 / 2 ∧ activeMass mass 1 = 1 / 2 ∧
    plMean mass support (fun π => ((childCount π support 1 - 1 : ℕ) : ℝ)) = 1 / 3 ∧
    normalizedScore mass support 1 (piece 0) {4,5} = 2 / 3 ∧
    normalizedScore mass support 1 (piece 0) {4,5} + 1 / (9 * activeMass mass 1) =
      (7 * (({4,5} : Finset V).card : ℝ) - 6) / 9 := by
  have h : activeMass mass 1 = 1 / 2 := by rw [active_row]; rfl
  refine ⟨graph_connected, max_degree_root, positive_eq ▸ support_card,
    fun i => by simp [mass,piece_mem], feasible, order_acyclic, local_branch, h,
    expected_branch, normalized_pair, ?_⟩
  rw [h, normalized_pair]
  norm_num
end MWISTMLST.MLST

