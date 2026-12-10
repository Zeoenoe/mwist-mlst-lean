module

public import MWISTMLST.MLST.FirstClaim
public import MWISTMLST.MLST.ParentForest
import Mathlib.Tactic

/-! # Root-precedence marks and cycle repair (Lemma 8) -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset Function
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B


/-- A mark is determined by the first piece in the union of the root and
coverage families. The two families are disjoint. -/
def marked (S : Finset P) (π : List P) (v : V) : Prop :=
  ∃ f ∈ rootedPieces S v, firstIn π (covering S v ∪ rootedPieces S v) f

open Classical in
def marks (S : Finset P) (π : List P) : Finset V := (univ.erase r).filter (marked S π)

def rootMass (y : P → ℝ) (v : V) : ℝ := ∑ f ∈ rootedPieces (positivePieces y) v, y f

omit [Fintype V] in
theorem rooted_disjoint_covering (S : Finset P) (i : V) :
    Disjoint (covering S i) (rootedPieces S i) := by
  apply disjoint_left.mpr
  intro f hf hg
  exact f.root_notMem ((mem_filter.mp hg).2 ▸ (mem_filter.mp hf).2)

theorem sum_positive_cover {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ) (i : V) :
    (∑ f ∈ covering (positivePieces y) i, y f) = coverMass y i := by
  classical
  simp only [covering, positivePieces, sum_filter, coverMass]
  apply sum_congr rfl
  intro f _
  by_cases h : 0 < y f
  · simp [h]
  · simp [le_antisymm (le_of_not_gt h) (hf.nonneg f)]

theorem sum_rootMass {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ) :
    ∑ v, rootMass y v = totalMass y := by
  classical
  simp only [rootMass, rootedPieces, sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  unfold positivePieces totalMass
  rw [sum_filter]
  apply sum_congr rfl
  intro f _
  split_ifs with hp
  · rfl
  · exact le_antisymm (hf.nonneg f) (le_of_not_gt hp)

theorem rootMass_global {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ) :
    rootMass y r = activeMass y r := by
  classical
  simp only [rootMass, rootedPieces, positivePieces, sum_filter, activeMass,
    Piece.globalRoot_active_iff]
  apply sum_congr rfl
  intro f _
  by_cases h : 0 < y f
  · simp [h]
  · simp [le_antisymm (le_of_not_gt h) (hf.nonneg f)]

omit [Fintype V] in
open Classical in
theorem marked_indicator (S : Finset P) (π : List P) (v : V) :
    (if marked S π v then (1 : ℝ) else 0) =
      ∑ f ∈ rootedPieces S v, if firstIn π (covering S v ∪ rootedPieces S v) f then 1 else 0 := by
  classical
  by_cases h : marked S π v
  · rw [ite_eq_left h]
    obtain ⟨g,hg,hfirst⟩ := h
    rw [sum_eq_single g]
    · simp [hfirst]
    · intro f _ hne
      exact ite_eq_right (fun hh => hne (Option.some.inj (hh.symm.trans hfirst)))
    · exact fun h => (h hg).elim
  · rw [ite_eq_right h]
    exact (sum_eq_zero (fun f hf => ite_eq_right (fun hh => h ⟨f,hf,hh⟩))).symm

/-- Lemma 8, exact one-vertex mark probability. -/
theorem mark_probability {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    {v : V} (hv : v ≠ r) :
    plProb y (positivePieces y) (fun π => marked (positivePieces y) π v) =
      rootMass y v / (1 + rootMass y v) := by
  classical
  let S := positivePieces y
  let C := covering S v
  let R := rootedPieces S v
  have hdiv : ∑ f ∈ C ∪ R, y f = 1 + rootMass y v := by
    rw [sum_union (rooted_disjoint_covering S v), sum_positive_cover hf, hf.coverage _ hv]
    rfl
  calc
    _ = ∑ f ∈ R, plProb y S (fun π => firstIn π (C ∪ R) f) := by
      unfold plProb plMean
      change (∑ π ∈ orders S, orderWeight y π * (if marked S π v then 1 else 0)) = _
      simp_rw [marked_indicator]
      simp only [mul_sum]
      rw [sum_comm]
    _ = ∑ f ∈ R, y f / (1 + rootMass y v) := by
      apply sum_congr rfl
      intro f hfR
      rw [pl_first (S := S) (A := C ∪ R) (fun _ h => (mem_filter.mp h).2)
        (union_subset (filter_subset ..) (filter_subset ..)) (mem_union_right _ hfR), hdiv]
    _ = _ := (Finset.sum_div ..).symm

/-- Expected number of root-precedence marks; precisely the loss charged in Lemma 8. -/
theorem expected_marks {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    {j : V} (hj : G.Adj r j) :
    plMean y (positivePieces y) (fun π => ((marks (positivePieces y) π).card : ℝ)) =
      ∑ v ∈ univ.erase r, rootMass y v / (1 + rootMass y v) ∧
    (∑ v ∈ univ.erase r, rootMass y v / (1 + rootMass y v)) ≤ totalMass y - activeMass y r ∧
    totalMass y - activeMass y r ≤ budget (V := V) B := by
  classical
  let S := positivePieces y
  have hroot := root_active_mass_ge_one hf hj
  refine ⟨?_, ?_, by linarith [hf.mass_le]⟩
  · calc
      _ = ∑ v ∈ univ.erase r, plProb y S (fun π => marked S π v) := by
        unfold plProb plMean
        simp only [marks, ← sum_boole, mul_sum]
        rw [sum_comm]
      _ = _ := sum_congr rfl fun v hv => mark_probability hf (mem_erase.mp hv).1
  · have h := sum_erase_add univ (rootMass y) (mem_univ r)
    rw [sum_rootMass hf, rootMass_global hf] at h
    apply le_trans (b := ∑ v ∈ univ.erase r, rootMass y v) _ (by linarith)
    apply sum_le_sum
    intro v _
    have hp : 0 ≤ rootMass y v := sum_nonneg (fun f _ => hf.nonneg f)
    exact div_le_self hp (by linarith)

private def claimTime (π : List P) (S : Finset P) (v : V) :=
  ((claimant π S v).map π.idxOf).getD π.length

omit [Fintype V] in
private theorem unmarked_time {π : List P} {S : Finset P} (hord : ∀ f ∈ S, f ∈ π)
    {v : V} (hc : (covering S v).Nonempty) (hn : ¬marked S π v)
    {f : P} (hfp : f ∈ S) (hfv : f.root = v ∨ v ∈ f.covered) :
    claimTime π S v ≤ π.idxOf f := by
  classical
  let A := covering S v ∪ rootedPieces S v
  have href : ∃ g, firstIn π A g := by
    cases h : π.find? (fun e => decide (e ∈ A)) with
    | none =>
      obtain ⟨g,hg⟩ := hc
      have := List.find?_eq_none.mp h g (hord g (mem_filter.mp hg).1)
      simp [A,hg] at this
    | some g => exact ⟨g,h⟩
  obtain ⟨g,hg⟩ := href
  have hgC : g ∈ covering S v := (mem_union.mp (firstIn_mem_set hg)).resolve_right
    (fun h => hn ⟨g,h,hg⟩)
  have hfirst : claimant π S v = some g := firstIn_mono_subset hg subset_union_left hgC
  have hfA : f ∈ A := hfv.elim (fun h => mem_union_right _ (mem_filter.mpr ⟨hfp,h⟩))
      (fun h => mem_union_left _ (mem_filter.mpr ⟨hfp,h⟩))
  simpa [claimTime, hfirst] using firstIn_idxOf_le hg hfA

theorem cycle_mark {π : List P} {S : Finset P} (hord : ∀ f ∈ S, f ∈ π)
    (hCov : ∀ i ≠ r, (covering S i).Nonempty) {C : Finset V}
    (hcycle : C ∈ parentCycles (assignedParent π S) r) : (C ∩ marks S π).Nonempty := by
  classical
  obtain ⟨hr,hne,hcl,hmin⟩ := mem_parentCycles.mp hcycle
  by_contra! he
  have unmarked (v : V) (hv : v ∈ C) : ¬marked S π v := by
    intro hm
    have hj : v ∈ C ∩ marks S π := mem_inter.mpr ⟨hv, mem_filter.mpr
      ⟨mem_erase.mpr ⟨fun h => hr (h ▸ hv),mem_univ _⟩,hm⟩⟩
    simp [he] at hj
  let time := claimTime π S
  obtain ⟨a,ha,least⟩ := C.exists_min_image time hne
  let D := C.filter (fun i => time i = time a)
  have hDC : ParentClosed (assignedParent π S) D := by
    intro i hi
    obtain ⟨hi,hminI⟩ := mem_filter.mp hi
    let v := assignedParent π S i
    have hv := hcl i hi
    obtain ⟨f,hf⟩ := claimant_exists hord (hCov i (fun h => hr (h ▸ hi)))
    have hfi := mem_filter.mp (firstIn_mem_set (A := covering S i) hf)
    have hp : v = f.parent i := by simp [v,assignedParent,hf]
    have hle := unmarked_time hord (hCov v (fun h => hr (h ▸ hv))) (unmarked v hv) hfi.1
      (by rw [hp]; exact (f.parent_mem i hfi.2).imp Eq.symm id)
    have hi' : time i = π.idxOf f := by simp [time,claimTime,hf]
    exact mem_filter.mpr ⟨hv, le_antisymm (hle.trans (hi' ▸ hminI.le)) (least v hv)⟩
  have hCsub := hmin D (filter_subset ..) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩ hDC
  obtain ⟨f,hf⟩ := claimant_exists hord (hCov a (fun h => hr (h ▸ ha)))
  have hall (i : V) (hi : i ∈ C) : claimant π S i = some f := by
    obtain ⟨g,hg⟩ := claimant_exists hord (hCov i (fun h => hr (h ▸ hi)))
    have hh := (mem_filter.mp (hCsub hi)).2
    have hgπ : g ∈ π := List.mem_of_find?_eq_some hg
    have hfπ : f ∈ π := List.mem_of_find?_eq_some hf
    exact hg.trans (congrArg some (idxOf_eq_imp_eq hgπ hfπ (by
      simpa [time, claimTime, hg, hf] using hh)))
  have hfC (i : V) (hi : i ∈ C) : i ∈ f.covered :=
    (mem_filter.mp (firstIn_mem_set (A := covering S i) (hall i hi))).2
  obtain ⟨k,hk⟩ := f.reaches a (hfC a ha)
  have hstay (n : ℕ) : f.parent^[n] a ∈ C := by
    induction n with
    | zero => exact ha
    | succ k ih => simpa [iterate_succ_apply',assignedParent,hall _ ih] using hcl _ ih
  exact f.root_notMem (hfC _ (hk ▸ hstay k))

theorem assignedParent_adj {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    (π : List P) (hord : ∀ f ∈ positivePieces y, f ∈ π) (i : V) (hi : i ≠ r) :
    G.Adj i (assignedParent π (positivePieces y) i) := by
  let S := positivePieces y
  have hex (i : V) (hi : i ≠ r) := claimant_exists hord (covering_nonempty hf hi)
  obtain ⟨f,hf⟩ := hex i hi
  change claimant π S i = some f at hf
  have hfi := (mem_filter.mp (firstIn_mem_set (A := covering S i) hf)).2
  change G.Adj i (assignedParent π S i)
  simpa [assignedParent, hf] using (f.adj i hfi).symm

theorem repaired_score_bound {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    (π : List P) (hord : ∀ f ∈ positivePieces y, f ∈ π) {T : Finset (Sym2 V)}
    (hcount : (parentCycles (assignedParent π (positivePieces y)) r).card ≤
      (marks (positivePieces y) π).card)
    (hleaf : 1 + parentSurplus (assignedParent π (positivePieces y)) r ≤
      (leaves T).card + 2 * (parentCycles (assignedParent π (positivePieces y)) r).card) :
    1 + totalScore y (positivePieces y) π - 2 * (marks (positivePieces y) π).card ≤
      (leaves T).card := by
  let S := positivePieces y
  have hex (i : V) (hi : i ≠ r) := claimant_exists hord (covering_nonempty hf hi)
  have hU := (lem_mlst_score (y := y) hex).2
  have hS : totalScore y S π ≤ (parentSurplus (assignedParent π S) r : ℝ) := by
    simpa [parentSurplus,childCount] using hU
  have hL : (1:ℝ) + parentSurplus (assignedParent π S) r ≤
      (leaves T).card + 2 * (parentCycles (assignedParent π S) r).card := by exact_mod_cast hleaf
  have hZ : ((parentCycles (assignedParent π S) r).card : ℝ) ≤ (marks S π).card := by
    exact_mod_cast hcount
  linarith

/-- Lemma 8 for each realized piece order. The deleted tails lie on distinct
cycles and are marks. The spanning tree retains every other parent arc. -/
theorem lem_mlst_repair {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (π : List P)
    (hord : ∀ f ∈ positivePieces y, f ∈ π) :
    let S := positivePieces y
    let p := assignedParent π S
    (parentCycles p r).card ≤ (marks S π).card ∧
    ∃ cut : Finset V, cut.card = (parentCycles p r).card ∧ cut ⊆ marks S π ∧
      (∀ C ∈ parentCycles p r, (C ∩ cut).card = 1) ∧ (arcGraph p (univ.erase r \ cut)).IsAcyclic ∧
      ∃ T ∈ trees G, arcEdges p (univ.erase r \ cut) ⊆ T ∧
        1 + totalScore y S π - 2 * (marks S π).card ≤ (leaves T).card := by
  classical
  dsimp only
  let S := positivePieces y
  have hpar := assignedParent_adj hf π hord
  obtain ⟨hcount, cut, hsize, hsub, hone, hforest, T, hT, hedge, hleaf⟩ :=
    parent_forest_repair hG r _ hpar hn (marks S π)
      (fun _ hc => cycle_mark hord (fun _ hi => covering_nonempty hf hi) hc)
  refine ⟨hcount, cut,hsize,hsub,hone,hforest,T,hT,hedge, ?_⟩
  exact repaired_score_bound hf π hord hcount hleaf

end
end MWISTMLST.MLST
