module

public import MWISTMLST.MLST.Extended
public import MWISTMLST.MLST.Pinning
public import MWISTMLST.MLST.BasicOptimum
public import MWISTMLST.MLST.Leaves
import Mathlib.Tactic

/-! # Value and extended formulation of the rooted piece LP (Propositions 3 and 4) -/
@[expose] public section
namespace MWISTMLST.MLST

open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}

/-- Root choice in Section 5.2. A branch vertex guarantees that a
maximum-degree root has a neighbor and at least three incident edges. -/
theorem exists_maximum_root (h : ∃ v, 3 ≤ degree (edges G) v) :
    ∃ r : V, (∀ v, degree (edges G) v ≤ degree (edges G) r) ∧
      3 ≤ degree (edges G) r ∧ ∃ i, G.Adj r i := by
  classical
  obtain ⟨w,hw⟩ := h
  obtain ⟨r,_,hm⟩ := Finset.exists_max_image univ (degree (edges G)) ⟨w,mem_univ _⟩
  have hr := hw.trans (hm w (mem_univ _))
  refine ⟨r,fun v => hm v (mem_univ _),hr,?_⟩
  rw [degree_edges,← G.card_neighborFinset_eq_degree] at hr
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset r).card)
  exact ⟨i,(G.mem_neighborFinset r i).mp hi⟩

open Classical in
/-- Unit weights on the bounded pieces obtained from one rooted spanning tree.
The real LP slacks charge occurrences as a piece root, with one free occurrence
at the global root. -/
theorem tree_piece_cover (hB : 0 < B) (hnbr : ∃ i, G.Adj r i)
    {T : Finset (Sym2 V)} (ht : T ∈ trees G) :
    ∃ (Q : Finset (Piece G r B)) (θ : V → ℝ),
      (∀ f ∈ Q, f.covered.card ≤ 2 * B - 1) ∧
      PieceFeasible (fun f => if f ∈ Q then 1 else 0) θ ∧
      ((leaves T).card : ℝ) - 2 - budget (V := V) B ≤
        pieceValue (fun f => if f ∈ Q then 1 else 0) := by
  classical
  obtain ⟨H,hHG,hH,rfl⟩ := mem_trees.mp ht
  obtain ⟨o,hdeg⟩ := exists_pinned_orientation hHG hH r
  let S := univ.erase r
  obtain ⟨Q,hc,hf,hnum⟩ := o.partition hB S (by simp [S]) (by
    intro i _
    by_cases h : o.parent i = r <;> simp [S,h])
  let y : Piece G r B → ℝ := fun f => if f ∈ Q then 1 else 0
  let ρ : V → ℝ := fun v => ∑ f ∈ Q, if f.root = v then 1 else 0
  let θ : V → ℝ := fun v => ρ v - if v = r then 1 else 0
  have hn : ∀ f, 0 ≤ y f := fun f => by dsimp [y]; split <;> norm_num
  have hmass : totalMass y = (Q.card : ℝ) := by simp [totalMass,y]
  have cov (v : V) : coverMass y v = ∑ f ∈ Q, if v ∈ f.covered then (1 : ℝ) else 0 := by
    unfold coverMass
    rw [← sum_filter_of_ne (s := univ) (p := fun f => f ∈ Q)]
    · rw [filter_mem_eq_inter,univ_inter]
      apply sum_congr rfl
      intro f hf
      by_cases h : v ∈ f.covered <;> simp [h,y,hf]
    · intro f _ h
      by_contra hf
      simp [y,hf] at h
  have row (v : V) : coverMass y v = if v = r then 0 else 1 := by
    rw [cov, sum_boole, hc]
    by_cases hv : v = r <;> simp [S,hv]
  have hpct : (Q.card : ℝ) ≤ 1 + budget (V := V) B := by
    have hb : (0 : ℝ) < B := by exact_mod_cast hB
    rw [budget,← sub_le_iff_le_add']
    have hq : (Q.card : ℝ) * B ≤ ((Fintype.card V - 1 : ℕ) : ℝ) + B := by
      exact_mod_cast (by simpa [S] using hnum : Q.card*B ≤ Fintype.card V-1+B)
    apply (le_div_iff₀ hb).mpr
    linarith
  have arow (v : V) : activeMass y v = ∑ f ∈ Q, if (f.children v).Nonempty then 1 else 0 := by
    unfold activeMass
    rw [← sum_filter_of_ne (s := univ) (p := fun f => f ∈ Q)]
    · rw [filter_mem_eq_inter,univ_inter]
      apply sum_congr rfl
      intro f hf
      simp [y,hf]
    · intro f _ h
      by_contra hn'
      simp [y,hn'] at h
  have rootrow : activeMass y r = ρ r := by simp only [arow,ρ,Piece.globalRoot_active_iff]
  have rootlow : 1 ≤ ρ r := by
    obtain ⟨i,hi⟩ := hnbr
    have hrw : coverMass y i = 1 := by simp [row,hi.ne.symm]
    rw [← rootrow,← hrw]
    apply sum_le_sum
    intro f _
    by_cases hf : i ∈ f.covered
    · have ha : (f.children r).Nonempty := ⟨i,mem_filter.mpr ⟨hf,f.pinned i hf hi⟩⟩
      simp [hf,ha]
    · simp only [hf,ite_false]
      split <;> simp [hn]
  have cnt (v : V) : activeMass y v ≤ coverMass y v + ρ v := by
    rw [arow,cov,← sum_add_distrib]
    apply sum_le_sum
    intro f _
    by_cases h : (f.children v).Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨hic,hp⟩ := mem_filter.mp hi
      have hm := f.parent_mem i hic
      rw [hp] at hm
      split_ifs <;> aesop
    · simp only [h,ite_false]
      positivity
  have thetapos v : 0 ≤ θ v := by
    by_cases h : v = r
    · simpa [θ,h] using rootlow
    · simp [θ,h,ρ]
  have sumrho : ∑ v, ρ v = (Q.card : ℝ) := by
    dsimp [ρ]
    rw [sum_comm]
    simp
  have sumtheta : ∑ v, θ v = (Q.card : ℝ) - 1 := by simp [θ,sum_sub_distrib,sumrho]
  have hfeas : PieceFeasible y θ :=
    ⟨fun i hi => by simp [row,hi],hmass.le.trans hpct,fun v => by
       have := cnt v
       by_cases h : v = r <;> simp [row,h,θ] at * <;> linarith,
     by rw [sumtheta]; linarith,hn,thetapos⟩
  let M := insert r ((leaves (edges H))ᶜ)
  have act (v : V) : activeMass y v ≤ (if v ∈ M then 1 else 0) + θ v := by
    by_cases h : v ∈ M
    · simpa [h] using hfeas.active_le v
    · have hnroot : v ≠ r := fun hv => h (hv ▸ mem_insert_self ..)
      have hvleaf : degree (edges H) v = 1 := by
        simpa [M,hnroot,leaves] using h
      have z : activeMass y v = 0 := by
        rw [arow]
        apply sum_eq_zero
        intro f hfin
        apply ite_eq_right
        rintro ⟨i,hi⟩
        obtain ⟨hic,hpar⟩ := mem_filter.mp hi
        have hir : i ≠ r := fun he => f.no_root (he ▸ hic)
        have h₂ := hdeg v i hnroot hir (((hf f hfin).2 i hic).symm.trans hpar)
        omega
      simpa [h,z] using thetapos v
  have htot := sum_le_sum (s := univ) (fun v _ => act v)
  rw [sum_add_distrib,sumtheta] at htot
  simp only [sum_boole,filter_mem_eq_inter,univ_inter] at htot
  have hcard : M.card ≤ Fintype.card V - (leaves (edges H)).card + 1 := by
    simpa [M,Finset.card_compl] using card_insert_le r ((leaves (edges H))ᶜ)
  have hl := card_le_univ (leaves (edges H))
  have hcardR : (M.card : ℝ) ≤ Fintype.card V - (leaves (edges H)).card + 1 := by
    have hu : (M.card : ℝ) + (leaves (edges H)).card ≤ Fintype.card V+1 := by
      exact_mod_cast (by omega : M.card + (leaves (edges H)).card ≤ Fintype.card V+1)
    linarith
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  refine ⟨Q,θ,fun f h => (hf f h).1,hfeas,?_⟩
  change _ ≤ pieceValue y
  rw [pieceValue_identity hfeas,Nat.cast_sub hV,Nat.cast_one]
  linarith

/-- Proposition 3. Pinning and partitioning an optimal tree yields a feasible
unit-mass cover with value at least `OPTleaf - 2 - (n-1)/B`. The argument
works for any root with a neighbor, hence in particular for a maximum-degree
root of degree at least three as chosen by the algorithm. -/
theorem prop_mlst_piece_value (hG : G.Connected) (hB : 0 < B) (hnbr : ∃ i, G.Adj r i) :
    (optLeaf G : ℝ) - 2 - budget (V := V) B ≤ pieceOptimum G r B := by
  obtain ⟨T,ht,hK⟩ := exists_optLeaf hG
  obtain ⟨Q,θ,_,hf,h⟩ := tree_piece_cover hB hnbr ht
  rw [← hK]
  exact h.trans (pieceValue_le_optimum hf)

/-- Attainment by a basic-size support, as required by the rounding step. -/
theorem exists_sparse_piece_optimum (hG : G.Connected) (hB : 0 < B) (hnbr : ∃ i, G.Adj r i) :
    ∃ (y : Piece G r B → ℝ) (θ : V → ℝ), PieceFeasible y θ ∧
      pieceValue y = pieceOptimum G r B ∧
      (univ.filter (fun f => 0 < y f)).card ≤ 2 * Fintype.card V + 2 := by
  classical
  obtain ⟨T,ht⟩ := trees_nonempty hG
  obtain ⟨_,_,_,hf,_⟩ := tree_piece_cover hB hnbr ht
  obtain ⟨y,θ,hf,ho⟩ := exists_pieceOptimum hf
  obtain ⟨y',hf',_,_,_,he,hc⟩ := sparse_piece_cover hf
  exact ⟨y',θ,hf',he.trans ho,hc⟩

/-- An optimal basic feasible solution with the Section 5 support bound. -/
theorem exists_basic_piece_optimum (hG : G.Connected) (hB : 0 < B) (hnbr : ∃ i, G.Adj r i) :
    ∃ (y : Piece G r B → ℝ) (θ : V → ℝ), PieceFeasible y θ ∧
      pieceValue y = pieceOptimum G r B ∧
      (y,θ) ∈ Set.extremePoints ℝ {p : (Piece G r B → ℝ) × (V → ℝ) | PieceFeasible p.1 p.2} ∧
      (univ.filter (fun f => 0 < y f)).card ≤ 2 * Fintype.card V + 2 := by
  obtain ⟨_,_,hf,hopt,hsize⟩ := exists_sparse_piece_optimum hG hB hnbr
  obtain ⟨y,θ,feas,opt,extremal,sub⟩ := extreme_piece_optimum hf hopt
  exact ⟨y,θ,feas,opt,extremal,(card_le_card sub).trans hsize⟩

/-- Proposition 4 and Appendix A.3. The color-coding LP projects exactly onto
the piece cover rows, and an optimal cover exists on at most `2n + 2` pieces. -/
theorem prop_mlst_extended (hG : G.Connected) (hB : 0 < B) (hnbr : ∃ i, G.Adj r i) :
    let k := min (Fintype.card V) (2 * B + 1)
    (∃ (hk : 0 < k) (family : Finset (V → Fin (2 * k ^ 2))),
      ExactColorFormulation G r B k hk family) ∧
    ∃ (y : Piece G r B → ℝ) (θ : V → ℝ), PieceFeasible y θ ∧
      pieceValue y = pieceOptimum G r B ∧
      (y,θ) ∈ Set.extremePoints ℝ {p : (Piece G r B → ℝ) × (V → ℝ) | PieceFeasible p.1 p.2} ∧
      (univ.filter (fun f => 0 < y f)).card ≤ 2 * Fintype.card V + 2 := by
  classical
  obtain ⟨T,hT⟩ := trees_nonempty hG
  have hcard := tree_card hT
  have hsub := card_le_card (tree_subset hT)
  obtain ⟨i,hi⟩ := hnbr
  have hn : 1 < Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr ⟨r,i,hi.ne⟩
  exact ⟨exists_color_formulation G r B (by omega), exists_basic_piece_optimum hG hB ⟨i,hi⟩⟩

end
end MWISTMLST.MLST

