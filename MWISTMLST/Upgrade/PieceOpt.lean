module

public import MWISTMLST.Upgrade.PieceComparison
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem mass_le_one {r : V} {B : ℕ} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) {c : Col V} (hc : c ∈ columns G r B) :
    y c ≤ 1 := by
  classical
  obtain ⟨leg,_,_⟩ := mem_columns.mp hc
  obtain ⟨e,he⟩ := leg.1
  have h : e.1 ∈ tails c := mem_image_of_mem _ he
  rw [← feas.cover e.1 (fun eq => leg.2.1 (eq ▸ h))]
  unfold total
  have pos (j) (hj : j ∈ columns G r B) :
      0 ≤ y j * (if e.1 ∈ tails j then 1 else 0) := by
    split <;> simp [feas.pos j hj]
  simpa [h] using single_le_sum pos hc

theorem exists_piece_max {r : V} {B : ℕ} {y₀ : Col V → ℝ}
    (init : Feasible (columns G r B) r B y₀)
    (score : (Col V → ℝ) → ℝ) (cont : Continuous score)
    (depends : ∀ y p, (∀ f, total (columns G r B) p f = total (columns G r B) y f) →
      score y = score p) :
    let D := columns G r B
    ∃ y, Feasible D r B y ∧ ∀ y', Feasible D r B y' → score y' ≤ score y := by
  classical
  intro D
  let P := Set.Icc (0 : Col V → ℝ) 1 ∩ {y | Feasible D r B y}
  have proj (y : Col V → ℝ) (hy : Feasible D r B y) :
      ∃ p ∈ P, score y = score p := by
    let p := fun c => if c ∈ D then y c else 0
    have eq (f : Col V → ℝ) : total D p f = total D y f := by
      exact sum_congr rfl fun c hc => by simp [p,hc]
    refine ⟨p,⟨⟨fun c => ?_,fun c => ?_⟩,⟨fun c hc => ?_,fun v hv => ?_,?_⟩⟩,?_⟩
    · by_cases h : c ∈ D <;> simp [p,h,hy.pos]
    · by_cases h : c ∈ D
      · simpa [p,h] using mass_le_one hy h
      · simp [p,h]
    · simpa [p,hc] using hy.pos c hc
    · rw [eq]; exact hy.cover v hv
    · rw [eq]; exact hy.budget
    · exact depends y p eq
  have continuousT (f : Col V → ℝ) : Continuous (fun y => total D y f) := by
    unfold total; fun_prop
  have closed : IsClosed {y | Feasible D r B y} := by
    have eq : {y | Feasible D r B y} =
        (⋂ c ∈ D, {y : Col V → ℝ | 0 ≤ y c}) ∩
        (⋂ v, ⋂ (_ : v ≠ r), {y | total D y (fun c => if v ∈ tails c then 1 else 0) = 1}) ∩
        {y | (B : ℝ) * (total D y (fun _ => 1)-1) ≤ (Fintype.card V-1 : ℕ)} := by
      ext y
      simp only [Set.mem_setOf_eq,Set.mem_iInter,Set.mem_inter_iff]
      exact ⟨fun h => ⟨⟨h.pos,h.cover⟩,h.budget⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
    rw [eq]
    exact ((isClosed_iInter fun c => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply c)).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (continuousT _) continuous_const)).inter
      (isClosed_le (continuous_const.mul ((continuousT _).sub continuous_const)) continuous_const)
  obtain ⟨p,hp,_⟩ := proj y₀ init
  have compactP : IsCompact P := isCompact_Icc.inter_right closed
  obtain ⟨best,hbest,max⟩ := compactP.exists_isMaxOn ⟨p,hp⟩
    (f := score) cont.continuousOn
  refine ⟨best,hbest.2,fun y hy => ?_⟩
  obtain ⟨q,hq,eq⟩ := proj y hy
  exact eq.le.trans (max hq)

theorem exists_ordinary_max {r : V} {B : ℕ} {y₀ : Col V → ℝ}
    (init : Feasible (columns G r B) r B y₀) :
    let D := columns G r B
    ∃ y, Feasible D r B y ∧ ∀ y', Feasible D r B y' → ordinary r D y' ≤ ordinary r D y := by
  refine exists_piece_max init (ordinary r (columns G r B)) ?_ ?_
  · unfold ordinary total; fun_prop
  · intro y p eq; unfold ordinary; simp_rw [eq]

/-- No supplied LP solution or comparison tree: some root of the input
graph has an attained ordinary LP optimum of at least the stated value. -/
theorem attained_opt_comparison (conn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {B : ℕ} (hB : 0 < B) :
    ∃ T ∈ trees G, (leaves T).card = optLeaf G ∧ ∃ r : V, ∃ y,
      let D := columns G r B
      Feasible D r B y ∧ (∀ q, Feasible D r B q → ordinary r D q ≤ ordinary r D y) ∧
      (2/3 : ℝ)*(optLeaf G) + 2/9 + (branchExcess T : ℝ)/1800 -
        2*(T.card : ℝ)/B ≤ ordinary r D y := by
  obtain ⟨T,ht,opt,r,q,fq,lower⟩ := ordinary_opt_comparison conn hn hB
  obtain ⟨y,fy,max⟩ := exists_ordinary_max fq
  exact ⟨T,ht,opt,r,y,fy,max,lower.trans (max q fq)⟩

end
end MWISTMLST.Upgrade.Leaf.PieceLP
