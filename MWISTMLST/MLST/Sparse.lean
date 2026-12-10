module

public import MWISTMLST.MLST.PieceBasic
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-! # Attainment and sparsity of the piece LP (Proposition 4) -/

@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}

theorem pieceValue_le_optimum {y : Piece G r B → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ) :
    pieceValue y ≤ pieceOptimum G r B := by
  unfold pieceOptimum
  refine le_csSup ?_ ⟨y, θ, hf, rfl⟩
  refine ⟨((Fintype.card V - 1 : ℕ) : ℝ), ?_⟩
  rintro _ ⟨y',θ',hf',rfl⟩
  rw [pieceValue_identity hf']
  exact sub_le_self _ (sum_nonneg fun v _ => sum_nonneg fun f _ => by
    split <;> simp [hf'.nonneg])

/-- The feasible region of the piece LP is closed and bounded in finite dimensions. -/
theorem isCompact_pieceFeasible :
    IsCompact {p : (Piece G r B → ℝ) × (V → ℝ) | PieceFeasible p.1 p.2} := by
  classical
  let P := {p : (Piece G r B → ℝ) × (V → ℝ) | PieceFeasible p.1 p.2}
  let cap : (Piece G r B → ℝ) × (V → ℝ) := (fun _ => 1 + budget (V := V) B,
    fun _ => budget (V := V) B)
  have incl : P ⊆ Set.Icc 0 cap := by
    rintro ⟨y,θ⟩ hp
    exact ⟨⟨hp.nonneg,hp.theta_nonneg⟩,⟨fun f => (single_le_sum (s := univ)
      (fun i _ => hp.nonneg i) (mem_univ f)).trans hp.mass_le, fun v => (single_le_sum
      (fun i _ => hp.theta_nonneg i) (mem_univ v)).trans hp.excess_le⟩⟩
  have heq : P =
      (⋂ i : {i : V // i ≠ r}, {p | coverMass p.1 i.val = 1}) ∩
      {p | totalMass p.1 ≤ 1 + budget (V := V) B} ∩
      (⋂ v : V, {p | activeMass p.1 v ≤ 1 + p.2 v}) ∩
      {p | ∑ v, p.2 v ≤ budget (V := V) B} ∩
      (⋂ f : Piece G r B, {p | 0 ≤ p.1 f}) ∩ (⋂ v : V, {p | 0 ≤ p.2 v}) := by
    ext p
    simp only [P,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,Subtype.forall]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨h.coverage,h.mass_le⟩,h.active_le⟩,h.excess_le⟩,h.nonneg⟩,h.theta_nonneg⟩
    · rintro ⟨⟨⟨⟨⟨hc,hm⟩,ha⟩,he⟩,hn⟩,ht⟩
      exact ⟨hc,hm,ha,he,hn,ht⟩
  have hcov (v : V) : Continuous (fun p : (Piece G r B → ℝ) × (V → ℝ) => coverMass p.1 v) := by
    unfold coverMass
    apply continuous_finsetSum
    intro f _
    split <;> fun_prop
  have hact (v : V) : Continuous (fun p : (Piece G r B → ℝ) × (V → ℝ) => activeMass p.1 v) := by
    unfold activeMass
    apply continuous_finsetSum
    intro f _
    split <;> fun_prop
  have hclosed : IsClosed P := by
    rw [heq]
    repeat' apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_eq (hcov i) continuous_const
    · exact isClosed_le (by unfold totalMass; fun_prop) continuous_const
    · exact isClosed_iInter fun v => isClosed_le (hact v) (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun f => isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop)
  exact isCompact_Icc.of_isClosed_subset hclosed incl

/-- Both piece masses and activation slacks attain the LP optimum. -/
theorem exists_pieceOptimum {y₀ : Piece G r B → ℝ} {θ₀ : V → ℝ} (h₀ : PieceFeasible y₀ θ₀) :
    ∃ (y : Piece G r B → ℝ) (θ : V → ℝ), PieceFeasible y θ ∧ pieceValue y = pieceOptimum G r B := by
  let P := {p : (Piece G r B → ℝ) × (V → ℝ) | PieceFeasible p.1 p.2}
  obtain ⟨⟨y,θ⟩,hf,hmax⟩ := isCompact_pieceFeasible.exists_isMaxOn
    (show P.Nonempty from ⟨(y₀,θ₀),h₀⟩) (f := fun p => pieceValue p.1)
    (by unfold pieceValue; fun_prop)
  refine ⟨y,θ,hf,le_antisymm (pieceValue_le_optimum hf) ?_⟩
  unfold pieceOptimum
  refine csSup_le ⟨pieceValue y,y,θ,hf,rfl⟩ ?_
  rintro _ ⟨y',θ',hf',rfl⟩
  exact hmax (show (y',θ') ∈ P from hf')

/-- Compress nonnegative weights while preserving their sum and each of the
finitely many linear statistics. Carathéodory is applied to normalized mass. -/
theorem sparse_statistics_on_support {I J : Type*} [Fintype I] [Fintype J] (m : I → J → ℝ)
    (y : I → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∃ y' : I → ℝ, (∀ i, 0 ≤ y' i) ∧ (∑ i, y' i) = ∑ i, y i ∧
      (∀ j, ∑ i, y' i * m i j = ∑ i, y i * m i j) ∧
      (univ.filter (fun i => 0 < y' i)).card ≤ Fintype.card J + 1 ∧
      (∀ i, 0 < y' i → 0 < y i) := by
  classical
  let M := ∑ i, y i
  have hM : 0 ≤ M := sum_nonneg fun i _ => hy i
  rcases eq_or_lt_of_le hM with hz | hM
  · have hzero (i : I) : y i = 0 := le_antisymm
      ((single_le_sum (fun j _ => hy j) (mem_univ i)).trans hz.ge) (hy i)
    refine ⟨y,hy,rfl,fun _ => rfl,?_,fun _ h => h⟩
    simp [hzero]
  let S := univ.filter (fun i => y i ≠ 0)
  have mass : (∑ i ∈ S, y i) = M := sum_filter_ne_zero ..
  have hin := S.centerMass_mem_convexHull (fun i _ => hy i) (mass ▸ hM)
    (z := m) (s := m '' {i | 0 < y i}) (fun i hi =>
      ⟨i,lt_of_le_of_ne (hy i) (Ne.symm (mem_filter.mp hi).2),rfl⟩)
  rw [show S.centerMass y m = univ.centerMass y m from centerMass_filter_ne_zero ..] at hin
  obtain ⟨K,inst,z,w,hz,ha,hw,hs,hzsum⟩ := eq_pos_convex_span_of_mem_convexHull hin
  choose lift hpos hlift using fun k => hz (Set.mem_range_self k)
  let y' := fun i => ∑ k : K, if lift k = i then M * w k else 0
  have evaluate (a : I → ℝ) : (∑ i, y' i * a i) = ∑ k, M * w k * a (lift k) := by
    simp only [y',sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  have yn i : 0 ≤ y' i := sum_nonneg fun k _ => by
    split
    · exact mul_nonneg hM.le (hw k).le
    · exact le_rfl
  refine ⟨y',yn,?_,?_,?_,?_⟩
  · have := evaluate (fun _ => 1)
    simpa [← mul_sum,hs,M] using this
  · intro j
    rw [evaluate]
    have hcoord := congrFun hzsum j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.centerMass] at hcoord
    calc
      _ = M * ∑ k, w k * z k j := by simp [mul_sum, ← hlift, mul_assoc]
      _ = _ := by
        rw [hcoord]
        change M * (M⁻¹ * (∑ i, y i * m i j)) = _
        field_simp
  · have hsub : univ.filter (fun i => 0 < y' i) ⊆ univ.image lift := by
      intro i hi
      by_contra h
      have hne (k : K) : lift k ≠ i := fun he => h (mem_image.mpr ⟨k,mem_univ k,he⟩)
      have := (mem_filter.mp hi).2
      simp [y',hne] at this
    have hd := ha.card_le_finrank_succ
    have hh := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    have hf : Module.finrank ℝ (J → ℝ) = Fintype.card J := Module.finrank_fintype_fun_eq_card ℝ
    have hle : (univ.image lift).card ≤ Fintype.card K := card_image_le.trans (by simp)
    exact (card_le_card hsub).trans (hle.trans (by omega))
  · intro i hi
    by_contra no
    have hne (k : K) : lift k ≠ i := fun e => no (e ▸ hpos k)
    simp [y',hne] at hi

/-- Carathéodory reduction preserving mass and each linear statistic. -/
theorem sparse_statistics {I J : Type*} [Fintype I] [Fintype J] (m : I → J → ℝ)
    (y : I → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∃ y' : I → ℝ, (∀ i, 0 ≤ y' i) ∧ (∑ i, y' i) = ∑ i, y i ∧
      (∀ j, ∑ i, y' i * m i j = ∑ i, y i * m i j) ∧
      (univ.filter (fun i => 0 < y' i)).card ≤ Fintype.card J + 1 := by
  obtain ⟨y',hn,hm,hr,hc,_⟩ := sparse_statistics_on_support m y hy
  exact ⟨y',hn,hm,hr,hc⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every feasible cover admits the same totals, coverage and activations on
at most `2n+1` pieces. The statement applies in particular to an attained optimum. -/
theorem sparse_piece_cover_on_support {y : Piece G r B → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ) :
    ∃ y' : Piece G r B → ℝ, PieceFeasible y' θ ∧ totalMass y' = totalMass y ∧
      (∀ v, coverMass y' v = coverMass y v) ∧ (∀ v, activeMass y' v = activeMass y v) ∧
      pieceValue y' = pieceValue y ∧
      (univ.filter (fun f => 0 < y' f)).card ≤ 2 * Fintype.card V + 2 ∧
      (∀ f, 0 < y' f → 0 < y f) := by
  classical
  let m (f : Piece G r B) : V ⊕ V → ℝ := Sum.elim
    (fun v => if v ∈ f.covered then 1 else 0) (fun v => if (f.children v).Nonempty then 1 else 0)
  obtain ⟨y',hn,hs,hv,hcard,hpos⟩ := sparse_statistics_on_support m y hf.nonneg
  have hcov v : coverMass y' v = coverMass y v := by
    have row (t : Piece G r B → ℝ) : ∑ f, t f * m f (.inl v) = coverMass t v := by
      apply sum_congr rfl
      intro f _
      by_cases h : v ∈ f.covered <;> simp [m,h]
    simpa only [row] using hv (.inl v)
  have hact v : activeMass y' v = activeMass y v := by
    simpa [activeMass,m,mul_ite] using hv (.inr v)
  have hf' : PieceFeasible y' θ :=
    ⟨fun i hi => (hcov i).trans (hf.coverage i hi), hs.le.trans hf.mass_le,
     fun v => (hact v).le.trans (hf.active_le v), hf.excess_le,hn,hf.theta_nonneg⟩
  refine ⟨y',hf',hs,hcov,hact,?_,?_,hpos⟩
  · simp only [pieceValue_identity hf',pieceValue_identity hf,hact]
  · simp only [Fintype.card_sum] at hcard
    omega

/-- A feasible cover with the same objective on at most `2n+2` pieces. -/
theorem sparse_piece_cover {y : Piece G r B → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ) :
    ∃ y' : Piece G r B → ℝ, PieceFeasible y' θ ∧ totalMass y' = totalMass y ∧
      (∀ v, coverMass y' v = coverMass y v) ∧ (∀ v, activeMass y' v = activeMass y v) ∧
      pieceValue y' = pieceValue y ∧
      (univ.filter (fun f => 0 < y' f)).card ≤ 2 * Fintype.card V + 2 := by
  obtain ⟨y',h,hm,hc,ha,hv,hn,_⟩ := sparse_piece_cover_on_support hf
  exact ⟨y',h,hm,hc,ha,hv,hn⟩

end
end MWISTMLST.MLST

