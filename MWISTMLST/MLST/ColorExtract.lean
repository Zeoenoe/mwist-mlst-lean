module

public import MWISTMLST.MLST.RuleStatistics
public import MWISTMLST.MLST.ResidualFlow
public import MWISTMLST.MLST.ColorTreeBridge

/-! # Projection of nonnegative color-coding flows onto rooted tree pieces -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset Mixture
noncomputable section

namespace Mixture
variable {A D : Type*} [Fintype A] [DecidableEq A]

/-- Combine all weights of derivations decoded to the same output piece. -/
def project (L : Mixture D) (read : D → Option A) (a : A) : ℝ :=
  moment L (fun d => if read d = some a then 1 else 0)

omit [Fintype A] in
theorem project_nonneg (L : Mixture D) (read : D → Option A) (h : ∀ p ∈ L, 0 ≤ p.1)
    (a : A) : 0 ≤ project L read a := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨q,d⟩ := p
    apply add_nonneg (mul_nonneg (h _ (by simp)) _) (ih (fun _ hp => h _ (.tail _ hp)))
    change 0 ≤ (if read d = some a then (1 : ℝ) else 0)
    split <;> norm_num

/-- Pushing a finite mixture through the decoder preserves every linear
statistic agreeing on each supported derivation and its decoded piece. -/
theorem project_moment (L : Mixture D) (read : D → Option A) (f : A → ℝ) (u : D → ℝ)
    (h : ∀ p ∈ L, ∃ a, read p.2 = some a ∧ f a = u p.2) :
    (∑ a, project L read a * f a) = moment L u := by
  classical
  induction L with
  | nil => simp [project]
  | cons p L ih =>
    obtain ⟨q,d⟩ := p
    obtain ⟨b,hb,hf⟩ := h (q,d) List.mem_cons_self
    change read d = some b at hb
    change f b = u d at hf
    simp only [project, moment_cons, add_mul, sum_add_distrib, hb, Option.some.injEq,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [← hf, ← ih (fun p hp => h p (.tail _ hp))]
    rfl
/-- Combining repeated decodings cannot increase the number of positive pieces. -/
theorem project_support_card (L : Mixture D) (read : D → Option A) :
    (univ.filter (fun a => 0 < project L read a)).card ≤ L.length := by
  classical
  let image := L.filterMap (fun p => read p.2)
  have sub : univ.filter (fun a => 0 < project L read a) ⊆ image.toFinset := by
    intro a ha
    by_contra absent
    have hz : ∀ p ∈ L, read p.2 ≠ some a := by
      intro p hp he
      exact absent (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨p,hp,he⟩))
    have zero : project L read a = 0 := by
      clear ha absent image
      induction L with
      | nil => rfl
      | cons p L ih =>
        change p.1 * (if read p.2 = some a then 1 else 0) + project L read a = 0
        simp [hz p List.mem_cons_self,ih (fun q hq => hz q (.tail _ hq))]
    exact (mem_filter.mp ha).2.ne' zero
  exact (card_le_card sub).trans ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _))

end Mixture

variable {V D C : Type*} [Fintype V] [Fintype D] [Fintype C]
variable [DecidableEq V] [DecidableEq D] [DecidableEq C]
variable {G : SimpleGraph V} {r : V} {B k : ℕ} {col : D → V → C}

open Classical in
def readPiece (B : ℕ) (d : RuleTree (ColorRule G r col k)) : Option (Piece G r B) :=
  if h : ∃ f : Piece G r B, (colorDecode d).Represents f then some h.choose else none

/-- Decode all positive source mass. This projection is defined on arbitrary
feasible flows, with no optimality or integrality condition. -/
theorem extract_piece_rows (hk : 0 < k) (hkB : k ≤ 2 * B + 1)
    {η : ColorState D V C k → ℝ} {ξ : ColorRule G r col k → ℝ}
    (flow : (colorGrammar G r col k hk).Flow η ξ)
    (source : ∀ s : ColorState D V C k, s.2.2.1.card ≤ 1 → η s = 0) :
    ∃ y : Piece G r B → ℝ, (∀ f, 0 ≤ y f) ∧ totalMass y = ∑ s, η s ∧
      (∀ v, coverMass y v = ∑ i, ξ i * ruleCover i v) ∧
      (∀ v, activeMass y v = ∑ i, ξ i * ruleActive i v) ∧
      (univ.filter (fun f => 0 < y f)).card ≤
        Fintype.card (ColorState D V C k) + Fintype.card (ColorRule G r col k) := by
  classical
  let g := colorGrammar G r col k hk
  obtain ⟨L,len,support,sourceMom,usageMom⟩ := BinaryGrammar.residual_moments flow
  let read := readPiece (G := G) (r := r) (col := col) (k := k) B
  have decode (p : ℝ × RuleTree (ColorRule G r col k)) (hp : p ∈ L) :
      ∃ f : Piece G r B, read p.2 = some f ∧ (colorDecode p.2).Represents f := by
    obtain ⟨_,hv,hs⟩ := support p hp
    let s := g.head p.2.top
    obtain ⟨valid,_,hcolors,hinj⟩ := decode_spec hk hv
    have hc : (colorDecode p.2).vertices.card = s.2.2.1.card := by
      rw [← hcolors, card_image_of_injOn hinj]
    have size := s.2.2.2
    have hn : ¬ s.2.2.1.card ≤ 1 := fun small => hs.ne' (source s small)
    have ex := ColorTree.exists_piece (B := B) valid (by omega) (by omega)
    exact ⟨ex.choose, by simp [read,readPiece,ex], ex.choose_spec⟩
  let y := project L read
  refine ⟨y, project_nonneg L read (fun p hp => (support p hp).1.le), ?_, ?_, ?_,
    (project_support_card L read).trans len⟩
  · have h := project_moment L read (fun _ => 1) (fun _ => 1) (fun p hp => by
      obtain ⟨f,hr,_⟩ := decode p hp
      exact ⟨f, hr, rfl⟩)
    have hs := sourceMom (fun _ => 1)
    simpa [totalMass,y] using h.trans hs
  · intro v
    have row := project_moment L read (fun f => if v ∈ f.covered then 1 else 0)
      (RuleTree.tally (fun i => ruleCover i v)) (fun p hp => by
        obtain ⟨f,hr,rep⟩ := decode p hp
        refine ⟨f,hr,?_⟩
        rw [ruleCover_correct hk (support p hp).2.1 v,rep.root_eq,rep.vertices_eq]
        by_cases he : v = f.root
        · subst v; simp [f.root_notMem]
        · simp [he])
    simpa only [coverMass,y,mul_ite,mul_one,mul_zero] using
      row.trans (usageMom (fun i => ruleCover i v))
  · intro v
    have row := project_moment L read (fun f => if (f.children v).Nonempty then 1 else 0)
      (RuleTree.tally (fun i => ruleActive i v)) (fun p hp => by
        obtain ⟨f,hr,rep⟩ := decode p hp
        refine ⟨f,hr,?_⟩
        rw [ruleActive_correct hk (support p hp).2.1 v]
        have he : (∃ i, (v,i) ∈ (colorDecode p.2).arcs) ↔ (f.children v).Nonempty := by
          simp only [rep.arcs_iff,Piece.children,Finset.Nonempty,mem_filter]
        by_cases h : (f.children v).Nonempty <;> simp [he,h])
    simpa only [activeMass,y,mul_ite,mul_one,mul_zero] using
      row.trans (usageMom (fun i => ruleActive i v))

end
end MWISTMLST.MLST
