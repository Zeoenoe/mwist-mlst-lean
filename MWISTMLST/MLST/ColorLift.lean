module

public import MWISTMLST.MLST.ColorTreeBridge
public import MWISTMLST.MLST.RuleStatistics
public import MWISTMLST.MLST.FlowLift
import Mathlib.Tactic

/-! # Embedding piece covers into the colorful state-flow LP (Appendix A.3) -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V C D : Type*} [Fintype V] [Fintype C] [Fintype D] [DecidableEq V] [DecidableEq C]
variable {G : SimpleGraph V} {r : V} {B k : ℕ} {col : D → V → C}

omit [Fintype C] [Fintype D] in
private theorem encode_piece (hk : 0 < k) (hK : min (Fintype.card V) (2 * B + 1) ≤ k)
    (perfect : ∀ S : Finset V, S.card ≤ k → ∃ d, Set.InjOn (col d) (S : Set V))
    (f : Piece G r B) :
    ∃ (s : ColorState D V C k) (t : RuleTree (ColorRule G r col k)),
      t.Valid (colorGrammar G r col k hk) s ∧ 2 ≤ s.2.2.1.card ∧ (colorDecode t).Represents f := by
  classical
  obtain ⟨t,hv,rep⟩ := f.exists_colorTree
  have hc : t.vertices.card = f.covered.card + 1 := by
    rw [rep.vertices_eq,card_insert_of_notMem f.root_notMem]
  have hs : t.vertices.card ≤ k := le_trans (le_min (card_le_univ _) (by
    have := f.size_le
    omega)) hK
  obtain ⟨d,hinj⟩ := perfect t.vertices hs
  obtain ⟨q,hq,valid⟩ := encode_colorTree hk d t hv hinj hs
  refine ⟨_,q,valid,?_,by simpa only [hq] using rep⟩
  change 2 ≤ (t.vertices.image (col d)).card
  rw [card_image_of_injOn hinj,hc]
  have := card_pos.mpr f.nonempty
  omega

/-- Every nonnegative piece solution yields a flow with zero source mass on
singletons, the same total mass, the same coverage and the same activations.
In particular all the projected LP constraints and its objective are preserved. -/
theorem lift_piece_cover [DecidableEq D] (hk : 0 < k) (hK : min (Fintype.card V) (2 * B + 1) ≤ k)
    (perfect : ∀ S : Finset V, S.card ≤ k → ∃ d, Set.InjOn (col d) (S : Set V))
    (y : Piece G r B → ℝ) (hy : ∀ f, 0 ≤ y f) :
    ∃ (η : ColorState D V C k → ℝ) (ξ : ColorRule G r col k → ℝ),
      (colorGrammar G r col k hk).Flow η ξ ∧
      (∀ s, s.2.2.1.card ≤ 1 → η s = 0) ∧ (∑ s, η s) = totalMass y ∧
      (∀ v, ∑ i, ξ i * ruleCover i v = coverMass y v) ∧
      (∀ v, ∑ i, ξ i * ruleActive i v = activeMass y v) := by
  classical
  choose source t ht hs hr using encode_piece hk hK perfect (G := G) (r := r) (B := B)
  obtain ⟨η,ξ,hflow,hsrc,hm,hstat⟩ := BinaryGrammar.lift_derivations y hy source t ht
  refine ⟨η,ξ,hflow,?_,hm,?_,?_⟩
  · intro s h
    rw [hsrc]
    apply sum_eq_zero
    intro f _
    apply ite_eq_right
    intro he
    have big := hs f
    rw [he] at big
    omega
  · intro v
    rw [hstat]
    apply sum_congr rfl
    intro f _
    rw [ruleCover_correct hk (ht f) v,(hr f).vertices_eq,(hr f).root_eq]
    by_cases hv : v ∈ f.covered
    · have hn : v ≠ f.root := fun he => f.root_notMem (he ▸ hv)
      simp [hv,hn]
    · by_cases hn : v = f.root <;> simp [hv,hn,Piece.root_notMem]
  · intro v
    rw [hstat]
    apply sum_congr rfl
    intro f _
    rw [ruleActive_correct hk (ht f) v]
    have hact : (∃ x, (v,x) ∈ (colorDecode (t f)).arcs) ↔ (f.children v).Nonempty := by
      simp only [Finset.Nonempty,Piece.children,mem_filter,(hr f).arcs_iff]
    by_cases ha : (f.children v).Nonempty <;> simp [hact,ha]

/-- Number of rule occurrences in a binary derivation. -/
def RuleTree.ruleCount {I : Type*} : RuleTree I → ℕ
  | .tip _ => 1
  | .fork _ l t => 1 + l.ruleCount + t.ruleCount

omit [Fintype V] [Fintype C] [Fintype D] [DecidableEq V] in
/-- Each extracted colorful derivation has one terminal occurrence per
palette color and one binary rule per edge of its decoded tree. -/
theorem color_derivation_size (hk : 0 < k) {s : ColorState D V C k}
    {t : RuleTree (ColorRule G r col k)} (h : t.Valid (colorGrammar G r col k hk) s) :
    t.ruleCount + 1 = 2 * s.2.2.1.card := by
  induction t generalizing s with
  | tip i =>
    obtain ⟨hh,ht⟩ := h
    cases i with
    | inl p =>
      obtain ⟨d,v⟩ := p
      subst s
      change 1 + 1 = 2 * ({col d v} : Finset C).card
      simp
    | inr j => cases ht
  | fork i l t il ir =>
    obtain ⟨hh,a,b,ht,hl,hr⟩ := h
    cases i with
    | inl p => cases ht
    | inr j =>
      cases ht
      subst s
      have hL := il hl
      have hR := ir hr
      change l.ruleCount + 1 = 2 * j.L.card at hL
      change t.ruleCount + 1 = 2 * j.R.card at hR
      change 1 + l.ruleCount + t.ruleCount + 1 = 2 * (j.L ∪ j.R).card
      rw [card_union_of_disjoint j.disjoint]
      omega

end
end MWISTMLST.MLST

