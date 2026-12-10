module

public import MWISTMLST.MLST.CrossGates
import Mathlib.Tactic

/-! # Summing the cross-piece witness bounds (Section 7) -/

@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B
local notation:max "𝓕[" y "]" => positivePieces y
variable {y : Piece G r B → ℝ} {θ : V → ℝ}

theorem missGate_mass_le_common (hf : PieceFeasible y θ) (v : V) {J : Finset V} {i : V}
    (hi : i ∈ J) : gateMass y (missGate 𝓕[y] v i) ≤ activeMass y v - commonAt y 𝓕[y] v J := by
  rw [← active_minus_common hf]
  exact gateMass_mono (fun g h => mem_filter.mpr ⟨(mem_filter.mp h).1,
    fun hs => (mem_filter.mp h).2 (hs hi)⟩) (fun g _ => hf.nonneg g)

theorem restricted_single_bound (hf : PieceFeasible y θ) {v : V} {f g : P}
    (hfa : f ∈ activePieces 𝓕[y] v) (hga : g ∈ activePieces 𝓕[y] v)
    {J : Finset V} (hJ : J ⊆ f.children v) {i : V} (hi : i ∈ J) (hn : i ∉ g.covered)
    {q : ℝ} (hq : 2 + gateMass y (missGate 𝓕[y] v i) ≤ q) :
    y g / q ≤ witnessValue y 𝓕[y] v g f J / y f := by
  classical
  obtain ⟨j,hj⟩ := (mem_filter.mp hga).2
  have hic := (mem_filter.mp (hJ hi)).1
  have hfC : f ∈ covering 𝓕[y] i := mem_filter.mpr ⟨(mem_filter.mp hfa).1,hic⟩
  have hjr : j ≠ r := fun e => g.no_root (e ▸ (mem_filter.mp hj).1)
  have hir : i ≠ r := fun e => f.no_root (e ▸ hic)
  have hne : g ≠ f := fun e => hn (e ▸ hic)
  have hp := (mem_filter.mp (mem_filter.mp hfa).1).2
  have hgp := (mem_filter.mp (mem_filter.mp hga).1).2
  have hchoice : (j, {i}) ∈ restrictedChoices v g f J := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨hj,mem_filter.mpr ⟨mem_powerset.mpr ?_,by simp⟩⟩,?_⟩
    · exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hJ hi,hn⟩)
    · exact singleton_subset_iff.mpr hi
  have hc := le_choiceValue hchoice (fun c => plProb y 𝓕[y] (witnessUnion 𝓕[y] v g f c))
  change _ ≤ choiceValue _ _ at hc
  have hprob : witnessUnion 𝓕[y] v g f (j,{i}) = witnessEvent 𝓕[y] v j i g f := by
    funext π; simp [witnessUnion]
  rw [hprob,single_witness_probability hf hga hfC hn] at hc
  let A := witnessGate 𝓕[y] v j i
  have ha : 0 < gateMass y A := sum_pos' (fun t _ => hf.nonneg t)
    ⟨g,mem_union_left _ (mem_union_left _ hga),hgp⟩
  have hAQ := (witnessGate_mass_le hf hjr hir).trans hq
  rw [witnessValue,ite_eq_right hne]
  apply (le_div_iff₀ hp).mpr
  calc
    _ = y g * y f / q := by ring
    _ ≤ y g * y f / gateMass y A :=
      div_le_div_of_nonneg_left (mul_nonneg hgp.le hp.le) ha hAQ
    _ ≤ _ := hc

/-- Equation (34): every active piece missing a child supplies a single witness. -/
theorem crossScore_single (hf : PieceFeasible y θ) {v : V} {f : P}
    (hfa : f ∈ activePieces 𝓕[y] v) {J : Finset V} (hJ : J ⊆ f.children v) :
    (activeMass y v - commonAt y 𝓕[y] v J) / (2 + activeMass y v - commonAt y 𝓕[y] v J) ≤
      crossScore y 𝓕[y] v f J := by
  classical
  let A := activePieces 𝓕[y] v
  let q := 2 + activeMass y v - commonAt y 𝓕[y] v J
  have hfpos := (mem_filter.mp (mem_filter.mp hfa).1).2
  change (activeMass y v - commonAt y 𝓕[y] v J) / q ≤ _
  rw [← active_minus_common hf v J]
  unfold crossScore gateMass
  rw [Finset.sum_div,Finset.sum_div,sum_filter]
  apply sum_le_sum
  intro g hg
  by_cases hs : J ⊆ g.covered
  · rw [ite_eq_right (not_not_intro hs)]
    exact div_nonneg (witnessValue_nonneg (fun x (hx : x ∈ 𝓕[y]) => (mem_filter.mp hx).2) _ _ _ _)
      hfpos.le
  · rw [ite_eq_left hs]
    obtain ⟨i,hi,hn⟩ := not_subset.mp hs
    apply restricted_single_bound hf hfa hg hJ hi hn
    have h := missGate_mass_le_common hf v hi
    dsimp [q]
    linarith

theorem restricted_double_bound (hf : PieceFeasible y θ) {v : V} {f g : P}
    (hfa : f ∈ activePieces 𝓕[y] v) (hga : g ∈ activePieces 𝓕[y] v)
    {J : Finset V} (hJ : J ⊆ f.children v) (hm : 2 ≤ (J \ g.covered).card)
    {q b : ℝ} (hq : ∀ i ∈ J, 2 + gateMass y (missGate 𝓕[y] v i) ≤ q)
    (hb : ∀ i ∈ J, ∀ k ∈ J, i ≠ k → overlapAt y 𝓕[y] i k ≤ b) (hb1 : b ≤ 1) :
    y g * (2 / q - 1 / ((2-b) * max q (2*q-activeMass y v-1-b))) ≤
      witnessValue y 𝓕[y] v g f J / y f := by
  classical
  obtain ⟨i,hi,k,hk,he⟩ := Finset.one_lt_card.mp hm
  obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
  obtain ⟨hk,hnk⟩ := mem_sdiff.mp hk
  obtain ⟨j,hj⟩ := (mem_filter.mp hga).2
  have hi' := (mem_filter.mp (hJ hi)).1
  have hk' := (mem_filter.mp (hJ hk)).1
  have hjr : j ≠ r := fun e => g.no_root (e ▸ (mem_filter.mp hj).1)
  have hne : g ≠ f := fun e => hni (e ▸ hi')
  have hchoice : (j,{i,k}) ∈ restrictedChoices v g f J := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨hj,mem_filter.mpr ⟨mem_powerset.mpr ?_,by simp [he]⟩⟩,?_⟩
    · simp [Finset.insert_subset_iff, hJ hi,hJ hk,hni,hnk]
    · simp [Finset.insert_subset_iff,hi,hk]
  have h := double_witness_uniform hf hga
    (mem_filter.mpr ⟨(mem_filter.mp hfa).1,hi'⟩)
    (mem_filter.mpr ⟨(mem_filter.mp hfa).1,hk'⟩) hjr hni hnk
    ((witnessGate_mass_le hf hjr (fun e => f.no_root (e ▸ hi'))).trans (hq i hi))
    ((witnessGate_mass_le hf hjr (fun e => f.no_root (e ▸ hk'))).trans (hq k hk))
    (hb i hi k hk he) hb1
  have hgpos := (mem_filter.mp (mem_filter.mp hga).1).2
  have hfpos := (mem_filter.mp (mem_filter.mp hfa).1).2
  rw [witnessValue,ite_eq_right hne]
  apply (le_div_iff₀ hfpos).mpr
  have h' := (le_div_iff₀ (mul_pos hgpos hfpos)).mp h
  exact (by linarith only [h'] : _ ≤ plProb y 𝓕[y] (witnessUnion 𝓕[y] v g f (j,{i,k}))).trans
    (le_choiceValue hchoice (fun c => plProb y 𝓕[y] (witnessUnion 𝓕[y] v g f c)))

end
end MWISTMLST.MLST
