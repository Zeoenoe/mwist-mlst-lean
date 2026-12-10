module

public import MWISTMLST.MLST.CrossBounds
public import MWISTMLST.MLST.WitnessOverlap
import Mathlib.Tactic

/-! # Weighted witness bounds for the three- and four-child cases (Appendix A.4) -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

omit [Fintype V] in
/-- Sum different per-unit success bounds for pieces missing just child
`i` and for pieces admitting a two-child witness. -/
theorem sum_cross_classes {y : P → ℝ} {F : Finset P} {v : V} {f : P} {J : Finset V}
    (hy : ∀ g ∈ F, 0 < y g) (hf : f ∈ F) (L : V → ℝ) (T : ℝ)
    (one : ∀ g ∈ activePieces F v, ∀ i ∈ J, J \ g.covered = {i} →
      y g * L i ≤ witnessValue y F v g f J / y f)
    (two : ∀ g ∈ activePieces F v, 2 ≤ (J \ g.covered).card →
      y g * T ≤ witnessValue y F v g f J / y f) :
    (∑ i ∈ J, oneMissAt y F v J i * L i) + gateMass y (manyMissGate F v J) * T ≤
      crossScore y F v f J := by
  classical
  simp only [oneMissAt,gateMass,manyMissGate,sum_mul,sum_filter,crossScore,Finset.sum_div]
  rw [sum_comm (s := J),← sum_add_distrib]
  apply sum_le_sum
  intro g hg
  by_cases h : (J \ g.covered).card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    have hm : i ∈ J := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).1
    simpa [hi,hm] using one g hg i hm hi
  · have hall (i : V) : ¬ J \ g.covered = {i} := fun hh => h (by simp [hh])
    by_cases htwo : 2 ≤ (J \ g.covered).card
    · simpa [hall,htwo] using two g hg htwo
    · simpa [hall,htwo] using div_nonneg (witnessValue_nonneg hy v g f J) (hy f hf).le

theorem three_cross (y : P → ℝ) {θ : V → ℝ} (hf : PieceFeasible y θ) {v : V} {f : P}
    (hfa : f ∈ activePieces (positivePieces y) v) {J : Finset V} (hJ : J ⊆ f.children v)
    (hb : ∀ i ∈ J, ∀ k ∈ J, i ≠ k → overlapAt y (positivePieces y) i k ≤ 1 / 2)
    (ha : commonAt y (positivePieces y) v J ≤ 1 / 2) :
    let F := positivePieces y
    let d := activeMass y v
    let a := commonAt y F v J
    let t := oneMissAt y F v J
    let m := d-a-∑ i ∈ J, t i
    (∑ i ∈ J, t i / (2+m+t i)) +
      m * (2/(2-a+d)-2/(3*(5/2+d-2*a))) ≤ crossScore y F v f J := by
  classical
  let F := positivePieces y
  let d := activeMass y v
  let a := commonAt y F v J
  let t := oneMissAt y F v J
  let m := d-a-∑ i ∈ J, t i
  have hpart := miss_mass_partition y F v J
  rw [active_gate_mass hf] at hpart
  have hm : gateMass y (manyMissGate F v J) = m := by dsimp [m,d,a,t]; linarith
  let L := fun i => 1/(2+m+t i)
  let T := 2/(2-a+d)-2/(3*(5/2+d-2*a))
  have lift := sum_cross_classes (v := v) (J := J) (fun g (hg : g ∈ F) => (mem_filter.mp hg).2)
    (mem_filter.mp hfa).1 L T
  have h := lift (by
    intro g hg i hi he
    have hni := (mem_sdiff.mp (he ▸ mem_singleton_self i)).2
    have q := miss_gate_le hf F v hi
    rw [hm] at q
    simpa only [L,mul_one_div] using restricted_single_bound hf hfa hg hJ hi hni
      (show 2+gateMass y (missGate F v i) ≤ 2+m+t i by dsimp [t]; linarith)) (by
    intro g hg htwo
    have upper (i : V) (hi : i ∈ J) : 2 + gateMass y (missGate F v i) ≤ 2-a+d := by
      have h := missGate_mass_le_common hf v hi
      dsimp [F,a,d] at *
      linarith
    have h := restricted_double_bound hf hfa hg hJ htwo upper hb (by norm_num)
    have hmax : max (2-a+d) (2*(2-a+d)-d-1-1/2) = 5/2+d-2*a := by
      rw [max_eq_right (by dsimp [a]; linarith only [ha])]
      ring
    change _ * (2/(2-a+d)-1/((2-1/2)*max (2-a+d) (2*(2-a+d)-d-1-1/2))) ≤ _ at h
    rw [hmax] at h
    have frac (x : ℝ) : 1/((2-1/2)*x) = 2/(3*x) := by
      rw [← div_div, ← div_div]
      norm_num
    simpa only [T,frac] using h)
  rw [hm] at h
  simpa only [L,mul_one_div] using h

theorem four_cross (y : P → ℝ) {θ : V → ℝ} (hf : PieceFeasible y θ) {v : V} {f : P}
    (hfa : f ∈ activePieces (positivePieces y) v) {J : Finset V} (hJ : J ⊆ f.children v)
    {b : ℝ} (hb : ∀ i ∈ J, ∀ k ∈ J, i ≠ k → overlapAt y (positivePieces y) i k ≤ b)
    (hb1 : b ≤ 1) :
    let F := positivePieces y
    let d := activeMass y v
    let a := commonAt y F v J
    let s := ∑ i ∈ J, oneMissAt y F v J i
    (d-a)/(2+d)+(d-a-s)*(1/(2+d)-1/((2-b)*(3+d-b))) ≤ crossScore y F v f J := by
  classical
  let F := positivePieces y
  let d := activeMass y v
  let a := commonAt y F v J
  let s := ∑ i ∈ J, oneMissAt y F v J i
  let m := d-a-s
  have hpart := miss_mass_partition y F v J
  rw [active_gate_mass hf] at hpart
  have hm : gateMass y (manyMissGate F v J) = m := by dsimp [m,d,a,s]; linarith
  let T := 2/(2+d)-1/((2-b)*(3+d-b))
  have upper (i : V) (hi : i ∈ J) : 2 + gateMass y (missGate F v i) ≤ 2+d := by
    have h := missGate_mass_le_common hf v hi
    have ha := commonAt_nonneg hf F v J
    dsimp [d,F] at *
    linarith
  have h := sum_cross_classes (v := v) (J := J) (fun g (hg : g ∈ F) => (mem_filter.mp hg).2)
    (mem_filter.mp hfa).1 (fun _ => 1/(2+d)) T (by
    intro g hg i hi he
    have hn := (mem_sdiff.mp (he ▸ mem_singleton_self i)).2
    simpa only [mul_one_div] using restricted_single_bound hf hfa hg hJ hi hn (upper i hi)) (by
    intro g hg htwo
    have h := restricted_double_bound hf hfa hg hJ htwo upper hb hb1
    have hmax : max (2+d) (2*(2+d)-d-1-b) = 3+d-b := by
      rw [max_eq_right (by linarith only [hb1])]; ring
    change _ * (2/(2+d)-1/((2-b)*max (2+d) (2*(2+d)-d-1-b))) ≤ _ at h
    simpa [T,hmax] using h)
  rw [hm, ← sum_mul] at h
  change s*(1/(2+d)) + m*T ≤ _ at h
  dsimp only
  change (d-a)/(2+d)+(d-a-s)*(1/(2+d)-1/((2-b)*(3+d-b))) ≤ _
  calc
    _ = s*(1/(2+d))+m*T := by dsimp [m,T]; ring
    _ ≤ _ := h

end
end MWISTMLST.MLST
