module

public import MWISTMLST.Upgrade.ThreeGates
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I]

structure Race (y : I → ℝ) (S D : Finset I) (f : I) (J : I → Finset I) where
  pos : ∀ i ∈ S, 0 < y i
  ds : D ⊆ S
  fd : f ∈ D
  js : ∀ i ∈ D, J i ⊆ S
  self : ∀ i ∈ D, i ∈ J i
  unit : ∀ i ∈ D, mass y (J i) = 1
  light : mass y D ≤ 1

def prize (D : Finset I) (J : I → Finset I) (f : I) (H : Finset (Finset I)) (g : I) (l : List I) : ℝ :=
  if firstIn D l = some g ∧ g ≠ f ∧ firstIn (J g) l = some g ∧
    ∃ A ∈ H, firstIn A l = some f then 1 else 0

variable {y : I → ℝ} {S D : Finset I} {f : I} {J : I → Finset I}
  {H : Finset (Finset I)} {A B : Finset I} {g : I}

def Target (y : I → ℝ) (S : Finset I) (f : I) (H : Finset (Finset I)) (A : Finset I) :=
  A ∈ H ∧ A ⊆ S ∧ f ∈ A ∧ mass y A = 1

theorem Race.mono (r : Race y S D f J) {A B : Finset I} (sub : A ⊆ B) (bs : B ⊆ S) :
    mass y A ≤ mass y B := sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (r.pos i (bs hi)).le)

theorem Race.gate_mass (r : Race y S D f J) (gd : g ∈ D) :
    mass y (D ∪ J g) ≤ mass y D + 1 := by
  have eq : mass y (D ∪ J g) + mass y (D ∩ J g) = mass y D + mass y (J g) := sum_union_inter
  have p : 0 ≤ mass y (D ∩ J g) := sum_nonneg fun i hi => (r.pos i (r.ds (mem_inter.mp hi).1)).le
  linarith only [eq,p,r.unit g gd]

theorem Race.gate_cost (r : Race y S D f J) (gd : g ∈ D) (ta : Target y S f H A) :
    mass y (D ∪ J g ∪ A) ≤ 2 + mass y (D \ A) := by
  have eq : mass y (D ∪ J g ∪ A) + mass y ((D ∪ J g) ∩ A) =
      mass y (D ∪ J g) + mass y A := sum_union_inter
  have h := r.mono (show D ∩ A ⊆ (D ∪ J g) ∩ A by
    intro i hi; exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩)
    (Subset.trans inter_subset_right ta.2.1)
  have split : mass y (D \ A) + mass y (D ∩ A) = mass y D := by
    have sub : D ∩ A ⊆ D := inter_subset_left
    simpa [mass,show D \ (D ∩ A) = D \ A by ext; simp] using sum_sdiff sub (f := y)
  linarith only [eq,h,split,r.gate_mass gd,ta.2.2.2]

theorem Race.prize_ge (r : Race y S D f J) (gd : g ∈ D) (ta : Target y S f H A)
    (ga : g ∉ A) (l : List I) :
    pairEvent (D ∪ J g) A g f l ≤ prize D J f H g l := by
  rcases chain_gate (f := f) gd (r.self g gd) ga l with no|⟨yes,a,b,c⟩
  · unfold pairEvent prize; rw [no]; split <;> norm_num
  · have ne : g ≠ f := by rintro rfl; exact ga ta.2.2.1
    unfold pairEvent prize
    rw [yes,if_pos ⟨a,ne,b,A,ta.1,c⟩]

def earn (y : I → ℝ) (S D : Finset I) (J : I → Finset I) (f : I)
    (H : Finset (Finset I)) (g : I) := mean y S (prize D J f H g)

theorem Race.zero (r : Race y S D f J) (g : I) : 0 ≤ earn y S D J f H g := by
  rw [← mean_const y S r.pos 0]
  apply mean_mono r.pos
  intro l; unfold prize; split <;> norm_num

theorem Race.single (r : Race y S D f J) (gd : g ∈ D) (ta : Target y S f H A)
    (ga : g ∉ A) {q : ℝ} (ub : 2+mass y (D \ A) ≤ q) :
    y g * (y f / q) ≤ earn y S D J f H g := by
  have sub := union_subset (union_subset r.ds (r.js _ gd)) ta.2.1
  have hit : g ∈ D ∪ J g ∪ A := mem_union_left _ (mem_union_left _ gd)
  have cost := (r.gate_cost gd ta).trans ub
  have p : 0 < mass y (D ∪ J g ∪ A) := sum_pos (fun i hi => r.pos i (sub hi)) ⟨g,hit⟩
  have le := div_le_div_of_nonneg_left (r.pos f (r.ds r.fd)).le p cost
  refine le_trans ?_ (mean_mono r.pos (r.prize_ge gd ta ga))
  unfold pairEvent
  rw [two_stage y S _ _ hit ga ta.2.2.1 subset_union_right sub r.pos,
    show ∑ i ∈ A, y i = 1 from ta.2.2.2,div_one]
  refine (mul_le_mul_of_nonneg_left le (r.pos _ (r.ds gd)).le).trans ?_
  unfold mass; exact le_of_eq (by ring)

theorem Race.double (r : Race y S D f J) (gd : g ∈ D) (ta : Target y S f H A)
    (tb : Target y S f H B) (ga : g ∉ A) (gb : g ∉ B)
    {q w : ℝ} (ua : 2+mass y (D \ A) ≤ q) (ub : 2+mass y (D \ B) ≤ q)
    (h : mass y (A ∩ B) ≤ w) (hw : w ≤ 1) :
    y g*y f*(2/q-1/((2-w)*max q (2*q-mass y D-1-w))) ≤ earn y S D J f H g := by
  refine (double_witness y S (D ∪ J g) A B g f r.pos (union_subset r.ds (r.js _ gd))
    ta.2.1 tb.2.1 (mem_union_left _ gd) ga gb ta.2.2.1 tb.2.2.1 ta.2.2.2 tb.2.2.2
    (r.gate_mass gd) ((r.gate_cost gd ta).trans ua) ((r.gate_cost gd tb).trans ub) h hw).trans ?_
  exact mean_mono r.pos fun l => max_le (r.prize_ge gd ta ga l) (r.prize_ge gd tb gb l)

end
end MWISTMLST.Upgrade.Leaf.PieceRace
