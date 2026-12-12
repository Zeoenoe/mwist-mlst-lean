module

public import MWISTMLST.Upgrade.FourWithin
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset MLST
noncomputable section
variable {I K : Type*} [DecidableEq I] [DecidableEq K]

def missed (D : Finset I) (P : Finset K) (C : K → Finset I) :=
  D.filter fun g => ∃ i ∈ P, g ∉ C i

def multiMiss (D : Finset I) (P : Finset K) (C : K → Finset I) :=
  D.filter fun g => ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ g ∉ C i ∧ g ∉ C j

theorem multi_sub (D : Finset I) (P : Finset K) (C : K → Finset I) :
    multiMiss D P C ⊆ missed D P C := by
  intro g h
  obtain ⟨gd,i,hi,_,_,_,no,_⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨gd,i,hi,no⟩

theorem double_improvement {b d : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) (hd : 0 < d) (h : d ≤ 1) :
    (1+gamma4 b)/(2+d) ≤ 2/(2+d)-1/((2-b)*max (2+d) (2*(2+d)-d-1-b)) := by
  rw [max_eq_right (by linarith),show 2*(2+d)-d-1-b = 3+d-b by ring]
  unfold gamma4
  have p : 0 < 2-b := by linarith
  have q : 0 < 3+d-b := by linarith
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1-d+b by linarith)]

variable {y : I → ℝ} {S D : Finset I} {f : I} {J : I → Finset I}

theorem Race.many_cross (r : Race y S D f J) (P : Finset K) (C : K → Finset I)
    (target : ∀ i ∈ P, Target y S f (P.image C) (C i))
    {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1)
    (bound : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → mass y (C i ∩ C j) ≤ b) :
    y f*((mass y (missed D P C)+mass y (multiMiss D P C)*gamma4 b)/(2+mass y D)) ≤
      ∑ g ∈ D, earn y S D J f (P.image C) g := by
  let d := mass y D
  let M := missed D P C
  let R := multiMiss D P C
  let W := earn y S D J f (P.image C)
  have hd : 0 < d := sum_pos (fun i hi => r.pos i (r.ds hi)) ⟨f,r.fd⟩
  have cost (i) : 2+mass y (D \ C i) ≤ 2+d :=
    add_le_add le_rfl (r.mono sdiff_subset r.ds)
  have single (g) (hg : g ∈ M \ R) : y g*(y f/(2+d)) ≤ W g := by
    obtain ⟨gd,i,hi,ga⟩ := mem_filter.mp (mem_sdiff.mp hg).1
    exact r.single gd (target _ hi) ga (cost i)
  have two (g) (hg : g ∈ R) : y g*y f*((1+gamma4 b)/(2+d)) ≤ W g := by
    obtain ⟨gd,i,hi,j,hj,ne,ga,gb⟩ := mem_filter.mp hg
    have p := double_improvement hb hu hd r.light
    exact (mul_le_mul_of_nonneg_left p
      (mul_nonneg (r.pos _ (r.ds gd)).le (r.pos _ (r.ds r.fd)).le)).trans
      (r.double gd (target _ hi) (target _ hj) ga gb (cost i) (cost j) (bound _ hi _ hj ne) hu)
  have u := sum_le_sum (s := M \ R) single
  have v := sum_le_sum (s := R) two
  have sub : R ⊆ M := multi_sub ..
  have split : (∑ g ∈ M \ R, y g) = mass y M - mass y R := eq_sub_of_add_eq (sum_sdiff sub)
  rw [← sum_mul,split] at u
  rw [← sum_mul,← sum_mul] at v
  have sum := add_le_add u v
  rw [sum_sdiff sub] at sum
  have inc := sum_le_sum_of_subset_of_nonneg (show M ⊆ D from filter_subset _ _)
    (fun g _ _ => r.zero (H := P.image C) g)
  refine le_trans (le_of_eq ?_) (sum.trans inc)
  unfold d R M mass; ring

def inner (C : K → Finset I) (f : I) (P : Finset K) (l : List I) :=
  max (((winners C f P l).card:ℝ)-1) 0

/-- Four-child comparison from the two within-piece bounds. Cross-piece
mass is proved above; it is not an input. -/
theorem Race.pay_four (r : Race y S D f J) (P : Finset K) (C : K → Finset I)
    (target : ∀ i ∈ P, Target y S f (P.image C) (C i))
    {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1)
    (bound : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → mass y (C i ∩ C j) ≤ b)
    (ab : mass y D - mass y (missed D P C) ≤ b)
    (h : y f*localH4 (mass y D - mass y (missed D P C))
       (mass y (missed D P C)-mass y (multiMiss D P C)) ≤ mean y S (inner C f P))
    (p : y f*localP4 (mass y D - mass y (missed D P C)) b ≤ mean y S (inner C f P)) :
    y f*(22/9+1/900) ≤ mean y S (inner C f P) +
      (∑ g ∈ D, earn y S D J f (P.image C) g) + y f/(9*mass y D) := by
  let d := mass y D
  let a := d-mass y (missed D P C)
  let s := mass y (missed D P C)-mass y (multiMiss D P C)
  have hd : 0 < d := sum_pos (fun i hi => r.pos i (r.ds hi)) ⟨f,r.fd⟩
  have hf := r.pos _ (r.ds r.fd)
  have ha : 0 ≤ a := sub_nonneg.mpr (r.mono (filter_subset _ _) r.ds)
  have hs : 0 ≤ s := sub_nonneg.mpr (r.mono (multi_sub ..) (Subset.trans (filter_subset _ _) r.ds))
  have wd : a+s ≤ d := by
    have q : 0 ≤ mass y (multiMiss D P C) :=
      sum_nonneg fun i hi => (r.pos i (r.ds (mem_filter.mp hi).1)).le
    unfold a s; linarith only [q]
  have lower := r.many_cross P C target hb hu bound
  have lo : 23/12+4*a/9+7*(a+s)/24 ≤ mean y S (inner C f P)/y f :=
    (four_h ha hs (wd.trans r.light)).trans ((le_div_iff₀ hf).mpr (by rw [mul_comm]; exact h))
  have up : 23/12+a/2+extra4 b ≤ mean y S (inner C f P)/y f :=
    (four_p ha ab hu).trans ((le_div_iff₀ hf).mpr (by rw [mul_comm]; exact p))
  have g : (d-a+(d-(a+s))*gamma4 b)/(2+d) ≤
      (∑ g ∈ D, earn y S D J f (P.image C) g)/y f := by
    rw [le_div_iff₀ hf,mul_comm]
    refine le_trans (le_of_eq ?_) lower
    unfold a s d; ring
  have num := four_scalar ha (by linarith only [hs] : a ≤ a+s) wd hd r.light hb hu lo up g
  have eq := mul_le_mul_of_nonneg_left num hf.le
  rw [mul_add (y f) (_+_) (1/(9*d)),mul_add (y f) (_ / y f) (_ / y f),mul_div_cancel₀ _ hf.ne',mul_div_cancel₀ _ hf.ne',
    ← mul_div_assoc,mul_one] at eq
  exact eq

end
end MWISTMLST.Upgrade.Leaf.PieceRace
