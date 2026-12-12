module

public import MWISTMLST.Upgrade.DoubleGate
public import MWISTMLST.Upgrade.Pieces
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset MLST
noncomputable section
variable {I : Type*} [DecidableEq I]

def mass (y : I → ℝ) (A : Finset I) := ∑ i ∈ A, y i

def threeWithin (A B C : Finset I) (f : I) (l : List I) : ℝ :=
  max (gate A f (fun _ => 1) l + gate B f (fun _ => 1) l +
    gate C f (fun _ => 1) l - 1) 0

/-- Exact inclusion-exclusion on one shared order, not independent wins. -/
theorem three_exact (y : I → ℝ) (S A B C : Finset I) (f : I)
    (pos : ∀ i ∈ S, 0 < y i) (asub : A ⊆ S) (bsub : B ⊆ S) (csub : C ⊆ S)
    (fa : f ∈ A) (fb : f ∈ B) (fc : f ∈ C) :
    mean y S (threeWithin A B C f) =
      y f*(1/mass y (A ∪ B)+1/mass y (A ∪ C)+1/mass y (B ∪ C)-1/mass y (A ∪ B ∪ C)) := by
  let e := fun U => gate U f (fun _ => 1)
  have abc := mem_union_left B fa
  have eq : (fun l => threeWithin A B C f l + e (A ∪ B ∪ C) l) =
      fun l => (e (A ∪ B) l + e (A ∪ C) l) + e (B ∪ C) l := by
    funext l
    unfold e threeWithin
    rw [← gate_inter _ _ f abc fc,← gate_inter _ _ f fa fb,← gate_inter _ _ f fa fc,
      ← gate_inter _ _ f fb fc]
    simp only [first_gate]
    split_ifs <;> norm_num
  have h := congrArg (mean y S) eq
  unfold e at h
  rw [mean_add,mean_add,mean_add,
    first_probability _ _ _ (mem_union_left C abc) (union_subset (union_subset asub bsub) csub) pos,
    first_probability _ _ _ abc (union_subset asub bsub) pos,
    first_probability _ _ _ (mem_union_left C fa) (union_subset asub csub) pos,
    first_probability _ _ _ (mem_union_left C fb) (union_subset bsub csub) pos] at h
  unfold mass
  rw [eq_sub_of_add_eq h]
  ring

private theorem split_term {a b r : ℝ} (ha : 0 < a) (hb : a ≤ b) (hr : a ≤ r) :
    1/b - 1/(r+(b-a)) ≤ 1/a - 1/r := by
  simpa using grow_gate ha hb hr (le_refl (1:ℝ))

/-- Retain arbitrary lower bounds on the three pair overlaps and the
common overlap. Increasing all three union masses also changes the last
denominator. -/
theorem three_split (y : I → ℝ) (S A B C : Finset I) (f : I)
    (pos : ∀ i ∈ S, 0 < y i) (asub : A ⊆ S) (bsub : B ⊆ S) (csub : C ⊆ S)
    (fa : f ∈ A) (fb : f ∈ B) (fc : f ∈ C)
    (ua : mass y A = 1) (ub : mass y B = 1) (uc : mass y C = 1)
    {a x z w : ℝ} (ha : 0 < a) (common : a ≤ mass y (A ∩ B ∩ C))
    (ab : x ≤ mass y (A ∩ B)) (ac : z ≤ mass y (A ∩ C)) (bc : w ≤ mass y (B ∩ C)) :
    y f*(1/(2-x)+1/(2-z)+1/(2-w)-1/(3-x-z-w+a)) ≤ mean y S (threeWithin A B C f) := by
  rw [three_exact y S A B C f pos asub bsub csub fa fb fc]
  apply mul_le_mul_of_nonneg_left _ (pos f (asub fa)).le
  let m := mass y
  let r := m (A ∪ B ∪ C)
  have eq (X Y : Finset I) : m (X ∪ Y) + m (X ∩ Y) = m X + m Y := sum_union_inter
  have mono (U W : Finset I) (le : U ⊆ W) (ws : W ⊆ S) : m U ≤ m W :=
    sum_le_sum_of_subset_of_nonneg le (fun i hi _ => (pos i (ws hi)).le)
  have all := union_subset (union_subset asub bsub) csub
  have r1 : m (A ∪ B) ≤ r := mono _ _ subset_union_left all
  have r2 : m (A ∪ C) ≤ r := mono _ _ (by intro i h; simp only [mem_union] at h ⊢; tauto) all
  have r3 : m (B ∪ C) ≤ r := mono _ _ (by intro i h; simp only [mem_union] at h ⊢; tauto) all
  change m A = 1 at ua
  change m B = 1 at ub
  change m C = 1 at uc
  change x ≤ m (A ∩ B) at ab
  change z ≤ m (A ∩ C) at ac
  change w ≤ m (B ∩ C) at bc
  change a ≤ m (A ∩ B ∩ C) at common
  have u1 : 0 < m (A ∪ B) := lt_of_lt_of_le (by linarith only [ua] : 0 < m A)
    (mono A _ subset_union_left (union_subset asub bsub))
  have u2 : 0 < m (A ∪ C) := lt_of_lt_of_le (by linarith only [ua] : 0 < m A)
    (mono A _ subset_union_left (union_subset asub csub))
  have u3 : 0 < m (B ∪ C) := lt_of_lt_of_le (by linarith only [ub] : 0 < m B)
    (mono B _ subset_union_left (union_subset bsub csub))
  have v1 : m (A ∪ B) ≤ 2-x := by linarith only [eq A B,ua,ub,ab]
  have v2 : m (A ∪ C) ≤ 2-z := by linarith only [eq A C,ua,uc,ac]
  have v3 : m (B ∪ C) ≤ 2-w := by linarith only [eq B C,ub,uc,bc]
  let s := r+(2-x-m (A ∪ B))
  let t := s+(2-z-m (A ∪ C))
  have st : r ≤ s := by unfold s; linarith only [v1]
  have tt : s ≤ t := by unfold t; linarith only [v2]
  have p := split_term u1 v1 r1
  have q := split_term u2 v2 (r2.trans st)
  have l := split_term u3 v3 (r3.trans (st.trans tt))
  have last : 3-x-z-w+a ≤ t+(2-w-m (B ∪ C)) := by
    have e := eq (A ∩ C) (B ∩ C)
    rw [show (A ∩ C) ∪ (B ∩ C) = (A ∪ B) ∩ C by ext; simp; tauto,
      show (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C by ext; simp] at e
    unfold t s r
    linarith only [e,eq (A ∪ B) C,eq A B,eq A C,eq B C,ua,ub,uc,common]
  have lo : 0 < 3-x-z-w+a := by
    have m1 := mono (A ∩ B) A inter_subset_left asub
    have m2 := mono (A ∩ C) A inter_subset_left asub
    have m3 := mono (B ∩ C) B inter_subset_left bsub
    linarith
  have fin := one_div_le_one_div_of_le lo last
  dsimp only [t,s,r,m] at p q l fin
  linarith only [p,q,l,fin]

theorem small_overlap_sharp {a d ν : ℝ} {t : Fin 3 → ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ha : 0 ≤ a) (ht : ∀ i, 0 ≤ t i) (hsum : a + ∑ i, t i ≤ d)
    (hpair : 3 * a + ∑ i, t i ≤ 3 / 2)
    (hscore : localWithin3 a t + localCross3 a d t ≤ ν) : 5/3 + 1/1800 ≤ ν + 1/(9*d) := by
  have had : a ≤ d := (le_add_of_nonneg_right (sum_nonneg fun i _ => ht i)).trans hsum
  linarith only [local_three_small_estimate hd hd1 ha ht hsum hpair hscore,threeEndpoint hd hd1 ha had]

theorem three_small_pay (y : I → ℝ) (S A B C : Finset I) (f : I)
    (pos : ∀ i ∈ S, 0 < y i) (asub : A ⊆ S) (bsub : B ⊆ S) (csub : C ⊆ S)
    (fa : f ∈ A) (fb : f ∈ B) (fc : f ∈ C)
    (ua : mass y A = 1) (ub : mass y B = 1) (uc : mass y C = 1)
    {a d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (ha : 0 < a) (common : a ≤ mass y (A ∩ B ∩ C))
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) (hsum : a + ∑ i, t i ≤ d)
    (hpair : 3 * a + ∑ i, t i ≤ 3 / 2)
    (ab : a+t 0 ≤ mass y (A ∩ B)) (ac : a+t 1 ≤ mass y (A ∩ C))
    (bc : a+t 2 ≤ mass y (B ∩ C))
    {pay : ℝ} (cross : mean y S (threeWithin A B C f)+y f*localCross3 a d t ≤ pay) :
    y f*(5/3+1/1800) ≤ pay + y f/(9*d) := by
  have p := three_split y S A B C f pos asub bsub csub fa fb fc ua ub uc ha common ab ac bc
  have within : y f * localWithin3 a t ≤ mean y S (threeWithin A B C f) := by
    refine le_trans (le_of_eq ?_) p
    unfold localWithin3
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    ring
  have h := small_overlap_sharp hd hd1 ha.le ht hsum hpair
    (le_refl (localWithin3 a t + localCross3 a d t))
  have m := mul_le_mul_of_nonneg_left h (pos f (asub fa)).le
  rw [mul_add (y f) (_ + _) (1/(9*d)),← mul_div_assoc,mul_one,mul_add (y f) (localWithin3 a t)] at m
  linarith only [m,within,cross]

theorem three_large_pay (y : I → ℝ) (S A B C : Finset I) (f : I)
    (pos : ∀ i ∈ S, 0 < y i) (asub : A ⊆ S) (bsub : B ⊆ S) (csub : C ⊆ S)
    (fa : f ∈ A) (fb : f ∈ B) (fc : f ∈ C)
    (ua : mass y A = 1) (ub : mass y B = 1) (uc : mass y C = 1)
    {a d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (ha : 0 < a) (common : a ≤ mass y (A ∩ B ∩ C))
    {b : ℝ} (had : a ≤ d) (hab : a ≤ b) (hb : b ≤ 1) (half : 1/2 ≤ b)
    (ab : a ≤ mass y (A ∩ B)) (ac : a ≤ mass y (A ∩ C)) (bc : b ≤ mass y (B ∩ C))
    {pay : ℝ} (cross : mean y S (threeWithin A B C f)+y f*((d-a)/(2+d-a)) ≤ pay) :
    y f*(5/3+1/1800) ≤ pay + y f/(9*d) := by
  have p := three_split y S A B C f pos asub bsub csub fa fb fc ua ub uc ha common ab ac bc
  have within : y f * localP3 a b ≤ mean y S (threeWithin A B C f) := by
    refine le_trans (le_of_eq ?_) p
    unfold localP3; ring
  have h := local_three_large_sharp hd hd1 ha.le had hab hb half
    (le_refl (localP3 a b + (d-a)/(2+d-a)))
  have m := mul_le_mul_of_nonneg_left h (pos f (asub fa)).le
  rw [mul_add (y f) (_ + _) (1/(9*d)),← mul_div_assoc,mul_one,mul_add (y f) (localP3 a b)] at m
  linarith only [m,within,cross]

end
end MWISTMLST.Upgrade.Leaf.PieceRace
