module

public import MWISTMLST.Upgrade.JointScore
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I]

def pairEvent (D H : Finset I) (g f : I) :=
  gate (D ∪ H) g (gate H f (fun _ => 1))

theorem gate_inter (A B : Finset I) (f : I) (ha : f ∈ A) (hb : f ∈ B) (l : List I) :
    gate A f (fun _ => 1) l * gate B f (fun _ => 1) l =
      gate (A ∪ B) f (fun _ => 1) l := by
  induction l with
  | nil => simp [gate]
  | cons i l ih =>
    by_cases e : i = f
    · subst i; simp [gate,ha,hb]
    by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [gate,a,b,e,ih]

/-- Intersection of the two ordered events. They must use the same draw
of g and the same later draw of f. -/
theorem pair_inter (D A B : Finset I) (g f : I) (gd : g ∈ D) (fa : f ∈ A) (fb : f ∈ B)
    (l : List I) :
    pairEvent D A g f l * pairEvent D B g f l = pairEvent D (A ∪ B) g f l := by
  unfold pairEvent
  induction l with
  | nil => simp [gate]
  | cons i l ih =>
    by_cases e : i = g
    · subst i
      simp only [gate,mem_union,gd,true_or,ite_true]
      exact gate_inter A B f fa fb l
    by_cases d : i ∈ D
    · simp [gate,e,d]
    by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [gate,a,b,d,e,ih]

def unionEvent (D A B : Finset I) (g f : I) (l : List I) :=
  max (pairEvent D A g f l) (pairEvent D B g f l)

private theorem indicator (D H : Finset I) (g f : I) (l : List I) :
    pairEvent D H g f l = 0 ∨ pairEvent D H g f l = 1 := by
  unfold pairEvent
  induction l with
  | nil => simp [gate]
  | cons i l ih =>
    rw [gate]
    split
    · split
      · rw [first_gate]; split <;> simp
      · exact .inl rfl
    · exact ih

/-- Exact two-witness probability, with the intersection computed under
the same finite weighted order. D contains the active family and the
covering family of the first witness child. -/
theorem double_probability (w : I → ℝ) (S D A B : Finset I) (g f : I)
    (pos : ∀ i ∈ S, 0 < w i) (ds : D ⊆ S) (asub : A ⊆ S) (bsub : B ⊆ S)
    (gd : g ∈ D) (ga : g ∉ A) (gb : g ∉ B) (fa : f ∈ A) (fb : f ∈ B)
    (ua : ∑ i ∈ A, w i = 1) (ub : ∑ i ∈ B, w i = 1) :
    let mass := fun U : Finset I => ∑ i ∈ U, w i
    mean w S (unionEvent D A B g f) =
      w g*w f*(1/mass (D ∪ A) + 1/mass (D ∪ B) -
        1/((2 - mass (A ∩ B))*mass (D ∪ (A ∪ B)))) := by
  intro mass
  have id : (fun l => unionEvent D A B g f l + pairEvent D (A ∪ B) g f l) =
      fun l => pairEvent D A g f l + pairEvent D B g f l := by
    funext l
    unfold unionEvent
    rw [← pair_inter D A B g f gd fa fb]
    rcases indicator D A g f l with h|h <;> rcases indicator D B g f l with t|t <;> norm_num [h,t]
  have h := congrArg (mean w S) id
  rw [mean_add,mean_add] at h
  have p (U : Finset I) (us : U ⊆ S) (gu : g ∉ U) (fu : f ∈ U) :
      mean w S (pairEvent D U g f) = (w g/mass (D ∪ U)) * (w f/mass U) :=
    two_stage w S (D ∪ U) U (mem_union_left _ gd) gu fu subset_union_right (union_subset ds us) pos
  have uu : mass (A ∪ B) = 2 - mass (A ∩ B) := by
    have eq : (∑ i ∈ A ∪ B, w i) + (∑ i ∈ A ∩ B, w i) =
        (∑ i ∈ A, w i) + ∑ i ∈ B, w i := sum_union_inter
    unfold mass
    linarith
  change mass A = 1 at ua
  change mass B = 1 at ub
  rw [p A asub ga fa,p B bsub gb fb,p _ (union_subset asub bsub)
    (by simp [ga,gb]) (mem_union_left B fa),uu,ua,ub] at h
  simp only [div_eq_mul_inv,mul_inv_rev,inv_one] at h ⊢
  linarith only [h]

theorem grow_gate {u q r B : ℝ} (hu : 0 < u) (uq : u ≤ q) (ur : u ≤ r)
    (hb : 1 ≤ B) :
    1/q-1/(B*(r+(q-u))) ≤ 1/u-1/(B*r) := by
  have hq := hu.trans_le uq
  have hr := hu.trans_le ur
  have hB : 0 < B := by linarith
  have hv : q ≤ r+(q-u) := by linarith
  have ht := hq.trans_le hv
  have h : u*q ≤ B*r*(r+(q-u)) := by
    have step : r ≤ B*r := by nlinarith
    exact mul_le_mul (ur.trans step) hv hq.le (by positivity)
  have e1 : 1/u - 1/q = (q-u)/(u*q) := by field_simp
  have e2 : 1/(B*r)-1/(B*(r+(q-u))) = (q-u)/(B*r*(r+(q-u))) := by
    field_simp; ring
  have e := div_le_div_of_nonneg_left (sub_nonneg.mpr uq) (mul_pos hu hq) h
  linarith only [e1,e2,e]

/-- Both first-gate masses can be enlarged to q. The denominator for
their union must be enlarged at the same time. -/
theorem double_gate_bound {u v r q b w d : ℝ}
    (hu : 0 < u) (hv : 0 < v) (ur : u ≤ r) (vr : v ≤ r) (uq : u ≤ q) (vq : v ≤ q)
    (overlap : u+v-d-1-b ≤ r) (bw : b ≤ w) (hw : w ≤ 1) :
    2/q-1/((2-w)*max q (2*q-d-1-w)) ≤ 1/u+1/v-1/((2-b)*r) := by
  have hb : 1 ≤ 2-b := by linarith
  have hq := hu.trans_le uq
  have e := grow_gate hu uq ur hb
  have f := grow_gate hv vq (show v ≤ r+(q-u) by linarith) hb
  have t : max q (2*q-d-1-w) ≤ r+(q-u)+(q-v) := by
    apply max_le <;> linarith
  have n : 0 < max q (2*q-d-1-w) := hq.trans_le (le_max_left ..)
  have den := mul_le_mul (show 2-w ≤ 2-b by linarith) t n.le (by linarith)
  have div := one_div_le_one_div_of_le (mul_pos (show 0 < 2-w by linarith) n) den
  rw [show 2/q = 1/q + 1/q by ring]
  linarith only [e,f,div]

/-- Unit covering sets A and B, a common first gate D of mass at
most d+1, and an upper bound w on their intersection mass. -/
theorem double_witness (y : I → ℝ) (S D A B : Finset I) (g f : I)
    (pos : ∀ i ∈ S, 0 < y i) (ds : D ⊆ S) (asub : A ⊆ S) (bsub : B ⊆ S)
    (gd : g ∈ D) (ga : g ∉ A) (gb : g ∉ B) (fa : f ∈ A) (fb : f ∈ B)
    (ua : ∑ i ∈ A, y i = 1) (ub : ∑ i ∈ B, y i = 1)
    {d q w : ℝ} (hd : ∑ i ∈ D, y i ≤ d+1)
    (hu : ∑ i ∈ D ∪ A, y i ≤ q) (hv : ∑ i ∈ D ∪ B, y i ≤ q)
    (h : ∑ i ∈ A ∩ B, y i ≤ w) (hw : w ≤ 1) :
    y g*y f*(2/q - 1/((2-w)*max q (2*q-d-1-w))) ≤
      mean y S (unionEvent D A B g f) := by
  rw [double_probability y S D A B g f pos ds asub bsub gd ga gb fa fb ua ub]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pos g (ds gd)).le (pos f (asub fa)).le)
  let m := fun U : Finset I => ∑ i ∈ U, y i
  have mono (U W : Finset I) (le : U ⊆ W) (ws : W ⊆ S) : m U ≤ m W :=
    sum_le_sum_of_subset_of_nonneg le (fun i hi _ => (pos i (ws hi)).le)
  have all := union_subset ds (union_subset asub bsub)
  have us := union_subset ds asub
  have vs := union_subset ds bsub
  have first : 0 < m D := sum_pos (fun i hi => pos i (ds hi)) ⟨g,gd⟩
  have bound : m (D ∪ A) + m (D ∪ B) - d - 1 - m (A ∩ B) ≤ m (D ∪ (A ∪ B)) := by
    have eq : m ((D ∪ A) ∪ (D ∪ B)) + m ((D ∪ A) ∩ (D ∪ B)) =
        m (D ∪ A)+m (D ∪ B) := sum_union_inter
    rw [show (D ∪ A) ∪ (D ∪ B) = D ∪ (A ∪ B) by ext; simp; tauto,
      show (D ∪ A) ∩ (D ∪ B) = D ∪ (A ∩ B) by ext; simp; tauto] at eq
    have eq' : m (D ∪ (A ∩ B)) + m (D ∩ (A ∩ B)) = m D + m (A ∩ B) := sum_union_inter
    have hn : 0 ≤ m (D ∩ (A ∩ B)) := sum_nonneg fun i hi => (pos i (ds (mem_inter.mp hi).1)).le
    change m D ≤ d+1 at hd
    linarith only [eq,eq',hn,hd]
  exact double_gate_bound (first.trans_le (mono _ _ subset_union_left us))
    (first.trans_le (mono _ _ subset_union_left vs))
    (mono _ _ (union_subset subset_union_left (Subset.trans subset_union_left subset_union_right)) all)
    (mono _ _ (union_subset subset_union_left (Subset.trans subset_union_right subset_union_right)) all) hu hv bound h hw

end
end MWISTMLST.Upgrade.Leaf.PieceRace
