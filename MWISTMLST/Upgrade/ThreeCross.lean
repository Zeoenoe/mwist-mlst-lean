module

public import MWISTMLST.Upgrade.WitnessMass
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset MLST
noncomputable section
variable {I : Type*} [DecidableEq I] {y : I → ℝ} {S D : Finset I} {f : I}
  {J : I → Finset I} {H : Finset (Finset I)} {A B C : Finset I}

private theorem miss (r : Race y S D f J) {X : Finset I} (xd : X ⊆ D)
    (xa : X ⊆ A) : mass y (D \ A) ≤ mass y D - mass y X := by
  have h : mass y (D \ X) + mass y X = mass y D := sum_sdiff xd
  exact (r.mono (sdiff_subset_sdiff Subset.rfl xa) (Subset.trans sdiff_subset r.ds)).trans_eq
    (eq_sub_of_add_eq h)

theorem Race.large_cross (r : Race y S D f J) (ta : Target y S f H A)
    (tb : Target y S f H B) (tc : Target y S f H C) :
    let d := mass y D; let a := mass y (D ∩ (A ∩ B ∩ C))
    y f*((d-a)/(2+d-a)) ≤ ∑ i ∈ D, earn y S D J f H i := by
  intro d a
  let X := D ∩ (A ∩ B ∩ C)
  have xd : X ⊆ D := inter_subset_left
  have term (g) (h : g ∈ D \ X) : y g*(y f/(2+d-a)) ≤ earn y S D J f H g := by
    obtain ⟨gd,ng⟩ := mem_sdiff.mp h
    have row {U} (tu : Target y S f H U) (xu : X ⊆ U) (gu : g ∉ U) :
        y g*(y f/(2+d-a)) ≤ earn y S D J f H g :=
      r.single gd tu gu (by change _ ≤ 2+mass y D-mass y X; linarith only [miss r xd xu])
    by_cases ha : g ∈ A
    · by_cases hb : g ∈ B
      · exact row tc (Subset.trans inter_subset_right inter_subset_right)
          (fun hc => ng (mem_inter.mpr ⟨gd,mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hb⟩,hc⟩⟩))
      · exact row tb (Subset.trans inter_subset_right (Subset.trans inter_subset_left inter_subset_right)) hb
    · exact row ta (Subset.trans inter_subset_right (Subset.trans inter_subset_left inter_subset_left)) ha
  have sub := sum_le_sum_of_subset_of_nonneg (show D \ X ⊆ D from sdiff_subset)
    (fun g _ _ => r.zero (H := H) g)
  refine le_trans (le_of_eq ?_) ((sum_le_sum term).trans sub)
  have eq : ∑ i ∈ D \ X, y i = d-a := eq_sub_of_add_eq (sum_sdiff xd)
  rw [← sum_mul,eq]; ring

/-- A partition by one-miss and multi-miss competitors used for both the
probability bounds and the local rational inequalities. -/
private theorem parts (D A B C : Finset I) (w : I → ℝ) :
    mass w (D ∩ (A ∩ B ∩ C)) + mass w ((D ∩ (A ∩ B)) \ C) +
    mass w ((D ∩ (A ∩ C)) \ B) + mass w ((D ∩ (B ∩ C)) \ A) +
    mass w (D \ ((A ∩ B) ∪ (A ∩ C) ∪ (B ∩ C))) = mass w D := by
  let X := D ∩ (A ∩ B ∩ C)
  let P := (D ∩ (A ∩ B)) \ C
  let Q := (D ∩ (A ∩ C)) \ B
  let R := (D ∩ (B ∩ C)) \ A
  let M := D \ ((A ∩ B) ∪ (A ∩ C) ∪ (B ∩ C))
  have join (U W : Finset I) (h : Disjoint U W) : mass w U + mass w W = mass w (U ∪ W) :=
    (sum_union h).symm
  have xp : Disjoint X P := by simp only [disjoint_left,X,P,mem_inter,mem_sdiff]; tauto
  have pq : Disjoint (X ∪ P) Q := by simp only [disjoint_left,X,P,Q,mem_union,mem_inter,mem_sdiff]; tauto
  have qr : Disjoint (X ∪ P ∪ Q) R := by simp only [disjoint_left,X,P,Q,R,mem_union,mem_inter,mem_sdiff]; tauto
  have rm : Disjoint (X ∪ P ∪ Q ∪ R) M := by
    simp only [disjoint_left,X,P,Q,R,M,mem_union,mem_inter,mem_sdiff]; tauto
  have all : X ∪ P ∪ Q ∪ R ∪ M = D := by
    ext; simp only [X,P,Q,R,M,mem_union,mem_inter,mem_sdiff]; tauto
  rw [join X P xp,join _ _ pq,join _ _ qr,join _ _ rm,all]

private theorem one_miss (r : Race y S D f J) (ta : Target y S f H A)
    (U : Finset I) (hs : U ⊆ D \ A) {b : ℝ} (h : mass y (D \ A) ≤ b) :
    y f * (mass y U / (2+b)) ≤ mass (earn y S D J f H) U := by
  have p := sum_le_sum (s := U) fun i hi =>
    r.single (mem_sdiff.mp (hs hi)).1 ta (mem_sdiff.mp (hs hi)).2
      (show 2+mass y (D \ A) ≤ 2+b by linarith)
  rw [← sum_mul] at p
  unfold mass; exact le_trans (le_of_eq (by ring)) p

private theorem joined_mass (D A B C : Finset I) (y : I → ℝ) :
    mass y (D ∩ (A ∩ B ∩ C)) + mass y ((D ∩ (A ∩ B)) \ C) = mass y (D ∩ (A ∩ B)) := by
  have sub : D ∩ (A ∩ B ∩ C) ⊆ D ∩ (A ∩ B) := by intro i h; simp only [mem_inter] at *; tauto
  rw [add_comm]
  have eq : (D ∩ (A ∩ B)) \ C = (D ∩ (A ∩ B)) \ (D ∩ (A ∩ B ∩ C)) := by
    ext; simp only [mem_inter,mem_sdiff]; tauto
  rw [eq]; exact sum_sdiff sub

private theorem perm2 (D A B C : Finset I) : D ∩ (A ∩ B ∩ C) = D ∩ (A ∩ C ∩ B) := by
  ext; simp only [mem_inter]; tauto

private theorem perm3 (D A B C : Finset I) : D ∩ (A ∩ B ∩ C) = D ∩ (B ∩ C ∩ A) := by
  ext; simp only [mem_inter]; tauto

theorem Race.three_small (r : Race y S D f J) (ta : Target y S f H A)
    (tb : Target y S f H B) (tc : Target y S f H C)
    (ab : mass y (A ∩ B) ≤ 1/2) (ac : mass y (A ∩ C) ≤ 1/2) (bc : mass y (B ∩ C) ≤ 1/2) :
    y f*(5/3+1/1800) ≤ mean y S (threeWithin A B C f) +
      (∑ i ∈ D, earn y S D J f H i) + y f/(9*mass y D) := by
  let X := D ∩ (A ∩ B ∩ C)
  let P := (D ∩ (A ∩ B)) \ C
  let Q := (D ∩ (A ∩ C)) \ B
  let R := (D ∩ (B ∩ C)) \ A
  let M := D \ ((A ∩ B) ∪ (A ∩ C) ∪ (B ∩ C))
  let d := mass y D
  let a := mass y X
  let t : Fin 3 → ℝ := ![mass y P,mass y Q,mass y R]
  let u := mass y M
  have xd : X ⊆ D := inter_subset_left
  have xp : X ⊆ A ∩ B ∩ C := inter_subset_right
  have pos {U} (h : U ⊆ D) : 0 ≤ mass y U := sum_nonneg fun i hi => (r.pos i (r.ds (h hi))).le
  have hd : 0 < d := sum_pos (fun i hi => r.pos i (r.ds hi)) ⟨f,r.fd⟩
  have ha : 0 < a := sum_pos (fun i hi => r.pos i (r.ds (xd hi)))
    ⟨f,by simp [X,r.fd,ta.2.2.1,tb.2.2.1,tc.2.2.1]⟩
  have hu : 0 ≤ u := pos sdiff_subset
  have ht (i) : 0 ≤ t i := by
    fin_cases i <;> exact pos (Subset.trans sdiff_subset inter_subset_left)
  have partsY : a + mass y P + mass y Q + mass y R + u = d := parts D A B C y
  have h0 : a+mass y P = mass y (D ∩ (A ∩ B)) := joined_mass ..
  have h1 : a+mass y Q = mass y (D ∩ (A ∩ C)) := by
    unfold a X; rw [perm2]; exact joined_mass ..
  have h2 : a+mass y R = mass y (D ∩ (B ∩ C)) := by
    unfold a X; rw [perm3]; exact joined_mass ..
  have s0 := h0.trans_le (r.mono inter_subset_right (Subset.trans inter_subset_left ta.2.1))
  have s1 := h1.trans_le (r.mono inter_subset_right (Subset.trans inter_subset_left ta.2.1))
  have s2 := h2.trans_le (r.mono inter_subset_right (Subset.trans inter_subset_left tb.2.1))
  have sum : (∑ i, t i) = mass y P + mass y Q + mass y R := by rw [Fin.sum_univ_three]; rfl
  have hp : 3*a + ∑ i, t i ≤ 3/2 := by linarith only [sum,s0,s1,s2,ab,ac,bc]
  have remn : d-a-(∑ i,t i) = u := by linarith only [sum,partsY]
  refine three_small_pay y S A B C f r.pos ta.2.1 tb.2.1 tc.2.1 ta.2.2.1 tb.2.2.1 tc.2.2.1
    ta.2.2.2 tb.2.2.2 tc.2.2.2 hd r.light ha (r.mono xp (Subset.trans inter_subset_right tc.2.1))
    t ht (by linarith only [remn,hu]) hp s0 s1 s2 (add_le_add le_rfl ?_)
  have le (U W : Finset I) (sub : D \ U ⊆ M ∪ W) (wd : W ⊆ D) :
      mass y (D \ U) ≤ u+mass y W := by
    have e := r.mono sub (Subset.trans (union_subset sdiff_subset wd) r.ds)
    have eq : mass y (M ∪ W) + mass y (M ∩ W) = u + mass y W := sum_union_inter
    have z := pos (show M ∩ W ⊆ D from Subset.trans inter_subset_right wd)
    linarith only [e,eq,z]
  have p := one_miss r tc P (by intro i hi; simp only [P,mem_inter,mem_sdiff] at hi ⊢; tauto)
    (le C P (by intro i hi; simp only [P,M,mem_inter,mem_sdiff,mem_union] at hi ⊢; tauto)
      (Subset.trans sdiff_subset inter_subset_left))
  have q := one_miss r tb Q (by intro i hi; simp only [Q,mem_inter,mem_sdiff] at hi ⊢; tauto)
    (le B Q (by intro i hi; simp only [Q,M,mem_inter,mem_sdiff,mem_union] at hi ⊢; tauto)
      (Subset.trans sdiff_subset inter_subset_left))
  have z := one_miss r ta R (by intro i hi; simp only [R,mem_inter,mem_sdiff] at hi ⊢; tauto)
    (le A R (by intro i hi; simp only [R,M,mem_inter,mem_sdiff,mem_union] at hi ⊢; tauto)
      (Subset.trans sdiff_subset inter_subset_left))
  let W := earn y S D J f H
  let coeff := 2/(2-a+d)-2/(3*(5/2+d-2*a))
  have tw (g) (hg : g ∈ M) : y g*y f*coeff ≤ W g := by
    have gd := (mem_sdiff.mp hg).1
    have bnd {U} (xu : X ⊆ U) : 2+mass y (D \ U) ≤ 2-a+d := by
      unfold a d; linarith only [miss r xd xu]
    have xA := Subset.trans xp (Subset.trans inter_subset_left inter_subset_left)
    have xB := Subset.trans xp (Subset.trans inter_subset_left inter_subset_right)
    have xC := Subset.trans xp inter_subset_right
    have maxeq : max (2-a+d) (2*(2-a+d)-mass y D-1-1/2) = 5/2+d-2*a := by
      change max _ (2*(2-a+d)-d-1-1/2) = _
      rw [max_eq_right (by linarith only [hp,sum_nonneg (s := univ) (fun i _ => ht i)])]
      ring
    have ce : coeff = 2/(2-a+d)-1/((2-1/2)*max (2-a+d) (2*(2-a+d)-mass y D-1-1/2)) := by
      rw [maxeq]; unfold coeff
      rw [show (2-1/2)*(5/2+d-2*a) = 3*(5/2+d-2*a)/2 by ring, div_div_eq_mul_div]
      ring
    rw [ce]
    have out := (mem_sdiff.mp hg).2
    simp only [mem_inter,mem_union] at out
    by_cases ga : g ∈ A
    · exact r.double gd tb tc (by tauto) (by tauto) (bnd xB) (bnd xC) bc (by norm_num)
    by_cases gb : g ∈ B
    · exact r.double gd ta tc ga (by tauto) (bnd xA) (bnd xC) ac (by norm_num)
    exact r.double gd ta tb ga gb (bnd xA) (bnd xB) ab (by norm_num)
  have multi := sum_le_sum (s := M) tw
  rw [← sum_mul,← sum_mul] at multi
  change u*y f*coeff ≤ mass W M at multi
  have sumW : mass W X + mass W P + mass W Q + mass W R + mass W M = mass W D := parts D A B C W
  have xpos : 0 ≤ mass W X := sum_nonneg (fun g _ => r.zero g)
  change y f*localCross3 a d t ≤ mass W D
  unfold localCross3
  dsimp only
  rw [remn,Fin.sum_univ_three]
  change y f*(mass y P/(2+u+mass y P)+mass y Q/(2+u+mass y Q)+mass y R/(2+u+mass y R) +
      u*coeff) ≤ mass W D
  simp only [← add_assoc] at p q z
  rw [mul_add,mul_add,mul_add]
  unfold W at *
  linarith only [multi,p,q,z,sumW,xpos]

theorem Race.three_large (r : Race y S D f J) (ta : Target y S f H A)
    (tb : Target y S f H B) (tc : Target y S f H C) (h : 1/2 ≤ mass y (B ∩ C)) :
    y f*(5/3+1/1800) ≤ mean y S (threeWithin A B C f) +
      (∑ i ∈ D, earn y S D J f H i) + y f/(9*mass y D) := by
  let X := D ∩ (A ∩ B ∩ C)
  have xd : X ⊆ D := inter_subset_left
  have xp : X ⊆ A ∩ B ∩ C := inter_subset_right
  have hd : 0 < mass y D := sum_pos (fun i hi => r.pos i (r.ds hi)) ⟨f,r.fd⟩
  have ha : 0 < mass y X := sum_pos (fun i hi => r.pos i (r.ds (xd hi)))
    ⟨f,by simp [X,r.fd,ta.2.2.1,tb.2.2.1,tc.2.2.1]⟩
  have pair (U W) (sub : X ⊆ U ∩ W) (us : U ⊆ S) : mass y X ≤ mass y (U ∩ W) :=
    r.mono sub (Subset.trans inter_subset_left us)
  have bc := pair B C (by intro i hi; simp only [X,mem_inter] at hi ⊢; tauto) tb.2.1
  have ac := pair A C (by intro i hi; simp only [X,mem_inter] at hi ⊢; tauto) ta.2.1
  have ab := pair A B (Subset.trans xp inter_subset_left) ta.2.1
  have hb := (r.mono (show B ∩ C ⊆ B from inter_subset_left) tb.2.1).trans_eq tb.2.2.2
  exact three_large_pay y S A B C f r.pos ta.2.1 tb.2.1 tc.2.1 ta.2.2.1 tb.2.2.1 tc.2.2.1
    ta.2.2.2 tb.2.2.2 tc.2.2.2 hd r.light ha (r.mono xp (Subset.trans inter_subset_right tc.2.1))
    (r.mono xd r.ds) bc hb h ab ac le_rfl (add_le_add le_rfl (r.large_cross ta tb tc))

theorem Race.three (r : Race y S D f J) (ta : Target y S f H A)
    (tb : Target y S f H B) (tc : Target y S f H C) :
    y f*(5/3+1/1800) ≤ mean y S (threeWithin A B C f) +
      (∑ i ∈ D, earn y S D J f H i) + y f/(9*mass y D) := by
  rcases le_total (mass y (A ∩ B)) (1/2) with ab|ab
  · rcases le_total (mass y (A ∩ C)) (1/2) with ac|ac
    · rcases le_total (mass y (B ∩ C)) (1/2) with bc|bc
      · exact r.three_small ta tb tc ab ac bc
      · exact r.three_large ta tb tc bc
    · rw [show threeWithin A B C f = threeWithin B A C f by
          funext l; unfold threeWithin; rw [add_comm (gate A f _ l)]]
      exact r.three_large tb ta tc ac
  · rw [show threeWithin A B C f = threeWithin C A B f by
          funext l; unfold threeWithin; rw [add_comm (_+_) (gate C f _ l),add_assoc (gate C f _ l)]]
    exact r.three_large tc ta tb ab

end
end MWISTMLST.Upgrade.Leaf.PieceRace
