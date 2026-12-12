module

public import MWISTMLST.Upgrade.QuadReal
public import MWISTMLST.Upgrade.QuadAverage
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset MLST
noncomputable section
variable {I K : Type*} [DecidableEq I] [DecidableEq K]
variable {y : I → ℝ} {S F : Finset I} {f : I} {J : I → Finset I}

def atLeastThree (A B C D : Finset I) :=
  (A ∩ B ∩ C) ∪ (A ∩ B ∩ D) ∪ (A ∩ C ∩ D) ∪ (B ∩ C ∩ D)

private theorem triple_total (y : I → ℝ) (F A B C D : Finset I) :
    mass y (F ∩ (A ∩ B ∩ C)) + mass y (F ∩ (A ∩ B ∩ D)) +
    mass y (F ∩ (A ∩ C ∩ D)) + mass y (F ∩ (B ∩ C ∩ D)) =
    mass y (F ∩ atLeastThree A B C D) + 3*mass y (F ∩ (A ∩ B ∩ C ∩ D)) := by
  let U := F ∩ (A ∩ B ∩ C)
  let V := F ∩ (A ∩ B ∩ D)
  let W := F ∩ (A ∩ C ∩ D)
  let Z := F ∩ (B ∩ C ∩ D)
  let X := F ∩ (A ∩ B ∩ C ∩ D)
  have eq (L R : Finset I) : mass y (L ∪ R) + mass y (L ∩ R) = mass y L + mass y R := sum_union_inter
  have e1 := eq U V
  have e2 := eq (U ∪ V) W
  have e3 := eq (U ∪ V ∪ W) Z
  rw [show U ∩ V = X by ext; simp only [U,V,X,mem_inter]; tauto] at e1
  rw [show (U ∪ V) ∩ W = X by ext; simp only [U,V,W,X,mem_union,mem_inter]; tauto] at e2
  rw [show (U ∪ V ∪ W) ∩ Z = X by ext; simp only [U,V,W,Z,X,mem_union,mem_inter]; tauto,
      show U ∪ V ∪ W ∪ Z = F ∩ atLeastThree A B C D by
        ext; simp only [U,V,W,Z,atLeastThree,mem_union,mem_inter]; tauto] at e3
  change mass y U + mass y V + mass y W + mass y Z =
    mass y (F ∩ atLeastThree A B C D) + 3*mass y X
  linarith only [e1,e2,e3]

set_option maxHeartbeats 1500000 in
theorem Race.four_models (r : Race y S F f J)
    {A B C D : Finset I} {H : Finset (Finset I)}
    (ta : Target y S f H A) (tb : Target y S f H B) (tc : Target y S f H C) (td : Target y S f H D) :
    let a := mass y (F ∩ (A ∩ B ∩ C ∩ D))
    let w := mass y (F ∩ atLeastThree A B C D)
    let b := mass y (A ∩ B)
    a ≤ b ∧ y f*localH4 a (w-a) ≤ mean y S (withinFour A B C D f) ∧
      y f*localP4 a b ≤ mean y S (withinFour A B C D f) := by
  intro a w b
  let X := F ∩ (A ∩ B ∩ C ∩ D)
  let Z := intersections y A B C D
  have xd : X ⊆ F := inter_subset_left
  have ha : 0 ≤ a := sum_nonneg fun i hi => (r.pos i (r.ds (xd hi))).le
  have hw : w ≤ 1 := (r.mono inter_subset_left r.ds).trans r.light
  have hb : b ≤ 1 := (r.mono inter_subset_left ta.2.1).trans_eq ta.2.2.2
  have hi : a ≤ Z.abcd := r.mono inter_subset_right (Subset.trans inter_subset_right td.2.1)
  have subab : A ∩ B ⊆ S := Subset.trans inter_subset_right tb.2.1
  have subac : A ∩ C ⊆ S := Subset.trans inter_subset_right tc.2.1
  have subad : A ∩ D ⊆ S := Subset.trans inter_subset_right td.2.1
  have subbc : B ∩ C ⊆ S := Subset.trans inter_subset_right tc.2.1
  have subbd : B ∩ D ⊆ S := Subset.trans inter_subset_right td.2.1
  have subcd : C ∩ D ⊆ S := Subset.trans inter_subset_right td.2.1
  have subabc : A ∩ B ∩ C ⊆ S := Subset.trans inter_subset_right tc.2.1
  have subabd : A ∩ B ∩ D ⊆ S := Subset.trans inter_subset_right td.2.1
  have subacd : A ∩ C ∩ D ⊆ S := Subset.trans inter_subset_right td.2.1
  have subbcd : B ∩ C ∩ D ⊆ S := Subset.trans inter_subset_right td.2.1
  let md := mass y (F ∩ (A ∩ B ∩ C)) - a
  have hmd : 0 ≤ md := sub_nonneg.mpr (r.mono
    (show X ⊆ F ∩ (A ∩ B ∩ C) by intro i h; simp only [X,mem_inter] at h ⊢; tauto)
    (Subset.trans inter_subset_left r.ds))
  have zabc : a+md ≤ Z.abc := by
    unfold md; rw [add_sub_cancel]
    exact r.mono inter_subset_right subabc
  let mc := mass y (F ∩ (A ∩ B ∩ D)) - a
  have hmc : 0 ≤ mc := sub_nonneg.mpr (r.mono
    (show X ⊆ F ∩ (A ∩ B ∩ D) by intro i h; simp only [X,mem_inter] at h ⊢; tauto)
    (Subset.trans inter_subset_left r.ds))
  have zabd : a+mc ≤ Z.abd := by
    unfold mc; rw [add_sub_cancel]
    exact r.mono inter_subset_right subabd
  let mb := mass y (F ∩ (A ∩ C ∩ D)) - a
  have hmb : 0 ≤ mb := sub_nonneg.mpr (r.mono
    (show X ⊆ F ∩ (A ∩ C ∩ D) by intro i h; simp only [X,mem_inter] at h ⊢; tauto)
    (Subset.trans inter_subset_left r.ds))
  have zacd : a+mb ≤ Z.acd := by
    unfold mb; rw [add_sub_cancel]
    exact r.mono inter_subset_right subacd
  let ma := mass y (F ∩ (B ∩ C ∩ D)) - a
  have hma : 0 ≤ ma := sub_nonneg.mpr (r.mono
    (show X ⊆ F ∩ (B ∩ C ∩ D) by intro i h; simp only [X,mem_inter] at h ⊢; tauto)
    (Subset.trans inter_subset_left r.ds))
  have zbcd : a+ma ≤ Z.bcd := by
    unfold ma; rw [add_sub_cancel]
    exact r.mono inter_subset_right subbcd
  have join {U V W : Finset I} (eq : U ∩ V = X) (sub : U ∪ V ⊆ W) (ws : W ⊆ S) :
      a+(mass y U-a)+(mass y V-a) ≤ mass y W := by
    have add : mass y (U ∪ V) + mass y (U ∩ V) = mass y U + mass y V := sum_union_inter
    rw [eq] at add
    change mass y (U ∪ V) + a = _ at add
    linarith only [add,r.mono sub ws]
  have zab : a+mc+md ≤ Z.ab := join
    (U := F ∩ (A ∩ B ∩ D)) (V := F ∩ (A ∩ B ∩ C))
    (by ext; simp only [X,mem_inter]; tauto)
    (by intro i h; simp only [mem_union,mem_inter] at h ⊢; tauto) subab
  have zac : a+mb+md ≤ Z.ac := join
    (U := F ∩ (A ∩ C ∩ D)) (V := F ∩ (A ∩ B ∩ C))
    (by ext; simp only [X,mem_inter]; tauto)
    (by intro i h; simp only [mem_union,mem_inter] at h ⊢; tauto) subac
  have zad : a+mb+mc ≤ Z.ad := join
    (U := F ∩ (A ∩ C ∩ D)) (V := F ∩ (A ∩ B ∩ D))
    (by ext; simp only [X,mem_inter]; tauto)
    (by intro i h; simp only [mem_union,mem_inter] at h ⊢; tauto) subad
  have zbc : a+ma+md ≤ Z.bc := join
    (U := F ∩ (B ∩ C ∩ D)) (V := F ∩ (A ∩ B ∩ C))
    (by ext; simp only [X,mem_inter]; tauto)
    (by intro i h; simp only [mem_union,mem_inter] at h ⊢; tauto) subbc
  have zbd : a+ma+mc ≤ Z.bd := join
    (U := F ∩ (B ∩ C ∩ D)) (V := F ∩ (A ∩ B ∩ D))
    (by ext; simp only [X,mem_inter]; tauto)
    (by intro i h; simp only [mem_union,mem_inter] at h ⊢; tauto) subbd
  have zcd : a+ma+mb ≤ Z.cd := join
    (U := F ∩ (B ∩ C ∩ D)) (V := F ∩ (A ∩ C ∩ D))
    (by ext; simp only [X,mem_inter]; tauto)
    (by intro i h; simp only [mem_union,mem_inter] at h ⊢; tauto) subcd
  have ab : a ≤ b := by change a ≤ Z.ab; linarith only [zab,hmc,hmd]
  have total : ma+mb+mc+md = w-a := by
    unfold ma mb mc md w a
    linarith only [triple_total y F A B C D]
  have subH : Quad.Below (Quad.tripleModel a ma mb mc md) Z :=
    ⟨zab,zac,zad,zbc,zbd,zcd,zabc,zabd,zacd,zbcd,hi⟩
  have subP : Quad.Below (Quad.pairModel a b) Z := by
    constructor
    · exact le_rfl
    · change a ≤ Z.ac; linarith only [zac,hmb,hmd]
    · change a ≤ Z.ad; linarith only [zad,hmb,hmc]
    · change a ≤ Z.bc; linarith only [zbc,hma,hmd]
    · change a ≤ Z.bd; linarith only [zbd,hma,hmc]
    · change a ≤ Z.cd; linarith only [zcd,hma,hmb]
    · change a ≤ Z.abc; linarith only [zabc,hmd]
    · change a ≤ Z.abd; linarith only [zabd,hmc]
    · change a ≤ Z.acd; linarith only [zacd,hmb]
    · change a ≤ Z.bcd; linarith only [zbcd,hma]
    · exact hi
  have eq : Z.cap = unions y A B C D := cap_intersections _ _ _ _ _ ta.2.2.2 tb.2.2.2 tc.2.2.2 td.2.2.2
  have valid : Z.cap.Valid := eq.symm ▸ valid_unions r.pos ta.2.1 tb.2.1 tc.2.1 td.2.1 ta.2.2.1 tb.2.2.1 tc.2.2.1
  have upper := show a+(ma+mb+mc+md) ≤ 1 by linarith only [total,hw]
  have leH := (Quad.triple_eval ha hma hmb hmc hmd upper).trans
    (Quad.monotone _ _ subH (Quad.triple_valid ha hma hmb hmc hmd upper) valid)
  have leP := Quad.monotone _ _ subP (Quad.pair_valid ha ab hb) valid
  rw [Quad.pair_eval] at leP
  rw [total] at leH
  rw [four_exact r.pos ta.2.1 tb.2.1 tc.2.1 td.2.1 ta.2.2.1 tb.2.2.1 tc.2.2.1 td.2.2.1,← eq]
  exact ⟨ab,mul_le_mul_of_nonneg_left leH (r.pos _ (r.ds r.fd)).le,
    mul_le_mul_of_nonneg_left leP (r.pos _ (r.ds r.fd)).le⟩

end
end MWISTMLST.Upgrade.Leaf.PieceRace
