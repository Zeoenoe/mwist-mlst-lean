module

public import MWISTMLST.Upgrade.FourCross
import Mathlib.Tactic

/-! Inclusion-exclusion for four targets. A divided difference of the
reciprocal turns a change in joint masses into a linear expression. -/

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
noncomputable section

structure Quad where
  ab : ℝ
  ac : ℝ
  ad : ℝ
  bc : ℝ
  bd : ℝ
  cd : ℝ
  abc : ℝ
  abd : ℝ
  acd : ℝ
  bcd : ℝ
  abcd : ℝ

namespace Quad

/-- Convert intersection masses to union masses. Each singleton has unit mass. -/
def cap (x : Quad) : Quad :=
  ⟨2-x.ab,
   2-x.ac,
   2-x.ad,
   2-x.bc,
   2-x.bd,
   2-x.cd,
   3-(x.ab + x.ac + x.bc)+x.abc,
   3-(x.ab + x.ad + x.bd)+x.abd,
   3-(x.ac + x.ad + x.cd)+x.acd,
   3-(x.bc + x.bd + x.cd)+x.bcd,
   4-(x.ab + x.ac + x.ad + x.bc + x.bd + x.cd)+
     (x.abc + x.abd + x.acd + x.bcd)-x.abcd⟩

def eval (x : Quad) :=
  (1/x.ab + 1/x.ac + 1/x.ad + 1/x.bc + 1/x.bd + 1/x.cd) -
  (1/x.abc + 1/x.abd + 1/x.acd + 1/x.bcd) + 1/x.abcd

structure Square (a b c d : ℝ) : Prop where
  pos : 0 < a
  ab : a ≤ b
  ac : a ≤ c
  bd : b ≤ d
  cd : c ≤ d
  sub : a+d ≤ b+c

structure Valid (u : Quad) : Prop where
  ab : Square u.ab u.abc u.abd u.abcd
  ac : Square u.ac u.abc u.acd u.abcd
  ad : Square u.ad u.abd u.acd u.abcd
  bc : Square u.bc u.abc u.bcd u.abcd
  bd : Square u.bd u.abd u.bcd u.abcd
  cd : Square u.cd u.acd u.bcd u.abcd

structure Below (x y : Quad) : Prop where
  ab : x.ab ≤ y.ab
  ac : x.ac ≤ y.ac
  ad : x.ad ≤ y.ad
  bc : x.bc ≤ y.bc
  bd : x.bd ≤ y.bd
  cd : x.cd ≤ y.cd
  abc : x.abc ≤ y.abc
  abd : x.abd ≤ y.abd
  acd : x.acd ≤ y.acd
  bcd : x.bcd ≤ y.bcd
  abcd : x.abcd ≤ y.abcd

theorem inv_square {a b c d : ℝ} (s : Square a b c d) :
    1/b + 1/c ≤ 1/a + 1/d := by
  obtain ⟨ha,ab,ac,bd,cd,h⟩ := s
  have x := grow_gate ha ab ac (le_refl (1:ℝ))
  simp only [one_mul] at x
  have y := one_div_le_one_div_of_le ((ha.trans_le ab).trans_le bd)
    (show d ≤ c+(b-a) by linarith)
  linarith

def sec (x y : ℝ) := (1/x)*(1/y)

theorem sec_square {a b c d e f g h : ℝ} (s : Square a b c d) (t : Square e f g h) :
    0 ≤ sec a e - sec b f - sec c g + sec d h := by
  have m := inv_square s
  have n := inv_square t
  obtain ⟨ha,ab,ac,bd,cd,_⟩ := s
  obtain ⟨he,ef,eg,fh,gh,_⟩ := t
  have left := mul_le_mul_of_nonneg_right m (show 0 ≤ 1/e by positivity)
  have right := mul_le_mul_of_nonneg_left n (show 0 ≤ 1/d from
    one_div_nonneg.mpr (ha.le.trans (ab.trans bd)))
  have cross1 := mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (ha.trans_le ab) bd))
    (sub_nonneg.mpr (one_div_le_one_div_of_le he ef))
  have cross2 := mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (ha.trans_le ac) cd))
    (sub_nonneg.mpr (one_div_le_one_div_of_le he eg))
  unfold sec; linarith only [left,right,cross1,cross2]

theorem sec_mono {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (ac : a ≤ c) (bd : b ≤ d) :
    0 ≤ sec a b - sec c d :=
  sub_nonneg.mpr (mul_le_mul (one_div_le_one_div_of_le ha ac)
    (one_div_le_one_div_of_le hb bd) (one_div_nonneg.mpr (hb.le.trans bd)) (by positivity))

theorem sec_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1/b - 1/a = (a-b)*sec a b := by unfold sec; field_simp

set_option maxHeartbeats 1600000 in
theorem monotone (x y : Quad) (le : Below x y) (u : Valid x.cap) (v : Valid y.cap) :
    x.cap.eval ≤ y.cap.eval := by
  have hab := u.ab.pos
  have kab := v.ab.pos
  have hac := u.ac.pos
  have kac := v.ac.pos
  have had := u.ad.pos
  have kad := v.ad.pos
  have hbc := u.bc.pos
  have kbc := v.bc.pos
  have hbd := u.bd.pos
  have kbd := v.bd.pos
  have hcd := u.cd.pos
  have kcd := v.cd.pos
  have habc := u.ab.pos.trans_le u.ab.ab
  have kabc := v.ab.pos.trans_le v.ab.ab
  have habd := u.ab.pos.trans_le u.ab.ac
  have kabd := v.ab.pos.trans_le v.ab.ac
  have hacd := u.ac.pos.trans_le u.ac.ac
  have kacd := v.ac.pos.trans_le v.ac.ac
  have hbcd := u.bc.pos.trans_le u.bc.ac
  have kbcd := v.bc.pos.trans_le v.bc.ac
  have habcd := u.ab.pos.trans_le (u.ab.ab.trans u.ab.bd)
  have kabcd := v.ab.pos.trans_le (v.ab.ab.trans v.ab.bd)
  have eab := mul_nonneg (sub_nonneg.mpr le.ab) (sec_square u.ab v.ab)
  have eac := mul_nonneg (sub_nonneg.mpr le.ac) (sec_square u.ac v.ac)
  have ead := mul_nonneg (sub_nonneg.mpr le.ad) (sec_square u.ad v.ad)
  have ebc := mul_nonneg (sub_nonneg.mpr le.bc) (sec_square u.bc v.bc)
  have ebd := mul_nonneg (sub_nonneg.mpr le.bd) (sec_square u.bd v.bd)
  have ecd := mul_nonneg (sub_nonneg.mpr le.cd) (sec_square u.cd v.cd)
  have eabc := mul_nonneg (sub_nonneg.mpr le.abc) (sec_mono habc kabc u.ab.bd v.ab.bd)
  have eabd := mul_nonneg (sub_nonneg.mpr le.abd) (sec_mono habd kabd u.ab.cd v.ab.cd)
  have eacd := mul_nonneg (sub_nonneg.mpr le.acd) (sec_mono hacd kacd u.ac.cd v.ac.cd)
  have ebcd := mul_nonneg (sub_nonneg.mpr le.bcd) (sec_mono hbcd kbcd u.bc.cd v.bc.cd)
  have eabcd := mul_nonneg (sub_nonneg.mpr le.abcd)
    (show 0 ≤ sec x.cap.abcd y.cap.abcd by unfold sec; positivity)
  have rab := sec_eq hab kab
  have rac := sec_eq hac kac
  have rad := sec_eq had kad
  have rbc := sec_eq hbc kbc
  have rbd := sec_eq hbd kbd
  have rcd := sec_eq hcd kcd
  have rabc := sec_eq habc kabc
  have rabd := sec_eq habd kabd
  have racd := sec_eq hacd kacd
  have rbcd := sec_eq hbcd kbcd
  have rabcd := sec_eq habcd kabcd
  unfold eval
  simp only [cap] at *
  linarith only [eab,eac,ead,ebc,ebd,ecd,eabc,eabd,eacd,ebcd,eabcd,
    rab,rac,rad,rbc,rbd,rcd,rabc,rabd,racd,rbcd,rabcd]

end Quad
end
end MWISTMLST.Upgrade.Leaf.PieceRace
