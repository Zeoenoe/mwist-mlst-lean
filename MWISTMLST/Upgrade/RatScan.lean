module

public import MWISTMLST.Upgrade.RatFront
public import MWISTMLST.Upgrade.Pipeline
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

def ratFreq (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (a : Grid V)
    (e : Sym2 V) := (a.mass G r {e} ∅:ℚ) / a.mass G r ∅ ∅

def ratScan (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (z : Sym2 V → ℚ) (τ : ℚ) {d : ℕ} (hd : 0 < d) : ℕ → Grid V → Grid V
  | 0, a => a
  | k+1, a =>
    match (edges G).toList.find? (fun e => decide (τ < |ratFreq G r a e - z e|)) with
    | none => a
    | some e => ratScan G r z τ hd k (a.update hd e (decide (ratFreq G r a e < z e)))

theorem ratScan_cast (r : V) (z : Sym2 V → ℚ) (τ : ℚ) {d : ℕ}
    (hd : 0 < d) (k : ℕ) (a : Grid V) :
    ratScan G r z τ hd k a = scanGrid G r (liftQ z) (τ:ℝ) hd k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have eq (e) : (ratFreq G r a e:ℝ) = a.freq G r e := by
      simp [ratFreq,Grid.freq]
    have up (e) : (ratFreq G r a e < z e) ↔ a.freq G r e < liftQ z e := by
      rw [← eq]; exact (Rat.cast_lt (K := ℝ)).symm
    have cmp (e) : (τ < |ratFreq G r a e-z e|) ↔ (τ:ℝ) < |a.freq G r e-liftQ z e| := by
      rw [← eq]; unfold liftQ; norm_cast
    rw [ratScan,scanGrid]
    simp only [cmp,up,ih]
    cases (edges G).toList.find? (fun e => decide ((τ:ℝ) < |a.freq G r e - liftQ z e|)) <;> rfl

def ratOut (H : SimpleGraph V) [DecidableRel H.Adj] (r : V) (z : Sym2 V → ℚ) :=
  let n := Fintype.card V
  let m := (edges H).card
  have p : 0 < n := Fintype.card_pos_iff.mpr ⟨r⟩
  ratScan H r z (1/(n:ℚ)/100000/((m:ℚ)+1)) (show 0 < scanDen n m by unfold scanDen; positivity)
    (scanFuel n m) (Grid.one V)

theorem ratOut_eq (r : V) (z : Sym2 V → ℚ) :
    ratOut G r z = scanOut G r (liftQ z) := by
  unfold ratOut scanOut
  simp only [ratScan_cast,tolerance]
  push_cast
  rfl

end
end MWISTMLST.Upgrade.Internal
