module

public import MWISTMLST.Upgrade.LoopCost
public import MWISTMLST.Upgrade.RationalPipeline
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Classical
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

def tailFee (n m : ℕ) (c : Tariff) :=
  scanFuel n m * scanPrice m c + m * roundPrice m c

def totalFee (n m : ℕ) (c : Tariff) :=
  c.init + fwFuel n m * c.step + m*c.lp + tailFee n m c

theorem tail_mono (n : ℕ) {h m : ℕ} (hm : h ≤ m) (c : Tariff) :
    tailFee n h c ≤ tailFee n m c := by
  unfold tailFee scanFuel scanPrice roundPrice
  gcongr

def paidTail (H : SimpleGraph V) [DecidableRel H.Adj] (r : V)
    (y : Sym2 V → ℚ) (w : V → ℕ) (c : Tariff) :=
  let n := Fintype.card V
  let m := (edges H).card
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨r⟩
  let a := paidScan H r y (1/(n:ℚ)/100000/((m:ℚ)+1))
    (show 0 < scanDen n m by unfold scanDen; positivity) c (scanFuel n m) (Grid.one V)
  let p := paidRound H (a.1.mass H r) w c (edges H).toList ∅ ∅
  (p.1,a.2+p.2)

theorem paidTail_spec (H : SimpleGraph V) [DecidableRel H.Adj] (r : V)
    (y : Sym2 V → ℚ) (w : V → ℕ) (c : Tariff) :
    (paidTail H r y w c).1 =
      intRound H ((ratOut H r y).mass H r) w (edges H).toList ∅ ∅ ∧
    (paidTail H r y w c).2 ≤ tailFee (Fintype.card V) (edges H).card c := by
  let n := Fintype.card V
  let m := (edges H).card
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨r⟩
  have hd : 0 < scanDen n m := by unfold scanDen; positivity
  let τ := 1/(n:ℚ)/100000/((m:ℚ)+1)
  let p := paidScan H r y τ hd c (scanFuel n m) (Grid.one V)
  obtain ⟨ev,cs⟩ := paidScan_spec H r y τ hd c (scanFuel n m) (Grid.one V)
  obtain ⟨out,ct⟩ := paidRound_spec H (p.1.mass H r) w c (edges H).toList ∅ ∅
  rw [length_toList] at ct
  have e : p.1 = ratOut H r y := ev
  rw [e] at out
  refine ⟨?_,Nat.add_le_add cs ct.le⟩
  change (paidRound H (p.1.mass H r) w c (edges H).toList ∅ ∅).1 = _
  rw [e]; exact out

def paidMain (G : SimpleGraph V) (s : (Sym2 V → ℚ) → Finset (Sym2 V))
    (l : LPCall V) (r : V) (w : V → ℕ) (c : Tariff) :=
  let u := eligibleNat G w
  let t := ∑ v, u v
  if Fintype.card V ≤ 2 ∨ t = 0 then (s (fun _ => 0),c.init)
  else
    let x := paidFW (edges G) s (fun v => (u v:ℚ)/t) c (fwFuel (Fintype.card V) (edges G).card)
      (fun e => if e ∈ s (fun _ => 0) then 1 else 0)
    let answers := ratFreeze (l x.1) (edges G).toList []
    let y := fun e => ((answers.find? (fun j => decide (j.1 = e))).map Prod.snd).getD 0
    let H := positiveSupport G (liftQ y)
    let p := paidTail H r y u c
    (p.1,c.init+x.2+answers.length*c.lp+p.2)

theorem paidMain_spec (G : SimpleGraph V) (s : (Sym2 V → ℚ) → Finset (Sym2 V))
    (l : LPCall V) (r : V) (w : V → ℕ) (c : Tariff) :
    let p := paidMain G s l r w c
    p.1 = rationalRun G s l r w ∧ p.2 ≤ totalFee (Fintype.card V) (edges G).card c := by
  simp only [paidMain,rationalRun]
  split
  · exact ⟨rfl,by unfold totalFee; omega⟩
  · let u := eligibleNat G w
    let v := fun i => (u i:ℚ)/(∑ j, u j:ℕ)
    let k := fwFuel (Fintype.card V) (edges G).card
    let start := fun e => if e ∈ s (fun _ => 0) then (1:ℚ) else 0
    let x := paidFW (edges G) s v c k start
    let y := ratPoint (edges G) l x.1
    let H := positiveSupport G (liftQ y)
    have sub : (edges H).card ≤ (edges G).card :=
      card_le_card fun _ h => (edge_positive_iff.mp h).1
    obtain ⟨eq,cost⟩ := paidTail_spec H r y u c
    obtain ⟨ex,cx⟩ := paidFW_spec (edges G) s v c k start
    have hx : x.1 = ratStart (edges G) s v := ex
    constructor
    · change (paidTail H r y u c).1 = _
      rw [eq]
      unfold H y
      rw [hx]
    · rw [freeze_size,length_toList,List.length_nil,Nat.add_zero]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left cx _) _) (cost.trans (tail_mono _ sub c))

/-- Correctness and an operation bound on the same run. Tariffs are
parameters, not claims that an arbitrary oracle has unit bit cost. -/
theorem costed_ratio (hc : G.Connected) (A : TreeOracle G)
    {l : LPCall V} (hl : ValueOracle G l) (r : V) (w : V → ℕ) {d : ℝ} (hd : 0 < d)
    (c : Tariff) :
    let a := fun v => (w v:ℝ)/d
    let p := paidMain G (fun q => A.solve (liftQ q)) l r w c
    p.1 ∈ trees G ∧ 7/10 * optInt G a ≤ internalWeight a p.1 ∧
      p.2 ≤ totalFee (Fintype.card V) (edges G).card c := by
  obtain ⟨eq,cost⟩ := paidMain_spec G (fun q => A.solve (liftQ q)) l r w c
  obtain ⟨ht,b⟩ := rationalRun_ratio hc A hl r w hd
  exact ⟨eq.symm ▸ ht,by rw [eq]; exact b,cost⟩

end
end MWISTMLST.Upgrade.Internal
