module

public import MWISTMLST.Upgrade.ExtremeBits
public import MWISTMLST.Upgrade.ScanCircuit
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

def fwWidth (n m : ℕ) := 1 + fwFuel n m * (800000*m*n^2)
def argumentWidth (n m : ℕ) := n + fwWidth n m + subdivisions n
def slopeWidth (n m : ℕ) :=
  argumentWidth n m + 1 + (3*argumentWidth n m+3)*subdivisions n
def pointWidth (n m : ℕ) := fwWidth n m + 2*(n*n)*(n*n)
def scanWidth (n m : ℕ) := scanFuel n m * scanDen n m
def blockWidth (n m : ℕ) := m + scanWidth n m*n + 1

theorem point_width (hc : G.Connected) (hn : 2 ≤ Fintype.card V) (A : TreeOracle G)
    (L : CoordinateSolver (Sym2 V)) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (norm : ∑ v, w v = 1) :
    let n := Fintype.card V
    let m := (edges G).card
    let x := fwRun A w (fwFuel n m) (chi (A.solve (fun _ => 0)))
    ∃ D : ℕ, 0 < D ∧ D.size ≤ pointWidth n m ∧ unitGrid (coordPoint G L x) D := by
  obtain ⟨pd,bd,grid⟩ := start_grid A w hn (fwFuel (Fintype.card V) (edges G).card)
    (A.solve (fun _ => 0))
  have hx := (fw_polynomial A hn hw norm (chi_inSTPoly (A.valid (fun _ => 0)))).1
  obtain ⟨D,pos,le,rep⟩ := lp_output_width hc pd grid hx L
  exact ⟨D,pos,le.trans (Nat.add_le_add_right bd _),rep⟩

theorem slope_width (hn : 2 ≤ Fintype.card V) {x : Sym2 V → ℝ}
    (hx : InSTPoly G x) {d : ℕ} (pd : 0 < d) (grid : unitGrid x d)
    (bd : d.size ≤ fwWidth (Fintype.card V) (edges G).card) (v : V) :
    let n := Fintype.card V
    let m := (edges G).card
    ∃ a b : ℕ, 0 < b ∧ a ≤ 2^slopeWidth n m ∧ b ≤ 2^slopeWidth n m ∧
      approximate n (excess G x v) = (a:ℝ)/b := by
  let n := Fintype.card V
  let m := (edges G).card
  let L := argumentWidth n m
  obtain ⟨a,h,rep⟩ := excess_grid hn hx pd grid v
  have da : a ≤ 2^L := by
    refine h.trans ((Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.size_le.mp bd).le).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have dd : d ≤ 2^L := by
    apply (Nat.size_le.mp bd).le.trans
    apply Nat.pow_le_pow_right (by decide)
    unfold L argumentWidth n m; omega
  have dk : subdivisions n ≤ 2^L :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  have bits := slopePair_bits da dd dk
  have pn : 0 < n := by unfold n; omega
  obtain ⟨pos,eq⟩ := slopePair_spec a pd (show 0 < subdivisions n by unfold subdivisions; positivity)
  exact ⟨_,_,pos,bits.1,bits.2,by rw [rep]; exact eq⟩

theorem scan_width_mono (n : ℕ) {h m : ℕ} (hm : h ≤ m) :
    scanWidth n h ≤ scanWidth n m := by
  unfold scanWidth scanFuel scanDen; gcongr

theorem query_width {H : SimpleGraph V} [DecidableRel H.Adj] (sub : H ≤ G) (r : V)
    (a : Grid V) (ha : a.bits ≤ scanWidth (Fintype.card V) (edges H).card)
    (F D : Finset (Sym2 V)) (hf : F ⊆ edges H) :
    let n := Fintype.card V
    let m := (edges G).card
    massWidth n (edges H).card a.bits F.card ≤ blockWidth n m*(m+1) ∧
    a.mass H r F D < 2^blockWidth n m ∧
    (massQuery H r a.num a.bits F D).2 ≤ birdGates n := by
  have card := card_le_card (subEdges sub)
  have sb := ha.trans (scan_width_mono _ card)
  refine ⟨(mass_width_bound H hf a.bits).trans ?_,?_,(massQuery_spec H r _ _ a.nb F D).2.trans ?_⟩
  · unfold blockWidth; gcongr
  · refine (massQuery_width H r _ _ a.nb F D).trans_le ?_
    unfold massBase blockBits blockWidth
    gcongr <;> omega
  · unfold birdGates; gcongr <;> omega

theorem scan_prefix {H : SimpleGraph V} [DecidableRel H.Adj] (r : V) (z : Sym2 V → ℚ)
    (τ : ℚ) {d : ℕ} (hd : 0 < d) (k : ℕ) (a : Grid V) :
    (scanGrid H r (fun e => (z e:ℝ)) (τ:ℝ) hd k a).bits ≤ a.bits+k*d := by
  induction k generalizing a with
  | zero => simp [scanGrid]
  | succ k ih =>
    rw [scanGrid]
    split
    · exact Nat.le_add_right ..
    · apply le_trans (ih _)
      change d+a.bits+k*d ≤ _
      rw [Nat.succ_mul]; omega

end
end MWISTMLST.Upgrade.Internal
