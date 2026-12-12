module

public import MWISTMLST.Upgrade.WidthBudget
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Matrix Sym2

/-- Fixed-width bit-cost model. Doubling and addition are modulo 2^w;
a pass reads one multiplier bit, doubles the previous residue and, when
needed, adds the multiplicand. Each w-bit addition is charged w. -/
def binaryMul (w : ℕ) (x : ZMod (2^w)) : ℕ → ℕ → ZMod (2^w) × ℕ
  | 0,_ => (0,0)
  | k+1,y =>
    let p := binaryMul w x k (y/2)
    let z := p.1+p.1
    if y%2 = 0 then (z,p.2+(w+1)) else (z+x,p.2+(2*w+1))

theorem binaryMul_spec (w : ℕ) (x : ZMod (2^w)) (k y : ℕ) (h : y < 2^k) :
    (binaryMul w x k y).1 = x*y ∧ (binaryMul w x k y).2 ≤ k*(2*w+1) := by
  induction k generalizing y with
  | zero =>
    have : y = 0 := by simp at h; omega
    simp [binaryMul,this]
  | succ k ih =>
    rw [pow_succ] at h
    obtain ⟨val,cost⟩ := ih (y/2) (by omega)
    rw [binaryMul,Nat.succ_mul k (2*w+1)]
    split
    next even =>
      have he : (y:ZMod (2^w)) = (y/2:ℕ) + ((y/2:ℕ):ZMod (2^w)) := by
        simpa only [Nat.cast_add] using congrArg (fun z : ℕ => (z : ZMod (2^w))) (by omega : y = y/2 + y/2)
      refine ⟨?_,Nat.add_le_add cost (by omega)⟩
      dsimp only
      rw [val,he,mul_add]
    next odd =>
      have he : (y:ZMod (2^w)) = (y/2:ℕ) + ((y/2:ℕ):ZMod (2^w)) + 1 := by
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun z : ℕ => (z : ZMod (2^w))) (by omega : y = y/2 + y/2 + 1)
      refine ⟨?_,Nat.add_le_add_right cost _⟩
      dsimp only
      rw [val,he,mul_add,mul_add,mul_one]

def gateBits (w : ℕ) := (w+1)*(2*w+1)

theorem residue_product (w : ℕ) (x y : ZMod (2^w)) :
    (binaryMul w x w y.val).1 = x*y ∧ (binaryMul w x w y.val).2 ≤ gateBits w := by
  obtain ⟨h,b⟩ := binaryMul_spec w x w y.val (Nat.size_le.mp (mod_width w y))
  rw [ZMod.natCast_zmod_val] at h
  exact ⟨h,b.trans (Nat.mul_le_mul_right _ (Nat.le_succ w))⟩

/-- Cost of an individual matrix entry is counted at the same word
width as the determinant circuit. The diagonal product contributes one
multiplication, followed by one dot product per entry. -/
def matrixGates (n : ℕ) := n*(n*n)+n*n*(2*(n*n)+1)
def detBudget (n w : ℕ) := (matrixGates n + birdGates n)*gateBits w

def laplaceGates (n cols : ℕ) := n*cols + n*n*(2*cols+1)

theorem pair_card {V : Type*} [Fintype V] :
    Fintype.card (Sym2 V) ≤ Fintype.card V * Fintype.card V := by
  rw [← Fintype.card_prod]
  exact Fintype.card_le_of_surjective (fun p : V × V => s(p.1,p.2))
    (by intro e; induction e using Sym2.inductionOn with | _ u v => exact ⟨(u,v),rfl⟩)

theorem gate_mono {x y : ℕ} (h : x ≤ y) : gateBits x ≤ gateBits y := by
  unfold gateBits; gcongr

theorem mass_gate_bound {V : Type*} [Fintype V] [LinearOrder V]
    {G H : SimpleGraph V} [DecidableRel H.Adj] (sub : H ≤ G) (r : V)
    (a : Grid V) (ha : a.bits ≤ scanWidth (Fintype.card V) (edges H).card)
    (F D : Finset (Sym2 V)) (hf : F ⊆ edges H) :
    let n := Fintype.card V
    let m := (edges G).card
    let w := massWidth n (edges H).card a.bits F.card
    (laplaceGates (n-1) (Fintype.card (Sym2 V)) + (massQuery H r a.num a.bits F D).2) *
        gateBits w ≤ detBudget n (blockWidth n m*(m+1)) := by
  obtain ⟨width,_,cost⟩ := query_width sub r a ha F D hf
  refine Nat.mul_le_mul (Nat.add_le_add ?_ cost) (gate_mono width)
  have h := pair_card (V := V)
  unfold laplaceGates matrixGates
  gcongr <;> omega

end
end MWISTMLST.Upgrade.Internal
