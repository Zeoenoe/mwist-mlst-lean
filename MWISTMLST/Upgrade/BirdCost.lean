module

public import MWISTMLST.Upgrade.CompletionDet
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
import all Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Matrix
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Synchronous arithmetic circuit: the next matrix reads the stored
previous layer. Charge one gate per addition, negation and multiplication. -/
def layerSize (n : ℕ) : ℕ :=
  ∑ i : Fin n, ∑ _j : Fin n, (3*(Ioi i).card+3)

theorem layer_bound (n : ℕ) : layerSize n ≤ n*n*(3*n+3) := by
  unfold layerSize
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (3*n+3) := by
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _
      have h := card_le_univ (Ioi i)
      rw [Fintype.card_fin] at h; omega
    _ = _ := by simp [mul_assoc]

def layers (A : Matrix (Fin n) (Fin n) R) :
    ℕ → Matrix (Fin n) (Fin n) R × ℕ
  | 0 => (A,0)
  | t+1 =>
    let p := layers A t
    (BirdDet.Spec.stepEntry A p.1, p.2 + layerSize n)

theorem layers_spec (A : Matrix (Fin n) (Fin n) R) (t : ℕ) :
    (layers A t).1 = (BirdDet.Spec.stepEntry A)^[t] A ∧
    (layers A t).2 = t*layerSize n := by
  induction t with
  | zero => simp [layers]
  | succ k ih =>
    simp only [layers,Function.iterate_succ_apply',ih.1,ih.2,Nat.succ_mul,and_self]

def evalBird : {n : ℕ} → Matrix (Fin n) (Fin n) R → R × ℕ
  | 0, _ => (1,0)
  | k+1, A =>
    let p := layers A k
    ((-1:R)^k * p.1 0 0, p.2+k+2)

def birdGates (n : ℕ) := n*(n*n*(3*n+3))+n+2

theorem evalBird_spec (A : Matrix (Fin n) (Fin n) R) :
    (evalBird A).1 = A.det ∧ (evalBird A).2 ≤ birdGates n := by
  rw [BirdDet.birdDetSpec_eq_det]
  cases n with
  | zero => simp [evalBird,birdGates]
  | succ k =>
    rw [BirdDet.Spec.birdDetSpec_succ]
    simp only [evalBird,(layers_spec A k).1,(layers_spec A k).2,true_and]
    unfold birdGates
    have h := Nat.mul_le_mul (Nat.le_succ k) (layer_bound (k+1))
    exact Nat.add_le_add_right (Nat.add_le_add h (Nat.le_succ k)) _

def modBird {I : Type*} [Fintype I] (A : Matrix I I ℤ) (w : ℕ) : ℕ × ℕ :=
  let e := (Fintype.equivFin I).symm
  let C := (Int.castRingHom (ZMod (2^w))).mapMatrix (A.submatrix e e)
  let p := evalBird C
  (p.1.val,p.2)

theorem modBird_spec {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) {w z : ℕ} (h : A.det = (z:ℤ)) (lo : z < 2^w) :
    (modBird A w).1 = z ∧ (modBird A w).2 ≤ birdGates (Fintype.card I) := by
  let e := (Fintype.equivFin I).symm
  let f := Int.castRingHom (ZMod (2^w))
  obtain ⟨eq,cost⟩ := evalBird_spec (f.mapMatrix (A.submatrix e e))
  refine ⟨?_,cost⟩
  change (evalBird (f.mapMatrix (A.submatrix e e))).1.val = _
  rw [eq,← RingHom.map_det,det_submatrix_equiv_self,h,map_natCast]
  exact ZMod.val_natCast_of_lt lo

/-- All operands at stored layers fit, not just the output determinant. -/
theorem mod_width (w : ℕ) (a : ZMod (2^w)) : a.val.size ≤ w := by
  have h : 0 < (2:ℕ)^w := by positivity
  let _ : NeZero ((2:ℕ)^w) := ⟨h.ne'⟩
  exact Nat.size_le.mpr a.val_lt

end
end MWISTMLST.Upgrade.Internal
