module

public import MWISTMLST.Upgrade.FWEncoding
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def liftQ {I : Type*} (q : I → ℚ) (i : I) : ℝ := q i

def ratExcess (E : Finset (Sym2 V)) (x : Sym2 V → ℚ) (v : V) : ℚ :=
  (∑ e ∈ incident E v, x e)-1

def ratScore (E : Finset (Sym2 V)) (w : V → ℚ) (x : Sym2 V → ℚ) (v : V) :=
  w v * approxSlope (subdivisions (Fintype.card V)) (ratExcess E x v)

def ratGradient (E : Finset (Sym2 V)) (w : V → ℚ) (x : Sym2 V → ℚ) (e : Sym2 V) :=
  ∑ v, if v ∈ e then ratScore E w x v else 0

def ratGap (E : Finset (Sym2 V)) (w : V → ℚ) (x : Sym2 V → ℚ) (T : Finset (Sym2 V)) :=
  ∑ v, ratScore E w x v * ((degree T v:ℚ)-1-ratExcess E x v)

def ratMove (E : Finset (Sym2 V)) (x : Sym2 V → ℚ) (T : Finset (Sym2 V)) (e : Sym2 V) :=
  let γ := 1/(800000*(E.card:ℚ)*(Fintype.card V)^2)
  (1-γ)*x e + γ*(if e ∈ T then 1 else 0)

def ratFW (E : Finset (Sym2 V)) (solve : (Sym2 V → ℚ) → Finset (Sym2 V))
    (w : V → ℚ) : ℕ → (Sym2 V → ℚ) → (Sym2 V → ℚ)
  | 0, x => x
  | k+1, x =>
    let T := solve (ratGradient E w x)
    if ratGap E w x T ≤ 3*(1/(Fintype.card V:ℚ)/100000)/4 then x
    else ratFW E solve w k (ratMove E x T)

theorem ratScore_cast (G : SimpleGraph V) (w : V → ℚ) (x : Sym2 V → ℚ) (v : V) :
    (ratScore (edges G) w x v:ℝ) =
      liftQ w v * approximate (Fintype.card V) (excess G (liftQ x) v) := by
  unfold ratScore approximate ratExcess excess liftQ
  rw [Rat.cast_mul,approxSlope_rat]; push_cast; rfl

theorem ratFW_cast (A : TreeOracle G) (w : V → ℚ) (k : ℕ) (x : Sym2 V → ℚ) :
    liftQ (ratFW (edges G) (fun c => A.solve (liftQ c)) w k x) =
      fwRun A (liftQ w) k (liftQ x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have gr : liftQ (ratGradient (edges G) w x) =
        gradient G (liftQ w) (liftQ x) (approximate (Fintype.card V)) := by
      funext e
      change ((∑ v, if v ∈ e then ratScore (edges G) w x v else 0:ℚ):ℝ) = _
      rw [Rat.cast_sum]
      exact sum_congr rfl fun v _ => by split <;> simp [ratScore_cast]
    have gap (T) : (ratGap (edges G) w x T:ℝ) =
        fwGap G (liftQ w) (liftQ x) T (approximate (Fintype.card V)) := by
      unfold ratGap fwGap
      rw [Rat.cast_sum]
      apply sum_congr rfl; intro v _
      rw [Rat.cast_mul,ratScore_cast]
      unfold ratExcess excess liftQ
      push_cast
      ring
    have step (T) : liftQ (ratMove (edges G) x T) = fwMove (liftQ x) T (fwRate G) := by
      funext e
      rw [rate_denom]
      simp only [liftQ,ratMove,fwMove,fwDen,Pi.add_apply,Pi.smul_apply,smul_eq_mul,chi]
      split <;> push_cast <;> rfl
    rw [ratFW,fwRun]
    simp only [gr]
    split
    next stop =>
      have st := (Rat.cast_le (K := ℝ)).mpr stop
      rw [gap] at st
      push_cast at st
      unfold precision
      rw [ite_eq_left st]
    next go =>
      rw [ih,step,ite_eq_right]
      intro h
      apply go
      apply (Rat.cast_le (K := ℝ)).mp
      rw [gap]
      push_cast
      exact h

end
end MWISTMLST.Upgrade.Internal
