module

public import MWISTMLST.Upgrade.FWStep
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x : Sym2 V → ℝ} {w : V → ℝ} {T : Finset (Sym2 V)}

def incidentCost (a : V → ℝ) (e : Sym2 V) : ℝ := ∑ v, if v ∈ e then a v else 0

def gradient (G : SimpleGraph V) (w : V → ℝ) (x : Sym2 V → ℝ) (f : ℝ → ℝ) :=
  incidentCost (fun v => w v * f (excess G x v))

theorem edge_accuracy (hn : 2 ≤ Fintype.card V) (hx : InSTPoly G x)
    (hw : ∀ v, 0 ≤ w v) (normal : ∑ v, w v = 1) (e : Sym2 V) :
    |gradient G w x (approximate (Fintype.card V)) e - gradient G w x slope e| ≤
      precision (Fintype.card V)/(8*Fintype.card V) := by
  let n := Fintype.card V
  have hn' : 0 < n := by unfold n; omega
  have pos : (0:ℝ) < n := by exact_mod_cast hn'
  unfold gradient incidentCost
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ v, w v * (precision n/(16*n)) := by
      apply sum_le_sum
      intro v _
      split
      · rw [← mul_sub,abs_mul,abs_of_nonneg (hw v)]
        obtain ⟨l,h⟩ := fw_box hn hx v
        exact mul_le_mul_of_nonneg_left (gradient_accuracy hn' l h) (hw v)
      · rw [sub_self,abs_zero]; exact mul_nonneg (hw v) (by unfold precision; positivity)
    _ ≤ precision n/(8*n) := by
      rw [← sum_mul,normal,one_mul]
      refine div_le_div_of_nonneg_left (by unfold precision; positivity) (by positivity) ?_
      linarith

theorem gap_as_weight (G : SimpleGraph V) (w : V → ℝ) (x : Sym2 V → ℝ)
    (T : Finset (Sym2 V)) (f : ℝ → ℝ) :
    fwGap G w x T f = (∑ e ∈ T, gradient G w x f e) -
      ∑ v, w v * f (excess G x v) * (1+excess G x v) := by
  unfold fwGap gradient incidentCost
  rw [sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  unfold degree incident; ring

structure TreeOracle (G : SimpleGraph V) where
  solve : (Sym2 V → ℝ) → Finset (Sym2 V)
  valid : ∀ c, solve c ∈ trees G
  best : ∀ c, ∀ T ∈ trees G, (∑ e ∈ T, c e) ≤ ∑ e ∈ solve c, c e

def fwFuel (n m : ℕ) := 32*m*n*(100000*n)^2 + 1
def fwRate (G : SimpleGraph V) := precision (Fintype.card V) / (2*curvature G)

def fwRun (A : TreeOracle G) (w : V → ℝ) : ℕ → (Sym2 V → ℝ) → (Sym2 V → ℝ)
  | 0, x => x
  | k+1, x =>
    let n := Fintype.card V
    let T := A.solve (gradient G w x (approximate n))
    if fwGap G w x T (approximate n) ≤ 3*precision n/4 then x
    else fwRun A w k (fwMove x T (fwRate G))

theorem fw_constants (hn : 2 ≤ Fintype.card V) (ht : T ∈ trees G) :
    0 < curvature G ∧ 0 < precision (Fintype.card V) ∧
    0 ≤ fwRate G ∧ fwRate G ≤ 1 := by
  have h : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have b : 1 ≤ curvature G := by nlinarith [fw_curve hn ht]
  have p : 0 < precision (Fintype.card V) := by unfold precision; positivity
  refine ⟨by linarith,p,div_nonneg p.le (by linarith),?_⟩
  apply (div_le_one (by linarith : 0 < 2*curvature G)).mpr
  have k : 1/(Fintype.card V:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  unfold precision; linarith

theorem fw_gain (hn : 2 ≤ Fintype.card V) (hx : InSTPoly G x)
    (hw : ∀ v, 0 ≤ w v) (normal : ∑ v, w v = 1) (ht : T ∈ trees G)
    (go : ¬fwGap G w x T (approximate (Fintype.card V)) ≤ 3*precision (Fintype.card V)/4) :
    fwObjective G w x + precision (Fintype.card V)^2/(8*curvature G) ≤
      fwObjective G w (fwMove x T (fwRate G)) := by
  obtain ⟨hc,_,lo,hi⟩ := fw_constants hn ht
  have h : precision (Fintype.card V)/2 ≤ fwGap G w x T slope := by
    linarith [(abs_le.mp (fw_error hn hx hw normal ht)).2]
  have id : fwRate G * (precision (Fintype.card V)/2) - curvature G * fwRate G^2/2 =
      precision (Fintype.card V)^2/(8*curvature G) := by
    unfold fwRate; field_simp; ring
  linarith only [fw_progress hn hx hw normal ht lo hi,id,mul_le_mul_of_nonneg_left h lo]

theorem fw_run_spec (A : TreeOracle G) (hn : 2 ≤ Fintype.card V)
    (hw : ∀ v, 0 ≤ w v) (normal : ∑ v, w v = 1)
    (k : ℕ) (hx : InSTPoly G x)
    (fuel : 1 < fwObjective G w x + k*(precision (Fintype.card V)^2/(8*curvature G))) :
    InSTPoly G (fwRun A w k x) ∧
      Stationary G w (excess G (fwRun A w k x)) (precision (Fintype.card V)) := by
  induction k generalizing x with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero] at fuel
    exact (not_lt_of_ge (fw_range hn hx hw normal).2 fuel).elim
  | succ k ih =>
    let n := Fintype.card V
    let c := gradient G w x (approximate n)
    let S := A.solve c
    have hs : S ∈ trees G := A.valid c
    rw [fwRun]
    split
    next stop =>
      refine ⟨hx,?_⟩
      intro U hu
      have best : fwGap G w x U (approximate n) ≤ fwGap G w x S (approximate n) := by
        rw [gap_as_weight,gap_as_weight]
        exact sub_le_sub (A.best c U hu) le_rfl
      have err := (abs_le.mp (fw_error hn hx hw normal hu)).1
      change fwGap G w x U slope ≤ precision n
      change fwGap G w x S (approximate n) ≤ 3*precision n/4 at stop
      unfold n at *
      linarith only [err,best,stop]
    next go =>
      obtain ⟨_,_,lo,hi⟩ := fw_constants hn hs
      apply ih (move_feasible hx hs lo hi)
      rw [Nat.cast_succ] at fuel
      linarith only [fuel,fw_gain hn hx hw normal hs go]

theorem fw_polynomial (A : TreeOracle G) (hn : 2 ≤ Fintype.card V)
    (hw : ∀ v, 0 ≤ w v) (normal : ∑ v, w v = 1) (hx : InSTPoly G x) :
    let z := fwRun A w (fwFuel (Fintype.card V) (edges G).card) x
    InSTPoly G z ∧ Stationary G w (excess G z) (precision (Fintype.card V)) := by
  apply fw_run_spec A hn hw normal _ hx
  obtain ⟨hc,hp,_⟩ := fw_constants hn (A.valid (fun _ => 0))
  have pos : (0:ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hm : (0:ℝ) < (edges G).card := by
    unfold curvature at hc
    by_contra! h
    nlinarith
  have id : (fwFuel (Fintype.card V) (edges G).card:ℝ) *
      (precision (Fintype.card V)^2/(8*curvature G)) =
      1 + precision (Fintype.card V)^2/(8*curvature G) := by
    unfold fwFuel precision curvature
    push_cast; field_simp; ring
  rw [id]
  have hi : 0 < precision (Fintype.card V)^2/(8*curvature G) := by positivity
  linarith only [hi,(fw_range hn hx hw normal).1]

end
end MWISTMLST.Upgrade.Internal
