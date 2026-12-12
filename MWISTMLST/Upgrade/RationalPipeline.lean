module

public import MWISTMLST.Upgrade.RatCoordinates
public import MWISTMLST.Upgrade.RatScan
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Classical
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

abbrev LPCall (V : Type*) :=
  (Sym2 V → ℚ) → List (Sym2 V × ℚ) → Sym2 V → ℚ

/-- Existence of a consistent answer table. The implementation cost of
linear programming is a separate primitive in the cost theorem. -/
theorem valueOracle_exists (G : SimpleGraph V) : ∃ l : LPCall V, ValueOracle G l := by
  let good := fun (x : Sym2 V → ℚ) p (e : Sym2 V) (c : ℚ) =>
    ∃ z ∈ pinned (coordDomain G x) p, (∀ y ∈ pinned (coordDomain G x) p, y e ≤ z e) ∧ z e = c
  let l : LPCall V := fun x p e => if h : ∃ c, good x p e c then h.choose else 0
  refine ⟨l,?_⟩
  rintro x p e z hz hmax ⟨c,hc⟩
  have h : ∃ t, good x p e t := ⟨c,z,hz,hmax,hc⟩
  obtain ⟨y,hy,best,eq⟩ := h.choose_spec
  simp only [l,dite_eq_left h]
  exact eq.symm.trans (le_antisymm (hmax y hy) (best z hz))

theorem treeOracle_exists (hc : G.Connected) : Nonempty (TreeOracle G) := by
  have h (c : Sym2 V → ℝ) :=
    (trees G).exists_max_image (fun T => ∑ e ∈ T, c e) (trees_nonempty hc)
  exact ⟨fun c => (h c).choose,fun c => (h c).choose_spec.1,fun c => (h c).choose_spec.2⟩

def ratStart (E : Finset (Sym2 V)) (s : (Sym2 V → ℚ) → Finset (Sym2 V))
    (w : V → ℚ) :=
  ratFW E s w (fwFuel (Fintype.card V) E.card)
    (fun e => if e ∈ s (fun _ => 0) then 1 else 0)

theorem ratStart_eq (A : TreeOracle G) (w : V → ℚ) :
    liftQ (ratStart (edges G) (fun c => A.solve (liftQ c)) w) = scalePoint A (liftQ w) := by
  have zero : liftQ (fun _ : Sym2 V => 0) = fun _ => 0 := by ext; simp [liftQ]
  unfold ratStart scalePoint
  simp only [ratFW_cast,zero]
  congr 1
  funext e; simp [liftQ,chi]; split <;> norm_num

def rationalRun (G : SimpleGraph V) (s : (Sym2 V → ℚ) → Finset (Sym2 V))
    (l : LPCall V) (r : V) (w : V → ℕ) :=
  let u := eligibleNat G w
  let t := ∑ v, u v
  if Fintype.card V ≤ 2 ∨ t = 0 then s (fun _ => 0)
  else
    let x := ratStart (edges G) s (fun v => (u v:ℚ)/t)
    let y := ratPoint (edges G) l x
    let H := positiveSupport G (liftQ y)
    intRound H ((ratOut H r y).mass H r) u (edges H).toList ∅ ∅

theorem ratStart_poly (A : TreeOracle G) (hn : 2 ≤ Fintype.card V) (u : V → ℕ)
    (ht : (∑ v, u v) ≠ 0) :
    let w := fun v => (u v:ℚ)/(∑ v, u v:ℕ)
    InSTPoly G (liftQ (ratStart (edges G) (fun c => A.solve (liftQ c)) w)) := by
  intro w
  rw [ratStart_eq]
  have hw : ∀ v, 0 ≤ liftQ w v := by intro v; unfold liftQ w; positivity
  have normal : ∑ v, liftQ w v = 1 := by
    unfold liftQ w; simp only [Rat.cast_div,Rat.cast_natCast,← Finset.sum_div,← Nat.cast_sum]
    exact div_self (by exact_mod_cast ht)
  exact (fw_polynomial A hn hw normal (chi_inSTPoly (A.valid (fun _ => 0)))).1

theorem rationalRun_eq (hc : G.Connected) (A : TreeOracle G)
    (L : CoordinateSolver (Sym2 V)) {l : LPCall V} (hl : ValueOracle G l) (r : V) (w : V → ℕ) :
    rationalRun G (fun c => A.solve (liftQ c)) l r w = pipeline A L r w := by
  let u := eligibleNat G w
  let t := ∑ v, u v
  let a := fun v => (u v:ℚ)/t
  let x := ratStart (edges G) (fun c => A.solve (liftQ c)) a
  have aw : liftQ a = fun v => (u v:ℝ)/t := by ext; simp [liftQ,a]
  simp only [rationalRun,pipeline]
  split
  next =>
    rw [show liftQ (fun _ : Sym2 V => 0) = fun _ => 0 by ext; simp [liftQ]]
  next h =>
    have hn : 2 ≤ Fintype.card V := by omega
    have hx : InSTPoly G (liftQ x) := ratStart_poly A hn u (fun e => h (.inr e))
    obtain ⟨pd,_,grid⟩ := start_grid A (liftQ a) hn
      (fwFuel (Fintype.card V) (edges G).card) (A.solve (fun _ => 0))
    have hg : unitGrid (liftQ x) (fwDen G ^ fwFuel (Fintype.card V) (edges G).card) := by unfold x; rw [ratStart_eq]; exact grid
    have eq := rational_point hc L hl x hx pd hg
    have xeq : liftQ x = scalePoint A (fun v => (u v:ℝ)/t) := by
      unfold x; rw [ratStart_eq,aw]
    rw [xeq] at eq
    simp only [ratOut_eq]
    change circuitRound (positiveSupport G (liftQ (ratPoint (edges G) l x)))
      r (liftQ (ratPoint (edges G) l x)) u = _
    rw [eq]

theorem rationalRun_ratio (hc : G.Connected) (A : TreeOracle G)
    {l : LPCall V} (hl : ValueOracle G l) (r : V) (w : V → ℕ) {d : ℝ} (hd : 0 < d) :
    let a := fun v => (w v:ℝ)/d
    let U := rationalRun G (fun c => A.solve (liftQ c)) l r w
    U ∈ trees G ∧ 7/10 * optInt G a ≤ internalWeight a U := by
  obtain ⟨L⟩ := coordinate_exists (Sym2 V)
  rw [rationalRun_eq hc A L hl]
  exact pipeline_ratio hc A L r w hd

end
end MWISTMLST.Upgrade.Internal
