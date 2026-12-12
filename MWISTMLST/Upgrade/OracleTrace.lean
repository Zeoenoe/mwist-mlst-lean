module

public import MWISTMLST.Upgrade.OracleEncoding
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

theorem prefix_feasible (A : TreeOracle G) (hn : 2 ≤ Fintype.card V) (w : V → ℝ)
    (k : ℕ) {x : Sym2 V → ℝ} (hx : InSTPoly G x) : InSTPoly G (fwRun A w k x) := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    let T := A.solve (gradient G w x (approximate (Fintype.card V)))
    have ht : T ∈ trees G := A.valid _
    obtain ⟨_,_,lo,hi⟩ := fw_constants hn ht
    rw [fwRun]
    split
    · exact hx
    · exact ih (move_feasible hx ht lo hi)

/-- Every prefix, not just the stationary output, defines short integer
costs up to a single positive scaling of the tree objective. -/
theorem prefix_width (A : TreeOracle G) (hn : 2 ≤ Fintype.card V) (w : V → ℕ)
    {W : ℕ} (hw : ∀ v, w v ≤ 2^W) (pos : 0 < ∑ v, w v)
    {k : ℕ} (hk : k ≤ fwFuel (Fintype.card V) (edges G).card) :
    let n := Fintype.card V
    let K := slopeWidth n (edges G).card
    let a := fun v => (w v:ℝ)/(∑ i, w i:ℕ)
    let x := fwRun A a k (chi (A.solve (fun _ => 0)))
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(n+W+K*n) ∧
      ∀ e, ∃ b : ℕ, b ≤ 2^(n + scoreWidth n W K) ∧
        gradient G a x (approximate n) e = (b:ℝ)/D := by
  let a := fun v => (w v:ℝ)/(∑ i, w i:ℕ)
  have hx := prefix_feasible A hn a k (chi_inSTPoly (A.valid (fun _ => 0)))
  obtain ⟨pd,bd,grid⟩ := start_grid A a hn k (A.solve (fun _ => 0))
  exact oracle_width hn hx pd grid
    (bd.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)) w hw pos

/-- All answers ever added to the rational LP pin list have a single
short common denominator, including entries fixed in early subproblems. -/
theorem all_pins (hc : G.Connected) (alg : CoordinateSolver (Sym2 V)) {l : LPCall V}
    (hl : ValueOracle G l) (x : Sym2 V → ℚ) (hx : InSTPoly G (liftQ x))
    {d : ℕ} (hd : 0 < d) (hg : unitGrid (liftQ x) d)
    (bd : d.size ≤ fwWidth (Fintype.card V) (edges G).card) :
    let answers := ratFreeze (l x) (edges G).toList []
    answers.length = (edges G).card ∧
      ∃ D : ℕ, 0 < D ∧ D.size ≤ pointWidth (Fintype.card V) (edges G).card ∧
        ∀ j ∈ answers, ∃ a : ℕ, a ≤ D ∧ j.2 = (a:ℚ)/D := by
  classical
  let z := coordPoint G alg (liftQ x)
  obtain ⟨D,p,b,rep⟩ := lp_output_width hc hd hg hx alg
  have rat (e) : ∃ c : ℚ, z e = c := by
    obtain ⟨a,_,ha⟩ := rep e
    exact ⟨a/(D:ℚ),by push_cast; exact ha⟩
  have start : pinned (coordDomain G x) [] = coordDomain G x := by ext; simp [pinned]
  have c : IsCompact (coordDomain G x) := by
    have eq : coordDomain G x = degreeSlice G (liftQ x) := by
      ext; exact and_congr_left' ⟨poly_of_rootedLP hc,rootedLP_of_poly⟩
    have cp : IsCompact {a | InSTPoly G a} := by
      rw [inSTPoly_eq_convexHull]; exact ((trees G).image chi).finite_toSet.isCompact_convexHull ℝ
    have closed : IsClosed {a | excess G a = excess G (liftQ x)} := by
      apply isClosed_eq _ continuous_const
      unfold excess; fun_prop
    rw [eq]; exact cp.inter_right closed
  have val := freeze_correct alg hl x (edges G).toList [] (liftQ x)
    (by rw [start]; exact ⟨rootedLP_of_poly hx,rfl⟩) (by rw [start]; exact c)
    z (by rw [start]; rfl) rat
  refine ⟨by simp [freeze_size],D,p,b.trans (Nat.add_le_add_right bd _),?_⟩
  intro j hj
  obtain ⟨a,le,he⟩ := rep j.1
  refine ⟨a,le,?_⟩
  have hj' : (j.2:ℝ) = (a:ℝ)/D := (val.2 j hj).symm.trans he
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact hj'

end
end MWISTMLST.Upgrade.Internal
