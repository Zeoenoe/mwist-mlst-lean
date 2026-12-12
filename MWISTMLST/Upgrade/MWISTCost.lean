module

public import MWISTMLST.Upgrade.RankAlgorithm
public import MWISTMLST.Upgrade.RunCertificate
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Polynomial
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

def inputUnits (G : SimpleGraph V) (u d : V → ℕ) :=
  Fintype.card V + (edges G).card + ∑ v, ((u v).size + (d v).size)

theorem input_bounds (G : SimpleGraph V) (u d : V → ℕ) :
    let s := inputUnits G u d
    Fintype.card V ≤ s ∧ (edges G).card ≤ s ∧
      (∀ v, u v ≤ 2^s) ∧ (∀ v, d v ≤ 2^s) := by
  have one (v : V) : (u v).size + (d v).size ≤ inputUnits G u d :=
    (single_le_sum (f := fun i => (u i).size + (d i).size) (fun i _ => Nat.zero_le _)
      (mem_univ v)).trans (Nat.le_add_left ..)
  refine ⟨by unfold inputUnits; omega,by unfold inputUnits; omega,?_,?_⟩
  · exact fun v => (Nat.size_le.mp ((Nat.le_add_right ..).trans (one v))).le
  · exact fun v => (Nat.size_le.mp ((Nat.le_add_left ..).trans (one v))).le

def rankPolynomial (p : Polynomial ℕ) : Polynomial ℕ := p + X*(X+2)*p

def rankTariff (c : Tariff) (m b : ℕ) : Tariff :=
  { c with init := c.init + m*(m+2)*b, step := c.step + m*(m+2)*b }

theorem rank_charges {s m b : ℕ} (hm : m ≤ s) (p : Polynomial ℕ) {c : Tariff}
    (h : PrimitiveBounds c (p.eval s)) (hb : b ≤ p.eval s) :
    PrimitiveBounds (rankTariff c m b) ((rankPolynomial p).eval s) := by
  have extra : m*(m+2)*b ≤ s*(s+2)*p.eval s := by gcongr
  simp [rankPolynomial]
  exact ⟨Nat.add_le_add h.setup extra,Nat.add_le_add h.fw extra,
    h.coordinate.trans (Nat.le_add_right ..),h.overhead.trans (Nat.le_add_right ..),
    h.matching.trans (Nat.le_add_right ..),h.branching.trans (Nat.le_add_right ..)⟩

/-- Rational input, no supplied spanning-tree optimizer. The rank primitive
returns the number of vertices minus the number of connected components.
The tariff c excludes rank scans, determinant gates and comparison gates. -/
theorem mwist_cost_certificate (hc : G.Connected) {l : LPCall V} (hl : ValueOracle G l)
    (r : V) (u d : V → ℕ) (hd : ∀ v, 0 < d v) (p : Polynomial ℕ)
    (c : Tariff) (b : ℕ) (h : PrimitiveBounds c (p.eval (inputUnits G u d)))
    (hb : b ≤ p.eval (inputUnits G u d)) :
    let n := Fintype.card V
    let m := (edges G).card
    let s := inputUnits G u d
    let w := clearWeights u d
    let a := fun v => (u v:ℝ)/d v
    let C := withCircuits (rankTariff c m b) n m (s+s*s)
    let tree := fun q => (rankTree (liftQ q) m (edges G)).1
    let out := wordRun G tree l r w (s+s*s)
    let run := paidMain G tree l r w C
    out = run.1 ∧ out ∈ trees G ∧ 7/10 * optInt G a ≤ internalWeight a out ∧
      run.2 ≤ (runtimePolynomial (rankPolynomial p+comparisonPolynomial)).eval s := by
  obtain ⟨hn,hm,hu,hb'⟩ := input_bounds G u d
  exact mwist_oracle_run hc (greedyOracle hc) hl r u d hd hn hm hu hb'
    (rankPolynomial p) _ (rank_charges hm p h hb)

end
end MWISTMLST.Upgrade.Internal
