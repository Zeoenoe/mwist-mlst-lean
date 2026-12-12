module

public import MWISTMLST.Upgrade.ReachableQueries
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Polynomial
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

/-- Costs left to the primitive implementation. In particular, the FW
tariff includes the maximum-weight tree oracle and the LP tariff includes
one rational optimum-value call. Matrix work and the fixed-width leaf
comparison are *added* below, not postulated in these bounds. -/
structure PrimitiveBounds (c : Tariff) (b : ℕ) : Prop where
  setup : c.init ≤ b
  fw : c.step ≤ b
  coordinate : c.lp ≤ b
  overhead : c.query ≤ b
  matching : c.scan ≤ b
  branching : c.decision ≤ b

def withCircuits (c : Tariff) (n m W : ℕ) : Tariff :=
  { c with
    query := c.query + detBudget n (blockWidth n m * (m+1))
    decision := c.decision + decisionBudget n m (crossWidth n m W (blockWidth n m)) }

theorem charges_compose {n m s : ℕ} (hn : n ≤ s) (hm : m ≤ s)
    (p : Polynomial ℕ) {c : Tariff} (h : PrimitiveBounds c (p.eval s)) :
    totalFee n m (withCircuits c n m (s+s*s)) ≤
      (runtimePolynomial (p+comparisonPolynomial)).eval s := by
  apply le_trans _ (fee_polynomial (p+comparisonPolynomial) hn hm)
  have hi := h.setup.trans (Nat.le_add_right _ (comparisonPolynomial.eval s))
  have hf := h.fw.trans (Nat.le_add_right _ (comparisonPolynomial.eval s))
  have hl := h.coordinate.trans (Nat.le_add_right _ (comparisonPolynomial.eval s))
  have hq := h.overhead.trans (Nat.le_add_right _ (comparisonPolynomial.eval s))
  have hs := h.matching.trans (Nat.le_add_right _ (comparisonPolynomial.eval s))
  have hd := Nat.add_le_add h.branching (comparison_bound hn hm)
  simp only [totalFee,tailFee,scanPrice,roundPrice,withCircuits,fullTariff,eval_add]
  gcongr

/-- The tree, approximation and operation bound refer to one run.
Correctness needs only solver specifications; the charge inequality
also needs bounds on the external primitives. -/
theorem mwist_oracle_run (hc : G.Connected) (A : TreeOracle G)
    {l : LPCall V} (hl : ValueOracle G l) (r : V)
    (u d : V → ℕ) (hd : ∀ v, 0 < d v) {s : ℕ}
    (hn : Fintype.card V ≤ s) (hm : (edges G).card ≤ s)
    (hu : ∀ v, u v ≤ 2^s) (hb : ∀ v, d v ≤ 2^s)
    (p : Polynomial ℕ) (c : Tariff) (h : PrimitiveBounds c (p.eval s)) :
    let w := clearWeights u d
    let a := fun v => (u v:ℝ)/d v
    let C := withCircuits c (Fintype.card V) (edges G).card (s+s*s)
    let out := wordRun G (fun q => A.solve (liftQ q)) l r w (s+s*s)
    let run := paidMain G (fun q => A.solve (liftQ q)) l r w C
    out = run.1 ∧ out ∈ trees G ∧ 7/10 * optInt G a ≤ internalWeight a out ∧
      run.2 ≤ (runtimePolynomial (p+comparisonPolynomial)).eval s := by
  let C := withCircuits c (Fintype.card V) (edges G).card (s+s*s)
  obtain ⟨pd,eq⟩ := clear_exact u d hd
  have hw := (clear_width u d hn hu hb).2
  have pos : (0:ℝ) < (∏ i, d i : ℕ) := by exact_mod_cast pd
  have main := costed_ratio hc A hl r (clearWeights u d) pos C
  dsimp only at main ⊢
  rw [eq] at main
  rw [wordRun_eq G _ l r _ hw,← (paidMain_spec G _ l r _ C).1]
  exact ⟨rfl,main.1,main.2.1,main.2.2.trans (charges_compose hn hm p h)⟩

end
end MWISTMLST.Upgrade.Internal
