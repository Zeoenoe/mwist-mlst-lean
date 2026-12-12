module

public import MWISTMLST.Upgrade.PipelineCost
public import MWISTMLST.Upgrade.GateCost
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Polynomial

/-- Non-matrix charges include the cost of the two optimization primitives.
The matrix calculation is charged separately, at its full word width. -/
def fullTariff (n m b : ℕ) : Tariff :=
  ⟨b,b,b,b + detBudget n (blockWidth n m * (m+1)),b,b⟩

def matrixPolynomial : Polynomial ℕ :=
  let s : Polynomial ℕ := X
  let bits := (4*s*(100000*s*(s+1))^2)*(200000*s*(s+1))
  let w := (s+bits*s+1)*(s+1)
  ((s*(s*s)+s*s*(2*(s*s)+1))+(s*(s*s*(3*s+3))+s+2))*((w+1)*(2*w+1))

def runtimePolynomial (p : Polynomial ℕ) : Polynomial ℕ :=
  let s : Polynomial ℕ := X
  let q := p + matrixPolynomial
  p + (32*s*s*(100000*s)^2+1)*p + s*p +
    ((4*s*(100000*s*(s+1))^2)*(p+2*(s+1)*q) + s*(p+2*(1+2*s)*q))

theorem matrix_eval (s : ℕ) :
    matrixPolynomial.eval s = detBudget s (blockWidth s s*(s+1)) := by
  simp [matrixPolynomial,detBudget,matrixGates,birdGates,gateBits,blockWidth,
    scanWidth,scanFuel,scanDen]

theorem runtime_eval (s : ℕ) (p : Polynomial ℕ) :
    (runtimePolynomial p).eval s = totalFee s s (fullTariff s s (p.eval s)) := by
  simp [runtimePolynomial,matrix_eval,totalFee,tailFee,fwFuel,scanFuel,
    fullTariff,scanPrice,roundPrice]

theorem fee_polynomial (p : Polynomial ℕ) {s n m : ℕ} (hn : n ≤ s) (hm : m ≤ s) :
    totalFee n m (fullTariff n m (p.eval s)) ≤ (runtimePolynomial p).eval s := by
  rw [runtime_eval]
  have d : detBudget n (blockWidth n m*(m+1)) ≤ detBudget s (blockWidth s s*(s+1)) := by
    unfold detBudget matrixGates birdGates gateBits blockWidth scanWidth scanFuel scanDen
    gcongr
  simp only [totalFee,tailFee,fullTariff,fwFuel,scanFuel,scanPrice,roundPrice]
  gcongr

/-- Composition with a common polynomial tariff for the non-matrix
primitives. No runtime assertion about an arbitrary oracle implementation. -/
theorem polynomial_ratio {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hc : G.Connected) (A : TreeOracle G) {l : LPCall V} (hl : ValueOracle G l)
    (r : V) (w : V → ℕ) {d : ℝ} (hd : 0 < d)
    (p : Polynomial ℕ) {s : ℕ} (hn : Fintype.card V ≤ s) (hm : (edges G).card ≤ s) :
    let a := fun v => (w v:ℝ)/d
    let c := fullTariff (Fintype.card V) (edges G).card (p.eval s)
    let run := paidMain G (fun q => A.solve (liftQ q)) l r w c
    run.1 ∈ trees G ∧ 7/10 * optInt G a ≤ internalWeight a run.1 ∧
      run.2 ≤ (runtimePolynomial p).eval s := by
  obtain ⟨ht,hb,cf⟩ := costed_ratio hc A hl r w hd
    (fullTariff (Fintype.card V) (edges G).card (p.eval s))
  exact ⟨ht,hb,cf.trans (fee_polynomial p hn hm)⟩

end
end MWISTMLST.Upgrade.Internal
