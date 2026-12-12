module

public import MWISTMLST.Upgrade.ConditionalBits
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Classical Polynomial
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

/-- Clear denominators without computing any gcds. -/
def clearWeights (u d : V → ℕ) (v : V) := u v * ∏ i ∈ univ.erase v, d i

theorem clear_exact (u d : V → ℕ) (h : ∀ i, 0 < d i) :
    0 < (∏ i, d i : ℕ) ∧
    (fun v => (clearWeights u d v:ℝ)/(∏ i, d i : ℕ)) = fun v => (u v:ℝ)/d v := by
  refine ⟨prod_pos fun i _ => h i,?_⟩
  funext v
  have nz : (∏ i ∈ univ.erase v, d i : ℕ) ≠ 0 := (prod_pos fun i _ => h i).ne'
  unfold clearWeights
  rw [← mul_prod_erase univ d (mem_univ v)]
  simp only [Nat.cast_mul]
  rw [mul_div_mul_right _ _ (by exact_mod_cast nz)]

theorem clear_width (u d : V → ℕ) {s : ℕ} (hn : Fintype.card V ≤ s)
    (hu : ∀ i, u i ≤ 2^s) (hd : ∀ i, d i ≤ 2^s) :
    (∏ i, d i) ≤ 2^(s*s) ∧ ∀ v, clearWeights u d v ≤ 2^(s+s*s) := by
  have h (S : Finset V) : ∏ i ∈ S, d i ≤ 2^(s*s) := by
    rw [pow_mul]
    refine (prod_le_prod (fun i (_ : i ∈ S) => hd i)).trans ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right (by positivity) ((card_le_univ _).trans hn)
  refine ⟨h _,fun v => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (hu v) (h _)

def wordRun (G : SimpleGraph V) (s : (Sym2 V → ℚ) → Finset (Sym2 V))
    (l : LPCall V) (r : V) (w : V → ℕ) (W : ℕ) :=
  let u := eligibleNat G w
  let t := ∑ v, u v
  if Fintype.card V ≤ 2 ∨ t = 0 then s (fun _ => 0)
  else
    let x := ratStart (edges G) s (fun v => (u v:ℚ)/t)
    let y := ratPoint (edges G) l x
    let H := positiveSupport G (liftQ y)
    let n := Fintype.card V
    let m := (edges H).card
    wordRound H ((ratOut H r y).mass H r) u (crossWidth n m W (blockWidth n m))
      (edges H).toList ∅ ∅

theorem wordRun_eq (G : SimpleGraph V) (s : (Sym2 V → ℚ) → Finset (Sym2 V))
    (l : LPCall V) (r : V) (w : V → ℕ) {W : ℕ} (hw : ∀ v, w v ≤ 2^W) :
    wordRun G s l r w W = rationalRun G s l r w := by
  have h : ∀ v, eligibleNat G w v ≤ 2^W := by
    intro v; unfold eligibleNat; split
    · exact hw v
    · exact Nat.zero_le _
  simp only [wordRun,rationalRun]
  split
  · rfl
  · exact wordRound_exact _ _ _ h (scan_mass_bound _ r _) _ _ _

def comparisonPolynomial : Polynomial ℕ :=
  let s : Polynomial ℕ := X
  let b := s+(4*s*(100000*s*(s+1))^2)*(200000*s*(s+1))*s+1
  let k := 1+(s+s+(s+s*s)+b+b)
  (2*(2*s+2*s+1)+3)*((k+1)*(2*k+1))

theorem comparison_bound {n m s : ℕ} (hn : n ≤ s) (hm : m ≤ s) :
    decisionBudget n m (crossWidth n m (s+s*s) (blockWidth n m)) ≤
      comparisonPolynomial.eval s := by
  have eq : comparisonPolynomial.eval s =
      decisionBudget s s (crossWidth s s (s+s*s) (blockWidth s s)) := by
    simp [comparisonPolynomial,decisionBudget,gateBits,crossWidth,blockWidth,
      scanWidth,scanFuel,scanDen]
  rw [eq]
  unfold decisionBudget gateBits crossWidth blockWidth scanWidth scanFuel scanDen
  gcongr

/-- Rational input with separate denominators. Both the determinant
budget and the comparison budget are included in the polynomial. -/
theorem word_ratio (hc : G.Connected) (A : TreeOracle G) {l : LPCall V} (hl : ValueOracle G l)
    (r : V) (u d : V → ℕ) (hd : ∀ v, 0 < d v) (p : Polynomial ℕ)
    {s : ℕ} (hn : Fintype.card V ≤ s) (hm : (edges G).card ≤ s)
    (hu : ∀ i, u i ≤ 2^s) (hb : ∀ i, d i ≤ 2^s) :
    let w := clearWeights u d
    let a := fun v => (u v:ℝ)/d v
    let c := fullTariff (Fintype.card V) (edges G).card ((p+comparisonPolynomial).eval s)
    let out := wordRun G (fun q => A.solve (liftQ q)) l r w (s+s*s)
    let run := paidMain G (fun q => A.solve (liftQ q)) l r w c
    out = run.1 ∧ out ∈ trees G ∧ 7/10 * optInt G a ≤ internalWeight a out ∧
      run.2 ≤ (runtimePolynomial (p+comparisonPolynomial)).eval s := by
  obtain ⟨pd,eq⟩ := clear_exact u d hd
  have hw := (clear_width u d hn hu hb).2
  have pos : (0:ℝ) < (∏ i, d i : ℕ) := by exact_mod_cast pd
  have main := polynomial_ratio hc A hl r (clearWeights u d) pos (p+comparisonPolynomial) hn hm
  dsimp only at main ⊢
  rw [eq] at main
  rw [wordRun_eq G _ l r _ hw,← (paidMain_spec G _ l r _ (fullTariff (Fintype.card V)
    (edges G).card ((p+comparisonPolynomial).eval s))).1]
  exact ⟨rfl,main⟩

end
end MWISTMLST.Upgrade.Internal
