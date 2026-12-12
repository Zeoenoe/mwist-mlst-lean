module

public import MWISTMLST.Upgrade.RatFront
public import MWISTMLST.Upgrade.RatScan
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Cost model: a tariff per FW pass, per LP, per tree-mass query,
and per pass over the support (exclusive of its mass queries). -/
structure Tariff where
  init : ℕ
  step : ℕ
  lp : ℕ
  query : ℕ
  scan : ℕ
  decision : ℕ

/-- Instrumented version of the rational iteration. The tariff is
charged only on nonempty calls, including the final successful test. -/
def paidFW (E : Finset (Sym2 V)) (s : (Sym2 V → ℚ) → Finset (Sym2 V))
    (w : V → ℚ) (c : Tariff) :
    ℕ → (Sym2 V → ℚ) → (Sym2 V → ℚ) × ℕ
  | 0,x => (x,0)
  | k+1,x =>
    let T := s (ratGradient E w x)
    if ratGap E w x T ≤ 3*(1/(Fintype.card V:ℚ)/100000)/4 then (x,c.step)
    else
      let p := paidFW E s w c k (ratMove E x T)
      (p.1,p.2+c.step)

theorem paidFW_spec (E : Finset (Sym2 V)) (s : (Sym2 V → ℚ) → Finset (Sym2 V))
    (w : V → ℚ) (c : Tariff) (k : ℕ) (x : Sym2 V → ℚ) :
    (paidFW E s w c k x).1 = ratFW E s w k x ∧
    (paidFW E s w c k x).2 ≤ k*c.step := by
  induction k generalizing x with
  | zero => simp [paidFW,ratFW]
  | succ k ih =>
    rw [paidFW,ratFW,Nat.succ_mul]
    split
    · exact ⟨rfl,Nat.le_add_left ..⟩
    · exact ⟨(ih _).1,Nat.add_le_add_right (ih _).2 _⟩

def scanPrice (m : ℕ) (c : Tariff) := c.scan + 2*(m+1)*c.query

/-- Two masses per tested edge and a possible repeated frequency query
for the chosen edge. The bound also covers a complete unsuccessful scan. -/
def paidScan (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (z : Sym2 V → ℚ) (τ : ℚ) {d : ℕ} (hd : 0 < d) (c : Tariff) :
    ℕ → Grid V → Grid V × ℕ
  | 0,a => (a,0)
  | k+1,a =>
    let test := fun e => decide (τ < |ratFreq G r a e - z e|)
    let cost := c.scan + 2*(edges G).card*c.query
    match (edges G).toList.find? test with
    | none => (a,cost)
    | some e =>
      let next := a.update hd e (decide (ratFreq G r a e < z e))
      let p := paidScan G r z τ hd c k next
      (p.1,p.2+(cost+2*c.query))

theorem paidScan_spec (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (z : Sym2 V → ℚ) (τ : ℚ) {d : ℕ} (hd : 0 < d) (c : Tariff) (k : ℕ) (a : Grid V) :
    let p := paidScan G r z τ hd c k a
    p.1 = ratScan G r z τ hd k a ∧ p.2 ≤ k * scanPrice (edges G).card c := by
  induction k generalizing a with
  | zero => simp [paidScan,ratScan]
  | succ k ih =>
    simp only [paidScan,ratScan,Nat.succ_mul k]
    cases (edges G).toList.find? (fun e => decide (τ < |ratFreq G r a e - z e|)) with
    | none =>
      refine ⟨rfl,le_trans ?_ (Nat.le_add_left ..)⟩
      change c.scan + 2*(edges G).card*c.query ≤ _
      unfold scanPrice; gcongr <;> omega
    | some e =>
      have h := ih (a.update hd e (decide (ratFreq G r a e < z e)))
      exact ⟨h.1,Nat.add_le_add h.2 (by unfold scanPrice; apply le_of_eq; ring)⟩

def roundPrice (m : ℕ) (c : Tariff) := c.decision + 2*(1+2*m)*c.query

def paidRound (G : SimpleGraph V) (M : Finset (Sym2 V) → Finset (Sym2 V) → ℕ)
    (w : V → ℕ) (c : Tariff) :
    List (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) × ℕ
  | [],F,_ => (F,0)
  | e :: es,F,D =>
    let p := if intInclude G M w F D e then paidRound G M w c es (insert e F) D
             else paidRound G M w c es F (insert e D)
    (p.1,p.2+(c.decision+2*(1+∑ v, (incident (edges G) v).card)*c.query))

theorem paidRound_spec (G : SimpleGraph V) (M : Finset (Sym2 V) → Finset (Sym2 V) → ℕ)
    (w : V → ℕ) (c : Tariff) (es : List (Sym2 V)) (F D : Finset (Sym2 V)) :
    let p := paidRound G M w c es F D
    p.1 = intRound G M w es F D ∧ p.2 = es.length * roundPrice (edges G).card c := by
  classical
  have h : (∑ v, (incident (edges G) v).card) = 2 * (edges G).card := by
    change (∑ v, degree (edges G) v) = _
    simp_rw [degree_edges]
    exact G.sum_degrees_eq_twice_card_edges
  induction es generalizing F D with
  | nil => simp [intRound,paidRound]
  | cons e es ih =>
    simp only [paidRound,intRound,List.length_cons,Nat.succ_mul es.length,h]
    split
    · exact ⟨(ih _ _).1,congrArg (fun a => a+roundPrice (edges G).card c) (ih _ _).2⟩
    · exact ⟨(ih _ _).1,congrArg (fun a => a+roundPrice (edges G).card c) (ih _ _).2⟩

end
end MWISTMLST.Upgrade.Internal
