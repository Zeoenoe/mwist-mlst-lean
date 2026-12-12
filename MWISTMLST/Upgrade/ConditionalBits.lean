module

public import MWISTMLST.Upgrade.PolynomialCost
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
  (M : Finset (Sym2 V) → Finset (Sym2 V) → ℕ) (w : V → ℕ)

def crossWidth (n m W B : ℕ) := 1 + (n + m + W + B + B)

/-- One side of the conditional comparison, with wraparound in every
partial sum and product. The last argument pair is the opposite branch. -/
def wordCross (k : ℕ) (F D F' D' : Finset (Sym2 V)) : ZMod (2^k) :=
  (∑ v, (w v : ZMod (2^k)) * ∑ e ∈ incident (edges G) v,
      (M (insert e F) (D ∪ (incident (edges G) v).erase e) : ZMod (2^k))) *
    (M F' D' : ZMod (2^k))

theorem wordCross_exact {B W : ℕ} (hw : ∀ v, w v ≤ 2^W)
    (hm : ∀ F D, M F D ≤ 2^B) (F D F' D' : Finset (Sym2 V)) :
    (wordCross G M w (crossWidth (Fintype.card V) (edges G).card W B) F D F' D').val =
      leafNum G M w F D * M F' D' := by
  have h := Nat.size_le.mp (decision_bits G M w hw hm F D F' D')
  have eq := ZMod.val_natCast_of_lt h
  simp only [leafNum,Nat.cast_sum,Nat.cast_mul] at eq
  exact eq

def wordRound (k : ℕ) : List (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V)
  | [],F,_ => F
  | e::es,F,D =>
    let left := wordCross G M w k (insert e F) D F (insert e D)
    let right := wordCross G M w k F (insert e D) (insert e F) D
    if 0 < M (insert e F) D ∧ (M F (insert e D) = 0 ∨ left.val ≤ right.val)
    then wordRound k es (insert e F) D else wordRound k es F (insert e D)

theorem wordRound_exact {B W : ℕ} (hw : ∀ v, w v ≤ 2^W)
    (hm : ∀ F D, M F D ≤ 2^B) (es : List (Sym2 V)) (F D : Finset (Sym2 V)) :
    wordRound G M w (crossWidth (Fintype.card V) (edges G).card W B) es F D =
      intRound G M w es F D := by
  induction es generalizing F D with
  | nil => rfl
  | cons e es ih =>
    rw [wordRound,intRound]
    simp only [wordCross_exact G M w hw hm,ih,intInclude,decide_eq_true_eq]

theorem out_width [DecidableRel G.Adj] (r : V) (z : Sym2 V → ℚ) :
    (ratOut G r z).bits ≤ scanWidth (Fintype.card V) (edges G).card := by
  let n := Fintype.card V
  let m := (edges G).card
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨r⟩
  have hd : 0 < scanDen n m := by unfold scanDen; positivity
  unfold ratOut
  rw [ratScan_cast]
  exact (scan_prefix r z _ hd (scanFuel n m) (Grid.one V)).trans (by
    change 0 + _ ≤ _
    rw [zero_add]
    exact le_rfl)

theorem scan_mass_bound [DecidableRel G.Adj] (r : V) (z : Sym2 V → ℚ)
    (F D : Finset (Sym2 V)) :
    (ratOut G r z).mass G r F D ≤ 2^blockWidth (Fintype.card V) (edges G).card := by
  let a := ratOut G r z
  have b : a.bits ≤ scanWidth (Fintype.card V) (edges G).card := out_width G r z
  refine (massQuery_width G r _ _ a.nb F D).le.trans ?_
  unfold massBase blockBits blockWidth
  gcongr <;> omega

theorem wordTail_exact [DecidableRel G.Adj] (r : V) (z : Sym2 V → ℚ) {W : ℕ}
    (hw : ∀ v, w v ≤ 2^W) (c : Tariff) :
    let n := Fintype.card V
    let m := (edges G).card
    wordRound G ((ratOut G r z).mass G r) w (crossWidth n m W (blockWidth n m))
      (edges G).toList ∅ ∅ = (paidTail G r z w c).1 :=
  (wordRound_exact G _ w hw (scan_mass_bound G r z) _ _ _).trans (paidTail_spec G r z w c).1.symm

/-- Per side: one addition per incident edge, one sum and one product
per vertex, one final product. The two zero tests and comparison each
cost at most one word operation. Mass subcalls are charged separately. -/
def decisionBudget (n m k : ℕ) := (2*(2*m+2*n+1)+3)*gateBits k

theorem decision_gate_bound (k : ℕ) :
    (2*((∑ v, ((incident (edges G) v).card + 2))+1)+3)*gateBits k =
      decisionBudget (Fintype.card V) (edges G).card k := by
  classical
  have h : (∑ v, (incident (edges G) v).card) = 2 * (edges G).card := by
    change (∑ v, degree (edges G) v) = _
    simp_rw [degree_edges]
    exact G.sum_degrees_eq_twice_card_edges
  rw [sum_add_distrib,h,sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card V) 2]
  rfl

end
end MWISTMLST.Upgrade.Internal
