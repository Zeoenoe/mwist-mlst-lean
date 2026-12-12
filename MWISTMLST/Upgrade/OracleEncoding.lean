module

public import MWISTMLST.Upgrade.PolynomialCost
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

abbrev LPColumns (V : Type*) := Sym2 V ⊕ (V × V × Sym2 V)

/-- Dense row indices. Unused rows may be set to 0 = 0. The two
copies of the root/endpoint/edge block encode sign and incidence. -/
abbrev LPRows (V : Type*) (k : ℕ) :=
  Sym2 V ⊕ (V × V × Sym2 V) ⊕ (V × V × Sym2 V) ⊕
    (V × Sym2 V) ⊕ (V × V) ⊕ V ⊕ Fin k

def lpCols (n : ℕ) := n*n + n*(n*(n*n))
def lpRows (n m : ℕ) :=
  n*n + (n*(n*(n*n)) + (n*(n*(n*n)) + (n*(n*n) + (n*n + (n+m)))))

omit [LinearOrder V] in
theorem coordinate_dimensions {k m : ℕ} (h : k ≤ m) :
    Fintype.card (LPColumns V) ≤ lpCols (Fintype.card V) ∧
    Fintype.card (LPRows V k) ≤ lpRows (Fintype.card V) m := by
  have b := pair_card (V := V)
  simp only [LPColumns,LPRows,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    lpCols,lpRows]
  constructor <;> gcongr

def scoreWidth (n W K : ℕ) := W + K + K*n

theorem common_coeff (w a b : V → ℕ) {W K : ℕ} (hw : ∀ v, w v ≤ 2^W)
    (ha : ∀ v, a v ≤ 2^K) (hb : ∀ v, b v ≤ 2^K)
    (pb : ∀ v, 0 < b v) (pos : 0 < ∑ v, w v) :
    let n := Fintype.card V
    ∃ (D : ℕ) (c : V → ℕ), 0 < D ∧ D ≤ 2^(n+W+K*n) ∧
      ∀ v, c v ≤ 2^scoreWidth n W K ∧
        ((w v:ℝ)/(∑ i, w i:ℕ))*((a v:ℝ)/b v) = (c v:ℝ)/D := by
  let n := Fintype.card V
  let t := ∑ v, w v
  have bp (S : Finset V) : ∏ i ∈ S, b i ≤ 2^(K*n) := by
    rw [pow_mul]
    refine (prod_le_prod (fun i (_ : i ∈ S) => hb i)).trans ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right (by positivity) (card_le_univ _)
  have wp : t ≤ 2^(n+W) := by
    have h := sum_le_sum (s := univ) (fun v _ => hw v)
    rw [sum_const,smul_eq_mul,card_univ] at h
    rw [pow_add]
    exact h.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  refine ⟨t * ∏ i, b i,fun v => w v * a v * ∏ i ∈ univ.erase v, b i,
    Nat.mul_pos pos (prod_pos fun i _ => pb i),?_,?_⟩
  · rw [pow_add _ (Fintype.card V + W)]
    exact Nat.mul_le_mul wp (bp _)
  · intro v
    constructor
    · unfold scoreWidth
      rw [pow_add _ (W+K),pow_add _ W]
      exact Nat.mul_le_mul (Nat.mul_le_mul (hw v) (ha v)) (bp _)
    · have nz : (∏ i ∈ univ.erase v, b i : ℕ) ≠ 0 := (prod_pos fun i _ => pb i).ne'
      rw [← mul_prod_erase univ b (mem_univ v)]
      simp only [Nat.cast_mul,div_mul_div_comm]
      unfold t
      rw [← mul_assoc, mul_div_mul_right _ _ (by exact_mod_cast nz)]

theorem oracle_width (hn : 2 ≤ Fintype.card V) {x : Sym2 V → ℝ} (hx : InSTPoly G x)
    {d : ℕ} (pd : 0 < d) (grid : unitGrid x d)
    (bd : d.size ≤ fwWidth (Fintype.card V) (edges G).card) (w : V → ℕ)
    {W : ℕ} (hw : ∀ v, w v ≤ 2^W) (pos : 0 < ∑ v, w v) :
    let n := Fintype.card V
    let K := slopeWidth n (edges G).card
    let f := gradient G (fun v => (w v:ℝ)/(∑ i, w i:ℕ)) x (approximate n)
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(n+W+K*n) ∧
      ∀ e, ∃ a : ℕ, a ≤ 2^(n + scoreWidth n W K) ∧ f e = (a:ℝ)/D := by
  let n := Fintype.card V
  let K := slopeWidth n (edges G).card
  choose a b pb ha hb eq using (fun v => slope_width hn hx pd grid bd v)
  obtain ⟨D,c,hD,hbD,hc⟩ := common_coeff w a b hw ha hb pb pos
  refine ⟨D,hD,hbD,?_⟩
  intro e
  refine ⟨∑ v, if v ∈ e then c v else 0,?_,?_⟩
  · have h := sum_le_sum (s := univ) (fun v _ =>
      show (if v ∈ e then c v else 0) ≤ 2^scoreWidth n W K by
        split
        · exact (hc v).1
        · exact Nat.zero_le _)
    rw [sum_const,smul_eq_mul,card_univ] at h
    rw [pow_add]
    exact h.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  · simp only [gradient,incidentCost,Nat.cast_sum,Finset.sum_div]
    refine sum_congr rfl (fun v _ => ?_)
    split
    · rw [eq v]; simpa only [Nat.cast_sum] using (hc v).2
    · simp

end
end MWISTMLST.Upgrade.Internal
