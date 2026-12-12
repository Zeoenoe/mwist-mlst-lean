module

public import MWISTMLST.Upgrade.GramEncoding
public import MWISTMLST.Upgrade.CoordinateLP
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Matrix Sym2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : Sym2 V → ℝ}

theorem unit_box (p : InSTPoly G y) (e : Sym2 V) : 0 ≤ y e ∧ y e ≤ 1 := by
  obtain ⟨a,ha,hs,he⟩ := p
  rw [he]
  constructor
  · exact sum_nonneg fun T h => mul_nonneg (ha T h) (by unfold chi; split <;> norm_num)
  · exact (sum_le_sum (s := trees G) fun T h => mul_le_of_le_one_right (ha T h)
      (show chi T e ≤ 1 by unfold chi; split <;> norm_num)).trans_eq hs

theorem extreme_grid (hc : G.Connected) {d : ℕ} (hd : 0 < d) (gx : unitGrid x d)
    (hy : y ∈ (degreeSlice G x).extremePoints ℝ) :
    let p := Fintype.card (Sym2 V)
    ∃ D : ℕ, 0 < D ∧ D ≤ d*2^(2*p*p) ∧ unitGrid y D := by
  classical
  let row := fun S : Finset (Sym2 V) => ∃ a : ℕ, ∑ e ∈ S, (d:ℝ)*y e = a
  let I := univ.filter row
  let A : Matrix I (Sym2 V) ℤ := .of fun i e => if e ∈ i.val then 1 else 0
  let f := Int.castRingHom ℝ
  have bits (i) (e) : A i e = 0 ∨ A i e = 1 := by
    simp only [A,of_apply]; split <;> simp
  have rows : Fintype.card I ≤ 2^Fintype.card (Sym2 V) := by
    rw [Fintype.card_coe]; simpa using (card_le_univ I)
  have eval (v : Sym2 V → ℝ) (i : I) :
      ((A.map f) *ᵥ v) i = ∑ e ∈ i.val, v e := by
    simp [A,mulVec,dotProduct,ite_mul]
  have ker (v : Sym2 V → ℝ) (hz : A.map f *ᵥ v = 0) : v = 0 := by
    have zero (S) (h : row S) : ∑ e ∈ S, v e = 0 := by
      let i : I := ⟨S,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      exact (eval v i).symm.trans (congrFun hz i)
    apply extreme_column_kernel hc hy
    · intro e he
      have out := (rootedLP_of_poly hy.1.1).1 e he
      simpa using zero {e} ⟨0,by simp [out]⟩
    · intro S _ h
      exact zero S ⟨d*gRank S,by rw [← mul_sum,h,Nat.cast_mul]⟩
    · intro v
      choose a _ rep using gx
      apply zero
      have eq := congrFun hy.1.2 v
      simp only [excess,sub_left_inj] at eq
      refine ⟨∑ e ∈ incident (edges G) v, a e,?_⟩
      rw [← mul_sum,eq,mul_sum,Nat.cast_sum]
      apply sum_congr rfl; intro e _
      rw [rep]; field_simp
  have rhs (i : I) : ∃ a : ℕ, ∑ e ∈ i.val, (d:ℝ)*y e = a := (mem_filter.mp i.property).2
  choose b hb using rhs
  refine gram_grid A bits rows ker y (unit_box hy.1.1) hd (fun i => (b i:ℤ)) ?_
  funext i
  rw [eval]
  simp only [Pi.smul_apply,smul_eq_mul,hb,Function.comp_apply]
  change (b i:ℝ) = ((b i:ℤ):ℝ)
  rw [Int.cast_natCast]

theorem lp_output_width (hc : G.Connected) {d : ℕ} (hd : 0 < d) (gx : unitGrid x d)
    (hx : InSTPoly G x) (alg : CoordinateSolver (Sym2 V)) :
    let n := Fintype.card V
    ∃ D : ℕ, 0 < D ∧ D.size ≤ d.size + 2*(n*n)*(n*n) ∧ unitGrid (coordPoint G alg x) D := by
  have sub : Fintype.card (Sym2 V) ≤ Fintype.card V * Fintype.card V := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_surjective (fun p : V × V => s(p.1,p.2))
      (by intro e; induction e using Sym2.inductionOn with | _ u v => exact ⟨(u,v),rfl⟩)
  obtain ⟨D,pos,b,rep⟩ := extreme_grid hc hd gx (coord_extreme hc hx alg)
  refine ⟨D,pos,Nat.size_le.mpr ?_,rep⟩
  rw [pow_add]
  exact b.trans_lt (Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self d)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left _ sub) sub))
    (by positivity))

end
end MWISTMLST.Upgrade.Internal
