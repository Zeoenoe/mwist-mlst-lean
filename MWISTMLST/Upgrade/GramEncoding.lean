module

public import MWISTMLST.Upgrade.FWEncoding
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Matrix
variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I]

private theorem det_bound (M : Matrix E E ℤ)
    (hm : ∀ i j, |M i j| ≤ (2:ℤ)^(Fintype.card E)) :
    M.det.natAbs ≤ 2^(2*Fintype.card E*Fintype.card E) := by
  let n := Fintype.card E
  have count : Fintype.card (Equiv.Perm E) ≤ (2^n)^n := by
    rw [Fintype.card_perm]
    exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  have h : |M.det| ≤ (2:ℤ)^(2*n*n) := by
    rw [Matrix.det_apply']
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _σ : Equiv.Perm E, ((2:ℤ)^n)^n := by
        apply sum_le_sum
        intro σ _
        have hsign : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with a|a <;> simp [a]
        rw [abs_mul,Int.cast_id,hsign,one_mul,Finset.abs_prod]
        simpa [n] using prod_le_prod₀ (s := (univ : Finset E)) (fun i _ => abs_nonneg _)
          (fun i _ => hm (σ i) i)
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        have h : (Fintype.card (Equiv.Perm E):ℤ) ≤ ((2:ℤ)^n)^n := by exact_mod_cast count
        apply (mul_le_mul_of_nonneg_right h (by positivity : (0:ℤ) ≤ ((2:ℤ)^n)^n)).trans_eq
        rw [← pow_mul,← pow_add,show n*n+n*n = 2*n*n by ring]
  have h' : (M.det.natAbs:ℤ) ≤ (2:ℤ)^(2*n*n) := by simpa using h
  exact_mod_cast h'

/-- A rectangular 0-1 system of full column rank. The row count may be
exponential. Its Gram determinant still costs quadratically many bits. -/
theorem gram_grid (A : Matrix I E ℤ) (bits : ∀ i e, A i e = 0 ∨ A i e = 1)
    (rows : Fintype.card I ≤ 2^Fintype.card E)
    (ker : ∀ v : E → ℝ, A.map (Int.castRingHom ℝ) *ᵥ v = 0 → v = 0)
    (x : E → ℝ) (box : ∀ e, 0 ≤ x e ∧ x e ≤ 1) {d : ℕ} (hd : 0 < d)
    (b : I → ℤ) (rhs : A.map (Int.castRingHom ℝ) *ᵥ ((d:ℝ) • x) =
      (Int.castRingHom ℝ) ∘ b) :
    ∃ D : ℕ, 0 < D ∧ D ≤ d*2^(2*Fintype.card E*Fintype.card E) ∧
      ∀ e, ∃ a : ℕ, a ≤ D ∧ x e = (a:ℝ)/D := by
  classical
  let f := Int.castRingHom ℝ
  let M := Aᵀ * A
  have bound : M.det.natAbs ≤ 2^(2*Fintype.card E*Fintype.card E) := by
    apply det_bound
    intro i j
    unfold M; rw [Matrix.mul_apply]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _k : I, (1:ℤ) := by
        apply sum_le_sum
        intro k _
        rcases bits k i with h|h <;> rcases bits k j with k'|k' <;> simp [h,k']
      _ ≤ _ := by simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]; exact_mod_cast rows
  have mapM : M.map f = (A.map f)ᵀ * A.map f := by
    ext i j
    simp [M,Matrix.mul_apply]
  have nz : M.det ≠ 0 := by
    intro h
    have he : ((A.map f)ᵀ * A.map f).det = 0 := by
      rw [← mapM]; exact (f.map_det M).symm.trans (by rw [h,map_zero])
    obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    have hk : v ∈ LinearMap.ker ((A.map f)ᵀ * A.map f).mulVecLin := hz
    rw [ker_mulVecLin_transpose_mul_self] at hk
    exact hv (ker v hk)
  have den : 0 < d*M.det.natAbs := Nat.mul_pos hd (Int.natAbs_pos.mpr nz)
  refine ⟨_,den,Nat.mul_le_mul_left _ bound,?_⟩
  let z := (d:ℝ) • x
  have m : M.map f *ᵥ z = f ∘ (Aᵀ *ᵥ b) := by
    rw [mapM,← mulVec_mulVec]
    change _ *ᵥ (A.map f *ᵥ ((d:ℝ) • x)) = _
    rw [rhs]
    exact funext fun i => (f.map_mulVec Aᵀ b i).symm
  let c := M.adjugate *ᵥ (Aᵀ *ᵥ b)
  have adj : (f ∘ c) = f M.det • z := by
    calc
      _ = (M.adjugate.map f) *ᵥ (f ∘ (Aᵀ *ᵥ b)) :=
        funext fun i => f.map_mulVec M.adjugate _ i
      _ = _ := by
        rw [← m]; change (f.mapMatrix M.adjugate) *ᵥ (f.mapMatrix M *ᵥ z) = _
        rw [RingHom.map_adjugate,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,
          RingHom.map_det]
  intro e
  have eq := congrArg (fun t : ℝ => |t|) (congrFun adj e)
  change |(c e:ℝ)| = |(M.det:ℝ) * ((d:ℝ)*x e)| at eq
  rw [abs_mul,abs_mul,abs_of_nonneg (box e).1,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] at eq
  have val : ((c e).natAbs:ℝ) = ((d*M.det.natAbs:ℕ):ℝ) * x e := by
    simp only [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
    rw [eq]; ring
  refine ⟨(c e).natAbs,?_,?_⟩
  · exact_mod_cast (val.le.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (box e).2))
  · rw [eq_div_iff (by positivity),val,mul_comm]

end
end MWISTMLST.Upgrade.Internal
