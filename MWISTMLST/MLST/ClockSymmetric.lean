module

public import MWISTMLST.MLST.ClockOneMiss
public import MWISTMLST.MLST.ClockIntegration
public import MWISTMLST.MLST.WitnessClasses
import Mathlib.Tactic

/-! # The symmetric one-miss lower bound, Equation (32) -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

theorem withinScore_H {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ)
    {v : V} {f : P} (hfa : f ∈ activePieces (positivePieces y) v)
    {J : Finset V} (hJ : J ⊆ f.children v) (hk : 2 ≤ J.card) (hd : activeMass y v < 1) :
    clockH J.card (commonAt y (positivePieces y) v J)
      (∑ i ∈ J, oneMissAt y (positivePieces y) v J i) ≤
      withinScore y (positivePieces y) f J := by
  classical
  let S := positivePieces y
  let a := commonAt y S v J
  let s := oneMissAt y S v J
  let ω := a + ∑ i ∈ J, s i
  let u (i : V) := 1 - ω + s i
  have hs (i : V) : 0 ≤ s i := oneMissAt_nonneg h S v J i
  have pos : 0 ≤ ω := add_nonneg (commonAt_nonneg h S v J) (sum_nonneg fun i _ => hs i)
  have part := miss_mass_partition y S v J
  rw [active_gate_mass h] at part
  have hp : 0 ≤ gateMass y (manyMissGate S v J) := sum_nonneg (fun f _ => h.nonneg f)
  have hout : ω < 1 := by dsimp [ω,s,a]; linarith
  have ku : 0 < (J.card : ℝ) := by exact_mod_cast (by omega : 0 < J.card)
  have hu (i : V) (_ : i ∈ J) : 0 < u i := by dsimp [u]; linarith [hs i]
  have avg := Clock.averaged_rate_bound (card_pos.mp (by omega : 0 < J.card)) pos hu
  let m := 1 - a - (1 - 1 / (J.card : ℝ)) * ∑ i ∈ J, s i
  have eq : (∑ i ∈ J, u i) / J.card = m := by
    dsimp [u,m,ω]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    field_simp
    ring
  change (∑ I ∈ Clock.subsets J, _ / (ω + I.card * ((∑ i ∈ J, u i) / J.card))) ≤ _ at avg
  rw [eq] at avg
  have he (I : Finset V) : ω + ∑ i ∈ I, u i = oneMissRate J I a s := by
    unfold oneMissRate u ω
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [he] at avg
  have model := withinScore_oneMiss h (mem_filter.mp hfa).1 (hJ.trans (filter_subset ..)) v
  apply le_trans _ (avg.trans model)
  rw [sum_clock_subsets J (fun j => (-1 : ℝ)^j / (ω + j * m))]
  apply le_of_eq
  unfold clockH
  apply sum_congr rfl
  intro j _
  change _ = _ * ((-1 : ℝ)^j / ((a + ∑ i ∈ J, s i) + j * m))
  dsimp [a,s,m]
  ring

end
end MWISTMLST.MLST

