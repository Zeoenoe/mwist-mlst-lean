module

public import MWISTMLST.Upgrade.CoordinateLP
public import MWISTMLST.Upgrade.ScanCircuit
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Classical
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

def scalePoint (A : TreeOracle G) (w : V → ℝ) :=
  fwRun A w (fwFuel (Fintype.card V) (edges G).card) (chi (A.solve (fun _ => 0)))

def scanOut (H : SimpleGraph V) [DecidableRel H.Adj] (r : V) (y : Sym2 V → ℝ) :=
  let n := Fintype.card V
  let m := (edges H).card
  have pn : 0 < n := Fintype.card_pos_iff.mpr ⟨r⟩
  scanGrid H r y (tolerance n m) (show 0 < scanDen n m by unfold scanDen; positivity)
    (scanFuel n m) (Grid.one V)

def circuitRound (H : SimpleGraph V) [DecidableRel H.Adj] (r : V)
    (y : Sym2 V → ℝ) (w : V → ℕ) :=
  intRound H ((scanOut H r y).mass H r) w (edges H).toList ∅ ∅

theorem circuitRound_eq (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : 2 ≤ Fintype.card V) (r : V) {y : Sym2 V → ℝ} (hy : InSTPoly H y)
    (w : V → ℕ) {t : ℝ} (ht : 0 < t) :
    circuitRound H r y w = roundMatched H y (fun v => (w v:ℝ)/t)
      (tolerance (Fintype.card V) (edges H).card) := by
  obtain ⟨_,eq,_⟩ := grid_match r hy
  let a := scanOut H r y
  have he : a.real = matchTreeMarginals H y (tolerance (Fintype.card V) (edges H).card) := eq
  have pd := a.pos
  unfold circuitRound roundMatched
  rw [← he]
  exact round_exact H (a.mass H r) w hn (by positivity) (a.mass_spec r) ht _ _ _

theorem core_guarantee (hc : G.Connected) (hn : 2 ≤ Fintype.card V)
    (A : TreeOracle G) (L : CoordinateSolver (Sym2 V)) (r : V)
    (w : V → ℕ) {t : ℝ} (ht : 0 < t)
    (active : eligibleWeight G (fun v => (w v:ℝ)/t) = fun v => (w v:ℝ)/t)
    (normal : ∑ v, (w v:ℝ)/t = 1) :
    let a := fun v => (w v:ℝ)/t
    let y := coordPoint G L (scalePoint A a)
    let U := circuitRound (positiveSupport G y) r y w
    U ∈ trees G ∧ 7/10 * optInt G a ≤ internalWeight a U := by
  let a := fun v => (w v:ℝ)/t
  have hw : ∀ v, 0 ≤ a v := fun v => by unfold a; positivity
  let x := scalePoint A a
  have sx : InSTPoly G x ∧ Stationary G a (excess G x) (precision (Fintype.card V)) :=
    fw_polynomial A hn hw normal (chi_inSTPoly (A.valid (fun _ => 0)))
  let y := coordPoint G L x
  have hy := coord_extreme hc sx.1 L
  let H := positiveSupport G y
  have hs : InSTPoly H y := (positiveSupport_spec hy.1.1).2.2.1
  let n := Fintype.card V
  let m := (edges H).card
  have pos : (0:ℝ) < n := by unfold n; exact_mod_cast (show 0 < Fintype.card V by omega)
  have pd : 0 < precision n := by unfold precision; positivity
  have p : 0 < tolerance n m := by unfold tolerance; positivity
  have le : tolerance n m ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr
    have k : 1/(n:ℝ) ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast (show 1 ≤ n by unfold n; omega))
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have bound : (m:ℝ)*tolerance n m ≤ precision n := by
    have eq : tolerance n m*((m:ℝ)+1) = precision n := div_mul_cancel₀ _ (by positivity)
    linarith
  change circuitRound H r y w ∈ trees G ∧
    7/10 * optInt G a ≤ internalWeight a (circuitRound H r y w)
  rw [circuitRound_eq H hn r hs w ht]
  exact round_extreme hc hn a hw normal hy sx.2
    (div_le_div_of_nonneg_right (normalizedOptLower hc a hw active normal) (by norm_num))
    p le bound

def eligibleNat (G : SimpleGraph V) (w : V → ℕ) (v : V) :=
  if 2 ≤ degree (edges G) v then w v else 0

/-- Finite algorithm relative to the spanning-tree and coordinate LP oracles.
The common denominator of the original vertex weights cancels. -/
def pipeline (A : TreeOracle G) (L : CoordinateSolver (Sym2 V)) (r : V) (w : V → ℕ) :=
  let u := eligibleNat G w
  let t := ∑ v, u v
  if Fintype.card V ≤ 2 ∨ t = 0 then A.solve (fun _ => 0)
  else
    let x := scalePoint A (fun v => (u v:ℝ)/t)
    let y := coordPoint G L x
    circuitRound (positiveSupport G y) r y u

theorem pipeline_ratio (hc : G.Connected) (A : TreeOracle G) (L : CoordinateSolver (Sym2 V))
    (r : V) (w : V → ℕ) {d : ℝ} (hd : 0 < d) :
    let a := fun v => (w v:ℝ)/d
    pipeline A L r w ∈ trees G ∧
      7/10 * optInt G a ≤ internalWeight a (pipeline A L r w) := by
  let a := fun v => (w v:ℝ)/d
  let u := eligibleNat G w
  let t := ∑ v, u v
  have hw : ∀ v, 0 ≤ a v := fun v => by unfold a; positivity
  have eu : eligibleWeight G a = fun v => (u v:ℝ)/d := by
    funext v; simp [u,eligibleWeight,eligibleNat,a]; split <;> simp
  have em : eligibleMass G a = (t:ℝ)/d := by
    unfold eligibleMass; rw [eu]; simp [t,Finset.sum_div]
  change pipeline A L r w ∈ trees G ∧ 7/10 * optInt G a ≤ internalWeight a (pipeline A L r w)
  simp only [pipeline]
  split
  next h =>
    have ht := A.valid (fun _ => 0)
    refine ⟨ht,?_⟩
    have bound : optInt G a ≤ 0 := by
      rcases h with hn|hm
      · exact (optInt_eq_zero_of_small a hc hn).le
      have hzero : t = 0 := hm
      rw [hzero,Nat.cast_zero,zero_div] at em
      apply csSup_le ((trees_nonempty hc).to_set.image _)
      rintro _ ⟨T,hT,rfl⟩
      rw [← eligibleWeight_eq hT a,← em]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro v _ _
      rw [eu]; positivity
    exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) bound).trans (sum_nonneg fun v _ => hw v)
  next h =>
    have hn : 2 ≤ Fintype.card V := by omega
    have tm : t ≠ 0 := fun z => h (.inr z)
    have pos : (0:ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero tm
    have act : 0 < eligibleMass G a := by rw [em]; positivity
    have eq : normalizedWeight G a = fun v => (u v:ℝ)/t := by
      funext v; unfold normalizedWeight; rw [eu,em]; exact div_div_div_cancel_right₀ hd.ne' _ _
    obtain ⟨_,eligible,normal⟩ := normalizedWeight_spec hw act
    rw [eq] at eligible normal
    obtain ⟨ht,b⟩ := core_guarantee hc hn A L r u pos eligible normal
    refine ⟨ht,?_⟩
    rw [← eq] at ht b
    rw [rescale_opt hc act,rescale_internal ht,← mul_div_assoc,eq] at b
    exact (div_le_div_iff_of_pos_right act).mp b

end
end MWISTMLST.Upgrade.Internal
