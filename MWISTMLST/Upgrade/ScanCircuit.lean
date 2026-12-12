module

public import MWISTMLST.Upgrade.IntegerDecision
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Nonnegative edge conductances with a single common denominator. -/
structure Grid (V : Type*) where
  num : Sym2 V → ℕ
  den : ℕ
  bits : ℕ
  pos : 0 < den
  db : den ≤ 2^bits
  nb : ∀ e, num e ≤ 2^bits

def Grid.one (V : Type*) : Grid V := ⟨fun _ => 1,1,0,by decide,le_rfl,fun _ => le_rfl⟩
def Grid.real (a : Grid V) (e : Sym2 V) : ℝ := (a.num e:ℝ)/a.den
def Grid.mass (a : Grid V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)
    (F D : Finset (Sym2 V)) := (massQuery G r a.num a.bits F D).1
def Grid.freq (a : Grid V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (e : Sym2 V) : ℝ :=
  (a.mass G r {e} ∅:ℝ) / a.mass G r ∅ ∅

theorem Grid.mass_spec (a : Grid V) (r : V) (F D : Finset (Sym2 V)) :
    conditionalMass (trees G) a.real F D =
      (a.mass G r F D:ℝ) / (a.den:ℝ)^(Fintype.card V-1) :=
  massQuery_exact G r a.num a.bits a.nb a.den F D

theorem Grid.freq_spec (a : Grid V) (r : V) (e : Sym2 V) :
    a.freq G r e = marginal (trees G) a.real e := by
  have den := a.pos
  have pe : (0:ℝ) < (a.den:ℝ)^(Fintype.card V-1) := by positivity
  have eq : marginal (trees G) a.real e =
      conditionalMass (trees G) a.real {e} ∅ / conditionalMass (trees G) a.real ∅ ∅ := by
    simp [marginal,conditionalMass,completions]
  rw [eq,a.mass_spec r,a.mass_spec r,div_div_div_cancel_right₀ pe.ne']
  rfl

def Grid.update (a : Grid V) {d : ℕ} (hd : 0 < d) (e : Sym2 V) (up : Bool) : Grid V :=
  let mult := fun j => if e = j then if up then d+1 else d-1 else d
  have h : d+1 ≤ 2^d := Nat.lt_two_pow_self
  { num := fun j => mult j * a.num j
    den := d*a.den
    bits := d+a.bits
    pos := Nat.mul_pos hd a.pos
    db := by rw [pow_add]; exact Nat.mul_le_mul (by omega) a.db
    nb := fun j => by
      rw [pow_add]
      exact Nat.mul_le_mul (by unfold mult; split_ifs <;> omega) (a.nb j) }

theorem Grid.update_spec (a : Grid V) {d : ℕ} (hd : 0 < d) {τ : ℝ} (eq : τ/2 = 1/(d:ℝ))
    (e : Sym2 V) (q z : ℝ) :
    (a.update hd e (decide (q < z))).real = rescale a.real e (stepSize q z τ) := by
  funext j
  have p := a.pos
  simp only [Grid.real,Grid.update,rescale,stepSize,eq,decide_eq_true_eq]
  split_ifs <;> push_cast [Nat.cast_sub (show 1 ≤ d from hd)] <;> field_simp <;> ring

def scanGrid (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (z : Sym2 V → ℝ)
    (τ : ℝ) {d : ℕ} (hd : 0 < d) : ℕ → Grid V → Grid V
  | 0, a => a
  | k+1, a =>
    match (edges G).toList.find? (fun e => decide (τ < |a.freq G r e - z e|)) with
    | none => a
    | some e => scanGrid G r z τ hd k (a.update hd e (decide (a.freq G r e < z e)))

theorem scan_spec (r : V) (z : Sym2 V → ℝ) {τ : ℝ} {d : ℕ}
    (hd : 0 < d) (eq : τ/2 = 1/(d:ℝ)) (k : ℕ) (a : Grid V) :
    (scanGrid G r z τ hd k a).real =
      matchingPasses (edges G).toList (trees G) z τ k a.real ∧
    (scanGrid G r z τ hd k a).bits ≤ a.bits+k*d := by
  induction k generalizing a with
  | zero => simp [scanGrid,matchingPasses]
  | succ k ih =>
    rw [scanGrid,matchingPasses]
    simp only [firstViolation,Grid.freq_spec]
    cases (edges G).toList.find? (fun e => decide (τ < |marginal (trees G) a.real e - z e|)) with
    | none => simp
    | some e =>
      obtain ⟨val,b⟩ := ih (a.update hd e (decide (marginal (trees G) a.real e < z e)))
      rw [Grid.update_spec _ hd eq] at val
      refine ⟨val,?_⟩
      rw [Nat.succ_mul]
      exact b.trans_eq (by change d+a.bits+k*d = _; ring)

/-- Once a scan reports no violation, surplus passes are immaterial.
The integer budget need not evaluate an irrational logarithm. -/
private theorem scans_add {E : Type*} [DecidableEq E] (order : List E)
    (S : Finset (Finset E)) (z : E → ℝ) (τ : ℝ) (k j : ℕ) (a : E → ℝ) :
    matchingPasses order S z τ (k+j) a =
      matchingPasses order S z τ j (matchingPasses order S z τ k a) := by
  induction k generalizing a with
  | zero => simp [matchingPasses]
  | succ k ih =>
    simp only [Nat.succ_add,matchingPasses]
    cases h : firstViolation order S z a τ with
    | some e => exact ih _
    | none => cases j <;> simp [matchingPasses,h]

def scanFuel (n m : ℕ) := 4*m*(100000*n*(m+1))^2
def scanDen (n m : ℕ) := 200000*n*(m+1)
def tolerance (n m : ℕ) := 1/(n:ℝ)/100000/((m:ℝ)+1)

theorem grid_match (r : V) {z : Sym2 V → ℝ} (hz : InSTPoly G z) :
    let n := Fintype.card V
    let m := (edges G).card
    ∃ hd : 0 < scanDen n m,
      let out := scanGrid G r z (tolerance n m) hd (scanFuel n m) (Grid.one V)
      out.real = matchTreeMarginals G z (tolerance n m) ∧
      out.bits ≤ scanFuel n m * scanDen n m := by
  let n := Fintype.card V
  let m := (edges G).card
  let τ := tolerance n m
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨r⟩
  have hd : 0 < scanDen n m := by unfold scanDen; positivity
  have eq : τ/2 = 1/(scanDen n m:ℝ) := by
    unfold τ tolerance scanDen; push_cast; field_simp; ring
  refine ⟨hd,?_⟩
  obtain ⟨val,b⟩ := scan_spec (G := G) r z hd eq (scanFuel n m) (Grid.one V)
  refine ⟨val.trans ?_,by simpa only [Grid.one,zero_add] using b⟩
  have pos : 0 < τ := by unfold τ tolerance; positivity
  have le : τ ≤ 1 := by
    have p : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold τ tolerance
    rw [div_le_iff₀ (by positivity),div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have good := (matchTreeMarginals_spec hz pos le).2
  let limit := ⌊4*(m:ℝ)*Real.log 2/τ^2⌋₊
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le
    (show limit ≤ scanFuel n m from manuscript_matching_fuel n m hn)
  have grid : (Grid.one V).real = fun _ => 1 := by funext e; simp [Grid.real,Grid.one]
  have h : matchingPasses (edges G).toList (trees G) z τ limit (fun _ => 1) =
      matchTreeMarginals G z τ := by simp [matchTreeMarginals,matchMarginals,limit,m]
  have hv : firstViolation (edges G).toList (trees G) z (matchTreeMarginals G z τ) τ = none := by
    simpa [firstViolation] using good
  rw [grid,hj,scans_add,h]
  cases j <;> simp only [matchingPasses,hv] <;> rfl

end
end MWISTMLST.Upgrade.Internal
