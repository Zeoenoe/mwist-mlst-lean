module

public import MWISTMLST.Upgrade.FWIterations
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def unitGrid (x : Sym2 V → ℝ) (d : ℕ) :=
  ∀ e, ∃ a : ℕ, a ≤ d ∧ x e = (a:ℝ)/d

def fwDen (G : SimpleGraph V) := 800000*(edges G).card*(Fintype.card V)^2

omit [DecidableEq V] in
theorem rate_denom (G : SimpleGraph V) : fwRate G = 1/(fwDen G:ℝ) := by
  unfold fwRate precision curvature fwDen
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem move_grid {x : Sym2 V → ℝ} {d : ℕ} (hd : 0 < d) (hg : unitGrid x d)
    (T : Finset (Sym2 V)) (pos : 0 < fwDen G) : unitGrid (fwMove x T (fwRate G)) (d*fwDen G) := by
  let q := fwDen G
  intro e
  obtain ⟨a,ha,hx⟩ := hg e
  have le : (q-1)*a + d ≤ d*q := by
    have one := Nat.mul_le_mul_left (q-1) ha
    have hq : q-1+1 = q := Nat.sub_add_cancel pos
    have h := congrArg (fun j => j*d) hq
    nlinarith
  simp only [fwMove,Pi.add_apply,Pi.smul_apply,smul_eq_mul,rate_denom,hx,chi]
  have pq : (0:ℝ) < q := by exact_mod_cast pos
  change (∃ b : ℕ, b ≤ d*q ∧ (1-1/(q:ℝ))*((a:ℝ)/d)+1/q*
    (if e ∈ T then (1:ℝ) else 0) = b/((d*q:ℕ):ℝ))
  by_cases he : e ∈ T
  · refine ⟨(q-1)*a+d,le,?_⟩
    rw [ite_eq_left he]; push_cast [Nat.cast_sub (show 1 ≤ q from pos)]
    field_simp
  · refine ⟨(q-1)*a,by omega,?_⟩
    rw [ite_eq_right he]; push_cast [Nat.cast_sub (show 1 ≤ q from pos)]
    field_simp; ring

theorem run_grid (A : TreeOracle G) (w : V → ℝ) (pos : 0 < fwDen G) (k : ℕ)
    {x : Sym2 V → ℝ} {d : ℕ} (hd : 0 < d) (hg : unitGrid x d) :
    unitGrid (fwRun A w k x) (d * (fwDen G)^k) := by
  induction k generalizing x d with
  | zero => simpa [fwRun] using hg
  | succ k ih =>
    rw [fwRun]
    split
    · intro e
      obtain ⟨a,ha,hx⟩ := hg e
      refine ⟨a*fwDen G^(k+1),Nat.mul_le_mul_right _ ha,?_⟩
      rw [hx]
      push_cast
      field_simp
    · rw [pow_succ',← mul_assoc]
      exact ih (Nat.mul_pos hd pos) (move_grid hd hg _ pos)

theorem start_grid (A : TreeOracle G) (w : V → ℝ) (hn : 2 ≤ Fintype.card V)
    (k : ℕ) (T : Finset (Sym2 V)) :
    let d := fwDen G ^ k
    0 < d ∧ d.size ≤ 1+k*fwDen G ∧ unitGrid (fwRun A w k (chi T)) d := by
  have ht := A.valid (fun _ => 0)
  have cnt := card_le_card (tree_subset ht)
  rw [tree_card ht] at cnt
  have pos : 0 < fwDen G := by
    have h : 0 < (edges G).card := by omega
    unfold fwDen; positivity
  refine ⟨pow_pos pos _,?_,?_⟩
  · have h := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := fwDen G)).le k
    rw [← pow_mul] at h
    simpa [Nat.size_pow,Nat.mul_comm,Nat.add_comm] using Nat.size_le_size h
  · have grid : unitGrid (chi T) 1 := by
      intro e
      by_cases h : e ∈ T
      · exact ⟨1,le_rfl,by simp [chi,h]⟩
      · exact ⟨0,by decide,by simp [chi,h]⟩
    simpa only [one_mul] using run_grid A w pos k (by decide : 0 < 1) grid

theorem excess_grid (hn : 2 ≤ Fintype.card V) {x : Sym2 V → ℝ} (hx : InSTPoly G x)
    {d : ℕ} (hd : 0 < d) (hg : unitGrid x d) (v : V) :
    ∃ a : ℕ, a ≤ Fintype.card V * d ∧ excess G x v = (a:ℝ)/d := by
  choose f hf he using hg
  let s := ∑ e ∈ incident (edges G) v, f e
  obtain ⟨lo,hi⟩ := fw_box hn hx v
  have eq : excess G x v = (s:ℝ)/d - 1 := by
    unfold excess s; rw [Nat.cast_sum,Finset.sum_div]; simp_rw [he]
  rw [eq] at lo hi
  have pd : (0:ℝ) < d := by exact_mod_cast hd
  have hl : d ≤ s := by
    have h := (le_div_iff₀ pd).mp (show (1:ℝ) ≤ (s:ℝ)/d by linarith)
    exact_mod_cast (by linarith : (d:ℝ) ≤ s)
  have hh : s ≤ (Fintype.card V+1)*d := by
    exact_mod_cast (div_le_iff₀ pd).mp (show (s:ℝ)/d ≤ Fintype.card V + 1 by linarith)
  rw [add_mul,one_mul] at hh
  refine ⟨s-d, by omega,?_⟩
  rw [eq,Nat.cast_sub hl]; field_simp
/-- Numerator and denominator of the slope at a rational excess. -/
def slopePair (a d k : ℕ) : ℕ × ℕ :=
  ((d+a)*(2*d^2*k)^k,d*(2*d^2*k+2*a*d+a^2)^k)

theorem slopePair_spec {d k : ℕ} (a : ℕ) (hd : 0 < d) (hk : 0 < k) :
    0 < (slopePair a d k).2 ∧
    approxSlope k ((a:ℝ)/d) = ((slopePair a d k).1:ℝ)/(slopePair a d k).2 := by
  constructor
  · unfold slopePair; dsimp; positivity
  have h : (1 + ((a:ℝ)/d + (a/d)^2/2)/k)⁻¹ =
      (2*(d:ℝ)^2*k)/(2*d^2*k+2*a*d+(a:ℝ)^2) := by
    field_simp
    <;> ring
  unfold approxSlope slopePair
  rw [h,div_pow]
  dsimp only
  push_cast
  rw [show (1:ℝ)+a/d = (d+a)/d by field_simp]
  rw [div_mul_div_comm]

private theorem pair_bound {a d k L : ℕ} (ha : a ≤ 2^L) (hd : d ≤ 2^L) (hk : k ≤ 2^L) :
    2*d^2*k + 2*a*d + a^2 ≤ 2^(3*L+3) := by
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd 2)) hk
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hd
  have h3 := Nat.pow_le_pow_left ha 2
  have hp : 1 ≤ (2:ℕ)^L := Nat.one_le_pow L 2 (by decide)
  rw [pow_add,mul_comm 3 L,pow_mul]
  have step := Nat.mul_le_mul_left ((2^L)^2) hp
  nlinarith

theorem slopePair_bits {a d k L : ℕ} (ha : a ≤ 2^L) (hd : d ≤ 2^L) (hk : k ≤ 2^L) :
    let bits := L+1+(3*L+3)*k
    (slopePair a d k).1 ≤ 2^bits ∧ (slopePair a d k).2 ≤ 2^bits := by
  have b := pair_bound ha hd hk
  have dd : d+a ≤ 2^(L+1) := by rw [pow_succ]; omega
  have lo : 2*d^2*k ≤ 2^(3*L+3) := by omega
  unfold slopePair
  dsimp only
  rw [pow_add _ (L+1),pow_mul]
  exact ⟨Nat.mul_le_mul dd (Nat.pow_le_pow_left lo _),
    Nat.mul_le_mul ((Nat.le_add_right d a).trans dd) (Nat.pow_le_pow_left b _)⟩

end
end MWISTMLST.Upgrade.Internal
