module

public import Mathlib.Tactic

/-! Numerical and finite combinatorial steps in the positive-gain MLST proof. -/

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf

noncomputable abbrev eps : ℝ := 1 / 40000000
abbrev budget : ℝ := 10 ^ 18
noncomputable abbrev price : ℝ := 16 / (9 * 150)

/-- After deleting the cycle edge from i to i+1, just its two endpoints
can lose a cycle incidence. Count local surplus by summing degree minus two
and then restoring one for each leaf. Ports are kept in cyclic order. -/
def expandedSurplus {n : ℕ} [NeZero n] (used : Finset (Fin n)) (i : Fin n) : ℤ :=
  (used.card : ℤ) - 2 + (if i ∈ used then 0 else 1) +
    (if i + 1 ∈ used then 0 else 1)

theorem triangleExpansion : ∀ p : Finset (Fin 3), p.Nonempty →
    ∃ i, 1 ≤ expandedSurplus p i := by decide

theorem squareExpansion : ∀ p : Finset (Fin 4), p.Nonempty →
    ∃ i, 1 + (if (0 ∈ p ∨ 2 ∈ p) ∧ (1 ∈ p ∨ 3 ∈ p) then 1 else 0)
      ≤ expandedSurplus p i := by decide

/-- Exterior port losses under the component-joining exchanges; the
parameters are branch vertices, exchanges and surviving ports. -/
theorem badSquareCharge {b a d : ℕ} (hb : b = 0 ∨ b = 1)
    (ha : a ≤ 3) (hb1 : b = 1 → a ≤ 1) (hd : d + a ≤ 4) :
    2/3 * ((b : ℝ) + a - 2) + (d - 2)/9 + 1/2 ≤ 19/18 := by
  rcases hb with h | h
  · subst b; have := (show (d : ℝ) + a ≤ 4 by exact_mod_cast hd)
    have := (show (a : ℝ) ≤ 3 by exact_mod_cast ha); linarith
  · have := (show (a : ℝ) ≤ 1 by exact_mod_cast hb1 h)
    have := (show (d : ℝ) + a ≤ 4 by exact_mod_cast hd); subst b; linarith

theorem triangleCharge {b a d : ℕ} (hb : b = 0 ∨ b = 1)
    (ha : a ≤ 2) (hb1 : b = 1 → a = 0) (hd : d + a ≤ 3) :
    2/3 * ((b : ℝ) + a - 2) + (d - 2)/9 + 1/2 ≤ 7/18 := by
  rcases hb with h | h
  · subst b; have := (show (d : ℝ) + a ≤ 3 by exact_mod_cast hd)
    have := (show (a : ℝ) ≤ 2 by exact_mod_cast ha); linarith
  · have := hb1 h; subst b; subst a
    have := (show (d : ℝ) ≤ 3 by exact_mod_cast (by omega : d ≤ 3)); linarith

/-- Eliminate the paired charges for bad squares and triangles. -/
theorem cycleCount {s e j u Δ t ξ : ℝ} (hj : 0 ≤ j)
    (hprice : price * (e+j/2-4*(1/150)*s-u-1)-3*t ≤ Δ)
    (hport : s/6-(19/18)*e-(7/18)*j-u/9-2-5*t ≤ Δ)
    (hu : u ≤ 1821*ξ) (hΔ : Δ ≤ 7*ξ) (ht : t ≤ ξ/10) (h1 : 1 ≤ ξ/10) :
    s ≤ 20100*ξ := by unfold price at hprice; linarith

/-- The contradiction in the large reduced graph case, starting at the
candidate-tree inequalities. For an empty cycle family no LP is required. -/
theorem candidateGain {n K L N t ξ ℓ J u x nX s e j Δ : ℝ}
    (hK : 0 < K) (hn : n ≤ 25*K) (ht : t = n / budget) (ht1 : 1 ≤ t)
    (hξ : ξ = eps*K+10*t) (hj : 0 ≤ j)
    (hΔ : Δ = L-2/3*(K-ℓ))
    (hcore : 2*K-2-ℓ-J ≤ N) (hℓ : ℓ ≤ 9*ξ) (hJ : J ≤ 1800*ξ)
    (hu : u ≤ 1821*ξ) (hx : x ≤ 45045*ξ) (hX : nX ≤ 5*x+9*ξ/2)
    (hcycle : s = 0 ∨
      (price*(e+j/2-4*(1/150)*s-u-1)-3*t ≤ Δ ∧
      s/6-(19/18)*e-(7/18)*j-u/9-2-5*t ≤ Δ))
    (hgirth : 2/5*(N-x)-8/5*(14*ℓ+9*nX+48*s)-2*(1+nX) ≤ L) :
    (2/3+eps)*K ≤ L := by
  by_contra! hbad
  unfold eps at *
  unfold budget at ht
  have ht' : t ≤ ξ/10 := by linarith
  have h1 : 1 ≤ ξ/10 := by linarith
  have hΔ' : Δ ≤ 7*ξ := by linarith
  have hs : s ≤ 20100*ξ := by
    rcases hcycle with h | ⟨hp, hw⟩
    · linarith
    · exact cycleCount hj hp hw hu hΔ' ht' h1
  linarith only [hK, hn, ht, ht1, hξ, hcore, hℓ, hJ, hx, hX, hs, hgirth, hbad]

end MWISTMLST.Upgrade.Leaf
