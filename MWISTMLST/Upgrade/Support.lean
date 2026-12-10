module

public import MWISTMLST.Upgrade.Guarantee

/-! From first-order stationarity and a two-tree cover to the rounding bounds. -/
@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

private theorem slope_antitone : AntitoneOn slope (Set.Ici 0) := by
  have hd (x : ℝ) : HasDerivAt slope (-x*(x+2)*Real.exp (-(x+x^2/2))) x := by
    have h := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).mul
      (((hasDerivAt_id x).add (((hasDerivAt_id x).pow 2).div_const 2)).neg.exp)
    change HasDerivAt slope ((0+1)*Real.exp (-(x+x^2/2))+
      (1+x)*(Real.exp (-(x+x^2/2)) * -(1 + (2:ℝ)*x^(2-1:ℕ)*1/2))) x at h
    convert h using 1; ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x _ => (hd x).continuousAt.continuousWithinAt
  · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
  · intro x hx
    have h : 0 ≤ x := interior_subset hx
    rw [(hd x).deriv]; nlinarith [mul_nonneg (mul_nonneg h (by linarith : 0 ≤ x+2))
      (Real.exp_pos (-(x+x^2/2))).le]

theorem tangent {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    phi t ≤ phi s + slope s*(t-s) := by
  have d : Differentiable ℝ phi := fun x => (derivPhi x).differentiableAt
  rcases le_total s t with h | h
  · have b := (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le d.continuous.continuousOn
      d.differentiableOn (C := slope s) (fun x hx => by
        have h' := (interior_subset hx : x ∈ Set.Icc s t).1
        rw [(derivPhi x).deriv]; exact slope_antitone hs (hs.trans h') h')
      s ⟨le_rfl,h⟩ t ⟨h,le_rfl⟩ h
    linarith
  · have b := (convex_Icc t s).mul_sub_le_image_sub_of_le_deriv d.continuous.continuousOn
      d.differentiableOn (C := slope s) (fun x hx => by
        have h' := (interior_subset hx : x ∈ Set.Icc t s)
        rw [(derivPhi x).deriv]; exact slope_antitone (ht.trans h'.1) hs h'.2)
      t ⟨le_rfl,h⟩ s ⟨h,le_rfl⟩ h
    linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A single degree form records the first-order test against every original tree. -/
def Stationary (G : SimpleGraph V) (w s : V → ℝ) (δ : ℝ) : Prop :=
  ∀ T ∈ trees G, (∑ v, w v * (slope (s v)*((degree T v:ℝ)-1-s v))) ≤ δ

theorem objectiveComparison {G : SimpleGraph V} {w s : V → ℝ} {δ : ℝ}
    (hG : G.Connected) (hw : ∀ v, 0 ≤ w v) (hs : ∀ v, 0 ≤ s v)
    (hn : 2 ≤ Fintype.card V) (st : Stationary G w s δ) :
    (1-Real.exp (-(3/2)))*optInt G w-δ ≤ ∑ v, w v*phi (s v) := by
  classical
  obtain ⟨T, hT, hmax⟩ := (trees G).exists_max_image (internalWeight w) (trees_nonempty hG)
  have heq : optInt G w = internalWeight w T := by
    refine le_antisymm (csSup_le ((trees_nonempty hG).to_set.image _) ?_) (tree_weight_le_optInt w hT)
    rintro _ ⟨U,hU,rfl⟩; exact hmax U hU
  have mono : MonotoneOn phi (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (derivPhi x).continuousAt.continuousWithinAt
    · exact fun x _ => (derivPhi x).differentiableAt.differentiableWithinAt
    · intro x hx; rw [(derivPhi x).deriv]
      exact (slopeBounds (interior_subset hx : x ∈ Set.Ici 0)).1
  have hloc (v : V) :
      (1-Real.exp (-(3/2)))*internalIndicator T v ≤
        phi (s v) + slope (s v)*((degree T v:ℝ)-1-s v) := by
    have hpos : (1:ℝ) ≤ degree T v := by exact_mod_cast tree_degree_pos hT hn v
    apply le_trans _ (tangent (hs v) (by linarith))
    unfold internalIndicator
    split_ifs with hv
    · have h1 : 1 ≤ (degree T v:ℝ)-1 := by
        have : (2:ℝ) ≤ degree T v := by exact_mod_cast hv
        linarith
      have h := mono (show (1:ℝ) ∈ Set.Ici 0 by norm_num) (by linarith : 0 ≤ (degree T v:ℝ)-1) h1
      rw [show phi 1 = 1-Real.exp (-(3/2)) by unfold phi; norm_num] at h
      simpa only [mul_one] using h
    · have he : degree T v = 1 := by have := tree_degree_pos hT hn v; omega
      simp [he, phi]
  have h := sum_le_sum (s := univ) (fun v _ => mul_le_mul_of_nonneg_left (hloc v) (hw v))
  simp only [mul_add, sum_add_distrib] at h
  simp_rw [show ∀ v, w v*((1-Real.exp (-(3/2)))*internalIndicator T v) =
    (1-Real.exp (-(3/2)))*(w v*internalIndicator T v) by intro; ring] at h
  rw [← mul_sum] at h
  rw [heq, ← obj_internalIndicator]; unfold obj
  linarith only [h, st T hT]

/-- A cover by two trees is sufficient for the weighted cancellation. This
also accounts for support leaves: each covering tree has positive degree there. -/
theorem coverCancellation {G H : SimpleGraph V} (sub : H ≤ G) (hn : 2 ≤ Fintype.card V)
    (w s : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hs : ∀ v, 0 ≤ s v) {δ : ℝ}
    (st : Stationary G w s δ) {A B : Finset (Sym2 V)} (ha : A ∈ trees H)
    (hb : B ∈ trees H) (hc : edges H ⊆ A ∪ B) :
    (∑ v, w v*(slope (s v)*(((max 1 (degree (edges H) v-1) : ℕ):ℝ)-2*s v-1))) ≤ 2*δ := by
  classical
  have lift {T} (ht : T ∈ trees H) : T ∈ trees G := by
    obtain ⟨S, hS, hT, he⟩ := mem_trees.mp ht
    exact mem_trees.mpr ⟨S,hS.trans sub,hT,he⟩
  have hpoint (v : V) : max 1 (degree (edges H) v-1)+1 ≤ degree A v+degree B v := by
    have hdeg : degree (edges H) v ≤ degree A v + degree B v := by
      unfold degree incident
      exact (card_le_card (filter_subset_filter _ hc)).trans (by rw [filter_union]; exact card_union_le ..)
    have := tree_degree_pos ha hn v
    have := tree_degree_pos hb hn v
    omega
  have hp (v : V) := mul_le_mul_of_nonneg_left
    (show ((max 1 (degree (edges H) v-1):ℕ):ℝ)-2*s v-1 ≤
      ((degree A v:ℝ)-1-s v)+((degree B v:ℝ)-1-s v) by
      have h : (((max 1 (degree (edges H) v-1):ℕ):ℝ)+1) ≤ (degree A v:ℝ)+degree B v := by
        exact_mod_cast hpoint v
      linarith) (mul_nonneg (hw v) (slopeBounds (hs v)).1)
  have h := sum_le_sum (s := univ) (fun v _ => hp v)
  simp only [mul_add, sum_add_distrib, mul_assoc] at h
  linarith only [h, st A (lift ha), st B (lift hb)]

end
end MWISTMLST.Upgrade.Internal
