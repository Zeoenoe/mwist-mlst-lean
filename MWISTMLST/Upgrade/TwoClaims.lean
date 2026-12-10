module

public import MWISTMLST.Upgrade.PieceHarmonic
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I]

/-- The two-child score: the piece wins both children, or an earlier
active piece wins a witness child and the designated piece wins a child
that the earlier piece did not cover. -/
def twoPay (D C₁ C₂ : Finset I) (J' : I → Finset I) (f : I) (l : List I) : ℝ :=
  gate (C₁ ∪ C₂) f (fun _ => 1) l +
    ∑ g ∈ D \ (C₁ ∩ C₂),
      let H := if g ∈ C₁ then C₂ else C₁
      gate (D ∪ J' g ∪ H) g (gate H f (fun _ => 1)) l

theorem twoPay_lower (w : I → ℝ) (S D C₁ C₂ : Finset I) (f : I) (J' : I → Finset I)
    (pos : ∀ i ∈ S, 0 < w i) (ds : D ⊆ S) (s₁ : C₁ ⊆ S) (s₂ : C₂ ⊆ S)
    (u₁ : ∑ i ∈ C₁, w i = 1) (u₂ : ∑ i ∈ C₂, w i = 1)
    (fd : f ∈ D) (f₁ : f ∈ C₁) (f₂ : f ∈ C₂)
    (witness : ∀ g ∈ D \ (C₁ ∩ C₂), g ∈ J' g ∧ J' g ⊆ S ∧ ∑ i ∈ J' g, w i = 1) :
    let d := ∑ i ∈ D, w i
    (8/9 : ℝ)*w f ≤ mean w S (twoPay D C₁ C₂ J' f) + w f/(9*d) := by
  classical
  intro d
  let mass := fun A : Finset I => ∑ i ∈ A, w i
  let X := D ∩ (C₁ ∩ C₂)
  let a := mass X
  let M := D \ (C₁ ∩ C₂)
  have mono {A B : Finset I} (ab : A ⊆ B) (bs : B ⊆ S) : mass A ≤ mass B :=
    sum_le_sum_of_subset_of_nonneg ab (fun i hi _ => (pos i (bs hi)).le)
  have un (A B : Finset I) : mass (A ∪ B) + mass (A ∩ B) = mass A + mass B :=
    sum_union_inter ..
  have dx : X ⊆ D := inter_subset_left
  have x₁ : X ⊆ C₁ := (inter_subset_right.trans inter_subset_left)
  have x₂ : X ⊆ C₂ := (inter_subset_right.trans inter_subset_right)
  have ad : a ≤ d := mono dx ds
  have a1 : a ≤ 1 := (mono x₁ s₁).trans_eq u₁
  have hd : 0 < d := sum_pos (fun i hi => pos i (ds hi)) ⟨f,fd⟩
  have mm : mass M = d-a := by
    have eq : D \ X = M := by ext i; simp [M,X]
    have h := sum_sdiff dx (f := w)
    rw [eq] at h
    change mass M + a = d at h
    linarith
  have wf := (pos f (ds fd)).le
  have inv {A : Finset I} {b : ℝ} (h : 0 < mass A) (hb : mass A ≤ b) :
      1/b ≤ 1/mass A := one_div_le_one_div_of_le h hb
  have u : mass (C₁ ∪ C₂) ≤ 2-a := by
    have hh : a ≤ mass (C₁ ∩ C₂) := mono inter_subset_right (inter_subset_left.trans s₁)
    have eq := un C₁ C₂
    change mass C₁ = 1 at u₁; change mass C₂ = 1 at u₂
    linarith
  have inside : w f/(2-a) ≤ mean w S (gate (C₁ ∪ C₂) f (fun _ => 1)) := by
    have h := mem_union_left C₂ f₁
    have ss := union_subset s₁ s₂
    rw [first_probability w S _ h ss pos]
    exact div_le_div_of_nonneg_left wf (sum_pos (fun i hi => pos i (ss hi)) ⟨f,h⟩) u
  let H := fun g => if g ∈ C₁ then C₂ else C₁
  let term := fun g => gate (D ∪ J' g ∪ H g) g (gate (H g) f (fun _ => 1))
  have row (g) (hg : g ∈ M) : w g*(w f/(2+d-a)) ≤ mean w S (term g) := by
    obtain ⟨gd,out⟩ := mem_sdiff.mp hg
    obtain ⟨gj,js,unit⟩ := witness g hg
    have hs : H g ⊆ S := by by_cases h : g ∈ C₁ <;> simp [H,h,s₁,s₂]
    have fh : f ∈ H g := by by_cases h : g ∈ C₁ <;> simp [H,h,f₁,f₂]
    have gh : g ∉ H g := by
      by_cases h : g ∈ C₁
      · simpa [H,h] using (fun k => out (mem_inter.mpr ⟨h,k⟩) : g ∉ C₂)
      · simpa [H,h] using h
    have hx : X ⊆ H g := by by_cases h : g ∈ C₁ <;> simp [H,h,x₁,x₂]
    have uh : mass (H g) = 1 := by by_cases h : g ∈ C₁ <;> simp [H,h,mass,u₁,u₂]
    let A := D ∪ J' g ∪ H g
    have sub := union_subset (union_subset ds js) hs
    have ga : g ∈ A := mem_union_left _ (mem_union_left _ gd)
    have inter : a ≤ mass ((D ∪ J' g) ∩ H g) :=
      mono (subset_inter (dx.trans subset_union_left) hx) (inter_subset_right.trans hs)
    have nonneg : 0 ≤ mass (D ∩ J' g) :=
      sum_nonneg fun i hi => (pos i (ds (mem_inter.mp hi).1)).le
    change mass (J' g) = 1 at unit
    have ua : mass A ≤ 2+d-a := by
      have h₁ := un D (J' g); have h₂ := un (D ∪ J' g) (H g)
      change mass A + _ = _ at h₂
      have md : mass D = d := rfl
      linarith
    have bound := inv (A := A) (sum_pos (fun i hi => pos i (sub hi)) ⟨g,ga⟩) ua
    change _ ≤ mean w S (gate A g (gate (H g) f (fun _ => 1)))
    rw [two_stage w S A (H g) ga gh fh subset_union_right sub pos]
    change _ ≤ w g / mass A * (w f / mass (H g))
    rw [uh,div_one]
    have p := mul_le_mul_of_nonneg_left bound (mul_nonneg (pos g (ds gd)).le wf)
    simpa only [div_eq_mul_inv,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using p
  have rows := sum_le_sum (s := M) row
  rw [← sum_mul] at rows
  change mass M * _ ≤ _ at rows
  rw [mm] at rows
  change _ ≤ mean w S (fun l => gate (C₁ ∪ C₂) f (fun _ => 1) l + ∑ g ∈ M, term g l) + _
  rw [mean_add,mean_sum w S pos]
  have price : (8/9 : ℝ) ≤ 1/(2-a)+(d-a)/(2+d-a)+1/(9*d) := by
    have p₁ : 0 < 2-a := by linarith
    have p₂ : 0 < 2+d-a := by linarith
    have cs := MLST.local_cauchy (2-a) d 3 1 p₁ hd
    have eq : 2-a+d = 2+d-a := by ring
    rw [eq] at cs
    norm_num at cs
    have add : (8/9 : ℝ) ≤ 16/(9*(2+d-a)) + (d-a)/(2+d-a) := by
      rw [show 16/(9*(2+d-a)) + (d-a)/(2+d-a) = (16/9+(d-a))/(2+d-a) by
        simp only [div_eq_mul_inv,mul_inv_rev]; ring]
      apply (le_div_iff₀ p₂).mpr; linarith
    simp only [div_eq_mul_inv,mul_inv_rev] at cs add ⊢
    linarith only [cs,add]
  have p := mul_le_mul_of_nonneg_right price wf
  simp only [div_eq_mul_inv,one_mul] at p inside rows ⊢
  linarith only [p,inside,rows]

/-- All cover families and the witness child for each active piece come
from the actual arcs of a feasible graph LP. -/
theorem column_two {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {B : ℕ} {r v i j : V} {y : PieceLP.Col V → ℝ}
    (feas : PieceLP.Feasible (PieceLP.columns G r B) r B y) {f : PieceLP.Col V}
    (hf : f ∈ PieceLP.support (PieceLP.columns G r B) y) (_distinct : i ≠ j)
    (hi : (i,v) ∈ f.2) (hj : (j,v) ∈ f.2) :
    let S := PieceLP.support (PieceLP.columns G r B) y
    let D := S.filter fun c => (c.2.filter fun e => e.2 = v).Nonempty
    let C := PieceLP.covers S
    ∃ witness : PieceLP.Col V → V,
      (∀ g ∈ D, (witness g,v) ∈ g.2) ∧
      (8/9 : ℝ)*y f ≤
        mean y S (twoPay D (C i) (C j) (fun g => C (witness g)) f) +
        y f/(9*(∑ g ∈ D, y g)) := by
  classical
  intro S D C
  have chooseChild (g) (hg : g ∈ D) : ∃ k, (k,v) ∈ g.2 := by
    obtain ⟨⟨k,u⟩,hu⟩ := (mem_filter.mp hg).2
    obtain ⟨edge,eq⟩ := mem_filter.mp hu
    exact ⟨k,eq ▸ edge⟩
  let kth := fun g => if h : g ∈ D then (chooseChild g h).choose else r
  have edge (g) (hg : g ∈ D) : (kth g,v) ∈ g.2 := by
    simpa [kth,hg] using (chooseChild g hg).choose_spec
  refine ⟨kth,edge,?_⟩
  have inT {g : PieceLP.Col V} {a : V} (ha : (a,v) ∈ g.2) : a ∈ PieceLP.tails g :=
    mem_image_of_mem Prod.fst ha
  have nr {g : PieceLP.Col V} (hg : g ∈ S) {a : V} (ha : (a,v) ∈ g.2) : a ≠ r := by
    have leg := (PieceLP.mem_columns.mp (mem_filter.mp hg).1).1
    exact fun h => leg.2.1 (h ▸ inT ha)
  exact twoPay_lower y S D (C i) (C j) f _ (fun g hg => (mem_filter.mp hg).2)
    (filter_subset _ _) (filter_subset _ _) (filter_subset _ _)
    (PieceLP.cover_mass feas (nr hf hi)) (PieceLP.cover_mass feas (nr hf hj))
    (mem_filter.mpr ⟨hf,⟨(i,v),mem_filter.mpr ⟨hi,rfl⟩⟩⟩)
    (mem_filter.mpr ⟨hf,inT hi⟩) (mem_filter.mpr ⟨hf,inT hj⟩) (fun g hg => by
      have gd := (mem_sdiff.mp hg).1
      have gs := (mem_filter.mp gd).1
      exact ⟨mem_filter.mpr ⟨gs,inT (edge g gd)⟩,filter_subset _ _,
        PieceLP.cover_mass feas (nr gs (edge g gd))⟩)

end
end MWISTMLST.Upgrade.Leaf.PieceRace
