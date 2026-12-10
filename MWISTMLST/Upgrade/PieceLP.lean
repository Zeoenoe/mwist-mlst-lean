module

public import MWISTMLST.Upgrade.AuxiliaryGroups
public import MWISTMLST.Upgrade.OrderRepair
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

abbrev Col (V : Type*) := V × Finset (V × V)
def tails (c : Col V) := c.2.image Prod.fst
def fan (c : Col V) (v : V) := (c.2.filter fun e => e.2 = v).card
abbrev credit := GroupTree.credit

/-- A piece consists only of its root and physical directed arcs. The
decreasing level certifies that following arcs terminates at this root. -/
def Legal (G : SimpleGraph V) (r : V) (c : Col V) : Prop :=
  c.2.Nonempty ∧ r ∉ tails c ∧ c.1 ∉ tails c ∧
  (∀ u v w, (u,v) ∈ c.2 → (u,w) ∈ c.2 → v = w) ∧
  (∀ e ∈ c.2, e.2 = c.1 ∨ e.2 ∈ tails c) ∧
  (∃ level : V → ℕ, ∀ e ∈ c.2, level e.2 < level e.1) ∧
  (c.1 ≠ r → ∃ w, G.Adj c.1 w ∧ (w,c.1) ∉ c.2)

def arcs (G : SimpleGraph V) : Finset (V × V) := by
  classical exact univ.filter fun e => G.Adj e.1 e.2

def columns (G : SimpleGraph V) (r : V) (B : ℕ) : Finset (Col V) := by
  classical
  let pool := (range (16+17*(B-1)+1)).biUnion fun j => (arcs G).powersetCard j
  exact (univ ×ˢ pool).filter (Legal G r)

theorem mem_columns {c : Col V} {r : V} {B : ℕ} :
    c ∈ columns G r B ↔ Legal G r c ∧ c.2 ⊆ arcs G ∧ c.2.card ≤ 16+17*(B-1) := by
  classical
  simp only [columns,mem_filter,mem_product,mem_univ,true_and,mem_biUnion,
    mem_range,mem_powersetCard]
  constructor
  · rintro ⟨⟨i,hi,sub,eq⟩,leg⟩; exact ⟨leg,sub,by omega⟩
  · rintro ⟨leg,sub,hc⟩; exact ⟨⟨_,by omega,sub,rfl⟩,leg⟩

def total (D : Finset (Col V)) (y : Col V → ℝ) (f : Col V → ℝ) :=
  ∑ c ∈ D, y c * f c

structure Feasible (D : Finset (Col V)) (r : V) (B : ℕ) (y : Col V → ℝ) : Prop where
  pos : ∀ c ∈ D, 0 ≤ y c
  cover : ∀ v, v ≠ r → total D y (fun c => if v ∈ tails c then 1 else 0) = 1
  budget : (B : ℝ) * (total D y (fun _ => 1) - 1) ≤ (Fintype.card V - 1 : ℕ)

def away (r : V) (c : Col V) : ℝ := if c.1 = r then 0 else 1

def ordinary (r : V) (D : Finset (Col V)) (y : Col V → ℝ) : ℝ :=
  1 - 2 * total D y (away r) + ∑ v : V,
    ((2/3 : ℝ) * total D y (fun c => credit 1 (fan c v)) +
      (total D y (fun c => fan c v) - 1)/9 +
      total D y (fun c => credit 2 (fan c v))/1800)

private def colOf (p : V → V) (a : V) (P : Multiset V) : Col V :=
  (a,P.toFinset.image fun u => (u,p u))

private theorem tails_col (p : V → V) (a : V) (P : Multiset V) :
    tails (colOf p a P) = P.toFinset := by
  ext u; simp [tails,colOf,Finset.image_image]

private theorem col_mem {p : V → V} {d : V → ℕ} {r a : V} {B : ℕ} {P : Multiset V}
    (hp : ∀ u, u ≠ r → G.Adj u (p u) ∧ d (p u) < d u)
    (notRoot : ∀ u ∈ P, u ≠ r) (hP : P ≠ 0) (cap : P.card ≤ 16+17*(B-1))
    (routed : GroupTree.pointsTo p a P) : colOf p a P ∈ columns G r B := by
  classical
  obtain ⟨u,hu⟩ := Multiset.exists_mem_of_ne_zero hP
  have mem (x y) : (x,y) ∈ (colOf p a P).2 ↔ x ∈ P ∧ p x = y := by simp [colOf]
  have notA : a ∉ P := by
    intro ha
    obtain ⟨m,hm,least⟩ := P.toFinset.exists_min_image d ⟨u,by simpa using hu⟩
    have hm' : m ∈ P := by simpa using hm
    have memp : p m ∈ P := (routed _ hm').elim (fun h => h ▸ ha) id
    exact (not_lt_of_ge (least _ (by simpa using memp))) (hp _ (notRoot _ hm')).2
  apply mem_columns.mpr
  refine ⟨⟨⟨_,(mem ..).mpr ⟨hu,rfl⟩⟩,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [tails_col]; exact fun h => notRoot _ (by simpa using h) rfl
  · rw [tails_col]; change a ∉ P.toFinset; simpa using notA
  · intro x y z h1 h2; exact ((mem ..).mp h1).2.symm.trans ((mem ..).mp h2).2
  · rintro ⟨x,y⟩ hy; obtain ⟨hx,rfl⟩ := (mem ..).mp hy
    rw [tails_col]; exact (routed x hx).imp_right (fun h => by simpa using h)
  · refine ⟨d,?_⟩; rintro ⟨x,y⟩ h; obtain ⟨hx,rfl⟩ := (mem ..).mp h
    exact (hp x (notRoot _ hx)).2
  · intro nr; refine ⟨p a,(hp a nr).1,?_⟩
    intro h; obtain ⟨hx,he⟩ := (mem ..).mp h
    have h1 := (hp _ (notRoot _ hx)).2; rw [he] at h1
    exact (not_lt_of_ge (hp a nr).2.le) h1
  · rintro ⟨x,y⟩ h; obtain ⟨hx,rfl⟩ := (mem ..).mp h
    exact mem_filter.mpr ⟨mem_univ _,(hp x (notRoot _ hx)).1⟩
  · exact card_image_le.trans (Multiset.toFinset_card_le _ |>.trans cap)

private theorem sumIndicator {C : Type*} [DecidableEq C] (D : Finset C)
    (M : Multiset C) (sub : ∀ c ∈ M, c ∈ D) (f : C → ℕ) :
    (∑ c ∈ D, M.count c * f c) = (M.map f).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons c M ih =>
    have hc := sub c (by simp)
    have rec' := ih (fun x hx => sub _ (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.count_cons,add_mul,sum_add_distrib,rec',Multiset.map_cons,Multiset.sum_cons]
    simp [hc,Finset.sum_ite_eq',ite_mul,add_comm]

private theorem childCount {T : Finset (Sym2 V)} (r : V) (p : V → V) (d : V → ℕ)
    (down : ∀ u, u ≠ r → d (p u) < d u)
    (eq : (({r}ᶜ : Finset V).image fun u => s(u,p u)) = T) (v : V) :
    degree T v = (({r}ᶜ : Finset V).filter fun u => p u = v).card +
      (if v = r then 0 else 1) := by
  classical
  let O := ({r}ᶜ : Finset V)
  let child := O.filter fun u => p u = v
  let own := O.filter fun u => u = v
  let e := fun u => s(u,p u)
  have inj : Set.InjOn e (O : Set V) := by
    intro i hi j hj he
    rcases Sym2.eq_iff.mp he with same|swap
    · exact same.1
    · have a := down i (by simpa [O] using hi)
      have b := down j (by simpa [O] using hj)
      rw [swap.2] at a; rw [← swap.1] at b; omega
  have incid : incident T v = (child ∪ own).image e := by
    ext edge
    constructor
    · intro hx
      obtain ⟨hx,hv⟩ := mem_filter.mp hx
      rw [← eq] at hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      refine mem_image.mpr ⟨i,?_,rfl⟩
      rcases Sym2.mem_iff.mp hv with h|h
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,h.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,h.symm⟩)
    · rintro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rcases mem_union.mp hi with h|h
      all_goals obtain ⟨hi,he⟩ := mem_filter.mp h
      · exact mem_filter.mpr ⟨eq ▸ mem_image_of_mem _ hi,Sym2.mem_iff.mpr (Or.inr he.symm)⟩
      · exact mem_filter.mpr ⟨eq ▸ mem_image_of_mem _ hi,Sym2.mem_iff.mpr (Or.inl he.symm)⟩
  have disj : Disjoint child own := by
    rw [disjoint_left]; intro x hx ho
    have nr : x ≠ r := by simpa [O] using (mem_filter.mp hx).1
    have ex : p x = x := ((mem_filter.mp hx).2 : p x = v).trans ((mem_filter.mp ho).2 : x = v).symm
    have dd := down x nr
    rw [ex] at dd; omega
  have sub : child ∪ own ⊆ O := union_subset (filter_subset ..) (filter_subset ..)
  have ownCard : own.card = if v = r then 0 else 1 := by
    by_cases h : v = r <;> simp [own,O,h,Finset.filter_eq']
  rw [degree,incid,card_image_of_injOn (inj.mono sub),card_union_of_disjoint disj,ownCard]

private theorem fan_col (p : V → V) (a v : V) (P : Multiset V) (nodup : P.Nodup) :
    fan (colOf p a P) v = P.countP (fun u => p u = v) := by
  classical
  let A := P.toFinset.filter fun u => p u = v
  have h : ((colOf p a P).2.filter (fun e => e.2 = v)) = A.image (fun u => (u,p u)) := by
    ext ⟨u,w⟩
    simp [A,colOf]; aesop
  rw [fan,h,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  rw [Multiset.countP_eq_card_filter]
  change A.val.card = _
  congr 1
  change P.dedup.filter _ = _
  rw [Multiset.dedup_eq_self.mpr nodup]

/-- Every input tree gives a feasible integer point of the graph-defined
cover LP. The mass on pieces rooted away from r is at most |T|/B. The
positive arcs are the parent edges of this very comparison tree. -/
theorem comparisonCover {T : Finset (Sym2 V)} (ht : T ∈ trees G) (r : V) {B : ℕ} (hB : 0 < B) :
    ∃ M : Multiset (Col V), (∀ c ∈ M, c ∈ columns G r B) ∧
      Feasible (columns G r B) r B (fun c => M.count c) ∧
      (B : ℝ) * total (columns G r B) (fun c => M.count c) (away r) ≤ T.card ∧
      (∀ c ∈ M, ∀ e ∈ c.2, s(e.1,e.2) ∈ T) ∧
      ∀ v s, ((degree T v - (if v = r then 0 else 1) - s : ℕ) : ℝ) ≤
        total (columns G r B) (fun c => M.count c) (fun c => credit s (fan c v)) := by
  classical
  obtain ⟨p,d,t,hp,hT,partition,remSmall,count,remUp,fullUp,prices⟩ :=
    GroupTree.routedPartition ht r hB
  let D := columns G r B
  let full := (t.cut B).1
  let R := (t.cut B).2
  let O := ({r}ᶜ : Finset V)
  have flat : full.sum + R = O.val := partition
  have subR : R ≤ O.val := by rw [← flat]; exact le_add_self
  have subP (P) (h : P ∈ full) : P ≤ O.val := by
    obtain ⟨rest,eq⟩ := Multiset.exists_cons_of_mem h
    rw [← flat,eq,Multiset.sum_cons]
    exact le_trans le_self_add le_self_add
  let anchor := fun P => if h : P ∈ full then ((fullUp P h).2.2).choose else r
  let f := fun P => colOf p (anchor P) P
  let remCol := colOf p r R
  let M := full.map f + (if R = 0 then 0 else {remCol})
  have incl {P : Multiset V} (h : P ≤ O.val) (x) (hx : x ∈ P) : x ≠ r := by
    have hv := Multiset.mem_of_le h hx
    simpa [O] using hv
  have subfull (P) (h : P ∈ full) : f P ∈ D := by
    obtain ⟨lo,hi,_⟩ := fullUp P h
    exact col_mem hp (incl (subP _ h)) (by intro eq; simp [eq] at lo; omega)
      hi (by simpa [anchor,h] using ((fullUp P h).2.2).choose_spec)
  have subrem (h : R ≠ 0) : remCol ∈ D :=
    col_mem hp (incl subR) h (by change R.card < B at remSmall; omega) remUp
  have subM : ∀ c ∈ M, c ∈ D := by
    intro c hc
    rcases Multiset.mem_add.mp hc with hf|hr
    · obtain ⟨P,h,rfl⟩ := Multiset.mem_map.mp hf; exact subfull P h
    · by_cases h : R = 0
      · simp [h] at hr
      · have eq : c = remCol := by simpa [h] using hr
        exact eq ▸ subrem h
  have moment (g : Col V → ℕ) :
      total D (fun c => M.count c) (fun c => (g c : ℝ)) = ((M.map g).sum : ℕ) := by
    unfold total
    rw [← sumIndicator D M subM g]
    push_cast; rfl
  have ineq : M.card ≤ full.card+1 := by by_cases h : R = 0 <;> simp [M,h]
  have awayN : (M.map (fun c : Col V => if c.1 = r then 0 else 1 : Col V → ℕ)).sum ≤ full.card := by
    let g : Col V → ℕ := fun c => if c.1 = r then 0 else 1
    have bound (s : Multiset (Col V)) : (s.map g).sum ≤ s.card := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s ih => simp [g] at *; split <;> omega
    have h := bound (full.map f)
    by_cases eq : R = 0 <;> simpa [M,eq,g,remCol,colOf] using h
  refine ⟨M,subM,⟨fun _ _ => Nat.cast_nonneg _,?_,?_⟩,?_,?_,?_⟩
  · intro v nr
    let g : Col V → ℕ := fun c => if v ∈ tails c then 1 else 0
    have one {P : Multiset V} (a) (h : P ≤ O.val) :
        g (colOf p a P) = P.count v := by
      by_cases hv : v ∈ P
      · simp [g,tails_col,hv,Multiset.count_eq_one_of_mem (Multiset.nodup_of_le h O.nodup) hv]
      · simp [g,tails_col,hv]
    have eqFull : ((full.map f).map g).sum = full.sum.count v := by
      rw [Multiset.map_map]
      have h1 := Multiset.map_congr rfl (fun P h => one (anchor P) (subP P h))
      calc
        _ = (full.map (Multiset.count v)).sum := congrArg Multiset.sum h1
        _ = _ := by simpa using (Multiset.count_sum (m := full) (f := id) (a := v)).symm
    have eqRem : ((if R = 0 then 0 else {remCol} : Multiset (Col V)).map g).sum = R.count v := by
      by_cases h : R = 0
      · simp [h]
      · simpa [h,remCol] using one r subR
    have hs : (M.map g).sum = 1 := by
      have h := congrArg (Multiset.count v) flat
      simp only [M,Multiset.map_add,Multiset.sum_add,eqFull,eqRem]
      rw [← Multiset.count_add,h]
      exact Multiset.count_eq_one_of_mem O.nodup (by simpa [O] using nr)
    simpa [g,hs, apply_ite] using moment g
  · have eq := moment (fun _ => 1)
    simp [Multiset.map_const'] at eq
    change (B:ℝ) * (total D (fun c => M.count c) (fun _ => 1) - 1) ≤ _
    rw [eq]
    have b : B * full.card ≤ Fintype.card V - 1 := by simpa [full,tree_card ht] using count
    have hb : (B:ℝ) * full.card ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast b
    have hm : (M.card : ℝ) ≤ full.card + 1 := by exact_mod_cast ineq
    nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) B)]
  · let g : Col V → ℕ := fun c => if c.1 = r then 0 else 1
    have e := moment g
    have eq : total D (fun c => M.count c) (away r) = ((M.map g).sum : ℕ) := by
      have fn : (fun c => ((g c : ℕ) : ℝ)) = away r := by
        funext c; by_cases h : c.1 = r <;> simp [g,away,h]
      rw [fn] at e; exact e
    rw [eq]
    exact_mod_cast (Nat.mul_le_mul_left B awayN).trans count
  · intro c hc e he
    have chosen (a : V) (P : Multiset V) (sub : P ≤ O.val) (he : e ∈ (colOf p a P).2) :
        s(e.1,e.2) ∈ T := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp he
      rw [← hT]
      exact mem_image_of_mem _ (Multiset.mem_of_le sub (Multiset.mem_toFinset.mp hu))
    rcases Multiset.mem_add.mp hc with h|h
    · obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp h; exact chosen _ _ (subP _ hP) he
    · by_cases eq : R = 0
      · simp [eq] at h
      · have h' : c = remCol := by simpa [eq] using h
        subst c; exact chosen _ _ subR he
  · intro v s
    let g := fun c => credit s (fan c v)
    have one (P : Multiset V) (a) (h : P ≤ O.val) :
        g (colOf p a P) = GroupTree.pieceValue p v s P :=
      congrArg (credit s) (fan_col p a v P (Multiset.nodup_of_le h O.nodup))
    have ef : ((full.map f).map g).sum = (full.map (GroupTree.pieceValue p v s)).sum := by
      rw [Multiset.map_map]
      exact congrArg Multiset.sum (Multiset.map_congr rfl (fun P h => one P (anchor P) (subP P h)))
    have er : ((if R = 0 then 0 else {remCol} : Multiset (Col V)).map g).sum =
        GroupTree.pieceValue p v s R := by
      by_cases h : R = 0
      · simp [h,GroupTree.pieceValue,GroupTree.credit]
      · simpa [h,remCol] using one R r subR
    rw [moment g]
    apply Nat.cast_le.mpr
    rw [childCount r p d (fun u h => (hp u h).2) hT v,Nat.add_sub_cancel]
    simpa only [M,Multiset.map_add,Multiset.sum_add,ef,er] using prices v s

end
end MWISTMLST.Upgrade.Leaf.PieceLP
