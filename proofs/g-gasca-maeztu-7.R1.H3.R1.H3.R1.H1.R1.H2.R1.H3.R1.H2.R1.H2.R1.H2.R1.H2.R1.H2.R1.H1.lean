import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.S_g_gasca_maeztu_7
abbrev Point := ℝ × ℝ
namespace Sparse
abbrev Cell := Point × Point
open Finset
open scoped Classical
noncomputable section
namespace PencilTrade
private theorem positive_first {a b c d e f : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (le : a ≤ d) (be : b ≤ e) (cf : c ≤ f) (eq : a * b * c = d * e * f) : a = d := by
  by_contra ne
  have ad := lt_of_le_of_ne le ne
  have l : a * b < d * e := (mul_lt_mul_of_pos_right ad hb).trans_le
    (mul_le_mul_of_nonneg_left be (ha.trans ad).le)
  have m : a * b * c < d * e * f := (mul_lt_mul_of_pos_right l hc).trans_le
    (mul_le_mul_of_nonneg_left cf (mul_pos (ha.trans ad) (hb.trans_le be)).le)
  exact m.ne eq

private theorem signed_eq {a b : ℝ} (sign : 0 < a ↔ 0 < b) (eq : |a| = |b|) : a = b := by
  by_cases h : 0 < a
  · rwa [abs_of_pos h,abs_of_pos (sign.mp h)] at eq
  rw [abs_of_nonpos (le_of_not_gt h),abs_of_nonpos (le_of_not_gt (mt sign.mpr h))] at eq
  exact neg_injective eq

/-- The support in a fixed sign block is an antichain. -/
theorem incomparable {a b c d e f : ℝ} (p : a * b * c = 1) (q : d * e * f = 1)
    (sa : 0 < a ↔ 0 < d) (sb : 0 < b ↔ 0 < e) (sc : 0 < c ↔ 0 < f)
    (ad : |a| ≤ |d|) (be : |b| ≤ |e|) (cf : |c| ≤ |f|) :
    a = d ∧ b = e ∧ c = f := by
  have nz : a * b * c ≠ 0 := by rw [p]; exact one_ne_zero
  have na : 0 < |a| := abs_pos.mpr (fun h => nz (by rw [h,zero_mul,zero_mul]))
  have nb : 0 < |b| := abs_pos.mpr (fun h => nz (by rw [h,mul_zero,zero_mul]))
  have nc : 0 < |c| := abs_pos.mpr (fun h => nz (by rw [h,mul_zero]))
  have eq : |a| * |b| * |c| = |d| * |e| * |f| := by
    simpa only [abs_mul] using congrArg abs (p.trans q.symm)
  refine ⟨signed_eq sa (positive_first na nb nc ad be cf eq),signed_eq sb ?_,signed_eq sc ?_⟩
  · apply positive_first nb nc na be cf ad
    linear_combination eq
  apply positive_first nc na nb cf ad be
  linear_combination eq

end PencilTrade
theorem pencil_orientation (m b : ℝ) (nz : m ≠ 0) :
    StrictMono (fun i : ℝ => m*i+b) ∨ StrictAnti (fun i : ℝ => m*i+b) := by
  rcases lt_or_gt_of_ne nz with neg|pos
  · right
    intro i j h
    change m * j + b < m * i + b
    linarith [mul_lt_mul_of_neg_left h neg]
  left
  intro i j h
  change m * i + b < m * j + b
  linarith [mul_lt_mul_of_pos_left h pos]

namespace PencilThree
variable {F : Point → Finset Cell}
def Simple (F : Point → Finset Cell) (I : Finset Point) (k : Point → Cell) : Prop :=
  ∀ i ∈ I, k i ∈ F i ∧ ∀ j ∈ I, k i ∈ F j → i = j
theorem Simple.inj {I : Finset Point} {k : Point → Cell} (h : Simple F I k) :
    Set.InjOn k ↑I := by
  intro i hi j hj e
  exact (h i hi).2 j hj (e.symm ▸ (h j hj).1)
def Fan (F : Point → Finset Cell) (I : Finset Point) (s t : Point → ℝ)
    (k : Point → Cell) : Prop :=
  Simple F I k ∧ ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧
    ∀ i ∈ I, t (k i).2 = α * s (k i).1 + β
def Selections (F : Point → Finset Cell) (I : Finset Point) (s t : Point → ℝ) : Prop :=
  ∃ k h l : Point → Cell, Fan F I s t k ∧ Fan F I s t h ∧ Fan F I s t l ∧
    Disjoint (I.image k) (I.image h) ∧
    Disjoint (I.image k) (I.image l) ∧
    Disjoint (I.image h) (I.image l)
structure Table (a b c d : Finset Point) (s t u : Point → ℝ)
    (F : Point → Finset Cell) (extra : ℝ) : Prop where
  na : a.card = 7
  nb : b.card = 7
  nc : c.card = 6
  nd : d.card = 6
  injS : Set.InjOn s ↑a
  injT : Set.InjOn t ↑b
  injU : Set.InjOn u ↑c
  sn : ∀ i ∈ a, s i ≠ 0
  tn : ∀ j ∈ b, t j ≠ 0
  un : ∀ k ∈ c, u k ≠ 0
  perms : ∀ i ∈ d, ∃ f : Point → Point, a.image f = b ∧
    F i = a.image (fun j => (j, f j)) ∧
    ∀ H : ℝ → ℝ, (∏ j ∈ a, H (t (f j) / s j)) =
      H extra * ∏ k ∈ c, H (u k)
def Test : Prop :=
  ∀ a b c d : Finset Point, ∀ s t u : Point → ℝ, ∀ F : Point → Finset Cell,
  ∀ extra : ℝ, Table a b c d s t u F extra →
  ∀ p ∈ c, (∀ i ∈ d, ∀ j ∈ d, ∀ e ∈ F i, e ∈ F j → t e.2 = u p * s e.1 → i = j) →
  ∀ q ∈ d, Selections F (d.erase q) s t → False

namespace Transport
abbrev Key := Bool × ℕ
def lane (D : Finset Key) (s : Bool) := D.filter fun p => p.1 = s
def rankIn (D : Finset Key) (p : Key) := ((lane D p.1).filter fun q => q.2 < p.2).card
variable {D : Finset Key} {i j : Key} {s : Bool}
set_option maxHeartbeats 750000 in
theorem bounded (hi : i ∈ D) : rankIn D i < (lane D i.1).card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,?_⟩
  intro h
  have w := (mem_filter.mp (h (mem_filter.mpr ⟨hi,rfl⟩))).2
  exact (Nat.lt_irrefl _) w
set_option maxHeartbeats 750000 in
theorem increases (hi : i ∈ D) (eq : i.1 = j.1) (lt : i.2 < j.2) :
    rankIn D i < rankIn D j := by
  unfold rankIn
  rw [← eq]
  apply card_lt_card
  constructor
  · intro p hp
    obtain ⟨h,l⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,l.trans lt⟩
  intro h
  have w := (mem_filter.mp (h (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,rfl⟩,lt⟩))).2
  exact (Nat.lt_irrefl _) w
set_option maxHeartbeats 750000 in
theorem recover (hj : j ∈ D) (eq : i.1 = j.1) (le : rankIn D i ≤ rankIn D j) :
    i.2 ≤ j.2 := by
  by_contra h
  exact Nat.not_le_of_gt (increases hj eq.symm (Nat.lt_of_not_ge h)) le
variable {α : Type}
variable {E Q : Finset α} {X Y Z : Finset Key} {x y z : α → Key}
structure Board (E : Finset α) (X Y Z : Finset Key) (x y z : α → Key) : Prop where
  sx : X.card = 7
  sy : Y.card = 7
  good : ∀ i ∈ E, x i ∈ X ∧ y i ∈ Y ∧ z i ∈ Z ∧ (z i).1 = ((x i).1 == (y i).1)
  anti : ∀ i ∈ E, ∀ j ∈ E,
    ((x i).1 = (x j).1 ∧ (x i).2 ≤ (x j).2) →
    ((y i).1 = (y j).1 ∧ (y i).2 ≤ (y j).2) →
    ((z i).1 = (z j).1 ∧ (z i).2 ≤ (z j).2) → i = j
structure Project (Q : Finset α) (X Y Z : Finset Key) (x y z : α → Key) : Prop where
  size : Q.card = 7
  fst : Q.image x = X
  snd : Q.image y = Y
  trd : Q.image z = Z

end Transport
end PencilThree
end
end Sparse
end OMA.S_g_gasca_maeztu_7

/-! Finite signed ranks for the two pencil tests. Every order, multiplicity and
antichain assertion is expressed without the real coordinate chart. -/
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
noncomputable section
open Finset
open scoped Classical
abbrev Tag := Bool × ℕ
def label (D : Finset ℝ) (x : ℝ) : Tag :=
  (decide (0 < x), (D.filter fun y => (0 < y ↔ 0 < x) ∧ |y| < |x|).card)
def mag (i j : Tag) : Prop := i.1 = j.1 ∧ i.2 ≤ j.2
def before (i j : Tag) : Prop :=
  (i.1 = false ∧ j.1 = true) ∨
  (i.1 = true ∧ j.1 = true ∧ i.2 < j.2) ∨
  (i.1 = false ∧ j.1 = false ∧ j.2 < i.2)
def rev (i j : Tag) : Prop :=
  (i.1 = false ∧ j.1 = true) ∨
  (i.1 = true ∧ j.1 = true ∧ j.2 < i.2) ∨
  (i.1 = false ∧ j.1 = false ∧ i.2 < j.2)
variable {D : Finset ℝ} {x y : ℝ}
theorem label_bound (hd : D.card ≤ 7) (hx : x ∈ D) : (label D x).2 < 7 := by
  simp only [label]
  refine lt_of_lt_of_le (card_lt_card ⟨filter_subset ..,?_⟩) hd
  intro bad
  exact (lt_irrefl |x|) (mem_filter.mp (bad hx)).2.2
theorem magnitude_iff (hx : x ∈ D) (_hy : y ∈ D) (same : 0 < x ↔ 0 < y) :
    (label D x).2 < (label D y).2 ↔ |x| < |y| := by
  constructor
  · intro h
    by_contra! n
    apply not_lt_of_ge _ h
    apply card_le_card
    intro z hz
    obtain ⟨zd,e,lt⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨zd,e.trans same.symm,lt.trans_le n⟩
  intro h
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨zd,e,lt⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨zd,e.trans same,lt.trans h⟩
  intro bad
  have hit := bad (mem_filter.mpr ⟨hx,same,h⟩)
  exact (lt_irrefl |x|) (mem_filter.mp hit).2.2
theorem same_sign (eq : (label D x).1 = (label D y).1) : 0 < x ↔ 0 < y := by
  by_cases px : 0 < x <;> by_cases py : 0 < y <;> simp [label,px,py] at *
theorem mag_le (hx : x ∈ D) (hy : y ∈ D) (le : mag (label D x) (label D y)) :
    |x| ≤ |y| :=
  le_of_not_gt (fun lt => (not_lt_of_ge le.2) ((magnitude_iff hy hx (same_sign le.1).symm).mpr lt))
theorem label_inj (D : Finset ℝ) : Set.InjOn (label D) ↑D := by
  intro x hx y hy eq
  have xx : mag (label D x) (label D y) := by rw [eq];exact ⟨rfl,le_rfl⟩
  have yy : mag (label D y) (label D x) := by rw [eq];exact ⟨rfl,le_rfl⟩
  have same := same_sign xx.1
  have abs := le_antisymm (mag_le hx hy xx) (mag_le hy hx yy)
  by_cases xp : 0 < x
  · rwa [abs_of_pos xp,abs_of_pos (same.mp xp)] at abs
  rw [abs_of_nonpos (le_of_not_gt xp),abs_of_nonpos (le_of_not_gt (mt same.mpr xp))] at abs
  exact neg_injective abs
theorem before_iff (hx : x ∈ D) (hy : y ∈ D) :
    before (label D x) (label D y) ↔ x < y := by
  by_cases px : 0 < x
  · by_cases py : 0 < y
    · have e := magnitude_iff hx hy (iff_of_true px py)
      rw [abs_of_pos px,abs_of_pos py] at e
      simpa [before,label,px,py] using e
    simp [before,label,px,py,not_lt_of_ge ((le_of_not_gt py).trans px.le)]
  by_cases py : 0 < y
  · simp [before,label,px,py,(le_of_not_gt px).trans_lt py]
  have e := magnitude_iff hy hx (iff_of_false py px)
  rw [abs_of_nonpos (le_of_not_gt py),abs_of_nonpos (le_of_not_gt px),neg_lt_neg_iff] at e
  simpa [before,label,px,py] using e
theorem rev_iff (hx : x ∈ D) (hy : y ∈ D) (nx : x ≠ 0) (ny : y ≠ 0) :
    rev (label D x) (label D y) ↔ x⁻¹ < y⁻¹ := by
  rcases lt_or_gt_of_ne nx with px|px <;> rcases lt_or_gt_of_ne ny with py|py
  · have e := (inv_lt_inv_of_neg px py)
    rw [e]
    have k := magnitude_iff hx hy (iff_of_false (not_lt_of_ge px.le) (not_lt_of_ge py.le))
    rw [abs_of_neg px,abs_of_neg py,neg_lt_neg_iff] at k
    simpa [rev,label,not_lt_of_ge px.le,not_lt_of_ge py.le] using k
  · have lt : x⁻¹ < y⁻¹ := (inv_lt_zero.mpr px).trans (inv_pos.mpr py)
    simp [rev,label,not_lt_of_ge px.le,py,lt]
  · have lt : ¬ x⁻¹ < y⁻¹ := not_lt_of_ge ((inv_lt_zero.mpr py).trans (inv_pos.mpr px)).le
    simp [rev,label,px,not_lt_of_ge py.le,lt]
  rw [inv_lt_inv₀ px py]
  have k := magnitude_iff hy hx (iff_of_true py px)
  rw [abs_of_pos px,abs_of_pos py] at k
  simpa [rev,label,px,py] using k
section
variable {ι : Type} [DecidableEq ι]
def monotone (I : Finset ι) (f g : ι → ι → Prop) : Prop :=
  (∀ i ∈ I, ∀ j ∈ I, f i j ↔ g i j) ∨ (∀ i ∈ I, ∀ j ∈ I, f i j ↔ g j i)
def Ray (F : ι → Finset (ι × ι)) (I : Finset ι)
    (x y : ι → Tag) (z : ι × ι → Tag) (k : ι → ι × ι) : Prop :=
  (∀ i ∈ I, k i ∈ F i ∧ ∀ j ∈ I, k i ∈ F j → i = j) ∧
  monotone I (fun i j => before (x (k i).1) (x (k j).1))
    (fun i j => rev (y (k i).2) (y (k j).2)) ∧
  monotone I (fun i j => rev (x (k i).1) (x (k j).1))
    (fun i j => before (z (k i)) (z (k j)))
structure Data (a b c d : Finset ι) (x y u : ι → Tag) (z : ι × ι → Tag)
    (F : ι → Finset (ι × ι)) (spare : Tag) : Prop where
  na : a.card = 7
  nb : b.card = 7
  nc : c.card = 6
  nd : d.card = 6
  valid : (∀ i ∈ a, (x i).2 < 7) ∧ (∀ j ∈ b, (y j).2 < 7) ∧
    (∀ l ∈ c, (u l).2 < 7) ∧ spare.2 < 7
  inj : Set.InjOn x ↑a ∧ Set.InjOn y ↑b ∧ Set.InjOn u ↑c
  good : ∀ e ∈ d.biUnion F, ((x e.1).1 = (y e.2).1 ↔ (z e).1 = true) ∧
    (z e = spare ∨ ∃ l ∈ c, z e = u l)
  anti : ∀ e ∈ d.biUnion F, ∀ f ∈ d.biUnion F,
    mag (x e.1) (x f.1) → mag (y e.2) (y f.2) → mag (z e) (z f) → e = f
  perm : ∀ i ∈ d, ∃ f : ι → ι, a.image f = b ∧ F i = a.image (fun j => (j, f j)) ∧
    ∀ r : Tag, (a.filter (fun j => z (j,f j) = r)).card =
      (if spare = r then 1 else 0) + (c.filter (fun l => u l = r)).card
end
variable {a b c d I : Finset Point} {s t u : Point → ℝ} {F : Point → Finset Cell}
    {w : ℝ} {k : Point → Cell} {e : Cell}
def ratios (c : Finset Point) (u : Point → ℝ) (w : ℝ) := insert w (c.image u)
def cols (b : Finset Point) (t : Point → ℝ) := b.image fun j => (t j)⁻¹
def slope (s t : Point → ℝ) (e : Cell) := t e.2 / s e.1
theorem mem_ratios {i : Point} (hi : i ∈ c) : u i ∈ ratios c u w :=
  mem_insert_of_mem (mem_image_of_mem _ hi)
theorem mem_cols {i : Point} (hi : i ∈ b) : (t i)⁻¹ ∈ cols b t :=
  mem_image_of_mem (fun j => (t j)⁻¹) hi
theorem cell_ok (h : Table a b c d s t u F w) (he : e ∈ d.biUnion F) :
    e.1 ∈ a ∧ e.2 ∈ b ∧ slope s t e ∈ ratios c u w := by
  obtain ⟨i,hi,ei⟩ := mem_biUnion.mp he
  obtain ⟨f,fb,ef,prod⟩ := h.perms i hi
  rw [ef] at ei
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ei
  refine ⟨hj,fb ▸ mem_image_of_mem f hj,?_⟩
  change t (f j) / s j ∈ ratios c u w
  by_contra bad
  let H := fun r => if r ∈ ratios c u w then (1:ℝ) else 0
  have ok : H w = 1 := if_pos (mem_insert_self ..)
  have cu : (∏ l ∈ c, H (u l)) = 1 :=
    prod_eq_one fun _ hl => if_pos (mem_ratios hl)
  have no : (∏ l ∈ a, H (t (f l) / s l)) = 0 :=
    prod_eq_zero hj (if_neg bad)
  rw [prod H,cu,ok,one_mul] at no
  exact one_ne_zero no
theorem multiplicity (h : Table a b c d s t u F w) (i : Point) (hi : i ∈ d)
    (K : Finset ℝ) :
    ∃ f : Point → Point, a.image f = b ∧ F i = a.image (fun j => (j,f j)) ∧
    ∀ r : Tag, (a.filter (fun j => label K (slope s t (j,f j)) = r)).card =
      (if label K w = r then 1 else 0) + (c.filter (fun l => label K (u l) = r)).card := by
  obtain ⟨f,fb,ef,prod⟩ := h.perms i hi
  refine ⟨f,fb,ef,fun r => ?_⟩
  let H := fun z => if label K z = r then (2:ℝ) else 1
  have count (A : Finset Point) (v : Point → ℝ) :
      2 ^ (A.filter fun i => label K (v i) = r).card = ∏ i ∈ A, H (v i) := by
    rw [← prod_const,prod_filter]
  apply (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
  change (2:ℝ) ^ (a.filter (fun j => label K (t (f j) / s j) = r)).card = _
  dsimp only
  rw [pow_add,count a (fun j => t (f j) / s j),count c u,prod H]
  have hw : H w = (2:ℝ) ^ (if label K w = r then 1 else 0 : ℕ) := by
    by_cases hw : label K w = r <;> simp [H,hw]
  rw [hw]
theorem parity {A B C : Finset ℝ} (nx : x ≠ 0) (ny : y ≠ 0) :
    ((label A x).1 = (label B y⁻¹).1 ↔ (label C (y / x)).1 = true) := by
  rcases lt_or_gt_of_ne nx with px|px <;> rcases lt_or_gt_of_ne ny with py|py <;>
    simp [label,inv_pos,div_pos_iff,px,py,not_lt_of_ge px.le,not_lt_of_ge py.le]
theorem product_one (nx : x ≠ 0) (ny : y ≠ 0) : x * y⁻¹ * (y / x) = 1 := by
  field_simp
set_option maxHeartbeats 1000000 in
theorem of_table (h : Table a b c d s t u F w) :
    Data a b c d (label (a.image s) ∘ s) (fun i => label (cols b t) (t i)⁻¹)
      (label (ratios c u w) ∘ u) (label (ratios c u w) ∘ slope s t) F
      (label (ratios c u w) w) := by
  have kr : (ratios c u w).card ≤ 7 := by
    unfold ratios
    exact (card_insert_le ..).trans (Nat.add_le_add_right
      (card_image_le.trans h.nc.le) 1)
  refine ⟨h.na,h.nb,h.nc,h.nd,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,fun i hi => multiplicity h i hi _⟩
  · exact fun _ hi => label_bound (card_image_le.trans h.na.le) (mem_image_of_mem _ hi)
  · exact fun _ hi => label_bound (card_image_le.trans h.nb.le) (mem_cols (t:=t) hi)
  · exact fun _ hi => label_bound kr (mem_ratios (w:=w) (u:=u) hi)
  · exact label_bound kr (mem_insert_self ..)
  · exact fun _ hi _ hj eq => h.injS hi hj
      (label_inj _ (mem_image_of_mem s hi) (mem_image_of_mem s hj) eq)
  · exact fun _ hi _ hj eq => h.injT hi hj
      (inv_injective (label_inj _ (mem_cols (t:=t) hi) (mem_cols (t:=t) hj) eq))
  · exact fun _ hi _ hj eq => h.injU hi hj
      (label_inj _ (mem_ratios (w:=w) (u:=u) hi) (mem_ratios (w:=w) (u:=u) hj) eq)
  · intro e he
    obtain ⟨ea,eb,er⟩ := cell_ok h he
    refine ⟨parity (h.sn _ ea) (h.tn _ eb),?_⟩
    rcases mem_insert.mp er with eq|ex
    · left
      exact congrArg (label (ratios c u w)) eq
    obtain ⟨l,hl,eq⟩ := mem_image.mp ex
    exact Or.inr ⟨l,hl,congrArg (label (ratios c u w)) eq.symm⟩
  intro e he f hf le lt lu
  obtain ⟨ea,eb,er⟩ := cell_ok h he
  obtain ⟨fa,fb,fr⟩ := cell_ok h hf
  obtain ⟨x,y,_⟩ := PencilTrade.incomparable
    (product_one (h.sn _ ea) (h.tn _ eb)) (product_one (h.sn _ fa) (h.tn _ fb))
    (same_sign le.1) (same_sign lt.1) (same_sign lu.1)
    (mag_le (mem_image_of_mem s ea) (mem_image_of_mem s fa) le)
    (mag_le (mem_cols (t:=t) eb) (mem_cols (t:=t) fb) lt) (mag_le er fr lu)
  exact Prod.ext (h.injS ea fa x) (h.injT eb fb (inv_injective y))
theorem ordered {f g : Point → Point → Prop} {p q : Point → ℝ} {m l : ℝ}
    (u : ∀ i ∈ I, ∀ j ∈ I, f i j ↔ p i < p j)
    (v : ∀ i ∈ I, ∀ j ∈ I, g i j ↔ q i < q j)
    (n : m ≠ 0) (e : ∀ i ∈ I, q i = m * p i + l) :
    monotone I f g := by
  rcases pencil_orientation m l n with pos|neg
  · left
    intro i hi j hj
    rw [u i hi j hj,v i hi j hj,e i hi,e j hj]
    exact pos.lt_iff_lt.symm
  right
  intro i hi j hj
  rw [u i hi j hj,v j hj i hi,e i hi,e j hj]
  exact neg.lt_iff_gt.symm
set_option maxHeartbeats 700000 in
theorem of_fan (h : Table a b c d s t u F w) (sub : I ⊆ d) (fan : Fan F I s t k) :
    Ray F I (label (a.image s) ∘ s) (fun i => label (cols b t) (t i)⁻¹)
      (label (ratios c u w) ∘ slope s t) k := by
  obtain ⟨simpk,m,l,mn,ln,eq⟩ := fan
  have ok (i) (hi : i ∈ I) :=
    cell_ok h (mem_biUnion.mpr ⟨i,sub hi,(simpk i hi).1⟩)
  have xi (i) (hi : i ∈ I) : s (k i).1 ∈ a.image s := mem_image_of_mem _ (ok i hi).1
  have xnz (i) (hi : i ∈ I) := h.sn _ (ok i hi).1
  have ynz (i) (hi : i ∈ I) := h.tn _ (ok i hi).2.1
  refine ⟨simpk,?_,?_⟩
  · refine ordered (p:=fun i => s (k i).1) (q:=fun i => t (k i).2) ?_ ?_ mn eq
    · exact fun i hi j hj => before_iff (xi i hi) (xi j hj)
    intro i hi j hj
    have r := rev_iff (mem_cols (t:=t) (ok i hi).2.1) (mem_cols (t:=t) (ok j hj).2.1)
      (inv_ne_zero (ynz i hi)) (inv_ne_zero (ynz j hj))
    rw [inv_inv,inv_inv] at r
    exact r
  refine ordered (p:=fun i => (s (k i).1)⁻¹) (q:=fun i => slope s t (k i))
    (l:=m) ?_ ?_ ln ?_
  · exact fun i hi j hj => rev_iff (xi i hi) (xi j hj) (xnz i hi) (xnz j hj)
  · exact fun i hi j hj => before_iff (ok i hi).2.2 (ok j hj).2.2
  intro i hi
  unfold slope
  rw [eq i hi,add_div,mul_div_cancel_right₀ _ (xnz i hi),div_eq_mul_inv,add_comm]
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
noncomputable section
open Finset
open scoped Classical
section
variable {ι : Type} [DecidableEq ι]
variable {a b c d : Finset ι} {x y u : ι → Tag} {z : ι × ι → Tag}
  {F : ι → Finset (ι × ι)} {spare : Tag}
theorem Data.left_mem (h : Data a b c d x y u z F spare) {e : ι × ι}
    (he : e ∈ d.biUnion F) : e.1 ∈ a := by
  obtain ⟨i,hi,ei⟩ := mem_biUnion.mp he
  obtain ⟨f,_,ef,_⟩ := h.perm i hi
  rw [ef] at ei
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ei
  exact hj
theorem bool_eq {i j k : Bool} (h : i = j ↔ i = k) : j = k := by
  cases i <;> cases j <;> cases k <;> simp_all
theorem Data.single (h : Data a b c d x y u z F spare)
    {e f : ι × ι} (he : e ∈ d.biUnion F) (hf : f ∈ d.biUnion F)
    (r : e.1 = f.1) (t : z e = z f) : e = f := by
  have left := (h.good e he).1
  rw [r,t] at left
  have signs := bool_eq (left.trans (h.good f hf).1.symm)
  rcases le_total (y e.2).2 (y f.2).2 with le|le
  · exact h.anti e he f hf (by rw [r]; exact ⟨rfl,le_rfl⟩) ⟨signs,le⟩
      (by rw [t]; exact ⟨rfl,le_rfl⟩)
  exact (h.anti f hf e he (by rw [r]; exact ⟨rfl,le_rfl⟩) ⟨signs.symm,le⟩
      (by rw [t]; exact ⟨rfl,le_rfl⟩)).symm
theorem Data.frequency (h : Data a b c d x y u z F spare) (i : ι) (hi : i ∈ d)
    (r : Tag) :
    ((F i).filter fun e => z e = r).card =
      (if spare = r then 1 else 0) + (c.filter fun j => u j = r).card := by
  obtain ⟨f,_,ef,per⟩ := h.perm i hi
  have inj : Function.Injective (fun j => (j,f j)) := fun _ _ eq => congrArg Prod.fst eq
  rw [ef,filter_image,card_image_of_injective _ inj]
  exact per r
theorem marked_once (h : Data a b c d x y u z F spare) {p : ι} (hp : p ∈ c)
    (single : ∀ i ∈ d, ∀ j ∈ d, ∀ e ∈ F i, e ∈ F j → z e = u p → i = j) :
    spare ≠ u p := by
  intro dup
  let E := fun i => (F i).filter fun e => z e = u p
  have dis : Set.PairwiseDisjoint (↑d : Set ι) E := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun e ei ej =>
      ne (single i hi j hj e (mem_filter.mp ei).1 (mem_filter.mp ej).1 (mem_filter.mp ei).2)
  have many : 12 ≤ (d.biUnion E).card := by
    rw [card_biUnion dis]
    have low : 0 < (c.filter fun j => u j = u p).card :=
      card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    calc
      12 = ∑ _i ∈ d, (2 : ℕ) := by rw [sum_const,smul_eq_mul,h.nd]
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        unfold E
        rw [h.frequency i hi,if_pos dup]
        omega
  have ok (e) (he : e ∈ d.biUnion E) : e ∈ d.biUnion F ∧ z e = u p := by
    obtain ⟨i,hi,ei⟩ := mem_biUnion.mp he
    exact ⟨mem_biUnion.mpr ⟨i,hi,(mem_filter.mp ei).1⟩,(mem_filter.mp ei).2⟩
  have inj : Set.InjOn Prod.fst (↑(d.biUnion E) : Set (ι × ι)) := by
    intro e he f hf eq
    exact h.single (ok _ he).1 (ok _ hf).1 eq ((ok _ he).2.trans (ok _ hf).2.symm)
  have sub : (d.biUnion E).image Prod.fst ⊆ a := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    exact h.left_mem (ok e he).1
  have few := card_le_card sub
  rw [card_image_of_injOn inj,h.na] at few
  omega

end
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
noncomputable section
open Finset Transport
open scoped Classical
section
variable {ι : Type} [DecidableEq ι]
variable {a b c d : Finset ι} {x y u : ι → Tag} {z : ι × ι → Tag}
  {F : ι → Finset (ι × ι)} {spare : Tag}
set_option maxHeartbeats 1000000 in
theorem Data.project (h : Data a b c d x y u z F spare) (i : ι) (hi : i ∈ d) :
    Project (F i) (a.image x) (b.image y) (insert spare (c.image u))
      (fun e => x e.1) (fun e => y e.2) z := by
  obtain ⟨f,ef,hf,_⟩ := h.perm i hi
  have inj : Function.Injective (fun j => (j,f j)) := fun _ _ e => congrArg Prod.fst e
  constructor
  · rw [hf,card_image_of_injective _ inj,h.na]
  · rw [hf,image_image]; rfl
  · rw [hf,← ef,image_image,image_image]; rfl
  ext r
  constructor
  · intro hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    rcases (h.good _ (mem_biUnion.mpr ⟨i,hi,he⟩)).2 with eq|⟨j,hj,eq⟩
    · exact mem_insert.mpr (Or.inl eq)
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨j,hj,eq.symm⟩))
  intro hr
  have pos : 0 < ((F i).filter fun e => z e = r).card := by
    rw [h.frequency i hi]
    rcases mem_insert.mp hr with rfl|hc
    · rw [if_pos rfl]
      omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    have : 0 < (c.filter fun l => u l = u j).card :=
      card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
    omega
  obtain ⟨e,he⟩ := card_pos.mp pos
  exact mem_image.mpr ⟨e,mem_filter.mp he⟩
set_option maxHeartbeats 1000000 in
theorem Data.board (h : Data a b c d x y u z F spare) :
    Board (d.biUnion F) (a.image x) (b.image y) (insert spare (c.image u))
      (fun e => x e.1) (fun e => y e.2) z := by
  refine ⟨(card_image_of_injOn h.inj.1).trans h.na,
    (card_image_of_injOn h.inj.2.1).trans h.nb,?_,h.anti⟩
  intro e he
  obtain ⟨i,hi,ei⟩ := mem_biUnion.mp he
  have t := h.project _ hi
  refine ⟨?_,?_,?_,?_⟩
  · rw [← t.fst]; exact mem_image_of_mem _ ei
  · rw [← t.snd]; exact mem_image_of_mem _ ei
  · rw [← t.trd]; exact mem_image_of_mem _ ei
  have w := (h.good _ he).1
  cases a : (x e.1).1 <;> cases b : (y e.2).1 <;> cases c : (z e).1 <;>
    simp [a,b,c] at w ⊢
def MarkedRays : Prop :=
  ∀ a b c d : Finset ι, ∀ x y u : ι → Tag, ∀ z : ι × ι → Tag,
  ∀ F : ι → Finset (ι × ι), ∀ spare : Tag, Data a b c d x y u z F spare →
  let simple := fun p => ∀ i ∈ d, ∀ j ∈ d, ∀ e ∈ F i, e ∈ F j → z e = u p → i = j
  (∃ p ∈ c, spare ≠ u p ∧ simple p ∧ ∃ q ∈ d,
        let I := d.erase q
        ∃ k h l, Ray F I x y z k ∧ Ray F I x y z h ∧ Ray F I x y z l ∧
          Disjoint (I.image k) (I.image h) ∧
          Disjoint (I.image k) (I.image l) ∧
          Disjoint (I.image h) (I.image l)) → False

end
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport
noncomputable section
open scoped Classical
abbrev V := Tag × Tag × Tag
abbrev Face := Finset V
abbrev Batch := Finset Face
def x₀ (p : V) := p.1
def y₀ (p : V) := p.2.1
def z₀ (p : V) := p.2.2
def tt (D : Finset Tag) (p : Tag) : Tag := (p.1,rankIn D p)
def spectrum (D : Finset Tag) := D.image (tt D)
def band (D : Finset Tag) := ∀ p ∈ D, p.2 < (lane D p.1).card
def chart (X Y Z : Finset Tag) {α : Type} (x y z : α → Tag) (i : α) : V :=
  (tt X (x i),tt Y (y i),tt Z (z i))
def mono (R : Face) (f g : V → V → Prop) :=
  (∀ i ∈ R, ∀ j ∈ R, f i j ↔ g i j) ∨ (∀ i ∈ R, ∀ j ∈ R, f i j ↔ g j i)
def unit (Q : Face) (M : Batch) : Prop :=
  (∀ p ∈ Q, ∃ f ∈ M, p ∈ f ∧ ∀ e ∈ M, p ∈ e → f = e) ∧
  ∀ f ∈ M, ∃ p ∈ Q, p ∈ f ∧ ∀ v ∈ Q, v ∈ f → p = v
def ribbon (M : Batch) (R : Face) :=
  unit R M ∧ R.card = M.card ∧
  mono R (fun p q => before (x₀ p) (x₀ q)) (fun p q => rev (y₀ p) (y₀ q)) ∧
  mono R (fun p q => rev (x₀ p) (x₀ q)) (fun p q => before (z₀ p) (z₀ q))
def visits (M : Batch) (v : V) := (M.filter fun f => v ∈ f).card
def repeats (M : Batch) := (M.biUnion id).filter fun v => 2 ≤ visits M v
structure Layout (X Y Z : Finset Tag) (w : Tag) (M : Batch) : Prop where
  x : X.card = 7
  y : Y.card = 7
  z : Z.card = 6 ∨ Z.card = 7
  pack : band X ∧ band Y ∧ band Z
  size : M.card = 6
  spare : w ∈ Z
  hits : ∀ f ∈ M, f.card = 7 ∧ f.image x₀ = X ∧ f.image y₀ = Y ∧ f.image z₀ = Z ∧
    (Z.card = 6 → (f.filter fun v => z₀ v = w).card = 2)
  signs : ∀ p ∈ M.biUnion id, ((x₀ p).1 = (y₀ p).1 ↔ (z₀ p).1 = true)
  anti : ∀ p ∈ M.biUnion id, ∀ q ∈ M.biUnion id,
    mag (x₀ p) (x₀ q) → mag (y₀ p) (y₀ q) → mag (z₀ p) (z₀ q) → p = q
def uncovered : Prop :=
  ∀ X Y Z w M, Layout X Y Z w M → (repeats M).card ≤ 8 → ∀ R, ribbon M R → False
def marked : Prop :=
  ∀ X Y Z w M, Layout X Y Z w M → ∀ h ∈ Z, h ≠ w →
  unit ((M.biUnion id).filter fun v => z₀ v = h) M →
  ∀ f ∈ M, ∀ A B C, ribbon (M.erase f) A → ribbon (M.erase f) B → ribbon (M.erase f) C →
    Disjoint A B → Disjoint A C → Disjoint B C → False
variable {D : Finset Tag} {i j : Tag}
set_option maxHeartbeats 800000 in
theorem tt_inj (D : Finset Tag) : Set.InjOn (tt D) ↑D := by
  intro v hv w hw eq
  have a := congrArg Prod.fst eq
  have b : rankIn D v = rankIn D w := congrArg Prod.snd eq
  exact Prod.ext a (Nat.le_antisymm (recover hw a b.le) (recover hv a.symm b.ge))
set_option maxHeartbeats 800000 in
theorem tt_card (D : Finset Tag) : (spectrum D).card = D.card :=
  card_image_of_injOn (tt_inj D)
set_option maxHeartbeats 800000 in
theorem tt_band (D : Finset Tag) : band (spectrum D) := by
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  have eq : lane (spectrum D) v.1 = (lane D v.1).image (tt D) := by
    unfold lane spectrum
    rw [filter_image]
    rfl
  change rankIn D v < (lane (spectrum D) v.1).card
  have inj : Set.InjOn (tt D) ↑(lane D v.1) :=
    fun _ hx _ hy e => tt_inj D (mem_filter.mp hx).1 (mem_filter.mp hy).1 e
  rw [eq,card_image_of_injOn inj]
  exact bounded hv
set_option maxHeartbeats 800000 in
theorem tt_mag (hj : j ∈ D) (h : mag (tt D i) (tt D j)) : mag i j :=
  ⟨h.1,recover hj h.1 h.2⟩
set_option maxHeartbeats 800000 in
theorem tt_lt (hi : i ∈ D) (hj : j ∈ D) (eq : i.1 = j.1) :
    rankIn D i < rankIn D j ↔ i.2 < j.2 := by
  constructor
  · intro a
    exact Nat.lt_of_not_ge (fun h =>
      Nat.not_le_of_gt a (show rankIn D j ≤ rankIn D i from by
        rcases lt_or_eq_of_le h with h|h
        · exact (increases hj eq.symm h).le
        rw [show j = i from Prod.ext eq.symm h]))
  exact increases hi eq
set_option maxHeartbeats 800000 in
theorem tt_before (hi : i ∈ D) (hj : j ∈ D) :
    before (tt D i) (tt D j) ↔ before i j := by
  by_cases eq : i.1 = j.1
  · simp only [before,tt,tt_lt hi hj eq,tt_lt hj hi eq.symm]
  cases s : i.1 <;> cases t : j.1 <;> simp [before,tt,s,t] at eq ⊢
set_option maxHeartbeats 800000 in
theorem tt_rev (hi : i ∈ D) (hj : j ∈ D) :
    rev (tt D i) (tt D j) ↔ rev i j := by
  by_cases eq : i.1 = j.1
  · simp only [rev,tt,tt_lt hi hj eq,tt_lt hj hi eq.symm]
  cases s : i.1 <;> cases t : j.1 <;> simp [rev,tt,s,t] at eq ⊢
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport
noncomputable section
open scoped Classical
variable {ι α : Type} [DecidableEq α] {I J : Finset ι} {F : ι → Finset α}
  {t : α → V} {k : ι → α} {i j : ι} {e : α}
def imprint (t : α → V) (F : ι → Finset α) (i : ι) : Face := (F i).image t
def pile (t : α → V) (F : ι → Finset α) (I : Finset ι) : Batch := I.image (imprint t F)
def chosen (t : α → V) (I : Finset ι) (k : ι → α) : Face := I.image (fun i => t (k i))
def alone (F : ι → Finset α) (I : Finset ι) (k : ι → α) :=
  ∀ i ∈ I, k i ∈ F i ∧ ∀ j ∈ I, k i ∈ F j → i = j
set_option maxHeartbeats 800000 in
theorem pile_union (t : α → V) (F : ι → Finset α) (I : Finset ι) :
    (pile t F I).biUnion id = (I.biUnion F).image t := by
  ext p
  constructor
  · intro hp
    obtain ⟨u,hu,pu⟩ := mem_biUnion.mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp pu
    exact mem_image.mpr ⟨v,mem_biUnion.mpr ⟨i,hi,hv⟩,rfl⟩
  intro hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨imprint t F i,mem_image_of_mem _ hi,mem_image_of_mem _ vi⟩
set_option maxHeartbeats 800000 in
theorem narrow (h : Set.InjOn t ↑(I.biUnion F)) (j : J ⊆ I) :
    Set.InjOn t ↑(J.biUnion F) := by
  have sub : J.biUnion F ⊆ I.biUnion F := by
    intro p hp
    obtain ⟨i,hi,pi⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i,j hi,pi⟩
  exact fun _ ha _ hb eq => h (sub ha) (sub hb) eq
set_option maxHeartbeats 800000 in
theorem member (h : Set.InjOn t ↑(I.biUnion F)) (hi : i ∈ I) (he : e ∈ I.biUnion F) :
    t e ∈ imprint t F i ↔ e ∈ F i := by
  constructor
  · intro v
    obtain ⟨q,hq,eq⟩ := mem_image.mp v
    exact (h (mem_biUnion.mpr ⟨i,hi,hq⟩) he eq) ▸ hq
  exact fun v => mem_image_of_mem _ v
set_option maxHeartbeats 800000 in
theorem alone.unique (a : alone F I k) (h : Set.InjOn t ↑(I.biUnion F))
    (hi : i ∈ I) (hj : j ∈ I) (e : t (k i) ∈ imprint t F j) : i = j :=
  (a i hi).2 j hj ((member h hj (mem_biUnion.mpr ⟨i,hi,(a _ hi).1⟩)).mp e)
set_option maxHeartbeats 800000 in
theorem alone.row (a : alone F I k) (h : Set.InjOn t ↑(I.biUnion F)) :
    Set.InjOn (imprint t F) ↑I := by
  intro i hi j hj eq
  apply a.unique h hi hj
  rw [← eq]
  exact mem_image_of_mem _ (a _ hi).1
set_option maxHeartbeats 800000 in
theorem alone.tag (a : alone F I k) (h : Set.InjOn t ↑(I.biUnion F)) :
    Set.InjOn (fun i => t (k i)) ↑I := by
  intro i hi j hj eq
  apply a.unique h hi hj
  change t (k i) = t (k j) at eq
  rw [eq]
  exact mem_image_of_mem _ (a _ hj).1
set_option maxHeartbeats 800000 in
theorem alone.one (a : alone F I k) (h : Set.InjOn t ↑(I.biUnion F)) :
    unit (chosen t I k) (pile t F I) := by
  constructor
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    refine ⟨imprint t F i,mem_image_of_mem _ hi,mem_image_of_mem _ (a _ hi).1,?_⟩
    intro f hf e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    exact congrArg _ (a.unique h hi hj e)
  intro f hf
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
  refine ⟨t (k i),mem_image_of_mem (fun j => t (k j)) hi,mem_image_of_mem _ (a _ hi).1,?_⟩
  intro p hp e
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  rw [a.unique h hj hi e]
set_option maxHeartbeats 800000 in
theorem alone.disjoint {m : ι → α} (a : alone F I k) (b : alone F I m)
    (h : Set.InjOn t ↑(I.biUnion F)) (off : Disjoint (I.image k) (I.image m)) :
    Disjoint (chosen t I k) (chosen t I m) := by
  apply disjoint_left.mpr
  intro p p₁ p₂
  obtain ⟨i,hi,rfl⟩ := mem_image.mp p₁
  obtain ⟨j,hj,eq⟩ := mem_image.mp p₂
  have same := h (mem_biUnion.mpr ⟨j,hj,(b _ hj).1⟩)
    (mem_biUnion.mpr ⟨i,hi,(a _ hi).1⟩) eq
  exact disjoint_left.mp off (mem_image_of_mem k hi) (same ▸ mem_image_of_mem m hj)
omit [DecidableEq α] in
set_option maxHeartbeats 800000 in
theorem omit_row [DecidableEq ι] (hi : i ∈ I) (inj : Set.InjOn (imprint t F) ↑I) :
    (pile t F I).erase (imprint t F i) = pile t F (I.erase i) := by
  ext p
  constructor
  · intro hp
    obtain ⟨ne,v⟩ := mem_erase.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp v
    exact mem_image_of_mem _ (mem_erase.mpr ⟨fun e => ne (congrArg _ e),hj⟩)
  intro hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  obtain ⟨ne,v⟩ := mem_erase.mp hj
  exact mem_erase.mpr ⟨fun e => ne (inj v hi e),mem_image_of_mem _ v⟩
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000 in
theorem turn {ι : Type} {I : Finset ι} {f g : ι → ι → Prop}
    {v : ι → V} {f' g' : V → V → Prop}
    (h : monotone I f g)
    (p : ∀ i ∈ I, ∀ j ∈ I, f' (v i) (v j) ↔ f i j)
    (q : ∀ i ∈ I, ∀ j ∈ I, g' (v i) (v j) ↔ g i j) :
    mono (I.image v) f' g' := by
  rcases h with h|h
  · left
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact (p _ hi _ hj).trans ((h _ hi _ hj).trans (q _ hi _ hj).symm)
  right
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  exact (p _ hi _ hj).trans ((h _ hi _ hj).trans (q _ hj _ hi).symm)
variable {ι : Type} [DecidableEq ι]
variable {a b c d I : Finset ι} {x y u : ι → Tag} {z : ι × ι → Tag}
  {F : ι → Finset (ι × ι)} {spare : Tag} {k : ι → ι × ι}
def encode (a b c : Finset ι) (x y u : ι → Tag) (z : ι × ι → Tag)
    (spare : Tag) (e : ι × ι) : V :=
  (tt (a.image x) (x e.1),tt (b.image y) (y e.2),tt (insert spare (c.image u)) (z e))
set_option maxHeartbeats 800000 in
theorem Data.enc (h : Data a b c d x y u z F spare) :
    Set.InjOn (encode a b c x y u z spare) ↑(d.biUnion F) := by
  intro i hi j hj eq

  obtain ⟨fx,fy,fz,_⟩ := h.board.good _ hj
  apply h.anti _ hi _ hj
  · apply tt_mag fx
    exact ⟨congrArg (fun p : V => p.1.1) eq, (congrArg (fun p : V => p.1.2) eq).le⟩
  · apply tt_mag fy
    exact ⟨congrArg (fun p : V => p.2.1.1) eq, (congrArg (fun p : V => p.2.1.2) eq).le⟩
  · apply tt_mag fz
    exact ⟨congrArg (fun p : V => p.2.2.1) eq, (congrArg (fun p : V => p.2.2.2) eq).le⟩
set_option maxHeartbeats 800000 in
theorem Data.ribbon (h : Data a b c d x y u z F spare) (sub : I ⊆ d)
    (r : Ray F I x y z k) :
    Ranked.ribbon (pile (encode a b c x y u z spare) F I)
      (chosen (encode a b c x y u z spare) I k) := by
  have al : alone F I k := r.1
  have inj := narrow h.enc sub
  have ok (i) (hi : i ∈ I) := h.board.good _ (mem_biUnion.mpr ⟨i,sub hi,(al _ hi).1⟩)
  refine ⟨al.one inj,(card_image_of_injOn (al.tag inj)).trans
    (card_image_of_injOn (al.row inj)).symm,?_,?_⟩
  · apply turn r.2.1
    · exact fun i hi j hj => tt_before (ok i hi).1 (ok j hj).1
    exact fun i hi j hj => tt_rev (ok i hi).2.1 (ok j hj).2.1
  apply turn r.2.2
  · exact fun i hi j hj => tt_rev (ok i hi).1 (ok j hj).1
  exact fun i hi j hj => tt_before (ok i hi).2.2.1 (ok j hj).2.2.1
set_option maxHeartbeats 800000 in
theorem Data.anti_slots (h : Data a b c d x y u z F spare)
    {e f : ι × ι} (he : e ∈ d.biUnion F) (hf : f ∈ d.biUnion F) :
    let t := encode a b c x y u z spare
    mag (x₀ (t e)) (x₀ (t f)) → mag (y₀ (t e)) (y₀ (t f)) →
    mag (z₀ (t e)) (z₀ (t f)) → t e = t f := by
  intro t lx ly lz
  obtain ⟨fx,fy,fz,_⟩ := h.board.good _ hf
  exact congrArg t (h.anti _ he _ hf (tt_mag fx lx) (tt_mag fy ly) (tt_mag fz lz))
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport
noncomputable section
open scoped Classical
variable {ι : Type} [DecidableEq ι]
variable {a b c d I : Finset ι} {x y u : ι → Tag} {z : ι × ι → Tag}
  {F : ι → Finset (ι × ι)} {spare : Tag} {k : ι → ι × ι}
set_option maxHeartbeats 800000 in
theorem Data.slot (h : Data a b c d x y u z F spare) {i : ι} (hi : i ∈ d) :
    Set.InjOn (encode a b c x y u z spare) ↑(F i) :=
  fun _ he _ hf e => h.enc (mem_biUnion.mpr ⟨i,hi,he⟩) (mem_biUnion.mpr ⟨i,hi,hf⟩) e
set_option maxHeartbeats 800000 in
theorem Data.freq (h : Data a b c d x y u z F spare) {i : ι} (hi : i ∈ d)
    {r : Tag} (hr : r ∈ insert spare (c.image u)) :
    ((imprint (encode a b c x y u z spare) F i).filter fun p =>
      z₀ p = tt (insert spare (c.image u)) r).card =
      (if spare = r then 1 else 0) + (c.filter fun j => u j = r).card := by
  unfold imprint
  rw [filter_image,card_image_of_injOn ((h.slot hi).mono (filter_subset _ _)),← h.frequency i hi]
  apply congrArg Finset.card
  apply filter_congr
  intro e he
  have inside := (h.board.good _ (mem_biUnion.mpr ⟨i,hi,he⟩)).2.2.1
  exact ⟨fun eq => tt_inj _ inside hr eq,fun eq => congrArg (tt (insert spare (c.image u))) eq⟩
set_option maxHeartbeats 800000 in
theorem Data.layout (h : Data a b c d x y u z F spare)
    (inj : Set.InjOn (imprint (encode a b c x y u z spare) F) ↑d) :
    Layout (spectrum (a.image x)) (spectrum (b.image y)) (spectrum (insert spare (c.image u)))
      (tt (insert spare (c.image u)) spare) (pile (encode a b c x y u z spare) F d) := by
  have size : (c.image u).card = 6 := (card_image_of_injOn h.inj.2.2).trans h.nc
  refine ⟨(tt_card _).trans h.board.sx,(tt_card _).trans h.board.sy,?_,
    ⟨tt_band _,tt_band _,tt_band _⟩,(card_image_of_injOn inj).trans h.nd,
    mem_image_of_mem _ (mem_insert_self ..),?_,?_,?_⟩
  · rw [tt_card]
    by_cases m : spare ∈ c.image u
    · exact Or.inl (by rw [insert_eq_of_mem m,size])
    exact Or.inr (by rw [card_insert_of_notMem m,size])
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨ni,xi,yi,zi⟩ := h.project i hi
    refine ⟨(card_image_of_injOn (h.slot hi)).trans ni,?_,?_,?_,?_⟩
    · unfold imprint spectrum
      rw [image_image]
      exact (show (F i).image ((tt (a.image x)) ∘ (fun e => x e.1)) = _ by rw [← image_image,xi])
    · unfold imprint spectrum
      rw [image_image]
      exact (show (F i).image ((tt (b.image y)) ∘ (fun e => y e.2)) = _ by rw [← image_image,yi])
    · unfold imprint spectrum
      rw [image_image]
      exact (show (F i).image ((tt (insert spare (c.image u))) ∘ z) = _ by rw [← image_image,zi])
    intro six
    have m : spare ∈ c.image u := by
      by_contra ne
      rw [tt_card,card_insert_of_notMem ne,size] at six
      contradiction
    rw [h.freq hi (mem_insert_self ..),if_pos rfl]
    have one : (c.filter fun j => u j = spare).card = 1 := by
      obtain ⟨j,hj,e⟩ := mem_image.mp m
      apply card_eq_one.mpr
      refine ⟨j,?_⟩
      ext k
      rw [mem_filter,mem_singleton]
      exact ⟨fun p => h.inj.2.2 p.1 hj (p.2.trans e.symm),fun h => h.symm ▸ ⟨hj,e⟩⟩
    rw [one]
  · rw [pile_union]
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact (h.good _ he).1
  rw [pile_union]
  intro p hp q hq
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hq
  exact h.anti_slots he hf
end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
namespace OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked
open Finset Transport
noncomputable section
open scoped Classical
variable {ι : Type} [DecidableEq ι]
variable {a b c d I : Finset ι} {x y u : ι → Tag} {z : ι × ι → Tag}
  {F : ι → Finset (ι × ι)} {spare : Tag} {k : ι → ι × ι}
set_option maxHeartbeats 800000 in
theorem Data.mark_rays (h : Data a b c d x y u z F spare) {p : ι} (hp : p ∈ c)
    (ne : spare ≠ u p)
    (one : ∀ i ∈ d, ∀ j ∈ d, ∀ e ∈ F i, e ∈ F j → z e = u p → i = j) :
    ∃ k : ι → ι × ι, alone F d k ∧
      chosen (encode a b c x y u z spare) d k =
        ((pile (encode a b c x y u z spare) F d).biUnion id).filter
          (fun q => z₀ q = tt (insert spare (c.image u)) (u p)) := by
  have single (i) (hi : i ∈ d) : ((F i).filter fun e => z e = u p).card = 1 := by
    have eq : (c.filter fun j => u j = u p) = {p} := by
      ext r
      rw [mem_filter,mem_singleton]
      exact ⟨fun w => h.inj.2.2 w.1 hp w.2,fun e => e.symm ▸ ⟨hp,rfl⟩⟩
    rw [h.frequency i hi,if_neg ne,eq,card_singleton]
  have pick (i) : ∃ e : ι × ι, i ∈ d → (F i).filter (fun v => z v = u p) = {e} := by
    by_cases hi : i ∈ d
    · obtain ⟨e,w⟩ := card_eq_one.mp (single i hi)
      exact ⟨e,fun _ => w⟩
    exact ⟨(p,p),fun h => (hi h).elim⟩
  let k := fun i => Classical.choose (pick i)
  have eq (i) := Classical.choose_spec (pick i)
  have ok (i) (hi : i ∈ d) : k i ∈ F i ∧ z (k i) = u p := by
    have hv : k i ∈ (F i).filter fun v => z v = u p := by
      rw [eq i hi]
      exact mem_singleton_self _
    exact mem_filter.mp hv
  refine ⟨k,fun i hi => ⟨(ok i hi).1,fun j hj hj' =>
    one i hi j hj _ (ok _ hi).1 hj' (ok _ hi).2⟩,?_⟩
  rw [pile_union]
  ext r
  constructor
  · intro hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_biUnion.mpr ⟨i,hi,(ok _ hi).1⟩),?_⟩
    exact congrArg (tt (insert spare (c.image u))) (ok i hi).2
  intro hr
  obtain ⟨hv,hr⟩ := mem_filter.mp hr
  obtain ⟨e,he,rfl⟩ := mem_image.mp hv
  have ze := tt_inj _ (h.board.good _ he).2.2.1
    (mem_insert_of_mem (mem_image_of_mem u hp)) hr
  obtain ⟨i,hi,ei⟩ := mem_biUnion.mp he
  have hi' : e ∈ (F i).filter fun v => z v = u p := mem_filter.mpr ⟨ei,ze⟩
  rw [eq i hi,mem_singleton] at hi'
  exact mem_image.mpr ⟨i,hi,congrArg (encode a b c x y u z spare) hi'.symm⟩
set_option maxHeartbeats 800000 in

theorem discrete (left : marked) : MarkedRays (ι:=ι) := by
  intro a b c d x y u z F spare h simple tests
  obtain ⟨p,hp,ne,single,q,hq,k,m,l,hk,hm,hl,e1,e2,e3⟩ := tests
  obtain ⟨v,av,eq⟩ := h.mark_rays hp ne single
  have inj := av.row h.enc
  have hi : u p ∈ insert spare (c.image u) := mem_insert_of_mem (mem_image_of_mem _ hp)
  have hs : spare ∈ insert spare (c.image u) := mem_insert_self ..
  have n := narrow h.enc (erase_subset q d)
  have ak : alone F (d.erase q) k := hk.1
  have am : alone F (d.erase q) m := hm.1
  have al : alone F (d.erase q) l := hl.1
  have use := left _ _ _ _ _ (h.layout inj) _ (mem_image_of_mem _ hi)
    (fun e => ne (tt_inj _ hs hi e.symm)) (eq ▸ av.one h.enc) _ (mem_image_of_mem _ hq)
  rw [omit_row hq inj] at use
  exact use _ _ _ (h.ribbon (erase_subset ..) hk) (h.ribbon (erase_subset ..) hm)
    (h.ribbon (erase_subset ..) hl) (ak.disjoint am n e1) (ak.disjoint al n e2)
    (am.disjoint al n e3)

theorem from_marked (left : marked) : Test := by
  intro a b c d s t u F w h p hp simple q hq sel
  obtain ⟨k,m,l,hk,hm,hl,km,kl,ml⟩ := sel
  apply discrete left _ _ _ _ _ _ _ _ _ _ (of_table h)
  have one := marked_once (of_table h) hp (by
    intro i hi j hj e ei ej ez
    obtain ⟨ea,_,er⟩ := cell_ok h (mem_biUnion.mpr ⟨i,hi,ei⟩)
    have eq : t e.2 / s e.1 = u p := label_inj _ er (mem_ratios (w:=w) (u:=u) hp) ez
    exact simple i hi j hj e ei ej ((div_eq_iff (h.sn e.1 ea)).mp eq))
  refine ⟨p,hp,one,?_,q,hq,k,m,l,of_fan h (erase_subset ..) hk,
    of_fan h (erase_subset ..) hm,of_fan h (erase_subset ..) hl,km,kl,ml⟩
  intro i hi j hj e ei ej ez
  obtain ⟨ea,_,er⟩ := cell_ok h (mem_biUnion.mpr ⟨i,hi,ei⟩)
  have eq : t e.2 / s e.1 = u p := label_inj _ er (mem_ratios (w:=w) (u:=u) hp) ez
  exact simple i hi j hj e ei ej ((div_eq_iff (h.sn e.1 ea)).mp eq)

set_option maxHeartbeats 2000000 in
theorem liftRanks : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b c d s t u F w na nb nc nd si ti ui sn tn un perms p pc single q qd I A fans
  by_contra bad
  have left : marked := by
    intro X Y Z w' M L h hz ne one f hf R S W r s' t' rs rt st
    exact bad ⟨X,Y,Z,w',M,L.x,L.y,L.z,L.pack,L.size,L.spare,L.hits,L.signs,L.anti,
      h,hz,ne,one,f,hf,R,S,W,r,s',t',rs,rt,st⟩
  exact from_marked left a b c d s t u F w
    ⟨na,nb,nc,nd,si,ti,ui,sn,tn,un,perms⟩ p pc single q qd fans

end
end OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.S_g_gasca_maeztu_7.Sparse.PencilThree.Ranked.liftRanks
