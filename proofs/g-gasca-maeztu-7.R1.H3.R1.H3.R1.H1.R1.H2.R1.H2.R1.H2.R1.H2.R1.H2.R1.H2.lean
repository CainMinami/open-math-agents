import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- H0_Transfer78: W25B*..W29SecondNumberData (17 modules) + W30SecondFull.transfer78

-- === BEGIN W25BBase.lean ===
section
namespace OMA.S_g_gasca_maeztu_7.Anchor
open Finset OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open scoped Classical
noncomputable section

variable {α : Type}

structure Grid (α : Type) where
  A : Finset α
  B : Finset ℝ
  C : Finset ℝ
  D : Finset ℝ
  s : α → ℝ
  na : A.card = 7
  nb : B.card = 7
  nc : C.card = 6
  nd : D.card = 6
  si : Set.InjOn s ↑A
  ns : 0 ∉ A.image s
  nt : 0 ∉ B
  nz : 0 ∉ C
  ou : 1 ∉ D
  nu : 0 ∉ D

namespace Grid
variable (g : Grid α)
def P (f : α → ℝ) (p : α) := f p - g.s p
def Q (f : α → ℝ) (p : α) := f p / g.s p
def away (f : α → ℝ) := 0 ∉ g.A.image (g.P f)
def valid (f : α → ℝ) := g.A.image f = g.B
def omC (x : ℝ) (f : α → ℝ) :=
  g.valid f ∧ g.C.erase x ⊆ g.A.image (g.P f) ∧ x ∉ g.A.image (g.P f) ∧ g.D ⊆ g.A.image (g.Q f)
def omD (y : ℝ) (f : α → ℝ) :=
  g.valid f ∧ g.D.erase y ⊆ g.A.image (g.Q f) ∧ y ∉ g.A.image (g.Q f) ∧ g.C ⊆ g.A.image (g.P f)
def L := g.B.sum id - g.A.sum g.s - g.C.sum id
def M := (g.B.prod id) / ((g.A.prod g.s) * g.D.prod id)
def K := (g.A.prod g.s) * (g.D.prod fun y => y-1) / g.C.prod id

theorem row {i : α} (hi : i ∈ g.A) : g.s i ≠ 0 :=
  fun e => g.ns (e ▸ mem_image_of_mem g.s hi)
theorem col {f : α → ℝ} (h : g.valid f) {i : α} (hi : i ∈ g.A) : f i ≠ 0 :=
  fun e => g.nt (h ▸ e ▸ mem_image_of_mem f hi)
theorem link (f : α → ℝ) {i : α} (hi : i ∈ g.A) :
    g.P f i = g.s i * (g.Q f i - 1) := by
  unfold P Q
  field_simp [g.row hi]
theorem atCentre {f : α → ℝ} {i : α} (hi : i ∈ g.A) :
    g.Q f i = 1 ↔ g.P f i = 0 := by
  rw [g.link f hi,mul_eq_zero,or_iff_right (g.row hi),sub_eq_zero]
theorem s0 : g.A.prod g.s ≠ 0 := prod_ne_zero_iff.mpr fun _ hi => g.row hi
theorem c0 : g.C.prod id ≠ 0 := prod_ne_zero_iff.mpr fun x hx e => g.nz ((show x = 0 from e) ▸ hx)
theorem d0 : g.D.prod id ≠ 0 := prod_ne_zero_iff.mpr fun x hx e => g.nu ((show x = 0 from e) ▸ hx)
theorem h0 : (g.D.prod fun y => y-1) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hx e => g.ou ((sub_eq_zero.mp e) ▸ hx)
theorem m0 : g.M ≠ 0 := div_ne_zero
  (prod_ne_zero_iff.mpr fun x hx e => g.nt ((show x = 0 from e) ▸ hx)) (mul_ne_zero g.s0 g.d0)
theorem k0 : g.K ≠ 0 := div_ne_zero (mul_ne_zero g.s0 g.h0) g.c0
theorem link_prod (f : α → ℝ) :
    g.A.prod (g.P f) = g.A.prod g.s * g.A.prod (fun p => g.Q f p - 1) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun _ hi => g.link f hi
theorem totalP {f : α → ℝ} (h : g.valid f) :
    g.A.sum (g.P f) = g.L + g.C.sum id := by
  have ii : Set.InjOn f ↑g.A := card_image_iff.mp (by rw [show g.A.image f = _ from h,g.na,g.nb])
  unfold L P
  rw [sum_sub_distrib,← show (g.A.image f).sum id = g.A.sum f from sum_image ii,
    show g.A.image f = _ from h]
  ring
theorem totalQ {f : α → ℝ} (h : g.valid f) :
    g.A.prod (g.Q f) = g.M * g.D.prod id := by
  have ii : Set.InjOn f ↑g.A := card_image_iff.mp (by rw [show g.A.image f = _ from h,g.na,g.nb])
  unfold M Q
  rw [prod_div_distrib,← show (g.A.image f).prod id = g.A.prod f from prod_image ii,
    show g.A.image f = _ from h]
  have nz := g.d0
  field_simp [g.s0,nz]
theorem fullP {f : α → ℝ} (h : g.valid f) (hc : g.C ⊆ g.A.image (g.P f)) :
    g.L ∈ g.A.image (g.P f) ∧
    ∀ H : ℝ → ℝ, (∏ i ∈ g.A, H (g.P f i)) = H g.L * g.C.prod H := by
  obtain ⟨i,hi,p⟩ := spare (show g.A.card = g.C.card + 1 by rw [g.na,g.nc]) hc
  have eq : g.P f i = g.L := add_right_cancel (((p id).1.symm).trans (g.totalP h))
  exact ⟨mem_image.mpr ⟨i,hi,eq⟩,fun H => by rw [(p H).2,eq]⟩
theorem fullQ {f : α → ℝ} (h : g.valid f) (hd : g.D ⊆ g.A.image (g.Q f)) :
    g.M ∈ g.A.image (g.Q f) ∧
    ∀ H : ℝ → ℝ, (∏ i ∈ g.A, H (g.Q f i)) = H g.M * g.D.prod H := by
  obtain ⟨i,hi,p⟩ := spare (show g.A.card = g.D.card + 1 by rw [g.na,g.nd]) hd
  have eq : g.Q f i = g.M := mul_right_cancel₀ g.d0 (((p id).2.symm).trans (g.totalQ h))
  exact ⟨mem_image.mpr ⟨i,hi,eq⟩,fun H => by rw [(p H).2,eq]⟩
end Grid

end
end OMA.S_g_gasca_maeztu_7.Anchor
end
-- === END W25BBase.lean ===

-- === BEGIN W25BTrials.lean ===
section
namespace OMA.S_g_gasca_maeztu_7.Anchor
def seq (a : ℤ) (n : ℕ) := (List.range n).map fun i => a + 2 * (i:ℤ)
def coords (m n : ℕ) (j : ℤ) := seq 2 m ++ seq j n
def endpt (m n : ℕ) (j : ℤ) (w : Bool) := if w then 2+2*(m:ℤ) else j+2*(n:ℤ)
def diffs (A B : List ℤ) := A.flatMap fun a => B.map fun b => b-a
def rich (D : List ℤ) := D.dedup.filter fun x =>
  x != 0 && x != 2 && x != -2 && decide (D.count x ≥ 3) && D.contains (x+2)
def gap (x y z d e t : ℤ) :=
  (z-x)*(d-e)*(t+2) == (y-x)*(d-t)*(e+2)
def coherent (S R : List ℤ) :=
  S.all fun x => S.all fun y =>
    x == y || R.any fun d => R.any fun e =>
      d != e && S.all fun z => R.any fun t => gap x y z d e t
def trial (m n : ℕ) (j : ℤ) (w : Bool) : Bool :=
  let S := coords m n j
  let A := 0::S
  let B := endpt m n j w::S
  let R := rich (diffs A B)
  A.dedup.length == 7 && B.dedup.length == 7 && decide (R.length ≥ 6) &&
    ((j == 31 && (n != 0 || !w)) || coherent S R)
def sweep (m n : ℕ) :=
  (List.range 62).any fun r => trial m n (r-30:ℤ) false || trial m n (r-30:ℤ) true

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem sweep_0 : sweep 0 6 = false := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem sweep_1 : sweep 1 5 = false := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem sweep_2 : sweep 2 4 = false := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem sweep_3 : sweep 3 3 = false := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem sweep_4 : sweep 4 2 = false := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem sweep_5 : sweep 5 1 = false := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem sweep_6 : sweep 6 0 = false := by decide +kernel

theorem verified (m n : ℕ) (sz : m+n=6) : sweep m n = false := by
  have le : m ≤ 6 := by omega
  have eq : n=6-m := by omega
  subst n
  interval_cases m
  · exact sweep_0
  · exact sweep_1
  · exact sweep_2
  · exact sweep_3
  · exact sweep_4
  · exact sweep_5
  · exact sweep_6

end OMA.S_g_gasca_maeztu_7.Anchor
end
-- === END W25BTrials.lean ===

-- === BEGIN W27RootCycle.lean ===
section
namespace SparseTrade

variable {I E V : Type} (act : I → V → V)
  (swap : ∀ i j v, act i (act j v) = act j (act i v))

include swap in
theorem invariant {a b : List I} (h : a.Perm b) (v : V) :
    a.foldr act v = b.foldr act v := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (act i) ih
  | swap i j l => exact swap j i _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

variable (cell : E → List I) (valid : ∀ e v, (cell e).foldr act v = v)

include valid in
theorem zero (xs : List E) (v : V) :
    (xs.flatMap cell).foldr act v = v := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.foldr_append, ih, valid]

include valid swap in
theorem cancel (xs ys : List E) (v : V) {b c : I}
    (ne : act b v ≠ act c v)
    (cert : (b :: xs.flatMap cell).Perm (c :: ys.flatMap cell)) : False := by
  have h := invariant act swap cert v
  rw [List.foldr_cons, List.foldr_cons, zero act cell valid, zero act cell valid] at h
  exact ne h


include valid swap in
theorem cycle4 (lab : Nat → I) (a b c d e f g h : E) (v : V)
    (ha : cell a = [lab 0,lab 4,lab 9])
    (hb : cell b = [lab 1,lab 5,lab 10])
    (hc : cell c = [lab 2,lab 6,lab 11])
    (hd : cell d = [lab 3,lab 7,lab 12])
    (he : cell e = [lab 3,lab 8,lab 10])
    (hf : cell f = [lab 0,lab 5,lab 11])
    (hg : cell g = [lab 1,lab 6,lab 12])
    (hh : cell h = [lab 2,lab 7,lab 9]) :
    act (lab 8) v = act (lab 4) v := by
  apply Classical.byContradiction
  intro ne
  apply cancel act swap cell valid [a,b,c,d] [e,f,g,h] v ne
  simp only [List.flatMap_cons, List.flatMap_nil, ha,hb,hc,hd,he,hf,hg,hh,
    List.cons_append, List.nil_append]
  have p : List.Perm [8,0,4,9,1,5,10,2,6,11,3,7,12] [4,3,8,10,0,5,11,1,6,12,2,7,9] := by decide
  exact p.map lab

end SparseTrade
end
-- === END W27RootCycle.lean ===

-- === BEGIN W27SecondTest.lean ===
section
namespace Second
def labels (d : ℕ) := (List.range (2*d+1)).map fun i => (i:ℤ)-d
def accepts (d : ℕ) (l x y t : ℤ) : Bool :=
  let n := (d:ℤ)*(x-t)*(y+l)
  let q := (x-y)*(t+l)
  t != 0 && t+l != 0 && n%q == 0 && decide (0 ≤ n/q) && decide (n/q ≤ d)

def trial (d : ℕ) (l : ℤ) : Bool :=
  let R := labels d
  R.any fun x => x != 0 && x+l != 0 && R.any fun y =>
    x != y && y != 0 && y+l != 0 &&
    decide (6 ≤ (R.filter (accepts d l x y)).length)

def tests (k r : ℕ) : Bool :=
  (List.range r).any fun i => [5,6,7].any fun d => trial d ((k:ℤ)+i+1)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem check : tests 0 1 = false := by decide +kernel

end Second
end
-- === END W27SecondTest.lean ===

-- === BEGIN W28SecondSections.lean ===
section
namespace Second.Sections

open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I]
set_option maxHeartbeats 1000000 in
abbrev Vec (I : Type) := I → ℝ
set_option maxHeartbeats 1000000 in
abbrev Space (I : Type) := Submodule ℝ (Vec I)
set_option maxHeartbeats 1000000 in
abbrev Test (I : Type) := Vec I →ₗ[ℝ] ℝ

set_option maxHeartbeats 1000000 in
def supp (x : Vec I) : Finset I := univ.filter fun i => x i ≠ 0
set_option maxHeartbeats 1000000 in
def Good (V : Space I) (x : Vec I) : Prop := x ∈ V ∧ (∀ i, 0 ≤ x i) ∧ x ≠ 0

set_option maxHeartbeats 1000000 in
/-- This condition suffices to justify all the support pruning. -/
def BasisOn (V : Space I) (R : Set (Vec I)) : Prop :=
  ∀ x, Good V x → ∃ y ∈ R, Good V y ∧ supp y ⊆ supp x

variable {x y : Vec I} {V : Space I} {R T : Set (Vec I)} {f : Test I}

set_option maxHeartbeats 1000000 in
theorem support {i : I} : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

set_option maxHeartbeats 1000000 in
theorem nonempty (hx : Good V x) : (supp x).Nonempty := by
  by_contra bad
  apply hx.2.2
  funext i
  by_contra ne
  exact bad ⟨i,support.mpr ne⟩

set_option maxHeartbeats 1000000 in
theorem prune (basis : BasisOn V R)
    (keep : ∀ y ∈ R, Good V y → ∃ z ∈ T, Good V z ∧ supp z ⊆ supp y) :
    BasisOn V T := by
  intro x hx
  obtain ⟨y,yr,hy,sub⟩ := basis x hx
  obtain ⟨z,zt,hz,le⟩ := keep _ yr hy
  exact ⟨z,zt,hz,le.trans sub⟩

set_option maxHeartbeats 1000000 in
/-- Subtract the largest permitted nonnegative multiple of a ray.
At least one positive coordinate disappears. -/
theorem trim (hx : Good V x) (hy : Good V y) (sub : supp y ⊆ supp x) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ (x-t • y) i) ∧ supp (x-t • y) ⊂ supp x := by
  obtain ⟨j,hj,min⟩ := (supp y).exists_min_image (fun i => x i / y i) (nonempty hy)
  have yp : 0 < y j := lt_of_le_of_ne (hy.2.1 j) (support.mp hj).symm
  have xp : 0 < x j := lt_of_le_of_ne (hx.2.1 j) (support.mp (sub hj)).symm
  refine ⟨x j / y j,div_pos xp yp,?_,?_,?_⟩
  · intro i
    change 0 ≤ x i - x j / y j * y i
    by_cases hi : y i=0
    · simpa only [hi,mul_zero,sub_zero] using hx.2.1 i
    exact sub_nonneg.mpr ((le_div_iff₀ (lt_of_le_of_ne (hy.2.1 i) (Ne.symm hi))).mp
      (min i (support.mpr hi)))
  · intro i hi
    by_contra bad
    have a : x i=0 := Classical.byContradiction fun ne => bad (support.mpr ne)
    have b : y i=0 := Classical.byContradiction fun ne => bad (sub (support.mpr ne))
    apply support.mp hi
    change x i-x j/y j*y i=0
    rw [a,b,mul_zero,sub_zero]
  intro rev
  apply support.mp (rev (sub hj))
  change x j-x j/y j*y j=0
  rw [div_mul_cancel₀ _ yp.ne',sub_self]

set_option maxHeartbeats 1000000 in
/-- Every nonnegative vector in the subspace belongs to any cone
containing the retained rays. No independence is required. -/
theorem generate (basis : BasisOn V R) (P : Vec I → Prop)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u+v))
    (scale : ∀ (t : ℝ) u, 0 < t → P u → P (t • u))
    (seed : ∀ y ∈ R, Good V y → P y) :
    ∀ x, x ∈ V → (∀ i, 0 ≤ x i) → P x := by
  suffices aux : ∀ n : ℕ, ∀ x, (supp x).card=n → x ∈ V → (∀ i, 0 ≤ x i) → P x from
    fun x hx h => aux _ x rfl hx h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x size xv xp
    by_cases nz : x=0
    · rwa [nz]
    have hx : Good V x := ⟨xv,xp,nz⟩
    obtain ⟨y,yr,hy,sub⟩ := basis x hx
    obtain ⟨t,tp,nn,sm⟩ := trim hx hy sub
    have lt := card_lt_card sm
    have h := ih (supp (x-t • y)).card (by omega) (x-t • y) rfl
      (V.sub_mem xv (V.smul_mem t hy.1)) nn
    simpa only [sub_add_cancel] using add _ _ h (scale t y tp (seed _ yr hy))


set_option maxHeartbeats 1000000 in
/-- Detect a positive ray, keeping the support inside the given face. -/
theorem witness (basis : BasisOn V R) (hx : Good V x) (pos : 0 < f x) :
    ∃ y ∈ R, Good V y ∧ supp y ⊆ supp x ∧ 0 < f y := by
  suffices aux : ∀ n : ℕ, ∀ z, (supp z).card=n → Good V z → 0 < f z →
      ∃ y ∈ R, Good V y ∧ supp y ⊆ supp z ∧ 0 < f y from aux _ x rfl hx pos
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z size hz pz
    obtain ⟨y,yr,hy,sub⟩ := basis z hz
    by_cases ok : 0 < f y
    · exact ⟨y,yr,hy,sub,ok⟩
    obtain ⟨t,tp,nn,sm⟩ := trim hz hy sub
    have lt := card_lt_card sm
    have p : 0 < f (z-t • y) := by
      rw [map_sub,map_smul,smul_eq_mul]
      exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos tp.le (le_of_not_gt ok)) pz)
    have nz : z-t • y ≠ 0 := by
      intro zero
      rw [zero,map_zero] at p
      exact lt_irrefl _ p
    obtain ⟨u,ur,hu,us,fu⟩ := ih (supp (z-t • y)).card (by omega) (z-t • y) rfl
      ⟨V.sub_mem hz.1 (V.smul_mem t hy.1),nn,nz⟩ p
    exact ⟨u,ur,hu,us.trans sm.1,fu⟩


set_option maxHeartbeats 1000000 in
def cross (R : Set (Vec I)) (f : Test I) : Set (Vec I) :=
  {z | z ∈ R ∧ f z=0 ∨ ∃ p ∈ R, ∃ q ∈ R, 0 < f p ∧ f q < 0 ∧
    z = f p • q - f q • p}

set_option maxHeartbeats 1000000 in
private theorem mixed {p q : Vec I} (rp : p ∈ R) (rq : q ∈ R)
    (hp : Good V p) (hq : Good V q)
    (sp : supp p ⊆ supp x) (sq : supp q ⊆ supp x)
    (fp : 0 < f p) (fq : f q < 0) :
    ∃ z ∈ cross R f, Good (V ⊓ LinearMap.ker f) z ∧ supp z ⊆ supp x := by
  let z := f p • q - f q • p
  have form (i) : z i = f p * q i - f q * p i := rfl
  have nonneg (i) : 0 ≤ z i := by
    rw [form]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg fq.le (hp.2.1 i)).trans
      (mul_nonneg fp.le (hq.2.1 i)))
  have nz : z ≠ 0 := by
    obtain ⟨i,hi⟩ := nonempty hp
    have ip : 0 < p i := lt_of_le_of_ne (hp.2.1 i) (support.mp hi).symm
    have pos : 0 < z i := by
      rw [form]
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos fq ip).trans_le (mul_nonneg fp.le (hq.2.1 i)))
    intro zero
    rw [zero,Pi.zero_apply] at pos
    exact lt_irrefl _ pos
  refine ⟨z,.inr ⟨p,rp,q,rq,fp,fq,rfl⟩,⟨⟨V.sub_mem (V.smul_mem _ hq.1)
    (V.smul_mem _ hp.1),?_⟩,nonneg,nz⟩,?_⟩
  · apply LinearMap.mem_ker.mpr
    unfold z
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  intro i hi
  by_contra bad
  have a : p i=0 := Classical.byContradiction fun ne => bad (sp (support.mpr ne))
  have b : q i=0 := Classical.byContradiction fun ne => bad (sq (support.mpr ne))
  exact support.mp hi (by rw [form,a,b,mul_zero,mul_zero,sub_self])

set_option maxHeartbeats 1000000 in
/-- Intersecting a subspace with a new equation requires only
zero rays and the crossings of oppositely signed rays. -/
theorem cut (basis : BasisOn V R) (f : Test I) :
    BasisOn (V ⊓ LinearMap.ker f) (cross R f) := by
  intro x hx
  have xv : Good V x := ⟨hx.1.1,hx.2⟩
  have fx : f x=0 := LinearMap.mem_ker.mp hx.1.2
  obtain ⟨y,yr,hy,sub⟩ := basis x xv
  by_cases ok : f y=0
  · exact ⟨y,.inl ⟨yr,ok⟩,⟨⟨hy.1,LinearMap.mem_ker.mpr ok⟩,hy.2⟩,sub⟩
  obtain ⟨t,tp,nn,sm⟩ := trim xv hy sub
  have fz : f (x-t • y) = -(t * f y) := by
    rw [map_sub,map_smul,smul_eq_mul,fx,zero_sub]
  have nz : x-t • y ≠ 0 := by
    intro z
    rw [z,map_zero] at fz
    exact neg_ne_zero.mpr (mul_ne_zero tp.ne' ok) fz.symm
  have good : Good V (x-t • y) := ⟨V.sub_mem xv.1 (V.smul_mem _ hy.1),nn,nz⟩
  rcases lt_or_gt_of_ne ok with neg|pos
  · have up : 0 < f (x-t • y) := by
      rw [fz]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg tp neg)
    obtain ⟨p,pr,hp,ps,fp⟩ := witness basis good up
    exact mixed pr yr hp hy (ps.trans sm.1) sub fp neg
  have up : 0 < (-f) (x-t • y) := by
    rw [LinearMap.neg_apply,fz,neg_neg]
    exact mul_pos tp pos
  obtain ⟨q,qr,hq,qs,fq⟩ := witness basis good up
  rw [LinearMap.neg_apply,neg_pos] at fq
  exact mixed yr qr hy hq sub (qs.trans sm.1) pos fq


set_option maxHeartbeats 1000000 in
/-- At a positive point an equation is either identically zero on
the rays or takes both signs there. -/
theorem possible (basis : BasisOn V R) (xv : x ∈ V) (xp : ∀ i, 0 < x i)
    (fx : f x=0) (y : Vec I) (hy : Good V y) (fy : 0 < f y) :
    ∃ z ∈ R, Good V z ∧ f z < 0 := by
  have big : supp y ⊆ supp x := fun i _ => support.mpr (xp i).ne'
  have xn : x ≠ 0 := by
    obtain ⟨i,_⟩ := nonempty hy
    exact fun eq => (xp i).ne' (congrFun eq i)
  obtain ⟨t,tp,nn,_⟩ := trim (x:=x) ⟨xv,fun i => (xp i).le,xn⟩ hy big
  have sign : 0 < (-f) (x-t • y) := by
    rw [LinearMap.neg_apply,map_sub,map_smul,smul_eq_mul,fx,zero_sub,neg_neg]
    exact mul_pos tp fy
  have nz : x-t • y ≠ 0 := by
    intro eq
    rw [eq,map_zero] at sign
    exact lt_irrefl _ sign
  obtain ⟨z,zr,hz,_,fz⟩ := witness (x:=x-t • y) (f:=-f) basis
    ⟨V.sub_mem xv (V.smul_mem t hy.1),nn,nz⟩ sign
  rw [LinearMap.neg_apply,neg_pos] at fz
  exact ⟨z,zr,hz,fz⟩

end
end Second.Sections

namespace Second.Sections

open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {x y : Vec I} {V : Space I} {R : Set (Vec I)}

set_option maxHeartbeats 1000000 in
def standard (I : Type) : Set (Vec I) :=
  {x | ∃ i : I, ∀ j, x j = if i=j then 1 else 0}

set_option maxHeartbeats 1000000 in
theorem orthant : BasisOn (⊤ : Space I) (standard I) := by
  intro x hx
  obtain ⟨i,hi⟩ := nonempty hx
  let y : Vec I := fun j => if i=j then 1 else 0
  have nz : y ≠ 0 := by
    intro eq
    have h := congrFun eq i
    simp [y] at h
  refine ⟨y,⟨i,fun _ => rfl⟩,⟨by simp,?_,nz⟩,?_⟩
  · intro j
    unfold y
    split <;> simp
  intro j hj
  by_cases e : i=j
  · exact e ▸ hi
  exact (support.mp hj (by simp [y,e])).elim

set_option maxHeartbeats 1000000 in
/-- Equal minimal supports give proportional rays. -/
theorem same_support (basis : BasisOn V R)
    (hx : Good V x) (hy : Good V y) (sub : supp y ⊆ supp x)
    (min : ∀ z ∈ R, Good V z → ¬ supp z ⊂ supp x) :
    ∃ t : ℝ, 0 < t ∧ x=t • y := by
  obtain ⟨t,tp,nn,sm⟩ := trim hx hy sub
  refine ⟨t,tp,sub_eq_zero.mp ?_⟩
  by_contra ne
  obtain ⟨z,zr,hz,zs⟩ := basis (x-t • y) ⟨V.sub_mem hx.1 (V.smul_mem t hy.1),nn,ne⟩
  exact min _ zr hz ⟨zs.trans sm.1,fun bad => sm.2 (bad.trans zs)⟩

set_option maxHeartbeats 1000000 in
/-- Two distinct retained rays spanning a strictly positive point
have positive coefficients whenever neither support contains the other. -/
theorem both_positive {u v : Vec I} {r s : ℝ}
    (hp : ∀ i, 0 < (r • u + s • v) i)
    (up : ∀ i, 0 ≤ u i) (vp : ∀ i, 0 ≤ v i)
    (left : ¬ supp u ⊆ supp v) (right : ¬ supp v ⊆ supp u) :
    0 < r ∧ 0 < s := by
  constructor
  · by_contra! h
    apply left
    intro i _
    apply support.mpr
    intro eq
    have hi := hp i
    change 0 < r * u i + s * v i at hi
    rw [eq,mul_zero,add_zero] at hi
    exact hi.not_ge (mul_nonpos_of_nonpos_of_nonneg h (up i))
  by_contra! h
  apply right
  intro i _
  apply support.mpr
  intro eq
  have hi := hp i
  change 0 < r * u i + s * v i at hi
  rw [eq,mul_zero,zero_add] at hi
  exact hi.not_ge (mul_nonpos_of_nonpos_of_nonneg h (vp i))

end
end Second.Sections

namespace Second.Sections
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V : Space I}

set_option maxHeartbeats 1000000 in
/-- A finite list may be reduced to its support-minimal valid rays.
This concerns the first pruning, before identifying equal supports. -/
theorem minimal {R : Finset (Vec I)} (basis : BasisOn V ↑R) :
    BasisOn V {y | y ∈ R ∧ ∀ z ∈ R, Good V z → ¬ supp z ⊂ supp y} := by
  apply prune basis
  intro y yr hy
  let D := R.filter fun z => Good V z ∧ supp z ⊆ supp y
  have inside : y ∈ D := mem_filter.mpr ⟨yr,hy,subset_rfl⟩
  obtain ⟨z,hz,least⟩ := D.exists_min_image (fun v => (supp v).card) ⟨y,inside⟩
  obtain ⟨zr,good,sub⟩ := mem_filter.mp hz
  refine ⟨z,⟨zr,?_⟩,good,sub⟩
  intro v vr vg sm
  exact (card_lt_card sm).not_ge (least v (mem_filter.mpr ⟨vr,vg,sm.1.trans sub⟩))

set_option maxHeartbeats 1000000 in
/-- The two-ray parametrisation used for the homogeneous cubics is
exhaustive once the reduced list is precisely this pair. -/
theorem pair {u v x : Vec I} (basis : BasisOn V {u,v})
    (xv : x ∈ V) (xp : ∀ i, 0 < x i)
    (up : ∀ i, 0 ≤ u i) (vp : ∀ i, 0 ≤ v i)
    (left : ¬ supp u ⊆ supp v) (right : ¬ supp v ⊆ supp u) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ x = r • u + s • v := by
  let P := fun z : Vec I => ∃ r s : ℝ, z = r • u + s • v
  have zero : P 0 := ⟨0,0,by simp⟩
  have add (a b : Vec I) (ha : P a) (hb : P b) : P (a+b) := by
    obtain ⟨p,q,rfl⟩ := ha
    obtain ⟨r,s,rfl⟩ := hb
    exact ⟨p+r,q+s,by rw [add_smul,add_smul,add_add_add_comm]⟩
  have scale (t : ℝ) (a : Vec I) (_ : 0 < t) (ha : P a) : P (t • a) := by
    obtain ⟨p,q,rfl⟩ := ha
    exact ⟨t*p,t*q,by rw [smul_add,smul_smul,smul_smul]⟩
  have seed (y : Vec I) (yr : y ∈ ({u,v} : Set (Vec I))) (_ : Good V y) : P y := by
    rcases Set.mem_insert_iff.mp yr with eq|eq
    · exact ⟨1,0,by simp [eq]⟩
    have same : y=v := Set.mem_singleton_iff.mp eq
    exact ⟨0,1,by simp [same]⟩
  obtain ⟨r,s,eq⟩ := generate basis P zero add scale seed x xv (fun i => (xp i).le)
  have pos := both_positive (u:=u) (v:=v) (r:=r) (s:=s) (by rwa [← eq]) up vp left right
  exact ⟨r,s,pos.1,pos.2,eq⟩

end
end Second.Sections
end
-- === END W28SecondSections.lean ===

-- === BEGIN W25BChart.lean ===
section
namespace OMA.S_g_gasca_maeztu_7.Anchor
open Finset OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open scoped Classical
noncomputable section

variable {α : Type}

structure Chart (α : Type) where
  a : Finset α
  b : Finset α
  c : Finset α
  d : Finset α
  U : Finset α
  na : a.card = 7
  nb : b.card = 7
  nc : c.card = 6
  nd : d.card = 6
  cd : Disjoint c d
  sub : c ∪ d ⊆ U
  s : α → ℝ
  t : α → ℝ
  u : α → ℝ
  v : α → ℝ
  si : Set.InjOn s ↑a
  ti : Set.InjOn t ↑b
  uv : Set.InjOn (fun y => (u y,v y)) ↑U
  un : ∀ y ∈ U, u y ≠ 0
  sn : ∀ p ∈ a, s p ≠ 0
  tn : ∀ q ∈ b, t q ≠ 0
  k : ℝ
  kn : k ≠ 0
  kc : ∀ y ∈ U, y ∈ c ↔ u y = k
  kd : ∀ y ∈ U, y ∈ d ↔ v y = 0
  f : α → α → α
  pick : ∀ x ∈ c ∪ d, a.image (f x) = b ∧ ∀ y ∈ U,
    (∃ p ∈ a, t (f x p) = u y * s p + v y) ↔ y ≠ x

namespace Chart
variable (r : Chart α)
theorem cl {y} (hy : y ∈ r.c) : y ∈ r.U := r.sub (mem_union_left _ hy)
theorem dl {y} (hy : y ∈ r.d) : y ∈ r.U := r.sub (mem_union_right _ hy)
theorem vc : Set.InjOn r.v ↑r.c := by
  intro i hi j hj eq
  exact r.uv (r.cl hi) (r.cl hj)
    (Prod.ext (((r.kc i (r.cl hi)).mp hi).trans ((r.kc j (r.cl hj)).mp hj).symm) eq)
theorem ud : Set.InjOn (fun y => r.u y / r.k) ↑r.d := by
  intro i hi j hj eq
  exact r.uv (r.dl hi) (r.dl hj)
    (Prod.ext ((div_left_inj' r.kn).mp eq)
      (((r.kd i (r.dl hi)).mp hi).trans ((r.kd j (r.dl hj)).mp hj).symm))

def grid : Grid α where
  A := r.a
  B := r.b.image r.t
  C := r.c.image r.v
  D := r.d.image fun y => r.u y / r.k
  s := fun p => r.k * r.s p
  na := r.na
  nb := (card_image_iff.mpr r.ti).trans r.nb
  nc := (card_image_iff.mpr r.vc).trans r.nc
  nd := (card_image_iff.mpr r.ud).trans r.nd
  si := fun _ hi _ hj eq => r.si hi hj (mul_left_cancel₀ r.kn eq)
  ns := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact mul_ne_zero r.kn (r.sn _ hi) eq
  nt := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact r.tn _ hi eq
  nz := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact disjoint_left.mp r.cd hi ((r.kd _ (r.cl hi)).mpr eq)
  ou := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact disjoint_right.mp r.cd hi ((r.kc _ (r.dl hi)).mpr ((div_eq_one_iff_eq r.kn).mp eq))
  nu := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact div_ne_zero (r.un _ (r.dl hi)) r.kn eq

def F (x p : α) := r.t (r.f x p)
theorem valid {x} (hx : x ∈ r.c ∪ r.d) : r.grid.valid (r.F x) := by
  change r.a.image (r.t ∘ r.f x) = r.b.image r.t
  rw [← image_image,(r.pick _ hx).1]

theorem hitC {x} (hx : x ∈ r.c ∪ r.d) {i} (hi : i ∈ r.c) :
    r.v i ∈ r.grid.A.image (r.grid.P (r.F x)) ↔ i ≠ x := by
  rw [mem_image, ← (r.pick _ hx).2 i (r.cl hi), (r.kc i (r.cl hi)).mp hi]
  simp only [Grid.P,grid,F,sub_eq_iff_eq_add']

theorem hitD {x} (hx : x ∈ r.c ∪ r.d) {i} (hi : i ∈ r.d) :
    r.u i / r.k ∈ r.grid.A.image (r.grid.Q (r.F x)) ↔ i ≠ x := by
  rw [mem_image, ← (r.pick _ hx).2 i (r.dl hi), (r.kd i (r.dl hi)).mp hi]
  simp only [add_zero]
  refine exists_congr fun p => and_congr_right fun hp => ?_
  change r.t (r.f x p) / (r.k * r.s p) = r.u i / r.k ↔ _
  field_simp [r.kn,r.sn p hp]

theorem omC {x} (hx : x ∈ r.c) : r.grid.omC (r.v x) (r.F x) := by
  have h := mem_union_left r.d hx
  refine ⟨r.valid h,?_,fun hz => (r.hitC h hx).mp hz rfl,?_⟩
  · intro a ha
    obtain ⟨ne,hc⟩ := mem_erase.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    exact (r.hitC h hi).mpr (fun e => ne (congrArg _ e))
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact (r.hitD h hi).mpr (fun e => disjoint_left.mp r.cd hx (e ▸ hi))

theorem omD {x} (hx : x ∈ r.d) : r.grid.omD (r.u x / r.k) (r.F x) := by
  have h := mem_union_right r.c hx
  refine ⟨r.valid h,?_,fun hz => (r.hitD h hx).mp hz rfl,?_⟩
  · intro a ha
    obtain ⟨ne,hc⟩ := mem_erase.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    exact (r.hitD h hi).mpr (fun e => ne (congrArg (fun y => r.u y / r.k) e))
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact (r.hitC h hi).mpr (fun e => disjoint_right.mp r.cd hx (e ▸ hi))

theorem fullC : ∀ x ∈ r.grid.C, ∃ f, r.grid.omC x f := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨_,r.omC hi⟩
theorem fullD : ∀ y ∈ r.grid.D, ∃ f, r.grid.omD y f := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨_,r.omD hi⟩

theorem away {x} (avoid : ∀ p ∈ r.a, r.t (r.f x p) ≠ r.k * r.s p) :
    r.grid.away (r.F x) := by
  intro h
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  exact avoid _ hi (sub_eq_zero.mp e)

theorem avoidD
    (avoid : ∀ x ∈ r.c ∪ r.d, ∀ p ∈ r.a, r.t (r.f x p) ≠ r.k * r.s p) :
    ∀ y ∈ r.grid.D, ∃ f, r.grid.omD y f ∧ r.grid.away f := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨_,r.omD hi,r.away (avoid _ (mem_union_right _ hi))⟩

theorem avoidC
    (avoid : ∀ x ∈ r.c ∪ r.d, ∀ p ∈ r.a, r.t (r.f x p) ≠ r.k * r.s p) :
    ∀ y ∈ r.grid.C, ∃ f, r.grid.omC y f ∧ r.grid.away f := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨_,r.omC hi,r.away (avoid _ (mem_union_left _ hi))⟩

def rich : Prop := ∀ z ∈ r.U, 3 ≤ ((r.a ×ˢ r.b).filter fun e =>
    r.t e.2 = r.u z * r.s e.1 + r.v z).card

theorem rich_rows (h : r.rich) (z) (hz : z ∈ r.U) :
    3 ≤ (r.a.filter fun p => r.u z * r.s p + r.v z ∈ r.b.image r.t).card := by
  let V := (r.a ×ˢ r.b).filter fun e => r.t e.2 = r.u z * r.s e.1 + r.v z
  have ii : Set.InjOn (Prod.fst : α × α → α) ↑V := by
    intro i hi j hj eq
    obtain ⟨ii,ie⟩ := mem_filter.mp hi
    obtain ⟨jj,je⟩ := mem_filter.mp hj
    exact Prod.ext eq (r.ti (mem_product.mp ii).2 (mem_product.mp jj).2 (by rw [ie,je,eq]))
  have n : 3 ≤ (V.image Prod.fst).card := (h _ hz).trans_eq (card_image_iff.mpr ii).symm
  apply n.trans
  apply card_le_card
  apply image_subset_iff.mpr
  intro i hi
  obtain ⟨ii,ie⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨(mem_product.mp ii).1,mem_image.mpr ⟨i.2,(mem_product.mp ii).2,ie⟩⟩
theorem richD (h : r.rich) :
    ∀ y ∈ r.grid.D, 3 ≤ (r.grid.A.filter fun p => y * r.grid.s p ∈ r.grid.B).card := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have n := r.rich_rows h i (r.dl hi)
  rw [(r.kd _ (r.dl hi)).mp hi] at n
  simp only [grid,add_zero,← mul_assoc,div_mul_cancel₀ _ r.kn] at n ⊢
  exact n
theorem richC (h : r.rich) :
    ∀ x ∈ r.grid.C, 3 ≤ (r.grid.A.filter fun p => r.grid.s p + x ∈ r.grid.B).card := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have n := r.rich_rows h i (r.cl hi)
  rw [(r.kc _ (r.cl hi)).mp hi] at n
  exact n

end Chart

end
end OMA.S_g_gasca_maeztu_7.Anchor
end
-- === END W25BChart.lean ===

-- === BEGIN W25BSpare.lean ===
section
namespace OMA.S_g_gasca_maeztu_7.Anchor
open Finset OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open scoped Classical
noncomputable section

namespace Grid
variable {α : Type} (g : Grid α)


theorem two_spare {A : Finset α} {C : Finset ℝ} {x : ℝ}
    (n : A.card = 7) (m : C.card = 6) (hx : x ∈ C) {f : α → ℝ}
    (part : C.erase x ⊆ A.image f) :
    ∃ p ∈ A.image f, ∃ q ∈ A.image f,
      ∀ H : ℝ → ℝ,
        (∑ i ∈ A, H (f i)) + H x = H p + H q + C.sum H ∧
        (∏ i ∈ A, H (f i)) * H x = H p * H q * C.prod H := by
  let T := C.erase x
  have nt : T.card = 5 := by unfold T; rw [card_erase_of_mem hx,m]
  have pick : ∀ y ∈ T, ∃ p ∈ A, f p = y := fun _ hy => mem_image.mp (part hy)
  obtain ⟨w,_⟩ := card_pos.mp (show 0 < A.card by omega)
  let _ : Nonempty α := ⟨w⟩
  choose! i hi using pick
  have ii : Set.InjOn i ↑T := by
    intro p hp q hq eq
    rw [← (hi p hp).2,← (hi q hq).2,eq]
  have sub : T.image i ⊆ A := image_subset_iff.mpr fun y hy => (hi y hy).1
  have two : (A \ T.image i).card = 2 := by
    rw [card_sdiff_of_subset sub,card_image_iff.mpr ii,nt,n]
  obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp two
  have hp := mem_sdiff.mp (show p ∈ A \ T.image i by rw [eq];simp)
  have hq := mem_sdiff.mp (show q ∈ A \ T.image i by rw [eq];simp)
  refine ⟨f p,mem_image_of_mem _ hp.1,f q,mem_image_of_mem _ hq.1,fun H => ?_⟩
  have sumt : (∑ a ∈ T.image i, H (f a)) = T.sum H :=
    (sum_image ii).trans (sum_congr rfl (fun y hy => congrArg H (hi y hy).2))
  have prodt : (∏ a ∈ T.image i, H (f a)) = T.prod H :=
    (prod_image ii).trans (prod_congr rfl (fun y hy => congrArg H (hi y hy).2))
  constructor
  · rw [← sum_sdiff sub,eq,sum_pair ne,sumt,← add_sum_erase _ H hx]
    unfold T
    ring
  rw [← prod_sdiff sub,eq,prod_pair ne,prodt,← mul_prod_erase _ H hx]
  unfold T
  ring

theorem pairC {x : ℝ} (hx : x ∈ g.C) {f : α → ℝ} (h : g.omC x f) :
    ∃ p ∈ g.A.image (g.P f), ∃ q ∈ g.A.image (g.P f),
      p + q = x + g.L ∧ p * q = g.K * (g.M - 1) * x := by
  obtain ⟨p,hp,q,hq,r⟩ := two_spare g.na g.nc hx h.2.1
  obtain ⟨a,b⟩ := r id
  change g.A.sum (g.P f) + x = p + q + g.C.sum id at a
  change g.A.prod (g.P f) * x = p * q * g.C.prod id at b
  rw [g.totalP h.1] at a
  rw [g.link_prod f,(g.fullQ h.1 h.2.2.2).2 (fun y => y-1)] at b
  refine ⟨p,hp,q,hq,by linarith,?_⟩
  unfold K
  have nz := g.c0
  field_simp
  linear_combination -b

theorem pairD {y : ℝ} (hy : y ∈ g.D) {f : α → ℝ} (h : g.omD y f) :
    ∃ p ∈ g.A.image (g.Q f), ∃ q ∈ g.A.image (g.Q f),
      p * q = g.M * y ∧ g.K * (p-1) * (q-1) = g.L * (y-1) := by
  obtain ⟨p,hp,q,hq,r⟩ := two_spare g.na g.nd hy h.2.1
  have b := (r id).2
  have e := (r (fun t => t-1)).2
  change g.A.prod (g.Q f) * y = p * q * g.D.prod id at b
  rw [g.totalQ h.1] at b
  refine ⟨p,hp,q,hq, mul_right_cancel₀ g.d0 (by rw [← b]; ring),?_⟩
  have a := (g.fullP h.1 h.2.2.2).2 id
  change g.A.prod (g.P f) = g.L * g.C.prod id at a
  rw [g.link_prod f] at a
  unfold K
  have nz := g.c0
  field_simp
  linear_combination (y-1)*a - (g.A.prod g.s)*e

end Grid

end
end OMA.S_g_gasca_maeztu_7.Anchor
end
-- === END W25BSpare.lean ===

-- === BEGIN W27SecondSweep.lean ===
section
namespace Second
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem checks1 : tests 1 4 = false := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem checks5 : tests 5 4 = false := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem checks9 : tests 9 4 = false := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem checks13 : tests 13 4 = false := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem checks17 : tests 17 4 = false := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem checks21 : tests 21 4 = false := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem checks25 : tests 25 4 = false := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem checks29 : tests 29 4 = false := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem checks33 : tests 33 4 = false := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem checks37 : tests 37 4 = false := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem checks41 : tests 41 4 = false := by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
theorem checks45 : tests 45 4 = false := by decide +kernel
end Second
end
-- === END W27SecondSweep.lean ===

-- === BEGIN W29SecondCoverage.lean ===
section
namespace Second.Sections
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V : Space I} {R : Set (Vec I)} {x : Vec I}

set_option maxHeartbeats 900000 in
def Vanish (V : Space I) (R : Set (Vec I)) (f : Test I) : Prop :=
  ∀ y ∈ R, Good V y → f y=0

set_option maxHeartbeats 900000 in
def Testable (V : Space I) (R : Set (Vec I)) (f : Test I) : Prop :=
  Vanish V R f ∨ (∃ y ∈ R, Good V y ∧ 0 < f y) ∧ (∃ z ∈ R, Good V z ∧ f z < 0)

set_option maxHeartbeats 900000 in
theorem testable (basis : BasisOn V R) (xv : x ∈ V) (xp : ∀ i, 0 < x i)
    {f : Test I} (fx : f x=0) : Testable V R f := by
  by_cases zero : Vanish V R f
  · exact .inl zero
  unfold Vanish at zero
  push Not at zero
  obtain ⟨y,yr,hy,ne⟩ := zero
  right
  rcases lt_or_gt_of_ne ne with neg|pos
  · have g : (-f) x=0 := by rw [LinearMap.neg_apply,fx,neg_zero]
    have py : 0 < (-f) y := by rw [LinearMap.neg_apply,neg_pos]; exact neg
    obtain ⟨z,zr,hz,p⟩ := possible basis xv xp g y hy py
    rw [LinearMap.neg_apply,neg_lt_zero] at p
    exact ⟨⟨z,zr,hz,p⟩,⟨y,yr,hy,neg⟩⟩
  exact ⟨⟨y,yr,hy,pos⟩,possible basis xv xp fx y hy pos⟩

set_option maxHeartbeats 900000 in
theorem from_rays (basis : BasisOn V R) (xv : x ∈ V) (xp : ∀ i, 0 ≤ x i)
    {f : Test I} (all : Vanish V R f) : f x=0 := by
  apply generate basis (fun y => f y=0) _ _ _ all x xv xp
  · exact map_zero f
  · intro a b ha hb
    rw [map_add,ha,hb,add_zero]
  intro t a _ ha
  rw [map_smul,ha,smul_zero]

set_option maxHeartbeats 900000 in
/-- A normalisation rule can prune redundant support and scale ray
representatives. The condition also allows choosing the identity. -/
def Safe (reduce : Space I → Set (Vec I) → Set (Vec I)) : Prop :=
  ∀ U T, BasisOn U T → BasisOn U (reduce U T)

/-- A trace only branches along the supplied equations and only on
tests for which every ray vanishes or both signs occur. -/
inductive Trace (reduce : Space I → Set (Vec I) → Set (Vec I))
    (tests : Set (Test I)) : Space I → Set (Vec I) → Prop
  | start : Trace reduce tests ⊤ (standard I)
  | next {U T} (prior : Trace reduce tests U T) (f : Test I)
      (allowed : f ∈ tests) (ok : Testable U T f) :
      Trace reduce tests (U ⊓ LinearMap.ker f)
        (reduce (U ⊓ LinearMap.ker f) (cross T f))

set_option maxHeartbeats 900000 in
theorem covered (reduce : Space I → Set (Vec I) → Set (Vec I)) (safe : Safe reduce)
    (tests : Finset (Test I)) (xp : ∀ i, 0 < x i) :
    ∃ U T, Trace reduce ↑tests U T ∧ BasisOn U T ∧ x ∈ U ∧
      ∀ f ∈ tests, f x=0 ↔ Vanish U T f := by
  have visit (H : Finset (Test I)) (sub : H ⊆ tests) :
      ∃ U T, Trace reduce ↑tests U T ∧ BasisOn U T ∧ x ∈ U ∧
        ∀ f ∈ H, f x=0 → ∀ y ∈ U, f y=0 := by
    induction H using Finset.induction_on with
    | empty => exact ⟨⊤,standard I,.start,orthant,by simp,by simp⟩
    | @insert f H _ ih =>
      obtain ⟨U,T,tr,basis,xv,all⟩ := ih ((subset_insert ..).trans sub)
      by_cases fx : f x=0
      · refine ⟨U ⊓ LinearMap.ker f,reduce _ (cross T f),
          .next tr f (sub (mem_insert_self ..)) (testable basis xv xp fx),
          safe _ _ (cut basis f),⟨xv,LinearMap.mem_ker.mpr fx⟩,?_⟩
        intro g hg gx y hy
        rcases mem_insert.mp hg with eq|k
        · subst g
          exact LinearMap.mem_ker.mp hy.2
        exact all g k gx y hy.1
      refine ⟨U,T,tr,basis,xv,?_⟩
      intro g hg gx
      exact all g ((mem_insert.mp hg).resolve_left (fun eq => fx (eq ▸ gx))) gx
  obtain ⟨U,T,tr,basis,xv,all⟩ := visit tests subset_rfl
  exact ⟨U,T,tr,basis,xv,fun f hf =>
    ⟨fun fx y _ hy => all f hf fx y hy.1,from_rays basis xv (fun i => (xp i).le)⟩⟩

end
end Second.Sections

namespace Second.Ordered
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [LinearOrder J]

set_option maxHeartbeats 900000 in
/-- Equal positive distances cancel down to two non-overlapping
intervals, possibly touching. The new equation is equivalent as a
linear form for every other configuration of the same indices. -/
theorem reduce_tie {s : J → ℝ} (inc : StrictMono s) {a b c d : J}
    (ab : a < b) (cd : c < d) (ac : a ≤ c)
    (eq : s b-s a=s d-s c) :
    (a=c ∧ b=d) ∨ ∃ i j k l : J, i < j ∧ j ≤ k ∧ k < l ∧
      ∀ t : J → ℝ, t b-t a=t d-t c ↔ t j-t i=t l-t k := by
  rcases ac.eq_or_lt with same|lt
  · subst c
    exact .inl ⟨rfl,inc.injective (by linarith)⟩
  have bd : b < d := inc.lt_iff_lt.mp (by linarith [inc lt])
  rcases le_total b c with bc|cb
  · exact .inr ⟨a,b,c,d,ab,bc,cd,fun _ => Iff.rfl⟩
  exact .inr ⟨a,c,b,d,lt,cb,bd,fun _ => by constructor <;> intro h <;> linarith⟩

end
end Second.Ordered

namespace Second.Ordered
open Second.Sections Finset
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [LinearOrder J]

set_option maxHeartbeats 900000 in
def equalLength (s : J → Test I) (i j k l : J) : Test I :=
  (s j - s i) - (s l - s k)

omit [Fintype I] [LinearOrder J] in
set_option maxHeartbeats 900000 in
theorem length_zero (s : J → Test I) (x : Vec I) (i j k l : J) :
    equalLength s i j k l x=0 ↔ s j x-s i x=s l x-s k x := by
  simp only [equalLength,LinearMap.sub_apply,sub_eq_zero]

set_option maxHeartbeats 900000 in
/-- A single allowed trace handles all true equalities of positive
distances at once, including ties between overlapping intervals. -/
theorem all_ties (reduce : Space I → Set (Vec I) → Set (Vec I)) (safe : Safe reduce)
    (tests : Finset (Test I)) (s : J → Test I)
    (suff : ∀ i j k l, i < j → j ≤ k → k < l → equalLength s i j k l ∈ tests)
    (x : Vec I) (xp : ∀ i, 0 < x i) (inc : StrictMono fun j => s j x) :
    ∃ U T, Trace reduce ↑tests U T ∧ BasisOn U T ∧ x ∈ U ∧
      ∀ a b c d, a < b → c < d →
        (s b x-s a x=s d x-s c x ↔ Vanish U T (equalLength s a b c d)) := by
  obtain ⟨U,T,tr,basis,xv,law⟩ := covered reduce safe tests xp
  have one (a b c d : J) (ab : a < b) (cd : c < d) (ac : a ≤ c)
      (eq : s b x-s a x=s d x-s c x) :
      Vanish U T (equalLength s a b c d) := by
    rcases reduce_tie inc ab cd ac eq with ⟨rfl,rfl⟩|⟨i,j,k,l,ij,jk,kl,testEq⟩
    · intro y _ _
      exact (length_zero ..).mpr rfl
    have good := (law _ (suff i j k l ij jk kl)).mp
      ((length_zero ..).mpr ((testEq (fun j => s j x)).mp eq))
    intro y yr hy
    exact (length_zero ..).mpr ((testEq (fun j => s j y)).mpr
      ((length_zero ..).mp (good y yr hy)))
  refine ⟨U,T,tr,basis,xv,?_⟩
  intro a b c d ab cd
  constructor
  · intro eq
    rcases le_total a c with ac|ca
    · exact one a b c d ab cd ac eq
    have good := one c d a b cd ab ca eq.symm
    intro y yr hy
    exact (length_zero ..).mpr ((length_zero ..).mp (good y yr hy)).symm
  intro van
  exact (length_zero ..).mp (from_rays basis xv (fun i => (xp i).le) van)

end
end Second.Ordered
end
-- === END W29SecondCoverage.lean ===

-- === BEGIN W25BAnchor.lean ===
section
namespace OMA.S_g_gasca_maeztu_7.Anchor
open Finset OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open scoped Classical
noncomputable section

namespace Grid
variable {α : Type} (g : Grid α)


theorem centerC {x : ℝ} {f : α → ℝ} (h : g.omC x f) {i : α}
    (hi : i ∈ g.A) (hit : g.P f i = 0) : g.M = 1 := by
  have q := (g.atCentre hi).mpr hit
  have a := (g.fullQ h.1 h.2.2.2).2 (fun t => t-1)
  have b : (∏ p ∈ g.A, (g.Q f p-1)) = 0 := prod_eq_zero hi (sub_eq_zero.mpr q)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (a.symm.trans b)).resolve_right g.h0)

theorem centerD {y : ℝ} {f : α → ℝ} (h : g.omD y f) {i : α}
    (hi : i ∈ g.A) (hit : g.P f i = 0) : g.L = 0 := by
  have a := (g.fullP h.1 h.2.2.2).2 id
  have b : (∏ p ∈ g.A, g.P f p) = 0 := prod_eq_zero hi hit
  exact (mul_eq_zero.mp (a.symm.trans b)).resolve_right g.c0

theorem avoidC {x : ℝ} {f : α → ℝ} (h : g.omC x f) (away : g.away f) : g.M ≠ 1 := by
  intro e
  obtain ⟨i,hi,eq⟩ := mem_image.mp (g.fullQ h.1 h.2.2.2).1
  exact away (mem_image.mpr ⟨_,hi,(g.atCentre hi).mp (eq.trans e)⟩)
theorem avoidD {y : ℝ} {f : α → ℝ} (h : g.omD y f) (away : g.away f) : g.L ≠ 0 :=
  fun e => away (e ▸ (g.fullP h.1 h.2.2.2).1)

theorem anchorC {x : ℝ} (hx : x ∈ g.C) {f : α → ℝ} (h : g.omC x f) {i : α}
    (hi : i ∈ g.A) (hit : g.P f i = 0) :
    g.s i * (x + g.L) = g.K * x := by
  let R := g.A.erase i
  have n : R.card = 6 := by unfold R; rw [card_erase_of_mem hi,g.na]
  have d : g.D ⊆ R.image (g.Q f) := erase_off h.2.2.2
    (fun e => g.ou ((g.atCentre hi).mpr hit ▸ e))
  have c : g.C.erase x ⊆ R.image (g.P f) := erase_off h.2.1
    (fun e => g.nz (hit ▸ mem_of_mem_erase e))
  have ds : R.image (g.Q f) = g.D :=
    (eq_of_subset_of_card_le d (card_image_le.trans_eq (n.trans g.nd.symm))).symm
  have di : Set.InjOn (g.Q f) ↑R := card_image_iff.mp (by rw [ds,g.nd,n])
  have b : (∏ p ∈ R, (g.Q f p - 1)) = (∏ y ∈ g.D, (y-1)) := by
    rw [← ds,prod_image di]
  obtain ⟨j,_,a⟩ := spare (show R.card = (g.C.erase x).card + 1 by
    rw [card_erase_of_mem hx,g.nc,n]) c
  have sm := g.totalP h.1
  rw [← add_sum_erase _ _ hi,hit,zero_add] at sm
  have move : g.P f j = x + g.L := by
    have s := (a id).1
    have cc := add_sum_erase g.C id hx
    change R.sum (g.P f) = g.L + g.C.sum id at sm
    simp only [id_eq] at s cc sm
    linarith

  have pp : R.prod (g.P f) = (x + g.L) * (g.C.erase x).prod id := by
    exact (a id).2.trans (by rw [move]; rfl)
  have eq : R.prod (g.P f) = R.prod g.s * (g.D.prod fun y => y-1) := by
    rw [← b,← prod_mul_distrib]
    exact prod_congr rfl fun _ hp => g.link f (mem_of_mem_erase hp)
  have kh : g.K * g.C.prod id = g.A.prod g.s * (g.D.prod fun y => y-1) := by
    exact div_mul_cancel₀ _ g.c0
  apply mul_right_cancel₀ g.c0
  rw [mul_right_comm g.K x,kh,← mul_prod_erase g.C id hx,← mul_prod_erase g.A g.s hi]
  change g.s i * (x + g.L) * (x * (g.C.erase x).prod id) =
    g.s i * R.prod g.s * (g.D.prod fun y => y - 1) * x
  linear_combination (g.s i * x) * (pp.symm.trans eq)

theorem anchorD {y : ℝ} (hy : y ∈ g.D) {f : α → ℝ} (h : g.omD y f) {i : α}
    (hi : i ∈ g.A) (hit : g.P f i = 0) :
    g.s i * (y - 1) = g.K * (g.M * y - 1) := by
  let R := g.A.erase i
  have n : R.card = 6 := by unfold R; rw [card_erase_of_mem hi,g.na]
  have q := (g.atCentre hi).mpr hit
  have c : g.C ⊆ R.image (g.P f) := erase_off h.2.2.2 (fun e => g.nz (hit ▸ e))
  have d : g.D.erase y ⊆ R.image (g.Q f) := erase_off h.2.1
    (fun e => g.ou (q ▸ mem_of_mem_erase e))
  have cs : R.image (g.P f) = g.C :=
    (eq_of_subset_of_card_le c (card_image_le.trans_eq (n.trans g.nc.symm))).symm
  have ci : Set.InjOn (g.P f) ↑R := card_image_iff.mp (by rw [cs,g.nc,n])
  have b : R.prod (g.P f) = g.C.prod id := by
    rw [← cs,prod_image ci]
    rfl
  obtain ⟨j,_,a⟩ := spare (show R.card = (g.D.erase y).card + 1 by
    rw [card_erase_of_mem hy,g.nd,n]) d
  have sm := g.totalQ h.1
  rw [← mul_prod_erase _ _ hi,q,one_mul] at sm
  have move : g.Q f j = g.M * y := by
    have s := (a id).2
    change R.prod (g.Q f) = g.M * g.D.prod id at sm
    rw [← mul_prod_erase g.D id hy,← mul_assoc] at sm
    have hn : (g.D.erase y).prod id ≠ 0 := prod_ne_zero_iff.mpr fun t ht e =>
      g.nu ((show t = 0 from e) ▸ mem_of_mem_erase ht)
    exact mul_right_cancel₀ hn (s.symm.trans sm)
  have pp := (a (fun t => t-1)).2
  rw [move] at pp
  have eq : g.C.prod id = R.prod g.s * ((g.M * y-1) * ((g.D.erase y).prod fun t => t-1)) := by
    rw [← b,← pp,← prod_mul_distrib]
    exact prod_congr rfl fun _ hp => g.link f (mem_of_mem_erase hp)
  have kh : g.K * g.C.prod id = g.A.prod g.s * (g.D.prod fun t => t-1) :=
    div_mul_cancel₀ _ g.c0
  apply mul_right_cancel₀ g.c0
  rw [mul_right_comm g.K (g.M * y - 1),kh,← mul_prod_erase g.A g.s hi,
    ← mul_prod_erase g.D (fun t => t-1) hy,eq]
  unfold R
  ring

end Grid

end
end OMA.S_g_gasca_maeztu_7.Anchor
end
-- === END W25BAnchor.lean ===

-- === BEGIN W25BBridge.lean ===
section
namespace OMA.S_g_gasca_maeztu_7.Anchor
open Finset OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open scoped Classical
noncomputable section

namespace Grid
variable {α : Type} (g : Grid α)


def rows := g.A.image g.s
theorem rows_card : g.rows.card = 7 := (card_image_iff.mpr g.si).trans g.na

theorem transport {f : α → ℝ} (h : g.valid f) :
    ∃ w : ℝ → ℝ, g.rows.image w = g.B ∧ ∀ i ∈ g.A, w (g.s i) = f i := by
  obtain ⟨a,_⟩ := card_pos.mp (show 0 < g.A.card by rw [g.na]; decide)
  let _ : Nonempty α := ⟨a⟩
  have lift : ∀ x ∈ g.rows, ∃ i ∈ g.A, g.s i = x := fun _ hx => mem_image.mp hx
  choose! t ht using lift
  have agree (i) (hi : i ∈ g.A) : t (g.s i) = i := by
    obtain ⟨j,e⟩ := ht (g.s i) (mem_image_of_mem g.s hi)
    exact g.si j hi e
  refine ⟨fun p => f (t p),?_,fun i hi => congrArg f (agree _ hi)⟩
  unfold rows
  rw [image_image]
  exact (image_congr fun i hi => congrArg f (agree i hi)).trans h

theorem many {p : ℝ → Prop} [DecidablePred p] (h : 3 ≤ (g.A.filter fun i => p (g.s i)).card) :
    3 ≤ (g.rows.filter p).card := by
  have ii : Set.InjOn g.s ↑(g.A.filter fun i => p (g.s i)) :=
    fun _ hi _ hj => g.si (mem_filter.mp hi).1 (mem_filter.mp hj).1
  rw [← card_image_iff.mpr ii] at h
  exact h.trans (card_le_card (image_subset_iff.mpr (fun i hi =>
    mem_filter.mpr ⟨mem_image_of_mem g.s (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)))

theorem slotP {f : α → ℝ} (h : g.valid f) {x} (hx : x ∈ g.A.image (g.P f)) :
    ∃ a ∈ g.rows, a + x ∈ g.B := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨_,mem_image_of_mem g.s hi,by
    unfold P
    rw [show g.s i+(f i-g.s i) = f i by ring,← show g.A.image f = _ from h]
    exact mem_image_of_mem _ hi⟩

theorem slotQ {f : α → ℝ} (h : g.valid f) {x} (hx : x ∈ g.A.image (g.Q f)) :
    ∃ a ∈ g.rows, x * a ∈ g.B := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨_,mem_image_of_mem g.s hi,by
    unfold Q
    rw [div_mul_cancel₀ _ (g.row hi),← show g.A.image f = _ from h]
    exact mem_image_of_mem _ hi⟩

theorem centeredP {x : ℝ} (hx : x ∈ g.C) {f : α → ℝ} (h : g.omC x f)
    {i : α} (hi : i ∈ g.A) (hit : g.P f i = 0) :
    g.s i ∈ g.rows ∩ g.B ∧ g.s i * (x + g.L) = g.K * x ∧
    ∃ w : ℝ → ℝ, g.rows.image w = g.B ∧ w (g.s i) = g.s i ∧
      g.D ⊆ g.rows.image fun p => w p / p := by
  obtain ⟨w,hw,he⟩ := g.transport h.1
  have eq : w (g.s i) = g.s i := (he i hi).trans (sub_eq_zero.mp hit)
  have rc : g.s i ∈ g.rows := mem_image_of_mem _ hi
  exact ⟨mem_inter.mpr ⟨rc,hw ▸ mem_image.mpr ⟨_,rc,eq⟩⟩,
    g.anchorC hx h hi hit,w,hw,eq,by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (h.2.2.2 hy)
      exact mem_image.mpr ⟨_,mem_image_of_mem g.s hp,by rw [he p hp];rfl⟩⟩

theorem centeredQ {x : ℝ} (hx : x ∈ g.D) {f : α → ℝ} (h : g.omD x f)
    {i : α} (hi : i ∈ g.A) (hit : g.P f i = 0) :
    g.s i ∈ g.rows ∩ g.B ∧ g.s i * (x - 1) = g.K * (g.M * x - 1) ∧
    ∃ w : ℝ → ℝ, g.rows.image w = g.B ∧ w (g.s i) = g.s i ∧
      g.C ⊆ g.rows.image fun p => w p - p := by
  obtain ⟨w,hw,he⟩ := g.transport h.1
  have eq : w (g.s i) = g.s i := (he i hi).trans (sub_eq_zero.mp hit)
  have rc : g.s i ∈ g.rows := mem_image_of_mem _ hi
  exact ⟨mem_inter.mpr ⟨rc,hw ▸ mem_image.mpr ⟨_,rc,eq⟩⟩,
    g.anchorD hx h hi hit,w,hw,eq,by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (h.2.2.2 hy)
      exact mem_image.mpr ⟨_,mem_image_of_mem g.s hp,by rw [he p hp];rfl⟩⟩

end Grid

end
end OMA.S_g_gasca_maeztu_7.Anchor
end
-- === END W25BBridge.lean ===

-- === BEGIN W25BFinite.lean ===
section
namespace OMA.S_g_gasca_maeztu_7.Anchor
open Finset Function
open scoped Classical
noncomputable section

variable {α : Type} {S : Finset α} {f : α → α}

def chain (f : α → α) (x : α) (m : ℕ) := (range m).image fun i => f^[i] x

theorem chain_succ (u : α) (m : ℕ) :
    chain f u (m+1) = insert u (chain f (f u) m) := by
  ext t
  simp only [chain,mem_image,mem_range,mem_insert]
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i,Nat.lt_of_succ_lt_succ hi,(iterate_succ_apply f i u).symm⟩
  rintro (rfl | ⟨i,hi,rfl⟩)
  · exact ⟨0,Nat.succ_pos _,rfl⟩
  exact ⟨i+1,Nat.succ_lt_succ hi,iterate_succ_apply f i u⟩

theorem two_chains (height : α → ℝ) (inc : ∀ t ∈ S, height t < height (f t))
    (s t u : α) (off : u ∉ S)
    (reach : ∀ y ∈ insert u S, y = s ∨ y = t ∨ ∃ x ∈ S, y = f x) :
    ∃ m n : ℕ, m + n = S.card ∧ S = chain f s m ∪ chain f t n ∧
      (u = f^[m] s ∨ u = f^[n] t) := by
  induction S using Finset.strongInductionOn generalizing s t with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | hS
    · subst S
      exact ⟨0,0,rfl,by simp [chain],by simpa using reach u (by simp)⟩
    obtain ⟨v,hv,low⟩ := S.exists_min_image height hS
    have nxt (y) (hy : y ∈ insert u (S.erase v)) :
        y ≠ v ∧ (y = s ∨ y = t ∨ y = f v ∨ ∃ x ∈ S.erase v, y = f x) := by
      constructor
      · rcases mem_insert.mp hy with rfl|k
        · exact fun e => off (e.symm ▸ hv)
        exact (mem_erase.mp k).1
      rcases reach y (insert_subset_insert u (erase_subset ..) hy) with hs | ht | ⟨x,hx,rfl⟩
      · exact Or.inl hs
      · exact Or.inr (Or.inl ht)
      by_cases e : x = v
      · exact Or.inr (Or.inr (Or.inl (congrArg f e)))
      exact Or.inr (Or.inr (Or.inr ⟨x,mem_erase.mpr ⟨e,hx⟩,rfl⟩))
    have recu := ih (S.erase v) (erase_ssubset hv)
    have inc' : ∀ x ∈ S.erase v, height x < height (f x) :=
      fun x hx => inc x (mem_of_mem_erase hx)
    have off' : u ∉ S.erase v := fun e => off (mem_of_mem_erase e)
    have size := card_erase_add_one hv
    rcases reach v (mem_insert_of_mem hv) with vs | vt | ⟨x,hx,e⟩
    · subst s
      obtain ⟨m,n,sz,eq,last⟩ := recu inc' (f v) t off' (by
        intro y hy
        obtain ⟨a,b⟩ := nxt y hy
        tauto)
      refine ⟨m+1,n,by omega,?_,by simpa only [iterate_succ_apply] using last⟩
      rw [chain_succ,insert_union,← eq,insert_erase hv]
    · subst t
      obtain ⟨m,n,sz,eq,last⟩ := recu inc' s (f v) off' (by
        intro y hy
        obtain ⟨a,b⟩ := nxt y hy
        tauto)
      refine ⟨m,n+1,by omega,?_,by simpa only [iterate_succ_apply] using last⟩
      rw [chain_succ,union_insert,← eq,insert_erase hv]
    exact (not_lt_of_ge (low x hx) (e.symm ▸ inc x hx)).elim

theorem split_excess (height : α → ℝ) {A B : Finset α} (ha : A.card=S.card+1) (hb : B.card=S.card+1)
    (sub : S ⊆ A ∩ B) (inc : ∀ t ∈ S, height t < height (f t))
    (count : S.card ≤ (A.filter fun t => f t ∈ B).card) (inj : Set.InjOn f ↑A) :
    ∃ a b j m n, a ∉ S ∧ b ∉ S ∧ A = insert a S ∧ B = insert b S ∧ m + n = S.card ∧
      S = chain f (f a) m ∪ chain f j n ∧ (b = f^[m] (f a) ∨ b = f^[n] j) := by
  have one (V : Finset α) (e : V.card = S.card+1) (h : S ⊆ V) :
      ∃ a ∉ S, V = insert a S := by
    have d := card_sdiff_of_subset h
    obtain ⟨a,ea⟩ := card_eq_one.mp (show (V \ S).card = 1 by omega)
    have k : a ∈ V \ S := ea.symm ▸ mem_singleton_self _
    exact ⟨a,(mem_sdiff.mp k).2,by rw [← singleton_union,← ea,sdiff_union_of_subset h]⟩
  obtain ⟨a,na,ea⟩ := one A ha (sub.trans inter_subset_left)
  obtain ⟨b,nb,eb⟩ := one B hb (sub.trans inter_subset_right)
  let R := A.filter fun t => f t ∈ B
  have rs : R ⊆ A := filter_subset _ _
  have card : (R.image f).card = R.card := card_image_iff.mpr (inj.mono (show (↑R : Set α) ⊆ ↑A from rs))
  have rb : R.image f ⊆ B := image_subset_iff.mpr fun _ ht => (mem_filter.mp ht).2
  have missing : ∃ j, ∀ y ∈ B, y ∉ R.image f → y = j := by
    rcases (B \ R.image f).eq_empty_or_nonempty with e|h
    · exact ⟨b,fun y hy ny => (notMem_empty _ (e ▸ mem_sdiff.mpr ⟨hy,ny⟩)).elim⟩
    have n := card_sdiff_of_subset rb
    have lo := card_pos.mpr h
    change S.card ≤ R.card at count
    obtain ⟨j,ej⟩ := card_eq_one.mp (show (B \ R.image f).card = 1 by omega)
    exact ⟨j,fun y hy ny => mem_singleton.mp (ej ▸ mem_sdiff.mpr ⟨hy,ny⟩)⟩
  obtain ⟨j,hj⟩ := missing
  have reach (y) (hy : y ∈ insert b S) : y = f a ∨ y = j ∨ ∃ x ∈ S, y = f x := by
    by_cases k : y ∈ R.image f
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp k
      have hx' := rs hx
      rw [ea] at hx'
      rcases mem_insert.mp hx' with rfl|h
      · exact Or.inl rfl
      exact Or.inr (Or.inr ⟨x,h,rfl⟩)
    exact Or.inr (Or.inl (hj _ (eb.symm ▸ hy) k))
  obtain ⟨m,n,data⟩ := two_chains height inc (f a) j b nb reach
  exact ⟨a,b,j,m,n,na,nb,ea,eb,data⟩

end
end OMA.S_g_gasca_maeztu_7.Anchor
namespace OMA.S_g_gasca_maeztu_7.Anchor
open Finset Function
open scoped Classical
noncomputable section

/-- Equalities of differences, allowing one shift, have small coefficients. -/
def approx (L δ : ℝ) (r : ℤ) :=
  ∀ e k : ℤ, -2 ≤ e → e ≤ 2 → -15 ≤ k → k ≤ 15 →
    ((e:ℝ)*δ + (k:ℝ)*L = 0 ↔ e*r+2*k=0)

theorem approx_exists {L : ℝ} (nz : L ≠ 0) (δ : ℝ) :
    ∃ r : ℤ, -30 ≤ r ∧ r ≤ 31 ∧ approx L δ r ∧
      (r = 31 ∨ 2*δ = r*L) := by
  by_cases sat : ∃ r : ℤ, -30 ≤ r ∧ r ≤ 30 ∧ 2*δ = r*L
  · obtain ⟨r,lo,hi,eq⟩ := sat
    refine ⟨r,lo,by omega,?_,Or.inr eq⟩
    intro e k _ _ _ _
    have comp : (((e*r+2*k:ℤ):ℝ))*L = 2*((e:ℝ)*δ + (k:ℝ)*L) := by
      push_cast
      linear_combination -e*eq
    have h := congrArg (fun x : ℝ => x = 0) comp
    have hh : (e:ℝ)*δ+k*L=0 ↔ (((e*r+2*k:ℤ):ℝ))=0 := by
      simpa [nz] using (Iff.of_eq h.symm)
    exact_mod_cast hh
  refine ⟨31,by decide,by decide,?_,Or.inl rfl⟩
  intro e k elo ehi klo khi
  have avoid (r : ℤ) (lo : -30 ≤ r) (hi : r ≤ 30) : 2*δ ≠ r*L :=
    fun q => sat ⟨r,lo,hi,q⟩
  interval_cases e
  · refine ⟨fun h => ?_,fun h => by omega⟩
    exfalso
    apply avoid k (by omega) (by omega)
    push_cast at h
    linarith
  · refine ⟨fun h => ?_,fun h => by omega⟩
    exfalso
    apply avoid (2*k) (by omega) (by omega)
    push_cast at h ⊢
    linarith
  · simp [nz]
  · refine ⟨fun h => ?_,fun h => by omega⟩
    exfalso
    apply avoid (-2*k) (by omega) (by omega)
    push_cast at h ⊢
    linarith
  refine ⟨fun h => ?_,fun h => by omega⟩
  exfalso
  apply avoid (-k) (by omega) (by omega)
  push_cast at h ⊢
  linarith

variable {L δ a : ℝ} {r : ℤ}
def node (a L δ : ℝ) (r : ℤ) (x : ℝ) (u : ℤ) :=
  ∃ e k : ℤ, 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ k ∧ k ≤ 7 ∧
    x = a + (e:ℝ)*δ + (k:ℝ)*L ∧ u = e*r + 2*k
def label (L δ : ℝ) (r : ℤ) (x : ℝ) (u : ℤ) :=
  ∃ e k : ℤ, -1 ≤ e ∧ e ≤ 1 ∧ -7 ≤ k ∧ k ≤ 7 ∧
    x = (e:ℝ)*δ + (k:ℝ)*L ∧ u = e*r + 2*k

variable {x y : ℝ} {u v : ℤ}

theorem node.diff (h : node a L δ r x u) (g : node a L δ r y v) :
    label L δ r (x-y) (u-v) := by
  obtain ⟨e,k,h1,h2,h3,h4,rfl,rfl⟩ := h
  obtain ⟨i,j,g1,g2,g3,g4,rfl,rfl⟩ := g
  refine ⟨e-i,k-j,by omega,by omega,by omega,by omega,?_,by ring⟩
  push_cast
  ring

theorem label.rel (h : label L δ r x u) (g : label L δ r y v)
    (ap : approx L δ r) (s : ℤ) (lo : -1 ≤ s) (hi : s ≤ 1) :
    x = y + s*L ↔ u = v+2*s := by
  obtain ⟨e,k,h1,h2,h3,h4,rfl,rfl⟩ := h
  obtain ⟨i,j,g1,g2,g3,g4,rfl,rfl⟩ := g
  have q := ap (e-i) (k-j-s) (by omega) (by omega) (by omega) (by omega)
  push_cast at q
  constructor
  · intro h
    have hz := q.mp (by linear_combination h)
    linear_combination hz
  intro h
  have hz := q.mpr (by linear_combination h)
  linear_combination hz

theorem label.eq (h : label L δ r x u) (g : label L δ r y v)
    (ap : approx L δ r) : x = y ↔ u=v := by
  simpa using h.rel g ap 0 (by decide) (by decide)

theorem node.eq (h : node a L δ r x u) (g : node a L δ r y v)
    (ap : approx L δ r) : x = y ↔ u=v := by
  have z : label L δ r 0 0 := ⟨0,0,by decide,by decide,by decide,by decide,by simp,by simp⟩
  simpa [sub_eq_zero] using (h.diff g).eq z ap

theorem card_dedup {β : Type} [DecidableEq β] (T : List β) :
    T.toFinset.card = T.dedup.length := by
  have eq : T.dedup.toFinset = T.toFinset := by ext; simp
  rw [← eq,List.toFinset_card_of_nodup (List.nodup_dedup _)]

theorem card_map_list {α : Type} {β : Type} [DecidableEq β] {V : Finset α} {T : List β}
    {P : α → β → Prop} (maps : ∀ x ∈ V, ∃ t ∈ T, P x t)
    (rev : ∀ x y t, P x t → P y t → x=y) :
    V.card ≤ T.dedup.length := by
  let f : V → β := fun x => Classical.choose (maps x x.property)
  have spec (x : V) : f x ∈ T ∧ P x.val (f x) := Classical.choose_spec (maps x x.property)
  have inj : Injective f := by
    intro x y e
    exact Subtype.ext (rev _ _ _ (spec x).2 (e.symm ▸ (spec y).2))
  have sub : univ.image f ⊆ T.toFinset :=
    image_subset_iff.mpr fun x _ => List.mem_toFinset.mpr (spec x).1
  have hc := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_dedup] at hc
  exact hc

theorem support_le (A B : List ℤ) (z : ℤ) :
    (A.filter fun x => B.contains (x+z)).dedup.length ≤ (diffs A B).count z := by
  refine (List.dedup_sublist _).length_le.trans ?_
  induction A with
  | nil => simp [diffs]
  | cons a A ih =>
    rw [show diffs (a::A) B = (B.map (fun b => b-a)) ++ diffs A B from rfl,List.count_append]
    by_cases h : a+z ∈ B
    · have pos : 0 < (B.map (fun b => b-a)).count z := List.count_pos_iff.mpr
        (List.mem_map.mpr ⟨a+z,h,by omega⟩)
      rw [List.filter_cons_of_pos (by simpa using h),List.length_cons]
      omega
    rw [List.filter_cons_of_neg (by simpa using h)]
    omega

def represents (a L δ : ℝ) (r : ℤ) (A : Finset ℝ) (T : List ℤ) :=
  ∀ x ∈ A, ∃ t ∈ T, node a L δ r x t

variable {A B : Finset ℝ} {T U : List ℤ}

theorem diff_mem (aT : represents a L δ r A T) (bU : represents a L δ r B U)
    (slot : ∃ z ∈ A, z+x ∈ B) : ∃ u ∈ diffs T U, label L δ r x u := by
  obtain ⟨z,hz,h⟩ := slot
  obtain ⟨i,ti,pi⟩ := aT z hz
  obtain ⟨j,uj,pj⟩ := bU _ h
  exact ⟨j-i,List.mem_flatMap.mpr ⟨i,ti,List.mem_map.mpr ⟨j,uj,rfl⟩⟩,by simpa using pj.diff pi⟩

theorem support_transfers (aT : represents a L δ r A T) (bU : represents a L δ r B U)
    (ap : approx L δ r) (lab : label L δ r x u) :
    (A.filter fun z => z+x ∈ B).card ≤ (diffs T U).count u := by
  refine (card_map_list (P := node a L δ r) ?_ ?_).trans (support_le T U u)
  · intro z hz
    obtain ⟨za,zb⟩ := mem_filter.mp hz
    obtain ⟨i,ti,pi⟩ := aT z za
    obtain ⟨j,uj,pj⟩ := bU _ zb
    have eq : j-i=u := ((pj.diff pi).eq lab ap).mp (by ring)
    exact ⟨i,List.mem_filter.mpr ⟨ti,by simpa [show i+u=j by omega] using uj⟩,pi⟩
  exact fun _ _ _ h g => (h.eq g ap).mpr rfl

theorem rich_transfers (aT : represents a L δ r A T) (bU : represents a L δ r B U)
    (ap : approx L δ r) (n0 : x ≠ 0) (np : x ≠ L) (nm : x ≠ -L)
    (many : 3 ≤ (A.filter fun z => z+x ∈ B).card)
    (spare : ∃ z ∈ A, z+(x+L) ∈ B) :
    ∃ u ∈ rich (diffs T U), label L δ r x u := by
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) many)
  obtain ⟨i,ti,pi⟩ := diff_mem aT bU (x := x) ⟨z,mem_filter.mp hz⟩
  obtain ⟨j,uj,pj⟩ := diff_mem aT bU spare
  have z0 : label L δ r 0 0 := ⟨0,0,by decide,by decide,by decide,by decide,by simp,by simp⟩
  have i0 : i ≠ 0 := mt (pi.eq z0 ap).mpr n0
  have ip : i ≠ 2 := by simpa using mt (pi.rel z0 ap 1 (by decide) (by decide)).mpr (by simpa using np)
  have im : i ≠ -2 := by simpa using mt (pi.rel z0 ap (-1) (by decide) (by decide)).mpr (by simpa using nm)
  have ij : j = i+2 := by simpa using (pj.rel pi ap 1 (by decide) (by decide)).mp (by simp)
  have cnt := many.trans (support_transfers aT bU ap pi)
  refine ⟨i,?_,pi⟩
  simp [rich,ti,i0,ip,im,cnt,← ij,uj]

theorem coherent_test {K : ℝ} (nz : L ≠ 0) {S R : List ℤ}
    (full : ∀ z ∈ S, ∃ d ∈ R, d ≠ -2 ∧ (2*a+z*L)*((d:ℝ)+2)=2*K*d) :
    coherent S R = true := by
  unfold coherent
  refine List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun y hy => ?_
  rw [Bool.or_eq_true]
  by_cases xy : x=y
  · exact Or.inl (by simp [xy])
  obtain ⟨d,hd,nd,dx⟩ := full x hx
  obtain ⟨e,he,_,ey⟩ := full y hy
  have ne : d ≠ e := by
    intro eq
    subst e
    apply xy
    have nd' : (d:ℝ)+2 ≠ 0 := by exact_mod_cast (show d+2 ≠ 0 by omega)
    have h : (x:ℝ) = y := by
      apply mul_right_cancel₀ (mul_ne_zero nz nd')
      linear_combination dx - ey
    exact_mod_cast h
  refine Or.inr (List.any_eq_true.mpr ⟨d,hd,List.any_eq_true.mpr ⟨e,he,
    Bool.and_eq_true_iff.mpr ⟨by simp [ne],List.all_eq_true.mpr fun z hz => ?_⟩⟩⟩)
  obtain ⟨t,ht,_,tz⟩ := full z hz
  refine List.any_eq_true.mpr ⟨t,ht,?_⟩
  unfold gap
  apply beq_iff_eq.mpr
  have same : ((z:ℝ)-x)*(d-e:ℝ)*(t+2:ℝ) = ((y:ℝ)-x)*(d-t:ℝ)*(e+2:ℝ) := by
    apply mul_left_cancel₀ nz
    linear_combination ((e:ℝ)-t)*dx + ((t:ℝ)-d)*ey + ((d:ℝ)-e)*tz
  exact_mod_cast same

theorem reppoint {m n : ℕ} (sz : m+n = 6) {S : Finset ℝ} {j : ℝ}
    (path : S = chain (fun t => t+L) (a+L) m ∪ chain (fun t => t+L) j n)
    (r : ℤ) : represents a L (j-a) r S (coords m n r) := by
  have step (b : ℝ) (i : ℕ) : (fun t => t+L)^[i] b = b + (i:ℝ)*L := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply',ih]
      push_cast
      ring
  intro x hx
  rw [path] at hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    have km := mem_range.mp hk
    refine ⟨2+2*(k:ℤ),?_,0,(k:ℤ)+1,by decide,by decide,by omega,by omega,?_,by ring⟩
    · simp only [coords,seq,List.mem_append,List.mem_map]
      refine Or.inl ⟨k,?_,rfl⟩
      change (k:ℤ) ∈ (List.range m).flatMap (fun i : ℕ => [(i:ℤ)])
      exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr km,List.mem_singleton.mpr rfl⟩
    rw [step]
    push_cast
    ring
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  have kn := mem_range.mp hk
  refine ⟨r+2*(k:ℤ),?_,1,k,by decide,by decide,by omega,by omega,?_,by ring⟩
  · simp only [coords,seq,List.mem_append,List.mem_map]
    refine Or.inr ⟨k,?_,rfl⟩
    change (k:ℤ) ∈ (List.range n).flatMap (fun i : ℕ => [(i:ℤ)])
    exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr kn,List.mem_singleton.mpr rfl⟩
  rw [step]
  push_cast
  ring

theorem node.scale (h : node a L δ r x u) (ex : 2*δ=r*L) :
    2*x = 2*a + (u:ℝ)*L := by
  obtain ⟨e,k,_,_,_,_,rfl,rfl⟩ := h
  push_cast
  linear_combination (e:ℝ)*ex

theorem label.scale (h : label L δ r x u) (ex : 2*δ=r*L) :
    2*x = (u:ℝ)*L := by
  obtain ⟨e,k,_,_,_,_,rfl,rfl⟩ := h
  push_cast
  linear_combination (e:ℝ)*ex

theorem represents.full (rep : represents a L δ r A T) (ap : approx L δ r)
    (eq : T.length=A.card) :
    T.dedup.length=A.card ∧ ∀ t∈T, ∃ x∈A, node a L δ r x t := by
  let f : A → ℤ := fun x => Classical.choose (rep x.val x.property)
  have spec (x : A) : f x ∈ T ∧ node a L δ r x.val (f x) :=
    Classical.choose_spec (rep x.val x.property)
  have inj : Injective f := by
    intro x y h
    exact Subtype.ext (((spec x).2.eq (spec y).2 ap).mpr h)
  have sub : univ.image f ⊆ T.toFinset :=
    image_subset_iff.mpr fun x _ => List.mem_toFinset.mpr (spec x).1
  have card : (univ.image f).card=A.card := by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  have ids : T.toFinset = univ.image f := by
    apply Eq.symm
    refine eq_of_subset_of_card_le sub ?_
    rw [card,← eq,card_dedup]
    exact (List.dedup_sublist _).length_le
  refine ⟨by rw [← card_dedup,ids,card],?_⟩
  intro t ht
  have mem := List.mem_toFinset.mpr ht
  rw [ids] at mem
  obtain ⟨x,_,rfl⟩ := mem_image.mp mem
  exact ⟨x.val,x.property,(spec x).2⟩

theorem translates (b L : ℝ) (i : ℕ) : (fun t => t+L)^[i] b = b+(i:ℝ)*L := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply',ih]
    push_cast
    ring

set_option maxHeartbeats 1600000 in
theorem trial_of_chains {S C : Finset ℝ} {m n : ℕ} {b j K : ℝ} {w : Bool}
    (nz : L ≠ 0) (sz : m+n=6) (ns : S.card=6) (nc : C.card=6)
    (na : A.card=7) (nb : B.card=7)
    (A0 : A=insert a S) (B0 : B=insert b S)
    (path : S = chain (fun t => t+L) (a+L) m ∪ chain (fun t => t+L) j n)
    (last : b = if w then (fun t => t+L)^[m] (a+L) else (fun t => t+L)^[n] j)
    (tight : n=0 → w=true → j=a)
    (norm : r = 31 ∨ 2*(j-a)=r*L) (ap : approx L (j-a) r)
    (target : ∀ x ∈ C, x ≠ 0 ∧ x ≠ L ∧ x ≠ -L ∧
      3 ≤ (A.filter fun z => z+x ∈ B).card ∧ ∃ z ∈ A, z+(x+L) ∈ B)
    (coh : ∀ s ∈ S, ∃ x ∈ C, s*(x+L)=K*x) :
    trial m n r w = true := by
  let T := coords m n r
  let U := 0::T
  let V := endpt m n r w::T
  have len : T.length = 6 := by simp [T,coords,seq,sz]
  have rep : represents a L (j-a) r S T := reppoint sz path r
  have row : represents a L (j-a) r A U := by
    intro z hz
    rw [A0] at hz
    rcases mem_insert.mp hz with rfl|h
    · exact ⟨0,List.mem_cons_self,0,0,by decide,by decide,by decide,by decide,by simp,by simp⟩
    obtain ⟨u,hu,yu⟩ := rep _ h
    exact ⟨u,List.mem_cons_of_mem _ hu,yu⟩
  have col : represents a L (j-a) r B V := by
    intro z hz
    rw [B0] at hz
    rcases mem_insert.mp hz with e|h
    · subst z
      refine ⟨endpt m n r w,List.mem_cons_self,?_⟩
      rw [last]
      cases w
      · refine ⟨1,n,by decide,by decide,by omega,by omega,?_,by simp [endpt]⟩
        simp [translates]
      refine ⟨0,(m:ℤ)+1,by decide,by decide,by omega,by omega,?_,?_⟩
      · simp [translates]
        ring
      simp [endpt]
      ring
    obtain ⟨u,hu,yu⟩ := rep _ h
    exact ⟨u,List.mem_cons_of_mem _ hu,yu⟩
  let R := rich (diffs U V)
  have lab (x) (hx : x ∈ C) : ∃ i ∈ R, label L (j-a) r x i := by
    obtain ⟨h,k,l,o,p⟩ := target x hx
    exact rich_transfers row col ap h k l o p
  have rc : 6 ≤ R.length := by
    rw [← nc]
    exact (card_map_list lab (fun _ _ _ h g => (h.eq g ap).mpr rfl)).trans
      (List.dedup_sublist _).length_le
  have nu : U.dedup.length = 7 := (row.full ap (by simp [U,len,na])).1.trans na
  have nv : V.dedup.length = 7 := (col.full ap (by simp [V,len,nb])).1.trans nb
  unfold trial
  change ((U.dedup.length == 7 && V.dedup.length == 7 && decide (R.length ≥ 6) &&
      ((r == 31 && (n != 0 || !w)) || coherent T R)) = true)
  simp only [nu,nv,ge_iff_le,rc,decide_true,beq_self_eq_true,Bool.true_and]
  by_cases ex : 2*(j-a)=r*L
  · apply Bool.or_eq_true_iff.mpr
    right
    apply coherent_test (a := a) (K := K) nz
    intro u hu
    obtain ⟨s,hs,h⟩ := (rep.full ap (len.trans ns.symm)).2 _ hu
    obtain ⟨x,hx,e⟩ := coh s hs
    obtain ⟨d,hd,g⟩ := lab x hx
    have x0 := (target x hx).2.2.1
    have xL := g.scale ex
    have sL := h.scale ex
    refine ⟨d,hd,?_,?_⟩
    · intro de
      subst d
      norm_num at xL
      exact x0 (by linarith)
    apply mul_right_cancel₀ nz
    linear_combination 4*e - ((d:ℝ)+2)*L*sL + (2*K-2*s)*xL
  have rr := norm.resolve_right ex
  have both : n ≠ 0 ∨ w=false := by
    by_contra! h
    have eq := tight h.1 (by simpa using h.2)
    have eq' := ap 1 0 (by decide) (by decide) (by decide) (by decide)
    simp [rr,eq] at eq'
  exact Bool.or_eq_true_iff.mpr (Or.inl (by simpa [rr] using both))

theorem closed_of_trials (verified : ∀ m n : ℕ, m+n=6 → sweep m n = false)
    {K : ℝ} {S C : Finset ℝ}
    (nz : L ≠ 0) (ns : S.card=6) (nc : C.card=6)
    (na : A.card=7) (nb : B.card=7)
    (sub : S ⊆ A ∩ B)
    (count : 6 ≤ (A.filter fun t => t+L ∈ B).card)
    (target : ∀ x ∈ C, x ≠ 0 ∧ x ≠ L ∧ x ≠ -L ∧
      3 ≤ (A.filter fun z => z+x ∈ B).card ∧ ∃ z ∈ A, z+(x+L) ∈ B)
    (coh : ∀ s ∈ S, ∃ x ∈ C, s*(x+L)=K*x) : False := by
  have inc (t) (_ht : t ∈ S) : t/L < (t+L)/L := by
    rw [add_div,div_self nz]
    linarith
  obtain ⟨a,b,j,m,n,_,_,A0,B0,size,path,last⟩ := split_excess (f := fun t => t+L)
    (fun t => t/L) (by rw [na,ns]) (by rw [nb,ns]) sub inc
    (ns.trans_le count) (fun _ _ _ _ e => add_right_cancel e)
  have normal : ∃ (v : ℝ) (w : Bool),
      S = chain (fun t => t+L) (a+L) m ∪ chain (fun t => t+L) v n ∧
      (b = if w then (fun t => t+L)^[m] (a+L) else (fun t => t+L)^[n] v) ∧
      (n=0 → w=true → v=a) := by
    rcases last with h | h
    · by_cases n0 : n=0
      · exact ⟨a,true,by simpa [chain,n0] using path,h,fun _ _ => rfl⟩
      exact ⟨j,true,path,h,fun e => (n0 e).elim⟩
    exact ⟨j,false,path,h,by simp⟩
  obtain ⟨v,w,ps,hs,tight⟩ := normal
  obtain ⟨r,lo,hi,ap,ex⟩ := approx_exists nz (v-a)
  have siz := size.trans ns
  have tr := trial_of_chains nz siz ns nc na nb A0 B0 ps hs tight ex ap target coh
  have yes : sweep m n = true := by
    refine List.any_eq_true.mpr ⟨(r+30).toNat,List.mem_range.mpr (by omega),?_⟩
    rw [show (((r+30).toNat:ℤ)-30) = r by omega]
    exact Bool.or_eq_true_iff.mpr (by cases w <;> simp [tr])
  exact Bool.false_ne_true ((verified m n siz).symm.trans yes)


end
end OMA.S_g_gasca_maeztu_7.Anchor
namespace OMA.S_g_gasca_maeztu_7.Anchor
open Finset
open scoped Classical
noncomputable section

theorem offset_small {α : Type} (g : Grid α)
    (richC : ∀ x ∈ g.C, 3 ≤ (g.A.filter fun p => g.s p + x ∈ g.B).card)
    (centre : ∀ x ∈ g.C, ∃ f, g.omC x f ∧ ∃ i ∈ g.A, g.P f i = 0)
    (away : ∀ y ∈ g.D, ∃ f, g.omD y f ∧ g.away f)
    (off : g.L ∉ g.C) :
    (g.rows.filter fun t => t + g.L ∈ g.B).card ≤ 5 := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < g.D.card by rw [g.nd];decide)
  obtain ⟨_,fz,az⟩ := away z hz
  have ln := g.avoidD fz az
  have step : ∀ x ∈ g.C, ∃ a ∈ g.rows ∩ g.B, a * (x + g.L) = g.K * x := by
    intro x hx
    obtain ⟨f,hf,i,hi,e⟩ := centre x hx
    obtain ⟨ha,eq,_⟩ := g.centeredP hx hf hi e
    exact ⟨_,ha,eq⟩
  choose! a ha using step
  have inj : Set.InjOn a ↑g.C := by
    intro x hx y hy eq
    have nx : a x ≠ 0 := fun e => g.ns (e ▸ (mem_inter.mp (ha x hx).1).1)
    have xh := (ha x hx).2
    have yh := (ha y hy).2
    rw [← eq] at yh
    apply mul_left_cancel₀ (mul_ne_zero nx ln)
    linear_combination x*yh - y*xh
  by_contra! h
  apply closed_of_trials (K := g.K) verified ln ((card_image_iff.mpr inj).trans g.nc) g.nc
    g.rows_card g.nb (image_subset_iff.mpr fun x hx => (ha x hx).1) h
  · intro x hx
    have x0 : x ≠ 0 := fun e => g.nz (e ▸ hx)
    have xm : x ≠ -g.L := by
      intro e
      have aa := (ha x hx).2
      rw [show x+g.L=0 by rw [e,neg_add_cancel],mul_zero] at aa
      exact mul_ne_zero g.k0 x0 aa.symm
    refine ⟨x0,fun e => off (e ▸ hx),xm,g.many (p := fun t => t+x ∈ g.B) (richC x hx),?_⟩
    obtain ⟨f,hf,i,hi,e⟩ := centre x hx
    obtain ⟨p,hp,q,hq,b,prod⟩ := g.pairC hx hf
    rw [g.centerC hf hi e,sub_self,mul_zero,zero_mul] at prod
    apply g.slotP hf.1
    rw [← b]
    rcases mul_eq_zero.mp prod with rfl | rfl
    · rwa [zero_add]
    rwa [add_zero]
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  exact ⟨x,hx,(ha x hx).2⟩

end
end OMA.S_g_gasca_maeztu_7.Anchor

namespace OMA.S_g_gasca_maeztu_7.Anchor.Chart
noncomputable section
open Finset
open scoped Classical
variable {α : Type} (r : Chart α)

/-- Any additional slot recurring among users of one six lies on that six.
The user at that hit must therefore choose another slot. -/
theorem choices (E : Finset α) (hE : E ⊆ r.c ∪ r.d) (n : E.card=6)
    (shared : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ p ∈ r.a,
      r.f x p = r.f y p → ∃ z ∈ E, r.t (r.f x p) = r.u z * r.s p + r.v z)
    (T : Finset ℝ) (act : ℝ → ℝ)
    (pick : ∀ x ∈ E, ∃ p ∈ r.a, r.grid.s p ∈ T ∧ r.t (r.f x p) = act (r.grid.s p)) :
    2 ≤ T.card ∧
      (T.card ≤ 5 → ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ ∃ p ∈ r.a, r.f x p = r.f y p ∧
        r.grid.s p ∈ T ∧ r.t (r.f x p) = act (r.grid.s p) ∧
        ∃ z ∈ E, r.t (r.f x p) = r.u z * r.s p + r.v z ∧ r.f z p ≠ r.f x p) := by
  obtain ⟨p0,_⟩ := card_pos.mp (show 0 < r.a.card by rw [r.na]; decide)
  let _ : Nonempty α := ⟨p0⟩
  choose! p hp using pick
  let v (x : α) := r.grid.s (p x)
  have inside : E.image v ⊆ T := image_subset_iff.mpr fun x hx => (hp x hx).2.1
  have col (x) (hx : x ∈ E) (q) (hq : q ∈ r.a) : r.f x q ∈ r.b :=
    (r.pick _ (hE hx)).1 ▸ mem_image_of_mem _ hq
  have same (x) (hx : x ∈ E) (y) (hy : y ∈ E) (eq : v x = v y) :
      p x = p y ∧ r.f x (p x) = r.f y (p x) := by
    have e := r.grid.si (hp _ hx).1 (hp _ hy).1 eq
    refine ⟨e,r.ti (col _ hx _ (hp _ hx).1) (col _ hy _ (hp _ hx).1) ?_⟩
    rw [(hp _ hx).2.2,e,(hp _ hy).2.2]
  have repeat_slot (hi : T.card ≤ 5) :
      ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ r.f x (p x) = r.f y (p x) ∧
        ∃ z ∈ E, r.t (r.f x (p x)) = r.u z * r.s (p x) + r.v z ∧ v x ≠ v z := by
    have bad : ¬ Set.InjOn v ↑E := by
      intro inj
      have le := card_le_card inside
      rw [card_image_iff.mpr inj,n] at le
      omega
    unfold Set.InjOn at bad
    push Not at bad
    obtain ⟨x,hx,y,hy,eq,ne⟩ := bad
    have lab := (same x hx y hy eq).2
    obtain ⟨z,hz,hit⟩ := shared x hx y hy ne _ (hp _ hx).1 lab
    refine ⟨x,hx,y,hy,ne,lab,z,hz,hit,?_⟩
    intro e
    rw [(same x hx z hz e).2] at hit
    exact ((r.pick _ (hE hz)).2 z (r.sub (hE hz))).mp ⟨_,(hp _ hx).1,hit⟩ rfl
  constructor
  · by_contra! lt
    obtain ⟨x,hx,_,_,_,_,z,hz,_,ne⟩ := repeat_slot (by omega)
    have hi : 1 < T.card := one_lt_card.mpr ⟨v x,(hp _ hx).2.1,v z,(hp _ hz).2.1,ne⟩
    omega
  intro hi
  obtain ⟨x,hx,y,hy,ne,lab,z,hz,hit,_⟩ := repeat_slot hi
  refine ⟨x,hx,y,hy,ne,_,(hp _ hx).1,lab,(hp _ hx).2.1,(hp _ hx).2.2,z,hz,hit,?_⟩
  intro e
  rw [← e] at hit
  exact ((r.pick _ (hE hz)).2 z (r.sub (hE hz))).mp ⟨_,(hp _ hx).1,hit⟩ rfl

end
end OMA.S_g_gasca_maeztu_7.Anchor.Chart
namespace OMA.S_g_gasca_maeztu_7.Anchor.Chart
noncomputable section
open Finset
open scoped Classical
variable {α : Type} (r : Chart α)

theorem offset_interval
    (richness : r.rich)
    (centre : ∀ x ∈ r.c, ∃ p ∈ r.a, r.t (r.f x p) = r.k * r.s p)
    (away : ∀ y ∈ r.d, ∀ p ∈ r.a, r.t (r.f y p) ≠ r.k * r.s p)
    (off : r.grid.L ∉ r.grid.C)
    (shared : ∀ x ∈ r.d, ∀ y ∈ r.d, x ≠ y → ∀ p ∈ r.a,
      r.f x p = r.f y p → ∃ z ∈ r.d, r.t (r.f x p) = r.u z * r.s p + r.v z) :
    let T := r.grid.rows.filter fun t => t + r.grid.L ∈ r.grid.B
    2 ≤ T.card ∧ T.card ≤ 5 ∧
    ∃ x ∈ r.d, ∃ y ∈ r.d, x ≠ y ∧ ∃ p ∈ r.a, r.f x p = r.f y p ∧
      r.t (r.f x p) = r.grid.s p + r.grid.L ∧
      ∃ z ∈ r.d, r.t (r.f x p) = r.u z * r.s p + r.v z ∧ r.f z p ≠ r.f x p := by
  let T := r.grid.rows.filter fun t => t + r.grid.L ∈ r.grid.B
  have hi : T.card ≤ 5 := by
    apply offset_small r.grid (r.richC richness) _ _ off
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨p,hp,e⟩ := centre i hi
      exact ⟨_,r.omC hi,p,hp,sub_eq_zero.mpr e⟩
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ⟨_,r.omD hi,r.away (away _ hi)⟩
  have use (x) (hx : x ∈ r.d) : ∃ p ∈ r.a, r.grid.s p ∈ T ∧
      r.t (r.f x p) = r.grid.s p + r.grid.L := by
    have h := r.omD hx
    obtain ⟨p,hp,eq⟩ := mem_image.mp (r.grid.fullP h.1 h.2.2.2).1
    have f : r.t (r.f x p) = r.grid.s p + r.grid.L := sub_eq_iff_eq_add'.mp eq
    refine ⟨p,hp,mem_filter.mpr ⟨mem_image_of_mem _ hp,?_⟩,f⟩
    rw [← f]
    exact mem_image_of_mem _ ((r.pick _ (mem_union_right _ hx)).1 ▸ mem_image_of_mem _ hp)
  obtain ⟨lo,rep⟩ := r.choices r.d subset_union_right r.nd shared T (fun t => t+r.grid.L) use
  obtain ⟨x,hx,y,hy,ne,p,hp,eq,_,e,hz⟩ := rep hi
  exact ⟨lo,hi,x,hx,y,hy,ne,p,hp,eq,e,hz⟩

end
end OMA.S_g_gasca_maeztu_7.Anchor.Chart
end
-- === END W25BFinite.lean ===

-- === BEGIN W25BGain.lean ===
section
namespace OMA.S_g_gasca_maeztu_7.Anchor.Plus
def rich (D : List ℤ) := D.dedup.filter fun x =>
  x != 0 && x != -2 && decide (D.count x ≥ 3) && D.contains (x+2)
def trial (m n : ℕ) (j : ℤ) (w : Bool) : Bool :=
  let S := coords m n j
  let A := 0::S
  let B := endpt m n j w::S
  let R := rich (diffs A B)
  A.dedup.length == 7 && B.dedup.length == 7 && decide (R.length ≥ 6) &&
    ((j == 31 && (n != 0 || !w) && (decide (6 < R.length) || (B.toFinset.sum id - A.toFinset.sum id == 2+R.toFinset.sum id))) || coherent S R)
def sweep (m n : ℕ) :=
  (List.range 62).any fun r => trial m n (r-30:ℤ) false || trial m n (r-30:ℤ) true

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem sweep_0 : sweep 0 6 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem sweep_1 : sweep 1 5 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem sweep_2 : sweep 2 4 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem sweep_3 : sweep 3 3 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem sweep_4 : sweep 4 2 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem sweep_5 : sweep 5 1 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem sweep_6 : sweep 6 0 = false := by decide +kernel

theorem verified (m n : ℕ) (sz : m+n=6) : sweep m n = false := by
  have le : m ≤ 6 := by omega
  have eq : n=6-m := by omega
  subst n
  interval_cases m
  · exact sweep_0
  · exact sweep_1
  · exact sweep_2
  · exact sweep_3
  · exact sweep_4
  · exact sweep_5
  · exact sweep_6


open Finset OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open scoped Classical
noncomputable section
variable {L δ a x : ℝ} {r : ℤ} {A B : Finset ℝ} {T U : List ℤ}

set_option maxHeartbeats 1400000 in
theorem matching_sum {C : Finset ℝ} {R : List ℤ}
    (na : A.card=7) (nb : B.card=7) (nc : C.card=6)
    (row : represents a L δ r A T) (col : represents a L δ r B U)
    (nt : T.dedup.length=7) (nu : U.dedup.length=7)
    (lab : ∀ x ∈ C, ∃ i ∈ R, label L δ r x i) (nr : R.length ≤ 6)
    (ap : approx L δ r)
    (eq : L = B.sum id - A.sum id - C.sum id)
    (perm : ∃ f : ℝ → ℝ, A.image f = B ∧ C ⊆ A.image fun x => f x-x) :
    U.toFinset.sum id - T.toFinset.sum id = 2+R.toFinset.sum id := by
  unfold represents at row col
  choose! p hp using row
  choose! q hq using col
  choose! t ht using lab
  have pi : Set.InjOn p ↑A := fun _ hi _ hj e => ((hp _ hi).2.eq (hp _ hj).2 ap).mpr e
  have qi : Set.InjOn q ↑B := fun _ hi _ hj e => ((hq _ hi).2.eq (hq _ hj).2 ap).mpr e
  have ti : Set.InjOn t ↑C := fun _ hi _ hj e => ((ht _ hi).2.eq (ht _ hj).2 ap).mpr e
  have pt : A.image p = T.toFinset := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i hi => List.mem_toFinset.mpr (hp _ hi).1)
    exact le_of_eq (by rw [card_image_iff.mpr pi,card_dedup,nt,na])
  have qt : B.image q = U.toFinset := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i hi => List.mem_toFinset.mpr (hq _ hi).1)
    exact le_of_eq (by rw [card_image_iff.mpr qi,card_dedup,nu,nb])
  have tt : C.image t = R.toFinset := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i hi => List.mem_toFinset.mpr (ht _ hi).1)
    rw [card_image_iff.mpr ti,card_dedup,nc]
    exact (List.dedup_sublist _).length_le.trans nr
  rw [← pt,← qt,← tt,sum_image pi,sum_image qi,sum_image ti]
  change B.sum q - A.sum p = 2+C.sum t
  obtain ⟨f,hf,sub⟩ := perm
  have fi : Set.InjOn f ↑A := card_image_iff.mp (by rw [hf,na,nb])
  let g := fun i => f i-i
  obtain ⟨i,_,h⟩ := spare (f := g) (show A.card = C.card + 1 by rw [na,nc]) sub
  have gi : g i=L := by
    have e := (h id).1
    change (∑ j ∈ A, (f j-j)) = g i + C.sum id at e
    rw [sum_sub_distrib,← show (A.image f).sum id = A.sum f from sum_image fi,hf] at e
    change B.sum id - A.sum id = g i + C.sum id at e
    linear_combination -e - eq
  let H := fun x => if h : ∃ u, label L δ r x u then h.choose else 0
  have hval (x u) (h : label L δ r x u) : H x=u := by
    have e : ∃ v, label L δ r x v := ⟨u,h⟩
    simp only [H,dif_pos e]
    exact (e.choose_spec.eq h ap).mp rfl
  have ha : (∑ j ∈ A, (H (g j):ℝ)) = (B.sum q:ℤ) - (A.sum p:ℤ) := by
    have fz (j) (hj : j∈A) : H (g j) = q (f j)-p j :=
      hval _ _ ((hq _ (hf ▸ mem_image_of_mem f hj)).2.diff (hp _ hj).2)
    rw [← hf,sum_image fi]
    push_cast
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j hj => by rw [fz _ hj,Int.cast_sub]
  have hC : (∑ x∈C, (H x:ℝ)) = (C.sum t:ℤ) := by
    push_cast
    exact sum_congr rfl fun j hj => by rw [hval _ _ (ht _ hj).2]
  have hL : H (g i)=2 := by
    rw [gi]
    exact hval _ _ ⟨0,1,by decide,by decide,by decide,by decide,by simp,by simp⟩
  have ee := (h (fun x => (H x:ℝ))).1
  change (∑ j ∈ A, (H (g j):ℝ)) = (H (g i):ℝ) + ∑ x∈C, (H x:ℝ) at ee
  rw [ha,hC,hL] at ee
  exact_mod_cast ee

theorem rich_transfers (aT : represents a L δ r A T) (bU : represents a L δ r B U)
    (ap : approx L δ r) (n0 : x ≠ 0) (nm : x ≠ -L)
    (many : 3 ≤ (A.filter fun z => z+x ∈ B).card)
    (spare : ∃ z ∈ A, z+(x+L) ∈ B) :
    ∃ u ∈ rich (diffs T U), label L δ r x u := by
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) many)
  obtain ⟨i,ti,pi⟩ := diff_mem aT bU (x := x) ⟨z,mem_filter.mp hz⟩
  obtain ⟨j,uj,pj⟩ := diff_mem aT bU spare
  have z0 : label L δ r 0 0 := ⟨0,0,by decide,by decide,by decide,by decide,by simp,by simp⟩
  have i0 : i ≠ 0 := mt (pi.eq z0 ap).mpr n0
  have im : i ≠ -2 := by simpa using mt (pi.rel z0 ap (-1) (by decide) (by decide)).mpr (by simpa using nm)
  have ij : j = i+2 := by simpa using (pj.rel pi ap 1 (by decide) (by decide)).mp (by simp)
  have cnt := many.trans (support_transfers aT bU ap pi)
  refine ⟨i,?_,pi⟩
  simp [rich,ti,i0,im,cnt,← ij,uj]

set_option maxHeartbeats 1600000 in
theorem trial_of_chains {S C : Finset ℝ} {m n : ℕ} {b j K : ℝ} {w : Bool}
    (nz : L ≠ 0) (sz : m+n=6) (ns : S.card=6) (nc : C.card=6)
    (na : A.card=7) (nb : B.card=7)
    (A0 : A=insert a S) (B0 : B=insert b S)
    (path : S = chain (fun t => t+L) (a+L) m ∪ chain (fun t => t+L) j n)
    (last : b = if w then (fun t => t+L)^[m] (a+L) else (fun t => t+L)^[n] j)
    (tight : n=0 → w=true → j=a)
    (norm : r = 31 ∨ 2*(j-a)=r*L) (ap : approx L (j-a) r)
    (sumL : L = B.sum id - A.sum id - C.sum id)
    (perm : ∃ f : ℝ → ℝ, A.image f = B ∧ C ⊆ A.image fun x => f x-x)
    (target : ∀ x ∈ C, x ≠ 0 ∧ x ≠ -L ∧
      3 ≤ (A.filter fun z => z+x ∈ B).card ∧ ∃ z ∈ A, z+(x+L) ∈ B)
    (coh : ∀ s ∈ S, ∃ x ∈ C, s*(x+L)=K*x) :
    trial m n r w = true := by
  let T := coords m n r
  let U := 0::T
  let V := endpt m n r w::T
  have len : T.length = 6 := by simp [T,coords,seq,sz]
  have rep : represents a L (j-a) r S T := reppoint sz path r
  have row : represents a L (j-a) r A U := by
    intro z hz
    rw [A0] at hz
    rcases mem_insert.mp hz with rfl|h
    · exact ⟨0,List.mem_cons_self,0,0,by decide,by decide,by decide,by decide,by simp,by simp⟩
    obtain ⟨u,hu,yu⟩ := rep _ h
    exact ⟨u,List.mem_cons_of_mem _ hu,yu⟩
  have col : represents a L (j-a) r B V := by
    intro z hz
    rw [B0] at hz
    rcases mem_insert.mp hz with e|h
    · subst z
      refine ⟨endpt m n r w,List.mem_cons_self,?_⟩
      rw [last]
      cases w
      · refine ⟨1,n,by decide,by decide,by omega,by omega,?_,by simp [endpt]⟩
        simp [translates]
      refine ⟨0,(m:ℤ)+1,by decide,by decide,by omega,by omega,?_,?_⟩
      · simp [translates]
        ring
      simp [endpt]
      ring
    obtain ⟨u,hu,yu⟩ := rep _ h
    exact ⟨u,List.mem_cons_of_mem _ hu,yu⟩
  let R := rich (diffs U V)
  have lab (x) (hx : x ∈ C) : ∃ i ∈ R, label L (j-a) r x i := by
    obtain ⟨h,l,o,p⟩ := target x hx
    exact rich_transfers row col ap h l o p
  have rc : 6 ≤ R.length := by
    rw [← nc]
    exact (card_map_list lab (fun _ _ _ h g => (h.eq g ap).mpr rfl)).trans
      (List.dedup_sublist _).length_le
  have nu : U.dedup.length = 7 := (row.full ap (by simp [U,len,na])).1.trans na
  have nv : V.dedup.length = 7 := (col.full ap (by simp [V,len,nb])).1.trans nb
  unfold trial
  change ((U.dedup.length == 7 && V.dedup.length == 7 && decide (R.length ≥ 6) &&
      ((r == 31 && (n != 0 || !w) && (decide (6 < R.length) || (V.toFinset.sum id - U.toFinset.sum id == 2+R.toFinset.sum id))) || coherent T R)) = true)
  simp only [nu,nv,ge_iff_le,rc,decide_true,beq_self_eq_true,Bool.true_and]
  by_cases ex : 2*(j-a)=r*L
  · apply Bool.or_eq_true_iff.mpr
    right
    apply coherent_test (a := a) (K := K) nz
    intro u hu
    obtain ⟨s,hs,h⟩ := (rep.full ap (len.trans ns.symm)).2 _ hu
    obtain ⟨x,hx,e⟩ := coh s hs
    obtain ⟨d,hd,g⟩ := lab x hx
    have x0 := (target x hx).2.1
    have xL := g.scale ex
    have sL := h.scale ex
    refine ⟨d,hd,?_,?_⟩
    · intro de
      subst d
      norm_num at xL
      exact x0 (by linarith)
    apply mul_right_cancel₀ nz
    linear_combination 4*e - ((d:ℝ)+2)*L*sL + (2*K-2*s)*xL
  have rr := norm.resolve_right ex
  have both : n ≠ 0 ∨ w=false := by
    by_contra! h
    have eq := tight h.1 (by simpa using h.2)
    have eq' := ap 1 0 (by decide) (by decide) (by decide) (by decide)
    simp [rr,eq] at eq'
  apply Bool.or_eq_true_iff.mpr
  left
  refine Bool.and_eq_true_iff.mpr ⟨by simpa [rr] using both,?_⟩
  by_cases lt : 6 < R.length
  · simp [lt]
  exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr (matching_sum na nb nc row col nu nv lab (le_of_not_gt lt) ap sumL perm)))

theorem closed_of_trials
    {K : ℝ} {S C : Finset ℝ}
    (nz : L ≠ 0) (ns : S.card=6) (nc : C.card=6)
    (na : A.card=7) (nb : B.card=7)
    (sub : S ⊆ A ∩ B)
    (count : 6 ≤ (A.filter fun t => t+L ∈ B).card)
    (sumL : L = B.sum id - A.sum id - C.sum id)
    (perm : ∃ f : ℝ → ℝ, A.image f = B ∧ C ⊆ A.image fun x => f x-x)
    (target : ∀ x ∈ C, x ≠ 0 ∧ x ≠ -L ∧
      3 ≤ (A.filter fun z => z+x ∈ B).card ∧ ∃ z ∈ A, z+(x+L) ∈ B)
    (coh : ∀ s ∈ S, ∃ x ∈ C, s*(x+L)=K*x) : False := by
  have inc (t) (_ht : t ∈ S) : t/L < (t+L)/L := by
    rw [add_div,div_self nz]
    linarith
  obtain ⟨a,b,j,m,n,_,_,A0,B0,size,path,last⟩ := split_excess (f := fun t => t+L)
    (fun t => t/L) (by rw [na,ns]) (by rw [nb,ns]) sub inc
    (ns.trans_le count) (fun _ _ _ _ e => add_right_cancel e)
  have normal : ∃ (v : ℝ) (w : Bool),
      S = chain (fun t => t+L) (a+L) m ∪ chain (fun t => t+L) v n ∧
      (b = if w then (fun t => t+L)^[m] (a+L) else (fun t => t+L)^[n] v) ∧
      (n=0 → w=true → v=a) := by
    rcases last with h | h
    · by_cases n0 : n=0
      · exact ⟨a,true,by simpa [chain,n0] using path,h,fun _ _ => rfl⟩
      exact ⟨j,true,path,h,fun e => (n0 e).elim⟩
    exact ⟨j,false,path,h,by simp⟩
  obtain ⟨v,w,ps,hs,tight⟩ := normal
  obtain ⟨r,lo,hi,ap,ex⟩ := approx_exists nz (v-a)
  have siz := size.trans ns
  have tr := trial_of_chains nz siz ns nc na nb A0 B0 ps hs tight ex ap sumL perm target coh
  have yes : sweep m n = true := by
    refine List.any_eq_true.mpr ⟨(r+30).toNat,List.mem_range.mpr (by omega),?_⟩
    rw [show (((r+30).toNat:ℤ)-30) = r by omega]
    exact Bool.or_eq_true_iff.mpr (by cases w <;> simp [tr])
  exact Bool.false_ne_true ((verified m n siz).symm.trans yes)


end
end OMA.S_g_gasca_maeztu_7.Anchor.Plus
end
-- === END W25BGain.lean ===

-- === BEGIN W28SecondResult.lean ===
section
namespace Second
open Finset
open scoped Classical
noncomputable section
variable {A B S C : Finset ℝ} {L x : ℝ}

/-- Two exterior endpoints can account for at most two occurrences.
If they account for both, the two other endpoints belong to S. -/
theorem external {a b : ℝ}
    (no : ¬ ∃ s ∈ S, s+x ∈ S)
    (n : 2 ≤ ((insert a S).filter fun t => t+x ∈ insert b S).card) :
    ((insert a S).filter fun t => t+x ∈ insert b S).card = 2 ∧
    a+x ∈ S ∧ b-x ∈ S := by
  let R := (insert a S).filter fun t => t+x ∈ insert b S
  have sub : R ⊆ {a,b-x} := by
    intro t ht
    obtain ⟨h,k⟩ := mem_filter.mp ht
    rcases mem_insert.mp h with h|h
    · exact mem_insert.mpr (.inl h)
    rcases mem_insert.mp k with k|k
    · exact mem_insert.mpr (.inr (mem_singleton.mpr (eq_sub_of_add_eq k)))
    exact (no ⟨t,h,k⟩).elim
  have eq : R = {a,b-x} := eq_of_subset_of_card_le sub ((card_insert_le ..).trans
    (by rw [card_singleton]; exact n))
  have ne : a ≠ b-x := by
    intro e
    change 2 ≤ R.card at n
    rw [eq,e] at n
    simp at n
  have ha := (mem_filter.mp (show a ∈ R by simp [eq])).2
  have hb := (mem_filter.mp (show b-x ∈ R by simp [eq])).1
  exact ⟨(congrArg card eq).trans (card_pair ne),
    (mem_insert.mp ha).resolve_left (fun e => ne (eq_sub_of_add_eq e)),
    (mem_insert.mp hb).resolve_left ne.symm⟩

theorem one_extra (n : A.card = S.card+1) (sub : S ⊆ A) :
    ∃ a ∉ S, A = insert a S := by
  have d := card_sdiff_of_subset sub
  obtain ⟨a,ea⟩ := card_eq_one.mp (show (A \ S).card = 1 by omega)
  have k : a ∈ A \ S := ea.symm ▸ mem_singleton_self _
  exact ⟨a,(mem_sdiff.mp k).2,by rw [← singleton_union,← ea,sdiff_union_of_subset sub]⟩

/-- All labels are internal differences. The shift itself is either an
internal difference or the sum of the labels plus an internal difference. -/
theorem internal
    (na : A.card = S.card+1) (nb : B.card = S.card+1) (sub : S ⊆ A ∩ B)
    (rich : ∀ x ∈ C, 3 ≤ (A.filter fun a => a+x ∈ B).card)
    (balance : L = B.sum id - A.sum id - C.sum id)
    (wide : 2 ≤ (A.filter fun a => a+L ∈ B).card) :
    (∀ x ∈ C, ∃ s ∈ S, s+x ∈ S) ∧
    (∃ s ∈ S, s+L ∈ S) ∨
    (∀ x ∈ C, ∃ s ∈ S, s+x ∈ S) ∧
    (∃ s ∈ S, s+(L-C.sum id) ∈ S) := by
  obtain ⟨a,ha,rfl⟩ := one_extra na (sub.trans inter_subset_left)
  obtain ⟨b,hb,rfl⟩ := one_extra nb (sub.trans inter_subset_right)
  have all (x) (hx : x ∈ C) : ∃ s ∈ S, s+x ∈ S := by
    by_contra no
    have r := rich x hx
    have e := (external no (le_trans (by decide : 2 ≤ 3) r)).1
    omega
  by_cases ok : ∃ s ∈ S, s+L ∈ S
  · exact .inl ⟨all,ok⟩
  obtain ⟨_,h,k⟩ := external ok wide
  rw [sum_insert ha,sum_insert hb,id_eq,id_eq] at balance
  refine .inr ⟨all,b-L,k,?_⟩
  rwa [show b-L+(L-C.sum id)=a+L by linarith]

end
end Second
namespace Second
open Finset
open scoped Classical
noncomputable section

theorem accepts_of {d : ℕ} {l x y t z : ℤ} (xt : t ≠ 0) (tl : t+l ≠ 0)
    (xy : x ≠ y) (lo : 0 ≤ z) (hi : z ≤ d)
    (e : (d:ℤ)*(x-t)*(y+l) = z*((x-y)*(t+l))) :
    accepts d l x y t = true := by
  have q := mul_ne_zero (sub_ne_zero.mpr xy) tl
  simp [accepts,xt,tl,e,Int.mul_ediv_cancel _ q,lo,hi]

theorem trial_of {a h K : ℝ} {d : ℕ} {l : ℤ} {S : Finset ℝ}
    (nz : h ≠ 0) (ns : S.card = 6) (p : ℝ → ℤ)
    (pos : ∀ s ∈ S, 0 ≤ p s ∧ p s ≤ d ∧ s = a+h*p s)
    (min : a ∈ S) (max : a+h*d ∈ S) (size : 5 ≤ d)
    (full : ∀ s ∈ S, ∃ t ∈ labels d, t ≠ 0 ∧ t+l ≠ 0 ∧ s*((t:ℝ)+l)=K*t) :
    trial d l = true := by
  choose! T ht using full
  have inj : Set.InjOn T ↑S := by
    intro s hs r hr eq
    have n : (T s:ℝ) + l ≠ 0 := by exact_mod_cast (ht s hs).2.2.1
    apply mul_right_cancel₀ n
    rw [(ht s hs).2.2.2,eq,(ht r hr).2.2.2]
  let x := T a
  let y := T (a+h*d)
  have xy : x ≠ y := by
    intro e
    have eq := inj min max e
    have dz : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    exact mul_ne_zero nz dz (by linarith)
  obtain ⟨mx,x0,xl,ex⟩ := ht a min
  obtain ⟨my,y0,yl,ey⟩ := ht (a+h*d) max
  change a*((x:ℝ)+l) = K*x at ex
  change (a+h*d)*((y:ℝ)+l) = K*y at ey
  have good : S.image T ⊆ ((labels d).filter (accepts d l x y)).toFinset := by
    refine image_subset_iff.mpr fun s hs => List.mem_toFinset.mpr (List.mem_filter.mpr ?_)
    obtain ⟨mt,t0,tl,et⟩ := ht s hs
    obtain ⟨lo,hi,eq⟩ := pos s hs
    refine ⟨mt,accepts_of t0 tl xy lo hi ?_⟩
    conv_lhs at et => lhs; rw [eq]
    have same : (d:ℝ)*(x-T s:ℝ)*(y+l:ℝ) = (p s:ℝ)*((x-y:ℝ)*(T s+l:ℝ)) := by
      apply mul_left_cancel₀ nz
      linear_combination ((T s:ℝ)-y)*ex + ((x:ℝ)-T s)*ey + ((y:ℝ)-x)*et
    exact_mod_cast same
  have cnt := (card_le_card good).trans (List.toFinset_card_le _)
  rw [card_image_iff.mpr inj,ns] at cnt
  unfold trial
  refine List.any_eq_true.mpr ⟨x,mx,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by simp [x,x0,xl],List.any_eq_true.mpr ⟨y,my,?_⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨by simp [xy,show y ≠ 0 from y0,show y+l ≠ 0 from yl],
    decide_eq_true cnt⟩

end
end Second
namespace Second
open Finset
open scoped Classical
noncomputable section
variable {S C : Finset ℝ} {L K h a : ℝ} {d : ℕ}

theorem label_mem {i : ℤ} (lo : -(d:ℤ) ≤ i) (hi : i ≤ d) : i ∈ labels d := by
  unfold labels
  refine List.mem_map.mpr ⟨i+(d:ℤ),?_,by omega⟩
  change i+(d:ℤ) ∈ (List.range (2*d+1)).flatMap (fun k : ℕ => [(k:ℤ)])
  simp only [List.mem_flatMap,List.mem_range,List.mem_singleton]
  exact ⟨(i+d).toNat,by omega,by omega⟩

/- The finite test follows from the internal difference description alone. -/
set_option maxHeartbeats 800000 in
theorem bounded (nz : h ≠ 0) (lh : 0 < L/h)
    (ns : S.card = 6) (nc : C.card = 6) (no : 0 ∉ C)
    (p : ℝ → ℤ) (pos : ∀ s ∈ S, 0 ≤ p s ∧ p s ≤ d ∧ s = a+h*p s)
    (min : a ∈ S) (max : a+h*d ∈ S) (size : 5 ≤ d) (small : d ≤ 7)
    (inside : ∀ x ∈ C, ∃ s ∈ S, s+x ∈ S)
    (il : (∃ s ∈ S, s+L ∈ S) ∨ (∃ s ∈ S, s+(L-C.sum id) ∈ S))
    (pole : ∀ x ∈ C, x ≠ -L)
    (coh : ∀ s ∈ S, ∃ x ∈ C, s*(x+L)=K*x) :
    ∃ l : ℤ, 1 ≤ l ∧ l ≤ 49 ∧ trial d l = true := by
  have step (x : ℝ) (hx : ∃ s ∈ S, s+x ∈ S) :
      ∃ m : ℤ, -(d:ℤ) ≤ m ∧ m ≤ d ∧ x=h*m := by
    obtain ⟨s,hs,ht⟩ := hx
    obtain ⟨u,v,e⟩ := pos s hs
    obtain ⟨w,z,f⟩ := pos _ ht
    refine ⟨p (s+x)-p s,by omega,by omega,?_⟩
    push_cast
    linear_combination f-e
  choose! m hm using fun x hx => step x (inside x hx)
  have coeff : ∃ l : ℤ, l ≤ 49 ∧ L=h*l := by
    rcases il with i|i
    · obtain ⟨l,_,le,e⟩ := step L i
      exact ⟨l,by omega,e⟩
    obtain ⟨l,_,le,e⟩ := step _ i
    have total : C.sum m ≤ ∑ _x ∈ C, (d:ℤ) := sum_le_sum fun x hx => (hm x hx).2.1
    rw [sum_const,nc,nsmul_eq_mul] at total
    have eq : C.sum id = h*(C.sum m:ℤ) := by
      push_cast
      rw [mul_sum]
      exact sum_congr rfl fun x hx => (hm x hx).2.2
    refine ⟨l+C.sum m,by omega,?_⟩
    rw [Int.cast_add,mul_add,← eq]
    linarith
  obtain ⟨l,hi,el⟩ := coeff
  have lo : 0 < (l:ℝ) := by simpa [el,mul_div_cancel_left₀ _ nz] using lh
  have lp : 0 < l := by exact_mod_cast lo
  refine ⟨l,by omega,hi,trial_of (K := K) nz ns p pos min max size ?_⟩
  intro s hs
  obtain ⟨x,hx,f⟩ := coh s hs
  obtain ⟨low,high,e⟩ := hm x hx
  refine ⟨m x,label_mem low high,?_,?_,?_⟩
  · intro z
    rw [z,Int.cast_zero,mul_zero] at e
    exact no (e ▸ hx)
  · intro z
    have ez : (m x:ℝ) = -(l:ℝ) := by exact_mod_cast (show m x = -l by omega)
    exact pole x hx (by rw [e,el,ez,mul_neg])
  apply mul_left_cancel₀ nz
  rw [e,el] at f
  linear_combination f

end
end Second
namespace Second
open Finset
open scoped Classical
noncomputable section

theorem place {S : Finset ℝ} {a h L : ℝ}
    (ns : S.card = 6) (hn : h ≠ 0) (ln : L ≠ 0)
    (fit : ∀ s ∈ S, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 7 ∧ s=a+h*i) :
    ∃ (u g : ℝ) (d : ℕ) (p : ℝ → ℤ), g ≠ 0 ∧ 0 < L/g ∧
      (∀ s ∈ S, 0 ≤ p s ∧ p s ≤ d ∧ s = u+g*p s) ∧
      u ∈ S ∧ u+g*d ∈ S ∧ 5 ≤ d ∧ d ≤ 7 := by
  choose! v hv using fit
  have orien : ∃ (g : ℝ) (w : ℝ → ℤ), g ≠ 0 ∧ 0 < L/g ∧
      (∀ s ∈ S, s = a+g*w s) ∧ (∀ s ∈ S, ∀ t ∈ S, w s - w t ≤ 7) := by
    rcases lt_or_gt_of_ne (div_ne_zero ln hn) with lt|gt
    · refine ⟨-h, fun s => -v s, neg_ne_zero.mpr hn,by rw [div_neg]; exact neg_pos.mpr lt,?_,?_⟩
      · intro s hs
        simpa using (hv s hs).2.2
      intro s hs t ht
      have hs0 := hv s hs
      have ht0 := hv t ht
      change -v s - -v t ≤ 7
      omega
    refine ⟨h,v,hn,gt,fun s hs => (hv s hs).2.2,?_⟩
    intro s hs t ht
    have hs0 := hv s hs
    have ht0 := hv t ht
    omega
  obtain ⟨g,w,nz,lg,rep,bnd⟩ := orien
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu,lo⟩ := S.exists_min_image w ne
  obtain ⟨r,hr,hi⟩ := S.exists_max_image w ne
  let p := fun s => w s-w u
  let d := (w r-w u).toNat
  have ed : (d:ℤ) = w r-w u := Int.toNat_of_nonneg (sub_nonneg.mpr (lo r hr))
  have pos (s) (hs : s ∈ S) : 0 ≤ p s ∧ p s ≤ d ∧ s = u+g*p s := by
    refine ⟨sub_nonneg.mpr (lo s hs),by rw [ed]; unfold p; have := hi s hs; omega,?_⟩
    unfold p
    push_cast
    linear_combination rep s hs - rep u hu
  have ii : Set.InjOn p ↑S := fun s hs t ht eq => by
    rw [(pos s hs).2.2,eq,← (pos t ht).2.2]
  have sub : S.image p ⊆ Icc 0 (d:ℤ) := image_subset_iff.mpr fun s hs =>
    mem_Icc.mpr ⟨(pos s hs).1,(pos s hs).2.1⟩
  have count := card_le_card sub
  rw [card_image_iff.mpr ii,ns,Int.card_Icc] at count
  have := bnd r hr u hu
  refine ⟨u,g,d,p,nz,lg,pos,hu,?_,by omega,by omega⟩
  have e : p r = (d:ℤ) := ed.symm
  have eq := (pos r hr).2.2
  rw [e,Int.cast_natCast] at eq
  exact eq ▸ hr

end
end Second
namespace Second
open Finset
open scoped Classical
noncomputable section

theorem tests_range {d k r : ℕ} {l : ℤ} (ok : tests k r = false)
    (lo : (k:ℤ) < l) (hi : l ≤ (k:ℤ)+r) (ds : 5 ≤ d) (de : d ≤ 7) :
    trial d l = false := by
  cases fail : trial d l with
  | false => rfl
  | true =>
    have yes : tests k r = true := by
      refine List.any_eq_true.mpr ⟨(l-k-1).toNat,List.mem_range.mpr (by omega),?_⟩
      refine List.any_eq_true.mpr ⟨d,by simp; omega,?_⟩
      rw [show (k:ℤ)+((l-k-1).toNat:ℤ)+1=l by omega]
      exact fail
    exact (Bool.false_ne_true (ok.symm.trans yes)).elim

theorem sweep {d : ℕ} {l : ℤ} (lo : 1 ≤ l) (hi : l ≤ 49) (ds : 5 ≤ d) (de : d ≤ 7) :
    trial d l = false := by
  by_cases h0 : l ≤ 1
  · exact tests_range check (by omega) (by omega) ds de
  by_cases h1 : l ≤ 5
  · exact tests_range checks1 (by omega) (by omega) ds de
  by_cases h5 : l ≤ 9
  · exact tests_range checks5 (by omega) (by omega) ds de
  by_cases h9 : l ≤ 13
  · exact tests_range checks9 (by omega) (by omega) ds de
  by_cases h13 : l ≤ 17
  · exact tests_range checks13 (by omega) (by omega) ds de
  by_cases h17 : l ≤ 21
  · exact tests_range checks17 (by omega) (by omega) ds de
  by_cases h21 : l ≤ 25
  · exact tests_range checks21 (by omega) (by omega) ds de
  by_cases h25 : l ≤ 29
  · exact tests_range checks25 (by omega) (by omega) ds de
  by_cases h29 : l ≤ 33
  · exact tests_range checks29 (by omega) (by omega) ds de
  by_cases h33 : l ≤ 37
  · exact tests_range checks33 (by omega) (by omega) ds de
  by_cases h37 : l ≤ 41
  · exact tests_range checks37 (by omega) (by omega) ds de
  by_cases h41 : l ≤ 45
  · exact tests_range checks41 (by omega) (by omega) ds de
  by_cases h45 : l ≤ 49
  · exact tests_range checks45 (by omega) (by omega) ds de
  omega

def Short (S : Finset ℝ) : Prop :=
  ∃ a h : ℝ, h ≠ 0 ∧ ∀ s ∈ S, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 7 ∧ s = a+h*i

theorem no_short {A B S C : Finset ℝ} {L K : ℝ}
    (na : A.card = 7) (nb : B.card = 7) (ns : S.card = 6)
    (sub : S ⊆ A ∩ B) (nc : C.card = 6) (no : 0 ∉ C)
    (ln : L ≠ 0) (balance : L = B.sum id - A.sum id - C.sum id)
    (wide : 2 ≤ (A.filter fun a => a+L ∈ B).card)
    (target : ∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun a => a+x ∈ B).card ∧
      ∃ a ∈ A, a+(x+L) ∈ B)
    (coh : ∀ s ∈ S, ∃ x ∈ C, s*(x+L)=K*x) : ¬ Short S := by
  rintro ⟨a,h,hn,fit⟩
  obtain ⟨u,g,d,p,nz,lg,pos,hu,hr,ds,de⟩ := place ns hn ln fit
  have pair := internal (A := A) (B := B) (S := S) (C := C) (L := L) (by rw [na,ns]) (by rw [nb,ns]) sub
    (fun x hx => (target x hx).2.1) balance wide
  rw [← and_or_left] at pair
  obtain ⟨l,lo,hi,ok⟩ := bounded nz lg ns nc no p pos hu hr ds de pair.1 pair.2
    (fun x hx => (target x hx).1) coh
  exact Bool.false_ne_true ((sweep lo hi ds de).symm.trans ok)


def Residual : Prop :=
  ∀ S C : Finset ℝ, S.card = 6 → ¬ Short S →
    C.card = 6 → 0 ∉ C → (∀ x ∈ C, ∃ s ∈ S, s+x ∈ S) →
    ∀ L K : ℝ, L ≠ 0 → K ≠ 0 →
    ((∃ s ∈ S, s+L ∈ S) ∨ (∃ s ∈ S, s+(L-C.sum id) ∈ S)) →
    (∀ s ∈ S, ∃ x ∈ C, s*(x+L)=K*x) →
    ∀ a b : ℝ, a ∉ S → b ∉ S → b-a = L + C.sum id →
    let A := insert a S
    let B := insert b S
    2 ≤ (A.filter fun t => t+L ∈ B).card →
    (A.filter fun t => t+L ∈ B).card ≤ 5 →
    (∃ w : ℝ → ℝ, A.image w = B ∧ C ⊆ A.image fun t => w t-t) →
    (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun t => t+x ∈ B).card ∧
      ∃ t ∈ A, t+(x+L) ∈ B) → False

theorem reduce (rem : Residual) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro A B S C na nb ns sub nc no L K ln kn balance wide perm target coh
  have cap : (A.filter fun t => t+L ∈ B).card ≤ 5 := by
    by_contra! many
    exact OMA.S_g_gasca_maeztu_7.Anchor.Plus.closed_of_trials ln ns nc na nb sub
      many balance perm (fun x hx => ⟨fun e => no (e ▸ hx),target x hx⟩) coh
  have short := no_short na nb ns sub nc no ln balance wide target coh
  have pair := internal (A := A) (B := B) (S := S) (C := C) (L := L) (by rw [na,ns]) (by rw [nb,ns]) sub
    (fun x hx => (target x hx).2.1) balance wide
  rw [← and_or_left] at pair
  obtain ⟨a,ha,rfl⟩ := one_extra (show A.card = S.card+1 by rw [na,ns]) (sub.trans inter_subset_left)
  obtain ⟨b,hb,rfl⟩ := one_extra (show B.card = S.card+1 by rw [nb,ns]) (sub.trans inter_subset_right)
  rw [sum_insert ha,sum_insert hb,id_eq,id_eq] at balance
  exact rem S C ns short nc no pair.1 L K ln kn pair.2 coh a b ha hb (by linarith) wide cap perm target

end
end Second



namespace Second
open Finset
open scoped Classical
noncomputable section

def Twice (S : Finset ℝ) (x : ℝ) : Prop :=
  2 ≤ (S.filter fun s => s+x ∈ S).card

theorem outside_pair {C : Finset ℝ} (n : 4 ≤ C.card) (p q δ : ℝ) :
    ∃ x ∈ C, x ≠ p ∧ x ≠ q ∧ x+x ≠ δ := by
  by_contra! bad
  have sub : C ⊆ {p,q,δ/2} := by
    intro x hx
    simp only [mem_insert,mem_singleton]
    by_cases h : x=p
    · exact .inl h
    by_cases k : x=q
    · exact .inr (.inl k)
    exact .inr (.inr (by linarith [bad x hx h k]))
  have ub := (card_le_card sub).trans (card_insert_le ..)
  have ub' := card_insert_le q ({δ/2} : Finset ℝ)
  rw [card_singleton] at ub'
  omega

theorem other_step {S C : Finset ℝ} {a b : ℝ} (nc : C.card = 6) (no : 0 ∉ C)
    (rich : ∀ x ∈ C, 3 ≤ ((insert a S).filter fun t => t+x ∈ insert b S).card)
    (u : ℝ) : ∃ v : ℝ, v ≠ 0 ∧ v ≠ u ∧ v ≠ -u ∧ Twice S v := by
  by_contra! bad
  let D := C \ {u,-u}
  have nd : 4 ≤ D.card := by
    have ub := card_insert_le u ({-u} : Finset ℝ)
    rw [card_singleton] at ub
    have le := card_le_card (show C ⊆ D ∪ {u,-u} from by
      intro x hx
      by_cases eq : x ∈ ({u,-u} : Finset ℝ)
      · exact mem_union_right _ eq
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,eq⟩))
    have := card_union_le D ({u,-u} : Finset ℝ)
    omega
  have ext (x) (hx : x ∈ D) : a+x ∈ S ∧ b-x ∈ S := by
    obtain ⟨xc,e⟩ := mem_sdiff.mp hx
    simp only [mem_insert,mem_singleton,not_or] at e
    have r := rich x xc
    have tw := bad x (fun h => no (h ▸ xc)) e.1 e.2
    unfold Twice at tw
    have sub : ((insert a S).filter fun t => t+x ∈ insert b S) ⊆
        (S.filter fun t => t+x ∈ S) ∪ ({a,b-x} : Finset ℝ) := by
      intro t ht
      obtain ⟨h,k⟩ := mem_filter.mp ht
      rcases mem_insert.mp h with h|h
      · exact mem_union_right _ (mem_insert.mpr (.inl h))
      rcases mem_insert.mp k with k|k
      · exact mem_union_right _ (mem_insert.mpr (.inr (mem_singleton.mpr (eq_sub_of_add_eq k))))
      exact mem_union_left _ (mem_filter.mpr ⟨h,k⟩)
    have neq : a ≠ b-x := by
      intro z
      rw [z] at sub r
      have le := (card_le_card sub).trans (card_union_le ..)
      have hdup : ({b-x,b-x} : Finset ℝ) = {b-x} := by ext; simp
      rw [hdup,card_singleton] at le
      omega
    have hpair : {a,b-x} ⊆ ((insert a S).filter fun t => t+x ∈ insert b S) := by
      have ub := card_union_le (S.filter fun t => t+x ∈ S) ({a,b-x} : Finset ℝ)
      rw [card_pair neq] at ub
      rw [eq_of_subset_of_card_le sub (by omega)]
      exact subset_union_right
    have ha := (mem_filter.mp (hpair (mem_insert_self ..))).2
    have hb := (mem_filter.mp (hpair (mem_insert_of_mem (mem_singleton_self _)))).1
    exact ⟨(mem_insert.mp ha).resolve_left (fun z => neq (eq_sub_of_add_eq z)),
      (mem_insert.mp hb).resolve_left neq.symm⟩
  obtain ⟨x,hx,_,_,xx⟩ := outside_pair nd 0 0 (b-a)
  obtain ⟨y,hy,yx,yr,yy⟩ := outside_pair nd x (b-a-x) (b-a)
  obtain ⟨ax,bx⟩ := ext x hx
  obtain ⟨ay,by'⟩ := ext y hy
  have fst : Twice S (y-x) := by
    refine one_lt_card.mpr ⟨a+x,mem_filter.mpr ⟨ax,?_⟩,b-y,mem_filter.mpr ⟨by',?_⟩,?_⟩
    · rwa [show a+x+(y-x)=a+y by ring]
    · rwa [show b-y+(y-x)=b-x by ring]
    · intro h; apply yr; linarith
  have second : Twice S (b-a-y-x) := by
    refine one_lt_card.mpr ⟨a+x,mem_filter.mpr ⟨ax,?_⟩,a+y,mem_filter.mpr ⟨ay,?_⟩,?_⟩
    · rwa [show a+x+(b-a-y-x)=b-y by ring]
    · rwa [show a+y+(b-a-y-x)=b-x by ring]
    · exact fun h => yx (add_left_cancel h.symm)
  have one (v : ℝ) (nz : v ≠ 0) (t : Twice S v) : v=u ∨ v= -u := by
    by_contra! h
    exact bad v nz h.1 h.2 t
  have nz : b-a-y-x ≠ 0 := fun h => yr (by linarith)
  rcases one _ (sub_ne_zero.mpr yx) fst with e|e <;>
    rcases one _ nz second with f|f <;> first | (apply xx; linarith) | (apply yy; linarith)

end
end Second


namespace Second
open Finset
open scoped Classical
noncomputable section

/-- Four linked additive trades can replace a column only by itself.
Each cell below records row, negative column and difference. -/
theorem cycle_columns {a b c d p q r s t x y z w : ℝ}
    (a₁ : a+x=p) (a₂ : b+y=q) (a₃ : c+z=r) (a₄ : d+w=s)
    (b₁ : d+y=t) (b₂ : a+z=q) (b₃ : b+w=r) (b₄ : c+x=s) : t=p := by
  let Edge := {u : ℝ × ℝ × ℝ // u.1 + u.2.2 = u.2.1}
  let lab := fun i : ℕ => match i with
    | 0 => a | 1 => b | 2 => c | 3 => d
    | 4 => -p | 5 => -q | 6 => -r | 7 => -s | 8 => -t
    | 9 => x | 10 => y | 11 => z | _ => w
  let cell := fun u : Edge => [u.val.1,-u.val.2.1,u.val.2.2]
  have valid (u : Edge) (v : ℝ) : (cell u).foldr (· + ·) v = v := by
    change u.val.1 + (-u.val.2.1 + (u.val.2.2 + v)) = v
    linarith [u.property]
  have same := SparseTrade.cycle4 (fun x y : ℝ => x+y) add_left_comm cell valid lab
    ⟨(a,p,x),a₁⟩ ⟨(b,q,y),a₂⟩ ⟨(c,r,z),a₃⟩ ⟨(d,s,w),a₄⟩
    ⟨(d,t,y),b₁⟩ ⟨(a,q,z),b₂⟩ ⟨(b,r,w),b₃⟩ ⟨(c,s,x),b₄⟩
    0 rfl rfl rfl rfl rfl rfl rfl rfl
  change -t+0= -p+0 at same
  linarith

/-- A missing eighth difference in the template is forced as soon
as the other seven are known. -/
theorem close_cycle {a b c d p q r s x y z w : ℝ}
    (a₁ : a+x=p) (a₂ : b+y=q) (a₃ : c+z=r) (a₄ : d+w=s)
    (b₂ : a+z=q) (b₃ : b+w=r) (b₄ : c+x=s) : d+y=p :=
  cycle_columns a₁ a₂ a₃ a₄ rfl b₂ b₃ b₄


variable {a b c d x y z w K L : ℝ}

/-- Four labels and their corresponding anchors cannot simultaneously
balance, except across the two centres of the fractional linear map.
This allows the endpoint labels within either pair to coincide. -/
theorem simultaneous (kn : K ≠ 0) (ln : L ≠ 0)
    (ax : a*(x+L) = K*x) (by' : b*(y+L) = K*y)
    (cz : c*(z+L) = K*z) (dw : d*(w+L) = K*w)
    (rows : a+b=c+d) (labs : x+y=z+w) (xz : x ≠ z) (xw : x ≠ w) :
    a+b=2*K ∧ x+y= -2*L := by
  have one : (a+b-2*K)*((x+L)*(y+L)) = -(K*L)*(x+y+2*L) := by
    linear_combination (y+L)*ax+(x+L)*by'
  have two : (a+b-2*K)*((z+L)*(w+L)) = -(K*L)*(x+y+2*L) := by
    rw [rows,labs]
    linear_combination (w+L)*cz+(z+L)*dw
  have eq : (x+L)*(y+L)-(z+L)*(w+L)=(x-z)*(w-x) := by
    linear_combination (x+L)*labs
  have nz : (x+L)*(y+L)-(z+L)*(w+L) ≠ 0 := by
    rw [eq]
    exact mul_ne_zero (sub_ne_zero.mpr xz) (sub_ne_zero.mpr xw.symm)
  have zero : a+b-2*K = 0 := by
    apply mul_right_cancel₀ nz
    rw [zero_mul,mul_sub,one,two,sub_self]
  rw [zero,zero_mul] at one
  have u := (mul_eq_zero.mp one.symm).resolve_left (neg_ne_zero.mpr (mul_ne_zero kn ln))
  exact ⟨sub_eq_zero.mp zero,by linarith⟩


/-- No equally spaced triple of labels also gives an equally spaced
triple of anchors. The middle label would be the pole. -/
theorem no_double_progression (kn : K ≠ 0) (ln : L ≠ 0)
    (ax : a*(x+L) = K*x) (by' : b*(y+L) = K*y) (cz : c*(z+L) = K*z)
    (rows : a+b=c+c) (labs : x+y=z+z) (xz : x ≠ z) : False := by
  have bad := (simultaneous kn ln ax by' cz cz rows labs xz xz).2
  have eq : z+L=0 := by linarith
  rw [eq,mul_zero] at cz
  exact ln (by linarith [(mul_eq_zero.mp cz.symm).resolve_left kn])

end
end Second


namespace Second
open Finset
open scoped Classical
noncomputable section
variable {A B C S : Finset ℝ} {L d : ℝ} {w : ℝ → ℝ}

/-- If every row moves strictly upwards in a matching, then any cut
can be crossed by at most one edge, because the two sets differ by
just one extra point on each side. -/
theorem single_cut {h : ℝ → ℝ}
    (n : A.card = S.card + 1) (sub : S ⊆ A ∩ B) (hw : A.image w = B)
    (up : ∀ i ∈ A, h i < h (w i))
    {i j : ℝ} (ii : i ∈ A) (jj : j ∈ A)
    (lo : h i < d) (hi : d ≤ h (w i)) (lo' : h j < d) (hi' : d ≤ h (w j)) :
    i = j := by
  by_contra ne
  let R := A.filter fun t => h t < d
  let Q := S.filter fun t => h t < d
  have ir : i ∈ R := mem_filter.mpr ⟨ii,lo⟩
  have jr : j ∈ R.erase i := mem_erase.mpr ⟨Ne.symm ne,mem_filter.mpr ⟨jj,lo'⟩⟩
  have seen : Q ⊆ ((R.erase i).erase j).image w := by
    intro x hx
    obtain ⟨xs,xd⟩ := mem_filter.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (show x ∈ A.image w by rw [hw]; exact (mem_inter.mp (sub xs)).2)
    refine mem_image.mpr ⟨t,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨ht,(up t ht).trans xd⟩⟩⟩,rfl⟩
    · exact fun e => (not_lt_of_ge hi') (e ▸ xd)
    · exact fun e => (not_lt_of_ge hi) (e ▸ xd)
  have ub := (card_le_card seen).trans card_image_le
  have cap : R ⊆ Q ∪ (A \ S) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    by_cases e : x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨e,b⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨a,e⟩)
  have le := (card_le_card cap).trans (card_union_le ..)
  rw [card_sdiff_of_subset (sub.trans inter_subset_left)] at le
  have := card_erase_add_one ir
  have := card_erase_add_one jr
  omega

/-- Removing the chosen representative of each of the six labels
leaves just the surplus edge. The balance equation identifies it. -/
theorem seven_match (na : A.card = 7) (nb : B.card = 7) (nc : C.card = 6)
    (balance : L = B.sum id - A.sum id - C.sum id)
    (hw : A.image w = B) (lab : C ⊆ A.image fun t => w t - t) :
    ∃ e ∈ A, w e - e = L ∧
      (∀ i ∈ A.erase e, w i - i ∈ C) ∧
      Set.InjOn (fun t => w t - t) ↑(A.erase e) := by
  let f := fun t => w t - t
  have pick : ∀ x ∈ C, ∃ t ∈ A, f t = x := fun x hx => mem_image.mp (lab hx)
  choose! p hp using pick
  have ii : Set.InjOn p ↑C := fun x hx y hy eq => by rw [← (hp x hx).2,eq,(hp y hy).2]
  have sub : C.image p ⊆ A := image_subset_iff.mpr fun x hx => (hp x hx).1
  have one : (A \ C.image p).card = 1 := by
    rw [card_sdiff_of_subset sub,card_image_iff.mpr ii,na,nc]
  obtain ⟨e,he⟩ := card_eq_one.mp one
  have off := mem_sdiff.mp (show e ∈ A \ C.image p by rw [he]; exact mem_singleton_self _)
  have eq : A.erase e = C.image p := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun z => off.2 (z ▸ hx),sub hx⟩
    rw [card_erase_of_mem off.1,card_image_iff.mpr ii,na,nc]
  have re : (A.erase e).image f = C := by
    rw [eq,image_image]
    exact (image_congr (show ∀ x ∈ C, (f ∘ p) x = id x from fun x hx => (hp x hx).2)).trans image_id
  have fi : Set.InjOn f ↑(A.erase e) := card_image_iff.mp (by rw [re,eq,card_image_iff.mpr ii])
  refine ⟨e,off.1,?_,fun i hi => re ▸ mem_image_of_mem f hi,fi⟩
  have wi : Set.InjOn w ↑A := card_image_iff.mp (by rw [hw,na,nb])
  have total : A.sum f = B.sum id - A.sum id := by
    unfold f
    rw [sum_sub_distrib,← hw,sum_image wi]
    rfl
  have part : (A.erase e).sum f = C.sum id := by rw [← re,sum_image fi]; rfl
  rw [← add_sum_erase _ f off.1,part] at total
  change f e = L
  linarith


/-- Any solution must have a label pointing against its surplus edge. -/
theorem adverse (na : A.card = 7) (nb : B.card = 7) (ns : S.card = 6)
    (sub : S ⊆ A ∩ B) (nc : C.card = 6) (nz : 0 ∉ C) (ln : L ≠ 0)
    (balance : L = B.sum id - A.sum id - C.sum id)
    (perm : ∃ w : ℝ → ℝ, A.image w = B ∧ C ⊆ A.image fun t => w t - t)
    (rich : ∀ x ∈ C, 3 ≤ (A.filter fun t => t+x ∈ B).card) :
    ∃ x ∈ C, L*x < 0 := by
  by_contra! bad
  have pos (x) (hx : x ∈ C) : 0 < L*x :=
    lt_of_le_of_ne (bad x hx) (mul_ne_zero ln (fun e => nz (e ▸ hx))).symm
  obtain ⟨w,hw,lab⟩ := perm
  obtain ⟨e,_,extra,all,inj⟩ := seven_match na nb nc balance hw lab
  let h := fun x => L*x
  have up (i) (hi : i ∈ A) : h i < h (w i) := by
    apply sub_pos.mp
    unfold h
    rw [← mul_sub]
    by_cases ne : i=e
    · rw [ne,extra,← sq]
      exact sq_pos_of_ne_zero ln
    exact pos _ (all _ (mem_erase.mpr ⟨ne,hi⟩))
  obtain ⟨x,hx,min⟩ := C.exists_min_image h (card_pos.mp (by omega))
  let R := A.filter fun i => i+x ∈ B
  have many : 3 ≤ R.card := rich x hx
  have at_x (i) (hi : i ∈ R.erase e) : w i - i = x := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    obtain ⟨ia,b⟩ := mem_filter.mp mem
    obtain ⟨j,ja,z⟩ := mem_image.mp (show i+x ∈ A.image w by rwa [hw])
    have bound : h (i+x) ≤ h (w i) := by
      have hm := min _ (all i (mem_erase.mpr ⟨ne,ia⟩))
      unfold h at hm ⊢
      linarith
    have eq := single_cut (d := h (i+x)) (by rw [na,ns]) sub hw up ia ja
      (by unfold h; linarith [pos x hx]) bound (by rw [← z]; exact up j ja) (by rw [z])
    rw [← eq] at z
    linarith
  have le : (R.erase e).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => inj ?_ ?_ ((at_x i hi).trans (at_x j hj).symm)
    · exact mem_erase.mpr ⟨(mem_erase.mp hi).1,(mem_filter.mp (mem_erase.mp hi).2).1⟩
    · exact mem_erase.mpr ⟨(mem_erase.mp hj).1,(mem_filter.mp (mem_erase.mp hj).2).1⟩
  have hl := card_le_card (show R ⊆ insert e (R.erase e) by
    intro i hi
    by_cases ne : i = e
    · exact mem_insert.mpr (.inl ne)
    exact mem_insert_of_mem (mem_erase.mpr ⟨ne,hi⟩))
  have := card_insert_le e (R.erase e)
  omega

end
end Second


namespace Second
open Finset
open scoped Classical
noncomputable section
variable {S T : Finset ℝ} {h e : ℝ}

/-- Induction over a finite set in the usual order. -/
private theorem descend (T : Finset ℝ) (P : ℝ → Prop)
    (step : ∀ x ∈ T, (∀ y ∈ T, y < x → P y) → P x) : ∀ x ∈ T, P x := by
  intro x hx
  by_contra no
  let bad := T.filter fun z => ¬ P z
  obtain ⟨u,hu,lo⟩ := bad.exists_min_image id ⟨x,mem_filter.mpr ⟨hx,no⟩⟩
  obtain ⟨ut,nu⟩ := mem_filter.mp hu
  apply nu
  apply step u ut
  intro y hy lt
  by_contra ny
  exact lt.not_ge (lo y (mem_filter.mpr ⟨hy,ny⟩))

private theorem lattice_walk (pos : 0 < h) (bound : T.card ≤ 7)
    (down : ∀ x ∈ T, x ≠ 0 → x-h ∈ T) :
    ∀ x ∈ T, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 7 ∧ x=h*i := by
  let below := fun x => T.filter fun y => y < x
  have cert : ∀ x ∈ T, ∃ i : ℤ, 0 ≤ i ∧ i ≤ (below x).card ∧ x=h*i := by
    apply descend
    intro x hx ih
    by_cases z : x = 0
    · exact ⟨0,by omega,by omega,by simp [z]⟩
    have lt := sub_lt_self x pos
    have mem := down x hx z
    obtain ⟨i,lo,hi,eq⟩ := ih _ mem lt
    have sub : below (x-h) ⊆ (below x).erase (x-h) := by
      intro y hy
      obtain ⟨yt,yl⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨yl.ne,mem_filter.mpr ⟨yt,yl.trans lt⟩⟩
    have le := card_le_card sub
    have sz := card_erase_add_one (show x-h ∈ below x from mem_filter.mpr ⟨mem,lt⟩)
    refine ⟨i+1,by omega,by omega,?_⟩
    push_cast
    linarith
  intro x hx
  obtain ⟨i,lo,hi,eq⟩ := cert x hx
  have k := card_le_card (show below x ⊆ T from filter_subset _ _)
  exact ⟨i,lo,by omega,eq⟩

private theorem crowd {a b c d f g k : ℝ} (n : S.card = 6)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hf : f ∈ S) (hg : g ∈ S) (hk : k ∈ S)
    (ab : a < b) (bc : b < c) (cd : c < d) (df : d < f)
    (fg : f < g) (gk : g < k) : False := by
  have sub : ({a,b,c,d,f,g,k} : Finset ℝ) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have le := card_le_card sub
  rw [n,card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
      card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton] at le
  · omega
  all_goals simp only [mem_insert,mem_singleton,not_or]
  all_goals repeat' first | constructor | linarith

/- The exceptional half-step can leave just the one hole near zero. -/
set_option maxHeartbeats 800000 in
private theorem half_walk (pos : 0 < h) (n : S.card = 6)
    (first : ∀ x ∈ S, x ≠ 0 → h ≤ x) (zero : 0 ∈ S) (one : h ∈ S) (half : 3*h/2 ∈ S) (two : 2*h ∈ S)
    (diff : ∀ x ∈ S, ∀ y ∈ S, y < x → x-y ∈ insert (h/2) S) :
    ∀ x ∈ S, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 7 ∧ x=(h/2)*i := by
  have inside {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (lt : y+h/2 < x) : x-y ∈ S :=
    (mem_insert.mp (diff x hx y hy (by linarith))).resolve_left (by linarith)
  have four : 4*h ∉ S := by
    intro k
    have three : 3*h ∈ S := by
      rw [show 3*h=4*h-h by ring]
      exact inside k one (by linarith)
    have more := inside k half (by linarith)
    exact crowd n zero one half two more three k (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have nine : 9*h/2 ∉ S := by
    intro k
    have seven := inside k one (by linarith)
    have five := inside k two (by linarith)
    exact crowd n zero one half two five seven k (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  intro x hx
  have walk : ∀ y ∈ insert (h/2) S, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 7 ∧ y=(h/2)*i := by
    apply descend
    intro y hy ih
    rcases mem_insert.mp hy with rfl | ys
    · exact ⟨1,by omega,by omega,by simp⟩
    by_cases lo : y ≤ h
    · by_cases z : y = 0
      · exact ⟨0,by omega,by omega,by simp [z]⟩
      by_cases u : y = h
      · exact ⟨2,by omega,by omega,by push_cast; linarith⟩
      exact (u (le_antisymm lo (first _ ys z))).elim
    obtain ⟨i,a,b,z⟩ := ih (y-h) (diff y ys h one (by linarith)) (by linarith)
    have hi : i+2 ≤ 7 := by
      by_contra! fail
      have : i=6 ∨ i=7 := by omega
      rcases this with rfl|rfl <;> norm_num at z
      · exact four ((show y=4*h by linarith) ▸ ys)
      · exact nine ((show y=9*h/2 by linarith) ▸ ys)
    exact ⟨i+2,by omega,hi,by push_cast; linarith⟩
  exact walk x (mem_insert_of_mem hx)


/-- The two-step distance is forced even when it is absent as a
coordinate in the normalisation at the left endpoint. -/
private theorem two_step (pos : 0 < h) (n : S.card = 6)
    (first : ∀ x ∈ S, x ≠ 0 → h ≤ x) (one : h ∈ S)
    (diff : ∀ x ∈ S, ∀ y ∈ S, y < x → x-y ∈ insert e S) :
    2*h ∈ insert e S := by
  by_contra no
  have sub : S ⊆ ({0,h,e+h,e+2*h} : Finset ℝ) := by
    intro x hx
    simp only [mem_insert,mem_singleton]
    by_cases z : x=0
    · exact .inl z
    by_cases u : x=h
    · exact .inr (.inl u)
    rcases mem_insert.mp (diff x hx h one (lt_of_le_of_ne (first _ hx z) (Ne.symm u))) with k|p
    · exact .inr (.inr (.inl (by linarith)))
    have lo := first _ p (sub_ne_zero.mpr u)
    have ne : h ≠ x-h := by
      intro k
      exact no (mem_insert_of_mem ((show x=2*h by linarith) ▸ hx))
    rcases mem_insert.mp (diff _ p h one (lt_of_le_of_ne lo ne)) with k|q
    · exact .inr (.inr (.inr (by linarith)))
    exfalso
    apply no
    rw [show 2*h=x-(x-h-h) by ring]
    exact diff _ hx _ q (by linarith)
  have ub := (card_le_card sub).trans (card_insert_le ..)
  have s := card_insert_le h ({e+h,e+2*h} : Finset ℝ)
  have t := card_insert_le (e+h) ({e+2*h} : Finset ℝ)
  rw [card_singleton] at t
  omega

set_option maxHeartbeats 600000 in
theorem short_normalised (pos : 0 < h) (n : S.card = 6)
    (first : ∀ x ∈ S, x ≠ 0 → h ≤ x) (zero : 0 ∈ S) (one : h ∈ S)
    (diff : ∀ x ∈ S, ∀ y ∈ S, y < x → x-y ∈ insert e S) :
    ∃ g : ℝ, g ≠ 0 ∧ ∀ x ∈ S, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 7 ∧ x=g*i := by
  have walk (x) (hx : x ∈ S) (nz : x ≠ 0) : x-h ∈ insert e S := by
    rcases (first x hx nz).eq_or_lt with eq|lt
    · rw [← eq,sub_self]
      exact mem_insert_of_mem zero
    exact diff x hx h one lt
  by_cases good : ∀ x ∈ S, x ≠ 0 → x-h ∈ S
  · exact ⟨h,pos.ne',lattice_walk (T := S) pos (by omega) good⟩
  push Not at good
  obtain ⟨x,hx,nz,miss⟩ := good
  have eq := (mem_insert.mp (walk _ hx nz)).resolve_right miss
  have ne : x ≠ h := fun z => miss (by rw [z,sub_self]; exact zero)
  have ep : 0 < e := by linarith [lt_of_le_of_ne (first x hx nz) ne.symm]
  have en : e ∉ S := by rwa [← eq]
  have two := two_step pos n first one diff
  have go (d : e-h ∈ insert e S) :
      ∃ g : ℝ, g ≠ 0 ∧ ∀ y ∈ S, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 7 ∧ y=g*i := by
    have ub := card_insert_le e S
    have down : ∀ y ∈ insert e S, y ≠ 0 → y-h ∈ insert e S := by
      intro y hy z
      rcases mem_insert.mp hy with rfl|ys
      · exact d
      exact walk _ ys z
    exact ⟨h,pos.ne',fun y hy => lattice_walk (T := insert e S) pos (by omega) down y (mem_insert_of_mem hy)⟩
  rcases mem_insert.mp two with e2|s2
  · apply go
    rw [← e2,show 2*h-h=h by ring]
    exact mem_insert_of_mem one
  rcases lt_or_gt_of_ne (show e ≠ h from fun k => en (k.symm ▸ one)) with small|big
  · have t := diff _ s2 x hx (by linarith)
    have half : e=h/2 := by
      rcases mem_insert.mp t with k|q
      · linarith
      linarith [first _ q (by linarith)]
    rw [half] at diff
    exact ⟨h/2,by linarith,half_walk pos n first zero one
      ((show x=3*h/2 by linarith) ▸ hx) s2 diff⟩
  apply go
  rw [show e-h=x-2*h by linarith]
  exact diff x hx _ s2 (by linarith)


/-- Six positive distances on six points force an arithmetic progression
of diameter at most seven steps. -/
theorem short_of_six {D : Finset ℝ} (n : S.card = 6) (count : D.card ≤ 6)
    (diff : ∀ x ∈ S, ∀ y ∈ S, y < x → x-y ∈ D) :
    ∃ a h : ℝ, h ≠ 0 ∧ ∀ s ∈ S, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 7 ∧ s = a+h*i := by
  obtain ⟨a,ha,lo⟩ := S.exists_min_image id (card_pos.mp (by omega))
  let R := S.image fun x => x-a
  have ri : Set.InjOn (fun x => x-a) ↑S := by
    intro x _ y _ eq
    change x-a=y-a at eq
    linarith
  have nr : R.card = 6 := (card_image_iff.mpr ri).trans n
  have z : 0 ∈ R := mem_image.mpr ⟨a,ha,sub_self _⟩
  have rd : ∀ x ∈ R, ∀ y ∈ R, y < x → x-y ∈ D := by
    intro x hx y hy lt
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [show i-a-(j-a)=i-j by ring]
    exact diff i hi j hj (by linarith)
  have up (x) (hx : x ∈ R.erase 0) : 0 < x := by
    obtain ⟨nz,h⟩ := mem_erase.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact lt_of_le_of_ne (sub_nonneg.mpr (lo i hi)) nz.symm
  have sub : R.erase 0 ⊆ D := by
    intro x hx
    simpa only [sub_zero] using rd x (mem_of_mem_erase hx) 0 z (up x hx)
  have sz := card_erase_add_one z
  obtain ⟨h,hh,low⟩ := (R.erase 0).exists_min_image id (card_pos.mp (by omega))
  have exc : ∃ e : ℝ, D ⊆ insert e R := by
    have k := card_sdiff_of_subset sub
    rcases (D \ R.erase 0).eq_empty_or_nonempty with no|yes
    · exact ⟨0,fun x hx => mem_insert_of_mem (mem_of_mem_erase ((sdiff_eq_empty_iff_subset.mp no) hx))⟩
    have := card_pos.mpr yes
    obtain ⟨e,eq⟩ := card_eq_one.mp (show (D \ R.erase 0).card=1 by omega)
    refine ⟨e,fun x hx => ?_⟩
    by_cases r : x ∈ R.erase 0
    · exact mem_insert_of_mem (mem_of_mem_erase r)
    exact mem_insert.mpr (.inl (mem_singleton.mp (eq ▸ mem_sdiff.mpr ⟨hx,r⟩)))
  obtain ⟨e,cover⟩ := exc
  obtain ⟨g,ne,inside⟩ := short_normalised (up h hh) nr
    (fun x hx nz => low _ (mem_erase.mpr ⟨nz,hx⟩)) z (mem_of_mem_erase hh)
    (fun x hx y hy lt => cover (rd x hx y hy lt))
  refine ⟨a,g,ne,fun x hx => ?_⟩
  obtain ⟨i,b,c,eq⟩ := inside _ (mem_image_of_mem _ hx)
  exact ⟨i,b,c,by change x-a=g*i at eq; linarith⟩

end
end Second

namespace Second
open Finset
open scoped Classical
noncomputable section

def Distances (S : Finset ℝ) : Finset ℝ :=
  ((S ×ˢ S).image fun p => p.1-p.2).filter fun x => 0 < x

theorem many_distances {S : Finset ℝ} (ns : S.card=6) (off : ¬ Short S) :
    7 ≤ (Distances S).card := by
  by_contra! fail
  apply off
  apply short_of_six ns (show (Distances S).card ≤ 6 by omega)
  intro x hx y hy lt
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,sub_pos.mpr lt⟩

/-- No pair of assigned differences and anchors can have the same
sum as a second distinct pair except at the two poles. -/
def Compatible (f : ℝ → ℝ) (S : Finset ℝ) (L K : ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a+b=c+d → f a+f b=f c+f d → a ≠ c → a ≠ d →
    a+b=2*K ∧ f a+f b= -2*L

theorem assign {S C : Finset ℝ} {L K : ℝ} (ns : S.card = 6) (nc : C.card = 6)
    (ln : L ≠ 0) (kn : K ≠ 0)
    (pole : ∀ x ∈ C, x ≠ -L) (coh : ∀ s ∈ S, ∃ x ∈ C, s*(x+L) = K*x) :
    ∃ f : ℝ → ℝ, S.image f = C ∧ Set.InjOn f ↑S ∧ Compatible f S L K ∧
      ∀ s ∈ S, s*(f s+L)=K*f s := by
  choose! f hf using coh
  have inj : Set.InjOn f ↑S := by
    intro s hs t ht eq
    have aux : f t + L ≠ 0 := by
      intro e
      exact pole _ (hf t ht).1 (by linarith)
    apply mul_right_cancel₀ aux
    rw [(hf t ht).2,← eq,(hf s hs).2]
  have eq : S.image f=C := eq_of_subset_of_card_le (image_subset_iff.mpr
    (fun s hs => (hf s hs).1)) (by rw [card_image_iff.mpr inj,ns,nc])
  refine ⟨f,eq,inj,?_,fun s hs => (hf s hs).2⟩
  intro a ha b hb c hc d hd row lab ac ad
  exact simultaneous kn ln (hf a ha).2 (hf b hb).2 (hf c hc).2 (hf d hd).2
    row lab (fun e => ac (inj ha hc e)) (fun e => ad (inj ha hd e))

/-- What remains of the arithmetic branch after the reductions. -/
def Remaining : Prop :=
  ∀ S C : Finset ℝ, S.card = 6 → ¬ Short S → 7 ≤ (Distances S).card →
    (∀ u : ℝ, ∃ v : ℝ, v ≠ 0 ∧ v ≠ u ∧ v ≠ -u ∧ Twice S v) →
    C.card = 6 → 0 ∉ C → (∀ x ∈ C, ∃ s ∈ S, s+x ∈ S) →
    ∀ L K : ℝ, L ≠ 0 → K ≠ 0 → (∃ x ∈ C, L*x < 0) →
    ((∃ s ∈ S, s+L ∈ S) ∨ (∃ s ∈ S, s+(L-C.sum id) ∈ S)) →
    ∀ f : ℝ → ℝ, S.image f = C → Set.InjOn f ↑S → Compatible f S L K →
    (∀ s ∈ S, s*(f s+L)=K*f s) →
    ∀ a b : ℝ, a ∉ S → b ∉ S → b-a = L + C.sum id →
    let A := insert a S
    let B := insert b S
    2 ≤ (A.filter fun t => t+L ∈ B).card →
    (A.filter fun t => t+L ∈ B).card ≤ 5 →
    (∃ w : ℝ → ℝ, A.image w = B ∧ C ⊆ A.image fun t => w t-t) →
    (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun t => t+x ∈ B).card ∧
      ∃ t ∈ A, t+(x+L) ∈ B) → False

theorem narrow (rem : Remaining) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  apply reduce
  intro S C ns short nc no inside L K ln kn il coh a b ha hb bal _A _B wide cap perm target
  have rich := fun x hx => (target x hx).2.1
  have ar : (insert a S).card = 7 := by rw [card_insert_of_notMem ha,ns]
  have br : (insert b S).card = 7 := by rw [card_insert_of_notMem hb,ns]
  have sub : S ⊆ insert a S ∩ insert b S :=
    subset_inter (subset_insert ..) (subset_insert ..)
  have sum : L = (insert b S).sum id - (insert a S).sum id - C.sum id := by
    rw [sum_insert ha,sum_insert hb,id_eq,id_eq]
    linarith
  have neg := adverse ar br ns sub nc no ln sum perm rich
  obtain ⟨f,eq,inj,ok,law⟩ := assign ns nc ln kn (fun x hx => (target x hx).1) coh
  exact rem S C ns short (many_distances ns short) (other_step nc no rich) nc no
    inside L K ln kn neg il f eq inj ok law a b ha hb bal wide cap perm target


end
end Second


namespace Second.Eight
open Finset

def index (d : ℕ) (l x y t : ℤ) : ℤ :=
  (d:ℤ)*(x-t)*(y+l) / ((x-y)*(t+l))

def supported (S C : Finset ℤ) (l : ℤ) : Bool :=
  decide (∀ t ∈ C, (∃ s ∈ S, s+t ∈ S) ∧ (2 ≤ (S.filter fun s => s+t ∈ S).card ∨
    ∀ u ∈ C, ∃ s ∈ S,
      s+(u+l) ∈ S ∨ s+(u+l)-t ∈ S ∨ s+(u+l)-2*t ∈ S))

def frame (d : ℕ) (l x y : ℤ) : Bool :=
  let ts := (labels d).filter (accepts d l x y)
  decide (6 ≤ ts.length) &&
    (decide (6 < ts.toFinset.card) ||
     supported (ts.toFinset.image (index d l x y)) ts.toFinset l)

def probe (d : ℕ) (l : ℤ) : Bool :=
  let R := labels d
  R.any fun x => x != 0 && x+l != 0 && R.any fun y =>
    x != y && y != 0 && y+l != 0 && frame d l x y

def block (d k n : ℕ) : Bool :=
  (List.range n).any fun i => probe d ((k:ℤ)+i+1)


set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
theorem first : block 8 0 4 = false := by decide +kernel
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
theorem second : block 8 4 4 = false := by decide +kernel
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
theorem third : block 8 8 4 = false := by decide +kernel
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
theorem fourth : block 8 12 4 = false := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
theorem fail {l : ℤ} (lo : 1 ≤ l) (hi : l ≤ 16) : probe 8 l = false := by
  have one {k : ℕ} (ok : block 8 k 4 = false) (a : (k:ℤ) < l)
      (b : l ≤ (k:ℤ)+4) : probe 8 l = false := by
    cases h : probe 8 l with
    | false => rfl
    | true =>
      have yes : block 8 k 4 = true := by
        refine List.any_eq_true.mpr ⟨(l-k-1).toNat,List.mem_range.mpr (by omega),?_⟩
        rw [show (k:ℤ)+((l-k-1).toNat:ℤ)+1=l by omega]
        exact h
      exact (Bool.false_ne_true (ok.symm.trans yes)).elim
  by_cases a : l ≤ 4
  · exact one first (by omega) (by omega)
  by_cases b : l ≤ 8
  · exact one second (by omega) (by omega)
  by_cases c : l ≤ 12
  · exact one third (by omega) (by omega)
  exact one fourth (by omega) (by omega)

end Second.Eight


namespace Second.Eight
open Finset
open scoped Classical
noncomputable section
variable {A B S C : Finset ℝ} {L K a b h : ℝ}

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
/-- A singleton internal label forces both exterior contacts. It
consequently tests every other shift by differences of common points. -/
theorem singleton {t : ℝ}
    (rich : 3 ≤ ((insert a S).filter fun x => x+t ∈ insert b S).card)
    (few : ¬ Twice S t) :
    ∀ v : ℝ, (∃ x ∈ insert a S, x+v ∈ insert b S) →
      ∃ s ∈ S, s+v ∈ S ∨ s+v-t ∈ S ∨ s+v-2*t ∈ S := by
  let I := S.filter fun x => x+t ∈ S
  let R := (insert a S).filter fun x => x+t ∈ insert b S
  have sub : R ⊆ I ∪ ({a,b-t} : Finset ℝ) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    rcases mem_insert.mp u with h|h
    · exact mem_union_right _ (mem_insert.mpr (.inl h))
    rcases mem_insert.mp v with k|k
    · exact mem_union_right _ (mem_insert.mpr (.inr (mem_singleton.mpr (eq_sub_of_add_eq k))))
    exact mem_union_left _ (mem_filter.mpr ⟨h,k⟩)
  change ¬ 2 ≤ I.card at few
  change 3 ≤ R.card at rich
  have ub := card_union_le I ({a,b-t} : Finset ℝ)
  have ne : a ≠ b-t := by
    intro bad
    have sm : ({a,b-t} : Finset ℝ) = {a} := by rw [← bad]; ext; simp
    have le := (card_le_card sub).trans ub
    rw [sm,card_singleton] at le
    omega
  rw [card_pair ne] at ub
  have eq := eq_of_subset_of_card_le sub (by omega)
  have ext : ({a,b-t} : Finset ℝ) ⊆ R := by rw [eq]; exact subset_union_right
  have p := (mem_filter.mp (ext (mem_insert_self ..))).2
  have q := (mem_filter.mp (ext (mem_insert_of_mem (mem_singleton_self _)))).1
  have pa := (mem_insert.mp p).resolve_left (fun e => ne (eq_sub_of_add_eq e))
  have pb := (mem_insert.mp q).resolve_left ne.symm
  rintro v ⟨x,hx,hy⟩
  rcases mem_insert.mp hx with xi|xs
  · subst x
    refine ⟨a+t,pa,?_⟩
    rcases mem_insert.mp hy with z|s
    · exact .inr (.inr (by rwa [show a+t+v-2*t=b-t by linarith]))
    exact .inr (.inl (by rwa [show a+t+v-t=a+v by ring]))
  refine ⟨x,xs,?_⟩
  rcases mem_insert.mp hy with z|s
  · exact .inr (.inl (by rwa [z]))
  exact .inl s

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
/-- At least one endpoint of a matching uses a non-surplus edge.
Thus the shift is at most twice the diameter, even if neither
occurrence of the shift is internal. -/
theorem short_shift
    (_ha : a ∉ S) (hb : b ∉ S)
    (na : (insert a S).card=7) (nb : (insert b S).card=7) (nc : C.card=6)
    (balance : L = (insert b S).sum id - (insert a S).sum id - C.sum id)
    (wide : 2 ≤ ((insert a S).filter fun x => x+L ∈ insert b S).card)
    (perm : ∃ w : ℝ → ℝ, (insert a S).image w = insert b S ∧
      C ⊆ (insert a S).image fun t => w t-t) :
    (∃ s ∈ S, s+L ∈ S) ∨
    (∃ t ∈ C, ∃ s ∈ S, s+(L-t) ∈ S ∨ s+(2*L-t) ∈ S) := by
  by_cases ok : ∃ s ∈ S, s+L ∈ S
  · exact .inl ok
  obtain ⟨_,pa,pb⟩ := external ok wide
  obtain ⟨w,hw,lab⟩ := perm
  obtain ⟨e,_,we,all,_⟩ := seven_match na nb nc balance hw lab
  right
  by_cases ae : a=e
  · subst e
    obtain ⟨j,hj,z⟩ := mem_image.mp (show b ∈ (insert a S).image w by rw [hw]; simp)
    have ne : j ≠ a := by
      intro eq
      rw [eq] at z
      exact hb ((show a+L=b by linarith) ▸ pa)
    refine ⟨w j-j,all j (mem_erase.mpr ⟨ne,hj⟩),b-L,pb,.inl ?_⟩
    rw [show b-L+(L-(w j-j))=j by linarith]
    exact (mem_insert.mp hj).resolve_left ne
  have ia : a ∈ insert a S := mem_insert_self ..
  have wa : w a ∈ insert b S := hw ▸ mem_image_of_mem w ia
  refine ⟨w a-a,all a (mem_erase.mpr ⟨ae,ia⟩),?_⟩
  rcases mem_insert.mp wa with eq|mem
  · exact ⟨b-L,pb,.inr (by rwa [show b-L+(2*L-(w a-a))=a+L by linarith])⟩
  exact ⟨w a,mem,.inl (by rwa [show w a+(L-(w a-a))=a+L by ring])⟩


set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
theorem project {l : ℤ} (nz : h ≠ 0) (el : L=h*l)
    (p m : ℝ → ℤ)
    (pp : ∀ s ∈ S, s = a+h*p s) (mm : ∀ t ∈ C, t=h*m t)
    (inside : ∀ t ∈ C, ∃ s ∈ S, s+t ∈ S)
    (co : ∀ t ∈ C, ¬ Twice S t → ∀ u ∈ C,
      ∃ s ∈ S, s+(u+L) ∈ S ∨ s+(u+L)-t ∈ S ∨ s+(u+L)-2*t ∈ S) :
    supported (S.image p) (C.image m) l = true := by
  unfold supported
  apply decide_eq_true
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  have pi : Set.InjOn p ↑S := by
    intro s hs r hr eq
    rw [pp s hs,eq,← pp r hr]
  have move (s) (hs : s ∈ S) (st : s+t ∈ S) : p s + m t ∈ S.image p := by
    refine mem_image.mpr ⟨s+t,st,?_⟩
    have same : (p (s+t):ℝ) = p s+(m t:ℝ) := by
      apply mul_left_cancel₀ nz
      linear_combination pp s hs + mm t ht - pp (s+t) st
    exact_mod_cast same
  constructor
  · obtain ⟨s,hs,st⟩ := inside _ ht
    exact ⟨p s,mem_image_of_mem p hs,move s hs st⟩
  by_cases tw : Twice S t
  · left
    obtain ⟨s,hs,r,hr,ne⟩ := one_lt_card.mp tw
    obtain ⟨ss,st⟩ := mem_filter.mp hs
    obtain ⟨rs,rt⟩ := mem_filter.mp hr
    exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem p ss,move s ss st⟩,
      _,mem_filter.mpr ⟨mem_image_of_mem p rs,move r rs rt⟩,fun z => ne (pi ss rs z)⟩
  right
  intro y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨s,hs,k⟩ := co t ht tw u hu
  refine ⟨p s,mem_image_of_mem p hs,?_⟩
  rcases k with r|r|r
  · refine .inl (mem_image.mpr ⟨_,r,?_⟩)
    have eq : (p (s+(u+L)):ℝ) = p s+((m u:ℝ)+l) := by
      apply mul_left_cancel₀ nz
      linear_combination pp s hs + mm u hu + el - pp _ r
    exact_mod_cast eq
  · refine .inr (.inl (mem_image.mpr ⟨_,r,?_⟩))
    have eq : (p (s+(u+L)-t):ℝ) = p s+((m u:ℝ)+l)-m t := by
      apply mul_left_cancel₀ nz
      linear_combination pp s hs + mm u hu + el - mm t ht - pp _ r
    exact_mod_cast eq
  refine .inr (.inr (mem_image.mpr ⟨_,r,?_⟩))
  have eq : (p (s+(u+L)-2*t):ℝ) = p s+((m u:ℝ)+l)-2*m t := by
    apply mul_left_cancel₀ nz
    linear_combination pp s hs + mm u hu + el - 2*mm t ht - pp _ r
  exact_mod_cast eq


set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem accepted {l : ℤ} (nz : h ≠ 0) (ns : S.card = 6)
    (p m : ℝ → ℤ) (pos : ∀ s ∈ S, 0 ≤ p s ∧ p s ≤ 8 ∧ s = a+h*p s)
    (min : a ∈ S) (max : a+h*8 ∈ S)
    (full : ∀ s ∈ S, ∃ t ∈ C, s*((m t:ℝ)+l)=K*m t)
    (members : ∀ t ∈ C, m t ∈ labels 8 ∧ m t ≠ 0 ∧ m t+l ≠ 0)
    (ok : supported (S.image p) (C.image m) l = true)
    (size : (C.image m).card = 6) :
    probe 8 l = true := by
  choose! T ht using full
  let z := fun s => m (T s)
  have valid (s) (hs : s ∈ S) :
      z s ∈ labels 8 ∧ z s ≠ 0 ∧ z s+l ≠ 0 ∧ s*((z s:ℝ)+l)=K*z s := by
    obtain ⟨k,u,v⟩ := members _ (ht _ hs).1
    exact ⟨k,u,v,(ht _ hs).2⟩
  have inj : Set.InjOn z ↑S := by
    intro s hs r hr eq
    have n : (z s:ℝ)+l ≠ 0 := by exact_mod_cast (valid s hs).2.2.1
    apply mul_right_cancel₀ n
    rw [(valid s hs).2.2.2,eq,(valid r hr).2.2.2]
  have eq : S.image z = C.image m := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun s hs => mem_image_of_mem m (ht _ hs).1
    rw [size,card_image_iff.mpr inj,ns]
  let x := z a
  let y := z (a+h*8)
  have xy : x ≠ y := by
    intro e
    exact nz (by linarith [inj min max e])
  obtain ⟨mx,x0,xl,ex⟩ := valid a min
  obtain ⟨my,y0,yl,ey⟩ := valid _ max
  change a*((x:ℝ)+l) = K*x at ex
  change (a+h*8)*((y:ℝ)+l) = K*y at ey
  let R := (labels 8).filter (accepts 8 l x y)
  have hit (s) (hs : s ∈ S) : z s ∈ R ∧ index 8 l x y (z s) = p s := by
    obtain ⟨mt,t0,tl,et⟩ := valid s hs
    obtain ⟨lo,hi,es⟩ := pos s hs
    conv_lhs at et => lhs; rw [es]
    have same : (8:ℝ)*(x-z s:ℝ)*(y+l:ℝ) = (p s:ℝ)*((x-y:ℝ)*(z s+l:ℝ)) := by
      apply mul_left_cancel₀ nz
      linear_combination ((z s:ℝ)-y)*ex + ((x:ℝ)-z s)*ey + ((y:ℝ)-x)*et
    have exactEq : (8:ℤ)*(x-z s)*(y+l) = p s*((x-y)*(z s+l)) := by exact_mod_cast same
    constructor
    · exact List.mem_filter.mpr ⟨mt,accepts_of t0 tl xy lo (by simpa using hi)
        (by simpa using exactEq)⟩
    have q := mul_ne_zero (sub_ne_zero.mpr xy) tl
    change (8:ℤ)*(x-z s)*(y+l) / ((x-y)*(z s+l)) = p s
    rw [exactEq,Int.mul_ediv_cancel _ q]
  have sub : S.image z ⊆ R.toFinset :=
    image_subset_iff.mpr fun s hs => List.mem_toFinset.mpr (hit _ hs).1
  have cnt := (card_le_card sub).trans (List.toFinset_card_le _)
  rw [card_image_iff.mpr inj,ns] at cnt
  unfold probe
  refine List.any_eq_true.mpr ⟨x,mx,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by simp [x,x0,xl],List.any_eq_true.mpr ⟨y,my,?_⟩⟩
  refine Bool.and_eq_true_iff.mpr ⟨by simp [xy,show y ≠ 0 from y0,show y+l ≠ 0 from yl],?_⟩
  unfold frame
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true cnt,?_⟩
  by_cases big : 6 < R.toFinset.card
  · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true big))
  have same := eq_of_subset_of_card_le sub (by rw [card_image_iff.mpr inj,ns]; omega)
  have img : R.toFinset.image (index 8 l x y) = S.image p := by
    rw [← same,image_image]
    exact image_congr fun s hs => (hit _ hs).2
  refine Bool.or_eq_true_iff.mpr (.inr ?_)
  change supported (R.toFinset.image (index 8 l x y)) R.toFinset l = true
  rwa [img,← same,eq]



set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem no_eight {u v : ℝ}
    (ns : S.card = 6) (nc : C.card = 6) (no : 0 ∉ C) (nz : h ≠ 0) (lh : 0 < L/h)
    (p : ℝ → ℤ) (pos : ∀ s ∈ S, 0 ≤ p s ∧ p s ≤ 8 ∧ s = a+h*p s)
    (min : a ∈ S) (max : a+h*8 ∈ S)
    (inside : ∀ x ∈ C, ∃ s ∈ S, s+x ∈ S)
    (coh : ∀ s ∈ S, ∃ x ∈ C, s*(x+L)=K*x)
    (hu : u ∉ S) (hv : v ∉ S)
    (balance : v-u=L+C.sum id)
    (wide : 2 ≤ ((insert u S).filter fun t => t+L ∈ insert v S).card)
    (perm : ∃ w : ℝ → ℝ, (insert u S).image w = insert v S ∧
      C ⊆ (insert u S).image fun t => w t-t)
    (target : ∀ x ∈ C, x ≠ -L ∧ 3 ≤ ((insert u S).filter fun t => t+x ∈ insert v S).card ∧
      ∃ t ∈ insert u S, t+(x+L) ∈ insert v S) : False := by
  have step (x : ℝ) (hx : ∃ s ∈ S, s+x ∈ S) :
      ∃ m : ℤ, -8 ≤ m ∧ m ≤ 8 ∧ x=h*m := by
    obtain ⟨s,hs,ht⟩ := hx
    obtain ⟨l,i,e⟩ := pos s hs
    obtain ⟨w,z,f⟩ := pos _ ht
    refine ⟨p (s+x)-p s,by omega,by omega,?_⟩
    push_cast
    linear_combination f-e
  choose! m hm using fun x hx => step x (inside x hx)
  have mm := fun x hx => (hm x hx).2.2
  have data := short_shift hu hv (by rw [card_insert_of_notMem hu,ns])
    (by rw [card_insert_of_notMem hv,ns]) nc
    (L:=L) (by rw [sum_insert hu,sum_insert hv,id_eq,id_eq]; linarith) wide perm
  have coeff : ∃ l : ℤ, l ≤ 16 ∧ L=h*l := by
    rcases data with i|⟨t,ht,s,hs,r|r⟩
    · obtain ⟨l,_,le,e⟩ := step L i
      exact ⟨l,by omega,e⟩
    · obtain ⟨l,_,le,e⟩ := step (L-t) ⟨s,hs,r⟩
      have upper := (hm _ ht).2.1
      refine ⟨l+m t,by omega,?_⟩
      push_cast
      linear_combination e + mm t ht
    obtain ⟨i,_,le,e⟩ := step (2*L-t) ⟨s,hs,r⟩
    have upper := (hm _ ht).2.1
    have old := internal (A:=insert u S) (B:=insert v S) (S:=S) (C:=C) (L:=L)
      (card_insert_of_notMem hu) (card_insert_of_notMem hv)
      (subset_inter (subset_insert ..) (subset_insert ..)) (fun x hx => (target x hx).2.1)
      (by rw [sum_insert hu,sum_insert hv,id_eq,id_eq]; linarith) wide
    have value : ∃ l : ℤ, L=h*l := by
      rcases old with ⟨_,k⟩|⟨_,k⟩
      · obtain ⟨l,_,_,eq⟩ := step L k
        exact ⟨l,eq⟩
      obtain ⟨l,_,_,eq⟩ := step _ k
      have total : C.sum id = h*(C.sum m:ℤ) := by
        push_cast
        rw [mul_sum]
        exact sum_congr rfl fun x hx => mm x hx
      refine ⟨l+C.sum m,?_⟩
      rw [Int.cast_add,mul_add,← total]
      linarith
    obtain ⟨l,el⟩ := value
    have eq : 2*(l:ℝ)=i+(m t:ℝ) := by
      apply mul_left_cancel₀ nz
      linear_combination e + mm t ht - 2*el
    have z : 2*l=i+m t := by exact_mod_cast eq
    exact ⟨l,by omega,el⟩
  obtain ⟨l,hi,el⟩ := coeff
  have lo : 0 < (l:ℝ) := by simpa [el,mul_div_cancel_left₀ _ nz] using lh
  have lp : 0 < l := by exact_mod_cast lo
  have ok := project nz el p m (fun s hs => (pos s hs).2.2) mm inside
    (fun t ht few x hx => singleton (target t ht).2.1 few _ (target x hx).2.2)
  have mi : Set.InjOn m ↑C := by
    intro t ht r hr eq
    rw [mm t ht,eq,← mm r hr]
  apply Bool.false_ne_true
  rw [← fail (l:=l) (by omega) hi]
  refine accepted (K:=K) nz ns p m pos min max ?_ ?_ ok ((card_image_iff.mpr mi).trans nc)
  · intro s hs
    obtain ⟨x,hx,e⟩ := coh _ hs
    refine ⟨x,hx,?_⟩
    apply mul_left_cancel₀ nz
    rw [mm x hx,el] at e
    linear_combination e
  intro t ht
  obtain ⟨low,high,e⟩ := hm t ht
  refine ⟨label_mem (d:=8) (by simpa using low) (by simpa using high),?_,?_⟩
  · intro z
    rw [z,Int.cast_zero,mul_zero] at e
    exact no (e ▸ ht)
  intro z
  have ez : (m t:ℝ) = -(l:ℝ) := by exact_mod_cast (show m t = -l by omega)
  exact (target _ ht).1 (by rw [e,el,ez,mul_neg])

end
end Second.Eight

namespace Second.Rays

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
abbrev Form := ℤ × ℤ

structure Witness where
  a : Form
  b : Form
  c : Form
  d : Form
  e : Form
  f : Form

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
abbrev Quart := ℤ × ℤ × ℤ × ℤ

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
def cubic (a b c : Form) : Quart :=
  (a.1*b.1*c.1,
   a.2*b.1*c.1+a.1*b.2*c.1+a.1*b.1*c.2,
   a.2*b.2*c.1+a.2*b.1*c.2+a.1*b.2*c.2,
   a.2*b.2*c.2)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
def gap (w : Witness) : Quart :=
  let s := cubic w.a w.b w.c
  let t := cubic w.d w.e w.f
  (s.1-t.1,s.2.1-t.2.1,s.2.2.1-t.2.2.1,s.2.2.2-t.2.2.2)

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
def strict (q : Quart) : Bool := decide
  ((0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2.1 ∧ 0 ≤ q.2.2.2 ∧
      0 < q.1+q.2.1+q.2.2.1+q.2.2.2) ∨
   (q.1 ≤ 0 ∧ q.2.1 ≤ 0 ∧ q.2.2.1 ≤ 0 ∧ q.2.2.2 ≤ 0 ∧
      q.1+q.2.1+q.2.2.1+q.2.2.2 < 0))

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
/-- Twelve signed 16-bit coefficients, least significant first. -/
def entry (n k : ℕ) : ℤ := ((n / 65536^k % 65536:ℕ):ℤ)-32768
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
def readPair (n k : ℕ) : Form := (entry n k, entry n (k+1))
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
def unpack (n : ℕ) : Witness :=
  ⟨readPair n 0, readPair n 2, readPair n 4, readPair n 6, readPair n 8, readPair n 10⟩
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
def passes (n : ℕ) : Bool := strict (gap (unpack n))

noncomputable section
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
def eval (x y : ℝ) (a : Form) : ℝ := x*a.1 + y*a.2

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
def value (x y : ℝ) (q : Quart) : ℝ :=
  q.1*x^3 + q.2.1*x^2*y + q.2.2.1*x*y^2 + q.2.2.2*y^3

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
theorem expand (x y : ℝ) (a b c : Form) :
    value x y (cubic a b c) = eval x y a * eval x y b * eval x y c := by
  unfold value eval cubic
  push_cast
  ring

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
theorem gap_eval (x y : ℝ) (w : Witness) :
    value x y (gap w) =
      eval x y w.a * eval x y w.b * eval x y w.c -
      eval x y w.d * eval x y w.e * eval x y w.f := by
  rw [← expand, ← expand]
  unfold gap value
  simp only [Int.cast_sub]
  ring

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
private theorem nonzero {a b c d : ℤ} {x y : ℝ} (xp : 0 < x) (yp : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (sum : 0 < a+b+c+d) :
    0 < (a:ℝ)*x^3 + b*x^2*y + c*x*y^2 + d*y^3 := by
  have alt : 0 < a ∨ 0 < b ∨ 0 < c ∨ 0 < d := by omega
  rcases alt with h|h|h|h <;> positivity

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
theorem sound {q : Quart} {x y : ℝ} (xp : 0 < x) (yp : 0 < y)
    (ok : strict q = true) : value x y q ≠ 0 := by
  unfold strict at ok
  unfold value
  rcases of_decide_eq_true ok with ⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩
  · exact (nonzero xp yp a b c d e).ne'
  have neg := nonzero (a := -q.1) (b := -q.2.1) (c := -q.2.2.1) (d := -q.2.2.2) xp yp
    (by omega) (by omega) (by omega) (by omega) (by omega)
  push_cast at neg
  linarith

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
/-- The three anchor equalities imply the cross relation without
division, for all translations, scales and labels. -/
theorem cross {a b c x y z L K : ℝ}
    (ax : a*(x+L)=K*x) (by' : b*(y+L)=K*y) (cz : c*(z+L)=K*z) :
    (c-a)*(x-y)*(z+L)=(b-a)*(x-z)*(y+L) := by
  linear_combination (y-z)*ax + (z-x)*by' + (x-y)*cz

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
/-- An encoded witness excludes precisely the linked triple of
assigned anchors on the open cone of positive coefficients. -/
theorem reject {n : ℕ} {r s a b c x y z L K : ℝ} (ok : passes n = true)
    (rp : 0 < r) (sp : 0 < s)
    (ha : eval r s (unpack n).a = c-a) (hb : eval r s (unpack n).b = x-y)
    (hc : eval r s (unpack n).c = z+L) (hd : eval r s (unpack n).d = b-a)
    (he : eval r s (unpack n).e = x-z) (hf : eval r s (unpack n).f = y+L)
    (ax : a*(x+L)=K*x) (by' : b*(y+L)=K*y) (cz : c*(z+L)=K*z) : False := by
  have nz := sound (q := gap (unpack n)) rp sp ok
  apply nz
  rw [gap_eval,ha,hb,hc,hd,he,hf,cross ax by' cz,sub_self]

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
/-- Splitting a cone must keep the common ray. -/
theorem cover (P : ℝ → ℝ → Prop)
    (left : ∀ r s : ℝ, 0 < r → 0 < s → P (r+s) s)
    (mid : ∀ t : ℝ, 0 < t → P t t)
    (right : ∀ r s : ℝ, 0 < r → 0 < s → P r (s+r)) :
    ∀ r s : ℝ, 0 < r → 0 < s → P r s := by
  intro r s rp sp
  rcases lt_trichotomy r s with ls|eq|rs
  · simpa only [sub_add_cancel] using right r (s-r) rp (sub_pos.mpr ls)
  · subst s
    exact mid r rp
  simpa only [sub_add_cancel] using left (r-s) s (sub_pos.mpr rs) sp

end
end Second.Rays

namespace Second.Rays

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch0 : List ℕ := [
  3139173453506544340289268585407749689153414325827671654407,
  3139173453506633544631197367960153965333364062643416432647,
  3138886103285213003815725009666653282110164889647892824065,
  3138886103285123799473801419569563865786372358515565166593,
  3139077671073671681648275577882634009289546005549016186884,
  3139077671073894692503074168571254561700902441183948865540,
  3138886104746603136059510999446966906537830874931200753666,
  3139173453506455135947344995231434528203890737466111721476,
  3139173453506722748973105381008213870034275607463980204036,
  3139173453506477437032815508023338714813219258194599378948,
  3139173453506700447887634868216306056592147166189024739332,
  3138886104746736941891826458572707813058985176729557106690,
  3138981888640932829520173147998072932414789375173950144519,
  3138981888641022033862091545798303813910953375809948581895,
  3138981884256539422274288570137282620147570079544171986945,
  3138407194044009092870932091336207317198033726311986659332,
  3138407194044276705896713246617333448395990068669347823620,
  3138981884256405617122532652477331943192825380450064302081,
  3138790322313797381015243051475023642942499828917462073345,
  3138790322313931186166993776679659460041087322328152637441,
  3138407194044053695041893886424364897672795520492766593029,
  3138407194044232103725756643905260147374587862214129319941,
  3138790322313797381015237859098935736693233808801441939457,
  3138790322313931186166993776758886413647978507895549624321,
  3138886103285213003475442642745716027572610178315981127681,
  3139077671073716283819226988218620612969055343914361454594,
  3139077671073850090332112373483096981226140647003168866306,
  3138886103285123799814088978787362072984748648474104528897,
  3138886103285213003815725009666653282110164889647892889601,
  3138886103285123799473806611866422400614000889011894452225,
  3138886103285257604965844896368084587443675754052672782337,
  3138886103285235304220641173448084516897774293719860805633,
  3138981887179408891784338488963929771158102501424887922689,
  3138886103285101499068885255788133839943029594625753120769,
  3138981887179542696936094406465424123084318525331907706881,
  3138981885717907254453435570760244938423372737695245828097,
  3138981885718041059605191488261739290349588761602265612289,
  3138981887179386590698867976092795004145976362738544574466,
  3138981887179564998021575304009502913321699422422297772034,
  3138790322313775079929756961554858155381672807815203553282,
  3138981887179542697276376773465590749043510726283510382594,
  3139077671073716283819226988218620612969055343914361520131,
  3139077671073850090332117565859183678568033515093042102275,
  3138790322313953487252485058975912853924967339858449432578,
  3138981887179408891444061314339849842522356424485154029570,
  3139077671073716283819232180594707310310948212004234690563,
  3139077671073850090332112373483096981226140647003168931843,
  3138886103285079198323686725164993513150576560893421912065,
  3138886104746580834974030101902888116300449977840810819586,
  3138886104746603136399788174071046835173576951870934646785,
  3138886104746736941551544091572541187099792975777954430977,
  3139077668150713009837985885653127874407898287249199104001,
  3138790322313931186166998969055744948475607038391878909953,
  3139077668150846814989741803154622226334114311156218888193,
  3138886104746580835654594835744763834282932552530781241345,
  3138886104746759242977307356116787812240632714002102976514,
  3138886104746714640806345561028629022840051023717171691522,
  3138886104746625437144991896991046905737925156281751142402,
  3138886104746759242296742622195681513892246009510285770753,
  3138981885718063361030954752805982288694522067435955388418,
  3138886103285235304220646365744943051725402824216190091265,
  3138886104746603136059510999446966906537830874931200753665,
  3138790322313797381015237859098936945619053704905593356289,
  3138981885718063360690672385805815662735329866484352778241,
  3138790322313797381015237859178165108114871298421132787713,
  3138790322313931186166993776758887622573798403999701041153,
  3138886104746714640806345560949400860307339942045623156737,
  3138981884256405617122532652477331943192825380450064367617,
  3138981885717884953027677498592082592754339331274663231490,
  3138981885718063361030954752805984706564608603722262806531,
  3138407194044009092870937283712294014539926594401859829764,
  3138407194044053695041899078800451595014688388582639828998,
  3138407194044232103725756643905260147374587862214129385478,
  3138407194044276705896708054241246751054097200579474653188,
  3138886104746736941891826458493479650544720839136013156353,
  3138981885717884953367959865513021056217713938710726410241,
  3138886103285101498728608081243282073821547855279563177986,
  3138886103285123799473811804242507889011627116919611752450,
  3138981884256539422614570936978991712152413709204535345153,
  3138790322313841982505634920345217599203959772370255839233,
  3138981885717884953027682690968171707966318735650843820035,
  3139077666689345177658838885030165556132095629098125262849,
  3138790322313886584676596715512604551137252544326735659009,
  3138886104746625437144986704694188370891849881707417337857,
  3138981884256539422274293762434141154975198610040501272577,
  3138981885717884953367965057889110171411246599008902479874,
  3138981888640888227349206160533831072486667993267608780804,
  3138981888641066636033042956134292835478995994539605655556,
  3139077666689211372507082967370214879177350930004017577985,
  3138790322313775079929762153930944852705118931827072204802,
  3138790322313908885421795246135744877929705578059066933249,
  3138886103285235304560923540369022980342702157077919531010,
  3138981884256383316377334121854191616400372346717733093377,
  3138981884256561723019492293057282690693471539876983963649,
  3138981887179453493274730357913354307767019830601524019201,
  3138790322313931186166993776679659460041087322328152571905]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch0 : batch0.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch1 : List ℕ := [
  3138790322313953487252479866599826156564627727690571743234,
  3138790323775299018005863602757770012232301729289045508098,
  3138886103285123799814083786411275375661302524462235811841,
  3138886103285213003475442642824944190105321259987529531393,
  3138886104746759242977312548413646347068261244498432196610,
  3138981885718063360690672385805818080586969658692655677442,
  3138790323775432823838179061883510918753456031087401861122,
  3138981884256405616782255477932478968145523744999722942465,
  3138981885718063360690672385885046243119680740364204081154,
  3138981887179498095445697345219143469499412457867245092865,
  3138790322313841982505634920345217599203959772370255904769,
  3138790322313886584676591523215746016309624013830406373377,
  3138790323775432823497896694883343083849997189953643315201,
  3138886103285101499068885255788133839943029594625753186305,
  3138886103285101499068885255788135048868849490729904537601,
  3138981885718063360350390018884879617142041795334596952065,
  3139077666689322876913640354327797066806931513694245519361,
  3138790322313797380674955492177998482174125841547534761986,
  3138790322313819681760436389722076063485686842533773213697,
  3138886103285213003815725009666652073165898249465737019394,
  3138981887179364289613381886172625889752349421089818116098,
  3138981887179587299107056201632807448203258120819924238338,
  3138790322313797381015237859098935736693233808801442004993,
  3138790323775299018346140777381848731923781166046623465473,
  3138790323775432823497896694883343083849997189953643249665,
  3138981885717884953708242232433961937532728338355092422657,
  3138981885718018758859992957717827126089846809541482807297,
  3139077666689189071761889629123160040782524124179403603969,
  3139077666689367478404037415574077720391837581158908133377,
  3138790323775276716580095145995894223722364438344267759620,
  3138790323775455125263952711100702776082263911975757316100,
  3138981885717907254113153203839306474978444874337187233794,
  3138981885717929555198634101304158311645828074016189087745,
  3138886103285257604965850088664943122271304284549002067969,
  3138981885717884953367959865513023474087800474997033762818,
  3138981885717907254453435570681016775927555144179706396673,
  3138981885718041059605191488261739290349588761602265677825,
  3138790323775299018346145969678707266751409696542952751105,
  3138790323775455124583382784803510989299357491420213837826,
  3138886103285235304220641173448085725823594189824012222465,
  3138981884256361015291858416686194687764711245144601624577,
  3138981885717884953367965057809882008896982261415358529538,
  3138981885718041059945479047558764451154856237128202027010,
  3138981887179564998021575304088731075835963760015841656834,
  3139077666689233673252281498072584577391441453356039700481,
  3138790323775276717260665072134629685439848695556714299394,
  3138886104746580834974024909606029581472821447344481599490,
  3138981885718041059605191488340967452882299843273814081537,
  3139077668150690708752515372781993107395772148562855755778,
  3139077671073671681648275577882631591401012725184704315396,
  3139077671073894692503074168571252143812369160819636994052,
  3138981885718018758859992957638598963557135727869934338049,
  3138981887179386590698862783716708306804083494648671338498,
  3138981887179564998021580496385590819607858930694326812674,
  3139077671073649380562794680338551592219365187912158445572,
  3139077671073916993588555066115330934049750057910026928132,
  3138886103285190702730244112201802654387048330151046840321,
  3138981884256383316037056947309338641353070711267391733762,
  3138981884256383316037062139606197176180699241763720953858,
  3138981884256561723359769467681361410384950976634562052098,
  3138981885718063360350390018884879617142041795334597017601,
  3138981885718063360690672385885046243101233996286199627778,
  3138981887179542697616659140386529212506885333719573495810,
  3139077668150869116075222700698701016571495208246608953346,
  3138886103285235304560923540369020562472615620791612178434,
  3138886104746580834974030101902884489504543545450352050178,
  3138886104746580835314312468823825370838004689172722581506,
  3138981885717907254113158396136165009806073404833516453890,
  3138981885718041059945473855261904707401407810527721390082,
  3138981887179408891444061314419078005036620762078697979906,
  3138981887179542697276376773386362586529246388689966366721,
  3139077668150824514244543272610710062074372359095436083201,
  3138886103285146100559282317034415702453755558194567086081,
  3138886103285235304560928732665881515170330687574248751106,
  3138981884256584024104967998225271156793053136487041957889,
  3138981885717884953708247424730820472360356868851421708289,
  3138981885717929555198634101383386474141645667531728519169,
  3138981885718041059945473855261905916327227706631872806914,
  3138981887179408891444056122042991307694727893988824743937,
  3139077668150735310583184416197041247630353623570142363649,
  3139077668150846815330024170075560689779042174514277613569,
  3138886104746603136059505807070881418140204647023483453441,
  3138886104746603136399793366367902952131118946080956579842,
  3138886104746736941891826458572709022003251816911712976897,
  3138886104746759242977307356116784185444726281611644207106,
  3138886106208082471964645460888775950762623347716065034243,
  3138886106208260880648497833617497805780629953257681420291,
  3138981885717907254113158396136165009787626660755511934977,
  3138981885717929555198634101304158311627381329938184568832,
  3138981885718041059945473855182677753794516624960324337665,
  3138981887179386590698857591419850980920721604334498054146,
  3138981887179408891103773755122052844249800030630766084098,
  3138981887179542697276376773386362586529246388689966432258,
  3139077669612214646488324070014935780234325580184719360002,
  3138502976476904052597405996326177251599371782555951202306,
  3138886104746759242637030181492709092549153277244525019138]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch1 : batch1.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch2 : List ℕ := [
  3138981885717907254113158396136163800880253508729365037058,
  3138981885717907254453440763057103473251001268191575113729,
  3138981885717996458114794427015458636764682694137602998273,
  3139077669612348453001209455279412148491410883273526771714,
  3138790322313797380674955492177998482174125841547534696449,
  3138886103285101498728608081243282073821547855279563177985,
  3138886103285235304560923540289794817828437819484375580673,
  3138981885717884953367959865513023474069353730919029243905,
  3138981885717907254113158396136162591917540124469204582402,
  3138981885717951855943827439709669475032290066871881924609,
  3138981885718041059945473855261903498438694426267560935426,
  3138981885718063360690672385805818080586969658692655611905,
  3138981887179408891444061314339849842522356424485154029569,
  3138981887179542697276376773386362586529246388689966432257,
  3139077668150713009497708711029047945772152210309465210881,
  3138790320852295743684334940895252112884323941175951327233,
  3138790320852340345174732002141532766469230008640613744641,
  3138886103285079197983404358244056258631468593639514734594,
  3138886104746580834974030101902888116300449977840810885123,
  3138886104746580835314312468823827788689644481381025480706,
  3138886104746736941551544091651766931743970777085191094274,
  3138886104746759242977312548492874509582525582091976212483,
  3138981887179386590698862783716705888933996958362363985922,
  3138981887179564998021575304088728657965877223729534304258,
  3138407195505733740376084443435666495984518337298354634754,
  3138502976476993256939339971254668225121214387461569150978,
  3138886103285101498728608081243279655951461318993255825409,
  3138886103285101498728608081243279655951461318993255825410,
  3138886103285101499068885255788135048868849490729904603137,
  3138886104746759242637024989195848139869884954539892899842,
  3138886106208082472645215387027510203554287708824360157186,
  3138981884256561723359774659978219945212579507130891272194,
  3138981885717884953367954673216162521390085408214397124609,
  3138790322313931186507276143679826086037173011435764219905,
  3138886103285101498728602888946423538993919324783233957890,
  3138886103285213003475442642824942981179501363883378114561,
  3138886103285213003815725009745880235680162587059280969731,
  3138981885718018758859992957638598963557135727869934338048,
  3138981885718063360690672385805815662735329866484352712705,
  3138981887179386590698867976092795004145976362738544574467,
  3138790320852384947345688605012061183574894250100764278785,
  3138790322313775080270039328475795409900780775069110730753,
  3138790322313819681760436389722076063485686842533773148161,
  3138790322313908885421790053838886343102077047562737647617,
  3138790323775299017665576043539973013959745335434657628163,
  3138790323775432824178466621180536079558723506613338210307,
  3138886103285079198323686725164993513150576560893421977601,
  3138886103285123800154376538005155444479845354016038289410,
  3138886103285213003135165468200860634673668750657336999938,
  3138886104746625437144986704614960208396032288191877906433,
  3138886104746736941891826458493477232693081046927710322689,
  3138886106208082471964645460888777159706889987898220969987,
  3138886106208260880648497833617499014724896593439837356035,
  3138981884256383316377344506527135639625627105121779613697,
  3138981884256427917867731183100472269985278414182395510785,
  3138981884256517121529084847217282549601668619211360010241,
  3138981885717884953367959865513023474087800474997033828354,
  3138981885717929555198634101304157102720008177912037605377,
  3138981887179564998021575304088731075835963760015841722371,
  3138790320852429548836096050852061324666697170766388232193,
  3138886103285235304220646365744944260651222720320341508097,
  3138886103285257605646409630209961514351978224846794620930,
  3138886104746603135719223440229171117209541121258968743938,
  3138886104746603136399788174071046835173576951870934646786,
  3138886104746736942232108825493647485466626424347776155650,
  3138981885717884953027682690968171707966318735650843820034,
  3138981885718063360690677578181904777947309270860533366786,
  3138981887179364289613387078548716213908595465648154705923,
  3138981888640910528434676673325737676984529794360408178690,
  3138981888641044334947562058590214045241615097449215590402,
  3138886103285079198323697109837938745301651215401619849217,
  3138886103285235304560923540289792399958351283198068228097,
  3138886103285257604965839703991997890083336141884795158529,
  3138886103285257605306132455665110957174763125682760613890,
  3138886104746580834974030101902888116300449977840810885122,
  3138886104746714640806345561028629022840051023717171625985,
  3138886104746736941891831650869566347886613707225886326786,
  3138981884256539421934006203137115994169931134514564857856,
  3138981888640910528434681865701825583270689302632437350403,
  3138981888641044334947562058590215254185881737631371591683,
  3139077668150891417160703598322005551453053906644235419650,
  3139077669612192345402848364846942478394570911002046726147,
  3139077669612370754086690352823490938728791780363916771331,
  3138407195505555333053361538469926657297381010938525876226,
  3138790320852273442598854043351173322646943044085561458690,
  3138790320852295743684334940895252112884323941175951261697,
  3138790322313819681420159215256450042008382904494819868674,
  3138790322313908885762077612977452760990282567537274355714,
  3138790322313953486912197499678886484193879968228361601025,
  3138790322313953487933044600520931246005641280156241985539,
  3138886104746625437144986704694189579817669777811568754689,
  3138886106208260879967927907399532972586167974191530475522,
  3138981885717884953708242232433959519662641802068785070081,
  3138981885718018758859987765420967382336398382941002104833,
  3138981887179564998702140037930608002744266230809963495427,
  3138981887179587299107061393929669609845239827784716877827]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch2 : batch2.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch3 : List ℕ := [
  3139077665227843539987653599826314097419726920338876039168,
  3139077666689166770676419116252025273770397985493060255746,
  3139077666689189071421607262202221577337596260821345009666,
  3138407195505533031967880640925847867060000113848135942146,
  3138790320852340345174732002141532766469230008640613810177,
  3138790320852451849921582140692999858675973238535263387650,
  3138790322313775079929756961554858155381672807815203487746,
  3138790323775343619836532646331273268532698495223259561985,
  3138886104746603136399788174071048044099396847975086063617,
  3138886104746714640806345560949400860307339942045623222273,
  3138886104746736941891826458572707813058985176729557041154,
  3138886104746759242977317740789733044410154112588305432579,
  3138981884256405617462815019398270406637753243808122961920,
  3138981884256427917527448816258761969036168144339876347905,
  3138981884256517121869372406355851385359960675472204005377,
  3138981884256561723019487100681194784407312031604954923009,
  3138981887179386590698862783795936469318347832242215288834,
  3139077666689389779489518313118154092777578686040995233793,
  3139077668150668407667034475237913108214124611290309885954,
  3138215632101378556699013885849495360835452782519660150787,
  3138215632101690769854047057564889408701851542587972091907,
  3138790320852429548836090858555202789839068640270058946561,
  3138790320852451849921582140772228021190237576128807337986,
  3138790322313953487252479866599826156564627727690571677697,
  3138790322313953487252479866679054319097338809362120146946,
  3138790323775299018346151162054792755149035924450670051330,
  3138886103285101498728602888946423538993919324783233957889,
  3138886103285235304560928732586653352656066349980704800769,
  3138886103285257605646404437913099352709996517882002112514,
  3138886104746603136059510999446964488686191082722897920001,
  3138981884256405617122543037150277175343900034958262304769,
  3138981885717884953367954673216164939260171944500704542722,
  3138981885718063361030954752805984706564608603722262740994,
  3138981887179564998021575304009502913321699422422297706498,
  3139077668150668407667029282861823993002145206914129297410,
  3138407195505733740376079251138807961138443062724020830209,
  3138407195505756041461565340979746495166165874570900504578,
  3138790320852273442598854043430401485161207381679105409026,
  3138790322313775079929756961554858155363226063737198968833,
  3138790322313775079929756961634086317877490401330742984706,
  3138790322313775080270039328475795409900780775069110665217,
  3138790323775321318751056941084051804197126232525047496706,
  3138790323775410523092980531260369383035183101250919104514,
  3138886103285079197643121991402344748756538427692844023810,
  3138886103285146100559282317034415702453755558194567020545,
  3138886103285190702730238919904944119559419799654717554689,
  3138886103285213003815725009745882653550249123345588256770,
  3138886104746603136399793366367906578927025378471415349249,
  3138886104746714640806345560949402069233159838149774573569,
  3138886104746736941551544091572542396025612871882105847809,
  3138886104746736941551544091572542396025612871882105913345,
  3138886104746736941891826458572707813077431920807561560066,
  3138886104746759242296742622195681513892246009510285836289,
  3138981884256539422274288570058054457614858997872623648769,
  3138981885718018758859992957717827126071400065463478288385,
  3138981885718063360350390018884877199271955259048289599489,
  3138981885718063361030954752726756544050344266128718856194,
  3138981887179408891444056122042991307694727893988824743938,
  3138981887179408891444066506715936539882696036653031784451,
  3138981887179408891784338488963929771158102501424887922690,
  3139077665227709735516462416087468509887549029632434143232,
  3139077666689166770676408731579077623749236794698554900481,
  3139077668150757611328377754602552411016815616425835200513,
  3139077668150802213499344741908341572749208243691556274177,
  3139077669612415355577087414069769174425164567464267513859,
  3139173444737534516984415809789833132221225665931336187904,
  3139173444737623719965215124579255392070306123565293338624,
  3138790320852384947345693797308919718402522780597093564417,
  3138790323775388222007499633637062430265091122488980635649,
  3138886103285123799473806611866422400614000889011894452226,
  3138886104746580834974035294278974813660789590008688574467,
  3138886104746603136059505807150108371710202344434871533570,
  3138886104746603136059505807150108371728649088512875986946,
  3138886104746714641146627927949567486284978887075230351362,
  3138886104746736941551544091651769349614057313371498381314,
  3138981884256383316037051755012477688655355644484755030017,
  3138981885717884953027677498592085010624425867560970584066,
  3138981885718063360690677578181904777947309270860533301250,
  3138981885718063361030954752805982288694522067435955453955,
  3138981887179386590358580416795771052284975527394764095490,
  3138981887179520396531178242842450422269504436629183561730,
  3138981887179542697276376773465590749061957470361514967043,
  3139077665227687434430981518543389719650168132542044274689,
  3139077666689389779489518313118156510629218478249298198530,
  3139077668150668407326752108316974644769196747932251226115,
  3139077668150846815330024170154788852293306512107821563906,
  3139077668150891417500985965242946432786515050366606016515,
  3138407195505555333053361538390698494764669929266977341441,
  3138790322313819681760431197504448109005515697761286193153,
  3138886104746736941551544091651769349614057313371498381313,
  3138886104746759242977307356116787812259079458080107560963,
  3138886104746759242977312548413646347068261244498432262146,
  3138886106208082472304927827809714414207551211074123694082,
  3138886106208260880308215466617331179802991008228074291202,
  3138981884256584024104967998225271156793053136487041892352,
  3138981887179386590698867976092792586275889826452237221891]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch3 : batch3.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch4 : List ℕ := [
  3138981887179431192189254652666132843431447567903311953922,
  3138981887179542696936094406544652285598582862925451657218,
  3138981887179542697276376773465590749043510726283510317058,
  3139077665227865841073139689746480793943267325701295144961,
  3139077666689233673592563864914294878340551723198558928896,
  3139077669612147743912456495897515523897120301461098758147,
  3138790322313797381015237859098936945619053704905593421825,
  3138790322313908885421795246056519133248634288595821232129,
  3138790322313931186847558510600764549482100874793822879746,
  3138790322313953486912192307382027949366251437732032315393,
  3138790323775299018346140777381849940849601062150774882305,
  3138886103285213003475437450528084446351872833387048828929,
  3138886103285213003815725009745881444624429227241436839938,
  3138886103285235304560923540369020562472615620791612243970,
  3138886104746580834974024909606029581472821447344481665027,
  3138886104746603136059526576495996418197605349398973677572,
  3138886104746625436804709530070108442274550548845687963650,
  3138886104746736941891826458493479650544720839136013090817,
  3138886104746736941891826458572705395207345384521254469636,
  3138886104746759243317594915413814181990166829710195261443,
  3138886106208238579222729376776392645793714940459199201282,
  3138981884256361015291853224310107990422818377054728388608,
  3138981885717929555198634101304158311627381329938184568833,
  3139077666689322876573357987406858603362003650336186859520,
  3139077666689367478744324974871102881197105056684844548098,
  3139077668150891417160703598242779806808876105336998887426,
  3138407196967257678452185892262492864419074286786474901505,
  3138886103285101498728608081322507818465725656586799775746,
  3138886103285123799814083786411274166735482628358084329473,
  3138886103285123799814083786411274166735482628358084395009,
  3138886104746603135719228632526028443092903011573142093826,
  3138981884256383316377344506527133221773987312913476780033,
  3138981884256405616782250285635620433317895214503393656833,
  3138981887179386590358580416795769843359155631290612678658,
  3138981887179564998361857671009670748225158263556056252418,
  3138981887179564998361862863385752609826878059073314717698,
  3138407195505533031967880640925847867060000113848135876609,
  3138407195505756041121277781682721334342451654966959570944,
  3138407196967034669639065925971243000706946659264288227329,
  3138502976476881751852207465703036924806918748823619862530,
  3138790322313931186166998969055746157401426934496030326785,
  3138790323775432823497896694883341874905730549771487444994,
  3138790323775432823497896694883344292775817086057794666497,
  3138886103285101498728602888867196585423921627371845877761,
  3138886103285123799473806611866423609539820785116045869058,
  3138886103285123799473822188915453121181148515505814274052,
  3138886104746580834974035294278971186846436413540225286147,
  3138886104746603136059505807150105953858562552226568634369,
  3138886104746625437144986704614960208377585544113873387521,
  3138886104746736941891826458493477232693081046927710257153,
  3138886104746759242977307356116784185444726281611644272643,
  3138886106208104773390413917650651739272560638660842848258,
  3138981884256383316037056947309336223482984174981084315649,
  3138981884256383316377339314230277104797998574625450328065,
  3138981884256405616782255477932480177071343641103874359298,
  3138981884256517121188807672513975667377478100782233583616,
  3138981884256561723359769467602130830000600102754710618113,
  3138981887179386590358575224419679519202909586732276219906,
  3138981887179386590698862783716709515748350134830827274242,
  3138981887179564998361857671009669539299338367451904835586,
  3139077666689367478744319782574244346369476526188515262466,
  3139077666689389779149235946197218047184290614891239473153,
  3139077668150713009497703518732189410944523679813135925249,
  3139077668150713009497708711029047945772152210309465210882,
  3139173449122039428636831812886239350880149409394453544961,
  3138407195505533032308163007767558167972216895534646067200,
  3138407195505555333053361538390698494783116673344981925890,
  3138407195505577634138842435934777285020497570435371859970,
  3138407195505711439290603545970814659317135137619352715266,
  3138407195505756041461560148603659797824273006481027268609,
  3138502976476904052937688363326341459688477447221246328833,
  3138790323775254416175184174590550895202467798466324430851,
  3138886103285123799473811804242507889011627116919611752451,
  3138886103285235304220641173368857563290883108152463753216,
  3138886103285235304560923540369024189286968797260075401217,
  3138886104746580834633742542685092326972160224168578875395,
  3138886104746580834974030101982112652018807883043896000514,
  3138886104746603136059505807150108371710202344434871468033,
  3138886104746625437144991896991046905719478412203746623489,
  3138886104746736941551549283948625466571599307581520445443,
  3138886104746736941891826458572705395207345384521254338563,
  3138981885717907254113153203839302848164091697868723945474,
  3138981885718041059945479047558760824340503060659738738690,
  3138981887179564998021575304088728657965877223729534369795,
  3139077665227910442903813925537609586835301956043684478977,
  3139077666689189071421607262202221577337596260821344944130,
  3139077668150690708752510180405906410053879280472982519809,
  3139077668150846815330024170075560689779042174514277548033,
  3138407195505733740376084443514894658498782674891898585090,
  3138790322313931186166993776758887622555351659921696522241,
  3138790322313953487252485058896684691392256258186900963330,
  3138886103285056896897928653076062956791713924456842035202,
  3138886103285079197643127183699203283584166958189173309442,
  3138886103285101498728613273540138190779089849489585111042,
  3138886103285213003815725009745880235680162587059281100804,
  3138886104746603136399798558743989649473011814170829881347]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch4 : batch4.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch5 : List ℕ := [
  3138886104746736942232108825493646276522359784165620285442,
  3138886104746759242977307356037556022930461944018100256770,
  3138981884256539422614570937058221083592497942902230712322,
  3138981884256561723019487100681192366555672239396652089345,
  3138981885717862652622761334889879520499441008874243719169,
  3138981885717907253772876029294453499931143238886845808642,
  3138981885718085661776153283349894452972710763574742646785,
  3138981887179386590018298049954059542410045361448093450243,
  3138981887179386590358580416795767425489069095004305326082,
  3138981887179564998021575304088732284780230400197997592578,
  3139077666689166771016696290796877039891879724839250198529,
  3139077666689211372166805792825363113055869190657827635202,
  3139077668150690708412222621188105784966969710150131351554,
  3139077668150869116075222700698701016571495208246608887809,
  3138407195505577633798560069093066984089834044670857347076,
  3138407195505711439630901489861556889777659674137947701252,
  3138502976477015557684533309580951226011858786801722556418,
  3138790322313797381015237859098935736693233808801441873921,
  3138790322313908885421795246056517924322814392491669880833,
  3138790322313931186166993776679659460041087322328152571904,
  3138790323775276717260659879837771150612220165060385013762,
  3138790323775321319091339308004991476567873991987257573377,
  3138886103285101499068885255788135048850402746651900018688,
  3138886103285235304560923540289792399958351283198068228098,
  3138886103285257605306127263289023050888603617410731507714,
  3138886103285279906391608160833103050070251154683277377538,
  3138886104746603136059505807150108371710202344434871468034,
  3138886104746603136059516191823051186028083950812771155971,
  3138886106208104773390408725353793204444932108164513562625,
  3138981884256561723359769467602130830000600102754710683649,
  3138981885717884953027682690968169290096232199364536467459,
  3138981887179386590358580416795766216544802454822149521411,
  3138981887179564998361857671009667121429251831165597483010,
  3139077665227642832600312475049109790123862631628759400449,
  3139077668150668407667039667534771643060199885864643690499,
  3139077668150735310583184416197035202927467166737367400451,
  3139077668150891417160703598322007969341587187008547422211,
  3138407195505577633798560069013838821575569707077313265666,
  3138790323775276716580095145995894223722364438344267694083,
  3138790323775455125263947518724616078740371043885884080131,
  3138790323775477425668868874723677685822897896782632943619,
  3138886101823577560992783806961308680415846797163779817473,
  3138886103285079197643127183699199656769813781720709955586,
  3138886104746714640806350753325483930834879633667033300996,
  3138981884256561723019487100681194784407312031604954857473,
  3138981885718018758859992957717827126089846809541482872834,
  3138981885718041060285756222103615008332071336292236099586,
  3138981885718063360350390018884877199271955259048289665025,
  3138981887179386590358580416874998005854973224806152110082,
  3138981887179408891103778947498137123703159618356327448579,
  3138981887179564998361868055682611144654506589569644068867,
  3138981887179587299107056201632807448203258120819924172802,
  3139077666689166770676413923875936158576865325194884186113,
  3139077666689166770676413923875938576428505117403187019778,
  3139077666689345177999121251951104019577023492456183988226,
  3139077668150824514584825639531648525519300222453494743042,
  3139077671073693982733751283050627311129300674731688820739,
  3139077671073872391417593271027175771463521544093558865923,
  3139173449122128632298190669299908165324168144919747264513,
  3139173450583451861966103892586713627146916087285409939459,
  3138215629178397582101836653926529351515142135476109279237,
  3138215629178665195127612616831568785371205609743597273093,
  3138407195505510730882399743381769076822619216757746073603,
  3138502976476993256599047219581553949103967507559452147713,
  3138790322313775079249192227792209390987634674614625599491,
  3138790323775455124583382784803510989299357491420213772290,
  3138886103285123799473816996539366423839255647415941038083,
  3138886104746580834974035294278971186846436413540225351683,
  3138886104746580835654594835744762625338665912348625305601,
  3138886104746580835654594835744765043208752448634932658177,
  3138886104746603136399793366367902952131118946080956579841,
  3138886104746625436804714722446191512802090240467097911298,
  3138886104746625437145002281743216673588910971915029872644,
  3138886104746714640806345560949400860307339942045623156736,
  3138886106208104773050126358432854741000004244806454902786,
  3138886106208238579563011743697331109257089547895262314498,
  3138981884256383316377334121854191616400372346717733158913,
  3138981884256539422614570936978991712152413709204535279617,
  3138981885718085661776153283429122615468528357090282078209,
  3138981887179386590358585609171856540682601755302481395715,
  3138981887179542697616659140386526794618352053355261689859,
  3138981887179564998361857670930441376766627285780356366338,
  3139077663766163496695172821231217675371530467222485237760,
  3139077663766386504147147742868909918269903224073896624128,
  3139077668150668407667024090485737295660252338824256061441,
  3139077668150668407667034475237910690344038075004002533379,
  3139077668150735310242902049355330946681243353727623135234,
  3139077668150869116075222700777929179104206289918157357058,
  3139077669612147743912456495897517941785653581825410629635,
  3139173450583719473630734810758967277674960353288578695171,
  3139173453506455135947344995231433319259624097283955851269,
  3139173453506722748973110573384299358431901835371697504261,
  3138407194044232103385469084529006824055056049094648954883,
  3138407195505711439630891105188611657608138275551745179650,
  3138407195505778342547051430899913191689706279933319610371,
  3138790320852429549176378417772999788130071778202451410946]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch5 : batch5.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch6 : List ℕ := [
  3138790322313775080270039328475796618826600671173262147585,
  3138790322313819681760436389722077272393059994559920111617,
  3138790322313819681760436389722077272411506738637924630529,
  3138790322313819681760436389801305434907324332153464061953,
  3138790322313908885421795246135746086837078730085213831169,
  3138790322313908885421795246135746086855525474163218350081,
  3138790323775410522752698164339430919571808493814855991298,
  3138886103285123799814088978787362073003195392552109047810,
  3138886103285213003475442642824944190105321259987529596930,
  3138886103285213003815725009745880235680162587059281035267,
  3138886103285279906051330986209024330360324973847694835713,
  3138886104746580835314307276447741091347751613291152244737,
  3138886104746603136059516191823051186028083950812771155970,
  3138886104746603136399788173991818672659312614277390696449,
  3138886104746625437144986704614960208377585544113873387520,
  3138886104746647737890180043020471371782494281047570743297,
  3138886104746692340061147030326260533514886908313291816961,
  3138886104746736941551544091572538769229706439491647143937,
  3138886104746736941551544091572541187099792975777954496513,
  3138886104746736941891826458493477232693081046927710388226,
  3138886104746759242637030181492709092549153277244524953601,
  3138886104746759242977312548413642720272354812107973558275,
  3138886106208238579222729376697164483279450602865655185409,
  3138981884256427918208013550021411942356026173644605652992,
  3138981885717929554858356926759301709784173262097384505346,
  3138981885717929555198639293680245008987720942106062323714,
  3138981885718085661435870916428955989527782900216684052481,
  3138981885718085661776153283429122615468528357090282143746,
  3138981887179364289613376693875767354924720890593488830466,
  3139077666689322877253922721327962483858750562619701231617,
  3139077668150846814989741803154622226334114311156218953729,
  3139077669612393054491606516525692802057870206660184932355,
  3139077671073738584904707885762700612150702881186907324418,
  3139077671073827789246631475939018190988759749912778932226,
  3138407195505555333053361538469926657297381010938525941763,
  3138790322313797380334673125336288181225015571705015468034,
  3138790322313931186166988584462027878820349977399220338689,
  3138790322313931186507281335976684620846354797854088986625,
  3138790322313953487252485058896684691392256258186900963329,
  3138790322313975788337965956519992853106614877130995302402,
  3138790323775321319091344500301848802469682626379435442178,
  3138790323775410522752698164260203965983364052325463392257,
  3138790323775477425668868874723677685822897896782632878082,
  3138886103285056897238205827620915931820568815829178941441,
  3138886103285079198323686725164993513150576560893421846529,
  3138886103285101499409167622709072303387957457983811780608,
  3138886103285213003475442642745716027572610178315981062144,
  3138886103285235304560923540369020562472615620791612309507,
  3138886103285257604965839704071226052616047223556343496705,
  3138886103285279905711048619288084657989577214385484759041,
  3138886104746603136059521384199137883369976818902644457476,
  3138886104746714640806345561028629022821604279639167107073,
  3138886104746736941891831650869563930034973915017583689732,
  3138886106208283181393701556537497876326531413590493396995,
  3138981885717929554858351734383215012442280394007511269378,
  3138981885717929554858351734462446801770897908069518442498,
  3138981885718018758860003342390767522500748391477066104834,
  3138981885718018759200280517014847451136494468416799997954,
  3138981885718041059945473855261905916327227706631872741378,
  3138981887179408891444066506715932913068342860184568627204,
  3138981887179542697276387158138532354417125692479254200324,
  3139077665227665133685793372593192207157149961109608103937,
  3139077666689389779489518313118154092777578686040995299329,
  3139077668150690708412222621108877622452705372556587401218,
  3139077669612170044657655026520659477503926511661893320707,
  3139173447660448587984862789941991517164121541000556806146,
  3139173447660448587984862789941992726108388181182712676353,
  3139173447660470888730071705238078285051915869423242018819,
  3139173450583451861966103892586712418221096191181258588163,
  3139173450583474163051595174803737649572265127040006979588,
  3138215632101668468428288985396728271940191288193536327682,
  3138407194044276705216148512696228358954976516203677515779,
  3138407195505733740376089635811753193326411205388227870723,
  3138790322313752778844276064010779365144291910724813619202,
  3138790322313752778844276064010779365144291910724813684739,
  3138790322313775079929756961634086317877490401330742919170,
  3138790322313797380674955492177998482174125841547534761985,
  3138790322313797381015237859098936945600606960827588837377,
  3138790322313931186507276143679826086018726267357759766530,
  3138790322313975788337971148896079550448507745220868538371,
  3138790323775432823838184254180369453581084561583731081218,
  3138886103285123799814083786411275375642855780384231292928,
  3138886103285235303880358806447917890920135348690253676544,
  3138886103285257604965839703991997890083336141884795092993,
  3138886103285257605306127263289024259814423513514882859009,
  3138886104746558534569113938200685044045551655440391372802,
  3138886104746759242296742622195682722818065905614437187585,
  3138886104746781544062798638333813043591801649860851302403,
  3138981884256517121529090039514141084429297149707689295873,
  3138981884256561723019497485354136389780926997800698544129,
  3138981885717862652282473775592854359694173533348307304449,
  3138981885717862652282478967968941057017619657360176021506,
  3138981885717884953367954673136934358857374326542848655361,
  3138981885717907254113153203839306474978444874337187168258,
  3138981885718018759200275324638764380608954776795390050305,
  3138981885718018759200275324638764380608954776795390050306]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch6 : batch6.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch7 : List ℕ := [
  3138981887179386590358585609171854122830961963094178562051,
  3138981887179386590698873168468879283617782694542110457859,
  3138981887179408891784343681260784679171377855452754051075,
  3138981887179542696936104791217593890953751085043190956035,
  3138981887179564998361857671009669539280891623373900382211,
  3139077666689189071761884436747074552384897896271686369281,
  3139077666689211372507082967370214879177350930004017643521,
  3139077666689345177658844077327024090959724159594454548481,
  3139077668150690708412227813484964319794598240646460571650,
  3139077668150690708752510180405906410072326024550987038722,
  3139077668150824514244558849659735946882900168938736680963,
  3139077669612170044997937393441597940948854375019951980547,
  3139077669612415355577087414069771592313697847828579385347,
  3139173447660716198288364240430492522819827505597637754881,
  3138311413072994888247971628878165022717306869065709748226,
  3138311414534206613509317080455219737929968075978003742721,
  3138407195505555333053361538390698494764669929266977538050,
  3138407196967190775876328702738792095625659349419824742402,
  3138790320852273442598854043351173322646943044085561393153,
  3138790322313797380674955492177998482155679097469530177537,
  3138790322313797380674960684554085179497571965559403413506,
  3138790322313797381015237859098936945600606960827588837376,
  3138790322313953486912197499678887693119699864332513017857,
  3138790322313953487252479866599826156564627727690571677698,
  3138790323775299018005858410460911477404673198792716288002,
  3138886103285079197983404358244056258613021849561510150145,
  3138886103285079198323691917541080210474022684905290563585,
  3138886103285101498728618465916224888120982717579458347011,
  3138886104746603136399793366367905370001205482367263932417,
  3138886104746603136399798558743989649473011814170829815810,
  3138886104746714641146627927870335696956361373013223178242,
  3138886104746736941551544091651766931743970777085191159810,
  3138886106208060171219446930265635623970170313983733825539,
  3138886106208082472645215387106738366068552046417904107522,
  3138981884256561723019497485354141225521100070373313249281,
  3138981885717862652282473775672082522208437870941851254785,
  3138981885717884953367965057809879591045342469207055695873,
  3138981885717884953708247424730818054490270332565114355713,
  3138981885717929554858351734383218639256633570475974492161,
  3138981885718063360690672385805815662735329866484352843777,
  3138981885718063360690672385885043825231147459999892144129,
  3138981887179431192529537019507843144380557837745831182337,
  3138981887179520396190895875921511958824576573271124901889,
  3139077665227865840732852130449454424212179954071207378944,
  3139077666689233673252281497993355205969803963736348786689,
  3139077666689367478404042607950165626677997089430937239553,
  3139077666689367478744319782495016183836765444516966793217,
  3139077666689389779489518313118156510629218478249298132994,
  3139077666689389779489518313197384673143482815842842083330,
  3139077668150869116415510259995727386302582579876696719362,
  3139077669612236947573804967559015779415973117457265229826,
  3139077669612393054831888883446631265521244814096248111107,
  3139173444737445314003621687297271825051413531002010894336,
  3139173444737712922945993670181245930460512251422236246016,
  3139173447660493189815537025812358144032319910003714785281,
  3139173447660671596457684812263275823641633366983219314689,
  3139173447660693897543170902183437684425000699773023911939,
  3139173447660716198288369432806578011217453733505355055106,
  3139173449122128632298190669220680002791457063248198795265,
  3139173450583697172545259105511745813339388090590366760964,
  3139173450583719473630740003055824603576768987680756563971,
  3138215632101400858124771957938424708231602034696079638530,
  3138407195505533031967885833222706401887628644344465424388,
  3138407195505555332713079171469760031319742065908918681601,
  3138407195505711439630891105188611657608138275551745179651,
  3138407195505733740376094828108611728135592991806552637442,
  3138407196967056970384264456594383327499399692996619501569,
  3138502976476904052597405996326177251599371782555951136770,
  3138694544265541138092941067082944607664402138976409976835,
  3138790320852295743344052574053541811953660415411436617730,
  3138790322313752778844276064010779365125845166646809100290,
  3138790322313797380334678317633146716052644102201344753666,
  3138790322313797380674960684554085179516018709637407932418,
  3138790322313975788337965956519992853088168133052990783490,
  3138790323775254416175178982214464197860574930376451194882,
  3138886103285101498728613273619366353293354187083129061378,
  3138886103285123799814088978787362073003195392552109047809,
  3138886104746625437144991896991043278923571979813287854082,
  3138886104746625437145012666416161905758432370501232328709,
  3138886104746714641146627927949563859470625710606767063042,
  3138886104746736941551544091572538769229706439491647209474,
  3138886106208082472304933020106572949035179741570452914178,
  3138886106208082472645220579403596900896180576914233393154,
  3138886106208104773390408725353793204444932108164513562626,
  3138886106208260879967927907320304810071903636597986525186,
  3138981884256383316037062139606194758310612705477413601281,
  3138981884256561723359769467602130830000600102754710814722,
  3138981885717862652282473775592854359675726789270302785537,
  3138981885717884953367965057889107753541160062722595192835,
  3138981885718063361030959945102844450336503774400747896834,
  3138981887179364289613387078548715004982775569544003223555,
  3138981887179564998021575304009500495451612886135990484995,
  3138981888640910528434681865701824374326422662450281414659,
  3138981888641044334947562058590214045241615097449215655939,
  3139077665227843540327935966826480723397365865368483168257,
  3139077665227888141818333027993533214449560851161597378561]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch7 : batch7.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch8 : List ℕ := [
  3139077666689189071421607262202221577319149516743340425217,
  3139077668150690708752510180405906410053879280472982519810,
  3139077668150891417160703598322005551453053906644235485187,
  3139077669612326151915728557735333358254029986183136837634,
  3139173449122039428636831812965467513375967002909992976385,
  3138407195505555333053361538469926657297381010938526007299,
  3138407195505577633798560069093066984089834044670857216003,
  3138407195505689138885687382189381006659439197261077381122,
  3138407195505733740376089635732525030793700123716679467010,
  3138407195505733740716361618059746424601817670160084008961,
  3138502976476926353682886893870253623985112887438038106113,
  3138694541342649369198832469989856215847543023537808965634,
  3138790320852273442939136410272111786091870907443620052993,
  3138790320852474150666785863692228091736139036461619314690,
  3138790322313931186507276143679826086018726267357759700993,
  3138790322313931186507276143679826086037173011435764285442,
  3138790323775455124583377592506648827657375784455421198338,
  3138886103285101498728602888946421121123832788496926539777,
  3138886103285123799814083786411275375642855780384231358465,
  3138886103285123800154376538005155444479845354016038223874,
  3138886103285213003475442642745716027591056922393985646593,
  3138886104746625436804709530070104815460197372377224675330,
  3138886104746714640806345561028625396025697847248708403202,
  3138886104746759242637024989195849348795704850644044316674,
  3138886104746759242977307356116787812240632714002103042051,
  3138886106208082472645220579403596900896180576914233393155,
  3138886106208238579222729376776392645793714940459199135746,
  3138981882794926280877126208708297878400902416987345879040,
  3138981882795015483857915138904003068594725813628644589568,
  3138981884256383316377349698823991756601615843409806065665,
  3138981885718018759200280516935619288622230130823256113154,
  3138981885718063360690677578181902360058775990496221560835,
  3138981887179587299107056201632809866091791401184236175363,
  3139077666689211372166805792825361904130049294553676218370,
  3139077668150713009837991077949986409235526817745528389633,
  3139077668150869116415505067698864015734780976807752728578,
  3139173444737467614748809833326693873262789607637532311552,
  3139173444737690622200805524151820255471676486474260578304,
  3138407194044053695382176253345303361117723383850825187331,
  3138407195505577633798560069013838821557122962999308746754,
  3138407195505577634138842435934777285002050826357367341057,
  3138407195505711439630885912812521333451892230993408655362,
  3138407195505756041461580918028778424677580141246976327684,
  3138407196967279979197389615182492934964975747119286878209,
  3138502976476993256939334778957809690293585856965239865346,
  3138694541342604767368147849367321029998838502771510050817,
  3138790320852251141853655512728032995854490010353230249986,
  3138790320852273442939136410272111786091870907443620118529,
  3138790320852451849581294581475202860384970100602870923265,
  3138790322313775079929756961554858155381672807815203487745,
  3138790322313975787997683589519826227110529188023383654401,
  3138790323775321318751056941084053013122946128629198913537,
  3138790325236912160764165816384991470289020832234468442115,
  3138886101823599861737982337584449007208299830896111026177,
  3138886101823755967634941978164399754708945990323030687745,
  3138886104746580835314312468823822952949471408808410775554,
  3138886104746580835314312468823826579763824585276873998338,
  3138886104746603135719223440229169908265274481076812808194,
  3138886104746603136399793366367902952131118946080956645378,
  3138886104746736941891831650869567556830880347408042328066,
  3138886104746736942232108825493646276522359784165620219906,
  3138886104746759242296742622195680304947979369328129769473,
  3138981884256361015291858416686198314560617677535060525058,
  3138981884256361015291863608983056849388246208031389745154,
  3138981884256383316377334121854191616400372346717733027841,
  3138981884256427917867731183100472269985278414182395576321,
  3138981884256584024104973190601361480930852436967374028802,
  3138981885717884953367965057809882008915429005493363048450,
  3138981887179564998021575304088728657965877223729534435331,
  3139077665227687434771269077761185508996904630292280737792,
  3139077665227709735176180049166530046442621166274375483393,
  3139077666689189071421602069905363042509967730325015724034,
  3139077666689233673252297074963154137226780820246266085378,
  3139077666689412080234716843741294419570031719773326573569,
  3139077668150869116075222700777929179085759545840152838146,
  3139077668150869116415505067698867642549134153276216082435,
  3139077669612170044997937393441595523078767838733644627971,
  3139077669612370754086690352823488520840258499999604899843,
  3139077669612393054491606516525690384187783670373877579779,
  3139077669612437656662568311613847964662545464554657316866,
  3138311413072682674412373723241665885428341300609732018178,
  3138311414534474223812839300289609998980450197565333602305,
  3138407194044009093551496825178084244087889453028103979011,
  3138407195505488430137206405055487284857794713521744084995,
  3138407195505711439290603545891582869988517623557345476609,
  3138407195505711439290603545891586496784424055947804246017,
  3138407195505733740376094828108611728154039735884557156355,
  3138407196967012369574432129189979600804349352248074338304,
  3138407196967279978516824881261387845523962194653616570368,
  3138694541342493262961590462409738842369257919081282174977,
  3138694541342627068113346380069689519324002618175389859841,
  3138694541342627068453628746990627982787377225611453038593,
  3138790320852384947345693797229691555888258443003549614080,
  3138790320852451849921576948396141323848344708038934102017,
  3138790322313775079929756961554858155381672807815203618819,
  3138790322313953487252479866599826156583074471768576196609]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch8 : batch8.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch9 : List ℕ := [
  3138790323775299018346145969678707266751409696542952751106,
  3138886103285079197643132376075286354111706649810583191555,
  3138886103285123799814083786411275375642855780384231292929,
  3138886103285213003135160275904002099846040220161007714306,
  3138886103285213003475447835121802724914503046405854298113,
  3138886103285235304560923540289792399958351283198068162561,
  3138886103285235304560923540289792399958351283198068293634,
  3138886104746580835654589643447904090511037381852296019969,
  3138886104746603136059510999446965697630457722905053855746,
  3138886104746603136059521384199136674407263434642483937284,
  3138886104746714640806345560949400860307339942045623091201,
  3138886104746736941891826458572709022021698560989717495809,
  3138886104746759242637024989195846930907171570279732510723,
  3138886104746759242637030181492709092549153277244524953602,
  3138886104746781543382228712115848210415786414872704876546,
  3138886106208260879967927907399532972586167974191530541059,
  3138886106208260880308210274320472644975362477731745071106,
  3138886106208260880308220658993417877144883876317947527171,
  3138981884256383316037067331982281455652505573567286837250,
  3138981884256427917527454008555620503863796674836205633537,
  3138981884256561723019487100760424155865843009380654678017,
  3138981884256561723359774659898991782698315169537347321857,
  3138981885717884953027672306295227684741063977246797299714,
  3138981885717907254113153203760078312464180536743643217921,
  3138981885717907254453435570681011940168935327529087303682,
  3138981885718085661776153283429122615486975101168286597121,
  3138981887179386590698873168389651121103518356948566507523,
  3138981887179408891103773755042824681735535693037222133761,
  3138981887179542696936094406465424123084318525331907772417,
  3139077665227843540327941159123339258224994395864812453889,
  3139077666689144469931215393252794622858592395358401495041,
  3139077666689233672911999131072416742506429356300285673473,
  3139077666689322876913635162110165485586194168765313286145,
  3139077666689345177658838884950937393599384547426576859137,
  3139077668150690708412233005861054643950844285204797095939,
  3139077668150869116415510260074950713076673844897625899010,
  3139077668150913718246184495866084341690434803734625419267,
  3139077669612393054491606516525690384187783670373877514242,
  3139173447660693897543165709807354613879014264073609314305,
  3139173450583541065967734731089924183614879173124095639553,
  3138311414534496524558027446239806302529201728815613837313,
  3138407194044209802299993379361013522215301379911976321027,
  3138407194044254404130667615152148359773328978931131645955,
  3138407195505577633798560069093063357275480868202393862146,
  3138407195505577634138842435934777285020497570435371991043,
  3138407195505599934543758599716204892993753798038876553218,
  3138407195505599934884040966557915193942864067881395781633,
  3138407195505689138545405015268442543214511333903018721281,
  3138407195505711439290613930643759891486656536205555236867,
  3138407195505711439630891105188611657589691531473740660738,
  3138407195505756041461570533355833192508058742660773740547,
  3138407196967056971064829190436260254389255419712736952320,
  3138407196967079271469745354138462117736780590087009566722,
  3138407196967235377026433012311963308915044865476980473856,
  3138502976476970955853848688958413622311514473827120807937,
  3138694541342470961876109564865660052131877021990892306434,
  3138790320852340345174732002141532766469230008640613810176,
  3138790320852451849581299773772061395212598631099200208897,
  3138790322313752779184558430931717828570773030004867760129,
  3138790322313797380334678317712374878566908439794888704002,
  3138790322313819681420164407553309785761831331095300571139,
  3138790322313931186847558510521536386967836537200278994946,
  3138790323775299018005858410381683314890408861199172272129,
  3138790323775321319091349692677935499811575494469308678147,
  3138790323775432823497896694962570037419994887365031460867,
  3138790323775455124583377592506648827657375784455421329411,
  3138886103285034596152724930076837141601634662816793526274,
  3138886103285056897578488194541853186358123527161090703361,
  3138886103285079197643127183699203283584166958189173243906,
  3138886103285213003135160275824777564127682314957922402304,
  3138886103285213003475442642824944190086874515909525012481,
  3138886103285235304560923540369020562472615620791612243971,
  3138886103285257605306127263289024259832870257592887377921,
  3138886103285302207136811883832332492074683592791789174786,
  3138886104746580834974035294278974813642342845930684055555,
  3138886104746603136059505807070881418158651391101487972353,
  3138886104746603136059516191823053603879723743021073989634,
  3138886104746625437144997089367129976247018103825156571139,
  3138886104746714640806345561028625396007251103170703949827,
  3138886104746759242637024989195849348795704850644044251138,
  3138981884256383316377334121854186780660199274145118453761,
  3138981884256517121529090039434914130822405964140292243456,
  3138981884256539421934006203137117203095751030618716274688,
  3138981884256584024104978382898220015758480967463703248898,
  3138981884256606324850166528848411483585506170219373166592,
  3138981885718041059605191488340967452863853099195809628161,
  3138981885718041059605201873013907849293201425209397379074,
  3138981885718041059945473855261905916327227706631872741377,
  3138981885718063360690672385885043825231147459999892209666,
  3138981885718063360690672385885046243119680740364204146690,
  3138981887179542697276381965762449283889586000857844121602,
  3138981887179542697616659140386529212506885333719573495809,
  3138981887179564998021575304009502913321699422422297706497,
  3139077665227665133345505813375392791014507030968912805889,
  3139077665227865841073144882043339328770895856197624430593,
  3139077666689166770676413923955166738942769454996730970114]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch9 : batch9.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch10 : List ℕ := [
  3139077666689233673252281497993350370229630891163734278145,
  3139077666689367478744324974871102881197105056684844482562,
  3139077666689389779149235946197218047184290614891239538689,
  3139077668150690708412227813484969155534771313219075342338,
  3139173447660537791305928894682554518126972901586806931456,
  3139173450583630269629093587503592998058897908649389359105,
  3138407195505533031967880640925847867060000113848136007683,
  3138407195505577634138842435934773658206144393966908571649,
  3138407195505577634138842436014005447534761908028915941379,
  3138407195505599934884040966557917611812950604167703199746,
  3138407195505711439290613930564531728972392198612011286531,
  3138407195505800643292249961523054727407979209769802366979,
  3138407196967213076621516848768216561688675218263648862210,
  3138407196967235377706987361639351328700801356949992210433,
  3138407196967257678452191084559351399246702817282804187137,
  3138694541342493262621308095488800378924330055723223580674,
  3138694542804039501102320515800198238374600238604826542083,
  3138790320852251141853655512728032995854490010353230184450,
  3138790322313797380674955492257226644669943435063074193410,
  3138790322313908885762077613056682132430366801234969788419,
  3138790322313953487252490251351999551266860207948322668547,
  3138790323775299018346156354351651289976664454946999336963,
  3138790323775321319091339308004990267642054095883106156545,
  3138790323775410522752698164260202757057544156221311975425,
  3138790323775410522752698164339430919571808493814856056835,
  3138790323775432823838179061883510918753456031087401795585,
  3138886101823711366144539724542027568060420726273884848129,
  3138886103285079197983404358244056258631468593639514669057,
  3138886103285079197983409550620138120233188389156773134337,
  3138886103285079197983409550620141747029094821547231969281,
  3138886103285213003815730202042738770507791117555610255363,
  3138886103285257605646404437913099352709996517882002178051,
  3138886103285257605646404437913102979524349694350465400834,
  3138886104746558533888544012061950791235440550254091730947,
  3138886104746580835314307276526969253862015950884696260610,
  3138886104746580835654589643447905299455304022034451955713,
  3138886104746625437144981512397329836064221351211088052225,
  3138886104746714641146627927949567486284978887075230285826,
  3138886104746759242296742622195681513892246009510285705217,
  3138886104746759242637030181492704256808980204671910313986,
  3138886106208104773390413917729879901786824976254386798594,
  3138981884256427917867731183100473478892651566208542474240,
  3138981884256517121869372406355851385359960675472204070913,
  3138981884256561723019487100681192366555672239396652154881,
  3138981885717884953708237040057872822320748933978911834113,
  3138981885717907254113158396136165009787626660755511934978,
  3138981885717929555538916468225096775090755937374247747585,
  3138981885718041059605196680637825987709928373770143367169,
  3138981887179564998361857671009667121429251831165597548547,
  3138981887179564998361868055682611144654506589569644003331,
  3138981888641088936437959119836494698808074420835873751043,
  3139077665227687434430981518543389719650168132542044340225,
  3139077665227709735176180049166530046442621166274375548929,
  3139077666689322876573373564376656325693160610741952544770,
  3139077668150646106581553577693830691162390537731456663555,
  3139077668150869116415510260074950713076673844897625964547,
  3139077669612170044997932201144740615065492484705778696195,
  3139077669612192345743125539391795453441872546452388151298,
  3139077669612393054491611708822552545829765377338670088195,
  3139173450583764075461414238926185185778974388007148421122,
  3139173452044953499297006810790398459881645851015052034051,
  3139173452045221110961637728962652110409690117018220789763,
  3138311413072771878414020138873130489219096533885262462981,
  3138311413072905684246345982671816627909772234269821206533,
  3138311414534206613509327465128166179025309370668357550081,
  3138311414534474223812828915616665975736748695083282628609,
  3138407194044031394636977722722163034325270350118493913091,
  3138407194044209802299988186984926824873408511822103085058,
  3138407194044276705216138128023283126785455117617474994178,
  3138407195505555333053366730766785192106562797356850708482,
  3138407195505577634138847628310860355548037262056781742081,
  3138407195505599934543763792013063427821382328535205773314,
  3138407195505689138545410207644531658426490738279199309826,
  3138407196967235377366710187015271400065055280010258317313,
  3138694541342493262621308095488800378924330055723223515137,
  3138694541342515563706783800815250005755719911936975011841,
  3138694544265541138433223434003883071109330002334468636675,
  3138790322313931186847558510600764549482100874793822945282,
  3138790323775276716920377512916832687167292301702326419459,
  3138790323775276717260670264510712755967388387178124181507,
  3138790323775321318751051748787194478295317598132869627905,
  3138790323775410523092980531181142429446738659761526571009,
  3138790323775432823497896694962571246364261527547187265538,
  3138790323775455124923665151724449452762732098856276951042,
  3138886101823555260247585276338168353623393763431448608769,
  3138886103285257605306122070992160889265068654523943452673,
  3138886104746603136059505807070880209214384750919332036609,
  3138886104746603136059521384119909720855712481309100441603,
  3138886104746714641146633120246422394298254241103096283138,
  3138886104746736941891826458493479650544720839136013156354,
  3138886104746736941891826458572705395207345384521254404099,
  3138886104746736941891826458572706604151612024703410208770,
  3138886104746736941891826458572707813077431920807561560065,
  3138886106208216279158095579995128036983744481416838283267,
  3138981884256405617462815019398271615563573139912274378752,
  3138981884256561723359769467602130830000600102754710749185]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch10 : batch10.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch11 : List ℕ := [
  3138981885717862652622756142593020985671812478377914433537,
  3138981885717884953708237040137100984835013271572455849985,
  3138981885717907254453440763057104682176821164295726530561,
  3138981885718041059605191488340968661808119739377965498369,
  3138981885718041059945473855261905916308780962553868288002,
  3138981885718063361030959945182067777092148295343672623106,
  3138981887179386590018303242330146239751938229537966686212,
  3138981887179386590698857591340619191592104090272490749953,
  3138981887179386590698862783716708306804083494648671338497,
  3138981887179542697616659140386530421451151973901729431554,
  3138981887179564998361857671009669539299338367451904901123,
  3138981888640865926944289996752399837699058589195640799235,
  3139077665227932743649012456160749913627754989776015622144,
  3139077666689166771016701483093735574719508255335579484161,
  3139077666689189071421612454499080112146778047239669710850,
  3139077666689233673592563864993516996188823092115336953858,
  3139077666689322876913650739000736254328906687681686437889,
  3139077666689322876913650739000736254328906687681686634498,
  3139077668150713009497713903405134643132491822477342965763,
  3139077668150824514584836024204587713004381908284926623747,
  3139077668150846815330029362451647387139381786682155302914,
  3139077669612370753746413178199412219037312343606338748418,
  3139173446199013853570109812776666613137344815456745324544,
  3139173447660470888730061320565136679678300903227498201089,
  3139173447660626994967287751016995170056727299518556700672,
  3138407194044098297212860873809382221901005741274027163652,
  3138407195505577633798560069013838821557122962999308615681,
  3138407195505577633798565261389921892103109398698723082242,
  3138407195505599934543758599716204892993753798038876618755,
  3138407195505599934884040966637143356438681661396935147521,
  3138407195505689138885682189892522471831810666764748161026,
  3138407195505711439290598353515496172646624755467472306177,
  3138407195505711439290608738267673194144763668115682000898,
  3138407195505711439630880720515666425420170132887538139137,
  3138407195505733740716366810435833121943710538249957244930,
  3138407196967012368893867395348102673914493625531957018625,
  3138407196967034669639065925971243000706946659264288292865,
  3138502975015380114181022180657641791159972203407467577347,
  3138790322313819681760441582098163969734952862649793347585,
  3138790322313908885421795246056517924322814392491669946369,
  3138790322313931186507281335976684620846354797854088986626,
  3138790322313931186847558510600764549482100874793822945283,
  3138790323775276716580100338371980921064257306434140995589,
  3138790323775276716920377512916832687167292301702326353922,
  3138790323775276717260659879837767523797866988591921659906,
  3138790323775410523092980531181142429446738659761526505473,
  3138790323775455125263952711100702776082263911975757381637,
  3138790326698324592732298043728771496291387498445588758531,
  3138790326698346893817778941272851495509928523874143666179,
  3138886103285101498728618465916223679195162821475306930178,
  3138886103285101499068890448164220537266475718637621837825,
  3138886103285123799473811804242507889011627116919611817987,
  3138886103285123800154366153332213839106230387820294471680,
  3138886103285235304220641173368856354365063212048312401921,
  3138886103285257605306127263209794888374339279817187557377,
  3138886104746603135719228632605256605607167349166686044163,
  3138886104746603136059516191823049977065370566552610701315,
  3138886104746736941891826458493479650544720839136013221890,
  3138886104746736941891826458572709022003251816911712976898,
  3138886104746759242977307356037556022930461944018100125697,
  3138886106208082472304927827809714414207551211074123759619,
  3138886106208193977392049948529945366249616672042933911553,
  3138886106208260879967927907320304810071903636597986590722,
  3138886106208283181053408804943612971767815511464076345346,
  3138981884256361015632135591231045244941926344308635762689,
  3138981884256383316037062139606197176180699241763720953857,
  3138981884256539422274293762434142363901018506144652689409,
  3138981884256561723359769467681358992514864440348254765058,
  3138981885717884953367959865513021056199267194632721891330,
  3138981885717884953367970250185968706238875129505231765506,
  3138981885717884953708242232354734983944283896865699889153,
  3138981885717907254113153203839306474959998130259182649345,
  3138981885717907254113158396136161382991720228365053165570,
  3138981885717929555198634101304158311627381329938184634369,
  3138981885718018758859998150014685660899028595959807574017,
  3138981885718063360350395211181735734099583789544618819585,
  3138981887179386590358575224498907681717173924325820235779,
  3138981887179386590358575224498912517457346996898434940931,
  3138981887179386590358590801547939611228588191001895993349,
  3138981887179386590698857591340617982647837450090334945282,
  3138981887179408891444056122042991307713174638066829328386,
  3138981887179408891784343681260788305985731031921217208321,
  3138981887179564998361868055682611144654506589569644199941,
  3138981887179564998361868055682615980394679662142258708483,
  3138981887179609600192537099176886238440639017910314106882,
  3139077663766208098185559497883783677152819265902792048640,
  3139077663766341902656750681622629264684997156609233944576,
  3139077666689189071761884436826301505954895593683074318337,
  3139077666689233673252291882666295602399152289749936799746,
  3139077666689322876913640354407024020413822699261642571777,
  3139077666689322876913650739000736254328906687681686568962,
  3139077666689367478404037415574077720391837581158908067841,
  3139077666689367478404042607870932628423559679264778649601,
  3139077666689367478744319782574244346351029782110510809090,
  3139077668150690708752515372702764944881507810969311805442,
  3139077668150713009497703518732189410962970423891140509698]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch11 : batch11.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch12 : List ℕ := [
  3139077668150891417160708790618868922020855509713179410434,
  3139077669612125442826965213680490292545951365602350366722,
  3139077669612192346083413098688819405302873381796168564738,
  3139077669612214646828606436935874243697700187620782538754,
  3139077669612348452660927088358473685028036275837463658498,
  3139077669612370753406125618902385849306224971976250982402,
  3139173450583407260135419272043404185979282855982356725762,
  3139173450583407260135419272043404185979282855982356791298,
  3138311414534184312764123742208166108479407910335545573377,
  3138407194044031394636977722722163034325270350118493782017,
  3138407194044075996467657150810153988840839943347671171074,
  3138407194044075996467657150889382151355104280941215055874,
  3138407194044209802299982994608840127531515643732229849090,
  3138407194044254404130657230399974965089543242751385174017,
  3138407195505555332713079171548988193852453147580467347460,
  3138407195505689138885692574565467704001332065350950617091,
  3138407195505711439630880720515662798624263700497079435266,
  3138407195505756041121277781682721334342451654966959570945,
  3138407196967056970724546823515321790944327556354678226945,
  3138502976476926353342604526949317578391824816288282411010,
  3138502976476970956194136248334668154575312927128757174274,
  3138502976476993256599047219581553949103967507559452082177,
  3138694541342649369198837662286714750675171554034138251266,
  3138694542804084104634416970868969416437862145052335243266,
  3138790322313752779184558430931717828589219774082872279042,
  3138790322313775079589474594633919691918298200379140308994,
  3138790322313819681760446774395020086710941600937819799553,
  3138790322313953487933044600520931246005641280156242051076,
  3138790323775276717260659879837771150612220165060385079298,
  3138790323775455124583387977100369524126986021916543057922,
  3138790323775455124923670344100536150104624966946150187011,
  3138790325236889860359244460385931072113867131363866542083,
  3138886103285101499068885255788135048850402746651900084225,
  3138886103285101499068900832837162142640090684833365655555,
  3138886103285123799473801419490335703272108020922021216257,
  3138886103285235304560923540289794817828437819484375515137,
  3138886103285257605306122070912932726750804316930399502337,
  3138886104746580834974019717309167419849286484457693478913,
  3138886104746603136059505807150109580654468984617027403778,
  3138886104746603136059510999446968115482097515113356754946,
  3138886104746603136059516191823053603879723743021073989635,
  3138886104746625436804704337773246280632568841880895455234,
  3138886104746736941551549283948625466571599307581520314370,
  3138886104746736941891826458572704186244632000261093949444,
  3138886104746759242637035373789567627376781807740854239234,
  3138886106208060171559734489483431413316906811733970288643,
  3138886106208060171559739681859518110658799679823843459075,
  3138886106208104773390424302402821507141993198372126031876,
  3138981884256383316037056947309338641353070711267391733761,
  3138981884256539422274288570058050830837399309560169463809,
  3138981884256561723359769467602133247870686639041018101761,
  3138981884256584023764696015977276716573380031533029818369,
  3138981885717907254453435570681016775927555144179706462209,
  3138981885718041059605191488261740499275408657706417094657,
  3138981885718041059605191488340963826067946666805350924290,
  3138981885718041059605196680637822360895575197301680209922,
  3138981885718063361030954752726756544050344266128718790658,
  3138981885718085661435870916508184152042047237810227937281,
  3138981887179341988527895796331687355743073353320942960642,
  3138981887179364289613376693875767354924720890593488896002,
  3138981887179386590018303242250918077237673891944422735875,
  3138981887179386590358575224498908890642993820429971521538,
  3138981887179408891103773755122054053194066670812922019842,
  3138981887179564998021585688761672681191131982133580824578,
  3138981887179587299107061393929665983030886651316253458434,
  3138981888640888227349200968157744375144775125177735544835,
  3138981888641066636033042956134292835478995994539605590019,
  3139077665227665133345511005672253743712222097751549444097,
  3139077665227687434090709536295392861560408491301724782593,
  3139077665227821239242455069203173770627273886606544764928,
  3139077665227888142158620587290554748458921894297074892801,
  3139077665227910442903813925537609586835301956043684347904,
  3139077666689166770336131557034228275497841591638672310274,
  3139077666689166770676413923875938576428505117403187019777,
  3139077666689389779489518313118156510629218478249298132993,
  3139077668150869116075222700777929179085759545840152903682,
  3139077669612125442826965213680490292545951365602350432258,
  3139077669612192345743135924064735849871220872465975902211,
  3139077669612214646828611629232732778506881974039107305474,
  3139077669612236947914087334479954242860900980815323889666,
  3139077669612348452660927088358473685046483019915468111874,
  3139173446199147658041300996515512200669522706163187220480,
  3139173449122039428977114179807177814325077272752512204801,
  3138407194044009093551496825178084244087889453028103847938,
  3138407194044075996467657150810153988840839943347671236611,
  3138407195505510730882399743381769076822619216757745942529,
  3138407195505533031967880640846619704527289032176587407361,
  3138407195505533031967885833301934564401892981938009112578,
  3138407195505555332713079171469760031319742065908918747138,
  3138407195505577633458277702092900358112195099641250021378,
  3138407195505689138205133033020451729790744661339465416706,
  3138407195505689138545399822892355845854171721735140966401,
  3138407195505733740716377195108778354131678680914164285444,
  3138407195505756041121298551028611798681494452139364614146,
  3138407195505756041461560148682887960320090599996566700033,
  3138407195505756041461580918028778424677580141246976262148]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch12 : batch12.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch13 : List ℕ := [
  3138502976476993256939345163630754922463107255551442386947,
  3138694541342448661471193401163458188784351851616619757569,
  3138694541342470961876109564865660052131877021990892371970,
  3138694541342627068453633939366714680129270093701326274562,
  3138694542804039501102320515800198238374600238604826542082,
  3138694545727087379296222807355567244421586010105163382787,
  3138790320852318044429533471518392439676776974908282601473,
  3138790320852407248090897520228919788948424240929905541121,
  3138790320852474150666780671316141394394246168371746078722,
  3138790322313775079249197420089067925815263205110954885123,
  3138790322313797380674950299960369318768134800670896390146,
  3138790322313975787997683589599054389643240269694932123650,
  3138790323775321319091339308004990267642054095883106156546,
  3138790323775432823497896694883341874905730549771487379457,
  3138790325236822955741677492366796964542661492714474995714,
  3138790328159915435766254019792528970643492456749506658308,
  3138886101823711366144539724542027568060420726273884913665,
  3138886101823733666889738255244399684163044529990218711041,
  3138886103285056896897923460699977468394087696549124800514,
  3138886103285079197983409550540909957718924051563229184001,
  3138886103285101499409188391975732187342649381276365586434,
  3138886103285123799473811804163279726497362779326067802114,
  3138886103285213003475447835121799098137043358093400244226,
  3138886103285213003815719817449021700852534056562951684098,
  3138886103285213003815725009745880235680162587059280969730,
  3138886103285235303880363998824002170391941680493819822082,
  3138886103285235304220646365744939424911049647747726999555,
  3138886103285235304220646365744944260632775976242336989185,
  3138886104746580834974024909606025954676915014954022764545,
  3138886104746603136059505807070881418140204647023483518977,
  3138886104746603136059505807150105953840115808148564180994,
  3138886104746603136059510999526195069052095212524744704002,
  3138886104746625436804704337694020536006837784651663245313,
  3138886104746625437144991896991046905737925156281751076866,
  3138886104746714641146622735652707742531530460474749583361,
  3138886104746736941891831650869563930034973915017583755269,
  3138886104746736941891831650869567556830880347408042262529,
  3138886104746736942232108825493646276522359784165620285443,
  3138886104746759242296742622195680304947979369328129900545,
  3138886104746759242637024989116617559485534080660041596929,
  3138886104746759242637024989195850557721524746748195667969,
  3138886104746759243317589723037726275704007321438166155267,
  3138886106208104773050126358432854741000004244806454968323,
  3138886106208238579222729376776389018979361763990736044036,
  3138886106208238579563016936073417806598982415985135550467,
  3138886106208260880308210274320472644975362477731745005570,
  3138981884256361015632135591231051289607919312985401884673,
  3138981884256383316037056947309338641353070711267391668225,
  3138981884256383316037067331903053293138241235973742886914,
  3138981884256405617122532652477333152118645276554215784449,
  3138981884256405617122537844853418640516271504461933019137,
  3138981884256405617122548229447132083394068877142137339905,
  3138981884256561723359769467602133247870686639041018036225,
  3138981884256561723359774659978216318416673074740432437249,
  3138981884256584023764696015977282761239373000209795940353,
  3138981884256584024104967998304499319307317474080585908225,
  3138981885717862652282473775672082522189991126863846735874,
  3138981885717907254453435570681017984853375040283857813505,
  3138981885718041059945473855182677753794516624960324272129,
  3138981885718041059945473855261902289512874530163409518594,
  3138981887179364289273094326954827682535526387053274365955,
  3138981887179386590358585609171856540701048499380485914627,
  3138981887179520396531178242842450422269504436629183561729,
  3138981887179564998702140037930608002744266230809963560964,
  3138981887179587299447348953226689934891887486660033937411,
  3139077665227888141818348604963332145724984451749518868481,
  3139077666689189071761894821420018575610152654675732889601,
  3139077666689211372166800600449276415713976322567954399233,
  3139077666689211372507082967370208834511357961327251587073,
  3139077666689211372507088159746301576500797054015886295041,
  3139077666689345177999121251951104019577023492456183922689,
  3139077666689389779489518313197384673143482815842842148866,
  3139077666689389779829800680039094974092593085685361311746,
  3139077668150690708412227813484967946608951417114923859970,
  3139077668150869116415505067698867642549134153276216016898,
  3139173447660426286899376700101051774229025577127530299394,
  3139173447660626994967287751016995170056727299518556700673,
  3139173447660738499373855522647514127356643264987922792450,
  3139173449121972525720687064223969746309995671688954871811,
  3139173450583518764882274602970956766602099057862728253445,
  3139173450583652570714584869720610975781360491571211436037,
  3139173450583719473630734810758966068749140457184427343875,
  3139173450583741774375943726055050418766848249320805072899,
  3139173452044975800042194956740592345560310845979024982019,
  3139173452045198810216449583012454597916671945585784553475,
  3138311413072727276583330326032964931075474564294182666242,
  3138311414534251215339996508622438854959802006800724951041,
  3138407194043986792466021119930863988678137086434043199490,
  3138407195505555333393643905311636958228044536703040585729,
  3138407195505689138545399822971584008386882803406689435649,
  3138407195505733740035802076514728032521143729862291456001,
  3138407195505756041461560148603659797824273006481027334146,
  3138407195505756041461575725731919889849951610750646976516,
  3138502976476881751511925098782098461361990885465561202690,
  3138502976476904052597405996326177251599371782555951267843,
  3138694545727020475018933013960513065449232960239496691715]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch13 : batch13.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch14 : List ℕ := [
  3138790320852474150666780671395369556908510505965290029058,
  3138790322313775079929756961554858155363226063737198903297,
  3138790322313908885421795246056515506471174600283367178241,
  3138790322313931186507286528273544364599803224454569623554,
  3138790322313953487592762233520764620028002335126634856450,
  3138790323775276716920382705213691221994920832198655639555,
  3138790323775343619155973104786253667526204658821315526658,
  3138790323775388222688059175261307775934209504276165787650,
  3138790323775410522752698164339430919571808493814855925762,
  3138790323775432823497896694962572455290081423651338616833,
  3138790323775432823497896694962572455290081423651338682370,
  3138790323775455124923665151803677615276996436449820966915,
  3138790325236822955741677492446025127056925830308018946051,
  3138790325236845256146593656148228199311824152708438392835,
  3138790325236845256827158389910876963724309029987020800002,
  3138790326698324593072580410649711168699028746063807938563,
  3138790326698413798435345909212756231604156440669830873091,
  3138886101823622162483191252880532148300187726928337469441,
  3138886103285079198323691917461852047959758347311746613249,
  3138886103285101498728602888946423538993919324783233892353,
  3138886103285101498728613273619365144367534290978977644546,
  3138886103285213003815725009745879026754342690955129487362,
  3138886103285279905711053811584943192817205744881814044673,
  3138886103285279906391613353209190956356410662955306483714,
  3138886104746580835654594835744761416412846016244473888769,
  3138886104746603136059526576575224580711869686992517693445,
  3138886104746736941891826458572704186244632000261093883907,
  3138886104746736942232114017790502393479901778375642218499,
  3138886104746759242977307356037556022930461944018100191233,
  3138886104746759242977312548413646347086707988576436715522,
  3138886106208238579222729376697164483279450602865655250946,
  3138886106208283181053413997319699669109708379553949581315,
  3138981884256427917867731183179701641406915903802086424577,
  3138981884256539422614570936978990503208147069022379409409,
  3138981884256561723019487100681192366555672239396652023809,
  3138981884256561723359774659978221154138399403235042623489,
  3138981884256584023764696015977276716573380031533029883905,
  3138981885717907254113158396136161382991720228365053296643,
  3138981885717907254453435570681011940168935327529087434755,
  3138981885718041059605207065310766384120829955705726664706,
  3138981885718041059945479047558760824340503060659738804226,
  3138981885718085662116435650350061078931902964526345322498,
  3138981887179386590018292857577970427179619212993908342786,
  3138981887179386590358575224498911308531527100794283458562,
  3138981887179386590698857591419846145162101787683878895619,
  3138981887179431192189254652586904680917183230309768003585,
  3138981887179542697276387158138532354417125692479254265860,
  3138981887179564998021575304088728657965877223729534238721,
  3138981887179564998021585688761672681191131982133580824579,
  3138981887179564998361862863306528074126966897948234055682,
  3139077665227665133345511005672251325842135561465242091521,
  3139077665227888142158615394914471677912935458597660557313,
  3139077666689233673252291882666295602399152289749936865282,
  3139077666689389779829800680039092556222506549399053828097,
  3139077668150668407667029282861828828742318279486744068098,
  3139077668150668407667034475237913108232571355368314470403,
  3139077668150735310242902049355324901996803640972852625411,
  3139077668150802213499344741987568526356099429258953392129,
  3139077668150891417160708790618866504169215717504876642307,
  3139077669612147743912456495897519150711473477929562112003,
  3139077669612170044657644641847709409575785296425071706115,
  3139077669612192345743130731688652779325234436766561435650,
  3139077669612192346083413098609591242788609044202624614402,
  3139077669612370753746413178199407383297139271033724043266,
  3139077669612393054831899268119571661932146396031831277571,
  3139077669612393054831904460495658359274039264121704513540,
  3139077669612393055172171250367569728966172677454306770948,
  3139077669612415355577092606366631336067146274429060087811,
  3139077669612437656662573503910706499490173995050986602498,
  3139173447660515490560730364059412982427146715828328759297,
  3139173447660537791305928894761782680641237239180350881793,
  3139173449122195534874068628011039446613744027803251474434,
  3139173452044998101127675854284672344741958383251570851843,
  3139269227170251069047879250675495601121400979736783847425,
  3139269227170518678670841928964867470091209161026321088513,
  3138311413072682674412368530944807350600712770113402732546,
  3138311413072704975497849428488886140838093667203792666626,
  3138311413072950286077015026086863559181640325016947228674,
  3138311414534429621982159872122388464080529730456305041409,
  3138407195505533031967880640925847867060000113848136138756,
  3138407195505533032308163007767558167972216895534646329346,
  3138407195505533032308163007846786330504927977206194536449,
  3138407195505599934884040966557915193942864067881395716097,
  3138407195505778342547041046147739797005920543753573138433,
  3138407195505800642951972786898974798753786388752063889410,
  3138407196967190775876333895035650630453287879916154028034,
  3138502976476970955853843496740782041090777128898188640257,
  3138694541342582466622949318823406447887456758502424477697,
  3138694542804039501442602882721136701819528101962885201922,
  3138694544265541138773505800924821534554257865692527296514,
  3138790320852251141853655512728032995854490010353230184449,
  3138790322313752778844281256386866062467738034736682336259,
  3138790322313797380334678317712374878566908439794888704003,
  3138790322313908885762077612977452760990282567537274421250,
  3138790322313975788337965956519992853088168133052990849027,
  3138790323775276717260665072134629685439848695556714299395]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch14 : batch14.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch15 : List ℕ := [
  3138790323775299018346145969678706057807143056360796815361,
  3138790325236822955741672300069939638659299602400301645827,
  3138790325236912160764165816464220841747551810010168262659,
  3138790325236912161104448183305931142659768591696678518787,
  3138886101823577560992783806961308680415846797163779751937,
  3138886101823599862078264704505387470653227694254169686016,
  3138886101823622162483180868207590542926572760732593782785,
  3138886103285079197983409550620142955973361461729387905026,
  3138886103285257604965839704071226052597600479478339043329,
  3138886103285257605306127263209794888374339279817187491841,
  3138886104746558534569113938200682626157018375076079501314,
  3138886104746580834974035294199746651128078508337140105218,
  3138886104746580834974040486575829721674064944036554571779,
  3138886104746580835314307276447741091347751613291152179201,
  3138886104746580835314317661199910859217184173002435362819,
  3138886104746580835654600028041622369110561083027110461442,
  3138886104746603136059510999446968115500544259191361208322,
  3138886104746625436804704337694021744932657680755814727681,
  3138886104746625436804704337773249907446922018349358678018,
  3138886104746714640806345561028625396007251103170704015364,
  3138886104746714641146627927949566277359158990971078868993,
  3138886104746759242977307356116784185444726281611644338179,
  3138886104746781543382228712115845792527253134508393005058,
  3138886104746803844808002361333041276670414191865211879429,
  3138886106208060171559734489483431413316906811733970223106,
  3138886106208082472304927827809714414207551211074123628546,
  3138886106208127073455042522214284766843347008696266948611,
  3138886106208260879967933099696392716358063144870015631362,
  3138886106208283181053408804943612971767815511464076410883,
  3138981882795060085348301815556571488227654404517254168576,
  3138981884256383316037056947230110478838806373673847717889,
  3138981884256383316037062139606197176180699241763721019394,
  3138981884256383316377339314230274686946358782417147494401,
  3138981884256427917867736375397327178017000512288266158081,
  3138981884256517121529090039434914130822405964140292243457,
  3138981884256561723019492293057277854953298467304369258497,
  3138981884256561723019492293057277854953298467304369324033,
  3138981884256561723359769467681361410384950976634561986561,
  3138981884256561723359774659978219945212579507130891337730,
  3138981885717862652622761334889883147276900697186698035202,
  3138981885717884953027672306215994686468179823002634125314,
  3138981885717884953027672306215995895412446463184789995521,
  3138981885717884953027677498671313173138690205154514534402,
  3138981885717884953367970250185966288368788593218924412931,
  3138981885717907254113153203760079521390000432847794634753,
  3138981885717907254453440763057098637510828195618960474114,
  3138981885717907254453440763057099846455094835801116409857,
  3138981885717907254453445955353958381282723366297445695490,
  3138981885717929555198634101304153475905655001443574448129,
  3138981885718041059605196680558594198381310859708136128513,
  3138981885718063360690672385885043825231147459999892340739,
  3138981885718063360690672385885046243101233996286199562242,
  3138981885718085661776153283429126242282881533558745497602,
  3138981887179364289613387078548716213908595465648154640387,
  3138981887179386590698878360765737818445411225038439743492,
  3138981887179408891103778947418911379077428561127095369730,
  3138981887179408891444071699012791447895971390680897912836,
  3138981887179564998361857671009670748225158263556056186882,
  3138981887179564998702140037930608002744266230809963560963,
  3138981887179587299107061393929670818771059723888868229122,
  3138981887179587299447348953226689934891887486660034002948,
  3139077663766208098185559497883783677152819265902792114176,
  3139077663766208098185564690180642211980447796399121334272,
  3139077663766341902656750681622629264684997156609234010112,
  3139077663766341902656755873919487799512625687105563230208,
  3139077665227620531855103559753023022236068303206074187776,
  3139077665227642832600302090376164557954341233042556878848,
  3139077665227665133685782987920242139265902234028795527169,
  3139077665227732036261660946710610045605821959468916834304,
  3139077665227888141818343412666473610897355921253189582849,
  3139077665227888142158615394914469260042848922311353139201,
  3139077666689189071081324895281281904948401757281130348546,
  3139077668150668407667034475237910690362484819082007052290,
  3139077668150690708752510180405902783257972848082523815938,
  3139077668150891417160703598242777388957236313128696053762,
  3139077669612192345402848364846940060506037630637734854659,
  3139077669612370753746407985902548848469510740537394888707,
  3139077669612370753746407985902552475265417172927853592578,
  3139077669612393054491606516525690384187783670373877645316,
  3139173449121994826806157577095104513322121810375298220034,
  3139173449121994826806162769471191210645567934387166937090,
  3139173449122173234128870097387899119821290994070920134658,
  3139173449122173234128870097467127282354002075742468538370,
  3139173450583451861966109084883570953048724721677587808259,
  3139173450583674871800055382591750578533659702830169292802,
  3139173452044998100787398679739825414379096460556000002051,
  3139173452045020401872874384907818716218851129738672635906,
  3138311413072749577328528856656105257867927598026514006019,
  3138311413072972587162490731334085023535659331793163812866,
  3138407194044009093551502017474942778915517983524433133570,
  3138407194044254404130662422855289824945700448434802360322,
  3138407195505533031627598274004909403596625506412072697858,
  3138407195505533031967880640925847867060000113848136073220,
  3138407195505533032308163007767558167972216895534646067201,
  3138407195505533032308163007846786330486481233128190017537,
  3138407195505533032648450567064583328777484371060582481921]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch15 : batch15.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch16 : List ℕ := [
  3138407195505555332713079171548988193852453147580467216386,
  3138407195505555333053361538390698494783116673344981925889,
  3138407195505711439630885912812524960247798663383867424769,
  3138407195505711439971168279812691586225437608413474553858,
  3138407195505733740716366810356604959447892944734417813506,
  3138407195505756041121282974058808031684344523056832872450,
  3138407196967056970384269648970470024841292561086492803074,
  3138407196967101572214943884761602444529233623819341037570,
  3138407196967235377706992553936209863528429887446321561602,
  3138502975015513920693912758298204856758950374586148159491,
  3138502976477015558024815676501889689475233394237785735170,
  3138694544265541138092941067082944607664402138976409976836,
  3138790320852451849921576948396141323848344708038934102018,
  3138790322313775079249197420168296088329527542704498835460,
  3138790322313775079589479787010006389260191068469013544963,
  3138790322313775079929762153930944852705118931827072270338,
  3138790322313775080270039328475796618808153927095257628673,
  3138790322313819681420164407553308576836011434991149154306,
  3138790322313953486912197499678887693101253120254508498945,
  3138790323775276716580105530748067618406150174524014166021,
  3138790323775299018346140777302621778335336724557230931969,
  3138790323775299018346145969678707266751409696542952685570,
  3138790323775299018346145969678708475677229592647104167938,
  3138790323775455125263947518724616078740371043885884211205,
  3138790323775477425668863682347590988481005028692759707650,
  3138790326698302291987099513105629960573114568609106132995,
  3138886103285056897578488194541853186358123527161090768897,
  3138886103285101498728613273619366353293354187083129061379,
  3138886103285101499068885255867362002438847188141292552193,
  3138886103285123799473806611866422400614000889011894386690,
  3138886103285123799473806611866422400614000889011894517762,
  3138886103285123799814083786490503538157120117977775243265,
  3138886103285213003475442642745716027572610178315981062145,
  3138886103285213003815725009745881444624429227241436774402,
  3138886103285257605306127263289024259832870257592887443458,
  3138886104746536233143355866111755696630955659185967562757,
  3138886104746580834974024909606025954676915014954022764546,
  3138886104746580834974024909606029581472821447344481533954,
  3138886104746580834974024909606029581491268191422486118402,
  3138886104746580834974035294278974813642342845930684055554,
  3138886104746580835314317661199912068179897557262595817475,
  3138886104746603136059505807150108371728649088512876052482,
  3138886104746625436804704337773248698521102122245207261186,
  3138886104746736941891826458572707813058985176729557172227,
  3138886104746759242977307356116787812240632714002103042050,
  3138886106208060171219446930265635623970170313983733760002,
  3138886106208082472645215387027508994610021068642204221442,
  3138886106208104773050126358432854741000004244806454968322,
  3138886106208216278817808020777331038711188087562450337794,
  3138886106208283181393696364161411178984638545500620161026,
  3138981884256316413461184180815831687692419308531902414850,
  3138981884256361015291858416606966525250446907551057674241,
  3138981884256383316037051754933248317215271410787059728385,
  3138981884256405616782250285635621642243715110607545139201,
  3138981884256405616782255477932477759201257104817567006721,
  3138981884256539422274288570058054457614858997872623583233,
  3138981884256539422614576129275851455905862135805015982081,
  3138981884256628625935652618768576971164779935399636467714,
  3138981885717907254453435570760241311627466305304787124225,
  3138981885718041059605196680637821151951308557119524208642,
  3138981885718063361030954752805982288694522067435955322881,
  3138981885718085661095588549508017526064408292780620873729,
  3138981887179319687782707650381491052194321822070662856707,
  3138981887179364289613381886172629516566702597558281404418,
  3138981887179386590358575224498912517457346996898434809858,
  3138981887179408891103784139794995658530788148852656668675,
  3138981887179431192189259844962986542500456281749022081027,
  3138981887179520396531183435139304121338513150474893688835,
  3138981887179542697616659140386529212506885333719573561346,
  3138981887179564998361857671009667121429251831165597417473,
  3138981887179587299107056201632811075017611297288387526658,
  3138981887179587299107056201632811075017611297288387592194,
  3138981887179631900937740822096885100060720582138974797827,
  3139077665227665133685782987920249392857715098809713065985,
  3139077665227665133685798564890050741984778491605937389569,
  3139077665227888141818343412666480864489168786034107121665,
  3139077666689367478404037415574077720391837581158908198913,
  3139077666689367479084602149495181600888584493442422505474,
  3139077666689389779489518313197382255273396279556534730754,
  3139077668150668407667029282861827619816498383382592651266,
  3139077668150690708412233005861051017136491108736333938692,
  3139077668150757611328382946820181574422806657302473637889,
  3139077668150846815330024170075560689779042174514277679106,
  3139077668150846815330024170154788852311753256185826082818,
  3139077668150891417160708790618867713095035613609027993602,
  3139077669612147743912451303600656989069491770964769538051,
  3139077669612192345743130731688652779343681180844565954562,
  3139077669612326151575446190814394894790655378747073658882,
  3139077669612348452660927088279245522513771938243919642625,
  3139077669612370753406125618981614011820489309569794932738,
  3139077669612370753746407985902552475283863917005858111490,
  3139077669612370753746418370575498916379205211696211984387,
  3139173447660470889070333302813125075250427783582748803073,
  3139173447660649295712486281719363659381891414922436444161,
  3139173449122195535214350995011206072591382972832858603523,
  3139173450583496463796778128377850882593476966668877135874]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch16 : batch16.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch17 : List ℕ := [
  3139173452045176509471240667716373874713317329917870047235,
  3139269231554934387682740984192791101308693694473700540417,
  3139269231555023591344099840448001172835650474447594618882,
  3139269234477759254341264374089394073418922218078276517892,
  3139269234478026866686485987825501812536204620137845063684,
  3138311413072927985331821687839808720805260263270337773571,
  3138311414534184312764118549832079411137515042245672402945,
  3138311414534451922727348018072585976573547901888741277697,
  3138407194044031394636977722642934871811006012524949897218,
  3138407195505488429796918845837690286585238319667356073986,
  3138407195505488430477483579600339050942382964711925055490,
  3138407195505533031967880640846619704527289032176587341825,
  3138407195505577633798560069013838821557122962999308681217,
  3138407195505599934884040966557915193942864067881395716096,
  3138407195505756041461554956386029425492462069500237414401,
  3138407195505756041801842515603826423783465207432629878786,
  3138407196967012368893872587724189371256386493621830123521,
  3138407196967012369574437321486838135631977882744403558400,
  3138407196967056971064834382733118789216883950209066237952,
  3138407196967235377026433012311963308915044865476980539392,
  3138407196967279978516819688964529310696333664157287350272,
  3138502976476904053277965537950421388324223524160980221953,
  3138502976476993256258764852660615485659039644201393422337,
  3138694544265585742305602256072820875150230853811584466947,
  3138790320852318044429533471518392439676776974908282535936,
  3138790322313775079249202612465154623157156073200828121092,
  3138790322313775079589474594713147854432562537972684259330,
  3138790322313775080270044520772655153635782457591586914305,
  3138790322313819681760436389722077272411506738637924696065,
  3138790322313953487252485058896684691392256258186901028866,
  3138790322313953487933044600520931246005641280156242051075,
  3138790323775343619155973104865481830040468996414859476995,
  3138790326698413798095068734588677511931123747990257434627,
  3138886101823733666549455888244233058185405584960611581952,
  3138886101823755967634936785867541219881317459826701402113,
  3138886103285101498728608081243283282747367751383714660354,
  3138886103285101499068885255788135048850402746651900018689,
  3138886103285123800154366153332213839106230387820294471681,
  3138886103285213003815730202042739979452057757737766125570,
  3138886103285235304220641173368856354365063212048312336385,
  3138886103285235304220641173448085725805147445746007703553,
  3138886103285235304220646365665716098118511638648793104385,
  3138886103285235304560923540289791191032531387093916942338,
  3138886103285257605646404437913099352709996517882002046977,
  3138886104746603135719228632605254187737080812880378757123,
  3138886104746603136399793366367905370001205482367263932418,
  3138886104746625437144991896991046905719478412203746623490,
  3138886104746714641146627927949567486284978887075230285825,
  3138886104746736941551544091651769349614057313371498446850,
  3138886104746736941891826458493477232693081046927710322690,
  3138886104746736941891826458493480859488987479318169092097,
  3138886104746736941891831650948794510419324788897434796034,
  3138886104746736942232108825493643858633826503801308413955,
  3138886104746759242977307356116784185444726281611644141570,
  3138886104746759242977312548413646347068261244498432327683,
  3138981882794881679386723955165161107840007611234656747520,
  3138981882795037784603103284933431161435201370784922763264,
  3138981884256361015632140783527903779769554874804965048321,
  3138981884256383316037056947309339850278890607371543085057,
  3138981884256383316377334121854186780660199274145118388225,
  3138981884256383316377339314151045315487827804641447673857,
  3138981884256517121529095231810995992461019247813559877633,
  3138981884256539422274288570058050830837399309560169398273,
  3138981885717862652282484160265803218659601364324968595458,
  3138981885717862652622756142513792823157548140784370483201,
  3138981885717884953027682690968171707966318735650843885571,
  3138981885717907254113153203839307683904264770441338585089,
  3138981885717929554858362119135389616051886026291409223684,
  3138981885718041059945473855261907125253047602736024158209,
  3138981885718085661776153283429122615468528357090282078210,
  3138981887179364289613387078469488051394331128054610690050,
  3138981887179408891444056122042991307694727893988824809474,
  3138981887179542697616659140386526794618352053355261755396,
  3138981887179564998021575304009502913321699422422297837571,
  3138981887179564998021575304088728657965877223729534500868,
  3138981887179564998702140037930605584855732950445651558402,
  3139077665227620531855103559753023022236068303206074253313,
  3139077665227709735176185241542616743766067290286244200449,
  3139077665227888141818333027993533214449560851161597444097,
  3139077666689166770676413923875936158558418581116879667202,
  3139077666689189071081330087657368602290294625371003584514,
  3139077666689322876913640354327797066806931513694245519360,
  3139077666689322876913650739000736254328906687681686503426,
  3139077668150713009497703518732189410962970423891140444162,
  3139077668150891417160708790618867713095035613609028059139,
  3139077669612147743912461688273605848053366346019435413509,
  3139077669612170044997942585817682220420660706823517863940,
  3139077669612192345402853557223026757847930498727608090628,
  3139077669612370753746407985823324312751152835334309642242,
  3139173446199192260212262791603667363292644708135664386049,
  3139173449121950224635206166679889747128348134416409001987,
  3139173449121950225315770900521766674036650605210530840578,
  3139173450583518764882259025921930881756677759863418486786,
  3139173452045221110961637728962652110409690117018220724226,
  3138311414534206613509317080455219737929968075978003611648,
  3138311414534228914594808362672244969281137011836752003073]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch17 : batch17.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch18 : List ℕ := [
  3138311414534451923067635577369609928434548737232521625601,
  3138407194044053695722458620266241824562651247208883716097,
  3138407194044232103045176332855894965907895705478839304193,
  3138407195505577633798565261389925518917462575167186698245,
  3138407195505689138545399822892355845872618465813145485313,
  3138407195505711439630906682237643587119552542227821002757,
  3138407195505733740376084443435666495984518337298354634753,
  3138407195505733740716361618059746424601817670160084008962,
  3138407195505756041121282973979579869170080185463288922113,
  3138407195505778341866476312305862870060724584803442327553,
  3138407196966990068148674057101049044463933459889498849281,
  3138407196967034669639071118347329698048839527354161463298,
  3138407196967056970384264456594383327499399692996619567105,
  3138407196967101572214943884761602444529233623819340775425,
  3138407196967279979197379230509547702795454348533084422145,
  3138502976476881751852207465703036924806918748823619928066,
  3138502976476926353682881701652624460579121846561399734273,
  3138502976477015557684538501877809760839487317298051842050,
  3138694544265518838028317655053852184575504031853635141636,
  3138694544265608042710513227398934832174703027757818937347,
  3138694545727109680381703704899646034658966907195553382404,
  3138790320852251141853655512807261158368754347946774134786,
  3138790320852273442598854043430401485161207381679105343490,
  3138790320852407248090892327852833091606531372840032305152,
  3138790320852429548836101243148919859494325701262717517825,
  3138790322313752778844276064010779365125845166646809231363,
  3138790322313819681420154022880368180388216364899556818945,
  3138790322313819681760446774395022504562581393146122633217,
  3138790322313908885421795246056517924322814392491670011905,
  3138790322313908885421795246135746086837078730085213896706,
  3138790322313908885421800438432604621683154004659547635713,
  3138790322313953486912197499678887693101253120254508564481,
  3138790322313953487252474674302967621736999197194242392065,
  3138790322313975789018530690441097942529181685518661091332,
  3138790323775254416175178982293692360374839267969995145218,
  3138790323775276717260665072134629685439848695556714364931,
  3138790323775299018005858410460911477404673198792716222466,
  3138790323775321318751056941084051804197126232525047562243,
  3138790323775410523092985723636456080377075969340792340483,
  3138790323775432823497896694962570037419994887365031395331,
  3138790323775432823838179061883510918753456031087401795586,
  3138790323775455124583387977179597686641250359510087073795,
  3138790325236845256146593656227456361826088490301982343172,
  3138790326698413798435351101588844137908762693019864563716,
  3138886101823555260247585276338168353623393763431448543233,
  3138886101823622162483196445177390683127816257424666755073,
  3138886101823711366144544916918117892198220026754216722433,
  3138886103285079198323686725164994722076396456997573394433,
  3138886103285123799473811804242506680085807220815460335618,
  3138886103285123799814083786411275375661302524462235877377,
  3138886103285213003815725009745881444624429227241436774401,
  3138886104746603135719228632605254187718634068802374172675,
  3138886104746603136399788173991819881603579254459546632193,
  3138886104746625436804704337694020536006837784651663310849,
  3138886104746714640806340368731770488012422493220842405890,
  3138886104746714640806345561028629022821604279639167172610,
  3138886104746736941891826458572707813058985176729557237763,
  3138886104746759242296737429978051141578881816607500500994,
  3138886104746759242977307356037559649726368376408559091714,
  3138886106208104773050131550729713275827632775302784188418,
  3138886106208238579563016935994189644084718078391591600130,
  3138886107669584109295553571468546271894979339353424363523,
  3138886109131152649202329256165734431494454073428096942083,
  3138981884256405617122537844853415013738811816149478768641,
  3138981884256405617122543037150273548566440346645808054273,
  3138981884256427918208018742397498639697919041734478888961,
  3138981884256539422274288570058050830837399309560169332737,
  3138981885717862651942196601048002593572691794002117361666,
  3138981885717907253772881221591310825814505129201019158531,
  3138981885717907254113153203760078312464180536743643283457,
  3138981885717907254113158396136161382991720228365053231106,
  3138981885717907254453435570760246147367639377877401763841,
  3138981885717929554858356926759302918709993158201535856642,
  3138981885718018758859998150014680825158855523387193065476,
  3138981885718018758859998150014680825177302267465197387777,
  3138981885718041059945473855182678962738783265142480207873,
  3138981885718041059945479047558764451154856237128202027009,
  3138981887179364289273099519330914379877419255143147601924,
  3138981887179386590358575224419680728147176226914432090113,
  3138981887179386590698873168468881701487869230828417810435,
  3138981887179408891784343681260788305985731031921217208322,
  3138981887179431192189259845042214705014720619342566031363,
  3138981887179431192529537019507838308621938021095212023810,
  3138981887179431192529537019587071306876375431261370613762,
  3138981887179520396190895875921511958806129829193120382978,
  3138981887179520396531183435218532283852777488068437639171,
  3138981887179542697276376773465590749043510726283510317057,
  3138981887179542697616653948089668259790723522858932404226,
  3138981887179587299107056201632807448203258120819924303875,
  3138981887179587299107056201632811075017611297288387592195,
  3138981888641066635692760589213354372015621387103542476803,
  3139077666689233673252281497993356414877177115762495750145,
  3139077666689322876913640354407025229321195851287789469697,
  3139077666689322876913655931297594789156535218178015854594,
  3139077666689367479084602149415953438374320155848878620674,
  3139077666689389779149235946197214420388384182500780703745]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch18 : batch18.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch19 : List ℕ := [
  3139077668150668407667034475237914317158391251472465887235,
  3139077668150690708412233005861051017136491108736333807619,
  3139077668150713009497713903405134643114045078399338446850,
  3139077669612170044317372659678949176554816241819374092292,
  3139077669612192345743125539391795453441872546452388216835,
  3139077669612214646828606436935874243679253443542778019842,
  3139077669612348452660927088358473685028036275837463592961,
  3139077669612415355577092606366627709252793097960596733955,
  3139077669612415355577097798742718033409039142518933389317,
  3139173446198969251399158402361449429091931347289553272833,
  3139173447660493189815531833436272655634693682095997550593,
  3139173447660671596457690004639363729927792875255248420865,
  3139173449122195534874068628011039446613744027803251408898,
  3139173450583518764882253833625072346929049229367089201153,
  3139173452045154208385759770172295084475936432827480047618,
  3139269230093298945200087340705241080016845459557668061185,
  3139269230093477351842235127156158759626158916537172590593,
  3139269231554845184021382127779122286864674958948406820865,
  3138311413072704975497849428488886140838093667203792666625,
  3138311413072972587162490731254856861021394994199619862529,
  3138311414534228914254515611078360064722421109710334951425,
  3138311414534251214999719334077588297801033651714695528451,
  3138311414534496524558032638615892999871094596905487007745,
  3138407194044053695722458620187013662048386909615339831297,
  3138407194044232103045181525231981663249788573568712540161,
  3138407195505533031967885833222706401869181900266460643330,
  3138407195505533031967885833222706401887628644344465358852,
  3138407195505533032308168200143644865314109763624519368705,
  3138407195505533032308168200143644865314109763624519368706,
  3138407195505689138205138225317310264618373191835794702339,
  3138407195505689138545399822892355845872618465813145485312,
  3138407195505689138545410207644531658426490738279199309827,
  3138407195505756041121277781761949496856715992560503521281,
  3138407195505756041461560148682887960320090599996566765570,
  3138407195505756041801842515524598261269200869839085928449,
  3138407196967235377706992553936209863528429887446321496065,
  3138407196967257678452185892262492864419074286786474967042,
  3138694541342582466622944126526547913059828228006095192065,
  3138694542804084104294134603948030952974487537616272064514,
  3138694542804084104634411778572109672702860462529859125250,
  3138694542804084104974699337869136042415501090081942372355,
  3138694544265608042370230860477996368729775164399760343044,
  3138694545727042775764126352207567903844059766064110731267,
  3138694545727109680041416145602620873853699431669616967683,
  3138790320852295744024617307816190576329251804534009987072,
  3138790320852429548495813683851894698689058225736781103104,
  3138790320852474150666780671316141394394246168371746144258,
  3138790320852496451411989586532999999767776159200887406594,
  3138790322313752779184558431010945991085037367598411710466,
  3138790322313775080270039328475796618826600671173262213121,
  3138790322313775080270044520772651526839876025201128079361,
  3138790322313797381015237859098935736693233808801442004994,
  3138790322313819681760436389722077272393059994559920111616,
  3138790322313908885762077613056684550300453337521277009922,
  3138790322313953486912202691975746227947328394828842303489,
  3138790322313953487252474674302967621755445941272246910977,
  3138790323775299018346151162054792755149035924450670051331,
  3138790323775455124583382784803510989299357491420213772289,
  3138790325236800654656196594822718174305280595624085061635,
  3138790325236822955741677492366796964505768004558465892354,
  3138790325236822955741677492446025127020032342152009842691,
  3138790325236912160764160624088132935424498813582130118658,
  3138790326698302291987104705481716657915007436698979368964,
  3138790326698302291987104705481717866877720820959139823620,
  3138790326698324592732298043728772705254100882705749278724,
  3138790326698391497349865011668677441403669031735449976835,
  3138790326698436099180549632132755093224238004898491432963,
  3138790328159826230063200961932457537988830646435391373316,
  3138886101823778268380140508787541290427218920159513378817,
  3138886101823778268380145701084399825254847450655842664449,
  3138886103285079198323686725164994722076396456997573328897,
  3138886103285101498728613273619366353293354187083129126915,
  3138886103285101499068890448164221746192295614741773320193,
  3138886103285123799814099363381075515862546021154308915202,
  3138886103285213003815719817449022909796800696745107554306,
  3138886103285213003815725009666653282110164889647892955138,
  3138886103285257605306122070992165725005241727096558092289,
  3138886104746603135719223440229169908265274481076812873730,
  3138886104746603135719228632605256605607167349166686044162,
  3138886104746603135719239017278199419906602211466581213188,
  3138886104746603136059510999526196277996361852706900639746,
  3138886104746603136059521384199137883369976818902644391940,
  3138886104746736941551544091651770558558323953553654317057,
  3138886104746736941891826458493480859488987479318169092098,
  3138886104746736941891826458572707813077431920807561625602,
  3138886104746736942232108825414418114008095446572076335106,
  3138886104746736942232114017790502393479901778375642284036,
  3138886104746736942232114017790504811349988314661949505538,
  3138886104746759242977307356116787812259079458080107495426,
  3138886106208104773050131550808941438341897112896328138755,
  3138886106208104773390408725353793204444932108164513628162,
  3138886106208127073795324889055995067792457278538786111490,
  3138886106208238579222734569073251180621343470955528421378,
  3138886106208238579563011743697331109257089547895262380035,
  3138886106208260879967927907399531763641901334009374539778,
  3138886106208260880308215466696559342317255345821618307075]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch19 : batch19.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch20 : List ℕ := [
  3138981882794903980131912101194585573903023480078480867328,
  3138981884256405617122532652477333152100198532476211265537,
  3138981884256539422274293762434137528160845433572038049793,
  3138981884256539422274293762434141154956751865962496753665,
  3138981884256561723359769467602134456796506535145169453057,
  3138981885717862652282484160345031381173865701918512545794,
  3138981885717862652963043701810817983944368872232302379009,
  3138981885717884953367954673136939194597547399115463426049,
  3138981885717907253772876029215224128472612261111145857026,
  3138981885717907254113153203839301639238271801764572594178,
  3138981885717907254453435570681011940168935327529087369218,
  3138981885717929554858362119135389616051886026291409092611,
  3138981885718041060285756222182841961902069033703624179715,
  3138981885718063360690677578181904777947309270860533432323,
  3138981885718085661095588549508017526064408292780620939265,
  3138981885718085661435876108805046313647135456619011538946,
  3138981885718085661776158475725981150296156887586611429378,
  3138981887179364289613387078548712587094242289179691352067,
  3138981887179386590018292857577974054012419133540376215555,
  3138981887179386590018298049954059542410045361448093450242,
  3138981887179386590698873168389653538973604893234873860099,
  3138981887179408891103778947418908961188895280762783432706,
  3138981887179408891103784139794994449604968252748505382916,
  3138981887179520396190901068297593820407849624710378913794,
  3138981887179542697276381965762449283871139256779839602690,
  3138981887179542697616653948089668259790723522858932469763,
  3138981887179542697616664332762612283034425025340983574532,
  3138981887179564998021580496385589610663592290512171008003,
  3138981887179564998702145230306695909030425739081992601603,
  3138981888640888227349200968157740748311975204631267868677,
  3138981888640888227689488527375541373417331519032123490307,
  3138981888641066636033053340886462603329981810172884254725,
  3139077663766163496695172821231215257519890675014182404096,
  3139077663766386504147147742868907500418263431865593790464,
  3139077665227687434090704343998534326732779960805395496961,
  3139077665227687434090704343998536744602866497091702849537,
  3139077665227843540327935966747252560864654783696934830081,
  3139077665227865841413416864291328933250395888579021864961,
  3139077665227932743649017648536836610969647857865888858113,
  3139077666689166770676413923875938576428505117403187085314,
  3139077666689233673252281497993356414877177115762495750144,
  3139077666689389779489523505494243207971111346339171368962,
  3139077668150668407667034475158686154644126913878921871362,
  3139077668150668407667034475237910690344038075004002598915,
  3139077668150668408007316842079623409163234881132829114370,
  3139077668150690708412227813484969155534771313219075276802,
  3139077668150869116415505067698864015734780976807752794115,
  3139077668150869116415505067698868851474954049380367433730,
  3139077668150891417160703598322009178267407083112698707970,
  3139077668150913717905907321242003204147315574768744562690,
  3139077669612170044657660218896746174845819379751766556676,
  3139077669612192345743125539312567290927608208858844200962,
  3139077669612192345743130731767880941839498774360105385986,
  3139077669612214646828606436856646081164989105949234069505,
  3139077669612370753746413178278640381551576681199882698754,
  3139173446199169959126792278732531387354698673345169489921,
  3139173447660448587984867982238853678787656503887344795649,
  3139173447660716198288364240430494940671467297805940654081,
  3139173449121972526060964238848049674927295004550684246018,
  3139173450583652570714574484968443625763567724068230823937,
  3139173452045020402213156751828749926035072640159804915716,
  3139269231554755980360033656196852611730173016832091652098,
  3138311414534429622322447431419414833830063846164397457411,
  3138407194044075996467662343186240686182732811437544407043,
  3138407194044254404130662422776061662431436110841258475522,
  3138407195505555332713079171548988193834006403502462631938,
  3138407195505599934884040966637143356457128405474939666433,
  3138407195505599934884040966637145774327214941761247150082,
  3138407195505689138545410207565303495912226400685655359490,
  3138407195505756041121303743325470333509122982635693899778,
  3138407195505756041461586110404865122019473009336849498117,
  3138407195505800643632527136067906493529460949115992244226,
  3138407196967012368893872587724189371256386493621830189057,
  3138407196967101572214943884840828189173411425126577242113,
  3138407196967190775876302741096040678588901485464783060993,
  3138407196967190775876313125768988328628509420337292935169,
  3138694541342537864451987523656019495954163986545944657921,
  3138694542803972598526447749306696120472568652519956512771,
  3138694542804017200016839618256118239229846189488289710084,
  3138694544265496536602549198212747024588589019055152857091,
  3138790320852228841108456982104892669062036976620898975746,
  3138790320852228841108462174480979366403929844710772277250,
  3138790320852407247750609960931894628143156765403969126400,
  3138790320852474150666780671316141394394246168371746078721,
  3138790322313752778163711330248130600750253777524235730948,
  3138790322313775079929756961554858155381672807815203422209,
  3138790322313775080610321695396735082271528534531320807425,
  3138790322313797380674960684554085179497571965559403479042,
  3138790322313819681420154022801138808948132131201861451777,
  3138790322313908885762077612977457596712008896031884476417,
  3138790322313931186166998969055746157382980190418025807873,
  3138790322313931186507276143600597923504461929764215816193,
  3138790322313931186507281335976684620846354797854089052162,
  3138790322313953486912192307382025531477718157367720509441,
  3138790322313975787997683589519826227110529188023383654402,
  3138790323775254415834896615372753896929911404611936485379]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch20 : batch20.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch21 : List ℕ := [
  3138790323775254416175184174590550895202467798466324365314,
  3138790323775276717260659879758542988097955827466841063425,
  3138790323775299018346145969757934220321407393954340765698,
  3138790325236889859678679726544054145224011404647749222402,
  3138790328159848531148676667100450839828585315618064007171,
  3138790328159893134680773122248450180406111559659116658691,
  3138886101823599861737982337584449007208299830896111091713,
  3138886103285056896897923460699971423709647983794354028545,
  3138886103285079197983404358244056258631468593639514603521,
  3138886103285079197983404358323279585405559858660443848705,
  3138886103285123799814083786411274166735482628358084460545,
  3138886103285235304560923540369022980342702157077919531009,
  3138886103285235304560928732665879097300244151287941529603,
  3138886103285257604965850088664944331197124180653153484801,
  3138886103285257605306122070912932726750804316930399436801,
  3138886103285279906391602968536239679502449551614333321217,
  3138886104746580834633747735061177815369786452076296110083,
  3138886104746580834974030101902888116318896721918815338498,
  3138886104746580835654600028041621160166294442844954591233,
  3138886104746603135719228632605257814551433989348841979907,
  3138886104746603135719233824981340885078973680970251993092,
  3138886104746603136059500614853249836901020558016546766850,
  3138886104746603136059505807070880209214384750919332102146,
  3138886104746603136059510999446965697630457722905053790210,
  3138886104746603136399803751040848184300640344667159166979,
  3138886104746625436804709530149336604788814886439231913987,
  3138886104746714641146627927949566277359158990971078868994,
  3138886104746736941551544091572538769229706439491647275010,
  3138886104746736941551549283948625466571599307581520510979,
  3138886104746736942232108825493643858652273247879313063940,
  3138886106208082472645215387027510203554287708824360091650,
  3138886106208104773730691092274731667908306715600576741378,
  3138886106208127074475894815194731738454208175933388718082,
  3138886106208216278137248479232313855556334043368809267202,
  3138886106208238578882447009776226019834522739507596525569,
  3138886106208260879967922715102674437758539443695201189890,
  3138886107669606410381029276636539573734734008536096997378,
  3138886107669628711126227807338908063041451379861972221955,
  3138981884256361015291853224389339779732989147038731239426,
  3138981884256361015632135591231045244941926344308635697153,
  3138981884256383316037051754933253152936997739281669914625,
  3138981884256383316377360083496935779826870601813852651522,
  3138981884256405616782250285635619224373628574321237721089,
  3138981884256405616782255477932480177071343641103874359297,
  3138981884256517121188807672513975667377478100782233649153,
  3138981884256539422274298954730999689802827140536830558209,
  3138981884256539422614576129355075991624220041008101228546,
  3138981885717862652282473775672086149022791047410314674178,
  3138981885717862652282478967968941057017619657360176087042,
  3138981885717884953367965057809879591045342469207055695874,
  3138981885717884953367965057889110171429693343086907064323,
  3138981885717884953708237040057871613394929037874760417281,
  3138981885717907254453435570760244938423372737695245828098,
  3138981885717996458114789234797827055543945349208670830593,
  3138981885718018759200275324638761962720421496431078244354,
  3138981885718041059945484239855618150242311695051916607490,
  3138981885718063360350390018964104152860399700537682067457,
  3138981885718063360690677578181907195798949063068836134913,
  3138981885718085661776153283349898079768617195965201547266,
  3138981885718085661776163668022843311956585338629408456706,
  3138981887179386590358575224419684354943082659304890925058,
  3138981887179386590358580416874995587984886688519844757507,
  3138981887179386590358585609092629587112604057891093381122,
  3138981887179386590698862783716708306804083494648671404034,
  3138981887179386590698867976092795004145976362738544640003,
  3138981887179408891444056121963763145180463556395280793601,
  3138981887179408891444066506715932913068342860184568561667,
  3138981887179408891444066506715936539864249292575027265539,
  3138981887179542697276381965762445657075232824389380964355,
  3138981887179564998361857671009667121410805087087592964099,
  3138981887179564998702140037851379840230001893216419545090,
  3138981887179564998702140037851379840230001893216419610627,
  3139077665227642832600307282673023092781969763538886230017,
  3139077665227642832600312475049113416919769064019218235394,
  3139077665227642832600317667345971951747397594515547586562,
  3139077665227709735176190433839475278593695820782573486081,
  3139077665227821239582747820797051421594176923952044408833,
  3139077665227865841073139689746475958203094253128680505345,
  3139077665227865841413416864291331351120482424865329217537,
  3139077665227888142158615394993697422557113259904897089537,
  3139077665227910442903819117913699910973101256524016484354,
  3139077666689233672911999131072416742506429356300285607937,
  3139077666689322877253917529031103949031122032123371945985,
  3139077668150846815330024170154787643385933360081674665986,
  3139077668150891417160703598322009178267407083112698773506,
  3139077669612170044657644641768488500690227311768454266882,
  3139077669612170044997937393441599149893121015202107916291,
  3139077669612214646488324069935707617720061242591175409665,
  3139077669612326151575451383190475547448108534082176319491,
  3139077669612348453001209455279412148491410883273526771713,
  3139077669612370753746407985902548848469510740537394823170,
  3139077669612370753746413178199407383297139271033724174339,
  3139077669612393054831894075822720380733224218472428568578,
  3139173449121994826806162769391963048131303596793622986754,
  3139173449122017127551350915421388723138586105819603042305,
  3139173449122017127891633282342325977657694073073510285313]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch21 : batch21.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch22 : List ℕ := [
  3139173449122150933043389199843820329583910096980530069505,
  3139173449122150933383671566764760001973104600520744665089,
  3139173449122173234128870097387899119821290994070920069121,
  3139173452045154208045492980300381296895269739130566049796,
  3139173452045198809876156831418575738042395756214138208259,
  3139269228631775007123985891878414711563842765991543275521,
  3139269228631998015256530739575614253683882186539861770241,
  3138311413072727276243047959112026467630546700936124203013,
  3138311413072905684246335597919643233207539754012070150146,
  3138311413072950286417312970136062114670693536722630115333,
  3138311414534228914254520803454447970990133873904359538689,
  3138311414534451923067630384993524440018475765246799872001,
  3138407192582552057710990968220680064938065756763124301826,
  3138407194044031394636982915019021569152898880614823133186,
  3138407194044053695382176253266075198603459046257281171458,
  3138407194044187501554800041034731730250476876675974332420,
  3138407194044209802299988186984926824873408511822103150595,
  3138407195505510731562969669520504538521656729892188028929,
  3138407195505510731562969669520504538540103473970192547841,
  3138407195505533031627598274004909403596625506412072697857,
  3138407195505533031967880640925847867060000113848136204293,
  3138407195505533032308163007767558167972216895534646394882,
  3138407195505555332713079171469760031319742065908918616065,
  3138407195505577634479129995231802445807318301883303886850,
  3138407195505599934884040966637145774327214941761247150083,
  3138407195505599935224323333558084237772142805119305940995,
  3138407195505689138545405015268442543214511333903018721282,
  3138407195505711438950331563564365102994753253582404222978,
  3138407195505756041461575725731919889849951610750647042052,
  3138407195505778341866476312305862870079171328881446846465,
  3138407196967056970724546823515321790944327556354678161409,
  3138502976476970956194125863661720504535704992256247300098,
  3138694542803972599207017675445431582190052909732403052546,
  3138790320852251142193937879648971459299417873711288909825,
  3138790320852474150326503496692061465758500091432012185601,
  3138790320852496451411984394315369627454411966298102005762,
  3138790322313775079249197420168296088329527542704498835459,
  3138790322313797380674960684554085179497571965559403413505,
  3138790322313797381015243051475023642960946572995466592258,
  3138790322313908885762077613056684550300453337521277009921,
  3138790322313931186166993776758887622573798403999701106690,
  3138790322313953486571915132757949229656325256896449839105,
  3138790323775321318410769381866254805924569838670659551235,
  3138790323775432823497891502665712711536632997050857979906,
  3138790325236822955401395125525087872519371118976107184131,
  3138790325236845256486870830693079965433305892054628401154,
  3138790325236845256827158389990105126238573367580564750339,
  3138790325236889859678684918840912680051639935144078442498,
  3138790325236889859678684918840913888977459831248229859330,
  3138790326698346894158056115817704470557230159324485091330,
  3138886101823532959502386745715028026830940729699117400065,
  3138886101823577560992783806961308680415846797163779883009,
  3138886101823800569125349424004399895800748910988654641153,
  3138886103285034596493007296997775605046562526174852251650,
  3138886103285056897238205827620915931820568815829178875905,
  3138886103285101498728608081243282073821547855279563309058,
  3138886103285123799473811804242509097955893757101767688194,
  3138886103285213003475447835121802724932949790483858817025,
  3138886103285235304560928732665882724096150583678400233474,
  3138886103285257604965844896368085796369495650156824199169,
  3138886103285279906051325793912165795532696443351365550081,
  3138886104746558534228826378903662301110370716200762376194,
  3138886104746580834633747734981950861799788754664908161027,
  3138886104746580834974024909606025954676915014954022830082,
  3138886104746580834974024909606030790417088087526637535234,
  3138886104746580835314307276447741091366198357369156763650,
  3138886104746603136059510999446968115482097515113356689409,
  3138886104746625436804704337773246280632568841880895389698,
  3138886104746714641146627927949563859470625710606766997506,
  3138886104746714641146633120246426021112607417571559571458,
  3138886104746736941891826458572705395207345384521254404100,
  3138886104746736941891831650869563930016527170939579039747,
  3138886104746759242977312548413642720272354812107973492739,
  3138886106208104772709843991511916277555076381448396242947,
  3138886106208238579563011743697331109257089547895262380034,
  3138886106208238579903294110697497735234728492924869443587,
  3138886107669717916148716131277874406273546381788421718018,
  3138886107669740216893914661901013524103286031260592603139,
  3138981884256361015291863608983056849388246208031389679618,
  3138981884256405617122532652477331943174378636372059848705,
  3138981884256405617122532652477331943192825380450064433153,
  3138981884256405617122548229447132083394068877142137405442,
  3138981884256427918208029126991210873631449774232527405058,
  3138981884256517121188818057186916063825273170873826115586,
  3138981884256539422614570936978992921078233605308686761985,
  3138981884256561723019487100681191157611405599214496350210,
  3138981884256606325190454088145441480112499974239919833090,
  3138981885717862652963048894107676518771997402728631664641,
  3138981885717884953027677498592086219568692507743126519810,
  3138981885717884953367959865513024683013620371101185245186,
  3138981885717907254113153203839307683922711514519343104002,
  3138981885717907254113158396136165009806073404833516519426,
  3138981885717907254113158396136166218750340045015672455171,
  3138981885717951855943832631927298638438281107748520296449,
  3138981885718041059605191488261740499293855401784421548033,
  3138981885718041059605212257686853081462722823795599900675]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch22 : batch22.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch23 : List ℕ := [
  3138981885718041059945479047558764451154856237128202092546,
  3138981885718041059945479047637993822613387214903901978627,
  3138981885718041060285751029885983427074440503207294828546,
  3138981885718063360350390018884877199271955259048289533953,
  3138981885718063360690677578181905986873129166964684783618,
  3138981885718063361030959945102843241392237134218592092163,
  3138981887179341988527906181004632587912594751907145482243,
  3138981887179364289273094326875600728965528689641886220289,
  3138981887179386590698857591419849771976454964152342052865,
  3138981887179431192529542211883925005963830889185085325315,
  3138981887179520396190906260594452355235478155206708264963,
  3138981887179564998021575304088731075835963760015841787907,
  3138981887179564998361857671009670748225158263556056317954,
  3138981887179564998361862863306528074126966897948234121219,
  3138981887179564998361862863385757445567051131645929422850,
  3138981887179587299447338568553745911666632728255987351553,
  3138981888641022033521798794125196791540859592922762477570,
  3139077663766141195949974290608073721801617745177699713024,
  3139077663766408804892346273492047827210716465597925064704,
  3139077665227687434090709536295395279430495027588032135169,
  3139077665227888142158615394914469260042848922311353073664,
  3139077665227910442903824310210558445800729787020345835522,
  3139077666689189071421607262202222786263416156925496426498,
  3139077666689211372166805792825363113055869190657827700738,
  3139077666689211372507082967370210043418731113353398484994,
  3139077666689211372507082967370214879158904185926013059072,
  3139077666689233673252286690369437067571523759253607514114,
  3139077666689345177658849269703105952542997211033708560386,
  3139077666689367478404037415574074093595931148768449495041,
  3139077666689367478744324974871104090122924952788995964930,
  3139077668150668407667029282861827619816498383382592585730,
  3139077668150690708752510180405906410053879280472982585346,
  3139077668150713009837985885573894876153460877083040579586,
  3139077668150891416820421231401069505878212579572484177922,
  3139077668150891417160708790618864086280682437140564770819,
  3139077669612170044997927008768650290909246440147442106369,
  3139077669612236947914092526776806733004089798556882599939,
  3139077669612393054491606516525694011002136846842340868099,
  3139077669612393055172176442743656426308065545544180006917,
  3139173446198991552824921666747242147074328946612921204736,
  3139173447660470888730056128268278144850672372731168915457,
  3139173447660470889070343687486075143141675510663561379841,
  3139173447660716198628646607430659148779019706549240365058,
  3139173447660716198628651799727520101476734773331877068803,
  3139173449121950224975483341224742722175649769866750361602,
  3139173449121994826806157577095104513303675066297293701121,
  3139173449122173233788587730466960656376363130712861343745,
  3139173449122173234128870097467127282335555331664464084994,
  3139173449122217835959549525634347608309655902669341229058,
  3139173449122217836299831892476056700314499532329704587267,
  3139173450583674871459778207967671858842180266072591269890,
  3139173452045176509130958300795435411249942722481806868482,
  3139173452045243412047118626506730900647071014108610592770,
  3139269230093477351842235127156158759626158916537172525057,
  3139269230093521953672914555323377876655992847359893929986,
  3139269233016525229015285125651852631548019183206843842563,
  3138407194044053695382181445642163104871171810451305889795,
  3138407194044075996467657150810153988840839943347671105538,
  3138407194044209802299982994688068290045779981325773799426,
  3138407194044232103385469084529008032980875945198800437251,
  3138407195505510731562964477144417841179763861802314792960,
  3138407195505510731562969669520504538521656729892188094465,
  3138407195505533031967880640925847867041553369770131357697,
  3138407195505555333053361538390698494764669929266977603586,
  3138407195505577633458277702172128520626459437234793906178,
  3138407195505599934884040966637143356457128405474939731970,
  3138407195505689138205117455971417382409243858377082306560,
  3138407195505756041461560148603659797805826262403022749697,
  3138407196967056970384264456594383327499399692996619632642,
  3138407196967213076621506464095271329519153819677446340609,
  3138407196967235377706997746312296560870322755536194732034,
  3138502976476926353682886893949482995406750377057729019905,
  3138694542803994899611928646850774910709949549610346381314,
  3138694544265518837688030095756827023770236556327698661379,
  3138694544265541138433223434003883071109330002334468636674,
  3138694544265541139113788167845759998017632473128590475266,
  3138694544265585741965319889151882411686856246375521288195,
  3138790320852318044769815838439330903121704838266341195776,
  3138790322313752778163716522624217298092146645614108966917,
  3138790322313819681760446774474250667076845730739666583554,
  3138790322313819682100718756643015735856434601995983290369,
  3138790322313931186166993776758887622555351659921696587777,
  3138790322313953487933044600441703083491376942562698100739,
  3138790323775321319091344500381076964983946963972979392514,
  3138790323775388222688059175261307775934209504276165787651,
  3138790323775410523433262898260536009012822046280526168067,
  3138790323775432823838179061883508500864922750723090055171,
  3138790323775477425668868874644449523308633559189088927746,
  3138790325236778353570715697278639384067899698533695193092,
  3138790325236889860018967285761851143515014542580141621250,
  3138790326698346894158061308114561796459038793716662894594,
  3138790326698391497009587837044598721712189594977871953922,
  3138790328159826229722918595011517865562742654739167674371,
  3138886101823622162483196445177390683127816257424666820610,
  3138886103285123799473816996539366423839255647415940972547,
  3138886103285213003135160275904002099846040220161007779842]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch23 : batch23.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch24 : List ℕ := [
  3138886103285235304220641173448085725823594189824012288002,
  3138886103285235304560928732745110886628861665349948637186,
  3138886104746536233143355866111755696630955659185967431684,
  3138886104746558534569108745903828927069562917152364986370,
  3138886104746558534569113938200687461897191447648694272002,
  3138886104746558534569119130497543578873180185936720592898,
  3138886104746580835314307276526964418121842878312081489922,
  3138886104746603136059510999446966906537830874931200819202,
  3138886104746603136399803751040848184300640344667159101442,
  3138886104746625436804709530070104815460197372377224740866,
  3138886104746692340401429397326423532678172676874435788802,
  3138886104746714641146627927949567486284978887075230351363,
  3138886104746736941891831650869566347905060451303890845698,
  3138886104746736942232108825493647485466626424347776221187,
  3138886104746759242637030181571937255081864358916073422850,
  3138886104746781543382223519818989675588157884376375656450,
  3138886104746781543382233904412709163095054737577336930306,
  3138886104746781543722516271412875789072693682606944059395,
  3138886106208060171219452122562494158797798844480063045635,
  3138886106208127074475894815273959900968472513526932668418,
  3138886106208216278137248479153085693042069705775265316866,
  3138886106208216278137248479232310228741980866900345978882,
  3138886107669606410381034469012623853188093596261658361859,
  3138886107669628710785945440417968390615363388165748588547,
  3138886107669628710785945440417969599578076772425909043203,
  3138886107669717916488998498198811660755760860886319923203,
  3138981884256338714206377519142119524323236780444670525442,
  3138981884256361015632145975903995312833174071389448339457,
  3138981884256405616782255477932476550275437208713415655426,
  3138981884256427918208023934615124176289556906142654169089,
  3138981884256517121188818057186916063825273170873826050049,
  3138981884256517121529095231810995992442572503735555358721,
  3138981884256539422274293762434137528179292177650042699778,
  3138981885717862652282478967968941057036066401438180540418,
  3138981885717862652282478967968944683831972833828639375362,
  3138981885717907254113153203839302848164091697868724011011,
  3138981885717907254453435570681016775909108400101701877761,
  3138981885718018759200275324638761962720421496431078309891,
  3138981885718041059605191488340967452863853099195809562625,
  3138981885718041059605191488340967452863853099195809562626,
  3138981885718063360690672385885043825249594204077896794114,
  3138981885718063360690672385885046243119680740364204212227,
  3138981885718063360690682770557987848456402218403938729986,
  3138981885718063361030954752805981079750255427253799452674,
  3138981887179386590358585609171856540701048499380485980163,
  3138981887179408891444061314339846215726449992094695391235,
  3138981887179431192529537019507843144362111093667826663425,
  3138981887179542696936094406544652285598582862925451722754,
  3138981887179564998021575304009500495451612886135990353922,
  3138981887179564998021575304009502913321699422422297640961,
  3138981887179564998021580496464815355307770091819407540227,
  3138981888640932829860439937790756139611105194991012708354,
  3138981890102389864680103886361426789990971608543065767939,
  3139077665227665133345505813375395208884593567255220224001,
  3139077665227888141818333027993533214449560851161597313025,
  3139077665227910442903819117913696284177194824133557649409,
  3139077665227910442903824310210558445800729787020345704450,
  3139077666689166771016696290796873413095973292448791429121,
  3139077666689322876913645546703877719501278157185357217794,
  3139077668150646106581548385396972156334762007235127443459,
  3139077668150668407667029282861826410890678487278441234434,
  3139077668150668407667039667534769225190113349578336337923,
  3139077668150690708412227813564196109123215754708467875843,
  3139077668150735310583199993246067132457328177491447611396,
  3139077668150824514244553657283649249559454044926868160516,
  3139077668150846814989752187906789576333460334581194719234,
  3139077668150846814989752187906790785277726974763350654978,
  3139077668150846815330024170154788852311753256185826017282,
  3139077668150869116075222700698701016571495208246608953345,
  3139077668150869116075227893074787713913388076336482123778,
  3139077668150913718246189688162942876518063334230954639363,
  3139077669612192346083418290985677940130501912292497850370,
  3139077669612236947914092526856034895518354136150426550275,
  3139077669612348452660927088358473685028036275837463592962,
  3139173446198969251399153210064590894264302816793223987201,
  3139173446198991552484628915232581778233970949689589399553,
  3139173447660448587644585615397143377856992978122830151683,
  3139173447660693897202883342886416150434086400715550654465,
  3139173447660693897543165709807354613879014264073609248769,
  3139173450583719473290457636134889766927747556713156739075,
  3139173452044953499296996426117453227712124452428849512450,
  3139173452044975800382487708334480876933379924573905256451,
  3139269228632020316342011637119693043921263083630251769857,
  3139269230093298945200082148408382545189216929061338775553,
  3139269230093343546690479209654665616625762788734304157697,
  3139269230093432750351838065909878106041252849072509976577,
  3138311413072660373326887633400728560363331873023012995076,
  3138311413073017189333468103471276951410368673014331310084,
  3138311414534139711273721488585798757552608974781009788928,
  3138311414534541126048424507486089373965747588488579153920,
  3138407192582574358796471865764758855175446653853514301443,
  3138407192582730466394838148573315222614179494214867517442,
  3138407194044031394636982915019021569152898880614823067650,
  3138407195505533032308163007767558167972216895534646001665,
  3138407195505599934543758599716204892993753798038876487682,
  3138407195505599934884040966557917611794503860089698680833]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch24 : batch24.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch25 : List ℕ := [
  3138407195505599935224323333478853657387791931239454375936,
  3138407195505689138545410207565303495893779656607650840577,
  3138407195505689138545415400020618355768383606369072545796,
  3138407195505689138885682189892522471831810666764748095489,
  3138407195505711439971163087436604888883544740323601317890,
  3138407195505733740376100020405470262963221522302881923074,
  3138407195505733740716356425762887889774189139663754723329,
  3138407195505778341866481504602721404888353115299771613185,
  3138407196967012368893877780021047906084015024118159409153,
  3138407196967235377366704994718412865237426749513929031681,
  3138407196967279979197379230509547702795454348533084356608,
  3138502975015491619608431860754122439688769556949290418179,
  3138502976476904053277970730168051760637587717063765557248,
  3138502976476993256258764852660615485659039644201393487873,
  3138694544265541137752658700162006144219474275618351316996,
  3138694544265585741965319889151882411705302990453525807107,
  3138694544265608042370230860477996368729775164399760343043,
  3138694545727042776104408719128506367288987629422169391106,
  3138790320852451849921576948396141323848344708038934167554,
  3138790322313775079929756961554858155381672807815203618818,
  3138790322313886585016879082354312434197829533804943081474,
  3138790322313908885421795246056517924322814392491669880832,
  3138790322313908885421795246056517924322814392491670011906,
  3138790322313931186166998969134973110989871375985422860290,
  3138790322313931186847563702897623084309729405290152165378,
  3138790322313953487252490251272771388752595870354778718210,
  3138790322313953487592767425896851317369895203216508092419,
  3138790323775232115089698084749613570137458370879605211139,
  3138790323775299018005868795133854291685661317014606872579,
  3138790323775410522752698164260202757057544156221312040962,
  3138790323775455124923665151724449452762732098856277016579,
  3138790323775477426009151241644616149286272504218696056835,
  3138790325236845256827153197614019637822500395594842996738,
  3138790325236889859678679726544054145242458148725753741314,
  3138790325236889860018967285761849934533854414241976713219,
  3138790325236912160764165816384991470289020832234468442114,
  3138790326698324592732298043728772705254100882705749278723,
  3138790326698413798775628276133694695049084304027889532930,
  3138886101823577560992804576227966146518898928248030658561,
  3138886101823755967634936785788308221645326793738547527681,
  3138886101823755967634947170461258289536574520819359973377,
  3138886103285056896897923460699976259449821056366968864770,
  3138886103285056897238205827620915931839015559907183394817,
  3138886103285079197983409550620142955973361461729387839490,
  3138886103285101499068890448164221746210742358819777773570,
  3138886103285123800154381730302013979307473884512367509506,
  3138886103285213003815719817449021700852534056562951749635,
  3138886103285235304560923540289791191032531387093916811265,
  3138886104746558533888559589110977885006681744357552717828,
  3138886104746558534228836763655834486868336556276357431300,
  3138886104746558534569113938200685044045551655440391307266,
  3138886104746580834974030101982112652018807883043896066051,
  3138886104746580835314312468823825370838004689172722647042,
  3138886104746580835314312468823827788689644481381025415169,
  3138886104746603136059505807150105953840115808148564115458,
  3138886104746603136059510999446964488667744338644893466627,
  3138886104746603136059521384119912138707352273517403275267,
  3138886104746736941551549283948625466571599307581520576515,
  3138886104746736941891831650869566347886613707225886392322,
  3138886104746736941891831650869566347905060451303890780162,
  3138886104746736941891831650948792092530791508533122990083,
  3138886104746736942232108825493643858652273247879312867330,
  3138886104746759242637024989116622395207260409154651783169,
  3138886104746759242637030181492704256808980204671910248450,
  3138886104746759242977317740789734253354420752770461368323,
  3138886104746759243317594915413812973045900189528039325699,
  3138886104746759243317594915413814181990166829710195326979,
  3138886104746781543722516271412875789072693682606944059394,
  3138886104746803844807991976660096044500892793279009357828,
  3138886106208127073795324889135223230306721616132330127363,
  3138886106208127074475894815194728111639854999464925429762,
  3138886106208216279158090387698269502156115950920509063171,
  3138886106208216279158090387698269502156115950920509063172,
  3138886106208238578882447009855454182348787077101140475906,
  3138886106208260879967922715102674437758539443695201255426,
  3138886107669628710785950632794056296919969640515782213636,
  3138886107669628711126227807259679900527187042268428271618,
  3138886107669651012211703512506902573807025945148796272642,
  3138886107669695615063235233733796824961985380802183135234,
  3138886107669717916148716131277874406273546381788421718019,
  3138886107669717916488993305901954334890845714650151157764,
  3138886107669740216893914661901015941991819311624904409090,
  3138886109131219553819901416402497702453204008876122472452,
  3138981884256517121529095231811000828182745576308169998337,
  3138981884256539422274293762434142363882571762066648170497,
  3138981884256561723019487100681195993333131927709106339841,
  3138981884256584024104978382898220015758480967463703183362,
  3138981885717884953708242232433958310736821905964633784322,
  3138981885717884953708242232433963146458548234459243839489,
  3138981885717907254113153203839301639238271801764572463105,
  3138981885717907254113168780809106615161241626951255687171,
  3138981885718041059945473855182672918072790296465714085889,
  3138981885718041059945473855261902289512874530163409649667,
  3138981885718041059945473855261907125271494346814028677122,
  3138981885718063360350390018884880826067861691438748368897,
  3138981885718085661776153283429122615486975101168286662658]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch25 : batch25.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch26 : List ℕ := [
  3138981887179364289273104711627777750445220858212091461635,
  3138981887179386590018303242330146239751938229537966686211,
  3138981887179386590698862783795934051448261295955907936258,
  3138981887179408891103778947418907752263075384658632146947,
  3138981887179542697276387158138532354417125692479254134787,
  3138981887179564998021580496385589610663592290512170942466,
  3139077665227665133345500620999306093672614162879039569920,
  3139077665227665133685793372593189789305510168901305270273,
  3139077665227709735176180049166524001776628197597609492481,
  3139077665227732035921383772086524072322529657930421469185,
  3139077665227843540327946351420191748386629957684375617537,
  3139077665227888142158620587290559584180648222791685210114,
  3139077666689144469590927834034996415623322617243853160450,
  3139077666689166770336121172282052462943969319172618485761,
  3139077666689166770336126364658143996026035259835106492418,
  3139077666689166770336131557034228275497841591638672375811,
  3139077666689189071761894821420014948814246222285274120193,
  3139077666689322876913655931297594789156535218178015920130,
  3139077666689345177999126444247962554404652022952513273858,
  3139077666689389779829805872415184089304572490061541834754,
  3139077666689412080575004403038318371412585811039102468098,
  3139077668150668407667024090485737295678699082902260580353,
  3139077668150713009157431536484192552854764038572816498691,
  3139077668150846814989746995530704087935834106673477419010,
  3139077668150869116415510259995726177376762683772545302531,
  3139077668150891417160703598322005551471500650722240069635,
  3139077669612214646488324070014932153401525659638251618307,
  3139077669612214646828606436856646081183435850027238588417,
  3139077669612326151575451383111247384933844196488632369155,
  3139077669612393054491611708822552545829765377338670022658,
  3139173446199169958786499527138652527461975739895518625792,
  3139173447660448587644585615397143377856992978122830086146,
  3139173447660493189815542218109216678859948440500044070913,
  3139173449122195534874068628011039446613744027803251408897,
  3139173449122195535214350995011206072591382972832858472450,
  3139173449122195535214356187308064607419011503329187823619,
  3139173450583451862306391451804513043308005761504109821955,
  3139173450583474163051584790130796044198650160844263161858,
  3139173452044953499297001618414311762539752982925178798082,
  3139173452045042702958355282451898715400498667011218505730,
  3139173452045042703298637649372829925216720177432350720003,
  3139173452045131907300278872628216294238555535737090113538,
  3139269228631752706038510186631193247209823759215326691329,
  3139269230093254343369418297210964777286446391034842021890,
  3138119849668550500228982673412534843557812976057472942084,
  3138119849668795810808158655762683238715058833764066623494,
  3138311413072727276243053151408886211383995127536604643330,
  3138311413072950286417292200710944696743206298060832604162,
  3138311414534228914254515611078360064722421109710335016961,
  3138407194044254404130657230479203127603807580344929189890,
  3138407195505577633798560069013838821575569707077313200130,
  3138407195505599934543758599636976730479489460445332537345,
  3138407195505599935224323333558081819902056268832998326273,
  3138407195505689138205117455971417382409243858377082306561,
  3138407195505689138885692574486241959357154264043714019330,
  3138407195505711439290619122940618426314285066701884522499,
  3138407195505711439630885912891753122780509745055415894018,
  3138407195505711439971168279812691586243884352491479072771,
  3138407195505756041461565340979746495147719130492896051202,
  3138407196967101572214943884761602444529233623819340840961,
  3138407196967302279942577761132689238513727278369567113217,
  3138502975015402414585938344359843654507497373781740126211,
  3138502976476859451107008935079896598014465715091288457217,
  3138502976476904053277970730247279923151852054657309507585,
  3138502976476993256258764852660615485659039644201393487872,
  3138502976476993256939334778957808481386212704939092901891,
  3138598755986773437257157901523488307333016211730557140996,
  3138694542804039501442602882721136701819528101962885201921,
  3138694542804084103953852236947864327015295336664669454337,
  3138694542804084104294134603868802790460223200022728114177,
  3138694542804084104634416970868969416456308889130339762178,
  3138694544265541138773505800924821534572704609770531815426,
  3138694544265541138773510993300907022988777581756253569027,
  3138694544265585741284755155230777322264289437987855499266,
  3138694544265585741625037522151715785727664045423918678018,
  3138694544265585741965319889072654249172591908781977337858,
  3138694544265608042370236052774856112501670335078245498883,
  3138694544265608042710513227398934832174703027757818937346,
  3138790320852251142193937879648971459299417873711288844289,
  3138790320852273442598859235727260019988835912175434629122,
  3138790322313730478099077533387639038351838876992482344962,
  3138790322313797380334673125336288181225015571705015533570,
  3138790322313819681420159215177225506290024999291734687746,
  3138790322313841982165357745879591577726655834331302559746,
  3138790322313998089083164487143134388824887806967477993474,
  3138790323775299017665576043539973013959745335434657562626,
  3138790323775299018005863602836998174746566066882589458435,
  3138790323775299018346161546727737987318557323036872572932,
  3138790323775388222007494441419430849044353777560048467969,
  3138790323775410522752698164339430919571808493814855925761,
  3138790323775432823497891502665711502592366356868702044162,
  3138790323775432823497896694962570037419994887365031526404,
  3138790323775432823838179061804282756239191693493857910785,
  3138790323775432824178461428804449382216830638523464974338,
  3138790325236800654656196594901946336819544933217629077508,
  3138790325236822956081959859366964799446120333848233541635]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch26 : batch26.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch27 : List ℕ := [
  3138790325236845256146593656227455152881821850119826407428,
  3138790325236912160764160624088132935424498813582130118659,
  3138790325236934461509364347008133006007293762070951198723,
  3138790325236934461849651906305158166812561237596887547908,
  3138790326698324592732298043807999658805651836039132708868,
  3138790326698346893477496574431141194560818254031624437764,
  3138790326698413798435345909212756231604156440669830873092,
  3138790326698436099180549632132756302186951389158651953156,
  3138790328159848531148676667100450839828585315618064007170,
  3138790328159848531488959034021389303273513178976122667010,
  3138790328159915436106531194337379527783814067757531627523,
  3138886101823711366144539724542027568060420726273884782593,
  3138886103285056897238211019997001420236641787814900695041,
  3138886103285101498728608081243278447025641422889104408577,
  3138886103285101498728608081243283282765814495461719113730,
  3138886103285101498728618465916224888120982717579458347010,
  3138886103285235304220651558041801586553031354712519376897,
  3138886103285235304560928732665879097300244151287941660676,
  3138886103285257605306122070992165725005241727096558157826,
  3138886103285279906051325793912165795551143187429370068993,
  3138886103285279906391602968536239679502449551614333452290,
  3138886104746558534228826378903662301128817460278766829570,
  3138886104746558534569108745903827718143743021048213569538,
  3138886104746580835314312468823827788689644481381025611779,
  3138886104746603136399798558743992067343098350457137168386,
  3138886104746603136399808943337706719128268875163488452611,
  3138886104746736941891826458572706604114718536547401170947,
  3138886104746759242296747814571769420159958773704310358018,
  3138886104746759242637035373789567627376781807740854304770,
  3138886104746759242637040566165654324718674675830727540739,
  3138886104746781543382223519818989675588157884376375590914,
  3138886104746781543722521463788962486433033294774821814275,
  3138886106208127073455047714511143301670975539192596168707,
  3138886106208127074475889622897873203626579645437059432450,
  3138886106208216278137248479232313855556334043368809201666,
  3138886106208283181393696364240639341498902883094164176899,
  3138886107669606410381039661388710550529986464351531597828,
  3138886107669628711126227807259679900527187042268428206082,
  3138886107669695615403517600654734079481093348056090443779,
  3138886107669717916488998498198812869718474245146480377859,
  3138886107669740217234197028821953196474033790722802614275,
  3138886109131108047711932194919452568965281365781278523395,
  3138981884256361015632135591231051289607919312985401819137,
  3138981884256383316377344506527136848551447001225931030529,
  3138981884256405617122537844774188060131920630582081716225,
  3138981884256539422274288570058055666540678893976774934528,
  3138981884256539422614570936978990503208147069022379343873,
  3138981884256584023764685631304336320125584961441437614081,
  3138981884256584023764690823680424226411744469713466654721,
  3138981885717862651942196601127230756086956131595661312002,
  3138981885717862652282478967968945892776239474010795311106,
  3138981885717884953027677498592081383810072691092507295746,
  3138981885717884953708237040137100984835013271572455784449,
  3138981885717929554858372503808334848221407424877611614212,
  3138981885717996458114794427094685590371573879705000116225,
  3138981885718041060285751029885983427074440503207294894083,
  3138981885718041060285756222182841961902069033703624245252,
  3138981885718063361030965137478926311919776825840001974275,
  3138981885718085661095588549508017526064408292780621004801,
  3138981885718085661776158475725984777110510064055074717698,
  3138981887179341988187623814083694124467666888549086822403,
  3138981887179341988868183355549484354034076491253335490562,
  3138981887179364289613381886172629516566702597558281535491,
  3138981887179386590358580416795766216544802454822149390338,
  3138981887179386590358580416874998005873419968884156694531,
  3138981887179520396190895875921511958806129829193120382977,
  3138981887179542697276376773465590749043510726283510448131,
  3138981887179564998361862863306528074126966897948234186755,
  3138981887179564998361868055682611144654506589569644134404,
  3138981887179587299107066586305756307187132695874590048259,
  3138981887179587299447338568553749538462539160646446252035,
  3138981887179609600192537099176886238440639017910314237955,
  3138981888641088936778246679054292906024897454872417566723,
  3139077665227687434430991903216333742875422890946090795009,
  3139077665227865841073134497370392887657107817429266104321,
  3139077665227865841413416864291331351120482424865329283073,
  3139077665227888141818333027993530796597921058953294544897,
  3139077666689144469590922641658910927225696389336135794689,
  3139077666689166770676413923875938576446951861481191604226,
  3139077666689189071421617646875163182692764482939084242947,
  3139077666689189071761900013716873483641874752781603405825,
  3139077666689211372166805792825358277315696118085212995586,
  3139077666689233673252297074963154137226780820246266150914,
  3139077666689345177658838884950937393599384547426576793601,
  3139077666689367478744324974871099254382751880216381390851,
  3139077666689389779829800680118320718736770886992597778433,
  3139077666689389779829805872415181671434485953775234547715,
  3139077668150690708752515372702764944881507810969311805441,
  3139077668150735310242902049355329737755423457623471718402,
  3139077668150869116415505067698865224660600872911904210947,
  3139077668150891417160703598322005551471500650722239873025,
  3139077669612170044317372659678949176554816241819374157829,
  3139077669612192345402848364846942478394570911002046791683,
  3139077669612393054491606516446462221673519332780333498369,
  3139173446199036154315308343399808148855617745293228015616,
  3139173446199125357296102465892371873877069672430855946240]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch27 : batch27.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch28 : List ℕ := [
  3139173446199125357636395217486248315918152813672204107777,
  3139173447660470889070343687486071516345769078273102610433,
  3139173447660693897202883342886412523638179968325091885057,
  3139173447660716198628646607351433404134841905242003832834,
  3139173450583697172545253913135662742793401654890952163330,
  3139173452044931198211515528573373228530476915156303642626,
  3139173452045131906960006890380215809315995973950302879747,
  3139269228631775007123980699502323178500223569407059984385,
  3139269228631998015256541124248554650131677256631454040065,
  3139269233016279918095842353429790448810106631803336163331,
  3139269233016458326099124799940554724280804355293732634626,
  3139269233016502928270096979701652701166467731410095734787,
  3138311413072749577668811223497816767724411019895180197890,
  3138311414534162012018935596178744060268031833700024287233,
  3138311414534206613509317080534447900444232413571547561985,
  3138311414534251214999714141701500391514874143442666291202,
  3138311414534251214999719334077588297801033651714695397378,
  3138311414534429622322442239122555090058168675485912170498,
  3138311414534429622322447431419414833830063846164397391875,
  3138311414534451923067640769666468463262177267728850911233,
  3138311414534474223812828915616664766810928798979131080705,
  3138311414534474224153111282616832601732834384190894145537,
  3138311414534518825303225976862949047173294554756248076289,
  3138407194044075995787092417047505224465248554225097736196,
  3138407195505533031967885833222706401869181900266460708866,
  3138407195505533031967885833222706401887628644344465489925,
  3138407195505555333053361538390698494764669929266977734659,
  3138407195505555333053361538469926657297381010938526203909,
  3138407195505577634138842435934777285020497570435372056579,
  3138407195505599934884046158934001891266310191893264433153,
  3138407195505733740376110405157643657665454002560632913925,
  3138407195505756041121272589465090962029087462064174235649,
  3138407196967034669639071118347329698048839527354161594370,
  3138407196967257678452196276856209934074331347779133538306,
  3138502975015402415266503078201720581397353100497857576964,
  3138502975015491619268149493753955813729577355997687808002,
  3138502976476926353342604527028543323036002617595518877698,
  3138502976476993256599052411957640646445860375649325318146,
  3138694541342515563026219066973373078865864185220857692162,
  3138694542804017201037697103691877652789884537966512275458,
  3138694542804039501102320515800198238393046982682831060994,
  3138694542804106405379620693868197649516474687056695689219,
  3138694542804173307615221478034479582573102110958321696770,
  3138694544265518837688030095677600070218685602994315231235,
  3138694544265518837688030095756827023770236556327698726915,
  3138694544265518837688035288132913721112129424417571962884,
  3138694544265518838028312462598538533663613466352373891074,
  3138694544265518838028317654974624022061239694260091125763,
  3138694545727020474678650647039574602004305096881438097412,
  3138790320852474150326498304395202930930871560935682899969,
  3138790322313752779184558430931717828589219774082872213505,
  3138790322313797379654103199197552719507531314492568928260,
  3138790322313819681420154022880366971462396468795405402114,
  3138790322313975787997678397222967692301347401605058887681,
  3138790322313998088742887312519054460189141730027744100354,
  3138790323775209814004217187205534779900077473789215408132,
  3138790323775254416175178982293692360374839267969995210755,
  3138790323775276716920382705292919384509185169792199589891,
  3138790323775299016985006117401237552242261078222211022852,
  3138790323775321319091339307925762105127789758289562206209,
  3138790323775432823497896694883344292775817086057794600961,
  3138790323775432823838179061883508500864922750723089989635,
  3138790323775477425668874067020536220650526427278962163715,
  3138790323775499726754349772267757685004545434055178747907,
  3138790323775499726754354964564616219832173964551508033539,
  3138790323775499726754360157019931079688331170234925285381,
  3138790325236822955401400317901172151991177450779673067524,
  3138790325236822955741682684742883661884554360804348166147,
  3138790325236822956081959859287736636931855996254689591298,
  3138790325236845256486876023069166662775198760144501571587,
  3138790325236889860359244460385931072132313875441871060995,
  3138790326698324592392010484431746335486120022919652343810,
  3138790326698391497009582644747738977958741168377391316994,
  3138790326698391497349870203965535976231297562231779196931,
  3138790328159826230743760503398247767555240249139639975938,
  3138790328159893134680773122169222017891847222065572708354,
  3138790328159915435425971652792362344665853511719899529219,
  3138790328159915436106536386634239271574155982514021433350,
  3138886101823555260587867643259108025994141522893658750976,
  3138886101823599861737997914554249147409543327588184064001,
  3138886101823733666889738255165167894852873760006216187905,
  3138886101823755967294659611164234337657126941397574975488,
  3138886103285056896897933845372916655879169382380556550146,
  3138886103285056897578488194541854395283943423265242120193,
  3138886103285101498728623658292311585462875585669331648516,
  3138886103285101499068900832757935189070092987421977575425,
  3138886103285123799814094171163448770345088260641982283778,
  3138886103285235304560933924962740049997959218070578102274,
  3138886103285279905711048619288085866915397110489636175873,
  3138886103285279906051325793832936424092612209653670248449,
  3138886104746558534228826378903662301128817460278766960643,
  3138886104746558534228826378982890463624635053794306326531,
  3138886104746580834633742542685087491195093663439955066882,
  3138886104746580834974045678951916419015957812126427807748,
  3138886104746603136399808943337706719128268875163488387074,
  3138886104746736941891821266275848069323983494207080923138]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch28 : batch28.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch29 : List ℕ := [
  3138886104746736942232114017869732973864252652255493455875,
  3138886104746759242296742622274910885332330243207981072385,
  3138886104746759242637035373868795789891046145334398189570,
  3138886104746759242977307356116784185444726281611644403716,
  3138886104746759243317589723037722648871207400891698282498,
  3138886104746781543722511079116017254263511896188619292674,
  3138886104746781544062793445957721510509735709198363557892,
  3138886106208082472304938212482659646377072609660326150147,
  3138886106208082472304948597234828205302238529189453398021,
  3138886106208127073455042522135057813273349311284878934019,
  3138886106208127074475905199946901506323640735644671967236,
  3138886106208216278817813213074189573538816618058779623427,
  3138886106208260879967927907320303601127636996415830589441,
  3138886106208260880308210274320467809216742661081126043653,
  3138886106208260880308210274320472644975362477731745136643,
  3138886107669606410040746909794828063822910354433417314307,
  3138886107669717916148710938981015871445917851292092432386,
  3138886107669717916488998498198811660755760860886319857666,
  3138886107669740217234197028821953196510927278878811717636,
  3138886109131130348457130725542592895776181143591614316547,
  3138981882794903980131917293491444108730652010574810152960,
  3138981882794903980131917293491445317656471906678961569792,
  3138981882795037784603103284933432370361021266889074245632,
  3138981884256405617122532652477333152100198532476211200000,
  3138981884256427917867731183100473478911098310286547058689,
  3138981884256427917867736375397327177998553768210261639169,
  3138981884256539422274288570137280202259036799179860180993,
  3138981884256561723019492293057277854953298467304369586179,
  3138981884256561723359769467602133247870686639041017970689,
  3138981884256584023764701208274141296067001530706125225985,
  3138981884256584024104973190601357854134946004576915324930,
  3138981885717862652282473775592853150749906893166151499778,
  3138981885717862652282478967968941057036066401438180605954,
  3138981885717862652622766527186738055327069539370573004802,
  3138981885717884953027672306215994686468179823002634059777,
  3138981885717884953708242232354734983944283896865699954689,
  3138981885717907253772881221591310825814505129201019092995,
  3138981885717907254113163588512251707129519528845385170946,
  3138981885717907254453451147730045078624616234387318931459,
  3138981885717929554858362119135388407126066130187257675778,
  3138981885717929555198649678353185405417069268119650271235,
  3138981885717951855943832631927298638438281107748520361985,
  3138981885718018758860003342311539360004930797961526870019,
  3138981885718041059605191488261740499275408657706417029120,
  3138981885718041059945473855261907125271494346814028742658,
  3138981885718041059945479047558765660080676133232353443841,
  3138981885718063360350390018884877199271955259048289665026,
  3138981885718063360350400403557821222515656761530340704258,
  3138981885718085661435870916508184152042047237810228068354,
  3138981885718085661776163668102066638712229859572333182978,
  3138981887179408891103778947418910170151608665022943952898,
  3138981887179408891103778947498137123703159618356327514115,
  3138981887179520396190901068297593820389402880632374394882,
  3138981887179520396531178242763223468681059995139791028225,
  3138981887179542697616664332683385329445980583851590975491,
  3138981887179564998361857671009665912484985190983441547266,
  3138981887179564998361862863306524447312613721479771095045,
  3138981887179587299447338568553745911666632728255987548164,
  3138981888640865926604002437534604048352322091445404336131,
  3139077665227732035921383772086524072340976402008425988097,
  3139077665227821239582747820797051421594176923952044343297,
  3139077665227821239582747820797051421612623668030048927745,
  3139077665227843540327935966747252560864654783696934699008,
  3139077665227888141818343412666474819823175817357340999681,
  3139077666689144469590927834034997624567589257426009030657,
  3139077666689166771016696290796878248817699620943401615361,
  3139077666689211372166805792825358277315696118085213061122,
  3139077666689211372507082967449443041673168523519557009409,
  3139077666689233673252281497993350370229630891163734212609,
  3139077666689322876913645546703877719501278157185357152257,
  3139077666689345177658844077327024090941277415516450029569,
  3139077666689345177999126444247957718664478950379898568706,
  3139077666689367478404037415574074093595931148768449429505,
  3139077666689412080574999210662232883014959583131385167873,
  3139077668150668407667029282861826410890678487278441168898,
  3139077668150891417160703598322007969341587187008547291138,
  3139077668150913717905907321242003204147315574768744497154,
  3139077669612147743912456495897519150711473477929562046467,
  3139077669612170044657649834144573989087853539676171567107,
  3139077669612170044657655026520655850689573335193430032387,
  3139077669612192345402853557223029175736463779091919962116,
  3139077669612236947573804967559009734731533404702494720003,
  3139077669612348452660932280655332219855664806333792878594,
  3139077669612370754086690352823490938728791780363916836867,
  3139077669612415355577087414069772801239517743932730802179,
  3139173446198991552484639299905531846125218676770401976321,
  3139173446199169959126781894059590990906903603253577285633,
  3139173449121994826806162769391958212409577268299012866050,
  3139173449122173234128875289763980981441457533666183184386,
  3139173452044998101127686238957622412670099598488392466435,
  3139173452045176509130958300795435411268389466559811452931,
  3139173452045221111301930480556534597098319482858330423299,
  3139269233016324520266809340814813817759650053495376281602,
  3138311413072660373326898018073673792532853271609215385604,
  3138311413072771878754297313417978628507778352684984467458,
  3138311413072905683906053230998701142948258714185548201986]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch29 : batch29.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch30 : List ℕ := [
  3138311413072927984991534128542784768925812683848552906754,
  3138311413072927984991539320918870257341885655834274594819,
  3138311413072927985331811303166864697561558760788286668802,
  3138311413073017189333457718798331719240847274428128919556,
  3138311414534162012018930403881884316514583407099543650305,
  3138311414534429622322437046746469601660542447578194935810,
  3138311414534518825303231169159806373075103189148425879553,
  3138407192582708165309362443405321920774424825032194883587,
  3138407194044031394636982915019021569152898880614823264260,
  3138407194044053695382176253345303361117723383850825056258,
  3138407194044098297553148433106406173762006576617807708166,
  3138407194044254404130672807528235057115221847021004947460,
  3138407195505577633798560069013838821557122962999308746755,
  3138407195505689138545399822892355845854171721735141031937,
  3138407195505711439971173472188778283567330476503347789827,
  3138407195505756041461586110404865122019473009336849563653,
  3138407195505778341866476312305862870060724584803442262017,
  3138407196967034669639076310644188232876468057850490748930,
  3138407196967101572214954269434547676698755022405543428098,
  3138407196967190775876318318065846863456137950833622220801,
  3138502975015402415266503078201720581397353100497857642501,
  3138502975015402415606785445122656626972194427569608818690,
  3138502975015536221779393655842284855940597911858694029315,
  3138502976476881752192489832703199923970204517384763637761,
  3138502976476904052597400804108545670378634437627018903555,
  3138502976476970955853848688958413622311514473827120873473,
  3138502976477015557003984152550420532146357673798893142018,
  3138598755986728834065343813217199267686153493454019264519,
  3138694541342470962216391931786598515576804885348951031809,
  3138694541342604767708430216288259493462213110207573360642,
  3138694542804039501782885249642075165282902709398948380674,
  3138694542804106405719903060868364275494113632086302818308,
  3138694544265518837347742536459804280890395849322083287045,
  3138694544265518837688030095677598861255972218734154711042,
  3138694544265518838028312462598538533663613466352373825538,
  3138694544265518838028312462677766696177877803945917775875,
  3138694544265518838028312462677766696177877803945917841411,
  3138694544265541138433223434003883071127776746412473155587,
  3138694544265563441220116166152654178626690448449165361154,
  3138694544265585741625037522151715785709217301345914159106,
  3138694545727109680381698512523558128354360654845519691779,
  3138694545727109680721980879444496591799288518203578351619,
  3138790322313730477418512799624990273957800743791904522244,
  3138790322313730478779642267229515965241694603708599730177,
  3138790322313797381355520226019874200138161672159500599296,
  3138790322313797381355525418316733943891610098759981301760,
  3138790322313819681079866463662569973189840074941017456642,
  3138790322313931185826711409758720996596159458970093977600,
  3138790322313975788678253515817018013893435608578927198212,
  3138790322313998088402604945518887834211502784998136971265,
  3138790322313998089763734413361098013075083145851473068036,
  3138790323775232115089703277046472104965086901375934627845,
  3138790323775299018005868795133856709574194597378918744066,
  3138790323775321319091349692677933081941488958183001391107,
  3138790323775343619155967912489395132698576128324986306562,
  3138790323775343619155973104865480621096202356232703541251,
  3138790323775432823838179061804282756239191693493857976322,
  3138790323775432823838179061883510918753456031087401861123,
  3138790325236800654996484154119743335092101327072016957443,
  3138790325236822955741677492446026336001192470490174881796,
  3138790325236845256486876023069165453812485375884341182467,
  3138790325236889860018962093464992608687386012083812401155,
  3138790325236934461849646714008299631984932707100558262276,
  3138790326698346893477496574351913032046553916438080487427,
  3138790326698346893477496574431139985598104869771463983108,
  3138790326698391497009582644747738977958741168377391251458,
  3138790326698391497349865011747904394936773240990828953604,
  3138790326698391497690147378589615904848596895093508636676,
  3138790326698413797754786367667739048486195884632198709250,
  3138790326698436098840262072914959303895948251226259488771,
  3138790326698436099180549632132755093224238004898491498500,
  3138790328159848530808399492555596655800123551829557608452,
  3138790328159848531488964226397473582689979278545674993669,
  3138790328159937737192017284336775595802778939051659657221,
  3138886101823622162483180868207589334000752864628442300416,
  3138886101823733666889743447541258218990673060486547996673,
  3138886103285279906051320601536073053524810606584726388738,
  3138886103285279906391613353129961584897879685179606728707,
  3138886104746558534569108745824600764555298579558820970497,
  3138886104746580835314307276447741091347751613291152310273,
  3138886104746580835314307276447741091347751613291152310274,
  3138886104746625436804714722525420884242174474164793278468,
  3138886104746625437145002281663987302167273482295338958850,
  3138886104746714640806345560949396024585613613551013167106,
  3138886104746781543382228712115850628267426207081007644673,
  3138886104746781543722505886739924512237179315343975612419,
  3138886106208127073455042522293512929357611346289810898947,
  3138886106208127074475889622897873203626579645437059497986,
  3138886106208216278137253671529168763569609397396675395588,
  3138886106208238579903294110618269572702017411253320974339,
  3138886107669628710785950632794056296919969640515782279172,
  3138886107669740217234197028821954405436747174982963068931,
  3138886109131108046691085094235865341144762113300646494213,
  3138886109131108047371649827998511687613373477980903538692,
  3138886109131130347776565991700717177812145312979648413700,
  3138886109131241854224817580104700774708102331276541984771]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch30 : batch30.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch31 : List ℕ := [
  3138886109131241854905382313946575283727871521706352017412,
  3138886109131264155990863211490654073965252418796741885954,
  3138981882794881679046431203650507992591462479092242481153,
  3138981882795060085688594567150457601712190202747822571521,
  3138981884256361015291873993655998454761861174227133431810,
  3138981884256383316037056947309338641353070711267391799298,
  3138981884256383316377360083496935779826870601813852717059,
  3138981884256405617122532652477333152118645276554215718913,
  3138981884256427917867731183100473478892651566208542474241,
  3138981884256561723019487100681194784407312031604954988545,
  3138981884256561723359779852275078480040208037627220557826,
  3138981884256584024104967998225271156793053136487042154498,
  3138981884256606325190454088145436644372326901667305127938,
  3138981885717862652622756142513798867805094365383132151809,
  3138981885717862652622761334889883147295347441264702554114,
  3138981885717862652622766527186742891048795867865183256578,
  3138981885717862652963054086404535053599625933224960950273,
  3138981885717884953027672306295222848982444160596178141187,
  3138981885717884953027677498592081383810072691092507426819,
  3138981885717884953367959865513023474069353730919029309442,
  3138981885717884953708247424810046217004534670158658306050,
  3138981885717907254113158396136166218750340045015672389634,
  3138981885718018759200275324559532591280337262733382942722,
  3138981885718018759200275324638761962720421496431078440964,
  3138981885718041059945473855182677753794516624960324403202,
  3138981885718063360350395211260967523409754559528621604866,
  3138981885718063360690677578181904777928862526782528847874,
  3138981885718085661435876108805046313665582200697016057858,
  3138981885718085661435876108805048731517221992905318825985,
  3138981887179341988868183355549489189774249563825950195714,
  3138981887179341988868188547846342888861705021749664710658,
  3138981887179386590358601186220884843398109589588098449413,
  3138981887179408891103778947498139541591692898720639320067,
  3138981887179408891784348873636871376513270723542627221507,
  3138981887179431192189259845042214705014720619342566096900,
  3138981887179431192189265037339073239842349149838895316996,
  3138981887179520396531183435218532283852777488068437704708,
  3138981887179520396531188627515390818680406018564766924804,
  3138981887179542696936099598841507193611858216953317785603,
  3138981887179542697276376773465591958006224110543670771714,
  3138981887179609599852254732255947774995711154552255578114,
  3138981887179609599852259924552811145563512757621199503362,
  3138981888640843625518531924663465654525842776290597634052,
  3138981888640865926604007629831462583179950621941733556227,
  3138981888641111237863722384301509534620296644998015057924,
  3138981890102523671533266446170757342258071931342374993922,
  3138981890102545972278464976873127040490609198772401635331,
  3138981890102545972618747343714836132495452828432764993539,
  3138981891563913803096482509812335504949806915335231799299,
  3138981891564025308864169364374442174992801695072017088515,
  3139077665227642832600307282752254882092140533522889015298,
  3139077665227642832600312475049113416919769064019218169857,
  3139077665227687434090699151622447629390887092715522260992,
  3139077665227865841413422056667418048462375292955202387969,
  3139077665227910442903813925537613213631208388434143248385,
  3139077666689166770336126364658139160285862187262491721730,
  3139077666689211372507082967370214879158904185926013124609,
  3139077666689211372507082967370216088103170826108169060353,
  3139077666689345177658844077327025299885544055698605965313,
  3139077666689389779149235946197219256110110510995390889985,
  3139077666689389779829800680039092556222506549399053959170,
  3139077668150690708412227813484964319794598240646460702723,
  3139077668150713009497703518732190619907237064073296379906,
  3139077668150735310242907241652183436824432171469181845507,
  3139077668150824514584825639531647316593480326349343326210,
  3139077668150824514584830831907729178176753377788597403651,
  3139077668150869116415515452371809247904302375393955250179,
  3139077669612170044317383044351894408724337640405576613893,
  3139077669612170044657649834223802151602117877269715517443,
  3139077669612192345743135924064739476685574048934439190531,
  3139077669612326151915733750111420055595922854273010073603,
  3139077669612326151915738942408272545720664927936564264964,
  3139077669612326151915738942408272545739111672014568718339,
  3139077669612370753746407985902552475283863917005858177027,
  3139077669612370753746413178199412219037312343606338682882,
  3139077669612370754086690352823490938728791780363916836868,
  3139077669612393054831888883446627638706891637627784822787,
  3139077669612393054831894075822719171788957578290272698371,
  3139077672535351728003302851063031510410708815149814480900,
  3139173446198946950994247430956107309516301347593765879809,
  3139173447660426287239664259318851190390115251346229985281,
  3139173447660448588325150349159792142251031111323407974401,
  3139173447660470888730061320565136679678300903227498266626,
  3139173447660626994967303327986791683480511107898175684610,
  3139173447660716197948081873509556477226539434447881994241,
  3139173449121972526060959046471959350789495704070352240641,
  3139173450583451862306386259507654508480377231007780470786,
  3139173450583518764882253833625072346947495973445093720066,
  3139173450583652570714574485047671788296278805739779293186,
  3139173450583719473290452443758803069585854688623283437570,
  3139173452044953498956729636245549111648697392033173962756,
  3139173452044998100787403872115912111720989328645873238020,
  3139269227170340272368955740089006252105413531117539196928,
  3139269227170429475349749862581569977126865458255167127552,
  3139269230093521954013202114620399410646907146417366925314,
  3138215630639921520858497644219143531646021151382170861572]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch31 : batch31.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch32 : List ℕ := [
  3138215630640144531032757462867092481344275119078803603460,
  3138215633562924796541150581310100424917553187244082561025,
  3138215633563147804673716198353190431376635404964805836801,
  3138311413072749577328528856656106466793747494130665291778,
  3138311413072749577668811223577043721312855461384572665859,
  3138311413072749577668821608170761999893932418481382588418,
  3138311413072972586822208364333919606483840282867708166145,
  3138311414534206613169034713534282483429306852802100887553,
  3138311414534228914254525995751306505817762404400688824321,
  3138311414534451923067630384993524440018475765246799937537,
  3138407194044053695722463812563100359390279777705213067266,
  3138407194044098297212855681512520060259024034309234393089,
  3138407194044187501214517674193020220375546710729303818246,
  3138407194044187501554779271609609476582816565441562050561,
  3138407194044209802299982994608840127531515643732229849089,
  3138407194044232103385469084529008032980875945198800371715,
  3138407195505488429796918845837690286585238319667356139523,
  3138407195505577633458277702092900358112195099641250086915,
  3138407195505599934543758599716204892993753798038876553219,
  3138407195505689138545415399941390193235672524697524207620,
  3138407195505711439630896297485470192417320061970069946370,
  3138407195505800643632532328443993190871353817205865480195,
  3138407196967190775876323510362705398283766481329951637506,
  3138407196967257678452185892262492864419074286786475032578,
  3138502975015357813435818457737641720614070743074655535105,
  3138502975015402415266503078201718163508819820133545639939,
  3138502975015491619608426668378035742346876688859417182210,
  3138502975015491619608437053130211554919195705403475525636,
  3138502975015491619948714227754291483554941782343209353220,
  3138502975015513920353635583674123719197384401542262849539,
  3138502976476904053277975922544138457979480585153638793217,
  3138502976476993256939334779037036643900477042532636852228,
  3138694541342493261600455802508355825183555424772409163780,
  3138694541342515563366511818567256774480313447165118873602,
  3138694542803950298121531585525266094610779144552140013570,
  3138694542804039501102325708097055564294855617075008864258,
  3138694542804084104634411778572109672702860462529859125251,
  3138694542804106404699050767571003444863481730214844923906,
  3138694542804106405379615501492110952174581818966822453250,
  3138694544265518838028317655053852184575504031853635076100,
  3138694544265563439178421964627023397901783036066799845378,
  3138694544265585741625032329854856041974215618823438041091,
  3138694544265585741965319889072654249191038652859981856770,
  3138694544265608042370230860477997577674041804581916213251,
  3138694544265608042370236052774854903557403694896089694214,
  3138694545727020474678650647039574602004305096881438031876,
  3138694545727065076169042515988997929687402529953922711555,
  3138694547188611318052883797648181424534018281933220446211,
  3138790320852273442598854043430401485161207381679105474562,
  3138790320852451849921587332989858393503601769031592673282,
  3138790320852518752157182924859283000658420558541040812034,
  3138790322313819681760457159067965318862016255446017802243,
  3138790322313886585016873890136684479754551877188465098754,
  3138790322313886585016879082354312434197829533804943147011,
  3138790322313908885421795246135743668966992193798906740739,
  3138790322313908886102359979898392433361030326999484366849,
  3138790322313931186507270951382967551209544480939434999810,
  3138790322313931187528128436897956336265007295349366358020,
  3138790322313953487592757041223906085218820548708310155266,
  3138790323775299018005863602757770012232301729289045508097,
  3138790323775299018346135585084991406021972531654445596673,
  3138790323775343619836537838548902431938689536099897933825,
  3138790323775410523433262898181307846498557708686982217730,
  3138790323775432823497896694962572455290081423651338616834,
  3138790325236800653975626668683983921532062978593794457605,
  3138790325236822955401389933149001175214371739042243051524,
  3138790325236822955401395125445859710005106781382563233795,
  3138790325236822955401395125525086663556657734715946663939,
  3138790325236822955401395125525087872556264607132116221957,
  3138790325236934461849646713929070260489508241168849338371,
  3138790325236934461849646714008299631984932707100558262275,
  3138790326698302291646817146105463334595475623579498938370,
  3138790326698324592732298043728770287365567602341437407235,
  3138790326698346894158056115817703261631410263220333674498,
  3138790326698391496669305470123660258248814987541808775170,
  3138790326698413797754791560123051490453819809951304155142,
  3138790326698436099520831999053693556669165868256550027266,
  3138790328159848530468117125713887563832173410325203353604,
  3138790328159848531148681859476536328244658287603785760771,
  3138790329621394772011676040610588920207049741899516706821,
  3138886101823555260247585276338168353623393763431448674305,
  3138886101823711366144539724542029985930507262560192069632,
  3138886103285101498728602888867196585405474883293841358849,
  3138886103285101498728623658292311585462875585669331582980,
  3138886103285123800154371345708300536448123255910167707649,
  3138886103285213003475442642745716027591056922393985712130,
  3138886103285235304560923540289792399958351283198068359170,
  3138886103285235304560923540369020562472615620791612375044,
  3138886103285279906391613353209189747412144022773150547970,
  3138886104746580834974024909606030790417088087526637600771,
  3138886104746603135719223440229169908265274481076812873731,
  3138886104746603136059510999526192651182008676238437351427,
  3138886104746625436804704337773246280632568841880895455235,
  3138886104746625436804709530149332977974461709970768625667,
  3138886104746625437144986704614960208377585544113873453057,
  3138886104746714641146633120325650556812518578696640299011]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch32 : batch32.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch33 : List ℕ := [
  3138886104746736942232108825414419322952362086754232270850,
  3138886104746781543382228712115849419341606310976856424451,
  3138886104746781543722511079036787882804980918412919406594,
  3138886106208082472645225771700455435723809107410562613251,
  3138886106208104773390413917729876274972471799785923575811,
  3138886106208127073455042522214284766843347008696266883075,
  3138886106208216278137253671529172390383962573865138487298,
  3138886106208238579222734569073247553806990294487065198595,
  3138886106208238579563011743697331109257089547895262314499,
  3138886106208238579563011743776559271771353885488806264835,
  3138886106208238580243581669915294733507284886779257389060,
  3138886107669606410040741717418740157536750846161388208131,
  3138886107669606410040746909794829272785623738693577768964,
  3138886107669606410040752102091686598687432373085755637763,
  3138886107669651011871426337962049598759724309698454847491,
  3138886107669651012551985879427841037251953808506854932482,
  3138886107669740217234197028821953196474033790722802679812,
  3138886107669762517979395559445092314340666928350982471682,
  3138886107669762517979395559445094732229200208715294474244,
  3138886109131130348116853550997741129654699404245424308228,
  3138886109131152649882888797631525869986683572236497027074,
  3138886109131241854905382313946575283727871521706351951875,
  3138981882795037784603103284933431161435201370784922828800,
  3138981884256316413461173796142886455522897909945699827713,
  3138981884256338714206377519142114688583063707872055820290,
  3138981884256517121529100424107854527270201034231884578817,
  3138981884256539422274288570137283829073389975648323403777,
  3138981884256539422614565744761360130894782876119594139650,
  3138981884256561722679215118353975808469281021447857537024,
  3138981884256561723019487100760420529051489832912191389697,
  3138981884256561723359769467602129621074780206650559201280,
  3138981884256584023764685631304336320125584961441437679617,
  3138981884256584024104973190522133318416588099373830012929,
  3138981884256628625935647426471718436337151404903307051009,
  3138981885717929554858351734462448010696717804173669859330,
  3138981885718041059605191488261739290349588761602265743362,
  3138981885718063360350395211260962687688028231034011418625,
  3138981885718063360690677578261135358331660144740384604162,
  3138981885718085661776163668102072683396669572327103823875,
  3138981887179364289953669445390425305913439095308517933058,
  3138981887179386590018298050033287704924309699041637400579,
  3138981887179386590358580416874994379059066792415693471748,
  3138981887179386590698857591419847354106368427866034765826,
  3138981887179386590698857591419849771976454964152342118402,
  3138981887179408891444056122042992516657441278248985198594,
  3138981887179408891444071699092019610410235728274441732100,
  3138981887179431192189254652666132843431447567903312019458,
  3138981887179542697616664332762612283015978281262978924547,
  3138981887179564998021580496385587192793505754225863524354,
  3138981887179564998361857671009670748225158263556056317955,
  3138981887179564998702140037851379840230001893216419545091,
  3138981888640865926944289996752399837699058589195640799234,
  3138981888640888227689478142702598559136343400810232971267,
  3138981888641044335287839233214292764933094534206793613315,
  3138981888641044335628121600135231228378022397564852273156,
  3138981888641066635692770973886302022073676066054056738819,
  3138981890102412165425302417063796488205062131895087890437,
  3138981890102412165765579591529422509719259558090050273283,
  3138981891564047609609367894997583710692627880830495260675,
  3139077663766230398930758028506925212871092195739274739712,
  3139077663766319601911552150999488937892544122876902670336,
  3139077665227709735176180049166524001776628197597609558017,
  3139077665227709735176180049166530046424174422196370964480,
  3139077665227732035921378579789665537494901127434092183553,
  3139077666689144469590927834035001251363495689816467865602,
  3139077666689144469590933026331859786191124220312797085698,
  3139077666689144469590933026411087948705388557906341036034,
  3139077666689144469931215393252794622840145651280397041666,
  3139077666689166771016696290796874622021793188552942845953,
  3139077666689189071421607262202217950523243084352881786883,
  3139077666689211372507098544340013810434327786513934811138,
  3139077666689233673592563864914288833674558754521793069058,
  3139077666689233673592574249587234065844080153107995459587,
  3139077666689389779149235946197215629314204078604932120577,
  3139077666689389779489523505494243207989558090417175887874,
  3139077666689412080234722036117381116893477843785195290626,
  3139077666689412080234722036117381116911924587863199678465,
  3139077666689412080574999210662232883014959583131385102337,
  3139077666689412080574999210741464672325130353115387953154,
  3139077666689412080575004403038323207152758883611717173250,
  3139077668150646106921825559941822713530423850477166034946,
  3139077668150646106921830752238686084098225453546109960194,
  3139077668150668407326741723564798832215324475466197401601,
  3139077668150668407667024090564969084988869852886263365634,
  3139077668150668407667039667534771643041753141786639237123,
  3139077668150690708752520565078848015427494246668726337539,
  3139077668150713009837991077949986409235526817745528455170,
  3139077668150846815330024170154790061256019896367981953026,
  3139077668150869116075227893074784087117481643946023485443,
  3139077668150891417160708790618867713095035613609027928066,
  3139077668150891417500985965242944014916428514080298532865,
  3139077668150913717905912513538861738974944105265073782786,
  3139077669612192345402853557143801013222199441498376011779,
  3139077669612192346083413098688819405302873381796168630275,
  3139077669612236947573804967559015779415973117457265295363,
  3139077669612236947573810159935096432054979528714363437060]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch33 : batch33.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch34 : List ℕ := [
  3139077669612370754086695545120349473556420310860246056963,
  3139077672535195619384084275115574264221119412728563400707,
  3139173446198946950653949487065362661204137018866868125697,
  3139173446198991552484628915232581778233970949689589334017,
  3139173446199013853570115005073525147964973345953074610176,
  3139173446199147658041300996515512200669522706163187286016,
  3139173446199169959126787086435672852527070142848840204289,
  3139173446199214560617178955305871644491809670718239899649,
  3139173446199214560617189339978813249865424636913983455233,
  3139173446199214560957466514602894387426990609957868765185,
  3139173447660448587984862789941995143960027973391015510017,
  3139173449122195534874068628011035819817837595412792573953,
  3139173450583451861625826718041864278913967628303531868164,
  3139173450583451861966114277259661277204970766235924332548,
  3139173450583719473971017177679908159008421497010949292036,
  3139173452044953498956714059196513555322929948888635047939,
  3139173452045221111301920095883592991743151260740591386628,
  3139269227170206467217215399478081460014536874100745666561,
  3139269227170563280501505780162286446919799595156969455617,
  3139269228631730405293316848304910246319179359875173285889,
  3139269228631841909359586676044689391047104069190256459778,
  3139269228631931113020955916972847112632115528114664669186,
  3139269228632042617087210167742833370713716117362583109633,
  3139269230093254343029125545617077454857643952622117617666,
  3139269233016235316265178502311605679180220248021002452996,
  3139269233016547530100766023195931421785400080297233842180,
  3138119849668595102059651716906807519473858868111835824132,
  3138311411611203338166956894958147749217151942242509029379,
  3138311413072727276583335518329823465884656350712507432962,
  3138311413072749577328528856656105257867927598026513940482,
  3138311413072749577668811223497816767724411019895180001281,
  3138311413072927984991528936245926234098184153352223490049,
  3138311413072927985331816495463722023463367395180464537602,
  3138311413072950286077015026086863559163193580938942775298,
  3138311414534273516085200231621667088038414548805085462531,
  3138311414534407321236966533875334834648416308891851587587,
  3138407194044053694361329152582487970782939793776649011202,
  3138407194044053695722458620266238197748298070740420493314,
  3138407194044075996467657150889378524540751104472751767554,
  3138407194044075996467662343186240686182732811437544341506,
  3138407194044098296532290947670645551257701587957428879362,
  3138407194044187501214517674193020220375546710729303687172,
  3138407194044187502235338813233858449084734867775214944258,
  3138407194044209802299982994608836500717162467263766560770,
  3138407194044209802299982994608840127531515643732229914626,
  3138407194044209802299982994688068290045779981325773864963,
  3138407194044209803320830095450883680435903803633963335684,
  3138407194044232103045181525231978036435435397100249251842,
  3138407195505533031627598274004909403615072250490077413380,
  3138407195505599934884040966557915193942864067881395847169,
  3138407195505599934884040966557917611812950604167703265283,
  3138407195505599934884051351310091006478289596269445218308,
  3138407195505689138545415400020618355768383606369072545795,
  3138407195505689138885687382268609169173703534854621331458,
  3138407195505733740376079251138807961138443062724020895745,
  3138407196967235377366715379312129934892683810506587602946,
  3138502975015491619608442245506298252261088573493348761605,
  3138502975015536221439106096466030323695246202635062181889,
  3138502976476926353342604526949315160521738280001974927361,
  3138502976476948653747520690651519441739349986662554959877,
  3138502976476993256258764852660615485659039644201393553409,
  3138598755986728833725066638593119339068854160592289824772,
  3138598755986795738682921165909278607463774018845622239235,
  3138598763294281624251954859383622771900435067987273285635,
  3138598763294281624592237226383789397878074013016880414724,
  3138694541342604768048712583288426119439852055237180358658,
  3138694541342649368858555295286548124697532609004531122177,
  3138694542804017200357121985177057911600593948950499852291,
  3138694542804039501102320515800197029467227086578679578626,
  3138694542804061803548936073324889417274661351857793892354,
  3138694542804084104294134604027259115507198619287820533763,
  3138694542804084104634416970868968207530488993026188345346,
  3138694544265496536602549198133521279981304705903925362692,
  3138694544265563439518704331547961861365157643502863024130,
  3138694544265608042370230860477997577674041804581916213250,
  3138694544265608042710518419775022738479309280107852627972,
  3138694544265608043050805979151277270743107733409488863237,
  3138694545727087379636505174355733870399224955134770511876,
  3138790320852206540363263643857839039611476810978440937474,
  3138790320852251141853660705104119693196382878443103485954,
  3138790320852251142193937879648971459299417873711288778753,
  3138790322313752778163721714921075832919775176110438252549,
  3138790322313775079929756961554858155381672807815203684355,
  3138790322313841982165362938255678275068548702421175795715,
  3138790322313886585016879082354314852067916070091250434050,
  3138790322313908885081512879135579460877886529133611220992,
  3138790322313953486912197499678887693119699864332513083393,
  3138790322313953487252474674302967621755445941272246976514,
  3138790323775232115089698084749613570137458370879605342212,
  3138790323775276716920387897589776710410993804184377327619,
  3138790323775299018005863602836995756858032786518277652483,
  3138790323775321318410769381866254805924569838670659551234,
  3138790323775343619496255471627963968475314928663834755073,
  3138790323775388222688059175261306566989942864094009851907,
  3138790323775410522752703356636287036529350488024877989891,
  3138790323775432823838184254180367035692551281219419275267]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch34 : batch34.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch35 : List ℕ := [
  3138790323775432824859031355101641168999737059079008452612,
  3138790323775455124923654767130731174181655141759467094019,
  3138790325236822955061117951059464268949047205379470229510,
  3138790325236822955741677492366796964542661492714474930178,
  3138790325236845256146593656148228199330270896786442911747,
  3138790325236845256486881215445252151154378243974214418437,
  3138790325236845256827153197614018428896680499490691579906,
  3138790325236845256827173967118362800357271947407868133383,
  3138790325236912160423878257167195680960731078562236432386,
  3138790325236912160764160624088132935461392301738139222019,
  3138790325236912161444730550306097768637407536726285647876,
  3138790325236934461509364347008133006007293762070951133187,
  3138790325236934461849641521632211725661879710672520118275,
  3138790326698302291646817146184690288183920065068891537411,
  3138790326698302292327387072323428167808384346723654467587,
  3138790326698324593072580410570483006203211152548268507139,
  3138790326698324593412862777570649632162403353499871117315,
  3138790326698391497690147378589615904848596895093508636675,
  3138790326698413798435351101509615975394498355426320613379,
  3138790326698413798435351101588844137908762693019864563715,
  3138790326698436099180549632211982046794235702309879447555,
  3138790329621394772692240774373237684619534619178099113988,
  3138886101823622162483201637474249217955444787920996106242,
  3138886101823711366144539724542029985930507262560192135168,
  3138886101823711366144544916918114265402313594363758149634,
  3138886101823711366144544916918114265402313594363758215170,
  3138886101823778268380150893381258360082475981152171950081,
  3138886103285079197983414742916996655060816919653102419970,
  3138886103285079198663969092085931976595504424251480571904,
  3138886103285123799473827381291539818523041383595687510021,
  3138886103285213003135160275824777564127682314957922467841,
  3138886103285235304560923540369024189268522053182070882305,
  3138886103285257604625562529367917961466036809023065653248,
  3138886103285279906391613353209189747412144022773150679043,
  3138886104746558533888544012061952000179707190436247666691,
  3138886104746558534228826378982889254698815157690154844162,
  3138886104746580834974040486655057884188329281630098522116,
  3138886104746580835654589643368678345866859580545059422209,
  3138886104746603135719223440229169908265274481076812808193,
  3138886104746603135719228632605257814551433989348841979906,
  3138886104746603136059510999446965697593564234749044752386,
  3138886104746625436804704337773249907446922018349358743554,
  3138886104746625436804709530070104815460197372377224740867,
  3138886104746625436804709530070107233348730652741536546818,
  3138886104746625436804719914822279419069803004661122564100,
  3138886104746625437144986704614958999470212392087726424065,
  3138886104746714640806340368731769279086602597116690923521,
  3138886104746714641146627927949565068396445606710918545412,
  3138886104746714641146633120325651765738338474800791781381,
  3138886104746736941891826458572705395188898640443249819651,
  3138886104746759242977307356037559649726368376408559026178,
  3138886106208082472645225771779682389293806804821950693379,
  3138886106208104772709843991591144440050893974963935674371,
  3138886106208104773390408725433021366959196445758057512962,
  3138886106208149374540523419679136603510730208375268802562,
  3138886106208216278137253671529168763569609397396675198978,
  3138886106208216278477536038450112062773157077405353017346,
  3138886106208216278817813213074189573538816618058779623426,
  3138886107669584109295553571468543854006446058989112492035,
  3138886107669606410040752102170914761201696710679299588100,
  3138886107669628711466510174180619572916381545808642867202,
  3138886107669651011871426337962049598759724309698454913027,
  3138886107669695614722952866812858361498610773366119956482,
  3138886107669695615063235233733795616036165484698031783938,
  3138886107669695615403512408357875544653464817559761158146,
  3138886107669740216893914661901015941973372567546899890179,
  3138886107669740217234202221198038684871660018630519848963,
  3138886107669762517979395559445094732229200208715294408707,
  3138981882794903979791655695837163111388776278301002661890,
  3138981882795037784943406421121027091001628109305237176322,
  3138981884256361015632151168200853847660802601885777625089,
  3138981884256383316037051754933248317215271410787059662848,
  3138981884256383316377334121854192825326192242821884510209,
  3138981884256383316377344506527135639625627105121779679233,
  3138981884256405617122537844774186851224547478555934818305,
  3138981884256539422274288570137278993351663647153713283073,
  3138981884256561723019492292978053319234940562101284208641,
  3138981884256561723019492293057283899619291435981135380481,
  3138981884256561723359774659978217527342492970844584050691,
  3138981885717862652622756142593024612467718910768373268482,
  3138981885717884953367954673136939194615994143193467944962,
  3138981885718041059605196680637825987691481629692138913794,
  3138981885718085661435876108805046313665582200697015992322,
  3138981885718085661435876108805047522591402096801167540226,
  3138981885718085661776163668102073892340936212509259759618,
  3138981885718085662116435650270832916417638626932801372162,
  3138981887179364289273094326875605564705701762214500990978,
  3138981887179364289273094326954832518294146203703893524482,
  3138981887179364289273094326954833727219966099808045072388,
  3138981887179386590018303242330146239751938229537966751748,
  3138981887179408891103773755122052844249800030630766149635,
  3138981887179408891444056122042992516657441278248985198593,
  3138981887179542696936099598841507193611858216953317851140,
  3138981887179564998361857671009668330373518471347753418754,
  3138981887179564998361868055682611144654506589569644068868,
  3138981887179587299447343760929837444748698668918475292674]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch35 : batch35.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch36 : List ℕ := [
  3138981887179587299447354145602782676918220067504677814276,
  3138981888640888228029765701999621302053077595971857383426,
  3138981888640910527754117131939174400988117889067547590660,
  3138981888640910528094399498780884701937228158910066753539,
  3138981888640910528434676673325737676984529794360408244227,
  3138981888641044334947567250966300742583507965539088826371,
  3138981890102523671533266446170758551183891827446526410755,
  3138981890102568273704228241258916131658653621627306344452,
  3139077665227665133345505813375396417810413463359371640833,
  3139077665227821239582742628500198931414094618054476660737,
  3139077665227888142158620587211331421666383885198141194241,
  3139077666689166770336136749331086810325470122135001661443,
  3139077666689166770676403539202989717463077286426525728769,
  3139077666689166770676408731579077623730790050620550447106,
  3139077666689211372507082967449444250617435163701712945153,
  3139077666689322876573368372159025953379796417839167340547,
  3139077666689322876573378756752743023035053478831825780738,
  3139077666689345177658849269623877790047179617518169325570,
  3139077666689367478744319782574240719555123349720052105219,
  3139077666689389779489518313197381046347576383452383182849,
  3139077666689389779829805872415181671434485953775234613251,
  3139077666689412080574999210662236509810866015521844002818,
  3139077668150668408007316842079623409163234881132829179906,
  3139077668150846815330034554827729248722654838121409511429,
  3139077668150869116415505067698866433623314257172064731139,
  3139077668150891416820426423697928040705841110068813463554,
  3139077668150913717905907321242008039887488647341359267842,
  3139077669612147743572168936679723361364736980179325648900,
  3139077669612348453001214647655498845833303751363400007683,
  3139077669612415355917380165663657705798233646059147853828,
  3139173447660515490560730364059414191334519867854475722753,
  3139173447660626994627020961065853220017136500462112374786,
  3139173447660649295712491474016223403116893097444912627713,
  3139173447660716198288364240430494940671467297805940588545,
  3139173450583496463796772936080993556691668332276699332610,
  3139173450583541065627452364248213882665768903281576411138,
  3139173450583630269969375954424531461503825772007448018946,
  3139173452044998101127681046660763877824024323914058661890,
  3139269227170295670878563871139581715496496201940903100416,
  3139269227170474076840146923827850630711771525719829741568,
  3139269231554778281105226994443907450124999822656705626114,
  3139269231554822882935906422611128985006473545687729668098,
  3139269231555001290598901309904089008575908522386811748354,
  3139269233016235316265183694608464214007848778517331738628,
  3139269233016547530100766023195931421785400080297233907716,
  3138119849668818111893639553306762028952439730854456426501,
  3138215635024381832721949189782162555019201600068082040832,
  3138215635024404133467142528108443138058206207199932678144,
  3138215635024627140919143411230428055094721616532990361600,
  3138215635024671742409530087882992847950190519109145690112,
  3138311411611470949831587813130401399745196208245677785091,
  3138311413072704975838136987706684348036469957162332028929,
  3138311413072727276583330326032964931075474564294182600706,
  3138311413072927984991534128542783559999992787744401358850,
  3138311413072950286077009833790005024354011794520617943042,
  3138311414534184312764128934505024643307036440831874859009,
  3138311414534295817170675936789655554137996145415143325697,
  3138311414534385020151480443955164511328969471138973646849,
  3138311414534496524558027446239806302529201728815613902849,
  3138407194044075996127385168641388920079697816169358983173,
  3138407194044075996467657150889382151355104280941215055875,
  3138407194044098296872573314591584014702629451315487604739,
  3138407194044098297553138048354230361208134304151753621505,
  3138407194044187501895061638689006682963253128429025001475,
  3138407194044209802640270553985093450851047456851710345221,
  3138407194044232103045197102281013592761202840244788297732,
  3138407194044232104406305800618876982275658472816635969539,
  3138407194044254404470939597400141591067182187780992303106,
  3138407195505555333053366730687557029592298459763306627073,
  3138407195505577633458277702172128520644906181312798490627,
  3138407195505599934543758599716207310863840334325183971331,
  3138502975015357813095541283113563000922591306317077643267,
  3138502975015380114181022180657641791159972203407467642884,
  3138502975015402414926215518983923583124796706643469565956,
  3138598761832713082303479780784718343178426693622517891075,
  3138694541342493261600455802508355825183555424772409229317,
  3138694541342515562685936700052434615420936321862799097859,
  3138694541342515562685936700052434615420936321862799097860,
  3138694541342537864451982331438390332548172945669306286082,
  3138694541342627068453623554693769447959748695115123818498,
  3138694541342627069474481040208759441941031405629206593540,
  3138694542803994899271646279929836447265021686252287787011,
  3138694542804039501442602882721136701837974846040889720835,
  3138694542804039501782885249642075165282902709398948380673,
  3138694542804106404699050767571005862733568266501152210945,
  3138694544265496536602544005836660327246696150965279621122,
  3138694544265518837688030095836055186284500893921242677252,
  3138694544265518838028312462756993649747875501357305856003,
  3138694544265518838028322847509167044431661237537052327942,
  3138694544265563439518709524003275512240154720848115302405,
  3138694544265563440879838991607801203542495324842815029253,
  3138694544265585742305602256152049037664495191405128417284,
  3138694544265608042370236052774856112501670335078245498882,
  3138694544265630343795994124943013622412083924848208871426,
  3138694545727020474678645454663486695699698844531404341250,
  3138694545727020474678650647039573393041591712621277577219]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch36 : batch36.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch37 : List ℕ := [
  3138694545727042775764126352207567903844059766064110731266,
  3138694545727087378615658073434462154999019201717497593858,
  3138694547188589016627120533183164170888603009640780890115,
  3138694547188611317712601430727242961089090418575161786372,
  3138694548650046050085649821693996687924717917567010832388,
  3138790320852474150666775479019282859566617637875416858626,
  3138790320852474150666785863612999929221874698868075429890,
  3138790322313775080270044520772655153654229201669591433217,
  3138790322313908885762072420759826015491271551102952243202,
  3138790322313908886102359979977623013763827944957340123138,
  3138790322313953486912197499678886484193879968228361666561,
  3138790323775276717260659879758542988097955827466840997889,
  3138790323775299017665576043460744851445480997841113677827,
  3138790323775321318070487014945316342479641975312600956932,
  3138790323775388222688059175261306566989942864094009917444,
  3138790323775388222688064367478938148247573697178951122946,
  3138790323775432824178466621259764242072987844206882160643,
  3138790323775455124583377592506652454471728960923884486657,
  3138790325236800654656196594901945127838384804879464038403,
  3138790325236800654656201787198803662666013335375793258499,
  3138790325236800654996478961743656637750208458982143721474,
  3138790325236800654996478961743657846694475099164299657218,
  3138790325236822955401389933149001175195924994964238467075,
  3138790325236822955741677492446026335982745726412170362883,
  3138790325236822955741682684822111824361925210241883144196,
  3138790325236822956081959859287736636931855996254689591299,
  3138790325236845256827168774742276103015379079317994897413,
  3138790325236889859678679726544054145224011404647749222403,
  3138790325236889859678684918920138424658924248295306199046,
  3138790325236889860018962093464992608668939268005807882242,
  3138790325236889860018967285841078097048118751835520663556,
  3138790325236889860359244460385929863169600491181710606339,
  3138790325236912160764165816305764516682129646667071389698,
  3138790325236912160764165816384991470289020832234468507652,
  3138790325236912160764165816464218423840571785567851937795,
  3138790325236934461509364347008133006007293762070951133186,
  3138790325236934461509364347008134214951560402253107068930,
  3138790325236934461849646713929071469470668369507014311939,
  3138790325236956762935132803928466328508473112462977368068,
  3138790326698302291646811953808603590842027196979018301442,
  3138790326698302292327387072323428167808384346723654533123,
  3138790326698324592732303236104858193670173854691471032324,
  3138790326698324593072575218273625680319849262234095222787,
  3138790326698346893817773748896766007093855551888421912579,
  3138790326698346893817778941272851495509928523874143731715,
  3138790326698391497349870203965537185157117458335930613762,
  3138790326698413797754786367667739048486195884632198774787,
  3138790326698413798095068734588675094061037211703950147588,
  3138790326698436098840267265211816629779310141540432838660,
  3138790328159870833595292224625142018728646428871031357442,
  3138790328159893134340490755485965624045838858889820536838,
  3138790328159915435425971652871590507198564593391447998467,
  3138886101823622162483186060504447868828381395124771586048,
  3138886101823622162483191252880532148300187726928337469442,
  3138886101823778268380145701084399825254847450655842729986,
  3138886103285056896897923460779204421964085393960512880643,
  3138886103285101498728602888946419912198012892392775122945,
  3138886103285235304560923540289791191032531387093916745729,
  3138886103285235304901205907289959025917543484149670772738,
  3138886103285235304901205907289961443806076764513982644226,
  3138886103285279906391618545506048282239772553269479833603,
  3138886104746580834974030101902888116318896721918815404035,
  3138886104746580834974030101982116278814714315434354769922,
  3138886104746580834974035294278974813660789590008688508931,
  3138886104746580835314328045872853673516619035302330597380,
  3138886104746714641146627927949566277359158990971078934530,
  3138886104746736941891826458572705395188898640443249688577,
  3138886104746736942232108825414418114008095446572076269569,
  3138886104746736942232108825493643858633826503801308348418,
  3138886104746759242296747814571769420159958773704310423554,
  3138886104746759242637030181492703047864713564489754574852,
  3138886104746759242977302163819929277431450927583778275331,
  3138886104746759242977312548413646347086707988576436781058,
  3138886106208082471624363093967837487317695484358006374404,
  3138886106208082471964645460888772323929823427169597227011,
  3138886106208104773050126358432854741000004244806454902787,
  3138886106208127073795324889135223230306721616132330061827,
  3138886106208260880648497833617494178947830032711213613059,
  3138886107669606410381024084339681038907105478039767777283,
  3138886107669628710785940248041881693273470520075875352578,
  3138886107669628710785945440338742646008079075014521028611,
  3138886107669628710785950632714828134405705302922238263299,
  3138886107669651011871426337882821436245459972104910897154,
  3138886109131085746626456489672229895666995718822906003459,
  3138886109131219554160183783402665537375109594087885537284,
  3138886110592676588979842539518024954713171978424984633346,
  3138886110592698889725041070141166490431444908261467324418,
  3138981884256361015632140783527908615491281203299575169025,
  3138981884256383316377334121854187989586019170249269739521,
  3138981884256383316377339314151046524432094444823603544064,
  3138981884256383316717616488775131288771120106179943235584,
  3138981884256405617122532652477333152100198532476211200001,
  3138981884256405617122537844853415013738811816149478834177,
  3138981884256405617462820211695128941465381774304452247552,
  3138981884256539421934006203137115994169931134514564923392,
  3138981884256539422274288570137283829054943231570318884865]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch37 : batch37.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch38 : List ℕ := [
  3138981884256561723019492293057279063879118363408520675329,
  3138981885717840351537275244969712823957453859433820094465,
  3138981885717840351877567996563600146404703041924549148674,
  3138981885717862652282484160345032590118132342100668547075,
  3138981885717907254453440763057103473251001268191575179266,
  3138981885717907254453451147730043869680349594205162995715,
  3138981885718018758859998150014680825158855523387193065475,
  3138981885718041059605196680637821151951308557119524339715,
  3138981885718107962521351814052262942260981390822613352449,
  3138981887179341988527900988628549517403501804363740119043,
  3138981887179341988527900988628550726329321700467891535875,
  3138981887179408891103789332171082355872681016942529904644,
  3138981887179408891444061314339851051485069808745314484226,
  3138981887179431192189259845042215913940540515446717513733,
  3138981887179498095785979712298533422232695923839777144836,
  3138981887179520396531183435139308957097132967125512847362,
  3138981887179542697276376773386363795491959772950126821377,
  3138981887179542697276376773465591958006224110543670837250,
  3138981887179564998021580496385589610663592290512170876930,
  3138981887179609600192542291552977771541151702650806632451,
  3138981888640865926604018014583632351049383181653016739845,
  3138981888640910528774959040246677349373724297900622774274,
  3138981888641022033521809178798137187951761174858345906181,
  3138981888641044335628126792432089763205650928061181558788,
  3138981890102501370447785548626678552020691034251985059842,
  3138981890102545972618752536090921620856185568184473124867,
  3138981890102568274044510608179854595103581484985365004292,
  3139077665227665133685782987920243348191722130132946944001,
  3139077665227665133685793372513964044642885623516064153601,
  3139077665227687434430981518543384883909995059969429504001,
  3139077665227732035921378579789671582142447352032853721089,
  3139077665227843540327941159123334422503268067370202333185,
  3139077665227888141818333028072761376963825188755141328897,
  3139077666689144470271502952470595247927055221603248209921,
  3139077666689189071421602069905359415714061297934556889089,
  3139077666689189071421617646875163182692764482939084177411,
  3139077666689211372166816177498303509485217516671415517187,
  3139077666689345177658838884950938602543651187608732729345,
  3139077666689345177999126444247957718664478950379898699779,
  3139077668150668408007311649782764874335606350636499828737,
  3139077668150690708752515372781988271655599075990241247236,
  3139077668150735310583189608573127944972246491660015599618,
  3139077668150824514244543272610710062074372359095436148738,
  3139077668150846814989746995530708923676007179246092189698,
  3139077668150891416820421231321841343363948241978940162049,
  3139077669612170044657655026520659477485479767583888801795,
  3139077669612393055172171250367569728966172677454306902021,
  3139173446198924649908756148818307822827756957120258605057,
  3139173446199192259871996001652530248974780237573830049793,
  3139173446199236861702659852849948016877550775600326868993,
  3139173447660403985813906187229919425086985974727494238211,
  3139173447660493189475254658891419680587392046645656190978,
  3139173447660515490560730364059412982408699971750324240384,
  3139173447660649295712486281640135496849180333250887974912,
  3139173447660760800459331227894736800636482167868290924547,
  3139173449121927924230284810601602395383196736134419152898,
  3139173449121972525720676679551020887326121096634289061890,
  3139173449121994826806162769471186374905394861814552297475,
  3139173449122017127551371684767273142793189190237237575685,
  3139173449122150933383681951516927351972450623945720758277,
  3139173449122173234128870097467122446613829003169853767681,
  3139173449122173234128875289763980981423010789588178665475,
  3139173450583407260475712023637289090537998758108773908483,
  3139173450583518764882253833625072346947495973445093785602,
  3139173450583541065967739923466010880938325297135964422146,
  3139173450583630269629098779800451532868079695067714191362,
  3139173450583652570714579677344530323123907336236108578818,
  3139173450583764075121137064302106466087494951249570594819,
  3139173452044975800042200149116685087586643426823668793347,
  3139173452045176509130958300716207248735678384888262918146,
  3139173452045198810216444390636373945259218790250682023939,
  3139269228631730405293316848304910246319179359875173351426,
  3139269228631752706038515378928046946315725961217045856258,
  3139269228632042617087215360118920068055608985452456345602,
  3139269230093187440453247586826715593165270451780757782530,
  3139269230093588856589080073410760063395014007076570824706,
  3139269231554689077443868138109461962455072352152341217282,
  3139269231554822882935901230314270450178845015191400382465,
  3139269231554956688768221881657641729013363509892542005249,
  3139269231555090494260265358535383359593118378242276098050,
  3138215630639854617942337318507845624378806323469059719172,
  3138215630640211433948917788578394015425843123460378034180,
  3138215633562857893965272622519740981095266222689030078465,
  3138215633562857893965288199489545957018236047875713105921,
  3138215633563214707249578580173750943923498768931936894977,
  3138215633563214707249594157143553501994828801910317088769,
  3138311411611270241083112028372587121656738239659290951683,
  3138311414534429622322447431419414833830063846164397391874,
  3138407194044031394296695355801224570880342486760435122178,
  3138407194044053694361329152582487970782939793776649142276,
  3138407194044098296872568122294725479875000920819158384643,
  3138407194044098296872568122294725479875000920819158450181,
  3138407194044098297212855681433294315633292977080002445315,
  3138407194044098297553138048354232779078220840438061236228,
  3138407194044187501895066830985865217790881658925354221571,
  3138407195505555332372796804628049730407525284222408556547]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch38 : batch38.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch39 : List ℕ := [
  3138407195505756041801858092652858353313326218186710155268,
  3138407196966990068148668864724962347122040591799625744385,
  3138407196967079271129468179593610351633745594818824077314,
  3138407196967302279942588145805634470683248676955769569281,
  3138502975015402414245650785142045447309121083823200698370,
  3138502975015491619608447437803156787088717103989678047237,
  3138502976476970955853843496740782041090777128898188640258,
  3138502976476993256599057604412956715264730965592902959108,
  3138502976476993257619894320344370548456804714127802073089,
  3138598755986706531959015814910305087113989006289453285380,
  3138598755986773437597440268444426770796390819166620319748,
  3138598761832779985900204840337894386279763888433902223362,
  3138598761832802287666250471803079474902424978172118401027,
  3138598763294237019699016495848894738311571357883913371653,
  3138598763294237020719863596770165244712170238885016731653,
  3138598763294281623911672492383456145922796122957666156546,
  3138598763294281623911672492462684308437060460551210106883,
  3138694541342537864111705156735081032509236123187885998081,
  3138694541342604767027865482446381357628090743309300039680,
  3138694541342604768048717775664512816781744923327053594627,
  3138694541342649368858550102989689589869904078508201902081,
  3138694542803972598526452941682782817814461520609829748740,
  3138694542804017200357121985177057911600593948950499786754,
  3138694542804017201037702295988736187617513068462841561091,
  3138694542804084103953852237027092489529559674258213404674,
  3138694542804106404699050767650231607377746067808388939779,
  3138694542804106405039333134571170070822673931166447534084,
  3138694542804151007210300122035417975490575258061572898820,
  3138694544265563440879838991528574250009391115587435986946,
  3138694544265585741965319889151879993779876221933205028870,
  3138694544265585742645884623072987501127869798841191596036,
  3138694544265608042710513227398934832174703027757819002884,
  3138694544265630343795999317239872157239712455344538157059,
  3138694544265630343795999317239872157239712455344538222596,
  3138694545727020474678650647039574602004305096881438097411,
  3138694545727065078551019084356339011361420212178807455746,
  3138694545727087379636499981900417801598801109269197455364,
  3138694545727109680041416145602619664909432791487461031938,
  3138694547188522111669266005946233064952607256746978803715,
  3138694548650023748659886557228979434242409157118562172930,
  3138790322313775079929762153930944852723565675905076658178,
  3138790322313797380674960684554085179516018709637407866882,
  3138790322313797381355540995286535293018673491556205690882,
  3138790322313931185826716602055579531423787989466423197696,
  3138790323775232115089708469422557593381159873361656315909,
  3138790323775254415834901807748840594271804272701809721348,
  3138790323775343619155973104865480621096202356232703606786,
  3138790323775343619155973104944708783610466693826247491588,
  3138790323775388222347776808340369312507728384996111646722,
  3138790323775388222347782000637227847316910171414436413442,
  3138790323775388222688059175261306566989942864094009917443,
  3138790323775432823497896694962570037419994887365031460868,
  3138790323775432824178461428804449382198383894445460520963,
  3138790323775432825199313722101807794977376004108615581701,
  3138790323775477426009151241644616149286272504218696122372,
  3138790323775499726754349772346984638592989875544571412485,
  3138790325236778353911003256575664544854720429981627023363,
  3138790325236800654996478961743654219861675178617831849986,
  3138790325236800654996484154119743335092101327072016891907,
  3138790325236822955401395125445859710005106781382563233794,
  3138790325236822955401395125445859710042000269538572271620,
  3138790325236822955741672300069939638640852858322297126914,
  3138790325236822955741677492366796964542661492714474995715,
  3138790325236822955741677492366798173468481388818626412546,
  3138790325236822955741677492366798173505374876974635384835,
  3138790325236822955741682684822110615454552058215736246275,
  3138790325236845256486870830772306918984856845388011896835,
  3138790325236845256486876022989937291298221038290797166595,
  3138790325236845256486876022989938500260934422550957621250,
  3138790325236889859678684918920139633584744144399457484805,
  3138790325236889860018967285841078097048118751835520663557,
  3138790325236889860359249652762016560493046615193579323397,
  3138790325236912160423883449464054215769912864980561264643,
  3138790325236912160764165816384990261326307447974307987458,
  3138790325236912160764165816384992679214840728338619793410,
  3138790325236934461509359154711274471179665231574621913091,
  3138790325236934461509364347008134214933113658175102615555,
  3138790326698302292327387072402655121378382044135042547716,
  3138790326698324592732298043649544542739836545112205328387,
  3138790326698324593072580410570480588277784384027947663365,
  3138790326698346893137214207510202731097443646595561259012,
  3138790326698346893817773748896762380242608887263949651973,
  3138790326698391497009587837044597512786369698873720537090,
  3138790326698391497349865011668678650347935671917605912578,
  3138790326698413798095073927043989953898747673309362749445,
  3138790328159826229722918595090746028077006992332711624708,
  3138790328159893134340490755406737461531574521296276586501,
  3138790328159893135021050296793300737583326658823150731268,
  3138790328159915435425966460495503809875118469379579281411,
  3138790328159915436106536386792696805565398041961269657604,
  3138790328159937736511452550336441134903234408810289463299,
  3138886101823711366144539724621255730574685063867428798466,
  3138886103285101499409172815005932047141405884584292483072,
  3138886103285123799814088978787362072984748648474104594433,
  3138886103285213003475447835042574562400238708812310413313,
  3138886103285235303880358806447919099845955244794405158912]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch39 : batch39.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch40 : List ℕ := [
  3138886104746536232803063114517873209942326293345857732611,
  3138886104746580834633742542685087491195093663439955132419,
  3138886104746580834633742542685092326972160224168578940931,
  3138886104746580834974030101982116278833161059512359288835,
  3138886104746714640806345561028625396007251103170703884290,
  3138886104746714641146622735652706533568817076214589259779,
  3138886104746736941891826458572705395188898640443249754115,
  3138886104746736941891826458651933557703162978036793638914,
  3138886104746736942232108825572872021148090841394852298754,
  3138886104746736942232114017869734182808519292437649391619,
  3138886104746759242296747814571768211234138877600158941185,
  3138886104746803845148279535877894251717715827315553107971,
  3138886106208082472304933020185799902623624183059845513219,
  3138886106208104773390408725353794413389198748346669498370,
  3138886106208104773390419110026736018744366970464408797187,
  3138886106208216278137253671608396926083873734990219280388,
  3138886106208216278817808020777331038711188087562450403331,
  3138886106208216279158095579915899874469480143823294332930,
  3138886106208238579222729376776393854737981580641355071490,
  3138886107669584109295558763844632969236872207443297599492,
  3138886107669606409700464542873888391433715850893202718723,
  3138886107669606410040746909715601110271359401100033818627,
  3138886107669628711466520558932789340767367361441921597445,
  3138886107669695614722947674515998617763609090843643838465,
  3138886107669717916488998498198814078662740885328636313603,
  3138886107669740217574479395742890450993141757976709857283,
  3138886107669762517979395559445094732229200208715294474245,
  3138886107669762517979400751821181429571093076805167644677,
  3138886109131264155650580844569718028408857835802995163140,
  3138981884256383316037051754933251944011177843177518497793,
  3138981884256383316037082908952085222649655502649818710020,
  3138981884256427917867731183100473478892651566208542539777,
  3138981884256517121529095231811000828164298832230165479425,
  3138981884256539421934011395433974528997559665010894143488,
  3138981884256561723019487100681192366555672239396652023808,
  3138981884256561723359774659978217527342492970844584247300,
  3138981884256561723359774659978219945212579507130891206657,
  3138981884256584023764690823680423017467477829531310784513,
  3138981885717862652282489352641886289205587800024383062019,
  3138981885717862652622766527186741682122975971761031774210,
  3138981885717884953708242232433958310736821905964633653249,
  3138981885717884953708242232433963146458548234459243905026,
  3138981885717907254113168780809110241975594803419719041027,
  3138981885718018759200275324638765589534774672899541467138,
  3138981885718063360690677578181905986873129166964684718081,
  3138981885718085661776153283429122615486975101168286793731,
  3138981887179364289273109904003864447805560470379969216516,
  3138981887179386590358580416874998005854973224806152110083,
  3138981887179386590358585609171857749626868395484637331459,
  3138981887179408891103778947498140750535959538902795255811,
  3138981887179408891444056122042987680880374717520361586691,
  3138981887179431192189259845042213496088900723238414614531,
  3138981887179431192189259845042219540773340435993185189891,
  3138981887179453492934463567962214775560622079675377942532,
  3138981887179520396531183435139302912412693254370742272003,
  3138981887179542697616659140386528003581065437615422078978,
  3138981887179542697616664332762613491960244921445134991365,
  3138981887179542697616664332762615909848778201809446731779,
  3138981887179587299447338568553749538480985904724450836484,
  3138981888640888227349206160533831072486667993267608846341,
  3138981888640932829860450322542924698536271114520140087301,
  3138981888641022034542640702591152438140641500474462339075,
  3138981890102412165085020050142859233722847652797189685252,
  3138981890102456767596264212151954068679823926075867824134,
  3138981890102523671873548813091695805702999794700433653763,
  3138981891564069911035131159462600964374936641278943920132,
  3139077665227687434771274270058044043824533160788610023424,
  3139077665227709735516462416087468509887549029632434208768,
  3139077665227843539987658792123172632247355450835205324800,
  3139077665227843540327946351420199001978442822465293156353,
  3139077668150623806176642606288489780549473922295829790723,
  3139077668150869116075238277747728110342736402350070005764,
  3139077669612214646488324070014936989178592220366875295746,
  3139077669612348453001209455279413357435677523455682707458,
  3139077672535217920809852731956680633170747809787206139908,
  3139077672535351728343580025607883276532190554496004423683,
  3139077672535374029429060923072735113199573754175006343170,
  3139173446198969251739430384609440242515698019853106774017,
  3139173447660448587644580423021056680515100110032956850178,
  3139173447660470889070338495189217817239866876271383511041,
  3139173447660515490560730364059412982427146715828328824833,
  3139173447660649295712491474016222194209519945418765729793,
  3139173447660693897202883342886417359359906296819702005761,
  3139173447660716198628646607430661566649106242835547717634,
  3139173450583474162711297230833767256597476252927868043267,
  3139173452044975800042215726165710972413617980744973975558,
  3139173452045198810216449583012454597916671945585784815622,
  3139269227170206467217199822508277693017386945018213924865,
  3139269227170295670878569063436440250324124732437232386048,
  3139269227170317971623757209465864716387140601281056505856,
  3139269227170451776094948393204710303919318491987498401792,
  3139269227170563280501510972538373144261692463246842494977,
  3139269228631998015596818298872634578748976589493183741955,
  3139269234477848458683187964265720114829952079923230441474,
  3138215630639876919027833793100957553071868127417681149956,
  3138215630640189132863421313985283295677047959693912539140]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch40 : batch40.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch41 : List ℕ := [
  3138215633562924796541160965983048074957161122116592238593,
  3138215633563147804673700621383389082249572012168581513217,
  3138311411611225638912150233205202587593532003989118550019,
  3138311411611448649086394474883347770294636042603219681283,
  3138311413072682674412368530944807350600712770113402994693,
  3138311413072727276583330326032964931057027820216178212866,
  3138311413072749578009093590497982184757783324742631325698,
  3138311413072794179159218669496267189178749647071125733379,
  3138311413072905684586617964919808650259358802937525796867,
  3138311413072950286077020218383722093990822111435271995394,
  3138311413072972587162490731334085023535659331793163878402,
  3138311414534162011338360477743150063741365790069252980738,
  3138311414534206613509317080455219737929968075978003677185,
  3138311414534273516425482598542605551483342412163144122370,
  3138311414534295817170686321462600786307517544001345716225,
  3138311414534385020151470059282219279159448072552771256321,
  3138311414534474223812834107992751464152821667069004316673,
  3138311414534518825983795903080912671460383381796252057602,
  3138407192582529756625510070676601274700684859672734367746,
  3138407194044075996467657150889382151355104280941215186948,
  3138407194044098296532285755373787016430073057461099659267,
  3138407194044098296872573314591584014702629451315487604738,
  3138407194044098297212855681512522478166004058751550914566,
  3138407194044209802299993379361013522215301379911976321028,
  3138407195505577633458277702172128520626459437234793971715,
  3138407195505577633458277702172128520644906181312798556164,
  3138407195505689138885687382268609169173703534854621331459,
  3138407195505689138885697767020784981746022551398679674885,
  3138407195505711438950331563643593265509017591175948173314,
  3138407195505711439630885912891753122780509745055415894019,
  3138407195505711439630891105188611657608138275551745114115,
  3138407195505711439971168279733463423729620014897935056898,
  3138407195505711439971173472188778283585777220581352308740,
  3138407195505756041461565340979746495147719130492896116739,
  3138407196967079271469750546514545188282767025786423836673,
  3138407196967213076621501271719181005381354519197114400769,
  3138407196967213076961794023313068327810156957609838870530,
  3138502975015357813095541283034334838408326968723533692930,
  3138502975015380114181022180578413628645707865813923561474,
  3138502975015380114181027372954500325987600733903796797443,
  3138502975015402414245655977438903982136749614319529984002,
  3138502975015402414585933152062985119679868843285410906116,
  3138502975015402415266503078201718163508819820133545574401,
  3138502975015447018118034799666298111169285652827724808197,
  3138502975015491620629268576843993806872085364931437821954,
  3138502975015536221779393655842284855940597911858694029314,
  3138598761832713081622915046942841416288570966906400571396,
  3138598761832779986580769574258999475720777440899572531203,
  3138598761832802288006532838803246100880063923201725530116,
  3138598763294281623571390125541744636010972468854986539014,
  3138694541342470962216397124083457050404433415845280251905,
  3138694541342515564047071359953817632606638816171672109057,
  3138694541342649368518267736068751126406529471072138723329,
  3138694542804017200697414736850167351840774268123993047044,
  3138694542804039501102325708176283726809119954668552814595,
  3138694542804039501442602882721136701837974846040889720834,
  3138694542804084104294134603948030952992934281694276583426,
  3138694542804106405719897868492277578133774019918425063427,
  3138694542804106405719897868492277578152220763996429582339,
  3138694542804128706124819224491337976308927720789027028996,
  3138694542804128706465101591412276439772302328225090207748,
  3138694544265518837688030095756828232732949940587859116035,
  3138694544265518837688035288212141883626393762011115913221,
  3138694544265541138433223434003883071127776746412473155588,
  3138694544265585741965319889231110574219567328047069757444,
  3138694544265608042370236052774854903557403694896089628676,
  3138694544265608042710513227398936041137416412017979392003,
  3138694544265608042710518419775021529516595895847692238853,
  3138694544265608042710518419854250900993573617701396578309,
  3138694545727020474338368280118634929578217105185214398467,
  3138694545727020474678645454663487904680858972869569380355,
  3138694545727042775423843985286627022473705134185731162116,
  3138694545727042776444691086049444830752362236858232569858,
  3138694545727087379296222807355566035514212858079016484867,
  3138694545727087379636499981900417801598801109269197455363,
  3138694545727109680041416145602620873853699431669616967682,
  3138694545727109680381698512523558128354360654845519691778,
  3138694547188566713499945434192682762422132293683564806147,
  3138790320852251141853660705104119693196382878443103354882,
  3138790320852251142193943071945829994127046404207618129921,
  3138790320852295743344052574053541811953660415411436552194,
  3138790320852318044429538663815250974504405505404611952641,
  3138790320852429549176373225476141253302443247706122125314,
  3138790320852451849921571756099282789020716177542604881922,
  3138790320852474150326493112098344396103243030439353614337,
  3138790320852474150326498304395202930930871560935682965505,
  3138790322313730477418512799624990273957800743791904456707,
  3138790322313730478779642267229515965241694603708599664641,
  3138790322313752779184558430931717828589219774082872279041,
  3138790322313797381355520226019875409063981568263652081664,
  3138790322313797381355520226019875409063981568263652081665,
  3138790322313908886442642346977789639741466889986947317763,
  3138790322313931185826716602134807693938052327059967148033,
  3138790322313998088402599753222029299383874254501807685633,
  3138790322313998089763729220985011315733190277761599832067,
  3138790323775254415834901807669612431757539935108265771012]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch41 : batch41.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch42 : List ℕ := [
  3138790323775299016644723750480299088797333214864152363013,
  3138790323775299017665581235836831548787373865930986848258,
  3138790323775299017665581235916059711283191459446526279682,
  3138790323775299018005858410460907850608766766402257453057,
  3138790323775321318070492207242172459400290481366613786626,
  3138790323775321318751062133460138501539019100614920798211,
  3138790323775321318751062133460139710464838996719072149506,
  3138790323775343619496255471707192130989579266257378770946,
  3138790323775343619496260664083278828331472134347252006915,
  3138790323775388222347776808340369312489281640918107127809,
  3138790323775410523092975338963510848226001314832594337794,
  3138790323775410523092985723557227917862811631747248455683,
  3138790323775410523092985723636456080377075969340792406019,
  3138790323775432823838179061804279129443285261103399075841,
  3138790323775455124243090033288854247254905926887340736514,
  3138790323775455124923659959427590917935103568359947730947,
  3138790323775522027839835862187924381528085839417597853700,
  3138790325236800654996484154119744544017921223176168374275,
  3138790325236822955061112758683377571607154337289596993541,
  3138790325236822955741682684742882452940287720622192295939,
  3138790325236822956081954666990878102085780721680355786754,
  3138790325236822956081959859287734219024875971812373200899,
  3138790325236822956422247418584759379830143447338309615619,
  3138790325236845256486876022989937291298221038290797232131,
  3138790325236845256486876023148393616326749713477885067268,
  3138790325236845256827158389910876963724309029987020865538,
  3138790325236845256827168774821504265529643416911538847750,
  3138790325236889859338402551919975425514085223812166680578,
  3138790325236889859678684918761685726463195493654685974530,
  3138790325236889860018962093464992608687386012083812401156,
  3138790325236889860018962093544219562220490221339191377923,
  3138790325236889860018967285841080514955098776277836988419,
  3138790325236889860359244460385929863169600491181710606340,
  3138790325236912160083606274919200031759897845270059450372,
  3138790325236912160423883449464051797881379584616249327619,
  3138790325236912160423883449464051797881379584616249458693,
  3138790325236912160764160624088132935461392301738139156482,
  3138790325236912160764160624088132935461392301738139222020,
  3138790325236912160764165816384990261344754192052312571908,
  3138790325236912161785012917227036232119228888240353345541,
  3138790326698279990901623807858410914126075586275205939204,
  3138790326698324592732298043728771496328280986601597796355,
  3138790326698324593072575218273622053450155853531618377732,
  3138790326698346893817773748896766007093855551888421912578,
  3138790326698369196264389306421457185993916665141389262850,
  3138790326698391497690147378589614695885883510833348182019,
  3138790326698391497690147378589614695885883510833348182020,
  3138790326698413797754786367667736630597662604267886903299,
  3138790326698413798435345909212756231641049928825839910915,
  3138790326698413798435351101509614766431784971166160158724,
  3138790326698436099180549632132753884279971364716335497218,
  3138790328159803929318002431309316002252110972520904163331,
  3138790328159826229722923787387604562941529010985049948164,
  3138790328159915435085689285950649625828209961513068429316,
  3138790328159915436106536386634238062648336086409869950980,
  3138790329621350167799020043838343025053031964045132005380,
  3138886101823599862078269896802246005480856224750498971648,
  3138886101823733666549455888244233058185405584960611647488,
  3138886103285034596833289663918714068491490389532910911489,
  3138886103285079198663969092085933185521324320355631988737,
  3138886103285257604625562529447147332906121042720761020417,
  3138886103285302206456252342208085937461298570822448152577,
  3138886104746603136059521384199137883351530074824639873028,
  3138886104746625437144991896991043278905125235735283335170,
  3138886104746714641146627927949563859452178966528762609668,
  3138886104746736941891826458572705395188898640443249885188,
  3138886106208104772369561624670205976605966111605877014531,
  3138886106208104772709849183888002974878522505460264960004,
  3138886106208104773050141935402658507997154173888986710019,
  3138886106208104773050141935481884252622885231118218854405,
  3138886106208104773390419110026738436614453506750716084226,
  3138886106208127073455042522214283557899080368514110947331,
  3138886106208216278137258863905255460911502265486548500483,
  3138886106208216278817808020777331038711188087562450337795,
  3138886106208238579563011743697331109257089547895262511107,
  3138886106208238579563016936073415388710449135620823875589,
  3138886107669606409700464542953118971854960212929063059460,
  3138886107669695615403512408357875544653464817559761158147,
  3138886107669717916488998498198811660755760860886319988740,
  3138886107669740216893919854277102639333712179714777645059,
  3138886109131085746286174122751292641166334495647003279364,
  3138886109131130348457130725463365942187736702102221783043,
  3138886109131197252734420518858418912215823111785732472834,
  3138886109131241854224817580104698356819569050912230244357,
  3138886109131264155310298477648779564945483228366932049925,
  3138886110592654286533232174369419264229183837157739036675,
  3138981882794903979791645311243446041733519217308343828481,
  3138981882794926280536828264896788646176368546556904964097,
  3138981882795015484198192313607315995448015812578527903745,
  3138981882795037784943385651854364789176849649726375952385,
  3138981884256338714546654693686973708277911567921158848513,
  3138981884256427918208013550021411942356026173644605718529,
  3138981884256517121188812864890062364719370968872106819585,
  3138981884256606324850176913521363969328393689508488708097,
  3138981885717862652963048894107680145567903835119090434049,
  3138981885717884953367970250185968706238875129505231831043]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch42 : batch42.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch43 : List ℕ := [
  3138981885717907254453440763057104682195267908373731049474,
  3138981885718041059605191488340968661808119739377965563906,
  3138981885718041059605196680637825987691481629692138848258,
  3138981885718063360690672385885048660989767276650511433730,
  3138981885718085661435870916508187778837953670200686837762,
  3138981885718107962181074639428189058309675026637650165762,
  3138981887179364289273094326875599520021262049459730415619,
  3138981887179364289273099519251691053103327990122218291203,
  3138981887179408891103773755122051635323980134526614667266,
  3138981887179431192189254652666128007672827751252692729858,
  3138981887179431192529537019587071306876375431261370679298,
  3138981887179520396190901068218370493633758359689449668610,
  3138981887179542697276376773465590749043510726283510513667,
  3138981887179542697616653948089668259790723522858932535300,
  3138981887179587299447348953305918097406151824253577887747,
  3138981888640910528774974617295703234182252107743923372036,
  3138981888640932828839598029404026237655501088746549444611,
  3138981888640932829520173147918844769900525037580406194182,
  3138981888641022033862091545798303813910953375809948581894,
  3138981888641044334607279691669270746019620673362533384196,
  3138981888641066636033042956213518580104727051768837668867,
  3138981890102412165085014857766771327418241400447155994627,
  3138981890102568273363945874337975250325192477904935813123,
  3138981890102568273363945874337975250325192477904935878660,
  3138981891563958404927156745603470342526281258432391708675,
  3138981891564003007438406099909426130217866086649715326978,
  3138981893025526946195072282578127007727531458801659183107,
  3139077665227687434771269077761185508996904630292280737793,
  3139077665227709735516467608384328253640997456232914845696,
  3139077665227843539987653599826315306345546816443027521536,
  3139077665227865840732852130528682586726444291664751329281,
  3139077666689211372507088159746302785445063694198042230785,
  3139077666689322876913650739079964416824724281197225869314,
  3139077666689345177658838884950938602543651187608732794881,
  3139077669612170044657649834223798524787764700801252163587,
  3139077669612393054831888883446628847632711533731936174083,
  3139173447660448587644590807694001912684621508619159437315,
  3139173447660448587984867982238854887731923144069500731394,
  3139173447660671596797972371560300984446900842509155729410,
  3139173447660716198628651799727520101476734773331877134339,
  3139173449122017127551356107718238795430135131352859049987,
  3139173449122150933383687143813783468948439362233747013635,
  3139173450583451862306396644180599740649898629593983057924,
  3139173450583474163051579597754710555801023932936545861634,
  3139173450583630269629098779879679695400790776739262595074,
  3139173450583719473290457636134889766927747556713156804612,
  3139173452044975799701917782195745415197448923283454132227,
  3139173452044975800042205341413542413488452061215846596611,
  3139173452045154208385759770172295084475936432827480113154,
  3139173452045198810556721565260452664950698227008259981315,
  3139269228631730405293316848304907828467539567666870452225,
  3139269228632042617087210167742830952862076325154280275969,
  3139269231555045892429585930368169078303457519992169660419,
  3139269234477714652510584945922176165333354927437711048706,
  3139269234477826157257424699800701652203376679292625911810,
  3139269234477848458342905597344781651385024216565171781634,
  3139269234477937662344546820600160766759706477854980210690,
  3139269234477937662684829187521099230223081085291043389442,
  3139269234477959963770310085065178020460461982381433323522,
  3139269234478071468517149838943692626868977460752953802754,
  3138215630639921520858508028892091181685629086254680539139,
  3138215630640144531032741885818062969702947388689035329539,
  3138215633562947096946071937388391403477057761994535698434,
  3138311411611381746510511323796124955922994219057227661316,
  3138311413072704975497854620785744675665722197700121952258,
  3138311414534251214999719334077583462060860579142080692226,
  3138311414534295817170675936789655554137996145415143391233,
  3138311414534385020151485636252023046156598001635302932481,
  3138311414534429622322437046746464765920369375005580230658,
  3138407192582730466394843340949401919956072362304740753410,
  3138407194044053695041893886424364897672795520492766396418,
  3138407194044075995446810050126566761020320690867039076356,
  3138407194044098296872568122294725479875000920819158319107,
  3138407194044098296872568122294725479875000920819158384644,
  3138407194044098297212855681512520060259024034309234393090,
  3138407194044098297212855681512522478147557314673546395651,
  3138407194044187501554779271688837639097080903035106000898,
  3138407194044209802299998571737100219557194248001849556997,
  3138407194044209803320824903074796983094010935544090099714,
  3138407194044232103725741066777000055348909257944509612034,
  3138407194044232104406300608322018447448029942320306683906,
  3138407195505466129732295433650143956319451329565796237314,
  3138407195505533032648445374688496631435591502970709311488,
  3138407195505577633458277702092900358130641843719254540291,
  3138407195505577633458282894548215217968352305324667338757,
  3138407195505577633798560069093066984089834044670857084929,
  3138407195505599934203476232795268847418912470967125245956,
  3138407195505599934884040966637145774327214941761247150084,
  3138407195505622235288957130339346428712026727875359178755,
  3138407195505689138545410207644531658426490738279199309828,
  3138407195505711439971168279812691586225437608413474553859,
  3138407195505711439971178664485636818394959006999677140997,
  3138407195505756040781000607058641405725152322105230196736,
  3138407195505822943697166125146029637130166450498673475586,
  3138407196967012368893877780021047906084015024118159736835,
  3138407196967034669979348292892181464151874522622346952705]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch43 : batch43.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch44 : List ℕ := [
  3138407196967079271469745354138458490940874157696550666241,
  3138407196967190775876318318145075025970402288427166105603,
  3138407196967190776216590300393068257264255497277026762754,
  3138407196967213076621506464095267702723247387286987571201,
  3138407196967257678111908717638412935783328209846741008385,
  3138407196967279979197405192152296701962125676201818816515,
  3138502975015402414926215518983923583124796706643469631493,
  3138502975015402414926220711201553955438160899546254901251,
  3138502975015402415266503078122492418883088762904313626627,
  3138502975015424716011696416528001164399464219473698979842,
  3138502975015447016756900139448001234982259167962520059909,
  3138502975015469318863222945458035671800975228526605205506,
  3138502975015491620288996594675229947018316389779272597508,
  3138502975015513921034189932843055413954612217828186619906,
  3138502975015513921034195125298371482736589319615755288580,
  3138502976476926353002322160028379114946896952930223816709,
  3138598755986706531959021007286391784455881874379326455811,
  3138598755986728834065349005434829639999517686356804599812,
  3138598755986728834405631372355768103444445549714863194117,
  3138598763294237020719863596690937082197905901291472781316,
  3138598763294281623231107758462349847537515930309839978500,
  3138694541342448661471198593460316723611980382112948977665,
  3138694541342515564047071359953817632606638816171672109056,
  3138694541342671669603748633612831125588177008344684593153,
  3138694542803994898931363913008897983820093822894229127174,
  3138694542804017200016839618256119448155666085592441126915,
  3138694542804017200357127177473915237502402583342677655555,
  3138694542804017200697414736770939189326509930530449031171,
  3138694542804039501102320515800198238393046982682831060995,
  3138694542804039501782890441859704328688893750275586752513,
  3138694542804061803889218440166598509261058237440152731653,
  3138694542804084104634416970789741253923597807458791292929,
  3138694542804128706124814032115248861060054828256837402627,
  3138694542804151006529735388114312886049561705595902590977,
  3138694544265496536602549198133518862074324681461608841218,
  3138694544265496536602554390588836139837461911587342483461,
  3138694544265518837347742536459804280890395849322083221507,
  3138694544265518837347742536459804280890395849322083287044,
  3138694544265518837347747728756661606773757739636256505858,
  3138694544265518838028312462598538533663613466352373891075,
  3138694544265541138433228626379968559525402974320190390275,
  3138694544265541138773516185597766766742226008356734271491,
  3138694544265585741965314696775794505382249994025487663109,
  3138694544265585741965314696775794505419143482181496700930,
  3138694544265608042370236052695626741043139357302545678340,
  3138694545727020474338363087821776394750588574688885178371,
  3138694545727042775423843985286629440399131902706052071428,
  3138694545727042775764126352207567903862506510142115250179,
  3138694545727065076509324882830708230654959543874446458882,
  3138694545727109679701138970978540945236400098807887527938,
  3138694547188522110988701272104356138044304785952856899586,
  3138694547188522111328988831401382507830732389816958353413,
  3138694547188522112009548372867172737397141992521206956035,
  3138694547188611318393166164569119887978946145291279106050,
  3138694548650068353212824920763708676830879739638091644930,
  3138790320852184239618075497828415782474280838238768300034,
  3138790320852318044769841800002849321922472036133228740609,
  3138790320852407247750609960931892210291516973195666620417,
  3138790320852407248090902712525778323776052771426234892289,
  3138790320852541052902386647779283071204322018873852919810,
  3138790322313708176333031902080911483720419846701514588164,
  3138790322313708178034443736606375638449241569976268455937,
  3138790322313730479119935018744170289416059631955165478913,
  3138790322313931186167009353728691389570948333082232848386,
  3138790322313998088062317386301089626994679750961593221121,
  3138790322314020389147803476142029369929775714834619662337,
  3138790322314020390849215310905178012256730683124018937860,
  3138790323775276716920382705292919384509185169792199524355,
  3138790323775299016985011309777324249584153946312084193284,
  3138790323775299017325288484322176015687188941580269682691,
  3138790323775299017325298868995121247856710340166472204292,
  3138790323775321318751062133380910339024754763021376847875,
  3138790323775343619496255471707192130989579266257378705410,
  3138790323775388222347776808340369312489281640918107127810,
  3138790323775388222347782000637227847316910171414436478979,
  3138790323775388222688064367478936939303307056996795318277,
  3138790323775410523433257705884448102689769049852488024066,
  3138790323775432824178461428725221219684119556851916570626,
  3138790323775477426009151241723844311800536841812240072708,
  3138790325236800654656191402525858430496491936789590802434,
  3138790325236800654656196594901946336819544933217629011972,
  3138790325236800654656201787278031825180277672969337274372,
  3138790325236800654996484154119740917203568046707705085955,
  3138790325236822955741672300069939638640852858322297192451,
  3138790325236822956081965051663820916385215583980250955779,
  3138790325236822956081965051663823334273748864344562827267,
  3138790325236822956081965051743049078881033177495790321668,
  3138790325236845256827158389831648801210044692393476849665,
  3138790325236889859678679726544054145242458148725753741315,
  3138790325236912160764165816305762098830489854458768556034,
  3138790325236912160764165816384991470252127344078459404292,
  3138790325236912160764165816384991470252127344078459469829,
  3138790325236934461509364347008131797044580377810790744068,
  3138790325236934461849646713929070260489508241168849403908,
  3138790325236956762594850436928296075698034246886902431747,
  3138790326698302291987104705481717866877720820959139758084]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch44 : batch44.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch45 : List ℕ := [
  3138790326698302292327392264778741818720274912224915783685,
  3138790326698324592732298043728770287365567602341437472772,
  3138790326698324593072575218273624471394029366129943740419,
  3138790326698346893817773748896762380261055631341954170883,
  3138790326698346893817773748975992960682299993377814446083,
  3138790326698346894158061308352245075002224934081125318663,
  3138790326698369196264394498955997790438911439898029490181,
  3138790326698391497009587837123825675300634036467264487427,
  3138790326698391497349870204044761720820135131305002303492,
  3138790326698391497690152570965702602208936507261386326020,
  3138790326698413798095063542291817768196122065467781251074,
  3138790326698413798095068734588676303023750595964110536707,
  3138790326698413798095068734588677511949570492068261953539,
  3138790326698413798435345909212756231641049928825839976453,
  3138790326698413798435351101509613557505965075062008676354,
  3138790326698436099180549632132756302186951389158651887619,
  3138790328159803928297155330546501820843147278550879600645,
  3138790328159826230403478136477309304091865641703576797186,
  3138790328159826230403483328853396001470651997949459005443,
  3138790328159848530468117125793115726346437747918747303941,
  3138790328159848530808394300179509958439783939661679919108,
  3138790328159893134340490755406737461531574521296276520964,
  3138790328159893134680778314624533250896757763124517568516,
  3138790328159915435766254019792528970643492456749506592772,
  3138790328159937736851729724960521063538980485750023421956,
  3138790328159937737532299651257714059247706802409718317061,
  3138886101823622162483180868207590542926572760732593782784,
  3138886101823711366144544916838889729683955689160672772096,
  3138886103285034596152724930076835932657368022634637590530,
  3138886103285056897238205827700138049687286928823961157633,
  3138886103285056897918770561462792858728871286623300780033,
  3138886103285079198663974284382791720348952850851961274369,
  3138886103285235304220641173368856354365063212048312401920,
  3138886103285279905370766252367147403452022503053572997121,
  3138886103285279906051320601536073053543257350662730711041,
  3138886104746580834633747734981949652855522114482752159747,
  3138886104746603135719223440149939327862476863118956986370,
  3138886104746625436804719914822280628032516388921283018756,
  3138886104746714641146627927949565068396445606710918610948,
  3138886104746714641146627927949566277359158990971079065604,
  3138886104746759243317589723116954438218271659031710105603,
  3138886104746781543382239096788794651511127709563058749442,
  3138886104746781543722531848382679556069843611689475866628,
  3138886104746803845148284728253979740115342055223270408196,
  3138886106208082472304938212482656019562719433191862861827,
  3138886106208104773050131550729713275827632775302784188419,
  3138886106208127074475894815273959900968472513526932668419,
  3138886106208193977732332315609336527908720034119617249283,
  3138886106208238579222729376697164483279450602865655316482,
  3138886106208260880308210274320469018161009301263281848323,
  3138886107669628710445663073576259298628966502583389814788,
  3138886107669628711126227807259681109453006938372579688451,
  3138886107669695615063235233733795616036165484698031718402,
  3138886107669717915808428572060078616926809884038185254915,
  3138886107669717916148716131277875615199366277892573134851,
  3138886107669717916148716131277875615199366277892573200388,
  3138886107669740217234197028742723825052396301103111766018,
  3138886107669740217234197028821951987566660638696655781891,
  3138886107669762517979395559445094732229200208715294408708,
  3138886107669762518319677926366031986711414687813192548355,
  3138886109131085745945886563533493224986798077350298943491,
  3138886109131197252734425711313731354146553548948828749828,
  3138886109131219553479619049560788610448360379215759179779,
  3138886109131219553819901416402497702453204008876122537989,
  3138886109131241854565099947025636820264496914270288773123,
  3138886110592631984767186543141918663149315760200154775557,
  3138886110592631985447751276825340473973356195989344649220,
  3138886110592721190470234408467448282396269411497469378563,
  3138886110592721190470239600764306817205451197915794079746,
  3138981882794881679046431203650507992591462479092242350080,
  3138981882794881679046436395947359273845724888885658812417,
  3138981882795060085688584182477512369542668804161620049920,
  3138981882795060085688599759447308882966452612541238902785,
  3138981884256383316037056947309336223482984174981084381185,
  3138981884256383316377344506527136848569893745303935549441,
  3138981884256427917867736375476560176252991178376420229121,
  3138981884256517121529090039434914130840852708218296827905,
  3138981884256561723019487100681195993351578671787110858753,
  3138981884256561723359774659898989364828228633251039969281,
  3138981885717818050451799539801727984690672183370230104067,
  3138981885717818050792076714346571288257627673675341987841,
  3138981885717840351537280437345805565983786440278464167939,
  3138981885717862652282484160345032590118132342100668612612,
  3138981885717884953708242232433963146458548234459243905025,
  3138981885718130263266555536972261803899509699129278431233,
  3138981887179364289273094326954833727219966099808044941314,
  3138981887179364289613381886251854052266613758683362131971,
  3138981887179408891444056121963764354143176940655441248257,
  3138981887179431192529542211963158004236715043429248368642,
  3138981887179520396190895875842283796310312235677581017090,
  3138981887179542697276376773465589540136137574257363484674,
  3138981887179542697276376773465591958006224110543670771713,
  3138981887179587299107061393929665983030886651316253523971,
  3138981887179587299447343760850609282234434331324931342338,
  3138981888640843625858819483881267488557018986795604803588,
  3138981888641066636033048148431151370306624525035934941188]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch45 : batch45.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch46 : List ℕ := [
  3138981888641111237523440017380575906915541854212571168772,
  3138981890102389863999539152598780443467020011628795232260,
  3138981890102412165085014857687541955959710422671456174084,
  3138981890102434466851065681449584370465733402723845701636,
  3138981890102523671533261253873898807430443400846045708290,
  3138981890102545972278464976793898877976344861178857684994,
  3138981890102545972959029710635774595940380691790823653380,
  3138981891563891501670724437723403739646677638716495986692,
  3139077666689122168845729303411860924589489400162141175810,
  3139077666689144469931230970222598389855742324440933433347,
  3139077666689189071421607262202223995207682797107652362242,
  3139077666689367478744324974871105299067191592971151900674,
  3139077666689412079894434476820354747180837216233111846912,
  3139077666689412080234727228414239651739553118359529291779,
  3139077666689412080574999210741459836584957280542773248002,
  3139077666689434381320208125958323277717107088022533668866,
  3139077668150668408007322034455710106505127749222702415875,
  3139077668150891416820426423697928040705841110068813529091,
  3139077669612170044317377851975807711382444772315703443461,
  3139077669612415355577097798742718033409039142518933258243,
  3139077672535195619384084275036346101706855075135019384834,
  3139173446198969251739430384609441451441517915957258059777,
  3139173447660448587984857597645137818076666083076842225666,
  3139173449121950224635200974383031212300719603920079716354,
  3139173449121950225315765708145679976694757737120657604610,
  3139173450583518764541971466704133883484121366009030541314,
  3139173450583674871800055382591751787459479598934320644097,
  3139269227170251069047879250675496810047220875840935198721,
  3139269227170317971283474842544917790424579977037929283586,
  3139269227170518678670836736668010144189400526634143219713,
  3139269228631841909359597060638406460702361130182914965506,
  3139269228631931113020950724675988577804486997618335514626,
  3139269231554733679274563143325717844718046878145748303876,
  3139269231555045892429580738071308125587295709131528634372,
  3139269233016257617350664592152539377449323243217262903300,
  3139269233016525229015285125651847795807846110634229268484,
  3138215630639832317197154364933739644967854092699111424004,
  3138215630639876919027828600724870855711528515249803526148,
  3138215630639966122689187457138538461229727354670945959943,
  3138215630640099929202083227075960061656334056345955762183,
  3138215630640144530692485480619101667920508446515250495495,
  3138215630640189132863431698658228527828122614202110476292,
  3138215633562813292474896330540123838260958510907379843073,
  3138215633563170105418925113570050245675985291898098778114,
  3138311411611292541147740632856991986731707016179175489539,
  3138311413072682675092933264707457323902124055340127715330,
  3138311413072682675092938457083544021244016923430000951299,
  3138311413072771878414009754200181630216775214752592003074,
  3138311413072905684246335597919639606393186577543606796290,
  3138311413072994887567422472006093071713527479380266549250,
  3138311413072994887567422472006093071713527479380266614787,
  3138311414534251214999714141780728554029138481036210307074,
  3138311414534429622322447431340185462371532868388697505794,
  3138407194044009093551507209851029476257410851614306697222,
  3138407194044053694701611519503426434246314401212712321028,
  3138407194044053695041893886424364897672795520492766461955,
  3138407194044053695041899078800451595014688388582639697923,
  3138407194044075996127374783889215525395912079989612511235,
  3138407194044075996127374783968443687910176417583156658182,
  3138407194044075996467657150889382151355104280941215252485,
  3138407194044098297212855681512522478147557314673546264578,
  3138407194044187501554779271688840056985614183399417872386,
  3138407194044187501554784464144154916841771389082835058692,
  3138407194044209802299982994688068290045779981325773799427,
  3138407194044209802640254976936062730265453086279786004483,
  3138407194044209802640270553985093450851047456851710214147,
  3138407194044209802640286131034125380362461723527785971718,
  3138407194044232103725746259073858590176537788440838963203,
  3138407194044232103725746259153086752690802126034382848003,
  3138407194044276705216164089745260288466390782879753404422,
  3138407195505510731222682110302707540267547080115804798979,
  3138407195505510731562969669441276376007392392298644013057,
  3138407195505510731562974861738136119760840818899124715521,
  3138407195505533032308168200143644865332556507702524018691,
  3138407195505577633117995335251190057181531573876735180802,
  3138407195505577633798565261389921892103109398698723147778,
  3138407195505599934543758599636976730479489460445332471809,
  3138407195505599934543758599636979148368022740809644539907,
  3138407195505599934543758599716207310882287078403188555781,
  3138407195505666838140483659348610307553621970625960771587,
  3138407195505689138885687382268611587043790071140928684034,
  3138407195505689138885692574644698284404129683308806438916,
  3138407195505778341866471120088232497747360391900656992257,
  3138407195505778341866471120088233706673180288004808474625,
  3138407195505778342206774256275833263053960202993585717251,
  3138407196967034669639076310644188232876468057850490880002,
  3138407196967034669979353485189039998979503053118676107264,
  3138407196967079271469745354138462117736780590087009632257,
  3138407196967101571874661517840663981084305760461282115586,
  3138407196967101572555226251682538490122521694969096601601,
  3138407196967213076621522040985846934002039411166434197505,
  3138407196967257678111898332965467703613806811260538552320,
  3138502973553989983638653218016562297456887414321276092420,
  3138502975015380113840734621439843583961595913448928149506,
  3138502975015402414585933152062983910754048947181259423746,
  3138502975015402414585938344359843654507497373781740191748]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch46 : batch46.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch47 : List ℕ := [
  3138502975015402414926215518983922374198976810539318083587,
  3138502975015402415266497885904859628681191289637216354307,
  3138502975015402415266503078201718163508819820133545574403,
  3138502975015424715671414049607062700991429844271649357827,
  3138502975015469318863228137754895415554423655127085842434,
  3138502975015469318863238522507070019200922775566992834564,
  3138502975015491620289001787130544806874473595462689783814,
  3138502975015513920693907566001346321931321844089818939395,
  3138502975015513920693912758298203647833130478481996677123,
  3138502975015513921034184740546196879126983687331857399810,
  3138502976476904052937683171029484133823562300985077563395,
  3138502976476926353342604526949315160521738280001974992898,
  3138502976476993256599052412036870017922838097503029723139,
  3138598755986706531959021007207163621941617536785782505474,
  3138598755986706532299298181831243550558916869647511945220,
  3138598755986706532639580548752182014003844733005570605060,
  3138598755986706532979868107969979012276401126859958484995,
  3138598755986706533320150474811689313207064652624473260034,
  3138598755986773436916880727057864703725798809977911148550,
  3138598755986795738682915973533191910121881150755749003266,
  3138598755986795738682915973533191910121881150755749068803,
  3138598755986795739023198340454130373585255758191812247556,
  3138598761832713081622915047022069578802835304499944521733,
  3138598761832735382708395944566148369040216201590334390275,
  3138598761832735383048673119111000135143251196858519879684,
  3138598761832735383729237852952877062033106923574637199362,
  3138598761832779985900204840258666223765499550840358273025,
  3138598763294259323166468769463456075376894662624854179842,
  3138598764755760958455677486141510127386717013972130758658,
  3138598766217240294020534772959238033976156537401091588098,
  3138694541342582467643796419744679372213482408023848747012,
  3138694542803972597845883015464819193582712925803839193092,
  3138694542804017199336274884414242521265810358876323807236,
  3138694542804017200697425121602340746524560004303739518983,
  3138694542804017201037702295988736187617513068462841561090,
  3138694542804039501442608075017994027739783480433067589635,
  3138694542804084104294134603948029744067114385590125232130,
  3138694542804106405039333134650398233336938268759991484420,
  3138694542804106405379615501571339114688846156560366403587,
  3138694542804128706124808839818392744139406322202824572931,
  3138694544265518837688024903380742744335323712680141946883,
  3138694544265518838028317655053852184575504031853635141637,
  3138694544265518838028317655133080347089768369447179091972,
  3138694544265541138092941067162171561197506348231788888067,
  3138694544265541138773505800924821534572704609770531815427,
  3138694544265585741965319889231109365293747431942918340612,
  3138694544265608042370230860477997577674041804581916278787,
  3138694544265608042370236052774854903557403694896089563140,
  3138694544265608042710513227398934832174703027757819002885,
  3138694544265608042710518419695793367002331558254148288517,
  3138694544265608043050800786616731830447259421612206882820,
  3138694544265608043050800786695962410886950527726071676931,
  3138694544265608043391093538527530594062639546528969228295,
  3138694545727042775423843985286627022473705134185731162115,
  3138694545727042776104408719128505158381614477396022427650,
  3138694545727065076849607249751646694099887407232505184258,
  3138694545727065078210736717435400547916492348820748795906,
  3138694545727109679701133778681682410408771568311558307843,
  3138694547188522111669271198401549133789924590768560963589,
  3138790322313752779524845990149514826861776167937260158977,
  3138790322313841982165357745958820949166740068028997861380,
  3138790322313886585016873890136683270810285237006309163012,
  3138790322313908886102359979977620595875294664593028317186,
  3138790322313908886442642346898561477227202552393403432964,
  3138790322313975787657396030302029228837972794168995774465,
  3138790323775232115089708469422557593381159873361656119299,
  3138790323775254415494609056154956898657355010757548539908,
  3138790323775321318751067325836223989918198584444633513989,
  3138790323775321319091334115708131732814425565386776936450,
  3138790323775321319091344500381074547113860427686672039939,
  3138790323775321319091360077430106476625274694362747863046,
  3138790323775388222347782000637227847316910171414436478980,
  3138790323775410523773545265181474472476196653716589346819,
  3138790323775432824518748988101474543022098114049401389059,
  3138790323775432824859026162725554471657844190989135282179,
  3138790323775499726754334195297952709081575608868495654915,
  3138790325236778353910998064199574220680027641345285980162,
  3138790325236800654656191402525859639477652065127755776002,
  3138790325236800654996473769446795685034046648121502629890,
  3138790325236822955741672300069937220752319577957985255426,
  3138790325236822955741677492525254498478563319927709794307,
  3138790325236822955741682684742882452921840976544187777028,
  3138790325236822955741682684822111824398818698397892182020,
  3138790325236822956422247418584759379830143447338309681156,
  3138790325236912160083601082543113334418004977180186279940,
  3138790325236912160423883449464050588937112944434093522948,
  3138790325236912160423883449464051797881379584616249458692,
  3138790325236912160423883449464054215769912864980561133570,
  3138790325236912160423883449543279960377197178131788759043,
  3138790325236912160764160624088132935424498813582130184195,
  3138790325236912160764165816384990261326307447974308052995,
  3138790325236912160764165816384990261344754192052312637445,
  3138790325236912160764171008761076958668200316064181223428,
  3138790325236912161104448183385159305192479673368226922499,
  3138790325236912161104448183464387467725190755039775457285,
  3138790325236934461509364347008131797044580377810790744067]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch47 : batch47.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch48 : List ℕ := [
  3138790325236934461509369539384220912275006526264975785987,
  3138790326698302291987099513026404215965830255457878573059,
  3138790326698302292327387072323426958864117706541498531843,
  3138790326698324592732303236104856984707460470431310643205,
  3138790326698346893137214207510202731115890390673565777924,
  3138790326698346893817778941272849077584501755353822822404,
  3138790326698391498030429745510554368311971502529571815428,
  3138790326698413798775628276133694695049084304027889532932,
  3138790326698413798775633468509782601390584044533932261381,
  3138790326698480702032091738349510853475469598214733529096,
  3138790328159803928637437697388209703866830779873077854210,
  3138790328159803928977725256764464236149075977252718673924,
  3138790328159848530808399492634826027295548017761266532356,
  3138790328159915436106536386713467434088420320107565318149,
  3138790329621350168479579585304135672563315079347706101763,
  3138790329621394772011676040452135013140841323388758753283,
  3138790329621417073437439304917151057897330187733055995909,
  3138886101823755967634936785867541219881317459826701533186,
  3138886103285079198663974284382789302497313058643658309633,
  3138886103285101499068890448084992374752211381044077887488,
  3138886103285101499068890448164218119414835926429319069697,
  3138886103285123799473801419569565074712192254619716583426,
  3138886103285257604625552144853427845399224189519799681025,
  3138886103285257604625562529447147332906121042720761085953,
  3138886104746536232803063114517872000998059653163701862404,
  3138886104746558533548261645061785374220514989484645056515,
  3138886104746558534569108745824598346703658787350518071297,
  3138886104746625436804704337694018118118304504287351439361,
  3138886104746714641146627927949563859452178966528762544131,
  3138886104746736942232108825572872021148090841394852364291,
  3138886104746736942232114017790502393461455034297637634050,
  3138886104746736942232114017869732973882699396333497974787,
  3138886104746736942232114017869734182808519292437649391618,
  3138886104746759242296742622274910885332330243207981268995,
  3138886104746781543382223519818989675588157884376375525377,
  3138886106208060171219457314938576020381071895919316992003,
  3138886106208082471964645460888772323929823427169597161474,
  3138886106208104773050126358432854741000004244806455099395,
  3138886106208104773050131550808939020453363832532016267267,
  3138886106208127073795324889055992649903923998174474371075,
  3138886106208127074135607255976933531255831885974849355778,
  3138886106208216278137248479232313855556334043368809267203,
  3138886106208216279158095579995126828039477841234682347523,
  3138886106208238579563011743697328691368556267530950770694,
  3138886106208238579563027320667134876254239476977794121731,
  3138886106208260880648492641241407481605937164621340311554,
  3138886107669606410040752102091685389743165732903599702019,
  3138886107669606410040752102170913552220536582341134680070,
  3138886107669628711126227807259682318397273578554735624194,
  3138886107669628711126232999714995969309164144055996874756,
  3138886107669717916148716131277873197292386253450256875525,
  3138886107669717916829280865119751333163402108504539037700,
  3138886107669740216893914661901017150936085951807060410371,
  3138886109131130348116848358621655641238626432259702554627,
  3138886109131219553479619049481560447934096041622215294980,
  3138886109131219554160178591026577631088950085815856365571,
  3138886110592587383276789481737182893517041145886569431046,
  3138886110592587383276799866489353870293846857623999315973,
  3138886110592631984767191735518005360491208628290027945990,
  3138886110592654286873509348914272239276485472608080461826,
  3138886110592721191150804334606182535187933772605764567044,
  3138886110592721191150804334685411906628018006303459934212,
  3138886110592721191491086701527120998632861635963823226884,
  3138886110592743491896002865229324070887759958364242739203,
  3138886110592765793321766129694341324588515462890695917573,
  3138981882795037784943385651854370833824395874325137358848,
  3138981884256405617462820211774358312905466008002147614721,
  3138981884256405617462835788664929081666625270996525285377,
  3138981884256539421934006203137112367374024702124106350593,
  3138981884256539421934006203137117203095751030618716340225,
  3138981885717907253772870836918369220459336907083279925250,
  3138981885718041059945484239934851148496749105218075262978,
  3138981885718041060285756222182845588716422210172087336962,
  3138981885718063360350395211181739360895490221935077654529,
  3138981887179386590358585609251082285326779556609718059012,
  3138981887179408891444056121963763145198910300473285378049,
  3138981887179431192189254652586903471991363334205616586753,
  3138981887179431192189259845042215913940540515446717382659,
  3138981887179431192189270229794389308624326251626463920134,
  3138981887179520396531178242842445586510884619978564337666,
  3138981887179542697616659140386530421451151973901729497091,
  3138981887179564998361862863306525656238433617583922315268,
  3138981888640888227349195775860883422428613314317094453251,
  3138981888640888227349206160533831072486667993267608846340,
  3138981888640888227349211352909917769828560861357482016773,
  3138981888641066636033042956134292835478995994539605721093,
  3138981888641066636033048148510380741765155502811634696195,
  3138981890102412165085014857766772536380954784707316449283,
  3138981890102523671873548813091695805702999794700433719300,
  3138981890102545972959024518338916061112752161294494433285,
  3138981891564069911375413526383539427838311248715007164422,
  3138981891564069911375413526462768799333735714646716088326,
  3139077665227665133345500620999306093672614162879039569921,
  3139077665227709735176180049166531255368441062378527031297,
  3139077665227821239582753013173138118936069792041917710338,
  3139077665227888142158615394993697422557113259904897024001]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch48 : batch48.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch49 : List ℕ := [
  3139077666689099867760248405867774880723402150134824599554,
  3139077666689144469590933026331854950450951147740182380546,
  3139077666689166770676408731579077623749236794698554966017,
  3139077666689166771016701483093736783645328151439730900993,
  3139077666689189071081330087657369811216114521475155001346,
  3139077666689211372166826562171249950580558811361769586693,
  3139077666689233672911999131151646113946513589997981040642,
  3139077666689322877253922721327963692784570458723852648450,
  3139077666689345177999126444247958927590298846484050247684,
  3139077666689345177999136828920904159759820245070252769285,
  3139077666689367479084602149415954647300140051953030037506,
  3139077666689389779489523505415012627605207216537324519425,
  3139077668150646106581569154742862620673804804407532552198,
  3139077668150690708071945446643257645659841147272404631555,
  3139077668150690708752504988109049084152070646080804651009,
  3139077668150713009157426344187338853785755324727106437123,
  3139077668150713009497703518732190619907237064073296379905,
  3139077668150713009497713903405129807373872005826723741699,
  3139077668150846815330024170075561898741755558774438002689,
  3139077668150846815670306537075728524700947759726040678403,
  3139077668150869116075222700698702225497315104350760239105,
  3139077668150869116755787434619806105994062016634274676739,
  3139077668150913718246194880539029573859956202320828137478,
  3139077669612147743231891762134870386317435344728984223749,
  3139077669612147743231891762134870386317435344728984289285,
  3139077669612170044997932201144739406121225844523622694914,
  3139077669612192345743125539391796662386139186634544021506,
  3139077669612326151915728557735333358254029986183136903171,
  3139077669612393055172171250288341566451908339860762820611,
  3139077669612393055172176442743656426308065545544180072453,
  3139077669612393055172176442743657635252332185726335811587,
  3139077672535351727663015291686781813960870410732810960898,
  3139173446198946950994237046283158450550873516617104654337,
  3139173446199214560617184147681954715037796106417654235137,
  3139173447660493189475259851188278215415020577141985476610,
  3139173449121950224975478149007112349862285576963965091843,
  3139173450583518764882274602970956766583652313784723800070,
  3139173450583652570714590062096697673104806615583080153094,
  3139173450583652571054856851968610251741206669097837953026,
  3139173452045020401872874384907819925163117769920828571650,
  3139173452045020402213161944125615714491407523593060581378,
  3139173452045020402213161944204837832302785404353829568517,
  3139173452045042702958360474827985412742391535101091741699,
  3139173452045131907300278872628216294238555535737090179075,
  3139173452045154208045477403251356621012561825391416934402,
  3139173452045154208045492980300382505821089635234717532165,
  3139173452045154208385759770172296293420203073009635983362,
  3139269230093544254758400645243545782105353148826464387074,
  3139269233016302218841046076429023517628892246380311248900,
  3139269233016480627524893256781658675305005983832054464516,
  3139365009603012222942053273588765021067525249899545657345,
  3139365009603034523687246611915048021958169649239699062785,
  3139365009603123726668051119001321563061512516667072806914,
  3139365009603346734800575197511094219444403935932987047937,
  3139365012526015495902447275549898694285533903521610891268,
  3139365012526015496583027586361579388190986303398264602629,
  3139365012526372311228431857680506299401439699366656507909,
  3139365012526372311908991399225524691482113639664448864260,
  3139365015449018770564232342611370641787244280871563722756,
  3139365015449330984399856209890619987187147817178431717383,
  3138215633562969398371840394071039029472730715345769758721,
  3138215633563103202843041962482829849174430004638414045185,
  3138311411611270241083112028293358959142473902065746935810,
  3138311411611292541488022999777930450176634879537234280452,
  3138311411611404046915427487419099865663628203864103288834,
  3138311413072704975838136987706684348036469957162332160003,
  3138311413072727275902765592111859841652907755906516811777,
  3138311413072749578009093590418754022243518987149087309825,
  3138311413072972586822218749086093001167626019047454638083,
  3138311414534251215340001700919297389787430537297054171137,
  3138311414534273515744912672324641927233147073279149047809,
  3138311414534407321577248900717045135579079834656366231553,
  3138311414534429621982154679825529929252901199959975821313,
  3138311414534451922727348018072584767629281261706585210880,
  3138407192582574358456189498923048554263229872167004045315,
  3138407192582596659881947571011979110603645764525579534341,
  3138407194043942190635336499466786336820674625114992967684,
  3138407194044053695041899078800451595014688388582639763461,
  3138407194044053695382181445642163104871171810451305955332,
  3138407194044075996467662343186237059368379634969080987650,
  3138407194044098297553138048433458523722398641745297637379,
  3138407194044209802640286131034125380362461723527786037255,
  3138407194044209803320830095530111842950168141227507286020,
  3138407194044232103725741066697771892834644920350965727234,
  3138407195505555332372801997004136427730971408234277339140,
  3138407195505599934543758599636979148349575996731639955458,
  3138407195505599934543758599716207310882287078403188555782,
  3138407195505689138545405015189214380700246996309474770944,
  3138407195505689138545410207723759820940755075872743260164,
  3138407195505733741056654369653630120234713676182349774852,
  3138407196967012369234149762269041137359421488890015547392,
  3138407196967079271810032913356259116009336983941397512193,
  3138407196967190775536035951144908399992763343397559042049,
  3138407196967213076281234481768049935711036273234041798657,
  3138502973553900777255030233859300286963585823633773330437,
  3138502973553945380787131881541841440967266970769631182854]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch49 : batch49.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch50 : List ℕ := [
  3138502973553967681532330412006526651657011225419025973252,
  3138502973553967682212889953630771997326129607206210994181,
  3138502973553989982277528942629666978431017515073352728580,
  3138502975015380113500452254518905120516668050090869489666,
  3138502975015380113840739813736703327715044340049408917508,
  3138502975015424716011696416528001164436357707629708083203,
  3138502975015424716011701608824858490301272853865876783106,
  3138502975015469319203520889586464807692826058190143848454,
  3138502975015469319884070046220853480079632331199106613251,
  3138502975015491619948709035378203577287229018149184700419,
  3138502975015513921374472299763993877417986825264249798658,
  3138502975015536222459958389763389945381611464324364337156,
  3138502976476948654087803057651684858754275547432001568770,
  3138502976476970956534408230582658967980632855614305959939,
  3138502976476993256599047219581553949103967507559452147714,
  3138598755986795739023198340454130373585255758191812182018,
  3138598761832713081963197413863779879733498830264459231237,
  3138598761832779986921051941100709776669887710742091759618,
  3138598761832779986921051941259166101698416385929179660292,
  3138598761832802287666250471961535799930953653359206367237,
  3138598761832802288006532838803246100880063923201725595653,
  3138598763294237020039298862769833201756499221241972031492,
  3138598763294237020719863596611708919683641563697928830979,
  3138598763294281623571390125462516473496708131261442588677,
  3138694541342493262621308095488800378924330055723223580675,
  3138694541342515563366506626111940705716783089455554789378,
  3138694541342537863431135230754803104727653693188674256900,
  3138694541342560163836051394377776805560914525969402855429,
  3138694541342604767368142657149689448778101157842577883137,
  3138694541342627068453633939445942842643534431294870224899,
  3138694542803994899952216206147800071496770281058278277123,
  3138694542804017200016844810552976774057474719984619061254,
  3138694542804017200357127177473915237520849327420682108930,
  3138694542804017200357142754760630445575449734461220225031,
  3138694542804017201037691911315792164410705054136799428610,
  3138694542804039500762038148958487937462383456918316351492,
  3138694542804039501442608075097222190254047818026611539971,
  3138694542804061803889218440245827880738035959293857071107,
  3138694542804084105314981704869302668411586779189554020357,
  3138694542804106405039333134650398233336938268759991615495,
  3138694542804106405039338326947256768164566799256320704516,
  3138694544265518836667177802617927354000540122605965901828,
  3138694544265518837688030095836055186266054149843238092804,
  3138694544265518838028312462598537324700900082092213436419,
  3138694544265518838028317655053852184575504031853635141635,
  3138694544265541138773510993221678860474513244162709618690,
  3138694544265585741625037522072487623194952963752370208769,
  3138694544265608043050795594399102667133502101125591040004,
  3138694545727020474338363087742550650180197749693666656260,
  3138694545727042775423854370038801626138650998703642542084,
  3138694545727042775764126352286793648451344079215338291204,
  3138694545727087378955940440434627571977051274330935230468,
  3138694547188522111328988831480610670344996727410502303750,
  3138694547188544412414469729024689460582377624500892172292,
  3138694547188544413095034462866566387509126839373018529796,
  3138694547188566715881922002560023844096149975908449550338,
  3138694547188611317712601430806472332566068140428866191363,
  3138694547188611318052883797648182633496731666193380900868,
  3138694548650090654638593377604811418873921239838248501251,
  3138694548650112955724074275069663255541304439517250420738,
  3138790322313819682100718756722243898370698939589527306242,
  3138790322313886585016873890136683270810285237006309163011,
  3138790323775276717260670264431488220267477226053043585026,
  3138790323775299017325298868995121247856710340166472138756,
  3138790323775299017665581235916058502375818307420379381763,
  3138790323775299017665581235916059711301638203524530798594,
  3138790323775321318070492207321403039821534843402474192901,
  3138790323775321318410779766539200038094091237256862203910,
  3138790323775321318751056941004823641682861894931503546370,
  3138790323775321318751067325756998245292467527215401435138,
  3138790323775321319091344500301848802488129370457439895554,
  3138790323775410523092980531181142429446738659761526702082,
  3138790323775410523433262898181307846480110964608977764354,
  3138790323775455125944512252645721168181384596351554387972,
  3138790325236778353911008448951751242196613298071500259332,
  3138790325236800654315914227901780919804619372448182403076,
  3138790325236800654996478961664428475235944121388599771138,
  3138790325236800654996478961822882382375939516211375865859,
  3138790325236800654996484154040515172577836989478472941570,
  3138790325236800654996489346495827614545460914797578387461,
  3138790325236822955061107566228062711750997131606179872773,
  3138790325236822955401389933149001175214371739042242985986,
  3138790325236822955401395125525087872556264607132116156419,
  3138790325236822956081965051743049078899479921573794906115,
  3138790325236822956081970244039906404782841811887968256004,
  3138790325236822956081970244119138194111459325949975494661,
  3138790325236845256486881215524480313668642581567758303237,
  3138790325236889860018962093464991399706225883745647493123,
  3138790325236912160423883449464051797862932840538244743170,
  3138790325236912160423883449464054215751466120902556811269,
  3138790325236912161104442991009072607869033549356358270979,
  3138790325236934462530211447929405930351766155670379986948,
  3138790326698257689135572984175597871115477072154525532168,
  3138790326698302291646817146105465752520902392099819978756,
  3138790326698324592732292851352686007930654758693880561667,
  3138790326698324592732303236263314518698702529878558998534]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch50 : batch50.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch51 : List ℕ := [
  3138790326698346893817784133569710030337557054370472951811,
  3138790326698413799115915835430721064853958651969995374596,
  3138790326698436099520837191509010834450749842460288188421,
  3138790326698436099520837191509010834450749842460288253959,
  3138790328159826230063195769556368422703064265747192709124,
  3138790328159848531148676667100449630902765419513912590339,
  3138790328159915435766248827416441064375779692555482005507,
  3138790328159937736851734917257378389403895631986192187395,
  3138790329621394772351953214996985570318056422552792825860,
  3138790329621394772692235581917924033762984285910851485701,
  3138790329621417073777716479462002824000365183001241485318,
  3138886101823622162483186060504449077754201291228923002880,
  3138886101823711366144539724542031194856327158664343552000,
  3138886101823755967634947170461253453814848192324750049282,
  3138886103285056897578493386838712930111571953761571340289,
  3138886103285279905711043426991227332087768579993306955777,
  3138886103285279906391623737802906817067401083765809119235,
  3138886104746536233483627848359748927906362123957823635458,
  3138886104746580834974035294278976022586609486112840056835,
  3138886104746736941891836843245654254172773215497915498499,
  3138886104746759242977312548413647556012527884680588263427,
  3138886104746803844127427242738990955059879240813339181059,
  3138886106208060171219452122641718694479263261527139123203,
  3138886106208149374880805786679300811581389128962559606787,
  3138886106208260880308215466696554506577082273249003536386,
  3138886106208283181393691171864549017324210094457823133699,
  3138886107669584108955266012171522320052425248087648468995,
  3138886107669606410381029276715765318360465065765329076226,
  3138886107669717915808438956733020222263531362077920100358,
  3138886107669717916148716131277876824143632918074729070594,
  3138886107669762518659960293286969241230522655067099856900,
  3138886109131152649202329256165732013569027304907776098308,
  3138886109131197252394138152016704984415466177318741049349,
  3138886109131197252734415326561560377388194581289403252738,
  3138886109131219553479634626768273238118609912376445927431,
  3138886109131264155990863211569882236479516756390285901828,
  3138886110592587383276799866568582032808111195217543331846,
  3138886110592631986128316010667217400881658666783466487812,
  3138886110592765793321776514525745299693545561106302664710,
  3138981882794837077556044526997941990810173680411935539201,
  3138981882794837077556044526997941990810173680411935604737,
  3138981882794903979791629734273648319383915512824573624320,
  3138981882795104687178981243803021185641839209219826679809,
  3138981882795104687178986436099879720469467739716155965441,
  3138981885717840351877557611890651287420828466869883273217,
  3138981885717840351877562804266744029428714303636522827778,
  3138981885718085661095588549508021152860314725171079774209,
  3138981885718107962181069447131324478816053527464554692609,
  3138981887179364288932811960033890427997971675721362538499,
  3138981887179386590018298049874833797784314304218861371394,
  3138981887179408891103794524547169053214573885032403140613,
  3138981887179564998702140037930610420632799511174275366914,
  3138981887179564998702145230306692282197625818535524859907,
  3138981887179631901278033573770005420762407174795862376452,
  3138981888640865926944300381425342651998493451495535968260,
  3138981888640888227349190583484795516142453806045065347075,
  3138981888640888227349195775781658886747148897270018375683,
  3138981888640932829179880396324962283211895671740296298499,
  3138981888641066636033042956134290417590462714175293718531,
  3138981890102412165085014857687543164903977062853612044291,
  3138981890102434466170495755152393792627093622350458028034,
  3138981890102545972959029710715001549491931645124207083523,
  3138981890102568273704228241258914922732833725523154927620,
  3138981891564047609949650261997751545651426954198267363332,
  3138981893025549247620835547043144261409840219250107842564,
  3138981893025571549046598811508162724017968875802707853317,
  3139077665227687434430981518543390928575988028646195691521,
  3139077665227865841073139689746482002869087221805446561793,
  3139077668150690708071945446643258854604107787454560567299,
  3139077668150846815330024170154784016553133439535206924291,
  3139077668150869116755787434619807314938328656816430612483,
  3139077669612170044997942585817682220420660706823517863939,
  3139077671073738585244990252683639075595630744544965984258,
  3139077671073827788906349109018079727525385142476715753474,
  3139077672535173318298603377492266102525207537862473580546,
  3139077672535217920469565172659653054458500309818953334788,
  3139173446199036154315313535696666683683246275789557301248,
  3139173446199125357296102465892371873877069672430856011776,
  3139173447660359383983216374389752658017544109032263155714,
  3139173447660716198628651799727517683606648237045569912836,
  3139173450583362658645022210797122323468556892413542825986,
  3139173450583429560880617802745781137822079732271305555973,
  3139173450583518764882253833625073555891762613627249655809,
  3139173450583652570714574484968444834726281108328391278593,
  3139173450583674872140337749512689041978587566188227952643,
  3139173450583719473290457636134887349057661020426849583109,
  3139269227170317971623757209465865925312960497385207922688,
  3139269227170451776094948393204711512845138388091649818624,
  3139269228631775007123985891878415920489662662095694692353,
  3139269228631998015256530739575615462609702082644013187073,
  3139269234477759254341269566465489233333788079287232200708,
  3139269234477826157257424699800702861147643319474781847554,
  3139269234477959963770310085065179229404728622563589259266,
  3139269234478026866686480795449423577767284745167054405636,
  3139556574468579131540197300662460009885260678838541123587,
  3138119849668528199143506968244541541718058306874800242692]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch51 : batch51.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch52 : List ℕ := [
  3138119849668862713724318981473983563852360197963485184007,
  3138119851130029837495256987052585439740596241413525897218,
  3138119851130364350374657165677335144613365327555908501507,
  3138215630639921520518215277298205068201093288024112005122,
  3138215632101333955548914768414728775159913425824039534595,
  3138215632101735371004156559593375481828947520250540687363,
  3138215633562924796541150581310101633843373083348233781248,
  3138215633563147804333418254462449409860377508628366852096,
  3138311411611247939997631130828508331419357342568901017603,
  3138311413072794179159208284823325583842028169031391084547,
  3138311415995663649349822937412623917079791772242983354369,
  3138311415996020462634144472036436437979354351464270364673,
  3138407191121072719764157113035609867748788655005127311364,
  3138407192582574357775624765081171627373374145450886660099,
  3138407192582574358115901939626023393476409140719072215044,
  3138407192582574358796471865843987017708157735525062770692,
  3138407192582596658861105662546022255078043960869728124931,
  3138407192582596659201382837170102183713790037809462149125,
  3138407192582685864904446279861575173566501921896867725317,
  3138407192582708165309362443484550083288689162625738833923,
  3138407192582708165649639617950173686914353308456389345283,
  3138407194044053694701611519503426434227867657134707867653,
  3138407194044075996127385168641390129005517712273510203395,
  3138407194044232104066033818529340076010333939153863213061,
  3138407195505510730882410128054714308992140615343948791814,
  3138407195505599934203476232795266429530379190602813308930,
  3138407195505778342547067007948945121201120546609395499014,
  3138502973553878475488989794770201895719711090141439295490,
  3138502973553900777255035426156158821791214354130102616069,
  3138502973553923077659951590016817010167268199691463000068,
  3138502973553923078340516323779464565617039692709884952580,
  3138502975015313211264861854946342674966937479390205018114,
  3138502975015380113500452254518905120516668050090869555203,
  3138502975015380113500457446815764864270116476691350257668,
  3138502975015402414585938344359843654507497373781740257286,
  3138502975015491619268165070882217114699522600449463451653,
  3138502975015491619608437053130211554919195705403475460100,
  3138502975015491620288996594833685063121025168862209015814,
  3138502975015491620969550943764932270335459972367501000706,
  3138502975015513920353630391377262766481222590681621757955,
  3138502975015513921374477492140080574759879693354123034627,
  3138502976477015558024810484046573620711703036528221585409,
  3138598754525204893947548162864743327489403515843693805570,
  3138598754525271799585972616478093173667622922236400336901,
  3138598754525294101692295422250445540868972738540174606338,
  3138598755986728833044496712454383877351369903379843219461,
  3138598755986773436916875534602549843869641604294493962244,
  3138598755986773436916875534761006168898170279481581862918,
  3138598761832757684134154016655078925380632093948909748226,
  3138598763294259321124774567937825294651987250242488664066,
  3138598763294281623571384933165657938669079600765113303045,
  3138598763294281623911672492462683099455900332213045198856,
  3138598764755738657710484148052911613965078651100591194120,
  3138598764755738658050761322439308264057638587675862728707,
  3138598764755783260902293043745430677726862360922793541635,
  3138694541342470961876114757241746749473769890080765411330,
  3138694541342560166218033155200431538109929285539539877894,
  3138694542804017200357132369850003143770115347536702308355,
  3138694542804061803548936073245661254760397014264250007554,
  3138694542804061803889213247948969345891960684719523266562,
  3138694542804061804229500807245994506715674904323464200195,
  3138694542804106405379615501492110952174581818966822584323,
  3138694542804106406060180235492444204129859709026036711428,
  3138694542804128705784531665273540978017924582856634630148,
  3138694542804151007890859663580436367589695942437369970692,
  3138694544265518837007460169538864608519648089859873144837,
  3138694544265518838028307270301681207780251576038200541187,
  3138694544265563441220121358528740875987030060617043116036,
  3138694544265585742305597063696734177826784729799715815426,
  3138694544265608042710513227398934832156256283679814418436,
  3138694545726998173593174941950810671623081405474465349638,
  3138694545727020474338373472573949789434374310868631584773,
  3138694545727087378955935248216997199663687081428149960709,
  3138694547188522111328983639025295810507286265805089636356,
  3138694547188544412754746903490313064189595026253538230274,
  3138694547188589015946566184093459429664479402610235965445,
  3138694548650046050766214555535873614814573644283128152068,
  3138790320852273442939167564132486321850180099520529530881,
  3138790320852451849581294581395969862148979434514717179905,
  3138790323775232114749415717828675106692530507521546551299,
  3138790323775232114749420910204761804034423375611419852805,
  3138790323775254414814049514609938506595127814537760505862,
  3138790323775254415154337073906963667381948545985692401670,
  3138790323775276716580100338371980921064257306434140930053,
  3138790323775276716920408667094119872945765355997402595336,
  3138790323775299018346151162054791546223216028346518765571,
  3138790323775343619155973104865480621077755612154699087875,
  3138790323775388222007499633716289383871982308056377753601,
  3138790323775410522752713741309232268698871886611080445955,
  3138790323775410523092975338963509639281734674650438402049,
  3138790323775432823497896694962568828494174991260879912962,
  3138790323775432823497907079556285898149432052253538549763,
  3138790323775455124583382784803510989299357491420213903362,
  3138790323775477426349433608644782775263911449248303185925,
  3138790323775499727094632139188696148467920041491241926659,
  3138790325236756052485234799734560593830518801443305324549]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch52 : batch52.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch53 : List ℕ := [
  3138790325236822956081959859366964799446120333848233541636,
  3138790325236889859678684918840912680051639935144078508035,
  3138790325236912160423883449464054215751466120902556680195,
  3138790325236912161104448183385156887285499648925910728711,
  3138790326698302291306529586966896916762610335838975983620,
  3138790326698302291306534779263755451590238866335305203716,
  3138790326698324592392015676728606079294908681754146668548,
  3138790326698324592392020869263145474795636816328630960134,
  3138790326698324592732303236184087565110258088389166465029,
  3138790326698346893137214207589430893630154728267109728261,
  3138790326698346893817773748896764798186482399862274949122,
  3138790326698346893817778941193623332995664186280599715842,
  3138790326698391497349870204044761720820135131305002369030,
  3138790326698413798095068734588675094061037211703950213126,
  3138790326698413798775633468509778974502443891753450962950,
  3138790326698413799115915835589177389882487327157083340806,
  3138790326698436099861114366053862600572231581806478131204,
  3138790326698436099861119558350721135399860112302807351300,
  3138790328159803928637437697546664819951092814878009884676,
  3138790328159826229722918595011519074543902783077332713476,
  3138790328159826230403478136477309304091865641703576731650,
  3138790328159848530127829566337633031531481468867558014978,
  3138790328159848531148676667100450839847032059696068526083,
  3138790328159893134680767929951589227653056260642466529286,
  3138790328159915435766259212168613250078405300397063503877,
  3138790329621350168819867144521931461928498321175947083778,
  3138790329621439374522915010085143150755924728577563721732,
  3138886103285123799473806611866421191669734248829738450946,
  3138886103285213003815730202042741188396324397919921995777,
  3138886104746603136059505807150109580654468984617027534851,
  3138886104746625436464427163228394514511087102534705446915,
  3138886106208104772709838799215055324802021082431746113539,
  3138886106208104773050121166215224368686640051903669567491,
  3138886106208104773050126358432851114185651068337991614466,
  3138886106208104773050126358432855949925824140910606450691,
  3138886106208127074135617640649876345536820004196740071428,
  3138886106208216278477536038529336598454621494452429291525,
  3138886106208238579563016936073415388710449135620823744516,
  3138886106208238579563022128370277550352430842585616252931,
  3138886106208260880648492641241407481605937164621340508164,
  3138886107669606410381029276636535946901934087989629190146,
  3138886110592721191831369068448059462077789499321881886724,
  3138886110592743492576567599150429160328773510829913112580,
  3138886112054111321012608563722296543150847033323867504645,
  3138886112054111321352890930564004426156083790568061304836,
  3138886112054111321352896123098549866433485358287338831879,
  3138981882794881679386723955165161107840007611234656813057,
  3138981882794903979791650503540304576561147747804673245185,
  3138981884256606324509899738897282831785274460542607917057,
  3138981885717795749026041467792023172994434092318891474950,
  3138981885717795749706601009178586448953952509455743090691,
  3138981885717795749706601009257814611468216847049287041028,
  3138981885717884953367954673216166148167545096526851375106,
  3138981885717907254793717937601956448298302903641916473344,
  3138981885717929555198644486056331706329613810195935559682,
  3138981885718041059264909121340802035830480794348358369280,
  3138981885718063360350395211260967523409754559528621867011,
  3138981885718063360690672385885047452027053892390350913538,
  3138981885718107962861639373349294147750688579103320473603,
  3138981885718107963542219684160976050600407619162129989636,
  3138981885718152564352057203783011358497748560761602998275,
  3138981885718152564352057203783011358497748560761602998276,
  3138981887179542697616653948089668259790723522858932535301,
  3138981888641066636033048148510375905988088942083010953219,
  3138981888641066636373330515431319205210083366169693356036,
  3138981890102412165765579591608650672233523895683594289156,
  3138981890102568273704233433635002829000546489717179580421,
  3138981891564025308523902574660988339199676620796640722951,
  3138981891564047609609367894997583710711074624908499779586,
  3138981893025393138321062622085212854435818315912176697349,
  3138981893025504645109596577568587612953985208129744502790,
  3138981894487050885972580373712784740689011658297436110851,
  3139077665227620531855113944346747345464691484901645910017,
  3139077665227932743649022840833702399370642509065131294721,
  3139077666689144469590938218707946483533017088402670518276,
  3139077666689389779489523505494243207971111346339171434499,
  3139077672535151016532568130937710733633307603569096294406,
  3139077672535418632280587452081997783096902356743452131334,
  3139077675458154291874938701186960952843869522368970260488,
  3139077675458176591939567305671367026844658194993006346250,
  3139077675458377304771431493401212285980133370386268258310,
  3139173446198991552144351740687733638926842386811862679554,
  3139173446199169959467069453356614942786351182675362217986,
  3139173447660359384663791492825347863506923536923194982402,
  3139173447660426286218822350932121288416064401023762268163,
  3139173447660448588325155541456651886004479537923888676865,
  3139173447660470888730050935892195074304685937031754514433,
  3139173447660493189475254658891423307364851734958110441473,
  3139173447660493189815531833436272655616246938017993097217,
  3139173447660693897543170902183444938016813564553941188609,
  3139173447660738500054409871895675193535508570893537607683,
  3139173449121994826465875210174167258803013843121391042562,
  3139173449122150933383671566843986955561549042010137264130,
  3139173449122217836299847469604318001284444776781480230917,
  3139173453506455136627909729073310246186373312156082208771,
  3139173453506655845036118723879986200994253425920474382342]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch53 : batch53.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch54 : List ℕ := [
  3139173459352483984655020538767934795563913508276601716746,
  3139173459352684697486884726497780054699388683669863628806,
  3139269230093276644114606443161162289779464562467278258178,
  3139269230093499652927726409373183990977327852395920982018,
  3139269231554733679274547566276682288410726179079213776898,
  3139365009603012222601765714370968022794968856045157908482,
  3139365011064469257421424470644784974087379811673496518661,
  3139365011064870673557246572555883003203335328200950972419,
  3139365015449063372735214907045428358099841761447982301188,
  3139365015449308683314354543000657986220983731774558601219,
  3139556574468579130859622182226866013321701147051760975877,
  3139556574468980546995444284137964042437656663579215429635,
  3138215632101267052632733673436767357142100242227915948034,
  3138215632101356256294102914364922660857025164866017329157,
  3138215632101668468768607698712589129254022959478080438278,
  3138215632101668468768618083306306198909280020470738878470,
  3138215633562924796881443332903986538402088985474650963969,
  3138215633563147804333423446759309153613825935228847620097,
  3138311408688200061803728839352368696886242781078277554181,
  3138311408688378471848721064596244753956191017721267650569,
  3138311410149790903816837714574078991501159658933994094597,
  3138311411611203337146099409522387126731293697660135047170,
  3138311411611381746170244534003446584503744959968788774919,
  3138311411611381746510516516092983490750622749553557012484,
  3138311413072905684246335597919642024281719857907918667779,
  3138407189659660289497441912989520297425744883866193264647,
  3138407191120983515422233522859294706799265066643567575044,
  3138407191121206528999332588241026777729051656105832775694,
  3138407192582574357435342398239461326424263875608367497220,
  3138407192582663563818960189862180314528697178940904669188,
  3138407192582663564159247749238433637829782247982380580871,
  3138407194044031393616141006711521038674272496224064208900,
  3138407194044209802640280938816495008049097530625000767497,
  3138407195505577633798554876796208449262205514174527799298,
  3138407195505711439630885912970981285294774082648959844355,
  3138407196967056970043987282128759723910629035321978093572,
  3138407196967079271810038105653117650836965514437726928897,
  3138407196967213076281244866361767005366293334226700435457,
  3138502972092488345286908391426148771673926696373317763077,
  3138502973553945381127403863631378347232591504432403939333,
  3138502973553967682212889953393087509801783338503583662083,
  3138502973553989982958093676471543905357766729945479020548,
  3138502975015380112479605153756089730181884460016693575686,
  3138502975015402415606785445122656626972194427569608818691,
  3138502975015447018118034799587069948655021315234180857859,
  3138598754525271799585972616398865011134911840564851933188,
  3138598755986728834405631372434995057014443247126251208707,
  3138598755986751133449412876315042065727423748941203668996,
  3138598755986751136852236545603654862764753696427352293383,
  3138598755986818039087842521987568377060565209335915118597,
  3138598761832735383388960678724936737024415894420467056647,
  3138598761832757685495288676714919476539129903627026661380,
  3138598763294259319763645100491755928433515553668890394634,
  3138598763294259323166468769701140562938134419483490549768,
  3138598764755760956413983284932791996792653928275959119885,
  3138598764755760960837654054904992021650503128242739773450,
  3138694541342560166558315522121371210517570533157758926852,
  3138694542803994899611933839226861608051842417700219682820,
  3138694542804039501442623652383937398345541713223158693896,
  3138694542804061802187801413581960307210507508293692391430,
  3138694542804061803889218440325056043252300296887401021444,
  3138694542804061803889218440404284205766564634480944971781,
  3138694544265429633005829330956433143184573763442574917642,
  3138694544265541137072093966399357379862329630573782466567,
  3138694544265541138092946259538259467539006088737831747590,
  3138694544265608043391083153537671502891794157386434969602,
  3138694545726998172912605015574390722362804135481386958853,
  3138694545727020474678645454663489113625125613051725381637,
  3138694545727042774743279251523980676041987257661483220999,
  3138694545727065078551024276732425708721759824346685210628,
  3138694545727087379296222807276339081925768416589623951363,
  3138790323775276716920382705213691221994920832198655705092,
  3138790323775432824859036547398499703827365589575337803781,
  3138790325236756052144962817645024896527907652040693088266,
  3138790325236800654656206979733345476092168238470598524934,
  3138790325236822954720835584217753968018383679614955520007,
  3138790325236912160764176201216394236431337546189914931208,
  3138790326698279988519642047114984344128218652454622035978,
  3138790326698302289945400119283143062982898882406741344266,
  3138790326698413797754786367588508468083398266674343149575,
  3138790326698458400606318088973862671118133042139290173444,
  3138886103285034596833294856215572603319118920029240262657,
  3138886103285213003135160275904005726641946652551466483714,
  3138886110592565081851031409727479290728176206861377634314,
  3138886110592609683341418086221586549629296538146293579784,
  3138886110592654286192955000220705892735150273180943548428,
  3138981882794881679046446780620305714941066183576012750850,
  3138981882794881679046446780620310550662792512070622740481,
  3138981884256271812311079871084215029743777670381030965251,
  3138981884256561723019507869947859504102177027470123499522,
  3138981885717706545364677419002271288004428921094183485447,
  3138981885717751147195356847248718567548527189510448644104,
  3138981885717862652622782104235776029504476774723415015428,
  3138981885718018758519710590717660500112207864511876005891,
  3138981885718063360690677578181905986873129166964684783619,
  3138981885718107961840792272428022432332036081608043036672]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch54 : batch54.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def batch55 : List ℕ := [
  3138981891563846899159480275793535858259699062849206124554,
  3138981891563936103501424635474195390651367355049937764364,
  3138981891563936103501424635632651715679896030237025665036,
  3139077673996630353458580847398860188058200923852008751117,
  3139077673996942570016411726363977221242383359848020082701,
  3139173447660403986494470921071802396661281414198382460932,
  3139173447660470889070338495189211772592320651672621907969,
  3139173447660493189475285812751793007401434598540409864196,
  3139173447660493189475296197503966402085220334720156205060,
  3139173447660671596457684812263270987919907038488609259521,
  3139173449121905623485091472354548765932636570491961376772,
  3139173449121994827146481482628589698264877961807856959492]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ok_batch55 : batch55.all passes = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def accepted := [batch0, batch1, batch2, batch3, batch4, batch5, batch6, batch7, batch8, batch9, batch10, batch11, batch12, batch13, batch14, batch15, batch16, batch17, batch18, batch19, batch20, batch21, batch22, batch23, batch24, batch25, batch26, batch27, batch28, batch29, batch30, batch31, batch32, batch33, batch34, batch35, batch36, batch37, batch38, batch39, batch40, batch41, batch42, batch43, batch44, batch45, batch46, batch47, batch48, batch49, batch50, batch51, batch52, batch53, batch54, batch55].flatten
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem verified (n : ℕ) (hn : n ∈ accepted) : passes n = true := by
  have ok : accepted.all passes = true := by
    simp only [accepted,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
      ok_batch0, ok_batch1, ok_batch2, ok_batch3, ok_batch4, ok_batch5, ok_batch6, ok_batch7, ok_batch8, ok_batch9, ok_batch10, ok_batch11, ok_batch12, ok_batch13, ok_batch14, ok_batch15, ok_batch16, ok_batch17, ok_batch18, ok_batch19, ok_batch20, ok_batch21, ok_batch22, ok_batch23, ok_batch24, ok_batch25, ok_batch26, ok_batch27, ok_batch28, ok_batch29, ok_batch30, ok_batch31, ok_batch32, ok_batch33, ok_batch34, ok_batch35, ok_batch36, ok_batch37, ok_batch38, ok_batch39, ok_batch40, ok_batch41, ok_batch42, ok_batch43, ok_batch44, ok_batch45, ok_batch46, ok_batch47, ok_batch48, ok_batch49, ok_batch50, ok_batch51, ok_batch52, ok_batch53, ok_batch54, ok_batch55, Bool.and_true]
  exact List.all_eq_true.mp ok n hn
end Second.Rays

namespace Second.Rays
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
/-- Three assigned anchors realised on a translated cone. -/
def Covered (a b c x y z L : ℝ) : Prop :=
  ∃ n ∈ accepted, ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
    eval r s (unpack n).a = c-a ∧ eval r s (unpack n).b = x-y ∧
    eval r s (unpack n).c = z+L ∧ eval r s (unpack n).d = b-a ∧
    eval r s (unpack n).e = x-z ∧ eval r s (unpack n).f = y+L

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem excluded {a b c x y z L K : ℝ}
    (ax : a*(x+L)=K*x) (by' : b*(y+L)=K*y) (cz : c*(z+L)=K*z) :
    ¬ Covered a b c x y z L := by
  rintro ⟨n,hn,r,s,rp,sp,ha,hb,hc,hd,he,hf⟩
  exact reject (verified n hn) rp sp ha hb hc hd he hf ax by' cz

end
end Second.Rays


namespace Second.Rays
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
/-- A strictly increasing permutation of a finite subset of the line fixes
every point. -/
theorem ordered_fixed {S : Finset ℝ} {f : ℝ → ℝ}
    (eq : S.image f = S) (mono : StrictMonoOn f ↑S) :
    ∀ s ∈ S, f s=s := by
  intro s hs
  by_contra ne
  let bad := S.filter fun t => f t ≠ t
  obtain ⟨u,hu,lo⟩ := bad.exists_min_image id ⟨s,mem_filter.mpr ⟨hs,ne⟩⟩
  obtain ⟨us,nu⟩ := mem_filter.mp hu
  rcases lt_or_gt_of_ne nu with lt|gt
  · have sub : f u ∈ S := eq ▸ mem_image_of_mem f us
    have badu : f u ∈ bad := mem_filter.mpr ⟨sub,(mono sub us lt).ne⟩
    exact lt.not_ge (lo _ badu)
  obtain ⟨v,hv,z⟩ := mem_image.mp (show u ∈ S.image f by rwa [eq])
  have lt : v < u := (mono.lt_iff_lt hv us).mp (by rwa [z])
  exact lt.not_ge (lo v (mem_filter.mpr ⟨hv,by linarith⟩))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
def Hits (S : Finset ℝ) (g : ℝ → ℝ) (L : ℝ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Covered a b c (g a) (g b) (g c) L

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem ordered_reject {S C : Finset ℝ} {K L : ℝ}
    (pole : ∀ x ∈ C, x ≠ -L)
    (coh : ∀ s ∈ S, ∃ x ∈ C, s*(x+L)=K*x)
    (g : ℝ → ℝ) (eq : S.image g=C)
    (mono : StrictMonoOn (fun s => K*(g s/(g s+L))) ↑S)
    (hit : Hits S g L) : False := by
  let f := fun s => K*(g s/(g s+L))
  have sub : S ⊆ S.image f := by
    intro s hs
    obtain ⟨x,hx,ex⟩ := coh _ hs
    have nz : x+L ≠ 0 := fun z => pole x hx (by linarith)
    obtain ⟨t,ht,z⟩ := mem_image.mp (show x ∈ S.image g by rwa [eq])
    refine mem_image.mpr ⟨t,ht,?_⟩
    unfold f
    rw [z,← mul_div_assoc,div_eq_iff nz]
    exact ex.symm
  have fixed := ordered_fixed (eq_of_subset_of_card_le sub card_image_le).symm mono
  have assigned (s) (hs : s ∈ S) : s*(g s+L)=K*g s := by
    have nz : g s+L ≠ 0 := fun z => pole _ (eq ▸ mem_image_of_mem g hs) (by linarith)
    have h := fixed s hs
    change K*(g s/(g s+L))=s at h
    rw [← mul_div_assoc,div_eq_iff nz] at h
    exact h.symm
  obtain ⟨a,ha,b,hb,c,hc,cert⟩ := hit
  exact excluded (assigned a ha) (assigned b hb) (assigned c hc) cert

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
/-- It suffices to test just the two ordered orientations of a chamber.
The condition uses the order of x/(x+L), accounting for both sides
of the pole. -/
theorem both_orders {S C : Finset ℝ} {K L : ℝ}
    (nz : K ≠ 0) (pole : ∀ x ∈ C, x ≠ -L)
    (coh : ∀ s ∈ S, ∃ x ∈ C, s*(x+L)=K*x)
    (g h : ℝ → ℝ) (eqg : S.image g=C) (eqh : S.image h=C)
    (up : StrictMonoOn (fun s => g s/(g s+L)) ↑S)
    (down : StrictAntiOn (fun s => h s/(h s+L)) ↑S)
    (hitg : Hits S g L) (hith : Hits S h L) : False := by
  rcases lt_or_gt_of_ne nz with neg|pos
  · exact ordered_reject pole coh h eqh
      (fun _ hi _ hj lt => mul_lt_mul_of_neg_left (down hi hj lt) neg) hith
  exact ordered_reject pole coh g eqg
    (fun _ hi _ hj lt => mul_lt_mul_of_pos_left (up hi hj lt) pos) hitg

end
end Second.Rays


namespace Second

open Finset
open scoped Classical
noncomputable section

namespace Eight

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
def Short8 (S : Finset ℝ) : Prop :=
  ∃ a h : ℝ, h ≠ 0 ∧ ∀ s ∈ S, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 8 ∧ s = a+h*i

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem place8 {S : Finset ℝ} {a h L : ℝ}
    (ns : S.card = 6) (hn : h ≠ 0) (ln : L ≠ 0)
    (fit : ∀ s ∈ S, ∃ i : ℤ, 0 ≤ i ∧ i ≤ 8 ∧ s=a+h*i) :
    ∃ (u g : ℝ) (d : ℕ) (p : ℝ → ℤ), g ≠ 0 ∧ 0 < L/g ∧
      (∀ s ∈ S, 0 ≤ p s ∧ p s ≤ d ∧ s = u+g*p s) ∧
      u ∈ S ∧ u+g*d ∈ S ∧ 5 ≤ d ∧ d ≤ 8 := by
  choose! v hv using fit
  have orien : ∃ (g : ℝ) (w : ℝ → ℤ), g ≠ 0 ∧ 0 < L/g ∧
      (∀ s ∈ S, s = a+g*w s) ∧ (∀ s ∈ S, ∀ t ∈ S, w s - w t ≤ 8) := by
    rcases lt_or_gt_of_ne (div_ne_zero ln hn) with lt|gt
    · refine ⟨-h, fun s => -v s, neg_ne_zero.mpr hn,by rw [div_neg]; exact neg_pos.mpr lt,?_,?_⟩
      · intro s hs
        simpa using (hv s hs).2.2
      intro s hs t ht
      have hs0 := hv s hs
      have ht0 := hv t ht
      change -v s - -v t ≤ 8
      omega
    refine ⟨h,v,hn,gt,fun s hs => (hv s hs).2.2,?_⟩
    intro s hs t ht
    have hs0 := hv s hs
    have ht0 := hv t ht
    omega
  obtain ⟨g,w,nz,lg,rep,bnd⟩ := orien
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu,lo⟩ := S.exists_min_image w ne
  obtain ⟨r,hr,hi⟩ := S.exists_max_image w ne
  let p := fun s => w s-w u
  let d := (w r-w u).toNat
  have ed : (d:ℤ) = w r-w u := Int.toNat_of_nonneg (sub_nonneg.mpr (lo r hr))
  have pos (s) (hs : s ∈ S) : 0 ≤ p s ∧ p s ≤ d ∧ s = u+g*p s := by
    refine ⟨sub_nonneg.mpr (lo s hs),by rw [ed]; unfold p; have := hi s hs; omega,?_⟩
    unfold p
    push_cast
    linear_combination rep s hs - rep u hu
  have ii : Set.InjOn p ↑S := fun s hs t ht eq => by
    rw [(pos s hs).2.2,eq,← (pos t ht).2.2]
  have sub : S.image p ⊆ Icc 0 (d:ℤ) := image_subset_iff.mpr fun s hs =>
    mem_Icc.mpr ⟨(pos s hs).1,(pos s hs).2.1⟩
  have count := card_le_card sub
  rw [card_image_iff.mpr ii,ns,Int.card_Icc] at count
  have := bnd r hr u hu
  refine ⟨u,g,d,p,nz,lg,pos,hu,?_,by omega,by omega⟩
  have e : p r = (d:ℤ) := ed.symm
  have eq := (pos r hr).2.2
  rw [e,Int.cast_natCast] at eq
  exact eq ▸ hr


end Eight

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
def Last : Prop :=
  ∀ S C : Finset ℝ, S.card = 6 → ¬ Eight.Short8 S → 7 ≤ (Distances S).card →
    (∀ u : ℝ, ∃ v : ℝ, v ≠ 0 ∧ v ≠ u ∧ v ≠ -u ∧ Twice S v) →
    C.card = 6 → 0 ∉ C → (∀ x ∈ C, ∃ s ∈ S, s+x ∈ S) →
    ∀ L K : ℝ, L ≠ 0 → K ≠ 0 → (∃ x ∈ C, L*x < 0) →
    ((∃ s ∈ S, s+L ∈ S) ∨ (∃ s ∈ S, s+(L-C.sum id) ∈ S)) →
    ∀ f : ℝ → ℝ, S.image f = C → Set.InjOn f ↑S → Compatible f S L K →
    (∀ s ∈ S, s*(f s+L)=K*f s) →
    ¬ Rays.Hits S f L →
    ((∃ s ∈ S, s+L ∈ S) ∨ (∃ t ∈ C, ∃ s ∈ S, s+(L-t) ∈ S ∨ s+(2*L-t) ∈ S)) →
    (∀ t ∈ C, ¬ Twice S t → ∀ u ∈ C,
      ∃ s ∈ S, s+(u+L) ∈ S ∨ s+(u+L)-t ∈ S ∨ s+(u+L)-2*t ∈ S) →
    ∀ a b : ℝ, a ∉ S → b ∉ S → b-a = L + C.sum id →
    let A := insert a S
    let B := insert b S
    2 ≤ (A.filter fun t => t+L ∈ B).card →
    (A.filter fun t => t+L ∈ B).card ≤ 5 →
    (∃ w : ℝ → ℝ, A.image w = B ∧ C ⊆ A.image fun t => w t-t) →
    (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun t => t+x ∈ B).card ∧
      ∃ t ∈ A, t+(x+L) ∈ B) → False

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem transfer (rem : Last) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  apply narrow
  intro S C ns short nd twice nc no inside L K ln kn adverseLabel il f image inj compat coh
    a b ha hb bal _A _B wide cap perm target
  have all : ∀ s ∈ S, ∃ t ∈ C, s*(t+L)=K*t := fun s hs =>
    ⟨f s,image ▸ mem_image_of_mem f hs,coh s hs⟩
  have long : ¬ Eight.Short8 S := by
    rintro ⟨r,h,hn,fit⟩
    obtain ⟨u,g,d,p,nz,lg,pos,hu,hr,_,de⟩ := Eight.place8 ns hn ln fit
    by_cases eq : d = 8
    · subst d
      norm_num at pos hr
      exact Eight.no_eight ns nc no nz lg p pos hu hr inside all ha hb bal wide perm target
    apply short
    refine ⟨u,g,nz,fun s hs => ?_⟩
    obtain ⟨i,j,k⟩ := pos s hs
    exact ⟨p s,i,by omega,k⟩
  have avoid : ¬ Rays.Hits S f L := by
    rintro ⟨i,hi,j,hj,k,hk,h⟩
    exact Rays.excluded (coh i hi) (coh j hj) (coh k hk) h
  have shift := Eight.short_shift ha hb (by rw [card_insert_of_notMem ha,ns])
    (by rw [card_insert_of_notMem hb,ns]) nc (L:=L)
    (by rw [sum_insert ha,sum_insert hb,id_eq,id_eq]; linarith) wide perm
  exact rem S C ns long nd twice nc no inside L K ln kn adverseLabel il
    f image inj compat coh avoid shift
    (fun t ht few x hx => Eight.singleton (target t ht).2.1 few _ (target x hx).2.2)
    a b ha hb bal wide cap perm target

end
end Second
end
-- === END W28SecondResult.lean ===

-- === BEGIN W28SecondScalar.lean ===
section
namespace Second.Pairs
open Finset

def count (Z : Finset ℤ) (x : ℤ) : ℕ :=
  (Z.filter fun s => s+x ∈ Z).card

structure Row where
  Z : Finset ℤ
  x : ℤ
  y : ℤ
  d : ℤ
  l : ℤ

def passes (r : Row) : Bool :=
  let n := count r.Z
  let x := r.x
  let y := r.y
  let d := r.d
  let k := r.y+r.l
  decide ((2 ≤ n x ∨ x ≠ d) ∧
    ((x ≠ d ∧ y ≠ d ∧ n x < 3 ∧ n y < 3) →
       (0 < n (x-y) ∨ 0 < n (d-x-y)) ∧
       (n x < 2 → 0 < n (x-y) ∧ 0 < n (d-x-y))) ∧
    (n x < 2 → 0 < n k ∨ 0 < n (k-x) ∨ 0 < n (k-2*x)))

noncomputable section
open scoped Classical
variable {a b h p t u : ℝ} {S C : Finset ℝ} {Z : Finset ℤ}

def occ (S : Finset ℝ) (t : ℝ) := (S.filter fun s => s+t ∈ S).card

theorem contacts (rich : 3 ≤ ((insert a S).filter fun s => s+t ∈ insert b S).card)
    (few : occ S t < 3) :
    (t ≠ b-a → a+t ∈ S ∨ b-t ∈ S) ∧
    (occ S t < 2 → t ≠ b-a ∧ a+t ∈ S ∧ b-t ∈ S) := by
  let R := (insert a S).filter fun s => s+t ∈ insert b S
  let I := S.filter fun s => s+t ∈ S
  change I.card < 3 at few
  change 3 ≤ R.card at rich
  have sub : R ⊆ I ∪ ({a,b-t} : Finset ℝ) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    rcases mem_insert.mp u with h|h
    · exact mem_union_right _ (mem_insert.mpr (.inl h))
    rcases mem_insert.mp v with k|k
    · exact mem_union_right _ (mem_insert.mpr (.inr (mem_singleton.mpr (eq_sub_of_add_eq k))))
    exact mem_union_left _ (mem_filter.mpr ⟨h,k⟩)
  constructor
  · intro ne
    by_contra! bad
    have le : R ⊆ I := by
      intro x hx
      obtain ⟨u,v⟩ := mem_filter.mp hx
      rcases mem_insert.mp u with i|i
      · rcases mem_insert.mp v with j|j
        · exact (ne (by linarith)).elim
        exact (bad.1 (i ▸ j)).elim
      rcases mem_insert.mp v with j|j
      · exact (bad.2 ((eq_sub_of_add_eq j) ▸ i)).elim
      exact mem_filter.mpr ⟨i,j⟩
    have := card_le_card le
    omega
  intro single
  change I.card < 2 at single
  have ub := card_union_le I ({a,b-t} : Finset ℝ)
  have ne : a ≠ b-t := by
    intro bad
    have sm : ({a,b-t} : Finset ℝ) = {a} := by rw [← bad]; ext; simp
    have le := (card_le_card sub).trans ub
    rw [sm,card_singleton] at le
    omega
  rw [card_pair ne] at ub
  have eq := eq_of_subset_of_card_le sub (by omega)
  have ext : ({a,b-t} : Finset ℝ) ⊆ R := by rw [eq]; exact subset_union_right
  have s := (mem_filter.mp (ext (mem_insert_self ..))).2
  have q := (mem_filter.mp (ext (mem_insert_of_mem (mem_singleton_self _)))).1
  exact ⟨fun z => ne (by linarith),
    (mem_insert.mp s).resolve_left (fun e => ne (eq_sub_of_add_eq e)),
    (mem_insert.mp q).resolve_left ne.symm⟩

theorem exists_gap (x : ℝ) (u v : ℝ) (hu : u ∈ S) (hv : v ∈ S) (e : x=v-u) :
    0 < occ S x := by
  exact card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,by rwa [show u+x=v by linarith]⟩⟩

theorem pairs (ht : a+t ∈ S ∨ b-t ∈ S) (hu : a+u ∈ S ∨ b-u ∈ S) :
    0 < occ S (t-u) ∨ 0 < occ S (b-a-t-u) := by
  rcases ht with p|p <;> rcases hu with q|q
  · exact .inl (exists_gap _ _ _ q p (by ring))
  · exact .inr (exists_gap _ _ _ p q (by ring))
  · exact .inr (exists_gap _ _ _ q p (by ring))
  exact .inl (exists_gap _ _ _ p q (by ring))

theorem both (ht : a+t ∈ S ∧ b-t ∈ S) (hu : a+u ∈ S ∨ b-u ∈ S) :
    0 < occ S (t-u) ∧ 0 < occ S (b-a-t-u) := by
  rcases hu with q|q
  · exact ⟨exists_gap _ _ _ q ht.1 (by ring),exists_gap _ _ _ q ht.2 (by ring)⟩
  exact ⟨exists_gap _ _ _ ht.2 q (by ring),exists_gap _ _ _ ht.1 q (by ring)⟩

theorem project_count (nz : h ≠ 0) (f : ℝ → ℤ)
    (pos : ∀ s ∈ S, f s ∈ Z ∧ s=p+h*f s)
    (x : ℤ) : occ S (h*x) ≤ count Z x := by
  let R := S.filter fun s => s+h*x ∈ S
  have inj : Set.InjOn f ↑R := by
    intro s hs v hv eq
    rw [(pos _ (mem_filter.mp hs).1).2,eq,← (pos _ (mem_filter.mp hv).1).2]
  change R.card ≤ _
  rw [← card_image_iff.mpr inj]
  apply card_le_card
  apply image_subset_iff.mpr
  intro s hs
  obtain ⟨ss,st⟩ := mem_filter.mp hs
  obtain ⟨z,r⟩ := pos _ ss
  obtain ⟨q,w⟩ := pos _ st
  have e : (f (s+h*x):ℝ) = f s+(x:ℝ) := by
    apply mul_left_cancel₀ nz
    linear_combination r-w
  have k : f (s+h*x) = f s+x := by exact_mod_cast e
  exact mem_filter.mpr ⟨z,k ▸ q⟩



set_option maxHeartbeats 900000 in
theorem necessary (r : Row) (nz : h ≠ 0) (f : ℝ → ℤ)
    (pos : ∀ s ∈ S, f s ∈ r.Z ∧ s=p+h*f s)
    (shift : b-a=h*r.d)
    (richx : 3 ≤ ((insert a S).filter fun s => s+h*r.x ∈ insert b S).card)
    (richy : 3 ≤ ((insert a S).filter fun s => s+h*r.y ∈ insert b S).card)
    (slot : ∃ s ∈ insert a S, s+(h*r.y+h*r.l) ∈ insert b S) :
    passes r = true := by
  have proj := project_count nz f pos
  have same (i : ℤ) : h*i = b-a ↔ i=r.d := by
    rw [shift,mul_right_inj' nz]
    exact Int.cast_inj
  have one (i : ℤ) (u : ℝ) (e : u=h*i) (hit : 0 < occ S u) : 0 < count r.Z i := by
    rw [e] at hit
    exact hit.trans_le (proj i)
  unfold passes
  apply decide_eq_true
  refine ⟨?_,?_,?_⟩
  · by_cases many : 2 ≤ count r.Z r.x
    · exact .inl many
    have lo := proj r.x
    have few := (contacts richx (by omega)).2 (by omega)
    exact .inr (mt (same _).mpr few.1)
  · rintro ⟨nx,ny,fx,fy⟩
    have hx := contacts richx ((proj _).trans_lt fx)
    have hy := contacts richy ((proj _).trans_lt fy)
    have ux := hx.1 (mt (same _).mp nx)
    have uy := hy.1 (mt (same _).mp ny)
    have p1 := one (r.x-r.y) (h*r.x-h*r.y) (by push_cast; ring)
    have p2 := one (r.d-r.x-r.y) (b-a-h*r.x-h*r.y) (by rw [shift]; push_cast; ring)
    refine ⟨(pairs ux uy).imp p1 p2,?_⟩
    intro low
    have tie := both (hx.2 ((proj _).trans_lt low)).2 uy
    exact ⟨p1 tie.1,p2 tie.2⟩
  intro low
  have small : ¬ Twice S (h*r.x) := not_le_of_gt ((proj _).trans_lt low)
  obtain ⟨s,hs,u|u|u⟩ := Eight.singleton richx small _ slot
  · exact .inl (one _ (h*r.y+h*r.l) (by push_cast; ring)
      (exists_gap _ _ _ hs u (by ring)))
  · exact .inr (.inl (one _ (h*r.y+h*r.l-h*r.x) (by push_cast; ring)
      (exists_gap _ _ _ hs u (by ring))))
  exact .inr (.inr (one _ (h*r.y+h*r.l-2*(h*r.x)) (by push_cast; ring)
    (exists_gap _ _ _ hs u (by ring))))

end
end Second.Pairs

namespace Second.Pairs
open Finset
set_option maxRecDepth 4000 in
set_option maxHeartbeats 15000000 in
def casesList : List Row := [
  ⟨{0,1,2,3,6,10},-8,4,7,2⟩,
  ⟨{0,1,2,4,5,9},-7,-7,-4,1⟩,
  ⟨{0,1,2,4,5,9},-8,4,-11,2⟩,
  ⟨{0,1,2,4,6,9},-7,-7,-3,1⟩,
  ⟨{0,1,2,4,6,9},-9,3,-17,3⟩,
  ⟨{0,1,2,4,6,10},-5,5,0,7⟩,
  ⟨{0,1,2,4,6,10},-10,-10,0,14⟩,
  ⟨{0,1,2,4,6,11},-11,1,14,19⟩,
  ⟨{0,1,2,4,7,10},-5,-5,12,8⟩,
  ⟨{0,1,2,4,7,10},-7,-7,2,10⟩,
  ⟨{0,1,2,4,7,10},-8,-8,-3,11⟩,
  ⟨{0,1,2,4,7,10},-7,5,-13,13⟩,
  ⟨{0,1,2,4,8,16},-12,-3,15,18⟩,
  ⟨{0,1,2,4,8,16},-16,-7,-5,22⟩,
  ⟨{0,1,2,5,7,9},-9,-9,-4,3⟩,
  ⟨{0,1,2,6,8,10},-7,-7,-7,1⟩,
  ⟨{0,1,2,6,8,10},1,4,-8,2⟩,
  ⟨{0,1,2,6,8,10},-10,-7,-22,4⟩,
  ⟨{0,1,5,6,7,9},-5,5,-10,1⟩,
  ⟨{0,1,5,6,7,9},-7,-7,0,1⟩,
  ⟨{0,1,5,6,7,9},-8,4,-15,2⟩,
  ⟨{0,1,5,6,7,9},-9,3,-20,3⟩,
  ⟨{0,1,5,6,9,12},-8,7,-15,2⟩,
  ⟨{0,1,5,6,9,12},-12,6,-20,3⟩,
  ⟨{0,2,3,4,5,9},-9,-9,-2,5⟩,
  ⟨{0,2,3,4,5,10},-8,-8,-1,5⟩,
  ⟨{0,2,3,4,5,10},-4,5,-11,7⟩,
  ⟨{0,2,3,4,7,9},-9,9,-14,3⟩,
  ⟨{0,2,3,4,7,10},-8,10,-10,2⟩,
  ⟨{0,2,3,4,7,10},-10,-1,-20,4⟩,
  ⟨{0,2,3,4,8,9},-7,-7,0,1⟩,
  ⟨{0,2,3,4,8,9},-5,5,-10,1⟩,
  ⟨{0,2,3,4,8,9},-8,4,-15,2⟩,
  ⟨{0,2,3,4,8,9},-9,3,-20,3⟩,
  ⟨{0,2,3,4,8,10},-7,-7,1,1⟩,
  ⟨{0,2,3,4,8,10},-7,5,-11,1⟩,
  ⟨{0,2,3,4,8,10},-8,1,-16,2⟩,
  ⟨{0,2,3,4,8,10},-10,-1,-26,4⟩,
  ⟨{0,2,3,4,8,14},-14,-5,5,2⟩,
  ⟨{0,2,3,4,8,14},-14,10,-25,2⟩,
  ⟨{0,2,3,6,8,10},1,10,0,2⟩,
  ⟨{0,2,3,6,8,10},-10,-10,-10,4⟩,
  ⟨{0,2,4,5,6,9},-3,5,-9,1⟩,
  ⟨{0,2,4,5,6,9},-9,3,-19,3⟩,
  ⟨{0,2,4,5,6,11},-9,3,20,1⟩,
  ⟨{0,2,4,5,6,12},-8,1,17,2⟩,
  ⟨{0,2,4,5,8,12},-10,-10,-5,4⟩,
  ⟨{0,2,4,5,8,14},-1,8,7,10⟩,
  ⟨{0,2,4,5,8,14},-10,-10,-13,14⟩,
  ⟨{0,2,4,5,8,14},-14,2,4,22⟩,
  ⟨{0,2,4,7,8,9},-9,-9,-4,3⟩,
  ⟨{0,2,4,7,8,10},1,10,0,2⟩,
  ⟨{0,2,4,7,8,10},-10,-10,-10,4⟩,
  ⟨{0,2,4,7,8,12},-10,8,-11,4⟩,
  ⟨{0,2,4,7,8,12},-6,12,27,18⟩,
  ⟨{0,2,4,7,8,12},-10,8,7,22⟩,
  ⟨{0,2,4,8,9,10},-7,-7,-7,1⟩,
  ⟨{0,2,4,8,9,10},1,4,-8,2⟩,
  ⟨{0,2,4,8,9,10},-10,-7,-22,4⟩,
  ⟨{0,2,4,8,9,14},-10,10,-11,2⟩,
  ⟨{0,2,4,8,9,14},-8,10,-9,2⟩,
  ⟨{0,2,5,6,7,9},-9,9,-14,3⟩,
  ⟨{0,2,6,7,8,10},-7,5,-11,1⟩,
  ⟨{0,2,6,7,8,10},-7,-7,1,1⟩,
  ⟨{0,2,6,7,8,10},-8,1,-16,2⟩,
  ⟨{0,2,6,7,8,10},-10,-1,-26,4⟩,
  ⟨{0,3,4,5,7,9},-3,5,-9,1⟩,
  ⟨{0,3,4,5,7,9},-9,3,-19,3⟩,
  ⟨{0,3,4,5,7,12},-8,-1,-15,2⟩,
  ⟨{0,3,4,6,8,14},-14,-5,-28,2⟩,
  ⟨{0,3,4,6,8,14},-10,-1,-2,4⟩,
  ⟨{0,3,5,7,8,9},-7,-7,-3,1⟩,
  ⟨{0,3,5,7,8,9},-9,3,-17,3⟩,
  ⟨{0,3,6,7,8,10},-8,10,-10,2⟩,
  ⟨{0,3,6,7,8,10},-10,-1,-20,4⟩,
  ⟨{0,3,6,7,11,12},-8,7,-15,2⟩,
  ⟨{0,3,6,7,11,12},-12,6,-20,3⟩,
  ⟨{0,3,6,8,9,10},-5,-5,12,8⟩,
  ⟨{0,3,6,8,9,10},-7,-7,2,10⟩,
  ⟨{0,3,6,8,9,10},-8,-8,-3,11⟩,
  ⟨{0,3,6,8,9,10},-7,5,-13,13⟩,
  ⟨{0,4,5,6,7,9},-9,-9,-2,5⟩,
  ⟨{0,4,5,6,8,14},-8,4,-20,2⟩,
  ⟨{0,4,5,6,8,14},-14,10,-30,2⟩,
  ⟨{0,4,5,7,8,9},-7,-7,-4,1⟩,
  ⟨{0,4,5,7,8,9},-8,4,-11,2⟩,
  ⟨{0,4,5,8,10,12},-10,8,-11,4⟩,
  ⟨{0,4,5,8,10,12},-6,12,27,18⟩,
  ⟨{0,4,5,8,10,12},-10,8,7,22⟩,
  ⟨{0,4,6,8,9,10},-5,5,0,7⟩,
  ⟨{0,4,6,8,9,10},-10,-10,0,14⟩,
  ⟨{0,4,6,8,9,14},-10,10,-21,2⟩,
  ⟨{0,4,6,8,11,16},-12,12,-9,18⟩,
  ⟨{0,4,7,8,9,10},-8,4,7,2⟩,
  ⟨{0,4,7,8,10,12},-10,-10,-5,4⟩,
  ⟨{0,4,8,9,10,16},-16,2,-45,4⟩,
  ⟨{0,4,8,9,10,16},-10,4,5,4⟩,
  ⟨{0,4,8,9,10,16},-16,2,-25,10⟩,
  ⟨{0,5,6,7,8,10},-8,-8,-1,5⟩,
  ⟨{0,5,6,7,8,10},-4,5,-11,7⟩,
  ⟨{0,5,6,7,9,11},-9,3,20,1⟩,
  ⟨{0,5,6,8,10,14},-10,10,-21,2⟩,
  ⟨{0,5,6,10,12,14},-8,10,-9,2⟩,
  ⟨{0,5,6,10,12,14},-10,10,-11,2⟩,
  ⟨{0,5,7,8,9,12},-8,-1,-15,2⟩,
  ⟨{0,5,7,9,10,11},-11,1,14,19⟩,
  ⟨{0,5,8,10,12,16},-12,12,-9,18⟩,
  ⟨{0,6,7,8,10,12},-8,1,17,2⟩,
  ⟨{0,6,7,8,12,16},-16,2,-45,4⟩,
  ⟨{0,6,7,8,12,16},-10,4,5,4⟩,
  ⟨{0,6,7,8,12,16},-16,2,-25,10⟩,
  ⟨{0,6,8,9,10,14},-14,10,-30,2⟩,
  ⟨{0,6,8,9,10,14},-8,4,-20,2⟩,
  ⟨{0,6,8,10,11,14},-14,-5,-28,2⟩,
  ⟨{0,6,8,10,11,14},-10,-1,-2,4⟩,
  ⟨{0,6,9,10,12,14},-1,8,7,10⟩,
  ⟨{0,6,9,10,12,14},-10,-10,-13,14⟩,
  ⟨{0,6,9,10,12,14},-14,2,4,22⟩,
  ⟨{0,6,10,11,12,14},-14,10,-25,2⟩,
  ⟨{0,6,10,11,12,14},-14,-5,5,2⟩,
  ⟨{0,8,12,14,15,16},-12,-3,15,18⟩,
  ⟨{0,8,12,14,15,16},-16,-7,-5,22⟩]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 15000000 in
theorem none : casesList.any passes = false := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 15000000 in
theorem eliminate {S : Finset ℝ} {p h a b : ℝ} {r : Row} (mem : r ∈ casesList)
    (nz : h ≠ 0) (f : ℝ → ℤ) (pos : ∀ s ∈ S, f s ∈ r.Z ∧ s=p+h*f s)
    (shift : b-a=h*r.d)
    (richx : 3 ≤ ((insert a S).filter fun s => s+h*r.x ∈ insert b S).card)
    (richy : 3 ≤ ((insert a S).filter fun s => s+h*r.y ∈ insert b S).card)
    (slot : ∃ s ∈ insert a S, s+(h*r.y+h*r.l) ∈ insert b S) : False := by
  have yes : casesList.any passes = true := List.any_eq_true.mpr
    ⟨r,mem,necessary r nz f pos shift richx richy slot⟩
  exact Bool.false_ne_true (none.symm.trans yes)
end Second.Pairs
end
-- === END W28SecondScalar.lean ===

-- === BEGIN W29SecondFinal.lean ===
section
namespace Second.Fan
open Second.Sections

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
abbrev I := Fin 5
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
abbrev X := Vec I
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
abbrev Form := Test I

structure Ray where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
deriving DecidableEq, Repr

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
abbrev Rays := List Ray
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
abbrev Tie := ℕ × ℕ × ℕ × ℕ

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
noncomputable def vec (r : Ray) : X := ![(r.a:ℝ), r.b, r.c, r.d, r.e]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
noncomputable def coord (i : I) : Form where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coord_apply (i : I) (x : X) : coord i x = x i := rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
noncomputable def point : ℕ → Form
  | 0 => 0
  | 1 => coord 0
  | 2 => coord 0 + coord 1
  | 3 => coord 0 + coord 1 + coord 2
  | 4 => coord 0 + coord 1 + coord 2 + coord 3
  | _ => coord 0 + coord 1 + coord 2 + coord 3 +
    coord 4

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
def atRay (r : Ray) : ℕ → ℕ
  | 0 => 0
  | 1 => r.a
  | 2 => r.a+r.b
  | 3 => r.a+r.b+r.c
  | 4 => r.a+r.b+r.c+r.d
  | _ => r.a+r.b+r.c+r.d+r.e

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem point_vec (r : Ray) (i : ℕ) : point i (vec r) = (atRay r i : ℝ) := by
  rcases i with _|(_|(_|(_|(_|i))))
  all_goals simp [point,vec,atRay]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem vec_nn (r : Ray) (i : I) : 0 ≤ vec r i := by
  fin_cases i <;> simp [vec]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
noncomputable def line (f : Tie) : Form :=
  (point f.2.1 + point f.2.2.1) - (point f.1 + point f.2.2.2)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
def left (f : Tie) (r : Ray) : ℕ := atRay r f.2.1 + atRay r f.2.2.1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
def right (f : Tie) (r : Ray) : ℕ := atRay r f.1 + atRay r f.2.2.2

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem line_vec (f : Tie) (r : Ray) :
    line f (vec r) = (left f r : ℝ) - (right f r : ℝ) := by
  simp [line,point_vec,left,right]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem line_eq (f : Tie) (r : Ray) : line f (vec r)=0 ↔ left f r = right f r := by
  rw [line_vec,sub_eq_zero,Nat.cast_inj]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem line_pos (f : Tie) (r : Ray) : 0 < line f (vec r) ↔ right f r < left f r := by
  rw [line_vec,sub_pos,Nat.cast_lt]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem line_neg (f : Tie) (r : Ray) : line f (vec r) < 0 ↔ left f r < right f r := by
  rw [line_vec,sub_neg,Nat.cast_lt]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
def comb (s t : ℕ) (p q : Ray) : Ray :=
  ⟨s*p.a+t*q.a,s*p.b+t*q.b,s*p.c+t*q.c,s*p.d+t*q.d,s*p.e+t*q.e⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem vec_comb (s t : ℕ) (p q : Ray) :
    vec (comb s t p q) = (s:ℝ) • vec p + (t:ℝ) • vec q := by
  funext i
  fin_cases i <;> simp [vec,comb]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
def mix (f : Tie) (p q : Ray) : Ray :=
  comb (left f p - right f p) (right f q - left f q) q p

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem vec_mix (f : Tie) (p q : Ray) (hp : right f p < left f p)
    (hq : left f q < right f q) :
    vec (mix f p q) = line f (vec p) • vec q - line f (vec q) • vec p := by
  rw [mix,vec_comb,Nat.cast_sub hp.le,Nat.cast_sub hq.le,line_vec,line_vec,
      ← neg_sub (left f q:ℝ) (right f q:ℝ),neg_smul,sub_eq_add_neg (_ • _)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
def points (T : Rays) : Set X := {x | ∃ r ∈ T, vec r = x}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
def splitAtTie (T : Rays) (f : Tie) : Rays :=
  T.filter (fun p => left f p == right f p) ++
  (T.filter fun p => decide (right f p < left f p)).flatMap fun p =>
    (T.filter fun q => decide (left f q < right f q)).map (mix f p)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem split_correct (T : Rays) (f : Tie) :
    points (splitAtTie T f) = cross (points T) (line f) := by
  ext z
  constructor
  · rintro ⟨r,hr,rfl⟩
    rcases List.mem_append.mp hr with zero|both
    · obtain ⟨rt,eq⟩ := List.mem_filter.mp zero
      exact .inl ⟨⟨r,rt,rfl⟩,(line_eq ..).mpr (eq_of_beq eq)⟩
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp both
    obtain ⟨pt,pos⟩ := List.mem_filter.mp hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    obtain ⟨qt,neg⟩ := List.mem_filter.mp hq
    have a := of_decide_eq_true pos
    have b := of_decide_eq_true neg
    exact .inr ⟨vec p,⟨p,pt,rfl⟩,vec q,⟨q,qt,rfl⟩,
      (line_pos ..).mpr a,(line_neg ..).mpr b,vec_mix _ _ _ a b⟩
  rintro (⟨⟨r,rt,rfl⟩,ez⟩|⟨_,⟨p,pt,rfl⟩,_,⟨q,qt,rfl⟩,pos,neg,rfl⟩)
  · exact ⟨r,List.mem_append.mpr (.inl (List.mem_filter.mpr
      ⟨rt,beq_iff_eq.mpr ((line_eq ..).mp ez)⟩)),rfl⟩
  have a := (line_pos ..).mp pos
  have b := (line_neg ..).mp neg
  refine ⟨mix f p q,List.mem_append.mpr (.inr ?_),vec_mix _ _ _ a b⟩
  exact List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨pt,decide_eq_true a⟩,
    List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨qt,decide_eq_true b⟩,rfl⟩⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
def spans (T : Rays) (V : Space I) : Prop :=
  BasisOn V (points T) ∧ points T ⊆ V

variable {T : Rays} {V : Space I} {x : X}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem split_spans (h : spans T V) (f : Tie) :
    spans (splitAtTie T f) (V ⊓ LinearMap.ker (line f)) := by
  rw [spans,split_correct]
  refine ⟨cut h.1 _,?_⟩
  rintro z (⟨zr,zero⟩|⟨p,pr,q,qr,_,_,rfl⟩)
  · exact ⟨h.2 zr,LinearMap.mem_ker.mpr zero⟩
  refine ⟨V.sub_mem (V.smul_mem _ (h.2 qr)) (V.smul_mem _ (h.2 pr)),?_⟩
  apply LinearMap.mem_ker.mpr
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
def zeroOn (T : Rays) (f : Tie) : Bool := T.all fun r => left f r == right f r

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem zero_iff (T : Rays) (f : Tie) :
    zeroOn T f = true ↔ ∀ y ∈ points T, line f y = 0 := by
  rw [zeroOn,List.all_eq_true]
  constructor
  · rintro h _ ⟨r,hr,rfl⟩
    exact (line_eq ..).mpr (eq_of_beq (h r hr))
  intro h r hr
  exact beq_iff_eq.mpr ((line_eq ..).mp (h _ ⟨r,hr,rfl⟩))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem from_zero (sp : spans T V) (xv : x ∈ V) (xp : ∀ i, 0 ≤ x i)
    (f : Tie) (hz : zeroOn T f = true) : line f x = 0 :=
  from_rays sp.1 xv xp (fun y yr _ => (zero_iff T f).mp hz y yr)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
def both (T : Rays) (f : Tie) : Bool :=
  (T.any fun p => decide (right f p < left f p)) &&
  (T.any fun q => decide (left f q < right f q))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1200 in
theorem sign_check (sp : spans T V) (xv : x ∈ V) (xp : ∀ i, 0 < x i)
    (f : Tie) (fx : line f x = 0) (nz : ¬ zeroOn T f = true) :
    both T f = true := by
  obtain ⟨y,yr,nz'⟩ : ∃ y ∈ points T, line f y ≠ 0 := by
    by_contra! bad
    exact nz ((zero_iff ..).mpr bad)
  have good : Good V y := by
    refine ⟨sp.2 yr,?_,fun eq => nz' (by rw [eq,map_zero])⟩
    obtain ⟨u,_,rfl⟩ := yr
    exact vec_nn _
  obtain ⟨⟨_,⟨p,pt,rfl⟩,_,a⟩,⟨_,⟨q,qt,rfl⟩,_,b⟩⟩ : 
      (∃ y ∈ points T, Good V y ∧ 0 < line f y) ∧
      (∃ z ∈ points T, Good V z ∧ line f z < 0) := by
    rcases testable sp.1 xv xp fx with van|ok
    · exact (nz' (van _ yr good)).elim
    exact ok
  rw [both,Bool.and_eq_true]
  exact ⟨List.any_eq_true.mpr ⟨p,pt,decide_eq_true ((line_pos ..).mp a)⟩,
     List.any_eq_true.mpr ⟨q,qt,decide_eq_true ((line_neg ..).mp b)⟩⟩

end Second.Fan

namespace Second.Fan
open Second.Sections

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
/-- Entries in excluded were strictly nonzero on the given point.
The hit branch is impossible when the enlarged equations would force
one of them to vanish. Rays are retained unscaled, with multiplicities. -/
def walk : List Tie → List Tie → Rays → List Rays
  | [], _, T => [T]
  | f::fs, excluded, T =>
    if zeroOn T f then walk fs excluded T
    else
      let skip := walk fs (f::excluded) T
      if both T f then
        let Q := splitAtTie T f
        if excluded.any (zeroOn Q) then skip
        else walk fs excluded Q ++ skip
      else skip

variable {T : Rays} {V : Space I} {x : X}

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
theorem walk_hit (tests excl : List Tie) (sp : spans T V) (xv : x ∈ V)
    (xp : ∀ i, 0 < x i) (neg : ∀ f ∈ excl, line f x ≠ 0) :
    ∃ Q ∈ walk tests excl T, ∃ W : Space I, W ≤ V ∧ spans Q W ∧ x ∈ W ∧
      ∀ f ∈ tests, line f x = 0 → zeroOn Q f = true := by
  induction tests generalizing T V excl with
  | nil => exact ⟨T,by simp [walk],V,le_rfl,sp,xv,by simp⟩
  | cons f fs ih =>
    by_cases hz : zeroOn T f = true
    · rw [walk,if_pos hz]
      obtain ⟨Q,mem,W,wv,sq,xw,rest⟩ := ih excl sp xv neg
      refine ⟨Q,mem,W,wv,sq,xw,?_⟩
      intro g hg gx
      rcases List.mem_cons.mp hg with rfl|gm
      · apply (zero_iff ..).mpr
        rintro _ ⟨r,hr,rfl⟩
        exact from_zero sp (wv (sq.2 ⟨r,hr,rfl⟩)) (vec_nn _) _ hz
      exact rest _ gm gx
    by_cases hit : line f x = 0
    · have yes := sign_check sp xv xp f hit hz
      let U := V ⊓ LinearMap.ker (line f)
      have xu : x ∈ U := ⟨xv,LinearMap.mem_ker.mpr hit⟩
      have s := split_spans sp f
      have allowed : ¬ excl.any (zeroOn (splitAtTie T f)) = true := by
        intro bad
        obtain ⟨g,gm,gz⟩ := List.any_eq_true.mp bad
        exact neg g gm (from_zero s xu (fun i => (xp i).le) g gz)
      obtain ⟨Q,mem,W,wu,sq,xw,rest⟩ := ih excl s xu neg
      refine ⟨Q,?_,W,wu.trans inf_le_left,sq,xw,?_⟩
      · simp only [walk,if_neg hz,if_pos yes,if_neg allowed]
        exact List.mem_append.mpr (.inl mem)
      intro g hg gx
      rcases List.mem_cons.mp hg with rfl|gm
      · exact (zero_iff ..).mpr fun y yr => LinearMap.mem_ker.mp (wu (sq.2 yr)).2
      exact rest _ gm gx
    have nonzero : ∀ g ∈ f::excl, line g x ≠ 0 := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl|gm
      · exact hit
      exact neg g gm
    obtain ⟨Q,mem,W,wv,sq,xw,rest⟩ := ih (f::excl) sp xv nonzero
    refine ⟨Q,?_,W,wv,sq,xw,?_⟩
    · by_cases h : both T f = true
      · by_cases bad : excl.any (zeroOn (splitAtTie T f)) = true
        · simpa only [walk,if_neg hz,if_pos h,if_pos bad] using mem
        simp only [walk,if_neg hz,if_pos h,if_neg bad]
        exact List.mem_append.mpr (.inr mem)
      simpa only [walk,if_neg hz,if_neg h] using mem
    intro g hg gx
    exact rest _ ((List.mem_cons.mp hg).resolve_left (fun eq => hit (eq ▸ gx))) gx

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
def axis (i : I) : Ray :=
  ⟨if i=0 then 1 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0,
    if i=3 then 1 else 0,if i=4 then 1 else 0⟩

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
def axes : Rays := (List.finRange 5).map axis

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
theorem axes_span : spans axes ⊤ := by
  refine ⟨prune orthant ?_,fun _ _ => by simp⟩
  intro y yr hy
  obtain ⟨i,hi⟩ := yr
  refine ⟨y,⟨axis i,List.mem_map.mpr ⟨i,by simp,rfl⟩,?_⟩,hy,Finset.Subset.refl _⟩
  funext j
  rw [hi]
  fin_cases j <;> simp [vec,axis]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
def tests : List Tie := [
  (0,1,1,2),
  (0,1,1,3),
  (0,1,1,4),
  (0,1,1,5),
  (0,1,2,3),
  (0,1,2,4),
  (0,1,2,5),
  (0,1,3,4),
  (0,1,3,5),
  (0,1,4,5),
  (0,2,2,3),
  (0,2,2,4),
  (0,2,2,5),
  (0,2,3,4),
  (0,2,3,5),
  (0,2,4,5),
  (0,3,3,4),
  (0,3,3,5),
  (0,3,4,5),
  (0,4,4,5),
  (1,2,2,3),
  (1,2,2,4),
  (1,2,2,5),
  (1,2,3,4),
  (1,2,3,5),
  (1,2,4,5),
  (1,3,3,4),
  (1,3,3,5),
  (1,3,4,5),
  (1,4,4,5),
  (2,3,3,4),
  (2,3,3,5),
  (2,3,4,5),
  (2,4,4,5),
  (3,4,4,5)]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
abbrev J := Fin 6

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
theorem complete_tests : ∀ i j k l : J, i<j → j≤k → k<l →
    (i.val,j.val,k.val,l.val) ∈ tests := by decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
def catalogue := walk tests [] axes

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
theorem complete (xp : ∀ i, 0 < x i) :
    ∃ Q ∈ catalogue, ∃ V : Space I, spans Q V ∧ x ∈ V ∧
      ∀ f ∈ tests, line f x = 0 ↔ zeroOn Q f = true := by
  obtain ⟨Q,mem,V,_,sq,xv,prop⟩ := walk_hit tests [] axes_span
    (x:=x) (by simp) xp (by simp)
  exact ⟨Q,mem,V,sq,xv,fun f hf => ⟨prop _ hf,from_zero sq xv (fun i => (xp i).le) f⟩⟩

end Second.Fan

namespace Second.Fan
open Second.Sections

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
noncomputable def gaps (s : J → ℝ) : X :=
  ![s 1 - s 0, s 2 - s 1, s 3 - s 2, s 4 - s 3, s 5 - s 4]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def code (a b c d : J) : Tie := (a.val,b.val,c.val,d.val)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
theorem gap_pos {s : J → ℝ} (inc : StrictMono s) (i : I) : 0 < gaps s i := by
  fin_cases i <;> simp [gaps] <;> exact inc (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
theorem at_gaps (s : J → ℝ) (i : J) : point i.val (gaps s) = s i - s 0 := by
  fin_cases i <;> simp [point,gaps]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
theorem tie_iff (a b c d : J) (x : X) :
    line (code a b c d) x = 0 ↔
    point b.val x - point a.val x = point d.val x - point c.val x := by
  simp only [line,code,LinearMap.sub_apply,LinearMap.add_apply]
  constructor <;> intro h <;> linarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
theorem at_code (s : J → ℝ) (a b c d : J) :
    line (code a b c d) (gaps s) = 0 ↔ s b-s a = s d-s c := by
  rw [tie_iff,at_gaps,at_gaps,at_gaps,at_gaps]
  constructor <;> intro h <;> linarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
/-- The ordered finite catalogue preserves and reflects all equalities of
positive differences, including equations involving overlapping intervals. -/
theorem chart (s : J → ℝ) (inc : StrictMono s) :
    ∃ Q ∈ catalogue, ∃ V : Space I, spans Q V ∧ gaps s ∈ V ∧
      ∀ a b c d : J, a < b → c < d →
        (s b-s a=s d-s c ↔ zeroOn Q (code a b c d) = true) := by
  obtain ⟨Q,mem,V,sq,xv,law⟩ := complete (gap_pos inc)
  have forward (a b c d : J) (ab : a < b) (cd : c < d) (ac : a ≤ c)
      (eq : s b-s a=s d-s c) (y : X) (yr : y ∈ points Q) :
      line (code a b c d) y = 0 := by
    rcases Second.Ordered.reduce_tie inc ab cd ac eq with
      ⟨rfl,rfl⟩|⟨i,j,k,l,ij,jk,kl,rule⟩
    · exact (tie_iff ..).mpr rfl
    have good := (law (code i j k l) (complete_tests i j k l ij jk kl)).mp
      ((at_code s ..).mpr ((rule s).mp eq))
    exact (tie_iff ..).mpr ((rule (fun u => point u.val y)).mpr
      ((tie_iff i j k l y).mp ((zero_iff ..).mp good y yr)))
  refine ⟨Q,mem,V,sq,xv,?_⟩
  intro a b c d ab cd
  constructor
  · intro eq
    apply (zero_iff ..).mpr
    intro y yr
    rcases le_total a c with ac|ca
    · exact forward a b c d ab cd ac eq y yr
    exact (tie_iff ..).mpr ((tie_iff ..).mp (forward c d a b cd ab ca eq.symm y yr)).symm
  intro all
  exact (at_code s ..).mp (from_zero sq xv (fun i => (gap_pos inc i).le) _ all)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
/-- A real six-point set has an entry in the executable catalogue. -/
theorem six (S : Finset ℝ) (ns : S.card = 6) :
    ∃ s : J → ℝ, StrictMono s ∧ Finset.univ.image s = S ∧
      ∃ Q ∈ catalogue, ∃ V : Space I, spans Q V ∧ gaps s ∈ V ∧
        ∀ a b c d : J, a < b → c < d →
          (s b-s a=s d-s c ↔ zeroOn Q (code a b c d) = true) := by
  let s : J → ℝ := S.orderEmbOfFin ns
  have inc : StrictMono s := (S.orderEmbOfFin ns).strictMono
  refine ⟨s,inc,?_,chart s inc⟩
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.image_subset_iff.mpr fun i _ => S.orderEmbOfFin_mem ns i
  rw [Finset.card_image_of_injective _ inc.injective,ns]
  decide

end Second.Fan

namespace Second.Fixed

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def shapes : ℕ → List (List ℤ)
  | 9 => [
    [0,1,2,3,5,9],
    [0,1,2,3,6,9],
    [0,1,2,4,5,9],
    [0,1,2,4,6,9],
    [0,1,2,4,7,9],
    [0,1,2,4,8,9],
    [0,1,2,5,7,9],
    [0,1,3,4,5,9],
    [0,1,3,5,6,9],
    [0,1,3,5,8,9],
    [0,1,4,5,7,9],
    [0,1,4,6,8,9],
    [0,1,5,6,7,9],
    [0,1,5,7,8,9],
    [0,2,3,4,5,9],
    [0,2,3,4,6,9],
    [0,2,3,4,7,9],
    [0,2,3,4,8,9],
    [0,2,4,5,6,9],
    [0,2,4,5,8,9],
    [0,2,4,7,8,9],
    [0,2,5,6,7,9],
    [0,2,5,7,8,9],
    [0,3,4,5,6,9],
    [0,3,4,5,7,9],
    [0,3,4,6,8,9],
    [0,3,5,6,7,9],
    [0,3,5,7,8,9],
    [0,3,6,7,8,9],
    [0,4,5,6,7,9],
    [0,4,5,6,8,9],
    [0,4,5,7,8,9],
    [0,4,6,7,8,9]]
  | 10 => [
    [0,1,2,3,5,10],
    [0,1,2,3,6,10],
    [0,1,2,4,5,10],
    [0,1,2,4,6,10],
    [0,1,2,4,7,10],
    [0,1,2,4,8,10],
    [0,1,2,6,8,10],
    [0,1,3,4,5,10],
    [0,1,4,5,7,10],
    [0,2,3,4,5,10],
    [0,2,3,4,6,10],
    [0,2,3,4,7,10],
    [0,2,3,4,8,10],
    [0,2,3,5,6,10],
    [0,2,3,6,8,10],
    [0,2,4,5,6,10],
    [0,2,4,5,8,10],
    [0,2,4,6,7,10],
    [0,2,4,7,8,10],
    [0,2,4,8,9,10],
    [0,2,5,6,8,10],
    [0,2,6,7,8,10],
    [0,2,6,8,9,10],
    [0,3,4,5,6,10],
    [0,3,4,5,7,10],
    [0,3,4,6,8,10],
    [0,3,5,6,7,10],
    [0,3,5,6,9,10],
    [0,3,6,7,8,10],
    [0,3,6,8,9,10],
    [0,4,5,6,7,10],
    [0,4,5,6,8,10],
    [0,4,5,7,8,10],
    [0,4,6,7,8,10],
    [0,4,6,8,9,10],
    [0,4,7,8,9,10],
    [0,5,6,7,8,10],
    [0,5,6,7,9,10],
    [0,5,6,8,9,10],
    [0,5,7,8,9,10]]
  | 11 => [
    [0,1,2,3,6,11],
    [0,1,2,4,6,11],
    [0,1,2,4,7,11],
    [0,1,2,4,8,11],
    [0,1,3,6,7,11],
    [0,1,4,6,7,11],
    [0,2,3,4,7,11],
    [0,2,3,4,8,11],
    [0,2,4,5,6,11],
    [0,2,4,5,8,11],
    [0,3,4,5,6,11],
    [0,3,4,5,7,11],
    [0,3,4,6,8,11],
    [0,3,5,6,7,11],
    [0,3,5,7,8,11],
    [0,3,6,7,9,11],
    [0,3,7,8,9,11],
    [0,3,7,9,10,11],
    [0,4,5,6,8,11],
    [0,4,5,7,10,11],
    [0,4,5,8,10,11],
    [0,4,6,7,8,11],
    [0,4,7,8,9,11],
    [0,4,7,9,10,11],
    [0,5,6,7,8,11],
    [0,5,6,7,9,11],
    [0,5,7,9,10,11],
    [0,5,8,9,10,11]]
  | 12 => [
    [0,1,2,3,6,12],
    [0,1,2,4,6,12],
    [0,1,2,4,7,12],
    [0,1,2,4,8,12],
    [0,1,5,6,9,12],
    [0,2,3,4,6,12],
    [0,2,3,4,7,12],
    [0,2,3,4,8,12],
    [0,2,3,6,7,12],
    [0,2,4,5,6,12],
    [0,2,4,5,8,12],
    [0,2,4,6,7,12],
    [0,2,4,6,9,12],
    [0,2,4,7,8,12],
    [0,2,6,7,9,12],
    [0,3,4,5,6,12],
    [0,3,4,5,7,12],
    [0,3,4,6,8,12],
    [0,3,5,6,7,12],
    [0,3,5,6,10,12],
    [0,3,6,7,8,12],
    [0,3,6,7,11,12],
    [0,3,6,8,10,12],
    [0,4,5,6,8,12],
    [0,4,5,6,9,12],
    [0,4,5,8,10,12],
    [0,4,6,7,8,12],
    [0,4,6,8,9,12],
    [0,4,7,8,10,12],
    [0,4,8,9,10,12],
    [0,4,8,10,11,12],
    [0,5,6,7,9,12],
    [0,5,6,8,10,12],
    [0,5,6,9,10,12],
    [0,5,7,8,9,12],
    [0,5,8,9,10,12],
    [0,5,8,10,11,12],
    [0,6,7,8,9,12],
    [0,6,7,8,10,12],
    [0,6,8,9,10,12],
    [0,6,8,10,11,12],
    [0,6,9,10,11,12]]
  | 13 => [
    [0,1,2,4,7,13],
    [0,2,3,4,8,13],
    [0,2,4,5,8,13],
    [0,3,4,6,8,13],
    [0,3,5,6,7,13],
    [0,3,6,7,8,13],
    [0,4,5,6,8,13],
    [0,4,6,7,8,13],
    [0,5,6,7,9,13],
    [0,5,6,7,10,13],
    [0,5,7,8,9,13],
    [0,5,7,9,10,13],
    [0,5,8,9,11,13],
    [0,5,9,10,11,13],
    [0,6,7,8,10,13],
    [0,6,9,11,12,13]]
  | 14 => [
    [0,1,2,4,7,14],
    [0,1,2,4,8,14],
    [0,2,3,4,7,14],
    [0,2,3,4,8,14],
    [0,2,4,5,8,14],
    [0,2,4,7,8,14],
    [0,2,4,8,9,14],
    [0,2,4,8,11,14],
    [0,2,5,7,8,14],
    [0,3,4,5,7,14],
    [0,3,4,6,8,14],
    [0,3,5,6,7,14],
    [0,3,6,8,10,14],
    [0,3,6,10,12,14],
    [0,4,5,6,8,14],
    [0,4,6,7,8,14],
    [0,4,6,8,9,14],
    [0,4,6,8,11,14],
    [0,4,7,8,9,14],
    [0,5,6,7,10,14],
    [0,5,6,8,10,14],
    [0,5,6,10,12,14],
    [0,6,7,8,10,14],
    [0,6,7,9,12,14],
    [0,6,7,10,12,14],
    [0,6,8,9,10,14],
    [0,6,8,10,11,14],
    [0,6,9,10,12,14],
    [0,6,10,11,12,14],
    [0,6,10,12,13,14],
    [0,7,8,9,11,14],
    [0,7,9,10,11,14],
    [0,7,10,11,12,14],
    [0,7,10,12,13,14]]
  | 15 => [
    [0,1,2,4,8,15],
    [0,4,6,7,8,15],
    [0,7,8,9,11,15],
    [0,7,11,13,14,15]]
  | 16 => [
    [0,1,2,4,8,16],
    [0,2,3,4,8,16],
    [0,2,4,5,8,16],
    [0,2,4,8,9,16],
    [0,3,4,6,8,16],
    [0,3,6,8,12,16],
    [0,4,5,6,8,16],
    [0,4,5,8,10,16],
    [0,4,6,7,8,16],
    [0,4,6,8,11,16],
    [0,4,7,8,10,16],
    [0,4,8,9,10,16],
    [0,4,8,10,13,16],
    [0,5,8,10,12,16],
    [0,6,7,8,12,16],
    [0,6,8,9,12,16],
    [0,6,8,11,12,16],
    [0,7,8,12,14,16],
    [0,8,9,10,12,16],
    [0,8,10,11,12,16],
    [0,8,10,12,13,16],
    [0,8,11,12,14,16],
    [0,8,12,13,14,16],
    [0,8,12,14,15,16]]
  | _ => []

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def coeff (d : ℕ) (u v i : ℤ) := (d:ℤ)*v + i*(u-v)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def denom (d : ℕ) (u v i : ℤ) := (d:ℤ)*u*v / coeff d u v i
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def exactAt (d : ℕ) (u v i : ℤ) : Bool := ((d:ℤ)*u*v) % coeff d u v i == 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def offsets (d : ℕ) : List ℤ := (List.range (d+1)).map fun (j : ℕ) => (j:ℤ)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def choices (d : ℕ) : List ℤ := (List.range (4*d)).map fun (j : ℕ) => (j:ℤ)+1-d
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def shifts (d : ℕ) : List ℤ := (List.range (2*d)).map fun (j : ℕ) => (j:ℤ)+1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def internal (Z : List ℤ) (x : ℤ) : Bool :=
  x != 0 && Z.any fun s => Z.contains (s+x)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def pairOK (Z C : List ℤ) (l : ℤ) : Bool :=
  let delta := l+C.toFinset.sum id
  C.all fun x => C.all fun y => Pairs.passes ⟨Z.toFinset,x,y,delta,l⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def shapeOK (d : ℕ) (u v : ℤ) (Z : List ℤ) : Bool :=
  Z.all (exactAt d u v) &&
    (shifts d).any fun l =>
      let C := Z.map fun i => denom d u v i - l
      C.all (internal Z) && pairOK Z C l

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def frame (d : ℕ) (u v : ℤ) : Bool :=
  v != 0 && u != v && decide (u-v ≤ 2*(d:ℤ)) && decide (v-u ≤ 2*(d:ℤ)) &&
  decide (6 ≤ ((offsets d).filter (exactAt d u v)).length) &&
  (shapes d).any (shapeOK d u v)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def test (d : ℕ) (u : ℤ) : Bool := u != 0 && (choices d).any (frame d u)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def probe (d : ℕ) : Bool := (choices d).any (test d)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
def NoneFit : Prop := ∀ d, 9 ≤ d → d ≤ 16 → probe d = false

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
theorem param {d : ℕ} {i u v w : ℤ}
    (nz : (d:ℤ)*u*v ≠ 0)
    (eq : (d:ℤ)*u*v=w*coeff d u v i) :
    exactAt d u v i = true ∧ denom d u v i = w := by
  have nonzero : coeff d u v i ≠ 0 := fun h => nz (by rw [eq,h,mul_zero])
  simp [exactAt,denom,eq,Int.mul_ediv_cancel _ nonzero]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
theorem choices_mem {d : ℕ} {u : ℤ} (lo : 1-(d:ℤ) ≤ u) (hi : u ≤ 3*(d:ℤ)) :
    u ∈ choices d := by
  unfold choices
  refine List.mem_map.mpr ⟨(u-1+d).toNat,?_,?_⟩
  · apply List.mem_range.mpr
    omega
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
theorem shift_mem {d : ℕ} {l : ℤ} (lo : 0 < l) (hi : l ≤ 2*(d:ℤ)) :
    l ∈ shifts d := by
  unfold shifts
  refine List.mem_map.mpr ⟨(l-1).toNat,?_,?_⟩
  · apply List.mem_range.mpr
    omega
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
theorem offset_mem {d : ℕ} {i : ℤ} (lo : 0 ≤ i) (hi : i ≤ d) :
    i ∈ offsets d := by
  unfold offsets
  refine List.mem_map.mpr ⟨i.toNat,?_,?_⟩
  · apply List.mem_range.mpr
    omega
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
theorem accept {d : ℕ} {u v l : ℤ} {Z : List ℤ}
    (set : Z ∈ shapes d) (sz : Z.toFinset.card=6)
    (sub : ∀ i ∈ Z, 0 ≤ i ∧ i ≤ d ∧ exactAt d u v i = true)
    (lp : 0 < l) (lh : l ≤ 2*(d:ℤ))
    (ub : -(d:ℤ) ≤ u-l ∧ u-l ≤ d) (vb : -(d:ℤ) ≤ v-l ∧ v-l ≤ d)
    (nu : u ≠ 0) (nv : v ≠ 0) (dist : u ≠ v)
    (ok : let C := Z.map fun i => denom d u v i - l
          C.all (internal Z) = true ∧ pairOK Z C l = true) :
    probe d = true := by
  have fit : Z.toFinset ⊆ ((offsets d).filter (exactAt d u v)).toFinset := by
    intro i hi
    obtain ⟨a,b,c⟩ := sub _ (List.mem_toFinset.mp hi)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨offset_mem a b,c⟩)
  have len := (Finset.card_le_card fit).trans (List.toFinset_card_le ..)
  rw [sz] at len
  apply List.any_eq_true.mpr
  refine ⟨u,choices_mem (by omega) (by omega),?_⟩
  rw [test,Bool.and_eq_true]
  refine ⟨by simp [nu],List.any_eq_true.mpr ⟨v,choices_mem (by omega) (by omega),?_⟩⟩
  have hit : (shapes d).any (shapeOK d u v) = true := by
    refine List.any_eq_true.mpr ⟨Z,set,?_⟩
    rw [shapeOK,Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr (fun i hi => (sub i hi).2.2),?_⟩
    refine List.any_eq_true.mpr ⟨l,shift_mem lp lh,?_⟩
    exact Bool.and_eq_true_iff.mpr ok
  have a : u-v ≤ 2*(d:ℤ) := by omega
  have b : v-u ≤ 2*(d:ℤ) := by omega
  simp [frame,nv,dist,a,b,len,hit]

end Second.Fixed

namespace Second.Fixed
open Finset
open scoped Classical
noncomputable section

variable {S C : Finset ℝ} {L K a b h o : ℝ} {l : ℤ} {d : ℕ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2000 in
/-- The shifted end labels determine all other shifted labels, even if
the pole lies between two consecutive common coordinates. -/
theorem interpolation {u v w i : ℤ} (dp : 0 < d) (un : u ≠ 0) (vn : v ≠ 0)
    (nz : h ≠ 0)
    (A : o*u = K*((u:ℝ)-l)) (B : (o+h*d)*v = K*((v:ℝ)-l))
    (C0 : (o+h*i)*w = K*((w:ℝ)-l)) :
    exactAt d u v i = true ∧ denom d u v i = w := by
  have eq : (d:ℝ)*u*v = (w:ℝ)*((d:ℝ)*v + (i:ℝ)*((u:ℝ)-v)) := by
    apply mul_left_cancel₀ nz
    linear_combination ((u:ℝ)-w)*(B-A) - ((u:ℝ)-v)*(C0-A)
  apply param (mul_ne_zero (mul_ne_zero (by exact_mod_cast dp.ne') un) vn)
  unfold coeff
  exact_mod_cast eq

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2000 in
theorem integer_data (p : ℝ → ℤ)
    (pos : ∀ s ∈ S, 0 ≤ p s ∧ p s ≤ d ∧ s=o+h*p s)
    (inside : ∀ x ∈ C, ∃ s ∈ S, s+x ∈ S)
    (il : (∃ s ∈ S, s+L ∈ S) ∨ (∃ s ∈ S, s+(L-C.sum id) ∈ S))
    (short : (∃ s ∈ S, s+L ∈ S) ∨ (∃ t ∈ C, ∃ s ∈ S,
      s+(L-t) ∈ S ∨ s+(2*L-t) ∈ S))
    (nz : h ≠ 0) (lp : 0 < L/h) :
    ∃ (m : ℝ → ℤ) (l : ℤ), 0 < l ∧ l ≤ 2*(d:ℤ) ∧ L=h*l ∧
      ∀ x ∈ C, -(d:ℤ) ≤ m x ∧ m x ≤ d ∧ x=h*m x := by
  have step (x : ℝ) (hx : ∃ s ∈ S, s+x ∈ S) :
      ∃ t : ℤ, -(d:ℤ) ≤ t ∧ t ≤ d ∧ x=h*t := by
    obtain ⟨s,hs,ht⟩ := hx
    obtain ⟨_,_,e⟩ := pos s hs
    obtain ⟨_,_,f⟩ := pos _ ht
    have p1 := pos s hs
    have p2 := pos _ ht
    refine ⟨p (s+x)-p s,by omega,by omega,?_⟩
    push_cast
    linear_combination f-e
  choose! m hm using fun x hx => step x (inside x hx)
  have value : ∃ l : ℤ, L=h*l := by
    rcases il with k|k
    · obtain ⟨l,_,_,eq⟩ := step L k
      exact ⟨l,eq⟩
    obtain ⟨l,_,_,eq⟩ := step _ k
    have total : C.sum id = h*(C.sum m:ℤ) := by
      push_cast
      rw [mul_sum]
      exact sum_congr rfl fun x hx => (hm x hx).2.2
    refine ⟨l+C.sum m,?_⟩
    rw [Int.cast_add,mul_add,← total]
    linarith
  obtain ⟨l,el⟩ := value
  have lo : 0 < (l:ℝ) := by simpa [el,mul_div_cancel_left₀ _ nz] using lp
  refine ⟨m,l,by exact_mod_cast lo,?_,el,hm⟩
  rcases short with hL|⟨t,ht,s,hs,r|r⟩
  · obtain ⟨i,_,hi,e⟩ := step L hL
    have z : l=i := Int.cast_inj.mp (mul_left_cancel₀ nz (el.symm.trans e))
    omega
  · obtain ⟨i,_,hi,e⟩ := step (L-t) ⟨s,hs,r⟩
    have upper := (hm _ ht).2.1
    have eq : (l:ℝ)=i+(m t:ℝ) := by
      apply mul_left_cancel₀ nz
      linear_combination e + (hm t ht).2.2 - el
    have z : l=i+m t := by exact_mod_cast eq
    omega
  obtain ⟨i,_,hi,e⟩ := step (2*L-t) ⟨s,hs,r⟩
  have upper := (hm _ ht).2.1
  have eq : 2*(l:ℝ)=i+(m t:ℝ) := by
    apply mul_left_cancel₀ nz
    linear_combination e + (hm t ht).2.2 - 2*el
  have z : 2*l=i+m t := by exact_mod_cast eq
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2000 in
theorem pair_data (p m : ℝ → ℤ) (Z T : List ℤ)
    (pos : ∀ s ∈ S, s=o+h*p s) (mm : ∀ x ∈ C, x=h*m x)
    (zp : Z.toFinset = S.image p) (tm : T.toFinset = C.image m)
    (nz : h ≠ 0) (el : L=h*l)
    (no : 0 ∉ C) (inside : ∀ x ∈ C, ∃ s ∈ S, s+x ∈ S)
    (balance : b-a=L+C.sum id)
    (target : ∀ x ∈ C, x ≠ -L ∧ 3 ≤ ((insert a S).filter fun t => t+x ∈ insert b S).card ∧
      ∃ t ∈ insert a S, t+(x+L) ∈ insert b S) :
    T.all (internal Z) = true ∧ pairOK Z T l = true := by
  have lift (x) (hx : x ∈ T) : h*x ∈ C := by
    have t := List.mem_toFinset.mpr hx
    rw [tm] at t
    obtain ⟨y,hy,rfl⟩ := mem_image.mp t
    rwa [← mm y hy]
  have here (s) (hs : s ∈ S) : p s ∈ Z :=
    List.mem_toFinset.mp (by rw [zp];exact mem_image_of_mem p hs)
  constructor
  · apply List.all_eq_true.mpr
    intro x hx
    have xc := lift x hx
    have xn : x ≠ 0 := fun e => no (by simpa [e] using xc)
    obtain ⟨s,hs,ht⟩ := inside _ xc
    have k : (p (s+h*x):ℝ) = p s+(x:ℝ) := by
      apply mul_left_cancel₀ nz
      linear_combination pos s hs - pos _ ht
    have k' : p (s+h*x) = p s+x := by exact_mod_cast k
    rw [internal,Bool.and_eq_true]
    exact ⟨by simp [xn],List.any_eq_true.mpr ⟨p s,here s hs,
      List.contains_iff_mem.mpr (k' ▸ here _ ht)⟩⟩
  have mi : Set.InjOn m ↑C := by
    intro t ht r hr eq
    rw [mm t ht,eq,← mm r hr]
  have total : C.sum id = h*(T.toFinset.sum id:ℤ) := by
    rw [tm,sum_image mi]
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun x hx => mm x hx
  have delta : b-a=h*((l+T.toFinset.sum id:ℤ):ℝ) := by
    rw [balance,el,total,Int.cast_add,mul_add]
  unfold pairOK
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  exact Pairs.necessary ⟨Z.toFinset,x,y,l+T.toFinset.sum id,l⟩ (p:=o) nz p
    (fun s hs => ⟨List.mem_toFinset.mpr (here s hs),pos s hs⟩) delta
    (target _ (lift x hx)).2.1 (target _ (lift y hy)).2.1
    (by simpa only [el] using (target _ (lift y hy)).2.2)

end
end Second.Fixed

namespace Second.Fixed
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 2000 in
def Place (S : Finset ℝ) (L : ℝ) : Prop :=
  ∃ (d : ℕ) (Z : List ℤ) (o h : ℝ) (p : ℝ → ℤ),
    9 ≤ d ∧ d ≤ 16 ∧ Z ∈ shapes d ∧ Z.toFinset = S.image p ∧
    h ≠ 0 ∧ 0 < L/h ∧ o ∈ S ∧ o+h*d ∈ S ∧
    ∀ s ∈ S, 0 ≤ p s ∧ p s ≤ d ∧ s=o+h*p s

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 2000 in
theorem no_place (check : NoneFit) {S C : Finset ℝ} {L K a b : ℝ}
    (ns : S.card = 6) (no : 0 ∉ C)
    (inside : ∀ x ∈ C, ∃ s ∈ S, s+x ∈ S)
    (il : (∃ s ∈ S, s+L ∈ S) ∨ (∃ s ∈ S, s+(L-C.sum id) ∈ S))
    (short : (∃ s ∈ S, s+L ∈ S) ∨ (∃ t ∈ C, ∃ s ∈ S,
      s+(L-t) ∈ S ∨ s+(2*L-t) ∈ S))
    (f : ℝ → ℝ) (im : S.image f = C) (coh : ∀ s ∈ S, s*(f s+L)=K*f s)
    (balance : b-a=L+C.sum id)
    (target : ∀ x ∈ C, x ≠ -L ∧ 3 ≤ ((insert a S).filter fun t => t+x ∈ insert b S).card ∧
      ∃ t ∈ insert a S, t+(x+L) ∈ insert b S) :
    ¬ Place S L := by
  rintro ⟨d,Z,o,h,p,lo,hi,set,zp,nz,lp,min,max,pos⟩
  obtain ⟨m,l,low,high,el,hm⟩ := integer_data p pos inside il short nz lp
  have mm := fun x hx => (hm x hx).2.2
  have lab (s) (hs : s ∈ S) : f s ∈ C := by rw [← im];exact mem_image_of_mem f hs
  let w := fun s => m (f s)+l
  have law (s) (hs : s ∈ S) : s*(w s:ℝ) = K*((w s:ℝ)-l) := by
    unfold w
    push_cast
    apply mul_left_cancel₀ nz
    have e := coh s hs
    rw [mm (f s) (lab s hs),el] at e
    linear_combination e
  have good (s) (hs : s ∈ S) : w s ≠ 0 := by
    intro e
    have eq : m (f s) = -l := by unfold w at e; omega
    exact (target _ (lab s hs)).1 (by rw [mm _ (lab s hs),eq,el,Int.cast_neg,mul_neg])
  have bounds (s) (hs : s ∈ S) : -(d:ℤ) ≤ w s-l ∧ w s-l ≤ d := by
    simp only [w,add_sub_cancel_right]
    exact ⟨(hm _ (lab _ hs)).1,(hm _ (lab _ hs)).2.1⟩
  have diff : w o ≠ w (o+h*d) := by
    intro eq
    have e : o=o+h*d := by
      apply mul_right_cancel₀ (show (w o:ℝ) ≠ 0 by exact_mod_cast good o min)
      rw [law _ min,eq,law _ max]
    have dd : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    exact mul_ne_zero nz dd (by linarith)
  let u := w o
  let v := w (o+h*d)
  have hit (s) (hs : s ∈ S) :
      exactAt d u v (p s) = true ∧ denom d u v (p s) = w s :=
    interpolation (by omega) (good _ min) (good _ max) nz (law _ min) (law _ max)
      (by rw [← (pos _ hs).2.2]; exact law _ hs)
  have pi : Set.InjOn p ↑S := by
    intro s hs t ht eq
    rw [(pos s hs).2.2,eq,← (pos t ht).2.2]
  have sz : Z.toFinset.card = 6 := by rw [zp,card_image_iff.mpr pi,ns]
  let T := Z.map fun i => denom d u v i - l
  have tm : T.toFinset = C.image m := by
    ext x
    unfold T
    rw [List.mem_toFinset,List.mem_map,← im,image_image,mem_image]
    constructor
    · rintro ⟨i,hi',rfl⟩
      have hz := List.mem_toFinset.mpr hi'
      rw [zp] at hz
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
      refine ⟨s,hs,?_⟩
      rw [(hit s hs).2]
      exact (add_sub_cancel_right ..).symm
    rintro ⟨s,hs,rfl⟩
    refine ⟨p s,List.mem_toFinset.mp (by rw [zp];exact mem_image_of_mem p hs),?_⟩
    rw [(hit s hs).2]
    exact add_sub_cancel_right ..
  apply Bool.false_ne_true
  rw [← check d lo hi]
  refine accept (u:=u) (v:=v) set sz ?_ low high (bounds _ min) (bounds _ max)
    (good _ min) (good _ max) diff ?_
  · intro i hi'
    have hzi := List.mem_toFinset.mpr hi'
    rw [zp] at hzi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hzi
    exact ⟨(pos _ hs).1,(pos _ hs).2.1,(hit s hs).1⟩
  exact pair_data p m Z T (fun s hs => (pos s hs).2.2) mm zp tm nz el no inside balance target

end
end Second.Fixed

namespace Second.Fan
open Second.Sections Second.Fixed Finset

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
def factor (r : Ray) := Nat.gcd r.a (Nat.gcd r.b (Nat.gcd r.c (Nat.gcd r.d r.e)))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
def width (r : Ray) := atRay r 5 / factor r
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
def slot (r : Ray) (i : J) : ℤ := (atRay r i.val / factor r : ℕ)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
def positive (r : Ray) : Bool := decide (0 < r.a ∧ 0 < r.b ∧ 0 < r.c ∧ 0 < r.d ∧ 0 < r.e)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
def dense (Q : Rays) : Bool := Q.all positive
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
def order (r : Ray) : List ℤ := (List.finRange 6).map (slot r)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
def reverseOrder (r : Ray) := (order r).reverse.map fun i => (width r:ℤ)-i

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
def usable (r : Ray) : Bool := decide (
  0 < factor r ∧ slot r 0=0 ∧ slot r 5=width r ∧ width r ≤ 16 ∧
  (∀ i : J, 0 ≤ slot r i ∧ slot r i ≤ width r ∧
    (atRay r i.val:ℤ)=(factor r:ℤ)*slot r i) ∧
  (9 ≤ width r → order r ∈ shapes (width r) ∧ reverseOrder r ∈ shapes (width r)))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
def cell (Q : Rays) : Bool := !(dense Q) || Q.any usable
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
def Tested : Prop := catalogue.all cell = true

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem dense_pos {Q : Rays} (h : dense Q = true) {y : X} (hy : y ∈ points Q) :
    ∀ i, 0 < y i := by
  obtain ⟨r,hr,rfl⟩ := hy
  have pos : positive r = true := List.all_eq_true.mp h r hr
  unfold positive at pos
  obtain ⟨a,b,c,d,e⟩ := of_decide_eq_true pos
  intro i
  fin_cases i <;> simp [vec,a,b,c,d,e]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem dense_scale {Q : Rays} {V : Space I} {x : X}
    (sp : spans Q V) (xv : x ∈ V) (xp : ∀ i, 0 < x i)
    (h : dense Q = true) (r : Ray) (hr : r ∈ Q) :
    ∃ t : ℝ, 0 < t ∧ x=t • vec r := by
  have good (u : X) (p : ∀ i, 0 < u i) (uv : u ∈ V) : Good V u :=
    ⟨uv,fun i => (p i).le,fun eq => (p 0).ne' (by rw [eq,Pi.zero_apply])⟩
  have vr : vec r ∈ points Q := ⟨r,hr,rfl⟩
  apply same_support sp.1 (good x xp xv)
    (good _ (dense_pos h vr) (sp.2 vr)) (fun i _ => support.mpr (xp i).ne')
  intro z zr _ sm
  exact sm.2 (fun i _ => support.mpr (dense_pos h zr i).ne')

noncomputable section
open scoped Classical
variable {S : Finset ℝ} {s : J → ℝ} {L h o : ℝ} {d : ℕ}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem place_order (inc : StrictMono s) (im : univ.image s=S)
    (lo : 9 ≤ d) (hi : d ≤ 16) (Z : List ℤ) (good : Z ∈ shapes d)
    (nz : h ≠ 0) (lp : 0 < L/h) (oa : o ∈ S) (ob : o+h*d ∈ S)
    (p : J → ℤ) (equiv : ∀ x, x ∈ Z ↔ ∃ i, p i=x)
    (rep : ∀ i, 0 ≤ p i ∧ p i ≤ d ∧ s i=o+h*p i) : Place S L := by
  let q := fun x => p (Function.invFun s x)
  have recover (i : J) : q (s i)=p i := by
    unfold q
    rw [Function.leftInverse_invFun inc.injective i]
  refine ⟨d,Z,o,h,q,lo,hi,good,?_,nz,lp,oa,ob,?_⟩
  · rw [← im,image_image]
    ext x
    rw [List.mem_toFinset,equiv,mem_image]
    simp only [mem_univ,true_and,Function.comp_apply,recover]
  intro t ht
  rw [← im] at ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  rw [recover]
  exact rep i

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem place_dense (inc : StrictMono s) (im : univ.image s=S)
    (ln : L ≠ 0) (long : ¬ Eight.Short8 S)
    {Q : Rays} {V : Space I} (spanQ : spans Q V) (xv : gaps s ∈ V)
    (dens : dense Q = true) (ok : cell Q = true) :
    Place S L := by
  rw [cell,dens,Bool.not_true,Bool.false_or] at ok
  obtain ⟨r,hr,valid⟩ := List.any_eq_true.mp ok
  obtain ⟨t,tp,scale⟩ := dense_scale spanQ xv (gap_pos inc) dens r hr
  unfold usable at valid
  obtain ⟨gp,_,last,hi,fit,which⟩ := of_decide_eq_true valid
  let u := t*factor r
  have up : 0 < u := mul_pos tp (by exact_mod_cast gp)
  have rep (i : J) : s i=s 0+u*slot r i := by
    have e : (atRay r i.val:ℝ)=(factor r:ℝ)*slot r i := by exact_mod_cast (fit i).2.2
    have iden := at_gaps s i
    rw [scale,map_smul,smul_eq_mul,point_vec,e] at iden
    unfold u
    linear_combination -iden
  have lo : 9 ≤ width r := by
    by_contra! small
    apply long
    refine ⟨s 0,u,up.ne',?_⟩
    intro x hx
    rw [← im] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have bounds := fit i
    exact ⟨slot r i,bounds.1,by omega,rep i⟩
  have mem (i : J) : s i ∈ S := by rw [← im];exact mem_image_of_mem s (mem_univ i)
  have top : s 5 = s 0 + u*width r := by
    have h5 := rep 5
    rw [last,Int.cast_natCast] at h5
    exact h5
  have ids (x : ℤ) : x ∈ order r ↔ ∃ i, slot r i=x := by
    simp [order]
  rcases lt_or_gt_of_ne (div_ne_zero ln up.ne') with neg|pos
  · have rev : ∀ x : ℤ, x ∈ reverseOrder r ↔ ∃ i, (width r:ℤ)-slot r i=x := by
      intro x
      rw [reverseOrder,List.mem_map]
      constructor
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨i,rfl⟩ := (ids y).mp (List.mem_reverse.mp hy)
        exact ⟨i,rfl⟩
      rintro ⟨i,rfl⟩
      exact ⟨slot r i,List.mem_reverse.mpr ((ids _).mpr ⟨i,rfl⟩),rfl⟩
    refine place_order inc im lo hi _ (which lo).2 (neg_ne_zero.mpr up.ne')
      (by rw [div_neg];exact neg_pos.mpr neg) (mem 5) ?_ (fun i => (width r:ℤ)-slot r i)
      rev ?_
    · rw [top,neg_mul,add_neg_cancel_right]
      exact mem 0
    intro i
    have bounds := fit i
    refine ⟨by omega,by omega,?_⟩
    rw [top,Int.cast_sub,Int.cast_natCast]
    linear_combination rep i
  exact place_order inc im lo hi _ (which lo).1 up.ne' pos (mem 0) (top ▸ mem 5)
    (slot r) ids (fun i => ⟨(fit i).1,(fit i).2.1,rep i⟩)

end
end Second.Fan

namespace Second.Fan

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem advance {f : Tie} {fs neg : List Tie}
    (nz : zeroOn axes f = false)
    (hit : (walk fs neg (splitAtTie axes f)).all cell = true)
    (skip : (walk fs (f::neg) axes).all cell = true) :
    (walk (f::fs) neg axes).all cell = true := by
  have h : ¬ zeroOn axes f = true := by simp [nz]
  rw [walk,if_neg h]
  by_cases yes : both axes f = true
  · by_cases bad : neg.any (zeroOn (splitAtTie axes f)) = true
    · simpa only [if_pos yes,if_pos bad] using skip
    simp only [if_pos yes,if_neg bad,List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨hit,skip⟩
  simpa only [if_neg yes] using skip

end Second.Fan

namespace Second.Fixed

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
def panel (d k : ℕ) : Bool :=
  (List.range d).any fun (j : ℕ) => test d ((j:ℤ)+(k:ℤ)*d+1-d)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem four {d : ℕ}
    (a : panel d 0 = false) (b : panel d 1 = false)
    (c : panel d 2 = false) (e : panel d 3 = false) : probe d = false := by
  cases eq : probe d with
  | false => rfl
  | true =>
    obtain ⟨u,hu,yes⟩ := List.any_eq_true.mp (show (choices d).any (test d) = true from eq)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    have bound := List.mem_range.mp hi
    have contradiction (k : ℕ) (check : panel d k = false)
        (lo : k*d ≤ i) (up : i < k*d+d) : False := by
      have good : panel d k = true := by
        apply List.any_eq_true.mpr
        refine ⟨i-k*d,?_,?_⟩
        · apply List.mem_range.mpr
          omega
        rw [Nat.cast_sub lo,Nat.cast_mul,sub_add_cancel]
        exact yes
      exact Bool.false_ne_true (check.symm.trans good)
    by_cases p : i < d
    · exact (contradiction 0 a (by omega) (by omega)).elim
    by_cases q : i < 2*d
    · exact (contradiction 1 b (by omega) (by omega)).elim
    by_cases r : i < 3*d
    · exact (contradiction 2 c (by omega) (by omega)).elim
    exact (contradiction 3 e (by omega) (by omega)).elim

end Second.Fixed

namespace Second.Fan
open Second.Sections Second.Fixed Finset

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
abbrev Edge := J × J

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
def pairs : List Edge :=
  ((List.finRange 6).product (List.finRange 6)).filter fun e => decide (e.1 < e.2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
def same (Q : Rays) (e f : Edge) := zeroOn Q (code e.1 e.2 f.1 f.2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
def twice (Q : Rays) (e : Edge) : Bool := pairs.any fun f => e != f && same Q e f

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
def active (Q : Rays) : Bool :=
  let P := pairs.filter (twice Q)
  P.any fun e => P.any fun f => !(same Q e f)

noncomputable section
open scoped Classical

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
def TraceOf (s : J → ℝ) (Q : Rays) : Prop :=
  ∀ a b c d : J, a < b → c < d → (s b-s a=s d-s c ↔ zeroOn Q (code a b c d) = true)

variable {S : Finset ℝ} {s : J → ℝ} {Q : Rays}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
theorem pair_iff (e : Edge) : e ∈ pairs ↔ e.1 < e.2 := by
  have valid : ∀ v : Edge, v ∈ pairs ↔ v.1 < v.2 := by decide +kernel
  exact valid e

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
theorem occurrence (inc : StrictMono s) (im : univ.image s=S) (tr : TraceOf s Q)
    {t : ℝ} (nz : t ≠ 0) (rep : Twice S t) :
    ∃ e ∈ pairs, twice Q e = true ∧ (s e.2 - s e.1 = t ∨ s e.2 - s e.1 = -t) := by
  have idx (x : ℝ) (hx : x ∈ S) : ∃ i, s i=x := by
    rw [← im] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,rfl⟩
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp rep
  obtain ⟨xs,xt⟩ := mem_filter.mp hx
  obtain ⟨ys,yt⟩ := mem_filter.mp hy
  obtain ⟨i,rfl⟩ := idx x xs
  obtain ⟨j,hj⟩ := idx _ xt
  obtain ⟨k,rfl⟩ := idx y ys
  obtain ⟨l,hl⟩ := idx _ yt
  have ik : i ≠ k := fun e => ne (congrArg s e)
  have init (a b c d : J) (ab : a < b) (cd : c < d) (diff : (a,b) ≠ (c,d))
      (eq : s b-s a=s d-s c) : twice Q (a,b) = true :=
    List.any_eq_true.mpr ⟨(c,d),(pair_iff ..).mpr cd,
      Bool.and_eq_true_iff.mpr ⟨by simp [diff],(tr a b c d ab cd).mp eq⟩⟩
  rcases lt_or_gt_of_ne nz with neg|pos
  · have ji : j < i := inc.lt_iff_lt.mp (by linarith)
    have lk : l < k := inc.lt_iff_lt.mp (by linarith)
    have ne' : (j,i) ≠ (l,k) := fun e => ik (congrArg Prod.snd e)
    exact ⟨(j,i),(pair_iff ..).mpr ji,init j i l k ji lk ne' (by linarith),.inr (by
      change s i-s j = -t
      linarith)⟩
  have ij : i < j := inc.lt_iff_lt.mp (by linarith)
  have kl : k < l := inc.lt_iff_lt.mp (by linarith)
  have ne' : (i,j) ≠ (k,l) := fun e => ik (congrArg Prod.fst e)
  exact ⟨(i,j),(pair_iff ..).mpr ij,init i j k l ij kl ne' (by linarith),.inl (by
    change s j-s i = t
    linarith)⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
theorem active_of (inc : StrictMono s) (im : univ.image s=S) (tr : TraceOf s Q)
    (two : ∀ u : ℝ, ∃ v : ℝ, v ≠ 0 ∧ v ≠ u ∧ v ≠ -u ∧ Twice S v) :
    active Q = true := by
  obtain ⟨t,t0,_,_,ht⟩ := two 0
  obtain ⟨u,u0,ut,un,hu⟩ := two t
  obtain ⟨e,em,et,ew⟩ := occurrence inc im tr t0 ht
  obtain ⟨f,fm,ft,fw⟩ := occurrence inc im tr u0 hu
  unfold active
  refine List.any_eq_true.mpr ⟨e,List.mem_filter.mpr ⟨em,et⟩,List.any_eq_true.mpr
    ⟨f,List.mem_filter.mpr ⟨fm,ft⟩,?_⟩⟩
  suffices h : same Q e f ≠ true by simpa using h
  intro bad
  have z := (tr e.1 e.2 f.1 f.2 ((pair_iff e).mp em) ((pair_iff f).mp fm)).mpr bad
  rcases ew with a|a <;> rcases fw with b|b <;> first | exact ut (by linarith) | exact un (by linarith)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
def Selected (S : Finset ℝ) : Prop :=
  ∃ s : J → ℝ, StrictMono s ∧ univ.image s = S ∧
  ∃ Q ∈ catalogue, ∃ V : Space I,
    spans Q V ∧ gaps s ∈ V ∧ TraceOf s Q ∧ dense Q = false ∧ active Q = true

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
theorem select (tested : Tested) (ns : S.card=6) {L : ℝ}
    (ln : L ≠ 0) (long : ¬ Eight.Short8 S) (notPlaced : ¬ Place S L)
    (two : ∀ u : ℝ, ∃ v : ℝ, v ≠ 0 ∧ v ≠ u ∧ v ≠ -u ∧ Twice S v) :
    Selected S := by
  obtain ⟨v,inc,im,Q',qm,V,sp,xv,tr⟩ := six S ns
  have h := List.all_eq_true.mp tested Q' qm
  have nd : dense Q' ≠ true := fun yes => notPlaced (place_dense inc im ln long sp xv yes h)
  exact ⟨v,inc,im,Q',qm,V,sp,xv,tr,by simpa using nd,active_of inc im tr two⟩

end
end Second.Fan

namespace Second
open Finset
open scoped Classical
noncomputable section

def RemainingFan : Prop :=
  ∀ S C : Finset ℝ, S.card = 6 → ¬ Eight.Short8 S → 7 ≤ (Distances S).card →
    (∀ u : ℝ, ∃ v : ℝ, v ≠ 0 ∧ v ≠ u ∧ v ≠ -u ∧ Twice S v) →
    C.card = 6 → 0 ∉ C → (∀ x ∈ C, ∃ s ∈ S, s+x ∈ S) →
    ∀ L K : ℝ, L ≠ 0 → K ≠ 0 → (∃ x ∈ C, L*x < 0) →
    ((∃ s ∈ S, s+L ∈ S) ∨ (∃ s ∈ S, s+(L-C.sum id) ∈ S)) →
    ∀ f : ℝ → ℝ, S.image f = C → Set.InjOn f ↑S → Compatible f S L K →
    (∀ s ∈ S, s*(f s+L)=K*f s) →
    ¬ Rays.Hits S f L →
    ((∃ s ∈ S, s+L ∈ S) ∨ (∃ t ∈ C, ∃ s ∈ S, s+(L-t) ∈ S ∨ s+(2*L-t) ∈ S)) →
    (∀ t ∈ C, ¬ Twice S t → ∀ u ∈ C,
      ∃ s ∈ S, s+(u+L) ∈ S ∨ s+(u+L)-t ∈ S ∨ s+(u+L)-2*t ∈ S) →
    ∀ a b : ℝ, a ∉ S → b ∉ S → b-a = L + C.sum id →
    let A := insert a S
    let B := insert b S
    2 ≤ (A.filter fun t => t+L ∈ B).card →
    (A.filter fun t => t+L ∈ B).card ≤ 5 →
    (∃ w : ℝ → ℝ, A.image w = B ∧ C ⊆ A.image fun t => w t-t) →
    (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun t => t+x ∈ B).card ∧
      ∃ t ∈ A, t+(x+L) ∈ B) →
    Fan.Selected S → False

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
theorem transfer_fan (tested : Fan.Tested) (checked : Fixed.NoneFit) (rest : RemainingFan) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  apply transfer
  intro S C ns long nd two nc no inside L K ln kn ad il f im inj compat coh avoid
    short single a b ha hb bal _A _B wide cap perm target
  have np := Fixed.no_place checked ns no inside il short f im coh bal target
  exact rest S C ns long nd two nc no inside L K ln kn ad il f im inj compat coh avoid
    short single a b ha hb bal wide cap perm target (Fan.select tested ns ln long np two)

end
end Second

namespace Second.Fan

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit0 : ((walk (tests.drop 1) ((tests.take 0).reverse) (splitAtTie axes (tests[0]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit1 : ((walk (tests.drop 2) ((tests.take 1).reverse) (splitAtTie axes (tests[1]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit2 : ((walk (tests.drop 3) ((tests.take 2).reverse) (splitAtTie axes (tests[2]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit3 : ((walk (tests.drop 4) ((tests.take 3).reverse) (splitAtTie axes (tests[3]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit4 : ((walk (tests.drop 5) ((tests.take 4).reverse) (splitAtTie axes (tests[4]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit5 : ((walk (tests.drop 6) ((tests.take 5).reverse) (splitAtTie axes (tests[5]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit6 : ((walk (tests.drop 7) ((tests.take 6).reverse) (splitAtTie axes (tests[6]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit7 : ((walk (tests.drop 8) ((tests.take 7).reverse) (splitAtTie axes (tests[7]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit8 : ((walk (tests.drop 9) ((tests.take 8).reverse) (splitAtTie axes (tests[8]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit9 : ((walk (tests.drop 10) ((tests.take 9).reverse) (splitAtTie axes (tests[9]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit10 : ((walk (tests.drop 11) ((tests.take 10).reverse) (splitAtTie axes (tests[10]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit11 : ((walk (tests.drop 12) ((tests.take 11).reverse) (splitAtTie axes (tests[11]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit12 : ((walk (tests.drop 13) ((tests.take 12).reverse) (splitAtTie axes (tests[12]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit13 : ((walk (tests.drop 14) ((tests.take 13).reverse) (splitAtTie axes (tests[13]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit14 : ((walk (tests.drop 15) ((tests.take 14).reverse) (splitAtTie axes (tests[14]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit15 : ((walk (tests.drop 16) ((tests.take 15).reverse) (splitAtTie axes (tests[15]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit16 : ((walk (tests.drop 17) ((tests.take 16).reverse) (splitAtTie axes (tests[16]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit17 : ((walk (tests.drop 18) ((tests.take 17).reverse) (splitAtTie axes (tests[17]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit18 : ((walk (tests.drop 19) ((tests.take 18).reverse) (splitAtTie axes (tests[18]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit19 : ((walk (tests.drop 20) ((tests.take 19).reverse) (splitAtTie axes (tests[19]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit20 : ((walk (tests.drop 21) ((tests.take 20).reverse) (splitAtTie axes (tests[20]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit21 : ((walk (tests.drop 22) ((tests.take 21).reverse) (splitAtTie axes (tests[21]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit22 : ((walk (tests.drop 23) ((tests.take 22).reverse) (splitAtTie axes (tests[22]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit23 : ((walk (tests.drop 24) ((tests.take 23).reverse) (splitAtTie axes (tests[23]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit24 : ((walk (tests.drop 25) ((tests.take 24).reverse) (splitAtTie axes (tests[24]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit25 : ((walk (tests.drop 26) ((tests.take 25).reverse) (splitAtTie axes (tests[25]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit26 : ((walk (tests.drop 27) ((tests.take 26).reverse) (splitAtTie axes (tests[26]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit27 : ((walk (tests.drop 28) ((tests.take 27).reverse) (splitAtTie axes (tests[27]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit28 : ((walk (tests.drop 29) ((tests.take 28).reverse) (splitAtTie axes (tests[28]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit29 : ((walk (tests.drop 30) ((tests.take 29).reverse) (splitAtTie axes (tests[29]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit30 : ((walk (tests.drop 31) ((tests.take 30).reverse) (splitAtTie axes (tests[30]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit31 : ((walk (tests.drop 32) ((tests.take 31).reverse) (splitAtTie axes (tests[31]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit32 : ((walk (tests.drop 33) ((tests.take 32).reverse) (splitAtTie axes (tests[32]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit33 : ((walk (tests.drop 34) ((tests.take 33).reverse) (splitAtTie axes (tests[33]!))).all cell = true) := by decide +kernel
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem hit34 : ((walk (tests.drop 35) ((tests.take 34).reverse) (splitAtTie axes (tests[34]!))).all cell = true) := by decide +kernel

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 5000 in
theorem verified : Tested := by
  unfold Tested catalogue tests
  refine advance (by decide +kernel) hit0 ?_
  refine advance (by decide +kernel) hit1 ?_
  refine advance (by decide +kernel) hit2 ?_
  refine advance (by decide +kernel) hit3 ?_
  refine advance (by decide +kernel) hit4 ?_
  refine advance (by decide +kernel) hit5 ?_
  refine advance (by decide +kernel) hit6 ?_
  refine advance (by decide +kernel) hit7 ?_
  refine advance (by decide +kernel) hit8 ?_
  refine advance (by decide +kernel) hit9 ?_
  refine advance (by decide +kernel) hit10 ?_
  refine advance (by decide +kernel) hit11 ?_
  refine advance (by decide +kernel) hit12 ?_
  refine advance (by decide +kernel) hit13 ?_
  refine advance (by decide +kernel) hit14 ?_
  refine advance (by decide +kernel) hit15 ?_
  refine advance (by decide +kernel) hit16 ?_
  refine advance (by decide +kernel) hit17 ?_
  refine advance (by decide +kernel) hit18 ?_
  refine advance (by decide +kernel) hit19 ?_
  refine advance (by decide +kernel) hit20 ?_
  refine advance (by decide +kernel) hit21 ?_
  refine advance (by decide +kernel) hit22 ?_
  refine advance (by decide +kernel) hit23 ?_
  refine advance (by decide +kernel) hit24 ?_
  refine advance (by decide +kernel) hit25 ?_
  refine advance (by decide +kernel) hit26 ?_
  refine advance (by decide +kernel) hit27 ?_
  refine advance (by decide +kernel) hit28 ?_
  refine advance (by decide +kernel) hit29 ?_
  refine advance (by decide +kernel) hit30 ?_
  refine advance (by decide +kernel) hit31 ?_
  refine advance (by decide +kernel) hit32 ?_
  refine advance (by decide +kernel) hit33 ?_
  refine advance (by decide +kernel) hit34 ?_
  decide +kernel
end Second.Fan
end
-- === END W29SecondFinal.lean ===

-- === BEGIN W29SecondNumberData.lean ===
section
namespace Second.Fixed

set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass9_0 : panel 9 0 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass9_1 : panel 9 1 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass9_2 : panel 9 2 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass9_3 : panel 9 3 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass10_0 : panel 10 0 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass10_1 : panel 10 1 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass10_2 : panel 10 2 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass10_3 : panel 10 3 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass11_0 : panel 11 0 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass11_1 : panel 11 1 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass11_2 : panel 11 2 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass11_3 : panel 11 3 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass12_0 : panel 12 0 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass12_1 : panel 12 1 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass12_2 : panel 12 2 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass12_3 : panel 12 3 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass13_0 : panel 13 0 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass13_1 : panel 13 1 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass13_2 : panel 13 2 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass13_3 : panel 13 3 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass14_0 : panel 14 0 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass14_1 : panel 14 1 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass14_2 : panel 14 2 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass14_3 : panel 14 3 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass15_0 : panel 15 0 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass15_1 : panel 15 1 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass15_2 : panel 15 2 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass15_3 : panel 15 3 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass16_0 : panel 16 0 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass16_1 : panel 16 1 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass16_2 : panel 16 2 = false := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem pass16_3 : panel 16 3 = false := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem verified : NoneFit := by
  intro d lo hi
  interval_cases d
  · exact four pass9_0 pass9_1 pass9_2 pass9_3
  · exact four pass10_0 pass10_1 pass10_2 pass10_3
  · exact four pass11_0 pass11_1 pass11_2 pass11_3
  · exact four pass12_0 pass12_1 pass12_2 pass12_3
  · exact four pass13_0 pass13_1 pass13_2 pass13_3
  · exact four pass14_0 pass14_1 pass14_2 pass14_3
  · exact four pass15_0 pass15_1 pass15_2 pass15_3
  · exact four pass16_0 pass16_1 pass16_2 pass16_3
end Second.Fixed

namespace Second
set_option maxRecDepth 5000 in
set_option maxHeartbeats 65000000 in
theorem transfer_final (rem : RemainingFan) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  transfer_fan Fan.verified Fixed.verified rem
end Second
end
-- === END W29SecondNumberData.lean ===

namespace Second.Rect
structure F where
  x : Int
  y : Int
  e : Int
  f : Int
  a : Int
deriving DecidableEq, Inhabited, Repr
def O : F := ⟨0,0,0,0,0⟩
def X : F := ⟨1,0,0,0,0⟩
def Y : F := ⟨0,1,0,0,0⟩
def E : F := ⟨0,0,1,0,0⟩
def G : F := ⟨0,0,0,1,0⟩
def A : F := ⟨0,0,0,0,1⟩
def scale (k : Int) (v : F) : F := ⟨k*v.x,k*v.y,k*v.e,k*v.f,k*v.a⟩
instance : Add F := ⟨fun u v => ⟨u.x+v.x,u.y+v.y,u.e+v.e,u.f+v.f,u.a+v.a⟩⟩
instance : Sub F := ⟨fun u v => ⟨u.x-v.x,u.y-v.y,u.e-v.e,u.f-v.f,u.a-v.a⟩⟩
instance : Neg F := ⟨scale (-1)⟩
def rect : List F := [X+Y,X-Y,-X+Y,-X-Y]
def grid := rect ++ [E,G]
def repeated : List F := [scale 2 X,scale 2 Y,scale (-2) X,scale (-2) Y]
def dd (xs ys : List F) : List F := xs.flatMap fun x => ys.map fun y => x-y
def internal := dd grid grid
def edges := dd (grid ++ [-A]) (grid ++ [A])
def delta := -A-A
def pool := (rect.map fun h => h-A) ++ repeated
def choose : Nat → List F → List (List F)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a::l => ((choose n l).map (a :: ·)) ++ choose (n+1) l
def total (ls : List F) : F := ls.foldr (· + ·) O
def shift (ls : List F) := delta - total ls
def avoid (ls : List F) : List F :=
  let l := shift ls
  l :: (ls ++ ls.map (· + l) ++ grid.map (A - ·) ++ grid.map (A + ·))
def contacts (r : F) : List F :=
  (delta - r) :: ((grid ++ grid.map (-·)).map (A+r - ·))
def wide (ls : List F) : List F := (repeated.map (shift ls - ·)) ++ contacts (shift ls)
def clauses (ls : List F) : List (List F) :=
  let labels := shift ls :: ls
  let ext := [E,G]
  [wide ls, dd labels (dd ext grid), dd labels (dd grid ext)] ++
  ((ls.filter fun r => repeated.contains r).map contacts) ++
  (ls.map fun t => internal.map (t - ·)) ++
  (ls.map fun t => edges.map (t + shift ls - ·))
/-- Elimination along the first nonzero coordinate. The zero equation
must preserve all forms. -/
def pivot (u : F) : F → Int :=
  if u.x != 0 then F.x else if u.y != 0 then F.y else if u.e != 0 then F.e
  else if u.f != 0 then F.f else F.a
def eliminate (u v : F) : F :=
  if pivot u u == 0 then v else scale (pivot u u) v - scale (pivot u v) u
abbrev System := F → F
def extend (r : System) (u : F) : System := fun v => eliminate (r u) (r v)
def vanishes (r : System) (v : F) : Bool := decide (r v = O)
def sameZero (r : System) (xs : List F) (i j : Nat) : Bool :=
  let v := xs[i]?.getD O
  let w := xs[j]?.getD O
  decide (v ≠ w) && vanishes r (v-w)
def forced (r : System) (v w : F) := vanishes r (v-w)
def last (r : System) (ls : List F) : Bool :=
  forced r (shift ls) (scale 2 A) &&
  (grid.all fun w => ([-15,-11,-5,-3,3,5,11,15] : List Int).any fun k =>
    forced r w (scale k A)) &&
  (([-16,-12,4] : List Int).all fun k => ls.any fun w =>
    forced r w (scale k A))
inductive Cert where
 | no (i : Nat)
 | dif (i j : Nat)
 | dup (i j : Nat)
 | done
 | split (i : Nat) (children : List Cert)
def jointly {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::l, b::m => p a b && jointly p l m
  | _, _ => false
def verify (ls : List F) : Nat → System → Cert → Bool
 | 0, _, _ => false
 | _+1, r, .no i => ((avoid ls)[i]?.map (vanishes r)).getD false
 | _+1, r, .dif i j =>
     match internal[i]?,internal[j]? with
     | some _,some _ => sameZero r internal i j
     | _,_ => false
 | _+1, r, .dup i j =>
     match ls[i]?,ls[j]? with
     | some _,some _ => sameZero r ls i j
     | _,_ => false
 | _+1, r, .done => last r ls
 | n+1, r, .split i kids =>
     match (clauses ls)[i]? with
     | none => false
     | some d => jointly (fun t c => verify ls n (extend r t) c) d kids
def bank := choose 6 pool
def check (i : Nat) (c : Cert) : Bool := verify (bank[i]?.getD []) 5 id c
end Second.Rect

namespace Second.Charts
open Second.Rect
def sums : List F → List F
  | [] => []
  | u::q => ((u::q).map (u+·)) ++ sums q
def tests : List F → List F
  | [] => []
  | u::q => (q.map (u-·)) ++ tests q
def anchor (q : List F) (w i : Nat) := q[w / 6^i % 6]?.getD O
def liftF (z x y e g : F) (u : F) : F :=
  z + (scale u.x (x-z) + scale u.y (y-z) + scale u.e (e-z) + scale u.f (g-z))
def move (q : List F) (w : Nat) : F → F :=
  liftF (anchor q w 0) (anchor q w 1) (anchor q w 2) (anchor q w 3) (anchor q w 4)
def inCut (t v : F) : Bool := decide (eliminate t v = O)
def step (q : List F) (children : List (List F)) (t : F) (w : Nat) : Bool :=
  if w=0 then decide (t=O)
  else if w<37 then
    match q[(w-1)/6]?, q[(w-1)%6]? with
    | some u,some v => decide (u≠v) && inCut t (u-v)
    | _,_ => false
  else
    let a := w-37
    match children[a%64]? with
    | none => false
    | some b => q.all fun u => b.any fun v => inCut t (u-move q (a/64) v)
def tested (q : List F) (children : List (List F)) (ws : List Nat) :=
  jointly (step q children) (tests (sums q)) ws
def free : List F := [O,X,Y,E,G,A]
def prog : List F := [O,X,Y,E,G,-X]
def box : List F := [O,X,Y,E,G,X-Y]
def high := [prog,box]
end Second.Charts

namespace Second.Rect
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert0 : Cert := .split 3 [.split 4 [.dup 2 1,.no 2,.dup 5 1,.no 3,.no 3,.split 5 [.no 0,.no 2,.no 3,.no 3,.no 3,.no 18,.no 8,.no 0,.no 3,.no 3,.no 3,.dif 26 23,.no 9,.dif 12 4,.no 0,.no 2,.no 11,.dif 23 4,.no 10,.no 9,.no 8,.no 0,.dif 6 3,.split 0 [.dif 24 5,.no 11,.no 11,.no 5,.dif 24 5,.no 0,.dif 12 11,.no 10,.no 9,.no 11,.no 5,.no 9,.no 10,.dif 12 11,.no 0,.no 5,.no 0],.no 5,.no 2,.no 5,.no 23,.no 0,.dif 17 2,.split 0 [.dif 23 4,.no 11,.no 11,.no 5,.dif 23 4,.no 0,.dif 17 2,.no 10,.no 9,.no 11,.no 0,.no 9,.no 10,.dif 17 2,.no 0,.no 5,.no 5],.dif 24 5,.dif 16 5,.no 24,.dif 6 5,.no 0],.split 5 [.no 0,.no 2,.no 3,.no 3,.no 17,.no 3,.no 8,.no 0,.no 3,.no 3,.dif 26 23,.no 3,.no 9,.dif 12 5,.no 0,.no 2,.dif 22 5,.no 11,.no 10,.no 9,.no 8,.no 0,.split 0 [.dif 24 5,.no 11,.no 11,.no 5,.dif 24 5,.no 0,.dif 12 10,.no 10,.no 9,.no 5,.no 11,.no 9,.no 10,.dif 12 10,.no 0,.no 0,.no 5],.dif 6 3,.split 0 [.dif 22 5,.no 11,.no 11,.no 5,.dif 22 5,.no 0,.dif 16 2,.no 10,.no 9,.no 0,.no 11,.no 9,.no 10,.dif 16 2,.no 0,.no 5,.no 5],.dif 24 5,.dif 17 4,.no 23,.no 0,.dif 6 4,.no 5,.no 2,.no 5,.no 24,.dif 16 2,.no 0],.no 3,.no 3,.dup 5 1,.no 2,.split 5 [.no 0,.no 2,.no 3,.no 3,.no 17,.no 18,.no 8,.no 0,.no 3,.no 3,.no 5,.dif 17 4,.no 9,.dif 16 3,.no 0,.no 2,.no 2,.dif 27 23,.no 10,.no 9,.no 8,.no 0,.no 5,.split 0 [.dif 22 5,.no 11,.no 11,.no 5,.dif 22 5,.no 0,.dif 12 11,.no 10,.no 9,.no 5,.no 5,.no 9,.no 10,.dif 12 11,.no 0,.no 11,.no 0],.dif 6 3,.no 11,.no 3,.no 3,.no 0,.dif 11 3,.split 0 [.dif 27 23,.no 11,.no 11,.no 5,.dif 27 23,.no 0,.dif 17 2,.no 10,.no 9,.no 5,.no 0,.no 9,.no 10,.dif 17 2,.no 0,.no 11,.no 5],.dif 22 5,.dif 24 11,.no 24,.dif 12 11,.no 0],.split 5 [.no 0,.no 2,.no 3,.no 3,.no 17,.no 18,.no 8,.no 0,.no 3,.no 3,.dif 16 5,.no 5,.no 9,.dif 17 3,.no 0,.no 2,.dif 27 23,.no 2,.no 10,.no 9,.no 8,.no 0,.split 0 [.dif 23 4,.no 11,.no 11,.no 5,.dif 23 4,.no 0,.dif 12 10,.no 10,.no 9,.no 5,.no 5,.no 9,.no 10,.dif 12 10,.no 0,.no 0,.no 11],.no 5,.split 0 [.dif 24 16,.no 11,.no 11,.no 5,.dif 24 16,.no 0,.dif 16 2,.no 10,.no 9,.no 0,.no 5,.no 9,.no 10,.dif 16 2,.no 0,.no 5,.no 11],.dif 23 4,.dif 24 11,.no 23,.no 0,.dif 12 10,.dif 6 3,.no 11,.no 3,.no 3,.dif 10 3,.no 0]],.no 3,.no 4,.dup 4 2,.dup 4 3,.split 4 [.split 5 [.no 0,.no 2,.no 3,.no 2,.no 2,.no 18,.no 8,.no 0,.dif 6 4,.no 3,.no 12,.dif 23 4,.no 9,.no 2,.no 0,.no 2,.no 2,.dif 25 23,.no 10,.no 9,.no 8,.no 0,.dif 12 3,.split 0 [.no 12,.dif 24 5,.no 6,.no 12,.dif 24 5,.no 0,.no 10,.dif 8 5,.no 8,.no 12,.no 6,.no 8,.dif 8 5,.no 10,.no 0,.no 6,.no 0],.no 6,.no 6,.no 3,.no 23,.no 0,.dif 11 1,.split 0 [.no 12,.dif 23 4,.no 6,.no 12,.dif 23 4,.no 0,.no 10,.dif 11 1,.no 8,.no 12,.no 0,.no 8,.dif 11 1,.no 10,.no 0,.no 6,.no 6],.dif 10 5,.dif 24 5,.no 24,.dif 12 5,.no 0],.no 2,.dup 5 1,.no 4,.dup 5 3,.dup 2 1,.dif 17 10,.dup 5 3,.no 4,.dup 5 1,.no 2,.no 4,.dif 25 11],.split 4 [.split 5 [.no 0,.no 2,.no 3,.no 2,.no 17,.no 2,.no 8,.no 0,.dif 6 5,.no 3,.dif 22 5,.no 12,.no 9,.no 2,.no 0,.no 2,.dif 25 23,.no 2,.no 10,.no 9,.no 8,.no 0,.split 0 [.no 12,.dif 24 5,.no 6,.no 12,.dif 24 5,.no 0,.no 10,.dif 8 4,.no 8,.no 6,.no 12,.no 8,.dif 8 4,.no 10,.no 0,.no 0,.no 6],.dif 12 3,.split 0 [.no 12,.dif 22 5,.no 6,.no 12,.dif 22 5,.no 0,.no 10,.dif 10 1,.no 8,.no 0,.no 12,.no 8,.dif 10 1,.no 10,.no 0,.no 6,.no 6],.dif 11 4,.dif 24 5,.no 23,.no 0,.dif 12 4,.no 6,.no 6,.no 3,.no 24,.dif 10 1,.no 0],.no 2,.dup 5 1,.no 4,.dup 5 3,.dif 16 11,.dup 2 1,.dup 5 3,.no 4,.dup 5 1,.no 2,.dif 25 11,.no 4],.dup 4 3,.dup 4 2,.no 4,.no 3,.split 4 [.split 5 [.no 0,.no 2,.no 3,.no 2,.no 17,.no 18,.no 8,.no 0,.dif 10 3,.no 3,.no 3,.dif 27 23,.no 9,.no 2,.no 0,.no 2,.no 6,.dif 11 4,.no 10,.no 9,.no 8,.no 0,.no 6,.split 0 [.no 12,.dif 22 5,.no 6,.no 12,.dif 22 5,.no 0,.no 10,.dif 8 5,.no 8,.no 6,.no 6,.no 8,.dif 8 5,.no 10,.no 0,.no 12,.no 0],.dif 12 3,.no 2,.no 12,.no 2,.no 0,.dif 17 3,.split 0 [.no 12,.dif 27 23,.no 6,.no 12,.dif 27 23,.no 0,.no 10,.dif 11 1,.no 8,.no 6,.no 0,.no 8,.dif 11 1,.no 10,.no 0,.no 12,.no 6],.dif 24 17,.dif 22 5,.no 24,.dif 8 5,.no 0],.no 2,.dup 5 1,.no 4,.dup 5 3,.no 4,.dif 26 17,.dup 5 3,.no 4,.dup 5 1,.no 2,.dup 2 1,.dif 16 11],.split 4 [.split 5 [.no 0,.no 2,.no 3,.no 2,.no 17,.no 18,.no 8,.no 0,.dif 11 3,.no 3,.dif 27 23,.no 3,.no 9,.no 2,.no 0,.no 2,.dif 10 5,.no 6,.no 10,.no 9,.no 8,.no 0,.split 0 [.no 12,.dif 23 4,.no 6,.no 12,.dif 23 4,.no 0,.no 10,.dif 8 4,.no 8,.no 6,.no 6,.no 8,.dif 8 4,.no 10,.no 0,.no 0,.no 12],.no 6,.split 0 [.no 12,.dif 24 10,.no 6,.no 12,.dif 24 10,.no 0,.no 10,.dif 10 1,.no 8,.no 0,.no 6,.no 8,.dif 10 1,.no 10,.no 0,.no 6,.no 12],.dif 24 17,.dif 23 4,.no 23,.no 0,.dif 8 4,.dif 12 3,.no 2,.no 12,.no 2,.dif 16 3,.no 0],.no 2,.dup 5 1,.no 4,.dup 5 3,.dif 26 17,.no 4,.dup 5 3,.no 4,.dup 5 1,.no 2,.dif 17 10,.dup 2 1]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear0 : check 0 cert0 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert1 : Cert := .split 3 [.no 11,.no 3,.no 4,.dup 4 2,.dup 4 3,.split 4 [.no 12,.dup 5 0,.dup 5 1,.no 1,.no 2,.no 5,.split 1 [.no 2,.no 1,.dup 5 1,.dup 5 0,.no 0,.dif 30 23,.dup 4 3,.dup 4 2,.no 4,.no 3,.dif 24 22,.no 0,.dif 24 17,.no 0,.no 3,.no 11,.no 1,.dup 4 2,.dif 30 17,.dif 30 23,.no 1,.no 12,.dif 12 5,.no 1,.no 0,.dif 25 23,.no 11,.no 4,.no 2,.dup 4 3,.dif 30 23,.dif 31 23,.no 12,.no 2,.dif 12 11,.no 2,.no 3,.no 11,.dif 24 16,.dif 24 22,.no 3,.dif 16 2,.no 1,.no 12,.dif 24 17,.no 0,.dup 5 0,.no 3,.no 11,.no 4,.dif 24 22,.dif 25 22,.no 4,.dif 16 3,.no 12,.no 2,.no 0,.dif 25 23,.dup 5 1,.no 4,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5,.dif 12 5,.dif 12 11,.dup 5 0,.dup 5 1,.no 5,.no 5,.dup 4 2,.dup 4 3,.dif 16 2,.dif 16 3,.no 5,.no 5,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5],.no 2,.no 1,.dup 5 1,.dup 5 0,.no 0,.split 0 [.no 12,.dif 11 4,.no 11,.dif 10 5,.no 0,.dif 31 29,.dif 30 29,.dif 29 4,.dif 29 10,.no 12,.split 15 [.no 0,.no 3,.no 0,.no 2,.dif 17 2,.dup 4 2,.dup 5 1,.no 4,.no 0,.no 1,.no 0,.dif 17 3,.dup 4 3,.dup 5 0,.no 0,.dup 5 1,.no 0,.no 3,.done,.dif 16 2,.dif 17 2,.dup 5 0,.no 0,.no 4,.no 0,.done,.dif 16 3,.dif 17 3,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.dup 5 0,.dup 5 1,.no 1,.no 2,.no 0,.no 0,.no 0,.dif 17 3,.dif 17 2,.dup 5 0,.dup 5 1,.no 0,.no 0,.no 0],.dif 29 10,.dif 29 4,.dif 30 29,.dif 31 29,.split 16 [.no 0,.no 1,.no 0,.dup 4 3,.dup 4 3,.no 1,.dif 16 3,.no 2,.no 0,.dup 4 2,.no 0,.dup 4 2,.no 2,.dif 16 2,.no 0,.no 4,.no 0,.no 1,.no 4,.no 3,.dup 4 3,.no 3,.no 0,.no 2,.no 0,.no 3,.no 4,.dup 4 2,.dup 5 1,.dup 5 0,.dif 17 2,.dif 17 3,.no 0,.no 0,.no 0,.dif 16 2,.dif 16 3,.done,.done,.no 0,.no 0,.no 0,.dup 4 2,.dup 4 3,.dif 16 2,.dif 16 3,.no 0,.no 0,.no 0],.no 11]],.split 4 [.no 12,.dup 5 0,.dup 5 1,.no 1,.no 2,.split 1 [.dup 4 3,.dup 4 2,.no 4,.no 3,.no 0,.dif 30 23,.no 2,.no 1,.dup 5 1,.dup 5 0,.dif 24 22,.no 0,.dif 24 16,.dif 24 22,.no 1,.no 12,.no 1,.dif 12 4,.dif 24 17,.no 0,.no 3,.no 11,.dup 4 2,.no 1,.dif 24 22,.dif 25 22,.no 12,.no 2,.no 2,.dif 12 10,.no 0,.dif 25 23,.no 11,.no 4,.dup 4 3,.no 2,.no 1,.no 12,.dif 24 17,.no 0,.no 3,.dup 5 0,.no 3,.no 11,.dif 30 17,.dif 30 23,.dif 17 2,.no 3,.no 12,.no 2,.no 0,.dif 25 23,.no 4,.dup 5 1,.no 11,.no 4,.dif 30 23,.dif 31 23,.dif 17 3,.no 4,.dif 12 4,.dif 12 10,.dup 5 0,.dup 5 1,.no 5,.no 5,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5,.dup 4 2,.dup 4 3,.dif 17 2,.dif 17 3,.no 5,.no 5],.no 5,.no 2,.no 1,.dup 5 1,.dup 5 0,.split 0 [.no 12,.dif 10 5,.no 11,.dif 11 4,.no 0,.dif 29 10,.dif 29 4,.dif 30 29,.dif 31 29,.split 15 [.no 0,.no 3,.no 0,.no 2,.dup 4 2,.dif 16 2,.dup 5 1,.no 4,.no 0,.no 1,.no 0,.dup 4 3,.dif 16 3,.dup 5 0,.no 0,.dup 5 1,.no 0,.no 3,.dif 17 2,.done,.dif 16 2,.dup 5 0,.no 0,.no 4,.no 0,.dif 17 3,.done,.dif 16 3,.dup 5 0,.dup 5 1,.no 1,.no 2,.no 0,.no 0,.no 0,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.dif 16 3,.dif 16 2,.dup 5 0,.dup 5 1,.no 0,.no 0,.no 0],.no 12,.dif 31 29,.dif 30 29,.dif 29 4,.dif 29 10,.no 11,.split 16 [.no 0,.no 1,.no 0,.dup 4 3,.no 1,.dup 4 3,.dif 17 3,.no 2,.no 0,.dup 4 2,.no 0,.no 2,.dup 4 2,.dif 17 2,.no 0,.no 4,.no 0,.no 1,.no 3,.no 4,.dup 4 3,.no 3,.no 0,.no 2,.no 0,.no 4,.no 3,.dup 4 2,.dif 17 2,.dif 17 3,.done,.done,.no 0,.no 0,.no 0,.dup 5 1,.dup 5 0,.dif 16 2,.dif 16 3,.no 0,.no 0,.no 0,.dup 4 2,.dup 4 3,.dif 17 2,.dif 17 3,.no 0,.no 0,.no 0]],.no 0],.dup 4 3,.dup 4 2,.no 4,.no 3,.split 4 [.no 12,.dup 5 0,.dup 5 1,.no 1,.no 2,.no 0,.split 0 [.no 12,.dif 10 5,.no 11,.dif 11 4,.no 0,.dif 32 29,.dif 33 29,.dif 29 22,.dif 29 16,.split 16 [.no 0,.no 1,.no 0,.dup 4 3,.dif 12 5,.done,.dif 12 4,.no 2,.no 0,.dup 4 2,.no 0,.dif 12 11,.done,.dif 12 10,.no 0,.no 4,.no 0,.no 1,.dup 5 0,.dif 12 4,.dup 4 3,.no 3,.no 0,.no 2,.no 0,.dup 5 1,.dif 12 10,.dup 4 2,.no 3,.no 4,.dup 4 2,.dup 4 3,.no 0,.no 0,.no 0,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.dup 4 2,.dup 4 3,.dif 12 10,.dif 12 4,.no 0,.no 0,.no 0],.no 11,.dif 29 16,.dif 29 22,.dif 33 29,.dif 32 29,.no 12,.split 15 [.no 0,.no 3,.no 0,.no 2,.no 1,.no 2,.dup 5 1,.no 4,.no 0,.no 1,.no 0,.no 2,.no 1,.dup 5 0,.no 0,.dup 5 1,.no 0,.no 3,.no 3,.dup 5 1,.dif 12 11,.dup 5 0,.no 0,.no 4,.no 0,.no 4,.dup 5 0,.dif 12 5,.done,.done,.dif 12 5,.dif 12 11,.no 0,.no 0,.no 0,.dif 12 4,.dif 12 10,.dup 4 3,.dup 4 2,.no 0,.no 0,.no 0,.dif 12 5,.dif 12 11,.dup 5 0,.dup 5 1,.no 0,.no 0,.no 0]],.no 2,.no 1,.dup 5 1,.dup 5 0,.no 5,.split 2 [.dup 5 0,.no 3,.dup 5 1,.no 4,.no 1,.dup 4 2,.no 2,.dup 4 3,.no 0,.dif 24 22,.dif 30 23,.no 0,.no 11,.no 12,.no 3,.no 1,.no 0,.dif 30 23,.dif 25 23,.dif 31 23,.no 1,.dif 17 3,.dup 4 2,.no 1,.no 4,.no 2,.no 11,.no 12,.dif 24 17,.dif 30 17,.no 0,.dif 30 23,.no 2,.dif 17 2,.dup 4 3,.no 2,.dif 24 22,.no 0,.dif 25 22,.dif 25 23,.no 11,.no 12,.no 3,.no 1,.no 3,.dup 5 0,.dif 12 10,.no 3,.dif 24 16,.dif 24 17,.dif 24 22,.no 0,.no 4,.no 2,.no 11,.no 12,.no 4,.dup 5 1,.dif 12 4,.no 4,.no 4,.dup 5 1,.no 3,.dup 5 0,.no 2,.dif 17 2,.no 1,.dif 17 3,.no 5,.no 5,.no 5,.no 5,.dif 12 4,.no 4,.dif 12 10,.no 3,.dup 4 3,.no 2,.dup 4 2,.no 1,.no 5,.no 5,.no 5,.no 5]],.split 4 [.no 12,.dup 5 0,.dup 5 1,.no 1,.no 2,.split 0 [.no 12,.dif 11 4,.no 11,.dif 10 5,.no 0,.dif 29 16,.dif 29 22,.dif 33 29,.dif 32 29,.no 11,.split 16 [.no 0,.no 1,.no 0,.dup 4 3,.done,.dif 12 4,.dif 12 5,.no 2,.no 0,.dup 4 2,.no 0,.done,.dif 12 10,.dif 12 11,.no 0,.no 4,.no 0,.no 1,.dif 12 5,.dup 5 0,.dup 4 3,.no 3,.no 0,.no 2,.no 0,.dif 12 11,.dup 5 1,.dup 4 2,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.no 3,.no 4,.dup 4 2,.dup 4 3,.no 0,.no 0,.no 0,.dup 4 2,.dup 4 3,.dif 12 11,.dif 12 5,.no 0,.no 0,.no 0],.dif 32 29,.dif 33 29,.dif 29 22,.dif 29 16,.split 15 [.no 0,.no 3,.no 0,.no 2,.no 2,.no 1,.dup 5 1,.no 4,.no 0,.no 1,.no 0,.no 1,.no 2,.dup 5 0,.no 0,.dup 5 1,.no 0,.no 3,.dup 5 1,.no 3,.dif 12 10,.dup 5 0,.no 0,.no 4,.no 0,.dup 5 0,.no 4,.dif 12 4,.dif 12 5,.dif 12 11,.dup 4 3,.dup 4 2,.no 0,.no 0,.no 0,.done,.done,.dif 12 4,.dif 12 10,.no 0,.no 0,.no 0,.dif 12 4,.dif 12 10,.dup 5 0,.dup 5 1,.no 0,.no 0,.no 0],.no 12],.no 0,.no 2,.no 1,.dup 5 1,.dup 5 0,.split 2 [.no 3,.dup 5 0,.no 4,.dup 5 1,.dup 4 2,.no 1,.dup 4 3,.no 2,.no 0,.dif 24 22,.dif 30 23,.no 0,.no 12,.no 11,.no 1,.no 3,.dif 24 22,.no 0,.dif 25 22,.dif 25 23,.no 1,.dup 4 2,.dif 16 3,.no 1,.no 2,.no 4,.no 12,.no 11,.dif 24 16,.dif 24 17,.dif 24 22,.no 0,.no 2,.dup 4 3,.dif 16 2,.no 2,.no 0,.dif 30 23,.dif 25 23,.dif 31 23,.no 12,.no 11,.no 1,.no 3,.no 3,.dif 12 11,.dup 5 0,.no 3,.dif 24 17,.dif 30 17,.no 0,.dif 30 23,.no 2,.no 4,.no 12,.no 11,.no 4,.dif 12 5,.dup 5 1,.no 4,.dup 5 1,.no 4,.dup 5 0,.no 3,.dif 16 2,.no 2,.dif 16 3,.no 1,.no 5,.no 5,.no 5,.no 5,.no 4,.dif 12 5,.no 3,.dif 12 11,.no 2,.dup 4 3,.no 1,.dup 4 2,.no 5,.no 5,.no 5,.no 5],.no 5]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear1 : check 1 cert1 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert2 : Cert := .split 3 [.split 4 [.dup 3 0,.dup 5 0,.no 1,.no 3,.no 3,.split 6 [.no 0,.no 7,.no 3,.no 3,.no 3,.dif 26 23,.no 1,.no 0,.no 3,.no 3,.no 3,.no 18,.no 10,.no 9,.no 0,.no 7,.dif 8 1,.split 0 [.dif 25 11,.no 5,.no 11,.no 11,.dif 25 11,.dif 12 5,.no 0,.no 10,.no 9,.no 11,.no 5,.no 9,.no 10,.no 0,.dif 12 5,.no 5,.no 0],.dif 12 10,.no 10,.no 1,.no 0,.no 11,.dif 17 10,.no 1,.no 5,.no 23,.no 5,.no 0,.dif 17 3,.dif 25 11,.split 0 [.dif 17 10,.no 5,.no 11,.no 11,.dif 17 10,.dif 17 3,.no 0,.no 10,.no 9,.no 11,.no 0,.no 9,.no 10,.no 0,.dif 17 3,.no 5,.no 5],.no 24,.dif 16 5,.dif 11 1,.no 0],.split 6 [.no 0,.no 7,.no 3,.no 3,.dif 26 23,.no 3,.no 1,.no 0,.no 3,.no 3,.no 17,.no 3,.no 10,.no 9,.no 0,.no 7,.split 0 [.dif 24 16,.no 5,.no 11,.no 11,.dif 24 16,.dif 12 4,.no 0,.no 10,.no 9,.no 5,.no 11,.no 9,.no 10,.no 0,.dif 12 4,.no 0,.no 5],.dif 8 1,.dif 12 11,.no 10,.no 1,.no 0,.dif 16 11,.no 11,.dif 25 11,.split 0 [.dif 16 11,.no 5,.no 11,.no 11,.dif 16 11,.dif 16 3,.no 0,.no 10,.no 9,.no 0,.no 11,.no 9,.no 10,.no 0,.dif 16 3,.no 5,.no 5],.no 23,.dif 17 4,.no 0,.dif 10 1,.no 1,.no 5,.no 24,.no 5,.dif 16 3,.no 0],.no 3,.no 3,.no 1,.dup 5 0,.split 6 [.no 0,.no 7,.no 3,.no 3,.no 5,.dif 17 4,.no 1,.no 0,.no 3,.no 3,.no 17,.no 18,.no 10,.no 9,.no 0,.no 7,.no 5,.split 0 [.dif 16 11,.no 5,.no 11,.no 11,.dif 16 11,.dif 12 5,.no 0,.no 10,.no 9,.no 5,.no 5,.no 9,.no 10,.no 0,.dif 12 5,.no 11,.no 0],.dif 16 2,.no 10,.no 1,.no 0,.no 1,.dif 26 17,.no 11,.dif 8 1,.no 3,.no 3,.no 0,.dif 8 5,.dif 16 11,.split 0 [.dif 26 17,.no 5,.no 11,.no 11,.dif 26 17,.dif 17 3,.no 0,.no 10,.no 9,.no 5,.no 0,.no 9,.no 10,.no 0,.dif 17 3,.no 11,.no 5],.no 24,.dif 24 11,.dif 12 5,.no 0],.split 6 [.no 0,.no 7,.no 3,.no 3,.dif 16 5,.no 5,.no 1,.no 0,.no 3,.no 3,.no 17,.no 18,.no 10,.no 9,.no 0,.no 7,.split 0 [.dif 17 10,.no 5,.no 11,.no 11,.dif 17 10,.dif 12 4,.no 0,.no 10,.no 9,.no 5,.no 5,.no 9,.no 10,.no 0,.dif 12 4,.no 0,.no 11],.no 5,.dif 17 2,.no 10,.no 1,.no 0,.dif 26 17,.no 1,.dif 17 10,.split 0 [.dif 25 22,.no 5,.no 11,.no 11,.dif 25 22,.dif 16 3,.no 0,.no 10,.no 9,.no 0,.no 5,.no 9,.no 10,.no 0,.dif 16 3,.no 5,.no 11],.no 23,.dif 24 11,.no 0,.dif 12 4,.no 11,.dif 8 1,.no 3,.no 3,.dif 8 4,.no 0]],.no 3,.no 4,.dup 4 2,.dup 4 3,.split 4 [.split 6 [.no 0,.no 7,.no 4,.dif 10 1,.no 12,.dif 17 10,.no 1,.no 0,.no 1,.no 4,.no 1,.no 18,.no 10,.no 9,.no 0,.no 7,.dif 12 8,.split 0 [.no 12,.no 12,.no 6,.dif 25 11,.dif 25 11,.no 9,.no 0,.no 7,.dif 11 3,.no 12,.no 6,.dif 11 3,.no 7,.no 0,.no 9,.no 6,.no 0],.no 1,.no 10,.no 1,.no 0,.no 1,.dif 24 17,.no 6,.no 6,.no 23,.no 4,.no 0,.dif 6 5,.dif 11 4,.split 0 [.no 12,.no 12,.no 6,.dif 17 10,.dif 17 10,.no 9,.no 0,.no 7,.dif 6 5,.no 12,.no 0,.dif 6 5,.no 7,.no 0,.no 9,.no 6,.no 6],.no 24,.dif 25 11,.dif 12 11,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.dup 3 0,.dif 23 4,.no 3,.dup 5 2,.no 1,.dup 5 0,.no 3,.dif 24 5],.split 4 [.split 6 [.no 0,.no 7,.no 4,.dif 11 1,.dif 16 11,.no 12,.no 1,.no 0,.no 1,.no 4,.no 17,.no 1,.no 10,.no 9,.no 0,.no 7,.split 0 [.no 12,.no 12,.no 6,.dif 25 11,.dif 25 11,.no 9,.no 0,.no 7,.dif 10 3,.no 6,.no 12,.dif 10 3,.no 7,.no 0,.no 9,.no 0,.no 6],.dif 12 8,.no 1,.no 10,.no 1,.no 0,.dif 24 17,.no 1,.dif 10 5,.split 0 [.no 12,.no 12,.no 6,.dif 16 11,.dif 16 11,.no 9,.no 0,.no 7,.dif 6 4,.no 0,.no 12,.dif 6 4,.no 7,.no 0,.no 9,.no 6,.no 6],.no 23,.dif 25 11,.no 0,.dif 12 10,.no 6,.no 6,.no 24,.no 4,.dif 6 4,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.dif 22 5,.dup 3 0,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 24 5,.no 3],.dup 4 3,.dup 4 2,.no 4,.no 3,.split 4 [.split 6 [.no 0,.no 7,.no 4,.dif 8 4,.no 4,.dif 26 17,.no 1,.no 0,.no 1,.no 4,.no 17,.no 18,.no 10,.no 9,.no 0,.no 7,.no 6,.split 0 [.no 12,.no 12,.no 6,.dif 16 11,.dif 16 11,.no 9,.no 0,.no 7,.dif 11 3,.no 6,.no 6,.dif 11 3,.no 7,.no 0,.no 9,.no 12,.no 0],.no 1,.no 10,.no 1,.no 0,.no 6,.dif 10 5,.no 1,.dif 12 8,.no 1,.no 12,.no 0,.dif 17 2,.dif 25 23,.split 0 [.no 12,.no 12,.no 6,.dif 26 17,.dif 26 17,.no 9,.no 0,.no 7,.dif 6 5,.no 6,.no 0,.dif 6 5,.no 7,.no 0,.no 9,.no 12,.no 6],.no 24,.dif 16 11,.dif 11 3,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.no 3,.dif 27 23,.no 3,.dup 5 2,.no 1,.dup 5 0,.dup 3 0,.dif 22 5],.split 4 [.split 6 [.no 0,.no 7,.no 4,.dif 8 5,.dif 26 17,.no 4,.no 1,.no 0,.no 1,.no 4,.no 17,.no 18,.no 10,.no 9,.no 0,.no 7,.split 0 [.no 12,.no 12,.no 6,.dif 17 10,.dif 17 10,.no 9,.no 0,.no 7,.dif 10 3,.no 6,.no 6,.dif 10 3,.no 7,.no 0,.no 9,.no 0,.no 12],.no 6,.no 1,.no 10,.no 1,.no 0,.dif 11 4,.no 6,.dif 25 23,.split 0 [.no 12,.no 12,.no 6,.dif 24 10,.dif 24 10,.no 9,.no 0,.no 7,.dif 6 4,.no 0,.no 6,.dif 6 4,.no 7,.no 0,.no 9,.no 6,.no 12],.no 23,.dif 17 10,.no 0,.dif 10 3,.no 1,.dif 12 8,.no 1,.no 12,.dif 16 2,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.dif 27 23,.no 3,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 23 4,.dup 3 0]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear2 : check 2 cert2 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert3 : Cert := .split 3 [.split 4 [.dup 3 0,.dup 5 0,.no 2,.no 1,.no 2,.split 7 [.no 0,.no 2,.no 7,.no 2,.no 2,.dif 25 23,.no 10,.no 0,.no 8,.no 7,.dif 12 8,.split 0 [.no 5,.dif 26 17,.no 11,.no 11,.dif 26 17,.dif 6 5,.no 10,.no 0,.no 8,.no 11,.no 5,.no 8,.no 0,.no 10,.dif 6 5,.no 5,.no 0],.no 1,.no 2,.no 0,.no 2,.no 2,.no 18,.dif 8 4,.no 1,.no 10,.no 0,.no 11,.dif 16 11,.no 1,.no 23,.no 5,.no 5,.no 0,.dif 11 3,.dif 26 17,.no 24,.split 0 [.no 5,.dif 16 11,.no 11,.no 11,.dif 16 11,.dif 11 3,.no 10,.no 0,.no 8,.no 11,.no 0,.no 8,.no 0,.no 10,.dif 11 3,.no 5,.no 5],.dif 10 5,.dif 17 2,.no 0],.split 7 [.no 0,.no 2,.no 7,.no 2,.dif 25 23,.no 2,.no 10,.no 0,.no 8,.no 7,.split 0 [.no 5,.dif 24 10,.no 11,.no 11,.dif 24 10,.dif 6 4,.no 10,.no 0,.no 8,.no 5,.no 11,.no 8,.no 0,.no 10,.dif 6 4,.no 0,.no 5],.dif 12 8,.no 1,.no 2,.no 0,.no 2,.no 17,.no 2,.dif 8 5,.no 1,.no 10,.no 0,.dif 17 10,.no 11,.dif 26 17,.no 23,.split 0 [.no 5,.dif 17 10,.no 11,.no 11,.dif 17 10,.dif 10 3,.no 10,.no 0,.no 8,.no 0,.no 11,.no 8,.no 0,.no 10,.dif 10 3,.no 5,.no 5],.dif 11 4,.no 0,.dif 16 2,.no 1,.no 24,.no 5,.no 5,.dif 10 3,.no 0],.no 2,.no 1,.no 2,.dup 5 0,.split 7 [.no 0,.no 2,.no 7,.no 2,.no 5,.dif 11 4,.no 10,.no 0,.no 8,.no 7,.no 5,.split 0 [.no 5,.dif 17 10,.no 11,.no 11,.dif 17 10,.dif 6 5,.no 10,.no 0,.no 8,.no 5,.no 5,.no 8,.no 0,.no 10,.dif 6 5,.no 11,.no 0],.no 1,.no 2,.no 0,.no 2,.no 17,.no 18,.dif 10 1,.no 1,.no 10,.no 0,.no 1,.dif 25 11,.no 11,.no 2,.dif 12 8,.no 2,.no 0,.dif 12 11,.dif 17 10,.no 24,.split 0 [.no 5,.dif 25 11,.no 11,.no 11,.dif 25 11,.dif 11 3,.no 10,.no 0,.no 8,.no 5,.no 0,.no 8,.no 0,.no 10,.dif 11 3,.no 11,.no 5],.dif 24 17,.dif 6 5,.no 0],.split 7 [.no 0,.no 2,.no 7,.no 2,.dif 10 5,.no 5,.no 10,.no 0,.no 8,.no 7,.split 0 [.no 5,.dif 16 11,.no 11,.no 11,.dif 16 11,.dif 6 4,.no 10,.no 0,.no 8,.no 5,.no 5,.no 8,.no 0,.no 10,.dif 6 4,.no 0,.no 11],.no 5,.no 1,.no 2,.no 0,.no 2,.no 17,.no 18,.dif 11 1,.no 1,.no 10,.no 0,.dif 25 11,.no 1,.dif 16 11,.no 23,.split 0 [.no 5,.dif 25 11,.no 11,.no 11,.dif 25 11,.dif 10 3,.no 10,.no 0,.no 8,.no 0,.no 5,.no 8,.no 0,.no 10,.dif 10 3,.no 5,.no 11],.dif 24 17,.no 0,.dif 6 4,.no 11,.no 2,.dif 12 8,.no 2,.dif 12 10,.no 0]],.no 2,.dup 4 1,.no 4,.dup 4 3,.split 4 [.split 7 [.no 0,.no 4,.no 7,.dif 16 2,.no 12,.dif 16 11,.no 10,.no 0,.no 8,.no 7,.dif 8 1,.split 0 [.no 12,.no 12,.dif 26 17,.no 6,.dif 26 17,.no 8,.no 7,.no 0,.dif 17 3,.no 12,.no 6,.dif 17 3,.no 0,.no 7,.no 8,.no 6,.no 0],.no 1,.no 1,.no 0,.no 4,.no 1,.no 18,.no 1,.no 1,.no 10,.no 0,.no 1,.dif 24 11,.no 6,.no 23,.no 6,.no 4,.no 0,.dif 12 5,.dif 17 4,.no 24,.split 0 [.no 12,.no 12,.dif 16 11,.no 6,.dif 16 11,.no 8,.no 7,.no 0,.dif 12 5,.no 12,.no 0,.dif 12 5,.no 0,.no 7,.no 8,.no 6,.no 6],.dif 26 17,.dif 8 5,.no 0],.dup 5 0,.dup 5 1,.no 1,.no 2,.dup 3 0,.dif 23 4,.no 2,.no 1,.dup 5 1,.dup 5 0,.no 2,.dif 24 5],.split 4 [.split 7 [.no 0,.no 4,.no 7,.dif 17 2,.dif 17 10,.no 12,.no 10,.no 0,.no 8,.no 7,.split 0 [.no 12,.no 12,.dif 25 22,.no 6,.dif 25 22,.no 8,.no 7,.no 0,.dif 16 3,.no 6,.no 12,.dif 16 3,.no 0,.no 7,.no 8,.no 0,.no 6],.dif 8 1,.no 1,.no 1,.no 0,.no 4,.no 17,.no 1,.no 1,.no 1,.no 10,.no 0,.dif 24 11,.no 1,.dif 16 5,.no 23,.split 0 [.no 12,.no 12,.dif 17 10,.no 6,.dif 17 10,.no 8,.no 7,.no 0,.dif 12 4,.no 0,.no 12,.dif 12 4,.no 0,.no 7,.no 8,.no 6,.no 6],.dif 26 17,.no 0,.dif 8 4,.no 6,.no 24,.no 6,.no 4,.dif 12 4,.no 0],.dup 5 0,.dup 5 1,.no 1,.no 2,.dif 22 5,.dup 3 0,.no 2,.no 1,.dup 5 1,.dup 5 0,.dif 24 5,.no 2],.dup 4 3,.no 4,.dup 4 1,.no 2,.split 4 [.split 7 [.no 0,.no 4,.no 7,.dif 12 10,.no 4,.dif 25 11,.no 10,.no 0,.no 8,.no 7,.no 6,.split 0 [.no 12,.no 12,.dif 17 10,.no 6,.dif 17 10,.no 8,.no 7,.no 0,.dif 17 3,.no 6,.no 6,.dif 17 3,.no 0,.no 7,.no 8,.no 12,.no 0],.no 1,.no 1,.no 0,.no 4,.no 17,.no 18,.no 1,.no 1,.no 10,.no 0,.no 6,.dif 16 5,.no 1,.no 1,.dif 8 1,.no 12,.no 0,.dif 11 1,.dif 26 23,.no 24,.split 0 [.no 12,.no 12,.dif 25 11,.no 6,.dif 25 11,.no 8,.no 7,.no 0,.dif 12 5,.no 6,.no 0,.dif 12 5,.no 0,.no 7,.no 8,.no 12,.no 6],.dif 17 10,.dif 17 3,.no 0],.dup 5 0,.dup 5 1,.no 1,.no 2,.no 2,.dif 27 23,.no 2,.no 1,.dup 5 1,.dup 5 0,.dup 3 0,.dif 22 5],.split 4 [.split 7 [.no 0,.no 4,.no 7,.dif 12 11,.dif 25 11,.no 4,.no 10,.no 0,.no 8,.no 7,.split 0 [.no 12,.no 12,.dif 16 11,.no 6,.dif 16 11,.no 8,.no 7,.no 0,.dif 16 3,.no 6,.no 6,.dif 16 3,.no 0,.no 7,.no 8,.no 0,.no 12],.no 6,.no 1,.no 1,.no 0,.no 4,.no 17,.no 18,.no 1,.no 1,.no 10,.no 0,.dif 17 4,.no 6,.dif 26 23,.no 23,.split 0 [.no 12,.no 12,.dif 24 16,.no 6,.dif 24 16,.no 8,.no 7,.no 0,.dif 12 4,.no 0,.no 6,.dif 12 4,.no 0,.no 7,.no 8,.no 6,.no 12],.dif 16 11,.no 0,.dif 16 3,.no 1,.no 1,.dif 8 1,.no 12,.dif 10 1,.no 0],.dup 5 0,.dup 5 1,.no 1,.no 2,.dif 27 23,.no 2,.no 2,.no 1,.dup 5 1,.dup 5 0,.dif 23 4,.dup 3 0]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear3 : check 3 cert3 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert4 : Cert := .split 3 [.no 11,.no 2,.dup 4 1,.no 4,.dup 4 3,.split 4 [.no 12,.dup 5 0,.no 1,.dup 5 2,.no 3,.no 5,.split 1 [.no 3,.dup 5 2,.no 1,.dup 5 0,.no 0,.dif 30 23,.dup 4 3,.no 4,.dup 4 1,.no 2,.dif 24 22,.no 0,.dif 24 11,.no 2,.no 0,.no 11,.no 1,.dup 4 1,.dif 30 11,.no 1,.dif 30 23,.no 12,.dif 6 5,.no 1,.no 2,.dif 24 10,.no 11,.dif 24 22,.no 2,.dif 10 1,.no 1,.dif 24 11,.no 12,.no 0,.dup 5 0,.no 2,.no 0,.no 11,.dif 26 23,.no 4,.no 3,.dup 4 3,.dif 30 23,.no 12,.dif 32 23,.no 3,.dif 8 5,.no 3,.no 11,.dif 24 22,.no 4,.dif 26 22,.no 4,.dif 10 3,.no 12,.no 0,.no 3,.dif 26 23,.dup 5 2,.no 4,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5,.dif 6 5,.dup 5 0,.dif 8 5,.dup 5 2,.no 5,.no 5,.dup 4 1,.dif 10 1,.dup 4 3,.dif 10 3,.no 5,.no 5,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5],.no 3,.dup 5 2,.no 1,.dup 5 0,.no 0,.split 0 [.dif 17 4,.no 12,.dif 16 5,.no 11,.no 0,.dif 32 29,.dif 29 4,.dif 30 29,.dif 29 16,.no 12,.split 15 [.no 0,.no 0,.no 2,.no 3,.dif 11 1,.dup 4 1,.dup 5 2,.no 0,.no 0,.dup 5 2,.no 2,.done,.dif 10 1,.dif 11 1,.no 4,.no 1,.no 0,.no 0,.dif 11 3,.dup 4 3,.dup 5 0,.dup 5 0,.no 4,.no 0,.no 0,.done,.dif 10 3,.dif 11 3,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.dup 5 0,.no 1,.dup 5 2,.no 3,.no 0,.no 0,.no 0,.dif 11 3,.dup 5 0,.dif 11 1,.dup 5 2,.no 0,.no 0,.no 0],.dif 29 16,.dif 30 29,.dif 29 4,.dif 32 29,.split 16 [.no 0,.no 0,.no 1,.dup 4 3,.dup 4 3,.no 1,.dif 10 3,.no 0,.no 0,.no 4,.no 1,.no 4,.no 2,.dup 4 3,.no 3,.dup 4 1,.no 0,.no 0,.dup 4 1,.no 3,.dif 10 1,.no 2,.no 3,.no 0,.no 0,.no 2,.no 4,.dup 4 1,.dup 5 2,.dif 11 1,.dup 5 0,.dif 11 3,.no 0,.no 0,.no 0,.dif 10 1,.done,.dif 10 3,.done,.no 0,.no 0,.no 0,.dup 4 1,.dif 10 1,.dup 4 3,.dif 10 3,.no 0,.no 0,.no 0],.no 11]],.split 4 [.no 12,.dup 5 0,.no 1,.dup 5 2,.no 3,.split 1 [.dup 4 3,.no 4,.dup 4 1,.no 2,.no 0,.dif 30 23,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 24 22,.no 0,.dif 24 10,.no 1,.dif 24 22,.no 12,.no 1,.dif 6 4,.dif 24 11,.no 2,.no 0,.no 11,.dup 4 1,.no 1,.no 1,.dif 24 11,.no 12,.no 0,.no 2,.dup 5 0,.no 2,.dif 30 11,.no 11,.dif 30 23,.dif 11 1,.no 2,.dif 24 22,.no 12,.dif 26 22,.no 3,.no 3,.dif 8 4,.no 0,.no 11,.dif 26 23,.no 4,.dup 4 3,.no 3,.no 12,.no 0,.no 3,.dif 26 23,.no 4,.dup 5 2,.no 11,.dif 30 23,.no 4,.dif 32 23,.dif 11 3,.no 4,.dif 6 4,.dup 5 0,.dif 8 4,.dup 5 2,.no 5,.no 5,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5,.no 1,.no 2,.no 3,.no 4,.no 5,.no 5,.dup 4 1,.dif 11 1,.dup 4 3,.dif 11 3,.no 5,.no 5],.no 5,.no 3,.dup 5 2,.no 1,.dup 5 0,.split 0 [.dif 16 5,.no 12,.dif 17 4,.no 11,.no 0,.dif 29 16,.dif 30 29,.dif 29 4,.dif 32 29,.split 15 [.no 0,.no 0,.no 2,.no 3,.dup 4 1,.dif 10 1,.dup 5 2,.no 0,.no 0,.dup 5 2,.no 2,.dif 11 1,.done,.dif 10 1,.no 4,.no 1,.no 0,.no 0,.dup 4 3,.dif 10 3,.dup 5 0,.dup 5 0,.no 4,.no 0,.no 0,.dif 11 3,.done,.dif 10 3,.dup 5 0,.no 1,.dup 5 2,.no 3,.no 0,.no 0,.no 0,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.dif 10 3,.dup 5 0,.dif 10 1,.dup 5 2,.no 0,.no 0,.no 0],.no 12,.dif 32 29,.dif 29 4,.dif 30 29,.dif 29 16,.no 11,.split 16 [.no 0,.no 0,.no 1,.dup 4 3,.no 1,.dup 4 3,.dif 11 3,.no 0,.no 0,.no 4,.no 1,.no 2,.no 4,.dup 4 3,.no 3,.dup 4 1,.no 0,.no 0,.no 3,.dup 4 1,.dif 11 1,.no 2,.no 3,.no 0,.no 0,.no 4,.no 2,.dup 4 1,.dif 11 1,.done,.dif 11 3,.done,.no 0,.no 0,.no 0,.dup 5 2,.dif 10 1,.dup 5 0,.dif 10 3,.no 0,.no 0,.no 0,.dup 4 1,.dif 11 1,.dup 4 3,.dif 11 3,.no 0,.no 0,.no 0]],.no 0],.dup 4 3,.no 4,.dup 4 1,.no 2,.split 4 [.no 12,.dup 5 0,.no 1,.dup 5 2,.no 3,.no 0,.split 0 [.dif 16 5,.no 12,.dif 17 4,.no 11,.no 0,.dif 31 29,.dif 29 22,.dif 33 29,.dif 29 10,.split 16 [.no 0,.no 0,.no 1,.dup 4 3,.dif 6 5,.done,.dif 6 4,.no 0,.no 0,.no 4,.no 1,.dup 5 0,.dif 6 4,.dup 4 3,.no 3,.dup 4 1,.no 0,.no 0,.dif 8 5,.done,.dif 8 4,.no 2,.no 3,.no 0,.no 0,.dup 5 2,.dif 8 4,.dup 4 1,.no 2,.dup 4 1,.no 4,.dup 4 3,.no 0,.no 0,.no 0,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.dup 4 1,.dif 8 4,.dup 4 3,.dif 6 4,.no 0,.no 0,.no 0],.no 11,.dif 29 10,.dif 33 29,.dif 29 22,.dif 31 29,.no 12,.split 15 [.no 0,.no 0,.no 2,.no 3,.no 1,.no 3,.dup 5 2,.no 0,.no 0,.dup 5 2,.no 2,.no 2,.dup 5 2,.dif 8 5,.no 4,.no 1,.no 0,.no 0,.no 3,.no 1,.dup 5 0,.dup 5 0,.no 4,.no 0,.no 0,.no 4,.dup 5 0,.dif 6 5,.done,.dif 6 5,.done,.dif 8 5,.no 0,.no 0,.no 0,.dif 6 4,.dup 4 3,.dif 8 4,.dup 4 1,.no 0,.no 0,.no 0,.dif 6 5,.dup 5 0,.dif 8 5,.dup 5 2,.no 0,.no 0,.no 0]],.no 3,.dup 5 2,.no 1,.dup 5 0,.no 5,.split 2 [.dup 5 0,.no 2,.no 1,.dup 4 1,.dup 5 2,.no 4,.no 3,.dup 4 3,.no 0,.dif 24 22,.dif 30 23,.no 0,.no 11,.no 12,.no 0,.dif 30 23,.no 2,.no 1,.dif 26 23,.dif 32 23,.no 1,.dif 11 3,.dup 4 1,.no 1,.dif 24 22,.no 0,.no 11,.no 12,.dif 26 22,.dif 26 23,.no 2,.no 1,.no 2,.dup 5 0,.dif 8 4,.no 2,.no 4,.no 3,.dif 24 11,.dif 30 11,.no 11,.no 12,.no 0,.dif 30 23,.no 3,.dif 11 1,.dup 4 3,.no 3,.dif 24 10,.dif 24 11,.no 4,.no 3,.dif 24 22,.no 0,.no 11,.no 12,.no 4,.dup 5 2,.dif 6 4,.no 4,.no 4,.dup 5 2,.no 3,.dif 11 1,.no 2,.dup 5 0,.no 1,.dif 11 3,.no 5,.no 5,.no 5,.no 5,.dif 6 4,.no 4,.dup 4 3,.no 3,.dif 8 4,.no 2,.dup 4 1,.no 1,.no 5,.no 5,.no 5,.no 5]],.split 4 [.no 12,.dup 5 0,.no 1,.dup 5 2,.no 3,.split 0 [.dif 17 4,.no 12,.dif 16 5,.no 11,.no 0,.dif 29 10,.dif 33 29,.dif 29 22,.dif 31 29,.no 11,.split 16 [.no 0,.no 0,.no 1,.dup 4 3,.done,.dif 6 4,.dif 6 5,.no 0,.no 0,.no 4,.no 1,.dif 6 5,.dup 5 0,.dup 4 3,.no 3,.dup 4 1,.no 0,.no 0,.done,.dif 8 4,.dif 8 5,.no 2,.no 3,.no 0,.no 0,.dif 8 5,.dup 5 2,.dup 4 1,.no 4,.no 3,.no 2,.no 1,.no 0,.no 0,.no 0,.no 2,.dup 4 1,.no 4,.dup 4 3,.no 0,.no 0,.no 0,.dup 4 1,.dif 8 5,.dup 4 3,.dif 6 5,.no 0,.no 0,.no 0],.dif 31 29,.dif 29 22,.dif 33 29,.dif 29 10,.split 15 [.no 0,.no 0,.no 2,.no 3,.no 3,.no 1,.dup 5 2,.no 0,.no 0,.dup 5 2,.no 2,.dup 5 2,.no 2,.dif 8 4,.no 4,.no 1,.no 0,.no 0,.no 1,.no 3,.dup 5 0,.dup 5 0,.no 4,.no 0,.no 0,.dup 5 0,.no 4,.dif 6 4,.dif 6 5,.dup 4 3,.dif 8 5,.dup 4 1,.no 0,.no 0,.no 0,.done,.dif 6 4,.done,.dif 8 4,.no 0,.no 0,.no 0,.dif 6 4,.dup 5 0,.dif 8 4,.dup 5 2,.no 0,.no 0,.no 0],.no 12],.no 0,.no 3,.dup 5 2,.no 1,.dup 5 0,.split 2 [.no 2,.dup 5 0,.dup 4 1,.no 1,.no 4,.dup 5 2,.dup 4 3,.no 3,.no 0,.dif 24 22,.dif 30 23,.no 0,.no 12,.no 11,.dif 24 22,.no 0,.no 1,.no 2,.dif 26 22,.dif 26 23,.no 1,.dup 4 1,.dif 10 3,.no 1,.no 0,.dif 30 23,.no 12,.no 11,.dif 26 23,.dif 32 23,.no 1,.no 2,.no 2,.dif 8 5,.dup 5 0,.no 2,.no 3,.no 4,.dif 24 10,.dif 24 11,.no 12,.no 11,.dif 24 22,.no 0,.no 3,.dup 4 3,.dif 10 1,.no 3,.dif 24 11,.dif 30 11,.no 3,.no 4,.no 0,.dif 30 23,.no 12,.no 11,.no 4,.dif 6 5,.dup 5 2,.no 4,.dup 5 2,.no 4,.dif 10 1,.no 3,.dup 5 0,.no 2,.dif 10 3,.no 1,.no 5,.no 5,.no 5,.no 5,.no 4,.dif 6 5,.no 3,.dup 4 3,.no 2,.dif 8 5,.no 1,.dup 4 1,.no 5,.no 5,.no 5,.no 5],.no 5]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear4 : check 4 cert4 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert5 : Cert := .split 3 [.split 4 [.dup 2 1,.no 1,.no 1,.dup 5 2,.no 3,.split 8 [.no 0,.no 9,.no 8,.no 7,.dif 6 3,.split 0 [.no 11,.no 5,.dif 27 23,.no 11,.dif 27 23,.no 8,.no 7,.dif 17 2,.no 0,.no 11,.no 5,.no 0,.dif 17 2,.no 7,.no 8,.no 5,.no 0],.no 3,.no 0,.dif 16 3,.no 8,.no 11,.dif 22 5,.no 1,.no 1,.no 0,.no 9,.no 1,.dif 24 11,.no 1,.no 1,.no 3,.no 0,.no 1,.no 18,.no 23,.no 5,.no 3,.no 5,.no 0,.dif 12 11,.no 24,.dif 17 4,.dif 27 23,.split 0 [.no 11,.no 5,.dif 22 5,.no 11,.dif 22 5,.no 8,.no 7,.dif 12 11,.no 0,.no 11,.no 0,.no 0,.dif 12 11,.no 7,.no 8,.no 5,.no 5],.dif 11 3,.no 0],.split 8 [.no 0,.no 9,.no 8,.no 7,.split 0 [.no 11,.no 5,.dif 24 16,.no 11,.dif 24 16,.no 8,.no 7,.dif 16 2,.no 0,.no 5,.no 11,.no 0,.dif 16 2,.no 7,.no 8,.no 0,.no 5],.dif 6 3,.no 3,.no 0,.dif 17 3,.no 8,.dif 23 4,.no 11,.no 1,.no 1,.no 0,.no 9,.dif 24 11,.no 1,.no 1,.no 1,.no 3,.no 0,.no 17,.no 1,.no 23,.dif 16 5,.dif 27 23,.split 0 [.no 11,.no 5,.dif 23 4,.no 11,.dif 23 4,.no 8,.no 7,.dif 12 10,.no 0,.no 0,.no 11,.no 0,.dif 12 10,.no 7,.no 8,.no 5,.no 5],.no 0,.dif 10 3,.no 24,.no 5,.no 3,.no 5,.dif 12 10,.no 0],.no 3,.dup 5 2,.no 1,.no 1,.split 8 [.no 0,.no 9,.no 8,.no 7,.no 5,.split 0 [.no 11,.no 5,.dif 23 4,.no 11,.dif 23 4,.no 8,.no 7,.dif 17 2,.no 0,.no 5,.no 5,.no 0,.dif 17 2,.no 7,.no 8,.no 11,.no 0],.no 3,.no 0,.dif 12 4,.no 8,.no 3,.dif 24 5,.no 1,.no 1,.no 0,.no 9,.no 5,.dif 16 5,.no 1,.no 1,.no 3,.no 0,.no 17,.no 18,.no 1,.no 1,.no 11,.dif 6 3,.no 0,.dif 6 5,.no 24,.dif 26 23,.dif 23 4,.split 0 [.no 11,.no 5,.dif 24 5,.no 11,.dif 24 5,.no 8,.no 7,.dif 12 11,.no 0,.no 5,.no 0,.no 0,.dif 12 11,.no 7,.no 8,.no 11,.no 5],.dif 17 2,.no 0],.split 8 [.no 0,.no 9,.no 8,.no 7,.split 0 [.no 11,.no 5,.dif 22 5,.no 11,.dif 22 5,.no 8,.no 7,.dif 16 2,.no 0,.no 5,.no 5,.no 0,.dif 16 2,.no 7,.no 8,.no 0,.no 11],.no 5,.no 3,.no 0,.dif 12 5,.no 8,.dif 24 5,.no 3,.no 1,.no 1,.no 0,.no 9,.dif 17 4,.no 5,.no 1,.no 1,.no 3,.no 0,.no 17,.no 18,.no 23,.dif 26 23,.dif 22 5,.split 0 [.no 11,.no 5,.dif 24 5,.no 11,.dif 24 5,.no 8,.no 7,.dif 12 10,.no 0,.no 0,.no 5,.no 0,.dif 12 10,.no 7,.no 8,.no 5,.no 11],.no 0,.dif 16 2,.no 1,.no 1,.no 11,.dif 6 3,.dif 6 4,.no 0]],.dup 4 0,.dup 4 1,.no 1,.no 2,.split 4 [.split 8 [.no 0,.no 9,.no 8,.no 7,.dif 12 3,.split 0 [.no 6,.no 12,.no 12,.dif 27 23,.dif 27 23,.no 9,.dif 11 1,.no 7,.no 0,.no 12,.no 6,.no 0,.no 7,.dif 11 1,.no 9,.no 6,.no 0],.no 1,.no 0,.no 1,.no 8,.no 1,.dif 24 17,.no 2,.dif 10 3,.no 0,.no 9,.no 12,.dif 22 5,.no 1,.no 2,.no 1,.no 0,.no 1,.no 18,.no 23,.no 2,.no 6,.no 6,.no 0,.dif 8 5,.no 24,.dif 27 23,.dif 11 4,.split 0 [.no 6,.no 12,.no 12,.dif 22 5,.dif 22 5,.no 9,.dif 8 5,.no 7,.no 0,.no 12,.no 0,.no 0,.no 7,.dif 8 5,.no 9,.no 6,.no 6],.dif 17 3,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.dup 2 1,.dif 16 11,.no 3,.dup 5 2,.no 1,.dup 5 0,.no 1,.dif 26 17],.split 4 [.split 8 [.no 0,.no 9,.no 8,.no 7,.split 0 [.no 6,.no 12,.no 12,.dif 24 10,.dif 24 10,.no 9,.dif 10 1,.no 7,.no 0,.no 6,.no 12,.no 0,.no 7,.dif 10 1,.no 9,.no 0,.no 6],.dif 12 3,.no 1,.no 0,.no 1,.no 8,.dif 24 17,.no 1,.no 2,.dif 11 3,.no 0,.no 9,.dif 23 4,.no 12,.no 1,.no 2,.no 1,.no 0,.no 17,.no 1,.no 23,.dif 27 23,.dif 10 5,.split 0 [.no 6,.no 12,.no 12,.dif 23 4,.dif 23 4,.no 9,.dif 8 4,.no 7,.no 0,.no 0,.no 12,.no 0,.no 7,.dif 8 4,.no 9,.no 6,.no 6],.no 0,.dif 16 3,.no 24,.no 2,.no 6,.no 6,.dif 8 4,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.dif 17 10,.dup 2 1,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 26 17,.no 1],.no 2,.no 1,.dup 4 1,.dup 4 0,.split 4 [.split 8 [.no 0,.no 9,.no 8,.no 7,.no 6,.split 0 [.no 6,.no 12,.no 12,.dif 23 4,.dif 23 4,.no 9,.dif 11 1,.no 7,.no 0,.no 6,.no 6,.no 0,.no 7,.dif 11 1,.no 9,.no 12,.no 0],.no 1,.no 0,.no 1,.no 8,.no 6,.dif 10 5,.no 2,.dif 6 4,.no 0,.no 9,.no 2,.dif 24 5,.no 1,.no 2,.no 1,.no 0,.no 17,.no 18,.no 1,.no 12,.no 1,.dif 12 3,.no 0,.dif 12 5,.no 24,.dif 23 4,.dif 25 23,.split 0 [.no 6,.no 12,.no 12,.dif 24 5,.dif 24 5,.no 9,.dif 8 5,.no 7,.no 0,.no 6,.no 0,.no 0,.no 7,.dif 8 5,.no 9,.no 12,.no 6],.dif 11 1,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.no 1,.dif 25 11,.no 3,.dup 5 2,.no 1,.dup 5 0,.dup 2 1,.dif 17 10],.split 4 [.split 8 [.no 0,.no 9,.no 8,.no 7,.split 0 [.no 6,.no 12,.no 12,.dif 22 5,.dif 22 5,.no 9,.dif 10 1,.no 7,.no 0,.no 6,.no 6,.no 0,.no 7,.dif 10 1,.no 9,.no 0,.no 12],.no 6,.no 1,.no 0,.no 1,.no 8,.dif 11 4,.no 6,.no 2,.dif 6 5,.no 0,.no 9,.dif 24 5,.no 2,.no 1,.no 2,.no 1,.no 0,.no 17,.no 18,.no 23,.dif 22 5,.dif 25 23,.split 0 [.no 6,.no 12,.no 12,.dif 24 5,.dif 24 5,.no 9,.dif 8 4,.no 7,.no 0,.no 0,.no 6,.no 0,.no 7,.dif 8 4,.no 9,.no 6,.no 12],.no 0,.dif 10 1,.no 1,.no 12,.no 1,.dif 12 3,.dif 12 4,.no 0],.dup 5 0,.no 1,.dup 5 2,.no 3,.dif 25 11,.no 1,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 16 11,.dup 2 1]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear5 : check 5 cert5 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert6 : Cert := .split 3 [.split 4 [.dup 2 1,.no 2,.dup 4 1,.no 3,.no 3,.split 5 [.no 4,.dup 5 0,.dup 5 1,.no 1,.no 2,.no 9,.dif 23 4,.no 2,.no 1,.dup 5 1,.dup 5 0,.no 2,.dif 24 5],.split 5 [.no 4,.dup 5 0,.dup 5 1,.no 1,.no 2,.dif 22 5,.no 9,.no 2,.no 1,.dup 5 1,.dup 5 0,.dif 24 5,.no 2],.no 3,.no 3,.dup 4 1,.no 2,.split 5 [.no 4,.dup 5 0,.dup 5 1,.no 1,.no 2,.no 2,.dif 27 23,.no 2,.no 1,.dup 5 1,.dup 5 0,.no 9,.dif 22 5],.split 5 [.no 4,.dup 5 0,.dup 5 1,.no 1,.no 2,.dif 27 23,.no 2,.no 2,.no 1,.dup 5 1,.dup 5 0,.dif 23 4,.no 9]],.no 3,.no 16,.dup 3 2,.split 4 [.no 2,.no 2,.dup 4 1,.no 2,.dup 2 1,.dif 16 2,.dif 17 2,.dup 2 1,.no 2,.dup 4 1,.no 2,.dif 12 10,.dif 12 11],.split 4 [.split 5 [.no 9,.dup 5 0,.no 2,.no 1,.no 2,.no 2,.dif 25 23,.no 2,.no 1,.no 2,.dup 5 0,.no 5,.dif 10 5],.no 2,.dup 4 1,.no 16,.dif 10 1,.dup 2 1,.dif 17 10,.dif 10 1,.no 16,.dup 4 1,.no 2,.no 16,.dif 25 11],.split 4 [.split 5 [.no 9,.dup 5 0,.no 2,.no 1,.no 2,.dif 25 23,.no 2,.no 2,.no 1,.no 2,.dup 5 0,.dif 11 4,.no 5],.no 2,.dup 4 1,.no 16,.dif 11 1,.dif 16 11,.dup 2 1,.dif 11 1,.no 16,.dup 4 1,.no 2,.dif 25 11,.no 16],.split 4 [.no 2,.no 2,.dup 4 1,.no 2,.dup 2 1,.dif 16 2,.dif 17 2,.dup 2 1,.no 2,.dup 4 1,.no 2,.dif 12 10,.dif 12 11],.dup 3 2,.no 16,.no 3,.split 4 [.split 5 [.no 9,.dup 5 0,.no 2,.no 1,.no 2,.no 5,.dif 11 4,.no 2,.no 1,.no 2,.dup 5 0,.no 2,.dif 24 17],.no 2,.dup 4 1,.no 16,.dif 8 4,.no 16,.dif 26 17,.dif 8 4,.no 16,.dup 4 1,.no 2,.dup 2 1,.dif 16 11],.split 4 [.split 5 [.no 9,.dup 5 0,.no 2,.no 1,.no 2,.dif 10 5,.no 5,.no 2,.no 1,.no 2,.dup 5 0,.dif 24 17,.no 2],.no 2,.dup 4 1,.no 16,.dif 8 5,.dif 26 17,.no 16,.dif 8 5,.no 16,.dup 4 1,.no 2,.dif 17 10,.dup 2 1]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear6 : check 6 cert6 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert7 : Cert := .split 3 [.split 4 [.dup 2 1,.no 2,.dup 4 1,.no 3,.no 3,.split 5 [.no 8,.dup 5 0,.no 1,.no 3,.no 3,.no 3,.dif 26 23,.no 3,.no 3,.no 1,.dup 5 0,.no 4,.dif 16 5],.split 5 [.no 8,.dup 5 0,.no 1,.no 3,.no 3,.dif 26 23,.no 3,.no 3,.no 3,.no 1,.dup 5 0,.dif 17 4,.no 4],.no 3,.no 3,.dup 4 1,.no 2,.split 5 [.no 8,.dup 5 0,.no 1,.no 3,.no 3,.no 4,.dif 17 4,.no 3,.no 3,.no 1,.dup 5 0,.no 3,.dif 24 11],.split 5 [.no 8,.dup 5 0,.no 1,.no 3,.no 3,.dif 16 5,.no 4,.no 3,.no 3,.no 1,.dup 5 0,.dif 24 11,.no 3]],.no 3,.no 16,.dup 3 2,.split 4 [.no 2,.no 2,.dup 4 1,.no 2,.dup 2 1,.dif 16 2,.dif 17 2,.dup 2 1,.no 2,.dup 4 1,.no 2,.dif 12 10,.dif 12 11],.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dup 5 2,.no 3,.no 8,.dif 23 4,.no 3,.dup 5 2,.no 1,.dup 5 0,.no 3,.dif 24 5],.no 2,.dup 4 1,.no 16,.dif 10 1,.dup 2 1,.dif 17 10,.dif 10 1,.no 16,.dup 4 1,.no 2,.no 16,.dif 25 11],.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dup 5 2,.no 3,.dif 22 5,.no 8,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 24 5,.no 3],.no 2,.dup 4 1,.no 16,.dif 11 1,.dif 16 11,.dup 2 1,.dif 11 1,.no 16,.dup 4 1,.no 2,.dif 25 11,.no 16],.split 4 [.no 2,.no 2,.dup 4 1,.no 2,.dup 2 1,.dif 16 2,.dif 17 2,.dup 2 1,.no 2,.dup 4 1,.no 2,.dif 12 10,.dif 12 11],.dup 3 2,.no 16,.no 3,.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dup 5 2,.no 3,.no 3,.dif 27 23,.no 3,.dup 5 2,.no 1,.dup 5 0,.no 8,.dif 22 5],.no 2,.dup 4 1,.no 16,.dif 8 4,.no 16,.dif 26 17,.dif 8 4,.no 16,.dup 4 1,.no 2,.dup 2 1,.dif 16 11],.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dup 5 2,.no 3,.dif 27 23,.no 3,.no 3,.dup 5 2,.no 1,.dup 5 0,.dif 23 4,.no 8],.no 2,.dup 4 1,.no 16,.dif 8 5,.dif 26 17,.no 16,.dif 8 5,.no 16,.dup 4 1,.no 2,.dif 17 10,.dup 2 1]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear7 : check 7 cert7 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert8 : Cert := .no 8
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear8 : check 8 cert8 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert9 : Cert := .no 9
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear9 : check 9 cert9 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert10 : Cert := .no 7
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear10 : check 10 cert10 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert11 : Cert := .split 3 [.split 4 [.no 7,.no 2,.dup 4 1,.no 3,.no 3,.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.no 3,.dif 26 23,.no 3,.no 3,.no 1,.dup 5 0,.no 4,.dif 16 5],.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.dif 26 23,.no 3,.no 3,.no 3,.no 1,.dup 5 0,.dif 17 4,.no 4],.no 3,.no 3,.dup 4 1,.no 2,.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.no 4,.dif 17 4,.no 3,.no 3,.no 1,.dup 5 0,.no 3,.dif 24 11],.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.dif 16 5,.no 4,.no 3,.no 3,.no 1,.dup 5 0,.dif 24 11,.no 3]],.no 15,.no 3,.split 4 [.no 11,.no 2,.no 3,.no 3,.dup 4 2,.dif 16 8,.dif 17 8,.dup 4 2,.no 3,.no 3,.no 2,.dif 13 10,.dif 13 11],.dup 3 2,.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dif 6 4,.no 15,.dup 2 0,.dif 23 4,.no 15,.dif 6 4,.no 1,.dup 5 0,.no 15,.dif 24 5],.no 2,.dup 4 1,.no 3,.dup 4 2,.no 7,.dif 17 10,.dup 4 2,.no 3,.dup 4 1,.no 2,.no 3,.dif 25 11],.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dif 6 5,.no 15,.dif 22 5,.dup 2 0,.no 15,.dif 6 5,.no 1,.dup 5 0,.dif 24 5,.no 15],.no 2,.dup 4 1,.no 3,.dup 4 2,.dif 16 11,.no 7,.dup 4 2,.no 3,.dup 4 1,.no 2,.dif 25 11,.no 3],.dup 3 2,.split 4 [.no 11,.no 2,.no 3,.no 3,.dup 4 2,.dif 16 8,.dif 17 8,.dup 4 2,.no 3,.no 3,.no 2,.dif 13 10,.dif 13 11],.no 3,.no 15,.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dif 10 3,.no 15,.no 15,.dif 27 23,.no 15,.dif 10 3,.no 1,.dup 5 0,.dup 2 0,.dif 22 5],.no 2,.dup 4 1,.no 3,.dup 4 2,.no 3,.dif 26 17,.dup 4 2,.no 3,.dup 4 1,.no 2,.no 7,.dif 16 11],.split 4 [.split 5 [.no 5,.dup 5 0,.no 1,.dif 11 3,.no 15,.dif 27 23,.no 15,.no 15,.dif 11 3,.no 1,.dup 5 0,.dif 23 4,.dup 2 0],.no 2,.dup 4 1,.no 3,.dup 4 2,.dif 26 17,.no 3,.dup 4 2,.no 3,.dup 4 1,.no 2,.dif 17 10,.no 7]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear11 : check 11 cert11 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert12 : Cert := .split 3 [.split 4 [.no 4,.dup 4 0,.dup 4 1,.no 1,.no 2,.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.no 9,.dif 16 11,.no 3,.no 3,.no 1,.dup 5 0,.no 1,.dif 26 17],.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.dif 17 10,.no 9,.no 3,.no 3,.no 1,.dup 5 0,.dif 26 17,.no 1],.no 2,.no 1,.dup 4 1,.dup 4 0,.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.no 1,.dif 25 11,.no 3,.no 3,.no 1,.dup 5 0,.no 9,.dif 17 10],.split 5 [.dup 2 0,.dup 5 0,.no 1,.no 3,.no 3,.dif 25 11,.no 1,.no 3,.no 3,.no 1,.dup 5 0,.dif 16 11,.no 9]],.no 15,.no 3,.split 4 [.split 5 [.no 0,.no 0,.no 0,.no 0,.no 0,.dif 16 3,.dif 17 3,.no 0,.no 0,.no 0,.no 0,.dif 12 4,.dif 12 5],.no 1,.dup 4 1,.no 1,.no 2,.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.no 0,.dif 16 11,.no 1,.dup 2 0,.no 1,.dup 5 0,.no 1,.dif 12 5],.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.dif 16 3,.no 0,.no 1,.dup 2 0,.no 1,.dup 5 0,.dif 12 4,.no 1],.no 2,.no 1,.dup 4 1,.no 1,.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.no 1,.dif 17 3,.no 1,.dup 2 0,.no 1,.dup 5 0,.no 0,.dif 12 5],.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.dif 16 3,.no 1,.no 1,.dup 2 0,.no 1,.dup 5 0,.dif 12 4,.no 0]],.dup 3 2,.split 4 [.split 5 [.no 9,.no 0,.no 0,.no 11,.no 15,.dup 2 0,.dif 23 4,.no 15,.no 11,.no 0,.no 0,.no 15,.dif 24 5],.dup 4 0,.dup 4 1,.no 1,.no 2,.no 4,.split 5 [.dif 24 17,.dup 5 0,.no 1,.dif 6 4,.no 15,.dup 2 0,.no 9,.no 15,.dif 6 4,.no 1,.dup 5 0,.no 15,.no 1],.no 2,.no 1,.dup 4 1,.dup 4 0,.split 5 [.no 6,.no 10,.no 1,.no 0,.no 2,.no 1,.dif 23 4,.no 2,.no 0,.no 1,.no 10,.no 2,.dif 17 10],.split 5 [.dif 11 4,.dup 5 0,.no 1,.dif 6 4,.no 15,.dup 2 0,.no 1,.no 15,.dif 6 4,.no 1,.dup 5 0,.no 15,.no 9]],.split 4 [.split 5 [.no 9,.no 0,.no 0,.no 11,.no 15,.dif 22 5,.dup 2 0,.no 15,.no 11,.no 0,.no 0,.dif 24 5,.no 15],.dup 4 0,.dup 4 1,.no 1,.no 2,.split 5 [.dif 24 17,.dup 5 0,.no 1,.dif 6 5,.no 15,.no 9,.dup 2 0,.no 15,.dif 6 5,.no 1,.dup 5 0,.no 1,.no 15],.no 4,.no 2,.no 1,.dup 4 1,.dup 4 0,.split 5 [.dif 10 5,.dup 5 0,.no 1,.dif 6 5,.no 15,.no 1,.dup 2 0,.no 15,.dif 6 5,.no 1,.dup 5 0,.no 9,.no 15],.split 5 [.no 6,.no 10,.no 1,.no 0,.no 2,.dif 22 5,.no 1,.no 2,.no 0,.no 1,.no 10,.dif 16 11,.no 2]],.dup 3 2,.split 4 [.split 5 [.no 0,.no 0,.no 0,.no 0,.no 0,.dif 16 3,.dif 17 3,.no 0,.no 0,.no 0,.no 0,.dif 12 4,.dif 12 5],.no 1,.dup 4 1,.no 1,.no 2,.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.no 0,.dif 16 11,.no 1,.dup 2 0,.no 1,.dup 5 0,.no 1,.dif 12 5],.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.dif 16 3,.no 0,.no 1,.dup 2 0,.no 1,.dup 5 0,.dif 12 4,.no 1],.no 2,.no 1,.dup 4 1,.no 1,.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.no 1,.dif 17 3,.no 1,.dup 2 0,.no 1,.dup 5 0,.no 0,.dif 12 5],.split 5 [.no 1,.dup 5 0,.no 1,.dup 2 0,.no 1,.dif 16 3,.no 1,.no 1,.dup 2 0,.no 1,.dup 5 0,.dif 12 4,.no 0]],.no 3,.no 15,.split 4 [.split 5 [.no 9,.no 0,.no 0,.no 11,.no 15,.no 15,.dif 27 23,.no 15,.no 11,.no 0,.no 0,.dup 2 0,.dif 22 5],.dup 4 0,.dup 4 1,.no 1,.no 2,.split 5 [.no 6,.no 10,.no 1,.no 0,.no 2,.no 2,.dif 16 11,.no 2,.no 0,.no 1,.no 10,.no 1,.dif 22 5],.split 5 [.dif 10 5,.dup 5 0,.no 1,.dif 10 3,.no 15,.no 15,.no 9,.no 15,.dif 10 3,.no 1,.dup 5 0,.dup 2 0,.no 1],.no 2,.no 1,.dup 4 1,.dup 4 0,.no 4,.split 5 [.dif 25 23,.dup 5 0,.no 1,.dif 10 3,.no 15,.no 15,.no 1,.no 15,.dif 10 3,.no 1,.dup 5 0,.dup 2 0,.no 9]],.split 4 [.split 5 [.no 9,.no 0,.no 0,.no 11,.no 15,.dif 27 23,.no 15,.no 15,.no 11,.no 0,.no 0,.dif 23 4,.dup 2 0],.dup 4 0,.dup 4 1,.no 1,.no 2,.split 5 [.dif 11 4,.dup 5 0,.no 1,.dif 11 3,.no 15,.no 9,.no 15,.no 15,.dif 11 3,.no 1,.dup 5 0,.no 1,.dup 2 0],.split 5 [.no 6,.no 10,.no 1,.no 0,.no 2,.dif 17 10,.no 2,.no 2,.no 0,.no 1,.no 10,.dif 23 4,.no 1],.no 2,.no 1,.dup 4 1,.dup 4 0,.split 5 [.dif 25 23,.dup 5 0,.no 1,.dif 11 3,.no 15,.no 1,.no 15,.no 15,.dif 11 3,.no 1,.dup 5 0,.no 9,.dup 2 0],.no 4]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear12 : check 12 cert12 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert13 : Cert := .no 9
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear13 : check 13 cert13 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert14 : Cert := .no 9
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear14 : check 14 cert14 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert15 : Cert := .split 3 [.split 4 [.no 7,.no 14,.no 10,.no 0,.no 0,.split 5 [.no 4,.dup 5 0,.dif 12 4,.no 1,.no 14,.dup 2 0,.dif 23 4,.no 14,.no 1,.dif 12 4,.dup 5 0,.no 14,.dif 24 5],.split 5 [.no 4,.dup 5 0,.dif 12 5,.no 1,.no 14,.dif 22 5,.dup 2 0,.no 14,.no 1,.dif 12 5,.dup 5 0,.dif 24 5,.no 14],.no 0,.no 0,.no 10,.no 14,.split 5 [.no 4,.dup 5 0,.dif 16 3,.no 1,.no 14,.no 14,.dif 27 23,.no 14,.no 1,.dif 16 3,.dup 5 0,.dup 2 0,.dif 22 5],.split 5 [.no 4,.dup 5 0,.dif 17 3,.no 1,.no 14,.dif 27 23,.no 14,.no 14,.no 1,.dif 17 3,.dup 5 0,.dif 23 4,.dup 2 0]],.no 2,.no 3,.dup 3 1,.dup 3 2,.split 4 [.split 5 [.dup 2 0,.dup 5 0,.no 3,.no 1,.no 3,.no 3,.dif 25 23,.no 3,.no 1,.no 3,.dup 5 0,.no 5,.dif 10 5],.no 14,.dif 13 10,.no 3,.dup 4 2,.no 7,.dif 17 10,.dup 4 2,.no 3,.dif 13 10,.no 14,.no 3,.dif 25 11],.split 4 [.split 5 [.dup 2 0,.dup 5 0,.no 3,.no 1,.no 3,.dif 25 23,.no 3,.no 3,.no 1,.no 3,.dup 5 0,.dif 11 4,.no 5],.no 14,.dif 13 11,.no 3,.dup 4 2,.dif 16 11,.no 7,.dup 4 2,.no 3,.dif 13 11,.no 14,.dif 25 11,.no 3],.dup 3 2,.dup 3 1,.no 3,.no 2,.split 4 [.split 5 [.dup 2 0,.dup 5 0,.no 3,.no 1,.no 3,.no 5,.dif 11 4,.no 3,.no 1,.no 3,.dup 5 0,.no 3,.dif 24 17],.no 14,.dif 16 8,.no 3,.dup 4 2,.no 3,.dif 26 17,.dup 4 2,.no 3,.dif 16 8,.no 14,.no 7,.dif 16 11],.split 4 [.split 5 [.dup 2 0,.dup 5 0,.no 3,.no 1,.no 3,.dif 10 5,.no 5,.no 3,.no 1,.no 3,.dup 5 0,.dif 24 17,.no 3],.no 14,.dif 17 8,.no 3,.dup 4 2,.dif 26 17,.no 3,.dup 4 2,.no 3,.dif 17 8,.no 14,.dif 17 10,.no 7]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear15 : check 15 cert15 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert16 : Cert := .no 7
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear16 : check 16 cert16 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert17 : Cert := .no 9
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear17 : check 17 cert17 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert18 : Cert := .split 3 [.split 4 [.dup 2 0,.dup 4 0,.no 3,.no 1,.no 3,.split 5 [.no 4,.dup 5 0,.no 1,.dup 5 1,.no 2,.no 9,.dif 16 11,.no 2,.dup 5 1,.no 1,.dup 5 0,.no 1,.dif 26 17],.split 5 [.no 4,.dup 5 0,.no 1,.dup 5 1,.no 2,.dif 17 10,.no 9,.no 2,.dup 5 1,.no 1,.dup 5 0,.dif 26 17,.no 1],.no 3,.no 1,.no 3,.dup 4 0,.split 5 [.no 4,.dup 5 0,.no 1,.dup 5 1,.no 2,.no 1,.dif 25 11,.no 2,.dup 5 1,.no 1,.dup 5 0,.no 9,.dif 17 10],.split 5 [.no 4,.dup 5 0,.no 1,.dup 5 1,.no 2,.dif 25 11,.no 1,.no 2,.dup 5 1,.no 1,.dup 5 0,.dif 16 11,.no 9]],.no 14,.split 4 [.no 1,.dup 4 0,.dup 2 0,.no 1,.no 1,.dif 10 3,.dif 11 3,.no 1,.no 1,.dup 2 0,.dup 4 0,.dif 6 4,.dif 6 5],.no 3,.dup 3 2,.split 4 [.split 5 [.no 9,.no 1,.no 1,.dup 5 1,.no 2,.no 1,.dif 24 11,.no 2,.dup 5 1,.no 1,.no 1,.no 5,.dif 17 4],.dup 4 0,.dif 12 4,.no 1,.no 14,.dup 2 0,.dif 23 4,.no 14,.no 1,.dif 12 4,.dup 4 0,.no 14,.dif 24 5],.split 4 [.split 5 [.no 9,.no 1,.no 1,.dup 5 1,.no 2,.dif 24 11,.no 1,.no 2,.dup 5 1,.no 1,.no 1,.dif 16 5,.no 5],.dup 4 0,.dif 12 5,.no 1,.no 14,.dif 22 5,.dup 2 0,.no 14,.no 1,.dif 12 5,.dup 4 0,.dif 24 5,.no 14],.dup 3 2,.no 3,.split 4 [.no 1,.dup 4 0,.dup 2 0,.no 1,.no 1,.dif 10 3,.dif 11 3,.no 1,.no 1,.dup 2 0,.dup 4 0,.dif 6 4,.dif 6 5],.no 14,.split 4 [.split 5 [.no 9,.no 1,.no 1,.dup 5 1,.no 2,.no 5,.dif 16 5,.no 2,.dup 5 1,.no 1,.no 1,.no 1,.dif 26 23],.dup 4 0,.dif 16 3,.no 1,.no 14,.no 14,.dif 27 23,.no 14,.no 1,.dif 16 3,.dup 4 0,.dup 2 0,.dif 22 5],.split 4 [.split 5 [.no 9,.no 1,.no 1,.dup 5 1,.no 2,.dif 17 4,.no 5,.no 2,.dup 5 1,.no 1,.no 1,.dif 26 23,.no 1],.dup 4 0,.dif 17 3,.no 1,.no 14,.dif 27 23,.no 14,.no 14,.no 1,.dif 17 3,.dup 4 0,.dif 23 4,.dup 2 0]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear18 : check 18 cert18 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert19 : Cert := .no 10
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear19 : check 19 cert19 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert20 : Cert := .no 0
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear20 : check 20 cert20 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert21 : Cert := .no 8
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear21 : check 21 cert21 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert22 : Cert := .no 7
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear22 : check 22 cert22 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert23 : Cert := .split 3 [.split 4 [.no 4,.split 5 [.no 0,.no 0,.no 0,.no 0,.no 0,.dif 12 10,.dif 12 11,.no 0,.no 0,.no 0,.no 0,.dif 16 2,.dif 17 2],.dup 4 0,.no 13,.no 1,.split 5 [.no 7,.no 10,.no 13,.no 0,.no 0,.dup 1 0,.dif 16 11,.no 0,.no 0,.no 13,.no 10,.no 13,.dif 26 17],.split 5 [.no 7,.no 10,.no 13,.no 0,.no 0,.dif 17 10,.dup 1 0,.no 0,.no 0,.no 13,.no 10,.dif 26 17,.no 13],.no 1,.no 13,.dup 4 0,.split 5 [.no 0,.no 0,.no 0,.no 0,.no 0,.dif 12 10,.dif 12 11,.no 0,.no 0,.no 0,.no 0,.dif 16 2,.dif 17 2],.split 5 [.no 7,.no 10,.no 13,.no 0,.no 0,.no 13,.dif 25 11,.no 0,.no 0,.no 13,.no 10,.dup 1 0,.dif 17 10],.split 5 [.no 7,.no 10,.no 13,.no 0,.no 0,.dif 25 11,.no 13,.no 0,.no 0,.no 13,.no 10,.dif 16 11,.dup 1 0]],.no 2,.no 3,.dup 3 1,.dup 3 2,.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.no 7,.dif 23 4,.no 2,.dup 5 1,.no 1,.no 1,.no 2,.dif 24 5],.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.no 0,.dif 12 11,.no 2,.dup 5 1,.no 2,.dup 1 0,.no 2,.dif 17 2],.dup 4 0,.no 13,.no 1,.no 4,.split 5 [.dif 24 17,.dif 8 5,.no 13,.dup 5 1,.no 2,.no 7,.dup 1 0,.no 2,.dup 5 1,.no 13,.dif 8 5,.no 2,.no 13],.no 1,.no 13,.dup 4 0,.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.no 0,.dif 12 11,.no 2,.dup 5 1,.no 2,.dup 1 0,.no 2,.dif 17 2],.split 5 [.no 6,.no 0,.no 3,.no 11,.no 1,.no 3,.dif 23 4,.no 1,.no 11,.no 3,.no 0,.no 1,.dif 17 10],.split 5 [.dif 11 4,.dif 11 1,.no 13,.dup 5 1,.no 2,.no 7,.no 13,.no 2,.dup 5 1,.no 13,.dif 11 1,.no 2,.dup 1 0]],.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.dif 22 5,.no 7,.no 2,.dup 5 1,.no 1,.no 1,.dif 24 5,.no 2],.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.dif 12 10,.no 0,.no 2,.dup 5 1,.no 2,.dup 1 0,.dif 16 2,.no 2],.dup 4 0,.no 13,.no 1,.split 5 [.dif 24 17,.dif 8 4,.no 13,.dup 5 1,.no 2,.dup 1 0,.no 7,.no 2,.dup 5 1,.no 13,.dif 8 4,.no 13,.no 2],.no 4,.no 1,.no 13,.dup 4 0,.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.dif 12 10,.no 0,.no 2,.dup 5 1,.no 2,.dup 1 0,.dif 16 2,.no 2],.split 5 [.dif 10 5,.dif 10 1,.no 13,.dup 5 1,.no 2,.no 13,.no 7,.no 2,.dup 5 1,.no 13,.dif 10 1,.dup 1 0,.no 2],.split 5 [.no 6,.no 0,.no 3,.no 11,.no 1,.dif 22 5,.no 3,.no 1,.no 11,.no 3,.no 0,.dif 16 11,.no 1]],.dup 3 2,.dup 3 1,.no 3,.no 2,.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.no 2,.dif 27 23,.no 2,.dup 5 1,.no 1,.no 1,.no 7,.dif 22 5],.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.no 2,.dif 12 11,.no 2,.dup 5 1,.no 2,.dup 1 0,.no 0,.dif 17 2],.dup 4 0,.no 13,.no 1,.split 5 [.no 6,.no 0,.no 3,.no 11,.no 1,.no 1,.dif 16 11,.no 1,.no 11,.no 3,.no 0,.no 3,.dif 22 5],.split 5 [.dif 10 5,.dif 8 5,.no 13,.dup 5 1,.no 2,.no 2,.dup 1 0,.no 2,.dup 5 1,.no 13,.dif 8 5,.no 7,.no 13],.no 1,.no 13,.dup 4 0,.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.no 2,.dif 12 11,.no 2,.dup 5 1,.no 2,.dup 1 0,.no 0,.dif 17 2],.no 4,.split 5 [.dif 25 23,.dif 11 1,.no 13,.dup 5 1,.no 2,.no 2,.no 13,.no 2,.dup 5 1,.no 13,.dif 11 1,.no 7,.dup 1 0]],.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.dif 27 23,.no 2,.no 2,.dup 5 1,.no 1,.no 1,.dif 23 4,.no 7],.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.dif 12 10,.no 2,.no 2,.dup 5 1,.no 2,.dup 1 0,.dif 16 2,.no 0],.dup 4 0,.no 13,.no 1,.split 5 [.dif 11 4,.dif 8 4,.no 13,.dup 5 1,.no 2,.dup 1 0,.no 2,.no 2,.dup 5 1,.no 13,.dif 8 4,.no 13,.no 7],.split 5 [.no 6,.no 0,.no 3,.no 11,.no 1,.dif 17 10,.no 1,.no 1,.no 11,.no 3,.no 0,.dif 23 4,.no 3],.no 1,.no 13,.dup 4 0,.split 5 [.no 2,.dup 1 0,.no 2,.dup 5 1,.no 2,.dif 12 10,.no 2,.no 2,.dup 5 1,.no 2,.dup 1 0,.dif 16 2,.no 0],.split 5 [.dif 25 23,.dif 10 1,.no 13,.dup 5 1,.no 2,.no 13,.no 2,.no 2,.dup 5 1,.no 13,.dif 10 1,.dup 1 0,.no 7],.no 4]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear23 : check 23 cert23 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert24 : Cert := .split 3 [.split 4 [.no 8,.no 10,.no 0,.no 13,.no 0,.split 5 [.no 4,.dif 8 4,.no 13,.dup 5 1,.no 2,.dup 1 0,.dif 16 11,.no 2,.dup 5 1,.no 13,.dif 8 4,.no 13,.dif 26 17],.split 5 [.no 4,.dif 8 5,.no 13,.dup 5 1,.no 2,.dif 17 10,.dup 1 0,.no 2,.dup 5 1,.no 13,.dif 8 5,.dif 26 17,.no 13],.no 0,.no 13,.no 0,.no 10,.split 5 [.no 4,.dif 10 1,.no 13,.dup 5 1,.no 2,.no 13,.dif 25 11,.no 2,.dup 5 1,.no 13,.dif 10 1,.dup 1 0,.dif 17 10],.split 5 [.no 4,.dif 11 1,.no 13,.dup 5 1,.no 2,.dif 25 11,.no 13,.no 2,.dup 5 1,.no 13,.dif 11 1,.dif 16 11,.dup 1 0]],.no 1,.dup 3 0,.no 3,.dup 3 2,.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.no 1,.dif 24 11,.no 2,.dup 5 1,.no 1,.no 1,.no 5,.dif 17 4],.dif 18 4,.dup 4 0,.no 13,.no 1,.no 8,.dif 23 4,.no 1,.no 13,.dup 4 0,.dif 18 4,.no 1,.dif 24 5],.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.dif 24 11,.no 1,.no 2,.dup 5 1,.no 1,.no 1,.dif 16 5,.no 5],.dif 18 5,.dup 4 0,.no 13,.no 1,.dif 22 5,.no 8,.no 1,.no 13,.dup 4 0,.dif 18 5,.dif 24 5,.no 1],.dup 3 2,.no 3,.dup 3 0,.no 1,.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.no 5,.dif 16 5,.no 2,.dup 5 1,.no 1,.no 1,.no 1,.dif 26 23],.dif 22 3,.dup 4 0,.no 13,.no 1,.no 1,.dif 27 23,.no 1,.no 13,.dup 4 0,.dif 22 3,.no 8,.dif 22 5],.split 4 [.split 5 [.dup 1 0,.no 1,.no 1,.dup 5 1,.no 2,.dif 17 4,.no 5,.no 2,.dup 5 1,.no 1,.no 1,.dif 26 23,.no 1],.dif 23 3,.dup 4 0,.no 13,.no 1,.dif 27 23,.no 1,.no 1,.no 13,.dup 4 0,.dif 23 3,.dif 23 4,.no 8]]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear24 : check 24 cert24 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert25 : Cert := .no 0
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear25 : check 25 cert25 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert26 : Cert := .no 12
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear26 : check 26 cert26 = true := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
def cert27 : Cert := .no 11
set_option maxRecDepth 6000 in
set_option maxHeartbeats 100000000 in
theorem clear27 : check 27 cert27 = true := by decide +kernel
end Second.Rect

namespace Second.Charts
open Second.Rect
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def triple : List (List F) := [[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,1,-1,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨1,1,-1,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨2,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,2,-1,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨1,0,-1,0,0⟩,⟨1,-1,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,1,-1,0,0⟩,⟨1,-1,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,-1,1,0,0⟩,⟨1,-1,0,0,0⟩]]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def plane : List (List F) := [[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩,⟨0,-2,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-1,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,0,0,0,0⟩,⟨-3,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,0,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨1,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-3,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-5,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-6,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨5,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨4,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-4,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨1,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,3,0,0,0⟩,⟨0,2,0,0,0⟩,⟨0,-3,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,-1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨2,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,3,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,-2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,-1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,2,0,0,0⟩,⟨0,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨4,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-2,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-2,2,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-2,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,4,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,-2,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,2,0,0,0⟩,⟨2,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-3,2,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,0,0,0,0⟩]]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row5_0 : List Nat := [2,3,4,5,6,2,316453,233893,220453,218533,3,150949,137509,135589,4,123685,121765,5,119461,6,9,10,11,12,2,3,4,5,6,316197,404198,321318,307558,233317,238758,224998,219557,211558,217317,16,17,18,316517,2,406118,323238,309478,3,4,5,6,150757,158118,144358,136997,130918,134757,23,24,233957,405734,2,242598,228838,151077,3,160038,146278,4,5,6,123557,119398,121317,30,220517,322854,242214,2,217318,137637,159270,3,134758,123877,4,121318,5,6,119397,218597,309094,228454,216934,2,135717,145510,133990,3,121957,120166,4,119717,5,6,9,10,11,12,9,68069,54629,52709,10,40805,38885,11,36581,12,16,17,18,9,10,11,12,67813,75174,61414,54053,47974,51813,23,24,68133,9,77094,63334,10,11,12,40613,36454,38373,30,54693,76710,9,51814,40933,10,38374,11,12,36453,52773,62950,51430,9,39013,37606,10,36773,11,12,16,17,18,16,27045,25125,17,22821,18,23,24,16,17,18,26789,22630,24549,30,27109,16,24550,17,18,22629,25189,24166,16,22949,17,18,23,24,23,20581,24,30,23,24,20325,20645,23,24,30,30,30]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked5_0 : tested free high row5_0 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row4_0 : List Nat := [2,3,4,5,2,2,18,24,30,0,3,230053,218533,9,4,287653,10,5,11,2,9,10,11,2,2,3,4,5,2,134438,228519,216999,465512,120998,286119,451688,119078,449384,2,16,17,18,465512,2,230057,218537,3,3,4,5,2,230058,310699,310697,218538,379817,133992,23,24,451688,310697,2,287657,4,310698,3,230059,230057,4,5,2,287658,368297,120168,30,449384,379817,368297,2,5,379818,218539,3,218537,368298,4,287657,5,2,117864,2,133992,120168,117864,2,466214,230055,218535,3,452774,287655,4,450854,5,2,9,10,11,2,9,471274,457834,465510,10,444010,451686,11,449382,2,16,17,18,9,10,11,2,470636,309165,230062,456876,218542,133990,23,24,470572,9,228525,310702,10,11,2,443052,287662,120166,30,456748,217005,9,379822,442988,10,368302,11,2,117862,3,230053,218533,9,4,287653,10,5,11,2,16,17,18,16,153775,140332,17,126508,18,23,24,16,17,18,153519,218541,139754,30,153839,16,230061,17,18,126314,140396,310701,16,126636,17,18,23,24,23,112748,24,30,23,24,112490,112812,23,24,30,30,30]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked4_0 : tested prog triple row4_0 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row4_1 : List Nat := [2,3,4,5,6,2,216680,233127,219303,465512,3,150953,137513,2,4,238891,225449,5,211625,6,6,10,11,3,2,3,4,5,6,18,24,30,0,59749,24176,16,45989,17,18,16,17,18,465512,2,225449,211625,6,3,4,5,6,150766,306225,471337,137006,457897,134760,23,24,232807,223209,2,236657,68073,473641,3,31474,10,4,5,6,237613,112498,225001,30,218983,209385,236273,2,54633,460201,31858,3,11,237549,4,112114,5,6,211561,216680,3,150953,137513,2,51816,222697,209257,3,145006,305265,4,131246,5,6,6,10,11,3,6,68073,54633,2,10,236651,223209,11,209385,3,16,17,18,6,10,11,3,67822,308529,473641,54062,460201,51816,23,24,471337,6,112114,4,10,11,3,235693,31858,222697,30,457897,112498,6,5,235629,10,31474,11,3,209257,134760,225001,211561,6,62062,307569,10,48302,11,3,16,17,18,16,27051,59687,17,45863,18,23,24,16,17,18,26413,20337,58727,30,26349,16,19953,17,18,44903,59749,24176,16,45989,17,18,23,24,23,20589,24,30,23,24,20331,20653,23,24,30,30,30]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked4_1 : tested box triple row4_1 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_0 : List Nat := [2,3,4,3,2,2,11,24,9,0,3,23,0,9,4,16,10,3,11,2,9,10,11,2,2,3,4,3,2,243493,137510,2,147109,188199,136742,217000,188197,119461,2,16,3,11,147109,2,218534,243493,3,3,4,3,2,119463,136744,136742,3,188197,119461,23,24,217000,136742,2,137510,4,136744,3,4,218534,4,3,2,137512,379814,218536,9,119461,188197,379814,2,3,3,137512,3,243493,147111,4,137510,3,2,147109,2,119461,218536,147109,2,188197,379814,2,3,243495,218534,4,243493,3,2,9,10,11,2,9,378281,2,230058,10,217001,217003,11,368298,2,16,3,11,9,10,11,2,436268,136745,217001,437034,11,368298,23,24,459305,9,24,218537,10,11,2,460073,379817,218539,9,160554,137513,9,9,437036,10,378281,11,2,230058,3,23,0,9,4,16,10,3,11,2,16,3,11,16,136747,136745,3,437034,11,23,24,16,3,11,137515,460073,379817,9,4,16,10,3,11,2,368300,459305,16,160554,3,11,23,24,23,230060,24,9,23,24,218537,137513,23,24,9,9,9]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_0 : tested (triple[0]?.getD []) plane row3_0 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_1 : List Nat := [2,3,4,2,2,2,159781,157861,2,2,3,224679,18,17,4,24,23,2,0,2,9,10,2,2,2,3,4,2,2,353325,366766,159781,366767,351405,157861,378287,2,2,2,16,17,18,17,2,378288,366767,159781,3,4,2,2,366769,378290,366770,450922,3,366771,23,24,23,366768,2,378287,157861,378289,3,366770,378290,4,2,2,462442,4,378291,2,0,9,10,2,2,9,242027,3,450922,10,4,462442,2,2,2,2,366772,378292,2,2,159781,366773,366771,3,157861,378291,4,2,2,2,9,10,2,2,9,242027,3,450922,10,4,462442,2,2,2,16,17,18,9,10,2,2,366774,378288,378295,366767,159781,366776,23,24,378294,9,366768,366775,10,2,2,378287,157861,378296,2,339577,366778,9,366779,337657,10,378299,2,2,2,353340,366781,366772,9,351420,378292,10,2,2,2,16,17,18,16,378302,378303,17,3,18,23,24,16,17,18,366784,224679,366785,2,366782,16,378306,17,18,408249,366783,366786,16,422317,17,18,23,24,23,4,24,2,23,24,405945,420013,23,24,2,2,2]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_1 : tested (triple[1]?.getD []) plane row3_1 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_2 : List Nat := [2,3,4,5,2,2,18,24,30,0,3,150950,2,5,4,123302,10,5,3,2,5,10,3,2,2,3,4,5,2,17,23,0,30,244459,16,244355,17,18,2,16,17,18,30,2,123302,5,3,3,4,5,2,366788,378309,378310,190151,3,449391,23,24,244355,378310,2,217030,4,378312,3,10,123302,4,5,2,217032,150950,217033,30,18,3,150950,2,5,351431,217029,3,5,228548,4,217030,5,2,477039,2,449391,217033,477039,2,477748,310730,2,3,452789,287690,4,450868,5,2,5,10,3,2,5,217030,2,477039,10,378310,451694,3,449391,2,16,17,18,5,10,3,2,366795,378312,378316,351431,477748,145531,23,24,378309,5,4,287690,10,3,2,217029,310730,120186,30,190151,217032,5,450868,228555,10,217036,3,2,117883,3,150950,2,5,4,123302,10,5,3,2,16,17,18,16,153805,378318,17,3,18,23,24,16,17,18,153165,378319,378320,30,244459,16,244355,17,18,2,366801,217039,16,5,17,18,23,24,23,228561,24,30,23,24,217040,217038,23,24,30,30,30]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_2 : tested (triple[2]?.getD []) plane row3_2 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_3 : List Nat := [2,3,4,2,2,2,18,24,2,0,3,228520,119461,9,4,130981,10,2,2,2,9,10,2,2,2,3,4,2,2,477482,242051,18,17,475242,24,23,2,0,2,16,17,18,17,2,449426,36197,3,3,4,2,2,366803,449428,460946,76719,9,119461,23,24,23,460946,2,47717,4,378323,3,460948,449426,4,2,2,74415,10,130981,2,0,9,10,2,2,9,242024,3,36197,10,4,47717,2,2,2,2,119461,130981,2,2,477747,230089,145519,3,475827,143215,4,2,2,2,9,10,2,2,9,242024,3,36197,10,4,47717,2,2,2,16,17,18,9,10,2,2,449427,449426,460948,36197,3,145519,23,24,460947,9,460946,449428,10,2,2,47717,4,143215,2,408691,243593,9,76719,406771,10,74415,2,2,2,3,228520,119461,9,4,130981,10,2,2,2,16,17,18,16,378325,460949,17,477482,18,23,24,16,17,18,366806,242051,449430,2,366805,16,449431,17,18,139783,449429,460951,16,72903,17,18,23,24,23,475242,24,2,23,24,139399,72519,23,24,2,2,2]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_3 : tested (triple[3]?.getD []) plane row3_3 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_4 : List Nat := [2,3,4,5,2,2,18,24,3,0,3,230054,243493,5,4,123686,10,5,11,2,5,10,11,2,2,3,4,5,2,243493,123686,5,11,144050,286150,451730,119087,36197,2,16,2,18,11,2,23,0,3,3,4,5,2,403433,10,153816,11,2,63333,23,24,451730,153816,2,16,4,161478,3,181977,23,4,5,2,433478,153560,143250,3,36197,2,153560,2,5,18,24,3,0,191465,4,16,5,2,18,2,63333,143250,18,2,477743,310726,3,3,452786,230054,4,243493,5,2,5,10,11,2,5,286150,119087,36197,10,236680,451696,11,449396,2,16,2,18,5,10,11,2,366810,451730,378331,36197,2,145524,23,24,181977,5,433478,153560,10,11,2,235717,218587,143216,3,3,4,5,2,403433,10,153816,11,2,63333,3,230054,243493,5,4,123686,10,5,11,2,16,2,18,16,153816,347717,2,63333,18,23,24,16,2,18,153560,143250,346760,3,243548,16,161478,2,18,477743,191465,4,16,5,2,18,23,24,23,230106,24,3,23,24,310726,181977,23,24,3,3,3]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_4 : tested (triple[4]?.getD []) plane row3_4 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_5 : List Nat := [2,3,4,3,2,2,18,24,30,0,3,150568,3,9,4,144807,10,3,11,2,9,10,11,2,2,3,4,3,2,11,309192,351431,76591,144049,309188,309203,145965,9,2,16,3,18,76591,2,159174,18,3,3,4,3,2,26688,150568,435654,3,9,22831,23,24,309203,435654,2,274345,4,23,3,26454,159174,4,3,2,26432,320425,310739,30,9,9,320425,2,3,0,16,3,18,16,4,274345,3,2,18,2,22831,310739,18,2,30,310728,406727,3,475825,310724,4,477741,3,2,9,10,11,2,9,320477,408376,477048,10,378334,474742,11,422524,2,16,3,18,9,10,11,2,159198,309192,378335,351431,76591,145528,23,24,320425,9,322000,379871,10,11,2,74464,378337,143222,30,2,435654,9,22831,353378,10,379873,11,2,91004,3,150568,3,9,4,144807,10,3,11,2,16,3,18,16,4,274345,3,2,18,23,24,16,3,18,26454,159174,139421,30,358465,16,275920,3,18,354616,435678,310728,16,406727,3,18,23,24,23,408674,24,30,23,24,379870,20704,23,24,30,30,30]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_5 : tested (triple[5]?.getD []) plane row3_5 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_6 : List Nat := [2,3,4,5,2,2,18,24,30,0,3,150568,136744,9,4,3,10,5,11,2,9,10,11,2,2,3,4,5,2,134446,309189,378309,327272,144048,9,451732,130608,449428,2,5,4,18,327272,2,11,10,3,3,4,5,2,23,0,30,23,24,272232,23,24,451732,30,2,264921,4,136744,3,5,11,4,5,2,27158,77145,120212,30,449428,24,77145,2,5,150568,4,3,10,26838,4,264921,5,2,117908,2,272232,120212,117908,2,466222,310725,379845,3,475824,18,4,462384,5,2,9,10,11,2,9,470943,457119,465533,10,327272,474743,11,460919,2,5,4,18,9,10,11,2,264921,2,117908,77145,120212,134013,23,24,378309,9,130608,449428,10,11,2,236494,287715,143223,30,309189,144048,9,451732,236814,10,368355,11,2,129399,3,150568,136744,9,4,3,10,5,11,2,5,4,18,5,3,379845,4,310725,18,23,24,5,4,18,26838,475824,139423,30,27158,5,462384,4,18,125599,77145,2,5,264921,4,18,23,24,23,181518,24,30,23,24,272232,181198,23,24,30,30,30]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_6 : tested (triple[6]?.getD []) plane row3_6 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_7 : List Nat := [2,3,4,5,2,2,18,24,3,0,3,473129,160554,9,4,434732,10,5,9,2,9,10,9,2,2,3,4,5,2,5,309189,190151,63077,144062,309195,474771,90937,408691,2,16,9,18,63077,2,181913,3,3,3,4,5,2,76640,309189,318533,190151,63077,26695,23,24,474771,318533,2,403369,4,403369,3,319694,181913,4,5,2,157022,309210,143253,3,408691,63077,309210,2,5,2,181913,3,3,351458,4,403369,5,2,147242,2,26695,143253,147242,2,147242,310734,3,3,475839,310737,4,477756,5,2,9,10,9,2,9,401811,9,477043,10,401777,474737,9,63077,2,16,9,18,9,10,9,2,153406,401811,318539,9,477043,117881,23,24,23,9,153173,318554,10,9,2,153150,456804,143230,3,0,16,9,18,16,10,347692,9,2,18,3,473129,160554,9,4,434732,10,5,9,2,16,9,18,16,10,347692,9,2,18,23,24,16,9,18,153173,318554,139422,3,402239,16,319697,9,18,407996,429922,473129,16,160554,9,18,23,24,23,181913,24,3,23,24,143266,153186,23,24,3,3,3]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_7 : tested (triple[7]?.getD []) plane row3_7 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_8 : List Nat := [2,3,4,5,2,2,18,24,30,0,3,150569,136745,9,4,18,10,5,11,2,9,10,11,2,2,3,4,5,2,134458,309192,378312,328073,121008,3,451730,119088,449426,2,11,10,18,328073,2,449426,451730,3,3,4,5,2,438022,2,5,435782,4,272259,23,24,451730,5,2,435782,4,378312,3,119088,449426,4,5,2,238800,438022,143255,30,449426,4,438022,2,5,309192,121008,3,451730,239120,4,435782,5,2,129431,2,272259,143255,129431,2,466237,230095,218575,3,452791,272259,4,450871,5,2,9,10,11,2,9,401811,318867,465525,10,9,451698,11,449394,2,11,10,18,9,10,11,2,23,0,30,23,24,264551,23,24,318867,9,11,449394,10,11,2,153877,347802,143234,30,401811,10,9,451698,153557,10,264922,11,2,129410,3,150569,136745,9,4,18,10,5,11,2,11,10,18,11,9,136745,10,150569,18,23,24,11,10,18,153557,4,139809,30,153877,11,5,10,18,126369,347802,2,11,264922,10,18,23,24,23,181521,24,30,23,24,264551,181201,23,24,30,30,30]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_8 : tested (triple[8]?.getD []) plane row3_8 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_9 : List Nat := [2,3,4,5,2,2,11,24,30,0,3,228521,11,9,4,368297,10,5,11,2,9,10,11,2,2,3,4,5,2,145979,309196,477748,76591,144066,230090,474772,119092,3,2,16,2,11,76591,2,309211,2,3,3,4,5,2,230113,120212,430360,22959,2,5,23,24,474772,430360,2,287707,4,309215,3,218595,309211,4,5,2,287711,430360,120212,30,3,2,430360,2,5,76591,474772,3,2,366817,4,287707,5,2,22959,2,5,120212,22959,2,477748,230090,119092,3,452802,287692,4,450875,5,2,9,10,11,2,9,401796,3,477043,10,228521,474738,11,9,2,16,2,11,9,10,11,2,181868,24,23,30,0,30,23,24,401483,9,347738,126556,10,11,2,235738,16,120178,30,477043,474738,9,2,443044,10,112860,11,2,117875,3,228521,11,9,4,368297,10,5,11,2,16,2,11,16,126556,347738,2,9,11,23,24,16,2,11,112860,10,368297,30,430360,16,235738,2,11,5,140452,120178,16,117875,2,11,23,24,23,181868,24,30,23,24,181636,181963,23,24,30,30,30]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_9 : tested (triple[9]?.getD []) plane row3_9 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_10 : List Nat := [2,3,4,5,2,2,18,24,30,0,3,150571,136747,9,4,3,10,5,11,2,9,10,11,2,2,3,4,5,2,327339,153421,153805,217046,144054,327339,309205,130614,378325,2,16,16,18,217046,2,430296,153816,3,3,4,5,2,26710,3,153816,27094,430296,218582,16,24,309205,153816,2,324188,4,5,3,27094,430296,4,5,2,275265,268892,310741,30,378325,430296,268892,2,5,4,26710,3,153816,358145,4,324188,5,2,379861,2,218582,310741,379861,2,272043,429901,430285,3,475830,272043,4,462390,5,2,9,10,11,2,9,318518,401462,465537,10,9,474751,11,460927,2,16,16,18,9,10,11,2,153429,9,140380,153813,126556,134017,16,24,11,9,153813,126556,10,11,2,319039,430296,143231,30,10,153429,9,140380,401919,10,153816,11,2,129407,3,150571,136747,9,4,3,10,5,11,2,16,16,18,16,0,30,16,24,18,16,24,16,16,18,16,429909,264758,30,16,16,430293,16,18,347702,429909,18,16,430293,16,18,16,24,16,346623,24,30,16,24,18,263743,16,24,30,30,30]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_10 : tested (triple[10]?.getD []) plane row3_10 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_11 : List Nat := [2,3,4,5,6,2,285827,219011,232835,327299,3,209432,223256,2,4,2,319640,5,402200,6,6,5,4,3,2,3,4,5,6,18,17,16,0,23,0,16,23,17,18,16,17,18,327299,2,319640,402200,6,3,4,5,6,175064,6,269208,436568,351768,273027,23,17,232835,223256,2,5,402200,255384,3,188888,5,4,5,6,192707,436568,351768,16,219011,209432,4,2,319640,337944,422744,3,4,178883,4,175064,5,6,269208,285827,3,209432,223256,2,259203,337944,255384,3,422744,3,4,188888,5,6,6,5,4,3,6,402200,319640,2,5,2,223256,4,209432,3,16,17,18,6,5,4,3,188888,3,255384,422744,337944,259203,23,17,269208,6,175064,4,5,4,3,178883,422744,337944,16,351768,436568,6,5,192707,5,188888,4,3,255384,273027,351768,269208,6,436568,6,5,175064,4,3,16,17,18,16,18,44931,17,58755,18,23,17,16,17,18,72899,17,58755,16,31427,16,16,17,18,44931,23,0,16,23,17,18,23,17,23,72899,17,16,23,17,18,31427,23,17,16,16,16]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_11 : tested (triple[11]?.getD []) plane row3_11 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_12 : List Nat := [2,3,4,5,6,2,328009,475078,461254,327272,3,274386,357330,2,4,3,11,5,10,6,6,10,11,3,2,3,4,5,6,18,24,30,0,58598,6,5,44838,4,18,5,4,18,327272,2,11,10,6,3,4,5,6,23,0,30,23,24,273000,23,24,474764,461254,2,401563,470939,357330,3,5,10,4,5,6,192727,58598,143259,30,460940,475078,318683,2,457115,274386,4,3,11,72919,4,44838,5,6,129435,328009,3,274386,357330,2,272073,126534,140358,3,352411,18,4,269531,5,6,6,10,11,3,6,470939,457115,2,10,327272,461254,11,475078,3,5,4,18,6,10,11,3,401563,2,357330,318683,274386,272073,23,24,30,6,44838,4,10,11,3,75215,4,126534,30,24,58598,6,5,75535,10,5,11,3,140358,273000,143259,129435,6,62115,6,10,48355,11,3,5,4,18,5,3,140358,4,126534,18,23,24,5,4,18,72919,352411,139404,30,192727,5,269531,4,18,125580,58598,6,5,44838,4,18,23,24,23,181519,24,30,23,24,273000,181199,23,24,30,30,30]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_12 : tested (triple[12]?.getD []) plane row3_12 = true := by decide +kernel
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
def row3_13 : List Nat := [2,3,4,5,6,2,228242,406730,120998,465556,3,237586,4,2,4,357396,120998,5,471384,6,6,10,11,3,2,3,4,5,6,18,24,10,0,59750,188888,5,125478,17,18,5,17,18,465556,2,120998,471384,6,3,4,5,6,357396,5,471384,321364,336166,146324,3,24,77670,11,2,6,211608,17,3,0,10,4,5,6,17,18,190438,10,289674,443090,228242,2,77670,26450,3,3,11,237586,4,2,5,6,211608,228242,3,237586,4,2,51858,360978,24,3,121994,59750,4,188888,5,6,6,10,11,3,6,211608,77670,2,10,254164,11,11,443090,3,5,17,18,6,10,11,3,188888,125478,17,77130,26450,51858,3,24,471384,6,2,4,10,11,3,443090,3,360978,10,336166,18,6,5,24,10,0,11,3,24,146324,190438,211608,6,89108,10,10,254164,11,3,5,17,18,5,321364,336166,17,126538,18,3,24,5,17,18,26450,51858,335626,10,4,5,6,17,18,190438,59750,188888,5,125478,17,18,3,24,3,360978,24,10,3,24,89108,11,3,24,10,10,10]
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 7000 in
theorem checked3_13 : tested (triple[13]?.getD []) plane row3_13 = true := by decide +kernel
end Second.Charts

namespace Second.Rect
open Finset
open scoped Classical
noncomputable section
structure Frame where
  x : ℝ
  y : ℝ
  e : ℝ
  g : ℝ
  a : ℝ
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def atF (p : Frame) (v : F) : ℝ :=
  v.x*p.x + v.y*p.y + v.e*p.e + v.f*p.g + v.a*p.a
variable (p : Frame)
@[simp] theorem at_zero : atF p O = 0 := by simp [atF,O]
@[simp] theorem at_A : atF p A = p.a := by simp [atF,A]
@[simp] theorem at_X : atF p X = p.x := by simp [atF,X]
@[simp] theorem at_Y : atF p Y = p.y := by simp [atF,Y]
@[simp] theorem at_E : atF p E = p.e := by simp [atF,E]
@[simp] theorem at_G : atF p G = p.g := by simp [atF,G]
@[simp] theorem at_scale (k : ℤ) (v : F) : atF p (scale k v) = k*atF p v := by
  unfold atF scale; push_cast; ring
@[simp] theorem at_add (v w : F) : atF p (v+w) = atF p v + atF p w := by
  change atF p ⟨v.x+w.x,v.y+w.y,v.e+w.e,v.f+w.f,v.a+w.a⟩ = _
  unfold atF; push_cast; ring
@[simp] theorem at_sub (v w : F) : atF p (v-w) = atF p v - atF p w := by
  change atF p ⟨v.x-w.x,v.y-w.y,v.e-w.e,v.f-w.f,v.a-w.a⟩ = _
  unfold atF; push_cast; ring
@[simp] theorem at_neg (v : F) : atF p (-v) = -atF p v := by
  change atF p (scale (-1) v) = _
  simp
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def models (r : System) : Prop := ∀ v, atF p (r v)=0 ↔ atF p v=0
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def injects (vs : List F) : Prop := ∀ u ∈ vs, ∀ v ∈ vs, atF p u = atF p v → u=v
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def meets (d : List F) : Prop := ∃ t ∈ d, atF p t=0
structure Valid (ls : List F) (m K : ℝ) : Prop where
  kn : K ≠ 0
  safe : ∀ v ∈ avoid ls, atF p v ≠ 0
  dist : injects p internal
  uniq : injects p ls
  req : ∀ d ∈ clauses ls, meets p d
  frac : ∀ v ∈ ls, ∃ w ∈ grid, (m+atF p w)*(atF p v+atF p (shift ls)) = K*atF p v
variable {p} {r : System} {ls : List F} {m K : ℝ}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem extension (h : models p r) {u : F} (hu : atF p u = 0) :
    models p (extend r u) := by
  intro v
  unfold extend eliminate
  split
  · exact h v
  next z =>
    have ne : pivot (r u) (r u) ≠ 0 := fun e => z (by simp [e])
    have nz : ((pivot (r u) (r u)):ℝ) ≠ 0 := by exact_mod_cast ne
    simp only [at_sub,at_scale,(h u).mpr hu,mul_zero,sub_zero,mul_eq_zero,nz,false_or]
    exact h v
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem vanish (h : models p r) {v : F} (ok : vanishes r v = true) : atF p v=0 := by
  apply (h v).mp
  rw [show r v = O from of_decide_eq_true ok, at_zero]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem injects.no_collision {vs : List F} (inj : injects p vs) (h : models p r)
    {i j : ℕ} {v w : F} (hi : vs[i]?=some v) (hj : vs[j]?=some w)
    (ok : sameZero r vs i j=true) : False := by
  simp only [sameZero,hi,hj,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at ok
  have eq := vanish h ok.2
  rw [at_sub,sub_eq_zero] at eq
  exact ok.1 (inj _ (List.mem_of_getElem? hi) _ (List.mem_of_getElem? hj) eq)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
def finishSet : List ℤ := [-15,-11,-5,-3,3,5,11,15]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem terminal (H : Valid p ls m K) (h : models p r) (ok : last r ls=true) : False := by
  have hit {v w} (q : forced r v w = true) : atF p v=atF p w := by
    have eq : atF p (v-w)=0 := vanish h q
    rw [at_sub,sub_eq_zero] at eq
    exact eq
  rw [last,Bool.and_eq_true,Bool.and_eq_true] at ok
  have sl : atF p (shift ls) = 2*p.a := by simpa using hit ok.1.1
  have nz : p.a ≠ 0 := by
    intro eq
    exact H.safe (shift ls) (by simp [avoid]) (by rw [sl,eq,mul_zero])
  have get (k : ℤ) (hk : k ∈ ([-16,-12,4] : List ℤ)) :
      ∃ i ∈ finishSet, (m+i*p.a)*(k+2) = K*k := by
    obtain ⟨v,hv,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.2 k hk)
    obtain ⟨w,hw,t⟩ := H.frac _ hv
    obtain ⟨i,hi,f⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.1.2 w hw)
    rw [hit e,hit f,at_scale,at_scale,at_A,sl] at t
    refine ⟨i,hi,mul_right_cancel₀ nz ?_⟩
    linear_combination t
  obtain ⟨i,hi,u⟩ := get (-16) (by decide)
  obtain ⟨j,hj,v⟩ := get (-12) (by decide)
  obtain ⟨k,hk,w⟩ := get 4 (by decide)
  norm_num at u v w
  have eq : 25*((j:ℝ)-i)=3*((i:ℝ)-k) := by
    apply mul_right_cancel₀ nz
    linear_combination -2*u + (5/2)*v + (1/2)*w
  have uniq : ∀ i ∈ finishSet, ∀ j ∈ finishSet, ∀ k ∈ finishSet,
      25*(j-i) = 3*(i-k) → i=j := by decide +kernel
  have ij := uniq i hi j hj k hk (by exact_mod_cast eq)
  subst j
  exact H.kn (by linear_combination (5/4)*u - (7/4)*v)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem joint_seek {α β : Type} {f : α → β → Bool}
    {xs : List α} {ys : List β} (ok : jointly f xs ys = true) {t : α} (ht : t ∈ xs) :
    ∃ c, f t c=true := by
  induction xs generalizing ys with
  | nil => cases ht
  | cons a l ih =>
    cases ys with
    | nil => simp [jointly] at ok
    | cons b r =>
      rw [jointly,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨b,ok.1⟩
      exact ih ok.2 ht
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem closed (H : Valid p ls m K) (n : ℕ) (c : Cert) (h : models p r)
    (ok : verify ls n r c=true) : False := by
  induction n generalizing r c with
  | zero => simp [verify] at ok
  | succ n ih =>
    cases c with
    | no i =>
      rw [verify] at ok
      cases e : (avoid ls)[i]? with
      | none => simp [e] at ok
      | some t =>
        simp only [e,Option.map_some,Option.getD_some] at ok
        exact H.safe t (List.mem_of_getElem? e) (vanish h ok)
    | dif i j =>
      rw [verify] at ok
      split at ok
      · exact H.dist.no_collision h (i:=i) (j:=j) (by assumption) (by assumption) ok
      contradiction
    | dup i j =>
      rw [verify] at ok
      split at ok
      · exact H.uniq.no_collision h (i:=i) (j:=j) (by assumption) (by assumption) ok
      contradiction
    | done => exact terminal H h (by rwa [verify] at ok)
    | split i children =>
      rw [verify] at ok
      cases e : (clauses ls)[i]? with
      | none => simp [e] at ok
      | some d =>
        rw [e] at ok
        obtain ⟨u,um,ue⟩ := H.req d (List.mem_of_getElem? e)
        obtain ⟨k,w⟩ := joint_seek ok um
        exact ih k (extension h ue) w
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
theorem impossible (H : Valid p ls m K) (mem : ls ∈ bank) : False := by
  obtain ⟨i,a,e⟩ := List.mem_iff_getElem.mp mem
  have ev : bank[i]?.getD [] = ls := by rw [List.getElem?_eq_getElem a, e]; rfl
  have size : bank.length = 28 := by decide +kernel
  rw [size] at a
  have proof : ∃ c, check i c=true := by
    interval_cases i
    · exact ⟨cert0,clear0⟩
    · exact ⟨cert1,clear1⟩
    · exact ⟨cert2,clear2⟩
    · exact ⟨cert3,clear3⟩
    · exact ⟨cert4,clear4⟩
    · exact ⟨cert5,clear5⟩
    · exact ⟨cert6,clear6⟩
    · exact ⟨cert7,clear7⟩
    · exact ⟨cert8,clear8⟩
    · exact ⟨cert9,clear9⟩
    · exact ⟨cert10,clear10⟩
    · exact ⟨cert11,clear11⟩
    · exact ⟨cert12,clear12⟩
    · exact ⟨cert13,clear13⟩
    · exact ⟨cert14,clear14⟩
    · exact ⟨cert15,clear15⟩
    · exact ⟨cert16,clear16⟩
    · exact ⟨cert17,clear17⟩
    · exact ⟨cert18,clear18⟩
    · exact ⟨cert19,clear19⟩
    · exact ⟨cert20,clear20⟩
    · exact ⟨cert21,clear21⟩
    · exact ⟨cert22,clear22⟩
    · exact ⟨cert23,clear23⟩
    · exact ⟨cert24,clear24⟩
    · exact ⟨cert25,clear25⟩
    · exact ⟨cert26,clear26⟩
    · exact ⟨cert27,clear27⟩
  obtain ⟨c,ok⟩ := proof
  unfold check at ok
  rw [ev] at ok
  exact closed H 5 c (fun _ => Iff.rfl) ok
end
end Second.Rect
namespace Second.Rect
open Finset
open scoped Classical
noncomputable section
structure Placed (p : Frame) (m : ℝ) (S : Finset ℝ) : Prop where
  at_grid : ∀ z, z ∈ S ↔ ∃ w ∈ grid, m+atF p w=z
  dist : injects p internal
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def Rectangle (S : Finset ℝ) : Prop :=
  ∀ a : ℝ, ∃ p : Frame, ∃ m : ℝ, Placed p m S ∧ a = m+p.a
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def reps (p : Frame) := (repeated.map (atF p)).toFinset
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def site (p : Frame) (m : ℝ) (v : F) := m+atF p v
variable {p : Frame} {S C : Finset ℝ} {m a b L K t : ℝ} {ls : List F}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem mem_dd {us vs : List F} {u v : F} (hu : u ∈ us) (hv : v ∈ vs) :
    u-v ∈ dd us vs :=
  List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.mem (h : Placed p m S) (v : F) (hv : v ∈ grid) :
    m+atF p v ∈ S := (h.at_grid _).mpr ⟨v,hv,rfl⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.separate (h : Placed p m S) :
    site p m E ≠ site p m G := by
  intro e
  have me : E ∈ grid := by decide
  have mg : G ∈ grid := by decide
  have bad : E-G=E-E := h.dist _ (mem_dd me mg) _ (mem_dd me me) (by
    unfold site at e
    rw [at_sub,at_sub,add_left_cancel e])
  exact (by decide : E-G≠E-E) bad
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem rep_frame : ∀ u ∈ grid, ∀ v ∈ grid, ∀ w ∈ grid, ∀ z ∈ grid,
    u-v=w-z → u ≠ v → u ≠ w → u+z=O ∧ u-v ∈ repeated := by decide +kernel
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.equal_edges (h : Placed p m S) {u v w z : ℝ}
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (hz : z ∈ S)
    (eq : u-v=w-z) (uv : u ≠ v) (uw : u ≠ w) : u+z=2*m ∧ u-v ∈ reps p := by
  obtain ⟨i,hi,rfl⟩ := (h.at_grid _).mp hu
  obtain ⟨j,hj,rfl⟩ := (h.at_grid _).mp hv
  obtain ⟨k,hk,rfl⟩ := (h.at_grid _).mp hw
  obtain ⟨l,hl,rfl⟩ := (h.at_grid _).mp hz
  have iz : i-j=k-l := h.dist _ (mem_dd hi hj) _ (mem_dd hk hl) (by
    rw [at_sub,at_sub];linarith)
  obtain ⟨op,r⟩ := rep_frame i hi j hj k hk l hl iz
    (fun e => uv (by rw [e])) (fun e => uw (by rw [e]))
  have opp := congrArg (atF p) op
  rw [at_add,at_zero] at opp
  exact ⟨by linarith,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,r,by rw [at_sub];ring⟩)⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.partner (h : Placed p m S) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S)
    (eq : u+v=2*m) : ∃ w ∈ rect, m+atF p w=u := by
  obtain ⟨i,hi,rfl⟩ := (h.at_grid _).mp hu
  obtain ⟨j,hj,rfl⟩ := (h.at_grid _).mp hv
  have opp : i-(X+Y)=(-X-Y)-j :=
    h.dist _ (mem_dd hi (show X+Y ∈ grid by decide)) _
      (mem_dd (show -X-Y ∈ grid by decide) hj) (by
        simp only [at_sub,at_add,at_neg];linarith)
  have good : ∀ i ∈ grid, ∀ j ∈ grid, i-(X+Y)=(-X-Y)-j → i ∈ rect := by decide +kernel
  exact ⟨i,good _ hi _ hj opp,rfl⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.occs (h : Placed p m S) (nz : t ≠ 0) (two : Twice S t) :
    t ∈ reps p ∧ Pairs.occ S t < 3 := by
  let I := S.filter fun x => x+t ∈ S
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < I.card from two)
  obtain ⟨xs,xt⟩ := mem_filter.mp hx
  have pair {r} (hr : r ∈ I) (rx : x ≠ r) : x+t+r=2*m ∧ t ∈ reps p := by
    obtain ⟨rs,rt⟩ := mem_filter.mp hr
    have z := h.equal_edges xt xs rt rs (by ring)
      (fun e => nz (by linarith)) (fun e => rx (by linarith))
    exact ⟨z.1,by simpa using z.2⟩
  have yes := pair hy ne
  have sub : I ⊆ ({x,y} : Finset ℝ) := by
    intro r hr
    by_cases e : x=r
    · exact mem_insert.mpr (.inl e.symm)
    have yr := pair hr e
    exact mem_insert.mpr (.inr (mem_singleton.mpr (by linarith [yes.1,yr.1])))
  have c := card_le_card sub
  rw [card_pair ne] at c
  exact ⟨yes.2,show I.card < 3 by omega⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.few (h : Placed p m S) (nz : t ≠ 0) :
    Pairs.occ S t < 3 := by
  by_cases many : Twice S t
  · exact (h.occs nz many).2
  exact lt_trans (lt_of_not_ge many : Pairs.occ S t < 2) (by decide)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem reps_count (p : Frame) : (reps p).card ≤ 4 :=
  (List.toFinset_card_le _).trans (by simp [repeated])
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem reps_sum (p : Frame) : (reps p).sum id = 0 := by
  have sym : ∀ x ∈ reps p, -x ∈ reps p := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have r : ∀ u ∈ repeated, -u ∈ repeated := by decide +kernel
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨-u,r _ hu,at_neg p u⟩)
  have inj : Set.InjOn (fun x : ℝ => -x) ↑(reps p) := fun _ _ _ _ e => neg_injective e
  have eq : (reps p).image (fun x => -x)=reps p :=
    eq_of_subset_of_card_le (image_subset_iff.mpr sym)
      (by rw [card_image_iff.mpr inj])
  have sm : (reps p).sum id = -(reps p).sum id := by
    conv => lhs; rw [← eq,sum_image inj]
    exact Finset.sum_neg_distrib (fun x : ℝ => x)
  linarith
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem two_single (p : Frame) (nc : C.card=6) (ln : L ≠ 0)
    (bal : b-a=L+C.sum id) :
    ∃ x ∈ C, ∃ y ∈ C, x ∉ reps p ∧ y ∉ reps p ∧ x ≠ y ∧ x+y ≠ b-a := by
  let T := C \ reps p
  have ub := reps_count p
  have n : 1 < T.card := by
    have least : C ⊆ T ∪ reps p := by
      intro x hx
      by_cases e : x ∈ reps p
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
    have := (card_le_card least).trans (card_union_le ..)
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp n
  have xh := mem_sdiff.mp hx
  have yh := mem_sdiff.mp hy
  by_contra bad
  have every {z} (hz : z ∈ T) (nz : x≠z) : x+z=b-a := by
    have zh := mem_sdiff.mp hz
    exact Classical.byContradiction fun e => bad ⟨x,xh.1,z,zh.1,xh.2,zh.2,nz,e⟩
  have pair := every hy ne
  have sub : C ⊆ insert x (insert y (reps p)) := by
    intro z hz
    by_cases hit : z ∈ reps p
    · exact mem_insert_of_mem (mem_insert_of_mem hit)
    by_cases xx : x=z
    · rw [←xx];exact mem_insert_self ..
    have zy := add_left_cancel ((every (mem_sdiff.mpr ⟨hz,hit⟩) xx).trans pair.symm)
    rw [zy];exact mem_insert_of_mem (mem_insert_self ..)
  have off : x ∉ insert y (reps p) := by simp [ne,xh.2]
  have seteq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem off,card_insert_of_notMem yh.2]
    omega)
  rw [seteq,sum_insert off,sum_insert yh.2,reps_sum,id_eq,id_eq] at bal
  exact ln (by linarith)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.from_pair (h : Placed p m S) (nc : C.card=6) (no : 0 ∉ C)
    (ln : L ≠ 0) (bal : b-a=L+C.sum id)
    (rich : ∀ t ∈ C, 3 ≤ ((insert a S).filter fun z => z+t ∈ insert b S).card) :
    a+b=2*m ∧ ∀ t ∈ C, t ∉ reps p → a+t ∈ S ∧ b-t ∈ S := by
  have both (t) (tc : t ∈ C) (nt : t ∉ reps p) : a+t ∈ S ∧ b-t ∈ S := by
    have nz : t ≠ 0 := fun e => no (e ▸ tc)
    have few : Pairs.occ S t < 2 := lt_of_not_ge fun many => nt (h.occs nz many).1
    exact ((Pairs.contacts (rich _ tc) (h.few nz)).2 few).2
  refine ⟨?_,both⟩
  obtain ⟨x,hx,y,hy,xn,yn,ne,ns⟩ := two_single p nc ln bal
  obtain ⟨xu,xv⟩ := both _ hx xn
  obtain ⟨yu,yv⟩ := both _ hy yn
  have eq := h.equal_edges xu yu yv xv (by ring) (fun e => ne (by linarith)) (fun e => ns (by linarith))
  linarith [eq.1]
end
end Second.Rect
namespace Second.Rect
open Finset
open scoped Classical
noncomputable section
structure Selected (p : Frame) (C : Finset ℝ) (ls : List F) : Prop where
  mem : ∀ z, z ∈ C ↔ ∃ v ∈ ls, atF p v=z
  inj : injects p ls
  sum : atF p (total ls) = C.sum id
variable {p : Frame} {S C : Finset ℝ} {m a b L K t : ℝ} {ls : List F}
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem subset_choose (p : Frame) (pool' : List F)
    (sub : ∀ z ∈ C, ∃ v ∈ pool', atF p v=z) :
    ∃ ls ∈ choose C.card pool', Selected p C ls := by
  induction pool' generalizing C with
  | nil =>
    have empty : C=∅ := eq_empty_of_forall_notMem fun z hz => by simpa using sub z hz
    subst C
    refine ⟨[],by simp [choose],?_⟩
    constructor
    · simp
    · simp [injects]
    · simp [total]
  | cons v us ih =>
    by_cases hit : atF p v ∈ C
    · have rest : ∀ z ∈ C.erase (atF p v), ∃ w ∈ us, atF p w=z := by
        intro z hz
        obtain ⟨ne,zc⟩ := mem_erase.mp hz
        obtain ⟨w,hw,rfl⟩ := sub _ zc
        exact ⟨w,(List.mem_cons.mp hw).resolve_left (fun e => ne (by rw [e])),rfl⟩
      obtain ⟨l,hl,g⟩ := ih rest
      have card := card_erase_add_one hit
      refine ⟨v::l,?_,?_⟩
      · rw [←card,choose]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hl,rfl⟩)
      constructor
      · intro z
        constructor
        · intro zc
          by_cases eq : z=atF p v
          · exact ⟨v,List.mem_cons_self,eq.symm⟩
          obtain ⟨w,wm,hw⟩ := (g.mem z).mp (mem_erase.mpr ⟨eq,zc⟩)
          exact ⟨w,List.mem_cons_of_mem _ wm,hw⟩
        rintro ⟨w,hw,rfl⟩
        rcases List.mem_cons.mp hw with rfl|h
        · exact hit
        exact (mem_erase.mp ((g.mem _).mpr ⟨w,h,rfl⟩)).2
      · intro x hx y hy eq
        have disj {z} (hz : z ∈ l) : atF p z ≠ atF p v :=
          (mem_erase.mp ((g.mem _).mpr ⟨z,hz,rfl⟩)).1
        rcases List.mem_cons.mp hx with rfl|hx2 <;> rcases List.mem_cons.mp hy with rfl|hy2
        · rfl
        · exact (disj hy2 eq.symm).elim
        · exact (disj hx2 eq).elim
        exact g.inj _ hx2 _ hy2 eq
      · change atF p (v+total l) = _
        rw [at_add,g.sum]
        exact add_sum_erase C id hit
    have rest : ∀ z ∈ C, ∃ w ∈ us, atF p w=z := by
      intro z zc
      obtain ⟨w,hw,rfl⟩ := sub _ zc
      exact ⟨w,(List.mem_cons.mp hw).resolve_left (fun e => hit (by rwa [e] at zc)),rfl⟩
    obtain ⟨l,hl,g⟩ := ih rest
    refine ⟨l,?_,g⟩
    cases h : C.card with
    | zero => rw [h,choose] at hl; rw [choose]; exact hl
    | succ n => rw [h] at hl; rw [choose]; exact List.mem_append_right _ hl
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.select (h : Placed p m S) (nc : C.card=6) (ha : a=m+p.a)
    (mid : a+b=2*m)
    (both : ∀ t ∈ C, t ∉ reps p → a+t ∈ S ∧ b-t ∈ S) :
    ∃ ls ∈ bank, Selected p C ls := by
  unfold bank
  rw [←nc]
  apply subset_choose
  intro t tc
  by_cases r : t ∈ reps p
  · obtain ⟨v,hv,e⟩ := List.mem_map.mp (List.mem_toFinset.mp r)
    exact ⟨v,List.mem_append_right _ hv,e⟩
  obtain ⟨u,v⟩ := both _ tc r
  obtain ⟨w,hw,ew⟩ := h.partner u v (by linarith)
  exact ⟨w-A,List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩),by
    rw [at_sub,at_A];linarith⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Selected.inC (g : Selected p C ls) (v) (hv : v ∈ ls) : atF p v ∈ C :=
  (g.mem _).mpr ⟨v,hv,rfl⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Selected.light (g : Selected p C ls) (bal : b-a=L+C.sum id)
    (ha : a=m+p.a) (hb : b=m-p.a) : atF p (shift ls)=L := by
  rw [shift,delta,at_sub,at_sub,at_neg,at_A,g.sum]; linarith
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Selected.safe (g : Selected p C ls) (h : Placed p m S)
    (ha : a=m+p.a) (hb : b=m-p.a) (as' : a ∉ S) (bs : b ∉ S)
    (shifted : atF p (shift ls)=L) (ln : L ≠ 0) (no : 0 ∉ C)
    (pole : ∀ t ∈ C, t ≠ -L) : ∀ v ∈ avoid ls, atF p v ≠ 0 := by
  intro v hv z
  simp only [avoid,List.mem_cons,List.mem_append,List.mem_map] at hv
  rcases hv with hi|(((hi|⟨t,tc,rfl⟩)|⟨u,us,rfl⟩)|⟨u,us,rfl⟩)
  · rw [hi,shifted] at z;exact ln z
  · exact no (z ▸ g.inC _ hi)
  · rw [at_add,shifted] at z;exact pole _ (g.inC _ tc) (by linarith)
  · rw [at_sub,at_A] at z
    exact as' ((show m+atF p u=a by linarith) ▸ h.mem _ us)
  rw [at_add,at_A] at z
  exact bs ((show m+atF p u=b by linarith) ▸ h.mem _ us)
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.contacts (h : Placed p m S) (ha : a=m+p.a) (hb : b=m-p.a) {v : F}
    (hit : atF p v ≠ b-a → a+atF p v ∈ S ∨ b-atF p v ∈ S) :
    meets p (contacts v) := by
  by_cases e : atF p v=b-a
  · exact ⟨delta-v,List.mem_cons_self,by rw [delta,at_sub,at_sub,at_neg,at_A];linarith⟩
  rcases hit e with left|right
  · obtain ⟨w,hw,e⟩ := (h.at_grid _).mp left
    exact ⟨A+v-w,List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,List.mem_append_left _ hw,rfl⟩),by rw [at_sub,at_add,at_A];linarith⟩
  obtain ⟨w,hw,e⟩ := (h.at_grid _).mp right
  exact ⟨A+v-(-w),List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨w,hw,rfl⟩),rfl⟩),by
      rw [at_sub,at_add,at_A,at_neg];linarith⟩
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem Placed.wide (h : Placed p m S) (ha : a=m+p.a) (hb : b=m-p.a)
    (shifted : atF p (shift ls)=L) (ln : L ≠ 0)
    (two : 2 ≤ ((insert a S).filter fun z => z+L ∈ insert b S).card) :
    meets p (wide ls) := by
  by_cases many : Twice S L
  · obtain ⟨u,hu,e⟩ := List.mem_map.mp (List.mem_toFinset.mp (h.occs ln many).1)
    exact ⟨shift ls-u,List.mem_append_left _ (List.mem_map.mpr ⟨u,hu,rfl⟩),by
      rw [at_sub,shifted,e,sub_self]⟩
  have hit : atF p (shift ls) ≠ b-a →
      a+atF p (shift ls) ∈ S ∨ b-atF p (shift ls) ∈ S := by
    rw [shifted]
    intro ne
    by_contra! miss
    apply many
    refine two.trans (card_le_card ?_)
    intro z hz
    obtain ⟨m1,m2⟩ := mem_filter.mp hz
    rcases mem_insert.mp m1 with rfl|zs
    · rcases mem_insert.mp m2 with eq|mem
      · exact (ne (by linarith)).elim
      exact (miss.1 mem).elim
    rcases mem_insert.mp m2 with eq|mem
    · exact (miss.2 (by rwa [←eq,add_sub_cancel_right])).elim
    exact mem_filter.mpr ⟨zs,mem⟩
  obtain ⟨w,hw,e⟩ := h.contacts ha hb hit
  exact ⟨w,List.mem_append_right _ hw,e⟩
end
end Second.Rect
namespace Second.Rect
open Finset
open scoped Classical
noncomputable section
variable {p : Frame} {S C : Finset ℝ} {m a b L K t : ℝ} {ls : List F}
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem Placed.routing (h : Placed p m S) (g : Selected p C ls)
    (shifted : atF p (shift ls)=L)
    (ns : S.card=6) (nc : C.card=6) (as' : a ∉ S) (bs : b ∉ S)
    (bal : b-a=L+C.sum id)
    (perm : ∃ w : ℝ → ℝ, (insert a S).image w=insert b S ∧
      C ⊆ (insert a S).image fun t => w t-t) :
    meets p (dd (shift ls :: ls) (dd [E,G] grid)) ∧
    meets p (dd (shift ls :: ls) (dd grid [E,G])) := by
  obtain ⟨w,hw,lab⟩ := perm
  have na : (insert a S).card = 7 := by rw [card_insert_of_notMem as',ns]
  have nb : (insert b S).card = 7 := by rw [card_insert_of_notMem bs,ns]
  have wi : Set.InjOn w ↑(insert a S) := card_image_iff.mp (by rw [hw,na,nb])
  obtain ⟨e,_,ee,rest,_⟩ := seven_match na nb nc (L:=L)
    (by rw [sum_insert as',sum_insert bs,id_eq,id_eq];linarith) hw lab
  have use {i} (hi : i ∈ S) : ∃ v ∈ shift ls :: ls, atF p v=w i-i := by
    by_cases eq : i=e
    · exact ⟨_,List.mem_cons_self,by rw [eq,ee,shifted]⟩
    obtain ⟨v,hv,eq'⟩ := (g.mem _).mp
      (rest i (mem_erase.mpr ⟨eq,mem_insert_of_mem hi⟩))
    exact ⟨v,List.mem_cons_of_mem _ hv,eq'⟩
  have memE : site p m E ∈ S := h.mem _ (by decide)
  have memG : site p m G ∈ S := h.mem _ (by decide)
  have src (z) (hz : z ∈ S) : ∃ i ∈ insert a S, w i=z :=
    mem_image.mp (by rw [hw];exact mem_insert_of_mem hz)
  have enter : ∃ v ∈ [E,G], ∃ i ∈ S, w i=site p m v := by
    obtain ⟨u,hu,eu⟩ := src _ memE
    obtain ⟨v,hv,ev⟩ := src _ memG
    rcases mem_insert.mp hu with rfl|us
    · refine ⟨G,by decide,v,(mem_insert.mp hv).resolve_left ?_,ev⟩
      intro eq
      exact h.separate (eu.symm.trans ((congrArg w eq.symm).trans ev))
    exact ⟨E,by decide,u,us,eu⟩
  have dest (z) (hz : z ∈ S) : w z=b ∨ w z ∈ S :=
    mem_insert.mp (show w z ∈ insert b S by
      rw [←hw]; exact mem_image_of_mem _ (mem_insert_of_mem hz))
  have leave : ∃ v ∈ [E,G], site p m v ∈ S ∧ w (site p m v) ∈ S := by
    rcases dest _ memE with eu|eu
    · exact ⟨G,by decide,memG,(dest _ memG).resolve_left fun ev =>
        h.separate (wi (mem_insert_of_mem memE) (mem_insert_of_mem memG) (eu.trans ev.symm))⟩
    exact ⟨E,by decide,memE,eu⟩
  constructor
  · obtain ⟨v,hv,i,hi,e⟩ := enter
    obtain ⟨u,hu,f⟩ := (h.at_grid i).mp hi
    obtain ⟨q,hq,z⟩ := use hi
    exact ⟨q-(v-u),mem_dd hq (mem_dd hv hu),by
      unfold site at e
      rw [at_sub,at_sub,z];linarith⟩
  obtain ⟨u,hu,hi,e⟩ := leave
  obtain ⟨v,hv,f⟩ := (h.at_grid _).mp e
  obtain ⟨q,hq,z⟩ := use hi
  exact ⟨q-(v-u),mem_dd hq (mem_dd hv hu),by
    rw [at_sub,at_sub,z];unfold site at *;linarith⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem Placed.requirements (h : Placed p m S) (g : Selected p C ls)
    (ha : a=m+p.a) (hb : b=m-p.a) (as' : a ∉ S) (bs : b ∉ S)
    (ns : S.card=6) (nc : C.card=6) (ln : L ≠ 0) (no : 0 ∉ C)
    (bal : b-a=L+C.sum id) (inside : ∀ t ∈ C, ∃ u ∈ S, u+t ∈ S)
    (two : 2 ≤ ((insert a S).filter fun z => z+L ∈ insert b S).card)
    (perm : ∃ w : ℝ → ℝ, (insert a S).image w=insert b S ∧
      C ⊆ (insert a S).image fun t => w t-t)
    (target : ∀ x ∈ C, x ≠ -L ∧ 3 ≤ ((insert a S).filter fun t => t+x ∈ insert b S).card ∧
      ∃ t ∈ insert a S, t+(x+L) ∈ insert b S) :
    ∀ d ∈ clauses ls, meets p d := by
  have shifted := g.light bal ha hb
  have io := h.routing g shifted ns nc as' bs bal perm
  intro d hd
  simp only [clauses,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_filter] at hd
  rcases hd with (((rfl|rfl|rfl)|⟨r,⟨hr,_⟩,rfl⟩)|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩
  · exact h.wide ha hb shifted ln two
  · exact io.1
  · exact io.2
  · have rc := g.inC _ hr
    have nz : atF p r ≠ 0 := fun e => no (e ▸ rc)
    exact h.contacts ha hb (Pairs.contacts (target _ rc).2.1 (h.few nz)).1
  · obtain ⟨s,ss,st⟩ := inside _ (g.inC _ ht)
    obtain ⟨u,hu,eu⟩ := (h.at_grid _).mp ss
    obtain ⟨v,hv,ev⟩ := (h.at_grid _).mp st
    exact ⟨t-(v-u),List.mem_map.mpr ⟨_,mem_dd hv hu,rfl⟩,by
      rw [at_sub,at_sub];linarith⟩
  obtain ⟨s,ss,st⟩ := (target _ (g.inC _ ht)).2.2
  have ux : ∃ u ∈ grid ++ [A], m+atF p u=s := by
    rcases mem_insert.mp ss with eq|sm
    · exact ⟨A,by decide,by rw [at_A,eq,ha]⟩
    obtain ⟨v,hv,e⟩ := (h.at_grid s).mp sm
    exact ⟨v,List.mem_append_left _ hv,e⟩
  have vx : ∃ v ∈ grid ++ [-A], m+atF p v=s+(atF p t+L) := by
    rcases mem_insert.mp st with eq|sm
    · exact ⟨-A,by decide,by rw [at_neg,at_A,eq,hb];ring⟩
    obtain ⟨v,hv,e⟩ := (h.at_grid _).mp sm
    exact ⟨v,List.mem_append_left _ hv,e⟩
  obtain ⟨u,hu,eu⟩ := ux
  obtain ⟨v,hv,ev⟩ := vx
  exact ⟨t+shift ls-(v-u),List.mem_map.mpr ⟨_,mem_dd hv hu,rfl⟩,by
    rw [at_sub,at_sub,at_add,shifted];linarith⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem no_rectangle (ns : S.card=6) (nc : C.card=6) (ln : L ≠ 0) (kn : K ≠ 0)
    (no : 0 ∉ C) (as' : a ∉ S) (bs : b ∉ S)
    (bal : b-a=L+C.sum id) (inside : ∀ t ∈ C, ∃ u ∈ S, u+t ∈ S)
    (f : ℝ → ℝ) (im : S.image f=C) (coh : ∀ s ∈ S, s*(f s+L)=K*f s)
    (two : 2 ≤ ((insert a S).filter fun z => z+L ∈ insert b S).card)
    (perm : ∃ w : ℝ → ℝ, (insert a S).image w=insert b S ∧
      C ⊆ (insert a S).image fun t => w t-t)
    (target : ∀ x ∈ C, x ≠ -L ∧ 3 ≤ ((insert a S).filter fun t => t+x ∈ insert b S).card ∧
      ∃ t ∈ insert a S, t+(x+L) ∈ insert b S) :
    ¬ Rectangle S := by
  intro rec'
  obtain ⟨p,m,h,ha⟩ := rec' a
  obtain ⟨mid,both⟩ := h.from_pair nc no ln bal (fun t ht => (target t ht).2.1)
  have hb : b=m-p.a := by linarith
  obtain ⟨ls,hit,g⟩ := h.select nc ha mid both
  have shifted := g.light bal ha hb
  refine impossible (m:=m) (K:=K) (p:=p)
    ⟨kn,g.safe h ha hb as' bs shifted ln no (fun t ht => (target _ ht).1),h.dist,g.inj,
    h.requirements g ha hb as' bs ns nc ln no bal inside two perm target,?_⟩ hit
  intro v hv
  have cm := g.inC v hv
  rw [←im] at cm
  obtain ⟨s,sm,eq⟩ := mem_image.mp cm
  obtain ⟨w,hw,ew⟩ := (h.at_grid _).mp sm
  exact ⟨w,hw,by rw [shifted,←eq,ew];exact coh _ sm⟩
end
end Second.Rect

namespace Second.Charts
open Second.Rect Second.Fan Finset
open scoped Classical
noncomputable section
structure Shadow (S : Finset ℝ) (g : ℝ → ℝ) : Prop where
  respect : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x-y=z-w → g x-g y=g z-g w
  coalesce : ∃ x ∈ S, ∃ y ∈ S, x≠y ∧ g x=g y
  nonconst : ∃ x ∈ S, ∃ y ∈ S, g x ≠ g y

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4800 in
theorem new_pos {T : Fan.Rays} {f : Tie} (h : ∀ r ∈ T, 0 < atRay r 5) :
    ∀ r ∈ splitAtTie T f, 0 < atRay r 5 := by
  intro r mr
  rcases List.mem_append.mp mr with old|new
  · exact h r (List.mem_filter.mp old).1
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp new
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  have mx : atRay (mix f p q) 5 =
      (left f p-right f p)*atRay q 5 + (right f q-left f q)*atRay p 5 := by
    simp only [mix,comb,atRay]
    ring
  rw [mx]
  exact Nat.add_pos_left (Nat.mul_pos
    (Nat.sub_pos_of_lt (of_decide_eq_true (List.mem_filter.mp hp).2))
    (h q (List.mem_filter.mp hq).1)) _

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4800 in
theorem all_pos (ts neg : List Tie) {Q T : Fan.Rays}
    (h : ∀ r ∈ T, 0 < atRay r 5) (sub : Q ∈ walk ts neg T) :
    ∀ r ∈ Q, 0 < atRay r 5 := by
  induction ts generalizing T neg with
  | nil =>
    have eq : Q=T := by simpa [walk] using sub
    rw [eq];exact h
  | cons t ts ih =>
    rw [walk] at sub
    split at sub
    · exact ih _ h sub
    try dsimp only at sub
    split at sub
    · split at sub
      · exact ih _ h sub
      rcases List.mem_append.mp sub with a|a
      · exact ih _ (new_pos h) a
      exact ih _ h a
    exact ih _ h sub

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4800 in
theorem flat_step (r : Ray) (bad : positive r ≠ true) :
    ∃ i j : J, i < j ∧ atRay r i.val=atRay r j.val := by
  unfold positive at bad
  have no : ¬ (0 < r.a ∧ 0 < r.b ∧ 0 < r.c ∧ 0 < r.d ∧ 0 < r.e) :=
    fun e => bad (decide_eq_true e)
  have alt : r.a=0 ∨ r.b=0 ∨ r.c=0 ∨ r.d=0 ∨ r.e=0 := by omega
  rcases alt with a|a|a|a|a
  · exact ⟨0,1,by decide,by simp [atRay,a]⟩
  · exact ⟨1,2,by decide,by simp [atRay,a]⟩
  · exact ⟨2,3,by decide,by simp [atRay,a]⟩
  · exact ⟨3,4,by decide,by simp [atRay,a]⟩
  exact ⟨4,5,by decide,by simp [atRay,a]⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4800 in
theorem shadow_exists {S : Finset ℝ} (sel : Fan.Selected S) :
    ∃ g, Shadow S g := by
  obtain ⟨s,inc,im,Q,qm,_,_,_,tr,nd,_⟩ := sel
  have alt : ∃ r ∈ Q, positive r ≠ true := by
    by_contra! impossible'
    have yes : dense Q=true := List.all_eq_true.mpr impossible'
    exact Bool.false_ne_true (nd.symm.trans yes)
  obtain ⟨r,rm,nr⟩ := alt
  have total := all_pos Fan.tests [] (T:=axes) (by decide +kernel) qm _ rm
  let g := fun x => (atRay r (Function.invFun s x).val : ℝ)
  have gp (i : J) : g (s i)=(atRay r i.val:ℝ) := by
    unfold g
    rw [Function.leftInverse_invFun inc.injective i]
  have mem (i : J) : s i ∈ S := by rw [← im]; exact mem_image_of_mem _ (mem_univ _)
  have get (x : ℝ) (hx : x ∈ S) : ∃ i, s i=x := by
    rw [←im] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,rfl⟩
  refine ⟨g,?_,?_,?_⟩
  · intro x xs y ys z zs w ws eq
    obtain ⟨i,rfl⟩ := get _ xs
    obtain ⟨j,rfl⟩ := get _ ys
    obtain ⟨k,rfl⟩ := get _ zs
    obtain ⟨l,rfl⟩ := get _ ws
    have transfer {a b c d : J} (ba : b<a) (dc : d<c) (h : s a-s b=s c-s d) :
        g (s a)-g (s b)=g (s c)-g (s d) := by
      have hz := (tr b a d c ba dc).mp h
      have z0 := eq_of_beq (List.all_eq_true.mp hz r rm)
      simp only [left,right,code] at z0
      rw [gp,gp,gp,gp]
      have z1 : (atRay r a.val:ℝ)+atRay r d.val=(atRay r b.val:ℝ)+atRay r c.val := by
        exact_mod_cast z0
      linarith
    rcases lt_trichotomy (s i) (s j) with lt|e|gt
    · have rev := transfer (inc.lt_iff_lt.mp lt)
        (inc.lt_iff_lt.mp (show s k<s l by linarith)) (by linarith)
      linarith
    · rw [e,show s k=s l by linarith,sub_self,sub_self]
    exact transfer (inc.lt_iff_lt.mp gt) (inc.lt_iff_lt.mp (by linarith)) eq
  · obtain ⟨i,j,lt,eq⟩ := flat_step r nr
    exact ⟨_,mem i,_,mem j,(inc lt).ne,by rw [gp,gp,eq]⟩
  refine ⟨_,mem 0,_,mem 5,?_⟩
  rw [gp,gp]
  change ((0:ℕ):ℝ) ≠ (atRay r 5:ℝ)
  exact_mod_cast total.ne
end
end Second.Charts
namespace Second.Charts
open Second.Rect Finset
open scoped Classical
noncomputable section
variable {q : List F} {p d : Frame} {m o : ℝ} {S : Finset ℝ} {g : ℝ → ℝ}
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def Display (S : Finset ℝ) (g : ℝ → ℝ) (q : List F) (p d : Frame) (m o : ℝ) : Prop :=
  ∀ z ∈ S, ∃ u ∈ q, m+atF p u=z ∧ o+atF d u=g z
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def Seen (S : Finset ℝ) (g : ℝ → ℝ) (q : List F) : Prop :=
  ∃ p d m o, Display S g q p d m o
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def Realised (S : Finset ℝ) (q : List F) : Prop :=
  ∃ p : Frame, ∃ m : ℝ, (∀ z, z ∈ S ↔ ∃ u ∈ q, m+atF p u=z) ∧ injects p (dd q q)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem Display.complete (h : Display S g q p d m o) (ns : S.card=6) (nq : q.length=6) :
    (∀ z, z ∈ S ↔ ∃ u ∈ q, m+atF p u=z) ∧ injects p q ∧
    ∀ u ∈ q, o+atF d u=g (m+atF p u) := by
  have sub : S ⊆ q.toFinset.image (site p m) := by
    intro z hz
    obtain ⟨u,hu,e,_⟩ := h z hz
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr hu,e⟩
  have le := List.toFinset_card_le q
  have lo := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (card_image_le.trans (by omega))
  have inj : Set.InjOn (site p m) ↑q.toFinset := card_image_iff.mp
    (le_antisymm card_image_le (by omega))
  have cover (z) : z ∈ S ↔ ∃ u ∈ q, m+atF p u=z := by
    rw [eq,mem_image]
    simp only [List.mem_toFinset,site]
  refine ⟨cover,?_,?_⟩
  · exact fun _ hu _ hv e =>
      inj (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr hv) (congrArg (m+·) e)
  intro u hu
  obtain ⟨v,hv,e,f⟩ := h _ ((cover _).mpr ⟨_,hu,rfl⟩)
  have vu := inj (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hu) e
  rwa [vu] at f
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem add_mem {u v : F} (hu : u ∈ q) (hv : v ∈ q) : u+v ∈ sums q := by
  induction q with
  | nil => cases hu
  | cons w us ih =>
    rw [sums]
    rcases List.mem_cons.mp hu with rfl|h
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hv,rfl⟩)
    rcases List.mem_cons.mp hv with rfl|k
    · have eq : u+v=v+u := by
        change F.mk (u.x+v.x) (u.y+v.y) (u.e+v.e) (u.f+v.f) (u.a+v.a) =
          F.mk (v.x+u.x) (v.y+u.y) (v.e+u.e) (v.f+u.f) (v.a+u.a)
        simp [add_comm]
      rw [eq]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ h,rfl⟩)
    exact List.mem_append_right _ (ih h k)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem test_mem {u v : F} (hu : u ∈ q) (hv : v ∈ q) (ne : u≠v) :
    u-v ∈ tests q ∨ v-u ∈ tests q := by
  induction q with
  | nil => cases hu
  | cons w us ih =>
    rw [tests]
    rcases List.mem_cons.mp hu with rfl|h
    · exact .inl (List.mem_append_left _ (List.mem_map.mpr
        ⟨_,(List.mem_cons.mp hv).resolve_left ne.symm,rfl⟩))
    rcases List.mem_cons.mp hv with rfl|k
    · exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩))
    exact (ih h k).imp (List.mem_append_right _) (List.mem_append_right _)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem sub_raw (u v : F) : u-v=⟨u.x-v.x,u.y-v.y,u.e-v.e,u.f-v.f,u.a-v.a⟩ := rfl
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem add_raw (u v : F) : u+v=⟨u.x+v.x,u.y+v.y,u.e+v.e,u.f+v.f,u.a+v.a⟩ := rfl
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem algebra {i j k l : F} (h : i-j ≠ k-l) : i+l ≠ k+j := by
  cases i; cases j; cases k; cases l
  simp only [Ne,sub_raw,add_raw,F.mk.injEq] at *
  omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem nz_sub {u v : F} (ne : u≠v) : u-v≠O := by
  cases u; cases v
  simp only [Ne,O,sub_raw,F.mk.injEq] at *
  omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem Display.cut (h : Display S g q p d m o) (ns : S.card=6) (nq : q.length=6)
    (sg : Shadow S g) (bad : ¬ injects p (dd q q)) :
    ∃ t ∈ tests (sums q), t≠O ∧ atF p t=0 ∧ atF d t=0 := by
  unfold injects at bad
  push Not at bad
  obtain ⟨u,hu,v,hv,eq,ne⟩ := bad
  obtain ⟨i,hi,r⟩ := List.mem_flatMap.mp hu
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp r
  obtain ⟨k,hk,r⟩ := List.mem_flatMap.mp hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp r
  obtain ⟨cover,_,mapq⟩ := h.complete ns nq
  have here {w} (hw : w ∈ q) : m+atF p w ∈ S := (cover _).mpr ⟨_,hw,rfl⟩
  rw [at_sub,at_sub] at eq
  have obs := sg.respect _ (here hi) _ (here hj) _ (here hk) _ (here hl) (by linarith)
  rw [←mapq _ hi,←mapq _ hj,←mapq _ hk,←mapq _ hl] at obs
  have nt := algebra ne
  rcases test_mem (add_mem hi hl) (add_mem hk hj) nt with ht|ht
  · exact ⟨_,ht,nz_sub nt,by rw [at_sub,at_add,at_add];linarith,
      by rw [at_sub,at_add,at_add];linarith⟩
  exact ⟨_,ht,nz_sub nt.symm,by rw [at_sub,at_add,at_add];linarith,
    by rw [at_sub,at_add,at_add];linarith⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
def reframe (p : Frame) (q : List F) (w : ℕ) : Frame :=
  let z := atF p (anchor q w 0)
  ⟨atF p (anchor q w 1)-z,atF p (anchor q w 2)-z,atF p (anchor q w 3)-z,
    atF p (anchor q w 4)-z,0⟩
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem frame_eq (p : Frame) (q : List F) (w : ℕ) (v : F) :
    atF p (move q w v) = atF p (anchor q w 0) + atF (reframe p q w) v := by
  simp only [move,liftF,at_add,at_scale,at_sub]
  unfold reframe atF
  ring
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem cancelled {t u : F} (e : atF p t=0) (h : inCut t u=true) :
    atF p u=0 :=
  vanish (extension (r:=id) (fun _ => Iff.rfl) e) (v:=u) h
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem descend (h : Display S g q p d m o) (ns : S.card=6) (nq : q.length=6)
    (sg : Shadow S g) {children : List (List F)} {ws : List ℕ}
    (checked : tested q children ws=true) :
    Realised S q ∨ ∃ child ∈ children, Seen S g child := by
  by_cases good : injects p (dd q q)
  · exact .inl ⟨p,m,(h.complete ns nq).1,good⟩
  obtain ⟨t,ht,ne,e,f⟩ := h.cut ns nq sg good
  obtain ⟨w,ok⟩ := joint_seek (f:=step q children) checked ht
  right
  unfold step at ok
  split at ok
  · exact (ne (of_decide_eq_true ok)).elim
  split at ok
  · split at ok
    · rename_i u v hu hv
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      have z : atF p (u-v)=0 := cancelled e ok.2
      rw [at_sub,sub_eq_zero] at z
      exact (ok.1 ((h.complete ns nq).2.1 _ (List.mem_of_getElem? hu) _
        (List.mem_of_getElem? hv) z)).elim
    contradiction
  let a := w-37
  cases pick : children[a%64]? with
  | none => simp [a] at pick; simp [pick] at ok
  | some b =>
    change (match children[a%64]? with
      | none => false
      | some b => q.all fun u => b.any fun v => inCut t (u-move q (a/64) v))=true at ok
    rw [pick] at ok
    let j := a/64
    refine ⟨b,List.mem_of_getElem? pick,reframe p q j,reframe d q j,
      m+atF p (anchor q j 0),o+atF d (anchor q j 0),?_⟩
    intro z hz
    obtain ⟨u,hu,eu,fu⟩ := h z hz
    obtain ⟨v,hv,k⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok u hu)
    have u1 : atF p (u-move q j v)=0 := cancelled e k
    have u2 : atF d (u-move q j v)=0 := cancelled f k
    rw [at_sub,frame_eq] at u1 u2
    exact ⟨v,hv,by linarith,by linarith⟩
end
end Second.Charts
namespace Second.Charts
open Second.Rect Finset
open scoped Classical
noncomputable section
variable {q : List F} {p d : Frame} {m o : ℝ} {S : Finset ℝ} {g : ℝ → ℝ}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem plane_vars : ∀ q ∈ plane, q.length=6 ∧ ∀ v ∈ q, v.e=0 ∧ v.f=0 ∧ v.a=0 := by
  decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem triple_vars : ∀ q ∈ triple, q.length=6 ∧ ∀ v ∈ q, v.f=0 ∧ v.a=0 := by
  decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem triple_checks (h : q ∈ triple) : ∃ ws, tested q plane ws=true := by
  obtain ⟨i,a,e⟩ := List.mem_iff_getElem.mp h
  have ev : triple[i]?.getD [] = q := by rw [List.getElem?_eq_getElem a,e];rfl
  have n : triple.length = 14 := by decide +kernel
  rw [n] at a
  rw [←ev]
  interval_cases i
  · exact ⟨_,checked3_0⟩
  · exact ⟨_,checked3_1⟩
  · exact ⟨_,checked3_2⟩
  · exact ⟨_,checked3_3⟩
  · exact ⟨_,checked3_4⟩
  · exact ⟨_,checked3_5⟩
  · exact ⟨_,checked3_6⟩
  · exact ⟨_,checked3_7⟩
  · exact ⟨_,checked3_8⟩
  · exact ⟨_,checked3_9⟩
  · exact ⟨_,checked3_10⟩
  · exact ⟨_,checked3_11⟩
  · exact ⟨_,checked3_12⟩
  · exact ⟨_,checked3_13⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem plane_complete (h : q ∈ plane) (sg : Shadow S g)
    (ns : S.card=6) (seen : Seen S g q) : Realised S q := by
  obtain ⟨p,d,m,o,show'⟩ := seen
  obtain ⟨nq,bounds⟩ := plane_vars _ h
  obtain ⟨full,_,_⟩ := show'.complete ns nq
  have at_q (r : Frame) {w} (hw : w ∈ q) : atF r w = w.x*r.x + w.y*r.y := by
    obtain ⟨e,f,a⟩ := bounds _ hw
    simp [atF,e,f,a]
  have diff_xy (r : Frame) {w} (hw : w ∈ dd q q) :
      atF r w = w.x*r.x+w.y*r.y ∧ w.e=0 ∧ w.f=0 ∧ w.a=0 := by
    obtain ⟨u,hu,row⟩ := List.mem_flatMap.mp hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp row
    obtain ⟨e,f,a⟩ := bounds _ hu
    obtain ⟨e',f',a'⟩ := bounds _ hv
    rw [sub_raw]
    simp [atF,e,f,a,e',f',a']
  have det : p.x*d.y-p.y*d.x≠0 := by
    intro eq
    obtain ⟨x,hx,y,hy,nxy,sxy⟩ := sg.coalesce
    obtain ⟨u,hu,rfl,gu⟩ := show' x hx
    obtain ⟨v,hv,rfl,gv⟩ := show' y hy
    have ne : atF p (u-v) ≠ 0 := by
      rw [at_sub]
      exact sub_ne_zero.mpr (fun h => nxy (by rw [h]))
    have same : atF d (u-v)=0 := by rw [at_sub];linarith
    rw [(diff_xy p (mem_dd hu hv)).1] at ne
    rw [(diff_xy d (mem_dd hu hv)).1] at same
    have dx : d.x=0 := by
      apply (mul_eq_zero.mp (show
        ((u-v).x*p.x + (u-v).y*p.y)*d.x=0 by
          linear_combination p.x*same - ((u-v).y:ℝ)*eq)).resolve_left ne
    have dy : d.y=0 := by
      apply (mul_eq_zero.mp (show
        ((u-v).x*p.x + (u-v).y*p.y)*d.y=0 by
          linear_combination p.y*same + ((u-v).x:ℝ)*eq)).resolve_left ne
    obtain ⟨x,hx,y,hy,bad⟩ := sg.nonconst
    obtain ⟨r,hr,_,gr⟩ := show' x hx
    obtain ⟨s,hs,_,gs⟩ := show' y hy
    exact bad (by rw [←gr,←gs,at_q d hr,at_q d hs,dx,dy];ring)
  refine ⟨p,m,full,?_⟩
  intro i hi j hj eq
  have same : atF d i=atF d j := by
    obtain ⟨u,hu,row⟩ := List.mem_flatMap.mp hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp row
    obtain ⟨a,ha,row⟩ := List.mem_flatMap.mp hj
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp row
    have mem {t} (ht : t ∈ q) : m+atF p t ∈ S := (full _).mpr ⟨_,ht,rfl⟩
    have map' := (show'.complete ns nq).2.2
    rw [at_sub,at_sub] at eq
    have obs := sg.respect _ (mem hu) _ (mem hv) _ (mem ha) _ (mem hb) (by linarith)
    rw [←map' _ hu,←map' _ hv,←map' _ ha,←map' _ hb] at obs
    rw [at_sub,at_sub];linarith
  obtain ⟨pi,ei,fi,ai⟩ := diff_xy p hi
  obtain ⟨pj,ej,fj,aj⟩ := diff_xy p hj
  rw [pi,pj] at eq
  rw [(diff_xy d hi).1,(diff_xy d hj).1] at same
  have ex : (i.x:ℝ)=j.x := by
    apply mul_right_cancel₀ det
    linear_combination d.y*eq - p.y*same
  have ey : (i.y:ℝ)=j.y := by
    apply mul_right_cancel₀ det
    linear_combination -d.x*eq + p.x*same
  have ix := Int.cast_inj.mp ex
  have iy := Int.cast_inj.mp ey
  cases i; cases j
  simp only [F.mk.injEq] at *
  exact ⟨ix,iy,ei.trans ej.symm,fi.trans fj.symm,ai.trans aj.symm⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
def Two (S : Finset ℝ) := ∀ u : ℝ, ∃ v : ℝ, v≠0 ∧ v≠u ∧ v≠ -u ∧ Twice S v
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem no_thin (thin : q=free ∨ q=prog) (two : Two S) (r : Realised S q) : False := by
  obtain ⟨p,m,rows,inj⟩ := r
  obtain ⟨v,nz,nx,ny,tw⟩ := two p.x
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp tw
  obtain ⟨aa,ab⟩ := mem_filter.mp ha
  obtain ⟨ba,bb⟩ := mem_filter.mp hb
  obtain ⟨i,hi,ei⟩ := (rows _).mp ab
  obtain ⟨j,hj,ej⟩ := (rows _).mp aa
  obtain ⟨k,hk,ek⟩ := (rows _).mp bb
  obtain ⟨l,hl,el⟩ := (rows _).mp ba
  have iv : atF p (i-j)=v := by rw [at_sub];linarith
  have eq : i-j=k-l := inj _ (mem_dd hi hj) _ (mem_dd hk hl) (by
    rw [iv,at_sub];linarith)
  have jj : j≠l := fun e => ne (by rw [e] at ej;linarith)
  have nz' : i-j ≠ O := fun h => nz (by rw [h,at_zero] at iv;exact iv.symm)
  have simple : ∀ i ∈ q, ∀ j ∈ q, ∀ k ∈ q, ∀ l ∈ q,
      i-j=k-l → j ≠ l → i-j≠O → i-j=X ∨ i-j= -X := by
    rcases thin with rfl|rfl <;> decide +kernel
  rcases simple _ hi _ hj _ hk _ hl eq jj nz' with e|e
  · exact nx (by rw [e,at_X] at iv;exact iv.symm)
  exact ny (by rw [e,at_neg,at_X] at iv;exact iv.symm)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem free_exists (sub : Fan.Selected S) (g : ℝ → ℝ) : Seen S g free := by
  obtain ⟨s,_,im,_⟩ := sub
  let lift := fun t : Fan.J → ℝ => Frame.mk (t 1-t 0) (t 2-t 0) (t 3-t 0)
    (t 4-t 0) (t 5-t 0)
  refine ⟨lift s,lift (g ∘ s),s 0,g (s 0),?_⟩
  intro z hz
  rw [←im] at hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  fin_cases i
  · refine ⟨O,by decide,?_⟩;simp [lift]
  · refine ⟨X,by decide,?_⟩;simp [lift]
  · refine ⟨Y,by decide,?_⟩;simp [lift]
  · refine ⟨E,by decide,?_⟩;simp [lift]
  · refine ⟨G,by decide,?_⟩;simp [lift]
  · refine ⟨A,by decide,?_⟩;simp [lift]
end
end Second.Charts
namespace Second.Charts
open Second.Rect Finset
open scoped Classical
noncomputable section
variable {q : List F} {p d : Frame} {m o : ℝ} {S : Finset ℝ} {g : ℝ → ℝ}
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
def src (v : F) : F :=
  ⟨(1+v.x-v.e-v.f)/2,(v.y-v.x)/2,v.e,v.f,0⟩
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
def centre (p : Frame) (m a : ℝ) : Frame :=
  ⟨(p.x-p.y)/2,p.y/2,p.e-p.x/2,p.g-p.x/2,a-(m+p.x/2)⟩
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
theorem centre_law (p : Frame) (m a : ℝ) {v : F} (hv : v ∈ grid) :
    (m+p.x/2)+atF (centre p m a) v = m+atF p (src v) := by
  have nums : ∀ v ∈ grid, 2*(src v).x = 1+v.x-v.e-v.f ∧
      2*(src v).y = v.y-v.x ∧ (src v).e=v.e ∧ (src v).f=v.f ∧ (src v).a=0 ∧ v.a=0 :=
    by decide +kernel
  obtain ⟨x,y,e,f,k,l⟩ := nums _ hv
  have xx : 2*((src v).x:ℝ) = 1+(v.x:ℝ)-v.e-v.f := by exact_mod_cast x
  have yy : 2*((src v).y:ℝ) = (v.y:ℝ)-v.x := by exact_mod_cast y
  unfold atF centre
  rw [k,l,e,f]
  push_cast
  linear_combination (-p.x/2)*xx + (-p.y/2)*yy
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
theorem box_rectangle (r : Realised S box) : Rectangle S := by
  obtain ⟨p,m,rep,inj⟩ := r
  intro a
  refine ⟨centre p m a,m+p.x/2,?_,by simp [centre]⟩
  have fw : ∀ v ∈ grid, src v ∈ box := by decide +kernel
  have bw : ∀ u ∈ box, ∃ v ∈ grid, src v=u := by decide +kernel
  constructor
  · intro z
    rw [rep]
    constructor
    · rintro ⟨u,hu,ez⟩
      obtain ⟨v,hv,rfl⟩ := bw _ hu
      exact ⟨_,hv,(centre_law p m a hv).trans ez⟩
    rintro ⟨v,hv,ez⟩
    exact ⟨_,fw _ hv,(centre_law p m a hv).symm.trans ez⟩
  intro u hu v hv eq
  obtain ⟨i,hi,row⟩ := List.mem_flatMap.mp hu
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp row
  obtain ⟨k,hk,row⟩ := List.mem_flatMap.mp hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp row
  have test : ∀ i ∈ grid, ∀ j ∈ grid, ∀ k ∈ grid, ∀ l ∈ grid,
      src i-src j=src k-src l → i-j=k-l := by decide +kernel
  rw [at_sub,at_sub] at eq
  apply test _ hi _ hj _ hk _ hl
  apply inj _ (mem_dd (fw _ hi) (fw _ hj)) _ (mem_dd (fw _ hk) (fw _ hl))
  rw [at_sub,at_sub]
  linarith [centre_law p m a hi,centre_law p m a hj,centre_law p m a hk,centre_law p m a hl]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
def Small (S : Finset ℝ) : Prop := ∃ q ∈ triple ++ plane, Realised S q
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
theorem classify (sel : Fan.Selected S) (ns : S.card=6) (two : Two S)
    (nr : ¬ Rectangle S) : Small S := by
  obtain ⟨g,sg⟩ := shadow_exists sel
  obtain ⟨p,d,m,o,h⟩ := free_exists sel g
  rcases descend h ns (by decide) sg checked5_0 with seen|⟨q,hq,obs⟩
  · exact (no_thin (.inl rfl) two seen).elim
  have child : ∃ q' ∈ triple, Seen S g q' := by
    obtain ⟨p',d',m',o',h'⟩ := obs
    simp only [high,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · exact (descend h' ns (by decide) sg checked4_0).resolve_left
        (no_thin (.inr rfl) two)
    exact (descend h' ns (by decide) sg checked4_1).resolve_left
      (fun e => nr (box_rectangle e))
  obtain ⟨v,hv,u,w,k,t,tbl⟩ := child
  obtain ⟨ws,c⟩ := triple_checks hv
  rcases descend tbl ns (triple_vars _ hv).1 sg c with seen|⟨r,hr,obs⟩
  · exact ⟨v,List.mem_append_left _ hv,seen⟩
  exact ⟨r,List.mem_append_right _ hr,plane_complete hr sg ns obs⟩
end
end Second.Charts

namespace Second
open Finset
open scoped Classical
noncomputable section

private theorem charts_to_small_expr {S : Finset ℝ}
    (h : Charts.Small S) : (∃ q ∈ (((List.range 14).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x95a95e96742143742a41641e422413434425134419 : Nat) >>> ((2*i+k)*6)) &&& 63; (Int.ofNat (v/12)-2,Int.ofNat ((v/3)%4)-1,Int.ofNat (v%3)-1); [(0,0,0),(1,0,0),(0,1,0),(0,0,1),d 0,d 1]) ++ ((List.range 64).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x56b4eab89160c34aadaa556d57ab6b115b582adac24ab60ab59115a55aad62d56b1e2b87315c3a4ae1a5570d22b86d55c358ad8bd56e912b74c55ba7aadd2e56ea22b82b55ba54add2356e9ab06ad95ba78add2d56e5aab750d1c3a88e192470e92387151c34a8e1aaa64d1a3876d1c3940e1a3470c5a387311c35a8e1a2470cda3864d1c3488e1b5470d623872d1c3744e9c356e56ab652d59b96ad94256ca1b156d55b2748d5c3 : Nat) >>> ((3*i+k)*7)) &&& 127; (Int.ofNat (v/8)-6,Int.ofNat (v%8)-3,0); [(0,0,0),(1,0,0),(0,1,0),d 0,d 1,d 2])), ∃ x y e m : ℝ, (∀ z, z ∈ S ↔ ∃ u ∈ q, m+((u.1:ℝ)*x+(u.2.1:ℝ)*y+(u.2.2:ℝ)*e)=z) ∧ ∀ a ∈ q, ∀ b ∈ q, ∀ c ∈ q, ∀ d ∈ q, ((a.1:ℝ)-b.1)*x+((a.2.1:ℝ)-b.2.1)*y+((a.2.2:ℝ)-b.2.2)*e=((c.1:ℝ)-d.1)*x+((c.2.1:ℝ)-d.2.1)*y+((c.2.2:ℝ)-d.2.2)*e → (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)=(c.1-d.1,c.2.1-d.2.1,c.2.2-d.2.2)) := by
  have hdec : (((List.range 14).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x95a95e96742143742a41641e422413434425134419 : Nat) >>> ((2*i+k)*6)) &&& 63; (Int.ofNat (v/12)-2,Int.ofNat ((v/3)%4)-1,Int.ofNat (v%3)-1); [(0,0,0),(1,0,0),(0,1,0),(0,0,1),d 0,d 1]) ++ ((List.range 64).map fun i => let d : Nat → Int × Int × Int := fun k => let v := ((0x56b4eab89160c34aadaa556d57ab6b115b582adac24ab60ab59115a55aad62d56b1e2b87315c3a4ae1a5570d22b86d55c358ad8bd56e912b74c55ba7aadd2e56ea22b82b55ba54add2356e9ab06ad95ba78add2d56e5aab750d1c3a88e192470e92387151c34a8e1aaa64d1a3876d1c3940e1a3470c5a387311c35a8e1a2470cda3864d1c3488e1b5470d623872d1c3744e9c356e56ab652d59b96ad94256ca1b156d55b2748d5c3 : Nat) >>> ((3*i+k)*7)) &&& 127; (Int.ofNat (v/8)-6,Int.ofNat (v%8)-3,0); [(0,0,0),(1,0,0),(0,1,0),d 0,d 1,d 2])) =
      (Charts.triple ++ Charts.plane).map
        (fun q => q.map (fun v => (v.x, v.y, v.e))) := by decide +kernel
  have hfa : ∀ q0 ∈ Charts.triple ++ Charts.plane,
      ∀ v ∈ q0, v.f = 0 ∧ v.a = 0 := by decide +kernel
  obtain ⟨q0, hq0, p, m, hcov, hinj⟩ := h
  refine ⟨q0.map (fun v => (v.x, v.y, v.e)),
    hdec ▸ List.mem_map.mpr ⟨q0, hq0, rfl⟩, p.x, p.y, p.e, m, ?_, ?_⟩
  · intro z
    rw [hcov]
    constructor
    · rintro ⟨v, hv, hv_eq⟩
      obtain ⟨hf, ha⟩ := hfa q0 hq0 v hv
      exact ⟨(v.x, v.y, v.e), List.mem_map.mpr ⟨v, hv, rfl⟩,
        by simpa [Rect.atF, hf, ha] using hv_eq⟩
    · rintro ⟨u, hu, hu_eq⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      obtain ⟨hf, ha⟩ := hfa q0 hq0 v hv
      exact ⟨v, hv, by simpa [Rect.atF, hf, ha] using hu_eq⟩
  · intro u hu v hv w hw t ht heq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hfa', haa'⟩ := hfa q0 hq0 a ha
    obtain ⟨hfb', hab'⟩ := hfa q0 hq0 b hb
    obtain ⟨hfc', hac'⟩ := hfa q0 hq0 c hc
    obtain ⟨hfd', had'⟩ := hfa q0 hq0 d hd
    have hab : Rect.atF p (a - b) = Rect.atF p (c - d) := by
      rw [Rect.at_sub, Rect.at_sub]
      simp only [Rect.atF, hfa', hfb', hfc', hfd', haa', hab', hac', had',
        Int.cast_zero, zero_mul, add_zero]
      linarith
    have hsub := hinj (a - b) (Rect.mem_dd ha hb) (c - d) (Rect.mem_dd hc hd) hab
    exact Prod.ext (congrArg Rect.F.x hsub)
      (Prod.ext (congrArg Rect.F.y hsub) (congrArg Rect.F.e hsub))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2000 in
theorem transfer_to_small : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro A B S C na nb ns sub nc no L K ln kn balance wide perm target coh
  have cap : (A.filter fun t => t + L ∈ B).card ≤ 5 := by
    by_contra! many
    exact OMA.S_g_gasca_maeztu_7.Anchor.Plus.closed_of_trials ln ns nc na nb sub
      many balance perm (fun x hx => ⟨fun e => no (e ▸ hx), target x hx⟩) coh
  have notShort := no_short na nb ns sub nc no ln balance wide target coh
  have pair := internal (A := A) (B := B) (S := S) (C := C) (L := L)
    (by rw [na, ns]) (by rw [nb, ns]) sub (fun x hx => (target x hx).2.1) balance wide
  rw [← and_or_left] at pair
  obtain ⟨a, ha, eqA⟩ := one_extra (show A.card = S.card + 1 by rw [na, ns])
    (sub.trans inter_subset_left)
  obtain ⟨b, hb, eqB⟩ := one_extra (show B.card = S.card + 1 by rw [nb, ns])
    (sub.trans inter_subset_right)
  rw [eqA] at balance wide cap perm target na sub
  rw [eqB] at balance wide cap perm target nb sub
  rw [sum_insert ha, sum_insert hb, id_eq, id_eq] at balance
  have bal : b - a = L + C.sum id := by linarith
  have rich := fun x hx => (target x hx).2.1
  have sumL : L = (insert b S).sum id - (insert a S).sum id - C.sum id := by
    rw [sum_insert ha, sum_insert hb, id_eq, id_eq]; linarith
  have neg := adverse na nb ns sub nc no ln sumL perm rich
  obtain ⟨f, eqIm, inj, ok, law⟩ := assign ns nc ln kn (fun x hx => (target x hx).1) coh
  have all : ∀ s ∈ S, ∃ t ∈ C, s * (t + L) = K * t := fun s hs =>
    ⟨f s, eqIm ▸ mem_image_of_mem f hs, law s hs⟩
  have long : ¬ Eight.Short8 S := by
    rintro ⟨r, h, hn, fit⟩
    obtain ⟨u, g, d, p, nz, lg, pos, hu, hr, _, de⟩ := Eight.place8 ns hn ln fit
    by_cases eq : d = 8
    · subst d
      norm_num at pos hr
      exact Eight.no_eight ns nc no nz lg p pos hu hr pair.1 all ha hb bal wide perm target
    apply notShort
    refine ⟨u, g, nz, fun s hs => ?_⟩
    obtain ⟨i, j, k⟩ := pos s hs
    exact ⟨p s, i, by omega, k⟩
  have avoid : ¬ Rays.Hits S f L := by
    rintro ⟨i, hi, j, hj, k, hk, h⟩
    exact Rays.excluded (law i hi) (law j hj) (law k hk) h
  have shift := Eight.short_shift ha hb (by rw [card_insert_of_notMem ha, ns])
    (by rw [card_insert_of_notMem hb, ns]) nc (L := L)
    (by rw [sum_insert ha, sum_insert hb, id_eq, id_eq]; linarith) wide perm
  have np := Fixed.no_place Fixed.verified ns no pair.1 pair.2 shift f eqIm law bal target
  have two := other_step nc no rich
  have selected := Fan.select Fan.verified ns ln long np two
  have nr := Rect.no_rectangle ns nc ln kn no ha hb bal pair.1 f eqIm law wide perm target
  have sm := Charts.classify selected ns two nr
  exact ⟨f, a, b, ha, hb, eqA, eqB, eqIm, inj, law, pair.1, charts_to_small_expr sm⟩

end
end Second

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := Second.transfer_to_small
