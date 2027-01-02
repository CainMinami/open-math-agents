import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @KirAnRumyantsev1 for the joint degree reconstruction lemmas through same_jhist and compact_rev_wf.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/414337
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
abbrev Rel (V : Type) := V → V → Prop
def bit (p : Prop) : ℕ := if p then 1 else 0
def inc (A : Rel V) (x : V) := ∑ y, bit (A y x)
def edges (A : Rel V) := ∑ x, inc A x
abbrev Rest (a : V) := {v : V // v ≠ a}
def cardRel (A : Rel V) (a : V) : Rel (Rest a) := fun x y => A x y
def Iso (A : Rel V) (B : Rel W) := ∃ e : V ≃ W, ∀ x y, A x y ↔ B (e x) (e y)
noncomputable def ins (a : V) : Option (Rest a) ≃ V :=
  ((Equiv.optionSubtype a).symm (Equiv.refl _)).val
omit [Fintype V] in
@[simp] theorem ins_none (a : V) : ins a none = a := rfl
omit [Fintype V] in
@[simp] theorem ins_some (a : V) (x : Rest a) : ins a (some x) = x := rfl
theorem split {M : Type} [AddCommMonoid M] (f : V → M) (a : V) : (∑ x, f x) = f a + ∑ x : Rest a, f x := by
  calc _ = ∑ x, f (ins a x) := ((ins a).sum_comp f).symm
       _ = _ := by rw [Fintype.sum_option]; rfl

theorem inc_split (A : Rel V) (a : V) (x : Rest a) :
    inc A x = bit (A a x) + inc (cardRel A a) x := split _ a

theorem inc_iso (A : Rel V) (B : Rel W) (e : V ≃ W) (h : ∀ x y, A x y ↔ B (e x) (e y))
    (y : V) : inc A y = inc B (e y) := by
  unfold inc
  rw [← e.sum_comp (fun z => bit (B z (e y)))]
  exact Finset.sum_congr rfl fun x _ => congrArg bit (propext (h x y))
def z (p : Prop) : ℤ := if p then 1 else 0
theorem cast_bit (p : Prop) : (bit p : ℤ) = z p := by by_cases h : p <;> simp [h,bit,z]
theorem total_z (A : Rel V) (x : V) : (∑ a, z (A a x)) = (inc A x : ℤ) := by
  simp [inc,cast_bit]
end
end GapDeck
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
def out (A : Rel V) := inc (Function.swap A)
def jhist (A : Rel V) (i j : ℕ) := ∑ x, z (inc A x = i ∧ out A x = j)
def jlift (A : Rel V) (i j : ℕ) (a x : V) :=
  if a = x then (0 : ℤ)
  else z (inc A x = i + bit (A a x) ∧ out A x = j + bit (A x a))

theorem out_split (A : Rel V) (a : V) (x : Rest a) :
    out A x = bit (A x a) + out (cardRel A a) x := inc_split (Function.swap A) a x

theorem jlift_sum (A : Rel V) (i j : ℕ) (a : V) :
    (∑ x, jlift A i j a x) = jhist (cardRel A a) i j := by
  rw [split (jlift A i j a) a]
  simp only [jlift, ite_true, eq_self, zero_add,jhist]
  apply sum_congr rfl
  intro x _
  rw [if_neg (Ne.symm x.property),inc_split A a x,out_split A a x]
  congr 1
  apply propext
  omega

theorem jexpanded (A : Rel V) (wa : WellFounded A) (i j : ℕ) (a x : V) :
    jlift A i j a x =
      z (inc A x = i ∧ out A x = j) * (1 - z (A a x) - z (A x a)) +
      z (inc A x = i+1 ∧ out A x = j) * z (A a x) +
      z (inc A x = i ∧ out A x = j+1) * z (A x a) -
      (if a=x then z (inc A x = i ∧ out A x = j) else 0) := by
  have nr : ∀ a, ¬ A a a := fun a => wa.irrefl.irrefl a
  by_cases e : a=x
  · subst x
    simp [jlift,z,nr]
  · have asym : A a x → ¬ A x a := by
      intro h1 h2
      exact wa.transGen.irrefl.irrefl a
        ((Relation.TransGen.single h1).trans (Relation.TransGen.single h2))
    by_cases h : A a x
    · simp [jlift,bit,z,e,h,asym h]
    · by_cases k : A x a <;> simp [jlift,bit,z,e,h,k]

theorem jcolumn (A : Rel V) (wa : WellFounded A) (i j : ℕ) (x : V) :
    (∑ a, jlift A i j a x) =
     z (inc A x = i ∧ out A x = j) * ((Fintype.card V : ℤ) - 1 - i - j) +
     z (inc A x = i+1 ∧ out A x = j) * (i+1 : ℤ) +
     z (inc A x = i ∧ out A x = j+1) * (j+1 : ℤ) := by
  simp_rw [jexpanded A wa]
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    sum_sub_distrib,sum_sub_distrib,total_z,total_z (Function.swap A)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  change z (inc A x = i ∧ out A x = j) * ((Fintype.card V : ℤ) - inc A x - out A x) +
    z (inc A x = i+1 ∧ out A x = j) * (inc A x : ℤ) +
    z (inc A x = i ∧ out A x = j+1) * (out A x : ℤ) - z (inc A x=i ∧ out A x=j) = _
  by_cases h0 : inc A x = i ∧ out A x = j
  · simp [z,h0]
    ring
  · by_cases h1 : inc A x = i+1 ∧ out A x = j
    · simp [z,h1]
    · by_cases h2 : inc A x = i ∧ out A x = j+1
      · simp [z,h2]
      · simp [z,h0,h1,h2]

def jt (A : Rel V) (i j : ℕ) := ∑ a, jhist (cardRel A a) i j
theorem jrecur (A : Rel V) (wa : WellFounded A) (i j : ℕ) :
    jt A i j = ((Fintype.card V : ℤ)-1-i-j)*jhist A i j +
      (i+1 : ℤ)*jhist A (i+1) j + (j+1 : ℤ)*jhist A i (j+1) := by
  unfold jt
  simp_rw [←jlift_sum A i j]
  rw [sum_comm]
  simp_rw [jcolumn A wa]
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul,←sum_mul]
  unfold jhist
  ring

theorem jhist_iso (A : Rel V) (B : Rel W) (e : V ≃ W)
    (he : ∀ x y, A x y ↔ B (e x) (e y)) (i j : ℕ) : jhist A i j = jhist B i j := by
  unfold jhist
  rw [←e.sum_comp (fun y => z (inc B y = i ∧ out B y = j))]
  apply sum_congr rfl
  intro x _
  rw [inc_iso A B e he x]
  have h := inc_iso (Function.swap A) (Function.swap B) e (fun x y => he y x) x
  exact congrArg (fun v => z (inc B (e x) = i ∧ v = j)) h

-- Top two diagonals, not all coefficients: enough to kill the formal
-- homogeneous ambiguity in two-variable degree deletion.
theorem joint_kernel (n : ℕ) (hn : 9 ≤ n) (d : ℕ → ℕ → ℤ)
    (high : ∀ i j, n ≤ i+j → d i j = 0)
    (top : ∀ i j, i+j=n-1 → -1 ≤ d i j ∧ d i j ≤ 1)
    (near : ∀ i j, i+j=n-2 → -2 ≤ d i j ∧ d i j ≤ 2)
    (r : ∀ i j, ((n:ℤ)-1-i-j)*d i j + (i+1:ℤ)*d (i+1) j + (j+1:ℤ)*d i (j+1) = 0) :
    ∀ i j, d i j = 0 := by
  have tzero : ∀ i, i ≤ n-1 → d i (n-1-i) = 0 := by
    intro i hi
    induction i with
    | zero =>
      have h := r 0 (n-2)
      have t := top 0 (n-1) (by omega)
      have t' := top 1 (n-2) (by omega)
      have ne := near 0 (n-2) (by omega)
      have e : (n:ℤ)-1-(n-2:ℕ) = 1 := by omega
      have e' : n-2+1 = n-1 := by omega
      simp only [Nat.cast_zero,sub_zero,zero_add,one_mul,e,e'] at h
      by_contra bad
      simp only [Nat.sub_zero] at bad
      rcases lt_or_gt_of_ne bad with hneg|hpos
      · have val : d 0 (n-1) = -1 := by omega
        rw [val] at h
        nlinarith
      · have val : d 0 (n-1) = 1 := by omega
        rw [val] at h
        nlinarith
    | succ i ih =>
      have iz := ih (by omega)
      have h := r i (n-2-i)
      have ne := near i (n-2-i) (by omega)
      have ti := top (i+1) (n-2-i) (by omega)
      have ec : (n:ℤ)-1-i-(n-2-i:ℕ) = 1 := by omega
      have e1 : n-2-i+1=n-1-i := by omega
      have e2 : n-1-(i+1)=n-2-i := by omega
      rw [ec,e1,iz,mul_zero,add_zero,one_mul] at h
      rw [e2]
      by_cases small : i+1 ≤ 2
      · have h' := r (i+1) (n-3-i)
        have ne' := near (i+1) (n-3-i) (by omega)
        have ti' := top (i+2) (n-3-i) (by omega)
        have ec' : (n:ℤ)-1-(i+1:ℕ)-(n-3-i:ℕ) = 1 := by omega
        have e3 : n-3-i+1=n-2-i := by omega
        rw [ec',e3,one_mul] at h'
        by_contra bad
        rcases lt_or_gt_of_ne bad with hneg|hpos
        · have val : d (i+1) (n-2-i) = -1 := by omega
          rw [val] at h'
          have bound := mul_le_mul_of_nonneg_left ti'.2 (show (0:ℤ) ≤ (i+1:ℕ)+1 by positivity)
          nlinarith
        · have val : d (i+1) (n-2-i) = 1 := by omega
          rw [val] at h'
          have bound := mul_le_mul_of_nonneg_left ti'.1 (show (0:ℤ) ≤ (i+1:ℕ)+1 by positivity)
          nlinarith
      · by_contra bad
        rcases lt_or_gt_of_ne bad with hneg|hpos
        · have val : d (i+1) (n-2-i) = -1 := by omega
          rw [val] at h
          omega
        · have val : d (i+1) (n-2-i) = 1 := by omega
          rw [val] at h
          omega
  have term : ∀ i j, i+j ≥ n-1 → d i j = 0 := by
    intro i j h
    by_cases h' : n ≤ i+j
    · exact high i j h'
    · have eq : n-1-i = j := by omega
      simpa only [eq] using tzero i (by omega)
  have lower (k : ℕ) : ∀ i j, n-1 ≤ i+j+k → d i j = 0 := by
    induction k with
    | zero => intro i j h; exact term i j (by omega)
    | succ k ih =>
      intro i j h
      by_cases h' : n-1 ≤ i+j+k
      · exact ih i j h'
      · have h1 := ih (i+1) j (by omega)
        have h2 := ih i (j+1) (by omega)
        have hh := r i j
        rw [h1,h2,mul_zero,mul_zero,add_zero,add_zero] at hh
        exact (mul_eq_zero.mp hh).resolve_left (by omega)
  intro i j
  exact lower n i j (by omega)
end
end GapDeck
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical

def RankCarrier (n : ℕ) := Fin n

theorem topo_rank {n : ℕ} (A : Rel (Fin n)) (wa : WellFounded A) :
    ∃ e : Equiv.Perm (Fin n), ∀ x y, A x y → e x < e y := by
  let T (a b : RankCarrier n) := Relation.TransGen A (show Fin n from a) (show Fin n from b)
  have ir (a : RankCarrier n) : ¬ T a a := wa.transGen.irrefl.irrefl (show Fin n from a)
  let _ : PartialOrder (RankCarrier n) :=
    { le := fun a b => a = b ∨ T a b
      lt := fun a b => (a = b ∨ T a b) ∧ ¬ (b = a ∨ T b a)
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun a => Or.inl rfl
      le_trans := by
        intro a b c ab bc
        rcases ab with rfl|ab
        · exact bc
        rcases bc with rfl|bc
        · exact Or.inr ab
        · exact Or.inr (ab.trans bc)
      le_antisymm := by
        intro a b ab ba
        rcases ab with eq|ab
        · exact eq
        rcases ba with eq|ba
        · exact eq.symm
        · exact False.elim (ir a (ab.trans ba)) }
  let E := LinearExtension (RankCarrier n)
  let f : Fin n ≃ E :=
    ⟨fun x => x, fun y => y, fun _ => rfl, fun _ => rfl⟩
  let _ : Fintype E := Fintype.ofEquiv _ f
  let _ : LinearOrder E := inferInstanceAs (LinearOrder (LinearExtension (RankCarrier n)))
  have hcard : Fintype.card E = n := by
    rw [←Fintype.card_congr f,Fintype.card_fin]
  let g : Fin n ≃o E := Fintype.orderIsoFinOfCardEq E hcard
  refine ⟨f.trans g.symm.toEquiv, fun x y h => ?_⟩
  have ne : f x ≠ f y := by
    intro eq
    have := f.injective eq
    subst y
    exact wa.irrefl.irrefl x h
  have le : (show RankCarrier n from x) ≤ (show RankCarrier n from y) := Or.inr (Relation.TransGen.single h)
  have he0 := (toLinearExtension : RankCarrier n →o E).monotone le
  have he : f x ≤ f y := he0
  exact g.symm.strictMono (lt_of_le_of_ne he ne)

theorem sum_bit_filter {V : Type} [Fintype V] (f : V → Prop) :
    (∑ x, bit (f x)) = (univ.filter f).card := by
  rw [card_eq_sum_ones,sum_filter]
  rfl

theorem rank_bounds {n : ℕ} (A : Rel (Fin n)) (e : Equiv.Perm (Fin n))
    (h : ∀ x y, A x y → e x < e y) (x : Fin n) :
    inc A x ≤ (e x : ℕ) ∧ inc (Function.swap A) x ≤ n - 1 - (e x : ℕ) := by
  constructor
  · rw [inc,sum_bit_filter]
    calc
      _ = ((univ.filter fun y => A y x).map e.toEmbedding).card := (card_map _).symm
      _ ≤ (Iio (e x)).card := card_le_card (by
        intro y hy
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
        exact mem_Iio.mpr (h u x ((mem_filter.mp hu).2)))
      _ = _ := Fin.card_Iio _
  · rw [inc,sum_bit_filter]
    calc
      _ = ((univ.filter fun y => A x y).map e.toEmbedding).card := (card_map _).symm
      _ ≤ (Ioi (e x)).card := card_le_card (by
        intro y hy
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
        exact mem_Ioi.mpr (h x u ((mem_filter.mp hu).2)))
      _ = _ := Fin.card_Ioi _

theorem rank_bucket {n : ℕ} (A : Rel (Fin n)) (wa : WellFounded A) (i j : ℕ) :
    (univ.filter (fun x => inc A x = i ∧ inc (Function.swap A) x = j)).card ≤ n-i-j := by
  obtain ⟨e,he⟩ := topo_rank A wa
  let s : Finset (Fin n) := univ.filter (fun x => inc A x = i ∧ inc (Function.swap A) x = j)
  let t : Finset ℕ := (s.map e.toEmbedding).map Fin.valEmbedding
  have ht : t ⊆ Ico i (n-j) := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    have hx' := (mem_filter.mp hx).2
    have rb := rank_bounds A e he x
    rw [hx'.1,hx'.2] at rb
    have vv := (e x).isLt
    apply mem_Ico.mpr
    change i ≤ (e x : ℕ) ∧ (e x : ℕ) < n-j
    omega
  calc s.card = t.card := by simp [t]
       _ ≤ (Ico i (n-j)).card := card_le_card ht
       _ = n-i-j := by rw [Nat.card_Ico]; omega

end
end GapDeck
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

theorem jhist_card {n : ℕ} (A : Rel (Fin n)) (i j : ℕ) :
    jhist A i j = ((univ.filter fun x => inc A x = i ∧ out A x = j).card : ℤ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum,Finset.sum_filter]
  push_cast
  unfold jhist z
  apply sum_congr rfl
  intro x _
  split <;> simp_all

theorem jt_iso (A : Rel V) (B : Rel W) (m : V ≃ W)
    (cards : ∀ a, Iso (cardRel A a) (cardRel B (m a))) (i j : ℕ) :
    jt A i j = jt B i j := by
  unfold jt
  rw [←m.sum_comp (fun b => jhist (cardRel B b) i j)]
  apply sum_congr rfl
  intro a _
  obtain ⟨e,he⟩ := cards a
  exact jhist_iso _ _ e he i j

theorem same_jhist {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n))
    (wa : WellFounded A) (wb : WellFounded B)
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ a, Iso (cardRel A a) (cardRel B (m a))) :
    ∀ i j, jhist A i j = jhist B i j := by
  obtain ⟨m,hm⟩ := deck
  let d (i j : ℕ) := jhist A i j - jhist B i j
  have abounds (i j : ℕ) (G : Rel (Fin n)) (wg : WellFounded G) :
      0 ≤ jhist G i j ∧ jhist G i j ≤ ((n-i-j : ℕ) : ℤ) := by
    rw [jhist_card]
    refine ⟨by positivity, ?_⟩
    exact_mod_cast rank_bucket G wg i j
  have dr (i j : ℕ) :
      ((n:ℤ)-1-i-j)*d i j + (i+1:ℤ)*d (i+1) j + (j+1:ℤ)*d i (j+1) = 0 := by
    have e := jt_iso A B m hm i j
    rw [jrecur A wa,jrecur B wb,Fintype.card_fin] at e
    dsimp [d]
    linear_combination e
  have hz : ∀ i j, d i j = 0 := by
    apply joint_kernel n hn d _ _ _ dr
    · intro i j h
      have ha := abounds i j A wa
      have hb := abounds i j B wb
      have eq : n-i-j=0 := by omega
      rw [eq] at ha hb
      dsimp [d]
      omega
    · intro i j h
      have ha := abounds i j A wa
      have hb := abounds i j B wb
      have eq : n-i-j=1 := by omega
      rw [eq] at ha hb
      dsimp [d]
      omega
    · intro i j h
      have ha := abounds i j A wa
      have hb := abounds i j B wb
      have eq : n-i-j=2 := by omega
      rw [eq] at ha hb
      dsimp [d]
      omega
  intro i j
  have h := hz i j
  dsimp [d] at h
  omega

end
end GapDeck
namespace GapDeck
theorem compact_rev_wf {V : Type} [Fintype V] (A : Rel V) (wa : WellFounded A) : WellFounded (Function.swap A) := by
  let T := Function.swap (Relation.TransGen A)
  have : IsTrans V T := ⟨fun _ _ _ a b => b.trans a⟩
  have : Std.Irrefl T := ⟨fun x => wa.transGen.irrefl.irrefl x⟩
  exact Subrelation.wf (fun edge => Relation.TransGen.single edge : Subrelation (Function.swap A) T)
    (Finite.wellFounded_of_trans_of_irrefl T)
end GapDeck
open OMA.S_mo_105613 Finset
namespace MarkedCard
noncomputable section
open Classical
variable {V W : Type} {n : ℕ}

abbrev Map5 (M : Fin 5 → Fin 5 → Prop) (A : V → V → Prop) :=
  {f : Fin 5 → V // ∀ x y, M x y → A (f x) (f y)}

def weight [DecidableEq V] (n : ℕ) (f : Fin 5 → V) : ℚ := (↑(n - (univ.image f).card) : ℚ)⁻¹

lemma weight_comp [DecidableEq V] [DecidableEq W] (n : ℕ) (e : V → W) (he : Function.Injective e) (f : Fin 5 → V) :
    weight n (e ∘ f) = weight n f := by
  unfold weight
  rw [← image_image,card_image_of_injective _ he]

def mapsIso (M : Fin 5 → Fin 5 → Prop) {A : V → V → Prop} {B : W → W → Prop}
    (e : V ≃ W) (h : ∀ x y, A x y ↔ B (e x) (e y)) : Map5 M A ≃ Map5 M B :=
  Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) e) (fun f =>
    forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => h (f x) (f y))

def avoiding (M : Fin 5 → Fin 5 → Prop) (A : Fin n → Fin n → Prop) (v : Fin n) :
    Map5 M (deleteVertex A v) ≃ {f : Map5 M A // v ∉ univ.image f.val} where
  toFun f := ⟨⟨fun i => (f.val i).val,f.property⟩,by
    simp only [mem_image]
    rintro ⟨i,_,e⟩
    exact (f.val i).property e⟩
  invFun f := ⟨fun i => ⟨f.val.val i,fun eq => f.property (mem_image.mpr ⟨i,mem_univ _,eq⟩)⟩,
    f.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- Each map occurs on exactly n minus its image size cards.
lemma normalize (hn : 9 ≤ n) (M : Fin 5 → Fin 5 → Prop) (A : Fin n → Fin n → Prop) :
    (∑ v, ∑ f : Map5 M (deleteVertex A v), weight n f.val) = (Nat.card (Map5 M A) : ℚ) := by
  have one (v : Fin n) :
      (∑ f : Map5 M (deleteVertex A v), weight n f.val) =
      ∑ f : Map5 M A, if v ∉ univ.image f.val then weight n f.val else 0 := by
    rw [← sum_filter, sum_subtype _ (p := fun f : Map5 M A => v ∉ univ.image f.val)
      (by simp)]
    exact Fintype.sum_equiv (avoiding M A v) _ _ (fun f =>
      (weight_comp n Subtype.val Subtype.val_injective f.val).symm)
  simp_rw [one]
  rw [sum_comm,Nat.card_eq_fintype_card]
  have each (f : Map5 M A) :
      (∑ v, if v ∉ univ.image f.val then weight n f.val else 0) = 1 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have eq : univ.filter (fun v => v ∉ univ.image f.val) = (univ.image f.val)ᶜ := by
      ext; simp
    rw [eq,card_compl,Fintype.card_fin,weight]
    apply mul_inv_cancel₀
    have le : (univ.image f.val).card ≤ 5 := card_image_le.trans (by simp)
    exact_mod_cast (show n - (univ.image f.val).card ≠ 0 by omega)
  simp_rw [each]
  simp

lemma sameMaps (hn : 9 ≤ n) {A B : Fin n → Fin n → Prop} (hd : HaveSameDeck A B)
    (M : Fin 5 → Fin 5 → Prop) : Nat.card (Map5 M A) = Nat.card (Map5 M B) := by
  obtain ⟨e,he⟩ := hd
  apply Nat.cast_injective (R := ℚ)
  rw [← normalize hn,← normalize hn]
  refine Fintype.sum_equiv e _ _ fun v => ?_
  obtain ⟨u,hu⟩ := he v
  exact Fintype.sum_equiv (mapsIso M u hu) _ _
    (fun f => (weight_comp n u u.injective f.val).symm)

end
end MarkedCard

namespace MarkedCard
noncomputable section
open Classical
variable {V W I : Type} [Fintype V]

-- A color-preserving matching between two markings can be chosen to
-- fix every fiber on which the old marking is constant.
lemma shuffle (R : V → V → Prop) (r : V → I) (c d : V → Fin 3)
    (twins : ∀ x y, r x = r y → c x ≠ c y → ∀ z, (R x z ↔ R y z) ∧ (R z x ↔ R z y))
    (eq : ∀ i t, Nat.card {x // r x = i ∧ c x = t} = Nat.card {x // r x = i ∧ d x = t}) :
    ∃ e : V ≃ V, (∀ x, d (e x) = c x) ∧ ∀ x y, R x y ↔ R (e x) (e y) := by
  let F := fun x => (r x,c x)
  let H := fun x => (r x,d x)
  have size (i : I × Fin 3) : Fintype.card {x // F x = i} = Fintype.card {x // H x = i} := by
    obtain ⟨i,t⟩ := i
    simpa [F,H,Nat.card_eq_fintype_card] using eq i t
  let e := Equiv.ofFiberEquiv fun i => Fintype.equivOfCardEq (size i)
  have key (x) : r (e x) = r x ∧ d (e x) = c x :=
    Prod.mk.inj (show H (e x) = F x from Equiv.ofFiberEquiv_map _ _)
  let P := fun i => ∃ x y, r x = i ∧ r y = i ∧ c x ≠ c y
  have inv (x) : r (e.symm x) = r x := by simpa using (key (e.symm x)).1.symm
  let u : V ≃ V :=
    { toFun := fun x => if P (r x) then e x else x
      invFun := fun x => if P (r x) then e.symm x else x
      left_inv := fun x => by
        by_cases h : P (r x) <;> simp [h,(key x).1]
      right_inv := fun x => by
        by_cases h : P (r x) <;> simp [h,inv x] }
  have move (x z) : (R x z ↔ R (u x) z) ∧ (R z x ↔ R z (u x)) := by
    change (R x z ↔ R (if P (r x) then e x else x) z) ∧
      (R z x ↔ R z (if P (r x) then e x else x))
    split
    · rename_i h
      by_cases ne : c x ≠ c (e x)
      · exact twins x (e x) (key x).1.symm ne z
      obtain ⟨l,m,hl,hm,neq⟩ := h
      obtain ⟨y,hy,diff⟩ : ∃ y, r y = r x ∧ c x ≠ c y := by
        by_cases a : c x = c l
        · exact ⟨m,hm,a.symm ▸ neq⟩
        · exact ⟨l,hl,a⟩
      have a := twins x y hy.symm diff z
      have b := twins y (e x) (hy.trans (key x).1.symm) (by grind) z
      exact ⟨a.1.trans b.1,a.2.trans b.2⟩
    · exact ⟨Iff.rfl,Iff.rfl⟩
  refine ⟨u,?_,fun x y => (move x y).1.trans (move y (u x)).2⟩
  intro x
  change d (if P (r x) then e x else x) = c x
  split
  · exact (key x).2
  · rename_i h
    have same : c (e.symm x) = c x := by
      by_contra no
      exact h ⟨_,x,inv x,rfl,no⟩
    simpa using (key (e.symm x)).2.trans same

end
end MarkedCard

namespace MarkedCard
noncomputable section
open Classical GapDeck
variable {V W : Type} {n : ℕ}

def hist (A : V → V → Prop) (i j : ℕ) :=
  Nat.card {x // Nat.card {y // A y x} = i ∧ Nat.card {y // A x y} = j}

lemma histIso {A : V → V → Prop} {B : W → W → Prop} (e : V ≃ W)
    (he : ∀ x y, A x y ↔ B (e x) (e y)) (i j : ℕ) : hist A i j = hist B i j := by
  refine Nat.card_congr (Equiv.subtypeEquiv e fun x => ?_)
  have tr (P : V → Prop) (Q : W → Prop) (h : ∀ y, P y ↔ Q (e y)) :
      Nat.card {y // P y} = Nat.card {y // Q y} := Nat.card_congr (Equiv.subtypeEquiv e h)
  rw [tr (fun y => A y x) (fun y => B y (e x)) (fun y => he y x),
      tr (A x) (B (e x)) (he x)]

lemma histEq (A : Fin n → Fin n → Prop) (i j : ℕ) : (hist A i j : ℤ) = jhist A i j := by
  have count (P : Fin n → Prop) : Nat.card {x // P x} = ∑ x, bit (P x) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
    rfl
  rw [jhist_card,hist,Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 2
  ext x
  simp only [mem_filter,count,inc,out,Function.swap]

def mark (A : V → V → Prop) (a x : V) : Fin 3 :=
  if A a x then 1 else if A x a then 2 else 0

def extend (R : V → V → Prop) (d : V → Fin 3) : Option V → Option V → Prop := fun x y => match x,y with
  | none,none => False
  | none,some y => d y = 1
  | some x,none => d x = 2
  | some x,some y => R x y

lemma markIso [Fintype W] {B : W → W → Prop} (wb : WellFounded B) (b : W)
    {R : V → V → Prop} (e : V ≃ Rest b) (he : ∀ x y, R x y ↔ B (e x) (e y)) :
    ∀ x y, extend R (fun t => mark B b (e t)) x y ↔
      B (((Equiv.optionCongr e).trans (ins b)) x) (((Equiv.optionCongr e).trans (ins b)) y) := by
  rintro (_|x) (_|y)
  · exact iff_of_false id (wb.irrefl.irrefl b)
  · change mark B b (e y) = 1 ↔ B b (e y)
    unfold mark
    split_ifs <;> simp_all
  · change mark B b (e x) = 2 ↔ B (e x) b
    have := wb.asymmetric b (e x)
    unfold mark
    split_ifs <;> simp_all
  · exact he x y

end
end MarkedCard

open MarkedCard GapDeck in
theorem OMA.solution : OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  rintro n hn A B wa wb ⟨b,a,r,h⟩ deck
  let R := fun x y => if b then A x y else A y x
  let S := fun x y => if b then B x y else B y x
  have wr : WellFounded R := by
    cases b
    · exact compact_rev_wf A wa
    · exact wa
  have ws : WellFounded S := by
    cases b
    · exact compact_rev_wf B wb
    · exact wb
  have hd : HaveSameDeck R S := by
    obtain ⟨p,hp⟩ := deck
    refine ⟨p,fun v => ?_⟩
    obtain ⟨e,he⟩ := hp v
    exact ⟨e,fun x y => by cases b; exact he y x; exact he x y⟩
  let U := deleteVertex R a
  let c := fun x : Rest a => mark R a x
  obtain ⟨twins,det⟩ := h
  obtain ⟨p,hp⟩ := hd
  obtain ⟨e,he⟩ := hp a
  let d := fun x : Rest a => mark S (p a) (e x)
  let T := MarkedCard.extend U d
  let E := (Equiv.optionCongr e).trans (ins (p a))
  have iso : ∀ x y, T x y ↔ S (E x) (E y) := markIso ws _ e he
  have wf : WellFounded T :=
    Subrelation.wf (show Subrelation T (InvImage S E) from fun {x y} => (iso x y).mp)
      (InvImage.wf E ws)
  have hh (i j) : MarkedCard.hist T i j = MarkedCard.hist R i j := by
    rw [histIso E iso]
    apply Nat.cast_injective (R := ℤ)
    rw [histEq,histEq]
    exact (same_jhist hn R S wr ws ⟨p,hp⟩ i j).symm
  have hg (M) : Nat.card (Map5 M T) = Nat.card (Map5 M R) :=
    (Nat.card_congr (mapsIso M E iso)).trans (sameMaps hn ⟨p,hp⟩ M).symm
  have useDet (T' : Option (Rest a) → Option (Rest a) → Prop)
      (test : WellFounded T' → (∀ i j, MarkedCard.hist T' i j = MarkedCard.hist R i j) →
        (∀ M, Nat.card (Map5 M T') = Nat.card (Map5 M R)) →
        ∀ i t, Nat.card {x // r x = i ∧ c x = t} = Nat.card {x // r x = i ∧ d x = t})
      (eq : T' = T) : ∀ i t, Nat.card {x // r x = i ∧ c x = t} = Nat.card {x // r x = i ∧ d x = t} := by
    subst T'
    exact test wf hh hg
  have freq : ∀ i t, Nat.card {x // r x = i ∧ c x = t} = Nat.card {x // r x = i ∧ d x = t} := by
    refine useDet _ (det d) ?_
    funext x y
    cases x <;> cases y <;> rfl
  obtain ⟨u,marks,edges⟩ := shuffle U r c d twins freq
  let F := (ins a).symm.trans ((Equiv.optionCongr u).trans E)
  have base : ∀ x y, MarkedCard.extend U c x y ↔ R (ins a x) (ins a y) :=
    by
      intro x y
      have e := markIso (R := U) wr a (Equiv.refl _) (fun _ _ => Iff.rfl) x y
      cases x <;> cases y <;> exact e
  have full : ∀ x y, R x y ↔ S (F x) (F y) := by
    intro x y
    obtain ⟨x,rfl⟩ := (ins a).surjective x
    obtain ⟨y,rfl⟩ := (ins a).surjective y
    simp only [F, Equiv.trans_apply,Equiv.symm_apply_apply,← iso,← base]
    cases x <;> cases y
    · exact Iff.rfl
    · exact (congrArg (· = 1) (marks _).symm).to_iff
    · exact (congrArg (· = 2) (marks _).symm).to_iff
    · exact edges _ _
  exact ⟨F,fun x y => by cases b; exact full y x; exact full x y⟩


