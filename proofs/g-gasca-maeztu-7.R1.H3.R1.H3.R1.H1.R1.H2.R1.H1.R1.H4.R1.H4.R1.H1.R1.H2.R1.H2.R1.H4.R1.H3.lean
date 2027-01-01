import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
# Disconnected matchings with a stable pair (`Injective U`, `A.card = 3`, `M = 5 ∧ m ≤ 2`)

Original degree-seven problem by @thatoneguy006.

Kernel proof of the no cross-collision (`k = 4`) sub-case with `Injective U`, `A.card = 3`.
Restricts the compatibility graphs, scenes, orbit certificates, and
difference-walk batches strictly to the configurations matching this branch.
-/

/- Arguments on the two projections. -/
namespace J
open Finset Function Module
open scoped Classical
set_option maxHeartbeats 1200000 in
theorem no_trade (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (ci : Injective c)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (t : Fin 6 → ℚ) (total : ∑ h,t h = 0)
    (cancel : ∀ f : ℚ → ℚ, ∑ h, t h * ∑ i, f (u h i) = 0) : ∀ h, t h = 0 := by
  let C := univ.image c
  let V := C ∪ univ.image (fun p : Fin 6 × Fin 7 => u p.1 p.2)
  let I := fun h z => univ.filter fun i => u h i = z
  let occ := fun h z => ((I h z).card : ℚ)
  let required := fun (h : Fin 6) (z : ℚ) => if z ∈ C.erase (c h) then (1:ℚ) else 0
  let spill := fun h z => occ h z - required h z
  have have_cell (h z) (hz : z ∈ C.erase (c h)) : (I h z).Nonempty := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    obtain ⟨i,hi⟩ := (cover h j).mpr (fun e => ne (congrArg c e))
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have nonneg (h z) : 0 ≤ spill h z := by
    dsimp only [spill,occ,required]
    by_cases hz : z ∈ C.erase (c h)
    · rw [if_pos hz,sub_nonneg]
      exact_mod_cast card_pos.mpr (have_cell h z hz)
    · rw [if_neg hz,sub_zero]
      positivity
  have active (h z) (nz : spill h z ≠ 0) :
      (∃ i, u h i = z) ∧ ((∀ j, c j ≠ z) ∨ ∃ a b, a ≠ b ∧ u h a = z ∧ u h b = z) := by
    have pos := lt_of_le_of_ne (nonneg h z) (Ne.symm nz)
    change 0 < ((I h z).card : ℚ) - (if z ∈ C.erase (c h) then 1 else 0) at pos
    have hit : 0 < (I h z).card := by
      have hh : 0 < ((I h z).card : ℚ) := by split at pos <;> linarith only [pos]
      exact_mod_cast hh
    obtain ⟨i,hi⟩ := card_pos.mp hit
    have e := (mem_filter.mp hi).2
    refine ⟨⟨i,e⟩,?_⟩
    by_cases hz : z ∈ C
    · right
      have ne : z ≠ c h := fun he => (cover h h).mp ⟨i,e.trans he⟩ rfl
      rw [if_pos (mem_erase.mpr ⟨ne,hz⟩), sub_pos] at pos
      obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (I h z).card by exact_mod_cast pos)
      exact ⟨a,b,ab,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
    · exact Or.inl fun j eq => hz (mem_image.mpr ⟨j,mem_univ _,eq⟩)
  have separate (z : ℚ) :
      (∑ h, |t h| * spill h z) = |∑ h, t h * spill h z| := by
    by_cases live : ∃ h, spill h z ≠ 0
    · obtain ⟨h,hh⟩ := live
      obtain ⟨⟨i,e⟩,eh⟩ := active h z hh
      have unique (k) (ne : k ≠ h) : spill k z = 0 := by
        by_contra hk
        obtain ⟨hit,ek⟩ := active k z hk
        subst z
        exact apart h k ne.symm i eh hit ek
      rw [sum_eq_single h (fun k _ ne => by rw [unique k ne,mul_zero]) (by simp),
          sum_eq_single h (fun k _ ne => by rw [unique k ne,mul_zero]) (by simp),
          abs_mul,abs_of_nonneg (nonneg _ _)]
    · push Not at live
      simp [live]
  have occ_sum (h z) : occ h z = ∑ i, if u h i = z then (1:ℚ) else 0 := by
    rw [sum_boole]
  have mass (h) : ∑ z ∈ V, spill h z = 2 := by
    dsimp only [spill,required]
    simp_rw [occ_sum]
    rw [sum_sub_distrib,sum_comm]
    have val (i) : ∑ z ∈ V, (if u h i = z then (1:ℚ) else 0) = 1 := by
      have m : u h i ∈ V := mem_union_right _ (mem_image.mpr ⟨(h,i),mem_univ _,rfl⟩)
      simp [m]
    have subset : C.erase (c h) ⊆ V := fun x hx => mem_union_left _ (mem_erase.mp hx).2
    have size : C.card = 6 := by rw [show C = univ.image c from rfl,card_image_of_injective _ ci]; simp
    have cm : c h ∈ C := mem_image_of_mem _ (mem_univ _)
    simp_rw [val]
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr subset,card_erase_of_mem cm,size]
    norm_num
  have erase (z) : (∑ h, t h * spill h z) =
      ∑ h, if c h = z then t h else 0 := by
    have zero := cancel (fun x => if x = z then 1 else 0)
    dsimp only [spill]
    simp_rw [occ_sum,mul_sub]
    rw [sum_sub_distrib,zero]
    have part (h) : t h * required h z =
        t h * (if z ∈ C then 1 else 0) - (if c h = z then t h else 0) := by
      by_cases e : c h = z
      · have hz : z ∈ C := mem_image.mpr ⟨h,mem_univ _,e⟩
        simp [required,e,hz]
      · simp [required,mem_erase,e,Ne.symm e]
    simp_rw [part]
    rw [sum_sub_distrib,← sum_mul,total,zero_mul,zero_sub,zero_sub,neg_neg]
  have abs_part (z) : |∑ h, if c h = z then t h else 0| =
      ∑ h, if c h = z then |t h| else 0 := by
    by_cases hz : ∃ h, c h = z
    · obtain ⟨h,rfl⟩ := hz
      simp [ci.eq_iff]
    · push Not at hz
      simp [hz]
  have v (h) : c h ∈ V := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have net : ∑ h, |t h| * 2 = ∑ h, |t h| := by
    calc
      _ = ∑ h, ∑ z ∈ V, |t h| * spill h z := sum_congr rfl fun h _ => by rw [← mul_sum,mass]
      _ = ∑ z ∈ V, ∑ h, if c h = z then |t h| else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => by rw [separate,erase,abs_part]
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun h _ => by simp [v h]
  rw [← sum_mul] at net
  have eq : ∑ h, |t h| = 0 := by linarith only [net]
  exact fun h => abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (t i))).mp eq h (mem_univ _))
theorem grid_trade (L : Fin 6 → Equiv.Perm (Fin 7)) (f : Fin 7 → Fin 7 → ℚ)
    (t : Fin 6 → ℚ) (vanish : ∀ i j, (∑ h, if L h i = j then t h else 0) = 0) :
    (∑ h, t h * ∑ i, f i (L h i)) = 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  calc
    _ = ∑ h, ∑ j, (if L h i = j then t h else 0) * f i j :=
      sum_congr rfl fun h _ => by simp [ite_mul]
    _ = _ := by
      rw [sum_comm]
      exact sum_eq_zero fun j _ => by rw [← sum_mul,vanish,zero_mul]
theorem three_trades (X Y Z W : Fin 7 → ℚ)
    (P S : Fin 6 → Equiv.Perm (Fin 7))
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (dual : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i))
    (sep : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ f : ℚ → ℚ, ∑ h, t h * ∑ i, f (Z i + Y (P h i)) = 0) → ∀ h, t h = 0) :
    let independent := fun L : Fin 6 → Equiv.Perm (Fin 7) =>
      ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
        (∀ i j, (∑ h, if L h i = j then t h else 0) = 0) → ∀ h, t h = 0
    independent P ∧ independent S ∧ independent (fun h => (P h).symm.trans (S h)) := by
  refine ⟨?_,?_,?_⟩
  · intro t total vanish
    exact sep t total fun f => grid_trade P (fun i j => f (Z i + Y j)) t vanish
  · intro t total vanish
    apply sep t total
    intro f
    have eq (h i) : Z i + Y (P h i) = Z i - X i + (X (S h i) + Y (S h i)) := by
      linarith only [add h i]
    simp_rw [eq]
    exact grid_trade S (fun i j => f (Z i - X i + (X j + Y j))) t vanish
  · intro t total vanish
    apply sep t total
    intro f
    let E := fun h => (P h).symm.trans (S h)
    have eq (h) : (∑ i, f (Z i + Y (P h i))) =
        ∑ i, f (Z ((P h).symm i) + Y i) := by
      rw [← Equiv.sum_comp (P h) (fun i => f (Z ((P h).symm i) + Y i))]
      simp
    simp_rw [eq]
    have transform (h i) : Z ((P h).symm i) + Y i =
        Z (E h i) + W (E h i) - W i + Y i := by
      have z := dual h ((P h).symm i)
      rw [Equiv.apply_symm_apply] at z
      simp only [E,Equiv.trans_apply]
      linarith only [z]
    simp_rw [transform]
    exact grid_trade E (fun i j => f (Z j + W j - W i + Y i)) t vanish
end J

namespace J
open Finset Function Module
open scoped Classical
theorem forced_pair (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (T : Finset (Fin 6)) (a b : ℚ)
    (pair : ∀ h ∈ T, ∃ i j, i ≠ j ∧ u h i = a ∧ u h j = b) :
    T.card ≤ 4 ∧
    (2 ≤ T.card → ∃ r s : Fin 6, r ∉ T ∧ s ∉ T ∧ r ≠ s ∧ c r = a ∧ c s = b) := by
  by_cases size : 2 ≤ T.card
  · obtain ⟨h,hh,k,hk,ne⟩ := one_lt_card.mp size
    obtain ⟨i,j,ij,hi,hj⟩ := pair h hh
    obtain ⟨v,w,vw,kv,kw⟩ := pair k hk
    have diff : a ≠ b := by
      intro eq
      exact apart h k ne i (Or.inr ⟨i,j,ij,rfl,hj.trans (eq.symm.trans hi.symm)⟩)
        ⟨v,kv.trans hi.symm⟩
        (Or.inr ⟨v,w,vw,kv.trans hi.symm,kw.trans (eq.symm.trans hi.symm)⟩)
    have target (i j) (e : u h i = u k j) : ∃ t, c t = u h i := by
      by_contra! no
      exact apart h k ne i (Or.inl no) ⟨j,e.symm⟩ (Or.inl no)
    obtain ⟨r,hr⟩ := target i v (hi.trans kv.symm)
    obtain ⟨s,hs⟩ := target j w (hj.trans kw.symm)
    have ca := hr.trans hi
    have cb := hs.trans hj
    have rs : r ≠ s := fun e => diff (ca.symm.trans ((congrArg c e).trans cb))
    have nr : r ∉ T := by
      intro yes
      obtain ⟨m,_,_,hm,_⟩ := pair r yes
      exact (cover r r).mp ⟨m,hm.trans ca.symm⟩ rfl
    have ns : s ∉ T := by
      intro yes
      obtain ⟨_,m,_,_,hm⟩ := pair s yes
      exact (cover s s).mp ⟨m,hm.trans cb.symm⟩ rfl
    have bound : 1 < (univ \ T).card := one_lt_card.mpr
      ⟨r,mem_sdiff.mpr ⟨mem_univ _,nr⟩,s,mem_sdiff.mpr ⟨mem_univ _,ns⟩,rs⟩
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at bound
    exact ⟨by omega,fun _ => ⟨r,s,nr,ns,rs,ca,cb⟩⟩
  · exact ⟨by omega,fun h => (size h).elim⟩
theorem two_cut (u : Fin 6 → Fin 7 → ℚ) (c : Fin 6 → ℚ)
    (cover : ∀ h j, (∃ i, u h i = c j) ↔ j ≠ h)
    (apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False)
    (L : Fin 6 → Equiv.Perm (Fin 7))
    (F : Fin 6 → Equiv.Perm (Fin 7)) (a b : Fin 7 → ℚ)
    (form : ∀ h i, u h (F h i) = a i + b (L h i))
    (i j : Fin 7) (ij : i ≠ j) (closed : ∀ h, L h i ∈ ({i,j} : Finset (Fin 7)) ∧
      L h j ∈ ({i,j} : Finset (Fin 7))) :
    let T := univ.filter fun h => L h i = i
    2 ≤ T.card ∧ T.card ≤ 4 ∧
    ∃ r s t v : Fin 6, r ∉ T ∧ s ∉ T ∧ r ≠ s ∧ t ∈ T ∧ v ∈ T ∧ t ≠ v ∧
      c r + c s = c t + c v ∧
      (∀ h ∈ T, u h (F h i) = c r ∧ u h (F h j) = c s) ∧
      (∀ h ∉ T, u h (F h i) = c t ∧ u h (F h j) = c v) := by
  intro T
  have stay (h) (hh : h ∈ T) : u h (F h i) = a i + b i ∧ u h (F h j) = a j + b j := by
    have e := (mem_filter.mp hh).2
    have f : L h j = j := by
      rcases mem_insert.mp (closed h).2 with f | f
      · exact (ij ((L h).injective (e.trans f.symm))).elim
      · exact mem_singleton.mp f
    rw [form,form,e,f]
    exact ⟨rfl,rfl⟩
  have flip (h) (hh : h ∉ T) : u h (F h i) = a i + b j ∧ u h (F h j) = a j + b i := by
    have e : L h i = j := by
      rcases mem_insert.mp (closed h).1 with f | f
      · exact (hh (mem_filter.mpr ⟨mem_univ _,f⟩)).elim
      · exact mem_singleton.mp f
    have f : L h j = i := by
      rcases mem_insert.mp (closed h).2 with f | f
      · exact f
      · exact (ij ((L h).injective (e.trans (mem_singleton.mp f).symm))).elim
    rw [form,form,e,f]
    exact ⟨rfl,rfl⟩
  obtain ⟨lo,diagonal⟩ := forced_pair u c cover apart T (a i + b i) (a j + b j)
    (fun h hh => ⟨_,_,(F h).injective.ne ij,stay h hh⟩)
  obtain ⟨hi,cross⟩ := forced_pair u c cover apart (univ \ T) (a i + b j) (a j + b i)
    (fun h hh => ⟨_,_,(F h).injective.ne ij,flip h (mem_sdiff.mp hh).2⟩)
  have count : (univ \ T).card = 6 - T.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  obtain ⟨r,s,nr,ns,rs,cr,cs⟩ := diagonal (by omega)
  obtain ⟨t,v,nt,nv,tv,ct,cv⟩ := cross (by omega)
  simp only [mem_sdiff,mem_univ,true_and,not_not] at nt nv
  refine ⟨by omega,lo,r,s,t,v,nr,ns,rs,nt,nv,tv,?_⟩
  rw [cr,cs,ct,cv]
  exact ⟨by ring,stay,flip⟩
end J

namespace J
open Finset Function Module
open scoped Classical
theorem no_rectangle (P : Fin 6 → Equiv.Perm (Fin 7))
    (ind : ∀ t : Fin 6 → ℚ, ∑ h, t h = 0 →
      (∀ i j, (∑ h, if P h i = j then t h else 0) = 0) → ∀ h, t h = 0)
    (a b c d : Fin 6) (ab : a ≠ b)
    (switches : ∀ i, (P a i = P b i ∧ P c i = P d i) ∨
      (P a i = P c i ∧ P b i = P d i)) : a = c := by
  let δ := fun h k : Fin 6 => if h=k then (1:ℚ) else 0
  let t := fun h => δ h a - δ h b - δ h c + δ h d
  have zero : ∑ h, t h = 0 := by
    simp [t,δ,sum_sub_distrib,sum_add_distrib]
  have val (i j k) : (∑ h, if P h i = j then δ h k else 0) =
      (if P k i = j then (1:ℚ) else 0) := by
    rw [sum_eq_single k]
    · simp [δ]
    · intro l _ lk
      simp [δ,lk]
    · simp
  have rel (i j) : (∑ h, if P h i = j then t h else 0) = 0 := by
    have expand (h : Fin 6) :
        (if P h i = j then t h else 0) =
          (if P h i = j then δ h a else 0) - (if P h i = j then δ h b else 0) -
          (if P h i = j then δ h c else 0) + (if P h i = j then δ h d else 0) := by
      by_cases e : P h i = j <;> simp [t,e]
    simp_rw [expand]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,val,val,val,val]
    rcases switches i with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] <;> ring
  have h := ind t zero rel a
  by_contra ac
  by_cases ad : a = d
  · subst d
    norm_num [t,δ,ab,ac] at h
  · norm_num [t,δ,ab,ac,ad] at h
end J

namespace J
open Finset Function
open scoped Classical
structure Match (P S : Fin 6 → Equiv.Perm (Fin 7)) (X Y Z W : Fin 7 → ℚ)
    (c : Fin 6 → ℚ) : Prop where
  add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)
  dual : ∀ h i, Z i + W (P h i) = Z (S h i) + W (S h i)
  xi : Injective X
  yi : Injective Y
  zi : Injective Z
  wi : Injective W
  diff : Injective (fun i => X i - Z i)
  sz : 6 ≤ (univ.image fun i => X i + Y i).card
  ci : Injective c
  cover : ∀ h j, (∃ i, Z i + Y (P h i) = c j) ↔ j ≠ h
  apart :
    let u := fun h i => Z i + Y (P h i)
    ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u h a = u h i ∧ u h b = u h i) →
      (∃ b, u k b = u h i) →
      ((∀ j, c j ≠ u h i) ∨ ∃ a b, a ≠ b ∧ u k a = u h i ∧ u k b = u h i) → False
end J

namespace J.Projection
open Function
open scoped Classical
abbrev H := Fin 6
abbrev I := Fin 7
end J.Projection

namespace J.Cut
open Finset Function Projection
abbrev Fam := H → Equiv.Perm I
abbrev Seq := I → ℚ
def stable (S : Fam) (T : Finset I) : Prop := ∀ h i, S h i ∈ T ↔ i ∈ T
end J.Cut

namespace J.Cut.Exchange
open Finset Function Projection
open scoped Classical
def Collision (f : Seq) := ∃ i j, i ≠ j ∧ f i = f j
theorem collision_iff {f : Seq} : Collision f ↔ ¬Injective f := by
  constructor
  · rintro ⟨i,j,ne,e⟩ h
    exact ne (h e)
  · intro h
    by_contra n
    exact h fun i j e => Classical.byContradiction fun ne => n ⟨i,j,ne,e⟩
end J.Cut.Exchange

namespace J.Cut.Marked
open Finset Function Projection
open scoped Classical
abbrev Picks := H → H → I
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ}
theorem choose_marks (m : Match P S X Y Z W c) :
    ∃ d : Picks, (∀ h, d h h = 0) ∧ (∀ h, Set.InjOn (d h) ↑(univ.erase h)) ∧
      ∀ h j, j ≠ h → Z (d h j) + Y (P h (d h j)) = c j := by
  have ex (h j : H) : ∃ i : I, (h = j → i = 0) ∧ (j ≠ h → Z i + Y (P h i) = c j) := by
    by_cases e : j = h
    · exact ⟨0,fun _ => rfl,fun ne => (ne e).elim⟩
    obtain ⟨i,hi⟩ := (m.cover h j).mpr e
    exact ⟨i,fun v => (e v.symm).elim,fun _ => hi⟩
  choose d z fit using ex
  refine ⟨d,fun h => z h h rfl,?_,fit⟩
  intro h i hi j hj eq
  apply m.ci
  rw [← fit h i (mem_erase.mp hi).1,← fit h j (mem_erase.mp hj).1,eq]
def H1 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ),
    let u := fun h i => Z i + Y (P h i)
    let U := fun i => X i + Y i
    (∀ h i,X i + Y (P h i)=U (S h i))∧
    (∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧
    Injective X∧Injective Y∧Injective Z∧Injective W∧
    Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧
    (∀ h j,(∃ i,u h i=c j)↔j≠h)∧
    (∀ h g,h≠g→∀ i,
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i) →
      (∃ b,u g b=u h i) →
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧
    P 0=Equiv.refl _∧S 0=Equiv.refl _∧
    (∀ h i,(P h i).val < 2↔i.val < 2)∧
    (∀ i,P 1 i=i↔i.val < 3)∧
    (∀ i j:Fin 7,i < j→(i.val < 2↔j.val < 2) →
      (i.val < 3↔j.val < 3)→X i < X j)∧
    18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧
    (∀ t:Fin 6→ℚ,∑ h,t h=0 →
      (∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧
    let F := fun h g => univ.filter fun i => P h i=P g i
    let D := fun h g => univ.filter fun i => P h i≠P g i
    (∀ h g,h≠g →
      let C := ((univ.erase h).erase g).image c
      Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧
      (C \ (F h g).image (u h)).card=(D h g).card - 3)∧
    (∃! p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧
    let A := univ.filter fun h => P h 0=0
    2 ≤ A.card∧A.card ≤ 4∧
    ∃ r s t v:Fin 6,r ∉ A∧s ∉ A∧r≠s∧t ∈ A∧v ∈ A∧t≠v∧
      c r + c s=c t + c v∧
      (∀ h ∈ A,u h 0=c r∧u h 1=c s)∧
      (∀ h ∉ A,u h 0=c t∧u h 1=c v)
def two : Finset I := univ.filter fun i => i.val < 2
end J.Cut.Marked

namespace J.Cut.Marked
open Finset Function Projection
open scoped Classical
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ}
def marked_at (d : Picks) (h : H) (i : I) : Prop := ∃ j, j ≠ h ∧ d h j = i
def placement (P S : Fam) (d : Picks) : Prop :=
  (∀ h, d h h = 0) ∧
  (∀ h, Set.InjOn (d h) ↑(univ.erase h)) ∧
  (∀ h k j, j ≠ h → j ≠ k →
    (d h j = d k j ↔ P h (d h j) = P k (d k j)) ∧
    (S h (d h j) = S k (d k j) → d h j = d k j)) ∧
  (∀ h k i, h ≠ k → P h i = P k i → marked_at d h i ∨ marked_at d k i) ∧
  (∀ h k i j l, j ≠ h → l ≠ k → d h j = i → d k l = i → P h i = P k i → j = l)
theorem placements (m : Match P S X Y Z W c) (d : Picks)
    (diag : ∀ h, d h h = 0) (inj : ∀ h, Set.InjOn (d h) ↑(univ.erase h))
    (fit : ∀ h j, j ≠ h → Z (d h j) + Y (P h (d h j)) = c j) :
    placement P S d := by
  refine ⟨diag,inj,?_,?_,?_⟩
  · intro h k j jh jk
    have e := (fit h j jh).trans (fit k j jk).symm
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro v
      exact m.yi (add_left_cancel ((congrArg (fun a => Z a + Y (P h (d h j))) v.symm).trans e))
    · intro v
      rw [v] at e
      exact m.zi (add_right_cancel e)
    · intro v
      have w := m.add h (d h j)
      rw [v,← m.add k (d k j)] at w
      apply m.diff
      dsimp only
      linarith only [e,w]
  · intro h k i ne same
    have eq : Z i + Y (P k i) = Z i + Y (P h i) := by rw [same]
    by_contra! no
    have bad (g) (n : ¬marked_at d g i) (e : Z i + Y (P g i) = Z i + Y (P h i)) :
        (∀ j, c j ≠ Z i + Y (P h i)) ∨
        ∃ a b, a ≠ b ∧ Z a + Y (P g a) = Z i + Y (P h i) ∧
          Z b + Y (P g b) = Z i + Y (P h i) := by
      by_cases miss : ∀ j, c j ≠ Z i + Y (P h i)
      · exact .inl miss
      push Not at miss
      obtain ⟨j,hj⟩ := miss
      have ng := (m.cover g j).mp ⟨i,e.trans hj.symm⟩
      exact .inr ⟨d g j,i,fun w => n ⟨j,ng,w⟩,(fit g j ng).trans hj,e⟩
    exact m.apart h k ne i (bad h no.1 rfl) ⟨i,eq⟩ (bad k no.2 eq)
  intro h k i j l jh lk a b e
  apply m.ci
  rw [← fit h j jh,← fit k l lk,a,b,e]
end J.Cut.Marked

namespace DiffWalk
abbrev Link := Nat × Nat
def d (a i j : Nat) := a * 49 + 7*i + j
def rev (x : Nat) := d (x/49) (x%7) (x/7%7)
def turn (x y : Nat) : Link :=
  (x/7*7+y/7%7, x/49*49+x%7*7+y%7)
def clash (x y : Nat) : Bool :=
  x != y && x/49 == y/49 && (x%7 == y%7 || x/7 == y/7)
def pair (mode A B C a b c x y z : Nat) : Link :=
  if mode == 0 then
    if a == x then (d B b y,d C c z) else (0,0)
  else if mode == 1 then
    if b == y then (d A a x,d C c z) else (0,0)
  else if c == z then (d A a x,d B y b) else (0,0)
def code (m e : Nat) := (m >>> (7*e)) % 128
def tag (m e : Nat) := code m e % 8
def target (m e : Nat) := code m e / 8 % 8
def unique (m e : Nat) := code m e / 64
def base (m t e f : Nat) : Link :=
  let i := e/7
  let j := e%7
  let k := tag m e
  let h := target m e
  let a := f/7
  let b := f%7
  let c := tag m f
  let g := target m f
  if e < 49 ∧ f < 49 ∧ k < 7 ∧ c < 7 then
    if t < 3 then pair t 0 1 4 i j k a b c
    else if t == 11 then
      if k == c && unique m e == 1 && unique m f == 1 then
        (d 2 i a, d 6 b j)
      else (0,0)
    else if h < 6 ∧ g < 6 then
      if t < 6 then pair (t-3) 2 1 5 i j h a b g
      else pair (t-6) 5 3 4 h i k g a c
    else (0,0)
  else (0,0)
def readLink (m w : Nat) : Link :=
  let a := (w - 16)/2
  let p := base m (a%12) (a/12/49) (a/12%49)
  if w%2 == 0 then p else (p.2,p.1)
def step (m w : Nat) (s : List Link) : List Link :=
  match w,s with
  | 1, a::b::r => if b.2 == a.1 then (b.1,a.2)::r else []
  | 2, a::r => if a.1/49 == a.2/49 then turn a.1 a.2::r else []
  | 3, a::r => (a.2,a.1)::r
  | 4, a::r => (rev a.1,rev a.2)::r
  | _, _ => readLink m w :: s
def run (m : Nat) : Nat → Nat → List Link → Bool
  | 0, _, _ => false
  | n+1, w, s =>
    if w == 0 then
      match s with
      | [] => false
      | p::_ => clash p.1 p.2
    else run m n (w >>> 16) (step m (w%65536) s)
def test (m v : Nat) := run m 70 v []
structure Model (m : Nat) (V : Type) where
  val : Nat → V
  law : ∀ t e f, val (base m t e f).1 = val (base m t e f).2
  inv : ∀ i j, val i = val j → val (rev i) = val (rev j)
  rect : ∀ i j, i/49 = j/49 → val i = val j →
    val (turn i j).1 = val (turn i j).2
  sep : ∀ i j, clash i j = true → val i ≠ val j
namespace Model
variable {m : Nat} {V : Type} (a : Model m V)
def Good (p : Link) := a.val p.1 = a.val p.2
def Stack : List Link → Prop
  | [] => True
  | p::r => a.Good p ∧ Stack r
theorem start (w : Nat) : a.Good (readLink m w) := by
  unfold readLink
  dsimp only
  split
  · exact a.law _ _ _
  · exact (a.law _ _ _).symm
theorem advance (s : List Link) (h : a.Stack s) (w : Nat) :
    a.Stack (step m w s) := by
  unfold step
  split
  · simp only [Stack,Good] at h
    split
    · exact ⟨h.2.1.trans ((congrArg a.val (eq_of_beq (by assumption))).trans h.1),h.2.2⟩
    · exact True.intro
  · simp only [Stack,Good] at h
    split
    · exact ⟨a.rect _ _ (eq_of_beq (by assumption)) h.1,h.2⟩
    · exact True.intro
  · simp only [Stack,Good] at h
    exact ⟨h.1.symm,h.2⟩
  · simp only [Stack,Good] at h
    exact ⟨a.inv _ _ h.1,h.2⟩
  · exact ⟨a.start _,h⟩
theorem safe (n w : Nat) (s : List Link) (h : a.Stack s) :
    run m n w s = true → False := by
  induction n generalizing w s with
  | zero => intro b; contradiction
  | succ n ih =>
    rw [run.eq_def]
    dsimp only
    split
    · cases s with
      | nil => intro b; contradiction
      | cons p r =>
        simp only [Stack,Good] at h
        exact fun b => a.sep _ _ b h.1
    · exact ih _ _ (a.advance s h _)
include a in
theorem sound (v : Nat) (h : test m v = true) : False :=
  a.safe 70 v [] True.intro h
end Model
end DiffWalk

namespace DiffWalk
structure Arithmetic (V : Type) where
  sum : V → V → V
  sub : V → V → V
  reverse : ∀ a b c d, sub a b = sub c d → sub b a = sub d c
  swap : ∀ a b c d, sub a b = sub c d → sub a c = sub b d
  cancel : ∀ a b c, sub a b = sub a c → b = c
  sameL : ∀ a b c, sub (sum a b) (sum a c) = sub b c
  sameR : ∀ a b c, sub (sum b a) (sum c a) = sub b c
  cross : ∀ a b c d, sum a b = sum c d → sub a c = sub d b
variable {V : Type} {m : Nat} {A : Arithmetic V}
structure Labelling (m : Nat) (A : Arithmetic V) where
  f : Nat → Nat → V
  inj : ∀ a i j, i < 7 → j < 7 → f a i = f a j → i = j
  first : ∀ e, e < 49 → tag m e < 7 →
    A.sum (f 0 (e/7)) (f 1 (e%7)) = f 4 (tag m e)
  second : ∀ e, e < 49 → tag m e < 7 → target m e < 6 →
    A.sum (f 2 (e/7)) (f 1 (e%7)) = f 5 (target m e)
  third : ∀ e, e < 49 → tag m e < 7 → target m e < 6 →
    A.sum (f 5 (target m e)) (f 3 (e/7)) = f 4 (tag m e)
  extra : ∀ e g, e < 49 → g < 49 → tag m e < 7 → tag m e = tag m g →
    unique m e = 1 → unique m g = 1 →
    A.sum (f 2 (e/7)) (f 6 (e%7)) = A.sum (f 2 (g/7)) (f 6 (g%7))
namespace Labelling
variable (L : Labelling m A)
def val (n : Nat) := A.sub (L.f (n/49) (n/7%7)) (L.f (n/49) (n%7))
def Good (p : Link) := L.val p.1 = L.val p.2
theorem digit {i j : Nat} (a : Nat) (hi : i < 7) (hj : j < 7) :
    L.val (d a i j) = A.sub (L.f a i) (L.f a j) := by
  unfold val d
  have h : (a * 49 + 7 * i + j) / 49 = a := by omega
  have k : (a * 49 + 7 * i + j) / 7 % 7 = i := by omega
  have l : (a * 49 + 7 * i + j) % 7 = j := by omega
  rw [h,k,l]
theorem pair_ok (t i j k : Nat) {a b c x y z : Nat}
    (aa : a < 7) (ab : b < 7) (ac : c < 7) (ax : x < 7) (ay : y < 7) (az : z < 7)
    (p : A.sum (L.f i a) (L.f j b) = L.f k c)
    (q : A.sum (L.f i x) (L.f j y) = L.f k z) :
    L.Good (pair t i j k a b c x y z) := by
  unfold pair
  split
  · split
    · next e =>
        simp only [Good,L.digit j ab ay,L.digit k ac az,←p,←q,eq_of_beq e,A.sameL]
    · rfl
  · split
    · split
      · next e =>
          simp only [Good,L.digit i aa ax,L.digit k ac az,←p,←q,eq_of_beq e,A.sameR]
      · rfl
    · split
      · next e =>
          simp only [Good,L.digit i aa ax,L.digit j ay ab]
          apply A.cross
          rw [p,q,eq_of_beq e]
      · rfl
theorem decode (t e g : Nat) : L.Good (base m t e g) := by
  unfold base
  dsimp only
  split
  · next cond =>
    obtain ⟨he,hg,ht,hu⟩ := cond
    have ie : e/7 < 7 := by omega
    have ig : g/7 < 7 := by omega
    have je : e%7 < 7 := by omega
    have jg : g%7 < 7 := by omega
    split
    · exact L.pair_ok t 0 1 4 ie je ht ig jg hu (L.first e he ht) (L.first g hg hu)
    · split
      · split
        · next r =>
          simp only [Bool.and_eq_true, beq_iff_eq] at r
          simp only [Good,L.digit 2 ie ig,L.digit 6 jg je]
          exact A.cross _ _ _ _ (L.extra e g he hg ht r.1.1 r.1.2 r.2)
        · rfl
      · split
        · next h =>
          obtain ⟨p,q⟩ := h
          have u : target m e < 7 := by omega
          have v : target m g < 7 := by omega
          split
          · exact L.pair_ok _ 2 1 5 ie je u ig jg v (L.second e he ht p) (L.second g hg hu q)
          · exact L.pair_ok _ 5 3 4 u ie ht v ig hu (L.third e he ht p) (L.third g hg hu q)
        · rfl
  · rfl
theorem reverse (i j : Nat) (h : L.val i = L.val j) : L.val (rev i) = L.val (rev j) := by
  unfold rev
  rw [L.digit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      L.digit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  exact A.reverse _ _ _ _ h
theorem rect (i j : Nat) (h : i/49 = j/49) (e : L.val i = L.val j) :
    L.Good (turn i j) := by
  have key : i/7*7 + j/7%7 = d (i/49) (i/7%7) (j/7%7) := by unfold d; omega
  simp only [Good,turn,Nat.mul_comm (i%7) 7]
  change L.val (i/7*7+j/7%7) = L.val (d (i/49) (i%7) (j%7))
  rw [key,L.digit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      L.digit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  unfold val at e
  rw [←h] at e
  exact A.swap _ _ _ _ e
theorem sep (i j : Nat) (bad : clash i j = true) : L.val i ≠ L.val j := by
  simp only [clash, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,bne_iff_ne] at bad
  obtain ⟨⟨ne,axis⟩,ov⟩ := bad
  intro h
  unfold val at h
  rw [←axis] at h
  rcases ov with q|q
  · rw [←q] at h
    have k : i/7%7 = j/7%7 := L.inj _ _ _ (by omega) (by omega)
      (A.cancel _ _ _ (A.reverse _ _ _ _ h))
    omega
  · rw [←q] at h
    have k : i%7 = j%7 := L.inj _ _ _ (by omega) (by omega) (A.cancel _ _ _ h)
    omega
def model : Model m V := ⟨L.val,L.decode,L.reverse,L.rect,L.sep⟩
include L in
theorem exclude (v : Nat) (h : test m v = true) : False :=
  L.model.sound v h
end Labelling
end DiffWalk

namespace DiffWalk
abbrev Valid (n : Nat) (xs : List (Nat × Nat)) :=
  xs.all (fun z => run z.1 n z.2 []) = true
theorem join {n : Nat} {xs ys : List (Nat × Nat)}
    (a : Valid n xs) (b : Valid n ys) : Valid n (xs ++ ys) := by
  simp only [Valid,List.all_append,Bool.and_eq_true]
  exact ⟨a,b⟩
theorem noMember {n m : Nat} {V : Type} {A : Arithmetic V}
    {xs : List (Nat × Nat)} (v : Valid n xs) (L : Labelling m A) :
    m ∉ xs.map Prod.fst := by
  intro h
  obtain ⟨⟨x,w⟩,mem,eq⟩ := List.mem_map.mp h
  change x = m at eq
  subst x
  exact L.model.safe n w [] True.intro (List.all_eq_true.mp v _ mem)
end DiffWalk

namespace DiffWalk.Pruned
abbrev Menu := Nat × List Nat
abbrev Batch := Nat × Nat × List Menu
def union : List Nat → Nat
  | [] => 0
  | x::xs => x ||| union xs
def pool : List Menu → Nat
  | [] => 0
  | (_,xs)::rest => union xs ||| pool rest
theorem includes {i x : Nat} {L : List Nat} (h : x ∈ L) (b : x.testBit i = true) :
    (union L).testBit i = true := by
  induction L with
  | nil => contradiction
  | cons a t ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|h
    · exact .inl b
    exact .inr (ih h)
def outputs (must : Nat) : List Menu → Nat → Nat → List Nat
  | [], seen, m => if seen &&& must == must then [m] else []
  | (d,xs)::rest, seen, m =>
    if (seen ||| pool ((d,xs)::rest)) &&& must == must then
      xs.flatMap fun x => if seen &&& x == 0 then outputs must rest (seen ||| x) (m ^^^ (x*d)) else []
    else []
def available (must m : Nat) : List Menu → Nat → Nat → Prop
  | [], seen, a => seen &&& must = must ∧ a = m
  | (d,xs)::rest, seen, a => ∃ x ∈ xs, seen &&& x = 0 ∧
      available must m rest (seen ||| x) (a ^^^ (x*d))
theorem possible {must m b a : Nat} {xs : List Menu}
    (h : available must m xs b a) : (b ||| pool xs) &&& must = must := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases e : must.testBit i with
  | false => simp
  | true =>
    rw [Bool.and_true,Nat.testBit_or,Bool.or_eq_true]
    induction xs generalizing b a with
    | nil =>
      rw [available] at h
      have z := congrArg (fun n : Nat => n.testBit i) h.1
      exact Or.inl (by simpa only [Nat.testBit_and,e,Bool.and_true] using z)
    | cons r t ih =>
      obtain ⟨d,L⟩ := r
      rw [available] at h
      obtain ⟨x,hx,_,k⟩ := h
      rw [pool,Nat.testBit_or,Bool.or_eq_true]
      rcases ih k with y|y
      · rw [Nat.testBit_or,Bool.or_eq_true] at y
        exact y.elim Or.inl (fun j => .inr (.inl (includes hx j)))
      exact .inr (.inr y)
theorem mem {must m : Nat} (xs : List Menu) (b a : Nat)
    (h : available must m xs b a) : m ∈ outputs must xs b a := by
  induction xs generalizing b a with
  | nil =>
    simp only [available] at h
    simp [outputs,h.1,h.2]
  | cons v vs ih =>
    obtain ⟨d,z⟩ := v
    have f := possible h
    rw [available] at h
    obtain ⟨x,hx,e,t⟩ := h
    simp only [outputs, f, beq_self_eq_true, if_true]
    exact List.mem_flatMap.mpr ⟨x,hx,by simpa only [e, beq_self_eq_true, if_true] using ih _ _ t⟩
def collect (b : Batch) := outputs b.2.1 b.2.2 0 b.1
def replay : List Nat → List Nat → Bool
  | [], [] => true
  | m::ms, w::ws => run m 80 w [] && replay ms ws
  | _, _ => false
theorem checked {m : Nat} {V : Type} {A : Arithmetic V} (L : Labelling m A)
    {ms ws : List Nat} (ok : replay ms ws = true) : m ∉ ms := by
  induction ms generalizing ws with
  | nil => simp
  | cons a t ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [replay,Bool.and_eq_true] at ok
      intro h
      rcases List.mem_cons.mp h with e|mem'
      · subst a
        exact L.model.safe 80 w [] True.intro ok.1
      exact ih ok.2 mem'
def verify (D : List Batch) (w : List Nat) := replay (D.flatMap collect) w
theorem excluded {m : Nat} {V : Type} {A : Arithmetic V} (L : Labelling m A)
    {D : List Batch} {w : List Nat} (ok : verify D w = true) (b : Batch) (hb : b ∈ D) :
    ¬available b.2.1 m b.2.2 0 b.1 := by
  intro h
  exact checked L ok (List.mem_flatMap.mpr ⟨b,hb,mem _ _ _ h⟩)
end DiffWalk.Pruned

namespace DiffWalk
structure Rename where
  atIndex : Nat → Nat
  bound : ∀ i, i < 7 → atIndex i < 7
  inj : ∀ i j, i < 7 → j < 7 → atIndex i = atIndex j → i = j
structure Map4 where
  row : Rename
  col : Rename
  sym : Rename
  mark : Rename
namespace Map4
variable (p : Map4)
def axis (a : Nat) : Rename :=
  match a with
  | 1 | 6 => p.col
  | 4 => p.sym
  | 5 => p.mark
  | _ => p.row
def cell (e : Nat) := 7 * p.row.atIndex (e/7) + p.col.atIndex (e%7)
theorem coordinates {e : Nat} (h : e < 49) :
    p.cell e < 49 ∧ p.cell e / 7 = p.row.atIndex (e / 7) ∧
    p.cell e % 7 = p.col.atIndex (e % 7) := by
  have a := p.row.bound (e / 7) (by omega)
  have b := p.col.bound (e % 7) (by omega)
  unfold cell
  omega
structure Fits (m M : Nat) : Prop where
  first : ∀ e, e < 49 → tag m e < 7 →
    tag M (p.cell e) = p.sym.atIndex (tag m e)
  marked : ∀ e, e < 49 → tag m e < 7 → target m e < 6 →
    target M (p.cell e) < 6 ∧ target M (p.cell e) = p.mark.atIndex (target m e)
  single : ∀ e, e < 49 → tag m e < 7 → unique m e = 1 → unique M (p.cell e) = 1
variable {p} {m M : Nat} {V : Type} {A : Arithmetic V}
theorem Fits.bound (h : p.Fits m M) {e : Nat} (a : e < 49) (b : tag m e < 7) :
    tag M (p.cell e) < 7 := by
  rw [h.first e a b]
  exact p.sym.bound _ b
def pull (h : p.Fits m M) (L : Labelling M A) : Labelling m A where
  f a i := L.f a ((p.axis a).atIndex i)
  inj a i j hi hj eq := (p.axis a).inj i j hi hj
    (L.inj _ _ _ ((p.axis a).bound i hi) ((p.axis a).bound j hj) eq)
  first e a b := by
    obtain ⟨c,r,s⟩ := p.coordinates a
    have eq := L.first _ c (h.bound a b)
    rw [r,s,h.first e a b] at eq
    exact eq
  second e a b d := by
    obtain ⟨c,r,s⟩ := p.coordinates a
    obtain ⟨f,g⟩ := h.marked e a b d
    have eq := L.second _ c (h.bound a b) f
    rw [r,s,g] at eq
    exact eq
  third e a b d := by
    obtain ⟨c,r,_⟩ := p.coordinates a
    obtain ⟨f,g⟩ := h.marked e a b d
    have eq := L.third _ c (h.bound a b) f
    rw [r,g,h.first e a b] at eq
    exact eq
  extra e f a c b d u v := by
    obtain ⟨i,r,s⟩ := p.coordinates a
    obtain ⟨j,t,w⟩ := p.coordinates c
    have k : tag m f < 7 := d ▸ b
    have g : tag M (p.cell e) = tag M (p.cell f) := by
      rw [h.first e a b,h.first f c k,d]
    have eq := L.extra _ _ i j (h.bound a b) g (h.single _ a b u) (h.single _ c k v)
    rw [r,s,t,w] at eq
    exact eq
theorem forbidden {xs : List (Nat × Nat)} {n : Nat} (ok : Valid n xs)
    (L : Labelling M A) (mem : m ∈ xs.map Prod.fst) (h : p.Fits m M) : False :=
  noMember ok (pull h L) mem
end Map4
end DiffWalk

namespace DiffWalk.Pruned
def Closed (D : List Batch) : Prop :=
  ∀ b ∈ D, ∀ {m : Nat} {V : Type} {A : Arithmetic V}, Labelling m A →
    ¬available b.2.1 m b.2.2 0 b.1
theorem close {D : List Batch} {w : List Nat} (h : verify D w = true) : Closed D := by
  intro b hb m V A L
  exact excluded L h b hb
theorem combine {D E : List Batch} (a : Closed D) (b : Closed E) : Closed (D ++ E) := by
  intro x hx m V A L
  rcases List.mem_append.mp hx with k|k
  · exact a x k L
  exact b x k L
theorem smaller {D : List Batch} (h : Closed D) (b : Batch) (hb : b ∈ D)
    {m M : Nat} {V : Type} {A : Arithmetic V} (L : Labelling M A)
    {p : Map4} (k : p.Fits m M) : ¬available b.2.1 m b.2.2 0 b.1 :=
  h b hb (Map4.pull k L)
end DiffWalk.Pruned

namespace DiffWalk.Cat
open Pruned
def flag (i : Nat) : Nat := 1 <<< i
def entry (n h i : Nat) : Nat := (n >>> (6*(7*h+i))) % 64
def col (n h i : Nat) := entry n h i % 8
def rank (n h i : Nat) := entry n h i / 8
def loc (n h i : Nat) := 7*i + col n h i
def axes (n h i : Nat) : Nat := flag i ||| flag (7+col n h i) ||| flag (14+rank n h i)
def flags (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => (if f k then flag k else 0) ||| flags f k
def own (n e : Nat) : Nat := flags (fun h => col n h (e/7) == e%7) 6
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => f k && every f k
def someAt (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => f k || someAt f k
def single (x : Nat) : Bool := x &&& (x-1) == 0
def visit (n j : Nat) (xs : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, x => xs.contains x
  | k+1, busy, seen, rep, x =>
    let h := 5-k
    if seen &&& flag h != 0 then visit n j xs k busy seen rep x
    else every (fun i =>
      let a := axes n h i
      if busy &&& a != 0 then true else
      let e := loc n h i
      let o := own n e
      if o &&& flag j != 0 then true else
      let r := rep ||| (seen &&& o)
      if single r then visit n j xs k (busy ||| a) (seen ||| o) r (x ||| flag (7*e))
      else true) 7
def menus (n must : Nat) : List Menu → Nat → Bool
  | [], used => must == 0 || used == 63
  | (d,xs)::rest, used =>
    let j := 7-d/8
    j < 6 && d == 8*(7-j) && used &&& flag j == 0 &&
      visit n j xs 6 0 (flag j) 0 0 && (xs.isEmpty || menus n must rest (used ||| flag j))
def primary (n b e : Nat) : Bool :=
  let t := tag b e
  t == 7 || (target b e == 7 &&
    someAt (fun h => col n h (e/7) == e%7 && rank n h (e/7) == t) 6 &&
    (unique b e != 1 || single (flags (fun i => rank n 0 i == t) 7)))
def mandatory (n m e : Nat) : Bool :=
  let v := code m e
  v == 0 || (v == 1 && !(single (own n e)))
def valid (n : Nat) (b : Batch) : Bool :=
  menus n b.2.1 b.2.2 0 && (b.2.1 >>> 343 == 0) &&
  every (fun e => primary n b.1 e && mandatory n b.2.1 e) 49
def zip : List Nat → List Batch → Bool
  | [], [] => true
  | n::ns, b::bs => valid n b && zip ns bs
  | _, _ => false
end DiffWalk.Cat

namespace DiffWalk.Cat
open Pruned
theorem bitFlag (i j : Nat) : (flag i).testBit j = true ↔ i = j := by
  simp only [flag,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
theorem bitFlags (f : Nat → Bool) (k j : Nat) :
    (flags f k).testBit j = true ↔ j < k ∧ f j = true := by
  induction k with
  | zero => simp [flags]
  | succ k ih =>
    simp only [flags,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases e : k = j
    · subst k
      cases v : f j <;> simp [bitFlag]
    cases v : f k <;> simp [bitFlag,e] <;> omega
theorem bitOwn (n e j : Nat) :
    (own n e).testBit j = true ↔ j < 6 ∧ col n j (e/7) = e%7 := by
  rw [own,bitFlags,beq_iff_eq]
theorem bitAxes (n h i j : Nat) :
    (axes n h i).testBit j = true ↔
      (i = j ∨ 7+col n h i = j) ∨ 14+rank n h i = j := by
  simp only [axes,Nat.testBit_or,Bool.or_eq_true,bitFlag]
theorem disjoint {x y : Nat} :
    x &&& y = 0 ↔ ∀ i, x.testBit i = true → y.testBit i = true → False := by
  constructor
  · intro h i a b
    have z := congrArg (fun n : Nat => n.testBit i) h
    simp [a,b] at z
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  cases hx : x.testBit i <;> cases hy : y.testBit i
    <;> first | exact (h i hx hy).elim | simp [hx,hy]
theorem andFlag (x j : Nat) :
    x &&& flag j = 0 ↔ x.testBit j = false := by
  simp only [disjoint, bitFlag]
  constructor
  · intro h
    cases t : x.testBit j
    · rfl
    exact (h j t rfl).elim
  rintro t i b rfl
  rw [t] at b
  contradiction
theorem ofEvery {f : Nat → Bool} {k : Nat}
    (p : every f k = true) (i) (hi : i < k) : f i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [every,Bool.and_eq_true] at p
    by_cases h : i = k
    · exact h.symm ▸ p.1
    exact ih p.2 (by omega)
theorem ofSome {f : Nat → Bool} {k : Nat}
    (p : someAt f k = true) : ∃ i, i < k ∧ f i = true := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [someAt,Bool.or_eq_true] at p
    rcases p with a|a
    · exact ⟨k,Nat.lt_succ_self k,a⟩
    obtain ⟨i,hi,b⟩ := ih a
    exact ⟨i,Nat.lt_succ_of_lt hi,b⟩
theorem single_of_unique {x : Nat}
    (h : ∀ i k, x.testBit i = true → x.testBit k = true → i = k) : single x = true := by
  by_cases hx : x = 0
  · rw [hx]; rfl
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hx
  have eq : x = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases e : i = k
    · rw [← e,hi,Nat.testBit_two_pow_self]
    rw [Nat.testBit_two_pow_of_ne e]
    cases q : x.testBit k with
    | false => rfl
    | true => exact (e (h i k hi q)).elim
  rw [single,eq,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self,beq_self_eq_true]
theorem flags_single {f : Nat → Bool} {i j : Nat}
    (h : single (flags f 7) = true)
    (hi : i < 7) (hj : j < 7) (a : f i = true) (b : f j = true) : i = j := by
  have small : flags f 7 < 2^7 := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    cases q : (flags f 7).testBit k with
    | false => rfl
    | true => exact (Nat.not_lt_of_ge hk ((bitFlags f 7 k).mp q).1).elim
  have table : ∀ x : Fin 128, single x.val = true → ∀ a b : Fin 7,
      x.val.testBit a.val = true → x.val.testBit b.val = true → a = b := by decide +kernel
  exact congrArg Fin.val (table ⟨_,small⟩ h ⟨i,hi⟩ ⟨j,hj⟩
    ((bitFlags _ _ _).mpr ⟨hi,a⟩) ((bitFlags _ _ _).mpr ⟨hj,b⟩))
end DiffWalk.Cat

namespace DiffWalk.Cat.Fast
open Pruned
def rows (f : Nat → Bool) : Bool := f 6 && (f 5 && (f 4 && (f 3 && (f 2 && (f 1 && f 0)))))
def visit (n j : Nat) (xs : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, x => xs.contains x
  | k+1, busy, seen, rep, x =>
    let h := 5-k
    bif Nat.beq (Nat.land seen (flag h)) 0 then
      rows (fun i =>
        let a := axes n h i
        bif Nat.beq (Nat.land busy a) 0 then
          let e := loc n h i
          let o := own n e
          bif Nat.beq (Nat.land o (flag j)) 0 then
            let r := Nat.lor rep (Nat.land seen o)
            bif Nat.beq (Nat.land r (Nat.sub r 1)) 0 then
              visit n j xs k (Nat.lor busy a) (Nat.lor seen o) r (Nat.lor x (flag (7*e)))
            else true
          else true
        else true)
    else visit n j xs k busy seen rep x
def menus (n must : Nat) : List Menu → Nat → Bool
  | [], used => must == 0 || used == 63
  | (d,xs)::rest, used =>
    let j := 7-d/8
    j < 6 && d == 8*(7-j) && used &&& flag j == 0 &&
      visit n j xs 6 0 (flag j) 0 0 && (xs.isEmpty || menus n must rest (used ||| flag j))
def valid (n : Nat) (b : Batch) : Bool :=
  menus n b.2.1 b.2.2 0 && (b.2.1 >>> 343 == 0) &&
  every (fun e => primary n b.1 e && mandatory n b.2.1 e) 49
def zip : List Nat → List Batch → Bool
  | [], [] => true
  | n::ns, b::bs => valid n b && zip ns bs
  | _, _ => false
end DiffWalk.Cat.Fast

namespace DiffWalk.Cat.Fast
open Pruned
theorem append {ns ms : List Nat} {bs cs : List Batch} (a : zip ns bs = true)
    (b : zip ms cs = true) : zip (ns ++ ms) (bs ++ cs) = true := by
  induction ns generalizing bs with
  | nil =>
    cases bs with
    | nil => exact b
    | cons => contradiction
  | cons n ns ih =>
    cases bs with
    | nil => contradiction
    | cons c cs =>
      rw [zip,Bool.and_eq_true] at a
      rw [List.cons_append,List.cons_append,zip,Bool.and_eq_true]
      exact ⟨a.1,ih a.2⟩
theorem split (k : Nat) (ns : List Nat) (bs : List Batch)
    (a : zip (ns.take k) (bs.take k) = true)
    (b : zip (ns.drop k) (bs.drop k) = true) : zip ns bs = true := by
  simpa only [List.take_append_drop] using append a b
end DiffWalk.Cat.Fast

namespace DiffWalk.Cat
open Pruned
abbrev Colour := Nat → Nat → Prop
def Duplicates (n : Nat) (A : Colour) (j h : Nat) : Prop :=
  ∃ e f, e ≠ f ∧ A j e ∧ A j f ∧
     (own n e).testBit h = true ∧ (own n f).testBit h = true
structure Source (n : Nat) (A : Colour) : Prop where
  column : ∀ h, h < 6 → ∀ i, i < 7 → col n h i < 7
  symbol : ∀ h, h < 6 → ∀ i, i < 7 → rank n h i < 7
  reach : ∀ j, j < 6 → ∀ h, h < 6 → h ≠ j → ∃ i, i < 7 ∧ A j (loc n h i)
  omits : ∀ j, j < 6 → ∀ e, A j e → (own n e).testBit j = false
  distinct : ∀ j k e, j < 6 → k < 6 → A j e → A k e → j = k
  disjoint : ∀ j, j < 6 → ∀ h i k l, h < 6 → i < 7 → k < 6 → l < 7 →
    A j (loc n h i) → A j (loc n k l) → loc n h i ≠ loc n k l →
    axes n h i &&& axes n k l = 0
  apart : ∀ j, j < 6 → ∀ h k, Duplicates n A j h → Duplicates n A j k → h = k
  repeated : ∀ e, e < 49 → ∀ h k, h ≠ k →
    (own n e).testBit h = true → (own n e).testBit k = true → ∃ j, j < 6 ∧ A j e
def Has (n x h : Nat) := ∃ e, x.testBit (7*e) = true ∧ (own n e).testBit h = true
def Exact (A : Colour) (j x : Nat) :=
  ∀ i, x.testBit i = true → ∃ e, i = 7*e ∧ A j e
structure Choice (n : Nat) (A : Colour) (j x : Nat) : Prop where
  support : Exact A j x
  covers : ∀ h, h < 6 → h ≠ j → Has n x h
structure State (n : Nat) (A : Colour) (j h busy seen rep x : Nat) : Prop where
  processed : ∀ k, k < h → seen.testBit k = true
  history : ∀ k, seen.testBit k = true ↔ k = j ∨ Has n x k
  support : Exact A j x
  free : ∀ k i, k < 6 → i < 7 → seen.testBit k = false →
    A j (loc n k i) → busy &&& axes n k i = 0
  twice : ∀ k, rep.testBit k = true → Duplicates n A j k
variable {A : Colour} {n j h busy seen rep x : Nat}
theorem Source.member (a : Source n A) (hh : h < 6) {i : Nat} (hi : i < 7) :
    (own n (loc n h i)).testBit h = true := by
  rw [bitOwn]
  have b := a.column h hh i hi
  have d : loc n h i / 7 = i := by unfold loc; omega
  rw [d]
  exact ⟨hh,by unfold loc; omega⟩
theorem Exact.at (s : Exact A j x) {e : Nat} (he : x.testBit (7*e) = true) : A j e := by
  obtain ⟨t,eq,ht⟩ := s _ he
  rwa [show e = t by omega]
theorem Choice.retains (a : Source n A) (hj : j < 6) (c : Choice n A j x)
    {e k : Nat} (he : A j e) (ne : h ≠ k) (u : (own n e).testBit h = true)
    (v : (own n e).testBit k = true) : x.testBit (7*e) = true := by
  cases q : x.testBit (7*e) with
  | true => rfl
  | false =>
    have twice (l) (hl : (own n e).testBit l = true) : Duplicates n A j l := by
      have nlj : l ≠ j := by
        rintro rfl
        rw [a.omits _ hj _ he] at hl
        contradiction
      obtain ⟨f,hf,of'⟩ := c.covers l ((bitOwn _ _ _).mp hl).1 nlj
      refine ⟨e,f,?_,he,c.support.at hf,hl,of'⟩
      rintro rfl
      rw [q] at hf
      contradiction
    exact (ne (a.apart j hj h k (twice _ u) (twice _ v))).elim
theorem start (n : Nat) (A : Colour) (j : Nat) :
    State n A j 0 0 (flag j) 0 0 := by
  refine ⟨fun k hk => (Nat.not_lt_zero _ hk).elim,?_,?_,?_,?_⟩
  · intro k
    rw [bitFlag]
    simp [Has]
    exact eq_comm
  · simp [Exact]
  · simp
  simp
theorem State.skip (s : State n A j h busy seen rep x) (e : seen.testBit h = true) :
    State n A j (h+1) busy seen rep x := by
  refine {s with processed := ?_}
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with q|q
  · exact s.processed k q
  exact q.symm ▸ e
theorem State.fresh (s : State n A j h busy seen rep x) (a : Source n A)
    (hh : h < 6) (unseen : seen.testBit h = false) {i : Nat} (hi : i < 7) :
    x.testBit (7 * loc n h i) = false := by
  cases q : x.testBit (7 * loc n h i) with
  | false => rfl
  | true =>
    have p := (s.history h).mpr (.inr ⟨_,q,a.member hh hi⟩)
    rw [unseen] at p
    contradiction
theorem State.repeat (s : State n A j h busy seen rep x) (a : Source n A)
    (hj : j < 6) (hh : h < 6) (unseen : seen.testBit h = false)
    {i : Nat} (hi : i < 7) (coloured : A j (loc n h i)) :
    ∀ k, (rep ||| (seen &&& own n (loc n h i))).testBit k = true → Duplicates n A j k := by
  intro k w
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at w
  rcases w with v|⟨b,o⟩
  · exact s.twice _ v
  rcases (s.history k).mp b with rfl|⟨e,use,p⟩
  · rw [a.omits _ hj _ coloured] at o
    contradiction
  refine ⟨e,_,?_,s.support.at use,coloured,p,o⟩
  rintro rfl
  rw [s.fresh a hh unseen hi] at use
  contradiction
theorem State.add (s : State n A j h busy seen rep x) (a : Source n A)
    (hj : j < 6) (hh : h < 6) (unseen : seen.testBit h = false)
    {i : Nat} (hi : i < 7) (coloured : A j (loc n h i)) :
    State n A j (h+1) (busy ||| axes n h i) (seen ||| own n (loc n h i))
      (rep ||| (seen &&& own n (loc n h i))) (x ||| flag (7*loc n h i)) := by
  refine ⟨?_,?_,?_,?_,s.repeat a hj hh unseen hi coloured⟩
  · intro k hk
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with q|rfl
    · exact .inl (s.processed _ q)
    exact .inr (a.member hh hi)
  · intro k
    rw [Nat.testBit_or,Bool.or_eq_true,s.history]
    constructor
    · rintro ((hkj|⟨e,b,p⟩)|o)
      · exact .inl hkj
      · exact .inr ⟨e,by simp [b],p⟩
      exact .inr ⟨_,by simp [Bool.or_eq_true,bitFlag],o⟩
    rintro (hkj|⟨e,b,p⟩)
    · exact .inl (.inl hkj)
    rw [Nat.testBit_or,Bool.or_eq_true,bitFlag] at b
    rcases b with f|f
    · exact .inl (.inr ⟨e,f,p⟩)
    exact .inr (by rwa [show loc n h i = e by omega])
  · intro k hk
    rw [Nat.testBit_or,Bool.or_eq_true,bitFlag] at hk
    exact hk.elim (s.support k) (fun e => ⟨_,e.symm,coloured⟩)
  intro k l hk hl missing c
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at missing
  have ne : loc n h i ≠ loc n k l := by
    intro e
    have q := missing.2
    rw [e,a.member hk hl] at q
    contradiction
  rw [Nat.and_or_distrib_right,s.free _ _ hk hl missing.1 c,
    a.disjoint j hj h i k l hh hi hk hl coloured c ne]
  rfl
end DiffWalk.Cat

namespace DiffWalk.Cat.Fast
open Pruned
theorem rows_mem {f : Nat → Bool} (ok : rows f = true) (i : Nat) (h : i < 7) : f i = true := by
  simp only [rows,Bool.and_eq_true] at ok
  have a : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
theorem flag_eq (x i : Nat) : Nat.beq (Nat.land x (flag i)) 0 = !x.testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq,Bool.not_eq_true']
  exact andFlag x i
variable {A : Colour} {n j : Nat}
theorem exists_choice (a : Source n A) (hj : j < 6)
    {xs : List Nat} {k busy seen rep x : Nat} (hk : k ≤ 6)
    (s : State n A j (6-k) busy seen rep x)
    (ok : visit n j xs k busy seen rep x = true) :
    ∃ y ∈ xs, Choice n A j y := by
  induction k generalizing busy seen rep x with
  | zero =>
    rw [visit,List.contains_iff_mem] at ok
    refine ⟨x,ok,s.support,?_⟩
    intro h hh ne
    exact ((s.history h).mp (s.processed h hh)).resolve_left ne
  | succ k ih =>
    let h := 5-k
    have hh : h < 6 := by unfold h; omega
    have pred : 6-(k+1) = h := by unfold h; omega
    have next : 6-k = h+1 := by unfold h; omega
    rw [pred] at s
    rw [visit] at ok
    dsimp only at ok
    rw [flag_eq] at ok
    cases q : seen.testBit h with
    | true =>
      rw [show seen.testBit (5-k) = true from q] at ok
      have sc := s.skip q
      rw [← next] at sc
      exact ih (by omega) sc ok
    | false =>
      rw [show seen.testBit (5-k) = false from q] at ok
      have ne : h ≠ j := by
        intro eq
        have yes := (s.history h).mpr (.inl eq)
        rw [q] at yes
        contradiction
      obtain ⟨i,hi,coloured⟩ := a.reach j hj h hh ne
      rw [Bool.not_false,cond_true] at ok
      have row := rows_mem ok i hi
      have free : Nat.beq (Nat.land busy (axes n (5-k) i)) 0 = true := by
        rw [Nat.beq_eq]
        exact s.free _ _ hh hi q coloured
      rw [free,cond_true,flag_eq,a.omits j hj _ coloured,Bool.not_false,cond_true] at row
      have one : Nat.beq (Nat.land
          (Nat.lor rep (Nat.land seen (own n (loc n (5-k) i))))
          (Nat.sub (Nat.lor rep (Nat.land seen (own n (loc n (5-k) i)))) 1)) 0 = true := by
        simp only [Nat.beq_eq,Nat.land_eq,Nat.lor_eq,Nat.sub_eq]
        apply eq_of_beq
        apply single_of_unique
        intro u v hu hv
        exact a.apart j hj u v (s.repeat a hj hh q hi coloured u hu)
          (s.repeat a hj hh q hi coloured v hv)
      rw [one,cond_true] at row
      have sc := s.add a hj hh q hi coloured
      rw [← next] at sc
      exact ih (by omega) sc row
theorem menu_choice (a : Source n A) (hj : j < 6)
    {xs : List Nat} (ok : visit n j xs 6 0 (flag j) 0 0 = true) :
    ∃ y ∈ xs, Choice n A j y :=
  exists_choice a hj (Nat.le_refl _) (start _ _ _) ok
end DiffWalk.Cat.Fast

namespace DiffWalk.Cat
open Pruned
variable {A : Colour} {n b m j x e : Nat}
theorem bitCode (z e i : Nat) :
    (code z e).testBit i = true ↔ i < 7 ∧ z.testBit (7*e+i) = true := by
  change (((z >>> (7*e)) % 2^7).testBit i = true) ↔ _
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq]
theorem Exact.digit (s : Exact A j x) (e : Nat) :
    code x e = if x.testBit (7*e) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [bitCode]
  cases h : x.testBit (7*e)
  · simp only [Bool.false_eq_true,if_false,Nat.zero_testBit,iff_false]
    rintro ⟨hi,t⟩
    obtain ⟨_,eq,_⟩ := s _ t
    have : i = 0 := by omega
    rw [this,Nat.add_zero,h] at t
    contradiction
  simp only [if_true,Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨hi,t⟩
    obtain ⟨_,eq,_⟩ := s _ t
    omega
  rintro rfl
  exact ⟨by decide,h⟩
theorem Exact.scale (s : Exact A j x) (d : Nat) (hd : d < 128) (e : Nat) :
    code (x*d) e = if x.testBit (7*e) then d else 0 := by
  have aligned (k) : (x*d) >>> (7*k) = (x >>> (7*k))*d := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Nat.shiftRight_add,Nat.shiftRight_add x,ih]
      have noCarry : (x >>> (7*k)) % 128 * d < 128 := by
        change code x k * d < 128
        rw [s.digit]
        split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega
      let y := x >>> (7*k)
      have write : y*d = 128*(y/128*d)+(y%128)*d := by
        rw [← Nat.mul_assoc,← Nat.add_mul,Nat.div_add_mod]
      change (y*d) >>> 7 = (y >>> 7)*d
      rw [write,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        show (2:Nat)^7 = 128 by decide,Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt noCarry,Nat.add_zero]
  rw [code,aligned,← Nat.mod_mul_mod]
  change (code x e * d) % 128 = _
  rw [s.digit]
  split <;> simp [Nat.mod_eq_of_lt hd]
theorem changeCode (s : Exact A j x) {d : Nat} (hd : d < 128) (u e : Nat) :
    code (u ^^^ (x*d)) e = code u e ^^^ (if x.testBit (7*e) then d else 0) := by
  have t : code (u ^^^ (x*d)) e = code u e ^^^ code (x*d) e := by
    change ((u ^^^ (x*d)) >>> (7*e)) % 2^7 =
      (u >>> (7*e)) % 2^7 ^^^ ((x*d) >>> (7*e)) % 2^7
    rw [Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]
  rw [t,s.scale d hd]
theorem toggle (hj : j < 6) {a : Nat} (ha : a < 128) (q : a / 8 % 8 = 7) :
    let z := a ^^^ (8*(7-j))
    z%8 = a%8 ∧ z/8%8 = j ∧ z/64 = a/64 := by
  have t : ∀ i : Fin 6, ∀ a : Fin 128, a.val/8%8 = 7 →
      let z := a.val ^^^ (8*(7-i.val))
      z%8 = a.val%8 ∧ z/8%8 = i.val ∧ z/64 = a.val/64 := by decide +kernel
  exact t ⟨j,hj⟩ ⟨a,ha⟩ q
theorem specPrimary (ok : primary n b e = true) (ht : tag b e < 7) :
    target b e = 7 ∧
    (∃ h, h < 6 ∧ col n h (e/7) = e%7 ∧ rank n h (e/7) = tag b e) ∧
    (unique b e = 1 → ∀ i k, i < 7 → k < 7 →
       rank n 0 i = tag b e → rank n 0 k = tag b e → i = k) := by
  simp only [primary,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
  obtain ⟨⟨t,w⟩,u⟩ := ok.resolve_left (Nat.ne_of_lt ht)
  obtain ⟨h,hh,hit⟩ := ofSome w
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hit
  refine ⟨t,⟨h,hh,hit⟩,?_⟩
  intro eq i k hi hk a b'
  exact flags_single (u.resolve_left (fun q => q eq)) hi hk (beq_iff_eq.mpr a) (beq_iff_eq.mpr b')
def Compulsory (n m : Nat) : Prop :=
  ∀ i, m.testBit i = true → ∃ e, e < 49 ∧ i = 7*e ∧ ∃ h k, h ≠ k ∧
    (own n e).testBit h = true ∧ (own n e).testBit k = true
theorem specMandatory (bound : m >>> 343 = 0)
    (rows : ∀ e, e < 49 → mandatory n m e = true) : Compulsory n m := by
  intro i bit
  have li : i < 343 := by
    apply Nat.lt_of_not_ge
    intro g
    have a := congrArg (fun u : Nat => u.testBit (i-343)) bound
    simp only [Nat.testBit_shiftRight,Nat.add_sub_of_le g,bit,Nat.zero_testBit] at a
    contradiction
  let e := i/7
  have le : e < 49 := by unfold e; omega
  have eq : i = 7*e + i%7 := by unfold e; omega
  have c := (bitCode m e (i%7)).mpr ⟨by omega,by rwa [←eq]⟩
  have v := rows _ le
  simp only [mandatory,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at v
  rcases v with zero|⟨one,f⟩
  · rw [zero,Nat.zero_testBit] at c
    contradiction
  rw [one,Nat.testBit_one_eq_true_iff_self_eq_zero] at c
  refine ⟨e,le,by omega,?_⟩
  apply Classical.byContradiction
  intro no
  have r : single (own n e) = true := by
    apply single_of_unique
    intro h k a b
    exact Classical.byContradiction fun ne => no ⟨h,k,ne,a,b⟩
  rw [f] at r
  contradiction
end DiffWalk.Cat

namespace DiffWalk.Cat
open Pruned
def Shared (n e : Nat) := ∃ h k, h ≠ k ∧
   (own n e).testBit h = true ∧ (own n e).testBit k = true
def Realises (n : Nat) (A : Colour) (m : Nat) : Prop :=
  ∀ e, e < 49 → tag m e < 7 →
    (∃ h, h < 6 ∧ col n h (e/7) = e%7 ∧ rank n h (e/7) = tag m e) ∧
    (unique m e = 1 → ∀ i k, i < 7 → k < 7 →
        rank n 0 i = tag m e → rank n 0 k = tag m e → i = k) ∧
    (target m e < 6 → A (target m e) e)
structure Frontier (n : Nat) (A : Colour) (m used seen : Nat) : Prop where
  placed : Realises n A m
  unused : ∀ e, e < 49 → tag m e < 7 → seen.testBit (7*e) = false → target m e = 7
  marked : ∀ i, seen.testBit i = true → ∃ e j, i = 7*e ∧ j < 6 ∧ used.testBit j = true ∧ A j e
  covered : ∀ e, Shared n e → ∀ j, j < 6 → used.testBit j = true → A j e → seen.testBit (7*e) = true
variable {n m j x used seen must : Nat} {A : Colour}
theorem freshBoard (A : Colour) (ok : ∀ e, e < 49 → primary n m e = true) :
    Frontier n A m 0 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he ht
    obtain ⟨t,h,u⟩ := specPrimary (ok e he) ht
    exact ⟨h,u,fun a => by omega⟩
  · intro e he ht _
    exact (specPrimary (ok e he) ht).1
  · simp
  simp
theorem Frontier.apart (f : Frontier n A m used seen) (a : Source n A)
    (hj : j < 6) (z : used.testBit j = false) (c : Choice n A j x) : seen &&& x = 0 := by
  apply disjoint.mpr
  intro i b p
  obtain ⟨e,k,rfl,hk,u,mk⟩ := f.marked _ b
  have eq := a.distinct k j e hk hj mk (c.support.at p)
  rw [eq,z] at u
  contradiction
theorem Frontier.finish (f : Frontier n A m used seen) (a : Source n A)
    (r : Compulsory n must) (all : used = 63) : seen &&& must = must := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases b : must.testBit i with
  | false => simp
  | true =>
    obtain ⟨e,he,rfl,h,k,ne,p,q⟩ := r _ b
    obtain ⟨j,hj,c⟩ := a.repeated e he h k ne p q
    have t : used.testBit j = true := by
      rw [all,show 63 = (2:Nat)^6 - 1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact hj
    rw [f.covered _ ⟨h,k,ne,p,q⟩ _ hj t c]
    rfl
theorem ProjectionDigit (hj : j < 6) {p : Nat} (hp : p < 128) :
    (p ^^^ (8*(7-j)))%8 = p%8 := by
  have t : ∀ i : Fin 6, ∀ a : Fin 128,
      (a.val ^^^ (8*(7-i.val)))%8 = a.val%8 := by decide +kernel
  exact t ⟨j,hj⟩ ⟨p,hp⟩
theorem Frontier.extend (f : Frontier n A m used seen) (a : Source n A) (hj : j < 6)
    (c : Choice n A j x) (dis : seen &&& x = 0) :
    Frontier n A (m ^^^ x*(8*(7-j))) (used ||| flag j) (seen ||| x) := by
  let m' := m ^^^ x*(8*(7-j))
  have digit (e : Nat) : code m' e =
      code m e ^^^ (if x.testBit (7*e) then 8*(7-j) else 0) :=
    changeCode c.support (by omega) m e
  have preserve (e : Nat) : tag m' e = tag m e := by
    unfold tag
    rw [digit]
    split
    · exact ProjectionDigit hj (Nat.mod_lt _ (by decide))
    simp
  refine ⟨?_,?_,?_,?_⟩
  · intro e he ht
    change tag m' e < 7 at ht
    rw [preserve] at ht
    obtain ⟨w,u,t⟩ := f.placed e he ht
    change (∃ h, h < 6 ∧ col n h (e/7) = e%7 ∧ rank n h (e/7) = tag m' e) ∧
      (unique m' e = 1 → ∀ i k, i < 7 → k < 7 →
        rank n 0 i = tag m' e → rank n 0 k = tag m' e → i = k) ∧
      (target m' e < 6 → A (target m' e) e)
    rw [preserve]
    refine ⟨w,?_⟩
    cases b : x.testBit (7*e) with
    | false =>
      have eq : code m' e = code m e := by simp [digit,b]
      unfold unique target
      rw [eq]
      exact ⟨u,t⟩
    | true =>
      have p : seen.testBit (7*e) = false := by
        cases h : seen.testBit (7*e)
        · rfl
        exact (disjoint.mp dis _ h b).elim
      obtain ⟨_,tv,sv⟩ := toggle hj (show code m e < 128 from Nat.mod_lt _ (by decide))
        (f.unused e he ht p)
      unfold unique target
      rw [digit,if_pos b,tv,sv]
      exact ⟨u,fun _ => c.support.at b⟩
  · intro e he ht free
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at free
    change tag m' e < 7 at ht
    rw [preserve] at ht
    change target m' e = 7
    have eq : code m' e = code m e := by simp [digit,free.2]
    rw [target,eq]
    exact f.unused e he ht free.1
  · intro i hi
    rw [Nat.testBit_or,Bool.or_eq_true] at hi
    rcases hi with b|b
    · obtain ⟨e,k,eq,hk,u,v⟩ := f.marked _ b
      exact ⟨e,k,eq,hk,by simp [u],v⟩
    obtain ⟨e,eq,p⟩ := c.support _ b
    exact ⟨e,j,eq,hj,by simp [Bool.or_eq_true,bitFlag],p⟩
  intro e sh k hk u p
  rw [Nat.testBit_or,Bool.or_eq_true,bitFlag] at u
  rw [Nat.testBit_or,Bool.or_eq_true]
  rcases u with b|rfl
  · exact .inl (f.covered _ sh _ hk b p)
  obtain ⟨h,l,ne,v,w⟩ := sh
  exact .inr (Choice.retains a hj c p ne v w)
namespace Fast
theorem combine_classes (a : Source n A) (r : Compulsory n must) {gs : List Menu}
    (f : Frontier n A m used seen) (ok : menus n must gs used = true) :
    ∃ t, Realises n A t ∧ available must t gs seen m := by
  induction gs generalizing used seen m with
  | nil =>
    simp only [menus,Bool.or_eq_true,beq_iff_eq] at ok
    refine ⟨m,f.placed,?_⟩
    rw [available]
    refine ⟨?_,rfl⟩
    rcases ok with z|all
    · simp [z]
    exact f.finish a r all
  | cons p gs ih =>
    obtain ⟨d,xs⟩ := p
    simp only [menus,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hj,eq⟩,fresh⟩,pass⟩,tail⟩ := ok
    obtain ⟨x,mem,c⟩ := menu_choice a hj pass
    have dis := f.apart a hj ((andFlag _ _).mp fresh) c
    have fresh' := f.extend a hj c dis
    have checked := tail.resolve_left (fun e => by
      have z := List.isEmpty_iff.mp e
      rw [z] at mem
      contradiction)
    obtain ⟨t,b,v⟩ := ih fresh' checked
    refine ⟨t,b,?_⟩
    rw [available]
    exact ⟨x,mem,dis,by rw [eq]; exact v⟩
theorem cover (a : Source n A) {b : Batch} (ok : valid n b = true) :
    ∃ m, Realises n A m ∧ available b.2.1 m b.2.2 0 b.1 := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨pass,bound⟩,h⟩ := ok
  have good (e) (he : e < 49) : primary n b.1 e = true ∧ mandatory n b.2.1 e = true := by
    rw [← Bool.and_eq_true]
    exact ofEvery h e he
  have r := specMandatory (eq_of_beq bound) (n:=n) (fun e he => (good e he).2)
  have f := freshBoard A (n:=n) (fun e he => (good e he).1)
  exact combine_classes a r f pass
theorem zip_mem {L : List Nat} {D : List Batch} (checked : zip L D = true) (mem : n ∈ L) :
    ∃ b ∈ D, valid n b = true := by
  induction L generalizing D with
  | nil => contradiction
  | cons x xs ih =>
    cases D with
    | nil => contradiction
    | cons b bs =>
      rw [zip,Bool.and_eq_true] at checked
      rcases List.mem_cons.mp mem with rfl|h
      · exact ⟨b,List.mem_cons_self,checked.1⟩
      obtain ⟨c,m,hc⟩ := ih checked.2 h
      exact ⟨c,List.mem_cons_of_mem _ m,hc⟩
theorem contradiction_of_mem (a : Source n A)
    {V : Type} {arith : Arithmetic V}
    (semantics : ∀ m, Realises n A m → Nonempty (Labelling m arith))
    {L : List Nat} {D : List Batch} (checked : zip L D = true) (closed : Closed D)
    (mem : n ∈ L) : False := by
  obtain ⟨b,hb,ok⟩ := zip_mem checked mem
  obtain ⟨m,r,s⟩ := cover a ok
  obtain ⟨lab⟩ := semantics m r
  exact closed b hb lab s
end Fast
end DiffWalk.Cat

namespace DiffWalk.Orbit
inductive Tree where
| leaf (xs : List Nat)
| fork (a b : Tree)
def Tree.items : Tree → List Nat
| .leaf l => l
| .fork a b => a.items ++ b.items
def Tree.lookup : Tree → Nat → Option Nat
| .leaf l, n => l[n]?
| .fork a b, n => if n % 2 = 0 then a.lookup (n/2) else b.lookup (n/2)
theorem Tree.found {t : Tree} {k x : Nat} (h : t.lookup k = some x) : x ∈ t.items := by
  induction t generalizing k with
  | leaf l => exact List.mem_of_getElem? h
  | fork a b i j =>
    rw [Tree.items, List.mem_append]
    rw [lookup] at h
    split at h
    · exact .inl (i h)
    · exact .inr (j h)
def num (f i : Nat) := (f >>> (3*i)) % 8
def atCell (n h i : Nat) := (n >>> (6*(7*h+i))) % 64
def every (p : Nat → Bool) : Nat → Bool
| 0 => true
| n+1 => p n && every p n
theorem all_of {p : Nat → Bool} {n : Nat} (h : every p n = true) (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    exact ih h.2 (by omega)
def perm (n f inv : Nat) := every (fun i => decide (num f i < n) && num inv (num f i) == i) n
theorem good {n f inv : Nat} (h : perm n f inv = true) :
    ∃ a : Fin n → Fin n, (∀ i j, a i = a j → i = j) ∧ (∀ i, (a i).val = num f i.val) := by
  have ok (i : Fin n) : num f i.val < n ∧ num inv (num f i.val) = i.val := by
    have e := all_of h i.val i.isLt
    simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using e
  refine ⟨fun i => ⟨num f i.val,(ok i).1⟩,?_,fun i => rfl⟩
  intro i j e
  have z : num f i.val = num f j.val := congrArg Fin.val e
  exact Fin.ext ((ok i).2.symm.trans ((congrArg (num inv) z).trans (ok j).2))
def test (a b g r c t : Nat) :=
  every (fun h => every (fun i =>
    let v := atCell a h i
    atCell b (num g h) (num r i) == num c (v%8) + 8*num t (v/8)) 7) 6
def verify (a b w : Nat) :=
  if a == b then true else
  perm 6 w (w >>> 81) && perm 7 (w >>> 18) (w >>> 99) &&
  perm 7 (w >>> 39) (w >>> 120) && perm 7 (w >>> 60) (w >>> 141) &&
  test a b w (w >>> 18) (w >>> 39) (w >>> 60)
def Same (a b : Nat) : Prop :=
  ∃ (g : Fin 6 → Fin 6) (r c t : Fin 7 → Fin 7),
    (∀ i j, g i = g j → i = j) ∧ (∀ i j, r i = r j → i = j) ∧
    (∀ i j, c i = c j → i = j) ∧ (∀ i j, t i = t j → i = j) ∧
    ∀ (h : Fin 6) (i j u : Fin 7), atCell a h.val i.val = j.val + 8*u.val →
       atCell b (g h).val (r i).val = (c j).val + 8*(t u).val
theorem valid {a b w : Nat} (h : verify a b w = true) : Same a b := by
  unfold verify at h
  split at h
  · rename_i e
    have : a = b := by simpa using e
    subst b
    exact ⟨id,id,id,id,fun _ _ x => x,fun _ _ x => x,fun _ _ x => x,fun _ _ x => x,fun _ _ _ _ x => x⟩
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hg,hr⟩,hc⟩,ht⟩,hh⟩ := h
  obtain ⟨g,ig,eg⟩ := good hg
  obtain ⟨r,ir,er⟩ := good hr
  obtain ⟨c,ic,ec⟩ := good hc
  obtain ⟨t,it,et⟩ := good ht
  refine ⟨g,r,c,t,ig,ir,ic,it,?_⟩
  intro k i j u e
  rw [eg,er,ec,et]
  have q := all_of (all_of hh k.val k.isLt) i.val i.isLt
  have z := beq_iff_eq.mp q
  have ej : atCell a k.val i.val % 8 = j.val := by omega
  have eu : atCell a k.val i.val / 8 = u.val := by omega
  rw [ej,eu] at z
  exact z
def check (d : Tree) : List Nat → List Nat → Bool
| [], [] => true
| a::l, w::ws => match d.lookup (w >>> 162) with
   | some b => verify a b w && check d l ws
   | none => false
| _, _ => false
def Covers (C L : List Nat) := ∀ a ∈ L, ∃ b ∈ C, Same a b
theorem sound {d : Tree} {L W : List Nat} (ok : check d L W = true) : Covers d.items L := by
  induction L generalizing W with
  | nil => intro a ha; contradiction
  | cons x l ih =>
    cases W with
    | nil => contradiction
    | cons w ws =>
      rw [check] at ok
      cases e : d.lookup (w >>> 162) with
      | none => simp [e] at ok
      | some b =>
        simp only [e,Bool.and_eq_true] at ok
        intro a ha
        rcases List.mem_cons.mp ha with rfl|m
        · exact ⟨b,Tree.found e,valid ok.1⟩
        exact ih ok.2 a m
theorem join {C L R : List Nat} (a : Covers C L) (b : Covers C R) : Covers C (L ++ R) := by
  intro x h
  exact (List.mem_append.mp h).elim (a x) (b x)
theorem joinGroups {C : List Nat} {L : List (List Nat)} {R : List Nat}
    (a : Covers C R) (b : Covers C L.flatten) : Covers C (R :: L).flatten := join a b
end DiffWalk.Orbit

namespace J.Cut.Projected
open Finset Function Projection Marked
open scoped Classical
def tags (tag : I → I) (X Y : Seq) :=
  ∀ i j, tag i = tag j ↔ X i + Y i = X j + Y j
def merge (a b : I) : I → I := fun i => if i = b then a else i
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ}
theorem labels (m : Match P S X Y Z W c) :
    tags id X Y ∨ ∃ a b, a < b ∧ tags (merge a b) X Y := by
  let u := fun i => X i + Y i
  by_cases ok : Injective u
  · exact .inl fun _ _ => ok.eq_iff.symm
  right
  obtain ⟨i,j,ne,e⟩ := Exchange.collision_iff.mpr ok
  have orient : ∃ a b, a < b ∧ u a = u b :=
    (lt_or_gt_of_ne ne).elim (fun h => ⟨i,j,h,e⟩) (fun h => ⟨j,i,h,e.symm⟩)
  obtain ⟨a,b,ab,tie⟩ := orient
  let s := univ.erase b
  have mem (i) : merge a b i ∈ s := by
    by_cases h : i = b
    · simp [merge,s,h,ab.ne]
    simp [merge,s,h]
  have same (i) : u (merge a b i) = u i := by
    by_cases h : i = b
    · rw [merge,if_pos h,h]; exact tie
    simp [merge,h]
  have sub : univ.image u ⊆ s.image u := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_,mem i,same i⟩
  have sz : s.card = 6 := by
    rw [show s = univ.erase b from rfl,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have inj := card_image_iff.mp (le_antisymm (card_image_le (s := s) (f := u))
    (sz.le.trans (m.sz.trans (card_le_card sub))))
  refine ⟨a,b,ab,fun i j => ?_⟩
  change merge a b i = merge a b j ↔ u i = u j
  exact ⟨fun e => (same i).symm.trans ((congrArg u e).trans (same j)),
    fun e => inj (mem i) (mem j) ((same i).trans (e.trans (same j).symm))⟩
abbrev Point := I × I
def atRow (P : Fam) (h : H) (i : I) : Point := (i,P h i)
def chosen (P : Fam) (r : Picks) (j : H) :=
  (univ.erase j).image fun h => atRow P h (r h j)
def many (P : Fam) (r : Picks) (j h : H) :=
  ∃ i l, i ≠ l ∧ atRow P h i ∈ chosen P r j ∧ atRow P h l ∈ chosen P r j
structure Cover (P S : Fam) (tag : I → I) (r : Picks) : Prop where
  constant : ∀ h k i, P h i = P k i → tag (S h i) = tag (S k i)
  hit : ∀ h j, (∃ i, atRow P h i ∈ chosen P r j) ↔ j ≠ h
  different : ∀ i j, i ≠ j → Disjoint (chosen P r i) (chosen P r j)
  required : ∀ h k i, h ≠ k → P h i = P k i → ∃ j, atRow P h i ∈ chosen P r j
  row : ∀ j, Set.InjOn (fun p : Point => p.1) ↑(chosen P r j)
  col : ∀ j, Set.InjOn (fun p : Point => p.2) ↑(chosen P r j)
  sym : ∀ j h k i l, atRow P h i ∈ chosen P r j → atRow P k l ∈ chosen P r j →
    tag (S h i) = tag (S k l) → i = l
  single : ∀ j h k, many P r j h → many P r j k → h = k
set_option maxHeartbeats 800000 in
theorem coverage (m : Match P S X Y Z W c) {tag : I → I} (t : tags tag X Y)
    {r : Picks} (pl : placement P S r)
    (fit : ∀ h j, j ≠ h → Z (r h j) + Y (P h (r h j)) = c j) :
    Cover P S tag r := by
  have val (j) (p : Point) (hp : p ∈ chosen P r j) : Z p.1 + Y p.2 = c j := by
    obtain ⟨h,hj,rfl⟩ := mem_image.mp hp
    exact fit h j (Ne.symm (mem_erase.mp hj).1)
  have occurs (h j) (ne : j ≠ h) : atRow P h (r h j) ∈ chosen P r j :=
    mem_image.mpr ⟨h,mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h k i e
    rw [t _ _,← m.add h i,← m.add k i,e]
  · intro h j
    constructor
    · rintro ⟨i,hi⟩
      exact (m.cover h j).mp ⟨i,val _ _ hi⟩
    exact fun ne => ⟨_,occurs _ _ ne⟩
  · intro i j ne
    exact disjoint_left.mpr fun p hp hq => ne (m.ci ((val _ p hp).symm.trans (val _ p hq)))
  · intro h k i ne same
    rcases pl.2.2.2.1 h k i ne same with ⟨j,n,e⟩|⟨j,n,e⟩
    · exact ⟨j,e ▸ occurs _ _ n⟩
    have z : atRow P h i = atRow P k (r k j) := by simp [atRow,e,same]
    exact ⟨j,z.symm ▸ occurs _ _ n⟩
  · intro j a ha b hb eq
    have e := (val _ _ ha).trans (val _ _ hb).symm
    change a.1 = b.1 at eq
    rw [eq] at e
    exact Prod.ext eq (m.yi (add_left_cancel e))
  · intro j a ha b hb eq
    have e := (val _ _ ha).trans (val _ _ hb).symm
    change a.2 = b.2 at eq
    rw [eq] at e
    exact Prod.ext (m.zi (add_right_cancel e)) eq
  · intro j h k i l hi hl e
    have w := (t _ _).mp e
    rw [← m.add h i,← m.add k l] at w
    have u : Z i + Y (P h i) = Z l + Y (P k l) := (val _ _ hi).trans (val _ _ hl).symm
    apply m.diff
    dsimp only
    linarith only [u,w]
  rintro j h k ⟨a,b,ab,ha,hb⟩ ⟨d,e,de,hd,he⟩
  by_contra ne
  have g := (val j _ ha).symm
  exact m.apart h k ne a (.inr ⟨a,b,ab,rfl,(val j _ hb).trans g⟩)
    ⟨d,(val j _ hd).trans g⟩ (.inr ⟨d,e,de,(val j _ hd).trans g,(val j _ he).trans g⟩)
theorem produces (m : Match P S X Y Z W c) {tag : I → I} (t : tags tag X Y) :
    ∃ r, Cover P S tag r ∧
      ∀ j, ∀ p ∈ chosen P r j, Z p.1 + Y p.2 = c j := by
  obtain ⟨r,diag,inj,fit⟩ := choose_marks m
  refine ⟨r,coverage m t (placements m r diag inj fit) fit,?_⟩
  intro j p hp
  obtain ⟨h,hj,rfl⟩ := mem_image.mp hp
  exact fit h j (Ne.symm (mem_erase.mp hj).1)
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection Marked
open scoped Classical
abbrev Block := Finset Point
def touches (P : Fam) (A : Block) (h : H) :=
  ∃ i, atRow P h i ∈ A
def twice (P : Fam) (A : Block) (h : H) :=
  ∃ i k, i ≠ k ∧ atRow P h i ∈ A ∧ atRow P h k ∈ A
structure Guard (P S : Fam) (tag : I → I) (j : H) (A : Block) : Prop where
  miss : ¬touches P A j
  rows : Set.InjOn (fun p : Point => p.1) ↑A
  columns : Set.InjOn (fun p : Point => p.2) ↑A
  primary : ∀ h k i l, atRow P h i ∈ A → atRow P k l ∈ A →
    tag (S h i) = tag (S k l) → i = l
  single : ∀ h k, twice P A h → twice P A k → h = k
def firstMissing (P : Fam) (j : H) (A : Block) (h : H) :=
  h ≠ j ∧ ¬touches P A h ∧ ∀ k, k < h → k ≠ j → touches P A k
inductive Route (P S : Fam) (tag : I → I) (j : H) : Block → Prop
  | start : Route P S tag j ∅
  | step {A : Block} (h : H) (i : I) (before : Route P S tag j A)
      (least : firstMissing P j A h) (ok : Guard P S tag j (insert (atRow P h i) A)) :
      Route P S tag j (insert (atRow P h i) A)
variable {P S : Fam} {tag : I → I} {r : Picks} {j : H} {A : Block}
theorem Cover.guard (a : Cover P S tag r) (sub : A ⊆ chosen P r j) :
    Guard P S tag j A := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨i,hi⟩
    exact (a.hit j j).mp ⟨i,sub hi⟩ rfl
  · exact fun _ hx _ hy => a.row j (sub hx) (sub hy)
  · exact fun _ hx _ hy => a.col j (sub hx) (sub hy)
  · exact fun h k i l hi hl => a.sym j h k i l (sub hi) (sub hl)
  rintro h k ⟨i,l,il,hi,hl⟩ ⟨b,c,bc,hb,hc⟩
  exact a.single j h k ⟨i,l,il,sub hi,sub hl⟩ ⟨b,c,bc,sub hb,sub hc⟩
theorem Cover.route (a : Cover P S tag r) (j : H) :
    ∃ A, A ⊆ chosen P r j ∧ Route P S tag j A ∧ ∀ h, touches P A h ↔ j ≠ h := by
  let s := (chosen P r j).powerset.filter (Route P S tag j)
  have non : s.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),.start⟩⟩
  obtain ⟨A,ha,maximal⟩ := exists_max_image s Finset.card non
  obtain ⟨sub,walk⟩ := mem_filter.mp ha
  have small := mem_powerset.mp sub
  refine ⟨A,small,walk,?_⟩
  have hit (h) : touches P A h → j ≠ h := by
    rintro ⟨i,hi⟩
    exact (a.hit h j).mp ⟨i,small hi⟩
  intro h
  refine ⟨hit h,?_⟩
  intro ne
  by_contra missing
  let rest := univ.filter fun k => k ≠ j ∧ ¬touches P A k
  have hr : rest.Nonempty := ⟨h,mem_filter.mpr ⟨mem_univ _,Ne.symm ne,missing⟩⟩
  let k := rest.min' hr
  obtain ⟨kj,new⟩ := (mem_filter.mp (min'_mem rest hr)).2
  have least : firstMissing P j A k := by
    refine ⟨kj,new,?_⟩
    intro l lt lj
    by_contra no
    exact lt.not_ge (min'_le rest l (mem_filter.mpr ⟨mem_univ _,lj,no⟩))
  obtain ⟨i,hi⟩ := (a.hit k j).mpr (Ne.symm kj)
  have incl : insert (atRow P k i) A ⊆ chosen P r j := insert_subset hi small
  have step := Route.step k i walk least (a.guard incl)
  have inc := maximal _ (mem_filter.mpr ⟨mem_powerset.mpr incl,step⟩)
  have fresh : atRow P k i ∉ A := fun e => new ⟨i,e⟩
  rw [card_insert_of_notMem fresh] at inc
  omega
theorem Cover.retain (a : Cover P S tag r) (sub : A ⊆ chosen P r j)
    (full : ∀ h, touches P A h ↔ j ≠ h) {h k : H} {i : I}
    (ne : h ≠ k) (e : P h i = P k i) (hi : atRow P h i ∈ chosen P r j) :
    atRow P h i ∈ A := by
  by_contra no
  have same : atRow P h i = atRow P k i := by simp [atRow,e]
  have dup (g) (eq : atRow P h i = atRow P g i) : many P r j g := by
    have hg : atRow P g i ∈ chosen P r j := eq ▸ hi
    obtain ⟨l,hl⟩ := (full g).mpr ((a.hit g j).mp ⟨i,hg⟩)
    refine ⟨i,l,?_,hg,sub hl⟩
    intro il
    apply no
    rwa [eq,il]
  exact ne (a.single j h k (dup h rfl) (dup k same))
structure Selection (P S : Fam) (tag : I → I) (F : H → Block) : Prop where
  route : ∀ j, Route P S tag j (F j)
  guarded : ∀ j, Guard P S tag j (F j)
  full : ∀ j h, touches P (F j) h ↔ j ≠ h
  separate : ∀ i j, i ≠ j → Disjoint (F i) (F j)
  required : ∀ h k i, h ≠ k → P h i = P k i → ∃ j, atRow P h i ∈ F j
theorem Cover.select (a : Cover P S tag r) :
    ∃ F : H → Block, Selection P S tag F ∧ ∀ j, F j ⊆ chosen P r j := by
  choose F sub paths full using a.route
  refine ⟨F,⟨paths,fun j => a.guard (sub j),full,?_,?_⟩,sub⟩
  · intro i j ne
    exact disjoint_left.mpr fun _ x y =>
      disjoint_left.mp (a.different _ _ ne) (sub i x) (sub j y)
  intro h k i ne eq
  obtain ⟨j,hj⟩ := a.required h k i ne eq
  exact ⟨j,a.retain (sub j) (full j) ne eq hj⟩
theorem selection {X Y Z W : Seq} {c : H → ℚ}
    (m : Match P S X Y Z W c) (t : tags tag X Y) :
    ∃ F, Selection P S tag F ∧ ∀ j, ∀ p ∈ F j, Z p.1 + Y p.2 = c j := by
  obtain ⟨_,a,val⟩ := produces m t
  obtain ⟨F,ok,sub⟩ := a.select
  exact ⟨F,ok,fun j p hp => val j p (sub _ hp)⟩
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical
def slots (S : Fam) (tag : I → I) (t : I) :=
  (univ.filter fun p : H × I => tag (S p.1 p.2) = t).card
def fibre (tag : I → I) (t : I) := univ.filter fun i => tag i = t
theorem slots_eq (S : Fam) (tag : I → I) (t : I) :
    slots S tag t = 6 * (fibre tag t).card := by
  have eq : slots S tag t = ((univ : Finset H) ×ˢ fibre tag t).card := by
    unfold slots
    refine card_bij (fun p _ => (p.1,S p.1 p.2)) ?_ ?_ ?_
    · intro p hp
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩⟩
    · rintro ⟨h,i⟩ _ ⟨k,j⟩ _ e
      change (h,S h i) = (k,S k j) at e
      obtain ⟨rfl,r⟩ := Prod.mk.inj e
      exact Prod.ext rfl ((S h).injective r)
    rintro ⟨h,i⟩ hi
    obtain ⟨j,rfl⟩ := (S h).surjective i
    exact ⟨(h,j),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_product.mp hi).2).2⟩,rfl⟩
  rw [eq,card_product,card_univ,Fintype.card_fin]
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
theorem secondary (m : Match P S X Y Z W c) (h k : H) (i j : I)
    (e : tag (S h i) = tag (S k j)) (six : slots S tag (tag (S h i)) = 6) :
    Z i + W (P h i) = Z j + W (P k j) := by
  rw [slots_eq] at six
  have one : (fibre tag (tag (S h i))).card ≤ 1 := by omega
  have same : S h i = S k j := card_le_one.mp one _
    (mem_filter.mpr ⟨mem_univ _,rfl⟩) _ (mem_filter.mpr ⟨mem_univ _,e.symm⟩)
  rw [m.dual h i,m.dual k j,same]
theorem idempotent (a b i : I) :
    merge a b (merge a b i) = merge a b i := by
  unfold merge
  split_ifs <;> simp_all
theorem first_chart (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i) (h : H) (i : I) :
    X i + Y (P h i) = X (tag (S h i)) + Y (tag (S h i)) :=
  (m.add h i).trans ((t _ _).mp (fix _).symm)
theorem marked_chart (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i) (h : H) (i : I) (j : H)
    (mark : Z i + Y (P h i) = c j) :
    c j + (X i - Z i) = X (tag (S h i)) + Y (tag (S h i)) := by
  linarith only [mark,first_chart m t fix h i]
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
abbrev Value := ℚ × ℚ
def arithmetic : DiffWalk.Arithmetic Value where
  sum := (· + ·)
  sub := (· - ·)
  reverse a b c d e := by
    change a - b = c - d at e
    simpa only [neg_sub] using congrArg Neg.neg e
  swap a b c d e := by
    change a - b = c - d at e
    calc
      a - c = (a - b) + (b - c) := by abel
      _ = b - d := by rw [e]; abel
  cancel a b c e := by
    change a - b = a - c at e
    exact sub_right_inj.mp e
  sameL a b c := by abel
  sameR a b c := by abel
  cross a b c d e := by
    change a + b = c + d at e
    calc
      a - c = (a + b) - (c + b) := by abel
      _ = d - b := by rw [e]; abel
def plain (x : Seq) : I → Value := fun i => (x i,0)
def symbolAxis (tag : I → I) (X Y : Seq) (i : I) : Value :=
  (X i + Y i, ((if tag i = i then 0 else i.val + 1 : ℕ) : ℚ))
def levelAxis (c : H → ℚ) (i : I) : Value :=
  if u : i.val < 6 then (c ⟨i.val,u⟩,0) else (0,1)
structure Relabel where
  row : Equiv.Perm I
  col : Equiv.Perm I
  sym : Equiv.Perm I
  lab : Equiv.Perm H
def axis (r : Relabel) (tag : I → I) (X Y Z W : Seq) (c : H → ℚ) (a : ℕ) : I → Value :=
  if a = 1 then plain Y ∘ r.col.symm else if a = 2 then plain Z ∘ r.row.symm else
  if a = 3 then plain (fun i => X i - Z i) ∘ r.row.symm else
  if a = 4 then symbolAxis tag X Y ∘ r.sym.symm else if a = 5 then levelAxis (c ∘ r.lab.symm) else
  if a = 6 then plain W ∘ r.col.symm else plain X ∘ r.row.symm
def readAxis (f : I → Value) (n : ℕ) : Value :=
  if u : n < 7 then f ⟨n,u⟩ else 0
theorem read_fin (f : I → Value) (i : I) : readAxis f i.val = f i := by
  exact dif_pos i.isLt
theorem plain_inj {x : Seq} (h : Injective x) : Injective (plain x) :=
  fun _ _ eq => h (congrArg Prod.fst eq)
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
theorem sym_inj (t : tags tag X Y) : Injective (symbolAxis tag X Y) := by
  intro i j e
  unfold symbolAxis at e
  obtain ⟨x,y⟩ := Prod.mk.inj e
  have same := (t _ _).mpr x
  have p := Nat.cast_inj.mp y
  split_ifs at p with hi hj
  · exact hi.symm.trans (same.trans hj)
  exact Fin.ext (Nat.succ.inj p)
theorem level_inj (ci : Injective c) : Injective (levelAxis c) := by
  intro i j e
  unfold levelAxis at e
  split_ifs at e with hi hj hj
  · exact Fin.ext (congrArg (fun a : H => a.val) (ci (congrArg Prod.fst e)))
  · exact (zero_ne_one (congrArg Prod.snd e : (0:ℚ) = 1)).elim
  · exact (one_ne_zero (congrArg Prod.snd e : (1:ℚ) = 0)).elim
  · exact (show ∀ i j : I, ¬i.val < 6 → ¬j.val < 6 → i = j by decide) i j hi hj
theorem injective (r : Relabel) (m : Match P S X Y Z W c) (t : tags tag X Y) (a : ℕ) :
    Injective (axis r tag X Y Z W c a) := by
  unfold axis
  split_ifs
  · exact (plain_inj m.yi).comp r.col.symm.injective
  · exact (plain_inj m.zi).comp r.row.symm.injective
  · exact (plain_inj m.diff).comp r.row.symm.injective
  · exact (sym_inj t).comp r.sym.symm.injective
  · exact level_inj (m.ci.comp r.lab.symm.injective)
  · exact (plain_inj m.wi).comp r.col.symm.injective
  · exact (plain_inj m.xi).comp r.row.symm.injective
def Encodes (n : ℕ) (r : Relabel) (P S : Fam) (tag : I → I) (F : H → Block) : Prop :=
  ∀ e, e < 49 → DiffWalk.tag n e < 7 → ∃ (h : H) (i : I),
    e/7 = (r.row i).val ∧ e%7 = (r.col (P h i)).val ∧ DiffWalk.tag n e = (r.sym (tag (S h i))).val ∧
    (DiffWalk.target n e < 6 → ∃ j : H, DiffWalk.target n e = (r.lab j).val ∧ atRow P h i ∈ F j) ∧
    (DiffWalk.unique n e = 1 → slots S tag (tag (S h i)) = 6)
variable {r : Relabel} {F : H → Block} {n : ℕ}
set_option maxHeartbeats 1500000 in
theorem labelling (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i)
    (fit : ∀ j, ∀ p ∈ F j, Z p.1 + Y p.2 = c j) (tab : Encodes n r P S tag F) :
    Nonempty (DiffWalk.Labelling n arithmetic) := by
  let f := fun a => readAxis (axis r tag X Y Z W c a)
  have r0 (i : I) : f 0 (r.row i).val = (X i,0) := by
    change readAxis (plain X ∘ r.row.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  have r1 (i : I) : f 1 (r.col i).val = (Y i,0) := by
    change readAxis (plain Y ∘ r.col.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  have r2 (i : I) : f 2 (r.row i).val = (Z i,0) := by
    change readAxis (plain Z ∘ r.row.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  have r3 (i : I) : f 3 (r.row i).val = (X i - Z i,0) := by
    change readAxis (plain (fun i => X i - Z i) ∘ r.row.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  have r4 (i : I) : f 4 (r.sym (tag i)).val = (X (tag i) + Y (tag i),0) := by
    change readAxis (symbolAxis tag X Y ∘ r.sym.symm) _ = _
    rw [read_fin,comp_apply,Equiv.symm_apply_apply,symbolAxis,if_pos (fix i),Nat.cast_zero]
  have r5 (j : H) : f 5 (r.lab j).val = (c j,0) := by
    change readAxis (levelAxis (c ∘ r.lab.symm)) (r.lab j).castSucc.val = _
    rw [read_fin,levelAxis,dif_pos (show (r.lab j).castSucc.val < 6 from (r.lab j).isLt)]
    change (c (r.lab.symm (r.lab j)),(0:ℚ)) = _
    rw [Equiv.symm_apply_apply]
  have r6 (i : I) : f 6 (r.col i).val = (W i,0) := by
    change readAxis (plain W ∘ r.col.symm) _ = _
    simp only [read_fin,comp_apply,Equiv.symm_apply_apply,plain]
  refine ⟨⟨f,?_,?_,?_,?_,?_⟩⟩
  · intro a i j hi hj e
    simp only [f,readAxis,dif_pos hi,dif_pos hj] at e
    exact congrArg Fin.val (injective r m t a e)
  · intro e he ht
    obtain ⟨h,i,ri,ci,ti,_,_⟩ := tab e he ht
    rw [ri,ci,ti,r0,r1,r4]
    exact Prod.ext (first_chart m t fix h i) (zero_add (0:ℚ))
  · intro e he ht hu
    obtain ⟨h,i,ri,ci,_,label,_⟩ := tab e he ht
    obtain ⟨j,jj,p⟩ := label hu
    rw [ri,ci,jj,r2,r1,r5]
    exact Prod.ext (fit j _ p) (zero_add (0:ℚ))
  · intro e he ht hu
    obtain ⟨h,i,ri,_,ti,label,_⟩ := tab e he ht
    obtain ⟨j,jj,p⟩ := label hu
    rw [ri,ti,jj,r5,r3,r4]
    exact Prod.ext (marked_chart m t fix h i j (fit j _ p)) (zero_add (0:ℚ))
  · intro e g he hg ht eq u _
    obtain ⟨h,i,ri,ci,ti,_,single⟩ := tab e he ht
    obtain ⟨k,j,rj,cj,tj,_,_⟩ := tab g hg (eq ▸ ht)
    have same : tag (S h i) = tag (S k j) := r.sym.injective (Fin.ext (ti.symm.trans (eq.trans tj)))
    rw [ri,ci,rj,cj,r2,r2,r6,r6]
    exact Prod.ext (secondary m h k i j same (single u)) rfl
theorem excludes (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i)
    (fit : ∀ j, ∀ p ∈ F j, Z p.1 + Y p.2 = c j) (tab : Encodes n r P S tag F)
    (proof : ℕ) (ok : DiffWalk.test n proof = true) : False := by
  obtain ⟨L⟩ := labelling m t fix fit tab
  exact L.exclude proof ok
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical
theorem initial (a : Equiv.Perm I) (T : Finset I)
    (down : ∀ {i j}, i ≤ j → a j ∈ T → a i ∈ T) (i : I) :
    a i ∈ T ↔ i.val < T.card := by
    constructor
    · intro yes
      have sub : (Iic i).image a ⊆ T := by
        intro u hu
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
        exact down (mem_Iic.mp hj) yes
      have le := card_le_card sub
      rw [card_image_of_injective _ a.injective,Fin.card_Iic] at le
      exact le
    intro lt
    by_contra no
    have sub : T.image a.symm ⊆ Iio i := by
      intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      apply mem_Iio.mpr
      by_contra! ge
      exact no (down ge (by rwa [a.apply_symm_apply]))
    have le := card_le_card sub
    rw [card_image_of_injective _ a.symm.injective,Fin.card_Iio] at le
    exact lt.not_ge le
structure Sorted (T : Finset I) (x : Seq) (r : Equiv.Perm I) : Prop where
  first : ∀ i, (r i).val < T.card ↔ i ∈ T
  less : ∀ i j, (i ∈ T ↔ j ∈ T) → (r i < r j ↔ x i < x j)
theorem sort (T : Finset I) (x : Seq)
    (xi : ∀ i j, (i ∈ T ↔ j ∈ T) → x i = x j → i = j) :
    ∃ r, Sorted T x r := by
  let part := fun i : I => if i ∈ T then (0:ℕ) else 1
  let key := fun i => toLex (part i,x i)
  let a := Tuple.sort key
  have mono {i j : I} (le : i ≤ j) :
      part (a i) ≤ part (a j) ∧ (part (a i) = part (a j) → x (a i) ≤ x (a j)) :=
    Prod.Lex.toLex_le_toLex'.mp (Tuple.monotone_sort key le)
  have ord (i) : a i ∈ T ↔ i.val < T.card := by
    apply initial
    intro j k le hk
    by_contra no
    have v := (mono le).1
    simp [part,no,hk] at v
  have same (i j) (mem : i ∈ T ↔ j ∈ T) (le : a.symm i ≤ a.symm j) : x i ≤ x j := by
    have u := (mono le).2
    rw [a.apply_symm_apply,a.apply_symm_apply] at u
    exact u (by simp only [part,mem])
  refine ⟨a.symm,⟨?_,?_⟩⟩
  · intro i
    rw [← ord,a.apply_symm_apply]
  intro i j mem
  constructor
  · intro lt
    exact lt_of_le_of_ne (same _ _ mem lt.le) (fun e => lt.ne (congrArg a.symm (xi _ _ mem e)))
  exact fun lt => lt_of_not_ge (fun ge => lt.not_ge (same _ _ mem.symm ge))
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
structure Ordered (T : Finset I) (r : Relabel) (tag : I → I) (X Y : Seq) : Prop where
  rows : Sorted T X r.row
  cols : Sorted T Y r.col
  tags_lt : ∀ i j, r.sym (tag i) < r.sym (tag j) ↔ X i + Y i < X j + Y j
  compressed : univ.image (fun i => r.sym (tag i)) =
    univ.filter fun i : I => i.val < (univ.image tag).card
theorem ranked (m : Match P S X Y Z W c) (t : tags tag X Y)
    (fix : ∀ i, tag (tag i) = tag i) (T : Finset I) (g : Equiv.Perm H) :
    ∃ r, Ordered T r tag X Y ∧ r.lab = g := by
  obtain ⟨x,hx⟩ := sort T X (fun _ _ _ e => m.xi e)
  obtain ⟨y,hy⟩ := sort T Y (fun _ _ _ e => m.yi e)
  let u := fun i => X i + Y i
  let kept := univ.image tag
  have inK (i) : tag i ∈ kept := mem_image_of_mem _ (mem_univ i)
  have eq (i) : u (tag i) = u i := (t _ _).mp (fix i)
  have bound : 6 ≤ kept.card := by
    have sub : univ.image u ⊆ kept.image u := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨tag i,inK i,eq i⟩
    exact m.sz.trans ((card_le_card sub).trans card_image_le)
  have uniq (i j) (mem : i ∈ kept ↔ j ∈ kept) (e : u i = u j) : i = j := by
    by_cases hi : i ∈ kept
    · have hi' (k) (hk : k ∈ kept) : tag k = k := by
        obtain ⟨l,_,rfl⟩ := mem_image.mp hk
        exact fix l
      exact (hi' i hi).symm.trans (((t i j).mpr e).trans (hi' j (mem.mp hi)))
    have small : (univ \ kept).card ≤ 1 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    exact card_le_one.mp small _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
      _ (mem_sdiff.mpr ⟨mem_univ _,mt mem.mpr hi⟩)
  obtain ⟨z,hz⟩ := sort kept u uniq
  refine ⟨⟨x,y,z,g⟩,⟨hx,hy,?_,?_⟩,rfl⟩
  · intro i j
    have le := hz.less (tag i) (tag j) (iff_of_true (inK i) (inK j))
    rw [eq,eq] at le
    exact le
  change univ.image (z ∘ tag) = univ.filter fun i : I => i.val < kept.card
  rw [← image_image]
  ext i
  obtain ⟨k,rfl⟩ := z.surjective i
  simp only [mem_filter,mem_univ,true_and,hz.first]
  constructor
  · rintro h
    obtain ⟨l,hl,e⟩ := mem_image.mp h
    exact z.injective e ▸ hl
  exact mem_image_of_mem _
theorem increasing {T : Finset I} {r : Relabel} (m : Match P S X Y Z W c)
    (o : Ordered T r tag X Y) (st : stable P T)
    (h k : H) (i j : I) (same : i ∈ T ↔ j ∈ T)
    (ri : r.row i ≤ r.row j) (ci : r.col (P h i) ≤ r.col (P k j))
    (ne : i ≠ j ∨ P h i ≠ P k j) :
    r.sym (tag (S h i)) < r.sym (tag (S k j)) := by
  have cols := (st h i).trans (same.trans (st k j).symm)
  have x := (o.rows.less i j same).mp
  have y := (o.cols.less (P h i) (P k j) cols).mp
  have xi := le_of_not_gt (mt (o.rows.less j i same.symm).mpr ri.not_gt)
  have yi := le_of_not_gt (mt (o.cols.less _ _ cols.symm).mpr ci.not_gt)
  rw [o.tags_lt,← m.add h i,← m.add k j]
  rcases ne with a|a
  · exact add_lt_add_of_lt_of_le (x (lt_of_le_of_ne ri (r.row.injective.ne a))) yi
  exact add_lt_add_of_le_of_lt xi (y (lt_of_le_of_ne ci (r.col.injective.ne a)))
end J.Cut.Projected

namespace J.Cut.Projected
def point (r : Relabel) (e : ℕ) : Point :=
  (r.row.symm ⟨e/7%7,Nat.mod_lt _ (by decide)⟩,r.col.symm ⟨e%7,Nat.mod_lt _ (by decide)⟩)
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
def simple (tag : I → I) := tag = id ∨ ∃ i j, i < j ∧ tag = merge i j
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
def rankedP (r : Relabel) (P : Fam) : Fam :=
  fun h => (r.row.symm.trans (P (r.lab.symm h))).trans r.col
def rankedS (r : Relabel) (S : Fam) (tag : I → I) : H → I → I :=
  fun h i => r.sym (tag (S (r.lab.symm h) (r.row.symm i)))
def symbolPerm (r : Relabel) (S : Fam) : Fam :=
  fun h => (r.row.symm.trans (S (r.lab.symm h))).trans r.sym
def symbolTag (r : Relabel) (tag : I → I) : I → I :=
  fun i => r.sym (tag (r.sym.symm i))
def level (d i : I) : I :=
  ⟨i.val - (if d < i then 1 else 0),by omega⟩
structure Profile (n : ℕ) (p : Fam) (s : H → I → I) : Prop where
  cut : ∀ h i, (p h i).val < n ↔ i.val < n
  same : ∀ h k i, p h i = p k i → s h i = s k i
  increasing : ∀ (h k : H) (i j : I), (i.val < n ↔ j.val < n) → i ≤ j →
    p h i ≤ p k j → i ≠ j ∨ p h i ≠ p k j → s h i < s k j
  levels : ∃ d : I, ∀ h, ∃ q : Equiv.Perm I, ∀ i, s h i = level d (q i)
def liftRank (d i : I) : I := if i = 6 then d else if i < d then i else i+1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem level_perm (d : I) :
    ∃ q : Equiv.Perm I, ∀ i, level d (q i) = if i = 6 then d else i := by
  have distinct : ∀ a i j : I, liftRank a i = liftRank a j → i = j := by decide
  have order : ∀ a i : I, level a (liftRank a i) = if i = 6 then a else i := by decide
  have inj : Injective (liftRank d) := fun i j => distinct d i j
  exact ⟨Equiv.ofBijective _ ⟨inj,Finite.injective_iff_surjective.mp inj⟩,order d⟩
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
  {r : Relabel} {T : Finset I}
theorem duplicate (a : simple tag) (o : Ordered T r tag X Y) :
    ∃ d : I, ∀ i, r.sym (tag i) = if r.sym i = 6 then d else r.sym i := by
  rcases a with rfl|⟨x,y,xy,rfl⟩
  · refine ⟨6,fun i => ?_⟩
    dsimp only [id_eq]
    split <;> first | assumption | rfl
  have low : 6 ≤ (univ.image (merge x y)).card := by
    have sz : (univ.erase y).card = 6 := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    rw [← sz]
    apply card_le_card
    intro i hi
    exact mem_image.mpr ⟨i,mem_univ _,by rw [merge,if_neg (mem_erase.mp hi).1]⟩
  have endY : r.sym y = 6 := by
    have no : ¬(r.sym y).val < (univ.image (merge x y)).card := by
      intro small
      have mem : r.sym y ∈ univ.filter (fun i : I => i.val < (univ.image (merge x y)).card) :=
        mem_filter.mpr ⟨mem_univ _,small⟩
      rw [← o.compressed] at mem
      obtain ⟨i,_,e⟩ := mem_image.mp mem
      have v := r.sym.injective e
      unfold merge at v
      split at v <;> grind only
    exact (show ∀ i : I, ¬i.val < 6 → i = 6 by decide) _ (fun e => no (e.trans_le low))
  refine ⟨r.sym x,fun i => ?_⟩
  by_cases yi : i = y
  · simp [yi,endY,merge]
  have ne : r.sym i ≠ 6 := endY ▸ r.sym.injective.ne yi
  simp [merge,yi,ne]
theorem histogram (S : Fam) (a : simple tag) (o : Ordered T r tag X Y) :
    ∃ d : I, ∀ h, ∃ q : Equiv.Perm I, ∀ i, rankedS r S tag h i = level d (q i) := by
  obtain ⟨d,du⟩ := duplicate a o
  obtain ⟨q,eq⟩ := level_perm d
  refine ⟨d,fun h => ⟨(symbolPerm r S h).trans q,fun i => ?_⟩⟩
  rw [Equiv.trans_apply,eq]
  exact du _
theorem profile (m : Match P S X Y Z W c) (t : tags tag X Y)
    (a : simple tag) (o : Ordered T r tag X Y) (st : stable P T) :
    Profile T.card (rankedP r P) (rankedS r S tag) := by
  have raw (h i) : rankedP r P h i = r.col (P (r.lab.symm h) (r.row.symm i)) := rfl
  have start (i : I) : i.val < T.card ↔ r.row.symm i ∈ T := by
    rw [← o.rows.first,r.row.apply_symm_apply]
  refine ⟨?_,?_,?_,histogram S a o⟩
  · intro h i
    rw [raw,o.cols.first,st (r.lab.symm h) (r.row.symm i),start i]
  · intro h k i e
    simp only [raw,r.col.injective.eq_iff] at e
    unfold rankedS
    apply congrArg r.sym
    rw [t _ _,← m.add,← m.add,e]
  intro h k i j same ri ci ne
  have block := (start i).symm.trans (same.trans (start j))
  have row : r.row (r.row.symm i) ≤ r.row (r.row.symm j) := by simpa using ri
  have diff : r.row.symm i ≠ r.row.symm j ∨
      P (r.lab.symm h) (r.row.symm i) ≠ P (r.lab.symm k) (r.row.symm j) := by
    rcases ne with e|e
    · exact .inl (r.row.symm.injective.ne e)
    exact .inr fun eq => e (congrArg r.col eq)
  exact increasing m o st _ _ _ _ block row ci diff
theorem changeLab (o : Ordered T r tag X Y) (g : Equiv.Perm H) :
    Ordered T {r with lab := g} tag X Y :=
  ⟨o.rows,o.cols,o.tags_lt,o.compressed⟩
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
  {r : Relabel} {F : H → Block} {n : ℕ} {T : Finset I}
theorem rename_matchings (m : Match P S X Y Z W c) (f : Equiv.Perm H) :
    Match (P ∘ f) (S ∘ f) X Y Z W (c ∘ f) := by
  refine ⟨fun h => m.add (f h),fun h => m.dual (f h),m.xi,m.yi,m.zi,m.wi,
    m.diff,m.sz,m.ci.comp f.injective,?_,?_⟩
  · intro h j
    exact (m.cover (f h) (f j)).trans (not_congr f.injective.eq_iff)
  have omitted (x : ℚ) (no : ∀ j, (c ∘ f) j ≠ x) : ∀ j, c j ≠ x := by
    intro j
    obtain ⟨k,rfl⟩ := f.surjective j
    exact no k
  intro u h k ne i lh common rh
  exact m.apart (f h) (f k) (f.injective.ne ne) i
    (lh.imp_left (omitted _)) common (rh.imp_left (omitted _))
theorem sorted_missing (m : Match P S X Y Z W c) (st : stable P T) :
    ∃ tag r, simple tag ∧ tags tag X Y ∧ Ordered T r tag X Y ∧
      ∀ g : Equiv.Perm H,
        let u := {r with lab := g}
        Profile T.card (rankedP u P) (rankedS u S tag) := by
  have names : ∃ tag, simple tag ∧ tags tag X Y := by
    rcases labels m with yes|⟨i,j,ij,yes⟩
    · exact ⟨id,.inl rfl,yes⟩
    exact ⟨_,.inr ⟨i,j,ij,rfl⟩,yes⟩
  obtain ⟨tag,sh,t⟩ := names
  have idem : ∀ i, tag (tag i) = tag i := by
    rcases sh with rfl|⟨i,j,_,rfl⟩
    · exact fun _ => rfl
    exact idempotent i j
  obtain ⟨r,ord,_⟩ := ranked m t idem T (Equiv.refl _)
  refine ⟨tag,r,sh,t,ord,?_⟩
  intro g u
  exact profile m t sh (changeLab ord g) st
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical
structure Regular (p : Fam) : Prop where
  distinct : Injective p
  rectangle : ∀ a b c d, a ≠ b →
    (∀ i, (p a i = p b i ∧ p c i = p d i) ∨
      (p a i = p c i ∧ p b i = p d i)) → a = c
variable {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {tag : I → I}
  {r : Relabel} {F : H → Block} {T : Finset I}
theorem regular (m : Match P S X Y Z W c) (r : Relabel) : Regular (rankedP r P) := by
  let p := rankedP r P
  let q := P ∘ r.lab.symm
  have v := rename_matchings m r.lab.symm
  have eq (h k i) : p h (r.row i) = p k (r.row i) ↔ q h i = q k i := by
    simp [p,q,rankedP]
  have indep := (three_trades X Y Z W _ _ v.add v.dual
    (no_trade _ _ v.ci v.cover v.apart)).1
  refine ⟨?_,?_⟩
  · intro h k same
    by_contra ne
    obtain ⟨i,hi⟩ := (v.cover h k).mpr (Ne.symm ne)
    have z := (eq h k i).mp (Equiv.congr_fun same _)
    have g : Z i + Y (q k i) = (c ∘ r.lab.symm) k := by rw [← z]; exact hi
    exact (v.cover k k).mp ⟨i,g⟩ rfl
  intro a b d e ne switches
  apply no_rectangle q indep a b d e ne
  intro i
  have g := switches (r.row i)
  exact (g.imp (And.imp (eq _ _ _).mp (eq _ _ _).mp)
    (And.imp (eq _ _ _).mp (eq _ _ _).mp))
theorem two_counts (m : Match P S X Y Z W c) (r : Relabel)
    (cut : ∀ h i, (rankedP r P h i).val < 5 ↔ i.val < 5) :
    let T := univ.filter fun h => rankedP r P h 5 = 5
    2 ≤ T.card ∧ T.card ≤ 4 := by
  have mem : ∀ i : I, i ∈ ({5,6} : Finset I) ↔ ¬i.val < 5 := by decide
  have closed (h) : rankedP r P h 5 ∈ ({5,6} : Finset I) ∧
      rankedP r P h 6 ∈ ({5,6} : Finset I) :=
    ⟨(mem _).mpr (mt (cut h 5).mp (by decide)),(mem _).mpr (mt (cut h 6).mp (by decide))⟩
  have v := rename_matchings m r.lab.symm
  have count := two_cut _ _ v.cover v.apart (rankedP r P) (fun _ => r.row.symm)
    (Z ∘ r.row.symm) (Y ∘ r.col.symm) (by intro h i; simp [rankedP]) 5 6 (by decide) closed
  exact ⟨count.1,count.2.1⟩
end J.Cut.Projected

namespace J.Cut.Projected
open Finset Function Projection
open scoped Classical
def Classes (p : Fam) :=
  let T := univ.filter fun h => p h 5 = 5
  2 ≤ T.card ∧ T.card ≤ 4
def PairShape (p : Fam) (s : H → I → I) :=
  ∃ a b x d : I, a < b ∧ a < x ∧ b < d ∧ x < d ∧
    ∀ h, (p h 5 = 5 ∧ p h 6 = 6 ∧ s h 5 = a ∧ s h 6 = d) ∨
      (p h 5 = 6 ∧ p h 6 = 5 ∧ s h 5 = b ∧ s h 6 = x)
theorem Profile.small_pair {p : Fam} {s : H → I → I}
    (f : Profile 5 p s) (count : Classes p) : PairShape p s := by
  have small : ∀ i : I, ¬i.val < 5 ↔ i = 5 ∨ i = 6 := by decide
  have cases' (h) : (p h 5 = 5 ∧ p h 6 = 6) ∨ (p h 5 = 6 ∧ p h 6 = 5) := by
    have x := (small _).mp (mt (f.cut h 5).mp (by decide))
    have y := (small _).mp (mt (f.cut h 6).mp (by decide))
    have ne := (p h).injective.ne (show (5:I) ≠ 6 by decide)
    grind only
  let T := univ.filter fun h => p h 5 = 5
  have c : 2 ≤ T.card ∧ T.card ≤ 4 := count
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < T.card by omega)
  have gap : 0 < (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨k,hk⟩ := card_pos.mp gap
  have h5 := (mem_filter.mp hh).2
  have k5 : p k 5 ≠ 5 := fun e => (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have h6 := ((cases' h).resolve_right (by
    rintro ⟨a,_⟩
    exact (show (5:I) ≠ 6 by decide) (h5.symm.trans a))).2
  obtain ⟨k5',k6⟩ := (cases' k).resolve_left (fun a => k5 a.1)
  have ne : (5:I) ≠ 6 := by decide
  refine ⟨s h 5,s k 5,s k 6,s h 6,?_,?_,?_,?_,?_⟩
  · exact f.increasing h k 5 5 Iff.rfl le_rfl
      (by rw [h5,k5'];decide) (.inr (by rw [h5,k5'];exact ne))
  · exact f.increasing h k 5 6 (by decide) (by decide)
      (by simpa only [h5,k6] using (le_refl (5:I))) (.inl ne)
  · exact f.increasing k h 5 6 (by decide) (by decide)
      (by simpa only [k5',h6] using (le_refl (6:I))) (.inl ne)
  · exact f.increasing k h 6 6 Iff.rfl le_rfl
      (by rw [k6,h6];decide) (.inr (by rw [k6,h6];exact ne))
  intro g
  rcases cases' g with ⟨i,j⟩|⟨i,j⟩
  · exact .inl ⟨i,j,f.same _ _ _ (i.trans h5.symm),f.same _ _ _ (j.trans h6.symm)⟩
  exact .inr ⟨i,j,f.same _ _ _ (i.trans k5'.symm),f.same _ _ _ (j.trans k6.symm)⟩
end J.Cut.Projected

namespace J.Cut.Projected.Cert
open Finset Function Projection
open DiffWalk.Cat
def spot (r : Relabel) (p : Point) : ℕ := 7*(r.row p.1).val + (r.col p.2).val
theorem spot_injective (r : Relabel) : Injective (spot r) := by
  intro x y eq
  unfold spot at eq
  have rx : (r.row x.1).val = (r.row y.1).val := by omega
  have cx : (r.col x.2).val = (r.col y.2).val := by omega
  exact Prod.ext (r.row.injective (Fin.ext rx)) (r.col.injective (Fin.ext cx))
def allowed (r : Relabel) (F : H → Block) (j e : ℕ) : Prop :=
  ∃ (k : H) (p : Point), j = (r.lab k).val ∧ e = spot r p ∧ p ∈ F k
theorem allowed_iff (r : Relabel) (F : H → Block) (j : H) (p : Point) :
    allowed r F (r.lab j).val (spot r p) ↔ p ∈ F j := by
  constructor
  · rintro ⟨k,q,b,c,d⟩
    obtain rfl := r.lab.injective (Fin.ext b)
    obtain rfl := spot_injective r c
    exact d
  exact fun u => ⟨j,p,rfl,rfl,u⟩
def Maps (n : ℕ) (r : Relabel) (P S : Fam) (t : I → I) : Prop :=
  ∀ h i, entry n (r.lab h).val (r.row i).val =
    (r.col (P h i)).val + 8*(r.sym (t (S h i))).val
variable {P S : Fam} {t : I → I} {r : Relabel} {F : H → Block} {n : ℕ}
theorem Maps.c (u : Maps n r P S t) (h i) :
    col n (r.lab h).val (r.row i).val = (r.col (P h i)).val := by
  rw [col,u h i]
  omega
theorem Maps.s (u : Maps n r P S t) (h i) :
    DiffWalk.Cat.rank n (r.lab h).val (r.row i).val = (r.sym (t (S h i))).val := by
  rw [DiffWalk.Cat.rank,u h i]
  omega
theorem Maps.loc (u : Maps n r P S t) (h i) :
    DiffWalk.Cat.loc n (r.lab h).val (r.row i).val = spot r (atRow P h i) := by
  rw [DiffWalk.Cat.loc,u.c]
  rfl
theorem Maps.owner (u : Maps n r P S t) (h : H) (p : Point) :
    (own n (spot r p)).testBit (r.lab h).val = true ↔ atRow P h p.1 = p := by
  have d : spot r p / 7 = (r.row p.1).val := by unfold spot; omega
  have m : spot r p % 7 = (r.col p.2).val := by unfold spot; omega
  rw [bitOwn,d,m,u.c,and_iff_right (r.lab h).isLt]
  constructor
  · intro eq
    exact Prod.ext rfl (r.col.injective (Fin.ext eq))
  intro eq
  have f : P h p.1 = p.2 := congrArg Prod.snd eq
  rw [f]
theorem Maps.twice (u : Maps n r P S t) (j : H) {h : ℕ}
    (d : Duplicates n (allowed r F) (r.lab j).val h) :
    ∃ g : H, h = (r.lab g).val ∧ J.Cut.Projected.twice P (F j) g := by
  obtain ⟨e,f,ne,⟨j₁,p,e₁,rfl,hp⟩,⟨j₂,q,e₂,rfl,hq⟩,a,b⟩ := d
  obtain rfl := r.lab.injective (Fin.ext e₁)
  obtain rfl := r.lab.injective (Fin.ext e₂)
  have hh := ((bitOwn _ _ _).mp a).1
  obtain ⟨g,w⟩ := r.lab.surjective ⟨h,hh⟩
  have eq : (r.lab g).val = h := congrArg Fin.val w
  rw [←eq] at a b
  have i := (u.owner g p).mp a
  have k := (u.owner g q).mp b
  refine ⟨g,eq.symm,p.1,q.1,?_,by rwa [i],by rwa [k]⟩
  intro e
  apply ne
  exact congrArg (spot r) (i.symm.trans (by rw [e,k]))
theorem Maps.separate (u : Maps n r P S t) (s : Selection P S t F)
    (j h k : H) (i l : I)
    (a : atRow P h i ∈ F j) (b : atRow P k l ∈ F j)
    (ne : spot r (atRow P h i) ≠ spot r (atRow P k l)) :
    axes n (r.lab h).val (r.row i).val &&& axes n (r.lab k).val (r.row l).val = 0 := by
  have g := s.guarded j
  have diff : atRow P h i ≠ atRow P k l := fun e => ne (congrArg (spot r) e)
  have row : (r.row i).val ≠ (r.row l).val :=
    fun e => diff (g.rows a b (r.row.injective (Fin.ext e)))
  have c : (r.col (P h i)).val ≠ (r.col (P k l)).val :=
    fun e => diff (g.columns a b (r.col.injective (Fin.ext e)))
  have y : (r.sym (t (S h i))).val ≠ (r.sym (t (S k l))).val := by
    intro eq
    have z := g.primary h k i l a b (r.sym.injective (Fin.ext eq))
    exact row (congrArg (fun v => (r.row v).val) z)
  apply DiffWalk.Cat.disjoint.mpr
  intro m v w
  rw [bitAxes,u.c,u.s] at v w
  omega
theorem num {d : ℕ} (g : Equiv.Perm (Fin d)) (i : ℕ) (hi : i < d) :
    ∃ l, i = (g l).val := by
  obtain ⟨l,e⟩ := g.surjective ⟨i,hi⟩
  exact ⟨l,(congrArg Fin.val e).symm⟩
set_option maxHeartbeats 800000 in
theorem Maps.source (u : Maps n r P S t) (s : Selection P S t F) :
    Source n (allowed r F) := by
  constructor
  · intro h hh i hi
    obtain ⟨g,rfl⟩ := num r.lab h hh
    obtain ⟨v,rfl⟩ := num r.row i hi
    rw [u.c]
    exact Fin.isLt _
  · intro h hh i hi
    obtain ⟨g,rfl⟩ := num r.lab h hh
    obtain ⟨v,rfl⟩ := num r.row i hi
    rw [u.s]
    exact Fin.isLt _
  · intro j hj h hh ne
    obtain ⟨k,rfl⟩ := num r.lab j hj
    obtain ⟨g,rfl⟩ := num r.lab h hh
    have d : k ≠ g := by rintro rfl; exact ne rfl
    obtain ⟨i,hi⟩ := (s.full k g).mpr d
    exact ⟨_,(r.row i).isLt,k,_,rfl,u.loc g i,hi⟩
  · rintro _ _ _ ⟨j,p,rfl,rfl,hp⟩
    cases a : (own n (spot r p)).testBit (r.lab j).val with
    | false => rfl
    | true =>
      have g := (u.owner _ _).mp a
      exact ((s.full j j).mp ⟨p.1,by rwa [g]⟩ rfl).elim
  · rintro _ _ _ _ _ ⟨j,p,rfl,rfl,hp⟩ ⟨k,q,rfl,e,hq⟩
    obtain rfl := spot_injective _ e
    by_cases d : j = k
    · rw [d]
    exact (disjoint_left.mp (s.separate _ _ d) hp hq).elim
  · intro j hj h i k l hh hi hk hl a b ne
    obtain ⟨v,rfl⟩ := num r.lab j hj
    obtain ⟨g,rfl⟩ := num r.lab h hh
    obtain ⟨w,rfl⟩ := num r.lab k hk
    obtain ⟨x,rfl⟩ := num r.row i hi
    obtain ⟨y,rfl⟩ := num r.row l hl
    rw [u.loc,allowed_iff] at a b
    rw [u.loc,u.loc] at ne
    exact u.separate s v g w x y a b ne
  · intro j hj h k p q
    obtain ⟨v,rfl⟩ := num r.lab j hj
    obtain ⟨g,rfl,m⟩ := u.twice _ p
    obtain ⟨w,rfl,o⟩ := u.twice _ q
    rw [(s.guarded v).single _ _ m o]
  intro e he h k ne a b
  obtain ⟨g,rfl⟩ := num r.lab h ((bitOwn _ _ _).mp a).1
  obtain ⟨w,rfl⟩ := num r.lab k ((bitOwn _ _ _).mp b).1
  let p := point r e
  have eq : e = spot r p := by
    simp only [spot,p,point,Equiv.apply_symm_apply]
    omega
  have og := (u.owner g p).mp (by rwa [←eq])
  have ow := (u.owner w p).mp (by rwa [←eq])
  have neq : g ≠ w := by rintro rfl; exact ne rfl
  have same : P g p.1 = P w p.1 := congrArg Prod.snd (og.trans ow.symm)
  obtain ⟨j,c⟩ := s.required g w p.1 neq same
  exact ⟨_,(r.lab j).isLt,j,p,rfl,eq,by rwa [og] at c⟩
end J.Cut.Projected.Cert
namespace J.Cut.Projected.Cert
open Finset Function Projection
open DiffWalk.Cat DiffWalk.Pruned
variable {P S : Fam} {t : I → I} {r : Relabel} {F : H → Block} {n : ℕ}
    {X Y Z W : Seq} {c : H → ℚ}
theorem Maps.six (u : Maps n r P S t) {z : ℕ} {a : I}
    (za : z = (r.sym (t a)).val)
    (only : ∀ i k, i < 7 → k < 7 → DiffWalk.Cat.rank n 0 i = z →
      DiffWalk.Cat.rank n 0 k = z → i = k) : slots S t (t a) = 6 := by
  obtain ⟨h,b⟩ := num r.lab 0 (by decide)
  rw [slots_eq]
  have eq : fibre t (t a) = {a} := by
    ext x
    simp only [fibre,mem_filter,mem_univ,true_and,mem_singleton]
    refine ⟨?_,fun e => congrArg t e⟩
    intro e
    obtain ⟨i,hi⟩ := (S h).surjective x
    obtain ⟨k,hk⟩ := (S h).surjective a
    have same := only _ _ (r.row i).isLt (r.row k).isLt
      (by rw [b,u.s,hi,e,za]) (by rw [b,u.s,hk,za])
    have ik := r.row.injective (Fin.ext same)
    rw [← hi,← hk,ik]
  rw [eq,card_singleton,Nat.mul_one]
theorem Maps.encodes (u : Maps n r P S t) {m : ℕ} (r0 : Realises n (allowed r F) m) :
    Encodes m r P S t F := by
  intro e he ht
  obtain ⟨⟨h,hh,p,q⟩,one,selected⟩ := r0 e he ht
  obtain ⟨g,eq⟩ := num r.lab h hh
  obtain ⟨i,ei⟩ := num r.row (e/7) (by omega)
  rw [eq,ei,u.c] at p
  rw [eq,ei,u.s] at q
  refine ⟨g,i,ei,p.symm,q.symm,?_,fun b => u.six q.symm (one b)⟩
  intro small
  obtain ⟨j,y,yj,ey,mem⟩ := selected small
  have es : e = spot r (atRow P g i) := by
    change e = 7*(r.row i).val + (r.col (P g i)).val
    omega
  have eq' := spot_injective r (es.symm.trans ey)
  exact ⟨j,yj,by rwa [eq']⟩
theorem Maps.impossible (u : Maps n r P S t)
    (m : Match P S X Y Z W c) (names : tags t X Y) (simpleName : simple t)
    {L : List ℕ} {D : List Batch}
    (checked : Fast.zip L D = true) (closed : Closed D) (mem : n ∈ L) : False := by
  obtain ⟨F,s,fit⟩ := selection m names
  have keep : ∀ i, t (t i) = t i := by
    rcases simpleName with rfl|⟨a,b,_,rfl⟩
    · exact fun _ => rfl
    exact idempotent a b
  exact Fast.contradiction_of_mem (u.source s) (arith:=arithmetic)
    (fun _ r0 => labelling m names keep fit (u.encodes r0)) checked closed mem
def OrderedCode (a : ℕ) (P S : Fam) (t : I → I) (r : Relabel) (g : Equiv.Perm H) :=
  ∀ (h : H) (i : I), DiffWalk.Orbit.atCell a h.val i.val =
    (rankedP r P (g h) i).val + 8 * (rankedS r S t (g h) i).val
theorem sameMaps {a b : ℕ} {g : Equiv.Perm H}
    (code : OrderedCode a P S t r g) (same : DiffWalk.Orbit.Same a b) :
    ∃ v : Relabel, Maps b v P S t := by
  obtain ⟨G,R,C,T,gi,ri,ci,ti,shift⟩ := same
  have perm {d : ℕ} (f : Fin d → Fin d) (inj : ∀ i j, f i = f j → i = j) :
      ∃ e : Equiv.Perm (Fin d), ∀ i, f i = e i := by
    have u : Injective f := fun _ _ => inj _ _
    exact ⟨Equiv.ofBijective f ⟨u,Finite.injective_iff_surjective.mp u⟩,fun _ => rfl⟩
  obtain ⟨G',eg⟩ := perm G gi
  obtain ⟨R',er⟩ := perm R ri
  obtain ⟨C',ec⟩ := perm C ci
  obtain ⟨T',et⟩ := perm T ti
  refine ⟨⟨r.row.trans R',r.col.trans C',r.sym.trans T',(r.lab.trans g.symm).trans G'⟩,?_⟩
  intro h i
  have q := shift _ _ _ _ (code (g.symm (r.lab h)) (r.row i))
  simp only [eg,er,ec,et,Equiv.apply_symm_apply,rankedP,rankedS,Equiv.trans_apply,
    Equiv.symm_apply_apply] at q
  exact q
theorem via_catalogue (m : Match P S X Y Z W c) (names : tags t X Y) (kind : simple t)
    {C L : List ℕ} {D : List Batch}
    (covers : DiffWalk.Orbit.Covers C L)
    (checked : Fast.zip C D = true) (closed : Closed D)
    (r : Relabel) (g : Equiv.Perm H) (a : ℕ) (ha : a ∈ L)
    (code : OrderedCode a P S t r g) : False := by
  obtain ⟨b,hb,e⟩ := covers a ha
  obtain ⟨v,u⟩ := sameMaps code e
  exact u.impossible m names kind checked closed hb
end J.Cut.Projected.Cert


/- For each of the five graphs the first 125 indices are occurrence
   masks. The next 275 give internal compatibility. The last 275 give
   compatibility across the two orientations. A vertex uses 30 bits.
   An initial sweep determines triples. Extending each triple one step
   gives the four-cliques, with no further case distinction. -/
namespace J.Cut.Graph
def bits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, m =>
    if m = 0 then [] else
    let i := m.log2
    i :: bits n (m &&& (2^i-1))
theorem mem_bits {n m i : Nat} (b : m < 2^n) :
    i ∈ bits n m ↔ m.testBit i = true := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by simp at b; exact b
    simp [bits,this]
  | succ n ih =>
    by_cases h : m = 0
    · simp [bits,h]
    have t : m.log2 < n+1 := (Nat.log2_lt h).mpr b
    have p : 2^m.log2 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    have a : m &&& (2^m.log2 - 1) < 2^n := by
      have q : 0 < 2^m.log2 := Nat.pow_pos (by decide)
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    simp only [bits, if_neg h, List.mem_cons, ih a, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨e,_⟩)
      · exact Nat.testBit_log2 h
      · exact e
    intro e
    have l : i ≤ m.log2 := (Nat.le_log2 h).mpr (Nat.le_of_not_gt fun d => by
      rw [Nat.testBit_lt_two_pow d] at e
      contradiction)
    by_cases f : i = m.log2
    · exact Or.inl f
    · exact Or.inr ⟨e,by omega⟩
def walk (n : Nat) (G : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, m => (bits n m).flatMap fun i =>
    (walk n G k (m &&& G i &&& (2^i-1))).map (i :: ·)
theorem mem_walk {n m : Nat} {G : Nat → Nat} (b : m < 2^n) (xs : List Nat)
    (ord : xs.Pairwise (· > ·))
    (v : ∀ i ∈ xs, m.testBit i = true)
    (e : ∀ i ∈ xs, ∀ j ∈ xs, j < i → (G i).testBit j = true) :
    xs ∈ walk n G xs.length m := by
  induction xs generalizing m with
  | nil => simp [walk]
  | cons i xs ih =>
    obtain ⟨l,o⟩ := List.pairwise_cons.mp ord
    rw [List.length_cons, walk]
    refine List.mem_flatMap.mpr ⟨i,(mem_bits b).mpr (v i (by simp)),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    refine ih (Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left Nat.and_le_left) b) o ?_ ?_
    · intro j hj
      have u := List.mem_cons_of_mem i hj
      simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨v j u,e i (by simp) j u (l j hj)⟩,l j hj⟩
    · exact fun a ha c hc => e a (List.mem_cons_of_mem i ha) c (List.mem_cons_of_mem i hc)
end J.Cut.Graph

namespace J.Cut.Graph.Low
def look (table m : Nat) :=
  (table >>> (13*((m ^^^ (m-1))%5309))) &&& 8191
def scan (table n : Nat) : Nat → Nat → List Nat
  | 0, m => bits n m
  | k+1, m =>
    if m = 0 then [] else
    let i := look table m
    let r := m &&& (m-1)
    if (r ||| 2^i) = m then i :: scan table n k r
    else bits n m
theorem mem_scan {table n m j : Nat} (k : Nat) (b : m < 2^n) :
    j ∈ scan table n k m ↔ m.testBit j = true := by
  induction k generalizing m with
  | zero => exact mem_bits b
  | succ k ih =>
    by_cases h : m = 0
    · simp [scan,h]
    let r := m &&& (m-1)
    let i := look table m
    have b' : r < 2^n := Nat.lt_of_le_of_lt Nat.and_le_left b
    simp only [scan, if_neg h]
    by_cases e : r ||| 2^i = m
    · rw [if_pos e, List.mem_cons, ih b']
      have u := congrArg (fun a : Nat => a.testBit j) e
      change (r ||| 2^i).testBit j = m.testBit j at u
      rw [← u,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
      exact or_comm.trans (or_congr Iff.rfl eq_comm)
    · rw [if_neg e]; exact mem_bits b
def visit (table n : Nat) (G : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, m => (scan table n 180 m).flatMap fun i =>
    (visit table n G k (m &&& G i)).map (i :: ·)
theorem mem_visit {table n m : Nat} {G : Nat → Nat} (b : m < 2^n) (xs : List Nat)
    (ord : xs.Pairwise (· > ·)) (v : ∀ i ∈ xs, m.testBit i = true)
    (e : ∀ i ∈ xs, ∀ j ∈ xs, j < i → (G i).testBit j = true) :
    xs ∈ visit table n G xs.length m := by
  induction xs generalizing m with
  | nil => simp [visit]
  | cons i xs ih =>
    obtain ⟨l,o⟩ := List.pairwise_cons.mp ord
    rw [List.length_cons, visit]
    refine List.mem_flatMap.mpr ⟨i,(mem_scan _ b).mpr (v i (by simp)),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    refine ih (Nat.lt_of_le_of_lt Nat.and_le_left b) o ?_ ?_
    · intro j hj
      have u := List.mem_cons_of_mem i hj
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨v j u,e i (by simp) j u (l j hj)⟩
    · exact fun a ha c hc => e a (List.mem_cons_of_mem i ha) c (List.mem_cons_of_mem i hc)
end J.Cut.Graph.Low

namespace J.Cut.Graph.Low
def trim (G : Nat → Nat) : List Nat → Nat → Nat
  | [], m => m
  | i::xs, m => trim G xs (m &&& G i)
def grow (table n : Nat) (G : Nat → Nat) (m : Nat) (xs : List Nat) :=
  (scan table n 180 (trim G xs m)).map (fun i => xs ++ [i])
theorem extend (table n : Nat) (G : Nat → Nat) (k m : Nat) :
    visit table n G (k+1) m = (visit table n G k m).flatMap (grow table n G m) := by
  induction k generalizing m with
  | zero =>
    simp [visit,grow,trim]
    generalize scan table n 180 m = L
    induction L with
    | nil => rfl
    | cons _ _ h => simp [h]
  | succ k ih =>
    rw [visit]
    rw [visit.eq_2 table n G m k]
    simp only [List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,
      Function.comp_def,List.cons_append,grow,trim,ih]
end J.Cut.Graph.Low

namespace J.Cut.Graph.Low
def start (table n : Nat) (G : Nat → Nat) (L : List Nat) (m k : Nat) :=
  L.flatMap fun i => (visit table n G k (m &&& G i)).map (i :: ·)
theorem start_succ (table n : Nat) (G : Nat → Nat) (L : List Nat) (m k : Nat) :
    start table n G L m (k+1) =
      (start table n G L m k).flatMap (grow table n G m) := by
  simp only [start, List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,
    Function.comp_def,List.cons_append,grow,trim,extend]
end J.Cut.Graph.Low

namespace J.Cut.Ordered.Two.Local
open J.Cut.Graph
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def coord (x i : Nat) := (x >>> (3*i)) % 8
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def level (x i : Nat) := (x >>> (4*i)) % 16
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def localMap : Nat := 0x97531
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def vertex (V i : Nat) := (V >>> (30*i)) % 1073741824
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def col (v i : Nat) := coord (v%32768) i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def sym (v i : Nat) := coord (v/32768) i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def compatible (i p s j q t : Nat) : Bool :=
  if i = j ∧ p = q then s == t
  else if i ≤ j ∧ p ≤ q then decide (s < t)
  else if j ≤ i ∧ q ≤ p then decide (t < s)
  else true
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def Related (u v m : Nat) :=
  ∀ i < 5, ∀ j < 5,
    compatible i (level m (col u i)) (sym u i) j (2*col v j+1) (sym v j) = true
structure GraphTable where
  n : Nat
  vertices : Nat
  entries : Nat
  index : Nat
  lookup : Nat
namespace GraphTable
variable (G : GraphTable)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def get (i : Nat) := vertex G.vertices i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def fetch (j : Nat) :=
  let k := (G.index >>> (9*j)) % 512
  (G.entries >>> (G.n*k)) &&& (2^G.n-1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def raw (r c s : Nat) := G.fetch (25*r+5*c+s)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def mask (r c s : Nat) := G.fetch (125+55*r+5*c+s)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def union (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => union f n ||| f n
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem union_mem {i n j : Nat} {f : Nat → Nat} (b : i < n)
    (h : (f i).testBit j = true) : (union f n).testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true]
    by_cases eq : i = n
    · subst i; exact Or.inr h
    exact Or.inl (ih (by omega))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def accept (i p s j : Nat) :=
  union (fun q => union (fun t =>
    if compatible i p s j (2*q+1) t then G.raw j q t else 0) 5) 5
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def expected (i p s : Nat) :=
  G.accept i p s 0 &&& G.accept i p s 1 &&& G.accept i p s 2 &&&
  G.accept i p s 3 &&& G.accept i p s 4
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def checkRows : Bool :=
  (List.range G.n).all fun j => (List.range 5).all fun r =>
    let v := G.get j
    decide (col v r < 5) && decide (sym v r < 5) && (G.raw r (col v r) (sym v r)).testBit j
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def checkMasks : Bool :=
  (List.range 5).all fun i => (List.range 11).all fun p =>
    (List.range 5).all fun s => G.mask i p s == G.expected i p s
structure Sound : Prop where
  rows : G.checkRows = true
  masks : G.checkMasks = true
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def slice (m v i : Nat) := G.mask i (level m (col v i)) (sym v i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def adj (m u : Nat) :=
  let v := G.get u
  G.slice m v 0 &&& G.slice m v 1 &&& G.slice m v 2 &&&
  G.slice m v 3 &&& G.slice m v 4
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def lower (u : Nat) := G.adj localMap u &&& (2^u-1)
variable {G}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def ValidMap (m : Nat) : Prop := ∀ k < 5, level m k < 11
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem local_valid : ValidMap localMap := by
  intro k hk
  have t : ∀ k : Fin 5, level localMap k.val < 11 := by decide
  exact t ⟨k,hk⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Sound.adjBit (a : G.Sound) {m x y : Nat}
    (vm : ValidMap m) (hx : x < G.n) (hy : y < G.n)
    (h : Related (G.get x) (G.get y) m) : (G.adj m x).testBit y = true := by
  have rows := a.rows
  have masks := a.masks
  simp only [checkRows,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq] at rows
  simp only [checkMasks,List.all_eq_true,List.mem_range,beq_iff_eq] at masks
  have step (i : Nat) (hi : i < 5) : (G.slice m (G.get x) i).testBit y = true := by
    have acc (j : Nat) (hj : j < 5) :
        (G.accept i (level m (col (G.get x) i)) (sym (G.get x) i) j).testBit y = true := by
      obtain ⟨⟨hc,hs⟩,hr⟩ := rows y hy j hj
      unfold accept
      apply union_mem hc
      apply union_mem hs
      rw [if_pos (h i hi j hj)]
      exact hr
    unfold slice
    rw [masks _ hi _ (vm _ (rows x hx i hi).1.1) _ (rows x hx i hi).1.2]
    simp only [expected,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨⟨⟨acc 0 (by decide),acc 1 (by decide)⟩,acc 2 (by decide)⟩,
      acc 3 (by decide)⟩,acc 4 (by decide)⟩
  simp only [adj,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨⟨⟨step 0 (by decide),step 1 (by decide)⟩,step 2 (by decide)⟩,
    step 3 (by decide)⟩,step 4 (by decide)⟩
variable (G)
structure Clique (L : List Nat) : Prop where
  descending : L.Pairwise (· > ·)
  bounds : ∀ i ∈ L, i < G.n
  edges : ∀ i ∈ L, ∀ j ∈ L, Related (G.get i) (G.get j) localMap
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def initial := 2^G.n-1
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def firstList (n : Nat) := (List.range n).take 180 ++ ((List.range n).drop 180).reverse
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def allCliques : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => Low.start G.lookup G.n G.lower (firstList G.n) G.initial k
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def common (m : Nat) : List Nat → Nat
  | [] => G.initial
  | x::xs => G.adj m x &&& common m xs
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def extend (m d : Nat) (L : List Nat) : List (List Nat) :=
  Low.visit G.lookup G.n G.lower d (G.common m L)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def pairs (m d : Nat) (L : List (List Nat)) :=
  L.flatMap fun xs => (G.extend m d xs).map fun ys => (xs,ys)
variable {G}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem initial_lt : G.initial < 2^G.n := by
  have p : 0 < 2^G.n := Nat.pow_pos (by decide)
  unfold initial; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem common_lt (m : Nat) (xs : List Nat) : G.common m xs < 2^G.n := by
  induction xs with
  | nil => exact initial_lt
  | cons x xs ih => rw [common]; exact Nat.lt_of_le_of_lt Nat.and_le_right ih
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Clique.visit {L : List Nat} {d M : Nat} (q : G.Clique L)
    (a : G.Sound) (hd : L.length = d) (b : M < 2^G.n)
    (bit : ∀ i ∈ L, M.testBit i = true) :
    L ∈ Low.visit G.lookup G.n G.lower d M := by
  subst d
  apply Low.mem_visit b L q.descending bit
  intro i hi j hj lt
  rw [lower,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact ⟨a.adjBit local_valid (q.bounds _ hi) (q.bounds _ hj) (q.edges i hi j hj),lt⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Clique.all {L : List Nat} {d : Nat} (q : G.Clique L)
    (a : G.Sound) (hd : L.length = d) : L ∈ G.allCliques d := by
  have v : L ∈ Low.visit G.lookup G.n G.lower d G.initial := by
    apply q.visit a hd initial_lt
    intro i hi
    rw [initial,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact q.bounds i hi
  cases d with
  | zero => exact v
  | succ k =>
    rw [Low.visit] at v
    obtain ⟨i,hi,hL⟩ := List.mem_flatMap.mp v
    have found : i ∈ firstList G.n := by
      rw [Low.mem_scan _ (initial_lt (G:=G)), initial,Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq] at hi
      rw [firstList,List.mem_append,List.mem_reverse, ← List.mem_append,
        List.take_append_drop,List.mem_range]
      exact hi
    rw [allCliques,Low.start]
    exact List.mem_flatMap.mpr ⟨i,found,hL⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Clique.pair {L R : List Nat} {m d : Nat} (q : G.Clique L) (r : G.Clique R)
    (a : G.Sound) (hd : R.length = d) (vm : ValidMap m)
    (h : ∀ i ∈ L, ∀ j ∈ R, Related (G.get i) (G.get j) m)
    {T : List (List Nat)} (ht : L ∈ T) : (L,R) ∈ G.pairs m d T := by
  refine List.mem_flatMap.mpr ⟨L,ht,List.mem_map.mpr ⟨R,?_,rfl⟩⟩
  apply r.visit a hd (common_lt _ _)
  intro j hj
  have step (S : List Nat) (hs : ∀ i ∈ S, i ∈ L) : (G.common m S).testBit j = true := by
    induction S with
    | nil =>
      rw [common,initial,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact r.bounds j hj
    | cons i S ih =>
      rw [common,Nat.testBit_and,Bool.and_eq_true]
      have hi := hs i (by simp)
      exact ⟨a.adjBit vm (q.bounds i hi) (r.bounds j hj) (h i hi j hj),
        ih (fun k hk => hs k (List.mem_cons_of_mem _ hk))⟩
  exact step L (fun _ h' => h')
end GraphTable
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def ups (x : Nat) : Nat :=
  union (fun i => union (fun j =>
    if i < j ∧ coord x i < coord x j then 2^(5*i+j) else 0) 5) 5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def enumerate (P S : List Nat) : List Nat :=
  S.flatMap fun s => P.filterMap fun p =>
    if (ups p &&& ups s) = ups p then some (p+32768*s) else none
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def digits (w : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x + 2^w * digits w xs
structure Lists where
  triples : List (List Nat)
  quads : List (List Nat)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
abbrev Rect := (Fin 6) × (Fin 6) × (Fin 6) × (Fin 6)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def rectCol (M : Nat) (h : (Fin 6)) (i : (Fin 7)) := (M >>> (6*(7*h.val+i.val))) % 8
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def rect (M : Nat) (r : Rect) :=
  let a := r.1
  let b := r.2.1
  let c := r.2.2.1
  let d := r.2.2.2
  decide (a ≠ b) && decide (a ≠ c) &&
  (List.finRange 7).all fun i =>
    let x := rectCol M a i
    let y := rectCol M b i
    let z := rectCol M c i
    let w := rectCol M d i
    ((x == y) && (z == w)) || ((x == z) && (y == w))
def perm5 : List Nat := [668,4252,1116,8284,5148,8732,724,4308,1620,12372,5652,12820,1228,8396,1676,12428,9740,13324,5316,8900,5764,12932,9796,13380,675,4259,1123,8291,5155,8739,787,4371,2131,16467,6163,16915,1291,8459,2187,16523,10251,17419,5379,8963,6275,17027,10307,17475,738,4322,1634,12386,5666,12834,794,4378,2138,16474,6170,16922,1802,12554,2250,16586,14346,17930,5890,13058,6338,17090,14402,17986,1249,8417,1697,12449,9761,13345,1305,8473,2201,16537,10265,17433,1809,12561,2257,16593,14353,17937,9985,13569,10433,17601,14465,18049,5344,8928,5792,12960,9824,13408,5400,8984,6296,17048,10328,17496,5904,13072,6352,17104,14416,18000,9992,13576,10440,17608,14472,18056]
end J.Cut.Ordered.Two.Local

namespace J.Cut.Ordered.Two.Local
open J.Cut.Graph GraphTable
def Verified (G : GraphTable) (L : List Nat) (T Q : List (List Nat)) : Prop :=
  L.flatMap (fun i =>
    (Low.visit G.lookup G.n G.lower 2 (G.initial &&& G.lower i)).map (i :: ·)) = T ∧
  T.flatMap (Low.grow G.lookup G.n G.lower G.initial) = Q
variable {G : GraphTable} {L R : List Nat} {T Q U V : List (List Nat)}
theorem Verified.pair (h : Verified G L T Q) (j : Verified G R U V) :
    Verified G (L ++ R) (T ++ U) (Q ++ V) := by
  unfold Verified at *
  simp only [List.flatMap_append,h.1,h.2,j.1,j.2,and_self]
theorem Verified.three (h : Verified G L T Q)
    (e : firstList G.n = L) : G.allCliques 3 = T := by
  change Low.start G.lookup G.n G.lower (firstList G.n) G.initial 2 = T
  rw [e]
  exact h.1
theorem Verified.four (h : Verified G L T Q) (e : G.allCliques 3 = T) :
    G.allCliques 4 = Q := by
  change Low.start G.lookup G.n G.lower (firstList G.n) G.initial (2+1) = Q
  rw [Low.start_succ,show Low.start G.lookup G.n G.lower (firstList G.n) G.initial 2 = T from e]
  exact h.2
end J.Cut.Ordered.Two.Local

namespace J.Cut.Ordered.Two.Local
def bitsTable : Nat := 0x94c00031a929c00000000018d8e244a817f00000fc00000000000006373a79c4c0004a91068bfc00000000001fc0000000ad800000000000000000006380001d4000071400000004f04aa000083866630000000005d400016b8000a6c08000000003300000000570eae000000000075800000000000000000000000612639000000094075126100003be7151300000b4e00000009e48cc4ab000000000020f0000cd00003011938000cd00002880bac0000000000b6000000000014dc0000811e380000000000000664a34000000000099015d0001d600000000a28000ac80000000eb40000001b70000000000000000000000000000000000000000c2800063a00000000000000001284000752000130c000000000078096c716000098400000000016a058e0000000000b3e27a000119c0004ac0dd800000000014f8000d982100d000000003350000000a943022a18ca0dba00000019a400000000014440002ec0c5800000000000000000002d90000000808000000000000053800000000000822f90f2050c000000000025e000000000027e19a000146c00000000000003ca000000132400015e00000000007590000000000000000051800000000015943a200012700000003ae00000001840000000dbc976000000000021c0000000000000000000000000000022b0000d3200020f000000000030d800000030b000000089663b0588000e36000000000000000029080000004a2000000065e75324e00000004c4000000000000036c80005041e100012dcd2a71700000000002622ee000000000035f80000005a90000b209a80003b38000000000000168000027b01b800000046800000000004ad2c986f04cc00000000000000000000a800000000001b34b002110d60684bc000020a80000003360000000000000000152c0f030300015100003292bd1b7800000004d000000066a0000000000000000000000051200000000002ed22086300000000000000000000000000000000000000002fe2da00000000000002409014dc80001b00000d8600000000006a2539000000007c000316800000008300017cc0003c93250a1c000000000000000000031184c000000032a8000000000191050000019b000000000051c35d000012a0000000000b5a0000000798ab800000000000004ca000000000015f12b8000000000000000048075a00000000000001fe800000000007400005981470000000b8e0002d900000005660278748cea000000093c9b000000000000003af1c50000ba6000000030c00000000000000003703a492f0000000000000081e000000043c0000001dd000000000008a8000000000000000000000000000000dc000244115c0000000001a68000000000107c0000000000000a1200000018700000000000000d0630c09300001e4000000113000063c1a202c80000001fa9c701ac0000f58000000000000000014000039d148800000000000000004a338780000000000000cc0a667540001274b4800033280000004c52b080000000000000000b380000001b680000000000a0c2781e200000000004b80001a5800071800000004fe0000000000000263000177400000000000000000000001b0007600000000000005aa00000000002c90001354ba00002061da000000000000001de00000000000005a1000000000027c00000e00000000000000000469000000000000000000000004ae00016508d81bd045899c9de0000000000000000030800000000027000000002a11e0000006000008f80000006ce392160420a21200006b40001a200017844360000001058000000000000000033700000000000000000000000000000000000054c00001e44e63040000000962545000000000032a26795ec0006df0000000ce0000282026cb2e000000000000066b21880008de000000000004000037580003800000000000000513000000011c000000000086c2ee00011084d418d000000000000000000009e400005480000000001d100000000000000000000000000000000000000006000002db0aa8000000000000000000000007112080004060001b940000000000d840000000001b102ee00000000000c80000000d488e853a000000000000000000fc3ea00015c98b800000000000007dc08400000000005f400000000003ca0b2192c9c628800000000000000000000000000000000000000000018900001310000000000000000195854800010480005a600012e0c8c786141000000000019c00000000000001250000c2e51d36a9aec066000000025887a000000000000000000016b870c00000000002441e73859574000000000000000000008d80000004cb216800000000006f000056a1600000960da200021480000000000000000e4e00018c890404a75b0000000b0800000000000000000000ff82100000000000b8200000003a442a0000b88b340001480000000000000000172000000000016cc360000000000000056700001400001d300019d87b80001b3800034a250399936429c00000000000000003450000de03b03518e2cbc80000001750000000395800043c0c400000005ea00038100000000000000000d5e3710001d280004bd00000000000000000000832000000104000000018e800000011000000000000000000eec00000000000000000001228458000000000000038a00030500000000000e50000472000014800000000000581bc000000000122467445800000000000003af800000069b00000000000000000000000420000000045000000000000000000001428000000000000000061d024800000000000000000000001899a1000030d000049c00000030783cc1f60002c4000000044d000000000063d2b80d140000b32fd80000000000000fd800071d000035c00000000007b00000000000000024000000000000000000002840000000001ceca9e5230000000000000000000000000000000000004a40001c400f8000000000000000000000004ec33117414d032c7551d5000060e49e0ee96948c800000019980000000000000a304c600015880000000000000000000000000096800016296740000003650000a906db0000000000000201000000028409684f40001e300000000000000e780001804b908600000006970000000892719000000065a0000000a00d2600000000009a400000000000002640000000afc5de00000000ec000000000000000000000000000000be8000dc46c11a780f0000000000000000000000000001265ab2ad000000000011f00000002ca2e28000ce64d60001744000000000103400076900000000d80000000000a0e00034083c000000006a000013c0000000000a625a20000000b3400009d000000027d00000000000390000000b9c0000768000000000000000000046a2768000000000017000020600010c800000000000000004e24af0000000cdc59500011b403c1be000023086826800013c0000000000000000000000000000000000ba81888e40000f980007d8000000138400000000000000002a21688f0400000030a80c48760001c2048000000000000005666cf0001c940465820000418b7e21300000000001ae00000007b41a30a60000ddc5e200008705e600035680000004170000000000000000000038600011b800000033800000000000001130000000000000000000000007c80000000000000000000000008000000054d000000000007a00009d03283052310000a2c00000012c8000546000000000000005f000088e32b348934000057c03a00000006e0000000012200000019c4000000035141400009c29796600000002e6000000000008080004de66c00e10c800000000011c07d400000000008720001588084b7a0001ec1bb05e2000000070400000000000000000000000000324514000000088a000000023c00000000000004da0001f410dcb762ef000000032044300009acb7218e2db80000000000000000000000000000000000000013cc0000000da02a800000000000000000000000e8c0000001e88000000000000000000000014b80000000000000000000000247000000000000000009ea18100000000002dc0000558000000000000036c00000000001580002c70000000000000038c00048319f800000040700000000006e61ce8000000000000000000036237e80000000002b5800074a6c500005e0000000000000000000022e81947a6000000000000035300011d400053b1ac0000000000066000000000002a000000004000007d80000000000ae800062f000000053200000000000000003a18fbc00008500000000000000b580000005f50eb800000000000000000003cb37b859400064c00013909202890000000000000000000000000023d0000000000000000000000033d000000000000000009ee000000000030662500000000001321f00000000000000000000000000000005bc6570000a9400000000008282b00000000b5000000000009740003240000f100001421b58000000000000000037019d2a000000000002f78000000000000092c000000229986015c51e24c9b580006bc3b200d0b200000d4800000009700010f80000001ae8000000000329000000000012a00001ca5af0000e1c0000001db800090a000000048c6821e839b9c3000055e00000000000000000000812000000000000000026e847000000000000000004cc28090b8dd0000000000073e0000a9037c0000000000ad800016100000000002590001b4800000000010a8000000000000000000000000006c80003501ca0dfe0000000c68000242303809800075c00000000000000001614ada0000000000000000000000074e0000000000d8e3ff000042400000000000002f40002ab970800000006880000000ea275085800000000005c80002ce1c08000000149355000000000000000008be00034700000ce5c900c80007aa00000000000005b400006c40000000000000000000000000000056800000006aa05100000000001d437a00008ee6770000f740000000000da0a7a00024b06986b42511da1cd00004da27f053c0000000000000000000000000019c0003539a2c0000000001bc40003b10001a9000038c0ff97940ac0001c780000005d532180000000001011cb0084000000087c0000c52f400003f00000000bd800000002c9c0c000000147800000000000000005780000001ac00003721c90000c6274b00000000004be00000000000000000000536000000000000000000010680000002ec00000004112bb00000000003230c780000000000000e8a11100000007e20003308000000000000000010e3bc000000000000000000000000000000000000000102891800011721280002da00039780000000000000718000000022982cbee00000000003b2000000072c0000001a588e800000000000a8000000000000000000011100300000702958000000000000000079a48a0000cecdf245906400002ce00000000000000002f59d80c9c000000000000069c00000009cc00000000009240000fd80005160000000000000421000000000000000008a40000000000000000000116800000000017c800000050b0000000000000000000000000000000008f861e0000128000000000000000000002e000000000000000000000003830c50000685000000000030e00000000001280000000cf800000018400000f405c83f00000001491624000000000000000044e00000000000001be00009f263e00015c400034600000000000b400017f0000000000000030a0000000000c4e3f7000000000071e00000000000d8000000000000015f80002681ed11880007c40000000000000000300804c0000000000000000000000000000000035980000000a20000000000000000000000073c00015400005241ba800000000000000005c00001ca8000cb20000000000000000000000054e00000000000004a531a000000071117e81f40000003a7000041800000000002b4000000000000000000009dc0003320000ba45ac535000065c0007560000eac0000000000c2000049f26087784be5a60001194000000000000064c6672878000000000000000078c00000014640004c7000000028856300000006da00000000000000000000000000000000000000000000012d40000000000b1800059e000000037400014f1b2c33e0000001524a846dc00000000000000c50000000000000100c0000000000000be228500004b800013e00000000001e400000000000000000000000000000074049a00000003040004ba000043400000000000008aa69820e8000c34000000112816071a0000000a400000000cb89360000000000db02810001a500000002ed8000d7c000000134cecc000000000006c0000000000b24265000000000000000015fc3565df20a000000000000001dc0000002bc800013200000000000000000000000880000000000000000000005f80000002401b8c6be6c20000d4000003d316000000000032480000000003110000ca8000190800000000035c82500005ac000156c00000000000004ac00000008fc0000001fe00001ce2cb0001718b6200002719d00004d700000007125d200000000000003a4000000040e000000077276a08a000000000000001b490e000000000000000000014200000000001a0824a0f100000006860001fa03543d4000000027ce720000000000e1c00000014c80005a33320000ac0000000166c00000000004ec000000000000000027e0000000000000000000000003a0000000000000000173c81600000003b800000000000000000000000000000000000000000046b04513b800000003000009be0001df80bc23c000391841000000000008680000000000000000000000000000000000009c80004b0000000099c00000019bca06596000000086046e000007cdd41bf000000000008d00010d400026900000000004f10540000742000000000000000000000002a800000000001c2000000000000000000005d800006300011cc00000000007d05700000000fb400000000000002c64e20000000000000000000000000000000000002a31040b484b63c200000000000001249858da803200010f00000000000e14000121385000000000008d000085800006e8ad00006d0214000000072618c0090000583000000000010700017000002140b8000000000000000000001af00000000000000000f6c6cc1a439905340000003449bbcd445e30000000e5421d0000bd0e020000001ab800000000000000004180000000638000000000000000000000004880000000710c120000e488e005000000500000003390000000ebc0000000000000000000089c00000000000000000000240000000000189000000000030703e8b0e0000000000ade0002fd000000000000000000000000000044000000000000000054e0000000000000000000000007b000000000027517386547523060ee118c000000000145c00000000000000004b31620000d92547000000080200009600000000000e702fc216000000112000032c0001a480004d1000000000057d00001d400000000000002f86e11a700000000000000248ab200011e8000b88672000000000000000001ac00050634000001a609d00014c000059909c800000000000017341d800000000009d8000016840843000000009c000066d0000074000433000000000000000000002e84710f90fac00000000000005a000030a10e87060000000ac800002200016f80000000000f642966ed0000bc8d5800000000000001c211b0000000000112800000000007c00000000000078000000000000064c8c2515000000000000005e9118d20000039800000009000000000d20002970000b9600008009b80360000000fa400043815816f07ae2f000000000000000000644000444000000000026c1f396e800018f00016e0b6c0000000000000000000000036600000000000000001e8000000000014b000000000024680000004f4000000000000000006d40000ab2c6800000000019f00000000001ce000000000037e0000ad43a4000000000000022e0f4800000000000006ae00006580000a600000000000000000000a600000003a100000000000b500003ac0000000000dec000000123c00000000000008f20000000000cf200000013d800018200000007be00000000000002dd0000000000157000000000000000000006d400000006dca7e0002f7000000000022902b49300003b1963c35000000000006b800032880004a60e4000000076c4840000d00e6c000000000000040800000009b80000000000a006e70000e782a200000000000000000000000000000000000000036334f9bf8000000303000000000000015b00000000000e980006c600000000001792ab00001a000027480000000001c00000d520000001178d1a06600c0f50000000000000000000000000000003540000000de6476000000000053c24a8d6476600027e80000000000000334d4c00000000000000000ff015471c00032100004020410000000bce1f700000000b000014700000002bb000000072263000000000000000000a680000000000000bae0002ba8000c8a0000001d100003f033000000000860000000000000000000040800021205b0e5c00000000000885f600007600000001a50000000000000000044200029500000003cc0001be018e1660000000bd464d00000000004e500012443f428a0000000000000000000000000011600005f0000000000000000000011ec00000000000000b60000000000e0a000000000000000000019ec00000005c000052200000000000000001bd93e0000000000000000000000006100006260000000000000000000057c1331180f8400000030000000000000000000d64000000000000000000000006e80000000b7c72865800000000002a60000000c6600017e0000e9a20b000056400000000000000002d50000000000000000000098025e000000000032528700000003c500000000001430000db00000000000000000000000000000000000006e453a19e00015040000000c4800000000000017c00000000000000000000000000000024c0000000000000000115083861900002bc00051f00012680006d70000000bb46bd0001d94000035000164400000000006a88260000000000af0098000000000043f000000000000023f8d780000003158000c90000310994c64000035c000000000000009540000001fd83980005b002680000003880000000e8e0000000ee0226000000121800000000000000001240000d087e61e90001ce000070d0000000cc655f00000000000000000000000000000000000000000010280000000000000000000000000011200002f937877c11d3910000000000000000000000000000000004cd000140800042f0001ba400000000000000000000538e80000000000054c0000e0000000000000000000000002b700000000001620000000000000000000040e25a00000004906d30000000000000384800023242b06e000084e00018b800000000000000002de00000000000000000000d94e620003441a840007290001c00000000000000000031b00000000002430001820390027004800000075d0000000000000000000008e0001888000c1a58600015b8bf20000000000000000000000000000000000000000001730ea03b600000000000000001619b20000400095800039a10a0000000000000000000000000000005ec69a00000015604785c3000000000000033f834800000009c00000000eb00013ac058217000000000000000000000001730f880000002cf3098e08000000000000000014a0001aac00000011a800044800007b800001c000000118000000005e1a3c0e400000001a0a5a5ca07f80680000001578f5800000000000000000001f300000005b500000000001b2000000079e00014a800091800000000000000002c6000067a0001cd8000df656900000008b60000000d5819405200000000000003a080002d21d50001bd400000000011e000067800000000003de0000000000000000000000036900014f8bda000228925cec41a70000d6cca02520000ed400073500000000004db00013fc00015000000000000000000000d3c000302800000000000000000000002aa833c9d00001bf9aa000068c00b800000000000000000006f200000009283b227e00000006a500000003fa38d32088000005e6000015c51a0000000e4000000000000000005d62ba191000000032f8000000000000080c84672d000010c0000001a4800000022029480000000c600017a400000000007e400000000000004562f700000000000000000168000704000000000000005b8a400000001bd000000000000000000000000000af445e0002ff80000006b100000000003730000e4c00000000018c85f674c000000000000000000000004bf0000000a1a000000000000000000000000000000000a700000000c400000000000000000000000000000000041b00000000000000001764000000000000000041200015dc00000000000008fc000315191cc4031f35b80000000001fd00000980000001d1800011200000000000000000fc800000000019880000000000000000000000000000000000002200bc3bd39080000000000000000000000000000000000005300000000000000000000000000000000000000008180002470000000e1011806d909862c00000005b80000000001cc0d0e000000000000000000000000001c70040000000000000011862060c00017e00000000000000000000172876800000016100002541cc00000000000000000d3000023b0000000cfc00009b800000002b00000000000000f80000c24000000000000000011a088c1ec00d000000017607100014b01fc00015700000000001f280000000000000f3852848b0000000b1633c1cd1be800045a00003240000003a005a00000000000000000000000000000000000017b08a0761000193c0000000000000000000000000000069d30200000000002aa139c6fc00000b0000000000000124c9f600000007f0c800000000a300000000000000ae600032f000000042200000006900002940000000000000000000022a0000000000000000000016c0001bc800000000000008b8bfc00000000000000000000be8000000000000000050c0000000000000000000030e00000000000000000000000000000000000000000000011f4c5261f35b00007f204b0000000000000000000000000000000000000000000174e400000000000000000052800000000000000000000000001c1c1b431500000000006860000000000000003800000030f00000000000001720000582129000000000000000019f426c00000000003de61100000004660f500002e80000fd15680007c80000000a4c00058a1cc800000000039f8000000000000000000044f00000000000000000000c060002a98df402a00000013e800063f000000000057232e8000000347293800000000000000000000b51bc00000005fd000000000000000000000000000000618000000000000000000000018a0d6a3f80000000000000000000000071f000000014800000000000000d9000000000000000300000000001718b0000000000004d40001ee00008c80000001560f8c0000001cc0000e7c00000000000000000001808aa4014000000000000032e0000a4c00000000006ee000000000000000000000000000000001ad000000000000000000a3000000000000000280005c40000000000000000155800072e73d00000000005510000000cb65250000dd8000000000000000000000000000000000020b840000001550e5800000000019680000000000000000000001800055200000000000000000010aa00000000008000000000
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
def tab5 : GraphTable := ⟨1899,0x234446888d10e22234444c88d10a32234435088d109c2234446508d10e14234442d08d10634234433108d105c4234444588d10a16234442988d10626234423188d10546234434608d10998234432a08d105a8234422e08d10538234446818d10e20634444c18d10a30634435018d109c0634446118d10e04634440d18d10234634431118d101c4634444198d10a06634440998d10226634421198d10146634434218d10988634430a18d101a8634420e18d10138634446428d10e10a34442c28d10630a34433028d105c0a344460a8d10e02a34440ca8d10232a344310a8d101c2a344421a8d10606a344405a8d10216a344111a8d100c6a34432228d10588a34430628d10198a34410e28d100b8a34444438d10a10e34442838d10620e34423038d10540e344440b8d10a02e344408b8d10222e344210b8d10142e34442138d10604e34440538d10214e34411138d100c4e34422238d10508e34420638d10118e34410a38d100a8e34434448d10991234432848d105a1234422c48d105312344340c8d109832344308c8d101a3234420cc8d10133234432148d10585234430548d10195234410d48d100b52344221c8d105072344205c8d101172344109c8d100a71c4438887110a321c4427087110e141c4418d071105c41c44285871106261c44151871109981c4416a071105381c4438817110a305c4427017110e045c4408d171101c45c44281971102265c44051971109885c4406a171101385c44384271106309c4417027110e029c4408ca71101c29c44181a71102169c44031a71105889c44066271100b89c4428437110620dc4415037110a02dc44088b7110142dc4418137110214dc4403137110508dc44046371100a8dc44264471105a11c4414c471109831c44068c71101331c44161471101951c4402d471105071c44045c71100a7226444c88990d422264270889910b42264331089905c42264429889908c6226415188990ca8226422e08990538226444c18990d406264270189910346264311189901c4626440998990846626405198990c28626420e18990138626442c28990cc0a26417028991032a264310a89901c2a264405a8990446a264031a8990c18a26410e289900b8a264428389908c0e26415038991022e264210b8990142e26440538990444e26403138990818e26410a389900a8e264328489908b1226414c48990c23226420cc8990133226430548990435226402d489908172264109c89900a7146428c851909c2146418d051905c4146418985190546146416a05190538146428c151909c0546408d151901c4546408995190146546406a15190138546418c251905c0946408ca51901c29464085a51900c69464066251900b8946418835190540d464088b5190142d464085351900c4d464046351900a8d464168451905311464068c51901331464065451900b51464045c51900a71a8435086a109c21a8433106a105c41a8423186a105461a8422e06a105381a8435016a109c05a8431116a101c45a8421196a101465a8420e16a101385a8433026a105c09a84310a6a101c29a84111a6a100c69a8410e26a100b89a8423036a10540da84210b6a10142da8411136a100c4da8410a36a100a8da8422c46a105311a8420cc6a101331a8410d46a100b51a84109c6a100a7138427084e105c4138415184e10538138427014e101c4538405194e10138538417024e101c29384031a4e100b8938415034e10142d38403134e100a8d38414c44e10133138402d44e100a7232846508ca0e14232844588ca0a16232842988ca0626232834608ca0998232832a08ca05a8232822e08ca0538232846118ca0e04632844198ca0a06632840998ca0226632834218ca0988632830a18ca01a8632820e18ca01386328460a8ca0e02a328421a8ca0606a328405a8ca0216a32832228ca0588a32830628ca0198a32810e28ca00b8a328440b8ca0a02e32842138ca0604e32840538ca0214e32822238ca0508e32820638ca0118e32810a38ca00a8e328340c8ca0983232832148ca0585232830548ca01952328221c8ca05072328205c8ca01172328109c8ca00a71c28385070a0a161c28189870a09981c2816a070a05381c28381170a0a065c28089970a09885c2806a170a01385c28380a70a06069c28085a70a05889c28066270a00b89c28280b70a0604dc28085370a0508dc28046370a00a8dc28260c70a05851c28065470a05071c28045c70a00a7216842d085a0cc42168429885a08c62168151885a0ca8216822e085a0538216840d185a0c446168409985a08466168051985a0c28616820e185a0138616840ca85a0c42a168405a85a0446a168031a85a0c18a16810e285a00b8a168408b85a0842e168405385a0444e168031385a0818e16810a385a00a8e168308c85a08332168305485a0435216802d485a08172168109c85a00a70c6818d031a05c40c68189831a05460c6816a031a05380c6808d131a01c44c68089931a01464c6806a131a01384c6808ca31a01c28c68085a31a00c68c68066231a00b88c68088b31a0142cc68085331a00c4cc68046331a00a8cc68068c31a01330c68065431a00b50c68045c31a00a71988331066208c61988151866208b8198814e06620c44598821196620146598820e166201385988310a66204469988031a6620438998802e26620842d988111366200c4d98810a366200a8d98820cc6620435198802d466204271988029c2e205c40b8815182e205380b8807112e201464b8804e12e201c28b88031a2e200b88b88050b2e200c4cb8802a32e201330b8802d42e200a7222c445888b10a6222c346088b0998222c32a088b05a8222c22e088b0538222c441988b1026622c342188b0988622c30a188b01a8622c20e188b0138622c421a88b1016a22c322288b0588a22c306288b0198a22c10e288b00b8a22c421388b1014e22c222388b0508e22c206388b0118e22c10a388b00a8e22c321488b0c15222c221c88b0507222c205c88b0117222c109c88b00a7142c285850b0626142c266050b05a8142c14e050b0a06542c089950b0988542c06a150b0138542c181a50b0216942c162250b0198942c02e250b0604d42c085350b0508d42c046350b00a8d42c161450b0195142c141c50b0117142c029c85310a6214c32a085308b8214c14e08531026614c30a18530838614c04e18531016a14c30628530438a14c02e28531014e14c20638530428e14c02a38530c15214c205c8530427214c029c31306260c4c16a031305380c4c089931301a84c4c04e131302168c4c066231300b88c4c08533130118cc4c02a331301950c4c045c31300a7118c23184630546118c22e04630538118c21194630146518c20e14630138518c111a46300c6918c10e246300b8918c111346300c4d18c10a346300a8d18c10d446300b5118c109c46300a70a8c15182a305380a8c05192a301384a8c031a2a300b88a8c03132a300a8ca8c02d42a300a71a30346068c09981a3032a068c05a81a3022e068c05381a30342168c09885a3030a168c01a85a3020e168c01385a30322268c05889a30306268c01989a3010e268c00b89a30222368c0508da30206368c0118da3010a368c00a8da30221c68c05071a30205c68c01171a30109c68c00a7133026604cc05a8133014e04cc0988533006a14cc0138533016224cc0198933002e24cc0508d33004634cc00a8d330141c4cc01171330029c6540ca8195022e06540538195030a16540838595004e16540c18995010e265400b8995020636540428d95002a365408171950109c65400a70b5016a02d405380b5006a12d401384b5006622d400b88b5004632d400a8cb50045c2d400a7117022e045c0538117020e145c0138517010e245c00b8917010a345c00a8d170109c45c00a70a7014e029c01384a7002e229c00a8ca70029c8d031a06340b8818d031306340a8c18d02d406340a7018d03190a340b8428d030b0a34098c28d02cc0a34097028d03182a340b80a8d03032a34088ca8d02c42a340870a8d03110e340a8438d030a0e34098838d028c0e34095038d03102e340a80b8d03022e340888b8d02842e340850b8d03084e34098138d03014e34088538d02444e34083138d02d112340a6448d02ca1234096848d028b1234094c48d02d032340a60c8d02c232340868c8d02833234084cc8d02c85234096148d02c15234086548d02435234082d48d028872340941c8d028172340845c8d024272340829c7102e205c40a8c171029c05c40b84271026309c4097027102e029c4088ca71021c29c40a8437102620dc4095037102a02dc40888b7102142dc4098137102214dc40831371029911c40968471025311c40a60c71021a31c4084cc71025851c40865471020b51c40941c71021171c40829c89831306260b50189829c06260c2c28982cc0a26097028983032a260b10a89821c2a260c28389828c0e26095038983022e260a10b8982142e260c0538982444e26083138982ca12260a2c489825312260b08c8982833226084cc8982c15226090d489820b52260a05c89824272260829c5182a305460a70151826309460970251822329460870a5182620d46095035182222d460850b5182214d460831351825a1146094c451821a3146084cc5182195146082d451821171460829c6a02d405a80a7016a02cc09a8097026a02c429a80870a6a028c0da8095036a02842da80850b6a02444da8083136a028b11a8094c46a028331a8084cc6a024351a8082d46a024271a80829c4e029c0538097024e021c2938095034e02142d38083134e02531138084cc4e020b51380829c8c231846308b8118c231066308a8198c22d086308a6218c23182a308b80a8c23086a308981a8c23016a308885a8c22c88a30896228c22c18a30886628c23102e308a80b8c23084e30898138c23014e30888538c22888e30894238c22818e30884638c22428e30882a38c22d032308a60c8c22c85230896148c22c15230886548c228872308941c8c228172308845c8c224272308829c7022e045c08a81970229885c08b80a70226069c08885a70225889c0886627022a02dc0898137022214dc0894237022118dc0882a370229831c08961470221951c08941c70221171c08829c81a30346068b11181a30266068a11981a2c286068a0e181a3032a068b10a81a3016a068911a81a20c6a068b06281a2438a06882e281a3022e068a10b81a3014e068911381a20c4e068a06381a2428e06882a381a2c232068a0cc81a2c15206890d481a20b52068a05c81a24272068829c11a22344468871111a22264468851911a21a8446884e111a22328468870a11a22168468831a11a2198846882e211a2222c468850b11a2214c468831311a2118c46882a311a21a3046884cc11a2195046882d411a21170468829c6222c445888a11962228385888b10a62224469888831a6222438988882e26222842d888911362220c4d88890a362220a8d888a0cc6222435188882d462224271888829c0e221c4438885190e221384388870a0e220c6838882e20e22142c38883130e220a8c38884cc0e220b50388829c8833106620cb4218832988620cc21a8833016a20cb2228832588a20cb0628832198a20cc2138833014e20ca2238832508e20ca0638832118e20c90a388320a8e20cb2148832c15220ca21c8832507220ca05c8832117220c909c88320a7140ca8195032988540c981a5032216940c96225032198940c98135032214d40c94235032118d40c82a35032585140c86545032507140c845c50320a7204cc0998132c28604ca0e18133016a04cb0628132438a04c82e28133014e04ca0638132428e04c82a38132c15204ca05c8132427204c829c1132226444c86a11132138444c885a1132198844c82e21132214c44c846311320a8c44c86541132117044c829c4232846508ca0e14232446908c831a4232438908c82e24232444d08c83134232428d08c82a34232435108c82d44232427108c829c0a32146428c84e10a320c6828c82e20a320c4c28c82a30a320b5028c829c6842d085a10a6216842c889a1096226842c189a1086626842888da1094236842818da1084636842428da1082a368428871a10941c68428171a10845c68424271a10829c4c42988531096224c42198931094234c42118d31082a34c425071310845c4c420a71850b0a161428385850b0626142438985082e26142818d85090a361420a8d850a05c61424271850829c0d421a8435084e10d42198835082e20d42118c35082a30d421170350829c41c2838507090e241c20b8907090a341c20a8d070909c41c20a7027084e109c20b8827082a309c20a7232146428c84e10a321460a8c84e02a32144438c84a10e32142838c84620e321440b8c84a02e321408b8c84222e32142138c84604e32140538c84214e32134448c84991232132848c845a1232122c48c845312321340c8c849832321308c8c841a3232120cc8c84133232132148c84585232130548c84195232110d48c840b52321221c8c845072321205c8c841172321109c8c840a71c2138427084e029c2128437084620dc21280b7084222dc2118137084214dc21264470845a11c2114c470849831c21068c70841331c21161470841951c2102d470845071c21045c70840a7216142c28584cc0a16140ca8584c42a161428385848c0e16115038585022e161210b8584142e16140538584444e16103138584ca1216122c485845312161308c8584833216104cc8584c15216110d485840b52161205c85844272161029c31846308c61170231842328c61070a3184620cc6115033184222cc61050b3184214cc61031331845a10c6114c431841a30c6104cc31841950c6102d431841170c61029c6604cc09981310a66048c0d98115036604842d981050b6604444d981031366048b1198114c46604833198104cc6604435198102d466044271981029c2e045c08b81070a2e04540cb81050b2e040c4cb8114c42e041330b8102d42e040a72305460a8c14e02a305440b8c14a02e30542138c14604e30540538c14214e305340c8c14983230532148c14585230530548c141952305221c8c145072305205c8c141172305109c8c140a71c05380a7014a02dc0518137014214dc05260c70145851c05065470145071c05045c70140a7206540ca8194c42a065408b8194842e06540538194444e06503138194c23206520cc8194c15206510d481940b52065205c81944272065029c11942328465070a1194222c465050b1194214c465031311941a3046504cc1194195046502d411941170465029c6214c429885210b6214444d88503136214833188510d462140b51885109c62140a70385070a0e14142c38503130e14133038502d40e140a7210d421a8435016a10d32228434c18a10d42138435014e10d22238434508e10d20638434118e10d10a384340a8e10d32148434c15210d221c8434507210d205c8434117210d109c84340a70c0d181a30342168c0d162230341988c0d18133034214cc0d14233034118cc0d02a330345850c0d065430345070c0d045c30340a7202d405a80b4c18a02d405380b4818e02d10a380b40a8e02d305480b4817202d109c80b40a7042d085a10b4198842d085310b4118c42d02a310b4195042d045c10b40a7088d111a22340c6888d10e222340b8888d111322340c4c88d10a322340a8c88d10d422340b5088d109c22340a7018d031a06340b8818d031306340a8c18d02d406340a7191132226444c18991122236444508d91120636444118d91110a364440a8d911221c64445071911205c64441171911109c64440a70b1116222c441988b1114232c44118cb1102a32c445070b11045c2c440a71831306260c4818d83110a360c40a8d831205c60c44271831029c0cc4198833104630cc40a8c331045c0cc40a7087110e221c40b8887110a321c40a8c871109c21c40a7017102e205c40a8c171029c8887110e221c2838887102e221c08b8887084e221c0538886d112221a6448886ca12221968488868b1222194c48886d032221a60c8886c232221868c8886833222184cc8886c85222196148886c15222186548886435222182d488868872221941c88868172221845c88864272221829c5086a10d42198835086a02d421888b5086604d421885350869911421968450865311421a60c50861a3142184cc50865851421865450860b51421941c50861171421829c85070a0e141c08b8507014e141b28485068b1214194c48506c232141a0cc85061332141b0548506435214182d485068172141909c85060a70c4198833106222cc41885331065a10c4194c431061a30c4184cc31061950c4182d431061170c41829c46068c0d18195034606842d181850b4606444d181831346068b1118194c44606833118184cc4606435118182d446064271181829c2a06540ca81850b2a060c4ca8194c42a061330a8182d42a060a72205c40b8817084e205c0538816d032205a60c8816c85220596148816c152205865488168872205941c88168172205845c88164272205829c5016a02d40598135016214d405a60c50165851405865450165071405845c50160a72045c08b8117014e045b08c81168332045b0548116435204582d481168172045909c81160a70445888b1116214c445868c11161330445865411160b50445845c11160a71085a10b4216444d08583134216833108590d442160b51085909c42160a70285850b0a160c4c28584cc0a160b50285829c8427084e109c0538426c852109b05484268872109941c84268172109845c84264272109829c3026604cc09885330265850c09865430265070c09845c30260a72029c05380a6c152029a05c80a64272029829c10a6214c429865410a61170429829c2226444c88983132226435088982d422264270889829c06260c4c18982d406260a71111a2234446508d111a0634446118d11190a344460a8d111a21c44465071111a05c44461171111909c44460a70a1194232846118ca1182a328465070a11845c28460a71031a06340c6428d03182a340c68171031909c40c60a70231846308c60a8c231845c08c60a7085190a321460a8c851909c21460a7015182a305460a71a22344468889911a22328468885a11a2222c468885311a22340c68889831a22308c68881a31a2220cc68881331a22321468885851a22305468881951a2210d468880b51a22221c68885071a22205c68881171a22109c68880a7132226444c885a1132214c44c889831322068c4c88133132216144c88195132202d44c885071322045c4c880a71942328465088b1194214c46508c23194220cc6508133194230546508435194202d465088171942109c65080a70b4216842d085310b42068c2d081330b4206542d080b50b42045c2d080a7116222c44588531116220cc4588133116210d445880b51162109c45880a70a6214c429881330a6202d429880a71a06340c68189831a06321468185851a06305468181951a06221c68185071a06205c68181171a06109c68180a71306260c4c18585130606544c185071306045c4c180a71846308c6118833184630546118435184602d461188171846109c61180a70346068c0d18133034606540d180b50346045c0d180a7106620cc4198435106602d441984271066029c0998133026602d409980a7190a32146428c15190a221c6428507190a205c6428117190a109c64280a70b0a16142c281950b0a141c2c281170b0a029c60a8c15182a205c60a8427182a029c0ca8195032a045c0ca80a7086a10d421a80b5086a109c21a80a7016a02d405a80a7110e221c4438507110e205c4438117110e109c44380a70a0e141c28381170a0e029c40b8817102e109c40b80a7022e045c08b80a7084e109c21380a7014e029c,0x2ebaffaebaffaebaffaebafffffffffffffffffffffffb6fb6fb6fb6fffffffffffffffffffffffffffffabfabfabfabfffffffffffebebebebffffffffffffffffffff9f9f9f9fffffffffddddffffffffffffffffffffffffffffffffff5d75d75d7fffffffffffffdb6dbfffffffffffffffd757d5fffffffffd75f5ffffffffffffffffd9e7ffffffeddffffffffffffffffffffffffaaaafffffffffffab6ffffffffffffffaafffffeafffffffff99ffffffebffffffffffffffffffc0ffffffffffc7ffffffffff8fffff9fffffff3fffbffffffffffffffffffffffffffffffffffffffffffffffffff1455d71455d71455d75d75ff5d75ff6ff6ff6ffffffff25b25b25b6df6dfffffffffff5f5f5ffffffffff15715715757f57f7df7fffc6c6c6d7d7ffffffff7bdfffffff1717173f3fffffff999bbfffffffffffd75d7ffffffedbfffffffe28a2aebaebaebfedbfffff925b6dbfffffeaffffff8a2aabfabfb7fff8a36bebffffffedffffff914fcfffffc9bbffffffffeafffffd7ffffff05555d75ff3ffff06db6fffffe7fffff1557f7fc5affffbfff03f3ffffc77ffffffcfffff7ffff80baebffffff86dfffffffff0affff17fffffe1fff3ffffffffffff5d75fffff6dffffff57ffd7ffff3ffbfffffff451401451401451401451400000000960960961b600012412412412400015151515000b8b8b9f801dddc1501501501500000c30c700505050500051451400c63380db6181818180018c630088880924199981542ebaff81ffe1b7c7f9fe7a8a28a28a000000125b600092490002aa8015fc03f0a2a0a800004ce00a28280028a28013380db098600059804880920b302a15fc0fc2f8fcf9d55540000007e001524000aa800fc03e154000e05400a807071980019805014198141f81f0e39e6fc000003f000e001c03f00e1c003818060706300c108c27e071c664baebffffedbfffffeafffaffffe7ff7ffffffc01451401451451575c51575c51575c36c36dbfdbfdbfc12412496c96c96cfcfffffffc54557d7d7ddfffc11411455c55c55cb2df7df09091b1b1bfffffffca57bdffffc14145c5c5d6bfffe22667fffd57fffff1455d75dbff92dbffd7ff8028a28ab8a2aeb86dbedfe092592d9ffff8abafbfe00aa2ae2ae1efbe00d8d8dffffff87bdfffe0517173fff0667ffe7ffff8abaeff1b7feffc045451575c5dbfc0964b7ffff8bafffc1455cdf0637ffe6ffc05c5ffff0cfffffff175ffcdfffe00a2aebaedfe096fffaebffc0abb7c1bff6ff82ffc7fff5d7fdbffc51575dbfc96ffd7fc55df1bfdfc5fe7ff5fbff5d51475d51475d51451450051450006906937b2582586d26d26d24904901d1d7d54540a8aafae2e3bff77547547545405401453cc31c9c9c94141d75d51414af633ffb7474746060295ec63332236d22afe67f428abaebb7ff25b7ffafffebaea8a28a28a000da592c36d249203eaa81575c7fbaeaaa02a003d863ae4a0a0ebaa280f633fdb7581807e31b223690fccfa1575dfe36ffdfffd555145000ba587c92483eaa8175cff755401b1d283aa0d9f7e0607e31c4727e6742ebff9bfffffa28a005d2c3c907a85d73f7a806c741d0d9ef03c633ccbaffb7ff8a2aebb7f92dffaff8abbe37fbf8bfcffebf7fc30000c30000c30000000000000000900900900000000d80d80d800000003030f00000a0a0a0000044c00c00c00c000000008208000303030000030c300008420004900e8e8e8000052bc00666006d8055f00fc28a280004b012402a05c3986180000000000124000006d8000007800150000c06180000000480006180000186000120004806e80000f0036006c01e01e15000302805030cf000000000c0000f0000078001800180c00008030006004020f0000f00300c0f00c3000c0810c27f451400ba587920f50bae7ef500d8e83a1b3de078c679975ff6fffa28a004b0920a85cea806282866c0c44c97effff5d75ff5d75d75451d75451d754500001b61a41a41a5f6df6db49b49b48007e747474002a2a2a2a0eeeff75f75d51d51d5001651457b7b72727201ff5d740294a51ffff5f5d1d1d005a94aeeccc1f6c0aaaa7f8028a28a1b6c1249fe2abffebaebaa3aea8a0061a0d2fb6d3690338e811454b7ffaaea8ea80528aff939393febae814a5ffffd74740aa57cccfb61557fc11452d849ff2bffdd5d754500a1a5fb4da4338e814556ff5d50257ce4fba12fffd1d0aa5799ecaabf828ab627eafffaea8a050d2fb48ce85156ffaa095f27d12ffe855ce578a2b64fae00a28a1b60927e2ae08a584fe5e0ab1eb8aceffc30c3fc30c30c00030c00030c0003c93c92402402403edbedb60360360000fcc0c0c3abaa8282801d113cc3cc30030030034d20820f6f6c0c0c003fc30c35a84203c93ebeba3a3a00b5295dd9983ed815554ffebaa28a03496d243a8557ff861860061800079241201f6d86c00661875450149fe01801801e1041fe060607f861878421e49fae8e8154af999f6c2aafff545052e49d457ff3030c0003a2403f61b0066187450293c300320f181e6190d3fa3a154af33d9557fe8a14b2695fff5d5140a1a5f6919d0a2adff5412be4fa25ffd0ab9caf1456c9f5faea8a034b690e855faa0ae4e8bfa15997159dfe00007e0000000000000000000000700700000000000700700000000000606000000060600000004400079879800000000069a00001edec00000007e00006b4000070058580000005280003b80007005500018186000004800d800605008fc0000000000000e00000038000000c0000c0000803f00000000380003f000000fc0000e00038038000018001c003803000c0c00020180302047e60618000744807ec3600cc30e8a05278600641e303cc321a7f4742a95e67b2aaffd142964d2be8c30000a24036c0230a28124c009058161214fa157395f4509494be180004806c0185026004181842742b32f4293ffffffffaebaffaebaffaebaffaeba000000000000000ffffb6fb6fb6fb60000000000000000000000000ffffbafbafbafba00000003ffdbdbdbd800000000000000000fffafafafa0000007f777000000000000000000000000000000001fffd7fd75ff5d7400000007fbedf6c0000000000007ff77dd7dd000007fededec00000000000007fbebe80003f7700000000000000000000000ffeeffaeba00000ffb7db00000000000fefba003f7b0000000ffafa0003ee000000000000000007fff5d7400007fb600000000ff7400fd800001fd00f00000000000000000000000000000000000000000000000001fffffffe1861fe1861fe1861fe1861fffe49e49e49e49ffff6df6df6df6c0000000001ffd5d5d5d400001fffe61e61e61e61fe9a69a7ffb7b7b7b00000001fd6b5a0001fff5f5f5f4000000feeee000000000007fd75d740003edb0000003fff0ff0c3fc30c3f9e4f24ff7dbed800003eeba800ffccf30f30fad34ffdbdbd8000003eb5a000ff7d7d00007eee000000003eeba007b600001ff99fe1861f5e49ff6fb600003eba801f9e61da7ef6000ed01ff5f40007dc0000007d7401d8000fffebae80000ff6c00000001fee801fb000003fa01e000000000001ff5d74001f6c00001f7407b0001f40e0000003fffffff00003f00003f00003f00003fff803803803803fff803803803803ff03030303ff03030303e2223fffcc3cc3cc3cc3fd34d34fff6f6f6f600000003fad6b40003fec2c2c2c3f4a529fdddc0003eaaa800ff0c30c3c927db6003aa07ff81f8007e00007e381c01f8e07007986079860691ff99e61e61f5a69ffb7b7b0000007d6b4001ecb0b0ea94fddc001d550079861a4f6c01a83ff33fc30c3ebc93fedf6c00007d75003f3cc3b4fdec001da03febe8000fb8000000fae803b0001d7f861875e49fed80075d4037986d3f600da07f403c000eba036003fc30c3c93ed803a83cc34f60343e81c00e8607fffff8000000000000000000000007ff8000000000007ff8000000000007f800000007f80000000780007ff8000000000007e000001fe00000001f8000007c000038007f800000007c00003c000380078000601f8000007000e001806010fff03f000fc0000fc703803f1c0e00f30c0f30c0d23ff33cc3cc3eb4d3ff6f6f6000000fad68003d96161d529fbb8003aaa00f30c349ed8035067807e000058700670380330c0b0c0a47e798769fbd8003b40558585529f70055501618527605430fc0000c38027004c0c30246f30da7ec01b40ac2a782a186126c147e00007007006060479869ec068585385184c40c30ff0c30ff0c30ff0c30ffffffff24f24f24f24ffff6df6df6df6dffff57575757fffffffffffffffff03f03f03f03ffff1c71c7fd7d7d7d7ffd75d75ffffffffffff3f3f3f3fff39ce7fbbbbfb6dfffffffffffffffffffffffffffffe186186187fffffe4924fffb6db7ffeaabfffffffff860781ffff918ffaebebffebaebfffffffffb3cfffd33fdbbfb6fffffffffffffffffffff0000ffffff00fff56dfffaabffffffff00fff0fd5ffabfffff33fff33fd7f5ffffffffffffffff81fffffe07ff8fff1fffffff1ffe3f3fcffffe7f9f7bfffffffffffffffffffffffffffffffffffffffffffffffff5d75ff5d75ff5d75ff5d75fffffffe000000000000001ffffffffffffffe000000000000000000000000157f57f57f57fffe00000007fffffffff800000000000000001fffffffffe000000fffff000000000000000000000000000000002baebaebaffffffc0000000fffffffc000000000000aeafabffff00000fffffffc0000000000000ffffff80007fff000000000000000000000015555fffffe00001ffffff0000000000155ffe007fff0000001ffffe0007fe00000000000000000fffffffc0000fffe00000001fffc01ff800003ff01f0000000000000000000000000000000000000000000000000000030c00030c00030c30c3fc30c3fc02402402493c93c06c06c06db7db7c1414155d5c3c3c3ffffcccffc00c00c00c0fc0fc10411c71b1b1b5f5f1451575def7ffedbfc0c0c0cfcfc2109ce666ee496ffffffff0c30fffc93fb6ff57ffff80000186186187f8009249e006db6f80aab81fff8fe000007e07e0038e28dafaf8a2aebb7ffedfe003f3f00e726ee4b7fffff81ffe3f5febfffc000030c3fc0093c1b6dbe0aab9fff9fc000fc0716be2aeff7c0fcfc0e71dc6fffff3ffcfdfbffe006187f8049e1b7c2bfffffc01f81c5f17fff87e1ce7ffffffffffc30c3fc93db7d5fffc0fc75f5ffcfceeffffff945575945575945575d75d7fd75d7fa582582586d80006dfedfedfffffffd4545454000606067e0011170155955955d5fd5fb0c31c01ffffffffff4514500318ce0125875f5f5ffffe318c03ffffe490666605501861fe012786df0ae7f9e28a2abaebaebaff496d80036dfffffaaa0003f001c0a2aaafeafd33803fffffffa28a004ce012c375ffff6601fffe482cc0a803f0070be173e70555575d7f9f8007fffffeaa003f00381555fb81fffea01c0c7ffffe601ffd0660507e01c38679bfaebafffc003ffff00fc0387abfe07ff81c18fff07e309f81c719906187f927b6fabfff81f8ebebff9f9ddffffff514500514500514500514500000000db0db0db0db00004984984986d80000000000000acacacfc0000000540540540540000e38e380161616160000000000e739c000002b2b2b3f000000003bbb8000000000002baebfc00001ffe0000000a28a28a28000001b6db000249b60000000157e000028a82a00006e70028b0b000000001b9c0000228fc000001bb800000000157e0003fc000005555000000ff00056d80000001fe000055000f01580000780033f000001700000003fc000f0000015d75fe00000fff00000000157e003fc000007f807800000000000aebaff000fff00000abf03fc000ff0780000000145140145145155d65155d65155d61a41a4dec96096036c36db7fb7fb7e7475f5515000001e181800644114114556556556514f30c7b7b7ffffff5d75450003d8c01a49495d7d7d6a57b18eefffdb4801f981d00006186012406d82a1f9c028a28aaca2abac36964b01b6df6fcfaaa000c301200aa2ab2ab0f618ffffffffaea8a03d8c0d21d75f59f8c7fffda43f30e800c3048db157ee04545155d62e961fb7dbffaaa00c3024145566c7fffea83615fd7d7f8c7ffc9f99d0186126cbff5ca2abad74b0fb7fea030c24caadb1fff4362bebf1fcf306192dafe0001860120360a1e600608d8af606133f865bf5d54535d54535d5451451401451403fdbfdbfdb6c36c064864b66d261260c0c3c00000a8aabeb2b113003553553551501503efbee38d2d2db5858c30c00035aff392401292bacacad4af001ddeefb60003c003028aaebad2c06dffa803026baeaa28a28a2807ff6db603649a4c1e000155d6301aeaaa80a81ffc71aedac2c6180007ff392003a2b2b3c00feefb0078018155d6c0fff40c13d555451403ff6c3d26931e00075d660355503f8d6b1801fc83cacafc00ddf03c030ebaf03fc308b945575ae961f6ffd4061849955b63ffe86c57d7e3f9e60c325b5fca2abad2c36fea0308aad8ffa18baf1f320cb78a28000a28000a280000000000000036036036000000012012012000000078787800002828280000666000aa0aa0aa0000003cf3c00024243600000000000294f0000000a0a0a00007bde00088c0000055780000a28a0006d8049800056001451400000000006d8000009200000fc00054000e005154000001bc00051b00000000006f0000008a0001f8004c00003f00005400380b00038002aaa8a2801fed8024d26000002bac000aaa03f02d60001f800159580003b8000000575803f00000514500ff6c024c000aeb000540fc0b001f800ac01c0015d607e0028a2806d824c005602a070b00701581c0158e000000000a28a00a28a00a28a00a28a0000db0d20d20d20001b61b61b61b6003f3a3a3a00000000000000000008a08a08a08a00b28a2803dbdbdbd80ffaeba0000000000004a4a4a4a02d4a5077770fb600000000000000000000000000000000500514014514030d0690186c36c19c7400000000011045045029457fedededff5d7400000000492928552bf777db00000000000000000000002200a28a050d231b0db19c740000000208a12bf7b7dd000054a4a552beef60000000000000000a014514286931b66740000021144afdbe8000a52af70000000000000000000000000000000000000000000000001febaebfebaebaeaa29aeaa29aeaa29fffffffedfedfec00036c324324324007e60606000545454540e889eebeebaa9aa9aa9ffff7df007b69696901fe18600d6b5a1e48009494949405a94a0eeee1f6c0000000005145141a486db1d40003fd75d75535d5453fffeff6030c8648330c0228a8a4ff55d54d54fffbeff4b4b4bfc30c3eb5af240925250aa57eeefb6000000228a297b6ea001fbabaeaa29fffec632192330c128a949ebaa9ff7ad2f30ed68a9494aa57ddec00002514a5db40014028a2850d2636cce800000422895fb7d00014a55ee000000000000145141a436c7400011457b740094aec000003f14517f14514514000514000514003b6fb6db01b01b03927924900900903ffffc3c3c35755414143ff333dd7dd4550550553ffde79e00f612121203f000001a52943802d6d4505053fff7bc1c44438002aaa8c0d7551453fdb0c92300aa47e28a28a00a280076db0d81c9241207fe786aa287d9f8aa2a82a9def3df8909097e000075295c01c51414ffdee445c01d55606aa29f6d2581aa3f7575d5453fffd8c6432466182515293d7553fef5a5e61dad15292954afbbd800004a294bb680146baa8a7ffec8649181454926aa7fad2b0daa294abdc0028a4b6a035d5453fd8648c0a93553ed2c351295d8029680028a28028a280000000000000000006d86d8000000000248248000000001f9f8000000a8a8000003b800022822800000000165800001212000001ffe000014a0003f0002828000002d6000044003f002a80078028a000036002401e028180051451401450000db61b0012482403fcf0154507b001545505503de7801212120000000a5280000a28287fbc0888000aaa0015451ec248015000880a28000a3600120903fcf01450f6028aa1bc084800094000a0a7fbc11005550028a7b120540014500051b001206f05143601546f02400940053f082a0a29b24140a2800360120782860aa3c240280a78850a644ffffffff5d75ff5d75ff5d75ff5d75fffffffffffffff0000000000000000000000000000000000000000ffff75f75f75f75fffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000001fffaffaebfebaebfffffff800000000000000000007feefbafbafffff8000000000000000000000000000000000000000000000000000000000ffddff5d75fffff00000000000000000fdf75ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffff8a28bf8a28bf8a28bf8a28bfffdb7db7db7db7fffc93c93c93c93ffffffffffffababababffffffffeebeebeebeebfffffff8000000000000000000000000001ff6b6b6b6bffffff00000000000000007faebaebfffc0000000003ffc5fc517f14517f7dbedbfcf27927fffffdd757ffffddf75f75fffff000000000000000000000f6dadaffff8000000000003dd75ff80000001ffbbfebaebffffe00000000000000001fbeebff800000000000000000000000000000000000000ebfd75d7ffff000000000001bdd7fe0000000000000000000000001febaebffe00000001eebf80000000000000003fffffc014514014514014514014517ffc36c36c36c36fffc124124124127fcfcfcfcfffc54545457ddddfffc114114114117f2cb2cbff09090909ffffffffe5294bfffffc14141417eb5ad7e2223ffffd5557fffc514517b6df249fff55ffff8bf8a2fe28a2fefb7db7f9e4f24ffffffbaeafffffbbeebeebffffe000000000000000000001edb5b5ffff0000000000007baebff000000033c47f14516d7b6f393c93ffffdaeaffff7dd7ff00000000002ad6d7fff000000000b5d7fc0000187e28a2ebdb73927ffebabff7baffc000000056bfc0000d75fc0003f14517b6f927ff57fdd7f000002d7e000d7800000000028a28028a28028a28028a280006d86d86d86d800024824824824801f9f9f9f800a8a8a8a83bbb80002282282282280596596001212121207fffff80a52947ff8002828282816b5ac044447ff82aaa9fe00a28a286db04927f8aaf0001401450051450186c36c02090490cf3f045152dc004411411414b2c0090909ffffff05297ffc020a0a2ad60447ffc555ff04514b6127fcaf80088028a28286d8024124cf3f05155b808228960427ffc4bf80282aad608ffaaafe0a2ad89fabc00051451436c024b3f1455b804525813fe4bf015587d5e28ad93eb8028a286d8249f8ab8229613f9782ac7ae2b3b00003f00003f00003f00003fffffff007007007007fff007007007007fff03030303ff03030303ff1111f03f03f03f03ffff1c71c7fc1c1c1c1ffc30c30ff18c63f924f3f3f3f3fff39ce7fbbbbfb6df3333f55fffffffffffffffffffffe000000001fffffe00007ff80001ffe001fe001fe07860781ffff918ff860e0ffe1861fe463f927b3cfffd33fdbbfb6fa67eafffffffffffffff0000ffffff00fff0007ff801fe01fe0f00fff0fc07f81f87c733fff33fd7f5f33f5fffffffffff81fffffe07ff8fff1fe07f8f1ffe3f3fcfc7ce7f9f7b9efffffffffffffffffffffffffffffffffffffffffffffff45147f45147f45147f45147fffffffb6fb6fb6fb6ffff24f24f24f24ffff57575757fe00000000000000157f57f57f57fffffffffffd3d3d3d3ffd75d75fe0000000001ffffffffffffffffffffffffe000000000000000000000000000028a28a28a3ffffff6db6fff92493ffeaabfc0000000aeafabfffffffffae9e9ffebaebfc0000000fffffffffffffffff000000000000000000015555fffffffffff524fffaabfc00000155fffffd4ffabf0001ffffffffffffe000000000000000ffffffffffffffffffc00001ffffffffff8003ffffff0000000000000000000000000000000000000000000000003cf3cffcf3cffcf3cffcf3cffffffff6df6df6df6dfffc0000000000000000000000000000000000000003ffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000079e79e79e7fffffedb6dffe00000000000000000001ffffffffffffffe0000000000000000000000000000000000000000000000000000000003ffffffffffffffc00000000000000003fffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051400051400051451451fd1451f81b01b01b6dbedb812012012493c9385050555d58606067e001117015415415455fd5fbcf3dffe4848494f4e5145575b18ce012587474747ffffbdefff333ff6dfe666055000007e000380070060182000028a28a28a3f006db6dc012492702aab03f001c0a2aaafeafdbfffca24a7a728aaeb4ce012c375ffffffffb3ff6fecc0a803f00700e03061055551451f9fedb849249c2aab3f00381555fbfe529caadc0c7ffffffffffffe60507e01c38618bfa28a3fff6dfc93fabfc0387abffff4fd7c18fffffff09f81c719900001f8038038181881f8e0e18c9f9dd9bffffc30f3cc30f3cc30f3cf3cf3ff3cf3f936936936db7db74984984986d80005454545400acacacfc00eeee0ffcffcffcfffffffbefbffd61616160014514500e739c06db02828283f00318c70222382498000000028a28fc0db7124e2ac0001861879e79e79e7f24db6dba49b6000aaa0157e01f87ffffffffffffffa8b0b000a28a01b9c06d8228fc01338123824c00000157e07e29c56000fffff3cf3fffdb756d8002aa01fe01f0fffffffd5802a0783833f003381705800003fc0f8f1c000145147e06db892715600000157e3f29cac0007f9f7b80000000000a28a3fdb7927ab000abffe9eb00fffff000000186180186180186180186180000000490490490490000db0db0db0db0000a8a8a8a801f9f9f9f801dddc007807807807e00030c30e000000000000000000000000000007878787e006318e0000000000000000079e79f81b6e0000000000030c30c30c00000092490006db6c00155403ffc03f00c0f03f000231c0000000000000000000000679f8026700000000000003ffc0fc000000000001e79e7e01b6e0000000000000000001ffe1f80000000000000000000000000000000000000003cf3cfc0db70000000000003ffc7e0000000000000000000000001e79e7fb6e00000001ffff800000000000000000000000000000028a00028a00028a00000000d80d80d8000000090090090000028282800003c303000c88000000aa0aa0aa0001e79e000024242400028a28007b1803480003a3a3a000f7bc0199806d803f303a0000000000000000000000000000140005140000c06c0002012001050018602401545505501ef3c012121200514507b181a43ae8e83fde199836c7e61d00000000000000000280028a00c0d80080480105018604828aa0de08481146c2bfa3a3fdef33dbf33a0000000000018005140606c409085061849954379244a6c57d1fb9de6000000000000000000000000000000000000000000000001861801861861879e61879e61879e09209249b49b49b0c90c96cda4c24c1a9afaaa2a151557d6563bff77987987fe7fe7fe69a7df7da5a5b6b0b1aebaa8a6b5fe73ffb0000741414001e318031100c900780060001451401b60248150604030c30c3cc30f3c1249a4d86c934983d5542abac7fbffffff3ff3ffefb5db5858d75514ffe73fd8745050798c3110648f00302a8a1ec490a9827e67e1879e75c9b7a4d263d554ebacff7fffe7fdad63553f9f79414798da26978061d147b64d6103000a280c0d881210a0c30932a86f24894d8afa3f73bcc0000000000051401b012050611543c48531747b36400003cf0c33cf0c33cf0c30c30c00c30c06c96c96c9248248fdbfdbfdb6d86d8f5f5f55454fffffffcfcfffee3303303fc03c03c5147861848486c00005145000529e0036c0b0b0fc3c3ca53c63111801240aaf00fc30c3cf3c936c930150ac3879e786186186180db249247fdb6db1faaa9ffff9ff1e7f81e01e378c30a36000028a000de003607fcf0f3f3189801207e01e1ff9e7d9602870c0ccfc30f3c2b936049a4c02aa857587e3fffc7f85ac0aa3f1e028280318441200000a283648a0057861e795c9b04980a95d67efff9fe16053f3c1406210028a369280c30f3c93649854aceffcf9614e628322028d200001860001860001860000000000000120120120000000360360360000000a0a0a00001e1e1e00006660000600600600000008208000d8d8d80000a28a000f7bc006d800606060000108400333002481ffe01f8061860004901b602a1f87000000c30c30c30000492480036db60055500fff07e000003c03c00186000000000000000000000001e1e006300000000000000f3c1b000000000000186180004900db6d805550fff0fc000780300000000000078780630000000001e786c000000030c30002480db0153ffcfc00f00c000000003c0c000079e6c0000186180490db0a9f9c0783000000786000798000000000c30c00c30c00c30c00c30c00004904904904900006d864864864800fcd4d4d400a8a8a8a81dddc003cc3cc3cc3cc00d34d3400f6d2d2d203fd75d41ad6b43ffc000000000000000000000000000000000000000000000000000000006006180186180104824806190c90669a8451516fff99e61e61f5a69fe969697faebafd6b5ffe0000000000000000000000000000000000000c3300c30c128490c64324669aa5152dff3cc3b4f5a5eebdafc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e79e7fe79e79e78619e78619e7861f6df6db64b64b64fffffffedfedfedfffffafafafffffffffffffff80079819819819801a28a2801ec24242407e28a2834a52876d80585858580294a5038888724855551fe0618618092419246a954ffcf3cf3c33cf0c3edb65b27fffbfdbffdf5fffffffff330cc0cc3a9453f121212fc5145ea52bb6fd96161d529c88b927aaafff30c349a4b575798660186182509218c8648cd354a2a5bfe798769eb4bdd7b5f80000000000000000000000000000a030c30284910c923528a9bef30da5a56bb5f000000000000000000186180920c91a953f9869a5aeb8000000000000f3cf00f3cf0000c30000c30000c30db0db0090090091ff1ff01b01b01b3f3f0505053f3f0f0f0f773330cf0cf0030030032cb04107fffc6c6c6fffc5145ffdef7fedb4f4f0303035ac210ff999fe49fffffffcf3c30c36c93fb6fd5fffe01e79e78679e1861b6cb648fff7fb67fbea7fffeff80661981980528a0024242400a28a14a506d8b2c2c0aa5011102495547e6618290490aaa703303cf0c3146c9ffdfedffbebffffff0c330250109022928bab0b0aa502209aaafec30a4245aba879e186a364efdbdebfffff46609404815297585410d5f0c24496b3cf0c36c9fdbf5fff3305048553b0a11af089a00000000000000018600018600018600000001201201200000003603603600000a0a0a00001e1e1e00666000000006006006000082080000d8d8d8000a28a003def01b6000006060600042100333009201ffe1f80006186012406d82a1f9c00000000c00030c00010090000c06c0041400c3c13000000300300041006c6c6c0145143def0db000181801083330493ffcfc00c3048db157ee00000001860001200301b004140c3c260000600831b04537960060601086613ffff8186126cbff0000030c0009003601430f26000c020d82b7ac030231ff86192dafe0001860120360a1e600608d8af606133f865bffffffff3cf3ff3cf3ff3cf3ff3cf3ffffb6fb6fb6fb6ffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff9ff9e7fe79e7fefb7db7fffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffff8079e78079e78079e78079e7fff86d86d86d86dfff8ff8ff8ff8ffff9f9f9f9fff9f9f9f9ffbbbbfff867867867867fe596597fffffffffffffffffffffffffffffa7a7a7a7fd6b5affffffffffffffffff9e79e7f6dbfffffffffffff3ff3cffcf3cffdf6fb6ffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000006799fe79e7daf6dfffffffffffffffff800000000000000000000000000000000000000000000035fcf3cfd7b6ffffffffffff80000000000000000000000000000007e79e7f6dffffffff80000000000000000000000000000f3cf00f3cf00f3cf00f3cf0000db0db0db0db0001ff1ff1ff1ff003f3f3f3f003f3f3f3f077770000cf0cf0cf0cf00b2cb2c03fffffffc0ffffff07ffff8fff004f4f4f4f02d6b587fff8fff0ffff3fc03cf3cf0db63ffcff3fde00078079e01e79e030d86d81c7e3fe19e7e19e7e5b801986786782965fffffffffffffffffffff84d3d3c55affffffffffffe19e796ffffffff003300f3cf050db31f8ff99e7e9e7eb7030cf12fffffffffff54f4f55afffffffffd3cf5bfffff8a01e79e286db1ff67e79fb7219e4bfffffffea7abffffcf3dbffff00f3cf0db1ff3f3f70cf2ffffff4f5fffcf7ff451401451401451401451401ffffffb61b61b61b61fff241241241241fff51515151fff9f9f9f9ffddddf501501501501fffc71c71fd05050507fd145147fce739fdb6f81818181ff8c631f8888f924f9999f5580000000000000000000028a28a28a3ffffff6db6fff92493ffeaabfffffffffa2a0a80fffdce3fa28283fe8a28ff739fdb798607fd98fc88f927b33eac000000000000015555fffffffffff524fffaabffffffff55fffffd4ffabfffff981ff98fd1f4f99f580000000000ffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000003cf3c03cf3c03cf3c03cf3c03ffffff6c36c36c36c3ffffe3fe3fe3fe3ffff3f3f3f3fff3f3f3f3ffbbbbff03f03f03f03fff8e38e3ff8f8f8f8fff3cf3cff9ce73fb6dc0000000000000000000000000000000000000000000000000000079e79e79e7fffffedb6dfffffffffffffffffffffffe7e1f81fffb9c7fe7c7c7ff9e79fee73fb6e0000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffe07fffe07fffe07fffe07fffffffc7fc7fc7fc7ffffc7fc7fc7fc7fffe7e7e7e7ffe7e7e7e7ff777780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a28a00a28a00000000000db0db0000000000920920000000a8a8000000fcfc000ee000000000a80a80000038e000000282800000a280001ce0036000000c0c000018c000440024000cc0280000fc0007000e00c030400005145145140000db6d8002492400555007ff83f00005405400071c0001414000145001ce01b00303000c6004401201981407e00e01c060c20aaaa28a003fdb0092490055507ff87e2aa807e0a501543f1e0c0c00c6088240cc28fc03870c317f451401fed87920f51ffe7ef501f8e83a3f3de078c679bf038e33200000000000000000000000000000000000001860001860001860001e79e01e79e01201201201b61b61b01b01b01ff1ff1e1e1e1f9f9414141f9f9999dd801801801f81f81041071c6060607c7c61861e7908439c926c5050507e006318e044470493066660aa51451f81b6e249c559fe7b0c30f3cf3cf3c0249b6db0db7fffe3ffff2afff3fec300fc0fc090e38c303e3e30c3cf2439c936451f80267024704984cc152afc0fc538acf9dffffe79e01ffb61fffff8ffff3fff3fdfff81fc7ff8ffcfe7c67e006702e0b0660a7f81f1e39e6028a28000db012402a00fc1c2a007050140e18c0308431000000001451401b6124151f9d501c5051cd81889900003ffc003ffc003ffc003ffff03ffff03f03f03f03fe3fe3f03f03f03fe3fe3c3c3c3f3f3c3c3c3f3f3333b80f00f00f00fc00061861c007070707000c30c3006318c04920f0f0f0fc00c631c0eeee0db60cccc154f3cf3f036dc7ff8ff3fcf7ffffffffffffe07ffffff1ffffffc7fffe7fffe7fc181e07e000463801838380061860118c0490cf3f004ce06ee0db09982a7ff81f8ff1f9f380003cf3c00036c0001ff0007e007e03803f003801f00781c180000000000000000000000000000079e78001b603fe07e01f8387e00e0f83c1c3000000000000000003cf3c036c3fe3f3f3bf038f8f398000000000000001f80001f80001f80001f800000003803803803800003803803803800018181818001818181800888801f81f81f81f8000e38e3800e0e0e0e0018618600c631809241f9f9f9f801ce7381dddc1b6c199982a9fffffe07ff8fff1fe7f9e000000000ffffc000003fe00000ff8000fc000fc03800000000000000000000000000000000000000000000000000000000000000000000000000007fffe0007fc0003fe000fc00fc07000000000000000000000000000000000000000000000000ffffc003fe07fc0fc03f0700000000000000000000000000000007fffe07fc7fc7e7e7000000000000000000000000000000000c30000c30000c30000000000900900900000000d80d80d800000f0f0f00000a0a0a000ccc000000c00c00c000008208000030303000030c3000210801240000e82828003c6300622019200f330d40028a28036c04902a0fce06186180186000024904800db61b007f9e055140f60180600600084100181818006186021080920e8a0a0f3186220c91e666a55143d892153f7fcc0c30000e8900fd86c07f9e1d141ecf0c00c83c607986434f2828f31b44d2f33d7a28f6c9aff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f80001f80001ffe001ffe001ffe001c01c01f81f81f81c01c01f81f81f818181e1e1e18181e1e1e1119986606607f8078078a28f0c31b1b1f83839e79e186a53c636d936161f878794a78c6eef77ffb755e67fae1879e7926db6fffff5ffffffffff03ffc003fff8fc0fffe3f03ff3c3ff3c3ec3cff03c03c6f1863cfc1c1cf3c30dbc636c9ff9e1e7e637f77fdbfccfd7ff3cfb7ffffffe1981860000512001b0d800f3c0a280d8618009018c033048280505006308824066294506c9147ba30c00028900db01bc28a0d930024160584850280c420cd146d257f860001201b01e14198010606108506446d1a5c003ffc003ffc003ffc0000fc0000fc0fc0fc0fc01c01c0fc0fc0fc01c01c3c3c3c0c0c3c3c3c0c0cccc44ffcffcffc0fc0fdf7df1c73f3f3f07073cf3c30def78c6db27fffffcfcfffff9cfffeefff6fffccff5fffffffffffffffffffff80001ffe07ff800003f1f8000fc7e001e7801e780d800000780780030c0000383800061800c6012003c3c00c600ee0360198281e783607e1e3cc3fc3ffc000f3f003f1f801e781e781b0000f006000e00603040f0f00c61dc6c0cc53cf0d9fbcf7e7ff80079f81bf037879e1b001e018070303087818e619f3cdbffffffc003f03f03c3c300f06070c64f0cecdf37f80000000000000000000001f80001f800000000003803800000000003803800000018180000001818000880000000001f81f8000038e0000000e0e0000061800018c0048000001f9f800039c001dc00d8001980a00007ff803f007e0781e300000000000003f0000001c0000007000030000300400000fc0fc0071c00007070000c30018c024007e7e01ce01dc06c0330503ffc7e0fc3c79800000001f80003800001c00030003008001f80e001c00c06081f9f81ce3b8d8198a7ff9fbf79ec000003f0001c003803000c0803f0380e060610fc39cc33ffffffff80001f8038038181881f8e0e18c9f9dd9bffff000000fc0000fc0000fc0000fc0000000e00e00e00e00000e00e00e00e0000c0c0c0c000c0c0c0c008888000f303303303300345145003d8d8d8d80fcf3cf0694a50edb00b0b0b0b005294a077770fff0aaaa3fc0c30c30124836d8ff2a9fffe07e001f80001f8e07007e381c01e6181e6181a47e661981987528a7e6c6c6df9e79fd4a576dfb2c2c3aa53f777fff555ffe618693db7feaf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffe07fffe001ffe001ffe001ffe3fe3fe07e07e07e3fe3fe07e07e07e7e7e1e1e1e7e7e1e1e1eee667fffffe7fe7fe7ffffefbefffff9f9f9ffff9e79fffbdeffdb7fffffffffffffffffffffffffffffffffffffffffffffffffffffc0fc0fc003f0000071c0e001c703800cc300cc3014800cc3303300a51400d8d8d803cf3c294a0db165858154a0eee1ff2aa8fccc30521b63f54f9e01f8000161c019c0e00cc302c30290186604a06360cf25175616154a7ddff555fd86149dbf57c3f000030e009c013030c0908cc1289b27a52eb0a9efabe1849b7d7f80001c01c0181810660a1b1ea7614ef5e1374000000000000003ffc003ffc003ffc0000000fc0fc0fc0000000fc0fc0fc00003c3c3c00003c3c3c00ccc000000ffcffcffc001f7df00003f3f3f0003cf3c007bde036c0003fffffc00fffe01ffe07fc03ffc3f000ffffc0ff81ff0fc3f380000001f8007ff8000e07e000381f801878018782601fe7fe7fe1efbe01f9f9f8079e787bde1b63fffff3fff1ffe3fe7ff9f9fffeff3fe7efdc003c003ffc0c0fc00e07e0187818784c3cffcdf0e7e19e6f2ffffffffffffffffffffffffffffe18007ff8607e40fc87861e4d9ffb7d3f4f6f5fffffffffffffffffc003ffc0fc0fc3c3ccffdf3f3defffffffffffffffff81ffff81ffff81ffff81fffffff8ff8ff8ff8fffff8ff8ff8ff8ffff9f9f9f9fff9f9f9f9ffbbbbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffff03ffff03ffff03ffff0001ff1ff1ff1ff0001ff1ff1ff1ff003f3f3f3f003f3f3f3f07777000ffffffffffff03fffffc03fffffffc0ffffff07ffff8fff00ffffffff07ffff87fff8fff0ffff3fc0ffffff1ffe3ffcff3fde001f81ffe07fffe071f8ff81c7e3fe19e7e19e7e5bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff30ff03ffff4f1ff31f8ff99e7e9e7eb7ffffffffffffffffffffffffffffffffffffffffffffff9e07fffe78ffb1ff67e79fb7fffffffffffffffffffffffffffffff03ffff1ff1ff3f3f7fffffffffffffffffffff451401451401451401451400000001b61b61b61b600012412412412400015151515001f9f9f9f801dddc1501501501500001c71c700505050500051451401ce7380db6181818180018c630088880924199981547fffff81ffe3ffc7f9fe7a8a28a28a00000036db600092490002aa803ffc03f0a2a0a80000dce00a28280028a28037380db098600059804880920b302a3ffc0fc7f8fcf9d5554000001fe001524000aa803fc03e154001e05400a80f071980019805014198147f81f1e39e6fc000003f000e001c03f00e1c003818060706300c108c27e071c66400000000000000000000000000000000000003cf3c03cf3c03cf3c03cf3c000000036c36c36c36c0003fe3fe3fe3fe0003f3f3f3f003f3f3f3f003bbb83f03f03f03f000038e38e00f8f8f8f800f3cf3c039ce701b6c3fffffffc03ffffc1fffe1ffe3fffc3fcffffff03ffc7ff8ff3fcf79e79e79e0000006db6c001ffff8007ff807ff807e1e7e1f80001b9c01e7c7c0079e7806e701b61ffff00ffe0ffe1ff1ff87e7ff81f8ff1f9f3bfffc000003fc003ffe001ff807f807c3fc003c0fe01f81e0e3ffc03fe0fc3e3fc3cff03e3c73cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffe07fffe07fffe07fffe00000007fc7fc7fc7fc0007fc7fc7fc7fc0007e7e7e7e007e7e7e7e00777707fffffffffff8007fffff81fffffffe01fffffe07ffff83ffc7fffffff807ffff83fffc3ffc7fff87f9fffffe07ff8fff1fe7f9efffffffff000000ffffc003ffff000fff00fff00fc3ffffffc003fff03fffff00ffffc0fff83fe3fffe01ffc1ffc3fe3ff0fcfff03f1fe3f3e7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff000000ffffffffffff000ffffffffffff000ffffffff00ffffffff00ffff0ffffffffffff000ffffff03fffffffc03fffffc0fffff07ff8ffffffff00fffff07fff87ff8ffff0ff3fffffc0fff1ffe3fcff3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001860001860001860000000000000001201201200000001b01b01b00000001e1e1e0000141414000019980180180180000000104100006060600000618600010840009201d1d1d00001ef7800ccc00db01ffe01f851450001b602480541f8730c30000000000024800000db000003f0002a000380c30000000090000c30000030c00024000900dd00007e006c00d80fc03c2a000e0500a0e19e00000000180001e00000f000300030180001006000c008041e0001e0060181e01860018102184028a28000db012402a00fc1c2a007050140e18c030843101f8e399b451401b6124151f9d501c5051cd8188997ffffffc003ffc003ffc000000000000003f03f03f00000003f03f03f00000003c3c3c00003c3c3c0000333003ff3ff3ff0000003efbe000ffffff0000ffffc003fff801ff03f3f3f00003def001ffe01ff03ffc03f0f3cf00036c07fc0fc3f0e7fffe00000000007fc00001ff000007e0007e000701fffe000001fe001fff80007ff8007f801f81ff0000fc00fe01f81f80787e001c0f81e1c300003cf3c00036c0001ff0007e007e03803f003801f00781c18003fc01f03c1c03c300fc1c38c32079e78001b603fe07e01f8387e00e0f83c1c31fe7dee7b03f1c7337cf3c036c3fe3f3f3bf038f8f39bffffffffffffffffffffffffffff8000000000007ffffffff8000007ffffffff8000007fffff80007fffff80007ff807ffffffff8000007fffe001fffffe0001ffff8007fff003fe07fffff80007fff003ffc03fe07ff807e1ffff8007fc0ff81f87e1c000000000ffffc000003fe00000ff8000fc000fc0380000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f03000fc0e01c0c1880007fffe0007fc0003fe000fc00fc07007ff87e03fc0fc3e38007f803e07838078601f838718640ffffc003fe07fc0fc03f070fff1f9fe7e3e73fcfbdcf607e38e66ffffe07fc7fc7e7e77ffffffffffffffffffff000000000000000000000000ffffff000000000000fff000000000000fff00000000ff00000000ff0000f000000000000fff000000fc00000003fc000003f00000f800700000000ff00000f8000780070000f00c000003f000e001c0300c2000000001fffffe00007ff80001ffe001fe001fe0780000007ff8001f800001fe00007e000f80380003fc007c007803801e06001f81c03818310000ffffff00fff0007ff801fe01fe0f00fff0fc07f81f87c7000ff007c0f0700f0c03f070e30c81fffffe07ff8fff1fe07f8f1ffe3f3fcfc7ce7f9f7b9ec0fc71ccdfffffffffffffffffffffffffffffffffffffff80001f80000000000000000000001c01c00000000001c01c000000000018180000001818000000110001e61e60000000001a6800007b7b0000007ff80001ad0000fc0161600000014a0000ee000fc0154001e06180000120036007814063f000000000000038000000e0000003000030000200fc00000000e0000fc000003f000038000e00e0000060007000e00c00303000080600c08101981860000512001b0d800f3c0a280d8618009018c033048281d1d01ef1986c1fe794506c9147ba30c00028900db01bc28a0d930024160584853e8fdceffd146d257f860001201b01e14198010606109d1ecdfd1a5ffffffffffffc000000000000000003fffffc000000003fffffc000000003fffc000003fffc000003fc003fffffc000000003ffc0000ffff000000fff00003ff0001f803fffc000003ff0001fe001f803fc003c0fff00003f007e00f03c0c00001ffe07ff800003f1f8000fc7e001e7801e780d80001ff9ff801f7c0007fff8007ff807fe07e00fcfc03de01fe07e07f8781e783607e1e3cc3fc3ffc000f3f003f1f801e781e781b0ffff1fe3ffe7feff7c3f3f03de3fcfc3fcf3cf0d9fbcf7e7ff80079f81bf037879e1b3ffe7fbfffffffff9fbfffff3cdbffffffc003f03f03c3c33ff3efffffff3dffff37f8000000000000000007fffffffffff8000000007fffff8000000007fffff8000007fff8000007fff8007f8000000007fffff80001ffe000001fffe00007ff8000ffc01f8000007fff8000ffc003fc01f8007f81e00007ff803f007e0781e300003ffffffffff007ffffc01fffff03fff03fff1fc0003fffffc03ffc000ffff000fff00ffc0fc01fffe07fe03fc0fc0ff0f03ffc7e0fc3c7987ffffffff9ffff87ffffc3fff3fff3f9ffffbfe7ffcffdfef87fff87fe7f9f87f9e7ff9fbf79efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000fff000000000000fff000000000000ff00000000ff00000000f0000fff000000000000fc000003fc00000003f000000f800007000ff00000000f80000780007000f0000c03f000000e001c00300c02007e07e001f8000038e07000e381c006618066180a401e67987980d69a01ededec07fffe35ad0ff8b2c2c0aa507770ff95547e6618290db1faa7cf00fc0000b0e00ce070066181618148fcf30ed3f7b7fff6bfab0b0aa53eeffaaafec30a4edfabe1f8000187004e0098186048de61b4fdbff6bf5854f7d5f0c24dbebfc0000e00e00c0c08f30d3dbfd7b0a77af09ba000000000001fffffffffffffffffe000001ffffffffe000001ffffffffe0001fffffe0001fffffe01ffe000001ffffffffe001ffff80007fffff8007fffe007fff03fe0001fffffe007fff00fff03fe01ffe1f8007fffe07fc0ff87e1f9c0fffffffffffffc7ffffff1ffffffcffffcffffdff03ffffffff1ffff03fffffc0ffffc7fff1ff1fffff9fff8fff1ff3ffcfcffff7f9ff3f7efffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000003fffffffffffffffffffffffc003fffffffffffc003fffffffffffc03fffffffc03fffffffc3fffc003fffffffffffc0ffffff00ffffffff03fffffc1ffffe3ffc03fffffffc1ffffe1fffe3ffc3fffcff03fffffc7ff8fff3fcff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000006d86d86d86d800000000000000000054545454007e7e7e7e007777000000000000000071c71c0000000000014514500739ce036d800000000006318c000000249066660551fffffe07ff8fff1fe7f9e000000000000000db6d80000000000aaa00fff00fc00000000003738000000000a28a00dce036c000000166000002482cc0a8fff03f1fe3f3e700000000007f8000000002aa00ff00f8000007800002a03c1c000006600005066051fe07c78e7980000000fc000000700fc0380000e000181c18003002309f81c71997fffffffffffffffffffffffffffffffffffff492028492028492028000000a28a004b04b04b0db0000484484484000920a8a8a8a8005c5c5cfc00eeee0428428428000a806186380111111002828a28a006319c06db028282800c0c63180222044920cccc0aa175d7fc0fff0dbe3fcff3c92490000145140092db0002480124155400afe01f82485000540267002488014145140099c06d82280302cc01204490598150afe07e17c7e7ce5000a28a003f000500490554007e01f040a807010505403838300c0cc0108a0cc0a0fc0f871cf301451401f8000920e01f80701501c028303830606044613f038e3325d75fffff6dffffff57ffd7ffff3ffbffffffe000000000000000000000000000000decdecdedb61b60000000000000001f5f5f55150bebebff9f9fffdc000000000000000f3cf71c000000000075d75450f7bf9cffec0000000001ef7b1800000db49fff99fd2ebafffffffdb7fffffffc000000000000001b7b6db000000003faaa15fff3fe00000000006fe3800000003aea8a1bf9cff60000007f8c0000da4ff33e95fffffaffffffe00000000007fb60000000faaa0fff3fc00000fc0000ea87e7c00001f8c001c9f99d1ffffefffff00000003fdb00001ea3ffcfc0003f000747e7800f00cf37fffffffebaebffffedbfffffeafffaffffe7ff7fffffff0c00030c00030c0000000000000000000000000000003603603600000003c3c3c000000000000003330030030030000000000000000c0c0c00000c30c00000000012403a3a3a00003def00199801b603ffc03f0000000036c00000a83f0e61860000000000000000001b6000007e00000000701860000000000001860000061800000001201ba0000fc00d801b01f807800001c000141c33c00000000000003c00001e00000006030000000c0018000083c0003c00c0303c03000030004309fd145007fb61e483d47ff9fbd407e3a0e8fcf781e319e6ffffffffc0000036c0002a3f38003800a398030132ffff8a02490a024900000024901424901406906937b2582581091090002422421d1d7d54540a8aafae2e3bff70890890002142141453cc302424008889d75d51414af633ffb0909001414295ec60881136d22afe67f428abaebb7ff25b7ffafff1400124804920280da592c080904843eaa81575c7f850010a10a03d8605004444ebaa280f633fd88050507e304113690fccfa1575dfe36ffdff82202490140ba580241213eaa8175cff082141b02113aa0d9f014147e3022727e6742ebff9bfffc04920285d2c02427a85d73f04286c089d0d9e0a3c133ccbaffb7ff8a2aebb7f92dffaff8abbe37fbf8bfcffebf7fc30000c30000c30000000000000000624624000900900d80d80d800000003030f000004a4a00a0a044c00c00c00c000000005140208303030000030c300005281084900e8e8e8000052bc00666006d8055f00fc12480a284b009092a05c39861800000000000c0904806d8000007800085140c061800000003041061800001860000c1084806e80000f0036006c01e01e08514301125030cf00000000028900f0000078000514180c00004830006002420f0000f00300c0f00c0a28c0490c27f451400ba587920f50bae7ef500d8e83a1b3de078c679975ff6fff4920284b0484a85ce428611286628c24c97efe0000000000000000000000000000001b61b6decdecdec0000000000000007e7ff5f5f42a2abebebeefffe000000000000000596f3cf00000000007fff5d7452bdeffffe0000000000b5fbde00000ff6cabfffff8a2aebaedffc96dffebffc00000000000000036de6f600000000ffbe855d7dff00000000000f79e00000003febae83deffff0000001fef0000fb63ffffc55d77f8dbff7fe00000000002edec000000ffbe85d7ffe000006f0000fba37fe00001fef001edffff8baffe6ffff0000000176f60001fe975ffe0001bc007d37fc00fc0effaebfedffe28abaedfe4b7febfe2aef8dfefe2ff3ffafdfffc30c3fc30c30c00030c00030c0000000000000000003edbedb603603600fcffc3c3c00000000001df333cc3cc30030030000000000f6f6c0c0c0fffc30c0000001fc93ebeba3a3a16bf7bddd999fed957fffff00000001bdb0000fa97ffff861860061800000000001f6d86c01fe78000003d9fe0180180000001fe060607f861800001e49fae8e83fdef999f6c7ffff80000f6001d4ffff3030c000000003f61b01fe7800007b3c300000f181e6000d3fa3a3fdef33dbffff0003d806bffff5d5142ededf693fd2ebffff5437be4fa6fffd1fb9dff5d7fdbffc000001bd8003e97fc001e00e9fc03c1bf5fbffe00007e0000000000000000000000700700000000000700700000000000000000000060600000000000079879800000000069a00001edec000001ffe00006b40003f0058580000000000003b8003f000000078186000000000d801e00018fc0000000000000e0000003800000000000c0000003f00000000380003f000000fc0000e00038038000000001c003800000c0c00000180300047e60618000744807ec3603fcf0e8a0f678600641e303cc321a7f4747fbde67b7ffffd147b64d7fe8c30000000036c06f0000364c000058160014fa3f73bfe001b015fe180000006c0780066000181802747b37e06170051450000001404921404921404920000db0d20d20d2049000212212212003f3a3a3a00151515150777704500011211211200b28a2824004848480ffaeba014a528fff050012121202d4a5081110fb6055553fc01451450db60924ff155e00a00a024280924030d0690208442419c7408a2a5b80220890890294500242425ff5d740a52fff810484855281117db0aabfe08a296c24ff95f0104140492050d202110919c740a2ab7041121281097dd097f01212552822f6555fc1455b13f57802809242869021267428ab702244a04be897e092a172bc515b27d70051450db0493f1570452c27f2f0558f5c5677fe1861fe18618600018600018600001b6000c48c48c49f6df6db01b01b00007e6060602a009494940e889e61e61801801800580a28a7b7b60606001fe186050294a1e49f5f5d1d1d005a94aeeccc1f6c0aaaa7f8a0249241a488491d42abffc30c30030c000030c4624fb6c3600330c044928a4ff00c00c000a514ff030303fc30c0294af24fd74740aa57cccfb61557fc449229092ea2bff98186000024c49fb0d80330c0492949e18004a78c0f302569fd1d0aa5799ecaabf8924a44b4afffaea8a050d2fb48ce85156ffaa095f27d12ffe855ce578a2b64fae2809241a4424742ae224509745e24a2cb8aceff00003f00000000000000000000003803800000000003803800000000000fc030303030300000001c2223cc3cc00000000034d00000f6f600000003f000035a00003802c2c000000160a529dc000380142aa8c0c30000018926c003012a47e000000000000070000001c0000001986060000291f800000001c0001f8000007e000070001c01c000002a94e001c005556060000a4c0180aa3f3030c0003a2403f61b0066187450293c300320f181e6190d3fa3a154af33d9557fe8a14b2695f461800024c49b60118249492600252c0b04aa7d0ab9caf492492a5f0c0001893600c12930014c0c153a15997492980000000000000000000000000000000006d86d86d86d800000000000000001f9f9f9f800a8a8a8a83bbb80000000000000000596596000000000007fffff80a52947ff8000000000016b5ac000007ff82aaa9fe00a28a286db04927f8aaf0000000000000000186c36c00000000cf3f045152dc000000000014b2c0000000ffffff05297ffc0000002ad60003ffc555ff04514b6127fcaf80000000000286d8000000cf3f05155b800000960003ffc4bf800002ad6007faaafe0a2ad89fabc00000001436c00033f1455b800025801fe4bf001583d5e28ad93eb8028a286d8249f8ab8229613f9782ac7ae2b3bffffffff0c30ff0c30ff0c30ff0c30000000000000000ffffb6fb6fb6fb6003f3f3f3f000000000007777ffff30f30f30f3000000003ffdbdbdbd80ffffff0000000ffffffafafafa02d6b5ff7770fff055553fc00000000db60000ff155ffff87f861fe186000000007fbedf6c19e7e000005bffe6798798000007fedededfffffe00007ffffbebe855aff777ff8aabfe000016c007f95fffccff0c3000000ffb7db19e7e0000b7fcf30003f7b7ff803fffafa55afeeff555fc0005b01f57ffff5d74286dffb667e28ab7ff744bfdbfc97ffd2bf7abc515b27d70000000db0003f1570002c03f2f005875c5677fffffff80001f80001f80001f80001fffc01c01c01c01fffc01c01c01c000000000001ff8181818000001fffe61e61e61e61fe9a69a7ffb7b7b7b01fffffffd6b5a1fffff61616160000000feeee1ffe000007fff8618600003edb1fe003fffc0fc003f00003f1c0e00fc70380000003cc30000ffccf30f30fad34ffdbdbdbffffffeb5affff6585800007eeefff0003ffcc30007b6ff01fff99fe1861f5e49ff6fb633cffeba96ff9e61da7ef6fffed7fff5f4ab5fddfeaabffd74b7dbeafebfc30c00000ff6ccfc0006fbcc001fb7f807ffa57ef578003607affe1860001f6c7e00fe6007b7e0ff4beeb80c6ffffffc000000000000000000000003ffc000000000003ffc000000000003fc00000003fc00000003c0003ffc000000000003f000000ff0000000000000003e000000003fc00000003e00001e00000003c000000fc00000380070000030007ff81f8007e00007e381c01f8e07007986079860691ff99e61e61f5a69ffb7b7b7ffffffd6b5fffecb0b0ea94fdddfffd557ff9861a4f6dffabf3c03f00002c3803381c0000005860003f3cc3b4fdedfffdafeac2c0000fbbfc003fb0c003b7c0f87e000061c013800006180037986d3f6ffdafd6003de07c30036f0ff0000380380003003cc34f6ff5ec01dc3c06cffffffff86187f86187f86187f861800006d86d86d86dffffdb7db7db7db0000000000000a8a8a8a800007fff9879879879800596597ffedededec000000000a52940007ffd7d7d7d0000003fbbb80000000000000a28a280000492000000fffc3fc30ff0c300186c36ffdf6fb60000004515003ff33cc3cc014b2fff6f6f600000005294003fdf5f40001fbb800000000045140012400007fe67f86180286dffdbed800000515007e798097fbd80004a07fd7d0001f700000000a280090003fffaeba00003fdb000000007fba007ec00000fe8078000000000000028a280002480000022801200002804000000fffffffc0000fc0000fc0000fc0000fffe00e00e00e00fffe00e00e00e00003f3f3f3fffc0c0c0c007777ffff30f30f30f30ff4d34d3ffdbdbdbd80000000feb5ad0000ffb0b0b0b002d6b5ff777000005555003fc30c300db7f6d8001541ffe07e001f80001f8e07007e381c0019e7fe61805bffe67987987d69a7fededec000001f5ad0007b2c2c055aff770000aaa01e61816fdb00150ffccff0c30faf24ffb7db00001f5d400fcf30ed3f7b0007680ffafa0003ee0000003eba00ec00075fe1860286dffb600028a80de604bfd800941fd00f000051402400ff0c300dbfb600150f302fd8028fa070005041fffffe000000000000000000000001ffe000000000001ffe000000000001fe00000001fe00000001e0001ffe000000000001f8000007f8000000001fffffff000001ffffe00000001f00000f00001fffe00007ffe000001c0038001ff803fffc0fc003f00003f1c0e00fc703803cc303cc30348ffccf30f30fad34ffdbdbd8000003eb5a000f65858754a7eee000eaa803cc30d27b600d419e01f8000161c019c0e0033cfec3016ff9e61da7ef6000ed0156160ab5fdc00aaa05860b7d80a8c3f000030e009c00cff0c06fbcc369fb006d02b057e05461837b029f80001c01c007f80fe61a7b01a160be0a60f0bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000003fffffffffc00003ffffffffffffffffffffffffffffffff00000003fffffe0003fffffffffc000001ffffe00000000000fffffffc0007fff0000007fffffffffffffffffffffffffffff800007ffff801ffffffffffffffffffffff8000007fffe001ffffff0000fffe000000007fffe00ffe00003ffffffffffffffffffffe00007fff803ffffffffffe001ff03ffffc000ffc000000fffc03f8001fffffff80001fffc00000003fff803ff000007fe03e000000000003fffffc003ffc00003ffc0ff0003fc1e0000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000007fffffc0007ffffffffffffffffffffc0007ffff801ffffffffffffffe007fe0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000ffffc003fffffffffffffc003fff00fffffffffc03f87ffffffffffffffffffffc0000ffff007ffffffffffc003fe07ffff8001ff8000001fff807f0003fffffffffffffff800fffc07fffffffe01fe0ffc07c001ffe07e007fffffffffff807f87fffffe07c7f83c01f8e0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000001ffff8007fffffffffffff8007ffe01fffffffff807f0fffffffffffffffffffffffffffffffffffffffffff8007fc0fffffffffff00fff03ffffffe0fc7fffffffffffffffffffffffffffffffc03fc1fffff87e3fffffc3cfffffffffffffffffffffffc0f8ffff8f3ffcdfffffffffffffffffffffffffffffe000000000000001ffffffffffffffe0000000000000000000000001ffffffffffffffe00000007fffffffff800000000000000001fffffffffe000000fffff000000000000000000000000000000003ffffffffffffffc0000000fffffffc000000000000ffffffffff00000fffffffc0000000000000ffffff80007fff00000000000000000000001fffffffffe00001ffffff00000000001ffffe007fff0000001ffffe0007fe00000000000000000fffffffc0000fffe00000001fffc01ff800003ff01f0000000000000000000000000000000000000000000000000030c3fc30c3fc30c3fc30c3ffffffff6c36c36c36c0001b7db7db7db7fffea2a2a2a0000000000000000000fc0fc0fc0fffff8e38e005f5f5f5fffa28a28000000000000fcfcfcffff18c600eeeff24800000000000000000000000000000061861861ffffffedb6c000db6dfffd550000000000181e07ffffb9c00bafafffd1450000000000cf3fffb3006eff240000000000000000000000003fffffffc0015b7fff5500000000003fffc057ff5000000cffff3005fe8000000000000000007ffffffe0003fff800000007fff00ffc00001ff81f000000000000000000000000000000000000000000000000006187f86187f86187f86187fffffff80000000000000036fb6fb6fb6ffff80000000007e7e7e7e007777001f81f81f81ffff80000000bebebebffe0000000739ce036d81f9f9f9fff8000001dddfc00066660551fffffe07ff8fff1fe7f9e0c30c30c3ffffff00000001b6dbfff00000fff00fc0303c0ffffc0000175f5fff000000dce036c19e7ffe0000ddfc002cc0a8fff03f1fe3f3e700007fffff800002b6fffc0000ff00f8007ff800affc003c1c19fff8000bf8066051fe07c78e7980ffffff000007ff800fc0380fff001fe01c183fc03c309f81c71997fffffffffffffffffffffffffffffffffffff000000000000000000000000000000db0db0db0db00006d86d86d86d80000000000000fcfcfcfc0000000000000000000000e38e380161616160000000000e739c000003f3f3f3f000000003bbb8000000000003fffffc00001ffe0000000000000000000001b6db00036db600000001ffe000000000000006e70028b0b000000001b9c000033cfc000001bb8000000001ffe0003fc000000000000000ff00056d80000001fe000000000f01580000780033f000001700000003fc000f000001fffffe00000fff000000001ffe003fc000007f807800000000000ffffff000fff00000fff03fc000ff0780000000001860001860001861861fe1861fe48c48c48c001b60036036036dbedbea4a4a40150181819f800445c000600600607e07e30c301c0d8d8dafafa4924050c6338049600606067e7e631818333774909999815406187f8049e1b7c2b9fe7800000c30c30c3fc9200db00036db7d502a00fc0070000003f03f23038146d7d7d2480a133804b0001f9fa60c1377484b302a00fc01c2f85cf9c00001861fe01b600db6df502a0fc00e00007e1c0b5f428703007e7e60c0ee8998141f8070e19e60030c3fc0db00dbe2a3f00e000fc702f9470603f3074c27e071c6641861fe49edbeafffe07e3afaffe7e777fffffe1840521840521840500000014514012c12c12c36c0001261261261b600000000000000303033f003330020520520500015018618e005858585800000000018c67012400acacacfc00000000eeee0000000000000c30ff036c036f8a80000430c2000028a28024b6c000926d8000000001f807010c0a000a8099c00a2c2c00000000267012008a3f0000006ee00000000001f81c05f1400028001451400fc0015b600000001f8060201501c05600000e080cfc000005c00000003f0301c40000575d7f800003ffc0000000055f800ff000001fe01e00000000000030c3ff6c1b7ea00000ff85fa000ff0f00000000006180006180006186187f86187f80000000000000000d80d80db6fb6f8000000000078787fe7e199f700180180181f81f80000000363636bebe00000003defe71b7b0181819f9f8000000ccddc0007ffe67f41861fff927f6dfeafffff0000030c30c30ff0000000000db6df0000003ffc1f800000fc0fc0000051b5f5f0000006fe71bd8007e7e00004ddc003fccfa03ffc7ebfd7fff800006187f80000036db7c00003ffc3f0001f8002d7c001f8f01f9f80003b807e6747ff9fbf7ffc00c30ff0000036f800fff3f003f000be01f9e0fc01c3cdffffffff86187f927b6fabfff81f8ebebff9f9ddffffff0000000000000000000000000000006f66f66f6db0db0d9bd9bd9b6d86d8f0f0f000000f0f0ffcfc0000000000000000000079e7b8e36f6f6d61630c300007bdfce0000ebebeb3f3ff7bc007ffbbed80fff00fc030c3fff0000dbfc00fc38000000000000000dbdb6d86d9b6db1f800007ff800000000000037f1c6bb6b0b1860000dfce0006e8fcfff003fbbec07e01e007ff8017f8070c00000000003fdb0f6db6c780007ff800000007e35ac6003f00f3f3ff00377c0f00c0fff007e0c27f5d75fffed87ffff51ffe7ef57ff8fffa3f3dfff8fe79bffffffff0c30ff0006df00fce03f017c0e63f038cbfffe28a00028a00028a000000000000000d80d80d80000000000000000000001e1e1e000000000000001998002a82a82a8000000f3cf0000d8d8d800000000000f7bc0000000000000001ef7800333000001ffe000000000001b601b60001f800514500000000001b60000000000003f0000000038014550000006f000146c0000000001bc000000000007e001300000fc00000000e02c000e000aaaa28a007fb600db6d800000fff0002aa80fc0b580007e0007e7e0000ee0000001ffe00fc00000000003fdb00db0003ffc000003f02c007e003f0070007ff81f800000001b60db001f80001c2c01c07e07007e38000000000000000030c00030c00030c02402400091891800000006c06c06c141401494800003c303000c8800000000c00c00c104018600001b1b1b14501248007b18034800000c0c0c21018c00666484803f303a0000c30c02480db0543f38000000018000618009048c000180d80a290018602400000060060030c00d8d8d8a024907b181a400030300c606664247e61d00186091b62afdc000000030c009180060360a2901860480000c0606362246c2800c0c0c60cc4bf33a030c24d97fe00000618048c006c290618480018181b126c50061865e60c325b5fc00030c02406c143cc00c11b15ec0c267f0cb794043094043080000043080a43080a06906937b2582580c90c96cda4c24c181878000000000786061986611091080040a40a1453cc31a5a5b6b0b18618000000f631b122525759595a95e003bbddf6c0007800600001861923601b6a506042800218408610140da592c06c934983c0000030c1b0a0020520503d8635db5858c300000f6318907456567801fddf600f00300030c6c36d2982044043080a0ba587a4d263c000030c361040a1b1ad63000d8a79595f801bbe0780600619b1b5611728aaeb5d2c3edffa80c30932ab6c7ffd0d8afafc7f3cc1864b6bf80006192300da90610018c369310198d64196f1450001450001450000000000000006c06c06c0000000c09c090002402403030f00000858500505044c0015415415400000079e7800048486c00000000000529e000000a1a100141452bc0011180000000f00f0218405144b009300000c3028a280000000000db000006009048078001028a0c00a2a800000378000a360000000000de000006005050f0009800001e0181028a301600030805555145003fdb0049a4c00000575800155407e05ac0003f0002b2b0000770000000aeb007e000510c2028ba5804980001866c9028d816001b2815803800030f66e808610144b0498000cc81461600642b038003ce0000000000000000186000186000186000000000000000000000036036036000000000000001e1e1e00666000000006006006000000000000d8d8d80000000003def01b6000006060600000000333000001ffe1f80006186012406d82a1f9c00000000c00030c00000000000c06c0000000c3c13000000300300000006c6c6c0000003def0db000181800003330003ffcfc00c3048db157ee00000001860000000301b000000c3c260000600031b00037960060600006601ffff8186126cbff0000030c0000003600030f26000c000d8037ac030030ff86192dafe0001860120360a1e600608d8af606133f865bc00000000000000000000000000000036c36dbd9bd9bd86d86db66f66f66cfcffc3c3c000003c3c3c00000000000000000000b2de79ef6f6dbdbdbfffc30c0007bde0001292bafafad6bf7bdddffffed803ffc3f0000c30c00000db0003f380000000000000006dbcdec36d9ecd9fe780018780000000000001ef3dfedededff861807bde0003aebeb3fdefffff6c7ff9f80186001b600fdc00000000005dbdbf67b37fe78018780000000def7b7e606f03fafaffdefffdbffff030c00d83feb945575aededf6fffd061e4d955b7bfffa6f5fd7fbfdff0c325b5fc00030c00006c003cc00c01b01ec0c063f0cb7fe28a2fe28a28a28000a28000a280076df6db603603600000000000000001f9ff8787800000000003be667bafba8aa0aa0aa7ffbcf3dedec363637ffe00006b4f7bff0000000000002d7ef7bb8ccff00007ff800000000037b6d9b7e007e0fc5145140145000edb61b0000000003fcf0000007b3f154550553bde7bf1b1b1bfc0000ef7bf8000000007fbdcccf800fff0000001edb6f01f87eeaebaa8a7fffb7ecf66ffcf0ebaff67aeaa7fdef6fcc3ffa7f5f5ffbdfffb7ffffd75fb7fd7fc00000005dbdb6cdef00c3c000006f5b760de0faff7fbfe1860361f80000037b6cdf80780003db783c75fbf7e18670051450051450000000000000000000db0db0000000000490490000000003f3f0000001515000000770000450450000000002cb000000000000003ffc00000000007e0005050000005ac000000007e0000000f0051400006c000003c0003000a28a28028a0001b6c360024904807f9e02a8a0f6002a8aa0aa07bcf003636360000001ef78000145050ff781998001ffe002a8a3d86d803f00110145000146c00000007f9e00001ec0515437818d8001bc000000ff783300fff00000f6360fc0028a000a3600000de00006c02a8de06c01bc0007e187e000366c3c1450006c0000f000c154786c07800f18f00ccc0145140000005010c25010c25010c20001b61a41a41a400036c324324324007e6060600000000000006661140004424424420165145007b69696901fe186000000001b6009494949405a94a0eeee1f6c000000000000000012400002a0000028028084a02184061a0d2030c8648330c0000001300882212210528aff4b4b4bfc30c000000db0925250aa57eeefb60000000000048001500004105010c20a1a4632192330c000002610442257ad2f300016a9494aa57ddec000000001200a0014028a2850d2636cce800000422895fb7d00014a55ee000000000000000000120000a0000000800a0000102000003f14517f14514514000514000514003b6fb6db01b01b006d800302702702400fcc0c0c0a8021616141d113dd7dd4550550553ffde79e00f612121203f000001a5294380128028686840b52941c4443800000003f280861843490c92300003fe28a28a00a280076db0d8030c0e0486618110c2949f8aa2a82a9def3df8909097e000075295c0028a1a1154ae445c000001f910c252d258001ff7575d5453fffd8c6432466182515293d7553fef5a5e61dad15292954afbbd800004a294bb680091404308a1a486491800004d11092ad2b0005a94abdc00000240500a02184348648c000c884ad2c00d295d8000840028a28028a280000000000000000006d86d8000000000248248000000001f9f8000000a8a8000003b80002282280000000016580001ec0012121207e0000680529470002828000002d6000380444700502aa98028a00003600c0926042a80051451401450000db61b0012482403fcf0154507b001545505503de7801212120000000a5280000a28287fbc0888000aaa0015451ec248015000880a28000a3606607024cc30a18552028aa1bc0848000940550d0aa9411000007f430a912001c014500051b02604a308615201546f02400940a8550800f0c2924018a28003606049842a0aa3c2402850a88070a410000000000000000000000000000000000db0db0db0db0001b61b61b61b6003f3f3f3f00000000000000000000000000000000b2cb2c03dbdbdbd80ffffff0000000000004a4a4a4a02d6b5877770fff00000000000000000000000000000000000000000000030d86d8186c36c19e7e0000000000000000002965ffedededfffffe0000000049292855aff777ff800000000000000000000000000000050db31b0db19e7e0000000000012ff7b7ff800054a4a55afeeff0000000000000000a014514286db1b667e0000021144bfdbfc000a52bf78000000000000000000000000000000000000000000000001fffffff8a28bf8a28bf8a28bf8a28bfffdb7db7db7db6000000000000000007e7e7e7e00000000000eeeffffeebeebeebeebfffffff807b7b7b7b01fffffe0d6b5a1ffe000000000005ad6b0eeee1ffe0000000000000001b6c6db1fe0003ffc5fc517f14517f7dbedb0000000033cfc00000b7ffddf75f75fffffffdbdbdbffffffeb5afff0000000ab5feeefff00000000002dfb6ff001ffbbfebaebffffe6361b633cfd28a96ffbeebfffef6fffed7ea9494ab5fddfe00002514b7dbe000000000050db636ccfc00000000097fb7f80014a57ef000000000000000001b636c7e0000005fb7e0094bee000003fffffc014514014514014514014517ffc36c36c36c36fffc124124124127fcfcfcfcfffc54545457ddddfffc114114114117f2cb2cb000000000003fffffc0000003ffffc14141417eb5ad6000003ffc00000fffc514517b6d80003fc007fff8bf8a2fe28a2fefb7db7f9e4f24ffffffbaeafffffbbeebeebfffffffb7b7b7ffffffd6b5fffedb5b5fffffdddfffd557ffbaebfff6dffabf3c47f14516d7b6c000000679f80002dff7dd7fffdedfffdafc0000156bfbbfc000000016fb7c0187e28a2ebdb600019f8000df7baffff6ffdaf800afde000006f6f03f14517b6c000fc01fdd7ff6ff5c017dc001ec0000000028a28028a28028a28028a280006d86d86d86d800024824824824801f9f9f9f800a8a8a8a83bbb80002282282282280596596001212121207fffff80a52947ff8002828282816b5ac044447ff82aaa9fe00a28a286db04927f8aaf0001401450051450186c36c02090490cf3f045152dc004411411414b2c0000000ffffff00003ffc020a0a2ad60003ffc000ff04514b6003fc0780088028a28286d8024124cf3f05155b808228960003ffc01f80282aad6007f8007e0a2ad80f81c00051451436c024b3f1455b804525801fe01f015583c0e28ad81e18028a286d8249f8ab8229601f8382ac3862b19fffffffc5145fc5145fc5145fc5145fffedbedbedbedb0001b61b61b61b60000000000002a2a2a2a00000ffff75f75f75f75fffffffc000000000000000000000000000004a4a4a4a00000000000000000000000028a28a00000000000001ffe2fe28bf8a28bfbedf6d8186c36c0000011454007feefbafbafffff8000000000000000000000492928000000000000000011450000000000ffddff5d75fffff00000000000000000fdf75ffc000000000000000000000000000000000000000a0145140000000000000000211400000000000000000000000000000a28a0000000000008a000000000000000001fffffe00a28a00a28a00a28a00a28bffe1b61b61b61b7ffe092092092093fe7e7e7e7ffe2a2a2a2beeeefffe08a08a08a08bf965965807b7b7b7b000000000d6b5a0001fe0a0a0a0bf5ad6b0eeee000015554007e28a28bdb6c6db0005503ffc5fc517f14517f7dbedbfcf27927fffffdd757ffffddf75f75fffff000000000000000000000f6dadaffff8000000000003dd75ff800000019e23f8a28b6bdb66361b60000128a801fbeebff80000000000a949400000000000025140000000c3f145175edb636c000a2a01bdd7fe000000014a000000145000001f8a28bdb636c00541eebf8000009400001400000000001451401451401451401451400036c36c36c36c00012412412412400fcfcfcfc00545454541dddc00011411411411402cb2cb000909090903fffffc05294a3ffc00141414140b5ad6022223ffc15554ff0051451436d82493fc5578000a00a28028a280c361b601048248679f8228a96e002208a08a0a597ffb7b7b0000007d6b4000010505156bfddc001d55000228a5bf6c01a8000440145141436c012092679f828aadc041144bfdec001da000141556bfb802aa8005156fb02a000028a28a1b601259f8a2adc02292ff600da000aafc1501456f60a001451436c124fc55c114bf60340157c2815e27ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000007fffffffffffffffc0000000000000001fffffffffff0000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000003fffffffffe000000000000ffffffe00000007ffffffffffffff800000000000000007ffffffe000000000000000000000000000000000000003fffffffffffc000000000007fffff80000000000000000000000007ffffffff800000007fffe0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000007fffffffffc000000000001ffffffc0000000fffffffffffffffffffffffffffffffffffffffc0000000000ffffffffc000000003fffff000007fffffffffffffffffffffffffffff00000001ffff00003ffff0000fffffffffffffffffffffc00000fff8003fe01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000001fffffffffffffffffffffffffffffffffffffffe0000000001ffffffffffffffffffffffffe00000000000000000000000000003ffffffffffffffffffffffffffffffffffc0000000ffffffffffffffffffffffffffffc0000000fffffffffffffffff00000000000000000001fffffffffffffffffffffffffc000001ffffffffffffff0001ffffffffffffe000000000000000ffffffffffffffffffc00001ffffffffff8003ffffff0000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000003ffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffe00000000000000000001ffffffffffffffe0000000000000000000000000000000000000000000000000000000003ffffffffffffffc00000000000000003fffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f80001f80001f80001fffffff803803803803fff803803803803fff81818181fffe7e7e7e007777001f81f81f81ffff8e38e3fe0e0e0e0ffe186187ff39ce036d81f9f9f9fff9ce73fddddfdb6fe6660550000000000000000000000000000000ffffff00003ffc0000fff000fffff00fc0303c0ffffc8c7fc30707ff0c30ffdce036c19e7ffe99feddfdb7ecc0a80000000000000000007fffff807ff8003ffc00ffff00f8007ff87e03fc0ffc1c19fff99febfafe6050000000000000ffffff03ffc7ff8fffc0380fff1f9fe7fc183fcfbdf080000000000000000000000000000000000000000000000a28a3fa28a3fa28a3fa28a3fffffffdb7db7db7db7fff6d86d86d86d80005454545400000000000000000abfabfabfabfffffffffffd616161600145145000000000000000000000000000000000000000000000000000000000000000001451451451ffffffb6db7ffb6db6000aaa0000000005757d5fffffffffa8b0b000a28a0000000000000000000000000000000000000000000000aaaafffffffffff56d8002aa00000000aafffffd5802a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e00007e00007e00007ffffffe00e00e00e00fffe00e00e00e00fffe06060607fe00000000000000007e07e07e07fffe38e38ff83838383ff861861fe00000000007e7e7e7ffe739cff7777f6dbe00000007fffff81ffe3ffc7f9fe78000000003fffffc0000fff00003ffc003fc00000000c0f03ffff231ff0c1c1ffc30c3fc0000000679fffa67fb77f6df000003ffc0fc7f8fcf9c0001fffffe01ffe000fff003fc00000001ffe1f80ff03f000067ffe67fafebe00007f81f1e39e603fffffc0fff1ffe3fc000003ffc7e7f9f8000ff3ef7007e071c665fffffffffffffffffffffffffffffffffffffe8a28fe8a28fe8a28fe8a28ffffffff6df6df6df6dfffc0000000000000000000000003f3f3f3f003bbb82afeafeafeaffffffffffff0000000000000000039ce701b6c0fcfcfcfc00e739c0eeee0db600000000ffffff03ffc7ff8ff00005145145147fffffedb6dffe0000000000007ff807e15d5f57ffffffffe00000000000006e701b60cf3f004ce06ee0db0000007ff81f8ff1f8002aaabffffffffffc00000000007f807c2abfffff0000001e0e0cfc00ce05c1600000ff03e3c700007fffff81ffe3ffc7f8000007ff8fcff3f0001fe7dee00000000003fffffffffffffc003fffffffc03ffffc0000000000000000000000000000000000000000000000000036c36c36c36c0002a2a2a2a007e7e7e7e007777001f81f81f81f8000e38e3800000000000000000000000000001f9f9f9f801ce73800000000000000001fffffe07ff8000000000000000000000000000000001b6db00055500fff00fc0303c0fc0008c7000000000000000000000019e7e0099c0000000000000fff03f0000000000007fffff807ff80000000000000000007ff87e0000000000000000000000000000000000000000ffffff03ffc000000000000fff1f80000000000000000000000007ffffffff800000007fffe000000000000000000000000000000000000003f00003f000000000007007000000000007007000000030303030300fc1110e00000000003f03f0000071c0000001c1c00000c318c60e12460000003f3f0000738003b801b3330c5480000fc0007000e00c030400000000000007e00000038000000e00006001f807000001f81f800e380000e0e000186460e123000fcfc039c03b80da618a407e00e01c060c2000000003f000070000038000601f80e0003f01c003801870603f3f039c771b30c48fc03870c310000007e0003800700607e0e007e0701c0c70c1f873998bf038e33200003f0070070303103f1c1c3193f3bb37fffe00145000145000145145147f45147e06c06c06db6fb6f207207206000db143434200a8181819f800445c055055055157f57ef3cf7ffc1c1c1802c430c2028c6338049605050507e006318e0444704930000000000001f8000e001c019f8700000a28a28a28fc01b6db792001b62a01500fc007028aaabfabf6ffff860c016218405133804b0451f80267024704980000000fc01c0380ce18155545147e7fb6f4006d8a0150fc00e05557effc058814703067e006702e0b000001f8070e1984028a28fc0db7124e2ac000002afc7e53958000ff3ef70000000000000007e00e00e07f9c07e38387cc7e777900000c3000cc3000cc3000c00000030c301205205204000921261261261b600015151515002b2b2b3f003bbb800f00f00f00fc00061861c00000000000000000000000000000a0a0a0fc00c631c06660049000000000a28a3f036dc36c054000018618000006186024800490926d8002aa8055f807e0181e07e000463800000000000000000000008a3f004ce026004800000055f81f8580a00000003cf3cfc036dc0000000000000000003ffc3f000000000000000000000000000000000000000051451f81b6e1b602a00000055f8fc58140000000000000000000028a28ff6ddb6150002afff585000000000000000000000000000000000001f80001f800000000003803800000000003803800000018180000000000000000000000001f81f8000038e0000000e0e000006180000000000000001f9f800039c001dc00d8000000000007ff803f007e0781e300000000000003f0000001c0000007000030000000000000fc0fc0071c00007070000c300000000007e7e01ce01dc06c0000003ffc7e0fc3c79800000001f80003800001c00030000000001f80e001c00c00001f9f81ce3b8d800007ff9fbf79ec000003f0001c00380300000003f0380e060000fc39cc01ffffffff80001f8038038181881f8e0e18c9f9dd9bffff000a28000a28000a28a28a3fa28a3f036036036db7db700000000000000000000000000f0f0ffcfc333ee2a82a82a8abfabf79e7bffc000000000000000007bdfce36f6e8e8e83f3ff7bc73e663bed9bfff00fc00000fff007e00fc0f000000005145145147e00db6db800000000000007ff83f145555fd5fb7fff80000000000000dfce37b6e8fcfff39f63becdfe01e007ff8fc1f878000aaaa28a3f3fdb7000000000007ff87e2aabf7fc0000003f1ef3f3ff39f77dbf00c0fff3f7ef007f45147ffedbf927f57ffe7ef57fffe9faff3dfffffff9bffffffff00003f0070070300003f1c1c3003f3bb03fffe000000000000000000000000000000000000000000001b37b37b36db0db1ebebeaa8a95f5f5ff9f9fffdc7f87f87f807e07ef3cf0e38d8d8d80000a28a000f7bc006d81d1d1d07e7fef78e7000000001ffe01f851451fffb6fc000001f8700000000000000000000000db36db63f5552afff3fe3cff03f03f6f1c7146c0000514001bc006c0dd1f9ffe738000000fc03c2afffff80000e181fffe79e7e7fb6e0db6d805550fff0fc7fffeff8b581547e3c07e7e0738ee3600001ffe7efde00fe8a28fffdb70000003ffcfdeafffe00007e783f0e73007ffffff8145147fb6e00001f9d57ff8001cc7e77607ffe000030c00030c00030c00000000000002402402400000006c06c06c00000014141400003c3c3c0000ccc0000000000000000000000001b1b1b000014514001ef7800db000000000000000000666004903ffc03f00000000000036c0543f0e00000186186186000092490006db6c00aaa01ffe0fc000007e07e0038e000000000000000000000003f3f00e700000000000001ffe3f000000000000000000000001b6db00aaa1ffe1f8000fc07000000000000fcfc0e70000000003ffcfc000000000000000001b602a7ff9f801f81c000000007e1c0000ffffc0000000000001b6153f380fc7000000fce000ff8000000000000000051400051400051400000001b01b01b012012000481c8185050050d08000078606001910000001541541540003cf3c48480107065140430800f6300690000741414001e318031100c9007800600000000000000000001e3000000028000a28000180d80120903028a10030c04802a8aa0aa03de78a0083832808610f630348745050798c3110648f00300000000000007980050005140181b048240c28a1030c09051541bc420c884d8579414798da26978060000000001ec3000a280c0d881210a0c30932a86f24894d8afa3f73bcc0000000000000000000000018800000000c800001a0000c0030cc0030c00000030c00330c003812812000481481192192d9b4984983535f554542a2aafacac77fee3303303fc03c03c5147861848486c00005145000529e0036c00000e82828003c6366019ec0900f000c00028a28036d206e850c0980001860061800700482408d9269307aaa855758ff1e7f81e01e378c30a36000028a000de003600e8a0a0f31b019e049e006055143da0dc2b040ccfc30f3c2b936049a4c02aa857587e3fffc7f85ac0aa3f1e028280318441200000a283648a0006001450181b6903d42186126550dea0e85b141406210000000003f000a28036903a10c22a87a0e1622832200000e0001860001860001860000000000000120120120000000360360360000000a0a0a00001e1e1e000066600198198000006006514002089090d80000a28a000a53c006d809898000606a5002122300248155e01f81860018690252602a1587000000c30c30c30000492480036db60055500fff07e000003c03c00186000000000000000000000001e1e006300000000000000f3c1b0000000006606180062890209349805550aeb0fc0007803000000000000505006306612000014506c6ca0050c3000d44810930152bacfc00f00c00000000280c31005146cda80618006902930a959c0783000000506320519a00000000000000028a00028a00028a00000000d80d80d8000000000000000000000000000003c3c3c00ccc000000aa0aa0aa0001e79e000000000000000000007bde036c0003a3a3a000f7bc0199806d803ffc3f0000000000000000000000000000140005140000c06c0000000000000018782601545505501ef3c000000000000007bde1b63ae8e83fde199836c7ff9f80000000000000000280028a00c0d80000000000018784c28aa0de00000006f2ffa3a3fdef33dbffff0000000000018005140606c409085061e4d954379244a6f5fd1fb9dff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db0db6cdecdecd9f9ffafafa951557d7d7bbffff987981fe1fe1fe69a3cf3dedec363637ffe28a2eb4f7bff6d8000747474001ef7800000000007ff87e001451401b600000007e7000000000000000000000006db3d9b3fdf52abaf7fff3fcff0ff3bde7bf1b1b1bfc5145ef7bfb6c75d1d07fbc0000000fff3f2a8a1ec00001fbfe67e1879e75c9b7ecf66ffdf5ebafffffffe7fdef6fdd7fffff4747fbde67b7ffffd147b64d7fc3000a280c0d80000000c3c9b2a86f00000debfa3f73bfe0000000000051401b000000799543c0003df47b37e000000f3cf00f3cf0000c30000c30000c30db0db0090090091ff1ff01b01b01b3f3f0505053f3f0f0f0f7733300000000000000000000003dbd86c6c6fffc5145d69ef7fedb000000000000000077199fe49aafffffc00000000001b36fd5affe01e79e78679e1861b6cb648fff7fb67fbea7fffeff807f9fe1fe07bcf0036363600a28a1ef786d8fff3f0ff781998249ffe7e7f9e3d86d8abf7000000000000000fd9ecdffbebd75fff0f3fc37818d8229bcbfe8e8ff780000fffffa28f6000ff8000000000006d9bdeb5d7ff67f8de06c15bd7f47e007fe8a36003f000000000d9bf5aff3fc786c57be8f00fe8c0e00000000000000018600018600018600000001201201200000003603603600000a0a0a00001e1e1e00666000000006006006000082080000d8d8d8000a28a003def01b6000006060600042100333009201ffe1f80006186012406d82a1f9c00000000c00030c00010090000c06c0041400c3c13000000000000000006c6c6c0145143def0db000000000003330493ffcfc0000000db157ee00000001860001200301b004140c3c260000000031b04537960000000006613ffff8000006cbff0000030c0009003601430f260000000d82b7ac000031ff80000dafe0001860120360a1e600000d8af600033f801bc0c30c0000003000c33000c33000c3049000204a04a0480006d864864864800fcd4d4d400a8a8a8a81dddc003cc0cc0cc0cc00d1451400f612121203f145141a52943b6c00000000000000000199806d800000000000000000001240a80000180180066001860820502406190c90669a8451516ff998660661d4a29f8909097e28a2f5295db60000000000199836c00000000000024854000c3300c30c128490c64324669aa5152dff3cc3b4f5a5eebdafc0000000000000000000000000000000000000000409085000000000001244a00000000000000000000000000000009028000000024280000000000000079e78079e780006180006180006186d86d8048048048ff8ff80d80d80d9f9f8282829f9f878787bb999f980000660660666801451401ec24242407e28a2834a52876dd800262626500a52838888724855551ff8006186409219246a954f00f3cf3c33cf0c30db65b247ffbfdb3fdf53ffff7fc0330cc0cc02945001212120051450a52836c59616055280888124aaa3f330c1482485553e601e0018650c0918c8648cd354a2a5b861981280848114945800000001e67b000000000064d0021c0030c860490c923528a9ba3304a0240a94b000073800000049406001864090c91a95399828242a9800330000900000000000000000c30000c30000c300000000900900900000001b01b01b000005050500000f0f0f003330000000030030030000410400006c6c6c0005145001ef780db000003030300021080199804900fff0fc00030c30092036c150fce0000000060001860000804800060360020a0061e098019866066029450024242400a28a14a506d84d3130552811102495547e1986148490aaa700000000c30000900180d8020a061e13030cc128109022928b54c4c55282209aaafd30c52245ab800001860004801b00a1879321984a04815296a62a10d5cc312496b0000c300901b050f30cc28485534c511acc49a00000000000000000000000000000000000000000000000036c36c36c36c007e7e7e7e00545454540eeee001e61e61e61e60069a69a007b7b7b7b01fffffe0d6b5a1ffe0000000000000000000000000000000000000000000000000000000000000000000000000000030d86d833cfc228a8b7ffccf30f30fad34ffdbdbdbffffffeb5afff00000000000000000000000000000000000006198061860942486361b633cfd28a96ff9e61da7ef6fffed7e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc03cf3c03cf3c03cf3c03cf3fffc36c36c36c36fffc7fc7fc7fc7fffcfcfcfcfffcfcfcfcffddddc000000000000000000000000f6f6f6f603fffffc1ad6b43ffc00000000000000001dddc3ffc2aaa8ff000000000000db63fcaa7fff9ff9e7fe79e7fefb7db7ffffffffffffffffffffff99e61e61f5a69ffb7b7b7ffffffd6b5fffecb0b0ea94fdddfffd557ff9861a4f6dffabc000000000000000c6c36c679fa5152dff3cc3b4fdedfffdafc0000000000000000000000000000000000000000c6d99f9454df7986d3f6ffdaf8000000000000000000000000006d8fca9fcc34f6ff5c00000000000000000079e78079e78079e78079e780006d86d86d86d8000ff8ff8ff8ff801f9f9f9f801f9f9f9f83bbb8000678678678678059659601fffffffe07fffff83ffffc7ff8027a7a7a7816b5ac3fffc7ff87fff9fe01e79e786db1ffe7f9fef0003c03cf00f3cf0186c36c0e3f1ff0cf3f0cf3f2dc000000000000003ff6f6f6fffffffad6bffc0000000001fbbbfffaaaff0000001edbff5780198079e78286d98fc7fccf3f4f3f5b80000001fbdbfffb5f800000001f77fd557e0000076fd5c500f3cf1436d8ffb3f3cfdb8000007edffb5f00007beae00006df58079e786d8ff9f9fb80001edfeb8003bd600ddffffff00f3cf00f3cf00f3cf00f3cffff0db0db0db0dbfff1ff1ff1ff1ffff3f3f3f3fff3f3f3f3ff7777000f30f30f30f30034d34d000000000000000000000000000000b0b0b0b005294a000000000000000000c30c3012480000000001ffe7fe79ff9e79ffbedf6dffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000030cc030c304a1240000000000000000000000000000000000000000000000000000000000000001406186050920000000000000000000000000000000000000000000030c301240000000000000000000000000000000000001e79e01e79e01e79e01e79e0001b61b61b61b60003fe3fe3fe3fe007e7e7e7e007e7e7e7e0eeee00019e19e19e19e0165965807fffffff81fffffe0fffff1ffe009e9e9e9e05ad6b0ffff1ffe1fffe7f8079e79e1b6c7ff9fe7fbc000f00f3c03cf3c061b0db038fc7fc33cfc33cfcb7ffccf30f30fad34000000000000000000000f65858754a0000000000003cc30d200000000006601e79e0a1b663f1ff33cfd3cfd6ff9e61da000000000015616154a000000000586148000001403cf3c50db63fecfcf3f6fbcc36800000002b0a8000061848000001e79e1b63fe7e7efe61a00000161400061003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000001fffffffffffffffffffffffc0000000000000000000000000000003ffffffffffffffffc000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000003fffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc000000000003ffc000000000003ffc00000003fc00000003fc0003c000000000003ffc000003f00000000ff000000fc00003e001c00000003fc00003e0001e001c0003c03ffffff03ffc7ff8ff3fcf0000000007fffff80001ffe00007ff8007f8007f81e0000001ffe0007e000007f80001f8003e00e0000ff001f001e00e00781fff81f8ff1f9f380003fffffc03ffc001ffe007f807f83c03ffc3f01fe07e1f1c003fc01f03c1c03c3ff03e3c73cc07fffff81ffe3ffc7f81fe3c7ff8fcff3f1f39fe7dee7bfc0e38cc800000000000000000000000000000000000005145005145005145005145007fffffed86d86d86d87ffc904904904907ffd45454547ffe7e7e7e7ff7777d405405405407fff1c71c7f41414141ff451451ff39ce7f6db9f9f9f9f801ce7381dddc1b6c199982a8000000000000000000000a28a28a28ffffffdb6dbffe4924fffaaafffffffffe8a82a03fff738fe8a0a0ffa28a3fdce7f6dd9e7e0099c0ddc1b61330540000000000000055557ffffffffffd493ffeaaffffffffd57fffff53feafffff99f8019c0b82c198280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3cf00f3cf00f3cf00f3cf00ffffffdb0db0db0db0fffff8ff8ff8ff8ffffcfcfcfcfffcfcfcfcffeeeef03f03f03f03f0001c71c7001c1c1c1c0030c30c018c6301248000000000000000000000000000000000000000000000000000001e79e79e79ffffffb6db7ffffffffffffffffffffff860781f800118e0060e0e0018618046301240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffe000000000001ffe000000000001ffe00000001fe00000001fe0001e000000000001ffe000001f800000007f8000007e00001f000e00000001fe00001f0000f000e0001e018000000000000000000000000000003fffffc0000fff00003ffc003fc003fc0f0000000fff0003f000003fc0000fc001f00700007f800f800f007003c0c000000000000000001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e18000000000003fffffc0fff1ffe3fc0ff1e3ffc7e7f9f8f9cff3ef73d800000001fffffffffffffffffffffffffffffffffffffe8a28028a28028a28028a2803ffffff6c36c36c36c3ffe482482482483ffea2a2a2a3fff3f3f3f3ffbbbbea02a02a02a03fff8e38e3fa0a0a0a0ffa28a28ff9ce73fb6dc00000000000000000000000000000000ffffff03ffc7ff8ff3fcf5145145147fffffedb6dfff24927ffd557fffffffff4541501fffb9c7f450507fd1451fee73fb6e00000000000000000000007ff81f8ff1f9f3aaaabffffffffffea49fff557fffffffeabfffffa9ff57ffffc00000000000000000ff03e3c73cc07fffff81ffe3ffc7f81fe3c7ff8fcff3f1f39fe7dee7b000000003fffffffffffffffffffffffffffffffff000079e78079e78079e78079e7807fffffed86d86d86d87ffffc7fc7fc7fc7fffe7e7e7e7ffe7e7e7e7ff7777800000000000000000000000000000000000000000000000001f9f9f9f801ce7381dddc1b6c199982a9fffffe07ff8fff1fe7f9ef3cf3cf3cffffffdb6dbffffffffffffffffffffffc0000000000000000000000000000000000019e7e0099c0ddc1b6133054fff03f1fe3f3e700007fffff807ff8003ffc00ff00ff07807ff87e03fc0fc3e3800000000000000000000000000000ffffff03ffc7ff8ff03fc78fff1f9fe7e3e7000000000000000007ffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f03f03f03f0001c71c7001c1c1c1c0030c30c018c63012483f3f3f3f0039ce703bbb836d833330553fffffc0fff1ffe3fcff3c000000001fffffe00007ff80001ffe001fe001fe0780000000000000000000000000000000000000000000000000000000000000000000000000000ffffff00fff0007ff801fe01fe0f000000000000000000000000000000000000000000000001fffffe07ff8fff1fe07f8f0000000000000000000000000000000fffffffffffffffff000000000000000000000000000000000000001451401451400000000001b61b600000000012412400000015150000001f9f8001dc000000001501500000071c00000050500000145000039c006d818180007f8c6007888079207998075080001f8000e001c01806080000a28a28a280001b6db0004924800aaa00fff07e0000a80a8000e38000282800028a0039c03698001fd803c807903b00e840fc01c0380c18415554514007fb601249200aaa0fff0fc55500fc14a02a87e3d8007f803c0f0780709f8070e1862028a28000db012402a00fc1c2a007050140e18c03084310000000000000000000000000000000000000000007ffff0c00030c00030c0003cf3c03cf3c024024024036c36c3603603603fe3fe3c3c3c3f3f2828283f3f3333b8f00f00f000000fd8618007383838000730c3000d8c60069204a0a0a0fc00c631c0888e09260cccc154a28a3f036dc4938ab3fcf61861e79e79e7804936db61b6ffffc7fffe55ffe7fc61e000007e9800e61c0003986001a60069028a3f004ce048e09309982a55f81f8a7159f380003cf3c00036c0001ff0007e007e03803f003801f00781c180000000000000000000000000000051450001b6024805401f8385400e0a0281c307e1ce6190000000028a28036c2482a3f3aa038a0a398fceecd00000007e00007e00007e000000000001f81c01c01c00000381c01c01c000003860606000186060600019110081e01e01e01f8000c30c3800e0e0e0e0018618600c631809241e1e1e1f8018c6381dddc1b6c199982a9e79e7e06db8fff1fe7f9e000000000ffffc000003fe00000ff8000fc000fc038000000000000000000000000000000000000000000000000000000000000000000000000000079e780006d80003fe000fc00fc070001f80e001c00c060800000000000000000000000000000f3cf00036c07fc0fc03f07003f0380e060610000000000000000079e7806d87fc7e7e701f8e0e18c80000000000000000000000000000a28a00a28a00000000000db0db0000000000920920000000a8a8000000fcfc000ee000000000a80a80000038e000000282800000a280001ce00360000000000000000000000000000000000000fff007e00fc0f03c600005145145140000db6d8002492400555007ff83f00005405400071c0001414000145001ce01b0000000000000000000000007ff8fc1f878f30aaaa28a003fdb0092490055507ff87e2aa807e0a501543f1e000000000000000000fff3f7ef3dff451401fed87920f51ffe7ef501f8e83a3f3de078c679bffffffff00000000000000000000000000000000000001860001860001860001e79e01e79e01201201201b61b61b01b01b01ff1ff1e1e1e1f9f9414141f9f9999dc00000000000000000000000000000000000000000000000001d1d1d07e7fef78e7ccc77db37ffe67fad1451fffb6fe49fd5fffff0c30f3cf3cf3c0249b6db0db7fffe3ffff2afff3fe000000000000000000000000000000000000dd1f9ffe73ec77d9bfccfd6afffffd3fafffe1fffe79e007fb601ffff80fff0fff0fc7ff80fc1ff83fc7e3c07e7e0738ee3606629ffe7efde7bfe8a2803fdb0f241ea3ffcfdea03f1d0747e78000000007ffffffff451401b6124151f9d501c5051cc0000007fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0ff0ff00fc0fde79e1c73f3f3f07073cf3c30def78c6db27f3f3f0fcffdef1cfffeefff6fffccff5f3cf3fff6dfffffffffff80001ffffffffe0003ffff000ffffc01ffe01ffe0fc000007e07e0038e0000383800061800c6012003f3f00e700ee0360198281ffe3f07e1e3cc3fffcf3c00ff6c03ffff01ffe1ffe1f80000000000000000000fcfc0e71dc6c0cc53ffcfdfbcf7ff9e7807fb61ffe3fe7ff9f8000000000000007e1ce619fffffffffcf3c036c3fe3f3f380000000000fceecdffff80000000000000000000001f80001f800000000003803800000000003803800000018180000001818000880000000001f81f8000038e0000000e0e0000061800018c0048000001f9f800039c001dc00d8001980a00007ff803f007e0781e3000000000000000000000000000000000000000000000000fc0fc0071c00007070000c30018c024007e7e01ce01dc06c0330503ffc7e0fc3c79800000000000000000000000000000000001f80e001c00c06081f9f81ce3b8d8198a7ff9fbf79ec00000000000000000000000003f0380e060610fc39cc33ffffffff8000000000000000001f8e0e18c9f9dd9bffff000000000000c30000c30000c30000000000900900900000000d80d80d800000f0f0f00000a0a0a000cccc00c000003c03c082001863030000e0e30c0030c8400c648120000e82828003c6300622019200f330d40028a28036c04902a0fce06186180186000024904800db61b007f9e055140f660001e01e04030c6000707180061900c64090e8a0a0f3186220c91e666a55143d892153f70cc0c30000289000d86c0079e051406c30c00480c601982414028280318441203314a283648a3d80000000000000000000000000000000000001e078c679800000000000000000000000000000000000c0c44c8000007e00007e000000000001f80001f8038038000007007038038000007007060600018186060001818880446606607f8078078a28f0c31b1b1f83839e79e186a53c636d936161f878794a78c6eef77ffb755e67fae1879e7926db6fffff5ffc0000fff03ffc00001f8fc0007e3f000f3c00f3c06c000003c03c0018600001c1c00030c0063009001e1e0063007701b00cc140f3c1b03f0f1e61981860000512001b0d800f3c0a280d81e7806c07380cc36140505006308824066294506c9147ba30c00028900db01bc28a0d8cf01b09c263628280c420cd146d257f860001201b01e1418780c1c18c4506446d1a5c0000000000000000000000fc0000fc00000000001c01c00000000001c01c0000000c0c0000000c0c000440000000000fc0fc00001c700000007070000030c0000c60024000000fcfc0001ce000ee006c000cc0500003ffc01f803f03c0f180000001f8007e00000e070000381c001860018602400000780780030c0000383800061800c6012003c3c00c600ee0360198281e783607e1e3cc003c003f000c0e000e07001860186048000f006000e00603040f0f00c61dc6c0cc53cf0d9fbcf618007e00607040e08606184801e018070303087818e619f3cdbfffc003f000e00e0303080f06070c64f0cecdf37f8000000000006180006180006180000000004804804800000006c06c06c00000787878000050505000666000000000000000000000000000000000000000000000000000000747474001ef78033300db007ff87e001451401b602481507e7030c30c00c30000124824006db0d803fcf02a8a07b000000000000000000000000000000000000075d1d07fbc33306d8fff3f2a8a1ec490a9fbfe60618000744807ec3603fcf0e8a0f678600641e303cc321a7f4747fbde67b7ffffd147b64d7fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f30f303fc3fc3fcd3479e7bdbd8fcfcffffcf3cfd69ef7fedbb0b0fcfcfca53def777ffffffaaffffff0c3cf3c936db7ffffaffe07fffff81ffe0003ffc7e00fff1f807f9e07f9e0f6007f9fe1fe07bcf007e7e7e01e79e1ef786d8fff3f0ff787ff8ff9ffe7e7f9e3d8ff9fbf7fcc0c30000e8900fd86c07f9e1d141ec000000000000000000fe8e8ff7bccf6fffffa28f6c9affd186000144806d80de14506c00000000000001f47ee77fe8a3692bfc30000900d80f0a0c0000000000e8f66fe8d2e000000000000001ffe001ffe001ffe00000007e07e07e00000007e07e07e00001e1e1e00001e1e1e006660000007fe7fe7fe000fbef80001f9f9f8001e79e003def01b60001fffffe007fff00fff03fe01ffe1f8007fffe07fc0ff87e1f9c00000000000000000000000000000000000000000000ff3fc3fc0f79e00fcfcfc03cf3c3def0db1ffe7e1fef0fff1ff3ffcfcff3c7b1ff3f7ee000000000000000000000000000000001e7f86f073f0cf3797ff9f9fef7fffffffffe79edfffff000000000000000000000000cff1bc9fa7b7affcfdfffff9e6dfffe000000000000000007f8f1f9ef7f9effff9bfff000000000000fc0000fc0000fc0038000007007007038000007007007030000c0c0c30000c0c0c201110003cc0cc0cc0cc00d1451400f636363603f3cf3c1a52943b6c02c2c2c2c014a5281dddc3ffc2aaa8ff030c30c04920db63fcaa781f81f8007e00000e381c0038e07001986019860290019866066014a2801b1b1b0079e7852941b62cb0b02a941ddc3fe5551f99860a436c7ea9c00000000000000000000000000000003c300320f181e6190d00000000000000000000000000000000000000000000000000002600482c0b090a000000000000000000000000000000000030020c0c21000000000000000000000000007ff8007ff8007ff80000001f81f81f80000001f81f81f80000787878000078787801998000001ff9ff9ff8003efbe00007e7e7e00079e7800f7bc06d80007fffff801fffc03ffc0ff807ff87e001ffff81ff03fe1f87e7000fc0fc003f000038e07000e381c00cc300cc302900330cc0cc029450036363600f3cf0a52836c59616055283bb87fcaaa3f330c1486d8fd53987801f800260e018e0700cc304c30520619812818d833c945d58585529f77fd557f6185276fd5cc03f000307010e023030c1223304a26c9e94bac2a7beaf86126df581f8000e00e018182198286c7a9d853bd784dd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f30f30f30f30034d34d003dbdbdbd80ffffff06b5ad0fff00b0b0b0b005294a077770fff0aaaa3fc0c30c30124836d8ff2a9fffe07e001f80001f8e07007e381c01e6181e6181a47fe67987987d69a7fedededfffffff5ad7fffb2c2c3aa53f777fff555ffe618693db7feaf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffe07fffe07fffe07fffe0003fe3fe3fe3fe0003fe3fe3fe3fe007e7e7e7e007e7e7e7e0eeee001fffffffffffe07fffff807fffffff81fffffe0fffff1ffe01fffffffe0fffff0ffff1ffe1fffe7f81fffffe3ffc7ff9fe7fbc000000000000000000000000000000000000000000ffccf30f30fad34ffdbdbdbffffffeb5affff65858754a7eeefffeaabffcc30d27b6ffd5e00000000000000000000000000000001f9e61da7ef6fffed7f5616154a7ddff555fd86149dbf57000000000000000000000001bcc369fb7fed7eb0a9efabe1849b7d600000000000000001e61a7b7faf614ef5e13740000000ffffc0ffffc0ffffc0ffffc0007fc7fc7fc7fc0007fc7fc7fc7fc00fcfcfcfc00fcfcfcfc1dddc003fffffffffffc0ffffff00ffffffff03fffffc1ffffe3ffc03fffffffc1ffffe1fffe3ffc3fffcff03fffffc7ff8fff3fcff7fff81f8007e00007e381c01f8e0700798607986069000000000000000000000000000000000000000000000000000000000000000000000000033c03f00002c3803381c0198605860520000000000000000000000000000000000000000000000187e000061c013802606181200000000000000000000000000000003f0000380380303020000000000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005145005145005145005145000000006d86d86d86d800049049049049000054545454007e7e7e7e007777054054054054000071c71c0141414140014514500739ce036d860606060006318c022220249066660551fffffe07ff8fff1fe7f9ea28a28a28000000db6d80024924000aaa00fff00fc28a82a00003738028a0a000a28a00dce036c261800166012202482cc0a8fff03f1fe3f3e755550000007f8005490002aa00ff00f8550007815002a03c1c660006601405066051fe07c78e7980ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e6680000000000000000000000000000000000000f3cf00f3cf00f3cf00f3cf00000000db0db0db0db0000ff8ff8ff8ff8000fcfcfcfc00fcfcfcfc00eeee0fc0fc0fc0fc0000e38e3803e3e3e3e003cf3cf00e739c06db0ffffffff00fffff07fff87ff8ffff0ff3fffffc0fff1ffe3fcff3de79e79e78000001b6db0007fffe001ffe01ffe01f879f87e00006e70079f1f001e79e01b9c06d87fffc03ff83ff87fc7fe1f9ffe07e3fc7e7ce0000ffffff00fff0007ff801fe01fe0f00fff0fc07f81f87c7000ff007c0f0700f0c03f070e30c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff81ffff81ffff81ffff80000001ff1ff1ff1ff0001ff1ff1ff1ff0001f9f9f9f801f9f9f9f801dddc1fffffffffffe001fffffe07fffffff807fffff81ffffe0fff1fffffffe01ffffe0ffff0fff1fffe1fe7fffff81ffe3ffc7f9fe78000000003fffffc0000fff00003ffc003fc003fc0f0000000fff0003f000003fc0000fc001f00700007f800f800f007003c0c003f03807030620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a28028a28028a28028a28000000036c36c36c36c0002482482482480002a2a2a2a003f3f3f3f003bbb82a02a02a02a000038e38e00a0a0a0a000a28a28039ce701b6c3030303000318c60111101248333302a8ffffff03ffc7ff8ff3fcf5145145140000006db6c0012492000555007ff807e14541500001b9c0145050005145006e701b6130c000b3009101241660547ff81f8ff1f9f3aaaa8000003fc002a4800155007f807c2a8003c0a801501e0e330003300a02833028ff03e3c73cc0000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffff9e78079e78079e78079e7800000006d86d86d86d80007fc7fc7fc7fc0007e7e7e7e007e7e7e7e00777707e07e07e07e000071c71c01f1f1f1f001e79e780739ce036d87fffffff807ffff83fffc3ffc7fff87f9fffffe07ff8fff1fe7f9ef3cf3cf3c000000db6d8003ffff000fff00fff00fc3cfc3f0000373803cf8f800f3cf00dce036c3fffe01ffc1ffc3fe3ff0fcfff03f1fe3f3e700000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e66ffffffffffffffffffffffffffffffffffffffffffc0ffffc0ffffc0ffffc0000000ff8ff8ff8ff8000ff8ff8ff8ff8000fcfcfcfc00fcfcfcfc00eeee0ffffffffffff000ffffff03fffffffc03fffffc0fffff07ff8ffffffff00fffff07fff87ff8ffff0ff3fffffc0fff1ffe3fcff3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff00fff0007ff801fe01fe0f00fff0fc07f81f87c7000ff007c0f0700f0c03f070e30c81fffffe07ff8fff1fe07f8f1ffe3f3fcfc7ce7f9f7b9ec0fc71ccdfffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc0000fff00003ffc003fc003fc0f0000000fff0003f000003fc0000fc001f00700007f800f800f007003c0c003f03807030620001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c61903fffffc0fff1ffe3fc0ff1e3ffc7e7f9f8f9cff3ef73d81f8e399bffffffffffffffffffffffffffffffffffffff0c00030c00030c0000000000000002402402400000003603603600000003c3c3c000028282800003330030030030000000020820000c0c0c00000c30c00021080012403a3a3a00003def00199801b603ffc03f0a28a00036c04900a83f0e61860000000000049000001b6000007e00054000701860000000120001860000061800048001201ba0000fc00d801b01f807854001c0a0141c303ffc000000fc0003fe0001f801f801c0fc001c03e00780e0603fc003e03c0e03c0c3f00e1c30c4051450001b6024805401f8385400e0a0281c318061086203f1c73368a28036c2482a3f3aa038a0a39b031132fffffff8007ff8007ff8000000000000007e07e07e00000007e07e07e000000078787800007878780000666007fe7fe7fe0000007df7c001fffffe0001ffff8007fff003fe07e7e7e00007bde003ffc03fe07ff807e1e79e0006d80ff81f87e1c00003ffff000000007fc00001ff00003f0003f001c00003ffc00003f00000ff00000fc000f800e001fe0007c003c00e00f00c03f00700e03061000079e780006d80003fe000fc00fc07007e007003e00f03830007f803e07838078601f838718640f3cf00036c07fc0fc03f070fc01c1f0783863fcfbdcf607e38e66f9e7806d87fc7e7e77e071f1e737ffffffffff000000000000000000ffffff000000000000000fff000000000000fff000000000ff00000000ff00000f0000000000fff00000003f00000003fc000000fc00001f00038000000ff000001f0000780038000f00300000fc0007000e00c0304000000001ffff8000007fc00001ff0001f8001f80700000007ff8001f800001fe00007e000f80380003fc007c007803801e06001f81c03818310000ffffc000ff80007fc001f801f80e00fff0fc07f81f87c7000ff007c0f0700f0c03f070e30c81ffff8007fc0ff81f807e0e1ffe3f3fcfc7ce7f9f7b9ec0fc71ccdffffc0ff8ff8fcfcefffffffffffffffffffff860001860001860000000000000001201201200000001b01b01b00000001e1e1e0000141414000019980180180180000000104100006060600000618600010840009201d1d1d00001ef7800ccc00db01ffe01f851450001b602480541f8730c30000000000024800000db000003f0002a000380c30000000090000c30000030c00024000900dd00007e006c00d80fc03c2a000e0500a0e18000000000000000000000000000000000000000000000000000000000000000000000000000000fe8a2803fdb0f241ea3ffcfdea03f1d0747e7bc0f18cf37ffffffff451401b6124151f9d501c5051cd8188997ffffffc003ffc003ffc000000000000003f03f03f00000003f03f03f00000003c3c3c00003c3c3c0000333003ff3ff3ff0000003efbe000ffffff0000ffffc003fff801ff03f3f3f00003def001ffe01ff03ffc03f0f3cf00036c07fc0fc3f0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffcf3c00ff6c03ffff01ffe1ffe1f8fff01f83ff07f8fc783fffc3ff3fcfc3fcf3ffcfdfbcf7ff9e7807fb61ffe3fe7ff9fbfe07e3f8fcfcf7fffffffffffffffffcf3c036c3fe3f3f3bf038f8f39bffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffc0007fffe001ffff803ffc03ffc1f80003fffffc03ffc000ffff000fff00ffc0fc01fffe07fe03fc0fc0ff0f03ffc7e0fc3c7987ffffffe01fffc07fffe03ffc3ffc3f1ffffbfe7ffcffdfef87fff87fe7f9f87f9e7ff9fbf79effffffc0fffe3ffc7fcfff3f7ffffffffffffffffffffffffffffffffffe07fc7fc7e7e77fffffffffffffffffffffc0000fc0000000000000000000000e00e00000000000e00e00000000000c0c0000000c0c000000088000f30f30000000000d3400003dbd8000003ffc0000d680007e00b0b0000000a50000770007e00aa000f030c000009001b003c0a03007ff800000000003f000000fc000007800078000c001ff8000000f80001fe000007e0003e000e00fc0000f0007800e01e00607800300e0183040cc0c30000289000d86c0079e051406c30c00480c6019824140e8e80f78cc360ff3ca283648a3dd186000144806d80de14506c980120b02c2429f47ee77fe8a3692bfc30000900d80f0a0cc008303084e8f66fe8d2e000000000001fffffe000000000000000001ffe000000000001ffe0000000001fe00000001fe000001e00000001ffe000000001f80000007f80000007e000007c0003800001fe0000007c0000f00038001e00180007e00007000e006018100000fff03ffc00001f8fc0007e3f000f3c00f3c06c0000ffcffc00fbe0003fffc003ffc03ff03f007e7e01ef00ff03f03fc3c0f3c1b03f0f1e61fe1ffe00079f801f8fc00f3c0f3c0d87fff8ff1fff3ff7fbe1f9f81ef1fe7e1fe79e786cfde7bf3ffc003cfc0df81bc3cf0d9fff3fdfffffffffcfdfffff9e6dffffffe001f81f81e1e19ff9f7ffffff9effff9bfff00003f000000000000000000000038038000000000038038000000000030300000003030000000220003cc3cc00000000034d00000f6f6000000fff000035a0001f802c2c0000002940001dc001f802a8003c0c30000024006c00f0280c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f3030c0003a2403f61b01fe7874507b3c300320f181e6190d3fa3a3fdef33dbffffe8a3db26bff461800051201b603785141b2600482c0b090a7d1fb9dffa28da4aff0c0002403603c28330020c0c213a3d9bfa34b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc0fff0001ffe3f007ff8fc03fcf03fcf07b00fffff3ff07fef80ffffff03ffff1fffc7fc7ff9f87fbc3ffc7fcfff3f3fcf1ec7fcfdfbfff87ff8007e7e07fe3f03fcf0fcf0f67fffe7fdffffffffffffe7e7fbdffffffffff9e7b7fffffcfff000f3f037e06f0f3c367ffcff7fffffffff3f7ffffe79b7ffffff8007e07e0787867fe7dffffffe7bfffe6ff000000ffffff000000000000000000000fff000000000000fff00000000000ff00000000ff0000000f000000fff00000000003f0000003fc0000000fc000007c0000e0000ff00000007c000078000e000f0003000fc00001c003800c0301007e07e001f8000038e07000e381c006618066180a401e67987980d69a01ededec07fffe35ad0ff8b2c2c0aa507770ff95547e6618290db1faa7cf00fc0000b0e00ce070066181618148fcf30ed3f7b7fff6bfab0b0aa53eeffaaafec30a4edfabe1f8000187004e0098186048de61b4fdbff6bf5854f7d5f0c24dbebfc0000e00e00c0c08f30d3dbfd7b0a77af09ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc0fc003f00003f1c0e00fc703803cc303cc30348ffccf30f30fad34ffdbdbdbffffffeb5affff65858754a7eeefffeaabffcc30d27b6ffd5f9e01f8000161c019c0e00cc302c30291f9e61da7ef6fffed7f5616154a7ddff555fd86149dbf57c3f000030e009c013030c091bcc369fb7fed7eb0a9efabe1849b7d7f80001c01c0181811e61a7b7faf614ef5e13768a28028a28028a28028a28000000000000000000000024824824824800000000000000000000000000002a02a02a02a000000000000a0a0a0a00000000000000000000303030300000000011110000000000000000000000000000000000514514514000000000000012492000000000000000145415000000000145050000000000000000130c0000000910000000000000000000000002aaa800000000002a4800000000000002a800000a800000000330000000a0000000000000000001f80000000001c0000000000380000300000006000200000000000000000000000000000000000000000000000000249014249014249014000000514500000000000000000242242242000490000000000000000000000000021421421400054000000000888888014000000000000000000141414006000000011102000000000000000000000000000000000492480000a28a0000000001240092000000000000012428002a000000124400a00000000000000114018000009020000000000000000000000028005145000000028024800000000000205400008280000000180600000840000000000000000000a28a0000000490000000000a80001400000030002000000000000000000000000000000000000000000000000000000000000000000000000000000009009009000000000000000000000000000000000a0a0a0000000000000000000000000820800000000000000000000084200000000000000000000000000000000000000028a280000001240000000000000000000000124000000000000000001500000000000000004800000000000000001200000000000000000000000000001500000280000000000000000c00000000000000180000000000800000000400000000000000000000300000800000000000000000000000000000000000000000000000000000000000a28a0000092000000a800280000c00400000002809242809240000009240509240500000000000000004244240009089080000000000000000000000000224224000850850000000009090022220000000000000000002424005050000000220440000000000000000000000000000000005000492012480a00000000202412100000000000001400428428000001401111000000000000002014140000104400000000000000000000000088092405000000090484000000000002085000084400000000505000008800000000000000000012480a0000009080000000010a000220000002800400000000000000000000000000000000000000000000000000000000000000000000000000000001891890002402400000000000000000000000000129280282800000000000000000000145008200000000000000000014a0420000000000000000000000000000000000000492028a0000242400000000000000000000030241200000000000000214500000000000000c104000000000000003042000000000000000000000000002145000448000000000000000a2400000000000014500000000120000000090000000000000000000028a0012000000000000000000000000000000000000000000000000000000000012480a0001210000010a00440000a008000000000000000000000000000000000000000000000000000000000000000000606000000000000000004400000000000000000000000000000000000000000000000000000000000000052800000000000055000000000000048000000005000000000000000000000000000000000c00000000080000000000000000000000000000000000000000000180000000003000000000200000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2400000000a280000009000001200000000001450048000000004800000050000040000400000001408000514500000014049214049214049200000000000000004900021221221200000000000000000000000000450001121121120000000024004848480000000000000000005001212120000000811100000000000000000000000000000000000a00a02428092400000000208442400000000000000220890890000000242424000000000000001048480000111000000000000000000000000104140492000000211090000000000004112000109000000001212000022000000000000000000028092400000212000000000224000480000009001000000000000000000000000000000000000000000000000000000000000000000000000000000001b6000c48c48c4800000000000000000000000002a0094949400000000000000000000580a28a00000000000000000050294a0000000000000000000000000000000000000a0249240000849000000000000000000000030c46240000000000000449280000000000000a51400000000000000294a0000000000000000000000000044920009200000000000000024c4800000000000492800000004a000000025000000000000000000009240048000000000000000000000000000000000000000000000000000000000028092400042400000224009000024020000000000000000000000000000000000000000000000000000000000000000000fc030303000000000001c222000000000000000000000000000000000000000000000000000000000000160a52800000000142aa8000000000189200000012a000000000000000000000000000000019860000002900000000000000000000000000000000000000000002a9400000005550000000a400000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c4800000024940000025000004a000000000049201200000000189000001280001400014000000048200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f80000000000038000000000000000000000003800000006000000000000000018000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330c00000a4000000000000000000000005528000055500000520005400000000000000004c00002400000000000000002a002a0001200140000000000006000400000000000050050040400000000514500514500514500514500000000000000000004904904904900000000000000000000000000000450450450450000000000242424240000000000000000000050505050000000088880000000000000000000000000000000000028028a00a28a00000000041209200000000000000088228228000000121212000000000000000414140000088800000000000000000000000011005145000000048248000000000001045000084800000000505000011000000000000000000000a28a0000004900000000008a000240000002800800000000000000000000000000000000000000000000000000000000000000000000000000000000001b61b61b61b60000000000000000000000000002a2a2a2a0000000000000000000001659658000000000000000000294a50000000000000000000000000000000000000028a28a00001248000000000000000000000061b0db000000000000011454000000000000052cb0000000000000014a5000000000000000000000000001145000490000000000000000a1b60000000000014540000000258000000128000000000000000000028a0024000000000000000000000000000000000000000000000000000000000000a28a0000920000008a00480000a01000000000000000000000000000000000000000000000000000000000000000000000fcfcfcfc00000000001dddc0000000000000000000000000000000000000000000000000000000000000b5ad600000000015554000000000036d80000005500000000000000000000000000000000679f8000016e000000000000000000000000000000000000000000156b00000002aa80000005b0000054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1b60000000a2a0000012c000025000000000014500900000000036c00000540000b0000a00000001410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffff80000007ff80000000000000000000007ff800001fe0000000000000007f800f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf3f00005b800000000000000000000002ad600002aa800002d8002a000000000000000033f0001b80000000000000001580150000d800a0000000000001f8038000000000002c028030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffe00007ff800000000000007ff8001fe0000000007f80f00000000000000000000000000000000000000000007ff803f00000000000ff000fc0000001f03800000000000000000000000000000003fc03e00000781c000003c3000000000000000000000003f07000070c0032000000000000000000000000000001b61b61b61b600000000000000000015151515000000000000000000000000000000001c71c700000000000051451400000000000000000000018c6300000009240000000000000000000000000000000000000000000036db600000000002aa80000000000000000000dce00000000028a2800000000000000059800000920000000000000000000000000000001fe000000000aa80000000000001e00000a800000000019800014000000000000000000000003f0000001c00000000003800060000000c00800000000000000000000000000000000000000000000000014514014514014514014514000000000000000000000000000000000000000000000000000000000000001501501501500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a28a28a0000000000000000000000000000000000a2a0a80000000000000000000000000000000000000000000000000000000000000000001555400000000000000000000000000015400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001231231230006d800000000000000029292900540000000000000000000000000000000c30c070000000000092490140000000000000000000018c60600000124200000000000000000000000000000000000000000000248036c00000000540a80000000000000000008c0e00000000492028000000000000009830000121000000000000000000000000000000006d8000000140a80000000000007000010a0000000001830002200000000000000000000000036c00000a80000000001c00050000000c01000000000000000000000000000000000000000000000000086101486101486101400000051450000000000000000000000000000000000000000000000000000ccc00814814814000540000000000000000000000000000000049000000000000000000000000000000000000000000db000002a000010c3080000a28a000000000000000000000000001c043028002a0000000000000000000000004800000000000000000000000000007000050000a0005145000000000000000000000180805400000000000020000000000000000000000c0010000000000000000000000000000000000000000000000000000000000000000db0000a8000000e00280000c040000000000000000000000000000000000000000000000000004804804800000000000000000a0a0a0000000000000000000000000000000000000000000000000000000000002828280000000000000000000000000028a280000000000000000000000000000000000000002480000000001500000000000000000000000000000000000000000022800000000000000000001500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145140000000000000000001500000000000000000000000000000a28a0000000000000a80000000000000000000000000000000000000000000000000024024000918918000000000000000141401494800000000000000000000000000000010401860000000000145012480000000000000000000021018c00000484800000000000000000000000000000000000000000000009048c000000000a290000000000000000000030c00000000a02490000000000000000c60000424000000000000000000000000000000009180000000a290000000000000600002240000000000c60004800000000000000000000000048c0000290000000000180012000000180400000000000000000000000000000000000000000000000014043094043080000043080a43080a000000000000000000000000000000000000000000000000001986611091080040a40a00000000000000000000000000000001b12000000000000000000000000000000000000000012360000a5000028002184086101400000000000000000000000001b0a002052050000000000000000000000018900000000000000000000000000006c0012800044043080a00000000000000000000361040a000000000000a0000000000000000000001b005000000000000000000000000000000000000000000000000000000000000000123000290000000c0090000181000000000000000000000000000000000000000000000000000c09c09000240240000000000085850050500000000000000000000000000000000000000000000000000000000a1a100141400000000000000000000f0218405140000000000003000000000000000000000006009048000001028a00000000000000000000000000000000000000060050500000000000000181028a0000000008000000000000000000000000000000000000000000000000000000000000000000000000000000510c2028000000000000006c90280000000028000000000003602808610140000000000c814000000400000000c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004848000000000000052800000000000000000000000110000000aa00000000000000000900000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004824000000514000000000000000000000028280000000000000a280000000000000000000048000145000000000000000001400000028a00000000000000048000a0000000000002800002800000000000000000000000000000000000000002402402400000000000000000001414140000000000000000000000000000000001041000000000000014514000000000000000000000008420000001240000000000000000000000000000000000000000000000020120000000000828000000000000000000008200000000028a2800000000000000021000009200000000000000000000000000000000024000000008280000000000001000008a000000000021000240000000000000000000000000120000028000000000040005000000040200000000000000000000000000000000000000000000000000514500000014043094043094043080000000000000000000000000000000000000000000000000001998450001109109108000000000000000000000000000000006d8000000000000000000000000000000000000000004900000a800000a00a021280861000000000000000000000000004c02208848840000000000000000000000036c0000000000000000000000000001200054000104140430800000000000000000000984110800000000000580000000000000000000004802800000000000000000000000000000000000000000000000000000000000000004800028000000200280000408000000000000000000000000000000000000000000000000001b6000c09c09c0900000000002a0085858500000000000000000000000000000000000000000000000000000004a00a1a1a1000000000000000000000fca0218610000000000000e00000000000000000000000c303812000004430a000000000000000000000000000000000000000a28684000000000000007e44308000000007000000000000000000000000000000000000000000000000000000000000000000000000000000245010c20000000000000013444200000000160000000000009014028086100000000003221000000300000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b0004848480000001a014a500000000000000000000e0111000140aaa000000000000030248010a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001981c09000028614000000000000000000015434200000000001fd0c2000000700000000000098120021850000000000000002a1000003c30800006000000001812010a00000000001420001c200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000484848000000294a000000000000002220002aa8000000000920054000000000000000000000000000000000000000002120002500000000000440155400000004815000000000000000000000000000000009002500000020a80000090500000000000000000000000900a0000214001100000000514500514500514500514500000000000000000000000000000000000000000000000000000000000450450450450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028028a00a28a00000000000000000000000000000088228228000000000000000000000000000000000000000000000000000000000000000011005145000000000000000000000001045000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b61b61b61b60000000000002a2a2a2a0000000000000000000000000000000000000000000000000000000004a4a4a4a00000000000000000000000028a28a0000000000000000000000000000000000000186c36c00000114540000000000000000000000000000000000000004929280000000000000000114500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0145140000000000000000211400000000000000000000000000000a28a0000000000008a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b7b7b7b000000000d6b5a000000000000000000000eeee000015554000000000000006db000550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006361b60000128a800000000000000000000a949400000000000025140000000000000000000636c000a2a00000000000000014a00000014500000000000000036c00540000000000094000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffb7b7b0000007d6b40000000000000fddc001d55000000000f6c01a80000000000000000000000000000000000000000fdec001da0000000000fb802aa80000003b02a0000000000000000000000000000003f600da000003c1500000360a0000000000000000000000f60340001c28006200000000000000000000000000000000000000000000000000000000000000000000007e7e7e7e00777700000000000000000000000000000000000000000739ce036d800000000000000000000000006666055000000000000000000000000000000000000000000000000000000000fff00fc00000000000000000000000000000dce036c000000000000000002cc0a80000000000000000000000000000000000000000ff00f8000000000000003c1c00000000000006605000000000000000000000000000000fc03800000000001c1800000030800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d86d86d86d8000545454540000000000000000000000000000000000000001616161600145145000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036db6000aaa00000000000000000000000028b0b000a28a000000000000000000000000000000000000000000000000000000000000056d8002aa00000000000000015802a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018618018618018618018618000000049049049049000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c30c30c000000924900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0c0c03f044438000000000000000000000000000000000000000063183849180000000000000000000000000ccc3152000000000000000000000000000000000000000000000000000000000007e01c00000000000000000000000000001183848c00000000000000000986290000000000000000000000000000000000000000007e038000000000000001c180000000000000c3120000000000000000000000000000001f83800000000001c30000000620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000481c81c8180036c50d0d0802a0000000000000000000000000000000000000107070600b10c3080a0000000000000000000000000000000000000000000000000000000000007e1c0000000000000000000000248006d8a8054000000000000000000000021830058861014000000000000000000000000000000000000000003860000000000000005001b62805400000000000001016205000000000000000000000000000000610000000000000000000000000000000000000000000000000000000000000000000007e700000000730000064000030c00330c00330c0030000000c30c048148148100024800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001998012400000000000000000000db01500000618600000186180920012400000000000000000000000000000000000000000000000000000000000000000009801200000000000001602800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d80a80000000000016050000000000000000000000000000006d85400000001614000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060060060000000820800000000000000000000000000000006060600001084000000000000000000061860004900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186180004900000000000000000000000000000000000000000000000000000000000000000030c300024800000000000000000000000000000000000000000001861804900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0c0004400000000000000000000000000000000000000000000c600240000000000000000000000000000cc0500000000000000000000000000000000000000000000000000000000000018020000000000000000000000000000000c601200000000000000000019828000000000000000000000000000000000000000000180400000000000000030400000000000000cc50000000000000000000000000000000060400000000000308000000190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012012000481c8185050050d0800000000000000000000000000000000000004848010706514043080000000000000000000000000000000000000000000000000000000000001e3000000000000000000000000120903028a100000000000000000000000a00838328086100000000000000000000000000000000000000000079800000000000000048240c28a100000000000000420c884000000000000000000000000000001ec00000000000000000000000000000000000000000000000000000000000000000000018800000000c800001a0000c0030cc0030c00000030c00330c003812812000481481000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066019ec090000000000000000001206e85000180001860061800700482408000000000000000000000000000000000000000000000000000000000000000003019e0480000000000020dc28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006903d4200000000000a0e840000000000000000003f000000000903a1000000020e1000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000198198000006006514002080000000000000000000000000009898000606a5002100000000000000001860018690240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006606180062890200000000000000000000000000000000000000000000661200000000006ca0050c3000d4481000000000000000000000000000000310000000da80618006902000000000000000000000320001a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006006000820000000000000000000000003030021000000000000001860900000000000000000000000000000000000000000000c010000000000000c0c021000000000030c240000000000000000000000000000000180400000000060400000c32400000000000000000000000c10000000c20000c800000000000000000000000000000000000000000000000000000120120120000050505000000000000000000000000000000000000000000484848000514500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040240020a00000000000000000000000024242400a28a000000000000000000000000000000000000000000000000000000000000010090020a0000000000000010902280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c30000000c0030cc0030cc0030c12400081281281200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066601b6000000000000000000004902a0000060060019800618208140900000000000000000000000000000000000000000000000000000000000000000006660db0000000000000921500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010242140000000000049128000000000000000000000000000000240a0000000090a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e60000198198199a0051450000000000000000000000000001600098989940294a0000000000000000600186190248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019807800619430240000000000000000000000000000000000000000000799ec00000000019340087000c321812000000000000000000000000000001ce00000012501800619024000000000000000000000cc00024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000661981980a514000000000000000000000134c4c154a000000000000066185200000000000000000000000000000000000000000c3304a000000000015313154a0000000004c3148000000000000000000000000000008661280000000298a8000030c48000000000000000000000330a0000013140003100000000018618018618018618018618000092092092092000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00c30030c3002090490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f30f30f30f30034d34d000000000000000000000000000000b0b0b0b005294a000000000000000000c30c3012480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030cc030c304a1240000000000000000000000000000000000000000000000000000000000000001406186050920000000000000000000000000000000000000000000030c3012400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffccf30f30fad34000000000000000000000f65858754a0000000000003cc30d20000000000000000000000000000000000000001f9e61da000000000015616154a00000000058614800000000000000000000000000001bcc36800000002b0a8000061848000000000000000000001e61a0000016140006100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff03ffc7ff8ff3fcf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff81f8ff1f9f380000000000000000000000000000000000000000000000000000000000000000000ff03e3c73cc0000000000000000000000000000000000000000000000fc0e38cc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f9f9f9f801ce7381dddc1b6c199982a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019e7e0099c0ddc1b6133054000000000000000000000000000000000000000000000000000000000000000019f8019c0b82c198280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f03f03f03f0001c71c7001c1c1c1c0030c30c018c6301248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060781f800118e0060e0e001861804630124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e00007e00007e00007e00000000e00e00e00e00000e00e00e00e000060606060006060606002222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc003800700c030800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0700e060c4000000000000000000000000000000000000000000000000000000000000000000000fc1c38c32000000000000000000000000000000000000000000000003f1c73340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000606060001fe31801e2201e481e6601d42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260007f600f201e40ec03a100000000000000000000000000000000000000000000000000000000000000006001fe00f03c1e01c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000003c03c03c000003f6186001ce0e0e0001cc30c003631801a481000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000187800001fa60039870000e6180069801a408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8739864000000000000000000000000000000000003f3bb340000001f80001f80001f8000000000007e07007007000000e07007007000000e1818180006181818000644402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0380070030182000000000000000000000000000000000000000000000000000000fc0e03818184000000000000000000000000000000000007e3838632000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8000000e00000038000180001802000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0001c00000e000180018040000000000000000000000000000000000000000000000000001f8000e001c0180060400000000000000000000000000000000000fc01c01c0c0c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060600000c6000220012000660140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018180063002200900cc0a000000000000000000000000000000000000000000000000000000000000000006060063044120661400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00c000003c03c082001863030000e0e30c0030c8400c6481200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060001e01e04030c6000707180061900c6409000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e078c679800000000000000000000000000000000000c0c44c8000007e00007e000000000001f80001f803803800000700703803800000700706060001818606000181888044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7806c07380cc36140000000000000000000000000000000000000000000000000000cf01b09c2636280000000000000000000000000000000000780c1c18c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8007e00000e070000381c00186001860240000000000000000000000000000000000000000000000000000000000000000000000000003c003f000c0e000e07001860186048000000000000000000000000000000000000000000000018007e00607040e0860618480000000000000000000000000000000003f000e00e0303080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006006006000004104000018181800018618001084009200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c03003000420800c0c0c0030c3010840490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc000000000003f00003f00003f000e000001c01c01c0e000001c01c01c0c000303030c0003030308044400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0c00c83c6079864340000000000000000000000000000000000000000000000000000980120b02c24280000000000000000000000000000000000c00830308400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f03f000fc0000e381c0038e0700330c0330c0a4000000000000000000000000000000000000000000000000000000000000000000000000061e007e000983806381c0330c130c1480000000000000000000000000000000000000000000000300fc000c1c043808c0c3048000000000000000000000000000000007e00038038060608000000000000000000000000003f00003f00003f00003f00000003803803803800003803803803800030303030003030303002222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff03f000fc0000fc703803f1c0e00f30c0f30c0d2000000000000000000000000000000000000000000000000000000000000000000000000067807e000058700670380330c0b0c0a4000000000000000000000000000000000000000000000030fc0000c38027004c0c302400000000000000000000000000000007e00007007006060400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc0fff1ffe3fc0ff1e3ffc7e7f9f8f9cff3ef73d81f8e399a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffc03ffc001ffe007f807f83c03ffc3f01fe07e1f1c003fc01f03c1c03c300fc1c38c3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff00003ffc0000fff000ff000ff03c0000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f03000fc0e01c0c18800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000fff000000000000fff00000000ff00000000ff0000f000000000000fff000000fc00000003fc000003f00000f800700000000ff00000f8000780070000f00c000003f000e001c0300c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc000003f000e001c03f00e1c003818060706300c108c27e071c6640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc000000fc0003fe0001f801f801c0fc001c03e00780e0603fc003e03c0e03c0c3f00e1c30c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffff000000007fc00001ff00003f0003f001c00003ffc00003f00000ff00000fc000f800e001fe0007c003c00e00f00c03f00700e03061000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff000000000000000fff000000000000fff000000000ff00000000ff00000f0000000000fff00000003f00000003fc000000fc00001f00038000000ff000001f0000780038000f00300000fc0007000e00c030400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000180001e00000f000300030180001006000c008041e0001e0060181e018600181021840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe00000000000fc000003f000001e0001e00030007fe0000003e00007f800001f8000f8003803f00003c001e00380780181e000c038060c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffff8000000000000000007ff8000000000007ff80000000007f800000007f8000007800000007ff8000000007e0000001fe0000001f800001f0000e000007f8000001f00003c000e000780060001f80001c003801806040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f80000000000001c000000700000018000180001007e00000000700007e000001f80001c0007007000003000380070060018180004030060408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffe000000000000000000001ffe000000000001ffe00000000001fe00000001fe0000001e000001ffe00000000007e0000007f80000001f800000f80001c0001fe0000000f80000f0001c001e0006001f800003800700180602000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffff8000000000000000000000007ff8000000000007ff8000000000007f800000007f80000000780007ff8000000000007e000001fe00000001f8000007c000038007f800000007c00003c000380078000601f8000007000e0018060100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x490aa0100804020100804020191b5e44530080402010080403216a481a71f2800402010080610cf8f33a3acd8e130020100804971b644698f19634608e018bb062c450080402010080403155f4517b1321004020100805f4b9892e222b7880f80201008047b0f59439630d58430720100804023885aae14aa84aa6110752419470519004020100805d89f8227a069d810b80201008045b014c4012eff4b3f852010080402287ea45f8907da3df401008040201123e516f8453ddbe857b211ea837a0780201008043af33f3c8faf13e3c03201008040218779dddc76769d5d8010080402010a3ace2ea383a4020100804020100845d06d738041ee634394cee43338c160100804020a71185c2607017dbe0100804020103378b6dd2d37002010080402010080db6576d00402010080402010080400d900804020100954020100805b0010080402d72980402016b354020100b51a65000805a4d16800402cf6733498016632d94c90092d90c76311c02c262b1186c200804020160914020100b017e01008057cbd2100402bc5dae802015cae16e3e00ad96ab4598047ab258ac0720157ab95aac008e156aa5480402a55429d4ca50080402a4518c8020151285400100a7d3c9d17005389b4d264022d4c25d2c2900a5528934900450914823c020147235180100891168a00804028644a210e86008050a8441878028240a00fe010e9f8fa7c0c804f67a3c9e002183b9d8ea01009d0e672008042871380040201379b8020100844da01008040269361acd4690083cd0673302c02653218cc40105184c05f00804bc5d2e00402062d968020100964b0010080406570080402012b00402010080002010080402550080402012a14c020100948a250008049e4e26930024b2512490472311402010091086420080482401f8f8023d1e0ec7439008e06e361a8d06632008046230178b8022d160ac5429008a04e261280402241188842200f878021d0e06c3419008602e160a804021409848020100844200f07034180b0082812080380402060281002010080c0401008040200,bitsTable⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem rows5 : tab5.checkRows = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem masks5 : tab5.checkMasks = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem sound5 : tab5.Sound := ⟨rows5,masks5⟩
def i5_0 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179]
def t5_0 : List (List Nat) := [[84,31,27],[85,49,28],[89,66,58],[100,69,40],[119,107,75],[122,110,76]]
def q5_0 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_0 : Verified tab5 i5_0 t5_0 q5_0 := ⟨by decide +kernel,by decide +kernel⟩
def i5_1 : List Nat := [1898,1897,1896,1895,1894,1893,1892,1891,1890,1889,1888,1887,1886,1885,1884,1883,1882,1881,1880,1879,1878,1877,1876,1875,1874,1873,1872,1871,1870,1869,1868,1867,1866,1865,1864,1863,1862,1861,1860,1859,1858,1857,1856,1855,1854,1853,1852,1851,1850,1849,1848,1847,1846,1845,1844,1843,1842,1841,1840,1839,1838,1837,1836,1835,1834,1833,1832,1831,1830,1829,1828,1827,1826,1825,1824,1823,1822,1821,1820,1819,1818,1817,1816,1815,1814,1813,1812,1811,1810,1809,1808,1807,1806,1805,1804,1803,1802,1801,1800,1799,1798,1797,1796,1795,1794,1793,1792,1791,1790,1789,1788,1787,1786,1785,1784,1783,1782,1781,1780,1779,1778,1777,1776,1775,1774,1773,1772,1771,1770,1769,1768,1767,1766,1765,1764,1763,1762,1761,1760,1759,1758,1757,1756,1755,1754,1753,1752,1751,1750,1749,1748,1747,1746,1745,1744,1743,1742,1741,1740,1739,1738,1737,1736,1735,1734,1733,1732,1731,1730,1729,1728,1727,1726,1725,1724,1723,1722,1721,1720,1719]
def t5_1 : List (List Nat) := [[1774,1714,1552],[1771,1711,1551],[1762,817,543],[1762,1043,665],[1762,1287,665],[1762,1287,818],[1762,1287,1103],[1762,1539,1043],[1762,1702,544],[1762,1702,666],[1762,1702,1540],[1759,1288,666],[1759,1288,1105],[1759,1454,1034],[1759,1699,540],[1759,1699,665],[1759,1699,1539],[1750,818,545],[1750,1283,817],[1750,1283,1102],[1750,1527,1042],[1750,1690,546],[1750,1690,1528],[1747,605,540],[1747,1284,606],[1747,1284,1107],[1747,1528,1032],[1747,1687,539],[1747,1687,1527],[1738,1279,938],[1738,1279,1104],[1738,1332,1034],[1738,1678,545],[1738,1678,939],[1738,1678,1516],[1735,606,544],[1735,1031,939],[1735,1280,605],[1735,1280,939],[1735,1280,1106],[1735,1516,1031],[1735,1675,543],[1735,1675,938],[1735,1675,1515],[1726,1666,1504],[1723,1663,1503]]
def q5_1 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_1 : Verified tab5 i5_1 t5_1 q5_1 := ⟨by decide +kernel,by decide +kernel⟩
def i5_2 : List Nat := [1718,1717,1716,1715,1714,1713,1712,1711,1710,1709,1708,1707,1706,1705,1704,1703,1702,1701,1700,1699,1698,1697,1696,1695,1694,1693,1692,1691,1690,1689,1688,1687,1686,1685,1684,1683,1682,1681,1680,1679,1678,1677,1676,1675,1674,1673,1672,1671,1670,1669,1668,1667,1666,1665,1664,1663,1662,1661,1660,1659,1658,1657,1656,1655,1654,1653,1652,1651,1650,1649,1648,1647,1646,1645,1644,1643,1642,1641,1640,1639,1638,1637,1636,1635,1634,1633,1632,1631,1630,1629,1628,1627,1626,1625,1624,1623,1622,1621,1620,1619,1618,1617,1616,1615,1614,1613,1612,1611,1610,1609,1608,1607,1606,1605,1604,1603,1602,1601,1600,1599,1598,1597,1596,1595,1594,1593,1592,1591,1590,1589,1588,1587,1586,1585,1584,1583,1582,1581,1580,1579,1578,1577,1576,1575,1574,1573,1572,1571,1570,1569,1568,1567,1566,1565,1564,1563,1562,1561,1560,1559,1558,1557,1556,1555,1554,1553,1552,1551,1550,1549,1548,1547,1546,1545,1544,1543,1542,1541,1540,1539]
def t5_2 : List (List Nat) := [[1703,1544,1125],[1702,1073,666],[1702,1491,1074],[1702,1540,1073],[1702,1540,1107],[1699,1488,1103],[1699,1539,1106],[1691,1532,1123],[1690,924,546],[1690,1485,1073],[1690,1485,1107],[1690,1528,1105],[1687,630,539],[1687,1482,1061],[1687,1482,1102],[1687,1527,1104],[1686,1525,1098],[1678,1479,1106],[1678,1516,1103],[1675,1061,938],[1675,1476,1060],[1675,1515,1061],[1675,1515,1102],[1674,1513,1096],[1656,1497,1356],[1648,532,269],[1648,532,476],[1648,640,363],[1648,779,514],[1648,1073,318],[1648,1073,608],[1648,1073,666],[1648,1288,532],[1648,1288,544],[1648,1288,640],[1648,1288,666],[1648,1288,1073],[1648,1288,1105],[1648,1454,951],[1648,1454,1034],[1648,1454,1073],[1648,1491,1074],[1648,1491,1348],[1648,1540,1073],[1648,1540,1107],[1647,1457,529],[1647,1457,939],[1647,1457,1043],[1647,1457,1064],[1647,1489,1065],[1646,1455,1035],[1640,533,271],[1640,780,516],[1640,924,546],[1640,924,818],[1640,1284,533],[1640,1284,546],[1640,1284,924],[1640,1284,943],[1640,1284,1074],[1640,1284,1107],[1640,1340,1073],[1640,1446,950],[1640,1446,1033],[1640,1485,1034],[1640,1485,1073],[1640,1485,1107],[1640,1485,1340],[1640,1528,1105],[1639,1449,938],[1639,1449,1042],[1639,1483,1043],[1639,1483,1064],[1632,1280,939],[1632,1479,1035],[1632,1479,1332],[1631,1477,1063],[1624,1473,1324],[1613,1494,1462],[1606,1489,1065],[1605,1287,665],[1605,1488,1033],[1605,1488,1454],[1598,1338,666],[1598,1338,1032],[1598,1483,1031],[1598,1483,1064],[1597,314,265],[1597,526,511],[1597,630,539],[1597,630,605],[1597,1283,526],[1597,1283,539],[1597,1283,630],[1597,1283,663],[1597,1283,1060],[1597,1283,1102],[1597,1340,660],[1597,1340,1035],[1597,1446,1061],[1597,1482,1034],[1597,1482,1061],[1597,1482,1102],[1597,1482,1446],[1597,1527,1104],[1591,1331,1033],[1590,1330,529],[1590,1330,665],[1590,1330,1031],[1590,1330,1064],[1590,1477,1063],[1589,315,269],[1589,528,466],[1589,528,514],[1589,915,885],[1589,1061,775],[1589,1061,810],[1589,1061,938],[1589,1279,528],[1589,1279,543],[1589,1279,915],[1589,1279,938],[1589,1279,1061],[1589,1279,1104],[1589,1332,659],[1589,1332,1034],[1589,1332,1061],[1589,1476,1060],[1589,1476,1438],[1589,1515,1061],[1589,1515,1102],[1581,1470,1430],[1577,1397,1292],[1576,1315,1291],[1573,495,246],[1573,495,445],[1573,577,318],[1573,817,543],[1573,996,317],[1573,996,363],[1573,996,665],[1573,1287,665],[1573,1287,818],[1573,1287,996],[1573,1288,997],[1573,1348,996],[1573,1392,269],[1573,1392,363],[1573,1392,997],[1573,1392,1288],[1573,1539,996],[1573,1539,1106],[1572,633,608],[1572,1064,1034],[1572,1287,633],[1572,1288,666],[1572,1310,539],[1572,1310,608],[1572,1310,633],[1572,1310,1034],[1572,1310,1102],[1572,1310,1287],[1572,1454,1034],[1572,1454,1064],[1572,1540,1107],[1569,496,248],[1569,818,545],[1569,850,780],[1569,1283,817],[1569,1340,997],[1569,1387,271],[1569,1387,545],[1569,1387,818],[1569,1387,996],[1569,1387,1106],[1569,1387,1284],[1569,1527,1104],[1568,252,242],[1568,329,314],[1568,605,540],[1568,1284,606],[1568,1305,511],[1568,1305,540],[1568,1305,605],[1568,1305,1009],[1568,1305,1103],[1568,1305,1283],[1568,1446,1008],[1568,1528,1105],[1565,918,810],[1565,1064,1034],[1565,1279,938],[1565,1280,918],[1565,1332,1034],[1565,1332,1064],[1565,1382,546],[1565,1382,810],[1565,1382,918],[1565,1382,1034],[1565,1382,1107],[1565,1382,1280],[1565,1515,1102],[1564,254,213],[1564,254,245],[1564,606,544],[1564,790,775],[1564,1009,776],[1564,1009,885],[1564,1009,939],[1564,1279,1008],[1564,1280,605],[1564,1280,939],[1564,1280,1009],[1564,1300,514],[1564,1300,885],[1564,1300,1008],[1564,1300,1279],[1564,1438,1009],[1564,1516,1009],[1564,1516,1103],[1561,1377,1276],[1560,1295,1275],[1540,1079,1049],[1539,1073,1043]]
def q5_2 : List (List Nat) := [[1648,1288,1073,666],[1640,1284,924,546],[1640,1485,1340,1073],[1597,1283,630,539],[1597,1482,1446,1061],[1589,1279,1061,938],[1573,1287,996,665],[1573,1392,1288,997],[1572,1310,633,608],[1572,1310,1287,633],[1572,1454,1064,1034],[1569,1387,818,545],[1568,1305,605,540],[1565,1332,1064,1034],[1565,1382,918,810],[1565,1382,1280,918],[1564,1280,1009,939],[1564,1300,1279,1008]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_2 : Verified tab5 i5_2 t5_2 q5_2 := ⟨by decide +kernel,by decide +kernel⟩
def i5_3 : List Nat := [1538,1537,1536,1535,1534,1533,1532,1531,1530,1529,1528,1527,1526,1525,1524,1523,1522,1521,1520,1519,1518,1517,1516,1515,1514,1513,1512,1511,1510,1509,1508,1507,1506,1505,1504,1503,1502,1501,1500,1499,1498,1497,1496,1495,1494,1493,1492,1491,1490,1489,1488,1487,1486,1485,1484,1483,1482,1481,1480,1479,1478,1477,1476,1475,1474,1473,1472,1471,1470,1469,1468,1467,1466,1465,1464,1463,1462,1461,1460,1459,1458,1457,1456,1455,1454,1453,1452,1451,1450,1449,1448,1447,1446,1445,1444,1443,1442,1441,1440,1439,1438,1437,1436,1435,1434,1433,1432,1431,1430,1429,1428,1427,1426,1425,1424,1423,1422,1421,1420,1419,1418,1417,1416,1415,1414,1413,1412,1411,1410,1409,1408,1407,1406,1405,1404,1403,1402,1401,1400,1399,1398,1397,1396,1395,1394,1393,1392,1391,1390,1389,1388,1387,1386,1385,1384,1383,1382,1381,1380,1379,1378,1377,1376,1375,1374,1373,1372,1371,1370,1369,1368,1367,1366,1365,1364,1363,1362,1361,1360,1359]
def t5_3 : List (List Nat) := [[1516,1061,1031],[1515,1058,1028],[1491,1348,1021],[1490,1042,663],[1490,1346,664],[1490,1457,939],[1490,1457,1043],[1488,1454,951],[1488,1454,1034],[1485,1040,659],[1485,1073,1043],[1485,1340,660],[1485,1340,1015],[1485,1340,1035],[1485,1340,1073],[1484,315,269],[1484,606,544],[1484,779,514],[1484,817,543],[1484,818,605],[1484,1031,939],[1484,1043,665],[1484,1070,200],[1484,1070,269],[1484,1070,315],[1484,1070,514],[1484,1070,543],[1484,1070,544],[1484,1070,605],[1484,1070,779],[1484,1070,818],[1484,1070,1040],[1484,1338,544],[1484,1338,666],[1484,1338,1032],[1484,1338,1070],[1484,1338,1105],[1484,1449,543],[1484,1449,938],[1484,1449,1042],[1484,1449,1070],[1484,1449,1104],[1483,1064,1034],[1482,1040,951],[1482,1061,1031],[1482,1446,950],[1482,1446,994],[1482,1446,1033],[1482,1446,1061],[1479,1332,659],[1479,1332,1034],[1478,1032,943],[1478,1330,665],[1478,1330,1031],[1478,1441,942],[1476,1438,986],[1460,1050,678],[1459,924,546],[1459,1049,640],[1459,1049,666],[1457,929,545],[1457,1043,633],[1457,1043,665],[1457,1073,665],[1457,1073,1043],[1454,1064,1034],[1449,1042,663],[1449,1061,938],[1449,1070,543],[1448,1039,657],[1446,979,950],[1446,1070,950],[1422,780,516],[1422,824,533],[1422,824,546],[1422,924,217],[1422,924,546],[1422,924,818],[1422,1021,608],[1422,1021,640],[1422,1021,666],[1421,1020,617],[1421,1020,634],[1420,784,517],[1420,929,215],[1420,929,824],[1420,1017,609],[1392,800,530],[1392,982,363],[1392,997,361],[1392,997,634],[1392,1288,824],[1392,1288,982],[1392,1288,997],[1392,1310,997],[1387,254,213],[1387,315,269],[1387,605,529],[1387,818,529],[1387,818,545],[1387,818,605],[1387,979,269],[1387,979,315],[1387,979,329],[1387,979,529],[1387,979,605],[1387,979,818],[1387,996,363],[1387,996,633],[1387,996,665],[1387,1008,916],[1387,1064,1034],[1387,1284,546],[1387,1284,606],[1387,1284,979],[1387,1284,1107],[1387,1305,529],[1387,1305,605],[1387,1305,818],[1387,1305,979],[1387,1305,996],[1387,1305,1009],[1387,1305,1034],[1387,1305,1064],[1386,528,514],[1386,779,514],[1386,779,528],[1386,817,543],[1386,817,630],[1386,915,885],[1386,994,199],[1386,994,215],[1386,994,514],[1386,994,543],[1386,994,630],[1386,994,817],[1386,1061,938],[1384,921,893],[1382,918,810],[1382,1009,810],[1382,1009,918],[1382,1280,545],[1382,1280,605],[1382,1280,918],[1382,1280,1009],[1382,1280,1106],[1382,1300,1008],[1381,917,888],[1370,784,496],[1370,818,545],[1370,850,201],[1370,850,780],[1370,982,577],[1370,982,665],[1369,255,215],[1369,633,608],[1369,779,514],[1369,780,516],[1369,818,529],[1369,824,546],[1369,855,200],[1369,855,248],[1369,855,516],[1369,855,784],[1369,980,318],[1369,980,332],[1369,980,608],[1369,980,666],[1369,1064,1034],[1369,1269,514],[1369,1269,516],[1369,1269,529],[1369,1269,608],[1369,1269,779],[1369,1269,800],[1369,1269,818],[1369,1269,855],[1369,1269,938],[1369,1269,980],[1369,1269,1034],[1369,1269,1064],[1366,204,199],[1366,301,200],[1366,584,514],[1366,779,514],[1366,779,584],[1366,780,516],[1366,780,585],[1366,1266,514],[1366,1266,516],[1366,1266,585],[1366,1266,780],[1366,1266,885],[1366,1266,939],[1363,585,441],[1363,1263,584],[1363,1263,888]]
def q5_3 : List (List Nat) := [[1484,1070,315,269],[1484,1070,779,514],[1484,1070,818,605],[1484,1338,1070,544],[1484,1449,1070,543],[1457,1073,1043,665],[1387,818,605,529],[1387,979,315,269],[1387,979,605,529],[1387,979,818,529],[1387,979,818,605],[1387,1305,605,529],[1387,1305,818,529],[1387,1305,818,605],[1387,1305,979,529],[1387,1305,979,605],[1387,1305,979,818],[1387,1305,1064,1034],[1386,779,528,514],[1386,994,817,543],[1386,994,817,630],[1382,1009,918,810],[1382,1280,1009,918],[1369,1269,779,514],[1369,1269,818,529],[1369,1269,855,516],[1369,1269,980,608],[1369,1269,1064,1034],[1366,779,584,514],[1366,1266,780,516],[1366,1266,780,585]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_3 : Verified tab5 i5_3 t5_3 q5_3 := ⟨by decide +kernel,by decide +kernel⟩
def i5_4 : List Nat := [1358,1357,1356,1355,1354,1353,1352,1351,1350,1349,1348,1347,1346,1345,1344,1343,1342,1341,1340,1339,1338,1337,1336,1335,1334,1333,1332,1331,1330,1329,1328,1327,1326,1325,1324,1323,1322,1321,1320,1319,1318,1317,1316,1315,1314,1313,1312,1311,1310,1309,1308,1307,1306,1305,1304,1303,1302,1301,1300,1299,1298,1297,1296,1295,1294,1293,1292,1291,1290,1289,1288,1287,1286,1285,1284,1283,1282,1281,1280,1279,1278,1277,1276,1275,1274,1273,1272,1271,1270,1269,1268,1267,1266,1265,1264,1263,1262,1261,1260,1259,1258,1257,1256,1255,1254,1253,1252,1251,1250,1249,1248,1247,1246,1245,1244,1243,1242,1241,1240,1239,1238,1237,1236,1235,1234,1233,1232,1231,1230,1229,1228,1227,1226,1225,1224,1223,1222,1221,1220,1219,1218,1217,1216,1215,1214,1213,1212,1211,1210,1209,1208,1207,1206,1205,1204,1203,1202,1201,1200,1199,1198,1197,1196,1195,1194,1193,1192,1191,1190,1189,1188,1187,1186,1185,1184,1183,1182,1181,1180,1179]
def t5_4 : List (List Nat) := [[1341,1041,955],[1340,979,660],[1340,1070,660],[1338,1032,943],[1338,1070,544],[1338,1073,666],[1332,1064,1034],[1330,627,540],[1330,1031,918],[1330,1031,939],[1330,1061,939],[1330,1061,1031],[1328,630,539],[1328,1028,915],[1328,1028,938],[1327,1027,936],[1312,639,361],[1310,633,608],[1310,996,608],[1310,996,633],[1310,1287,540],[1310,1287,633],[1310,1287,818],[1310,1287,996],[1310,1287,1103],[1308,638,357],[1307,315,269],[1307,532,269],[1307,532,315],[1307,606,544],[1307,640,363],[1307,924,606],[1307,1015,201],[1307,1015,269],[1307,1015,441],[1307,1015,544],[1307,1015,606],[1307,1015,924],[1307,1073,666],[1305,495,445],[1305,605,529],[1305,605,540],[1305,779,514],[1305,818,529],[1305,818,605],[1305,979,514],[1305,979,529],[1305,979,605],[1305,979,779],[1305,979,818],[1305,979,850],[1305,997,634],[1305,1009,885],[1305,1009,918],[1305,1009,939],[1305,1064,1034],[1305,1283,539],[1305,1283,817],[1305,1283,979],[1305,1283,1102],[1300,567,527],[1300,975,885],[1300,1008,888],[1300,1008,916],[1300,1279,602],[1300,1279,975],[1300,1279,1008],[1289,826,552],[1288,824,533],[1288,824,546],[1288,929,546],[1288,929,824],[1288,980,666],[1288,1021,640],[1288,1021,666],[1288,1073,666],[1287,818,529],[1287,818,545],[1287,982,665],[1287,996,633],[1287,996,665],[1287,1079,665],[1285,615,550],[1284,606,544],[1284,924,546],[1284,924,606],[1284,1015,544],[1284,1015,606],[1284,1015,924],[1283,630,539],[1283,817,543],[1283,817,630],[1283,994,543],[1283,994,630],[1283,994,817],[1282,815,541],[1280,605,529],[1280,605,540],[1280,975,939],[1280,1009,918],[1280,1009,939],[1280,1058,939],[1279,602,526],[1279,602,539],[1279,627,539],[1279,627,602],[1279,976,938],[1279,986,915],[1279,986,938],[1279,1061,938],[1278,601,537],[1270,532,269],[1270,802,468],[1270,802,533],[1270,802,546],[1270,1073,318],[1270,1073,666],[1269,495,445],[1269,779,514],[1269,800,476],[1269,800,530],[1269,818,529],[1269,855,516],[1269,980,608],[1269,997,634],[1269,1064,1034],[1267,591,246],[1267,591,532],[1267,924,546],[1266,560,495],[1266,585,511],[1266,585,529],[1266,585,540],[1266,780,516],[1266,780,585],[1266,850,516],[1266,850,585],[1266,850,780],[1263,556,511],[1263,584,514],[1263,584,527],[1250,575,255],[1250,575,315],[1250,980,332],[1250,980,666],[1249,495,254],[1249,529,468],[1249,577,318],[1249,790,775],[1249,979,217],[1249,979,329],[1249,979,440],[1249,979,468],[1249,979,529],[1249,979,850],[1249,996,633],[1249,1009,918],[1247,795,492],[1247,795,779],[1247,976,845],[1247,976,938],[1236,529,468],[1236,577,332],[1236,759,441],[1236,759,496],[1236,996,363],[1236,996,633],[1235,757,445],[1235,757,493],[1234,450,440],[1234,495,301],[1234,496,248],[1234,560,201],[1234,560,269],[1234,560,301],[1234,560,495],[1234,585,441],[1234,585,529],[1234,850,201],[1234,850,206],[1234,850,441],[1234,850,450],[1234,850,517],[1234,850,585],[1234,918,810],[1234,997,361],[1234,997,634],[1233,455,444],[1233,557,492],[1233,557,539],[1233,779,557],[1233,818,557],[1207,311,264],[1207,627,441],[1207,627,602],[1207,988,809],[1206,987,808],[1206,987,916],[1205,314,265],[1205,602,526],[1205,602,539],[1205,630,440],[1205,630,539],[1205,630,605],[1205,986,810],[1205,986,915],[1205,986,938],[1194,732,215],[1194,1179,361],[1194,1179,733],[1191,314,265],[1191,315,269],[1191,389,201],[1191,706,200],[1191,732,314],[1191,733,269],[1191,733,315],[1191,1176,265],[1191,1176,269],[1191,1176,314],[1191,1176,363],[1191,1176,665],[1191,1176,732],[1188,314,265],[1188,315,269],[1188,326,200],[1188,326,242],[1188,326,265],[1188,326,311],[1188,492,441],[1188,602,539],[1188,605,529],[1188,918,810],[1188,976,775],[1188,976,810],[1188,976,845],[1188,976,938],[1188,1064,1034],[1188,1173,265],[1188,1173,269],[1188,1173,315],[1188,1173,326],[1188,1173,529],[1188,1173,567],[1188,1173,605],[1188,1173,666],[1188,1173,810],[1188,1173,976],[1188,1173,1034],[1188,1173,1064],[1187,311,252],[1187,329,199],[1187,329,314],[1187,605,540],[1187,975,790],[1187,975,939],[1179,720,271],[1179,733,269],[1179,733,530]]
def q5_4 : List (List Nat) := [[1330,1061,1031,939],[1310,996,633,608],[1310,1287,996,633],[1307,532,315,269],[1307,1015,606,544],[1307,1015,924,606],[1305,818,605,529],[1305,979,605,529],[1305,979,779,514],[1305,979,818,529],[1305,979,818,605],[1288,929,824,546],[1284,1015,606,544],[1284,1015,924,606],[1283,994,817,543],[1283,994,817,630],[1279,627,602,539],[1266,850,780,516],[1266,850,780,585],[1249,979,529,468],[1234,560,495,301],[1234,850,585,441],[1191,733,315,269],[1191,1176,314,265],[1191,1176,732,314],[1188,1173,315,269],[1188,1173,326,265],[1188,1173,605,529],[1188,1173,976,810],[1188,1173,1064,1034]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_4 : Verified tab5 i5_4 t5_4 q5_4 := ⟨by decide +kernel,by decide +kernel⟩
def i5_5 : List Nat := [1178,1177,1176,1175,1174,1173,1172,1171,1170,1169,1168,1167,1166,1165,1164,1163,1162,1161,1160,1159,1158,1157,1156,1155,1154,1153,1152,1151,1150,1149,1148,1147,1146,1145,1144,1143,1142,1141,1140,1139,1138,1137,1136,1135,1134,1133,1132,1131,1130,1129,1128,1127,1126,1125,1124,1123,1122,1121,1120,1119,1118,1117,1116,1115,1114,1113,1112,1111,1110,1109,1108,1107,1106,1105,1104,1103,1102,1101,1100,1099,1098,1097,1096,1095,1094,1093,1092,1091,1090,1089,1088,1087,1086,1085,1084,1083,1082,1081,1080,1079,1078,1077,1076,1075,1074,1073,1072,1071,1070,1069,1068,1067,1066,1065,1064,1063,1062,1061,1060,1059,1058,1057,1056,1055,1054,1053,1052,1051,1050,1049,1048,1047,1046,1045,1044,1043,1042,1041,1040,1039,1038,1037,1036,1035,1034,1033,1032,1031,1030,1029,1028,1027,1026,1025,1024,1023,1022,1021,1020,1019,1018,1017,1016,1015,1014,1013,1012,1011,1010,1009,1008,1007,1006,1005,1004,1003,1002,1001,1000,999]
def t5_5 : List (List Nat) := [[1176,314,265],[1176,329,265],[1176,329,314],[1176,717,254],[1176,732,271],[1176,732,314],[1176,732,329],[1176,732,529],[1176,732,545],[1175,630,539],[1175,730,245],[1175,730,528],[1173,254,213],[1173,315,269],[1173,326,265],[1173,567,466],[1173,567,527],[1173,605,529],[1173,976,810],[1173,1008,916],[1173,1064,1034],[1172,528,514],[1172,566,468],[1172,566,526],[1172,566,539],[1172,1061,775],[1172,1061,938],[1166,706,200],[1166,706,248],[1166,720,215],[1166,720,410],[1166,720,545],[1166,733,269],[1165,332,317],[1165,709,247],[1165,718,255],[1165,718,546],[1164,707,246],[1163,300,245],[1162,299,243],[1162,557,492],[1162,557,539],[1162,845,776],[1161,301,200],[1161,301,242],[1161,556,441],[1161,556,450],[1161,556,540],[1161,584,514],[1154,408,216],[1154,718,255],[1154,718,315],[1154,718,546],[1154,718,605],[1153,252,242],[1153,329,199],[1153,329,215],[1153,329,264],[1153,388,329],[1153,410,217],[1153,410,329],[1153,633,608],[1153,706,254],[1153,717,199],[1153,717,254],[1153,717,514],[1153,717,706],[1153,732,215],[1153,732,329],[1153,732,529],[1153,1008,888],[1153,1008,916],[1152,285,213],[1152,285,253],[1151,284,215],[1151,284,252],[1151,529,468],[1151,845,790],[1151,1009,885],[1151,1009,918],[1147,255,215],[1147,410,255],[1147,633,608],[1147,692,200],[1147,692,389],[1147,692,516],[1147,732,215],[1147,732,271],[1147,732,529],[1146,204,199],[1146,301,200],[1146,301,242],[1146,301,265],[1146,389,201],[1146,389,301],[1146,395,206],[1146,395,388],[1146,584,514],[1146,584,527],[1146,706,200],[1146,706,204],[1146,706,248],[1146,706,301],[1146,706,516],[1146,706,584],[1146,733,269],[1146,733,301],[1146,733,530],[1146,1064,1034],[1145,276,200],[1145,276,204],[1145,276,265],[1145,492,441],[1145,492,450],[1145,585,441],[1145,585,511],[1145,585,529],[1145,918,810],[1079,1049,666],[1076,1046,660],[1076,1046,961],[1073,1043,665],[1070,315,269],[1070,779,514],[1070,818,605],[1070,1040,659],[1070,1040,951],[1067,1037,653],[1067,1037,950],[1061,1031,939],[1058,1028,938],[1021,640,363],[1019,638,357],[1019,929,215],[1019,929,315],[1019,929,605],[1019,929,824],[1015,606,544],[1015,924,217],[1015,924,468],[1015,924,606],[1015,924,818],[1009,918,810]]
def q5_5 : List (List Nat) := [[1176,329,314,265],[1176,732,329,314],[1153,717,706,254],[1153,732,329,215],[1146,706,301,200]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_5 : Verified tab5 i5_5 t5_5 q5_5 := ⟨by decide +kernel,by decide +kernel⟩
def i5_6 : List Nat := [998,997,996,995,994,993,992,991,990,989,988,987,986,985,984,983,982,981,980,979,978,977,976,975,974,973,972,971,970,969,968,967,966,965,964,963,962,961,960,959,958,957,956,955,954,953,952,951,950,949,948,947,946,945,944,943,942,941,940,939,938,937,936,935,934,933,932,931,930,929,928,927,926,925,924,923,922,921,920,919,918,917,916,915,914,913,912,911,910,909,908,907,906,905,904,903,902,901,900,899,898,897,896,895,894,893,892,891,890,889,888,887,886,885,884,883,882,881,880,879,878,877,876,875,874,873,872,871,870,869,868,867,866,865,864,863,862,861,860,859,858,857,856,855,854,853,852,851,850,849,848,847,846,845,844,843,842,841,840,839,838,837,836,835,834,833,832,831,830,829,828,827,826,825,824,823,822,821,820,819]
def t5_6 : List (List Nat) := [[996,633,608],[994,630,440],[994,630,468],[994,630,605],[994,817,543],[994,817,630],[992,627,441],[992,627,602],[992,779,627],[992,818,627],[992,921,893],[986,915,885],[982,577,318],[981,575,315],[981,824,575],[981,855,200],[981,855,784],[980,332,317],[979,315,269],[979,329,199],[979,329,215],[979,329,314],[979,529,468],[979,605,529],[979,779,514],[979,818,529],[979,818,605],[979,850,201],[979,850,441],[979,850,780],[978,326,200],[978,326,311],[978,795,602],[978,795,779],[976,845,776],[975,790,775],[929,824,546],[929,824,606],[924,818,545],[924,818,605],[855,301,200],[855,784,517],[850,585,441],[850,780,516],[850,780,585],[837,769,503],[834,766,502]]
def q5_6 : List (List Nat) := [[979,818,605,529]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_6 : Verified tab5 i5_6 t5_6 q5_6 := ⟨by decide +kernel,by decide +kernel⟩
def i5_7 : List Nat := [818,817,816,815,814,813,812,811,810,809,808,807,806,805,804,803,802,801,800,799,798,797,796,795,794,793,792,791,790,789,788,787,786,785,784,783,782,781,780,779,778,777,776,775,774,773,772,771,770,769,768,767,766,765,764,763,762,761,760,759,758,757,756,755,754,753,752,751,750,749,748,747,746,745,744,743,742,741,740,739,738,737,736,735,734,733,732,731,730,729,728,727,726,725,724,723,722,721,720,719,718,717,716,715,714,713,712,711,710,709,708,707,706,705,704,703,702,701,700,699,698,697,696,695,694,693,692,691,690,689,688,687,686,685,684,683,682,681,680,679,678,677,676,675,674,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,657,656,655,654,653,652,651,650,649,648,647,646,645,644,643,642,641,640,639]
def t5_7 : List (List Nat) := [[818,585,529],[818,605,529],[818,630,605],[817,627,602],[802,533,271],[802,591,217],[800,560,476],[795,779,514],[780,557,492],[779,528,514],[779,584,514],[759,496,248],[759,560,201],[759,560,301],[759,585,441],[745,487,238],[733,315,269],[732,277,215],[732,284,215],[732,329,215],[732,329,314],[732,529,468],[732,605,529],[730,528,466],[730,528,514],[730,566,440],[720,410,217],[719,408,216],[718,255,215],[718,301,215],[718,301,255],[718,314,255],[718,557,468],[717,254,213],[717,254,245],[717,284,199],[717,567,466],[717,706,254],[717,706,284],[717,706,492],[706,276,200],[706,276,204],[706,301,200],[706,326,200],[706,492,441],[706,492,450],[706,557,441],[706,557,492],[696,484,432],[692,301,200],[692,389,201],[692,389,301],[692,395,206],[690,228,200],[690,228,204],[690,585,441],[685,382,196],[684,221,195]]
def q5_7 : List (List Nat) := [[718,301,255,215],[706,557,492,441]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_7 : Verified tab5 i5_7 t5_7 q5_7 := ⟨by decide +kernel,by decide +kernel⟩
def i5_8 : List Nat := [638,637,636,635,634,633,632,631,630,629,628,627,626,625,624,623,622,621,620,619,618,617,616,615,614,613,612,611,610,609,608,607,606,605,604,603,602,601,600,599,598,597,596,595,594,593,592,591,590,589,588,587,586,585,584,583,582,581,580,579,578,577,576,575,574,573,572,571,570,569,568,567,566,565,564,563,562,561,560,559,558,557,556,555,554,553,552,551,550,549,548,547,546,545,544,543,542,541,540,539,538,537,536,535,534,533,532,531,530,529,528,527,526,525,524,523,522,521,520,519,518,517,516,515,514,513,512,511,510,509,508,507,506,505,504,503,502,501,500,499,498,497,496,495,494,493,492,491,490,489,488,487,486,485,484,483,482,481,480,479,478,477,476,475,474,473,472,471,470,469,468,467,466,465,464,463,462,461,460,459]
def t5_8 : List (List Nat) := [[630,605,540],[627,602,539],[591,532,269],[591,532,476],[585,529,468],[575,315,269],[566,526,511],[560,301,255],[560,495,246],[560,495,301],[560,495,445],[559,455,444],[557,492,441],[556,450,440],[532,315,269]]
def q5_8 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_8 : Verified tab5 i5_8 t5_8 q5_8 := ⟨by decide +kernel,by decide +kernel⟩
def i5_9 : List Nat := [458,457,456,455,454,453,452,451,450,449,448,447,446,445,444,443,442,441,440,439,438,437,436,435,434,433,432,431,430,429,428,427,426,425,424,423,422,421,420,419,418,417,416,415,414,413,412,411,410,409,408,407,406,405,404,403,402,401,400,399,398,397,396,395,394,393,392,391,390,389,388,387,386,385,384,383,382,381,380,379,378,377,376,375,374,373,372,371,370,369,368,367,366,365,364,363,362,361,360,359,358,357,356,355,354,353,352,351,350,349,348,347,346,345,344,343,342,341,340,339,338,337,336,335,334,333,332,331,330,329,328,327,326,325,324,323,322,321,320,319,318,317,316,315,314,313,312,311,310,309,308,307,306,305,304,303,302,301,300,299,298,297,296,295,294,293,292,291,290,289,288,287,286,285,284,283,282,281,280,279]
def t5_9 : List (List Nat) := [[410,301,255],[395,388,276],[389,277,228],[329,314,265],[326,311,264],[301,255,215],[284,252,242]]
def q5_9 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_9 : Verified tab5 i5_9 t5_9 q5_9 := ⟨by decide +kernel,by decide +kernel⟩
def i5_10 : List Nat := [278,277,276,275,274,273,272,271,270,269,268,267,266,265,264,263,262,261,260,259,258,257,256,255,254,253,252,251,250,249,248,247,246,245,244,243,242,241,240,239,238,237,236,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,218,217,216,215,214,213,212,211,210,209,208,207,206,205,204,203,202,201,200,199,198,197,196,195,194,193,192,191,190,189,188,187,186,185,184,183,182,181,180]
def t5_10 : List (List Nat) := [[277,228,200],[276,204,199]]
def q5_10 : List (List Nat) := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ok5_10 : Verified tab5 i5_10 t5_10 q5_10 := ⟨by decide +kernel,by decide +kernel⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def indices5 := (((i5_0 ++ i5_1) ++ (i5_2 ++ (i5_3 ++ i5_4))) ++ ((i5_5 ++ (i5_6 ++ i5_7)) ++ (i5_8 ++ (i5_9 ++ i5_10))))
def cs5_3 := (((t5_0 ++ t5_1) ++ (t5_2 ++ (t5_3 ++ t5_4))) ++ ((t5_5 ++ (t5_6 ++ t5_7)) ++ (t5_8 ++ (t5_9 ++ t5_10))))
def cs5_4 := (((q5_0 ++ q5_1) ++ (q5_2 ++ (q5_3 ++ q5_4))) ++ ((q5_5 ++ (q5_6 ++ q5_7)) ++ (q5_8 ++ (q5_9 ++ q5_10))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem good5 : Verified tab5 indices5 cs5_3 cs5_4 := (Verified.pair (Verified.pair (Verified.pair ok5_0 ok5_1) (Verified.pair ok5_2 (Verified.pair ok5_3 ok5_4))) (Verified.pair (Verified.pair ok5_5 (Verified.pair ok5_6 ok5_7)) (Verified.pair ok5_8 (Verified.pair ok5_9 ok5_10))))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem ix5 : firstList tab5.n = indices5 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all5_3 : tab5.allCliques 3 = cs5_3 := good5.three ix5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all5_4 : tab5.allCliques 4 = cs5_4 := good5.four all5_3
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem enumeration5 : (List.range tab5.n).map tab5.get = enumerate perm5 perm5 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def tbl5 : Lists := ⟨cs5_3,cs5_4⟩
end J.Cut.Ordered.Two.Local

namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def graph (_t : Nat) : GraphTable :=
  tab5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def listTab (_t : Nat) : Lists :=
  tbl5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def locals (t i : Nat) := if t < i then i-1 else i
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def hist (d : Nat) := (List.range 7).map (locals d)
structure Wing where
  u : Nat
  v : Nat
  outer : Bool
  t : Nat
  fill : Nat
  cross : Nat
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.g (a : Wing) := graph a.t
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.c (a : Wing) := listTab a.t
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.lift (a : Wing) (j : Nat) := coord a.fill j
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.rank (a : Wing) (j : Nat) := J.Cut.Ordered.Two.Local.level a.cross j
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.code (a : Wing) (j : Nat) := a.lift (locals a.t j)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.valid (a : Wing) (d : Nat) :=
  decide (a.t = 5) &&
  ((List.range 5).map a.code == ((hist d).erase a.u).erase a.v) &&
  (List.range 5).all fun i =>
    (List.range 5).all fun j => decide (i < j → a.lift i < a.lift j)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def respects (a b : Wing) :=
  (List.range 5).all fun i =>
    decide (a.rank i < 11) &&
    (List.range 5).all fun j =>
      (decide (a.rank i ≤ 2*j+1) == decide (a.lift i ≤ b.lift j)) &&
      (decide (2*j+1 ≤ a.rank i) == decide (b.lift j ≤ a.lift i))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
abbrev Key := Nat × Nat × Nat × Nat × Nat
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def allowed (d a b c e : Nat) :=
  decide (d = 6 ∧ a < b ∧ a < c ∧ b < e ∧ c < e ∧ (b ≠ c ∨ b = d) ∧
    (e < 6 ∨ d = 6) ∧ max b c = 5 ∧ min b c ≤ 2)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def keys : List Key :=
  (List.range 7).flatMap fun d => (List.range 7).flatMap fun a =>
  (List.range 7).flatMap fun b => (List.range 7).flatMap fun c =>
  (List.range 7).filterMap fun e =>
    if allowed d a b c e then some (d,a,b,c,e) else none
structure Scene where
  d : Nat
  a : Wing
  b : Wing
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Scene.key (s : Scene) : Key := (s.d,s.a.u,s.b.u,s.b.v,s.a.v)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Scene.valid (s : Scene) :=
  s.a.outer && (!s.b.outer) && s.a.valid s.d && s.b.valid s.d &&
  respects s.a s.b && respects s.b s.a
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
abbrev Masks := GraphTable
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Masks.look (B : Masks) (_n i j k : Nat) := B.fetch (400+55*i+11*j+k)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def acceptAt (G : GraphTable) (i p s j : Nat) :=
  union (fun q => union (fun t =>
    if compatible i p s j q (2*t+1) then G.raw j q t else 0) 5) 5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def expectAt (G : GraphTable) (i p s : Nat) :=
  acceptAt G i p s 0 &&& acceptAt G i p s 1 &&& acceptAt G i p s 2 &&&
  acceptAt G i p s 3 &&& acceptAt G i p s 4
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def test (B : Masks) (G : GraphTable) :=
  (List.range 5).all fun i => (List.range 5).all fun p =>
    (List.range 11).all fun s => B.look G.n i p s == expectAt G i p s
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def item (B : Masks) (n c v i : Nat) :=
  B.look n i (col v i) (J.Cut.Ordered.Two.Local.level c (sym v i))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def adjacent (B : Masks) (n c v : Nat) :=
  item B n c v 0 &&& item B n c v 1 &&& item B n c v 2 &&&
  item B n c v 3 &&& item B n c v 4
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def common (B : Masks) (G F : GraphTable) (c : Nat) : List Nat → Nat
  | [] => F.initial
  | x::xs => adjacent B F.n c (G.get x) &&& common B G F c xs
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def pairs (B : Masks) (G F : GraphTable) (c d : Nat) (L : List (List Nat)) :=
  L.flatMap fun xs =>
    (Low.visit F.lookup F.n F.lower d (common B G F c xs)).map fun ys => (xs,ys)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def joined (M : Nat → Masks) (a b : Wing) :=
  ((pairs (M a.t) b.g a.g b.cross 2 b.c.quads).map Prod.swap ++
   pairs (M b.t) a.g b.g a.cross 3 a.c.triples) ++
   pairs (M b.t) a.g b.g a.cross 2 a.c.quads
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.cell (a : Wing) (v i : Nat) :=
  if i < 5 then col v i + 8 * a.lift (sym v i)
  else if i = 5 then (if a.outer then 5 else 6) + 8*a.u
  else (if a.outer then 6 else 5) + 8*a.v
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.line (a : Wing) (v : Nat) :=
  digits 6 ((List.range 7).map fun i => a.cell v i % 64)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Wing.rows (a : Wing) (L : List Nat) := L.map fun x => a.line (a.g.get x)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def msg (s : Scene) (q : List Nat × List Nat) :=
  digits 42 (s.a.rows q.1 ++ s.b.rows q.2)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def rawList (M : Nat → Masks) (s : Scene) := (joined M s.a s.b).map (msg s)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def idx (x i : Nat) : Fin 6 := ⟨coord x i % 6,Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def square (x : Nat) : Rect := (idx x 0,idx x 1,idx x 2,idx x 3)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def whole (m : Nat) (h : Fin 6) := (m >>> (42*h.val)) % 4398046511104
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def aligns (m n c : Nat) :=
  (List.finRange 6).all fun h => whole m h == whole n (idx c h.val)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def aCount (m : Nat) : Nat :=
  (bif Nat.beq ((m >>> 30) % 8) 5 then 1 else 0) +
  (bif Nat.beq ((m >>> 72) % 8) 5 then 1 else 0) +
  (bif Nat.beq ((m >>> 114) % 8) 5 then 1 else 0) +
  (bif Nat.beq ((m >>> 156) % 8) 5 then 1 else 0) +
  (bif Nat.beq ((m >>> 198) % 8) 5 then 1 else 0) +
  (bif Nat.beq ((m >>> 240) % 8) 5 then 1 else 0)
def skipA (m : Nat) : Bool := decide (aCount m ≠ 3)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def scan : List Nat → List Nat → List Nat → Bool
  | [], _, _ => true
  | m::ms, c::cs, gs =>
    if c < 262144 then
      if skipA m then scan ms cs gs else
      match gs with
      | [] => false
      | n::ns => aligns m n c && scan ms cs ns
    else rect m (square c) && scan ms cs gs
  | _, _, _ => false
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def passes (M : Nat → Masks) (s : Scene) (cs gs : List Nat) :=
  scan (rawList M s) cs gs
end J.Cut.Projected.Batch2

namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local
def mask5 : Masks := tab5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem tested5 : test mask5 tab5 = true := by decide +kernel
def masks (_ : Nat) := mask5
theorem all_tested (t : Nat) : test (masks t) (graph t) = true := tested5
end J.Cut.Projected.Batch2

namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def commands (n word : Nat) := (List.range n).map fun j =>
  (0x102a220568c08d080d1102222056440b088163102c66058d408c8811a302c4605882c688 >>> (19*((word >>> (8*j))%256)))%524288
def scene209 : Scene := ⟨6,⟨0,6,true,5,0x58d1,0x87532⟩,⟨1,5,false,5,0x68d0,0xa7530⟩⟩
def cmd209 := commands 438 0x800000000000000000000000000000000000800000800000000000000000000000000000000000000000000000000000003000000000000030000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080808030303000000000000000000000000000000000000000000000000000000000000000000
def scene219 : Scene := ⟨6,⟨0,6,true,5,0x58d1,0x87543⟩,⟨2,5,false,5,0x68c8,0xa7510⟩⟩
def cmd219 := commands 149 0x80000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000003030008000000000000030000000000000000000000000000010000080808080000000000000003030000000000000000030000000000000000000000000000000008000000000000000000000b00
def scene236 : Scene := ⟨6,⟨0,6,true,5,0x58d1,0x87532⟩,⟨5,1,false,5,0x68d0,0xa7530⟩⟩
def cmd236 := commands 438 0x800000000000000000000000000000000000800000800000000000000000000000000000000000000000000000000000003000000000000030000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080808030303000000000000000000000000000000000000000000000000000000000000000000
def scene237 : Scene := ⟨6,⟨0,6,true,5,0x58d1,0x87543⟩,⟨5,2,false,5,0x68c8,0xa7510⟩⟩
def cmd237 := commands 149 0x80000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000003030008000000000000030000000000000000000000000000010000080808080000000000000003030000000000000000030000000000000000000000000000000008000000000000000000000b00
def scene245 : Scene := ⟨6,⟨1,6,true,5,0x58d0,0x87541⟩,⟨2,5,false,5,0x68c8,0xa7521⟩⟩
def cmd245 := commands 122 0x8000002020004040800000000000000000000030003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def scene257 : Scene := ⟨6,⟨1,6,true,5,0x58d0,0x87541⟩,⟨5,2,false,5,0x68c8,0xa7521⟩⟩
def cmd257 := commands 122 0x8000002020004040800000000000000000000030003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def scenes : List Scene := [scene209,scene219,scene236,scene237,scene245,scene257]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem scene_keys : scenes.map Scene.key = keys := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem scene_valid : scenes.all Scene.valid = true := by decide +kernel
end J.Cut.Projected.Batch2

namespace DiffWalk.Cat
def pairData0 (i : Nat) :=
  (bif Nat.ble i 281 then
    (bif Nat.ble i 140 then (0x633252b00018a89d13c90ac9700032648b13c9922c4c0018ab4253cd922c480018af4252a3344a700028674293c90ac9700018a91d0b63344ab00018a91d0ba48d126c0010cdab09c9922c4c0018cd1b0aa48d126c0018cd1b0aa332527000284746ca63346c2800294346ca62ad094c00294346cac90ac97000294346caa7421b48003242c6c9a7421a4c003342c689c98b094c0029d106cacd942c280018af444aa3325270002867448bcd066c280018d2b44aa7421a4c003362c44aa50d1a2c0018ab444bc9066c2c0018ab444bc9066c2c002943468b62ad094c0018cd1b0ac90ac9700018cd1b0ac90ac9700032419b0ba48d1a4c0018ab4253c90ac9700018ab4253c8866c4c0029234693c9846c2c002963448b433889b0002122bd12c908c9b00021a88d13c90ac9900029888d13c90ac9900032848b13ca122c4c0028874293c90ac9900020a91d0baa12344c0020ad1d0aa90d098c0021434acac508ec280020cd1b0aa348894c0033850b0a82ad094c0033850b0aa332529000284748ca82ad094c00294348ca833252b000294348caa7422348003242c8c9c50ae4280028cd190aca0b094c0028cd190ac50b23280028d118caa50d23280020af444aca122c4c0020af444aca122c4c0028d2344a83344ab00020a91d0b833252b00020a89d1383346c2800294348cac90ac99000294348caca122c4c0020cd1b0aca122c4c0020ab425382ad094c0020cd1b0ac90ac9900020cd1b0ac90ac9900020ab4253ce142c280020af444ac6a4242c002887448ba3325290002887448ba3344a900028874293a74423280020d2b44ace142c280029d108caa74223480020d2b252ce122c480029d088d222b6a40400088ac6c1662b004c0010ada901662b004c00108ac6c186b68050002a423701a908dc0400188ac4c186b6805000188ac4c185a02c4c00106a3b01422ac970002121ab1362a4642c001886c48b62b88950001886c48ba506a42c00188ac44b42b6a40400108ac6c162b46408002142c6c262b4a40400188ac4c162b481900021680b1385a02c4c0018463b0282b48170002941b902a506e408002066c4c262b481900018463b0282b48170002066c4c2848b1a4c0010ad990a850b1a2c00188ac44b42b689900019888b13422b096c001066c8ca42b66428001086c6ca82b45c28002066c4ca848b126c00108ac25b42b68990002121ab1342b689900010663b0a82b68950002941a90b82b68950002a61190b82b68950002066c48b8486ac4c0010663b0a62226c4c0018463b0a62b44a90002141ab0b848b1b480010ada909848b1b4800108ac6c982b25270002046c6ca89922c4c00188d1b0a42b6a42400108ac6c981ab094c002046c6caa486a44c002046c6caa5091b280020b116ca62b44a90002121ab138486ac4c0018889b1362b252900018889b1382b25270002921a913848b1a4c00188ac253a486a44c00188ac253a486a44c002066c29382b44a70002066c293a908c970002141ab0b62b25290002141ab0b8506ac2c0018891b0ba908c9700018891b0b62b44a900018891b0b82b44a70002941a90ba486a44c0018ad190a82c6894c0020b116caa506a42c002066c48b82b25270002066c48ba994242c00188ac44b62b46428002142c6ca622b094c002142c6caa992244c002142c6caa908c970002142c6ca622b094c0018ad190aa992244c0018ad190aa908c9700018ad190aa992244c00188ac253a908c97000188ac253a908c970002a648913 >>> (72*i)) &&& 4722366482869645213695
     else (0xa886644c002122c693a5a2244c00206ac253a988c9500020ada254848ad2700010662b0b848ada500018462b0b8486ac4c0018463b0a8506ec2800188d1b0a85a22c4c00188d1b0aad06899000188d1b0a848b126c001066c8ca421aca700010a9990ba886644c0010ad990a81ab094c002941b90aa5a2244c002941b90a621aca500018a9190ba988c950002a61190b86b68850002a65090ba906642c002142c68b82c6894c00294246caa906642c00188ac44b86b6885000188ac44b422ac970001066b90a62a8c9500018a9190ba508ca70002941a90b848ad27000108ab25c42226c6c0019223b12848ad270002121ab13419aca90002121ab13811aca700020689b1382b44a70002968891342a8c970001085ab0b86b68850002141ab0b850aca70002141ab0b85a22c4c002141bb0a62226c4c002141bb0aa506ca900018852b0b86b688500018891b0b62a2644c001846b90aa486a44c0010ada909a506e4280018ad190aa486a44c00108ac6c9a508dc280020ad170a82b64a50002989070ba508dc28002066c4ca42a8c9700010663b0aa508ca700020ad129c673212900010cda264422d096c00192348d2833489700032648913c988c9500020cda254622d094c00184748cac992244c0018cd190ac908c9700018cd190a662d084c00108b46c983368950003285070bc908c97000188744cac908dc240020d1a4c9c992244c0020d116cac992244c0020d1a253c908c9700032648913cd06899000214346cacd06899000188b4253611aca900018889b1342a8c970002921a913622ac950002141ab0b622ac9500018891b0ba508ca700020652b0ba506a42c0018a9190b42a8c970001086c6caa506a42c001886c48b83345c2800206744cacd0689900021d0849b873212700010ce225c4338897000212346934338897000106748ca8746884c0010d1a8c98742126c0010d1a8c963388950003241990b633889500018cd190a8746884c0018d118ca8742126c0018d118cacd0689900018d118ca8346894c003361190a81ad094c00204746cacd8464280020d116cacd0889700020d116cac906642c001887448b63388950001887448b6334642800188744cac906c99000206744cacd06a4240018d2348983364a50003241990ba48d126c0010ab425bcd0689b0002a43425ba3325270003121ab1342ad096c0019cc8b12a90d096c0018af4252c98b094c0028d1a25343364ab00010a99d0bcd0689b0002941ad0b42ad096c0010cd9b0ac98ac9500032611b0ba3325a50002847468bcd0689b000294346caa346894c0028d116caa7341c2800296344caa746884c003362c489c8866c4c0010cd9b0aa486a44c001086c6ca42b889700010662b0b62a8c950002141ab0ba486a44c001066b90a819aca50002941a90b622ac950002941a90b422d096c00106748ca6348894c0018d118ca83368950003261190b6334642800214346ca622d094c00214346ca8346894c0020d116ca633252900018889d134336899000212346d2c992244c002067429383344a70002067429363344a900018891d0b848d1a4c00106748ca848d126c00184748ca87421a4c0010d198ca622d094c0018cd190a8332527000204746cac908c97000214346ca6332529000214346cac994242c002067448b83325270002067448bc906642c0018d2244bcd0664280018d2344ac906642c0020d1948b83344a70003261190ba506b42c0018a91d0ba48d1a4c0010cd9b0acd06ac240018d2b489 >>> (72*(i-141))) &&& 4722366482869645213695)
   else
    (bif Nat.ble i 422 then (0xa906e40400206ac4c182b49c0400206ac4c166b48090001089bb0186b4807000106a3b01673012900010cda064873012700010ce205c87301a5000106748c24338817000106748c24336819000108746c26748804c0010d226c163388150001887448383368150002067448383345c0800206744c2cd089c040018d224c18746804c0018d2348166b012900010ada06442b681900022440b1ba908c170002a64091342b88170002a640913a990244c00188ac053a908c17000188ac053a988c1500020ada054422b016c001066c8c286b01270001846c8c286c0126c0010b1a8c1622b014c0018ad1902622b014c002142c6c2ad8464080020b116c262b46408001886c4c282b45c08002066c4c282b45c0800296244c2a990244c00108ac6c1a990244c0010ada90186b68050002142c6c286b680500018ad1902c906c1900018cd206487301a500018ce20548730127000184748c28740126c0010d1a8c1622d014c0018cd19024336640800108746c2662d004c00108b46c1c908c17000214346c2cd8464080020d116c26334640800188744c2c908c17000188744c2c908dc040018d234818740126c0018d23481c908dc040020d1a4c1c908c1700020cd205cc988c1500020cda054433681900010663d02633481900018463d02422d016c00106748c2622d014c00184748c28746804c0010d1a8c18744806c0018d128c18336815000204746c281ad014c00204746c2cd84a4040020d126c18334817000206744c2c906c19000206744c2cd06a4040018d23481cd06a4040020d1a4c1433681b0001066bd02633481b0001846bd02a990344c0010adad0162ad014c0018cd1b02a746804c0033611b02a336815000284746c2c90ac17000294346c2c50b1b080028d116c2a50d1a0c0018ab4443a91d006c0018af4481a334817000286744c2cd066c080018d2b442cd06ac040018d2b481a746804c003362c481c98b13040028d1a4c1a7401a4c0010d2b681c8066c4c002903469362b489900018463b0a82b489700020652b0b42a25b90001066b2a4648ad29000106ab26442a26370001086b29c86b212700010ae225c648ad2900019222b13621aca500018852b0b819aca500020652b0ba5089c2c0020a9170b62b46428001886c4ca82a45c2c002066c48b41aac9900022211b1b422ac970002a219913a486a44c0020b1a25382b25270002045ab0bad068990002141ab0bad0689900018891b0b62a4642c002142c68ba486a44c0020b116ca82a45c2c002962448b62a25390001846b2a4a506ca900018ad12a4a906c9900018ad226462a26350001886b294848ada5000188ab25462a2644c001886c29386b21a500018ae2254421aca70001085ab0b811aca70002045ab0b81a26c4c002045bb0a86b21a500018891b0ba906c9900018891b0b8486ac4c00188d1b0a42a6642c001086c68b8484ac6c0010889b1b82a25370002046b29ca908c9700020ad225c82a25b50002066b294a588ca500020ad9294419aca900010662b0b42226c6c0010663b0a611aca900018462b0b622b094c001846c8caa588ca50002961290b848d126c00108b425bc908c9700020cd225c848d126c00106748cac908c970003241990bc988c950003261190b4348896c0010d198cacd0889700020d1948bcd8889500020d1168ba886744c0010ad9d0aa884746c0018ad1d0ac50b1a2c0028d1168bc58b122c0028d1948b66b212900010ada26466b212900019888b13ad0689900022648b13 >>> (72*(i-282))) &&& 4722366482869645213695
     else (0x222b014c0011ac090aa888c1500010889b03a910242c000846b902222b014c0008ad1902891b002c0008ad2901a888c150002a211903891b002c0010ac9902a908c130002a40990322a8c150000886c4c2840b132800088ac4c1a910242c00088ec48142b26408002122c4c242a8c130002122c4c286c01328002a2244c1a912240c00108ac243848b130800108ec242ad12240800108ec242a910242c00108ec24286b21408002142c2c282b481300029424283222ac150000846b90222a8c1500008463b0288026c4c0008463b02422b012c002122c4c2a888c150002122c4c2a910242c00108ac04ba888c150002a44090b422b012c0010ac9902a888c1500010ac9902a888c15000108ac04b42a8c1300010a89903422ac1300010889b03a910242c0010ac9902a88913040010ae4281888b130400108ec281a919002c002a2244c1891b002c002222c4c1a990242c00188ac04b22a8c1700008663b02622ac1300018889b03a888c1700018889b03222ac170000866b90286c6c028002a21b90162a8c1300018a89903a990242c0018ac990222a8c170000886c6c2a888c170002122c6c282c6812c0029223702622b012c002922370286c01b28002a2246c1ad92240800188ec242ada2240400188ec281a486e4080018ac9902622b012c0018ac9902a888c1700018ac9902a888c17000188ac04ba888c1700021680b0b622b012c002122c6c2a886c1900019880b0b22a8c170002901a90ba888c170002a64090b66202c2c0019223b0222a6c190000885bb0286b68030002121ab0385a02c2c002121bb028486ac0c0018889b038486ec0800188c9b0285a02c2c00188c9b0281aac1300020689b03888b016c001922c8c266b024280008ada90181ab012c002921b902a5a0242c002921b90266c8c028002b21a90162b26408002122c6c286b68030002122c6c266b02428002222c6c1a488dc080020ac9702a989012c0020ac970286b680300021ac870286b21c080018ae4242ae221c040018b23281a5a0242c00206ac04b6408ec2800086a3b018406ec28000889bb01663b0028002a21b901a6221c0c00188ac243aa321c0400188ec281a5a2240c00206ac2438486f40800188c9d022338817000086748c2674023280008d1a8c16748c028003321a901662d002c003321a901622d012c0018cc99022336819000088746c2840d1b2800088b46c1c888c17000212346c263388130001887428385ad002c00188f4281833681300020674283ce121c080018d23242ce221c040018d23281c992240c0020d1a243c886e4040020d1b281c888dc040018d23281c5a0242c003121b90289902c4c0010663b0242a8c1700010663b02622ac1500018891b03a990244c001066b902422ac170001066b90262a8c1500018a9190342a8c170001086c6c262a8c150002142c6c2a908c170002142c6c282b6815000294246c2a508dc08001886c4c2422ac1700019880b13a908c1700020ad205c62b4819000188ac05386b01a50001066c8c2622b014c001846c8c242b66408001086c6c286b4807000108ac6c1ad06a40400188ac4c186c6804c0018b23481a908dc040020b1a4c1ad06a4040020b1a4c141aac1900021680b1386b012700010ae205c42b681900019880b1366b012900019880b1386b012700021680b1385a02c4c00188d2b01a508dc080020ad170285ab004c00188ec481a508dc08002066c4c2 >>> (72*(i-423))) &&& 4722366482869645213695))
def pairData1 (i : Nat) :=
  (bif Nat.ble i 371 then
    (bif Nat.ble i 185 then (0xa90d1b0400188b4253a90d1b040021cc849ca90d1b040018cd226462bd1204003341a264a90d1b04003341a26462bd120400336484a4a90d1b0400336484a4cd8b12040020d1a253c90b1b040032648913a746804c0032648913cd8b1204003384849ccd06ac04003384849cc90b1b04003242325ca746804c003242325ca58d1308003262325462ad130400328484dcc90adc040020cda254a74693000032663214874ad200002122b49c874ad200002a2118dca62d004c00292126e4874ad20000188ab254874ad200002a6488d482ad13040020a894dca748d2000010aa325ca748d200002922349ca748d2000018aa325442ad230400324488dc42ad23040010ce225c42ad23040010cc96a442ad23040021cc849c42ad230400322118dc874ad200003389121ccd08ac0400336484a4874ad200003341a264874ad20000336484a48334ac0400324486e4a748d2000020d1a253834ad204003384849cc90ae40400328486d4c90ae4040018ce225482ad130400326484e4a748d200003385a214a748d200003384849c42ad23040032211b1ba11d2308003122b49c42ad23040032448b1ba50d23080029cc849ca90d2304002a43425ba90d2304003341a26ca348d2040032ad025c421af40800322194ec82b4740800336484aca508f4080018cd12ac42ad23040032219b1342ad2304003222b45c42ad2304002923449b83346c080029cc8694a11d2308003122b694c908ec040018ab425382bd120400336484aca348d204003262c253a348d2040032648b13a348d204003121ab13cab424040032ad025ca50d23080032419b0bc90ae4040029cc8694a50d23080029cc869483346c08003262b25482ad1304003262b254874ad200002ad1121ba748d2000033a9121c86bd1a00002a2118dc86ad1b000010aa325c86ad1b000010a896e486ad1b000021a886d4a62d1b0000108ab25ca62d1b0000298886d4a7489b0000292226d4622af40400324096e486ad1b0000322116e4a62d1b000020cd129c82ad1b04003142329c622af40400326484e4622af40400322116e486bd1a00003322245c86bd1a0000332116a462ad23040018cc94a4874ada00003388845ca62d1b000032648913c98ae40400328484dc86ad1b000021cc849c86ad1b0000324096e4a62d1b000020cda25482ad1b04003122349ca748da000033848694a7489b0000328486d462a8f40400324096ec621af40800324096ec62ad2304003222b45c83366c08003222b45c6338ac04003222b45c62ad23040032219b136338ac040032219b1386bd1a00002a43425ba22d1b04003142b29ca19d2308003142b29c621af4080029cc849c62a8f40400326484ec62a8f40400322116ec621af40800322116ec83366c080029cc849c62ad230400292346936338ac04002923469386ad1b000032648b1362ad23040032648b1362ad2304003122b49c62ad23040029cc849c62ad23040032211b1ba62d006c0032211b1b62ad2304003242b25c83366c08003242b25c6338ac040018ab42536338ac04003242b25ca62d1b000029cc849c6338ac040029cc849ca7489b000032ac845ca7489b000032ad025c62ad23040032419b0b6338ac040032419b0b86bd1a00002a674213a22d1b04003122b49ca19d2308003122b49c82ad1b040029cda21482ad1b040029cc849ca58d23080029cc849c874ada00002ad19213874ada00002ad0845ba748da000033a8845c86a0346c00322118ec819af40800324098ec62a8f4040021cc84ac622af4040029cc84a4834ada040033a88464cd88ac040033a88464a21d1b080028cd12a4a21d1b08003142b2a4834ada040033848b12cd88ac040033848b12834ada04003242b264834ada04003342226c819af4080029cc84a4a588f40800328484ec819af40800322118ec82b6b40400338484ac622d2b040021cc84ac82ad1b040020ab425382ad1b040032848b138336ac040032848b1382ad1b04003122b4a482ad1b04003242b26482ad1b040029cc84a4a3489b040033a9026482ad1b040033a90264a22d016c003122b4a48336ac040020ab4253a62d006c003242b2648336ac04003242b26462ad23040029cc84a48336ac040029cc84a4a62d006c0029cc84a482ad016c00324098eca748806c0032ac8464a22d1b0400288b4253ca0b1b040032a48913a346a3040031ac84a4834ada040033a90264cd88ac040033a9026482bd1a04003388846c82bd1a04002a87421382bd1a040032ac8464a21d1b080028ce2254a21d1b08003122b4a4834ada040033850b0acd88ac040033850b0aa348da040032ac8464 >>> (72*i)) &&& 4722366482869645213695
     else (0xcc86ac040010a898dccc86ac040020a894dccd922c080021a884dc63326c08002a4098dcc886ec040020ac949c62bd0908002a42325c634ac90800298886d462bd0908002a6488d462bd09080021ac849c62bd0a04002a2116e462bd0908002a6484e4a88d1b04002a2116e4634ac128002921a913a7421b080018aa3254a7421b08002942329cc88b1b04002921a913cc8b1a040010aa325cc88b1b040010ae225cc88b1b040020ad225ca7421b080020ada254a7421b0800298c849ca7421b0800298886d4c88b1b04002922349c874aca00001066b2a4834aca0400292224dc82bd0908002a8484dc874aca00001846b2a4834aca0400292226d482bd0908002a8486d4cc88ac040010a896e4c888ec040021212b1bc888ec040010ac96a4cc88ac040018a894e4c888ec04002121ab13c888ec0400292126e4c888ec040018ac94a4c88b23040010ada264c88b23040018ad226482bd0a04002942329c82bd0a0400298884dca748ca000020a894dc82bd0a0400298886d4a748ca000020a896d4a88d2304003322245ca88d230400332116a4a88d2304002123449ba88d23040010cda264a88d23040021234693a88d23040018cd2264ab422304003388845ccc88ac0400332194a4a740232800332194a4833b090800328484dccc88ac0400332116a4a740232800332116a4ab422304003341a264ab42230400336484a4833b09080032623254833b090800328486d4834ac9080033848694a74223080033848694cea224040020d1a253cea22404003384849ccea224040033848694cab2240400328486d4834ac908003384849ca7422308003384849ca888f40400332194aca888f40400332116aca348c9080031ac8694ab422304002ad0845bcea224040033a8845ca348c9080031ac849c4346a304002122b49c63446308002a2118dc4346a304002a2118dc611d2308002122b49c622d014c002122b49c622d014c002a4096e4422d1b040019ac84a4422d1b04002a4486e481ad014c00292128dc6348d108002a22345c83445b080020ad129c83445b08002942329c8346814c002942329c419d23080010a898dc419d2308002a2118dc611d23080018a898d46348d204002121ab13622d014c00292126e46348d2040018ac94a4850d1b08002a4096e4621d13080018a894e4623d12040021688b13623d1204002b41a264623d1204002a41b264623d1204002b6484a4819d130800298884dc819d13080020a894dc422d1b0400108ab25c422d1b04002122b49c4336a404002122b49c4346a304002122c49b4346a3040010ada2644336640800292224dc4348da04002a2199134348da04002a22345c83469304002942329c8346930400298884dc622d130400298884dc8346d20400296889138346d20400298c849c623d120400298c849c621d1308002942329c63346408002942329c850d1b080021a886d4633464080021a886d483445b08002a62325483445b08002a8486d487401b48002122c6d287401b48002a22345c6348d20400188ac253cd06a40400188ac2536348d204002a648913cd06a404002a6489136348d204002a42325ccd06a404002a42325c6348d2040021ac849ccd06a4040021ac849cc9091b040020b1a253c9091b0400298c849c6348d204002941a90b6334640800292226d46348d2040018aa32546348d108002a41990b6348d1080021ada2146348d1080021ac86946348d108002a66321483469304002942370a834693040020ada25442bd1a040010ac96a44336ac04002122b49c63346c08002a2118dc4336ac04002a2118dc62bd1204002a4096e4a90d1b04002a4096e466bd12000019ac84a466bd1200002a4486e4a5ad004c00292128dca50d1b08002942329cc90b1b04002942329c42ad1b040010aa325c42ad1b040010a896e44336ac04002922349c42ad1b04002922349c62ad13040021a884dc62bd12040018ac94a462ad13040018a894e462bd12040021ada21462bd1204002a66321463346c0800298886d463346c08002921a8d4634ad204002921a913a50d1b080020a896d4a50d1b0800298886d462bd1204002968891362bd1204002a42325c62bd12040021ac849ca746804c002921a913a746804c002922349cc90b1b0400188ac253c90b1b040021ac849cc98b13040029623294633b1204002941a90b633b12040018aa3254a74693000020ada25442ad1b0400324486e4a58d120c00328486d44336ac040010cda2646334ac0400324488dc633b1204003242325c633b12040021cc849c634ad204003341a264634ad20400336484a466bd1200003345a224 >>> (72*(i-186))) &&& 4722366482869645213695)
   else
    (bif Nat.ble i 557 then (0xc88b1304002989b014a744802c002989b014cd0b0a04002a663014cc8b1204002a45b024a74213080029423702a74213080020ada054cd0b0908002989b014cd0b090800298d201cc88b130400296a3014a744802c00296a3014cd0b0a04002a8d101c43326c0800324406e443326c0800324408dc43326c0800326408d442ad012c00320118dc42ad012c00328406d442ad012c00320116e4cc8b1204003346201ca48d120c00328406d4a48d13080018ce2054a48d120c00326408d4a48d13080020cda054cd0b0a040033662014cc8b1204003345a024cd0b0a04003385a014cd0b0a04003389101c6488f408002a4406e4648d23080019ac04a46348c128002a42305c6348c1280021ac049c83425b08002a8406d487400a6c0010ada06463426308002a4408dcd086a304002b6404a4cc86a40400198ac013cc86a404002a64091387401b28002a640913cc86a404002a46301ccc86a4040021ac049c87401b280021ac049c6348c9080021ada01487421b080021ada01487421b080018ae205487421b0800188ac0536348c908002a66301487421b08002a66301487421b08002a42305cd188c908002b85a0146348812c002a8404dc6348ca040021ada0146348ca04002a663014c488dc080020ada0548346812c0020ada05463326c0800326404e463326c0800326408d463326c0800324408dca48d1b080032640913a48d1b080010ce205ca88d1b04003389101ca88d1b04003345a024a48d1b080020cd205c63326c080021cc049ccd8b0908003385a014cd8b0908003389101c62ad012c00328404dc63326c0800328404dccc86ac0400336404a4cab21c04003266301483326c0800328404dc83326c0800328406d4a488f40800326404e4a488f40800324406e4a48d23080010cda064a48d23080018cd2064ab422304003389101cab422304003345a024ab422304003365202483326c0800318806d483326c0800324406e4cea22404003385201c83326c0800318804dc83326c0800326404e4cea22404003385a01422ad2304003202b45c848af40800326404ec848af40800324406eca888f40400336404aca48d23080032640b13834ac9080033a9101ca33264080031a806d483326c080029cc049ccc88ac040033a8045ca348c9080031ada014ca122c0c0032419b03a88d2304003345a02ca33264080031a804dca74223080033a99014ab422304002ad1101ba74023280029d0049bcea224040033a9101ca348ca040032ad101cd0845b08002a2116e4d0845b080020ad129cd0849b0400292126e4d1025b08002a4096e4d106c90800298884dcd1025b080020a896d4d1025b080020ac949c434263080010a898dcd088d2040018ac94a4d108ca040018ad12a4d108ca04002a6484e4d108ca04002942329cd108ca0400298884dccc84640800292226d4d088d2040020ac949cd088d204002922349c434aca0400292126e442bd0908002a4486e4434aca0400292128dc42bd0908002a4488dcd08ad2040010a896e4434ac908002a2116e4434ac908002122b49cd08ad2040010a898dc434ac908002a2118dccd026c080018a898d4cc84ac040018a898d4cd026c080020a896d4cc84ac040020a896d4d10aca04001886b294d10aca04002066b294cd0b0908002941a90bcc8b12040018aa3254cc8b120400292226d4cd0b09080018aa3254c88b13040018ae2254cd0b0908002942270bcd0b09080020a9b254cc8b12040020a9b254c88b13040020ada25467402328001922b4a4848d1b080010a896e4848d1b08002122b49c6348ca04002921a9136348c908002a219913634263080018a898d46348c128002121ab136348c1280018ac94a463426308002a4098dc6348c908002b41a2646348c9080021ac849c622d012c002921a4e4848d1b08002a2116e4622d012c002a2116e46348c908002b6484a4cc86a404002122b49cd086a3040010ada264cc86640800292224dccd922408002942329ccd92240800298884dc6348c9080021a886d487421b080021a886d4d188c908002a623254d188c908002a8486d46348c9080018aa32546348c908002a42325c87401b2800188ac25387401b28002a42325ccc86a404002921a913cc86a404002922349c83425b080020a896d483425b080020ac949c83425b08002922349c8346812c002922349c8346c9080020a9b254634aca04002921a4e462bd0a0400296884e4a88d1b04002122b49ca88d1b040018ac94a4634aca04002921a8d4634ac908002a2198d4633b0a04002921a913a88d1b04002a22345ca88d1b040010ada264cc86ac04002922349c >>> (72*(i-372))) &&& 4722366482869645213695
     else (0x47401b28002a240913211d1b080029023294211d1b080008ad2064419d0a0c00298804cc648d120c002a4408cc211d1b0800088ab054211d1b08002102b29423445b08002102c29323449b040022ac901463444a0c0021ac0294419d0a0c0021ac0294419d0a0c0021a804cc43425b080022ac901443425b08002102c48b43425b08002a44090b4346812c002a44090b43425b08002902329443425b08002a22305443425b080021ac02946342520c0021ac048c23345c08002902329423469304002a0232542346d204002a8c02544346812c00108ac04b43325c080021a804cccc845c08002a2230544346812c002a223054634253080021ac0294cc845c080021ac02944346812c0021ac02944346ca040022ac9014cc849c040022ac90144346ca04002a8c9014cc849c04002a8c9014cc849c04002a8c02544346890c002a46300c4346c908002a8d100c4346c908002246c00b4346c908002a8c02544346ca04002246c00bcc849c04002246c00b63444b08002a42304c4346ca040021ad200c4346ca04002a46400bcc849c04002a46400b4346ca040021ac0294c9025c0c00298804cc219d1308002902329c648d1308002a22305c43425b08002a22305c43425b08002b21a06441ad012c0021ac029c611d0a0c00298806cc6342520c00298806cc6342520c002a6408cc611d0a0c0021ac029c634253080021680b0b6344812c0021680b0b219d1308002102b29c23445b08002102b29c6342530800298c029c6344812c00298c029c41ad012c00298c029cd086d204002a8c901c611d0a0c0021a806cc6342520c0021a806cc6342530800188ac04b63425308002968090b6344812c002968090b63425308002a64090bd1025b08002a64090b63425308002902329c63425308002a22305c634253080021ac029c23445b08002902329c6344812c00188ac04b6344812c002a22305c43425b080021ac029cd0845b080021ac029c6344812c0021ac029cd0849b040022ac025c63425308002988070bcc845c08002988070bd0849b04002a8c025cd106c908002266c00bd106ca0400216ac00bd106c908002a66400b221d1308002902329c848d13080021ac029c422d012c0019ac02a4221d1308002901b2a4422d090c002a66300c848d120c00188ab04c848d13080021680b0b87400a4c002a21b064848d1308002a21b064811d0a0c00296808cc434263080019ac02a42348d2040022ac025c83425308002968090b8342530800298c029cd088d204002b88901c2348d204002a64090b2348d2040019ac090a2348d204002901a90b8740122c00188ac04bcc84a4040022ac025c8342530800206ac04b83425308002988070b83425308002a84070b4348c908002a66300ccd0909080021ada00ccd090908002a66400bd108ca040021b1a00b22bd1204002a02325c22bd1204002a01b264cc8b1204002a8c901cc90b090c002989b00ccd0b0a0400216ac00bc90b090c00296a300ca910342c0021680d0b22ad014c00320098dc234ad204003388025ca342530800318c029ccc8b1204003388901c42bd0a04003388901ca48d1308003264090b22ad014c00320096e422bd1204003301a26443326c080021cc029ca50d0a0c00328406cca88d13040033689024a50d0a0c00326408cccd0b0908003385a00ccd0b0a040021d1a00bc88b13040021d1a00bc90b090c003266300cc88b130400328c901c67400a4c002a4408dcd0845b080010ada06463444a0c00298806d463444a0c002a6408d4d0849b04002a4406e4d0845b0800108ab05c43425b08002102b49c63444a0c0021a806d4d0845b08002a64091343425b08002902349cd1025b080021a806d4d1025b080021ac049cd1025b0800298806d4634253080018aa3054d086d204002a45b024d106c908002989b014d106c90800298d201cd106ca04002a8d101c83425308002a8404dc87400a4c002a4406e443426308002a6408d487400a4c0018ad20644348812c002a8406d4d088d20400198ac0134348ca04002a46301cd108ca040021ada014cc84a404002a663014834253080020a9b054834253080020ad205c83425308002a42305c8342530800298804dcd088d204002a46301cd088d204002b45a024d108ca04002a663014d108ca04002b89101c42bd01280019ac04a442bd0128002a4406e442bd0128002a4408dc42bd0a04002a46301ca88d1304002a46301c42bd0a04002a45b024a88d1304002a45b024cc84ac04002a4406e4cc8b120400198ac013cc8b1204002a46301ca7421308002941b902a74213080018ae2054cd0b0a040021ada014 >>> (72*(i-558))) &&& 4722366482869645213695))
def pairData2 (i : Nat) :=
  (bif Nat.ble i 185 then
    (bif Nat.ble i 92 then (0xcd16ac00002a4746c0ab344070002a674013a99d004c0018cd2b01cd06ac04002a4346c1a99d004c002a4346c1c99b004c0029d1a013cab440700029d1a013a73680500029cd0702a73480700018cd2b01c99ac0500029cda014cab45c00003266c4c0c91ac0700029cd201ca73012700032640b13cab44070003266c013a99d004c003341ab01cea440700029d1a013c908ec040020cd2b01a73480900020cd2b01c91ac0900029cd2024cea440900029d22013a748804c0033422b01ce2440b0002a4348c1c6202c4c00288b4053c91ac0900010ce2b01a62d004c0020cd1b0286bd00480033422b01ce2440b00021af4012ca1b004c0032ad0901ca1013b00010ce206cce2440b00029423d02ca1013b0003242306c86ad004c0010ce2b01ca102c4c0010ce2b01a73012900010ce2b01c6a023500028ce2054ce2440b000298b4013cab44090003286c013cab440900032423b01c6b012900031880b13ca1b004c0029d22013ce246c00002ad118c0cea46400003386c480a73012900032840b13ca1ac0500029ce201486ad006c0018ce2b01ca101bb00018ce206cc998ec000021cdab00c6a023700018ce2b01ca102c6c0018ce2b01c99ae4000029cda900cab66400003286c6c0a73880700018ce2b01ca1ac0700018ce2b01a7301a900018ce2b01cd98ac00002a6748c0c6a023700028ce205cce266c00002ad198c0cea66400003386c680c998c0b00021cda02cc98ac1900028cda064c99ac0900029d2201bcd9880b00029d2201bc988c1b00020cda06cce1680b0002a623d01873680b0002a674023c6a8c0700020cdab01ca1ac0700020cdab01c6a01b900020cdab01c988ec040020cdab01a73680900020cdab01c99ac0900020cdab01c99ac0900018ce2b01c99ac09000298b401bc62ac0700028cda901ca98c0700028cda901c6b6809000318ac01bce2640b000298b401bcd88ac04002a6348c1c58ae4080028cd9902a748806c0033622b01cea640900033622b01cab640900032623b01c99023b00021cc06acc99023b00020cda06ca736809000298b401ba33681900031880b1bcab64090003286c01bca1ac0700029ce201ca73680900032623b01c99ac0900029cda024cab6409000298b401bc6a01b900028cda064cea640900029d2201b >>> (72*i)) &&& 4722366482869645213695
     else (0xcea240900029d2200bcea240900021ab400bcab240900029d2300acab240900021af400aa62d002c0033888b01cab009900029d008caa62d002c0032ac8901cea26400003386c280a7300a90003222b06486bd00280033222b01ab3009900021cc0b0ace102c280029d008cacea009900029d008caca1b002c0029cc8902ca1b002c0029d2200bce122c080029d088c2a748802c0029d088c2cea009900033840b0aca1ac0300029ce200ca748802c0033848b02ce2009b00021ac0d0a874ac0280033888b01ce1b00280029d2300ac62b002c0031ac89028730127000188b4053c910237000188b4053cd06819000188b4053cd90129000188b4053cd16809000198b4013c91023700020cd205cc990244c0020d1a053c908c1700020d1a053873012700010ce205c87301a500018ce2054c918c0700021d1a013c9101b900018cd2064cd1680900021d1a013c906c1900018cd2064ca34407000216b4013cda4409000216b4013899d004c00224346c1c908c1700020cd205cc990244c0010cda901873012700010cda901cd9012900021d0049bca1013700010ce205cce2011700021d00693ca344070003241b901c908c1700018cd1902ca1013700018cd1902873680500018cd1902c998c0500018cd1902ce1680500033611902ce20117000336409128746804c003341a901ce244070003341a901ca3440700032664013ce101270003341a901ca101b500018ce2054ce168050003341a901ce2011700033419902ce2640500033419902cd9424080021d106c2c998c0500032423701c91023700021cc049c873012700032640913c998c0500021cda014cd901290003341a064c908c1700032640913ca101370003242305cce2440700021d1a013a91d006c0019af4012c9902c4c0010cdab01a73012700010cdab01cea44070003341ab01cab44070003241bb01c9902c4c003241bb01c906ec040018cd2b01a73680500018cd1b02c91ac0700029d1a013cab4407000296b4013cab640500032ad0701a7301270003242c6c1a7368050003242c6c1c99ac0500018cd1b0266ad004c0010cdab01c9102c6c0019cc0b12a7348070003266c013a73680500032611b03c8046c6c002903449bc99b004c003242c6c1a746804c003341ab01ab44406c003341ab01 >>> (72*(i-93))) &&& 4722366482869645213695)
   else
    (bif Nat.ble i 278 then (0x8746802c00338887018746802c003321a901c6201c2c0020d1a04bca101c2c003262404bc88ac1700018ab404b66bd0028003321ab01c9902c2c0018ab404ba7300a700018ab404bab40096c0033640b0aa7300a900029880d0bc6202c2c0031223b02a7300a900020ab404ba40d23280008ce2b0187300ab00021a80d0bca102c2c0020ab404bce2240b00021af400ac6a0242c003122b902ca1b002c0032ac8901d1900a4c003421a053d1a0094c00344406cad194802c00346484c2d190122c003441a04b8740122c0010d2204bd224402c00348884c1ce100a500033222054d222404c003446300aa88d014c0033440b0aab44402c002ad084c1a744802c0033212b01a7400a4c0033212b01a91d002c0033448b02d2a2404c003446b00aab40094c0033211b02ab44402c0033211b02cea240500029d1200bd2a4402c0034a884c1cab009500029d004cacd100ab0003321206ca7300a50003222b054cea009500029d0048bce2201700033648902cda009900022d0025bce100a70003321a901ce2009700033219902cd9224080021d086c287401a2c0018d2204bc888c1700021d006cacc8681900021d006cace2240700021d1a00bcc86819000188b404bcd900a9000188b404b8746802c0021d086c2cd9024280021d006cace2009700021d006cad220096c00346408cace100a70003322205cce2201700020d1a04bce22017000188b404bd216802c00348486c2c990242c0021d0068bce2009700021d0068bc990242c0020d1a04bc888c1700020d1a04bce121c080033624242ce200970003364090acd900a90003321a064c888c170003264090b8746802c0033648902a746802c0029d086c2a5ad002c0033688b01a746802c003321ab01ab46402c0033219b02a7300a70003222c6c1cd902c280029d006cacea009700029d006cacea240700029d1a00bcea201700018ab404bab324070002a67400bcab240700029d1b00aa99d002c0033648b02cd902c28003321ab01c88ac1700029d006cacea009700029d0068bcab009700029d006cac99b002c0029d1a00bcab240700029d1a00ba7300a70003222b05ca99d002c003321ab01a746802c0033648b02ce226c00002ad098c0a748802c003222b901a748802c0033222b01aa1d002c0033848b02 >>> (72*(i-186))) &&& 4722366482869645213695
     else (0xcc9012700008d1a053640d0a4c00086b4053673012300010cda04c67300a500008cda054c8025b500010d1a04bcc068950003301170acc8681500010d1a04bcd900a500010d1a04bcd1680300019d08483cda440300033211702cda0095000332117026744802c0019d084c2cd0681300033648502cd94803000332127016744802c0033212701cda240500033212701cd900a500033212701c8025b500008cda054cda00950003344070ac9901330003241b04c23368150003201170bc99013300010cda04ccda009500019d0048bcda240500019d1200b6740122c0010d1a04bc80253700008cd205cc9101b300018cd204ccd901230003341a04cc886c1500018d1204bc80253700018d1204bcc8481700018d1204bcd100a700018d1204bcc044a700008d1a053cd100a700010d1a04bc9101c2c0018d1204bcc8681500019d0048bc804642c0008cd1902422d012c0033211902c80253900008cd2064ce2440300021234483c91023300021cc048cc91023300020cd204cc910242c0020d1204bc808c950003201190bce24403000332119028b40094c003344090ac888c1500020d1204bce2440300021d084c28744802c0021d084c2c888c150003244090bce2009500021d0048ba344812c003122c4c2c8026c4c0029034293a80d094c0033011b0ac90ac1300032409b03cea440300029d084c2cab440300029d08483cc0252700010d1a04b6344812c0033409702d1a2404c003445b00ad1a4402c00346884c1cd900a50003321a054cd900a500018d1204bcd100a70003321205ccc8881500010d2204b8744802c00332129018344812c0033409902ce200950003344090ace100a500020d1204bcd100a900033212064ce2240500021d1200bcc84ac04002a2344c1a91d002c002a2344c1ab40094c0033440b0acab20150003242c04ba744802c0029d084c2c91b002c0029d1200bcab240500029d1200bcab24050003246c00ba91d002c0033212b01c9102c2c0010ab404bc88ac1500010ab404bc8046c2c002903448bc88ac1500032211b03ab42404c003346c00acc8681900019880d0bcc868190002223405bcc888170003364090a8346812c0033609902cc8881700018d2204bce2240700019d2300a6348812c0033648902 >>> (72*(i-279))) &&& 4722366482869645213695))
def largeData (i : Nat) :=
  (bif Nat.ble i 687 then
    (bif Nat.ble i 343 then (0x5b0b90a405b0b80a405b0b80a305a0b70a30590b60a30580b60a304e0b60a304e0b50a30590b40a30580b40a304e0b40a304e0b30a30590b40dd0580b40dd04e0b40dd04e0b30dd04d0b20c504d0af0c50570b10a20560b10a204f0b10a204f0b00a20570ad0a20560ad0a204f0ad0a204f0ac0a204d0af0a204d0ae0a20570ad0e00560ad0e004f0ad0e004f0ac0e00550ab0e30540aa0e20530a90d30520a80e10340a70400340a604004a0a50db0330a00da0340a30d90340a40120340a30120340a30d804c0a20d703309f0d60330a10ad0330a00ad0330a00d503309f0d40340960d203d09e0d103d09a0d003d09d09c03d09a09c03d09c09c03d09b0cf03d09a0cf0340990ce0340960cd0310920be0310920cc0310920cb0340990ca0490980a60340970c90340960c90340960c803308e0c704a0950c603308f0c50330940c503308e0c503308e0a20480930c40310910c30310920c30310920c20310910c104b0900c003308f0bf03308e0bf03b08d0bd04707d0bc04608c0bb04508b0ba04408a08b03c08206f0430890890420880b90410870b80400860b703f0850b603e08408f03c08308e03c08208e03d0820ae03c0820ae03b0810b50310800b403a07f0b303107607503207e08103907d0b203807c0b103707b0b103607a0b103507907c03107807703107707703107607703107607603107506e0310740b003407308d0330720af0260710ac02e07002702e06f02702e06e0ab02b06d0aa02b06c0a902b06c0a802a06b03e00306a0a102e0690a002b06809f01b06709e00306609d00306509d02606409c02606309c03006209b02406109a02b06009900505f09001b05b09802e05e09702e05d09602b05c09501b05b09402a05909302305a09202a05909102205808c02f05708c02904408b02905606f02805606f00505606f00505506f00505406f02905307102805307102705307100505307100505207102904108a02904408a02904407002804407000504407000503c07002605108901305008802504f08800504e08702204d08602204c08602f04b08600304208500503307202904407202804407200504407200504a07200503c07202904907402804907401504907402704907400504907400504807402e04707402904607401504607400304607402904107402804107400504107400503e07402904407402804407400504407400503c07402d04507402904108402904408402904407302804407300504407300503c07302c04308301504308300304308300304208302904107502804107500504107500504007500503e07501303608200503f08100503e08100503c08100503e08000503c08002b03d07f01a03307f00503307f00503c07f02a03b07e02302f07d02a03a07c02903907702803907702703907700503907700503807702603707b01303607a02503507a01803406e01803306e01a03306e00503306e00503206e02403107902403007902302f07800a02e06d00902d05702202c06c00302206b00302b06b01701806a00d02a04800c02a04800002a04800002904801701905301801805301701805300401805300401005301701805001601805000301805000301005002102806900102704c00d02604900c02604900002604900002504902002404901f02304900302206801e02105800902005801d01f06701c01e06601b01d06501901d06501801c05201a01c05201701c05200401c05200501c05200401b05201701905201601905200301905200301205201801805201701805201601805200401805200301805200401005200301005201901a05201701905401801805401701805400401805400401005401701805101601805100301805100801005101401005100301005100300f05100c01706400c01606300701506200301405600801205601401205600301205600301305600801005601401005600301005600300f05600301206100301006101501105500301105500801005501401005500301005500300f05500900e06000600d05f01300c05e01200b05d01100a05c00d00904a00c00904a00000904a00000804a00200505b01000705b00f00604f00b00505a00e00404e00100304d00d00204b00c00204b00000204b00000104b00b000059 >>> (36*i)) &&& 68719476735
     else (0xb61501140b514c0d70b414f0300b414e12a0b314d00f0b314c00f0b314c1020b214b1020b314a1290b21491290a413b0d20af1451280ac13f1270ac1390e80b014809c0b014709c0af1460a70af1450a70af1451260af1440e70af1430e70a414209a0ae1411230ad1411230a81411230a81401230ac13f1250ae13e0a60ad13e0a60a813e0a60a813d0a60a413c0c90a413b0c90a413b0c80ac13a0a50ac1390a50ac1391240a31350c70aa1381210a91381210a61381210a61371210a31360c50a31350c50a31350a20ab1330930a31340920ab1330910aa1321220a91321220a61321220a61311220a51301200a512f11f0a212e11e0a412d0790a312c0780a212b11d09d12311c07312810108d10b02d0821060ec07312a0400731280400731290ff0731280ff0a112701b0a012701b07912701b07912601b09511801b0961190db09f11701a09e11701a07611701a07612501a09d12403109d12303109d12311b09c1220fd09111211a0830f30000820f30000730f30000730f200008b12111908b1081190830f50020820f50020730f50020730f40020830f30020820f30020730f30020730f20020830f30010820f30010730f30010730f200109b12001609b11f01509a11f01507511f01507511e01508a1031180850fc11709911d11609911c11609811b11509711a02609511a0260951180260961190260951181140770ff0ab0761170130921130f80941160f60931151130921151130921131130911140210911120210921131120911121110901110d70901100d708f10f0aa08f10e10408e10e10407810e10407810d10408d10c03008d10b03008d10b11008c10a10f08b10903308b10803308b10810e0840fa02408210700f08210600f08210610208210510208a10410d08a10310d08a10310c08a10210c07e0ed0d60891010d60881010d60741010d60741000d60870ff1030860ff1030770ff1030770fe10307f0ee10b0830f70050820f70050730f70050730f60050830f50050820f50050730f50050730f40050830f30050820f30050730f30050730f20050830f50040820f50040730f50040730f40040830f30040820f30040730f30040730f20040830f30030820f30030730f30030730f20030850fd0290850fc0290850fc10a07b0e91090840fb0200840fa0200840fa02307c0ea1080830f90090820f90090730f90090730f80090830f70090820f70090730f70090730f60090830f50090820f50090730f50090730f40090830f30090820f30090730f30090730f20090830f70080820f70080730f70080730f60080830f50080820f50080730f50080730f40080830f30080820f30080730f30080730f20080830f50070820f50070730f50070730f40070830f30070820f30070730f30070730f20070830f30060820f30060730f30060730f20060810f010707a0e70f00810f101d0810f001d0810f000d07e0ef03f0800ef03f07e0ed03f07f0ee03f07e0ed0d407c0ec03207d0ec03207c0ea03207b0eb00a07b0e900a07c0ea10607b0e910507a0e802e07a0e702e07a0e70ee05b0e31010720e610005b0e504005b0e304005b0e40ff05b0e30ff0710da0fe04e0e201a04e0e101a05c0e003105c0df0310510de0fd0690dd0fc0580cb00004f0c90170570dc0150560dc0150710db0270710da0270710d80ed0700d80ed0500d80ed0500d90ed0700d80fb0590d30fa0590cb01406f0d70f906e0cb0f806d0d60f706c0d50f60590d40120590d30120590cc0120590cb0120590d30f506b0ce0d80650ce0d80530ce0d80530d20d80530d10d80590cb01106a0d00f404f0c90f30530ce0a90530cf0a90530ce0a80660c40d60690cd0f204f0ca00504f0c700504f0c90050580cc0040580cb00404f0c900e0580cb00304f0ca02004f0c902004f0c90f104f0c800904f0c700904f0c70080520c30f00680c60ef0660c503f0670c503f0660c403f0660c40d40520c30ee0640c20eb05d0bb0d20630c00ea0620ad0e905f0bd0de0590b40dc0580b40dc04e0b40dc04e0b30dc0610c10e80570ad0df0560ad0df04f0ad0df04f0ac0df0600c00a70510bf0e705b0b809905f0be0e605f0bd0e605f0bd0e505d0bc0c905d0bb0c905e0bb0c805d0bb0c804d0af0c705c0ba0e4 >>> (36*(i-344))) &&& 68719476735)
   else
    (bif Nat.ble i 1031 then (0x1282281a71272270361272260361262251a51252251a51242251a51242241a50fb2231a61222221a21222211a11212201a012021f19f11e21616f0f021e17e12021d19e11e21c19d11f21b19c0f021a17a11f21919b0f021819a0fb21719911e2161980fb2151670fb21416711d21319711c2121960e221019511b2061940e22111930e22101930e221019211a20f1910d520e19011920d18f1182080460e22071860e12071860d62071860d62061860e020c18e0ea2011840e32011840d32011840d32001840ee1ff18d11820b03c0e220a03c0e120a03c0d620a03c0d620903c0e620803c11820803c0e220703c0e120703c0d620703c0d620603c1182080450e22071870e12071870d62071870d62061870ea20503b0e320503b0d320503b0d320403b0ea20103b0e320103b0d320103b0d320003b11720303b0ee20203b0ee1ff03b0ea2011850e32011850d32011850d32001850ee1ff18c1161fb0440dc1fe18b0df1fd18a1161fc0431161fb0431161fb0421151fb0421141fa1891131f91881101f81831101f71820c01f61701121f618110e1eb1800c01f517f0c01f417e1111f317d1111f217d0c01f116c1101f017c0d21ef17b0d21ee17b0c01ed17a10f1ec1790c21ea17810e1eb1770c21ea1761081e91751081e817410d1e717310d1e61720b11e51710b11e41700a41e316f0a41e216f0a41e116e10c1e016d0b11df16c0a31de16b10c1dd16a10b1dc1690a31db1680a31db16710a1da1561091d91661091d81650a51d71640b11d61630aa1d51621061d41611081d31600ae1d21570a21d115f0a71d015e1071cf15d1061ce15c0a61cd15b0a41cc15a0a81cb15a0a31ca1591051c91581041c801c1041c80fe1041c70161031c61551011c50131021c41541011c300c1011c200c0fd1c001b0fd1b90191001c11160fd1c01140ff1be0250ff1bf0120ff1be0120ff1be0100ff1bd00f0ff1bc00f0fe1bb10b0fd1ba01e0fd1b901e0fd1b90220fa1b81530f91b81530f51b31520f61b31520f81b711c0fa1b61510f91b61510f51b01010f61b01010f81b51500f71b414f0f61b314f0f61b20400f61b00400f71b10ff0f61b00ff0f51b01160f41af14e0f41ae14e0f41ad14d0f41ac14d0ef1a60d60f31ab0d60f31aa14c0ef1a903f0ef1a603f0ef1a803f0ef1a703f0ef1a60d40f21a514b0ef1a414a0ef1a314a0ef1a214a0f21a102e0ed1a01490e019002d0de18d0ec0d519401c0d519f0fe0d51940fe0e719901b0eb19e1480ea1960000ec19d13b0eb19c0180ea1870020ea1960020d61830170ea1960010d61831470e919b1150e819a0260e719a0260e71990260e71991140d81801460e31960140e61980f90e31921450e31870120e31960120e31970120e31920120e31960110d51950100e51940100e41940100d51940100d51930100e31921440e21911040e11911040e01901100df18f10f0d91820a90de18e00f0de18d00f0de18d1020dd18d1020d318c1030d318b1030d61840050d61850050d61830050d618300e0dc18a0290dc1890290db1881430da1871080d61860090d61850090d61850080d618400d0d618300d0d61831420d918200c0d918100c0d918000b0d818000b0d418000b0d417f00b0d717e1410d017d1400d117c13f0c716913e0c617b0400c616802c0c617b01b0c617a01b0d017913d0cf17813c0ce17713b0c315d0170c716c13a0c61760270c61750270c61680270cd1740ed0cc1740ed0c616802b0cb1731390cb1721380c716b0140ca1710f90c91700f90c816f1370c716c0120c716e0120c716b0120c71690120be16d0d80be15e0d80c716c1360c716b0110bf16a0100bf1680100c71691350c61681340c51670f40c215e02a0c216500f0c21660d60c21650d60c31640050c315d0050c315d00e0c41631330c316202f0c315d02f0c315d0ad0c316101f0c315d01f0c315d01e0c215e03d0c216000c0c215e00c0c215f00c0c215e0280c215d00b0c115d00b0bd15c1320bc15b1310bb15b1310b314c0ec0b514c0ec0ba15a1300bd15901b0b615001b0bc15812f0bb15812f0b314a12e0b514a12e0ba1571170b915612d0b815612d0b615512c0b715412c0b615412c0b915312b0b815312b0b61520260b71500260b61500260b7151026 >>> (36*(i-688))) &&& 68719476735
     else (0x1722e723016c2d521615a2d621716c2d621714f2d621714f2cd21716c2d521716c2d521316b2d52131352d521316c2cb21316b2cb2131352cb2131352ca2131612e621b1712e521a15d2e42111702e32111352dd22f16f2e222e1612e121c1522e022d15b2df22c1352de22b1352dd22b15d2dc21215b2db22a16e2da2151392da21515a2d921516c2d92151512d921514f2d92151332d921514f2d821515a2d621516c2d621516b2d621514f2d62151352d621514f2cd2151352cd21516c2d521516b2d52151352d52151352ca21516e2d721515a2d621016c2d621014f2d621014f2cd21016c2d521016c2d521416b2d52141352d52141352ca2141572d422915e2d322816d2d222715c2d12261352d02251352cd2251352ca22515d2cf22416c2ce21916b2ce2191352ce2191352cd21916c2cb21916b2cb2191352cb2191352ca2191342cc2181352cc21816c2cb21816b2cb2181352cb2181352ca2181642c920c1632c920c15b2c920c15b2c820c1642c720d1632c720d15b2c720d15b2c620d1602c522316a2c42221692c32211682c12211672c222015c2c121f1642c020e1632c020e15b2c020e15b2bf20e1662be21e1652bd20f1642bc20f1632bc20f15b2bc20f15b2bb20f1622ba20f15f2b921d15429e1f815329e1f813329e1f813329a1f81332981f81332b41f815429e1f415429f20b15429e20b15429e1f915329e1f913329e1f91332981f91592b820a15229d20a1332b71f315a2b61f31512b61f31332b61f315a2b51f315429e1f015329e1f013329e1f01332981f01332b41f01582b32091572b22091572b12091332b02081562af1ee1542af1ee1532af1ee1332af1ee1332ae1ee1592ad2071522ac2071542ab1e81532ab1e81332ab1e81332aa1e81332a91e81372a82061372a81db1582a72051572a62051562a51fc1342a51fc1542a51fc1532a51fc1332a51fc13329c1fc1562a41fc1542a41fc1532a41fc1332a41fc1332a31fc1342a21fb1542a21fb1352a21fb1012a11fb15429f1fb15329f1fb13329f1fb13329b1fb15429e1fb15329e1fb13329e1fb1332981fb1552a01fb15429f20415429e20415429e1fa15329e1fa13329e1fa1332981fa15229d20313329c1e613329b1e61332981e613329b1f71332981f715129a20213329a2021042992021332982021032971e41352952011502962001342962001352962001352952001032941ff1022931fe1362921d91362921fd1022911e012d28e1f614e2901f514d28f1f41302831de1482831de12d28e1f314c28d1f214b28c1f112d2881f014a28b1ef12d28a1ee12d2881ee12d2891ee12d2881ed1492871ec12d2861eb1452851ea1482841e91482831e91482831e80fd2821e714028104712f28004714727f04714127e1e61462791e514527d1e414427c1e314427b1e312e27a1e21432791e11432781e01422771e00ff2761df13d2751dd13d2741dc11e2731db13a2721da0fb2711d913a2701d80f126f1d713e26e1d612926d1d513f26c1c611e26b1d412a26a1d30f02691d213e2681d113d2671d01222661cf13c2651ce1232641cd13c2631cc13b2621cb0fb2611ca1242601c713a25f1c912625e1c813325d1ba10425c1c51392541c410325904113525b1c313525a1c31032591aa1042581c21392571c11352561c010425518d1392541bf1012531be1012521bd1012511bc1382501bb13724f1a810224e03610224d03613624c1a613024b1b912d24a03912d24a1af12d24a1b812d24803812d24a03812d24a0351322491b712d2481b60fd23e04613023f0370fe2471b50fd24603c0fd23e03c0fd23e0450fd23d0451312451b40ff23c0440ff2440430ff23c04312c24303a0ff23b1b30ff23c04213024203613024103613023f03613024003413023f0340fd23e1b20fd23d1b20ff23c1b10ff23b1b00fc2391970fc2381ae0fc23a1ad0fc2391ad0fc2391ac0fc2381ab12923304112b2371a312a2371a31232371a31232361a312b2351a412a2351a41232351a41232341a41292331aa11e23104611e23203c11e23103c11e2310450fb22b0441282281a912823018a12822f18a0fb22e0430fb22b04312622d03a12522d03a12422d03a12422c03a0fb22b04211e22a1a8128229189128228189 >>> (36*(i-1032))) &&& 68719476735))
def smallData (i : Nat) :=
  (bif Nat.ble i 31 then
    (bif Nat.ble i 15 then (0x35e00000000d78000000035e00000002e140000000b8500000002e14000000035600000000d58000000035600000002e140000000b8500000002e14000000074e00000001d38000000074e00000002e140000000b8500000002e14000000054e00000001538000000054e00000002e140000000b8500000002e14000000036600000000d98000000036600000002e140000000b8500000002e14000000055e00000001578000000055e00000002e140000000b8500000002e14000000055e00000001578000000055e00000002614000000098500000002614000000035e00000000d78000000035e00000002614000000098500000002614000000075600000001d58000000075600000002e140000000b8500000002e14000000075600000001d58000000075600000002614000000098500000002614000000035600000000d58000000035600000002614000000098500000002614000000035600000000d58000000035600000001e14000000078500000001e14000000094e00000002538000000094e00000002e140000000b8500000002e14000000074e00000001d38000000074e00000002614000000098500000002614000000054e00000001538000000054e00000002614000000098500000002614000000054e00000001538000000054e00000001e14000000078500000001e140000000 >>> (252*i)) &&& 7237005577332262213973186563042994240829374041602535252466099000494570602495
     else (0x75600000001d580000000756000000036140000000d8500000003614000000035600000000d580000000356000000036140000000d85000000036140000000b4e00000002d380000000b4e000000036140000000d8500000003614000000094e00000002538000000094e000000036140000000d8500000003614000000074e00000001d38000000074e000000036140000000d8500000003614000000054e00000001538000000054e000000036140000000d8500000003614000000076600000001d98000000076600000002e540000000b9500000002e54000000095e00000002578000000095e00000002e540000000b9500000002e54000000076600000001d98000000076600000002e340000000b8d00000002e34000000056600000001598000000056600000002e340000000b8d00000002e34000000095e00000002578000000095e00000002e340000000b8d00000002e34000000055e00000001578000000055e00000002e340000000b8d00000002e34000000055e00000001578000000055e00000002634000000098d00000002634000000095600000002558000000095600000002e340000000b8d00000002e34000000075600000001d58000000075600000002e340000000b8d00000002e34000000075600000001d58000000075600000002634000000098d000000026340000000 >>> (252*(i-16))) &&& 7237005577332262213973186563042994240829374041602535252466099000494570602495)
   else
    (bif Nat.ble i 47 then (0x95e00000002578000000095e000000036340000000d8d000000036340000000b5600000002d580000000b56000000036340000000d8d00000003634000000096e000000025b8000000096e000000036140000000d8500000003614000000076e00000001db8000000076e000000036140000000d8500000003614000000056e000000015b8000000056e000000036140000000d8500000003614000000036e00000000db8000000036e000000036140000000d85000000036140000000b6600000002d980000000b66000000036140000000d8500000003614000000076600000001d980000000766000000036140000000d85000000036140000000566000000015980000000566000000036140000000d8500000003614000000036600000000d980000000366000000036140000000d85000000036140000000b5e00000002d780000000b5e000000036140000000d8500000003614000000095e00000002578000000095e000000036140000000d8500000003614000000055e00000001578000000055e000000036140000000d8500000003614000000035e00000000d78000000035e000000036140000000d85000000036140000000b5600000002d580000000b56000000036140000000d85000000036140000000956000000025580000000956000000036140000000d85000000036140000000 >>> (252*(i-32))) &&& 7237005577332262213973186563042994240829374041602535252466099000494570602495
     else (0x96e000000025b8000000096e000000036740000000d9d000000036740000000b6600000002d980000000b66000000036740000000d9d00000003674000000096e000000025b8000000096e000000036540000000d9500000003654000000076e00000001db8000000076e000000036540000000d95000000036540000000b6600000002d980000000b66000000036540000000d9500000003654000000076600000001d980000000766000000036540000000d95000000036540000000b5e00000002d780000000b5e000000036540000000d9500000003654000000095e00000002578000000095e000000036540000000d9500000003654000000096e000000025b8000000096e000000036340000000d8d00000003634000000076e00000001db8000000076e000000036340000000d8d00000003634000000056e000000015b8000000056e000000036340000000d8d000000036340000000b6600000002d980000000b66000000036340000000d8d00000003634000000076600000001d980000000766000000036340000000d8d000000036340000000b5e00000002d780000000b5e000000036340000000d8d000000036340000000 >>> (252*(i-48))) &&& 7237005577332262213973186563042994240829374041602535252466099000494570602495))
def fromKey (n : Nat) : Nat :=
  let x := largeData (n%8192)
  smallData (n >>> 13) + pairData0 (x%4096) +
    (pairData1 ((x >>> 12)%4096) <<< 84) + (pairData2 (x >>> 24) <<< 168)
def rawKeys : Nat → Nat → List Nat
| 0, _ => []
| k+1, x => (x % 2097152) :: rawKeys k (x >>> 21)
def fromKeys : Nat → Nat → List Nat
| 0, _ => []
| k+1, x => fromKey (x%2097152) :: fromKeys k (x >>> 21)
theorem fromKeys_eq_rawKeys (k x : Nat) : fromKeys k x = (rawKeys k x).map fromKey := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [fromKeys, rawKeys, List.map_cons, ih]
def raw2154 := rawKeys 17 0x541c91d0e49507147438a541c61d0e315071c7438e542241d1121507cc743e6541f41d0fa1507d4743ea4c1b5
def codes2154 := raw2154.map fromKey
def raw2155 := rawKeys 11 0xe87b0a83da3a1ed2a0f70e87b8a83de3a1ef2a0f80e87c0a83e23a1f1
def codes2155 := raw2155.map fromKey
def raw2156 := rawKeys 2 0x743d6541ec
def codes2156 := raw2156.map fromKey
def raw2157 := rawKeys 2 0x743d4541eb
def codes2157 := raw2157.map fromKey
def raw2158 := rawKeys 9 0x541e61d0f315079c743ce541e81d0f41507a4743d2541ea
def codes2158 := raw2158.map fromKey
def raw2159 := rawKeys 7 0xe8788a83c63a1e32a0f20e8790a83ca3a1e5
def codes2159 := raw2159.map fromKey
def raw2160 := rawKeys 4 0x1d0f0150784743c2541e2
def codes2160 := raw2160.map fromKey
def raw2161 := rawKeys 2 0x743be541e0
def codes2161 := raw2161.map fromKey
def raw2162 := rawKeys 4 0x1d0ee950778743bc541df
def codes2162 := raw2162.map fromKey
def raw2163 := rawKeys 8 0x1d0ec950768743b4541db1d0ed950770743b8541dd
def codes2163 := raw2163.map fromKey
def raw2164 := rawKeys 8 0x1d0ea950758743ac541d71d0eb950760743b0541d9
def codes2164 := raw2164.map fromKey
def raw2165 := rawKeys 3 0x150750743a8541d5
def codes2165 := raw2165.map fromKey
def raw2166 := rawKeys 1 0x3a1d3
def codes2166 := raw2166.map fromKey
def raw2167 := rawKeys 1 0x541d3
def codes2167 := raw2167.map fromKey
def raw2168 := rawKeys 5 0x3a1d02a0e88e8744a83a43a1d2
def codes2168 := raw2168.map fromKey
def raw2169 := rawKeys 1 0x541d0
def codes2169 := raw2169.map fromKey
def raw2170 := rawKeys 2 0xa839e3a1cf
def codes2170 := raw2170.map fromKey
def raw2171 := rawKeys 26 0xa84223a2112a0e40e8720a84523a2292a1150e88a8a84563a22b2a0db0e86d8a836e3a1b72a0dc0e86e0a83943a1ca2a0e58e872ca83983a1cc2a0e68e8734a839c3a1ce
def codes2171 := raw2171.map fromKey
def raw2172 := rawKeys 14 0xa84143a20a2a1058e882ca84183a20c2a1068e8834a841c3a20e2a1078e883ca84203a210
def codes2172 := raw2172.map fromKey
def raw2173 := rawKeys 12 0x2a1020e8810a840a3a2052a1030e8818a840e3a2072a1040e8820a84123a209
def codes2173 := raw2173.map fromKey
def raw2174 := rawKeys 8 0x2a1000e8800a84023a2012a1010e8808a84063a203
def codes2174 := raw2174.map fromKey
def raw2175 := rawKeys 11 0xe87e8a83f63a1fb2a0fe0e87f0a83fa3a1fd2a0ff0e87f8a83fe3a1ff
def codes2175 := raw2175.map fromKey
def raw2176 := rawKeys 71 0x15095c744ae542581d12c15091c7448e541b91d0dc9506e874374541bb1d0dd9506f074378541bd1d0de9506f87437c541bf1d0df9508f87447c5423f1d11f95090074480542421d121150904744825422c1d1161508b47445a5422e1d1171508bc7445e542301d1181508ec744765421c1d10e1508747443a5421e1d10f15087c7443e542331d1199508d074468542351d11a9508d87446c542371d11b9508e474472542381d11c1508947444a542261d11315089c7444e541fa
def codes2176 := raw2176.map fromKey
def raw2177 := rawKeys 8 0x2a1298e894ca84a83a2542a12a8e8954a84ac3a256
def codes2177 := raw2177.map fromKey
def raw2178 := rawKeys 12 0x2a1268e8934a849c3a24e2a1278e893ca84a03a2502a1288e8944a84a43a252
def codes2178 := raw2178.map fromKey
def raw2179 := rawKeys 81 0x3a26c2a1368e89b4a84d23a2692a1300e8980a84503a2282a1090e8848a84263a2132a10a0e8850a842a3a2152a10b0e8858a842e3a2172a10c0e8860a84323a2192a10d0e8868a84363a21b2a0fb8e87dca83f03a1f82a0fc8e87e4a84c23a2612a1310e8988a84c63a2632a12f8e897ca84b63a25b2a12e0e8970a84ba3a25d2a12f0e8978a83ec3a1f62a1240e8920a84923a2492a1250e8928a84963a24b2a1260e8930a83803a1c02a0e08e8704a83843a1c22a0e18e870ca83883a1c42a12d0e8968a84b23a2592a0f90e87c8a84e63a273
def codes2179 := raw2179.map fromKey
def raw2180 := rawKeys 61 0x1227a0613d0489dc184ee122780613c1509c8744e4542741d13a1509d4744ea542461d1231509147448a542441d12215090c744865423a1d11d1508c474462542321d1191509bc744de5426e1d1371509c0744e0542711d1389508f0744785423d1d11e95088074440542211d11095088874444542231d1119509a0744d0542641d132150994744ca542661d13315099c744ce5426a1d1351509ac744d65426c
def codes2180 := raw2180.map fromKey
def raw2182 := rawKeys 74 0x846245633d2119e958cf0846785630321181958c10846085630521182958c188460c5630821184158c1c8460e5631021188158c3c8461e5630221181158d1084688563372119b958ce084670563392119c958ce8846745633b2119d958cd88466c5633121198958cc884664563342119a158ccc846665632021190158c84846425631321189958c5084628563152118a958c588462c5631f2118f958c30846185630d21186958c388461c5630921184958c28846145630b21185938c04806024e2fa
def codes2182 := raw2182.map fromKey
def raw2183 := rawKeys 69 0x5034a241a5140d189068c56343211a1958cd48466a5633021198158d048468256340211a0158d08846845632e21197158cbc8465e5632d21196958c748463a563192118c958c68846345631b2118d958c70846385633f2119f958c9c8464e5632321191958c90846485632521192958c988464c5632821194158c88846445632b21195958ca4846525632c21196158ca8846545631e2118f158c5c8462e563182118c158d148468a5633e2119f158c448462256312
def codes2183 := raw2183.map fromKey
def raw2185 := rawKeys 67 0x198f20b8790663c92e1e4998f28b8794663c12e1e0998ec8b8764663b92e1dc998ee8b8774663e12e1f0998f88b87c4663e32e1f1998f90b87c8663e52e1f2998f2cb8796663cc2e1e6198f34b879a663ce2e1e7198f3cb879e663d02e1e8198f44b87a2663d22e1e9198f4cb87a6663d52e1ea998f50b87a8663d62e1eb198f5cb87ae663d82e1ec198f64b87b2663da2e1ed198ed0b8768663b52e1da998ed8b876c663b72e1db998f80b87c02c3b1
def codes2185 := raw2185.map fromKey
def raw2186 := rawKeys 61 0x2a3f0171f90a8fc8cc7de5c3ef331f4170fa0cc7dc5c3ee331f6970fb4cc7d85c3ec331f4970fa4cc7d45c3ea331f5970faccc7b85c3dc331ee970f74cc7bc5c3de331ef970f7ccc7b65c3db331f3970f9ccc7cc5c3e6331dc170ee0cc7665c3b3331de170ef0cc77a5c3bd331df170ef8cc77e5c3bf331dd970eeccc7805c3c0331e1170f08cc7865c3c3331e2170f10cc78a5c3c5331e3170f18cc78e5c3c7
def codes2186 := raw2186.map fromKey
def Codes := ((((codes2154 ++ (codes2155 ++ codes2156)) ++ ((codes2157 ++ codes2158) ++ (codes2159 ++ codes2160))) ++ (((codes2161 ++ codes2162) ++ (codes2163 ++ codes2164)) ++ ((codes2165 ++ codes2166) ++ (codes2167 ++ codes2168)))) ++ ((((codes2169 ++ codes2170) ++ (codes2171 ++ codes2172)) ++ ((codes2173 ++ codes2174) ++ (codes2175 ++ codes2176))) ++ (((codes2177 ++ codes2178) ++ (codes2179 ++ codes2180)) ++ ((codes2182 ++ codes2183) ++ (codes2185 ++ codes2186)))))
end DiffWalk.Cat
namespace J.Cut.Projected.Batch2
open DiffWalk.Cat
def part209 := fromKeys 192 0x1d13a8e89d0744e63a2721d1388e89c0744de3a26e1d1368e89b0744d63a26a1d1348e89a0744ce3a2661d1328e8990744c63a2621d1308e8980744be3a25e1d12e8e8970744b63a25a1d12c8e8960744ae3a2561d12a8e8950744a63a2521d1288e89407449e3a24e1d1268e8930744963a24a1d1248e89207448e3a2461d1228e8910744863a2421d1208e89007447e3a23e1d11e8e88f0744763a23a1d11c8e88e07446e3a2361d11a8e88d0744663a2321d1188e88c07445e3a22e1d1168e88b0744563a22a1d1148e88a07444e3a2261d1128e8890744463a2221d1108e88807443e3a21e1d10e8e8870744363a21a1d10c8e88607442e3a2161d10a8e8850744263a2121d1088e88407441e3a20e1d1068e8830744163a20a1d1048e88207440e3a2061d1028e8810744063a2021d1008e8800743fe3a1fe1d0fe8e87f0743f63a1fa1d0fc8e87e0743ee3a1f61d0fa8e87d0743e63a1f21d0f88e87c0743de3a1ee1d0f68e87b0743d63a1ea1d0f48e87a0743ce3a1e61d0f28e8790743c63a1e21d0f08e8780743be3a1de1d0ee8e8770743b63a1da1d0ec8e8760743ae3a1d61d0ea8e8750743a63a1d21d0e88e87407439e3a1ce1d0e68e8730743963a1ca1d0e48e87207438e3a1c61d0e28e8710743863a1c21d0e08e87007437e3a1be1d0de8e86f0743763a1ba1d0dc8e86e07436e3a1b6
def part219 := fromKeys 68 0x211a2908d108468642342211a0908d008467e4233e2119e908cf0846764233a2119c908ce08466e423362119a908cd0846664233221198908cc08465e4232e21196908cb0846564232a21194908ca08464e4232621192908c90846464232221190908c808463e4231e2118e908c70846364231a2118c908c608462e423162118a908c50846264231221188908c408461e4230e21186908c30846164230a21184908c208460e4230621182908c108460642302
def part236 := fromKeys 192 0x2a13a9509d0a84e6542722a1389509c0a84de5426e2a1369509b0a84d65426a2a1349509a0a84ce542662a132950990a84c6542622a130950980a84be5425e2a12e950970a84b65425a2a12c950960a84ae542562a12a950950a84a6542522a128950940a849e5424e2a126950930a84965424a2a124950920a848e542462a122950910a8486542422a120950900a847e5423e2a11e9508f0a84765423a2a11c9508e0a846e542362a11a9508d0a8466542322a1189508c0a845e5422e2a1169508b0a84565422a2a1149508a0a844e542262a112950890a8446542222a110950880a843e5421e2a10e950870a84365421a2a10c950860a842e542162a10a950850a8426542122a108950840a841e5420e2a106950830a84165420a2a104950820a840e542062a102950810a8406542022a100950800a83fe541fe2a0fe9507f0a83f6541fa2a0fc9507e0a83ee541f62a0fa9507d0a83e6541f22a0f89507c0a83de541ee2a0f69507b0a83d6541ea2a0f49507a0a83ce541e62a0f2950790a83c6541e22a0f0950780a83be541de2a0ee950770a83b6541da2a0ec950760a83ae541d62a0ea950750a83a6541d22a0e8950740a839e541ce2a0e6950730a8396541ca2a0e4950720a838e541c62a0e2950710a8386541c22a0e0950700a837e541be2a0de9506f0a8376541ba2a0dc9506e0a836e541b6
def part237 := fromKeys 68 0x2b1a2958d10ac686563422b1a0958d00ac67e5633e2b19e958cf0ac6765633a2b19c958ce0ac66e563362b19a958cd0ac666563322b198958cc0ac65e5632e2b196958cb0ac6565632a2b194958ca0ac64e563262b192958c90ac646563222b190958c80ac63e5631e2b18e958c70ac6365631a2b18c958c60ac62e563162b18a958c50ac626563122b188958c40ac61e5630e2b186958c30ac6165630a2b184958c20ac60e563062b182958c10ac60656302
def part245 := fromKeys 62 0xb87de5c3ee2e1f6970fb0b87d65c3ea2e1f4970fa0b87ce5c3e62e1f2970f90b87c65c3e22e1f0970f80b87be5c3de2e1ee970f70b87b65c3da2e1ec970f60b87ae5c3d62e1ea970f50b87a65c3d22e1e8970f40b879e5c3ce2e1e6970f30b87965c3ca2e1e4970f20b878e5c3c62e1e2970f10b87865c3c22e1e0970f00b877e5c3be2e1de970ef0b87765c3ba2e1dc970ee0b876e5c3b62e1da970ed0b87665c3b2
def part257 := fromKeys 62 0xcc7de663ee331f6998fb0cc7d6663ea331f4998fa0cc7ce663e6331f2998f90cc7c6663e2331f0998f80cc7be663de331ee998f70cc7b6663da331ec998f60cc7ae663d6331ea998f50cc7a6663d2331e8998f40cc79e663ce331e6998f30cc796663ca331e4998f20cc78e663c6331e2998f10cc786663c2331e0998f00cc77e663be331de998ef0cc776663ba331dc998ee0cc76e663b6331da998ed0cc766663b2
def groups : List (List Nat) := [part209,part219,part236,part237,part245,part257]
def candidates : List Nat := groups.flatten
end J.Cut.Projected.Batch2
namespace DiffWalk.Orbit
open DiffWalk.Cat
def dict : Tree := (.fork (.fork (.fork (.fork (.leaf codes2154) (.fork (.leaf codes2155) (.leaf codes2156))) (.fork (.fork (.leaf codes2157) (.leaf codes2158)) (.fork (.leaf codes2159) (.leaf codes2160)))) (.fork (.fork (.fork (.leaf codes2161) (.leaf codes2162)) (.fork (.leaf codes2163) (.leaf codes2164))) (.fork (.fork (.leaf codes2165) (.leaf codes2166)) (.fork (.leaf codes2167) (.leaf codes2168))))) (.fork (.fork (.fork (.fork (.leaf codes2169) (.leaf codes2170)) (.fork (.leaf codes2171) (.leaf codes2172))) (.fork (.fork (.leaf codes2173) (.leaf codes2174)) (.fork (.leaf codes2175) (.leaf codes2176)))) (.fork (.fork (.fork (.leaf codes2177) (.leaf codes2178)) (.fork (.leaf codes2179) (.leaf codes2180))) (.fork (.fork (.leaf codes2182) (.leaf codes2183)) (.fork (.leaf codes2185) (.leaf codes2186))))))
theorem eqCodes : dict.items = Codes := by rfl
def checkId (d : Tree) : List Nat → List Nat → Bool
| [], [] => true
| a::l, k::ks => (d.lookup k == some a) && checkId d l ks
| _, _ => false
theorem soundId {d : Tree} {L W : List Nat} (ok : checkId d L W = true) : Covers d.items L := by
  induction L generalizing W with
  | nil => intro a ha; contradiction
  | cons x l ih =>
    cases W with
    | nil => contradiction
    | cons k ks =>
      rw [checkId, Bool.and_eq_true, beq_iff_eq] at ok
      intro a ha
      rcases List.mem_cons.mp ha with rfl | m
      · exact ⟨a, Tree.found ok.1, id, id, id, id, fun _ _ h => h, fun _ _ h => h,
          fun _ _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩
      exact ih ok.2 a m
theorem proveId {L W : List Nat} (h : checkId dict L W = true) : Covers Codes L := by
  rw [← eqCodes]
  exact soundId h
def idKeys : Nat → Nat → List Nat
| 0, _ => []
| k+1, x => (x%16384) :: idKeys k (x >>> 14)
end DiffWalk.Orbit
namespace DiffWalk.Orbit
open DiffWalk.Cat J.Cut.Projected.Batch2
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x209 : Covers Codes part209 := proveId (W := idKeys 192 0x18ec67b002c6bb0dec3bb10ec3fb272ca0b00ec07b262c1bb02ec0fb04ec17b142c54b162c94b132c3cb102c44b122c0cb022c87d22f4003010c083030c013014c093034c113054c24b0a2c2cb0c2c34b20f45fb16ec57b14ec57d14f45bd17f463d0bec33b0ef44fb04f40fd05f41bd07f423d09f447b12ec3fd10f447d12f44fd08242490a2490b00f407d02f407007ec23b09ec2bb0af42fd0cf437d1a2c6cb1c2c74b1e2c7cb202c84b222c8cb0c24019016409903641190564199001404502140c50414145005405502540d5003404d02340cd043414d172c60b192c38b0040030014004b002004802200c8042014800e002400d007402d00f4003004c02300cc00f007c008803201c802a01a80aa03a803a01e80ba03e8026005801e017809e00440090124089032410903c02c902400b0034010b052c18b072c20b19f46bd1bf473d1df47bd1ff414906241c9) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x219 : Covers Codes part219 := proveId (W := idKeys 68 0x2dc6271fdc6b71cdc6f711dc077239c8a7139c527159c5a7179c4a71edc3e70e9c427119c77718dc67717dc1f709dc1b708dc2f710dc3370ddc3b70fdc2b70c9c367079c17716dc4b713dc53715dc0f704dc227099c2a70b9c92700dc6e71a9c127059c1a7019c0a7039c7671c9c7a71f9c827219c667) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x236 : Covers Codes part236 := proveId (W := idKeys 192 0x196c69b00ac6db0e6c3db116c41b27ac01b016c09b26ac1db036c11b056c19b14ac56b16ac96b13ac3eb10ac46b12ac0eb02ac89d2374023018c0a3038c03301cc0b303cc13305cc26b0aac2eb0cac36b217461b176c59b156c59d15745dd187465d0c6c35b0f7451b057411d06741dd087425d0a7449b136c41d117449d137451d08a42690aa492b017409d0374080086c25b0a6c2db0b7431d0d7439d1aac6eb1cac76b1eac7eb20ac86b22ac8eb0ca403901e40b903e413905e41b9009406502940e5049416500d407502d40f500b406d02b40ed04b401d17ac62b19ac3ab0080040018006b00a006802a00e804a001800100140150094035011400b006c02b001c01700020048052002804a02280ca006805a02680da0018046003803e01f800100c402901a40a903a412904002e902800c0038012b05ac1ab07ac22b1a746dd1c7475d1e747dd207416906a41e9) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x237 : Covers Codes part237 := proveId (W := idKeys 68 0x35c647205c6d71d5c717125c097241c8c7141c547161c5c7181c4c71f5c4070f1c447121c797195c697185c2170a5c1d7095c317115c3570e5c3d7105c2d70d1c387081c197175c4d7145c557165c117055c2470a1c2c70c1c017015c7071b1c147061c1c7021c0c7041c7871d1c7c7201c847221c687) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x245 : Covers Codes part245 := proveId (W := idKeys 62 0x1c7c69f197c61f157c59f177c6df0f7c39f15bc5af17bc62f19bc02f117c49f137c51f107c16f06bc1ef08bc26f0bbc2af0cbc36f0ebc3ef10bc46f12bc4ef14bc7af1fbc82f007c05f027c0df047c15f1dbc19f087c25f0a7c2df077c6af1bbc35f01bc0af03bc12f0c7c72f) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem pass2x257 : Covers Codes part257 := proveId (W := idKeys 62 0x1cfc6bf19fc63f15fc5bf17fc6ff0ffc3bf163c5cf183c64f1a3c04f11fc4bf13fc53f10fc18f073c20f093c28f0c3c2cf0d3c38f0f3c40f113c48f133c50f153c7cf203c84f00fc07f02fc0ff04fc17f1e3c1bf08fc27f0afc2ff07fc6cf1c3c37f023c0cf043c14f0cfc74f) (by decide +kernel)
end DiffWalk.Orbit
namespace DiffWalk.Orbit
open DiffWalk.Cat
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem covered2 : Covers Codes J.Cut.Projected.Batch2.candidates := by
  unfold J.Cut.Projected.Batch2.candidates J.Cut.Projected.Batch2.groups
  refine joinGroups pass2x209 ?_
  refine joinGroups pass2x219 ?_
  refine joinGroups pass2x236 ?_
  refine joinGroups pass2x237 ?_
  refine joinGroups pass2x245 ?_
  refine joinGroups pass2x257 ?_
  intro x hx
  contradiction
end DiffWalk.Orbit

namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes209 : passes masks scene209 cmd209 part209 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes219 : passes masks scene219 cmd219 part219 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes236 : passes masks scene236 cmd236 part236 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes237 : passes masks scene237 cmd237 part237 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes245 : passes masks scene245 cmd245 part245 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem passes257 : passes masks scene257 cmd257 part257 = true := by decide +kernel
end J.Cut.Projected.Batch2

namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local
inductive Covered : List Scene → List (List Nat) → Prop where
  | nil : Covered [] []
  | cons {s : Scene} {cs gs : List Nat} {ss : List Scene} {gg : List (List Nat)} :
      passes masks s cs gs = true → Covered ss gg → Covered (s :: ss) (gs :: gg)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem Covered.hit {ss : List Scene} {gg : List (List Nat)} (h : Covered ss gg)
    (s : Scene) (hs : s ∈ ss) : ∃ gs ∈ gg, ∃ cs, passes masks s cs gs = true := by
  induction h with
  | nil => simp at hs
  | @cons x cs gs xs gg p _ ih =>
    rcases List.mem_cons.mp hs with eq | hx
    · subst s
      exact ⟨gs, List.mem_cons_self, cs, p⟩
    obtain ⟨w, hw, u⟩ := ih hx
    exact ⟨w, List.mem_cons_of_mem _ hw, u⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all_covered : Covered scenes groups :=
(.cons passes209 (.cons passes219 (.cons passes236 (.cons passes237 (.cons passes245 (.cons passes257 .nil))))))
end J.Cut.Projected.Batch2

namespace DiffWalk.Pruned
open Cat
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2beq (x y : Nat) : Nat.beq x y = (x == y) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,beq_iff_eq]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2bit (x : Bool) (n : Nat) : (bif x then n else 0) = (if x then n else 0) := by
  cases x <;> rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2bits (f : Nat → Bool) :=
  (bif f 5 then 32 else 0) ||| ((bif f 4 then 16 else 0) |||
  ((bif f 3 then 8 else 0) ||| ((bif f 2 then 4 else 0) |||
  ((bif f 1 then 2 else 0) ||| ((bif f 0 then 1 else 0) ||| 0)))))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2bits_eq (f : Nat → Bool) : R2bits f = flags f 6 := by
  simp only [R2bits,R2bit]
  rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2owner (n e : Nat) :=
  R2bits (fun h => Nat.beq (col n h (e/7)) (e%7))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2owner_eq (n e : Nat) : R2owner n e = own n e := by
  simp only [R2owner,R2beq,R2bits_eq,own]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2uniqueness (n t : Nat) :=
  let p := fun i => Nat.beq (rank n 0 i) t
  let x := Nat.lor (bif p 6 then 64 else 0) (R2bits p)
  Nat.beq (Nat.land x (Nat.sub x 1)) 0
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2uniqueness_eq (n t : Nat) : R2uniqueness n t =
    single (flags (fun i => rank n 0 i == t) 7) := by
  simp only [R2uniqueness,R2bit,R2beq,R2bits_eq]
  rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2or (a b e : Nat) : code (a ||| b) e = code a e ||| code b e := by
  unfold code
  rw [Nat.shiftRight_or_distrib]
  exact Nat.or_mod_two_pow (n := 7)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2and (a b e : Nat) : code (a &&& b) e = code a e &&& code b e := by
  unfold code
  rw [Nat.shiftRight_and_distrib]
  exact Nat.and_mod_two_pow (n := 7)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2xor (a b e : Nat) : code (a ^^^ b) e = code a e ^^^ code b e := by
  unfold code
  rw [Nat.shiftRight_xor_distrib]
  exact Nat.xor_mod_two_pow (n := 7)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2zero (e : Nat) : code 0 e = 0 := by simp [code]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2full (a e : Nat) : code a e &&& 127 = code a e :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) (by
    unfold code
    exact Nat.mod_lt _ (by decide : 0 < 128))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2at (v e p : Nat) (hv : v < 128) :
    code (v <<< (7*p)) e = if p = e then v else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold code
  have bits (x : Nat) : (x % 128).testBit i = (decide (i < 7) && x.testBit i) :=
    Nat.testBit_mod_two_pow x 7 i
  rw [bits,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  have out (j : Nat) (hj : 7 ≤ j) : v.testBit j = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide : 0 < 2) hj))
  by_cases he : p = e
  · subst p
    rw [if_pos rfl,Nat.add_sub_cancel_left]
    by_cases hi : i < 7
    · simp [hi]
    · simp [hi,out i (by omega)]
  · rw [if_neg he,Nat.zero_testBit]
    by_cases hi : i < 7
    · by_cases hp : 7 * p ≤ 7*e+i
      · rw [out _ (by omega)]; simp
      · simp [show ¬ (7*e+i ≥ 7*p) from hp]
    · simp [hi]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2row (n h : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let g := R2row n h f i
    bif Nat.ble (col n h i) 6 then
      Nat.lor g (Nat.shiftLeft (f i) (7*loc n h i))
    else g
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2row_eq (n h e : Nat) (f : Nat → Nat) (hf : ∀ i, f i < 128) (k : Nat) :
    code (R2row n h f k) e = if e/7 < k ∧ col n h (e/7) = e%7 then f (e/7) else 0 := by
  induction k with
  | zero => simp [R2row,R2zero]
  | succ k ih =>
    rw [R2row]
    cases a : Nat.ble (col n h k) 6 with
    | false =>
      rw [cond_false,ih]
      by_cases hki : e/7 = k
      · have bad : col n h k ≠ e%7 := by
          intro q
          have hh := Nat.ble_eq.mpr (show col n h k ≤ 6 by omega)
          rw [a] at hh
          contradiction
        simp [hki,bad]
      · simp only [show e/7 < k+1 ↔ e/7 < k by omega]
    | true =>
      have hh := Nat.ble_eq.mp a
      rw [cond_true,Nat.lor_eq,Nat.shiftLeft_eq',R2or,ih,R2at _ _ _ (hf k)]
      unfold loc
      by_cases hki : e/7 = k
      · simp only [hki]
        by_cases hm : col n h k = e%7
        · simp [hm,show 7*k+e%7=e by omega]
        · simp [hm,show 7*k+col n h k≠e by omega]
      · simp [show 7*k+col n h k≠e by omega, show e/7 < k+1 ↔ e/7 < k by omega]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2cover (n h : Nat) := R2row n h (fun _ => 127) 7
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2letter (n h i : Nat) :=
  let t := rank n h i
  t + (bif R2uniqueness n t then 120 else 56)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2paint (n : Nat) : Nat → Nat
  | 0 => 0x3f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf
  | h+1 =>
    let old := R2paint n h
    let word := R2row n h (R2letter n h) 7
    word ||| (old ^^^ (old &&& R2cover n h))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2base (n : Nat) := R2paint n 6
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2letter_lt (n h i : Nat) : R2letter n h i < 128 := by
  have t : rank n h i < 8 := by unfold rank entry; omega
  simp only [R2letter]
  cases hu : R2uniqueness n (rank n h i) <;> simp only [cond_true,cond_false] <;> omega
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2some (p : Nat → Bool) {h k : Nat} (hk : h < k) (ok : p h = true) :
    someAt p k = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [someAt,Bool.or_eq_true]
    by_cases t : k = h
    · exact Or.inl (t.symm ▸ ok)
    exact Or.inr (ih (by omega))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2start (n e : Nat) (he : e < 49) : code (R2paint n 0) e = 63 := by
  have tab : ∀ j : Fin 49, code (R2paint 0 0) j.val = 63 := by decide +kernel
  exact tab ⟨e,he⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2cover_eq (n h e : Nat) (he : e < 49) :
    code (R2cover n h) e = if col n h (e/7) = e%7 then 127 else 0 := by
  simp only [R2cover,R2row_eq _ _ _ _ (fun _ => by decide : ∀ _ : Nat, 127 < 128),
    show e/7 < 7 by omega,true_and]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2paint_ok (n e : Nat) (he : e < 49) (k : Nat) (hk : k ≤ 6) :
    primary n (R2paint n k) e = true := by
  induction k with
  | zero => simp only [primary,tag,R2start n e he]; rfl
  | succ h ih =>
    have step : code (R2paint n (h+1)) e =
        if col n h (e/7) = e%7 then R2letter n h (e/7) else code (R2paint n h) e := by
      rw [R2paint]
      simp only [R2or,R2and,R2xor,R2cover_eq n h e he,R2row_eq _ _ _ _ (R2letter_lt n h),
         show e/7 < 7 by omega,true_and]
      split
      · rw [R2full,Nat.xor_self,Nat.or_zero]
      · rw [Nat.and_zero,Nat.xor_zero,Nat.zero_or]
    by_cases a : col n h (e/7) = e%7
    · rw [if_pos a] at step
      let t := rank n h (e/7)
      have ht : t < 8 := by unfold t rank entry; omega
      have hi : tag (R2paint n (h+1)) e = t ∧ target (R2paint n (h+1)) e = 7 ∧
          (unique (R2paint n (h+1)) e != 1 ||
            single (flags (fun i => rank n 0 i == t) 7)) = true := by
        simp only [tag,target,unique,step,R2letter,R2uniqueness_eq]
        unfold t at ht ⊢
        cases q : single (flags (fun i => rank n 0 i == rank n h (e/7)) 7) <;>
          simp <;> omega
      rw [primary]
      simp only [hi.1,hi.2.1,hi.2.2,beq_self_eq_true,Bool.true_and,Bool.and_true]
      rw [Bool.or_eq_true]
      exact Or.inr (R2some _ (h := h) hk (by simp [a,t]))
    · rw [if_neg a] at step
      simp only [primary,tag,target,unique,step]
      exact ih (by omega)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2taken (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => R2taken n k ||| R2cover n k
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2multi (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => R2multi n k ||| (R2taken n k &&& R2cover n k)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2places := 0x1020408102040810204081020408102040810204081020408102040810204081020408102040810204081
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2must (n : Nat) := R2multi n 6 &&& R2places
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2taken_ok {n k e : Nat} (he : e < 49) (p : code (R2taken n k) e ≠ 0) :
    ∃ i, i < k ∧ col n i (e/7) = e%7 := by
  induction k with
  | zero => simp [R2taken,R2zero] at p
  | succ k ih =>
    rw [R2taken,R2or,R2cover_eq n k e he] at p
    split at p
    · exact ⟨k,Nat.lt_succ_self _,by assumption⟩
    · rw [Nat.or_zero] at p
      obtain ⟨i,hi,gi⟩ := ih p
      exact ⟨i,Nat.lt_succ_of_lt hi,gi⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2multi_ok {n k e : Nat} (he : e < 49) (p : code (R2multi n k) e ≠ 0) :
    ∃ i j, i < j ∧ j < k ∧ col n i (e/7) = e%7 ∧ col n j (e/7) = e%7 := by
  induction k with
  | zero => simp [R2multi,R2zero] at p
  | succ k ih =>
    rw [R2multi,R2or,R2and,R2cover_eq n k e he] at p
    by_cases h : code (R2multi n k) e = 0
    · rw [h,Nat.zero_or] at p
      split at p
      · rw [R2full] at p
        obtain ⟨i,hi,gi⟩ := R2taken_ok he p
        exact ⟨i,k,hi,Nat.lt_succ_self _,gi,by assumption⟩
      · simp at p
    obtain ⟨i,j,hij,hj,gi,gj⟩ := ih h
    exact ⟨i,j,hij,Nat.lt_succ_of_lt hj,gi,gj⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2many {n e : Nat} (he : e < 49) (p : code (R2multi n 6) e ≠ 0) :
    single (own n e) = false := by
  obtain ⟨i,j,hij,hj,gi,gj⟩ := R2multi_ok he p
  have size : own n e < 2^6 := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    cases q : (own n e).testBit k with
    | false => rfl
    | true => exact (Nat.not_lt_of_ge hk ((bitOwn _ _ _).mp q).1).elim
  have tab : ∀ x : Fin 64, ∀ a b : Fin 6,
      a.val < b.val → x.val.testBit a.val = true → x.val.testBit b.val = true →
      single x.val = false := by decide +kernel
  exact tab ⟨_,size⟩ ⟨i,Nat.lt_trans hij hj⟩ ⟨j,hj⟩ hij
    ((bitOwn _ _ _).mpr ⟨Nat.lt_trans hij hj,gi⟩) ((bitOwn _ _ _).mpr ⟨hj,gj⟩)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2mandatory_ok (n e : Nat) (he : e < 49) : mandatory n (R2must n) e = true := by
  have tab : ∀ j : Fin 49, code R2places j.val = 1 := by decide +kernel
  simp only [mandatory,R2must,R2and,show code R2places e = 1 from tab ⟨e,he⟩,Nat.and_one_is_mod]
  by_cases h : code (R2multi n 6) e = 0
  · rw [h]; rfl
  · rw [R2many he h]
    have eq : code (R2multi n 6) e % 2 = 0 ∨ code (R2multi n 6) e % 2 = 1 := by omega
    rcases eq with hh|hh <;> rw [hh] <;> rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2every_ok (n m k : Nat) (hk : k ≤ 49) :
    every (fun e => primary n (R2base n) e &&
      mandatory n (if m == 0 then 0 else R2must n) e) k = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [every,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨R2paint_ok _ _ hk _ (by decide : 6 ≤ 6),?_⟩,ih (by omega)⟩
    split
    · simp only [mandatory,R2zero]; rfl
    · exact R2mandatory_ok _ _ hk
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2rows (f : Nat → List Nat → List Nat) (L : List Nat) :=
  f 0 (f 1 (f 2 (f 3 (f 4 (f 5 (f 6 L))))))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2visit (n j : Nat) : Nat → Nat → Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, _, x, L => x::L
  | k+1, busy, seen, rep, x, L =>
    let h := 5-k
    bif Nat.beq (Nat.land seen (flag h)) 0 then
      R2rows (fun i t =>
        let a := axes n h i
        bif Nat.beq (Nat.land busy a) 0 then
          let e := loc n h i
          let o := R2owner n e
          bif Nat.beq (Nat.land o (flag j)) 0 then
            let r := Nat.lor rep (Nat.land seen o)
            bif Nat.beq (Nat.land r (Nat.sub r 1)) 0 then
              R2visit n j k (Nat.lor busy a) (Nat.lor seen o) r (Nat.lor x (flag (7*e))) t
            else t
          else t
        else t) L
    else R2visit n j k busy seen rep x L
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2stage (n j h : Nat) (f : Nat → Nat → Nat → Nat → List Nat → List Nat)
    (busy seen rep x : Nat) (L : List Nat) : List Nat :=
    bif Nat.beq (Nat.land seen (flag h)) 0 then
      R2rows (fun i t =>
        let a := axes n h i
        bif Nat.beq (Nat.land busy a) 0 then
          let e := loc n h i
          let o := R2owner n e
          bif Nat.beq (Nat.land o (flag j)) 0 then
            let r := Nat.lor rep (Nat.land seen o)
            bif Nat.beq (Nat.land r (Nat.sub r 1)) 0 then
              f (Nat.lor busy a) (Nat.lor seen o) r (Nat.lor x (flag (7*e))) t
            else t
          else t
        else t) L
    else f busy seen rep x L
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2stage_eq (n j k : Nat) :
    R2stage n j (5-k) (R2visit n j k) = R2visit n j (k+1) := by
  funext busy seen rep x L
  rw [R2visit]
  rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2unroll (n j : Nat) :=
  R2stage n j (5-5) (R2stage n j (5-4) (R2stage n j (5-3)
    (R2stage n j (5-2) (R2stage n j (5-1) (R2stage n j (5-0) (R2visit n j 0))))))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2unroll_eq (n j : Nat) : R2unroll n j = R2visit n j 6 := by
  unfold R2unroll
  rw [R2stage_eq n j 0,R2stage_eq n j 1,R2stage_eq n j 2,
      R2stage_eq n j 3,R2stage_eq n j 4,R2stage_eq n j 5]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2menus (n : Nat) : Nat → Nat → List Menu
  | 0, _ => []
  | k+1, m =>
    bif Nat.beq m 0 then []
    else
      let d := m%8
      let j := 7-d
      (8*d,(R2unroll n j 0 (flag j) 0 0 []).eraseDups)::R2menus n k (m >>> 3)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2samples : List Nat → Nat → List Batch
  | [], _ => []
  | n::ns, m =>
    let w := m%262144
    (R2base n,(if w == 0 then 0 else R2must n),R2menus n 6 w)::R2samples ns (m >>> 18)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
abbrev R2sub (A B : List Nat) := ∀ x ∈ A, x ∈ B
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2row_ok (f : Nat → List Nat → List Nat) (p : Nat → Bool) (L X : List Nat)
    (q : R2sub (R2rows f L) X)
    (step : ∀ i z, R2sub (f i z) X → p i = true ∧ R2sub z X) :
    Cat.Fast.rows p = true ∧ R2sub L X := by
  obtain ⟨a0,q0⟩ := step 0 _ q
  obtain ⟨a1,q1⟩ := step 1 _ q0
  obtain ⟨a2,q2⟩ := step 2 _ q1
  obtain ⟨a3,q3⟩ := step 3 _ q2
  obtain ⟨a4,q4⟩ := step 4 _ q3
  obtain ⟨a5,q5⟩ := step 5 _ q4
  obtain ⟨a6,q6⟩ := step 6 _ q5
  exact ⟨by simp only [Cat.Fast.rows,a6,a5,a4,a3,a2,a1,a0,Bool.and_true],q6⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2visit_ok (n j k busy seen rep x : Nat) (L X : List Nat)
    (q : R2sub (R2visit n j k busy seen rep x L) X) :
    Cat.Fast.visit n j X k busy seen rep x = true ∧ R2sub L X := by
  induction k generalizing busy seen rep x L with
  | zero =>
    rw [R2visit] at q
    rw [Cat.Fast.visit,List.contains_iff_mem]
    exact ⟨q x List.mem_cons_self,fun t ht => q _ (List.mem_cons_of_mem _ ht)⟩
  | succ k ih =>
    rw [R2visit] at q
    simp only [R2owner_eq] at q
    rw [Cat.Fast.visit]
    dsimp only at q ⊢
    cases a : Nat.beq (Nat.land seen (flag (5-k))) 0 <;> rw [a] at q
    · exact ih _ _ _ _ _ q
    simp only [cond_true] at q ⊢
    refine R2row_ok _ _ _ _ q ?_
    intro i z
    cases a1 : Nat.beq (Nat.land busy (axes n (5-k) i)) 0
    · exact fun t => ⟨rfl,t⟩
    cases a2 : Nat.beq (Nat.land (own n (loc n (5-k) i)) (flag j)) 0
    · exact fun t => ⟨rfl,t⟩
    cases a3 : Nat.beq (Nat.land (Nat.lor rep (Nat.land seen (own n (loc n (5-k) i)))) (Nat.sub (Nat.lor rep (Nat.land seen (own n (loc n (5-k) i)))) 1)) 0
    · exact fun t => ⟨rfl,t⟩
    exact ih _ _ _ _ _
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2shape (n must : Nat) : Nat → Nat → Nat → Bool
  | 0, _, used => must == 0 || used == 63
  | k+1, m, used =>
    bif Nat.beq m 0 then must == 0 || used == 63
    else
      let d := m%8
      let j := 7-d
      j < 6 && 8*d == 8*(7-j) && used &&& flag j == 0 &&
        (R2shape n must k (m >>> 3) (used ||| flag j) ||
          (R2unroll n j 0 (flag j) 0 0 []).eraseDups.isEmpty)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2shape_ok (n must k m used : Nat)
    (h : R2shape n must k m used = true) :
    Cat.Fast.menus n must (R2menus n k m) used = true := by
  induction k generalizing m used with
  | zero => exact h
  | succ k ih =>
    rw [R2shape] at h
    rw [R2menus]
    cases a : Nat.beq m 0 <;> rw [a] at h
    · simp only [cond_false, Bool.and_eq_true,Bool.or_eq_true] at h
      simp only [cond_false,Cat.Fast.menus,Nat.mul_div_cancel_left _ (by decide : 0 < 8),
         Bool.and_eq_true,Bool.or_eq_true]
      refine ⟨⟨h.1,?_⟩,?_⟩
      · rw [R2unroll_eq]
        exact (R2visit_ok _ _ _ _ _ _ _ _ _ (fun _ ht => List.mem_eraseDups.mpr ht)).1
      · exact h.2.elim (fun t => Or.inr (ih _ _ t)) Or.inl
    · exact h
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2audit : List Nat → Nat → Bool
  | [], _ => true
  | n::ns,m =>
    let w := m%262144
    let t := if w == 0 then 0 else R2must n
    R2shape n t 6 w 0 && (t >>> 343 == 0) &&
    R2audit ns (m >>> 18)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2audit_ok {ns : List Nat} {m : Nat} (h : R2audit ns m = true) :
    Cat.Fast.zip ns (R2samples ns m) = true := by
  induction ns generalizing m with
  | nil => rfl
  | cons n ns ih =>
    simp only [R2audit,Bool.and_eq_true] at h
    rw [R2samples,Cat.Fast.zip,Cat.Fast.valid]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨R2shape_ok _ _ _ _ _ h.1.1,h.1.2⟩,R2every_ok _ _ _ (by decide)⟩,ih h.2⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2word (i : Nat) : Nat :=
  (bif Nat.ble i 1749 then
  (bif Nat.ble i 749 then
    (bif Nat.ble i 249 then
      ((0x16590001b8252106151a00010c19629e14d10001467e0c0214d000010b4341e714d0000106db2a2f14a80001469f619c14900001469f64fc1478000188576e441478000188276acc14720001102125de1429000125ae0c02142800010f33839f142800010ae32edf14280001064b7067142200010f456761142200010aad881914150001837656a9141400014550838f1401000140b5bbb613e9000140b525b613e30001677f0c1813cb000162e70a2013ca000106192f0e13810001467e0c02138000010ebb6bff138000010e8b62cf1380000109f362b71380000109f341e713800001058b8c9f137a00010eb56bf9137a00010eb54b29137a00010a05674913710001298dc036137100012075bbb613410001208dbbb6132200010a214fde13220001057162ce12c70001671887ef12c700014ae06bb712c70001464887ef12c700012ed8914f12c700012adc413012c6000125de677912c6000125ae467912bf0001dc878cc812bf000188276bf812bf00018377469012bf000141ef25c012be00013389c03612be0001338987f612b80001338fdc8712af00014ae08c8712af00014ae02a1712ae00016ad1271d12ae000141fe839912a70001dc8741e012a70001bbb7211012a700016c07881812a700014b37674812a70001469f62b012a100016726914e1297000165d42b70129700012ea8704f129700012ea84f7f129700012a108c8712960001881e4679129600012a764b41128f000125b741c8127e000125c6883112770001913f751012770001913f544011c10001b83d211e11c0000125e7ba1c11bc0001b7f8838f10c800010beb62b710c800010beb41e71021000120fe874a1020000114a32a770ff80001bbb761540fe100016e8d541e0fe00001bbb720740f95000162d64f410f79000121160b420f78000113e325df0f72000113dd25d90f7200010aad88190f72000105fd83690f51000140cd25b60eec00012510bbb70eca00010a0546790ec1000120a5bbb60ec100012075bbb60ec00001dc8727c40ec00001bbb721f40ea9000120a5bbb60e470001bd4c24080e4700016748467f0e470001674825af0e47000162c8839f0e4700016298836f0e470001629820ff0e4700014b288ccf0e4700014678881f0e4700014678674f0e470001467825af0e47000141e062b70e4700012a588ccf0e4700012a586bff0e47000125c046970e47000125a8674f0e460001bbaedc790e46000162b683810e460001542e33590e4600012a2e4af90e3f0001e10770780e3f0001e10770600e3f000162bf25d80e3f000141ef25d80e3e0001748a61e10e3e000170a9dc860e3e000155b24c690e3e00014fd988260e3e00014fd96c060e3e0001358a27910e3e000134e22b990e3e000134e222390e3e0001343a26410e3e00012f0983760e3800015504470b0e38000134342aeb0e170001464887ef0e1700014648257f0e1700012a288c9f0e1700012a284aff0e1700012578464f0e160001839e62c90e16000125de67790e0f0001bbb762b00e0f00018cd770a80e0f00014b4f88180e0f00014b372f080e0f0001430847eb0e0e00016caa63310e0e00014fa96bd60e080001914f2a670e080001914f2a370e080001707fbbb70e0800014faf83bf0dfe000125de46a90df000017067c0370d290001b83d41d60d290001b83d21360d280001214fb9740d240001b7f84fb70c3300012edf06c00c180001109b67670c180001108341ff0c030001467f13800bea000110c941ce0b7000010fdb839f0b450001dc866ad10b42000106c142160afa00010619338e0ac90001214674420ac8000113cb62e70ac8000113cb21470ac200010f4525c10a21000141fe10820a200001133b46af0a20000105a391370a100001bbb7303409af000141e0838709af000141e0211709af000141c8836f09af000125c0883709af000125c0676709af000125c0469709af000120f841cf09ae000186f1435509ae0001671e257909ae00016501dec509a70001bbb74b2809a7000188276bf809a7000183774b2809a7000162d746a809a6000173ca65e909a60001357222e109a000014b47dc8709a000012a77dc8709a000012a77c03709a000012a774f9f09970001b92c48e00997000141e083870997000141e021170997000141c8836f0997000141c8629f0997000141c820ff0997000125a8881f0997000125a8674f0997000125a8467f0997000120f841cf09960001881e25a909960001838641e10996000121464211098f000173f86f1b098f000146b762c8098e00014f0a53d1098e00014b298376098e00012a5962a6098800014b2f337f09670001257887ef096700012578671f09660001838662b1096600012146421109660001212e41f9095f000188276bf8095f0001676f4b40095e0001862a8f7107680001154b4b4707680001151b4217063200010f792a76061800010a9b62b70609000153158c8e060800012a6748dc060400014a00bbb7057000010e8b62cf0517000141e08387051700012128839f051600018499ba9505160001836e62990516000162ce2129051600012b716ab504ff0001bba8dc7f04ff0001b9d46da004ff0001211041e704fe0001d8c924c504fe00014216214104f6000188316c1e04f6000167612f1604df000183a7677804df00016c07838004df00014308558304df000143084c8304df0001426054db04df00012a7f469004de00016b2a61e1016800010f4b8837007700018760907b004e00014d79b975004700014b376298 >>> ((i-0)*64)) % 18446744073709551616 + 18446744073709551616)
      else
      (bif Nat.ble i 499 then
        ((0x3301000141e62c123300000129bb707f33000001298b881f32ec000105604f9f32bc00010ea88c8f30f10001467e0c0230f1000104de4c5230f1000104de2b8230f000013543421730f000012c2b467f30f000012c2b04df30f000012c1362b730f000012c13004730480001349b421730430001836846f43042000134c54b41303500014b3677793002000134f9836e2fa1000183860a9a2f9a0001262583692f840001218b04f02f6c0001218b09882f5c00014aa812c72f1700018818467f2f170001881804df2f1700018524df702f170001676088372f170001676004f72f1700016748881f2f1700016748467f2f170001674804df2f1700016298836f2f170001629841cf2f1700014b288ccf2f1700014b28098f2f160001dc7ebba92f160001098e6bf92f160001004683812f0f0001e1074fa82f0f0001bbb709a02f0f00010c1815332f0e000170a9838e2f0e000155b243092f0e00014fd9676e2f08000155044bbb2ee700016718464f2ee700014af88c9f2ee7000112b8752f2ee60001bf1989152ee600017779d9fd2edf000183774fd82ed90001e10662b62ecf00011654b7f82ece0001881e04d92ece000109a64b412ec1000167260e3e2eb60001884e46a92eb6000104f667612eae00019119544e2e51000187ee22522e5100016c1634222e500001298b881f2e500001298b467f2e2400010ea8e1072e2200013301464e2d510001b8cd05162d5000010517415c2d4c0001b88842072c410001629e07522c41000141fe70fa2c400001355b050f2b990001421632a22b7100016f65e1062b700001883f6e442b7000010517b8cc2b25000162d64a012b0c00014a900dff2b0a0001345183862af1000162e632a22aea000134350e392a7f0001838062b72a7f0001676088372a7f000162c8839f2a7f000162b083872a7f000162b041e72a7f0001469088372a7f0001469067672a7f0001469004f72a7f000141f8839f2a7f000141e062b72a7e000141fe83992a770001dc874b282a7700010f7806332a760001747266912a760001732265412a76000109a1bbb62a7000016c170e172a67000162b083872a67000162b041e72a6700016298836f2a670001629841cf2a6700014678881f2a6700014678674f2a670001467804df2a67000141c8836f2a6700010e3870af2a6700010e384fdf2a660001838641e12a660001824147ed2a66000104de46792a5e00018eb285692a5e00016bf94fe62a5e00010989dc862a590001dc86545e2a580001098f67272a370001464887ef2a360001883646912a360001839e62c92a36000162ce83992a360001050e46a92a2f0001dc876c102a2f0001bbb74b282a2e00018c9970862a2800018c9f46872a2800016bcfc0372a2800016bcf46b72a1e000195ce12892a1e000141fe62c92a110001c036098e2a1000018c87dc872a1000014ae762ef29d900010e8dc03629d200012e51542e29c10001133d4f8629c0000146b70c0429a10001545e6eba29a000012e23883728b40001b88842072791000162ce1082279000013543421727800001dc8745f4277b0001629f3450271c00016ad0c037271c00016170e107271b0001913714d0271a000134f90e0e26e2000134dd0e3926e2000134c509a126cd000183692aea264100010e3e358a26410001098e6fda26400001342309a7264000012f8b098f263b00010988302c263a00012f8509892625000183692b9225e7000141e0838725e7000141e062b725d8000146af6bd725cf000141c8836f25cf000109a04b4725c700016c1f839825c600010f4a0ac925c6000104f1bbb625c10001425a4ba525c00001883741d725c0000150e4430325b7000141c8836f25b7000109888ccf25b7000109886bff25b7000109884b2f25b6000191364f9125b60001839e41f925ae000188194fe625a900010996544625a80001881f41d725a80001674fbbb725860001d97144ed2586000195e612a12586000115518e9d257f000183a76778257f00016c078818257f00014b4f67602578000187ef421f253a00012e51751624f10001752e2fba24f1000162ce2f5a24210001b8b5051624090001bd6509ae22e100014b2e10b222e1000146ae153222e00001357309a722e0000130db6bff22e0000130db098f22da0001356d09a122da000135550509223900018ce632d222390001884e32ba22390001884e148a223900014b2e100a2238000134cb09a72238000130334b2f223800012b83881f22380001271b0df722330001050835542233000104d84ba42233000104d82ad422320001302d098922320001301504f1219100016bfe30da218b00010988302c218b000104f03014218a00012ad504d9214e000112be545921470001882770a82147000167570e38214700014b3783682146000162e1dc8621460001556a4c69213700010508884f213700010508677f21370001050846af21360001881e4679212f0001bbb762b0212f0001bbb74210211f000109a04b47211f000104f08837211f000104f06767211f000104f04697211e0001884e0509211700014fe78368211700010f7813cb2110000162b7bbb72107000109888ccf2107000109886bff2107000104f067672107000104d8881f2107000104d8674f2107000104d8467f210600018ce609a1210600018a51079d210600016bfe098920ff00016787839820fe000147a24c6920fe000141c9099620fe000106aa0b7120a2000129a1545e206100010eed838e1700000125b7d96c16fd00016c1e4551 >>> ((i-250)*64)) % 18446744073709551616 + 18446744073709551616)
        else
        ((0x4b370001674825af4b370001674804df4b3700012f080e3f4b360001bbaedc794b2f00018760907b4b2f000183772a704b2f0001051721284b2e00018cc9dc864b2e0001712a63314b2e00010989dc864b2800010eb4137b4b070001338812bf4b0700012ed8914f4b0600017779da2d4b060001050e67794af800018c9f62d74af800016bcfe1074af80001095f337f4aef000189bcdf884aee0001bca911a54aee0001629e83694aee0001050e67794ae7000188276bf84ae7000183776c104ae000018c8712af4ae000012a1783a74a900001dc876b744a710001050e54da4a70000153bb0e3f4a4400013440e1074a43000183874e784a43000183870ed04a0100010f35c0364a0100010605bbb64a000001676f2b244a0000016757825449e900010ae525e649c9000188364ef249c800014e4b8837497000016c1fdf84497000010997b92c48e10001b92d099647d200014309335e47b800014353704f47b300012a58505447b2000155ad0e3947b2000155952a7147a900018fd5e10647110001839e4e32471100018386499a4711000109a6559a470a000155050e39470000012a7f825446b7000162c8839f46b7000162c8212f46b60001098e2a5946af0001dc8709a046af0001bbb72f0846af0001211f04f046af000110c802d346af00010c1802d346af0001099725a846ae0001133a0a21469f000109a06c17469600016761838e4696000125c1dc864696000104f1bbb64690000188372a3746870001629820ff468700012f080e3f468700012a586bff468700012a58098f468700010e382f0f46860001da4965154686000112be3389467e000188196c06467e00016749bbb6467900010eca09ed464f0001dc876778464f0001bbb76748464f000121370508464e0001634a6c91464e00012579c036464e000125790e164648000187ef62ef4648000187ef0e1745f5000162a6d9b945f5000162a6be2945c000014edb839f4565000162be3441455100010665bbb645190001338e6eba444800010517ba94444800010517ba7c4448000104ffb9d44448000104ffb8b444310001be0d09ae4352000147b970ae430900016bfe4e62430900016bfe10b243090001050e54da43090001050e355a4308000155b32f0f4308000150eb04f7430800014c5304df43020001559509a143020001557d05094302000150e525c142c2000147113376426100018cce4e6242610001050e34b24260000154db050f425a000155050e39425a000150550989425a0001503d04f1421f00010c3485b8421700018cd770a84217000167570e38421700012a6762984217000104ff21104217000104e720f842160001354230f142070001bd7c24084207000125d8050f41ff0001bbb7838041ff00012a7f836841fe00012129bbb641fe00012129051641f9000109ae62b641ef000125c0883741ef000125c004f741ef000109882a5f41ef00010508677f41ee0001b7f911bd41ee0001883604f141e700018ca7707841e7000130f0354341e600018381676e41e600016c62714141e600012111bbb641e60001211104fe41e600010bea076941e100010eca0a0541e100010eca055541e000018387099741d7000125a8881f41d7000125a8674f41d7000125a804df41d7000109888ccf41d7000109886bff41d7000109882a5f41d7000104f0883741d60001b81111bd41d600018cce098941d60001881e25a941d60001881e04d941cf00016c90759341cf00010517212841ce0001874a8c1141ce00018369dc8641ce00016299099641ce000120f9bbb641ce000120f90996415d000109ae2409415c000134280e47413100013425c036413000010517b95c4130000104ffb9444111000104de8aaa408900010afdbbb6408900010afd62d6406900012a7654f2371000010517b8b4370d00016c060ec1370d00014fe6056136810001b8b5051636810001b8b504fe36810001b89d099636800001421fba1c3680000109afba94368000010517baac367d000170864131367d00016c060ec1367d00014fe6056136640001bd506bd735a10001098e510235a1000104f650ea3579000185fdc036356100018f5de106356000010517b8cc354200012c414fde35420001279162ce34f90001467e2c2a34f9000104de2c2a34f90001005e907a34f90001005e30aa34f800013033098f34f200012b7d881934d000014b3764fc34d000014b37646c3451000104f66fc23451000104de8b5234510001005e8fd2345000012f5b62cf344a00012f856bf9344a00012f6d8831344a00012f6d6761344a00012ad588193440000162ef47d4343a00012af1911e339700016bc84aff339700016bc8095f33970001671887ef339700014fa80e0f33960001def972c5338f0001dc874b28338f0001dc870988338f000141d70988338f000109af4690338e00010f920619337f00014f909137337e0001bbaedc79337e0001629e41c9337e0001464e87e9337e000104f6676133770001e107707833770001bbb704d83377000187f75458337700010e4762b03377000109af41e0337600016a226ea133760001544187f633700001751741d7336600018cce4b2933660001098e6bf93366000104f68831335f00010e4741c8335f00010b70103b335f000109976298334f000151f4bdc8334e00010e3e4fd9334e000104f66761334e000104de881933460001831287613340000174e7dc873340000174e7c0373301000187ee225233010001674e2ada33010001671e22fa330100014ae62312 >>> ((i-500)*64)) % 18446744073709551616 + 18446744073709551616)))
    else
    (bif Nat.ble i 1249 then
      (bif Nat.ble i 999 then
        ((0x632a00016c75467962ef0001dc78bbaf62ee0001bbaedc7962ee00018dc9bac562e70001bbb746a862e700014b37836862e7000146870e3862e70001099741c862e70001099720f862e7000104e720f862e600012141bbb662e60001151a076962d7000146a825df62d7000146a8050f62d60001050e25d962cf0001bbb7211062cf0001bbb7098862cf000105700eeb62cf0001051741c862cf000104e720f862ce000150d247b962ce00010e8a138162bf00014690883762bf0001469025c762bf0001469004f762bf00012a7009a762bf000125d8050f62bf000125c0469762bf000125c004f762be000112be545962be0001095e2a2962be00010879bcd562b70001bbb7467862b700014fe7881862b700010e4741c862b7000109af25a862b6000141e1dc8662b6000141e125ce62b600012c12279162b600010a9a061962b100012a7e12a662b0000183870dff62b000012c0c278b62b000012abc344b62b0000109ec137b62a700014678881f62a70001467825af62a70001467804df62a7000145f4344062a700012a704b4762a700012a584b2f62a7000125c0883762a7000125c004f762a7000109a04b4762a7000109884b2f629f00014b4f8398629e000186a29019629e000183694b36629e000183692f16629e000141c92f16629e000141c90996629e000120f9bbb6629e000120f904e6629e0001060214296298000126242aeb6298000105540ecb620100014bdd838e6201000142c5dc866201000142ad09ae62000001bbb7271c62000001bbb722846200000109afb9ec61e0000174732a7761e000016fdb098f61e000016fc388376171000134e5dc86617100012735dc8661710001271d09ae61700001bbb7208c61390001098e4f0a613800016a83881f60f90001103ddc8660e100010b8d421e60e00001bbb7060460e000012a7f165460e0000125e7da2c60c90001103ddc8660c4000114904657609100012a7674725750000104e7b92c573800012a670f6456a90001b97562be56a800012a670f6456a800010517ba7c568c0001be10706f55b50001dc866b6155b50001dc86344155b50001dc8613e955b400018240dc8755ad00012f094bba55a000012107060455a000010dff847c558900018b85e106558400018228c037556a00014c6962ce5521000125ae4c5255210001098e30325521000104f64ef2552000014bab04df550500012f094c62546700018c982a2f5467000170782edf5467000170780e0f54660001629e8369546600010e0e70795466000104de6749545f0001bbb72128545f0001bbb70058545f0001211f04f0545e0001338987f6545e000112b9c0365458000112bf214f544e0001839e2129544e000162ce2129544e000129c105a5544e000125c604f1544e000120fe6299544e0001098e8cc954470001bbb704d854470001bbb70040544700010e4725a8544700010e472110544000013377dc875440000133778c8f542f000104e720f8541f0001dd5c3710541f00016f3434b8541f00016a843008541e0001674e04d9541e00012a5e8cc954160001619a65e954100001334704e753d1000104f66f1a53d1000104f650ea53d000014ef304f753d000014a5b674f53a400012630e10753a200014f218c86532900012a2e47d2532800014e4b67675328000149b3881f52e400010f508c8f52e2000149c9214652b40001d95812c7521000012a1fb7f451190001629e07525119000104de2c2a50f10001826d6c0650d400018ba0334f50d3000162cf532850d3000162cf49c8508d0001dc867131507100012a76559a5071000109a634ca5070000154c32147506b0001836826cc506a00014ba588195060000109af265c5048000109af64fc5048000109af646c503c0001425b04d84fe70001881825af4fe70001881804df4fe70001836820ff4fe700016e2cdef84fe700016bf82a5f4fe700016bf8098f4fe600012a5e6bf94fe60001211683814fe60001098e6bf94fe6000104f667614fdf00012c4035434fdf00010a2013234fde0001940a81614fde000170a9dc864fde000132ea29a14fde00012f09bbb64fde00010e39bbb64fb7000187e8671f4fb700013388752f4fb70001338812bf4faf0001c0370df04faf0001099725a84fae00019149e1064fa800010e0f87f74f970001dc8770a84f970001838f70a84f9700010b7006ab4f8600012a5e6bf94f400001dc87271c4f21000183b654c24f200001538b050f4f200001537362e74e78000152fb2a774e78000152e325df4e78000149b3881f4e08000104ffb92c4d780001007fba044d5d000112ae8ba14c690001212e10824c6900010e3e358a4c6800015583050f4c680001556b62e74c680001556b21474c550001bbb681b14c53000125af63304c520001511925de4c4100018705dc864bf400016b60c0374bc100010e3e34e24bc00001502b212f4bba000146f583694ba40001425b04f04b4f00018818674f4b4f00018398212f4b4f0001838062b74b4f0001838021174b4f0001676088374b4f0001676004f74b4e0001839e62c94b4e0001704e2ea94b4e0001257e67194b4e000104f688314b470001210709884b46000175c263314b4600016c11883e4b46000134ca22394b4600012a71838e4b4600012a7183764b4600012a7167564b4000016c17c0374b4000016c1712974b40000134c430434b40000109a791574b370001dc78bbaf4b370001838062b74b370001838000474b3700018368629f4b370001836820ff4b3700016748881f >>> ((i-750)*64)) % 18446744073709551616 + 18446744073709551616)
        else
        ((0x81b100012315bbb681b00001c03733f481aa000194210df681980001bbb7208c8161000109a673ca8161000104de8b528121000110b5dc8681200001dc87636481200001dc874354811a00018a19338e810900010c0562be810900010785421e77790001da45837677790001da2d8376777800014b37be9c7778000146b72bb475c8000141d7d9fc75c8000141d7be6c75c8000125cfbe8475370001df3c89c075360001dc7ebba9753600015211b98d751f00018c804ae7751e000146ae25d9751e000142162141751e000141ce8369751e0001050e25d975170001051741e0751600010a520ed1751000015447214f7507000191182eaf7506000146ae050975060001005e41f974ff000104e720f874f80001335fe10774ee0001bf49924574ee0001883625c174ee0001881e25a974ee0001836e41c974e700014fb7338874e7000124f029d374e60001811a856974e000013347bbb774a000016fab212f74a0000166ab095f73f900014b2e0eba73f90001098e8f5a73f800016a83467f73f800016183911f73e4000134d0e10773510001836e65d273510001467e6a827350000169db25af733b00012f0f63307325000191265511732300012a7761e0730b000146af714072c800014b07b9d472390001b9d5211e7141000120fe667a7130000125cf853c711900018315dc8670b700018cc8098f70b70001881804df70b6000180f1079d70b6000125c6883170b6000125ae881970b600010046838170ae00014fd9882670ae00010e392a66708700018c98095f70870001556c86f070860001839e41f97086000135918aad7086000125de050970860001095e8c9970860001050e25d9707f0001dc874678707f000125cf41e0707f000104ff2110707e00014fa987f6707800010e0f8377706f00018c804ae7706700014b372f0870600001913725e7706000012ec7dc87706000012ec7c03770560001881e4679705600012a2e8c997056000112a654417056000104de4679704f0001c0374fa8704f0001c0370e08704f000154679130704e0001435247b9704800014f7f8377701000012a67da14701000012a67be846f650001dc8630c96f4800016a6b83876ea100014216739a6ea100012a1662126ea00001730b25df6e2c0001def833976da10001b9d504fe6d840001be702ee76c9100012146556a6c910001050e55826c900001639333476c8100018315dc866c800001dc8742c46c800001bbb706f46c1f0001883046976c1f0001883025c76c1f0001883004f76c1e0001464e87e96c1e0001005e83996c17000141ef25d86c1600014b41838e6c16000113520ed16c10000109a733676c070001dc78bbaf6c0700018818467f6c070001881804df6c070001838021176c0700014fd82f0f6c060001bbaedc796c06000148e1b98d6c060001335e54296bff0001210709a06bfe00014b2983766bfe00012a59dc866bfe00012a5983766bfe00010989dc866bfe00010989bbb66bfe0001098941d66bf80001098f87f76bd700014fa80e0f6bd600014fde0e396bcf0001468709a06bc80001250432fb6bbf000189bcdf886bbf00014f900df76bbe000112a633716bbe00010df64f916bb70001469f2a706bb60001819286116bb6000121c234516bb60001207233016bb10001337e09a66b750001dc868c316b750001dc862b716b7400014700dc876b60000112af4a5c6b60000104e7412c6b40000166c30df76ad100012285bbb66ab80001dc874bf46a9800016f03839f6a980001615387ef6a6b000141e76ea06a2200016ea141e669f10001338e4e9269dc00010fe0c03769940001def812c768f0000109af271c68ed000112aeda0167e100012146151a67e100010e3e73e267e100010e3e358a67e10001098e30da67e1000100462c1267e00001637b4f7f67da000175d52f0967da000171254b29678700018398212f677e000125d94206677e00010509bbb6677e0001050941ee677e0001050921366778000146af83a76778000146af838f676f0001838041e7676f000183802117676f00014fd82f0f676f00014fd80e3f676f00014b402a77676f00014b4009a767670001211f050867670001096725786766000104f1bbb667570001836820ff675700014fd80e3f675700014b28098f675700012a7009a7675700010e382f0f67560001de514e05674f000114280a9b674800012ad42f9b674800010a04137b672700012ed84faf672700012ec00df7672600012a764b41671f0001bbb74678671f00014fe78818671f000115780c03671e0001257909666718000187ef4b3766dc00014700bbb766c500012f1644d966c500012f16444966c500012f1640a166ac0001506005176691000109a675c266900001747309a7669000016fdb098f669000016fab839f659100010b8dbbb665900001dc870f6465190001da2d25e66500000187f734cc650000014b4fdf6c64710001ba0525e664710001b9ed0516637b00014f7f0c18637a000167e14fae634c000190e0c037634c000190e00997634c00018c30dc87633100014b467322633100014b2e6e8a633100012f0e733a633100012a5e5102633100010e3e73e2633100010e3e55b263310001098e30da6331000104f630c26331000104de4c526330000175c32a7763300001712b4b2f633000017113469763300001711304f7633000016cab0e0f633000016c7b25af633000016c7b04df632a000175d50e39632a000175bd2a71632a000175bd09a1632a000171252a59632a000171250989 >>> ((i-1000)*64)) % 18446744073709551616 + 18446744073709551616))
      else
      (bif Nat.ble i 1499 then
        ((0x8ccf0001051721288cce00014b292f168cce0001303222398cce00012a5962a68cce00012a590e468cce00010f6214298cce0001098962a68ca70001545812bf8ca6000162e621418ca60001214642118ca60001050e25d98c9f0001468762988c9f000104e720f88c9e00016bc9c0368c9e0001063214298c8f00017528545f8c8f000170600df78c8f0001337054478c8e0001337654418c8e00010879bcbd8c8e0001050e25d98c87000167572a708c87000146872a588c87000141d709888c8700012f174b288c8700012ee74af88c870001057013538c8600012a11c0368c8600012a110dfe8c81000132fa25058c8000016bb754678c30000146b765148c3000012ecfdf3c8c100001951321478ba0000104ffba7c8b69000125de13e28b6800018feb04f78b550001705657518af8000162bf15348aac0001359070878a93000162b705708a1900012146951289bc0001df8812af89310001baad214e8930000109afb9ec892c0001ba806c07883f000170a80e3f883f00016c102a77883f00016c1009a7883f00013724d8e0883e000154163341883e0001007662e1883e000100764211883700014fe76748883700012ecf46488836000167612a7e883600012f7221918836000125c141ee883600010f4a1429883600010f4a0ac98836000104f1bbb68836000104f1211e882700016bf82a5f882700016bf8098f88270001574cd9a0882700014fd870af882700014fd82f0f882700014fd80e3f882700014b4009a7882700014b286bff88260001098e4b29881f000161386f1b881f00014b4f6760881f000121370508881e00016749bbb6881e0001467962a6881e0001298a3301881e000125a9bbb6881e000125a941d6881e000125a90e46881800012ad42f9b87f700016bc82a2f87f700016bc8095f87f70001505c701087f700014fa80e0f87f700014af8095f87f70001367cb8a087f70001338812bf87f600016bfe4b2987f6000162ce41f987f6000141fe62c987f600010e0e707987ef0001bbb725d887ef0001bbb7050887ef0001bbb704d887ef00014b4f676087ef000141ef050887ef0001099725a887ee000167194b0687ee000161526a9987ee0001464912c687ee000146490e1687ee0001257912c687e80001671f4fb787ad0001dc866ad187aa000190c141ce879900016365dc86879800014f876a0c87810001637ddc8687610001214614728761000121168b3a8761000121164b92874c000175e0e107874c000175e00e1787020001820912a686f100014355dc8686d9000147d562d686d900014355dc8686d8000162d7496c86d8000162d748dc86b9000109a6342286600001129731cc86480001dc871564861100014b4673ca861100014216739a8611000109a653a285fb0001629f4a7085b900010c3562ee85b900010c35421e85850001e10650d9856900014b2e6e8a85690001214695128568000180eb2a17852500014b4e75e185240001df8825e783b700012e5032bb83b7000104ff41e083b7000104ff211083a700016c1009a783a70001677846af83a70001677825df83a700016778050f83a700014fd80e3f83a700014b402a7783a600016bb64ae183a6000125de6779839f0001bbb741e0839f000170875458839f000125b70988839f00010e472a58839f000104e720f8839e000141f9dc86839e000141f925e6839e00012129bbb6838f0001dc78bbaf838f00016bf82a5f838f00016bf8098f838f000167604697838f0001676004f7838f00014fd82f0f838f00014fd80e3f838f00014b406c17838f00014b4009a7838f000146a8050f838f000146906767838e0001542e1289838e00012a764b41838e00010879bcbd838e0001050e25d9838700012a67629883870001264033f38387000125e741f883870001099725a88386000162b1469e8386000162b125e6838600014b9255218386000141e1dc868386000141e125ce8386000141e10516838600012111bbb6838600012111051683860001211104fe838000012b643043838000012abc344b838000010a941423837700016e2cdef8837700016bf8098f83770001676004f7837700016748467f83770001674825af83770001674804df837700014fd80e3f837700014b402a77837700014b286bff837700014b28098f83770001469025c7837700014678674f83770001467804df837700012f084fdf837700012f080e3f837700012df4d8f8837700012a704b47837700012a586bff837700012a584b2f837700012a58098f8377000125d8050f8377000114bc60c883760001b811165583760001707e4fa9837600012a7609a183760001098e2a5983760001050e25d9836f0001c0372ec0836f00014b4f62c8836e000162994b36836e000162994686836e000146fa5071836e000141c9bbb6836e000141c925ce836e000141c925b6836e000141c90e46836e000141c909ae836e000141c90996836e000126d234f9836e000126d22b99836e000120f9bbb6836e000120f90e46836e000120f904fe836e000120f904e6836e000106020ac9836900016756335e8368000146f4506b8368000146f44bbb8368000126242f9b82fc00016c80bbb782fb00014f7f0b7082e8000125e70c0482e2000190c1334682b100014b4614a282b1000125ae8b5282b1000109a654f282b1000104de8b5282b0000190ab098f826b000174e70ac88254000155a0214f82410001433ddc8682090001098e90aa820800018feb25c7820800018703128f81c3000174e70ed0 >>> ((i-1250)*64)) % 18446744073709551616 + 18446744073709551616)
        else
        ((0xdc86000109a66c11dc860001098e6bf9dc860001098e2a59dc860001050e46a9dc860001050e25d9dc86000104f68831dc86000104f625c1dc86000104de25a9dc780001bbaf62efdad9000189d56c1edabc0001930809afdabc000185404b07daa400018e700dffda300001465760c4da3000012a7f6214da14000177780e47da14000165180e17da000001838f1264d9fc000172e01297d9fc000169b00e17d9b80001883f6e44d9b8000162d7295cd99d000125e672e1d99d000125e64431d970000125cf1264d958000162ef2df4d958000112974d5cd90d0001469e2061d8c9000137254fe6d8c8000162bf2c2cd8690001126562eed86500012a660879d85100010dcd62eed85000012a1f163cc03700016bc88c9fc03700016bc82a2fc037000169dc0fe0c0370001544012a7c03700014f78704fc03700014f782eafc037000145340f38c03700012a108c87c0360001914e7079c03600018cce2a59c036000188366761c036000170ae4fd9c036000170664f91c03600016bce4af9c03600016bb68c81c0360001674e4679c036000162b68381c036000162b641e1c036000162b62111c0360001629e8369c036000161712735c03600014b2e8cc9c036000141fe62c9c036000141e68381c03600012ede4fa9c03600012a5e4b29c036000125de46a9c036000125c64691c036000125ae8819c036000125ae4679c0360001214662e1c036000112be5459c03600010e3e70a9c036000109a66c11c036000109a62a71c0360001098e6bf9c0360001050e6779c02e0001e0f99126c0280001e0ff4b07c0280001e0ff4687bf490001847d2a1ebf15000141ee0879bf15000133964431beb4000168f009afbe7100016d852eb6be70000183776accbdc9000151f5334ebdc80001883f52b4bdc400014d60337fbd7d0001469e2061bd640001240887f7bd510001289d0e16bd4c000124086727bd4c00012408544fbd38000162bf2c2cbd38000146b72c2cbcd900010d0d41d6bcc0000162ef0c34bca8000162ef1264bbb700018818674fbbb70001881825afbbb70001838041e7bbb7000167604697bbb70001676004f7bbb70001674825afbbb7000162c8212fbbb700014b406c17bbb700014b402a77bbb700014b4009a7bbb700014b286bffbbb700014b282a5fbbb700014b28098fbbb7000146a8677fbbb7000146a8050fbbb7000146906767bbb70001469025c7bbb700014678881fbbb700014678674fbbb7000141c8836fbbb7000141c8629fbbb70001412c3440bbb700012f080e3fbbb700012a584b2fbbb700012a58098fbbb7000125a8881fbbb7000125a8467fbbb7000125a804dfbbb7000123148660bbb70001212841ffbbb7000121108387bbb70001211062b7bbb70001211041e7bbb7000120f8836fbbb7000120a40ec0bbb7000120a40ea8bbb700010ab440b8bbb7000109886bffbbb7000109884b2fbbb70001063440b8bbb70001050846afbbb7000104f08837bbb7000104f06767bbb7000104f04697bbb7000104f025c7bbb7000104d8881fbbb7000104d8674fbbb7000104d8467fbbb7000104d825afbbb600018cce6bf9bbb60001881e4679bbb60001881e04d9bbb60001839e41f9bbb6000183862111bbb60001836e20f9bbb6000181090785bbb600016f692705bbb600016bfe0989bbb600016bce4af9bbb600016bce0959bbb600016ad12255bbb6000162e62141bbb6000162ce2129bbb6000162b641e1bbb60001629e41c9bbb600014b4609a1bbb6000146ae6779bbb6000146ae25d9bbb6000146ae0509bbb6000146966761bbb60001469604f1bbb6000145510665bbb6000141fe8399bbb6000141fe2129bbb6000141e68381bbb6000141ce8369bbb6000141ce20f9bbb6000140b90ab5bbb6000140b90635bbb6000140890afdbbb600013441412dbbb600012a5e4b29bbb600012a2e4af9bbb6000125ae04d9bbb60001214662e1bbb60001211662b1bbb600010e3e2f09bbb600010e0e9149bbb600010e0e2ed9bbb600010aa149e5bbb60001098e4b29bbb6000104f66761bbae0001dc7983a6bba80001dc7f04ffbba80001dc7f04e7ba7d00012f161659ba1c000164700517b9f00001469f60f4b97400014d78751fb9610001444525e6b931000148dd2a66b930000133674e64b92c000156a80997b8e900012d4d62d6b8890001367d87f6b88900012d4d0e46b88800014b371654b811000111bd25e6b7f9000111bd4b4eb7f9000111bd2a7eb7f900010d25421eb7f900010d2525e695e700010f780ab395cf00010f78063394c9000162b60a9a949d0001e10645699421000162b609f293090001dabd62be93090001dabd41ee9308000109af432491560001541674e1915600012de1dd5d91560001212e62c9914f0001099725a8914f0001051741e0914f000104ff2110914800014faf74ef914800010e0f74ef913f000175103377913e000125de46a99137000125cf41c89137000125b741c8913600012ec14aee9136000105a20a21913000012ec7007f91260001211641e191260001098e4b29911f00016c074fd8911e0001622a6b41911e0001415a53d1907c0001711812af907a000187614b2e90390001433d25e69018000186d3095f9002000182092a768f710001674e8a028f700001862b095f8ec800018a03674f8e710001dabd62d68dc90001ba7d41ee8dc800010517b95c8cee0001d98944ed8ce70001213705088cd60001d8e1295d8ccf000167572a708ccf000162bf46908ccf0001211f04f0 >>> ((i-1500)*64)) % 18446744073709551616 + 18446744073709551616))))
  else
  (bif Nat.ble i 2489 then
    (bif Nat.ble i 2089 then
      (bif Nat.ble i 1889 then
        ((0xe107000195e03377e10700019148707fe107000191484fafe107000191480e0fe107000191300df7e1070001907c7130e10700018f5c3560e10700018b845588e107000175ac82e8e10700017528338fe1070001752812bfe1070001751012a7e107000174f8542fe10700014f78911fe10700014f78704fe10700014ae08c87e10700012ed80e0fe10600018c864ae1e1060001881e6749e1060001839e2129e106000181b127ade106000181b12315e10600016bfe4b29e106000162e62141e106000162ce41f9e106000162b68381e1060001629e8369e10600014fde0e39e106000146ae25d9e106000146966761e1060001467e6749e1060001467e04d9e106000141e68381e106000141ce8369e1060001335e74f9e10600012f0e4fd9e10600012ec69131e10600012a764b41e10600012a5e4b29e106000129c1133de106000125ae8819e106000121464211e1060001212e62c9e1060001211641e1e106000120fe41c9e106000109a64b41e106000109a62a71e1060001098e6bf9e1060001050e6779e106000104f66761e106000104de8819e106000104de25a9e0f80001c02f883fe0f80001c02f214fdf8500016c1e4971def9000172c55466def900016e2d12aedec4000165004b4fde50000162d747d4de50000162d74564de4c000152a0676fde4c000144d88ca7de4c000144d86bd7de3800010e474c54de35000187f60db9de0400014e088377dda400012de06757dc8700018ce02a77dc8700018cc86bffdc8700018cc84b2fdc8700018cc8098fdc870001883025c7dc870001883004f7dc870001881825afdc870001881804dfdc87000187ac6c68dc870001839841ffdc8700018398212fdc870001838062b7dc87000183800047dc87000170a84fdfdc87000170a82f0fdc87000170a80e3fdc870001700c4700dc8700016c104b47dc8700016c102a77dc8700016c1009a7dc8700016bf8098fdc870001677846afdc8700016778050fdc870001676025c7dc870001674804dfdc87000162e02147dc8700016298836fdc870001629841cfdc87000151048708dc8700014fd80e3fdc8700014b282a5fdc8700014b28098fdc87000146a825dfdc87000146906767dc8700014678881fdc8700014678674fdc870001467825afdc870001467804dfdc870001421062e7dc87000141f8839fdc87000141f862cfdc87000141f8005fdc87000141e08387dc87000141e062b7dc8700012c5c8660dc8700012a7009a7dc8700012a586bffdc87000125c08837dc87000125c06767dc8700010ba460e0dc87000109884b2fdc87000109882a5fdc86000190e1634ddc8600018c862a11dc8600018c31634ddc860001881e4679dc860001881e25a9dc86000185b90c35dc860001836e41c9dc8600018121079ddc8600016bfe2a59dc860001674e4679dc86000162b68381dc860001629e8369dc86000162015045dc8600014b2e2a59dc86000146ae6779dc86000146968831dc86000141312b25dc8600012f0e4fd9dc86000125de6779dc86000125de46a9dc86000125c68831 >>> ((i-1750)*64)) % 18446744073709551616 + 18446744073709551616)
        else
        ((0x4519000162bf00010e3853ba44ec00014e050001676025c144d5000125d8000146a947ec4431000156a8000105700ed1432400014c3d00014bba425b430800014c53000167492f1642600001505b00016bf98826426000014bc10001dc87883e42170001098e00014b292f0841e70001dc870001344a262541ce0001836f0001c03712ae41ce000162990001467804df41ce000120f90001bba8dc7f41310001340d00013370751740b900014a00000131e928a03724000129450001263a344b367d000188180001674f6621367d00018818000125a92524367c000124050001223234f336640001241d0001223234f3358b0001136400010a054c52357500016bf800012a5910843542000130c300010fec06a534f800012b990001bbaedc7f34f8000126df0001060e0ac934e5000188180001674930c434e500014fd800010e3929d4345000012af10001bbb704fe345000012af10001bbaedc7f344600012f7300016f1a6627343b0001136400010a052b8233770001b9310001be1004de3376000112a10001e0f8c02f3358000145620001499b004133010001bbb700010040499a33000001252300012ec14aee32d2000129c700016b66744332ba000129c700018c369513328d00014b40000109a70a11328d000115720001076321dc327500016748000125a926d432750001304200012233240431e8000104f600014691b97431e5000183680001629f617130f000012c13000183814b3630dd00016760000104f1ba7c30dd00014b4000012a712b0c30b600012c2b00010ab20aa730b0000104de00016749852430b0000104de0001674984943062000126d3000141c909883048000134f90001004fbbb6300200012b83000125a909882f1700012f9a00012ad5467f2f16000141d7000125a867492ec0000170670001dc7ebba92ec0000170670001d9a14e1d2ec000014f970001dc7ebba92eaf0001467e00012ad434352ea80001704f0001dc7ebba92e6d00016748000125a926d42e6d00014b280001098f0ab92df500012a70000109a128b42ddd000141e0000162b761892ddd00012b9200013043853c2ddd00012b920001304331e42d500001674e000104d9b80c2d4c00012405000106120f732d3f00014e0e0001529b11a22c5d000162e00001007102d42c5d000146a80001050924ac2c5d000114ca00010b6bba942b98000134f900010067bbb62b980001223900018857dc862b25000162c80001212920a42b250001101a00010b6bb9742b250001101a00010b6b622c2b0d00016748000104d924042b0d00014690000104f705612b0d00010f7200010ac3d9842af10001dc870001885622382ae700014bb60001550b32ea2ae600012f8b00016f326abf2a7f00014690000104f1bbb62a77000104de000167490e382a77000104de000125a909882a7600014b410001dc78bbaf2a5f0001bbae0001dc794b402a5e00018cc90001dc78bbaf2a5e0001712400016c75674f2a5e00014b290001dc78bbaf2a5e00010eb400010a05674f2a5800010eba0001133b46a92a170001469600012f6c341d29d500012a5800010989d84c29d500010e3800012f0f087929ba000120670001620666c329a10001e0700001dbc130f029a0000133010001bbaedc7f29a000012517000145e653d1294e00012df300010d2203e72945000141c80001629f61892945000125a8000104d9207428b5000125a8000104df056128b5000125a8000104d9207428a10001bd7d00012a7009a728a0000162b6000141e7893128a0000109a600012a71d90c27c2000130db00012a590e382790000130db00018cc9dc862786000130db0001100a0b4f271a0001303300012f84262526e80001223900018cefdc8626de00013049000169f0657f26410001dc8700018cee223826310001460d00012a706c172630000109a600012a71bd7c25df000109970001218a2ad525c60001676100014fd80e3f25ae0001674900014b28098f25ae00014ba4000146f5836f253d000125c0000104f708792525000125a8000104df0879251600012e51000186b88247240900013680000106180f7924080001881e0001467f6471240800016c1f0001883e6471231200012c2b000125a9098822fa00013573000113f40f4522e0000130db00014b292f1621c400012fbd0001881804d921110001b9440001bdf562982110000183870001dc7ebba920f80001836f0001dc7ebba9207f00018246000186b969f02067000182d600018c11451816590001b80d000120f8629f165500014690000104f1055c1654000108750001218a2f9b15790001211f000104fe0618157900012107000109960ac81535000162b00001211111a4153500014690000104f10874153500012f0800010e3947a415350001137a00010ecb0f6414bb00014fd90001837682b014a500016748000104d9060414a500014690000104f1087414a300012a710001837682b014a3000113f400010aad4baa14970001356600012c5b0ae2149000014696000104f1b8241490000125ae000104d9b80c141500012f0800010e396214141500012f0800010e39108413fc00010ab500010a1a137b13fc00010a9d000109882a5913810001dbc00001e0710ac8138000010ea3000125c141ee137100012075000104d8881f13700001dc7e0001bba9b824136b0001343400012f6d0ff212bf0001881e000125a9098812a10001289c0001367d881812a000017517000120fe6299129600012a7f00012aea2f9b124d000141e000012117dfa1124d000141c8000120ffdef911bd000141c8000120f90a9c11af000172ce00016e438dc210e5000183b00001214106dc108500014678000104d9088c0fe000010f780001061908790f6300010eb40001055506aa0f4d00012a58000109890db40f4d000125a8000104d906ac0f3f0001300e0001223915780eed000167480001467961840e470001632a00016c75467f0e4700014678000104d9bbb60e3e000170a90001dc78bbaf0e3e00014fd90001dc78bbaf0e3e000134340001218bbbb60e38000170af000141ce62990dcd000125c0000104f1088c0d25000125a8000104d906040c03000125a900010988712a0b45000125a8000104d906040aa00001bbae0001dc7955b40a1700014bb60001426110c80a1700012ae600012f5b108209a600014b410001dc78bbaf09970001632a00016c75674f0997000125a8000104d9bbb6099700010a1a0001055520ff098e00018cc90001dc78bbaf09400001019a000113e325d90570000113810001c02ee0ff0561000129d500012a584b2f04f70001bd810001240504d8 >>> ((i-1890)*96)) % 79228162514264337593543950336 + 79228162514264337593543950336))
      else
      (bif Nat.ble i 2289 then
        ((0x777800014b2e0001098f37117516000133770001007fbbb674ff00014b2e00012f84262574ee0001882700016bf8098974ee0001468700012a58098974a000016b2b000167492a7e74a000016b2b00014679bbb674720001667b000120f9098873f800016f490001dc7ebbaf73f800016a990001dc7ebbaf735000016e8b00014b29bbb6735000016e8b00012a5941d672e00001881e0001467f647172dd00018cc800016bf9370c72350001137a00010ecb2d3470b70001713a00016c7525af70ae00015504000146f541cf70ae0001140c00010f4504f77067000104de00016c7467c5704f000104de000146790e387010000104de000125a9d9fc6ff1000125b7000141c886a26f6500018cc800012a5981ac6f49000141d7000125a88aaa6f1a0001613900014fe788186ea10001dc87000146788a026e4500016bf800014b2916e46e2d00016bf80001098f0b616da10001ba1d0001676004f76c8700012ae6000134516ea06c8700012ae60001345107686c17000104de000167494b286c0700018818000104d9bbb66bfe000150540001425bbbb66bfe00010eb40001055520ff6bb600018c810001c028e0ff6b7500014fd800012f0914146b6600016b2b00018a02810f6b14000162150001470a506b6b13000162b10001469e73506b1300012111000104fe06186b12000174730001134c0a056ad0000169f0000173510ec16ad0000104de000125a9d9fc6ad0000104de000125a9be6c6abe00016f1b00014e4a45576a990001dc870001882686106a9800016f1b00016761dc866a820001613900014fe788306a2500016bf800012a59645469f1000141d700010e3873e269eb00014edc00014aa567da69ad00016760000125c1646c67e0000163310001e0fec02f67d6000175c3000152fa455767d100018c4500018cc8098f67cd00012f0800010e396184674e00014ba4000146f541cf66dd00014b4000012a712b0c66c500014b2800012a59618466c500014b2800010989d96c66c500014b2800010989bddc66b600016fdb00018eb285bf6690000162070001413653d1667b000141c9000109880f62667b000120f9000109960ac8661b0001863c0001818d414265e80001660f000125163301646d00014678000104d92404646d00012aea00012f9b6e4463620001711300010f4413f563310001bbb700014b2810b2633000017113000167614b4e633000016c8700012ae6345162e7000109970001218a343562b700012f1700012f9a262562b6000183870001c037129662b6000183810001dc78bbaf62990001be0c0001b945005862990001bdf40001b94521106298000120f9000104e68c8f620600016b2b00018a02810f61e10001dbc00001e0710ac861e10001dbc00001e071061861e10001c02e0001e0ff0ac861e10001c02e0001e0ff061861e00001747300014b41882661e000016fdb00016bf9837661e000016b410001e107913e613800016f1b000146912a7e613800016a990001bbaedc7f6138000165e90001bbaedc7f60f500012a580001098f0db9574d00018818000125a964fc56a80001674e00014679ba9455b500018cc800014b29355c55a00001dc7e0001bba90604556a00014c5300014ba446f5552000014bb700012ae62af155110001622d000162b0211755110001621500016298836f545f0001b8890001bd5004f654580001338f0001dc7ebba95446000133770001007fbbb65440000133770001dc7ebba95436000125b70001425a551b53a3000113f400010f455042537200014a9700018c368be3532800014e6300016bf9838e532800014e4b00014691838e53130001550400014ba58a0252b500016c1000014b41852452b500016c1000014b414bdc529d00014fd800012f094aa4529a00014e0f00010d16163b521000016766000104f1b824520d00014fd800012f094aa451f4000148dd00010eca137b5118000147b90001bbaedc7f510e00014c530001298a251750df0001300e000134f902b850d200014c5300010a040555508d00016c10000109a70aa1506600014bc1000165e8660f504e0001505b000110b2153f50430001676100014b4e49c84fe700018818000104d9bbb64fe700016bf800010989bbb64fe60001211f0001061214234fde000134dc000126cd629f4fde0001343400012aebdc864f9700012a5e00014b292f084f8600010a2000011381c0374f40000104de00018819370c4f40000104de00018819367c4f3d00016bf800010989b89c4f3a0001411100016c1f88304f20000141370001620661e14f0b00012a590001468645184e78000153290001bbaedc7f4e78000149c90001bca9b7f84e78000149b3000146792a664e6300010eb400010a054a5a4e620001408f0001615e66034e1d00014b40000109a142ac4e0800010046000162b1dabc4d790001b9750001469004f74d790001b97500012a704b474d780001836e000141c90f4c4d7800010046000162b1bf2c4d72000156af0001777e6e2b4c850001883000016761baac4c6900014e090001575053d04c68000150eb00014691838e4c5500016748000104d9daa44c5500014b280001098f0ab94c5500014b280001098f0aa14c4700012b76000134f902b84c3c000155b500018cc84b294bc00001550b00010e3921064bb700010a1600010a2151184bb0000125ae000188196e2c4b4f00014c62000150e504f74b470001bbb700010612140d4b47000104de000146790e384b460001134c00010e9d04f74b2f00010046000162b14b404b2e00018cc90001dc78bbaf4b2e00010eb400010555836f4ae000016bb70001bbaedc794aa200014f0b00010eb40a054a9600014a5b00018a02810f4a7000014edb0001212905164a5a000153bb00015504503d4a010001455000017779650049fd00014bba0001425b444449c80001408f0001615e73f948dd00014678000104df060948dd00014678000104d9409c47b90001bbb7000109884f0a47a3000141c90001099667e047a3000141c9000109884f0a475a0001505b00012f842625472d00010f7200010ac3415c47110001839e0001005f34f84711000183860001004734f846860001e0fe0001c02f2a7f46860001bc400001c0f12a7f467e000188190001870447a8467e000167490001dc78bbaf464f0001bbae0001dc7925d846480001671f0001bbaedc7945f50001470a0001506b529c45f50001470a0001506b520c45f30001863c0001818d616a45e600014f0b0001100a06b7456500014678000125a92524456500014678000104df0879456500014678000104d9b80c455100014a00000131e92408 >>> ((i-2090)*96)) % 79228162514264337593543950336 + 79228162514264337593543950336)
        else
        ((0xdc870001344a0001262541cfdc870001142200010f454697dc870001142200010f4504f7dc870001137a00010555836fdc8700010eca00010a0504dfdc86000183a70001677825d9dc86000183a7000134f22b93dc8600014bc000014261883fdc86000125b70001425a506bdc86000104de00016c74632bdc7e0001bbaf00018c1082b1dc7e0001bba90001838062b7dc7e0001bba90001676004f7dc7e0001bba9000141c8836fdc7e0001bba9000120f8836fdc7e0001bba90001050825dfdc7e0001bba9000104d825afdc780001bbaf000141e662b1dc780001bba90001208c32bddbc00001e071000188274fe6dbc00001e0710001876082b1dbc00001e0710001467e881fdbc00001e071000141e662b7dbc00001e071000122e02791dbc00001e071000122382b99dbc00001e071000106180f79dbc00001e071000105172136dbc00001e071000104f68837dbc00001e071000104de881fdaed0001883000016761baacdaed000114ca00010b6b0c04dad90001dfa000010ac80f79dad80001098e00012a59847cdad500016760000146911534dac10001dfa0000106180f79dabd00016bf800014b29ba7cdaa4000197a000014b2e0989da4900016e4500016c1009a7da4500016bf800014b29ba04da4500016bf8000109890b44da310001def80001338e12bfda1500010eca0001137b3034d9fd000141c80001629f6171d9b500014fd800010e39b944d9b500014b4000012a712b0cd99d000141f800010059019cd9710001de500001338e12bfd9100001881e0001467fb889d91000014b2e0001098fdef9d91000014b2e0001098fb8a1d90d0001137a00010ecb6184d8c500018202000186b3862cd8c500010e3800012f094aa4d8ac0001dda5000167484679d8640001126800018c9e0959d84d000125a8000104df0561c0f00001bc4100014f960df7c0f00001bc410001467e881fc0f00001bc4100012ec60df7c0ea0001bc3b0001208c32bdc036000146ae000113dc0ac3c036000125ae00010a04137bc0280001e0ff000154463371c0280001e0ff00014fae0e09bf5c0001baad000167608831bf4500016760000146911534bf4500014fd800010e39b944bf3000010e3e00012f096454bf3000010e3e00012f0931ccbf2d000132fa00012e4bb8b4bf1500014678000104d9b89cbf14000189180001098e8cc9beb500016bf800014b29ba7cbeb500016bf800010989b89cbeb500016bf8000109890b44beb50001142200010f73100cbe6c0001b9ed0001470a4bbbbe29000148c500012a586bffbe240001b97500010b6a101bbdf90001b93000012a5e098fbdf40001b9750001137a0ecbbddd000125a8000104df0879bd6500016748000104df0879bd340001b8b5000141c86299bcd40001b825000125a84679bcd400010d1000012f0e0e39bcd40001087800012f0e0e39bc400001c0f1000162b641e7bc400001c0f1000162b62117bc400001c0f100014b2e098fbc400001c0f10001469604f7bc400001c0f1000114280f79bc400001c0f1000113800a21bbb70001632a000171256bffbbb700014bba000146f541cfbbb700014b280001098925b6bbb70001425a000150554b2fbbb700010a1a00010e9d8837bbb600016bfe00015054425bbbb600014b3700012f080e39bbb6000141d7000109884b29bbb600012b98000134f90067bbb600012af00001345104ffbbae0001dc79000109a02a77bba80001dc7f000162b641e1bba80001dc7f000162b62111bba80001dc7f00014b2e0989bba80001dc7f0001469604f1bac40001bf15000126e234f3ba9500010eca00010a1b277cb9d40001beb500014fd80e39b9d40001be9d00014b282a59b9600001098e00018cc955b4b9310001be10000104de25afb93100014d7500014b4009a7b8890001bd50000104f64697b88800018cce0001098926d4b8110001088d000104f08837b80d000141c80001629f3681b7e100010d25000125c08837b7e100010d25000109a06c1797a600018e5300016d82723f97a0000162b600012117893197a0000162b60001211716e997a000014696000104f7849997a000014696000104f7371195b000015417000104de25a995b000013347000104de4679949b0001341c00012abd6b12948200018247000160ce69db93da0001819f000160ce69db9308000162b6000141e7893192ec0001853d000130422b93913600014f9700010067bbb691270001e106000109a62a77911f000125ae000188194fd8911f000120fe00010554136590e00001098e00012a59daa490c0000187610001dc7ebbaf90c0000182b100012a7609a7907b000141f900012a7e8ec89018000186b90001dc7ebbaf8f900001098e00014b294c3c8ee200018a03000125a909888eb300012f840001262586a28e710001daed0001883004f78c9e00014aff0001004fbbb68c8f0001e10600010e3e4fdf8c870001bbb70001056a0eb58c87000104de000125a909888c810001dedc0001d9fd09888c10000182b10001dc7ebbaf8be200018787000145e653738ba0000104f60001676130dc8b68000186b90001c037334e8b680001822f0001615e61398a9300012111000104f00ea289ba0001930f00015216568b892d0001137a00010ecb2d34883600014691000162b041e78836000125c1000109a04b47882700016bf800010989bbb688190001bd7c0001b8b5050887ef000109970001218a2ad5879e00018be300014a4245e787860001907b00014e324557877a0001907b00010f2c13f5874b000141c900010988900286f60001949b00011352137786de00018fd300016e5a657f86b800018b690001e107705686b8000182090001dc7ebbaf86a300016299000146786b2a86a3000120f9000109888eb2864500010eca00010a1bbd4c85fb0001836900014b28900285b500013388000112b98224849500016760000104f10874839f000104de00016c7467c5838f0001137a0001056bbbb68386000141e10001dc78bbaf83810001bd7c0001b8b50070836e000146f40001551bdc86836e000141c9000125c06767836e00012624000134354fdf836e0001262400012f9bbbb6836e000120f90001bba8dc7f836e0001055400010eb5098f82e500014b280001098926d482d70001206600013301102082b000018c3700016b6674a182b000018c11000146b7dc868270000125ae0001467946fc826d00014fd800010e39b94482470001207e000133010f78823d00012aea0001344bd9b48208000186b900016c1fdc86816000018aab00014679dc86811d000125a8000104d9409c777800014b2e0001098f6471 >>> ((i-2290)*96)) % 79228162514264337593543950336 + 79228162514264337593543950336)))
    else
    (bif Nat.ble i 2532 then
      (bif Nat.ble i 2531 then
        ((0xe1060001816000018f5b8cc9e10600016c0700016c8a632be10600014fe700016bf82a59e10600014a7000014edb62c9e106000146870001470a506be106000145c000014edb62c9e106000141d700010a1a137be10600013048000134f9004fe10600012b98000134f90067e10600012af00001345104ffe10600010ac8000114130e39e10600010618000114130e39e10600010517000122323043e106000104ff000122322b93e0fe0001c02f00012b982239e0fe0001c02f000126e82239e0fe0001c02f000114280f79e0fe0001c02f000113800a21e0f80001c02f000125c66761e0700001dbc100014b462a77e0700001dbc100014b2e098fe0700001dbc1000125c604f7e0700001dbc1000114280f79e0700001dbc1000113800a21e0700001dbc100010f780619e0700001dbc100010ed00571e0700001dbc10001099741d6dfa0000104f6000167612ddcdf5500016748000125af2949df55000114ca0001101b1084def80001467e000125a9616cdee1000164fd000125c04697dec500010eca00010a1b0b44de500001674e000125a94144dd8d00010eca00010a1bd9fcdc8700018818000125a90996dc870001551a00015055098fdc870001551a00014ba5674fdc870001551a00014ba525afdc870001551a000146f541cfdc870001344a00012ad5467fdc870001344a00012ad525af >>> ((i-2490)*96)) % 79228162514264337593543950336 + 79228162514264337593543950336)
        else
        0x112b800018f8a000181610001e0fec029)
      else
      (bif Nat.ble i 2533 then
        0x106da00010fe7000130b6000122e10001dc876bf8
        else
        0x18f5a0001866700016596000173510001c0372a28))))
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2cert : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => R2word (v%8192)::R2cert k (v >>> 13)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2pair (mode A B C a b c x y z : Nat) : Link :=
  bif Nat.beq mode 0 then
    bif Nat.beq a x then (d B b y,d C c z) else (0,0)
  else bif Nat.beq mode 1 then
    bif Nat.beq b y then (d A a x,d C c z) else (0,0)
  else bif Nat.beq c z then (d A a x,d B y b) else (0,0)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2cond {α : Type} (b : Bool) (x y : α) :
    (bif b then x else y) = (if b then x else y) := by cases b <;> rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2pair_eq (mode A B C a b c x y z : Nat) :
    R2pair mode A B C a b c x y z = pair mode A B C a b c x y z := by
  simp only [R2pair,R2cond,R2beq,pair]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2baseLink (m t e f : Nat) : Link :=
  let i := e/7
  let j := e%7
  let k := tag m e
  let h := target m e
  let a := f/7
  let b := f%7
  let c := tag m f
  let g := target m f
  bif Nat.ble e 48 && Nat.ble f 48 && Nat.ble k 6 && Nat.ble c 6 then
    bif Nat.ble t 2 then R2pair t 0 1 4 i j k a b c
    else bif Nat.beq t 11 then
      bif Nat.beq k c && Nat.beq (unique m e) 1 && Nat.beq (unique m f) 1 then
        (d 2 i a, d 6 b j)
      else (0,0)
    else bif Nat.ble h 5 && Nat.ble g 5 then
      bif Nat.ble t 5 then R2pair (t-3) 2 1 5 i j h a b g
      else R2pair (t-6) 5 3 4 h i k g a c
    else (0,0)
  else (0,0)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2lt (a b : Nat) : Nat.ble a b = true ↔ a < b+1 := by
  rw [Nat.ble_eq,Nat.lt_succ_iff]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2baseLink_eq (m t e f : Nat) : R2baseLink m t e f = base m t e f := by
  simp only [R2baseLink,R2cond,R2beq,R2pair_eq,base,Bool.and_eq_true,and_assoc,R2lt]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2read (m w : Nat) : Link :=
  let a := (w - 16)/2
  let p := R2baseLink m (a%12) (a/12/49) (a/12%49)
  bif Nat.beq (w%2) 0 then p else (p.2,p.1)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2read_eq (m w : Nat) : R2read m w = readLink m w := by
  simp only [R2read,R2cond,R2baseLink_eq,R2beq,readLink]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2step (m w : Nat) (s : List Link) : List Link :=
  bif Nat.ble w 4 then step m w s else R2read m w :: s
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2step_eq (m w : Nat) (s : List Link) : R2step m w s = step m w s := by
  simp only [R2step,R2cond,R2read_eq,Nat.ble_eq]
  split
  · rfl
  · have h : ∃ k, w = k+5 := ⟨w-5,by omega⟩
    obtain ⟨k,rfl⟩ := h
    rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2walk (m : Nat) : Nat → Nat → List Link → Bool
  | 0, _, _ => false
  | n+1, w, s =>
    bif Nat.beq w 0 then
      match s with
      | [] => false
      | p::_ => clash p.1 p.2
    else R2walk m n (w >>> 16) (R2step m (w%65536) s)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2walk_eq (m k w : Nat) (s : List Link) : R2walk m k w s = run m k w s := by
  induction k generalizing w s with
  | zero => rfl
  | succ k ih =>
    rw [R2walk.eq_def,run.eq_def]
    simp only [R2cond,R2beq,R2step_eq,ih]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2replay : List Nat → List Nat → Bool
  | [], [] => true
  | m::ms, w::ws => R2walk m 80 w [] && R2replay ms ws
  | _, _ => false
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2replay_eq (ms ws : List Nat) : R2replay ms ws = replay ms ws := by
  induction ms generalizing ws with
  | nil => cases ws <;> rfl
  | cons m ms ih => cases ws with
    | nil => rfl
    | cons w ws => rw [R2replay,replay,R2walk_eq,ih]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2loop (f : Nat → List Nat → List Nat) : List Nat → List Nat → List Nat
  | [], t => t
  | x :: xs, t => f x (R2loop f xs t)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2produce (must : Nat) : List Menu → Nat → Nat → List Nat → List Nat
  | [], seen, m, t => bif Nat.beq (Nat.land seen must) must then m::t else t
  | (d,xs)::rest, seen, m, t =>
    bif Nat.beq (Nat.land (Nat.lor seen (pool ((d,xs)::rest))) must) must then
      R2loop (fun x u =>
        bif Nat.beq (Nat.land seen x) 0 then
          R2produce must rest (Nat.lor seen x) (Nat.xor m (Nat.mul x d)) u
        else u) xs t
    else t
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2loop_eq {f : Nat → List Nat → List Nat} {g : Nat → List Nat}
    (h : ∀ x t, f x t = g x ++ t) (xs t : List Nat) :
    R2loop f xs t = xs.flatMap g ++ t := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [R2loop,h,List.flatMap_cons,List.append_assoc,ih]
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2produce_eq (must : Nat) (G : List Menu) (seen m : Nat) (t : List Nat) :
    R2produce must G seen m t = outputs must G seen m ++ t := by
  induction G generalizing seen m t with
  | nil =>
    rw [R2produce,outputs,R2beq]
    change (bif (seen &&& must == must) then m::t else t) = _
    cases a : (seen &&& must == must) <;> simp
  | cons a rest ih =>
    obtain ⟨d,xs⟩ := a
    rw [R2produce,outputs,R2beq]
    let c := ((seen ||| pool ((d,xs)::rest)) &&& must == must)
    change (bif c then _ else _) = (if c then _ else _) ++ t
    cases a : c
    · simp
    simp only [cond_true, if_true]
    apply R2loop_eq
    intro x v
    rw [R2beq]
    change (bif seen &&& x == 0 then _ else _) = (if seen &&& x == 0 then _ else _) ++ v
    cases e : (seen &&& x == 0)
    · simp
    simp only [cond_true, if_true]
    exact ih _ _ _
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2collect : List Batch → List Nat
  | [] => []
  | (m,t,G)::rest => R2produce t G 0 m (R2collect rest)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2collect_eq (D : List Batch) : R2collect D = D.flatMap collect := by
  induction D with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨m,t,G⟩ := a
    rw [R2collect,R2produce_eq,ih,List.flatMap_cons]
    rfl
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2proof (ns : List Nat) (m k a : Nat) := (R2samples ns m, R2cert k a)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2join (p q : List Batch × List Nat) := (p.1 ++ q.1, p.2 ++ q.2)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2good (ns : List Nat) (p : List Batch × List Nat) :=
  Cat.Fast.zip ns p.1 = true ∧ verify p.1 p.2 = true
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2certify (ns : List Nat) (m k a : Nat)
    (h : (R2audit ns m && R2replay (R2collect (R2samples ns m)) (R2cert k a)) = true) :
    R2good ns (R2proof ns m k a) :=
  by
    rw [R2replay_eq,R2collect_eq,Bool.and_eq_true] at h
    exact ⟨R2audit_ok h.1,h.2⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2twice {A B C D : List Nat} (h : replay A B = true) (g : replay C D = true) :
    replay (A ++ C) (B ++ D) = true := by
  induction A generalizing B with
  | nil => cases B with
    | nil => exact g
    | cons => contradiction
  | cons x xs ih =>
    cases B with
    | nil => contradiction
    | cons y ys =>
      rw [replay,Bool.and_eq_true] at h
      rw [List.cons_append,List.cons_append,replay,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2node (ns : List Nat) (m k a : Nat) := (ns, R2proof ns m k a)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2link (p q : List Nat × List Batch × List Nat) :=
  (p.1 ++ q.1, R2join p.2 q.2)
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
def R2ok (p : List Nat × List Batch × List Nat) := R2good p.1 p.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2node_ok (ns : List Nat) (m k a : Nat)
    (h : (R2audit ns m && R2replay (R2collect (R2samples ns m)) (R2cert k a)) = true) :
    R2ok (R2node ns m k a) := R2certify _ _ _ _ h
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2link_ok {p q : List Nat × List Batch × List Nat}
    (a : R2ok p) (b : R2ok q) : R2ok (R2link p q) := by
  constructor
  · exact Cat.Fast.append a.1 b.1
  · simp only [verify,R2link,R2join,List.flatMap_append]
    exact R2twice a.2 b.2
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem R2group (ns : List Nat) {p : List Nat × List Batch × List Nat}
    (a : R2ok p) (h : (ns == p.1) = true) : R2good ns p.2 := by
  rw [beq_iff_eq] at h
  rw [h]
  exact a
-- Fast low-RAM kernel checker (R2F_mem): 49-bit masks, nibble-table R2sp7,
-- packed owner & rank-0 uniqueness masks, single-shift entry extraction,
-- 3x fewer shifts in R2walkF, zero-closure monomorphic streaming R2e5..R2e0
-- (no intermediate mask list), and raw-key block equality checks.
def R2sp4 (c : Nat) : Nat :=
  Nat.land (0x8102060408081000604000800206000808000060000001020404080010004040000002040008000000400000 >>> (22 * c)) 0x204081

def R2sp3 (c : Nat) : Nat :=
  Nat.land (0x81030202000c000010202000008000 >>> (15 * c)) 0x4081

def R2sp7 (c : Nat) : Nat :=
  bif Nat.beq c 0 then 0 else
    bif Nat.beq (c >>> 4) 0 then R2sp4 (Nat.land c 15)
    else Nat.lor (R2sp4 (Nat.land c 15)) (R2sp3 (c >>> 4) <<< 28)

private theorem R2sp7_eq_flags : ∀ c : Fin 128,
    R2sp7 c.val = (bif Nat.beq c.val 0 then 0 else
      (bif Nat.beq (Nat.land c.val (flag 0)) 0 then 0 else flag (7*0)) |||
      ((bif Nat.beq (Nat.land c.val (flag 1)) 0 then 0 else flag (7*1)) |||
      ((bif Nat.beq (Nat.land c.val (flag 2)) 0 then 0 else flag (7*2)) |||
      ((bif Nat.beq (Nat.land c.val (flag 3)) 0 then 0 else flag (7*3)) |||
      ((bif Nat.beq (Nat.land c.val (flag 4)) 0 then 0 else flag (7*4)) |||
      ((bif Nat.beq (Nat.land c.val (flag 5)) 0 then 0 else flag (7*5)) |||
      (bif Nat.beq (Nat.land c.val (flag 6)) 0 then 0 else flag (7*6)))))))) := by
  decide +kernel

private theorem R2sp7_term (c b k : Nat) :
    (bif Nat.beq (Nat.land c (flag b)) 0 then 0 else flag (7 * b)).testBit k =
      (decide (k = 7 * b) && c.testBit b) := by
  rw [R2cond, R2beq, Nat.land_eq]
  cases hb : c.testBit b with
  | false =>
    have hz : c &&& flag b = 0 := (andFlag c b).mpr hb
    rw [hz, beq_self_eq_true, if_pos rfl, Nat.zero_testBit, Bool.and_false]
  | true =>
    have hnz : (c &&& flag b == 0) = false := by
      cases hq : (c &&& flag b == 0) with
      | false => rfl
      | true =>
        have hf := (andFlag c b).mp (eq_of_beq hq)
        rw [hb] at hf
        contradiction
    rw [hnz, if_neg Bool.false_ne_true, Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    rw [bitFlag, decide_eq_true_eq]
    exact eq_comm

private theorem R2sp7_bit (c k : Nat) (hc : c < 128) :
    (R2sp7 c).testBit k = (decide (k < 49 ∧ k % 7 = 0) && c.testBit (k / 7)) := by
  rw [R2sp7_eq_flags ⟨c, hc⟩]
  dsimp only
  cases h0 : Nat.beq c 0 with
  | true =>
    have hcz : c = 0 := Nat.beq_eq.mp h0
    subst hcz
    simp
  | false =>
    simp only [cond_false, Nat.testBit_or, R2sp7_term]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, h⟩
    · rintro ⟨⟨hlt, hmod⟩, h⟩
      have hcs : k = 0 ∨ k = 7 ∨ k = 14 ∨ k = 21 ∨ k = 28 ∨ k = 35 ∨ k = 42 := by omega
      rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))))

def R2spread49 (x : Nat) : Nat :=
  bif Nat.beq x 0 then 0 else
    R2sp7 (Nat.land x 127) |||
    ((R2sp7 (Nat.land (x >>> 7) 127) <<< 49) |||
    ((R2sp7 (Nat.land (x >>> 14) 127) <<< 98) |||
    ((R2sp7 (Nat.land (x >>> 21) 127) <<< 147) |||
    ((R2sp7 (Nat.land (x >>> 28) 127) <<< 196) |||
    ((R2sp7 (Nat.land (x >>> 35) 127) <<< 245) |||
    (R2sp7 (Nat.land (x >>> 42) 127) <<< 294))))))

private theorem R2spread49_eq_shifts (x : Nat) :
    R2spread49 x = bif Nat.beq x 0 then 0 else
      (R2sp7 (Nat.land (x >>> (7*0)) 127) <<< (49*0)) |||
      ((R2sp7 (Nat.land (x >>> (7*1)) 127) <<< (49*1)) |||
      ((R2sp7 (Nat.land (x >>> (7*2)) 127) <<< (49*2)) |||
      ((R2sp7 (Nat.land (x >>> (7*3)) 127) <<< (49*3)) |||
      ((R2sp7 (Nat.land (x >>> (7*4)) 127) <<< (49*4)) |||
      ((R2sp7 (Nat.land (x >>> (7*5)) 127) <<< (49*5)) |||
      (R2sp7 (Nat.land (x >>> (7*6)) 127) <<< (49*6))))))) := rfl

private theorem R2sp7_shift_bit (x q k : Nat) :
    (R2sp7 (Nat.land (x >>> (7 * q)) 127) <<< (49 * q)).testBit k =
      (decide (49 * q ≤ k ∧ k < 49 * (q + 1) ∧ k % 7 = 0) && x.testBit (k / 7)) := by
  have hlt128 : Nat.land (x >>> (7 * q)) 127 < 128 := by
    rw [Nat.land_eq, show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide : 0 < 2 ^ 7)
  rw [Nat.testBit_shiftLeft]
  by_cases hk : 49 * q ≤ k
  · rw [show decide (k ≥ 49 * q) = true from decide_eq_true hk, Bool.true_and,
      R2sp7_bit _ _ hlt128]
    by_cases hhi : k < 49 * (q + 1)
    · rw [Nat.land_eq, Nat.testBit_and,
        show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.testBit_two_pow_sub_one,
        Nat.testBit_shiftRight,
        show decide (k - 49 * q < 49 ∧ (k - 49 * q) % 7 = 0) =
             decide (49 * q ≤ k ∧ k < 49 * (q + 1) ∧ k % 7 = 0) by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega,
        show decide ((k - 49 * q) / 7 < 7) = true from decide_eq_true (by omega),
        Bool.and_true,
        show 7 * q + (k - 49 * q) / 7 = k / 7 by omega]
    · rw [show decide (k - 49 * q < 49 ∧ (k - 49 * q) % 7 = 0) = false from
          decide_eq_false (by omega),
        show decide (49 * q ≤ k ∧ k < 49 * (q + 1) ∧ k % 7 = 0) = false from
          decide_eq_false (by omega),
        Bool.false_and, Bool.false_and]
  · rw [show decide (k ≥ 49 * q) = false from decide_eq_false hk,
      show decide (49 * q ≤ k ∧ k < 49 * (q + 1) ∧ k % 7 = 0) = false from
        decide_eq_false (by omega),
      Bool.false_and, Bool.false_and]

private theorem R2spread49_bit (x k : Nat) :
    (R2spread49 x).testBit k = (decide (k < 343 ∧ k % 7 = 0) && x.testBit (k / 7)) := by
  rw [R2spread49_eq_shifts]
  cases h0 : Nat.beq x 0 with
  | true =>
    have hx : x = 0 := Nat.beq_eq.mp h0
    subst hx
    simp
  | false =>
    simp only [cond_false, Nat.testBit_or, R2sp7_shift_bit]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨h, b⟩ | ⟨h, b⟩ | ⟨h, b⟩ | ⟨h, b⟩ | ⟨h, b⟩ | ⟨h, b⟩ | ⟨h, b⟩) <;>
        exact ⟨by omega, b⟩
    · rintro ⟨⟨hlt, hmod⟩, b⟩
      have hq : k / 49 = 0 ∨ k / 49 = 1 ∨ k / 49 = 2 ∨ k / 49 = 3 ∨
                k / 49 = 4 ∨ k / 49 = 5 ∨ k / 49 = 6 := by omega
      rcases hq with hq|hq|hq|hq|hq|hq|hq
      · exact Or.inl ⟨⟨by omega, by omega, hmod⟩, b⟩
      · exact Or.inr (Or.inl ⟨⟨by omega, by omega, hmod⟩, b⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega, hmod⟩, b⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega, hmod⟩, b⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega, hmod⟩, b⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega, hmod⟩, b⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega, hmod⟩, b⟩)))))

private theorem R2spread49_zero : R2spread49 0 = 0 := rfl

private theorem R2spread49_or (a b : Nat) :
    R2spread49 (a ||| b) = R2spread49 a ||| R2spread49 b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, R2spread49_bit, R2spread49_bit, R2spread49_bit, Nat.testBit_or]
  cases decide (k < 343 ∧ k % 7 = 0) <;> simp

private theorem R2spread49_land (a b : Nat) :
    R2spread49 (a &&& b) = R2spread49 a &&& R2spread49 b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, R2spread49_bit, R2spread49_bit, R2spread49_bit, Nat.testBit_and]
  cases decide (k < 343 ∧ k % 7 = 0) <;> simp

private theorem R2spread49_flag {e : Nat} (he : e < 49) :
    R2spread49 (flag e) = flag (7 * e) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [R2spread49_bit]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, bitFlag]
  omega

private theorem R2spread49_inj {a b : Nat} (ha : a < 2 ^ 49) (hb : b < 2 ^ 49)
    (h : R2spread49 a = R2spread49 b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 49
  · have eq := congrArg (fun z : Nat => z.testBit (7 * i)) h
    simp only [R2spread49_bit, show 7 * i < 343 by omega, show (7 * i) % 7 = 0 by omega,
      and_self, decide_true, Bool.true_and, show (7 * i) / 7 = i by omega] at eq
    exact eq
  · have h1 := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)))
    have h2 := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)))
    rw [h1, h2]

private theorem R2spread49_and_zero {a b : Nat} (ha : a < 2 ^ 49) :
    (R2spread49 a &&& R2spread49 b == 0) = (a &&& b == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    rw [← R2spread49_land, ← R2spread49_zero] at h
    exact R2spread49_inj (Nat.lt_of_le_of_lt Nat.and_le_left ha) (by decide : 0 < 2 ^ 49) h
  · intro h
    rw [← R2spread49_land, h, R2spread49_zero]

private theorem R2spread49_and_eq {a b : Nat} (hb : b < 2 ^ 49) :
    (R2spread49 a &&& R2spread49 b == R2spread49 b) = (a &&& b == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    rw [← R2spread49_land] at h
    exact R2spread49_inj (Nat.lt_of_le_of_lt Nat.and_le_right hb) hb h
  · intro h
    rw [← R2spread49_land, h]

private theorem R2entry_eq_land (n h i : Nat) :
    entry n h i = Nat.land ((n >>> (42 * h)) >>> (6 * i)) 63 := by
  rw [Nat.land_eq, ← Nat.shiftRight_add, show 42 * h + 6 * i = 6 * (7 * h + i) by omega]
  unfold entry
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 6)]

private theorem R2col_eq_land (n h i : Nat) :
    col n h i = Nat.land ((n >>> (42 * h)) >>> (6 * i)) 7 := by
  rw [Nat.land_eq, ← Nat.shiftRight_add, show 42 * h + 6 * i = 6 * (7 * h + i) by omega]
  unfold col entry
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 3)]
  change _ % 64 % 8 = _ % 8
  omega

private theorem R2rank0_eq_land (n i : Nat) :
    rank n 0 i = Nat.land ((n >>> 3) >>> (6 * i)) 7 := by
  rw [Nat.land_eq, ← Nat.shiftRight_add, show 3 + 6 * i = 6 * i + 3 by omega,
    Nat.shiftRight_add, Nat.and_two_pow_sub_one_eq_mod (n := 3)]
  unfold rank entry
  rw [Nat.mul_zero, Nat.zero_add, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  change _ % 64 / 8 = _ / 8 % 8
  omega

def R2colsRow (row : Nat) : Bool :=
  Nat.ble (Nat.land row 7) 6 &&
  Nat.ble (Nat.land (row >>> 6) 7) 6 &&
  Nat.ble (Nat.land (row >>> 12) 7) 6 &&
  Nat.ble (Nat.land (row >>> 18) 7) 6 &&
  Nat.ble (Nat.land (row >>> 24) 7) 6 &&
  Nat.ble (Nat.land (row >>> 30) 7) 6 &&
  Nat.ble (Nat.land (row >>> 36) 7) 6

def R2colsOk (n : Nat) : Bool :=
  R2colsRow n &&
  R2colsRow (n >>> 42) &&
  R2colsRow (n >>> 84) &&
  R2colsRow (n >>> 126) &&
  R2colsRow (n >>> 168) &&
  R2colsRow (n >>> 210)

private theorem R2colsRow_spec {n h : Nat} (ok : R2colsRow (n >>> (42 * h)) = true)
    {i : Nat} (hi : i < 7) : col n h i < 7 := by
  rw [R2colsRow] at ok
  simp only [Bool.and_eq_true, Nat.ble_eq] at ok
  rw [R2col_eq_land]
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Nat.lt_succ_of_le ok.1.1.1.1.1.1
  · exact Nat.lt_succ_of_le ok.1.1.1.1.1.2
  · exact Nat.lt_succ_of_le ok.1.1.1.1.2
  · exact Nat.lt_succ_of_le ok.1.1.1.2
  · exact Nat.lt_succ_of_le ok.1.1.2
  · exact Nat.lt_succ_of_le ok.1.2
  · exact Nat.lt_succ_of_le ok.2

private theorem R2colsOk_spec {n : Nat} (ok : R2colsOk n = true)
    {h i : Nat} (hh : h < 6) (hi : i < 7) : col n h i < 7 := by
  rw [R2colsOk] at ok
  simp only [Bool.and_eq_true] at ok
  have hc : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · exact R2colsRow_spec (n := n) (h := 0) (by rw [Nat.mul_zero, Nat.shiftRight_zero]; exact ok.1.1.1.1.1) hi
  · exact R2colsRow_spec (n := n) (h := 1) (by rw [Nat.mul_one]; exact ok.1.1.1.1.2) hi
  · exact R2colsRow_spec (n := n) (h := 2) (by rw [show 42 * 2 = 84 by decide]; exact ok.1.1.1.2) hi
  · exact R2colsRow_spec (n := n) (h := 3) (by rw [show 42 * 3 = 126 by decide]; exact ok.1.1.2) hi
  · exact R2colsRow_spec (n := n) (h := 4) (by rw [show 42 * 4 = 168 by decide]; exact ok.1.2) hi
  · exact R2colsRow_spec (n := n) (h := 5) (by rw [show 42 * 5 = 210 by decide]; exact ok.2) hi

def R2dupAux (r0 : Nat) : Nat → Nat → Nat → Nat
  | 0, _, d => d
  | k+1, s, d =>
    let f := 1 <<< Nat.land (r0 >>> (6 * k)) 7
    R2dupAux r0 k (Nat.lor s f) (Nat.lor d (Nat.land s f))

def R2uniqMask (n : Nat) : Nat := R2dupAux (n >>> 3) 7 0 0

private theorem R2dupAux_bit (n k s d t : Nat) :
    (R2dupAux (n >>> 3) k s d).testBit t = true ↔
      d.testBit t = true ∨
      (s.testBit t = true ∧ ∃ i, i < k ∧ rank n 0 i = t) ∨
      (∃ i j, i < j ∧ j < k ∧ rank n 0 i = t ∧ rank n 0 j = t) := by
  induction k generalizing s d with
  | zero =>
    simp [R2dupAux]
  | succ k ih =>
    rw [R2dupAux, ih, show 1 <<< Nat.land ((n >>> 3) >>> (6 * k)) 7 = flag (rank n 0 k) by
      rw [← R2rank0_eq_land]; rfl]
    simp only [Nat.lor_eq, Nat.land_eq, Nat.testBit_or, Nat.testBit_and,
      Bool.or_eq_true, Bool.and_eq_true, bitFlag]
    constructor
    · rintro ((hd | ⟨hs, rfl⟩) | ⟨hs | rfl, i, hi, heq⟩ | ⟨i, j, hij, hj, hi, hj'⟩)
      · exact Or.inl hd
      · exact Or.inr (Or.inl ⟨hs, k, Nat.lt_succ_self k, rfl⟩)
      · exact Or.inr (Or.inl ⟨hs, i, Nat.lt_succ_of_lt hi, heq⟩)
      · exact Or.inr (Or.inr ⟨i, k, hi, Nat.lt_succ_self k, heq, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, j, hij, Nat.lt_succ_of_lt hj, hi, hj'⟩)
    · rintro (hd | ⟨hs, i, hi, eq⟩ | ⟨i, j, hij, hj, hi, hj'⟩)
      · exact Or.inl (Or.inl hd)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact Or.inr (Or.inl ⟨Or.inl hs, i, hlt, eq⟩)
        · exact Or.inl (Or.inr ⟨hs, eq⟩)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact Or.inr (Or.inr ⟨i, j, hij, hlt, hi, hj'⟩)
        · exact Or.inr (Or.inl ⟨Or.inr hj', i, hij, hi⟩)

private theorem R2uniqMask_eq (n t : Nat) :
    Nat.beq (Nat.land (R2uniqMask n) (1 <<< t)) 0 =
      single (flags (fun i => rank n 0 i == t) 7) := by
  have hb : (R2uniqMask n).testBit t = true ↔
      ∃ i j, i < j ∧ j < 7 ∧ rank n 0 i = t ∧ rank n 0 j = t := by
    simp [R2uniqMask, R2dupAux_bit]
  rw [R2beq, Nat.land_eq]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, show (1 <<< t) = flag t from rfl, andFlag]
  constructor
  · intro hf
    apply single_of_unique
    intro i j hi hj
    rw [bitFlags, beq_iff_eq] at hi hj
    by_cases hlt : i < j
    · have := hb.mpr ⟨i, j, hlt, hj.1, hi.2, hj.2⟩
      rw [hf] at this
      contradiction
    · by_cases hgt : j < i
      · have := hb.mpr ⟨j, i, hgt, hi.1, hj.2, hi.2⟩
        rw [hf] at this
        contradiction
      · omega
  · intro hs
    cases hq : (R2uniqMask n).testBit t with
    | false => rfl
    | true =>
      obtain ⟨i, j, hij, hj, hi, hjeq⟩ := hb.mp hq
      have eq := flags_single hs (Nat.lt_trans hij hj) hj (beq_iff_eq.mpr hi) (beq_iff_eq.mpr hjeq)
      omega

def R2rowF (row um : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let g := R2rowF row um i
    let en := Nat.land (row >>> (6 * i)) 63
    let c := Nat.land en 7
    let t := en >>> 3
    bif Nat.ble c 6 then
      let ltr := t + (bif Nat.beq (Nat.land um (1 <<< t)) 0 then 120 else 56)
      Nat.lor g (ltr <<< (7 * (7 * i + c)))
    else g

private theorem R2rowF_eq (n h k : Nat) :
    R2rowF (n >>> (42 * h)) (R2uniqMask n) k = R2row n h (R2letter n h) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [R2rowF, R2row, ih]
    dsimp only
    have hen : Nat.land ((n >>> (42 * h)) >>> (6 * k)) 63 = entry n h k := (R2entry_eq_land n h k).symm
    have hc : Nat.land (entry n h k) 7 = col n h k := by
      unfold col; rw [Nat.land_eq, Nat.and_two_pow_sub_one_eq_mod (n := 3)]
    have ht : entry n h k >>> 3 = rank n h k := by
      unfold rank; rw [Nat.shiftRight_eq_div_pow]
    rw [hen, hc, ht]
    have hlt : R2letter n h k =
        rank n h k + (bif Nat.beq (Nat.land (R2uniqMask n) (1 <<< rank n h k)) 0 then 120 else 56) := by
      simp only [R2letter, R2uniqueness_eq, R2uniqMask_eq]
    rw [← hlt]
    unfold loc; rfl

def R2paintF (n um : Nat) : Nat → Nat
  | 0 => 0x3f7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf7efdfbf
  | h+1 =>
    let old := R2paintF n um h
    let word := R2rowF (n >>> (42 * h)) um 7
    word ||| (old ^^^ (old &&& R2cover n h))

def R2baseF (n um : Nat) : Nat := R2paintF n um 6

private theorem R2baseF_eq (n : Nat) : R2baseF n (R2uniqMask n) = R2base n := by
  have aux (k : Nat) : R2paintF n (R2uniqMask n) k = R2paint n k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [R2paintF, R2paint, ih, R2rowF_eq]
  exact aux 6

def R2ownRow (row b : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let c := Nat.land (row >>> (6 * i)) 7
    bif Nat.ble c 6 then
      Nat.lor (R2ownRow row b i) (b <<< (6 * (7 * i + c)))
    else R2ownRow row b i

def R2ownPack (n : Nat) : Nat :=
  R2ownRow n 1 7 |||
  (R2ownRow (n >>> 42) 2 7 |||
  (R2ownRow (n >>> 84) 4 7 |||
  (R2ownRow (n >>> 126) 8 7 |||
  (R2ownRow (n >>> 168) 16 7 |||
  R2ownRow (n >>> 210) 32 7))))

def R2ownGet (op e : Nat) : Nat := Nat.land (op >>> (6 * e)) 63

private theorem R2shift6_bit (b p e j : Nat) (hb : b < 64) (hj : j < 6) :
    (b <<< (6 * p)).testBit (6 * e + j) = (decide (p = e) && b.testBit j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hp : p = e
  · subst hp
    rw [show decide (6 * p + j ≥ 6 * p) = true from decide_eq_true (by omega),
      Bool.true_and, Nat.add_sub_cancel_left, decide_eq_true rfl, Bool.true_and]
  · rw [decide_eq_false hp, Bool.false_and]
    by_cases hle : 6 * p ≤ 6 * e + j
    · rw [show decide (6 * e + j ≥ 6 * p) = true from decide_eq_true hle, Bool.true_and]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ 6 * e + j - 6 * p by omega)))
    · rw [show decide (6 * e + j ≥ 6 * p) = false from decide_eq_false hle, Bool.false_and]

private theorem R2ownRow_bit (n h b k e j : Nat) (hb : b < 64) (hj : j < 6) :
    (R2ownRow (n >>> (42 * h)) b k).testBit (6 * e + j) =
      (decide (e / 7 < k ∧ col n h (e / 7) = e % 7) && b.testBit j) := by
  induction k with
  | zero => simp [R2ownRow]
  | succ k ih =>
    rw [R2ownRow]
    rw [← R2col_eq_land]
    cases a : Nat.ble (col n h k) 6 with
    | false =>
      rw [cond_false, ih]
      have hgt : 6 < col n h k := by
        have : ¬ col n h k ≤ 6 := fun hle => by
          have := Nat.ble_eq.mpr hle; rw [a] at this; contradiction
        omega
      have heq : (e / 7 < k + 1 ∧ col n h (e / 7) = e % 7) ↔
                 (e / 7 < k ∧ col n h (e / 7) = e % 7) := by
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | hek
          · exact ⟨hlt, h2⟩
          · rw [hek] at h2; omega
        · rintro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      rw [show decide (e / 7 < k + 1 ∧ col n h (e / 7) = e % 7) =
              decide (e / 7 < k ∧ col n h (e / 7) = e % 7) by
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact heq]
    | true =>
      have hle := Nat.ble_eq.mp a
      rw [cond_true, Nat.lor_eq, Nat.testBit_or, ih, R2shift6_bit b _ e j hb hj]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨⟨h1, h2⟩, hb'⟩ | ⟨hp, hb'⟩)
        · exact ⟨⟨Nat.lt_succ_of_lt h1, h2⟩, hb'⟩
        · have hek : e / 7 = k := by omega
          have hcm : e % 7 = col n h k := by omega
          exact ⟨⟨by omega, by rw [hek, hcm]⟩, hb'⟩
      · rintro ⟨⟨h1, h2⟩, hb'⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | heqk
        · exact Or.inl ⟨⟨hlt, h2⟩, hb'⟩
        · rw [heqk] at h2
          exact Or.inr ⟨by omega, hb'⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem R2ownGet_eq (n e : Nat) (he : e < 49) : R2ownGet (R2ownPack n) e = own n e := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [R2ownGet, Nat.land_eq, Nat.testBit_and,
    show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight]
  by_cases hj : j < 6
  · rw [decide_eq_true hj, Bool.and_true]
    change (R2ownRow (n >>> (42*0)) (flag 0) 7 |||
      (R2ownRow (n >>> (42*1)) (flag 1) 7 |||
      (R2ownRow (n >>> (42*2)) (flag 2) 7 |||
      (R2ownRow (n >>> (42*3)) (flag 3) 7 |||
      (R2ownRow (n >>> (42*4)) (flag 4) 7 |||
      R2ownRow (n >>> (42*5)) (flag 5) 7))))).testBit (6 * e + j) = (own n e).testBit j
    simp only [Nat.testBit_or,
      R2ownRow_bit n 0 (flag 0) 7 e j (by decide) hj,
      R2ownRow_bit n 1 (flag 1) 7 e j (by decide) hj,
      R2ownRow_bit n 2 (flag 2) 7 e j (by decide) hj,
      R2ownRow_bit n 3 (flag 3) 7 e j (by decide) hj,
      R2ownRow_bit n 4 (flag 4) 7 e j (by decide) hj,
      R2ownRow_bit n 5 (flag 5) 7 e j (by decide) hj]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bitFlag, bitOwn]
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [true_and, false_or, or_false, and_true, and_false,
        show (0 : Nat) = 1 ↔ False by decide, show (0 : Nat) = 2 ↔ False by decide,
        show (0 : Nat) = 3 ↔ False by decide, show (0 : Nat) = 4 ↔ False by decide,
        show (0 : Nat) = 5 ↔ False by decide, show (1 : Nat) = 0 ↔ False by decide,
        show (1 : Nat) = 2 ↔ False by decide, show (1 : Nat) = 3 ↔ False by decide,
        show (1 : Nat) = 4 ↔ False by decide, show (1 : Nat) = 5 ↔ False by decide,
        show (2 : Nat) = 0 ↔ False by decide, show (2 : Nat) = 1 ↔ False by decide,
        show (2 : Nat) = 3 ↔ False by decide, show (2 : Nat) = 4 ↔ False by decide,
        show (2 : Nat) = 5 ↔ False by decide, show (3 : Nat) = 0 ↔ False by decide,
        show (3 : Nat) = 1 ↔ False by decide, show (3 : Nat) = 2 ↔ False by decide,
        show (3 : Nat) = 4 ↔ False by decide, show (3 : Nat) = 5 ↔ False by decide,
        show (4 : Nat) = 0 ↔ False by decide, show (4 : Nat) = 1 ↔ False by decide,
        show (4 : Nat) = 2 ↔ False by decide, show (4 : Nat) = 3 ↔ False by decide,
        show (4 : Nat) = 5 ↔ False by decide, show (5 : Nat) = 0 ↔ False by decide,
        show (5 : Nat) = 1 ↔ False by decide, show (5 : Nat) = 2 ↔ False by decide,
        show (5 : Nat) = 3 ↔ False by decide, show (5 : Nat) = 4 ↔ False by decide,
        show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide,
        show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide,
        show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide] <;>
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
  · rw [decide_eq_false hj, Bool.and_false]
    cases hq : (own n e).testBit j with
    | false => rfl
    | true => exact (hj ((bitOwn n e j).mp hq).1).elim

def R2cov49 (row : Nat) : Nat :=
  (let c := Nat.land row 7; bif Nat.ble c 6 then 1 <<< c else 0) |||
  ((let c := Nat.land (row >>> 6) 7; bif Nat.ble c 6 then 1 <<< (7 + c) else 0) |||
  ((let c := Nat.land (row >>> 12) 7; bif Nat.ble c 6 then 1 <<< (14 + c) else 0) |||
  ((let c := Nat.land (row >>> 18) 7; bif Nat.ble c 6 then 1 <<< (21 + c) else 0) |||
  ((let c := Nat.land (row >>> 24) 7; bif Nat.ble c 6 then 1 <<< (28 + c) else 0) |||
  ((let c := Nat.land (row >>> 30) 7; bif Nat.ble c 6 then 1 <<< (35 + c) else 0) |||
  (let c := Nat.land (row >>> 36) 7; bif Nat.ble c 6 then 1 <<< (42 + c) else 0))))))

private theorem R2cov49_term (c i k : Nat) (hi : i < 7) :
    (bif Nat.ble c 6 then flag (7 * i + c) else 0).testBit k =
      decide (k < 49 ∧ k / 7 = i ∧ c = k % 7) := by
  cases a : Nat.ble c 6 with
  | false =>
    rw [cond_false, Nat.zero_testBit]
    have hgt : 6 < c := by
      have : ¬ c ≤ 6 := fun h => by
        have := Nat.ble_eq.mpr h; rw [a] at this; contradiction
      omega
    exact (decide_eq_false (by omega)).symm
  | true =>
    have hle := Nat.ble_eq.mp a
    rw [cond_true]
    apply Bool.eq_iff_iff.mpr
    rw [bitFlag, decide_eq_true_eq]
    omega

private theorem R2cov49_bit (n h k : Nat) :
    (R2cov49 (n >>> (42 * h))).testBit k =
      decide (k < 49 ∧ col n h (k / 7) = k % 7) := by
  unfold R2cov49
  have hc0 : Nat.land (n >>> (42 * h)) 7 = col n h 0 := by
    rw [R2col_eq_land n h 0, Nat.mul_zero, Nat.shiftRight_zero]
  have hc1 : Nat.land ((n >>> (42 * h)) >>> 6) 7 = col n h 1 := (R2col_eq_land n h 1).symm
  have hc2 : Nat.land ((n >>> (42 * h)) >>> 12) 7 = col n h 2 := (R2col_eq_land n h 2).symm
  have hc3 : Nat.land ((n >>> (42 * h)) >>> 18) 7 = col n h 3 := (R2col_eq_land n h 3).symm
  have hc4 : Nat.land ((n >>> (42 * h)) >>> 24) 7 = col n h 4 := (R2col_eq_land n h 4).symm
  have hc5 : Nat.land ((n >>> (42 * h)) >>> 30) 7 = col n h 5 := (R2col_eq_land n h 5).symm
  have hc6 : Nat.land ((n >>> (42 * h)) >>> 36) 7 = col n h 6 := (R2col_eq_land n h 6).symm
  dsimp only
  simp only [Nat.testBit_or, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  rw [show (1 <<< col n h 0) = flag (7 * 0 + col n h 0) by unfold flag; rw [Nat.mul_zero, Nat.zero_add],
      show (1 <<< (7 + col n h 1)) = flag (7 * 1 + col n h 1) from rfl,
      show (1 <<< (14 + col n h 2)) = flag (7 * 2 + col n h 2) from rfl,
      show (1 <<< (21 + col n h 3)) = flag (7 * 3 + col n h 3) from rfl,
      show (1 <<< (28 + col n h 4)) = flag (7 * 4 + col n h 4) from rfl,
      show (1 <<< (35 + col n h 5)) = flag (7 * 5 + col n h 5) from rfl,
      show (1 <<< (42 + col n h 6)) = flag (7 * 6 + col n h 6) from rfl]
  rw [R2cov49_term _ 0 k (by decide), R2cov49_term _ 1 k (by decide),
      R2cov49_term _ 2 k (by decide), R2cov49_term _ 3 k (by decide),
      R2cov49_term _ 4 k (by decide), R2cov49_term _ 5 k (by decide),
      R2cov49_term _ 6 k (by decide)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
            ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
      exact ⟨h1, h2 ▸ h3⟩
  · rintro ⟨hk, hc⟩
    have hi : k / 7 = 0 ∨ k / 7 = 1 ∨ k / 7 = 2 ∨ k / 7 = 3 ∨
              k / 7 = 4 ∨ k / 7 = 5 ∨ k / 7 = 6 := by omega
    rcases hi with hi|hi|hi|hi|hi|hi|hi
    · exact Or.inl ⟨hk, hi, hi ▸ hc⟩
    · exact Or.inr (Or.inl ⟨hk, hi, hi ▸ hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hk, hi, hi ▸ hc⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, hi, hi ▸ hc⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, hi, hi ▸ hc⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, hi, hi ▸ hc⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, hi, hi ▸ hc⟩)))))

private theorem R2cov49_lt (n h : Nat) : R2cov49 (n >>> (42 * h)) < 2 ^ 49 := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [R2cov49_bit]
  exact decide_eq_false (by omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem R2places_lt : R2places < 2 ^ 343 := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem R2spread49_cov49 (n h : Nat) :
    R2spread49 (R2cov49 (n >>> (42 * h))) = R2cover n h &&& R2places := by
  have tab : ∀ j : Fin 49, code R2places j.val = 1 := by decide +kernel
  apply Nat.eq_of_testBit_eq
  intro k
  rw [R2spread49_bit, R2cov49_bit, Nat.testBit_and]
  by_cases hk : k < 343
  · have he : k / 7 < 49 := by omega
    have hpc : (R2places).testBit k = decide (k % 7 = 0) := by
      have hc := Cat.bitCode R2places (k / 7) (k % 7)
      rw [show 7 * (k / 7) + k % 7 = k by omega, tab ⟨k / 7, he⟩] at hc
      apply Bool.eq_iff_iff.mpr
      rw [show (k % 7 < 7 ∧ R2places.testBit k = true) ↔ R2places.testBit k = true from
            ⟨And.right, fun h => ⟨by omega, h⟩⟩] at hc
      rw [← hc, Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]
    have hcc : (R2cover n h).testBit k = decide (col n h ((k / 7) / 7) = (k / 7) % 7) := by
      have hc := Cat.bitCode (R2cover n h) (k / 7) (k % 7)
      rw [show 7 * (k / 7) + k % 7 = k by omega, R2cover_eq n h (k / 7) he] at hc
      rw [show (k % 7 < 7 ∧ (R2cover n h).testBit k = true) ↔ (R2cover n h).testBit k = true from
            ⟨And.right, fun h => ⟨by omega, h⟩⟩] at hc
      apply Bool.eq_iff_iff.mpr
      rw [← hc, decide_eq_true_eq]
      split <;> rename_i eq
      · rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.testBit_two_pow_sub_one]
        simp only [eq, decide_eq_true (show k % 7 < 7 by omega), iff_self]
      · simp [eq]
    rw [hpc, hcc]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · have hpl := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le R2places_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk)))
    rw [hpl, Bool.and_false, decide_eq_false (by omega), Bool.false_and]

def R2must49 (n : Nat) : Nat :=
  let c0 := R2cov49 n
  let c1 := R2cov49 (n >>> 42)
  let m1 := c0 &&& c1; let t1 := c0 ||| c1
  let c2 := R2cov49 (n >>> 84)
  let m2 := m1 ||| (t1 &&& c2); let t2 := t1 ||| c2
  let c3 := R2cov49 (n >>> 126)
  let m3 := m2 ||| (t2 &&& c3); let t3 := t2 ||| c3
  let c4 := R2cov49 (n >>> 168)
  let m4 := m3 ||| (t3 &&& c4); let t4 := t3 ||| c4
  let c5 := R2cov49 (n >>> 210)
  m4 ||| (t4 &&& c5)

private theorem R2or_lt49 {a b : Nat} (ha : a < 2 ^ 49) (hb : b < 2 ^ 49) :
    a ||| b < 2 ^ 49 := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [Nat.testBit_or,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hk)),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hk))]
  rfl

private theorem R2must49_lt (n : Nat) : R2must49 n < 2 ^ 49 := by
  have c0 := R2cov49_lt n 0
  have c1 := R2cov49_lt n 1
  have c2 := R2cov49_lt n 2
  have c3 := R2cov49_lt n 3
  have c4 := R2cov49_lt n 4
  have and_lt {a b : Nat} (ha : a < 2 ^ 49) : a &&& b < 2 ^ 49 :=
    Nat.lt_of_le_of_lt Nat.and_le_left ha
  unfold R2must49
  exact R2or_lt49 (R2or_lt49 (R2or_lt49 (R2or_lt49 (and_lt c0)
    (and_lt (R2or_lt49 c0 c1)))
    (and_lt (R2or_lt49 (R2or_lt49 c0 c1) c2)))
    (and_lt (R2or_lt49 (R2or_lt49 (R2or_lt49 c0 c1) c2) c3)))
    (and_lt (R2or_lt49 (R2or_lt49 (R2or_lt49 (R2or_lt49 c0 c1) c2) c3) c4))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem R2must49_eq (n : Nat) : R2spread49 (R2must49 n) = R2must n := by
  have s0 : R2spread49 (R2cov49 n) = R2cover n 0 &&& R2places := R2spread49_cov49 n 0
  have s1 : R2spread49 (R2cov49 (n >>> 42)) = R2cover n 1 &&& R2places := R2spread49_cov49 n 1
  have s2 : R2spread49 (R2cov49 (n >>> 84)) = R2cover n 2 &&& R2places := R2spread49_cov49 n 2
  have s3 : R2spread49 (R2cov49 (n >>> 126)) = R2cover n 3 &&& R2places := R2spread49_cov49 n 3
  have s4 : R2spread49 (R2cov49 (n >>> 168)) = R2cover n 4 &&& R2places := R2spread49_cov49 n 4
  have s5 : R2spread49 (R2cov49 (n >>> 210)) = R2cover n 5 &&& R2places := R2spread49_cov49 n 5
  unfold R2must49 R2must
  simp only [R2spread49_or, R2spread49_land, s0, s1, s2, s3, s4, s5, R2multi, R2taken]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit, Bool.false_or, Bool.false_and]
  cases R2places.testBit k
  · simp
  · cases (R2cover n 0).testBit k <;> cases (R2cover n 1).testBit k <;>
      cases (R2cover n 2).testBit k <;> cases (R2cover n 3).testBit k <;>
      cases (R2cover n 4).testBit k <;> cases (R2cover n 5).testBit k <;> rfl

def R2try (op j : Nat) (next : Nat → Nat → Nat → Nat → List Nat → List Nat)
    (busy seen rep x row i : Nat) (L : List Nat) : List Nat :=
  bif Nat.beq (Nat.land busy (flag i)) 0 then
    let en := Nat.land (row >>> (6 * i)) 63
    let c := Nat.land en 7
    let r0 := en >>> 3
    let a := Nat.lor (flag i) (Nat.lor (flag (7 + c)) (flag (14 + r0)))
    bif Nat.beq (Nat.land busy a) 0 then
      let e := 7 * i + c
      let o := R2ownGet op e
      bif Nat.beq (Nat.land o (flag j)) 0 then
        let r := Nat.lor rep (Nat.land seen o)
        bif Nat.beq (Nat.land r (Nat.sub r 1)) 0 then
          next (Nat.lor busy a) (Nat.lor seen o) r (Nat.lor x (flag e)) L
        else L
      else L
    else L
  else L

private theorem R2try_eq (n op j h i : Nat)
    (next : Nat → Nat → Nat → Nat → List Nat → List Nat)
    (busy seen rep x : Nat) (L : List Nat) (hop : op = R2ownPack n)
    (he : loc n h i < 49) :
    R2try op j next busy seen rep x (n >>> (42 * h)) i L =
      (let a := axes n h i
       bif Nat.beq (Nat.land busy a) 0 then
         let e := loc n h i
         let o := own n e
         bif Nat.beq (Nat.land o (flag j)) 0 then
           let r := Nat.lor rep (Nat.land seen o)
           bif Nat.beq (Nat.land r (Nat.sub r 1)) 0 then
             next (Nat.lor busy a) (Nat.lor seen o) r (Nat.lor x (flag e)) L
           else L
         else L
       else L) := by
  unfold R2try
  have hen : Nat.land ((n >>> (42 * h)) >>> (6 * i)) 63 = entry n h i := (R2entry_eq_land n h i).symm
  have hc : Nat.land (entry n h i) 7 = col n h i := by
    unfold col; rw [Nat.land_eq, Nat.and_two_pow_sub_one_eq_mod (n := 3)]
  have hr : entry n h i >>> 3 = rank n h i := by
    unfold rank; rw [Nat.shiftRight_eq_div_pow]
  have ha : Nat.lor (flag i) (Nat.lor (flag (7 + col n h i)) (flag (14 + rank n h i))) = axes n h i := by
    unfold axes
    simp only [Nat.lor_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_or, Bool.or_assoc]
  have ho : R2ownGet op (7 * i + col n h i) = own n (loc n h i) := by
    rw [hop, R2ownGet_eq n (7 * i + col n h i) he]; rfl
  dsimp only
  rw [hen, hc, hr, ha, ho]
  cases hf : Nat.beq (Nat.land busy (flag i)) 0 with
  | true => rfl
  | false =>
    rw [cond_false]
    have hnz : Nat.beq (Nat.land busy (axes n h i)) 0 = false := by
      rw [R2beq, Nat.land_eq] at hf ⊢
      cases hq : (busy &&& axes n h i == 0) with
      | false => rfl
      | true =>
        have hbi : busy.testBit i = true := by
          cases ht : busy.testBit i with
          | true => rfl
          | false =>
            have hz := (andFlag busy i).mpr ht
            rw [hz] at hf
            contradiction
        have hai : (axes n h i).testBit i = true := (bitAxes n h i i).mpr (Or.inl (Or.inl rfl))
        exact ((disjoint.mp (eq_of_beq hq)) i hbi hai).elim
    rw [hnz, cond_false]

def R2visit49 (n op j : Nat) : Nat → Nat → Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, _, x, L => x :: L
  | k+1, busy, seen, rep, x, L =>
    let h := 5 - k
    bif Nat.beq (Nat.land seen (flag h)) 0 then
      let row := n >>> (42 * h)
      let nx := R2visit49 n op j k
      R2try op j nx busy seen rep x row 0
        (R2try op j nx busy seen rep x row 1
          (R2try op j nx busy seen rep x row 2
            (R2try op j nx busy seen rep x row 3
              (R2try op j nx busy seen rep x row 4
                (R2try op j nx busy seen rep x row 5
                  (R2try op j nx busy seen rep x row 6 L))))))
    else R2visit49 n op j k busy seen rep x L

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem R2visit49_lt (n op j k busy seen rep x : Nat) (L : List Nat)
    (hk : k ≤ 6) (hcol : ∀ h i, h < 6 → i < 7 → col n h i < 7)
    (hx : x < 2 ^ 49) (hL : ∀ y ∈ L, y < 2 ^ 49) :
    ∀ y ∈ R2visit49 n op j k busy seen rep x L, y < 2 ^ 49 := by
  induction k generalizing busy seen rep x L with
  | zero =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hx
    · exact hL y hmem
  | succ k ih =>
    rw [R2visit49]
    dsimp only
    have hh : 5 - k < 6 := by omega
    have hstep (i : Nat) (hi : i < 7) (t : List Nat) (ht : ∀ y ∈ t, y < 2 ^ 49) :
        ∀ y ∈ R2try op j (R2visit49 n op j k) busy seen rep x (n >>> (42 * (5 - k))) i t,
          y < 2 ^ 49 := by
      unfold R2try
      dsimp only
      cases Nat.beq (Nat.land busy (flag i)) 0
      · exact ht
      simp only [cond_true]
      cases Nat.beq (Nat.land busy _) 0
      · exact ht
      simp only [cond_true]
      cases Nat.beq (Nat.land (R2ownGet op _) (flag j)) 0
      · exact ht
      simp only [cond_true]
      cases Nat.beq (Nat.land _ _) 0
      · exact ht
      simp only [cond_true]
      have hen : Nat.land ((n >>> (42 * (5 - k))) >>> (6 * i)) 63 = entry n (5 - k) i :=
        (R2entry_eq_land n (5 - k) i).symm
      have hc : Nat.land (entry n (5 - k) i) 7 = col n (5 - k) i := by
        unfold col; rw [Nat.land_eq, Nat.and_two_pow_sub_one_eq_mod (n := 3)]
      have he : 7 * i + col n (5 - k) i < 49 := by
        have := hcol (5 - k) i hh hi; omega
      have hxe : Nat.lor x (flag (7 * i + col n (5 - k) i)) < 2 ^ 49 := by
        rw [Nat.lor_eq]
        apply Nat.lt_pow_two_of_testBit
        intro q hq
        rw [Nat.testBit_or,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hq))]
        cases hf : (flag (7 * i + col n (5 - k) i)).testBit q with
        | false => rfl
        | true =>
          have := (bitFlag _ _).mp hf
          omega
      rw [hen, hc]
      exact ih _ _ _ _ _ (by omega) hxe ht
    cases Nat.beq (Nat.land seen (flag (5 - k))) 0
    · simp only [cond_false]
      exact ih _ _ _ _ _ (by omega) hx hL
    · simp only [cond_true]
      exact hstep 0 (by decide) _ (hstep 1 (by decide) _ (hstep 2 (by decide) _
        (hstep 3 (by decide) _ (hstep 4 (by decide) _ (hstep 5 (by decide) _
          (hstep 6 (by decide) _ hL))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem R2visit49_ok (n j k busy seen rep x : Nat) (L X : List Nat)
    (hk : k ≤ 6) (hcol : ∀ h i, h < 6 → i < 7 → col n h i < 7)
    (q : R2sub (R2visit49 n (R2ownPack n) j k busy seen rep x L) X) :
    Cat.Fast.visit n j (X.map R2spread49) k busy seen rep (R2spread49 x) = true ∧ R2sub L X := by
  induction k generalizing busy seen rep x L with
  | zero =>
    rw [R2visit49] at q
    rw [Cat.Fast.visit, List.contains_iff_mem]
    exact ⟨List.mem_map_of_mem (q x List.mem_cons_self), fun t ht => q t (List.mem_cons_of_mem _ ht)⟩
  | succ k ih =>
    rw [R2visit49] at q
    dsimp only at q
    rw [Cat.Fast.visit]
    dsimp only
    have hh : 5 - k < 6 := by omega
    cases a : Nat.beq (Nat.land seen (flag (5 - k))) 0 <;> rw [a] at q
    · exact ih _ _ _ _ _ (by omega) q
    simp only [cond_true] at q ⊢
    have hstep (i : Nat) (hi : i < 7) (t : List Nat)
        (qt : R2sub (R2try (R2ownPack n) j (R2visit49 n (R2ownPack n) j k)
          busy seen rep x (n >>> (42 * (5 - k))) i t) X) :
        (let a := axes n (5 - k) i
         bif Nat.beq (Nat.land busy a) 0 then
           let e := loc n (5 - k) i
           let o := own n e
           bif Nat.beq (Nat.land o (flag j)) 0 then
             let r := Nat.lor rep (Nat.land seen o)
             bif Nat.beq (Nat.land r (Nat.sub r 1)) 0 then
               Cat.Fast.visit n j (X.map R2spread49) k (Nat.lor busy a) (Nat.lor seen o) r
                 (Nat.lor (R2spread49 x) (flag (7 * e)))
             else true
           else true
         else true) = true ∧ R2sub t X := by
      have he : loc n (5 - k) i < 49 := by
        unfold loc; have := hcol (5 - k) i hh hi; omega
      rw [R2try_eq n (R2ownPack n) j (5 - k) i _ busy seen rep x t rfl he] at qt
      dsimp only at qt ⊢
      cases a1 : Nat.beq (Nat.land busy (axes n (5 - k) i)) 0 <;> rw [a1] at qt
      · exact ⟨rfl, qt⟩
      cases a2 : Nat.beq (Nat.land (own n (loc n (5 - k) i)) (flag j)) 0 <;> rw [a2] at qt
      · exact ⟨rfl, qt⟩
      cases a3 : Nat.beq (Nat.land (Nat.lor rep (Nat.land seen (own n (loc n (5 - k) i))))
          (Nat.sub (Nat.lor rep (Nat.land seen (own n (loc n (5 - k) i)))) 1)) 0 <;> rw [a3] at qt
      · exact ⟨rfl, qt⟩
      simp only [cond_true] at qt ⊢
      have hsp : R2spread49 (Nat.lor x (flag (loc n (5 - k) i))) =
          Nat.lor (R2spread49 x) (flag (7 * loc n (5 - k) i)) := by
        rw [Nat.lor_eq, Nat.lor_eq, R2spread49_or, R2spread49_flag he]
      have res := ih _ _ _ _ _ (by omega) qt
      rwa [hsp] at res
    obtain ⟨b0, q0⟩ := hstep 0 (by decide) _ q
    obtain ⟨b1, q1⟩ := hstep 1 (by decide) _ q0
    obtain ⟨b2, q2⟩ := hstep 2 (by decide) _ q1
    obtain ⟨b3, q3⟩ := hstep 3 (by decide) _ q2
    obtain ⟨b4, q4⟩ := hstep 4 (by decide) _ q3
    obtain ⟨b5, q5⟩ := hstep 5 (by decide) _ q4
    obtain ⟨b6, q6⟩ := hstep 6 (by decide) _ q5
    exact ⟨by simp only [Cat.Fast.rows, b6, b5, b4, b3, b2, b1, b0, Bool.and_true], q6⟩

def R2dedup49Aux : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | x :: xs, acc => R2dedup49Aux xs (bif acc.contains x then acc else x :: acc)

def R2dedup49 (xs : List Nat) : List Nat := R2dedup49Aux xs []

private theorem R2dedup49Aux_mem (xs acc : List Nat) {y : Nat}
    (h : y ∈ xs ∨ y ∈ acc) : y ∈ R2dedup49Aux xs acc := by
  induction xs generalizing acc with
  | nil =>
    rw [R2dedup49Aux]
    rcases h with h | h
    · contradiction
    · exact List.mem_reverse.mpr h
  | cons x xs ih =>
    rw [R2dedup49Aux]
    cases hc : acc.contains x with
    | true =>
      simp only [cond_true]
      apply ih
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h'
        · exact Or.inr (List.contains_iff_mem.mp hc)
        · exact Or.inl h'
      · exact Or.inr h
    | false =>
      simp only [cond_false]
      apply ih
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h'
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem R2dedup49Aux_sub (xs acc : List Nat) {y : Nat}
    (h : y ∈ R2dedup49Aux xs acc) : y ∈ xs ∨ y ∈ acc := by
  induction xs generalizing acc with
  | nil =>
    rw [R2dedup49Aux] at h
    exact Or.inr (List.mem_reverse.mp h)
  | cons x xs ih =>
    rw [R2dedup49Aux] at h
    cases hc : acc.contains x with
    | true =>
      rw [hc, cond_true] at h
      rcases ih acc h with h' | h'
      · exact Or.inl (List.mem_cons_of_mem _ h')
      · exact Or.inr h'
    | false =>
      rw [hc, cond_false] at h
      rcases ih (x :: acc) h with h' | h'
      · exact Or.inl (List.mem_cons_of_mem _ h')
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h''

private theorem R2mem_dedup49 {xs : List Nat} {y : Nat} (h : y ∈ xs) : y ∈ R2dedup49 xs :=
  R2dedup49Aux_mem xs [] (Or.inl h)

private theorem R2dedup49_lt {xs : List Nat} (h : ∀ y ∈ xs, y < 2 ^ 49) :
    ∀ y ∈ R2dedup49 xs, y < 2 ^ 49 := by
  intro y hy
  rcases R2dedup49Aux_sub xs [] hy with h' | h'
  · exact h y h'
  · contradiction

def R2union49 : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| R2union49 xs

private theorem R2union49_lt {xs : List Nat} (h : ∀ y ∈ xs, y < 2 ^ 49) :
    R2union49 xs < 2 ^ 49 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [R2union49]
    exact R2or_lt49 (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem R2spread49_union49 (xs : List Nat) :
    R2spread49 (R2union49 xs) = union (xs.map R2spread49) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [R2union49, List.map_cons, union, R2spread49_or, ih]

private theorem R2outputs_empty {must m : Nat} {G : List Menu} {seen : Nat}
    (h : ((seen ||| pool G) &&& must == must) = false) :
    outputs must G seen m = [] := by
  cases G with
  | nil =>
    simp only [pool, Nat.or_zero] at h
    simp [outputs, h]
  | cons a rest =>
    obtain ⟨d, xs⟩ := a
    simp [outputs, h]

def R2baseLinkF (m t e f : Nat) : Link :=
  let ce := Nat.land (m >>> (7 * e)) 127
  let cf := Nat.land (m >>> (7 * f)) 127
  let k := Nat.land ce 7
  let h := Nat.land (ce >>> 3) 7
  let c := Nat.land cf 7
  let g := Nat.land (cf >>> 3) 7
  bif Nat.ble e 48 && Nat.ble f 48 && Nat.ble k 6 && Nat.ble c 6 then
    bif Nat.ble t 2 then R2pair t 0 1 4 (e/7) (e%7) k (f/7) (f%7) c
    else bif Nat.beq t 11 then
      bif Nat.beq k c && Nat.beq (ce >>> 6) 1 && Nat.beq (cf >>> 6) 1 then
        (d 2 (e/7) (f/7), d 6 (f%7) (e%7))
      else (0,0)
    else bif Nat.ble h 5 && Nat.ble g 5 then
      bif Nat.ble t 5 then R2pair (t-3) 2 1 5 (e/7) (e%7) h (f/7) (f%7) g
      else R2pair (t-6) 5 3 4 h (e/7) k g (f/7) c
    else (0,0)
  else (0,0)

private theorem R2baseLinkF_eq (m t e f : Nat) : R2baseLinkF m t e f = base m t e f := by
  have hcode (x : Nat) : Nat.land (m >>> (7 * x)) 127 = code m x := by
    rw [Nat.land_eq, Nat.and_two_pow_sub_one_eq_mod (n := 7)]; rfl
  have htag (x : Nat) : Nat.land (code m x) 7 = tag m x := by
    rw [Nat.land_eq, Nat.and_two_pow_sub_one_eq_mod (n := 3)]; rfl
  have htgt (x : Nat) : Nat.land (code m x >>> 3) 7 = target m x := by
    rw [Nat.land_eq, Nat.and_two_pow_sub_one_eq_mod (n := 3), Nat.shiftRight_eq_div_pow]; rfl
  have huni (x : Nat) : code m x >>> 6 = unique m x := by
    rw [Nat.shiftRight_eq_div_pow]; rfl
  unfold R2baseLinkF
  dsimp only
  rw [hcode e, hcode f, htag e, htag f, htgt e, htgt f, huni e, huni f]
  exact R2baseLink_eq m t e f

def R2readF (m w : Nat) : Link :=
  let a := (w - 16)/2
  let p := R2baseLinkF m (a%12) (a/12/49) (a/12%49)
  bif Nat.beq (Nat.land w 1) 0 then p else (p.2,p.1)

private theorem R2readF_eq (m w : Nat) : R2readF m w = readLink m w := by
  simp only [R2readF, R2baseLinkF_eq, Nat.land_eq, Nat.and_one_is_mod, R2cond, R2beq, readLink]

def R2stepF (m w : Nat) (s : List Link) : List Link :=
  bif Nat.ble w 4 then step m w s else R2readF m w :: s

private theorem R2stepF_eq (m w : Nat) (s : List Link) : R2stepF m w s = step m w s := by
  simp only [R2stepF, R2cond, R2readF_eq, Nat.ble_eq]
  split
  · rfl
  · obtain ⟨k, rfl⟩ : ∃ k, w = k + 5 := ⟨w - 5, by omega⟩
    rfl

def R2walkF (m : Nat) : Nat → Nat → List Link → Bool
  | 0, _, _ => false
  | n+1, w, s =>
    bif Nat.beq w 0 then
      match s with
      | [] => false
      | p::_ => clash p.1 p.2
    else R2walkF m n (w >>> 16) (R2stepF m (Nat.land w 65535) s)

private theorem R2walkF_eq (m k w : Nat) (s : List Link) : R2walkF m k w s = run m k w s := by
  induction k generalizing w s with
  | zero => rfl
  | succ k ih =>
    rw [R2walkF.eq_def, run.eq_def]
    simp only [R2cond, R2beq, R2stepF_eq, ih, Nat.land_eq,
      show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

-- Zero-closure monomorphic streaming product+walk checkers (R2e5..R2e0).
-- Consumes certificates left-to-right without ever allocating a List Nat of masks.
def R2e5 (must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 s4 : Nat) :
    List Nat → List Nat → Option (List Nat)
  | [], ws => some ws
  | x5 :: xs5, ws =>
    bif Nat.beq (Nat.land s4 x5) 0 then
      bif Nat.beq (Nat.land (Nat.lor s4 x5) must49) must49 then
        match ws with
        | [] => none
        | cw :: ws' =>
          bif R2walkF (base ^^^ (R2spread49 x0 * d0) ^^^ (R2spread49 x1 * d1)
                            ^^^ (R2spread49 x2 * d2) ^^^ (R2spread49 x3 * d3)
                            ^^^ (R2spread49 x4 * d4) ^^^ (R2spread49 x5 * d5)) 80 cw [] then
            R2e5 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 s4 xs5 ws'
          else none
      else R2e5 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 s4 xs5 ws
    else R2e5 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 s4 xs5 ws

private theorem R2e5_ok (must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 s4 : Nat)
    (xs5 ws ws' : List Nat) (hm : must49 < 2 ^ 49) (hs4 : s4 < 2 ^ 49)
    (h : R2e5 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 s4 xs5 ws = some ws') :
    ∃ ws1, ws = ws1 ++ ws' ∧
      replay ((xs5.map R2spread49).flatMap (fun y =>
        if R2spread49 s4 &&& y == 0 then
          outputs (R2spread49 must49) [] (R2spread49 s4 ||| y)
            ((base ^^^ (R2spread49 x0 * d0) ^^^ (R2spread49 x1 * d1)
                   ^^^ (R2spread49 x2 * d2) ^^^ (R2spread49 x3 * d3)
                   ^^^ (R2spread49 x4 * d4)) ^^^ (y * d5))
        else [])) ws1 = true := by
  induction xs5 generalizing ws with
  | nil =>
    simp only [R2e5] at h
    injection h with he
    exact ⟨[], by rw [he]; rfl, rfl⟩
  | cons x5 xs5 ih =>
    rw [R2e5.eq_def] at h
    dsimp only at h
    rw [R2beq, Nat.land_eq, ← R2spread49_and_zero hs4] at h
    cases hd : (R2spread49 s4 &&& R2spread49 x5 == 0) with
    | false =>
      rw [hd, cond_false] at h
      obtain ⟨ws1, hws, hr⟩ := ih ws h
      exact ⟨ws1, hws, by simpa only [List.map_cons, List.flatMap_cons, hd, Bool.false_eq_true, if_false, List.nil_append] using hr⟩
    | true =>
      rw [hd, cond_true, R2beq, Nat.land_eq, Nat.lor_eq,
        ← R2spread49_and_eq hm, R2spread49_or] at h
      cases hc : ((R2spread49 s4 ||| R2spread49 x5) &&& R2spread49 must49 == R2spread49 must49) with
      | false =>
        rw [hc, cond_false] at h
        obtain ⟨ws1, hws, hr⟩ := ih ws h
        refine ⟨ws1, hws, ?_⟩
        simpa only [List.map_cons, List.flatMap_cons, hd, if_true, outputs, pool, Nat.or_zero,
          hc, Bool.false_eq_true, if_false, List.nil_append] using hr
      | true =>
        rw [hc, cond_true] at h
        cases ws with
        | nil => contradiction
        | cons cw ws0 =>
          dsimp only at h
          rw [R2cond] at h
          cases hw : R2walkF (base ^^^ (R2spread49 x0 * d0) ^^^ (R2spread49 x1 * d1)
                                   ^^^ (R2spread49 x2 * d2) ^^^ (R2spread49 x3 * d3)
                                   ^^^ (R2spread49 x4 * d4) ^^^ (R2spread49 x5 * d5)) 80 cw [] with
          | false => rw [hw, if_neg Bool.false_ne_true] at h; contradiction
          | true =>
            rw [hw, if_pos rfl] at h
            obtain ⟨ws1, hws, hr⟩ := ih ws0 h
            refine ⟨cw :: ws1, by rw [hws]; rfl, ?_⟩
            rw [R2walkF_eq] at hw
            simp only [List.map_cons, List.flatMap_cons, hd, if_true, outputs, pool, Nat.or_zero,
              hc, List.singleton_append, replay, Bool.and_eq_true]
            exact ⟨hw, hr⟩

def R2e4 (must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 s3 p5 : Nat)
    (xs5 : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], ws => some ws
  | x4 :: xs4, ws =>
    bif Nat.beq (Nat.land s3 x4) 0 then
      let s4 := Nat.lor s3 x4
      bif Nat.beq (Nat.land (Nat.lor s4 p5) must49) must49 then
        match R2e5 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 s4 xs5 ws with
        | none => none
        | some ws1 => R2e4 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 s3 p5 xs5 xs4 ws1
      else R2e4 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 s3 p5 xs5 xs4 ws
    else R2e4 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 s3 p5 xs5 xs4 ws

private theorem R2e4_ok (must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 s3 p5 : Nat)
    (xs4 xs5 ws ws' : List Nat)
    (hp5 : R2spread49 p5 = pool [(d5, xs5.map R2spread49)])
    (hm : must49 < 2 ^ 49) (hs3 : s3 < 2 ^ 49) (hxs4 : ∀ x ∈ xs4, x < 2 ^ 49)
    (h : R2e4 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 s3 p5 xs5 xs4 ws = some ws') :
    ∃ ws1, ws = ws1 ++ ws' ∧
      replay ((xs4.map R2spread49).flatMap (fun y =>
        if R2spread49 s3 &&& y == 0 then
          outputs (R2spread49 must49) [(d5, xs5.map R2spread49)] (R2spread49 s3 ||| y)
            ((base ^^^ (R2spread49 x0 * d0) ^^^ (R2spread49 x1 * d1)
                   ^^^ (R2spread49 x2 * d2) ^^^ (R2spread49 x3 * d3)) ^^^ (y * d4))
        else [])) ws1 = true := by
  induction xs4 generalizing ws with
  | nil =>
    simp only [R2e4] at h
    injection h with he
    exact ⟨[], by rw [he]; rfl, rfl⟩
  | cons x4 xs4 ih =>
    have hx := hxs4 x4 List.mem_cons_self
    have ih' := fun w => ih w (fun y hy => hxs4 y (List.mem_cons_of_mem _ hy))
    rw [R2e4] at h
    dsimp only at h
    rw [R2beq, Nat.land_eq, ← R2spread49_and_zero hs3] at h
    cases hd : (R2spread49 s3 &&& R2spread49 x4 == 0) with
    | false =>
      rw [hd, cond_false] at h
      obtain ⟨ws1, hws, hr⟩ := ih' ws h
      exact ⟨ws1, hws, by simpa only [List.map_cons, List.flatMap_cons, hd, Bool.false_eq_true, if_false, List.nil_append] using hr⟩
    | true =>
      have hs4 : s3 ||| x4 < 2 ^ 49 := R2or_lt49 hs3 hx
      rw [hd, cond_true, Nat.lor_eq, R2beq, Nat.land_eq, Nat.lor_eq,
        ← R2spread49_and_eq hm, R2spread49_or, R2spread49_or, hp5] at h
      cases hc : ((R2spread49 s3 ||| R2spread49 x4) ||| pool [(d5, xs5.map R2spread49)]) &&& R2spread49 must49 == R2spread49 must49 with
      | false =>
        rw [hc, cond_false] at h
        obtain ⟨ws1, hws, hr⟩ := ih' ws h
        refine ⟨ws1, hws, ?_⟩
        rw [List.map_cons, List.flatMap_cons, if_pos hd, R2outputs_empty hc, List.nil_append]
        exact hr
      | true =>
        rw [hc, cond_true] at h
        cases he : R2e5 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 x4 (s3 ||| x4) xs5 ws with
        | none => rw [he] at h; contradiction
        | some ws0 =>
          rw [he] at h
          obtain ⟨wa, hwa, hra⟩ := R2e5_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hs4 he
          obtain ⟨wb, hwb, hrb⟩ := ih' ws0 h
          refine ⟨wa ++ wb, by rw [hwa, hwb, List.append_assoc], ?_⟩
          rw [List.map_cons, List.flatMap_cons, if_pos hd, outputs, if_pos hc, ← R2spread49_or]
          exact R2twice hra hrb

def R2e3 (must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 s2 p4 p5 : Nat)
    (xs4 xs5 : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], ws => some ws
  | x3 :: xs3, ws =>
    bif Nat.beq (Nat.land s2 x3) 0 then
      let s3 := Nat.lor s2 x3
      bif Nat.beq (Nat.land (Nat.lor s3 p4) must49) must49 then
        match R2e4 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 s3 p5 xs5 xs4 ws with
        | none => none
        | some ws1 => R2e3 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 s2 p4 p5 xs4 xs5 xs3 ws1
      else R2e3 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 s2 p4 p5 xs4 xs5 xs3 ws
    else R2e3 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 s2 p4 p5 xs4 xs5 xs3 ws

private theorem R2e3_ok (must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 s2 p4 p5 : Nat)
    (xs3 xs4 xs5 ws ws' : List Nat)
    (hp4 : R2spread49 p4 = pool [(d4, xs4.map R2spread49), (d5, xs5.map R2spread49)])
    (hp5 : R2spread49 p5 = pool [(d5, xs5.map R2spread49)])
    (hm : must49 < 2 ^ 49) (hs2 : s2 < 2 ^ 49)
    (hxs3 : ∀ x ∈ xs3, x < 2 ^ 49) (hxs4 : ∀ x ∈ xs4, x < 2 ^ 49)
    (h : R2e3 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 s2 p4 p5 xs4 xs5 xs3 ws = some ws') :
    ∃ ws1, ws = ws1 ++ ws' ∧
      replay ((xs3.map R2spread49).flatMap (fun y =>
        if R2spread49 s2 &&& y == 0 then
          outputs (R2spread49 must49) [(d4, xs4.map R2spread49), (d5, xs5.map R2spread49)] (R2spread49 s2 ||| y)
            ((base ^^^ (R2spread49 x0 * d0) ^^^ (R2spread49 x1 * d1)
                   ^^^ (R2spread49 x2 * d2)) ^^^ (y * d3))
        else [])) ws1 = true := by
  induction xs3 generalizing ws with
  | nil =>
    simp only [R2e3] at h
    injection h with he
    exact ⟨[], by rw [he]; rfl, rfl⟩
  | cons x3 xs3 ih =>
    have hx := hxs3 x3 List.mem_cons_self
    have ih' := fun w => ih w (fun y hy => hxs3 y (List.mem_cons_of_mem _ hy))
    rw [R2e3] at h
    dsimp only at h
    rw [R2beq, Nat.land_eq, ← R2spread49_and_zero hs2] at h
    cases hd : (R2spread49 s2 &&& R2spread49 x3 == 0) with
    | false =>
      rw [hd, cond_false] at h
      obtain ⟨ws1, hws, hr⟩ := ih' ws h
      exact ⟨ws1, hws, by simpa only [List.map_cons, List.flatMap_cons, hd, Bool.false_eq_true, if_false, List.nil_append] using hr⟩
    | true =>
      have hs3 : s2 ||| x3 < 2 ^ 49 := R2or_lt49 hs2 hx
      rw [hd, cond_true, Nat.lor_eq, R2beq, Nat.land_eq, Nat.lor_eq,
        ← R2spread49_and_eq hm, R2spread49_or, R2spread49_or, hp4] at h
      cases hc : ((R2spread49 s2 ||| R2spread49 x3) ||| pool [(d4, xs4.map R2spread49), (d5, xs5.map R2spread49)]) &&& R2spread49 must49 == R2spread49 must49 with
      | false =>
        rw [hc, cond_false] at h
        obtain ⟨ws1, hws, hr⟩ := ih' ws h
        refine ⟨ws1, hws, ?_⟩
        rw [List.map_cons, List.flatMap_cons, if_pos hd, R2outputs_empty hc, List.nil_append]
        exact hr
      | true =>
        rw [hc, cond_true] at h
        cases he : R2e4 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 x3 (s2 ||| x3) p5 xs5 xs4 ws with
        | none => rw [he] at h; contradiction
        | some ws0 =>
          rw [he] at h
          obtain ⟨wa, hwa, hra⟩ := R2e4_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp5 hm hs3 hxs4 he
          obtain ⟨wb, hwb, hrb⟩ := ih' ws0 h
          refine ⟨wa ++ wb, by rw [hwa, hwb, List.append_assoc], ?_⟩
          rw [List.map_cons, List.flatMap_cons, if_pos hd, outputs, if_pos hc, ← R2spread49_or]
          exact R2twice hra hrb

def R2e2 (must49 base d0 d1 d2 d3 d4 d5 x0 x1 s1 p3 p4 p5 : Nat)
    (xs3 xs4 xs5 : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], ws => some ws
  | x2 :: xs2, ws =>
    bif Nat.beq (Nat.land s1 x2) 0 then
      let s2 := Nat.lor s1 x2
      bif Nat.beq (Nat.land (Nat.lor s2 p3) must49) must49 then
        match R2e3 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 s2 p4 p5 xs4 xs5 xs3 ws with
        | none => none
        | some ws1 => R2e2 must49 base d0 d1 d2 d3 d4 d5 x0 x1 s1 p3 p4 p5 xs3 xs4 xs5 xs2 ws1
      else R2e2 must49 base d0 d1 d2 d3 d4 d5 x0 x1 s1 p3 p4 p5 xs3 xs4 xs5 xs2 ws
    else R2e2 must49 base d0 d1 d2 d3 d4 d5 x0 x1 s1 p3 p4 p5 xs3 xs4 xs5 xs2 ws

private theorem R2e2_ok (must49 base d0 d1 d2 d3 d4 d5 x0 x1 s1 p3 p4 p5 : Nat)
    (xs2 xs3 xs4 xs5 ws ws' : List Nat)
    (hp3 : R2spread49 p3 = pool [(d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)])
    (hp4 : R2spread49 p4 = pool [(d4, xs4.map R2spread49), (d5, xs5.map R2spread49)])
    (hp5 : R2spread49 p5 = pool [(d5, xs5.map R2spread49)])
    (hm : must49 < 2 ^ 49) (hs1 : s1 < 2 ^ 49)
    (hxs2 : ∀ x ∈ xs2, x < 2 ^ 49) (hxs3 : ∀ x ∈ xs3, x < 2 ^ 49) (hxs4 : ∀ x ∈ xs4, x < 2 ^ 49)
    (h : R2e2 must49 base d0 d1 d2 d3 d4 d5 x0 x1 s1 p3 p4 p5 xs3 xs4 xs5 xs2 ws = some ws') :
    ∃ ws1, ws = ws1 ++ ws' ∧
      replay ((xs2.map R2spread49).flatMap (fun y =>
        if R2spread49 s1 &&& y == 0 then
          outputs (R2spread49 must49) [(d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)] (R2spread49 s1 ||| y)
            ((base ^^^ (R2spread49 x0 * d0) ^^^ (R2spread49 x1 * d1)) ^^^ (y * d2))
        else [])) ws1 = true := by
  induction xs2 generalizing ws with
  | nil =>
    simp only [R2e2] at h
    injection h with he
    exact ⟨[], by rw [he]; rfl, rfl⟩
  | cons x2 xs2 ih =>
    have hx := hxs2 x2 List.mem_cons_self
    have ih' := fun w => ih w (fun y hy => hxs2 y (List.mem_cons_of_mem _ hy))
    rw [R2e2] at h
    dsimp only at h
    rw [R2beq, Nat.land_eq, ← R2spread49_and_zero hs1] at h
    cases hd : (R2spread49 s1 &&& R2spread49 x2 == 0) with
    | false =>
      rw [hd, cond_false] at h
      obtain ⟨ws1, hws, hr⟩ := ih' ws h
      exact ⟨ws1, hws, by simpa only [List.map_cons, List.flatMap_cons, hd, Bool.false_eq_true, if_false, List.nil_append] using hr⟩
    | true =>
      have hs2 : s1 ||| x2 < 2 ^ 49 := R2or_lt49 hs1 hx
      rw [hd, cond_true, Nat.lor_eq, R2beq, Nat.land_eq, Nat.lor_eq,
        ← R2spread49_and_eq hm, R2spread49_or, R2spread49_or, hp3] at h
      cases hc : ((R2spread49 s1 ||| R2spread49 x2) ||| pool [(d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)]) &&& R2spread49 must49 == R2spread49 must49 with
      | false =>
        rw [hc, cond_false] at h
        obtain ⟨ws1, hws, hr⟩ := ih' ws h
        refine ⟨ws1, hws, ?_⟩
        rw [List.map_cons, List.flatMap_cons, if_pos hd, R2outputs_empty hc, List.nil_append]
        exact hr
      | true =>
        rw [hc, cond_true] at h
        cases he : R2e3 must49 base d0 d1 d2 d3 d4 d5 x0 x1 x2 (s1 ||| x2) p4 p5 xs4 xs5 xs3 ws with
        | none => rw [he] at h; contradiction
        | some ws0 =>
          rw [he] at h
          obtain ⟨wa, hwa, hra⟩ := R2e3_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp4 hp5 hm hs2 hxs3 hxs4 he
          obtain ⟨wb, hwb, hrb⟩ := ih' ws0 h
          refine ⟨wa ++ wb, by rw [hwa, hwb, List.append_assoc], ?_⟩
          rw [List.map_cons, List.flatMap_cons, if_pos hd, outputs, if_pos hc, ← R2spread49_or]
          exact R2twice hra hrb

def R2e1 (must49 base d0 d1 d2 d3 d4 d5 x0 s0 p2 p3 p4 p5 : Nat)
    (xs2 xs3 xs4 xs5 : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], ws => some ws
  | x1 :: xs1, ws =>
    bif Nat.beq (Nat.land s0 x1) 0 then
      let s1 := Nat.lor s0 x1
      bif Nat.beq (Nat.land (Nat.lor s1 p2) must49) must49 then
        match R2e2 must49 base d0 d1 d2 d3 d4 d5 x0 x1 s1 p3 p4 p5 xs3 xs4 xs5 xs2 ws with
        | none => none
        | some ws1 => R2e1 must49 base d0 d1 d2 d3 d4 d5 x0 s0 p2 p3 p4 p5 xs2 xs3 xs4 xs5 xs1 ws1
      else R2e1 must49 base d0 d1 d2 d3 d4 d5 x0 s0 p2 p3 p4 p5 xs2 xs3 xs4 xs5 xs1 ws
    else R2e1 must49 base d0 d1 d2 d3 d4 d5 x0 s0 p2 p3 p4 p5 xs2 xs3 xs4 xs5 xs1 ws

private theorem R2e1_ok (must49 base d0 d1 d2 d3 d4 d5 x0 s0 p2 p3 p4 p5 : Nat)
    (xs1 xs2 xs3 xs4 xs5 ws ws' : List Nat)
    (hp2 : R2spread49 p2 = pool [(d2, xs2.map R2spread49), (d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)])
    (hp3 : R2spread49 p3 = pool [(d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)])
    (hp4 : R2spread49 p4 = pool [(d4, xs4.map R2spread49), (d5, xs5.map R2spread49)])
    (hp5 : R2spread49 p5 = pool [(d5, xs5.map R2spread49)])
    (hm : must49 < 2 ^ 49) (hs0 : s0 < 2 ^ 49)
    (hxs1 : ∀ x ∈ xs1, x < 2 ^ 49) (hxs2 : ∀ x ∈ xs2, x < 2 ^ 49)
    (hxs3 : ∀ x ∈ xs3, x < 2 ^ 49) (hxs4 : ∀ x ∈ xs4, x < 2 ^ 49)
    (h : R2e1 must49 base d0 d1 d2 d3 d4 d5 x0 s0 p2 p3 p4 p5 xs2 xs3 xs4 xs5 xs1 ws = some ws') :
    ∃ ws1, ws = ws1 ++ ws' ∧
      replay ((xs1.map R2spread49).flatMap (fun y =>
        if R2spread49 s0 &&& y == 0 then
          outputs (R2spread49 must49) [(d2, xs2.map R2spread49), (d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)] (R2spread49 s0 ||| y)
            ((base ^^^ (R2spread49 x0 * d0)) ^^^ (y * d1))
        else [])) ws1 = true := by
  induction xs1 generalizing ws with
  | nil =>
    simp only [R2e1] at h
    injection h with he
    exact ⟨[], by rw [he]; rfl, rfl⟩
  | cons x1 xs1 ih =>
    have hx := hxs1 x1 List.mem_cons_self
    have ih' := fun w => ih w (fun y hy => hxs1 y (List.mem_cons_of_mem _ hy))
    rw [R2e1] at h
    dsimp only at h
    rw [R2beq, Nat.land_eq, ← R2spread49_and_zero hs0] at h
    cases hd : (R2spread49 s0 &&& R2spread49 x1 == 0) with
    | false =>
      rw [hd, cond_false] at h
      obtain ⟨ws1, hws, hr⟩ := ih' ws h
      exact ⟨ws1, hws, by simpa only [List.map_cons, List.flatMap_cons, hd, Bool.false_eq_true, if_false, List.nil_append] using hr⟩
    | true =>
      have hs1 : s0 ||| x1 < 2 ^ 49 := R2or_lt49 hs0 hx
      rw [hd, cond_true, Nat.lor_eq, R2beq, Nat.land_eq, Nat.lor_eq,
        ← R2spread49_and_eq hm, R2spread49_or, R2spread49_or, hp2] at h
      cases hc : ((R2spread49 s0 ||| R2spread49 x1) ||| pool [(d2, xs2.map R2spread49), (d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)]) &&& R2spread49 must49 == R2spread49 must49 with
      | false =>
        rw [hc, cond_false] at h
        obtain ⟨ws1, hws, hr⟩ := ih' ws h
        refine ⟨ws1, hws, ?_⟩
        rw [List.map_cons, List.flatMap_cons, if_pos hd, R2outputs_empty hc, List.nil_append]
        exact hr
      | true =>
        rw [hc, cond_true] at h
        cases he : R2e2 must49 base d0 d1 d2 d3 d4 d5 x0 x1 (s0 ||| x1) p3 p4 p5 xs3 xs4 xs5 xs2 ws with
        | none => rw [he] at h; contradiction
        | some ws0 =>
          rw [he] at h
          obtain ⟨wa, hwa, hra⟩ := R2e2_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp3 hp4 hp5 hm hs1 hxs2 hxs3 hxs4 he
          obtain ⟨wb, hwb, hrb⟩ := ih' ws0 h
          refine ⟨wa ++ wb, by rw [hwa, hwb, List.append_assoc], ?_⟩
          rw [List.map_cons, List.flatMap_cons, if_pos hd, outputs, if_pos hc, ← R2spread49_or]
          exact R2twice hra hrb

def R2e0 (must49 base d0 d1 d2 d3 d4 d5 p1 p2 p3 p4 p5 : Nat)
    (xs1 xs2 xs3 xs4 xs5 : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], ws => some ws
  | x0 :: xs0, ws =>
    bif Nat.beq (Nat.land (Nat.lor x0 p1) must49) must49 then
      match R2e1 must49 base d0 d1 d2 d3 d4 d5 x0 x0 p2 p3 p4 p5 xs2 xs3 xs4 xs5 xs1 ws with
      | none => none
      | some ws1 => R2e0 must49 base d0 d1 d2 d3 d4 d5 p1 p2 p3 p4 p5 xs1 xs2 xs3 xs4 xs5 xs0 ws1
    else R2e0 must49 base d0 d1 d2 d3 d4 d5 p1 p2 p3 p4 p5 xs1 xs2 xs3 xs4 xs5 xs0 ws

private theorem R2e0_ok (must49 base d0 d1 d2 d3 d4 d5 p1 p2 p3 p4 p5 : Nat)
    (xs0 xs1 xs2 xs3 xs4 xs5 ws ws' : List Nat)
    (hp1 : R2spread49 p1 = pool [(d1, xs1.map R2spread49), (d2, xs2.map R2spread49), (d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)])
    (hp2 : R2spread49 p2 = pool [(d2, xs2.map R2spread49), (d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)])
    (hp3 : R2spread49 p3 = pool [(d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)])
    (hp4 : R2spread49 p4 = pool [(d4, xs4.map R2spread49), (d5, xs5.map R2spread49)])
    (hp5 : R2spread49 p5 = pool [(d5, xs5.map R2spread49)])
    (hm : must49 < 2 ^ 49)
    (hxs0 : ∀ x ∈ xs0, x < 2 ^ 49) (hxs1 : ∀ x ∈ xs1, x < 2 ^ 49)
    (hxs2 : ∀ x ∈ xs2, x < 2 ^ 49) (hxs3 : ∀ x ∈ xs3, x < 2 ^ 49)
    (hxs4 : ∀ x ∈ xs4, x < 2 ^ 49)
    (h : R2e0 must49 base d0 d1 d2 d3 d4 d5 p1 p2 p3 p4 p5 xs1 xs2 xs3 xs4 xs5 xs0 ws = some ws') :
    ∃ ws1, ws = ws1 ++ ws' ∧
      replay ((xs0.map R2spread49).flatMap (fun y =>
        if R2spread49 0 &&& y == 0 then
          outputs (R2spread49 must49) [(d1, xs1.map R2spread49), (d2, xs2.map R2spread49), (d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)] (R2spread49 0 ||| y)
            (base ^^^ (y * d0))
        else [])) ws1 = true := by
  induction xs0 generalizing ws with
  | nil =>
    simp only [R2e0] at h
    injection h with he
    exact ⟨[], by rw [he]; rfl, rfl⟩
  | cons x0 xs0 ih =>
    have hx := hxs0 x0 List.mem_cons_self
    have ih' := fun w => ih w (fun y hy => hxs0 y (List.mem_cons_of_mem _ hy))
    rw [R2e0] at h
    rw [R2beq, Nat.land_eq, Nat.lor_eq, ← R2spread49_and_eq hm, R2spread49_or, hp1] at h
    cases hc : (R2spread49 x0 ||| pool [(d1, xs1.map R2spread49), (d2, xs2.map R2spread49), (d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)]) &&& R2spread49 must49 == R2spread49 must49 with
    | false =>
      rw [hc, cond_false] at h
      obtain ⟨ws1, hws, hr⟩ := ih' ws h
      refine ⟨ws1, hws, ?_⟩
      rw [List.map_cons, List.flatMap_cons, R2spread49_zero, Nat.zero_and, Nat.zero_or,
        if_pos (beq_self_eq_true 0), R2outputs_empty hc, List.nil_append]
      exact hr
    | true =>
      rw [hc, cond_true] at h
      cases he : R2e1 must49 base d0 d1 d2 d3 d4 d5 x0 x0 p2 p3 p4 p5 xs2 xs3 xs4 xs5 xs1 ws with
      | none => rw [he] at h; contradiction
      | some ws0 =>
        rw [he] at h
        obtain ⟨wa, hwa, hra⟩ := R2e1_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 hp3 hp4 hp5 hm hx hxs1 hxs2 hxs3 hxs4 he
        obtain ⟨wb, hwb, hrb⟩ := ih' ws0 h
        refine ⟨wa ++ wb, by rw [hwa, hwb, List.append_assoc], ?_⟩
        rw [List.map_cons, List.flatMap_cons, R2spread49_zero, Nat.zero_and, Nat.zero_or,
          if_pos (beq_self_eq_true 0), outputs, if_pos hc]
        exact R2twice hra hrb

def R2eatF6 (must49 base d0 d1 d2 d3 d4 d5 : Nat)
    (xs0 xs1 xs2 xs3 xs4 xs5 : List Nat) (p0 p1 p2 p3 p4 p5 : Nat) (ws : List Nat) : Option (List Nat) :=
  bif Nat.beq (Nat.land p0 must49) must49 then
    R2e0 must49 base d0 d1 d2 d3 d4 d5 p1 p2 p3 p4 p5 xs1 xs2 xs3 xs4 xs5 xs0 ws
  else some ws

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem R2eatF6_ok (must49 base d0 d1 d2 d3 d4 d5 : Nat)
    (xs0 xs1 xs2 xs3 xs4 xs5 : List Nat) (ws ws' : List Nat)
    (hm : must49 < 2 ^ 49)
    (h0 : ∀ x ∈ xs0, x < 2 ^ 49) (h1 : ∀ x ∈ xs1, x < 2 ^ 49)
    (h2 : ∀ x ∈ xs2, x < 2 ^ 49) (h3 : ∀ x ∈ xs3, x < 2 ^ 49)
    (h4 : ∀ x ∈ xs4, x < 2 ^ 49) :
    let p5 := R2union49 xs5
    let p4 := R2union49 xs4 ||| p5
    let p3 := R2union49 xs3 ||| p4
    let p2 := R2union49 xs2 ||| p3
    let p1 := R2union49 xs1 ||| p2
    let p0 := R2union49 xs0 ||| p1
    R2eatF6 must49 base d0 d1 d2 d3 d4 d5 xs0 xs1 xs2 xs3 xs4 xs5 p0 p1 p2 p3 p4 p5 ws = some ws' →
    ∃ ws1, ws = ws1 ++ ws' ∧
      replay (outputs (R2spread49 must49)
        [(d0, xs0.map R2spread49), (d1, xs1.map R2spread49), (d2, xs2.map R2spread49),
         (d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)]
        0 base) ws1 = true := by
  dsimp only
  intro h
  unfold R2eatF6 at h
  have hp5 : R2spread49 (R2union49 xs5) = pool [(d5, xs5.map R2spread49)] := by
    simp [pool, R2spread49_union49]
  have hp4 : R2spread49 (R2union49 xs4 ||| R2union49 xs5) =
      pool [(d4, xs4.map R2spread49), (d5, xs5.map R2spread49)] := by
    rw [R2spread49_or, R2spread49_union49, hp5]; rfl
  have hp3 : R2spread49 (R2union49 xs3 ||| (R2union49 xs4 ||| R2union49 xs5)) =
      pool [(d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)] := by
    rw [R2spread49_or, R2spread49_union49, hp4]; rfl
  have hp2 : R2spread49 (R2union49 xs2 ||| (R2union49 xs3 ||| (R2union49 xs4 ||| R2union49 xs5))) =
      pool [(d2, xs2.map R2spread49), (d3, xs3.map R2spread49), (d4, xs4.map R2spread49),
            (d5, xs5.map R2spread49)] := by
    rw [R2spread49_or, R2spread49_union49, hp3]; rfl
  have hp1 : R2spread49 (R2union49 xs1 ||| (R2union49 xs2 ||| (R2union49 xs3 ||| (R2union49 xs4 ||| R2union49 xs5)))) =
      pool [(d1, xs1.map R2spread49), (d2, xs2.map R2spread49), (d3, xs3.map R2spread49),
            (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)] := by
    rw [R2spread49_or, R2spread49_union49, hp2]; rfl
  have hp0 : R2spread49 (R2union49 xs0 ||| (R2union49 xs1 ||| (R2union49 xs2 ||| (R2union49 xs3 ||| (R2union49 xs4 ||| R2union49 xs5))))) =
      pool [(d0, xs0.map R2spread49), (d1, xs1.map R2spread49), (d2, xs2.map R2spread49),
            (d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)] := by
    rw [R2spread49_or, R2spread49_union49, hp1]; rfl
  rw [R2beq, Nat.land_eq, ← R2spread49_and_eq hm, hp0] at h
  cases hc : (pool [(d0, xs0.map R2spread49), (d1, xs1.map R2spread49), (d2, xs2.map R2spread49),
                    (d3, xs3.map R2spread49), (d4, xs4.map R2spread49), (d5, xs5.map R2spread49)] &&&
              R2spread49 must49 == R2spread49 must49) with
  | false =>
    rw [hc, cond_false] at h
    injection h with he
    exact ⟨[], by rw [he]; rfl, by rw [R2outputs_empty (by simpa only [Nat.zero_or] using hc)]; rfl⟩
  | true =>
    rw [hc, cond_true] at h
    obtain ⟨ws1, hws, hr⟩ := R2e0_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp2 hp3 hp4 hp5 hm h0 h1 h2 h3 h4 h
    refine ⟨ws1, hws, ?_⟩
    rw [outputs, if_pos (by simpa only [Nat.zero_or] using hc)]
    exact hr

def R2menusF (n : Nat) : Nat → Nat → List Menu
  | 0, _ => []
  | k+1, m =>
    bif Nat.beq m 0 then []
    else
      let d := m % 8
      let j := 7 - d
      (8*d, (R2dedup49 (R2visit49 n (R2ownPack n) j 6 0 (flag j) 0 0 [])).map R2spread49) ::
        R2menusF n k (m >>> 3)

def R2samplesF : List Nat → Nat → List Batch
  | [], _ => []
  | n::ns, m =>
    let w := m % 262144
    (R2baseF n (R2uniqMask n), (if w == 0 then 0 else R2spread49 (R2must49 n)), R2menusF n 6 w) ::
      R2samplesF ns (m >>> 18)

def R2fastGo : List Nat → Nat → List Nat → Bool
  | [], _, ws => ws.isEmpty
  | n :: rest, m, ws =>
    let w := m % 262144
    bif Nat.beq w 0 then
      match ws with
      | [] => false
      | cw :: ws' =>
        R2walkF (R2baseF n (R2uniqMask n)) 80 cw [] && R2fastGo rest (m >>> 18) ws'
    else
      bif R2colsOk n then
        let d0 := w % 8; let j0 := 7 - d0; let w1 := w >>> 3
        let d1 := w1 % 8; let j1 := 7 - d1; let w2 := w1 >>> 3
        let d2 := w2 % 8; let j2 := 7 - d2; let w3 := w2 >>> 3
        let d3 := w3 % 8; let j3 := 7 - d3; let w4 := w3 >>> 3
        let d4 := w4 % 8; let j4 := 7 - d4; let w5 := w4 >>> 3
        let d5 := w5 % 8; let j5 := 7 - d5; let w6 := w5 >>> 3
        let u1 := flag j0
        let u2 := Nat.lor u1 (flag j1)
        let u3 := Nat.lor u2 (flag j2)
        let u4 := Nat.lor u3 (flag j3)
        let u5 := Nat.lor u4 (flag j4)
        bif Nat.beq w6 0 && Nat.ble j0 5 && Nat.ble j1 5 && Nat.ble j2 5 &&
            Nat.ble j3 5 && Nat.ble j4 5 && Nat.ble j5 5 &&
            Nat.beq (Nat.land u1 (flag j1)) 0 &&
            Nat.beq (Nat.land u2 (flag j2)) 0 &&
            Nat.beq (Nat.land u3 (flag j3)) 0 &&
            Nat.beq (Nat.land u4 (flag j4)) 0 &&
            Nat.beq (Nat.land u5 (flag j5)) 0 &&
            Nat.beq (Nat.lor u5 (flag j5)) 63 then
          let op := R2ownPack n
          let must49 := R2must49 n
          let b := R2baseF n (R2uniqMask n)
          let xs0 := R2dedup49 (R2visit49 n op j0 6 0 (flag j0) 0 0 [])
          let xs1 := R2dedup49 (R2visit49 n op j1 6 0 (flag j1) 0 0 [])
          let xs2 := R2dedup49 (R2visit49 n op j2 6 0 (flag j2) 0 0 [])
          let xs3 := R2dedup49 (R2visit49 n op j3 6 0 (flag j3) 0 0 [])
          let xs4 := R2dedup49 (R2visit49 n op j4 6 0 (flag j4) 0 0 [])
          let xs5 := R2dedup49 (R2visit49 n op j5 6 0 (flag j5) 0 0 [])
          bif xs0.isEmpty || xs1.isEmpty || xs2.isEmpty || xs3.isEmpty || xs4.isEmpty || xs5.isEmpty then false
          else
            let p5 := R2union49 xs5
            let p4 := R2union49 xs4 ||| p5
            let p3 := R2union49 xs3 ||| p4
            let p2 := R2union49 xs2 ||| p3
            let p1 := R2union49 xs1 ||| p2
            let p0 := R2union49 xs0 ||| p1
            match R2eatF6 must49 b (8*d0) (8*d1) (8*d2) (8*d3) (8*d4) (8*d5)
                        xs0 xs1 xs2 xs3 xs4 xs5 p0 p1 p2 p3 p4 p5 ws with
            | none => false
            | some ws' => R2fastGo rest (m >>> 18) ws'
        else false
      else false

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
private theorem R2fastGo_ok (ns : List Nat) (m : Nat) (ws : List Nat)
    (h : R2fastGo ns m ws = true) : R2good ns (R2samplesF ns m, ws) := by
  induction ns generalizing m ws with
  | nil =>
    rw [R2fastGo] at h
    have hw : ws = [] := List.isEmpty_iff.mp h
    subst hw
    exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    rw [R2fastGo.eq_def] at h
    dsimp only at h
    cases hw0 : Nat.beq (m % 262144) 0 with
    | true =>
      rw [hw0, cond_true] at h
      cases ws with
      | nil => contradiction
      | cons cw ws' =>
        rw [Bool.and_eq_true] at h
        obtain ⟨hz, hrep⟩ := ih (m >>> 18) ws' h.2
        have hweq : m % 262144 = 0 := Nat.beq_eq.mp hw0
        have hb_ok : every (fun e => primary n (R2baseF n (R2uniqMask n)) e && mandatory n 0 e) 49 = true := by
          rw [R2baseF_eq]
          exact R2every_ok n 0 49 (by decide)
        constructor
        · rw [R2samplesF, Cat.Fast.zip, Cat.Fast.valid]
          simp only [hweq, beq_self_eq_true, show Nat.beq 0 0 = true from rfl,
            if_true, R2menusF, cond_true, Cat.Fast.menus, Nat.zero_shiftRight,
            hb_ok, Bool.and_true, Bool.true_or, hz]
        · rw [R2samplesF, verify, List.flatMap_cons]
          simp only [hweq, beq_self_eq_true, show Nat.beq 0 0 = true from rfl,
            if_true, R2menusF, cond_true, collect, outputs, Nat.zero_and,
            List.singleton_append, replay, Bool.and_eq_true]
          exact ⟨by have h1 := h.1; rwa [R2walkF_eq] at h1, hrep⟩
    | false =>
      rw [hw0, cond_false] at h
      cases hck : R2colsOk n with
      | false => rw [hck, cond_false] at h; contradiction
      | true =>
        rw [hck, cond_true] at h
        have hcol : ∀ h0 i0, h0 < 6 → i0 < 7 → col n h0 i0 < 7 :=
          fun _ _ hh hi => R2colsOk_spec hck hh hi
        let w := m % 262144
        let d0 := w % 8; let j0 := 7 - d0; let w1 := w >>> 3
        let d1 := w1 % 8; let j1 := 7 - d1; let w2 := w1 >>> 3
        let d2 := w2 % 8; let j2 := 7 - d2; let w3 := w2 >>> 3
        let d3 := w3 % 8; let j3 := 7 - d3; let w4 := w3 >>> 3
        let d4 := w4 % 8; let j4 := 7 - d4; let w5 := w4 >>> 3
        let d5 := w5 % 8; let j5 := 7 - d5; let w6 := w5 >>> 3
        let u1 := flag j0
        let u2 := Nat.lor u1 (flag j1)
        let u3 := Nat.lor u2 (flag j2)
        let u4 := Nat.lor u3 (flag j3)
        let u5 := Nat.lor u4 (flag j4)
        cases hg : (Nat.beq w6 0 && Nat.ble j0 5 && Nat.ble j1 5 && Nat.ble j2 5 &&
            Nat.ble j3 5 && Nat.ble j4 5 && Nat.ble j5 5 &&
            Nat.beq (Nat.land u1 (flag j1)) 0 &&
            Nat.beq (Nat.land u2 (flag j2)) 0 &&
            Nat.beq (Nat.land u3 (flag j3)) 0 &&
            Nat.beq (Nat.land u4 (flag j4)) 0 &&
            Nat.beq (Nat.land u5 (flag j5)) 0 &&
            Nat.beq (Nat.lor u5 (flag j5)) 63) with
        | false =>
          rw [hg, cond_false] at h; contradiction
        | true =>
          rw [hg, cond_true] at h
          simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hg
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw6, hj0⟩, hj1⟩, hj2⟩, hj3⟩, hj4⟩, hj5⟩, hu1⟩, hu2⟩, hu3⟩, hu4⟩, hu5⟩, hfull⟩ := hg
          have hw_nz : w ≠ 0 := fun hz => by
            have := Nat.beq_eq.mpr hz; rw [hw0] at this; contradiction
          have hw1_nz : w1 ≠ 0 := fun hz => by
            have : j1 = 7 := by simp only [j1, d1, hz]
            omega
          have hw2_nz : w2 ≠ 0 := fun hz => by
            have : j2 = 7 := by simp only [j2, d2, hz]
            omega
          have hw3_nz : w3 ≠ 0 := fun hz => by
            have : j3 = 7 := by simp only [j3, d3, hz]
            omega
          have hw4_nz : w4 ≠ 0 := fun hz => by
            have : j4 = 7 := by simp only [j4, d4, hz]
            omega
          have hw5_nz : w5 ≠ 0 := fun hz => by
            have : j5 = 7 := by simp only [j5, d5, hz]
            omega
          have hd0 : 8 * d0 / 8 = d0 := Nat.mul_div_cancel_left _ (by decide : 0 < 8)
          have hd1 : 8 * d1 / 8 = d1 := Nat.mul_div_cancel_left _ (by decide : 0 < 8)
          have hd2 : 8 * d2 / 8 = d2 := Nat.mul_div_cancel_left _ (by decide : 0 < 8)
          have hd3 : 8 * d3 / 8 = d3 := Nat.mul_div_cancel_left _ (by decide : 0 < 8)
          have hd4 : 8 * d4 / 8 = d4 := Nat.mul_div_cancel_left _ (by decide : 0 < 8)
          have hd5 : 8 * d5 / 8 = d5 := Nat.mul_div_cancel_left _ (by decide : 0 < 8)
          have hd0e : 8 * d0 = 8 * (7 - j0) := by simp only [j0, d0]; omega
          have hd1e : 8 * d1 = 8 * (7 - j1) := by simp only [j1, d1]; omega
          have hd2e : 8 * d2 = 8 * (7 - j2) := by simp only [j2, d2]; omega
          have hd3e : 8 * d3 = 8 * (7 - j3) := by simp only [j3, d3]; omega
          have hd4e : 8 * d4 = 8 * (7 - j4) := by simp only [j4, d4]; omega
          have hd5e : 8 * d5 = 8 * (7 - j5) := by simp only [j5, d5]; omega
          let op := R2ownPack n
          let must49 := R2must49 n
          let b := R2baseF n (R2uniqMask n)
          let xs0 := R2dedup49 (R2visit49 n op j0 6 0 (flag j0) 0 0 [])
          let xs1 := R2dedup49 (R2visit49 n op j1 6 0 (flag j1) 0 0 [])
          let xs2 := R2dedup49 (R2visit49 n op j2 6 0 (flag j2) 0 0 [])
          let xs3 := R2dedup49 (R2visit49 n op j3 6 0 (flag j3) 0 0 [])
          let xs4 := R2dedup49 (R2visit49 n op j4 6 0 (flag j4) 0 0 [])
          let xs5 := R2dedup49 (R2visit49 n op j5 6 0 (flag j5) 0 0 [])
          cases hemp : (xs0.isEmpty || xs1.isEmpty || xs2.isEmpty || xs3.isEmpty || xs4.isEmpty || xs5.isEmpty) with
          | true => rw [hemp, cond_true] at h; contradiction
          | false =>
            rw [hemp, cond_false] at h
            have hlt_xs (j : Nat) : ∀ y ∈ R2dedup49 (R2visit49 n op j 6 0 (flag j) 0 0 []), y < 2 ^ 49 :=
              R2dedup49_lt (R2visit49_lt n op j 6 0 (flag j) 0 0 [] (Nat.le_refl _) hcol (by decide) (by simp))
            have hvis (j : Nat) : Cat.Fast.visit n j
                ((R2dedup49 (R2visit49 n op j 6 0 (flag j) 0 0 [])).map R2spread49) 6 0 (flag j) 0 0 = true := by
              have := (R2visit49_ok n j 6 0 (flag j) 0 0 [] _ (Nat.le_refl _) hcol
                (fun _ ht => R2mem_dedup49 ht)).1
              rwa [R2spread49_zero] at this
            have hm_eq : R2menusF n 6 w =
                [(8*d0, xs0.map R2spread49), (8*d1, xs1.map R2spread49),
                 (8*d2, xs2.map R2spread49), (8*d3, xs3.map R2spread49),
                 (8*d4, xs4.map R2spread49), (8*d5, xs5.map R2spread49)] := by
              have bnz (x : Nat) (hx : x ≠ 0) : Nat.beq x 0 = false := by
                cases hq : Nat.beq x 0 with
                | false => rfl
                | true => exact (hx (Nat.beq_eq.mp hq)).elim
              unfold R2menusF
              rw [bnz w hw_nz, cond_false]
              unfold R2menusF
              rw [bnz w1 hw1_nz, cond_false]
              unfold R2menusF
              rw [bnz w2 hw2_nz, cond_false]
              unfold R2menusF
              rw [bnz w3 hw3_nz, cond_false]
              unfold R2menusF
              rw [bnz w4 hw4_nz, cond_false]
              unfold R2menusF
              rw [bnz w5 hw5_nz, cond_false]
              rfl
            cases heat : R2eatF6 must49 b (8*d0) (8*d1) (8*d2) (8*d3) (8*d4) (8*d5) xs0 xs1 xs2 xs3 xs4 xs5
                  (R2union49 xs0 ||| (R2union49 xs1 ||| (R2union49 xs2 ||| (R2union49 xs3 ||| (R2union49 xs4 ||| R2union49 xs5)))))
                  (R2union49 xs1 ||| (R2union49 xs2 ||| (R2union49 xs3 ||| (R2union49 xs4 ||| R2union49 xs5))))
                  (R2union49 xs2 ||| (R2union49 xs3 ||| (R2union49 xs4 ||| R2union49 xs5)))
                  (R2union49 xs3 ||| (R2union49 xs4 ||| R2union49 xs5))
                  (R2union49 xs4 ||| R2union49 xs5)
                  (R2union49 xs5) ws with
            | none => rw [heat] at h; contradiction
            | some ws' =>
              rw [heat] at h
              obtain ⟨ws1, hws, hrep1⟩ := R2eatF6_ok must49 b (8*d0) (8*d1) (8*d2) (8*d3) (8*d4) (8*d5)
                xs0 xs1 xs2 xs3 xs4 xs5 ws ws' (R2must49_lt n)
                (hlt_xs j0) (hlt_xs j1) (hlt_xs j2) (hlt_xs j3) (hlt_xs j4) heat
              obtain ⟨hz, hrep2⟩ := ih (m >>> 18) ws' h
              have hb_ok : every (fun e => primary n b e && mandatory n (R2spread49 must49) e) 49 = true := by
                change every (fun e => primary n (R2baseF n (R2uniqMask n)) e && mandatory n (R2spread49 (R2must49 n)) e) 49 = true
                rw [R2baseF_eq, R2must49_eq]
                exact R2every_ok n 1 49 (by decide)
              have hbound : R2spread49 must49 >>> 343 = 0 := by
                rw [Nat.shiftRight_eq_div_pow]
                apply Nat.div_eq_of_lt
                apply Nat.lt_pow_two_of_testBit
                intro k hk
                rw [R2spread49_bit, decide_eq_false (by omega), Bool.false_and]
              have hmenus_ok : Cat.Fast.menus n (R2spread49 must49) (R2menusF n 6 w) 0 = true := by
                rw [hm_eq]
                simp only [Cat.Fast.menus, hd0, hd1, hd2, hd3, hd4, hd5]
                simp only [show 7 - d0 = j0 from rfl, show 7 - d1 = j1 from rfl,
                  show 7 - d2 = j2 from rfl, show 7 - d3 = j3 from rfl,
                  show 7 - d4 = j4 from rfl, show 7 - d5 = j5 from rfl,
                  hd0e, hd1e, hd2e, hd3e, hd4e, hd5e,
                  show j0 < 6 by omega, show j1 < 6 by omega, show j2 < 6 by omega,
                  show j3 < 6 by omega, show j4 < 6 by omega, show j5 < 6 by omega,
                  show Cat.Fast.visit n j0 (xs0.map R2spread49) 6 0 (flag j0) 0 0 = true from hvis j0,
                  show Cat.Fast.visit n j1 (xs1.map R2spread49) 6 0 (flag j1) 0 0 = true from hvis j1,
                  show Cat.Fast.visit n j2 (xs2.map R2spread49) 6 0 (flag j2) 0 0 = true from hvis j2,
                  show Cat.Fast.visit n j3 (xs3.map R2spread49) 6 0 (flag j3) 0 0 = true from hvis j3,
                  show Cat.Fast.visit n j4 (xs4.map R2spread49) 6 0 (flag j4) 0 0 = true from hvis j4,
                  show Cat.Fast.visit n j5 (xs5.map R2spread49) 6 0 (flag j5) 0 0 = true from hvis j5,
                  Nat.zero_and, Nat.zero_or,
                  show (flag j0 &&& flag j1) = 0 from by rw [← Nat.land_eq]; exact hu1,
                  show ((flag j0 ||| flag j1) &&& flag j2) = 0 from by rw [← Nat.lor_eq, ← Nat.land_eq]; exact hu2,
                  show (((flag j0 ||| flag j1) ||| flag j2) &&& flag j3) = 0 from by simp only [← Nat.lor_eq, ← Nat.land_eq]; exact hu3,
                  show ((((flag j0 ||| flag j1) ||| flag j2) ||| flag j3) &&& flag j4) = 0 from by simp only [← Nat.lor_eq, ← Nat.land_eq]; exact hu4,
                  show (((((flag j0 ||| flag j1) ||| flag j2) ||| flag j3) ||| flag j4) &&& flag j5) = 0 from by simp only [← Nat.lor_eq, ← Nat.land_eq]; exact hu5,
                  show (((((flag j0 ||| flag j1) ||| flag j2) ||| flag j3) ||| flag j4) ||| flag j5) = 63 from by simp only [← Nat.lor_eq]; exact hfull,
                  beq_self_eq_true, decide_true, Bool.and_true, Bool.or_true]
              have hw_beq : (m % 262144 == 0) = false := by rw [← R2beq]; exact hw0
              constructor
              · rw [R2samplesF, Cat.Fast.zip, Cat.Fast.valid]
                simp only [hw_beq, Bool.false_eq_true, if_false, Bool.and_eq_true, hz, and_true]
                exact ⟨⟨hmenus_ok, beq_iff_eq.mpr hbound⟩, hb_ok⟩
              · rw [R2samplesF, verify, List.flatMap_cons, hws]
                simp only [hw_beq, Bool.false_eq_true, if_false, collect]
                have hm_eq' : R2menusF n 6 (m % 262144) =
                    [(8*d0, xs0.map R2spread49), (8*d1, xs1.map R2spread49),
                     (8*d2, xs2.map R2spread49), (8*d3, xs3.map R2spread49),
                     (8*d4, xs4.map R2spread49), (8*d5, xs5.map R2spread49)] := hm_eq
                rw [hm_eq']
                exact R2twice hrep1 hrep2

def R2proofF (ns : List Nat) (m k a : Nat) := (R2samplesF ns m, R2cert k a)

def R2knode (ks : List Nat) (m k a : Nat) := (ks, R2proofF (ks.map fromKey) m k a)

def R2klink (p q : List Nat × List Batch × List Nat) :=
  (p.1 ++ q.1, R2join p.2 q.2)

def R2kok (p : List Nat × List Batch × List Nat) := R2good (p.1.map fromKey) p.2

theorem R2knode_fast (ks : List Nat) (m k a : Nat)
    (h : R2fastGo (ks.map fromKey) m (R2cert k a) = true) :
    R2kok (R2knode ks m k a) := R2fastGo_ok _ _ _ h

theorem R2klink_ok {p q : List Nat × List Batch × List Nat}
    (a : R2kok p) (b : R2kok q) : R2kok (R2klink p q) := by
  constructor
  · change Cat.Fast.zip ((p.1 ++ q.1).map fromKey) (p.2.1 ++ q.2.1) = true
    rw [List.map_append]
    exact Cat.Fast.append a.1 b.1
  · simp only [verify, R2klink, R2join, List.flatMap_append]
    exact R2twice a.2 b.2

theorem R2kgroup (rs : List Nat) {p : List Nat × List Batch × List Nat}
    (a : R2kok p) (h : (rs == p.1) = true) : R2good (rs.map fromKey) p.2 := by
  rw [beq_iff_eq] at h
  rw [h]
  exact a

def r2p544_s1 := R2knode (rawKeys 2 0x743ea4c1b5) 0xba27ef51e 60 0x29b94dca6e53729b94dca6e3d91b98f64a6e5371ec8dcc7b23cb1ec8f2c6e63cb1e60c806403cc1728b947983201e61afcd7e3cc1900c807983f21f90f306403cc35c9ae4d726b935c9ae4d721a30d18f3117a8bd1e60b945ca3cc06a8f3117a8bd
def r2p545_s0 := R2knode (rawKeys 8 0x1d0e395089074448541f31d0f99507d0743e8541f5) 0xd627eef1abbc6b4a9fd2a7fe4e5f9396e89f 20 0x24e9d710ae49d4120b5c8c8464232119093a81524e9cd04cc2d723211908c8464
def r2p545_s1 := R2knode (rawKeys 7 0x15072474392541c51d0e29507187438c541c7) 0x14bbb52eefe4e5f93974a9fd2a7f589f 32 0x4a8254126093083841c126093083841d2468dd04a9d0812a03e0499cc412a139049964820e107083841c6ce76804a992412a9c0
def r2p545 := R2klink (r2p545_s0) (r2p545_s1)
def r2block2154 := R2klink (r2p544_s1) (r2p545)
def sample2154 := r2block2154.2.1
def cert2154 := r2block2154.2.2
def r2p546_s0 := R2knode (rawKeys 4 0x2a0f80e87c0a83e23a1f1) 0xd7b8b5ee2eaccfab33 12 0x1b08d8406403222f86786c236101900c871019e
def r2p546_s1 := R2knode (rawKeys 6 0xa83da3a1ed2a0f70e87b8a83de3a1ef) 0x9d57a755e9f2ae7cabbbb8aeee2 18 0x7703b81dc0ee07703b801900c89944ca08884440640322651328222111
def r2p546 := R2klink (r2p546_s0) (r2p546_s1)
def r2p547 := R2knode (rawKeys 1 0x3a1ec) 0x35ee2 113 0x64b325992cc9664b325992cc9664b325992cc9664b32586303183b80c606307703b8325992cc9664b325992cc9664b325992cc9664b325992cc963b81dc0ee07703b81dc0ee07703b81dc126c77049b1dc0ee07703b81dc0ee077049124d924493664b0c68ee07703b83249924c92649325992cc9664b325992cc966493249924c9664b325992cc9664b325992cc9664b325992cc9664b1dc0ee07703b8325992cc9664b325992cc9664b325992cc963b80c70ee031c3b8
def r2block2155 := R2klink (r2p546) (r2p547)
def sample2155 := r2block2155.2.1
def cert2155 := r2block2155.2.2
def r2p548 := R2knode (rawKeys 1 0x541ec) 0x35ee2 113 0x18e0cf067831c19f0cf8bb85dc18e0cf0678a3e51f17706303183b80c606307703b80c7067833c19e0c7067c33e19f28f947c5dc18e0cf067833c3b81dc0ee07703b81dc0ee07703b81dc126c77049b1dc0ee07703b81dc0ee07703b824d8ee09363b80c68ee07703b81dc06307703b828f947c5dc18d1dc0ee077018c1dc0ee0a3e51f177063833c19e0cf063833e19f0cf947ca3e2ee1dc0ee07703b805d82ec1760bb05d82ec3aa1d505d82ec1763b80c70ee031c3b8
def r2p549 := R2knode (rawKeys 1 0x3a1eb) 0x1c577 103 0x7f822251405400b022251401607583ac1d60eb192cc9664b0eb07591da8ed44022003ac1d60eb0758c9664b325992cc9664b08809001a879a06a1cf08b03050161924a3e51f324830c1860c3325992cc9664b2c20444a281fe0160444a2802c0eb07583ac1d6325992cc9664b088090016e02405b8d8c8b0305016147ca3e79a3cd1588c9664b181844460a3031398444efc273181845c5d82ec0cf06786061171760bb033c19e
def r2block2156 := R2klink (r2p548) (r2p549)
def sample2156 := r2block2156.2.1
def cert2156 := r2block2156.2.2
def r2p550_s0 := R2knode (rawKeys 1 0x541eb) 0x1c577 103 0xad822251405400b022251401607583ac1d60eb152c33c1d60eb07580ee8ed03ba1f4b0811128a1e3c05811128a00b03ac1d60eb07583ac1d60eb075846e23711b88dc46e23711b88dc1a879a06a18f00d430501611f4a3e51f1f8030c18658411b88dc3aa1d5181844460a303016044409a02c11b88dc46e23711b88dc16e79a05b81a804822c116147ca3e79a1ad158846e23702b87ec5d82ec02b87ec6061171760bb033c19e
def r2p550_s1 := R2knode (rawKeys 1 0x3a1ea) 0x23577 10 0xc92649324824c126093049824c126303
def r2p550 := R2klink (r2p550_s0) (r2p550_s1)
def r2block2157 := r2p550
def sample2157 := r2block2157.2.1
def cert2157 := r2block2157.2.2
def r2p551_s0 := R2knode (rawKeys 5 0x541e81d0f41507a4743d2541ea) 0x147af51ebe27bd89ef63577 18 0x31822d0c608b47bc3791ef0de48de46f0ea824c126093049824c1263b8
def r2p551_s1 := R2knode (rawKeys 4 0x2a0f30e8798a83ce3a1e7) 0x7e2b9f8aed2f6b4bda 44 0x31915152626321ed0fc4a8a9311f895147e23f12a291bc8de46f05f02f843064932499247e25453249924c92649324a6aca8a9ab23791bc8de0be05f1dd47bc3de1ef0f787bc3de
def r2p551 := R2klink (r2p551_s0) (r2p551_s1)
def r2block2158 := r2p551
def sample2158 := r2block2158.2.1
def cert2158 := r2block2158.2.2
def r2p552_s0 := R2knode (rawKeys 4 0x2a0f20e8790a83ca3a1e5) 0xd7c6b5f1a9774e5dd3 4 0x152a3791bc8de
def r2p552_s1 := R2knode (rawKeys 2 0xa83c63a1e3) 0xbbc6aef1a 80 0x28a06292122e7173945004851a22285b04dc51a238898c4a01aa128067833c6ed1e79bb479e7fa1161fe84580e011613484581931e78f2879e1a81ed0f6893823006c1b40c922e717381e80f40d806c1e684dc0d806c098c4a01aa128067833c0a905482a41527fa1161fe84580e014813484586791e799e479e6491ed0f68938230
def r2p552_s2 := R2knode (rawKeys 1 0x3a1e2) 0x23faa 0 0
def r2p552 := R2klink (r2p552_s0) (R2klink (r2p552_s1) (r2p552_s2))
def r2block2159 := r2p552
def sample2159 := r2block2159.2.1
def cert2159 := r2block2159.2.2
def r2p553_s0 := R2knode (rawKeys 3 0x150784743c2541e2) 0x277569dd5a3faa 6 0xa325190ea9464a321d5
def r2p553_s1 := R2knode (rawKeys 1 0x3a1e0) 0x1c577 103 0x1924c9264917e01d05f80742a801d006a8cd104192c06a329104192c7a00331e800cd18a53929c992c60c32929c992c8de03323780cc4b825c12e09704b825c23780cc8de0331e81d347a063101980cc3387661e811a4a723d0063192ce707381ab8d5c70e43e462a33518e64b4250ca477e64b12e09704b825c1e81d340660330ce11bc7a046f2378f408de46f1be0df070e1f83249924c926493249924c926493249924c92649
def r2p553 := R2klink (r2p553_s0) (r2p553_s1)
def r2block2160 := r2p553
def sample2160 := r2block2160.2.1
def cert2160 := r2block2160.2.2
def r2p554 := R2knode (rawKeys 1 0x541e0) 0x1c577 103 0x9ac4d626b17e00c85f80322a800c806a8cd104146406a2eb10414647a00331e800cc4b825c12e09704b825c23780cc8de0331e80a4c7a047001980cc3388951e811a4a723d0063020469e34f1ab8d5d03281946314e4a725191830baca7251923780cc8de03312e09704b825c1e823f40660330ce11bc7a046f2378f408de46f1be0df10328191f212f897c5191830bac97c5190f180cc31a03323780cc8220330c680cc822033
def r2p555 := R2knode (rawKeys 1 0x3a1df) 0x35ee2 113 0x107083841c20e107083841c20e453088875820c106325045c09a05d02e81740ba1060831928066453088875820c64a08b813420c64a019841c20e107083841c20e1110eb01740ba05d083041820c1060830418a3251928c9464c9676608b841820c649324992406603301980cc06603301980cc06643521a90d486a03301980ccc92649324841c20e107083841c20e21b10d841820c04d02e81740ba106083041c20e107083841c20e107083914c2224530830418c9404d
def r2block2161 := R2klink (r2p554) (r2p555)
def sample2161 := r2block2161.2.1
def cert2161 := r2block2161.2.2
def r2p556 := R2knode (rawKeys 1 0x541df) 0x35ee2 113 0x107083841c20e107083841c20e453088875820c10608b863c09a05d02e81740ba10608300cc066453088875820c1170c7813420c033019841c20e107083841c20e1110eb01740ba05d083041820c1060830418a3251912d1464a3251928c841820c453229875806603301980cc06603301980cc06643521a90d486a03301980cc8a64530eb041c20e107083841c20e1d60eb041820c04d02e81740ba106083041c20e107083841c20e107083914c2221d6083041809a04d
def r2p557 := R2knode (rawKeys 3 0xe8774a83bc3a1de) 0x25dda51ddd4777 18 0x2a675e28f8758a3e26b13589ac4d64c23249924c9226b13589ac4d6649
def r2block2162 := R2klink (r2p556) (r2p557)
def sample2162 := r2block2162.2.1
def cert2162 := r2block2162.2.2
def r2p558_s0 := R2knode (rawKeys 2 0x743b8541dd) 0xbbc6a5dda 42 0x7a03d03be8048a4c46f0689df47a03d02fd83d41ea03407a83d4c9664b325992cc9664b325992cc9664b325992cc9664b325992cc9664b32499242001001e80f402a6621
def r2p558_s1 := R2knode (rawKeys 2 0x743b6541dc) 0xd7c6aef1a 40 0x2eb975c13a09d29311bc1d00e82eb975cbf64ad25680d095a4ad064032006803406403206a037c064032006803406403201900c801a00d071438a08004007a03d0
def r2p558_s2 := R2knode (rawKeys 4 0x1d0ec950768743b4541db) 0x8d6f63faa8feab5f1a 2 0x63602e
def r2p558 := R2klink (r2p558_s0) (R2klink (r2p558_s1) (r2p558_s2))
def r2block2163 := r2p558
def sample2163 := r2block2163.2.1
def cert2163 := r2block2163.2.2
def r2p559_s0 := R2knode (rawKeys 3 0x150760743b0541d9) 0x34bdad2f6a35bd 8 0x888444222111088844463602e
def r2p559_s1 := R2knode (rawKeys 4 0x2a0eb0e8758a83ae3a1d7) 0xd157f455f51ebd47af 76 0x2788f6c9e22fc17e01f00f807c2390f6c9244921c2931070a5f12f8827098809c2f897c402c4c43679b3c02c4c400b19f87244700190e4836a032047023811c6c1360823811c07c04702389244923ba9310eea5f12f89920c9064832419208844c43681b40c906483241920c926493249924c92649227913c7823c1
def r2p559_s2 := R2knode (rawKeys 1 0x3a1d5) 0x1a9ee 9 0x111015161c8324c0260130075e26c
def r2p559 := R2klink (r2p559_s0) (R2klink (r2p559_s1) (r2p559_s2))
def r2block2164 := r2p559
def sample2164 := r2block2164.2.1
def cert2164 := r2block2164.2.2
def r2p560_s0 := R2knode (rawKeys 1 0x541d5) 0x1a9ee 9 0x11126013009804194c110644d826c
def r2p560_s1 := R2knode (rawKeys 1 0x3a1d4) 0x1c5af 110 0xc9664b325992cc9664b32587543aa4532298f3c79e3cf1e7914c8a63cf1e78f3c79e64b325992cc9664b325992c31a18d01980cc06603301980cc09232b02481246560492070cac81c3aa1da8ea87543b51d50ea876a3aa219038c4b425a12d09684b425a049824c126093049824c31e18f3e501a4bb45da0c7863cc9626b01a024412209104882441225c3019170cb860322e197100645c4048824412209104882441220910488244b860322e197100645c4
def r2p560 := R2klink (r2p560_s0) (r2p560_s1)
def r2p561 := R2knode (rawKeys 1 0x541d4) 0x1c5af 110 0x126093049820412609313907543aa4532298f3c79e3cf1e7914c8a63cf1e78f3c79e093049824c1020930498ee831a18d01980cc06603301980cc0922f002481245e00492070bc081c04917801240922f002490385e040e21906cc4b425a12d09684b425a049824c126093049824c31e18f3e5838c77c0e30c7863c4d626b01a024412209104882441225c3019170cb860322e197100645c4048824412209104882441220910488244b860322e197100645c4
def r2block2165 := R2klink (r2p560) (r2p561)
def sample2165 := r2block2165.2.1
def cert2165 := r2block2165.2.2
def r2p562 := R2knode (rawKeys 1 0x3a1d3) 0x1c5ee 172 0x49824c1264fa27d14504b846f2378124a2825c23791bc09251412e11bc09251412e11bc8de2fd3c781245d655f27d0e5c72e0760e29a881783cf1671e3cf1e0621e78f3c79e3cf049824c1260913258244c9610608300d4c96035325824c12651412e0124a2825c02494504b804928a09704e427202489c89f43971cb813438a77617789c84e4272049824c12264b07f03f806a64b01a955c126093049824c126093049824c22e093049892838a77605e0f3c59c78f0310f3c79e3cf049824c1264fa28a09708de0493a609708de04928a09708de78f29501245d655f23511a80ec10608300d4c960353259d9809a1c21e70f3879c7661e70f3879c0e41e70f3879c5841e7013409a64b325992cc9664b325992cc9664b
def r2block2166 := r2p562
def sample2166 := r2block2166.2.1
def cert2166 := r2block2166.2.2
def r2p563 := R2knode (rawKeys 1 0x541d3) 0x1c5ee 172 0x29b14d80922eb0748e5c72e39701a863831c18e0c70b38f1e31d3c78f3c79e3cf1e7824c1260930488244122091083041806a03501a80d41260930499450a2851412e11bc8de25c28a09708de46f12e14504b846f12e14e8b0846f23789c84e40491390e5c72e39701a863831c00e13909c84e409304982441220fe07f00d406a03501a824c12651412e0970a2825c12e14504b825c1e7961012609308b824c12624a049824c126093049824c31c18e0c7063859c78f3c78f3c79e3cf049824c12678f29501245d60e923511a806a10608300d406a03501a9450a2825c2378970a2825c2378970a744e1237824c1260931e70f3879c25c1e70f3879c25c1e70f3879c25c1e7024c126093049824c126093049824c126093
def r2block2167 := r2p563
def sample2167 := r2block2167.2.1
def cert2167 := r2block2167.2.2
def r2p564 := R2knode (rawKeys 4 0x2a0e88e8744a83a43a1d2) 0x4e7b939ee7d695f5a5 20 0x1820c10608304094808c2223041820c1060864b3258b301260930499924c92649
def r2p565 := R2knode (rawKeys 1 0x3a1d0) 0x1c5ee 172 0x325992cc9664b325992cc9664b325992cc9664b325992cc9664b325992cc9664b32586382221111d406740582760160e54c9664b325992c31c111088947443468429f21b067621a3979cbce5e04e10d1cbce5e72f10d1cf8e7c73e027192cc9664b325992cc9664b325992cc9664b325992cc9618e0888ea033a02c05500b015464b325863822246b29f0cece5e72f2359cbce5e73e39f11ac31c18e0c284442221110c7063830a111088875431c111088947443433b19d8cec43404e3979cbc43404e39f1cf86083042a709b8d0a54e13086e8a9c2610dd192cc9664b325992cc9664b32586743aa02c0ea80b072a1c60c80640fa21900c8064038c1900c8064038c64b325992cc9664b325992cc9664b32586383aa1d5
def r2block2168 := R2klink (r2p564) (r2p565)
def sample2168 := r2block2168.2.1
def cert2168 := r2block2168.2.2
def r2p566 := R2knode (rawKeys 1 0x541d0) 0x1c5ee 172 0xc7044422251d0ea8138a7c86b19d875409c04e4ce81383aa04e30518283aa04e12b895c09c2811d2263d31e51d1ce8e744ae483226013800e04e35e147c952050407947d01e0500c7044422219d0ce80b04ec02c26c863831c18e0c7063822246b29f0cec8d604e23591acaa046b02711ad1dc8ee28e8e74ae439d22601384c004e2e9947cba60500c7044433a19d0160f940583e50c7063831c18e0c284442221d50c7063830a111088875431c11108894743aa33b19d8cec3aa04e2a816a43aa04e12b895c6085e92a709b916254e13086e8a9c2610dd075c3ae1d70eb875c3ae1d70eb875c3ae1d70eb875c3ae1d70eb875c3ae1d70eb87543aa1d50ea80b0dc61d50ea87543aa1d50ea87543aa1d50ea86383aa1d5
def r2block2169 := r2p566
def sample2169 := r2block2169.2.1
def cert2169 := r2block2169.2.2
def r2p567 := R2knode (rawKeys 1 0x3a1cf) 0x1c5af 110 0xc9664b325992cc9664b325992c126093049824c126093049824c126093049824c1260930888444bf03b80888ee033a19d0ce867433a19d049824c12618d0c6863431a18d0c68c144ec2760c6863431a18d0c6863460a27613b044422279006284442223050268c1406e305026824c12609318289d860a00d18289d838a1c506c0c149920d818289d84ec0d8047036011c0d8047036011c0d8047036011c305249124860a492249036011c0d8047024c126093
def r2p568 := R2knode (rawKeys 1 0x541cf) 0x1c5af 110 0x126093049824c126093049824c126093049824c126093049824c126093049824c12609308884445b23b80888ee033a19d0ce867433a19d049824c12618d0c6863431a18d0c68c144ec2760c6863431a18d0c6863460a27613b044422279006284442223050268c140ee305026824c12609318289d860a0ba18289d831c18e0c71450a2851418289d84ec18e0c704402201d50ea863831c11008807543aa305249124860a492249063831c426213024c126093
def r2block2170 := R2klink (r2p567) (r2p568)
def sample2170 := r2block2170.2.1
def cert2170 := r2block2170.2.2
def r2p569_s0 := R2knode (rawKeys 8 0x2a0e58e872ca83983a1cc2a0e68e8734a839c3a1ce) 0x55cdd573759cbd672f9af6a6bda8be762f9d 6 0x126081049992cc9664b
def r2p569_s1 := R2knode (rawKeys 3 0xe86e0a83943a1ca) 0x235bd8d7d635f5 56 0x16b89ac5ae26b16b87b44d62d71358b5c4d62d70f689ac4d826b13609684d803213609b05c226c12d09b006426c13589ac4d626b13589ac4d626b13589ac4d626b13589acc926493249924c926493249924c926493249924c92649
def r2p569 := R2klink (r2p569_s0) (r2p569_s1)
def r2p570_s0 := R2knode (rawKeys 8 0x1d1151508ac74456541b61d0db1506dc7436e541b8) 0x95eea35bd8d6f7397ace5ea57ba95eea35bd 0 0
def r2p570_s1 := R2knode (rawKeys 7 0x15084474422541c81d0e41508a4744525422a) 0x235778d5de3caf8f2bf397ace5ea57ba 32 0x1818c0c5703b81dc0ee069634b0cf067884823611b067833c42a1dc0ee0c92303181992447e23f0cf067885434b1a58678aac424
def r2p570 := R2klink (r2p570_s0) (r2p570_s1)
def r2block2171 := R2klink (r2p569) (r2p570)
def sample2171 := r2block2171.2.1
def cert2171 := r2block2171.2.2
def r2p571_s0 := R2knode (rawKeys 8 0x2a1068e8834a841c3a20e2a1078e883ca84203a210) 0xa9f9aa7e651ddd4777993f664fd9dad676b5 2 0x8f647b
def r2p571_s1 := R2knode (rawKeys 6 0xa84143a20a2a1058e882ca84183a20c) 0xb9f8ae7e29af4e6bd389fd627f5 0 0
def r2p571 := R2klink (r2p571_s0) (r2p571_s1)
def r2block2172 := r2p571
def sample2172 := r2block2172.2.1
def cert2172 := r2block2172.2.2
def r2p572_s0 := R2knode (rawKeys 7 0xe8818a840e3a2072a1040e8820a84123a209) 0x2f89e89ef627bd9ee6a7b9aad69eb5a7 4 0x8880d4b3c035
def r2p572_s1 := R2knode (rawKeys 5 0x542041d1021508147440a54206) 0x227ee89fb96bdc5af72f89e 46 0x8a63a1416933420c10609613b8c7663b08304184040a640c206014c54f2a79704a9e5e240c170414c0a6053178814c2023ba992014c0a62a79920a9e71c3ba992014c326053029814c2a4
def r2p572 := R2klink (r2p572_s0) (r2p572_s1)
def r2block2173 := r2p572
def sample2173 := r2block2173.2.1
def cert2173 := r2block2173.2.2
def r2p573_s0 := R2knode (rawKeys 5 0x3a2012a1010e8808a84063a203) 0x1ad7c4fd993f66abc7aaf1e 8 0x82841420a105082841420a105
def r2p573_s1 := R2knode (rawKeys 3 0x1508007440054201) 0x3dc9cf7271ad7c 56 0x28e9474a3a51d0ce8674a3a51d28e9474a3a51d28e9474a3a51d28f947ca3a51d0cb098458428c2480838ad04592c49624c9664b0ce8674a3a51d325992ca3a51d325992c33a1951660b30c9664b166098451e28f023811c51c28e
def r2p573 := R2klink (r2p573_s0) (r2p573_s1)
def r2block2174 := r2p573
def sample2174 := r2block2174.2.1
def cert2174 := r2block2174.2.2
def r2p574_s0 := R2knode (rawKeys 4 0x2a0ff0e87f8a83fe3a1ff) 0x5ee8d7ba3bf272fc9c 6 0x91e48f247992cc9664b
def r2p574_s1 := R2knode (rawKeys 7 0xe87e8a83f63a1fb2a0fe0e87f0a83fa3a1fd) 0x3b9aabf46afd1a53d794f5ef547bd51e 3 0x41420a105
def r2p574 := R2klink (r2p574_s0) (r2p574_s1)
def r2block2175 := r2p574
def sample2175 := r2block2175.2.1
def cert2175 := r2block2175.2.2
def r2p575_s0 := R2knode (rawKeys 8 0x1d11c1508947444a542261d11315089c7444e541fa) 0x72f5aacfcab3f3dd1af746b35e5cd797b9aa 63 0x67833c19e0cf132099001c26b80709904c823723cc78047123891c48e247123891c48e247123893209903d526413207aa70f0cf067833c06303193209ae4c83ab881400820500211c48e247123891c48e247123891c48e20630318f54ef477a1ea841420a105
def r2p575_s1 := R2knode (rawKeys 7 0x1508d87446c542371d11b9508e47447254238) 0x37a9cdea73cceaf33a8000000001cbd6 34 0x7724171dc883cc120350b308e4ef803508280d420a03201900d47720651dc883ced0035492851428a03508280d406410532480d443c21e
def r2p575 := R2klink (r2p575_s0) (r2p575_s1)
def r2p576_s0 := R2knode (rawKeys 8 0x2a10f8e887ca84663a2332a11a0e88d0a846a3a235) 0xe9eb3a7acb9c5ee717ce5eb397add39774e5 72 0x39493ad2484eb1498a4c97032222983e8b8e5c725c171cb8e5c725e12f0f5e45325e12f0b8e5c71498a4c97032219103e8b8e5c725c171cb8e5c736a93ad37e10b27d13e87b876822983e8b8e5c71ee1c5ce2e71725e12f0ed045325e12f0e2e71732417307b86483b403e8c905c71ee1920e2e717
def r2p576_s1 := R2knode (rawKeys 6 0xa84383a21c2a10e8e8874a843c3a21e) 0x6bd99af66ed6b3b5ac 2 0x43c21e
def r2p576 := R2klink (r2p576_s0) (r2p576_s1)
def r2p577 := R2knode (rawKeys 8 0x2a1170e88b8a845e3a22f2a1180e88c0a84763a23b) 0xeb477ad1d0000000007e2d5f8b5ce75739d5 42 0x68234104b844412e1113d51ea80687aa3d500d01c00e001a0d1468a0343d500d0da203404b84449f44fa3d51ea80687aa36900d068a34501a0d14da40343d500d0f54034
def r2p578_s0 := R2knode (rawKeys 8 0x2a1210e8908a84823a2412a1160e88b0a845a3a22d) 0x8d6f635bd000000000000000000 6 0x4502281a08d041460a3
def r2p578_s1 := R2knode (rawKeys 4 0x2a11f8e88fca84803a240) 0x95eea57ba 2 0x7d03e8
def r2p578 := R2klink (r2p578_s0) (r2p578_s1)
def r2p579_s0 := R2knode (rawKeys 8 0x2a0de8e86f4a837c3a1be2a0df8e86fca847c3a23e) 0xf33abccea00000000072f59cbd6ce5eb397a 2 0x4f827c
def r2p579_s1 := R2knode (rawKeys 2 0xa83783a1bc) 0xdea737a9c 32 0x28c9a78a325ef210108084042028c9e18a3251928c9464a3298528ca460ca6653210108084042028ca0a0a3251928c9464a32918
def r2p579 := R2klink (r2p579_s0) (r2p579_s1)
def r2p580_s0 := R2knode (rawKeys 8 0x2a1238e891ca83723a1b92a0dd0e86e8a83763a1bb) 0xab3f2acfcb9c5ee717ce5eb397add39774e5 0 0
def r2p580_s1 := R2knode (rawKeys 4 0x2a12b8e895ca84b03a258) 0xbf272fc9c6b5f1ad7c 0 0
def r2p580 := R2klink (r2p580_s0) (r2p580_s1)
def r2block2176 := R2klink (R2klink (r2p575) (R2klink (r2p576) (r2p577))) (R2klink (r2p578) (R2klink (r2p579) (r2p580)))
def sample2176 := r2block2176.2.1
def cert2176 := r2block2176.2.2
def r2p581_s0 := R2knode (rawKeys 3 0xe8954a84ac3a256) 0x26bdaf7273dc9c 59 0xbc05e02f004b0f3c7364b92110f3c5de3cf17791191943cf1cd92e42023cf48e8f3ca5c52e0a61ae123a5b332e1ae079e2d204b0f3cd3e4b90808f3c5de3cf17791191943cf34f92e48443cf19c8f3ca5c52e0a619f523a5b30a619f479e2d2
def r2p581_s1 := R2knode (rawKeys 4 0x1d129950950744a854255) 0xabc7ab9d6ae75a6bda 55 0x11bc60a4a713089848e66bb23989848e6261130806498e01913080644c2261123891c48e261130891c48e2474410a3851c7602638bd851c2f6130898410417103e89840fa28e147091c48e2471470a3848e2471238bc05e02f0
def r2p581_s2 := R2knode (rawKeys 1 0x54253) 0x2af1e 2 0x8de305
def r2p581 := R2klink (r2p581_s0) (R2klink (r2p581_s1) (r2p581_s2))
def r2block2177 := r2p581
def sample2177 := r2block2177.2.1
def cert2177 := r2block2177.2.2
def r2p582_s0 := R2knode (rawKeys 6 0xa84a03a2502a1288e8944a84a43a252) 0xf9c57e71553d794f5e89fba27ee 16 0x1e90f487a46570cf162833c58a0cf162833c58a0cf162833c58a
def r2p582_s1 := R2knode (rawKeys 6 0xa849a3a24d2a1270e8938a849e3a24f) 0xf1dcbc7728be762f9ddec6b7b1a 6 0x8de46f23791bc8de46f
def r2p582 := R2klink (r2p582_s0) (r2p582_s1)
def r2block2178 := r2p582
def sample2178 := r2block2178.2.1
def cert2178 := r2block2178.2.2
def r2p583_s0 := R2knode (rawKeys 8 0x2a12d0e8968a84b23a2592a0f90e87c8a84e63a273) 0x6bd99af66ce75739d58f2be3caf 42 0x4f827c4538e60d1639815f0af857c5682b415a057c2be1cb0e5840620315f080c4065683ba829cc860a7041020842283e41f15a410404841f15a4406203108880c40607e
def r2p583_s1 := R2knode (rawKeys 8 0x2a0e08e8704a83843a1c22a0e18e870ca83883a1c4) 0x95eea57ba0000000008d6f635bd 4 0x1f48fa44f627b
def r2p583_s2 := R2knode (rawKeys 1 0x3a1c0) 0x3397a 0 0
def r2p583 := R2klink (r2p583_s0) (R2klink (r2p583_s1) (r2p583_s2))
def r2p584_s0 := R2knode (rawKeys 8 0x1d124950928744945424b1d12595093074498541c0) 0x3ad1deb474000000001f8b57e2d7397a 3 0xfac74e3a7
def r2p584_s1 := R2knode (rawKeys 3 0x1509207449054249) 0 3 0x6903483eb
def r2p584 := R2klink (r2p584_s0) (r2p584_s1)
def r2p585_s0 := R2knode (rawKeys 6 0xa84ba3a25d2a12f0e8978a83ec3a1f6) 0xd7b535ed45ec797b1eeb477ad1d 12 0x12309c84e427213909c848c27213909c84e4272
def r2p585_s1 := R2knode (rawKeys 2 0xa84b83a25c) 0xbbb52eed4 12 0x2378a6479e1740d70f3c8de6571e785d035c3cf
def r2p585 := R2klink (r2p585_s0) (r2p585_s1)
def r2p586_s0 := R2knode (rawKeys 8 0x2a1310e8988a84c63a2632a12f8e897ca84b63a25b) 0x5deb177ac4fcd53f35eb477ad1deead3bab4 0 0
def r2p586_s1 := R2knode (rawKeys 5 0x3a1f82a0fc8e87e4a84c23a261) 0x177ac4fcd53f354ef993be6 0 0
def r2p586 := R2klink (r2p586_s0) (r2p586_s1)
def r2p587_s0 := R2knode (rawKeys 8 0x1d10c950868744345421b1d10d9507dc743ee541f8) 0xed695573755cde3caf8f2bd3be64ef9977ac 6 0xb383751ba96706ea375
def r2p587_s1 := R2knode (rawKeys 3 0x1508607443054219) 0x2b9d6ae75bb5a5 0 0
def r2p587 := R2klink (r2p587_s0) (r2p587_s1)
def r2p588_s0 := R2knode (rawKeys 8 0x2a10a0e8850a842a3a2152a10b0e8858a842e3a217) 0x8fad63eb5 10 0x4422211dd8eec4422212ce14c4b38531
def r2p588_s1 := R2knode (rawKeys 3 0xe8848a84263a213) 0x35ee29727e5c9f 0 0
def r2p588 := R2klink (r2p588_s0) (r2p588_s1)
def r2p589_s0 := R2knode (rawKeys 8 0x1d1369509a4744d2542601d1301508a07445054212) 0x55cde3caf8f2bf5ee2d7b8b5ee2d7b8b5ee2 3 0x3bc1de8d7
def r2p589_s1 := R2knode (rawKeys 2 0x744d85426d) 0xed6955737 3 0x3bc1de50c
def r2p589 := R2klink (r2p589_s0) (r2p589_s1)
def r2block2179 := R2klink (R2klink (r2p583) (R2klink (r2p584) (r2p585))) (R2klink (R2klink (r2p586) (r2p587)) (R2klink (r2p588) (r2p589)))
def sample2179 := r2block2179.2.1
def cert2179 := r2block2179.2.2
def r2p590_s0 := R2knode (rawKeys 8 0x1d13315099c744ce5426a1d1351509ac744d65426c) 0x23eb58fad6b9d6ae75bb5a5 7 0xb002b215926d0a28e02701
def r2p590_s1 := R2knode (rawKeys 5 0x542641d132150994744ca54266) 0x25c9f9727c0000000000000 3 0x5642b22c0
def r2p590 := R2klink (r2p590_s0) (r2p590_s1)
def r2p591_s0 := R2knode (rawKeys 8 0x2a1108e8884a84443a2222a1118e888ca84d03a268) 0x4ef993be65deb177ac4fcd53f35d7b8b5ee2 0 0
def r2p591_s1 := R2knode (rawKeys 5 0x3a23c2a11e8e88f4a84403a220) 0x1d5bc756f1d5bc000000000 2 0x440220
def r2p591 := R2klink (r2p591_s0) (r2p591_s1)
def r2p592_s0 := R2knode (rawKeys 8 0x1d1379509b8744dc542701d1381509c4744e25423c) 0x13be64ef9977ac5deb13f354fcd5d5bc 1 0x124
def r2p592_s1 := R2knode (rawKeys 6 0x74474542311d1189508c8744645426f) 0xad6f2b5bcad6f00000000000000 3 0x97c4be124
def r2p592 := R2klink (r2p592_s0) (r2p592_s1)
def r2p593_s0 := R2knode (rawKeys 8 0x1d1231509147448a542441d12215090c744865423a) 0x5deb2b5bcad6f0000000002b5bcad6f2b5bc 2 0x6f437a
def r2p593_s1 := R2knode (rawKeys 5 0x542741d13a1509d4744ea54246) 0x177ac5deb177ac5deb177ac 0 0
def r2p593 := R2klink (r2p593_s0) (r2p593_s1)
def r2p594_s0 := R2knode (rawKeys 8 0x913d0309e8244ee0c2770913c0309e0a84e43a272) 0x715f9c57e95eea57baaa77aa9de5deb177ac 0 0
def r2block2180 := R2klink (R2klink (r2p590) (r2p591)) (R2klink (r2p592) (R2klink (r2p593) (r2p594_s0)))
def sample2180 := r2block2180.2.1
def cert2180 := r2block2180.2.2
def r2p620_s0 := R2knode (rawKeys 8 0x21184958c28846145630b21185938c04806024e2fa) 0x9f56aa9bbaa6eece9eb3a780000000000000 26 0xa8c5462bd89585ac04b07b83dc09604b07b8f847c23e10ea87543aa1d50ea87543aa04b0ea84c0260130
def r2p620_s1 := R2knode (rawKeys 1 0x56309) 0x27d5a 23 0x1518a8c25616b0b580960f707b812c0960f71f08f847c21d50ea87543aa1d50ea812c3aa1d5
def r2p620 := R2klink (r2p620_s0) (r2p620_s1)
def r2p621_s0 := R2knode (rawKeys 8 0x2b18f908c7cac6184230c2b186908c34ac61c4230e) 0xba2eee8bb000000000000000000566ed59bb 4 0x13e09f0508284
def r2p621_s1 := R2knode (rawKeys 2 0xac62c42316) 0x537ad4deb 0 0
def r2p621 := R2klink (r2p621_s0) (r2p621_s1)
def r2p622 := R2knode (rawKeys 4 0x2b18a108c50ac62a42315) 0x89fd627f5000000000 70 0x124340224111c88e0920428214e5c72e04901ac0b444722382485d82ec0491480a4009202d0168124863049021410a5ec04901680b46130491408a04502281024865005a223911c1243ef035911c88e092290148012471902d02487de9730490fbc124502281140812464d32699344f827c
def r2p623 := R2knode (rawKeys 3 0x108c84ac62642313) 0x2eee2f54cfd533 54 0x33221c1e69e44f22199405887033223511a8f350c486d43121890c486231c98e479a27013800544e021c13818e4c723cd431214402a862431005446a2351e6a7485d061a3e38ba0c347e72f70f34f222e81a625745d034c
def r2p624 := R2knode (rawKeys 1 0x56321) 0x2eee2 54 0x101621c1e689c04e027013808704e08624310f350c48514a421890c480a0cc887079a270138202c4e021c13808c4eb63cd36c1b60b5475b3ad9bc8f2a78c1e6a7305d034c4998ba069871f38f8f34db06d81a616a85d034c
def r2p625_s0 := R2knode (rawKeys 8 0x2b199108cc8ac668423342b199908cccac64042320) 0xf666bd99a4e7b939ee8bd7a2f5e72f59cbd6 54 0x55c29f1570a7c55c213157084c55c213157084c55c7be3498ab874424d1570e88fd82ae2a50ab8a942ae2a50ab8a942ae1098ab84262ae36d9c3c55c7b51268ab8f807ec0ffa6943fe6384a19ad43fe9880ffa6252f49cf
def r2p625_s1 := R2knode (rawKeys 2 0xac66242331) 0xbe2cef8b3 16 0x2b50ff83445a403887fc3445a42b50ff83445a403887fc3445a4
def r2p625 := R2klink (r2p625_s0) (r2p625_s1)
def r2p626_s0 := R2knode (rawKeys 8 0x2b19c908ce4ac6744233a2b19d908cecac66c42336) 0xf744fdd13 18 0x2c016013e09f04f827c3b6099d3642674b1254459a2673b2099d0440e7
def r2p626_s1 := R2knode (rawKeys 4 0x2b19b908cdcac67042338) 0xd3a774e9d 2 0x4f827c
def r2p626 := R2klink (r2p626_s0) (r2p626_s1)
def r2p627 := R2knode (rawKeys 7 0x108c40ac61e4230f2b181108c08ac68842344) 0x1e567000000000537ad4deb95eea57ba 38 0x4f827c13c154caa627830618304f05532a989e126e93b13c1830c0c27841318184f05532a989e126e93b13c154caa627849b9cc84f097f30309e1394732
def r2p628_s0 := R2knode (rawKeys 8 0x21182958c188460c5630821184158c1c8460e56310) 0xeb474000000003bcacef2b1f8b57e2d5e567 2 0x74e3a7
def r2p628_s1 := R2knode (rawKeys 8 0x2119e958cf0846785630321181958c108460856305) 0xca5ec000000000000000000000000003ad1d 6 0x4f627b0d206907d63eb
def r2p628_s2 := R2knode (rawKeys 2 0x846245633d) 0x4e6f7297b 54 0x13668c2d9026cca88b034c1a60d3079d3ce850513a89d44e9e74f3a79d3dc9edc25e8b045804bcef29de0979e74f3a14144fa27d13e79d3ce850533460811a22c0c102344cd182046865530408d02d460811a1a60c10234
def r2p628 := R2klink (r2p628_s0) (R2klink (r2p628_s1) (r2p628_s2))
def r2block2182 := R2klink (R2klink (R2klink (r2p620) (r2p621)) (R2klink (r2p622) (r2p623))) (R2klink (R2klink (r2p624) (r2p625)) (R2klink (r2p626) (R2klink (r2p627) (r2p628))))
def sample2182 := r2block2182.2.1
def cert2182 := r2block2182.2.2
def r2p629_s0 := R2knode (rawKeys 8 0x2118c158d148468a5633e2119f158c448462256312) 0x4fd9bab33eaccdd9977665f752bdd4ad39bd 54 0x13b29d909785a858a12f4eca76425e9d94ec85053b22c54eca7653b21043bc9de425e62e31584bcf887c40979e74f3a14144f895513e79d3ce9e7506460811a22c0c102343e2182046889630408d02d460811a2750c10234
def r2p629_s1 := R2knode (rawKeys 4 0x2118f158c5c8462e56318) 0xb9a9fa99dea6753f66 36 0x4b208052c862f09d9e911ee20145f90fc27690e3178804f46964100a5911ee20145f80e82766ad4c8880532281f09da07c58820116223dc4028f5
def r2p629 := R2klink (r2p629_s0) (r2p629_s1)
def r2p630_s0 := R2knode (rawKeys 8 0x21195958ca4846525632c21196158ca8846545631e) 0xbe2cd5ddc57773551fd547fdca3f728ee6a7 48 0x11e1688b445a22d116884741f30f988e847426c2fa17d054c4b425a0a98d006582f41960be85f42fa1e34cb06583c097d0be85f415312d09682a639a8f7d3443df3c118351e43df4788f7d2c094f
def r2p630_s1 := R2knode (rawKeys 5 0x5632821194158c88846445632b) 0x1477751dde2f9d8be76f8b3 32 0x28c8a98a3210928c946454c519084946454c519084946454c51932d1968cb410928c946454c519084946454c519041820c106109
def r2p630 := R2klink (r2p630_s0) (r2p630_s1)
def r2p631_s0 := R2knode (rawKeys 8 0x2b191908c8cac648423242b192908c94ac64c42326) 0x9727e5c9f000000000000000000000000000 6 0x2b21591600b002b2159
def r2p631_s1 := R2knode (rawKeys 8 0x2b18d908c6cac6384231c2b19f908cfcac64e42327) 0xd53f354fcaa67ea99f73d59cf567ba95eea5 52 0x25ea43521a0cf27e22e0a4452238b033c9f857348d24b4af44b348d2594af44b348d2094af44b348d2094af44b3164215840093049812b859057f1c89b74ab84ae1641554cf465e32f12b861e8561001570ab84ae
def r2p631 := R2klink (r2p631_s0) (r2p631_s1)
def r2p632_s0 := R2knode (rawKeys 8 0x2b196908cb4ac63a4231d2b18c908c64ac6344231a) 0xeac7bab1e000000000715f9c57e4ef993be6 14 0x4f827c3dfa44d26c9134d4268c8066d940da44d132403
def r2p632_s1 := R2knode (rawKeys 2 0xac65e4232f) 0xca5ef297b 0 0
def r2p632 := R2klink (r2p632_s0) (r2p632_s1)
def r2p633_s0 := R2knode (rawKeys 8 0x2b1a0908d04ac680423402b1a1108d08ac65c4232e) 0xad6f2b5bc756f1d5bc000000000 4 0x1c20e10248124
def r2p633_s1 := R2knode (rawKeys 3 0x108cd4ac66042330) 0x25e9e7a55de957 0 0
def r2p633 := R2klink (r2p633_s0) (r2p633_s1)
def r2p634_s0 := R2knode (rawKeys 2 0x8468656335) 0xbd39a5e9e 55 0x16b4b5a5ad2d690808405ad2d696b4b5a5ad2d690808405702b81484a424202d696b48405212909080b5a5ad2d696b4ae05ad0a51d642947590a51d642c614a45c0528aa25512a895442945512a8852917014a0cd866d1cc8b8
def r2p634_s1 := R2knode (rawKeys 5 0x5034a241a5140d189068c56343) 0x2f4e6 59 0xa0c50628314196b4b5a5ad2d690808405ad2d69024b5a5ad2d690808405702b81484a424202d696b48405212909080b5a5ad2d696b4ae05ad0a505dc2941430a5050c28614a45c0528aa25512a89544294143204052917014a0cd866d1cc8b8
def r2p634 := R2klink (r2p634_s0) (r2p634_s1)
def r2block2183 := R2klink (R2klink (r2p629) (R2klink (r2p630) (r2p631))) (R2klink (r2p632) (R2klink (r2p633) (r2p634)))
def sample2183 := r2block2183.2.1
def cert2183 := r2block2183.2.2
def r2p653_s0 := R2knode (rawKeys 8 0x2e1da998ed8b876c663b72e1db998f80b87c02c3b1) 0x9eb593f664fd99e9d57a757a774e9dd00000 7 0x75109e1d4366213c3a8160
def r2p653_s1 := R2knode (rawKeys 5 0x663da2e1ed198ed0b8768663b5) 0x26afa9abe80000000027ad6 2 0x3c81e4
def r2p653 := R2klink (r2p653_s0) (r2p653_s1)
def r2p654_s0 := R2knode (rawKeys 8 0x331eb170f58cc7ae5c3d7331ec170f60cc7b25c3d9) 0xbd672f59cae2fab8be73755cdd5bd39af4e6 10 0x108c52d296a640b0a52d2969d04c24629
def r2p654_s1 := R2knode (rawKeys 4 0x331ea970f54cc7a85c3d4) 0x57b995ee6 2 0x1d60eb
def r2p654 := R2klink (r2p654_s0) (r2p654_s1)
def r2p655_s0 := R2knode (rawKeys 8 0x331e8170f40cc7a25c3d1331e9170f48cc7a65c3d3) 0xb335eccd7bbb52eed4b335eccd7d676b59da 0 0
def r2p655_s1 := R2knode (rawKeys 3 0x170f38cc79e5c3cf) 0x22cef5bc756f1d 56 0xeb875c3ae1d70d887c45e81d70eb875c3ae1b105ea6f937c1d50eaa6f937c1d50ea87543aa1d513489a502042f21794488cc46623311983aa1d50ea87543aa4c62630c1060824344997947a27082f29794c8c5e51e89a3cbca5e5
def r2p655_s2 := R2knode (rawKeys 1 0x663ce) 0x22cef 44 0xeb875c3ae1d718b87c44881d70eb875c3ae3171221f40ed21d50ea9448a241d50ea87543aa1d513489a502042f21794488cc46623311983aa1d50ea87543aa61d30e8c10608021
def r2p655 := R2klink (r2p655_s0) (R2klink (r2p655_s1) (r2p655_s2))
def r2p656_s0 := R2knode (rawKeys 8 0x331f2970f94cc7965c3cb331e6170f30cc79a5c3cd) 0x795f1e57c52bdd4af789ebe27af4e7b939ee 74 0x6b863d14398f4bf83561ab24a925442721397fcbbe5470eb89f87683041d90724a5228729497f0e7273949524a88b645b4232140a8e65f13f116c60845b23311988cc01b17c93585f25e72f3979cbca5e52f2807809404a0eb9fd4bda65d32e997ccbe65f32f979ccbe65f2f2997ccbe4e332e9974cbe45b
def r2p656_s1 := R2knode (rawKeys 1 0x5c3e4) 0x147bd 0 0
def r2p656 := R2klink (r2p656_s0) (r2p656_s1)
def r2p657_s0 := R2knode (rawKeys 8 0x2e1dd198f84b87c2663e22e1f1198f8cb87c6663e4) 0x5ec7b353dcd4f5ef547bd52a73ea9cf947bd 0 0
def r2p657_s1 := R2knode (rawKeys 3 0x198ee4b8772663ba) 0x257f295fc97b1e 0 0
def r2p657 := R2klink (r2p657_s0) (r2p657_s1)
def r2p658_s0 := R2knode (rawKeys 8 0x331e4970f24cc7945c3ca331e0970f04cc7645c3b2) 0xeee53bb94d7a735e9c566ed59bb537ad4deb 0 0
def r2p658_s1 := R2knode (rawKeys 2 0xcc7905c3c8) 0xd1f5747d5 0 0
def r2p658 := R2klink (r2p658_s0) (r2p658_s1)
def r2block2185 := R2klink (R2klink (r2p653) (R2klink (r2p654) (r2p655))) (R2klink (r2p656) (R2klink (r2p657) (r2p658)))
def sample2185 := r2block2185.2.1
def cert2185 := r2block2185.2.2
def r2p659 := R2knode (rawKeys 7 0x170f10cc78a5c3c5331e3170f18cc78e5c3c7) 0x235778d7d635f5bba72ee9c9d5ce7573 72 0x9a1d7ceb01d14d600fc3a275f3ac0744ebe7580e89a54d2a4c309904c826413215b8adc56e7462c8044c2262b715b8adc6d23691f10a590603701b48da475c2a91f30aa42343ad09904c826413215b8adc56e32c33226b0b202b715b8adc6d23691f10a5d06237009e84f427a13d09e84f46de3ad
def r2p660 := R2knode (rawKeys 3 0x198f0cb8786663c4) 0x3c7aaf1eaa3577 72 0xe907483a490a1f316689865992cd07443a41d20e9074856e2b70e88adc56e1d102a0744b3459a219130c9865990e907483a47103881c4098671038807443a41d20e9074856e7100e88adce201d102a0744e2071b38d930c98671009a0edc76e1d126c1c143a2432219074484c4260e89c14e0a4c3
def r2p661_s0 := R2knode (rawKeys 8 0x331df970efccc7765c3bb331e0170f00cc7845c3c2) 0xf666bd99a00000000000000000099d5e6757 4 0x13e09f0508284
def r2p661_s1 := R2knode (rawKeys 8 0x331d9970ecccc7785c3bc331de970ef4cc77c5c3be) 0xbf272fc9c5bc756f1d4f59d3d675dcb9772e 44 0x40d2408a025010b485a4a02881280940537e90228094042d2169280a204a0250121c90e4e3671b2f192bd0e894709e86f46001bd1800c00e3871c38e1c7027a1bd19786f465e32f
def r2p661 := R2klink (r2p661_s0) (r2p661_s1)
def r2p662_s0 := R2knode (rawKeys 8 0x331ed970f6ccc7ce5c3e7331f3170f98cc7705c3b8) 0x72fc9cbf2000000000000000000 6 0x4f827c15d0ae87d23e9
def r2p662_s1 := R2knode (rawKeys 6 0xcc7ba5c3dd331ef170f78cc7be5c3df) 0x5bb956ee552bf94afeeb397ace5 0 0
def r2p662 := R2klink (r2p662_s0) (r2p662_s1)
def r2p663_s0 := R2knode (rawKeys 8 0x331f4970fa4cc7d45c3ea331f5970faccc7b85c3dc) 0xf9573e55c 6 0x4f827c0b005804f827c
def r2p663_s1 := R2knode (rawKeys 5 0x5c3ee331f6970fb4cc7d85c3ec) 0x3ab33ca5ef297b7665dd997 0 0
def r2p663 := R2klink (r2p663_s0) (r2p663_s1)
def r2p664 := R2knode (rawKeys 8 0x151f80b8fc8547e4663ef2e1f7998fa0b87d0663ee) 0x995ed6f635bd8e2bbb8aeed3f744fdd3ab33 40 0x46da36c1e048b46d943ca228ae288a5313c478b2889bc4a226d33789b4c9305b4288a2b8a2294c4ae2018a228762889c6d2b871b24c1aa88fe8db07811fc91850f
def r2block2186 := R2klink (R2klink (r2p659) (R2klink (r2p660) (r2p661))) (R2klink (r2p662) (R2klink (r2p663) (r2p664)))
def sample2186 := r2block2186.2.1
def cert2186 := r2block2186.2.2
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 65536 in
private theorem r2all_ok : (R2good codes2154 r2block2154.2) ∧ ((R2good codes2155 r2block2155.2) ∧ ((R2good codes2156 r2block2156.2) ∧ ((R2good codes2157 r2block2157.2) ∧ ((R2good codes2158 r2block2158.2) ∧ ((R2good codes2159 r2block2159.2) ∧ ((R2good codes2160 r2block2160.2) ∧ ((R2good codes2161 r2block2161.2) ∧ ((R2good codes2162 r2block2162.2) ∧ ((R2good codes2163 r2block2163.2) ∧ ((R2good codes2164 r2block2164.2) ∧ ((R2good codes2165 r2block2165.2) ∧ ((R2good codes2166 r2block2166.2) ∧ ((R2good codes2167 r2block2167.2) ∧ ((R2good codes2168 r2block2168.2) ∧ ((R2good codes2169 r2block2169.2) ∧ ((R2good codes2170 r2block2170.2) ∧ ((R2good codes2171 r2block2171.2) ∧ ((R2good codes2172 r2block2172.2) ∧ ((R2good codes2173 r2block2173.2) ∧ ((R2good codes2174 r2block2174.2) ∧ ((R2good codes2175 r2block2175.2) ∧ ((R2good codes2176 r2block2176.2) ∧ ((R2good codes2177 r2block2177.2) ∧ ((R2good codes2178 r2block2178.2) ∧ ((R2good codes2179 r2block2179.2) ∧ ((R2good codes2180 r2block2180.2) ∧ ((R2good codes2182 r2block2182.2) ∧ ((R2good codes2183 r2block2183.2) ∧ ((R2good codes2185 r2block2185.2) ∧ ((R2good codes2186 r2block2186.2))))))))))))))))))))))))))))))) := by
  have r2t544_s1 : R2kok r2p544_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t545_s0 : R2kok r2p545_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t545_s1 : R2kok r2p545_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t545 : R2kok r2p545 := R2klink_ok (r2t545_s0) (r2t545_s1)
  have r2ok2154 : R2good codes2154 r2block2154.2 := R2kgroup raw2154 (R2klink_ok (r2t544_s1) (r2t545)) (by decide +kernel)
  have r2t546_s0 : R2kok r2p546_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t546_s1 : R2kok r2p546_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t546 : R2kok r2p546 := R2klink_ok (r2t546_s0) (r2t546_s1)
  have r2t547 : R2kok r2p547 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2ok2155 : R2good codes2155 r2block2155.2 := R2kgroup raw2155 (R2klink_ok (r2t546) (r2t547)) (by decide +kernel)
  have r2t548 : R2kok r2p548 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t549 : R2kok r2p549 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2ok2156 : R2good codes2156 r2block2156.2 := R2kgroup raw2156 (R2klink_ok (r2t548) (r2t549)) (by decide +kernel)
  have r2t550_s0 : R2kok r2p550_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t550_s1 : R2kok r2p550_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t550 : R2kok r2p550 := R2klink_ok (r2t550_s0) (r2t550_s1)
  have r2ok2157 : R2good codes2157 r2block2157.2 := R2kgroup raw2157 (r2t550) (by decide +kernel)
  have r2t551_s0 : R2kok r2p551_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t551_s1 : R2kok r2p551_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t551 : R2kok r2p551 := R2klink_ok (r2t551_s0) (r2t551_s1)
  have r2ok2158 : R2good codes2158 r2block2158.2 := R2kgroup raw2158 (r2t551) (by decide +kernel)
  have r2t552_s0 : R2kok r2p552_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t552_s1 : R2kok r2p552_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t552_s2 : R2kok r2p552_s2 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t552 : R2kok r2p552 := R2klink_ok (r2t552_s0) (R2klink_ok (r2t552_s1) (r2t552_s2))
  have r2ok2159 : R2good codes2159 r2block2159.2 := R2kgroup raw2159 (r2t552) (by decide +kernel)
  have r2t553_s0 : R2kok r2p553_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t553_s1 : R2kok r2p553_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t553 : R2kok r2p553 := R2klink_ok (r2t553_s0) (r2t553_s1)
  have r2ok2160 : R2good codes2160 r2block2160.2 := R2kgroup raw2160 (r2t553) (by decide +kernel)
  have r2t554 : R2kok r2p554 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t555 : R2kok r2p555 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2ok2161 : R2good codes2161 r2block2161.2 := R2kgroup raw2161 (R2klink_ok (r2t554) (r2t555)) (by decide +kernel)
  have r2t556 : R2kok r2p556 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t557 : R2kok r2p557 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2ok2162 : R2good codes2162 r2block2162.2 := R2kgroup raw2162 (R2klink_ok (r2t556) (r2t557)) (by decide +kernel)
  have r2t558_s0 : R2kok r2p558_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t558_s1 : R2kok r2p558_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t558_s2 : R2kok r2p558_s2 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t558 : R2kok r2p558 := R2klink_ok (r2t558_s0) (R2klink_ok (r2t558_s1) (r2t558_s2))
  have r2ok2163 : R2good codes2163 r2block2163.2 := R2kgroup raw2163 (r2t558) (by decide +kernel)
  have r2t559_s0 : R2kok r2p559_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t559_s1 : R2kok r2p559_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t559_s2 : R2kok r2p559_s2 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t559 : R2kok r2p559 := R2klink_ok (r2t559_s0) (R2klink_ok (r2t559_s1) (r2t559_s2))
  have r2ok2164 : R2good codes2164 r2block2164.2 := R2kgroup raw2164 (r2t559) (by decide +kernel)
  have r2t560_s0 : R2kok r2p560_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t560_s1 : R2kok r2p560_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t560 : R2kok r2p560 := R2klink_ok (r2t560_s0) (r2t560_s1)
  have r2t561 : R2kok r2p561 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2ok2165 : R2good codes2165 r2block2165.2 := R2kgroup raw2165 (R2klink_ok (r2t560) (r2t561)) (by decide +kernel)
  have r2t562 : R2kok r2p562 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2ok2166 : R2good codes2166 r2block2166.2 := R2kgroup raw2166 (r2t562) (by decide +kernel)
  have r2t563 : R2kok r2p563 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2ok2167 : R2good codes2167 r2block2167.2 := R2kgroup raw2167 (r2t563) (by decide +kernel)
  have r2t564 : R2kok r2p564 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t565 : R2kok r2p565 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2ok2168 : R2good codes2168 r2block2168.2 := R2kgroup raw2168 (R2klink_ok (r2t564) (r2t565)) (by decide +kernel)
  have r2t566 : R2kok r2p566 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2ok2169 : R2good codes2169 r2block2169.2 := R2kgroup raw2169 (r2t566) (by decide +kernel)
  have r2t567 : R2kok r2p567 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t568 : R2kok r2p568 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2ok2170 : R2good codes2170 r2block2170.2 := R2kgroup raw2170 (R2klink_ok (r2t567) (r2t568)) (by decide +kernel)
  have r2t569_s0 : R2kok r2p569_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t569_s1 : R2kok r2p569_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t569 : R2kok r2p569 := R2klink_ok (r2t569_s0) (r2t569_s1)
  have r2t570_s0 : R2kok r2p570_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t570_s1 : R2kok r2p570_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t570 : R2kok r2p570 := R2klink_ok (r2t570_s0) (r2t570_s1)
  have r2ok2171 : R2good codes2171 r2block2171.2 := R2kgroup raw2171 (R2klink_ok (r2t569) (r2t570)) (by decide +kernel)
  have r2t571_s0 : R2kok r2p571_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t571_s1 : R2kok r2p571_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t571 : R2kok r2p571 := R2klink_ok (r2t571_s0) (r2t571_s1)
  have r2ok2172 : R2good codes2172 r2block2172.2 := R2kgroup raw2172 (r2t571) (by decide +kernel)
  have r2t572_s0 : R2kok r2p572_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t572_s1 : R2kok r2p572_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t572 : R2kok r2p572 := R2klink_ok (r2t572_s0) (r2t572_s1)
  have r2ok2173 : R2good codes2173 r2block2173.2 := R2kgroup raw2173 (r2t572) (by decide +kernel)
  have r2t573_s0 : R2kok r2p573_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t573_s1 : R2kok r2p573_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t573 : R2kok r2p573 := R2klink_ok (r2t573_s0) (r2t573_s1)
  have r2ok2174 : R2good codes2174 r2block2174.2 := R2kgroup raw2174 (r2t573) (by decide +kernel)
  have r2t574_s0 : R2kok r2p574_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t574_s1 : R2kok r2p574_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t574 : R2kok r2p574 := R2klink_ok (r2t574_s0) (r2t574_s1)
  have r2ok2175 : R2good codes2175 r2block2175.2 := R2kgroup raw2175 (r2t574) (by decide +kernel)
  have r2t575_s0 : R2kok r2p575_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t575_s1 : R2kok r2p575_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t575 : R2kok r2p575 := R2klink_ok (r2t575_s0) (r2t575_s1)
  have r2t576_s0 : R2kok r2p576_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t576_s1 : R2kok r2p576_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t576 : R2kok r2p576 := R2klink_ok (r2t576_s0) (r2t576_s1)
  have r2t577 : R2kok r2p577 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t578_s0 : R2kok r2p578_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t578_s1 : R2kok r2p578_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t578 : R2kok r2p578 := R2klink_ok (r2t578_s0) (r2t578_s1)
  have r2t579_s0 : R2kok r2p579_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t579_s1 : R2kok r2p579_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t579 : R2kok r2p579 := R2klink_ok (r2t579_s0) (r2t579_s1)
  have r2t580_s0 : R2kok r2p580_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t580_s1 : R2kok r2p580_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t580 : R2kok r2p580 := R2klink_ok (r2t580_s0) (r2t580_s1)
  have r2ok2176 : R2good codes2176 r2block2176.2 := R2kgroup raw2176 (R2klink_ok (R2klink_ok (r2t575) (R2klink_ok (r2t576) (r2t577))) (R2klink_ok (r2t578) (R2klink_ok (r2t579) (r2t580)))) (by decide +kernel)
  have r2t581_s0 : R2kok r2p581_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t581_s1 : R2kok r2p581_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t581_s2 : R2kok r2p581_s2 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t581 : R2kok r2p581 := R2klink_ok (r2t581_s0) (R2klink_ok (r2t581_s1) (r2t581_s2))
  have r2ok2177 : R2good codes2177 r2block2177.2 := R2kgroup raw2177 (r2t581) (by decide +kernel)
  have r2t582_s0 : R2kok r2p582_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t582_s1 : R2kok r2p582_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t582 : R2kok r2p582 := R2klink_ok (r2t582_s0) (r2t582_s1)
  have r2ok2178 : R2good codes2178 r2block2178.2 := R2kgroup raw2178 (r2t582) (by decide +kernel)
  have r2t583_s0 : R2kok r2p583_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t583_s1 : R2kok r2p583_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t583_s2 : R2kok r2p583_s2 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t583 : R2kok r2p583 := R2klink_ok (r2t583_s0) (R2klink_ok (r2t583_s1) (r2t583_s2))
  have r2t584_s0 : R2kok r2p584_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t584_s1 : R2kok r2p584_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t584 : R2kok r2p584 := R2klink_ok (r2t584_s0) (r2t584_s1)
  have r2t585_s0 : R2kok r2p585_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t585_s1 : R2kok r2p585_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t585 : R2kok r2p585 := R2klink_ok (r2t585_s0) (r2t585_s1)
  have r2t586_s0 : R2kok r2p586_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t586_s1 : R2kok r2p586_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t586 : R2kok r2p586 := R2klink_ok (r2t586_s0) (r2t586_s1)
  have r2t587_s0 : R2kok r2p587_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t587_s1 : R2kok r2p587_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t587 : R2kok r2p587 := R2klink_ok (r2t587_s0) (r2t587_s1)
  have r2t588_s0 : R2kok r2p588_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t588_s1 : R2kok r2p588_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t588 : R2kok r2p588 := R2klink_ok (r2t588_s0) (r2t588_s1)
  have r2t589_s0 : R2kok r2p589_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t589_s1 : R2kok r2p589_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t589 : R2kok r2p589 := R2klink_ok (r2t589_s0) (r2t589_s1)
  have r2ok2179 : R2good codes2179 r2block2179.2 := R2kgroup raw2179 (R2klink_ok (R2klink_ok (r2t583) (R2klink_ok (r2t584) (r2t585))) (R2klink_ok (R2klink_ok (r2t586) (r2t587)) (R2klink_ok (r2t588) (r2t589)))) (by decide +kernel)
  have r2t590_s0 : R2kok r2p590_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t590_s1 : R2kok r2p590_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t590 : R2kok r2p590 := R2klink_ok (r2t590_s0) (r2t590_s1)
  have r2t591_s0 : R2kok r2p591_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t591_s1 : R2kok r2p591_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t591 : R2kok r2p591 := R2klink_ok (r2t591_s0) (r2t591_s1)
  have r2t592_s0 : R2kok r2p592_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t592_s1 : R2kok r2p592_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t592 : R2kok r2p592 := R2klink_ok (r2t592_s0) (r2t592_s1)
  have r2t593_s0 : R2kok r2p593_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t593_s1 : R2kok r2p593_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t593 : R2kok r2p593 := R2klink_ok (r2t593_s0) (r2t593_s1)
  have r2t594_s0 : R2kok r2p594_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2ok2180 : R2good codes2180 r2block2180.2 := R2kgroup raw2180 (R2klink_ok (R2klink_ok (r2t590) (r2t591)) (R2klink_ok (r2t592) (R2klink_ok (r2t593) (r2t594_s0)))) (by decide +kernel)
  have r2t620_s0 : R2kok r2p620_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t620_s1 : R2kok r2p620_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t620 : R2kok r2p620 := R2klink_ok (r2t620_s0) (r2t620_s1)
  have r2t621_s0 : R2kok r2p621_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t621_s1 : R2kok r2p621_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t621 : R2kok r2p621 := R2klink_ok (r2t621_s0) (r2t621_s1)
  have r2t622 : R2kok r2p622 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t623 : R2kok r2p623 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t624 : R2kok r2p624 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t625_s0 : R2kok r2p625_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t625_s1 : R2kok r2p625_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t625 : R2kok r2p625 := R2klink_ok (r2t625_s0) (r2t625_s1)
  have r2t626_s0 : R2kok r2p626_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t626_s1 : R2kok r2p626_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t626 : R2kok r2p626 := R2klink_ok (r2t626_s0) (r2t626_s1)
  have r2t627 : R2kok r2p627 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t628_s0 : R2kok r2p628_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t628_s1 : R2kok r2p628_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t628_s2 : R2kok r2p628_s2 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t628 : R2kok r2p628 := R2klink_ok (r2t628_s0) (R2klink_ok (r2t628_s1) (r2t628_s2))
  have r2ok2182 : R2good codes2182 r2block2182.2 := R2kgroup raw2182 (R2klink_ok (R2klink_ok (R2klink_ok (r2t620) (r2t621)) (R2klink_ok (r2t622) (r2t623))) (R2klink_ok (R2klink_ok (r2t624) (r2t625)) (R2klink_ok (r2t626) (R2klink_ok (r2t627) (r2t628))))) (by decide +kernel)
  have r2t629_s0 : R2kok r2p629_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t629_s1 : R2kok r2p629_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t629 : R2kok r2p629 := R2klink_ok (r2t629_s0) (r2t629_s1)
  have r2t630_s0 : R2kok r2p630_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t630_s1 : R2kok r2p630_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t630 : R2kok r2p630 := R2klink_ok (r2t630_s0) (r2t630_s1)
  have r2t631_s0 : R2kok r2p631_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t631_s1 : R2kok r2p631_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t631 : R2kok r2p631 := R2klink_ok (r2t631_s0) (r2t631_s1)
  have r2t632_s0 : R2kok r2p632_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t632_s1 : R2kok r2p632_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t632 : R2kok r2p632 := R2klink_ok (r2t632_s0) (r2t632_s1)
  have r2t633_s0 : R2kok r2p633_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t633_s1 : R2kok r2p633_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t633 : R2kok r2p633 := R2klink_ok (r2t633_s0) (r2t633_s1)
  have r2t634_s0 : R2kok r2p634_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t634_s1 : R2kok r2p634_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t634 : R2kok r2p634 := R2klink_ok (r2t634_s0) (r2t634_s1)
  have r2ok2183 : R2good codes2183 r2block2183.2 := R2kgroup raw2183 (R2klink_ok (R2klink_ok (r2t629) (R2klink_ok (r2t630) (r2t631))) (R2klink_ok (r2t632) (R2klink_ok (r2t633) (r2t634)))) (by decide +kernel)
  have r2t653_s0 : R2kok r2p653_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t653_s1 : R2kok r2p653_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t653 : R2kok r2p653 := R2klink_ok (r2t653_s0) (r2t653_s1)
  have r2t654_s0 : R2kok r2p654_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t654_s1 : R2kok r2p654_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t654 : R2kok r2p654 := R2klink_ok (r2t654_s0) (r2t654_s1)
  have r2t655_s0 : R2kok r2p655_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t655_s1 : R2kok r2p655_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t655_s2 : R2kok r2p655_s2 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t655 : R2kok r2p655 := R2klink_ok (r2t655_s0) (R2klink_ok (r2t655_s1) (r2t655_s2))
  have r2t656_s0 : R2kok r2p656_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t656_s1 : R2kok r2p656_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t656 : R2kok r2p656 := R2klink_ok (r2t656_s0) (r2t656_s1)
  have r2t657_s0 : R2kok r2p657_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t657_s1 : R2kok r2p657_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t657 : R2kok r2p657 := R2klink_ok (r2t657_s0) (r2t657_s1)
  have r2t658_s0 : R2kok r2p658_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t658_s1 : R2kok r2p658_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t658 : R2kok r2p658 := R2klink_ok (r2t658_s0) (r2t658_s1)
  have r2ok2185 : R2good codes2185 r2block2185.2 := R2kgroup raw2185 (R2klink_ok (R2klink_ok (r2t653) (R2klink_ok (r2t654) (r2t655))) (R2klink_ok (r2t656) (R2klink_ok (r2t657) (r2t658)))) (by decide +kernel)
  have r2t659 : R2kok r2p659 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t660 : R2kok r2p660 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t661_s0 : R2kok r2p661_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t661_s1 : R2kok r2p661_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t661 : R2kok r2p661 := R2klink_ok (r2t661_s0) (r2t661_s1)
  have r2t662_s0 : R2kok r2p662_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t662_s1 : R2kok r2p662_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t662 : R2kok r2p662 := R2klink_ok (r2t662_s0) (r2t662_s1)
  have r2t663_s0 : R2kok r2p663_s0 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t663_s1 : R2kok r2p663_s1 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2t663 : R2kok r2p663 := R2klink_ok (r2t663_s0) (r2t663_s1)
  have r2t664 : R2kok r2p664 := R2knode_fast _ _ _ _ (by decide +kernel)
  have r2ok2186 : R2good codes2186 r2block2186.2 := R2kgroup raw2186 (R2klink_ok (R2klink_ok (r2t659) (R2klink_ok (r2t660) (r2t661))) (R2klink_ok (r2t662) (R2klink_ok (r2t663) (r2t664)))) (by decide +kernel)
  exact ⟨r2ok2154, ⟨r2ok2155, ⟨r2ok2156, ⟨r2ok2157, ⟨r2ok2158, ⟨r2ok2159, ⟨r2ok2160, ⟨r2ok2161, ⟨r2ok2162, ⟨r2ok2163, ⟨r2ok2164, ⟨r2ok2165, ⟨r2ok2166, ⟨r2ok2167, ⟨r2ok2168, ⟨r2ok2169, ⟨r2ok2170, ⟨r2ok2171, ⟨r2ok2172, ⟨r2ok2173, ⟨r2ok2174, ⟨r2ok2175, ⟨r2ok2176, ⟨r2ok2177, ⟨r2ok2178, ⟨r2ok2179, ⟨r2ok2180, ⟨r2ok2182, ⟨r2ok2183, ⟨r2ok2185, r2ok2186⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem r2ok2154 : R2good codes2154 r2block2154.2 := r2all_ok.1
theorem r2ok2155 : R2good codes2155 r2block2155.2 := (r2all_ok.2).1
theorem r2ok2156 : R2good codes2156 r2block2156.2 := ((r2all_ok.2).2).1
theorem r2ok2157 : R2good codes2157 r2block2157.2 := (((r2all_ok.2).2).2).1
theorem r2ok2158 : R2good codes2158 r2block2158.2 := ((((r2all_ok.2).2).2).2).1
theorem r2ok2159 : R2good codes2159 r2block2159.2 := (((((r2all_ok.2).2).2).2).2).1
theorem r2ok2160 : R2good codes2160 r2block2160.2 := ((((((r2all_ok.2).2).2).2).2).2).1
theorem r2ok2161 : R2good codes2161 r2block2161.2 := (((((((r2all_ok.2).2).2).2).2).2).2).1
theorem r2ok2162 : R2good codes2162 r2block2162.2 := ((((((((r2all_ok.2).2).2).2).2).2).2).2).1
theorem r2ok2163 : R2good codes2163 r2block2163.2 := (((((((((r2all_ok.2).2).2).2).2).2).2).2).2).1
theorem r2ok2164 : R2good codes2164 r2block2164.2 := ((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2165 : R2good codes2165 r2block2165.2 := (((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2166 : R2good codes2166 r2block2166.2 := ((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2167 : R2good codes2167 r2block2167.2 := (((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2168 : R2good codes2168 r2block2168.2 := ((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2169 : R2good codes2169 r2block2169.2 := (((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2170 : R2good codes2170 r2block2170.2 := ((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2171 : R2good codes2171 r2block2171.2 := (((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2172 : R2good codes2172 r2block2172.2 := ((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2173 : R2good codes2173 r2block2173.2 := (((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2174 : R2good codes2174 r2block2174.2 := ((((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2175 : R2good codes2175 r2block2175.2 := (((((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2176 : R2good codes2176 r2block2176.2 := ((((((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2177 : R2good codes2177 r2block2177.2 := (((((((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2178 : R2good codes2178 r2block2178.2 := ((((((((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2179 : R2good codes2179 r2block2179.2 := (((((((((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2180 : R2good codes2180 r2block2180.2 := ((((((((((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2182 : R2good codes2182 r2block2182.2 := (((((((((((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2183 : R2good codes2183 r2block2183.2 := ((((((((((((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2185 : R2good codes2185 r2block2185.2 := (((((((((((((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem r2ok2186 : R2good codes2186 r2block2186.2 := ((((((((((((((((((((((((((((((r2all_ok.2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2).2)
theorem pass2154 : verify sample2154 cert2154 = true := r2ok2154.2
theorem pass2155 : verify sample2155 cert2155 = true := r2ok2155.2
theorem pass2156 : verify sample2156 cert2156 = true := r2ok2156.2
theorem pass2157 : verify sample2157 cert2157 = true := r2ok2157.2
theorem pass2158 : verify sample2158 cert2158 = true := r2ok2158.2
theorem pass2159 : verify sample2159 cert2159 = true := r2ok2159.2
theorem pass2160 : verify sample2160 cert2160 = true := r2ok2160.2
theorem pass2161 : verify sample2161 cert2161 = true := r2ok2161.2
theorem pass2162 : verify sample2162 cert2162 = true := r2ok2162.2
theorem pass2163 : verify sample2163 cert2163 = true := r2ok2163.2
theorem pass2164 : verify sample2164 cert2164 = true := r2ok2164.2
theorem pass2165 : verify sample2165 cert2165 = true := r2ok2165.2
theorem pass2166 : verify sample2166 cert2166 = true := r2ok2166.2
theorem pass2167 : verify sample2167 cert2167 = true := r2ok2167.2
theorem pass2168 : verify sample2168 cert2168 = true := r2ok2168.2
theorem pass2169 : verify sample2169 cert2169 = true := r2ok2169.2
theorem pass2170 : verify sample2170 cert2170 = true := r2ok2170.2
theorem pass2171 : verify sample2171 cert2171 = true := r2ok2171.2
theorem pass2172 : verify sample2172 cert2172 = true := r2ok2172.2
theorem pass2173 : verify sample2173 cert2173 = true := r2ok2173.2
theorem pass2174 : verify sample2174 cert2174 = true := r2ok2174.2
theorem pass2175 : verify sample2175 cert2175 = true := r2ok2175.2
theorem pass2176 : verify sample2176 cert2176 = true := r2ok2176.2
theorem pass2177 : verify sample2177 cert2177 = true := r2ok2177.2
theorem pass2178 : verify sample2178 cert2178 = true := r2ok2178.2
theorem pass2179 : verify sample2179 cert2179 = true := r2ok2179.2
theorem pass2180 : verify sample2180 cert2180 = true := r2ok2180.2
theorem pass2182 : verify sample2182 cert2182 = true := r2ok2182.2
theorem pass2183 : verify sample2183 cert2183 = true := r2ok2183.2
theorem pass2185 : verify sample2185 cert2185 = true := r2ok2185.2
theorem pass2186 : verify sample2186 cert2186 = true := r2ok2186.2
end DiffWalk.Pruned
namespace DiffWalk.Cat.Fast
open Pruned
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2154 : zip codes2154 sample2154 = true := r2ok2154.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2155 : zip codes2155 sample2155 = true := r2ok2155.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2156 : zip codes2156 sample2156 = true := r2ok2156.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2157 : zip codes2157 sample2157 = true := r2ok2157.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2158 : zip codes2158 sample2158 = true := r2ok2158.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2159 : zip codes2159 sample2159 = true := r2ok2159.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2160 : zip codes2160 sample2160 = true := r2ok2160.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2161 : zip codes2161 sample2161 = true := r2ok2161.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2162 : zip codes2162 sample2162 = true := r2ok2162.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2163 : zip codes2163 sample2163 = true := r2ok2163.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2164 : zip codes2164 sample2164 = true := r2ok2164.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2165 : zip codes2165 sample2165 = true := r2ok2165.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2166 : zip codes2166 sample2166 = true := r2ok2166.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2167 : zip codes2167 sample2167 = true := r2ok2167.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2168 : zip codes2168 sample2168 = true := r2ok2168.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2169 : zip codes2169 sample2169 = true := r2ok2169.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2170 : zip codes2170 sample2170 = true := r2ok2170.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2171 : zip codes2171 sample2171 = true := r2ok2171.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2172 : zip codes2172 sample2172 = true := r2ok2172.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2173 : zip codes2173 sample2173 = true := r2ok2173.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2174 : zip codes2174 sample2174 = true := r2ok2174.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2175 : zip codes2175 sample2175 = true := r2ok2175.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2176 : zip codes2176 sample2176 = true := r2ok2176.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2177 : zip codes2177 sample2177 = true := r2ok2177.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2178 : zip codes2178 sample2178 = true := r2ok2178.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2179 : zip codes2179 sample2179 = true := r2ok2179.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2180 : zip codes2180 sample2180 = true := r2ok2180.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2182 : zip codes2182 sample2182 = true := r2ok2182.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2183 : zip codes2183 sample2183 = true := r2ok2183.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2185 : zip codes2185 sample2185 = true := r2ok2185.1
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 32768 in
theorem success2186 : zip codes2186 sample2186 = true := r2ok2186.1
end DiffWalk.Cat.Fast

namespace DiffWalk.Pruned
def AllData := ((((sample2154 ++ (sample2155 ++ sample2156)) ++ ((sample2157 ++ sample2158) ++ (sample2159 ++ sample2160))) ++ (((sample2161 ++ sample2162) ++ (sample2163 ++ sample2164)) ++ ((sample2165 ++ sample2166) ++ (sample2167 ++ sample2168)))) ++ ((((sample2169 ++ sample2170) ++ (sample2171 ++ sample2172)) ++ ((sample2173 ++ sample2174) ++ (sample2175 ++ sample2176))) ++ (((sample2177 ++ sample2178) ++ (sample2179 ++ sample2180)) ++ ((sample2182 ++ sample2183) ++ (sample2185 ++ sample2186)))))
theorem AllVerified : Closed AllData :=
  (combine (combine (combine (combine (close pass2154) (combine (close pass2155) (close pass2156))) (combine (combine (close pass2157) (close pass2158)) (combine (close pass2159) (close pass2160)))) (combine (combine (combine (close pass2161) (close pass2162)) (combine (close pass2163) (close pass2164))) (combine (combine (close pass2165) (close pass2166)) (combine (close pass2167) (close pass2168))))) (combine (combine (combine (combine (close pass2169) (close pass2170)) (combine (close pass2171) (close pass2172))) (combine (combine (close pass2173) (close pass2174)) (combine (close pass2175) (close pass2176)))) (combine (combine (combine (close pass2177) (close pass2178)) (combine (close pass2179) (close pass2180))) (combine (combine (close pass2182) (close pass2183)) (combine (close pass2185) (close pass2186))))))
end DiffWalk.Pruned
namespace DiffWalk.Cat.Fast
open Pruned
theorem coversAll : zip Codes AllData = true :=
  (append (append (append (append success2154 (append success2155 success2156)) (append (append success2157 success2158) (append success2159 success2160))) (append (append (append success2161 success2162) (append success2163 success2164)) (append (append success2165 success2166) (append success2167 success2168)))) (append (append (append (append success2169 success2170) (append success2171 success2172)) (append (append success2173 success2174) (append success2175 success2176))) (append (append (append success2177 success2178) (append success2179 success2180)) (append (append success2182 success2183) (append success2185 success2186)))))
end DiffWalk.Cat.Fast

section
namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem graph_sound (t : Nat) : (graph t).Sound := by
  exact sound5
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem graph_full (t : Nat) :
    (graph t).allCliques 3 = (listTab t).triples ∧
    (graph t).allCliques 4 = (listTab t).quads := by
  exact ⟨all5_3,all5_4⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
def Cross (u v m : Nat) :=
  ∀ i < 5, ∀ j < 5,
    compatible i (col u i) (J.Cut.Ordered.Two.Local.level m (sym u i)) j (col v j) (2*sym v j+1) = true
variable {G F : GraphTable} {B : Masks} {m x y : Nat}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem bounded (a : G.Sound) (hx : x < G.n) :
    ∀ i < 5, col (G.get x) i < 5 ∧ sym (G.get x) i < 5 := by
  have p := a.rows
  simp only [checkRows,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at p
  exact fun _ hi => (p x hx _ hi).1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem cross_bit (a : G.Sound) (b : F.Sound) (ok : test B F = true)
    (vm : ValidMap m) (hx : x < G.n) (hy : y < F.n)
    (h : Cross (G.get x) (F.get y) m) :
    (adjacent B F.n m (G.get x)).testBit y = true := by
  have rows := b.rows
  simp only [checkRows,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq] at rows
  simp only [test,List.all_eq_true,List.mem_range,beq_iff_eq] at ok
  have step (i : Nat) (hi : i < 5) : (item B F.n m (G.get x) i).testBit y = true := by
    have acc (j : Nat) (hj : j < 5) :
        (acceptAt F i (col (G.get x) i) (J.Cut.Ordered.Two.Local.level m (sym (G.get x) i)) j).testBit y = true := by
      obtain ⟨⟨hc,hs⟩,hr⟩ := rows y hy j hj
      unfold acceptAt
      apply union_mem hc
      apply union_mem hs
      rw [if_pos (h i hi j hj)]
      exact hr
    unfold item
    have pr := bounded a hx i hi
    rw [ok _ hi _ pr.1 _ (vm _ pr.2)]
    simp only [expectAt,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨⟨⟨acc 0 (by decide),acc 1 (by decide)⟩,acc 2 (by decide)⟩,
      acc 3 (by decide)⟩,acc 4 (by decide)⟩
  simp only [adjacent,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨⟨⟨step 0 (by decide),step 1 (by decide)⟩,step 2 (by decide)⟩,
    step 3 (by decide)⟩,step 4 (by decide)⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem common_small (xs : List Nat) :
    common B G F m xs < 2^F.n := by
  induction xs with
  | nil => exact initial_lt
  | cons x xs ih => rw [common]; exact Nat.lt_of_le_of_lt Nat.and_le_right ih
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem pairs_mem {L R : List Nat} {d : Nat}
    (a : G.Sound) (b : F.Sound) (ok : test B F = true)
    (l : G.Clique L) (r : F.Clique R)
    (hd : R.length = d) (vm : ValidMap m)
    (h : ∀ i ∈ L, ∀ j ∈ R, Cross (G.get i) (F.get j) m)
    {T : List (List Nat)} (ht : L ∈ T) : (L,R) ∈ pairs B G F m d T := by
  refine List.mem_flatMap.mpr ⟨L,ht,List.mem_map.mpr ⟨R,?_,rfl⟩⟩
  apply r.visit b hd (common_small _)
  intro j hj
  have step (S : List Nat) (hs : ∀ i ∈ S, i ∈ L) :
      (common B G F m S).testBit j = true := by
    induction S with
    | nil =>
      rw [common,GraphTable.initial,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact r.bounds j hj
    | cons i S ih =>
      rw [common,Nat.testBit_and,Bool.and_eq_true]
      have hi := hs i (by simp)
      exact ⟨cross_bit a b ok vm (l.bounds i hi) (r.bounds j hj) (h i hi j hj),
        ih (fun k hk => hs k (List.mem_cons_of_mem _ hk))⟩
  exact step L (fun _ h' => h')
variable {a b : Wing} {L R : List Nat} {M : Nat → Masks}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem respected (h : respects a b = true) : ValidMap a.cross := by
  intro i hi
  have v := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at v
  exact of_decide_eq_true v.1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem joins_mem (ok : ∀ t, test (M t) (graph t) = true)
    (ab : respects a b = true) (ba : respects b a = true)
    (l : a.g.Clique L) (r : b.g.Clique R)
    (sz : L.length + R.length = 6) (lo : 2 ≤ R.length) (hi : R.length ≤ 4)
    (lr : ∀ i ∈ L, ∀ j ∈ R, Cross (a.g.get i) (b.g.get j) a.cross)
    (rl : ∀ j ∈ R, ∀ i ∈ L, Cross (b.g.get j) (a.g.get i) b.cross) :
    (L,R) ∈ joined M a b := by
  have u : a.g.Sound := graph_sound a.t
  have v : b.g.Sound := graph_sound b.t
  have t₁ : a.g.allCliques 3 = a.c.triples := (graph_full a.t).1
  have t₂ : a.g.allCliques 4 = a.c.quads := (graph_full a.t).2
  have t₃ : b.g.allCliques 4 = b.c.quads := (graph_full b.t).2
  rw [joined,List.mem_append,List.mem_append]
  rcases (show R.length = 2 ∨ R.length = 3 ∨ R.length = 4 by omega) with e|e|e
  · right
    exact pairs_mem u v (ok _) l r e (respected ab) lr (by rw [← t₂]; exact l.all u (by omega))
  · left; right
    exact pairs_mem u v (ok _) l r e (respected ab) lr (by rw [← t₁]; exact l.all u (by omega))
  left; left
  exact List.mem_map.mpr ⟨(R,L),pairs_mem v u (ok _) r l (by omega) (respected ba) rl
    (by rw [← t₃]; exact r.all v e),rfl⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem scan_hit {ms cs gs : List Nat} (ok : scan ms cs gs = true)
    (hm : m ∈ ms) :
    (∃ r, rect m r = true) ∨ skipA m = true ∨ (∃ n ∈ gs, ∃ c, aligns m n c = true) := by
  induction ms generalizing cs gs with
  | nil => simp at hm
  | cons x ms ih =>
    cases cs with
    | nil => simp [scan] at ok
    | cons c cs =>
      by_cases hc : c < 262144
      · by_cases hs : skipA x = true
        · simp only [scan,hc,hs,↓reduceIte] at ok
          rcases List.mem_cons.mp hm with h|h
          · subst m; exact .inr (.inl hs)
          exact ih ok h
        · cases gs with
          | nil => simp [scan,hc,hs] at ok
          | cons n ns =>
            simp only [scan,hc,hs,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at ok
            rcases List.mem_cons.mp hm with h|h
            · subst m; exact .inr (.inr ⟨n,List.mem_cons_self,c,ok.1⟩)
            rcases ih ok.2 h with f|sk|⟨k,hk,g⟩
            · exact .inl f
            · exact .inr (.inl sk)
            exact .inr (.inr ⟨k,List.mem_cons_of_mem _ hk,g⟩)
      simp only [scan,hc,↓reduceIte,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hm with h|h
      · subst m; exact .inl ⟨square c,ok.1⟩
      exact ih ok.2 h
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable
open Projection Function Finset
open scoped Classical
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
abbrev Symbols := H → I → I
structure Proper (a : Wing) (d : Nat) : Prop where
  kind : a.t = 5
  labels : (List.range 5).map a.code = ((hist d).erase a.u).erase a.v
  inc : ∀ i < 5, ∀ j < 5, i < j → a.lift i < a.lift j
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem proper {a : Wing} {d : Nat} (ok : a.valid d = true) : Proper a d := by
  simp only [Wing.valid,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Proper.order {a : Wing} {d : Nat} (z : Proper a d)
    {i j : Nat} (hi : i < 5) (hj : j < 5) :
    a.lift i ≤ a.lift j ↔ i ≤ j := by
  rcases lt_trichotomy i j with e|e|e
  · have := z.inc _ hi _ hj e
    omega
  · subst j; simp
  have := z.inc _ hj _ hi e
  omega
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Wing.col5 (a : Wing) : I := if a.outer then 5 else 6
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Wing.col6 (a : Wing) : I := if a.outer then 6 else 5
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Wing.Uses (a : Wing) (p : Fam) (h : H) :=
  p h 5 = a.col5 ∧ p h 6 = a.col6
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Wing.Ends (a : Wing) (s : Symbols) (h : H) :=
  (s h 5).val = a.u ∧ (s h 6).val = a.v
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Histogram (d : I) (s : Symbols) :=
  ∀ h, ∃ q : Equiv.Perm I, ∀ i, s h i = J.Cut.Projected.level d (q i)
structure Setup (z : Scene) (p : Fam) (s : Symbols) (d : I) : Prop where
  a : Proper z.a d.val
  b : Proper z.b d.val
  ab : respects z.a z.b = true
  ba : respects z.b z.a = true
  both : ∀ h, z.a.Uses p h ∨ z.b.Uses p h
  left : ∀ h, z.a.Uses p h → z.a.Ends s h
  right : ∀ h, z.b.Uses p h → z.b.Ends s h
  total : (univ.filter (z.a.Uses p)).card + (univ.filter (z.b.Uses p)).card = 6
  lo : 2 ≤ (univ.filter (z.b.Uses p)).card
  hi : (univ.filter (z.b.Uses p)).card ≤ 4
structure Inventory (D : List Scene) : Prop where
  all : D.map Scene.key = keys
  valid : D.all Scene.valid = true
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Inventory.find {D : List Scene} (iv : Inventory D)
    (d a b c e : I) (ord : allowed d.val a.val b.val c.val e.val = true) :
    ∃ z ∈ D, z.key = (d.val,a.val,b.val,c.val,e.val) := by
  have hm : (d.val,a.val,b.val,c.val,e.val) ∈ keys :=
    List.mem_flatMap.mpr ⟨d.val,List.mem_range.mpr d.isLt,
    List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt,
    List.mem_flatMap.mpr ⟨b.val,List.mem_range.mpr b.isLt,
    List.mem_flatMap.mpr ⟨c.val,List.mem_range.mpr c.isLt,
    List.mem_filterMap.mpr ⟨e.val,List.mem_range.mpr e.isLt,if_pos ord⟩⟩⟩⟩⟩
  rw [← iv.all] at hm
  exact List.mem_map.mp hm
variable {p : Fam} {s : Symbols} {d : I} {D : List Scene}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem admissible (levels : Histogram d s) (pair : Classes p)
    (hd : d.val = 6)
    {a b c e : I} (ab : a < b) (ac : a < c) (be : b < e) (ce : c < e)
    (kind : ∀ h, (p h 5 = 5 ∧ p h 6 = 6 ∧ s h 5 = a ∧ s h 6 = e) ∨
      (p h 5 = 6 ∧ p h 6 = 5 ∧ s h 5 = b ∧ s h 6 = c))
    (hpart : max b.val c.val = 5 ∧ min b.val c.val ≤ 2) :
    allowed d.val a.val b.val c.val e.val = true := by
  let U := univ.filter fun h => p h 5 = 5
  have sizes : 2 ≤ U.card ∧ U.card ≤ 4 := pair
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < U.card by omega)
  have count : (univ \ U).card = 6 - U.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (univ \ U).card by omega)
  have left := (kind h).resolve_right (fun bad =>
    (show (5:I) ≠ 6 by decide) ((mem_filter.mp hh).2.symm.trans bad.1))
  have right := (kind k).resolve_left (fun bad =>
    (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _,bad.1⟩))
  obtain ⟨q,qs⟩ := levels h
  obtain ⟨u,us⟩ := levels k
  have final : ∀ d i : I, (J.Cut.Projected.level d i).val < 6 ∨ d.val = 6 := by decide
  have tie : ∀ d i j : I, i ≠ j → J.Cut.Projected.level d i = J.Cut.Projected.level d j →
      J.Cut.Projected.level d i = d := by decide
  refine decide_eq_true ⟨hd,ab,ac,be,ce,?_,?_,hpart⟩
  · rw [← right.2.2.1,← right.2.2.2,us,us]
    by_cases z : J.Cut.Projected.level d (u 5) = J.Cut.Projected.level d (u 6)
    · exact .inr (congrArg Fin.val (tie d _ _ (u.injective.ne (by decide)) z))
    exact .inl (fun e => z (Fin.ext e))
  rw [← left.2.2.2,qs]
  exact final _ _
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Inventory.choose (iv : Inventory D) (f : Profile 5 p s) (pair : Classes p)
    (hd : d.val = 6)
    (hpart : ∀ a b c e : I, a < b → a < c → b < e → c < e →
      (∀ h, (p h 5 = 5 ∧ p h 6 = 6 ∧ s h 5 = a ∧ s h 6 = e) ∨
        (p h 5 = 6 ∧ p h 6 = 5 ∧ s h 5 = b ∧ s h 6 = c)) →
      max b.val c.val = 5 ∧ min b.val c.val ≤ 2)
    (levels : Histogram d s) : ∃ z ∈ D, Setup z p s d := by
  obtain ⟨a,b,c,e,ab,ac,be,ce,kind⟩ := f.small_pair pair
  obtain ⟨z,hz,eq⟩ := iv.find d a b c e (admissible levels pair hd ab ac be ce kind (hpart a b c e ab ac be ce kind))
  have ok := List.all_eq_true.mp iv.valid z hz
  simp only [Scene.key,Prod.mk.injEq] at eq
  simp only [Scene.valid,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨outer,inner⟩,v₁⟩,v₂⟩,lr⟩,rl⟩ := ok
  have inner' : z.b.outer = false := by
    cases h : z.b.outer
    · rfl
    rw [h] at inner
    contradiction
  rw [eq.1] at v₁ v₂
  have first (h) : z.a.Uses p h ↔ p h 5 = 5 := by
    simp only [Wing.Uses,Wing.col5,Wing.col6,outer,if_true]
    refine ⟨And.left,fun g => ⟨g,?_⟩⟩
    exact ((kind h).resolve_right (fun b =>
      (show (5:I) ≠ 6 by decide) (g.symm.trans b.1))).2.1
  have last (h) : z.b.Uses p h ↔ ¬ p h 5 = 5 := by
    simp only [Wing.Uses,Wing.col5,Wing.col6,inner',Bool.false_eq_true,if_false]
    exact ⟨fun g k => (show (5:I) ≠ 6 by decide) (k.symm.trans g.1),
      fun k => ((kind h).resolve_left (fun g => k g.1)).imp id And.left⟩
  have left : univ.filter (z.a.Uses p) = univ.filter fun h => p h 5 = 5 := by
    ext h; simp only [mem_filter,first]
  have right : univ.filter (z.b.Uses p) = univ.filter fun h => ¬p h 5 = 5 := by
    ext h; simp only [mem_filter,last]
  have tot := card_filter_add_card_filter_not (s := (univ : Finset H)) (fun h => p h 5 = 5)
  rw [card_univ,Fintype.card_fin] at tot
  change 2 ≤ (univ.filter fun h => p h 5 = 5).card ∧
    (univ.filter fun h => p h 5 = 5).card ≤ 4 at pair
  refine ⟨z,hz,proper v₁,proper v₂,lr,rl,?_,?_,?_,by rw [left,right];exact tot,
    by rw [right];omega,by rw [right];omega⟩
  · intro h
    rw [first,last]
    exact em _
  · intro h hh
    have u := (kind h).resolve_right (fun g =>
      (show (5:I) ≠ 6 by decide) (((first h).mp hh).symm.trans g.1))
    rw [Wing.Ends,eq.2.1,eq.2.2.2.2,u.2.2.1,u.2.2.2]
    exact ⟨rfl,rfl⟩
  intro h hh
  have u := (kind h).resolve_left (fun g => (last h).mp hh g.1)
  rw [Wing.Ends,eq.2.2.1,eq.2.2.2.1,u.2.2.1,u.2.2.2]
  exact ⟨rfl,rfl⟩
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local
open J.Cut.Ordered.Two.Local.GraphTable
open Projection Function
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def packFive : List ℕ → ℕ
  | [] => 0
  | x::xs => x + 8*packFive xs
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem pack_lt {L : List ℕ} (h : ∀ x ∈ L, x < 8) : packFive L < 8^L.length := by
  induction L with
  | nil => decide
  | cons x L ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [packFive,List.length_cons,pow_succ]
    omega
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem pack_get {L : List ℕ} (h : ∀ x ∈ L, x < 8) {k : ℕ} (hk : k < L.length) :
    coord (packFive L) k = L[k] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons x L ih =>
    have a := h x (by simp)
    cases k with
    | zero => simp [coord,packFive,Nat.mod_eq_of_lt a]
    | succ k =>
      rw [List.getElem_cons_succ,← ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by simpa using hk)]
      simp only [coord,packFive,Nat.shiftRight_eq_div_pow]
      rw [Nat.mul_succ 3 k,pow_add,Nat.mul_comm _ (2^3),← Nat.div_div_eq_div_mul]
      have e : (x + 8 * packFive L) / 2^3 = packFive L := by omega
      rw [e]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem union_exists {f : ℕ → ℕ} {n j : ℕ} (b : (union f n).testBit j = true) :
    ∃ i < n, (f i).testBit j = true := by
  induction n with
  | zero => simp [union] at b
  | succ n ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true] at b
    rcases b with e|e
    · obtain ⟨i,hi,h⟩ := ih e
      exact ⟨i,by omega,h⟩
    exact ⟨n,by omega,e⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def Increases (p s : ℕ) :=
  ∀ i < 5, ∀ j < 5, i < j → coord p i < coord p j → coord s i < coord s j
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem increases_mask {p s : ℕ} (h : Increases p s) : ups p &&& ups s = ups p := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_and]
  by_cases b : (ups p).testBit r = true
  · have z : (ups s).testBit r = true := by
      obtain ⟨i,hi,k⟩ := union_exists b
      obtain ⟨j,hj,w⟩ := union_exists k
      split at w
      · rename_i e
        apply union_mem hi
        apply union_mem hj
        rw [if_pos ⟨e.1,h _ hi _ hj e.1 e.2⟩]
        exact w
      simp at w
    rw [b,z]; decide
  simp [b]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem enumerate_mem {p s : ℕ} {P S : List ℕ}
    (hp : p ∈ P) (hs : s ∈ S) (h : Increases p s) :
    p+32768*s ∈ enumerate P S :=
  List.mem_flatMap.mpr ⟨s,hs,List.mem_filterMap.mpr ⟨p,hp,if_pos (increases_mask h)⟩⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def complete (t : ℕ) (L : List ℕ) :=
  (List.range 5).permutations'.all fun xs => L.contains (packFive (xs.map (locals t)))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem complete_mem {t : ℕ} {L : List ℕ} (h : complete t L = true) {xs : List ℕ}
    (p : xs.Perm (List.range 5)) : packFive (xs.map (locals t)) ∈ L := by
  have b := List.all_eq_true.mp h xs (List.mem_permutations'.mpr p)
  exact List.contains_iff_mem.mp b
structure Atlas (G : GraphTable) (t : ℕ) (P S : List ℕ) : Prop where
  ok : G.Sound
  pp : complete 5 P = true
  ss : complete t S = true
  table : (List.range G.n).map G.get = enumerate P S
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem Atlas.find {G : GraphTable} {t : ℕ} {P S : List ℕ} (A : Atlas G t P S)
    {p s : List ℕ} (hp : p.Perm (List.range 5)) (hs : s.Perm (List.range 5))
    (inc : Increases (packFive p) (packFive (s.map (locals t)))) :
    ∃ i < G.n, G.get i = packFive p + 32768*packFive (s.map (locals t)) := by
  have e : p.map (locals 5) = p := by
    refine (List.map_congr_left ?_).trans (List.map_id p)
    intro j hj
    have w := List.mem_range.mp (hp.mem_iff.mp hj)
    exact if_neg (by omega)
  have pp := complete_mem A.pp hp
  rw [e] at pp
  have m := enumerate_mem pp (complete_mem A.ss hs) inc
  rw [← A.table] at m
  obtain ⟨i,hi,z⟩ := List.mem_map.mp m
  exact ⟨i,List.mem_range.mp hi,z⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def start (i : Fin 5) : I := ⟨i.val,by omega⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem start_inj : Injective start := fun i j e => Fin.ext (show (start i).val = (start j).val from congrArg Fin.val e)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def seq5 (σ : Equiv.Perm (Fin 5)) := List.ofFn fun i => (σ i).val
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem seq_perm (σ : Equiv.Perm (Fin 5)) : (seq5 σ).Perm (List.range 5) := by
  have e : List.ofFn (@Fin.val 5) = List.range 5 := by decide
  rw [← e]
  exact σ.ofFn_comp_perm Fin.val
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem seq_get (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    coord (packFive (seq5 σ)) i.val = (σ i).val := by
  have b : ∀ x ∈ seq5 σ, x < 8 := fun _ hx => (List.mem_range.mp
    ((seq_perm σ).mem_iff.mp hx)).trans (by decide)
  rw [pack_get b (k:=i.val) (by simpa only [seq5,List.length_ofFn] using i.isLt)]
  fin_cases i <;> rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem digits_lt {L : List ℕ} {w : ℕ} (h : ∀ x ∈ L, x < 2^w) :
    digits w L < 2^(w * L.length) := by
  induction L with
  | nil => simp [digits]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
    rw [digits,List.length_cons,Nat.mul_succ,pow_add,mul_comm (2^(w*xs.length)) _]
    have d := Nat.mul_le_mul_left (2^w) b
    calc x + 2^w * digits w xs < 2^w + 2^w * digits w xs := Nat.add_lt_add_right a _
         _ = 2^w * (digits w xs + 1) := by ring
         _ ≤ _ := d
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem digits_get {L : List ℕ} {w k : ℕ} (h : ∀ x ∈ L, x < 2^w) (hk : k < L.length) :
    digits w L / 2^(w*k) % 2^w = L[k] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    have a := h x (by simp)
    cases k with
    | zero => simp [digits,Nat.mod_eq_of_lt a]
    | succ k =>
      rw [List.getElem_cons_succ,digits,Nat.mul_succ,pow_add,Nat.mul_comm _ (2^w),
        ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt a,zero_add]
      exact ih (fun u hu => h _ (List.mem_cons_of_mem _ hu)) (by simpa using hk)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem message_member (L : List ℕ) (size : L.length = 6)
    (b : ∀ x ∈ L, x < 2^42) {x : ℕ} (hx : x ∈ L) :
    ∃ j : H, ∀ i : I, (digits 42 L >>> (6*(7*j.val+i.val))) % 64 = x / 2^(6*i.val) % 64 := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  have z := digits_get b hj
  refine ⟨⟨j,by omega⟩,fun i => ?_⟩
  change (digits 42 L >>> (6*(7*j+i.val))) % 64 = _
  rw [Nat.shiftRight_eq_div_pow,show 6*(7*j+i.val) = 42*j+6*i.val by omega,pow_add,
    ← Nat.div_div_eq_div_mul,← z]
  have div : 2^(6*i.val)*64 ∣ 2^42 := by
    rw [show 64 = 2^6 by decide,← pow_add]
    exact pow_dvd_pow _ (by omega)
  have lookup (y : ℕ) : y / 2^(6*i.val) % 64 = y % 2^42 / 2^(6*i.val) % 64 := by
    rw [← Nat.mod_mul_right_div_self y,← Nat.mod_mul_right_div_self (y % 2^42),Nat.mod_mod_of_dvd _ div]
  exact lookup _
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem perm5_complete : complete 5 perm5 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem atlas5 : Atlas tab5 5 perm5 perm5 := by
  exact ⟨sound5,perm5_complete,by decide +kernel,enumeration5⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
def codes (_ : ℕ) := perm5
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem atlas {t : ℕ} (ht : t = 5) :
    Atlas (graph t) t perm5 (codes t) := by subst ht; exact atlas5
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable
open Projection Function Finset
open scoped Classical
variable {p : Fam} {s : Symbols} {d : I} {a b : Wing} {h k : H}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def front (v : I → I) := List.ofFn fun i : Fin 5 => (v (start i)).val
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem prefix_hist (levels : Histogram d s) (ends : a.Ends s h) :
    (front (s h)).Perm (((hist d.val).erase a.u).erase a.v) := by
  obtain ⟨q,eq⟩ := levels h
  let f (i : I) := (J.Cut.Projected.level d i).val
  have hist_eq : List.ofFn f = hist d.val := by
    unfold f
    fin_cases d <;> decide
  have perm : (List.ofFn (fun i : I => (s h i).val)).Perm (hist d.val) := by
    have e : (fun i : I => (s h i).val) = f ∘ q := funext fun i => congrArg Fin.val (eq i)
    rw [e,← hist_eq]
    exact q.ofFn_comp_perm f
  have form : List.ofFn (fun i : I => (s h i).val) =
      front (s h) ++ [a.u,a.v] := by
    rw [← ends.1,← ends.2]
    rfl
  rw [form] at perm
  have r : (a.u :: a.v :: front (s h)).Perm (hist d.val) :=
    (List.perm_append_comm (l₁:=[a.u,a.v]) (l₂:=front (s h))).trans perm
  exact (List.cons_perm_iff_perm_erase.mp (List.cons_perm_iff_perm_erase.mp r).2).2
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem lift_perm {xs zs : List Nat} {F : Nat → Nat} (x : xs.Perm (zs.map F)) :
    ∃ ys : List Nat, xs = ys.map F ∧ ys.Perm zs := by
  have eq := congrFun (congrFun (List.eq_map_comp_perm F) xs) zs
  exact Eq.mpr eq x
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem row_perm (f : Profile 5 p s) (h : H) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i, (σ i).val = (p h (start i)).val := by
  let g (i : Fin 5) : Fin 5 := ⟨(p h (start i)).val,(f.cut h _).mpr i.isLt⟩
  have inj : Injective g := by
    intro i j eq
    apply start_inj
    apply (p h).injective
    exact Fin.ext (show (g i).val = (g j).val from congrArg Fin.val eq)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj),fun _ => rfl⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem compact {xs : List Nat} (a : Wing) (v : I → I)
    (perm : xs.Perm (List.range 5)) (eq : front v = xs.map a.code)
    (i : Fin 5) :
    coord (packFive (xs.map (locals a.t))) i.val < 5 ∧
      a.lift (coord (packFive (xs.map (locals a.t))) i.val) = (v (start i)).val := by
  have small : ∀ x ∈ xs.map (locals a.t), x < 5 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hy' := List.mem_range.mp (perm.mem_iff.mp hy)
    unfold locals
    split <;> omega
  have len : xs.length = 5 := perm.length_eq.trans List.length_range
  have hi : i.val < (xs.map (locals a.t)).length := by rw [List.length_map,len]; exact i.isLt
  rw [pack_get (fun x hx => (small x hx).trans (by decide)) hi]
  refine ⟨small _ (List.getElem_mem hi),?_⟩
  have get := congrArg (fun ys : List Nat => ys[i.val]?) eq
  have h₁ : i.val < (front v).length := by rw [front,List.length_ofFn]; exact i.isLt
  have h₂ : i.val < (xs.map a.code).length := by rw [List.length_map,len]; exact i.isLt
  rw [List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,Option.some.injEq] at get
  simp only [List.getElem_map,front,List.getElem_ofFn] at get
  rw [List.getElem_map]
  exact get.symm
structure Represents (a : Wing) (p : Fam) (s : Symbols) (x : Nat) (h : H) : Prop where
  uses : a.Uses p h
  ends : a.Ends s h
  columns : ∀ i : Fin 5, col x i.val = (p h (start i)).val
  symbols : ∀ i : Fin 5, a.lift (sym x i.val) = (s h (start i)).val
  limit : ∀ i : Fin 5, sym x i.val < 5
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem locate (f : Profile 5 p s) (levels : Histogram d s) (z : Proper a d.val)
    (uses : a.Uses p h) (ends : a.Ends s h) :
    ∃ x < a.g.n, Represents a p s (a.g.get x) h := by
  obtain ⟨σ,eq⟩ := row_perm f h
  have perm := prefix_hist levels ends
  rw [← z.labels] at perm
  obtain ⟨xs,e,r⟩ := lift_perm perm
  have info := compact a (s h) r e
  have inc : Increases (packFive (seq5 σ)) (packFive (xs.map (locals a.t))) := by
    intro i hi j hj ij lt
    let x : Fin 5 := ⟨i,hi⟩
    let y : Fin 5 := ⟨j,hj⟩
    rw [seq_get σ x,seq_get σ y,eq,eq] at lt
    have ord : p h (start x) < p h (start y) := lt
    have same : ((start x).val < 5 ↔ (start y).val < 5) := iff_of_true hi hj
    have up := f.increasing h h (start x) (start y) same
      (show start x ≤ start y from Nat.le_of_lt ij) ord.le (.inr ord.ne)
    have num : (s h (start x)).val < (s h (start y)).val := up
    rw [← (info x).2,← (info y).2] at num
    exact lt_of_not_ge (fun rev => (not_le_of_gt num) ((z.order (info y).1 (info x).1).mpr rev))
  obtain ⟨u,hu,w⟩ := (atlas z.kind).find (seq_perm σ) r inc
  have small : packFive (seq5 σ) < 32768 := by
    have bnd := pack_lt (L:=seq5 σ) (fun _ hx =>
      (List.mem_range.mp ((seq_perm σ).mem_iff.mp hx)).trans (by decide))
    have len : (seq5 σ).length = 5 := List.length_ofFn
    rw [len] at bnd
    exact bnd
  have l : a.g.get u % 32768 = packFive (seq5 σ) := by
    change (graph a.t).get u % 32768 = _
    rw [w]; omega
  have t : a.g.get u / 32768 = packFive (xs.map (locals a.t)) := by
    change (graph a.t).get u / 32768 = _
    rw [w]; omega
  refine ⟨u,hu,uses,ends,?_,?_,?_⟩
  · intro i; rw [col,l,seq_get,eq]
  · intro i; rw [sym,t]; exact (info i).2
  intro i; rw [sym,t]; exact (info i).1
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable
open Projection Function Finset
open scoped Classical
variable {p : Fam} {s : Symbols} {d : I} {a b : Wing} {h k : H}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem compatible_move {i j p q s t p' q' s' t' : Nat}
    (ok : compatible i p s j q t = true)
    (le : p ≤ q ↔ p' ≤ q') (ge : q ≤ p ↔ q' ≤ p')
    (u : s ≤ t ↔ s' ≤ t') (v : t ≤ s ↔ t' ≤ s') :
    compatible i p' s' j q' t' = true := by
  have e : p' = q' ↔ p = q := by omega
  have b : (s' == t') = (s == t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    omega
  have w : decide (s' < t') = decide (s < t) := decide_eq_decide.mpr (by omega)
  have z : decide (t' < s') = decide (t < s) := decide_eq_decide.mpr (by omega)
  simp only [compatible,e,← le,← ge,b,w,z]
  exact ok
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem compatible_old (f : Profile 5 p s) (h k : H) (i j : Fin 5) :
    compatible i.val (p h (start i)).val (s h (start i)).val
      j.val (p k (start j)).val (s k (start j)).val = true := by
  rw [compatible]
  split
  · rename_i e
    have same : i = j := Fin.ext e.1
    subst j
    exact beq_iff_eq.mpr (congrArg Fin.val (f.same h k _ (Fin.ext e.2)))
  rename_i ne
  split
  · rename_i g
    have different : start i ≠ start j ∨ p h (start i) ≠ p k (start j) := by
      by_contra! he
      exact ne ⟨congrArg Fin.val (start_inj he.1),congrArg Fin.val he.2⟩
    exact decide_eq_true (f.increasing h k (start i) (start j) (iff_of_true i.isLt j.isLt)
      g.1 g.2 different)
  split
  · rename_i g
    have different : start j ≠ start i ∨ p k (start j) ≠ p h (start i) := by
      by_contra! he
      exact ne ⟨congrArg Fin.val (start_inj he.1.symm),congrArg Fin.val he.2.symm⟩
    exact decide_eq_true (f.increasing k h (start j) (start i) (iff_of_true j.isLt i.isLt)
      g.1 g.2 different)
  rfl
variable {x y : Nat} {L R : List Nat}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Represents.local_edge (f : Profile 5 p s) (proper : Proper a d.val)
    (u : Represents a p s x h) (v : Represents a p s y k) :
    Related x y localMap := by
  have lk : ∀ i : Fin 5, J.Cut.Ordered.Two.Local.level localMap i.val = 2*i.val+1 := by decide
  intro i hi j hj
  let r : Fin 5 := ⟨i,hi⟩
  let w : Fin 5 := ⟨j,hj⟩
  have sm := (f.cut h (start r)).mpr hi
  have cmp : J.Cut.Ordered.Two.Local.level localMap (p h (start r)).val = 2 * (p h (start r)).val + 1 := lk ⟨_,sm⟩
  rw [u.columns r,v.columns w,cmp]
  apply compatible_move (compatible_old f h k r w)
  · omega
  · omega
  · rw [← u.symbols r,← v.symbols w]
    exact proper.order (u.limit r) (v.limit w)
  rw [← u.symbols r,← v.symbols w]
  exact proper.order (v.limit w) (u.limit r)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Represents.cross_edge (f : Profile 5 p s) (ok : respects a b = true)
    (u : Represents a p s x h) (v : Represents b p s y k) :
    Cross x y a.cross := by
  simp only [respects,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,decide_eq_decide] at ok
  intro i hi j hj
  let r : Fin 5 := ⟨i,hi⟩
  let w : Fin 5 := ⟨j,hj⟩
  have edge := (ok _ (u.limit r)).2 _ (v.limit w)
  rw [u.columns r,v.columns w]
  apply compatible_move (compatible_old f h k r w) Iff.rfl Iff.rfl
  · rw [← u.symbols r,← v.symbols w]
    exact edge.1.symm
  rw [← u.symbols r,← v.symbols w]
  exact edge.2.symm
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Represents.unique (r : Regular p)
    (u : Represents a p s x h) (v : Represents a p s x k) : h = k := by
  apply r.distinct
  apply Equiv.ext
  intro i
  by_cases hi : i.val < 5
  · exact Fin.ext ((u.columns ⟨i.val,hi⟩).symm.trans (v.columns ⟨i.val,hi⟩))
  have last : ∀ i : I, ¬i.val < 5 → i = 5 ∨ i = 6 := by decide
  rcases last _ hi with rfl|rfl
  · exact u.uses.1.trans v.uses.1.symm
  exact u.uses.2.trans v.uses.2.symm
structure Grouped (a : Wing) (p : Fam) (s : Symbols) (L : List Nat) : Prop where
  clique : a.g.Clique L
  hit : ∀ i ∈ L, ∃ h, Represents a p s (a.g.get i) h
  total : ∀ h, a.Uses p h → ∃ i ∈ L, Represents a p s (a.g.get i) h
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Grouped.cross_edges (f : Profile 5 p s) (ok : respects a b = true)
    (u : Grouped a p s L) (v : Grouped b p s R) :
    ∀ i ∈ L, ∀ j ∈ R, Cross (a.g.get i) (b.g.get j) a.cross := by
  intro i hi j hj
  obtain ⟨h,w⟩ := u.hit i hi
  obtain ⟨k,z⟩ := v.hit j hj
  exact w.cross_edge f ok z
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem group (f : Profile 5 p s) (reg : Regular p) (levels : Histogram d s)
    (z : Proper a d.val) (ends : ∀ h, a.Uses p h → a.Ends s h) :
    ∃ L, Grouped a p s L ∧ L.length = (univ.filter (a.Uses p)).card := by
  let T := univ.filter (a.Uses p)
  have hit (h : H) (hh : h ∈ T) : ∃ i < a.g.n, Represents a p s (a.g.get i) h :=
    locate f levels z (mem_filter.mp hh).2 (ends h (mem_filter.mp hh).2)
  choose g bound repr using hit
  let w (h : H) := if hh : h ∈ T then g h hh else 0
  have info (h : H) (hh : h ∈ T) : w h < a.g.n ∧ Represents a p s (a.g.get (w h)) h := by
    rw [show w h = g h hh from dif_pos hh]
    exact ⟨bound h hh,repr h hh⟩
  have inj : Set.InjOn w (↑T) := by
    intro h hh k hk e
    have u := (info h hh).2
    rw [e] at u
    exact u.unique reg (info k hk).2
  let L := (T.image w).sort (· ≥ ·)
  have desc : L.Pairwise (· > ·) := (sortedGT_sort (T.image w)).pairwise
  have vertexInfo (i : Nat) (hi : i ∈ L) : i < a.g.n ∧ ∃ h, Represents a p s (a.g.get i) h := by
    obtain ⟨h,hh,rfl⟩ := mem_image.mp ((mem_sort _).mp hi)
    exact ⟨(info h hh).1,h,(info h hh).2⟩
  refine ⟨L,⟨⟨desc,fun i hi => (vertexInfo i hi).1,?_⟩,fun i hi => (vertexInfo i hi).2,?_⟩,?_⟩
  · intro i hi j hj
    obtain ⟨h,u⟩ := (vertexInfo i hi).2
    obtain ⟨k,v⟩ := (vertexInfo j hj).2
    exact u.local_edge f z v
  · intro h hh
    have tmem : h ∈ T := mem_filter.mpr ⟨mem_univ _,hh⟩
    exact ⟨w h,(mem_sort _).mpr (mem_image_of_mem w tmem),(info h tmem).2⟩
  exact (length_sort _).trans (card_image_of_injOn inj)
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open J.Cut.Ordered.Two.Local J.Cut.Graph
open J.Cut.Ordered.Two.Local.GraphTable
open Projection Function Finset
open scoped Classical
variable {p : Fam} {s : Symbols} {d : I} {a b : Wing} {h k : H}
variable {x : Nat} {L R : List Nat} {z : Scene}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Reads (m : Nat) (p : Fam) (s : Symbols) :=
  ∀ (h : H) (i : I), (m >>> (6*(7*h.val+i.val))) % 64 =
    (p h i).val + 8 * (s h i).val
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Represents.cell (r : Represents a p s x h) (i : I) :
    a.cell x i.val = (p h i).val + 8*(s h i).val := by
  by_cases hi : i.val < 5
  · rw [Wing.cell,if_pos hi,r.columns ⟨i.val,hi⟩,r.symbols ⟨i.val,hi⟩]
    rfl
  have last : ∀ i : I, ¬i.val < 5 → i = 5 ∨ i = 6 := by decide
  rcases last _ hi with rfl|rfl
  · rw [r.uses.1,r.ends.1]
    cases e : a.outer <;> simp [Wing.cell,Wing.col5,e]
  rw [r.uses.2,r.ends.2]
  cases e : a.outer <;> simp [Wing.cell,Wing.col6,e]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem line_bound (a : Wing) (x : Nat) : a.line x < 2^42 := by
  have b : ∀ u ∈ ((List.range 7).map fun i => a.cell x i % 64), u < 2^6 := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact Nat.mod_lt _ (by decide)
  have q := digits_lt b
  rw [List.length_map,List.length_range] at q
  exact q
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Represents.line (r : Represents a p s x h) (i : I) :
    a.line x / 2^(6*i.val) % 64 = (p h i).val + 8*(s h i).val := by
  let t := (List.range 7).map fun j => a.cell x j % 64
  have bnd : ∀ u ∈ t, u < 2^6 := by
    intro u hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    exact Nat.mod_lt _ (by decide)
  have e := digits_get bnd (k:=i.val) (by simp [t])
  simp only [t,List.getElem_map,List.getElem_range,r.cell i] at e
  rwa [Nat.mod_eq_of_lt (show (p h i).val + 8*(s h i).val < 64 by omega)] at e
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Grouped.row (u : Grouped a p s L) (h : H) (ha : a.Uses p h) :
    ∃ w ∈ a.rows L, ∀ i : I, w / 2^(6*i.val) % 64 =
      (p h i).val + 8*(s h i).val := by
  obtain ⟨i,hi,r⟩ := u.total h ha
  exact ⟨a.line (a.g.get i),List.mem_map.mpr ⟨i,hi,rfl⟩,r.line⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem choose_order (r : Regular p) (m : Nat)
    (pick : ∀ h : H, ∃ j : H, ∀ i : I,
      (m >>> (6*(7*j.val+i.val))) % 64 = (p h i).val + 8 * (s h i).val) :
    ∃ g : Equiv.Perm H, Reads m (p ∘ g) (s ∘ g) := by
  choose f eq using pick
  have inj : Injective f := by
    intro h k e
    apply r.distinct
    apply Equiv.ext
    intro i
    have cmp := eq h i
    rw [e,eq] at cmp
    exact Fin.ext (by omega)
  let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨τ.symm,fun h i => ?_⟩
  have e : f (τ.symm h) = h := τ.apply_symm_apply _
  have u := eq (τ.symm h) i
  rw [e] at u
  exact u
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem encode (reg : Regular p) (u : Grouped z.a p s L) (v : Grouped z.b p s R)
    (both : ∀ h : H, z.a.Uses p h ∨ z.b.Uses p h) (size : L.length + R.length = 6) :
    ∃ g : Equiv.Perm H, Reads (msg z (L,R)) (p ∘ g) (s ∘ g) := by
  let rows := z.a.rows L ++ z.b.rows R
  have len : rows.length = 6 := by
    simpa only [rows,Wing.rows,List.length_append,List.length_map] using size
  have bound : ∀ y ∈ rows, y < 2^42 := by
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact line_bound _ _
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact line_bound _ _
  apply choose_order reg
  intro h
  rcases both h with l|r
  · obtain ⟨y,hy,eq⟩ := u.row h l
    obtain ⟨j,t⟩ := message_member rows len bound (List.mem_append.mpr (.inl hy))
    exact ⟨j,fun i => (t i).trans (eq i)⟩
  obtain ⟨y,hy,eq⟩ := v.row h r
  obtain ⟨j,t⟩ := message_member rows len bound (List.mem_append.mpr (.inr hy))
  exact ⟨j,fun i => (t i).trans (eq i)⟩
variable {D : List Scene} {M : Nat → Masks} {m n c : Nat}
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Inventory.produce (iv : Inventory D) (ok : ∀ t, test (M t) (graph t) = true)
    (f : Profile 5 p s) (reg : Regular p) (counts : Classes p)
    (hd : ∀ d : I, (∀ h, ∃ q : Equiv.Perm I, ∀ i, s h i = J.Cut.Projected.level d (q i)) → d.val = 6)
    (hpart : ∀ a b c e : I, a < b → a < c → b < e → c < e →
      (∀ h, (p h 5 = 5 ∧ p h 6 = 6 ∧ s h 5 = a ∧ s h 6 = e) ∨
        (p h 5 = 6 ∧ p h 6 = 5 ∧ s h 5 = b ∧ s h 6 = c)) →
      max b.val c.val = 5 ∧ min b.val c.val ≤ 2) :
    ∃ z ∈ D, ∃ m ∈ rawList M z, ∃ g : Equiv.Perm H, Reads m (p ∘ g) (s ∘ g) := by
  obtain ⟨d,levels⟩ := f.levels
  obtain ⟨z,hz,u⟩ := iv.choose f counts (hd d levels) hpart levels
  obtain ⟨L,l,e⟩ := group f reg levels u.a u.left
  obtain ⟨R,r,t⟩ := group f reg levels u.b u.right
  have sz : L.length + R.length = 6 := by rw [e,t]; exact u.total
  have mem := joins_mem ok u.ab u.ba l.clique r.clique sz
    (by rw [t]; exact u.lo) (by rw [t]; exact u.hi)
    (l.cross_edges f u.ab r) (r.cross_edges f u.ba l)
  exact ⟨z,hz,msg z (L,R),List.mem_map.mpr ⟨(L,R),mem,rfl⟩,encode (z:=z) reg l r u.both sz⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Reads.col_eq (rd : Reads m p s) (k : H) (i : I) :
    rectCol m k i = (p k i).val := by
  unfold rectCol
  rw [← Nat.mod_mod_of_dvd _ (show 8 ∣ 64 by decide),rd k i,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem reject_rectangle (reg : Regular p) (e : Equiv.Perm H)
    (rd : Reads m (p ∘ e) (s ∘ e)) (r : Rect) (hr : rect m r = true) : False := by
  rcases r with ⟨a,b,c,d⟩
  simp only [rect,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,beq_iff_eq,
    decide_eq_true_eq,rd.col_eq,Function.comp_apply,Fin.val_inj] at hr
  exact hr.1.2 (e.injective (reg.rectangle (e a) (e b) (e c) (e d) (e.injective.ne hr.1.1)
    (fun i => hr.2 i (List.mem_finRange _))))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem whole_at (m : Nat) (h : H) (i : I) :
    (m >>> (6*(7*h.val+i.val))) % 64 = whole m h / 2^(6*i.val) % 64 := by
  change (m >>> (6*(7*h.val+i.val))) % 64 =
    (m >>> (42*h.val)) % 2^42 / 2^(6*i.val) % 64
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show 6*(7*h.val+i.val) = 42*h.val+6*i.val by omega,pow_add,
    ← Nat.div_div_eq_div_mul]
  have div : 2^(6*i.val)*64 ∣ 2^42 := by
    rw [show 64 = 2^6 by decide,← pow_add]
    exact pow_dvd_pow _ (by omega)
  rw [← Nat.mod_mul_right_div_self (m / 2^(42*h.val)),
    ← Nat.mod_mul_right_div_self ((m / 2^(42*h.val)) % 2^42),Nat.mod_mod_of_dvd _ div]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem transfer (reg : Regular p) (e : Equiv.Perm H)
    (rd : Reads m (p ∘ e) (s ∘ e)) (valid : aligns m n c = true) :
    ∃ g : Equiv.Perm H, Reads n (p ∘ g) (s ∘ g) := by
  apply choose_order reg
  intro h
  obtain ⟨j,rfl⟩ := e.surjective h
  have col := beq_iff_eq.mp (List.all_eq_true.mp valid j (List.mem_finRange _))
  refine ⟨idx c j.val,fun i => ?_⟩
  rw [whole_at,← col,← whole_at]
  exact rd j i
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Clear (D : List Scene) (M : Nat → Masks) (pool : List Nat) :=
  ∀ z ∈ D, ∀ m ∈ rawList M z,
    (∃ r, rect m r = true) ∨ skipA m = true ∨ (∃ n ∈ pool, ∃ c, aligns m n c = true)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem aCount_eq_card {m : Nat} {e : Equiv.Perm H} (rd : Reads m (p ∘ e) (s ∘ e)) :
    aCount m = (univ.filter fun h : H => p h 5 = 5).card := by
  have bit (h : H) : (m >>> (6 * (7 * h.val + 5))) % 8 = (p (e h) 5).val := by
    have hrd := rd h 5
    simp only [show (5 : I).val = 5 from rfl] at hrd
    rw [← Nat.mod_mod_of_dvd _ (show 8 ∣ 64 by decide), hrd, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  have bstep (n : Nat) : (bif Nat.beq n 5 then 1 else 0) = if n = 5 then 1 else 0 := by
    by_cases h : n = 5
    · subst h; simp
    · simp [h, show n.beq 5 = false by cases hb : n.beq 5 <;> simp_all [Nat.beq_eq]]
  have sum_eq : aCount m = ∑ h : H, if p (e h) 5 = 5 then 1 else 0 := by
    unfold aCount
    simp only [bstep]
    rw [Fin.sum_univ_six]
    have h0 := bit 0; have h1 := bit 1; have h2 := bit 2
    have h3 := bit 3; have h4 := bit 4; have h5 := bit 5
    simp only [Fin.ext_iff, show (5 : I).val = 5 from rfl]
    change _ = (if (p (e 0) 5).val = 5 then 1 else 0) + (if (p (e 1) 5).val = 5 then 1 else 0) +
      (if (p (e 2) 5).val = 5 then 1 else 0) + (if (p (e 3) 5).val = 5 then 1 else 0) +
      (if (p (e 4) 5).val = 5 then 1 else 0) + (if (p (e 5) 5).val = 5 then 1 else 0)
    simp only [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
    rfl
  rw [sum_eq, Equiv.sum_comp e (fun h : H => if p h 5 = 5 then 1 else 0), sum_boole]
  rfl
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem coverage_of_clear {pool : List Nat}
    (iv : Inventory D) (ok : ∀ t, test (M t) (graph t) = true) (all : Clear D M pool)
    (f : Profile 5 p s) (reg : Regular p) (counts : Classes p)
    (hd : ∀ d : I, (∀ h, ∃ q : Equiv.Perm I, ∀ i, s h i = J.Cut.Projected.level d (q i)) → d.val = 6)
    (hpart : ∀ a b c e : I, a < b → a < c → b < e → c < e →
      (∀ h, (p h 5 = 5 ∧ p h 6 = 6 ∧ s h 5 = a ∧ s h 6 = e) ∨
        (p h 5 = 6 ∧ p h 6 = 5 ∧ s h 5 = b ∧ s h 6 = c)) →
      max b.val c.val = 5 ∧ min b.val c.val ≤ 2)
    (hA : (univ.filter fun h : H => p h 5 = 5).card = 3) :
    ∃ g : Equiv.Perm H, ∃ m ∈ pool, Reads m (p ∘ g) (s ∘ g) := by
  obtain ⟨z,hz,m,hm,e,rd⟩ := iv.produce ok f reg counts hd hpart
  rcases all z hz m hm with ⟨r,bad⟩|sk|⟨n,hn,c,align⟩
  · exact (reject_rectangle reg e rd r bad).elim
  · exfalso
    have hsk : aCount m ≠ 3 := of_decide_eq_true sk
    rw [aCount_eq_card rd] at hsk
    exact hsk hA
  obtain ⟨g,gn⟩ := transfer reg e rd align
  exact ⟨g,n,hn,gn⟩
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open Projection Function Finset
open scoped Classical
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem clear_entries : Clear scenes masks candidates := by
  intro z hz m hm
  obtain ⟨gs,hg,cs,pass⟩ := all_covered.hit z hz
  rcases scan_hit (ms:=rawList masks z) (cs:=cs) (gs:=gs) pass hm with bad|sk|⟨n,hn,e⟩
  · exact .inl bad
  · exact .inr (.inl sk)
  exact .inr (.inr ⟨n,List.mem_flatten.mpr ⟨gs,hg,hn⟩,e⟩)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem coverage {p : Fam} {s : H → I → I}
    (f : Profile 5 p s) (r : Regular p) (c : Classes p)
    (hd : ∀ d : I, (∀ h, ∃ q : Equiv.Perm I, ∀ i, s h i = J.Cut.Projected.level d (q i)) → d.val = 6)
    (hpart : ∀ a b c e : I, a < b → a < c → b < e → c < e →
      (∀ h, (p h 5 = 5 ∧ p h 6 = 6 ∧ s h 5 = a ∧ s h 6 = e) ∨
        (p h 5 = 6 ∧ p h 6 = 5 ∧ s h 5 = b ∧ s h 6 = c)) →
      max b.val c.val = 5 ∧ min b.val c.val ≤ 2)
    (hA : (univ.filter fun h : H => p h 5 = 5).card = 3) :
    ∃ g : Equiv.Perm H, ∃ m ∈ candidates, ∀ h : H, ∀ i : I,
      (m >>> (6 * (7*h.val+i.val))) % 64 =
        (p (g h) i).val + 8 * (s (g h) i).val :=
  coverage_of_clear (D:=scenes) ⟨scene_keys,scene_valid⟩ all_tested clear_entries f r c hd hpart hA
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Reject : Prop :=
  ∀ {P S : Fam} {X Y Z W : Seq} {c : H → ℚ} {t : I → I},
    Match P S X Y Z W c → tags t X Y → simple t →
    ∀ (r : Relabel) (g : Equiv.Perm H), ∀ a ∈ candidates,
      (∀ h : H, ∀ i : I,
        (a >>> (6 * (7*h.val+i.val))) % 64 =
          (rankedP r P (g h) i).val + 8 * (rankedS r S t (g h) i).val) → False
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem card_row5_eq_iff {P : Fam} {T : Finset I} {r : Relabel}
    (hT : T = univ \ Marked.two)
    (hrow : ∀ i : I, i ∈ T ↔ (r.row i).val < 5)
    (hcol : ∀ i : I, i ∈ T ↔ (r.col i).val < 5)
    (hlt2 : ∀ h i, (P h i).val < 2 ↔ i.val < 2) :
    ((univ.filter fun h : H => rankedP r P h 5 = 5).card = 3) ↔
    ((univ.filter fun h : H => P h 0 = 0).card = 3) := by
  let i0 : I := r.row.symm 5
  let j0 : I := r.col.symm 5
  have hmem2 {x : I} : x ∈ Marked.two ↔ x.val < 2 := by
    simp [Marked.two]
  have hi0 : i0.val < 2 := by
    by_contra h
    have hmem : i0 ∈ T := by rw [hT, mem_sdiff]; exact ⟨mem_univ _, mt hmem2.mp h⟩
    have := (hrow i0).mp hmem
    simp [i0] at this
  have hj0 : j0.val < 2 := by
    by_contra h
    have hmem : j0 ∈ T := by rw [hT, mem_sdiff]; exact ⟨mem_univ _, mt hmem2.mp h⟩
    have := (hcol j0).mp hmem
    simp [j0] at this
  have hbi : (univ.filter fun h : H => rankedP r P h 5 = 5).card =
      (univ.filter fun h : H => P h i0 = j0).card := by
    refine card_bij (fun h _ => r.lab.symm h) ?_ ?_ ?_
    · intro h hh
      have e := (mem_filter.mp hh).2
      simp only [rankedP, Equiv.trans_apply] at e
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa [j0, i0] using congrArg r.col.symm e
    · intro h1 _ h2 _ e; exact r.lab.symm.injective e
    · intro h hh
      refine ⟨r.lab h, mem_filter.mpr ⟨mem_univ _, ?_⟩, r.lab.symm_apply_apply h⟩
      simp only [rankedP, Equiv.trans_apply, r.lab.symm_apply_apply]
      change r.col (P h (r.row.symm 5)) = 5
      rw [show r.row.symm 5 = i0 from rfl, (mem_filter.mp hh).2]
      exact r.col.apply_symm_apply 5
  rw [hbi]
  have hi0_cases : i0 = 0 ∨ i0 = 1 := by
    rcases (show i0.val = 0 ∨ i0.val = 1 by omega) with e | e <;> [left; right] <;> exact Fin.ext e
  have hj0_cases : j0 = 0 ∨ j0 = 1 := by
    rcases (show j0.val = 0 ∨ j0.val = 1 by omega) with e | e <;> [left; right] <;> exact Fin.ext e
  have heq_iff (h : H) : P h 1 = 1 ↔ P h 0 = 0 := by
    have h0 : (P h 0).val < 2 := (hlt2 h 0).mpr (by decide)
    have h1 : (P h 1).val < 2 := (hlt2 h 1).mpr (by decide)
    have hne : (P h 0).val ≠ (P h 1).val := fun f => (P h).injective.ne (by decide) (Fin.ext f)
    constructor <;> intro e <;> apply Fin.ext <;> simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one] at e ⊢ <;> omega
  have hne_iff (h : H) : P h 0 = 1 ↔ ¬P h 0 = 0 := by
    have h0 : (P h 0).val < 2 := (hlt2 h 0).mpr (by decide)
    constructor
    · intro e f; rw [e] at f; exact (by decide : (1:I) ≠ 0) f
    · intro e; apply Fin.ext; simp only [Fin.ext_iff, Fin.val_zero] at e; simp only [Fin.val_one]; omega
  have hne1_iff (h : H) : P h 1 = 0 ↔ ¬P h 0 = 0 := by
    have h1 : (P h 1).val < 2 := (hlt2 h 1).mpr (by decide)
    have h0 : (P h 0).val < 2 := (hlt2 h 0).mpr (by decide)
    have hne : P h 0 ≠ P h 1 := (P h).injective.ne (by decide)
    constructor <;> intro e
    · intro f; exact hne (f.trans e.symm)
    · have h01 : (P h 0).val = 1 := congrArg Fin.val ((hne_iff h).mpr e)
      have hne' : (P h 0).val ≠ (P h 1).val := fun f => hne (Fin.ext f)
      exact Fin.ext (by simp only [Fin.val_zero]; omega)
  rcases hi0_cases with hi0e | hi0e <;> rcases hj0_cases with hj0e | hj0e <;> rw [hi0e, hj0e]
  · have hf : (univ.filter fun h : H => P h 0 = 1) = univ.filter (fun h : H => ¬P h 0 = 0) := by
      ext h; simp [hne_iff]
    have ht := card_filter_add_card_filter_not (s := (univ : Finset H)) (fun h : H => P h 0 = 0)
    rw [card_univ, Fintype.card_fin] at ht; rw [hf]; omega
  · have hf : (univ.filter fun h : H => P h 1 = 0) = univ.filter (fun h : H => ¬P h 0 = 0) := by
      ext h; simp [hne1_iff]
    have ht := card_filter_add_card_filter_not (s := (univ : Finset H)) (fun h : H => P h 0 = 0)
    rw [card_univ, Fintype.card_fin] at ht; rw [hf]; omega
  · have hf : (univ.filter fun h : H => P h 1 = 1) = univ.filter (fun h : H => P h 0 = 0) := by
      ext h; simp [heq_iff]
    rw [hf]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem impossible (stop : Reject) {P S : Fam} {X Y Z W : Seq} {c : H → ℚ}
    (m : Match P S X Y Z W c) (st : stable P Marked.two)
    (hlt2 : ∀ h i, (P h i).val < 2 ↔ i.val < 2)
    (hU : Injective (fun i => X i + Y i))
    (hpart : let rk := fun z : ℚ => (univ.filter fun j : Fin 7 => X j + Y j < z).card
      let m := max (min (rk (X 0 + Y 0)) (rk (X 1 + Y 1))) (min (rk (X 0 + Y 1)) (rk (X 1 + Y 0)))
      let M := min (max (rk (X 0 + Y 0)) (rk (X 1 + Y 1))) (max (rk (X 0 + Y 1)) (rk (X 1 + Y 0)))
      M = 5 ∧ m ≤ 2)
    (hA0 : (univ.filter fun h : H => P h 0 = 0).card = 3) :
    False := by
  have cut : stable P (univ \ Marked.two) := by
    intro h i
    simp only [mem_sdiff,mem_univ,true_and,st h i]
  have card : (univ \ Marked.two).card = 5 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    decide
  obtain ⟨tag,r,sh,t,ord,each⟩ := sorted_missing m cut
  rw [card] at each
  let u := {r with lab := Equiv.refl H}
  have f : Profile 5 (rankedP u P) (rankedS u S tag) := each (Equiv.refl _)
  have hrow : ∀ i : I, i ∈ univ \ Marked.two ↔ (u.row i).val < 5 := by
    intro i; simpa [card, u] using (ord.rows.first i).symm
  have hcol : ∀ i : I, i ∈ univ \ Marked.two ↔ (u.col i).val < 5 := by
    intro i; simpa [card, u] using (ord.cols.first i).symm
  have hAu : ((univ.filter fun h : H => rankedP u P h 5 = 5).card = 3) ↔
      ((univ.filter fun h : H => P h 0 = 0).card = 3) :=
    card_row5_eq_iff rfl hrow hcol hlt2
  have hAp : (univ.filter fun h : H => rankedP u P h 5 = 5).card = 3 := hAu.mpr hA0
  have hd : ∀ d : I, (∀ h, ∃ q : Equiv.Perm I, ∀ i, rankedS u S tag h i = J.Cut.Projected.level d (q i)) → d.val = 6 := by
    intro d hlv
    obtain ⟨q, hq⟩ := hlv 0
    have hnodup : ∀ d0 : I, d0.val ≠ 6 → ∃ i j : I, i ≠ j ∧ J.Cut.Projected.level d0 i = J.Cut.Projected.level d0 j := by decide
    by_contra hne6
    obtain ⟨i, j, hij, heq⟩ := hnodup d hne6
    let i1 := q.symm i; let j1 := q.symm j
    have hs : rankedS u S tag 0 i1 = rankedS u S tag 0 j1 := by
      rw [hq i1, hq j1]; simp [i1, j1, heq]
    simp only [rankedS] at hs
    have hxy := (t _ _).mp (u.sym.injective hs)
    have hEq := hU hxy
    have : i1 = j1 := u.row.symm.injective ((S (u.lab.symm 0)).injective hEq)
    exact hij (by simpa [i1, j1] using congrArg q this)
  have hpart' : ∀ a b c e : I, a < b → a < c → b < e → c < e →
      (∀ h, (rankedP u P h 5 = 5 ∧ rankedP u P h 6 = 6 ∧ rankedS u S tag h 5 = a ∧ rankedS u S tag h 6 = e) ∨
        (rankedP u P h 5 = 6 ∧ rankedP u P h 6 = 5 ∧ rankedS u S tag h 5 = b ∧ rankedS u S tag h 6 = c)) →
      max b.val c.val = 5 ∧ min b.val c.val ≤ 2 := by
    intro a b c e ab ac be ce kind
    have hsym_eq (i : I) : (r.sym (tag i)).val = (univ.filter fun j : I => X j + Y j < X i + Y i).card := by
      let g := fun k : I => r.sym (tag k)
      have hg_lt (p q : I) : g p < g q ↔ X p + Y p < X q + Y q := ord.tags_lt p q
      have hg_inj : Injective g := by
        intro p q hpq
        have h1 : ¬(X p + Y p < X q + Y q) := fun hlt => lt_irrefl _ (hpq ▸ (hg_lt p q).mpr hlt)
        have h2 : ¬(X q + Y q < X p + Y p) := fun hlt => lt_irrefl _ (hpq ▸ (hg_lt q p).mpr hlt)
        exact hU (le_antisymm (le_of_not_gt h2) (le_of_not_gt h1))
      have hg_surj : Surjective g := Finite.injective_iff_surjective.mp hg_inj
      have hcard_lt (x : I) : x.val = (univ.filter fun y : I => y < x).card := by
        have hio : univ.filter (fun y : I => y < x) = Finset.Iio x := by ext y; simp
        rw [hio, Fin.card_Iio]
      change (g i).val = _
      rw [hcard_lt (g i)]
      symm
      refine card_bij (fun j _ => g j) ?_ ?_ ?_
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _, (hg_lt j i).mpr (mem_filter.mp hj).2⟩
      · intro j1 _ j2 _ h12; exact hg_inj h12
      · intro y hy
        obtain ⟨j, rfl⟩ := hg_surj y
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, (hg_lt j i).mp (mem_filter.mp hy).2⟩, rfl⟩
    let rk := fun z : ℚ => (univ.filter fun j : Fin 7 => X j + Y j < z).card
    have hr_val (h : H) (i : I) :
        (rankedS u S tag h i).val = rk (X (u.row.symm i) + Y (P h (u.row.symm i))) := by
      have h1 : rankedS u S tag h i = r.sym (tag (S h (u.row.symm i))) := rfl
      rw [h1, hsym_eq (S h (u.row.symm i))]
      have hadd := m.add h (u.row.symm i)
      dsimp only [rk]
      simp_rw [← hadd]
    let i0 : I := u.row.symm 5
    let i1 : I := u.row.symm 6
    have hi0_lt : i0.val < 2 := by
      by_contra h
      have hmem : i0 ∈ univ \ Marked.two := by
        rw [mem_sdiff]; exact ⟨mem_univ _, by simpa [Marked.two] using h⟩
      have := (hrow i0).mp hmem
      simp [i0] at this
    have hi1_lt : i1.val < 2 := by
      by_contra h
      have hmem : i1 ∈ univ \ Marked.two := by
        rw [mem_sdiff]; exact ⟨mem_univ _, by simpa [Marked.two] using h⟩
      have := (hrow i1).mp hmem
      simp [i1] at this
    have hi_ne : i0 ≠ i1 := u.row.symm.injective.ne (by decide)
    have hi_pair : (i0 = 0 ∧ i1 = 1) ∨ (i0 = 1 ∧ i1 = 0) := by
      have h0v : i0.val ≠ i1.val := fun e => hi_ne (Fin.ext e)
      by_cases h0 : i0.val = 0
      · left; exact ⟨Fin.ext h0, Fin.ext (by omega)⟩
      · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    have hA_pos : 0 < (univ.filter fun h : H => P h 0 = 0).card := by omega
    have hB_pos : 0 < (univ \ (univ.filter fun h : H => P h 0 = 0)).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hA0]; omega
    obtain ⟨hA_el, hhA⟩ := card_pos.mp hA_pos
    obtain ⟨hB_el, hhB⟩ := card_pos.mp hB_pos
    have hPA0 : P hA_el 0 = 0 := (mem_filter.mp hhA).2
    have hPA1 : P hA_el 1 = 1 := by
      have hlt : (P hA_el 1).val < 2 := (hlt2 hA_el 1).mpr (by decide)
      have hne : P hA_el 1 ≠ P hA_el 0 := (P hA_el).injective.ne (Fin.ne_of_val_ne (by omega))
      rw [hPA0] at hne
      have hv : (P hA_el 1).val ≠ 0 := fun e => hne (Fin.ext e)
      exact Fin.ext (by omega)
    have hPB0_ne : P hB_el 0 ≠ 0 := fun e =>
      (mem_sdiff.mp hhB).2 (mem_filter.mpr ⟨mem_univ _, e⟩)
    have hPB0 : P hB_el 0 = 1 := by
      have hlt : (P hB_el 0).val < 2 := (hlt2 hB_el 0).mpr (by decide)
      have hv : (P hB_el 0).val ≠ 0 := fun e => hPB0_ne (Fin.ext e)
      exact Fin.ext (by omega)
    have hPB1 : P hB_el 1 = 0 := by
      have hlt : (P hB_el 1).val < 2 := (hlt2 hB_el 1).mpr (by decide)
      have hne : P hB_el 1 ≠ P hB_el 0 := (P hB_el).injective.ne (Fin.ne_of_val_ne (by omega))
      rw [hPB0] at hne
      have hv : (P hB_el 1).val ≠ 1 := fun e => hne (Fin.ext e)
      exact Fin.ext (by omega)
    have hminA : min (rk (X 0 + Y 0)) (rk (X 1 + Y 1)) =
        min (rankedS u S tag hA_el 5).val (rankedS u S tag hA_el 6).val := by
      rw [hr_val hA_el 5, hr_val hA_el 6]
      change min _ _ = min (rk (X i0 + Y (P hA_el i0))) (rk (X i1 + Y (P hA_el i1)))
      rcases hi_pair with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · rw [e0, e1, hPA0, hPA1]
      · rw [e0, e1, hPA0, hPA1, min_comm]
    have hmaxA : max (rk (X 0 + Y 0)) (rk (X 1 + Y 1)) =
        max (rankedS u S tag hA_el 5).val (rankedS u S tag hA_el 6).val := by
      rw [hr_val hA_el 5, hr_val hA_el 6]
      change max _ _ = max (rk (X i0 + Y (P hA_el i0))) (rk (X i1 + Y (P hA_el i1)))
      rcases hi_pair with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · rw [e0, e1, hPA0, hPA1]
      · rw [e0, e1, hPA0, hPA1, max_comm]
    have hminB : min (rk (X 0 + Y 1)) (rk (X 1 + Y 0)) =
        min (rankedS u S tag hB_el 5).val (rankedS u S tag hB_el 6).val := by
      rw [hr_val hB_el 5, hr_val hB_el 6]
      change min _ _ = min (rk (X i0 + Y (P hB_el i0))) (rk (X i1 + Y (P hB_el i1)))
      rcases hi_pair with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · rw [e0, e1, hPB0, hPB1]
      · rw [e0, e1, hPB0, hPB1, min_comm]
    have hmaxB : max (rk (X 0 + Y 1)) (rk (X 1 + Y 0)) =
        max (rankedS u S tag hB_el 5).val (rankedS u S tag hB_el 6).val := by
      rw [hr_val hB_el 5, hr_val hB_el 6]
      change max _ _ = max (rk (X i0 + Y (P hB_el i0))) (rk (X i1 + Y (P hB_el i1)))
      rcases hi_pair with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · rw [e0, e1, hPB0, hPB1]
      · rw [e0, e1, hPB0, hPB1, max_comm]
    have hPdiff : rankedP u P hA_el 5 ≠ rankedP u P hB_el 5 := by
      intro eq5
      have : P hA_el i0 = P hB_el i0 := u.col.injective eq5
      rcases hi_pair with ⟨e0, _⟩ | ⟨e0, _⟩ <;> rw [e0] at this
      · rw [hPA0, hPB0] at this; exact Fin.ne_of_val_ne (by omega) this
      · rw [hPA1, hPB1] at this; exact Fin.ne_of_val_ne (by omega) this
    have hab' : a.val < b.val := ab
    have hac' : a.val < c.val := ac
    have hbe' : b.val < e.val := be
    have hce' : c.val < e.val := ce
    have hmM :
        max (min (rk (X 0 + Y 0)) (rk (X 1 + Y 1))) (min (rk (X 0 + Y 1)) (rk (X 1 + Y 0))) = min b.val c.val ∧
        min (max (rk (X 0 + Y 0)) (rk (X 1 + Y 1))) (max (rk (X 0 + Y 1)) (rk (X 1 + Y 0))) = max b.val c.val := by
      rw [hminA, hminB, hmaxA, hmaxB]
      rcases kind hA_el with ⟨pA, _, sA5, sA6⟩ | ⟨pA, _, sA5, sA6⟩ <;>
        rcases kind hB_el with ⟨pB, _, sB5, sB6⟩ | ⟨pB, _, sB5, sB6⟩
      · exact (hPdiff (pA.trans pB.symm)).elim
      · rw [sA5, sA6, sB5, sB6]
        constructor <;> omega
      · rw [sA5, sA6, sB5, sB6]
        constructor <;> omega
      · exact (hPdiff (pA.trans pB.symm)).elim
    have hpart_exp : min (max (rk (X 0 + Y 0)) (rk (X 1 + Y 1))) (max (rk (X 0 + Y 1)) (rk (X 1 + Y 0))) = 5 ∧ max (min (rk (X 0 + Y 0)) (rk (X 1 + Y 1))) (min (rk (X 0 + Y 1)) (rk (X 1 + Y 0))) ≤ 2 := hpart
    rw [hmM.1, hmM.2] at hpart_exp
    exact hpart_exp
  obtain ⟨g,a,ha,fit⟩ := coverage f (regular m u) (two_counts m u f.cut) hd hpart' hAp
  exact stop m t sh u g a ha fit
end J.Cut.Projected.Batch2
namespace J.Cut.Projected.Batch2
open Projection Finset Function
open scoped Classical
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def H2 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ),
    let u := fun h i => Z i + Y (P h i)
    let U := fun i => X i + Y i
    (∀ h i,X i + Y (P h i)=U (S h i))∧
    (∀ h i,Z i + W (P h i)=Z (S h i) + W (S h i))∧
    Injective X∧Injective Y∧Injective Z∧Injective W∧
    Injective (fun i => X i - Z i)∧6 ≤ (univ.image U).card∧Injective c∧
    (∀ h j,(∃ i,u h i=c j)↔j≠h)∧
    (∀ h g,h≠g→∀ i,
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u h a=u h i∧u h b=u h i) →
      (∃ b,u g b=u h i) →
      ((∀ j,c j≠u h i) ∨ ∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧
    P 0=Equiv.refl _∧S 0=Equiv.refl _∧
    (∀ h i,(P h i).val < 2↔i.val < 2)∧
    (∀ i,P 1 i=i↔i.val < 4)∧
    (∀ i j:Fin 7,i < j→(i.val < 2↔j.val < 2) →
      (i.val < 4↔j.val < 4)→X i < X j)∧
    18 ≤ (univ.image (fun p:Fin 6 × Fin 7 => (p.2,P p.1 p.2))).card∧
    (∀ t:Fin 6→ℚ,∑ h,t h=0 →
      (∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧
    let F := fun h g => univ.filter fun i => P h i=P g i
    let D := fun h g => univ.filter fun i => P h i≠P g i
    (∀ h g,h≠g →
      let C := ((univ.erase h).erase g).image c
      Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h) ⊆ C∧(F h g).card ≤ 4∧
      (C \ (F h g).image (u h)).card=(D h g).card - 3)∧
    (¬∃ p:Fin 7 × Fin 7,p.1 ∈ D 0 1∧p.2 ∈ D 0 1∧u 0 p.1=u 1 p.2)∧
    let A := univ.filter fun h => P h 0=0
    2 ≤ A.card∧A.card ≤ 4∧
    ∃ r s t v:Fin 6,r ∉ A∧s ∉ A∧r≠s∧t ∈ A∧v ∈ A∧t≠v∧
      c r + c s=c t + c v∧
      (∀ h ∈ A,u h 0=c r∧u h 1=c s)∧
      (∀ h ∉ A,u h 0=c t∧u h 1=c v)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem second_case (stop : Reject) : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  rintro ⟨P,S,X,Y,Z,W,c,law,law',xi,yi,zi,wi,di,sz,ci,cover,apart,_,_,hlt2,_,_,_,_,_,_,hA0,hU,hpart,_⟩
  have st : stable P Marked.two := by
    intro h i
    simpa only [Marked.two,mem_filter,mem_univ,true_and] using hlt2 h i
  have m : Match P S X Y Z W c := ⟨law,law',xi,yi,zi,wi,di,sz,ci,cover,apart⟩
  exact impossible stop m st hlt2 hU hpart hA0
end J.Cut.Projected.Batch2
end
section
namespace J.Cut.Projected.Batch2
open DiffWalk.Cat DiffWalk.Pruned
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem accepted : Reject := by
  intro P S X Y Z W c t m names simple r g a ha code
  exact Cert.via_catalogue m names simple DiffWalk.Orbit.covered2 Fast.coversAll AllVerified r g a ha code
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem closed_second : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := second_case accepted
end J.Cut.Projected.Batch2
end

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := J.Cut.Projected.Batch2.closed_second
