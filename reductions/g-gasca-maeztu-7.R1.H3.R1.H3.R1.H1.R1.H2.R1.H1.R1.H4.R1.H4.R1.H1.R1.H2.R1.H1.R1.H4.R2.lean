import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Split the unique cross-collision (`k = 3`) `Injective U`, `A.card = 3` case by middle symbol-rank pair

Original degree-seven problem by @thatoneguy006.

Split `OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4` into four exhaustive sub-cases according to the middle
symbol-rank pair `(m, M)` of the marked indices `{0, 1}`, where
`rk z = (univ.filter fun j : Fin 7 => U j < z).card` and:
- `l0 = min (rk (U 0)) (rk (U 1))`, `r0 = max (rk (U 0)) (rk (U 1))`
- `l1 = min (rk (X 0 + Y 1)) (rk (X 1 + Y 0))`, `r1 = max (rk (X 0 + Y 1)) (rk (X 1 + Y 0))`
- `m = max l0 l1`, `M = min r0 r1`.

Because `A.card = 3`, some `h0 ∉ A` satisfies `P h0 0 = 1` and `P h0 1 = 0`, so
`{X 0 + Y 1, X 1 + Y 0} = {U (S h0 0), U (S h0 1)}` is disjoint from `{U 0, U 1}`.
Since `Injective U` gives distinct ranks in `0..6`, `r0 ≠ r1` and `M ≤ 5`.
- `H1`: `M ≤ 3`
- `H2`: `M = 4`
- `H3`: `M = 5 ∧ m ≤ 2`
- `H4`: `M = 5 ∧ 3 ≤ m`

Zero helper definitions are declared; every `H_i` is self-contained and under 2,000 characters.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R2
open Finset Function
open scoped Classical

/-- Middle symbol-rank pair satisfies `max(b, c) ≤ 3`. -/
def H1 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ),
    let u := fun h i => Z i + Y (P h i)
    let U := fun i => X i + Y i
    (∀ h i,X i+Y (P h i)=U (S h i))∧
    (∀ h i,Z i+W (P h i)=Z (S h i)+W (S h i))∧
    Injective X∧Injective Y∧Injective Z∧Injective W∧
    Injective (fun i => X i-Z i)∧6≤(univ.image U).card∧Injective c∧
    (∀ h j,(∃ i,u h i=c j)↔j≠h)∧
    (∀ h g,h≠g→∀ i,
      ((∀ j,c j≠u h i)∨∃ a b,a≠b∧u h a=u h i∧u h b=u h i)→
      (∃ b,u g b=u h i)→
      ((∀ j,c j≠u h i)∨∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧
    P 0=Equiv.refl _∧S 0=Equiv.refl _∧
    (∀ h i,(P h i).val<2↔i.val<2)∧
    (∀ i,P 1 i=i↔i.val<3)∧
    (∀ i j:Fin 7,i<j→(i.val<2↔j.val<2)→(i.val<3↔j.val<3)→X i<X j)∧
    18≤(univ.image (fun p:Fin 6×Fin 7=>(p.2,P p.1 p.2))).card∧
    (∀ t:Fin 6→ℚ,∑ h,t h=0→(∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧
    let F := fun h g => univ.filter fun i => P h i=P g i
    let D := fun h g => univ.filter fun i => P h i≠P g i
    (∀ h g,h≠g→let C:=((univ.erase h).erase g).image c
      Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h)⊆C∧(F h g).card≤4∧
      (C\(F h g).image (u h)).card=(D h g).card-3)∧
    (∃! p:Fin 7×Fin 7,p.1∈D 0 1∧p.2∈D 0 1∧u 0 p.1=u 1 p.2)∧
    let A := univ.filter fun h => P h 0=0
    A.card=3∧Injective U∧
    (let rk := fun z : ℚ => (univ.filter fun j : Fin 7 => U j < z).card
     let M := min (max (rk (U 0)) (rk (U 1))) (max (rk (X 0+Y 1)) (rk (X 1+Y 0)))
     M ≤ 3)∧
    2≤A.card∧A.card≤4∧
    ∃ r s t v:Fin 6,r∉A∧s∉A∧r≠s∧t∈A∧v∈A∧t≠v∧
      c r+c s=c t+c v∧(∀ h∈A,u h 0=c r∧u h 1=c s)∧(∀ h∉A,u h 0=c t∧u h 1=c v)

/-- Middle symbol-rank pair satisfies `max(b, c) = 4`. -/
def H2 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ),
    let u := fun h i => Z i + Y (P h i)
    let U := fun i => X i + Y i
    (∀ h i,X i+Y (P h i)=U (S h i))∧
    (∀ h i,Z i+W (P h i)=Z (S h i)+W (S h i))∧
    Injective X∧Injective Y∧Injective Z∧Injective W∧
    Injective (fun i => X i-Z i)∧6≤(univ.image U).card∧Injective c∧
    (∀ h j,(∃ i,u h i=c j)↔j≠h)∧
    (∀ h g,h≠g→∀ i,
      ((∀ j,c j≠u h i)∨∃ a b,a≠b∧u h a=u h i∧u h b=u h i)→
      (∃ b,u g b=u h i)→
      ((∀ j,c j≠u h i)∨∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧
    P 0=Equiv.refl _∧S 0=Equiv.refl _∧
    (∀ h i,(P h i).val<2↔i.val<2)∧
    (∀ i,P 1 i=i↔i.val<3)∧
    (∀ i j:Fin 7,i<j→(i.val<2↔j.val<2)→(i.val<3↔j.val<3)→X i<X j)∧
    18≤(univ.image (fun p:Fin 6×Fin 7=>(p.2,P p.1 p.2))).card∧
    (∀ t:Fin 6→ℚ,∑ h,t h=0→(∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧
    let F := fun h g => univ.filter fun i => P h i=P g i
    let D := fun h g => univ.filter fun i => P h i≠P g i
    (∀ h g,h≠g→let C:=((univ.erase h).erase g).image c
      Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h)⊆C∧(F h g).card≤4∧
      (C\(F h g).image (u h)).card=(D h g).card-3)∧
    (∃! p:Fin 7×Fin 7,p.1∈D 0 1∧p.2∈D 0 1∧u 0 p.1=u 1 p.2)∧
    let A := univ.filter fun h => P h 0=0
    A.card=3∧Injective U∧
    (let rk := fun z : ℚ => (univ.filter fun j : Fin 7 => U j < z).card
     let M := min (max (rk (U 0)) (rk (U 1))) (max (rk (X 0+Y 1)) (rk (X 1+Y 0)))
     M = 4)∧
    2≤A.card∧A.card≤4∧
    ∃ r s t v:Fin 6,r∉A∧s∉A∧r≠s∧t∈A∧v∈A∧t≠v∧
      c r+c s=c t+c v∧(∀ h∈A,u h 0=c r∧u h 1=c s)∧(∀ h∉A,u h 0=c t∧u h 1=c v)

/-- Middle symbol-rank pair satisfies `max(b, c) = 5` and `min(b, c) ≤ 2`. -/
def H3 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ),
    let u := fun h i => Z i + Y (P h i)
    let U := fun i => X i + Y i
    (∀ h i,X i+Y (P h i)=U (S h i))∧
    (∀ h i,Z i+W (P h i)=Z (S h i)+W (S h i))∧
    Injective X∧Injective Y∧Injective Z∧Injective W∧
    Injective (fun i => X i-Z i)∧6≤(univ.image U).card∧Injective c∧
    (∀ h j,(∃ i,u h i=c j)↔j≠h)∧
    (∀ h g,h≠g→∀ i,
      ((∀ j,c j≠u h i)∨∃ a b,a≠b∧u h a=u h i∧u h b=u h i)→
      (∃ b,u g b=u h i)→
      ((∀ j,c j≠u h i)∨∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧
    P 0=Equiv.refl _∧S 0=Equiv.refl _∧
    (∀ h i,(P h i).val<2↔i.val<2)∧
    (∀ i,P 1 i=i↔i.val<3)∧
    (∀ i j:Fin 7,i<j→(i.val<2↔j.val<2)→(i.val<3↔j.val<3)→X i<X j)∧
    18≤(univ.image (fun p:Fin 6×Fin 7=>(p.2,P p.1 p.2))).card∧
    (∀ t:Fin 6→ℚ,∑ h,t h=0→(∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧
    let F := fun h g => univ.filter fun i => P h i=P g i
    let D := fun h g => univ.filter fun i => P h i≠P g i
    (∀ h g,h≠g→let C:=((univ.erase h).erase g).image c
      Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h)⊆C∧(F h g).card≤4∧
      (C\(F h g).image (u h)).card=(D h g).card-3)∧
    (∃! p:Fin 7×Fin 7,p.1∈D 0 1∧p.2∈D 0 1∧u 0 p.1=u 1 p.2)∧
    let A := univ.filter fun h => P h 0=0
    A.card=3∧Injective U∧
    (let rk := fun z : ℚ => (univ.filter fun j : Fin 7 => U j < z).card
     let m := max (min (rk (U 0)) (rk (U 1))) (min (rk (X 0+Y 1)) (rk (X 1+Y 0)))
     let M := min (max (rk (U 0)) (rk (U 1))) (max (rk (X 0+Y 1)) (rk (X 1+Y 0)))
     M = 5 ∧ m ≤ 2)∧
    2≤A.card∧A.card≤4∧
    ∃ r s t v:Fin 6,r∉A∧s∉A∧r≠s∧t∈A∧v∈A∧t≠v∧
      c r+c s=c t+c v∧(∀ h∈A,u h 0=c r∧u h 1=c s)∧(∀ h∉A,u h 0=c t∧u h 1=c v)

/-- Middle symbol-rank pair satisfies `max(b, c) = 5` and `3 ≤ min(b, c)`. -/
def H4 : Prop :=
  ¬∃ (P S:Fin 6→Equiv.Perm (Fin 7)) (X Y Z W:Fin 7→ℚ) (c:Fin 6→ℚ),
    let u := fun h i => Z i + Y (P h i)
    let U := fun i => X i + Y i
    (∀ h i,X i+Y (P h i)=U (S h i))∧
    (∀ h i,Z i+W (P h i)=Z (S h i)+W (S h i))∧
    Injective X∧Injective Y∧Injective Z∧Injective W∧
    Injective (fun i => X i-Z i)∧6≤(univ.image U).card∧Injective c∧
    (∀ h j,(∃ i,u h i=c j)↔j≠h)∧
    (∀ h g,h≠g→∀ i,
      ((∀ j,c j≠u h i)∨∃ a b,a≠b∧u h a=u h i∧u h b=u h i)→
      (∃ b,u g b=u h i)→
      ((∀ j,c j≠u h i)∨∃ a b,a≠b∧u g a=u h i∧u g b=u h i)→False)∧
    P 0=Equiv.refl _∧S 0=Equiv.refl _∧
    (∀ h i,(P h i).val<2↔i.val<2)∧
    (∀ i,P 1 i=i↔i.val<3)∧
    (∀ i j:Fin 7,i<j→(i.val<2↔j.val<2)→(i.val<3↔j.val<3)→X i<X j)∧
    18≤(univ.image (fun p:Fin 6×Fin 7=>(p.2,P p.1 p.2))).card∧
    (∀ t:Fin 6→ℚ,∑ h,t h=0→(∀ i j,(∑ h,if P h i=j then t h else 0)=0)→∀ h,t h=0)∧
    let F := fun h g => univ.filter fun i => P h i=P g i
    let D := fun h g => univ.filter fun i => P h i≠P g i
    (∀ h g,h≠g→let C:=((univ.erase h).erase g).image c
      Set.InjOn (u h) ↑(F h g)∧(F h g).image (u h)⊆C∧(F h g).card≤4∧
      (C\(F h g).image (u h)).card=(D h g).card-3)∧
    (∃! p:Fin 7×Fin 7,p.1∈D 0 1∧p.2∈D 0 1∧u 0 p.1=u 1 p.2)∧
    let A := univ.filter fun h => P h 0=0
    A.card=3∧Injective U∧
    (let rk := fun z : ℚ => (univ.filter fun j : Fin 7 => U j < z).card
     let m := max (min (rk (U 0)) (rk (U 1))) (min (rk (X 0+Y 1)) (rk (X 1+Y 0)))
     let M := min (max (rk (U 0)) (rk (U 1))) (max (rk (X 0+Y 1)) (rk (X 1+Y 0)))
     M = 5 ∧ 3 ≤ m)∧
    2≤A.card∧A.card≤4∧
    ∃ r s t v:Fin 6,r∉A∧s∉A∧r≠s∧t∈A∧v∈A∧t≠v∧
      c r+c s=c t+c v∧(∀ h∈A,u h 0=c r∧u h 1=c s)∧(∀ h∉A,u h 0=c t∧u h 1=c v)

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  rintro ⟨P,S,X,Y,Z,W,c,law,law',xi,yi,zi,wi,di,sz,ci,cover,apart,p0,s0,hlt2,p1,xord,card18,rigid,fd,cross,hA3,hU,hA2,hA4,rest⟩
  have hnonemp : 0 < (univ \ (univ.filter fun h : Fin 6 => P h 0 = 0)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hA3]
    omega
  obtain ⟨h0, hh0⟩ := card_pos.mp hnonemp
  have h0ne : P h0 0 ≠ 0 := fun e =>
    (mem_sdiff.mp hh0).2 (mem_filter.mpr ⟨mem_univ _, e⟩)
  have hP0_1 : P h0 0 = 1 := by
    have hlt : (P h0 0).val < 2 := (hlt2 h0 0).mpr (by decide)
    have hne : (P h0 0).val ≠ 0 := fun e => h0ne (Fin.ext e)
    exact Fin.ext (by omega)
  have hP1_0 : P h0 1 = 0 := by
    have hlt : (P h0 1).val < 2 := (hlt2 h0 1).mpr (by decide)
    have hne : P h0 1 ≠ P h0 0 := (P h0).injective.ne (Fin.ne_of_val_ne (by omega))
    rw [hP0_1] at hne
    have hv : (P h0 1).val ≠ 1 := fun e => hne (Fin.ext e)
    exact Fin.ext (by omega)
  let U := fun i : Fin 7 => X i + Y i
  let rk := fun z : ℚ => (univ.filter fun j : Fin 7 => U j < z).card
  let m := max (min (rk (U 0)) (rk (U 1))) (min (rk (X 0 + Y 1)) (rk (X 1 + Y 0)))
  let M := min (max (rk (U 0)) (rk (U 1))) (max (rk (X 0 + Y 1)) (rk (X 1 + Y 0)))
  have hMle5 : M ≤ 5 := by
    have hrk_le (i : Fin 7) : rk (U i) ≤ 6 := by
      have hsub : univ.filter (fun j : Fin 7 => U j < U i) ⊆ univ.erase i := by
        intro j hj
        refine mem_erase.mpr ⟨?_, mem_univ _⟩
        rintro rfl
        exact lt_irrefl _ (mem_filter.mp hj).2
      calc (univ.filter fun j : Fin 7 => U j < U i).card
          ≤ (univ.erase i).card := card_le_card hsub
        _ = 6 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hS0 : X 0 + Y 1 = U (S h0 0) := by
      simpa only [U, hP0_1] using law h0 0
    have hS1 : X 1 + Y 0 = U (S h0 1) := by
      simpa only [U, hP1_0] using law h0 1
    have hne_rk {a b : Fin 7} (hab : a ≠ b) : rk (U a) ≠ rk (U b) := by
      intro heq
      rcases lt_or_gt_of_ne (hU.ne hab) with hlt | hgt
      · have hss : univ.filter (fun j : Fin 7 => U j < U a) ⊂
            univ.filter (fun j : Fin 7 => U j < U b) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro j hj
            exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hj).2 hlt⟩
          · intro eqs
            have hm : a ∈ univ.filter (fun j : Fin 7 => U j < U b) :=
              mem_filter.mpr ⟨mem_univ _, hlt⟩
            rw [← eqs] at hm
            exact lt_irrefl _ (mem_filter.mp hm).2
        exact Nat.ne_of_lt (card_lt_card hss) (by simpa only [rk] using heq)
      · have hss : univ.filter (fun j : Fin 7 => U j < U b) ⊂
            univ.filter (fun j : Fin 7 => U j < U a) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro j hj
            exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hj).2 hgt⟩
          · intro eqs
            have hm : b ∈ univ.filter (fun j : Fin 7 => U j < U a) :=
              mem_filter.mpr ⟨mem_univ _, hgt⟩
            rw [← eqs] at hm
            exact lt_irrefl _ (mem_filter.mp hm).2
        exact Nat.ne_of_gt (card_lt_card hss) (by simpa only [rk] using heq)
    have h00 : (0 : Fin 7) ≠ S h0 0 := fun e => by
      have h : U 0 = U (S h0 0) := congrArg U e
      rw [← hS0] at h
      exact (Fin.ne_of_val_ne (by omega) : (0 : Fin 7) ≠ 1) (yi (add_left_cancel (show X 0 + Y 0 = X 0 + Y 1 from h)))
    have h10 : (1 : Fin 7) ≠ S h0 0 := fun e => by
      have h : U 1 = U (S h0 0) := congrArg U e
      rw [← hS0] at h
      exact (Fin.ne_of_val_ne (by omega) : (1 : Fin 7) ≠ 0) (xi (add_right_cancel (show X 1 + Y 1 = X 0 + Y 1 from h)))
    have h01 : (0 : Fin 7) ≠ S h0 1 := fun e => by
      have h : U 0 = U (S h0 1) := congrArg U e
      rw [← hS1] at h
      exact (Fin.ne_of_val_ne (by omega) : (0 : Fin 7) ≠ 1) (xi (add_right_cancel (show X 0 + Y 0 = X 1 + Y 0 from h)))
    have h11 : (1 : Fin 7) ≠ S h0 1 := fun e => by
      have h : U 1 = U (S h0 1) := congrArg U e
      rw [← hS1] at h
      exact (Fin.ne_of_val_ne (by omega) : (1 : Fin 7) ≠ 0) (yi (add_left_cancel (show X 1 + Y 1 = X 1 + Y 0 from h)))
    have hr0_le : max (rk (U 0)) (rk (U 1)) ≤ 6 := max_le (hrk_le 0) (hrk_le 1)
    have hr1_le : max (rk (X 0 + Y 1)) (rk (X 1 + Y 0)) ≤ 6 := by
      rw [hS0, hS1]; exact max_le (hrk_le _) (hrk_le _)
    have hr_ne : max (rk (U 0)) (rk (U 1)) ≠ max (rk (X 0 + Y 1)) (rk (X 1 + Y 0)) := by
      rw [hS0, hS1]
      rcases le_total (rk (U 0)) (rk (U 1)) with ha | ha <;>
        rcases le_total (rk (U (S h0 0))) (rk (U (S h0 1))) with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]; exact hne_rk h11
      · rw [max_eq_right ha, max_eq_left hb]; exact hne_rk h10
      · rw [max_eq_left ha, max_eq_right hb]; exact hne_rk h01
      · rw [max_eq_left ha, max_eq_left hb]; exact hne_rk h00
    dsimp only [M]
    by_cases hle : max (rk (U 0)) (rk (U 1)) ≤ max (rk (X 0 + Y 1)) (rk (X 1 + Y 0))
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right (le_of_not_ge hle)]; omega
  by_cases h1c : M ≤ 3
  · exact h1 ⟨P,S,X,Y,Z,W,c,law,law',xi,yi,zi,wi,di,sz,ci,cover,apart,p0,s0,hlt2,p1,xord,card18,rigid,fd,cross,hA3,hU,h1c,hA2,hA4,rest⟩
  by_cases h2c : M = 4
  · exact h2 ⟨P,S,X,Y,Z,W,c,law,law',xi,yi,zi,wi,di,sz,ci,cover,apart,p0,s0,hlt2,p1,xord,card18,rigid,fd,cross,hA3,hU,h2c,hA2,hA4,rest⟩
  by_cases h3c : m ≤ 2
  · exact h3 ⟨P,S,X,Y,Z,W,c,law,law',xi,yi,zi,wi,di,sz,ci,cover,apart,p0,s0,hlt2,p1,xord,card18,rigid,fd,cross,hA3,hU,⟨show M = 5 by omega,h3c⟩,hA2,hA4,rest⟩
  · exact h4 ⟨P,S,X,Y,Z,W,c,law,law',xi,yi,zi,wi,di,sz,ci,cover,apart,p0,s0,hlt2,p1,xord,card18,rigid,fd,cross,hA3,hU,⟨show M = 5 by omega,show 3 ≤ m by omega⟩,hA2,hA4,rest⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R2
