import OMAReductions.R_mse_253518_c2_R1_H1_R1_H2_R1
import Mathlib

-- Copyright 2027 Dirac-sea1. Licensed under the Apache License, Version 2.0.
-- Credit: @Dirac-sea1 with OpenAI Codex (GPT-6).
-- Source: Apple, https://math.stackexchange.com/questions/253518
-- Source: @Genbox, original formalization. @bigdegenenergy, PR #412795.
-- Source: @mikkolaaks0, PR #414500 and credit in #422169 by @jgsuresh.
-- Source: @Dirac-sea1, PRs #422645, #425612 and #425967.
-- Source: @PythonProgrammer77, PR #422735, sparse corner count.
-- Modifications: extend the partial fan method of #422645 to full blocks
-- and multiple roots. Adapt the flag, Hall, layout and singleton arguments
-- of #422169, allowing two complementary virtual bins at one target site.
-- The sibling helpers are included because only the parent is imported.

open Finset OMA.S_mse_253518_c2
namespace OMA.R_mse_253518_c2_R1_H1_R1_H2_R1_H2_R1

/-!
Let n count cells, V be their corners and r count full 2 by 2 blocks.
H1 gives the exact Euler count and the circular interval property.
The remaining target needs at most r+1 roots. The matching construction
has already handled every instance with a matching of size n-r-1.

H2 involves only the finite grid. In W p record (corner, quarter turn)
for each fan reserved at target p. Only the contacts crossing cuts away
from the roots need to be witnessed. All other corners can be left out.
N m counts remaining fans of size at least m, L m counts gaps with m
consecutive free sectors. Allow each of s fully free sites to hold
two doubles. The three inequalities are sufficient for completion by Hall
matching and an arbitrary injection of singletons. In particular the
residual problem does not require any assignment of the unused fans.
-/

private lemma memFlags {A : Finset Cell} {x : (ℤ × ℤ × Fin 4)} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let flags (A : Finset Cell) := A.biUnion src
  x ∈ flags A ↔ base x ∈ A := by
  intro src base flags
  have hs (a : Cell) : x ∈ src a ↔ base x = a := by
    rcases a with ⟨a,b⟩
    rcases x with ⟨u,w,q⟩
    fin_cases q <;> simp [src,base]
  simp [flags,mem_biUnion,hs]

private lemma inv (x : (ℤ × ℤ × Fin 4)) :
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  sector (v x) x.2.2 = x := by
  intro v sector
  rcases x with ⟨x,y,q⟩
  simp [sector,v]

private lemma memFan {A : Finset Cell} {z : Cell} {i : Fin 4} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  i ∈ fan A z ↔ sector z i ∈ flags A := by
  intro src base sector flags fan
  simp only [fan,mem_filter,mem_univ,true_and]
  exact memFlags.symm

private lemma selfFan {A : Finset Cell} {x : (ℤ × ℤ × Fin 4)} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  ∀ (_hx : x ∈ flags A),
  x.2.2 ∈ fan A (v x) := by
  intro src v base sector flags fan hx
  exact memFan.mpr (by rwa [inv])

-- Rotate a fan to start at the beginning of any long enough free interval.
private lemma fit (S Y : Finset (Fin 4)) :
  let arc (R : Finset (Fin 4)) : Prop :=
    ∀ q ∈ R, q + 2 ∈ R → q + 1 ∈ R ∨ q + 3 ∈ R
  let room (m : ℕ) (Y : Finset (Fin 4)) := ∃ i : Fin 4, ∀ j : Fin 4, j.val < m → i+j ∈ Y
  arc S → room S.card Y → ∃ i : Fin 4, ∀ q ∈ S, q+i ∈ Y := by
  intro arc room hs h
  have rotate : ∀ T : Finset (Fin 4), arc T →
      ∃ i : Fin 4, ∀ q ∈ T, (q+i).val < T.card := by
    unfold arc
    decide
  obtain ⟨r,hr⟩ := rotate S hs
  obtain ⟨i,hi⟩ := h
  refine ⟨r+i,?_⟩
  intro q hq
  rw [← add_assoc,add_comm _ i]
  exact hi _ (hr _ hq)

-- Hall's condition for the non-singletons. Each real bin has two virtual
-- names. Only a completely free bin can have two nonempty names.
private lemma capacity {X A : Finset Cell} (S : Cell → Finset (Fin 4))
    (C : Cell × Bool → Finset (Fin 4)) :
  let arc (R : Finset (Fin 4)) : Prop :=
    ∀ q ∈ R, q + 2 ∈ R → q + 1 ∈ R ∨ q + 3 ∈ R
  let room (m : ℕ) (Y : Finset (Fin 4)) := ∃ i : Fin 4, ∀ j : Fin 4, j.val < m → i+j ∈ Y
  ∀ (_hs : ∀ z ∈ X, arc (S z))
    (_supply : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → (X.filter (fun z => m ≤ (S z).card)).card ≤
      ((A ×ˢ (univ : Finset Bool)).filter (fun p => room m (C p))).card)
    (_big : ∀ z ∈ X, 2 ≤ (S z).card),
  ∃ g : Cell → Cell × Bool, Set.InjOn g ↑X ∧ ∀ z ∈ X, (g z).1 ∈ A ∧
    ∃ i : Fin 4, ∀ q ∈ S z, q+i ∈ C (g z) := by
  intro arc room hs supply big
  classical
  let B := A ×ˢ (univ : Finset Bool)
  let t : X → Finset (Cell × Bool) := fun z => B.filter (fun p => room (S z).card (C p))
  have hh : ∀ U : Finset X, U.card ≤ (U.biUnion t).card := by
    intro U
    by_cases hu : U.Nonempty
    · obtain ⟨z,hz,low⟩ := U.exists_min_image (fun y => (S y).card) hu
      have ib : Set.MapsTo (fun x : X => x.val) ↑U ↑(X.filter (fun x => (S z).card ≤ (S x).card)) :=
        fun y hy => mem_filter.mpr ⟨y.property,low y hy⟩
      have hb := card_le_card_of_injOn (fun x : X => x.val) ib Subtype.val_injective.injOn
      have upper : (S z).card ≤ 4 := by simpa using card_le_univ (S z)
      exact hb.trans ((supply _ (big _ z.property) upper).trans
        (card_le_card fun _ hp => mem_biUnion.mpr ⟨z,hz,hp⟩))
    simp [not_nonempty_iff_eq_empty.mp hu]
  obtain ⟨b,ib,hb⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hh
  let g := fun z => if h : z ∈ X then b ⟨z,h⟩ else ((0,0),false)
  have gb (z : X) : g z = b z := dif_pos z.property
  refine ⟨g,?_,?_⟩
  · intro z hz w hw e
    rw [gb ⟨z,hz⟩,gb ⟨w,hw⟩] at e
    exact congrArg Subtype.val (ib e)
  · intro z hz
    rw [gb ⟨z,hz⟩]
    obtain ⟨hp,hc⟩ := mem_filter.mp (hb ⟨z,hz⟩)
    exact ⟨(mem_product.mp hp).1,fit _ _ (hs _ hz) hc⟩

-- Use s of the completely free bins twice. This gains s places for
-- doubles at a cost of s in each of the two higher thresholds.
set_option maxHeartbeats 1100000 in
private lemma splitBins (A : Finset Cell) (G : Cell → Finset (Fin 4))
    (N : ℕ → ℕ) (s : ℕ) :
  let room (m : ℕ) (Y : Finset (Fin 4)) := ∃ i : Fin 4, ∀ j : Fin 4, j.val < m → i+j ∈ Y
  let B := fun m => A.filter fun p => room m (G p)
  N 4 + s ≤ (B 4).card → N 3 + s ≤ (B 3).card → N 2 ≤ (B 2).card + s →
  ∃ C : Cell × Bool → Finset (Fin 4),
    (∀ x, C x ⊆ G x.1) ∧
    (∀ x y : Cell × Bool, x.1 = y.1 → ∀ i ∈ C x, i ∈ C y → x = y) ∧
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 → N m ≤
      ((A ×ˢ (univ : Finset Bool)).filter (fun p => room m (C p))).card := by
  intro room B h4 h3 h2
  obtain ⟨E,he,ec⟩ := exists_subset_card_eq (show s ≤ (B 4).card by omega)
  let P : Finset (Fin 4) := {0,1}
  let Q : Finset (Fin 4) := {2,3}
  let C := fun x : Cell × Bool =>
    if x.1 ∈ E then (if x.2 then Q else P) else (if x.2 then ∅ else G x.1)
  have both : room 2 P ∧ room 2 Q := by
    refine ⟨⟨0,?_⟩,⟨2,?_⟩⟩ <;> intro j <;> fin_cases j <;> decide
  have apart (p : Cell) : Disjoint (C (p,false)) (C (p,true)) := by
    by_cases hp : p ∈ E
    · simp only [C,hp,if_true,Bool.false_eq_true,if_false]
      decide
    simp [C,hp]
  have all' (p) (hp : p ∈ E) (i : Fin 4) : i ∈ G p := by
    obtain ⟨b,hb⟩ := (mem_filter.mp (he hp)).2
    simpa using hb (i-b) (Fin.isLt _)
  refine ⟨C,?_,?_,?_⟩
  · rintro ⟨p,b⟩ i hi
    by_cases hp : p ∈ E
    · exact all' p hp i
    cases b <;> simp [C,hp] at hi
    exact hi
  · rintro ⟨p,b⟩ ⟨q,d⟩ (rfl : p = q) i h k
    cases b <;> cases d
    · rfl
    · exact (disjoint_left.mp (apart p) h k).elim
    · exact (disjoint_left.mp (apart p) k h).elim
    · rfl
  let out := fun m => (A ×ˢ (univ : Finset Bool)).filter fun p => room m (C p)
  let lo := fun p : Cell => (p,false)
  let hi := fun p : Cell => (p,true)
  have il : Function.Injective lo := fun _ _ e => congrArg Prod.fst e
  have ih : Function.Injective hi := fun _ _ e => congrArg Prod.fst e
  intro m hm mu
  change N m ≤ (out m).card
  by_cases e : m = 2
  · subst m
    have hd : Disjoint ((B 2).image lo) (E.image hi) := by
      apply disjoint_left.mpr
      intro x h k
      obtain ⟨p,_,rfl⟩ := mem_image.mp h
      obtain ⟨q,_,eq⟩ := mem_image.mp k
      exact (show (true : Bool) ≠ false by decide) (congrArg Prod.snd eq)
    have sub : (B 2).image lo ∪ E.image hi ⊆ out 2 := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        obtain ⟨a,b⟩ := mem_filter.mp hp
        refine mem_filter.mpr ⟨mem_product.mpr ⟨a,mem_univ _⟩,?_⟩
        by_cases e : p ∈ E
        · simpa [C,lo,e] using both.1
        simpa [C,lo,e] using b
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (he hp)).1,mem_univ _⟩,?_⟩
      simpa [C,hi,hp] using both.2
    refine le_trans ?_ (card_le_card sub)
    rw [card_union_of_disjoint hd,card_image_of_injective _ il,card_image_of_injective _ ih,ec]
    exact h2
  have bound : N m + s ≤ (B m).card := by
    rcases (show m = 3 ∨ m = 4 by omega) with rfl|rfl
    · exact h3
    exact h4
  have sub : (B m \ E).image lo ⊆ out m := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp a).1,mem_univ _⟩,?_⟩
    simpa [C,lo,b] using (mem_filter.mp a).2
  refine le_trans ?_ (card_le_card sub)
  rw [card_image_of_injective _ il]
  have := le_card_sdiff E (B m)
  omega

private lemma extendLayout {A U X : Finset Cell} {f : Cell → Cell} {k : Cell → Fin 4} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let flags (A : Finset Cell) := A.biUnion src
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  let domain (A U : Finset Cell) := (flags A).filter (fun x => v x ∈ U)
  let layout (A U : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) : Prop :=
    (∀ x ∈ domain A U, f (v x) ∈ A) ∧ Set.InjOn (slots f k) ↑(domain A U)
  ∀ (_pack : layout A U f k)
    (g : Cell → Cell)
    (l : Cell → Fin 4)
    (_hX : ∀ z ∈ X, z ∉ U)
    (_fresh : ∀ x ∈ domain A X, g (v x) ∈ A ∧ slots g l x ∉ (domain A U).image (slots f k))
    (_hj : Set.InjOn (slots g l) ↑(domain A X)),
  ∃ (w : Cell → Cell) (i : Cell → Fin 4), layout A (U ∪ X) w i ∧
      ∀ z ∈ U, w z = f z ∧ i z = k z := by
  intro src v flags slots domain layout pack g l hX fresh hj
  let w := fun z => if z ∈ U then f z else g z
  let i := fun z => if z ∈ U then k z else l z
  have old (x : (ℤ × ℤ × Fin 4)) (hx : x ∈ domain A U) : slots w i x = slots f k x := by
    simp [slots,w,i,(mem_filter.mp hx).2]
  have new' (x : (ℤ × ℤ × Fin 4)) (hx : x ∈ domain A X) : slots w i x = slots g l x := by
    simp [slots,w,i,hX _ (mem_filter.mp hx).2]
  have split' {x : (ℤ × ℤ × Fin 4)} (hx : x ∈ domain A (U ∪ X)) : x ∈ domain A U ∨ x ∈ domain A X := by
    simp only [domain,mem_filter,mem_union] at hx ⊢
    tauto
  refine ⟨w,i,⟨?_,?_⟩,fun z hz => by simp [w,i,hz]⟩
  · intro x hx
    change (slots w i x).1 ∈ A
    rcases split' hx with hu|hu
    · rw [old _ hu]
      exact pack.1 _ hu
    rw [new' _ hu]
    exact (fresh x hu).1
  · intro x hx y hy e
    rcases split' hx with h|h <;> rcases split' hy with h'|h'
    · rw [old _ h,old _ h'] at e
      exact pack.2 h h' e
    · rw [old _ h,new' _ h'] at e
      exact ((fresh y h').2 (mem_image.mpr ⟨x,h,e⟩)).elim
    · rw [new' _ h,old _ h'] at e
      exact ((fresh x h).2 (mem_image.mpr ⟨y,h',e.symm⟩)).elim
    · rw [new' _ h,new' _ h'] at e
      exact hj h h' e

set_option maxHeartbeats 950000 in
private lemma forLarge {A U : Finset Cell} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let verts (A : Finset Cell) := (flags A).image v
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  let arc (R : Finset (Fin 4)) : Prop :=
    ∀ q ∈ R, q + 2 ∈ R → q + 1 ∈ R ∨ q + 3 ∈ R
  let domain (A U : Finset Cell) := (flags A).filter (fun x => v x ∈ U)
  let layout (A U : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) : Prop :=
    (∀ x ∈ domain A U, f (v x) ∈ A) ∧ Set.InjOn (slots f k) ↑(domain A U)
  let room (m : ℕ) (Y : Finset (Fin 4)) := ∃ i : Fin 4, ∀ j : Fin 4, j.val < m → i+j ∈ Y
  ∀ (_hr : ∀ z, arc (fan A z))
    (f : Cell → Cell)
    (k : Cell → Fin 4)
    (_pack : layout A U f k)
    (G : Cell → Finset (Fin 4))
    (_free : ∀ p ∈ A, ∀ i ∈ G p, (p,i) ∉ (domain A U).image (slots f k))
    (s : ℕ),
    let N := fun m => ((verts A \ U).filter fun z => m ≤ (fan A z).card).card
    let L := fun m => (A.filter fun p => room m (G p)).card
    N 4 + s ≤ L 4 → N 3 + s ≤ L 3 → N 2 ≤ L 2 + s →
  ∃ (W : Finset Cell) (w : Cell → Cell) (i : Cell → Fin 4), layout A W w i ∧
      (∀ z ∈ U, z ∈ W ∧ w z = f z ∧ i z = k z) ∧
      (∀ z ∈ verts A \ W, (fan A z).card ≤ 1) := by
  intro src v base sector flags verts slots fan arc domain layout room hr f k pack G free s N L h4 h3 h2
  obtain ⟨C,sub,apart,supply⟩ := splitBins A G N s h4 h3 h2
  classical
  let X := (verts A \ U).filter (fun z => 2 ≤ (fan A z).card)
  have ss (m : ℕ) (hm : 2 ≤ m) (hu : m ≤ 4) :
      (X.filter (fun z => m ≤ (fan A z).card)).card ≤
        ((A ×ˢ (univ : Finset Bool)).filter fun p => room m (C p)).card := by
    refine le_trans (card_le_card ?_) (supply m hm hu)
    intro z hz
    obtain ⟨hx,hm'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hm'⟩
  obtain ⟨b,hi,hb⟩ := capacity (X := X) (A := A) (fan A) C (fun z _ => hr z) ss
    (fun _ hz => (mem_filter.mp hz).2)
  let g := fun z => (b z).1
  have pick (z : Cell) : ∃ i : Fin 4, z ∈ X → ∀ q ∈ fan A z, q+i ∈ C (b z) := by
    by_cases hz : z ∈ X
    · obtain ⟨i,hi'⟩ := (hb _ hz).2
      exact ⟨i,fun _ => hi'⟩
    exact ⟨0,fun hz' => (hz hz').elim⟩
  choose l hl using pick
  have place (x) (hx : x ∈ domain A X) : x.2.2 + l (v x) ∈ C (b (v x)) :=
    hl _ (mem_filter.mp hx).2 _ (selfFan (mem_filter.mp hx).1)
  have fresh (x) (hx : x ∈ domain A X) :
      g (v x) ∈ A ∧ slots g l x ∉ (domain A U).image (slots f k) := by
    have hp := (hb _ (mem_filter.mp hx).2).1
    exact ⟨hp,free _ hp _ (sub _ (place x hx))⟩
  have inj : Set.InjOn (slots g l) ↑(domain A X) := by
    intro x hx y hy e
    have same := congrArg Prod.fst e
    have eq : x.2.2 + l (v x) = y.2.2 + l (v y) := congrArg Prod.snd e
    have eb : b (v x) = b (v y) :=
      apart _ _ same _ (place x hx) (by rw [eq]; exact place y hy)
    have ve := hi (mem_filter.mp hx).2 (mem_filter.mp hy).2 eb
    rw [ve] at eq
    calc
      x = sector (v x) x.2.2 := (inv _).symm
      _ = sector (v y) y.2.2 := by rw [ve,add_right_cancel eq]
      _ = y := inv _
  obtain ⟨w,i,hwi,hfix⟩ := extendLayout pack g l
    (fun _ hz => (mem_sdiff.mp (mem_filter.mp hz).1).2) fresh inj
  refine ⟨U ∪ X,w,i,hwi,fun z hz => ⟨mem_union_left _ hz,hfix z hz⟩,?_⟩
  intro z hz
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hz
  by_contra h
  exact hn (mem_union_right _ (mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨hv,fun hu => hn (mem_union_left _ hu)⟩,by omega⟩))

private lemma totalFlags (A : Finset Cell) :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let flags (A : Finset Cell) := A.biUnion src
  (flags A).card = 4*A.card := by
  intro src flags
  have hd : (↑A : Set Cell).PairwiseDisjoint src := by
    intro p hp q hq e
    apply disjoint_left.mpr
    intro x hx hy
    rcases p with ⟨u,y⟩
    rcases q with ⟨s,t⟩
    simp [src] at hx hy
    grind
  have hn (p : Cell) : (src p).card = 4 := by simp [src]
  unfold flags
  rw [card_biUnion hd, sum_const_nat (fun p _ => hn p),mul_comm]

-- Extend the remaining singleton fans by an arbitrary finite injection.

private lemma finishSingles {A U : Finset Cell} {f : Cell → Cell} {k : Cell → Fin 4} :
  let src : Cell → Finset (ℤ × ℤ × Fin 4) := fun p =>
      {(p.1, p.2, 0), (p.1, p.2, 1), (p.1, p.2, 2), (p.1, p.2, 3)}
  let v : (ℤ × ℤ × Fin 4) → Cell := fun ⟨x,y,q⟩ =>
      (x + (if q = 1 ∨ q = 2 then 1 else 0), y + (if q = 2 ∨ q = 3 then 1 else 0))
  let base (x : (ℤ × ℤ × Fin 4)) : Cell := (x.1,x.2.1)
  let sector (p : Cell) (q : Fin 4) : (ℤ × ℤ × Fin 4) :=
    (p.1 - (if q = 1 ∨ q = 2 then 1 else 0),
     p.2 - (if q = 2 ∨ q = 3 then 1 else 0),q)
  let flags (A : Finset Cell) := A.biUnion src
  let verts (A : Finset Cell) := (flags A).image v
  let slots (f : Cell → Cell) (k : Cell → Fin 4) (x : (ℤ × ℤ × Fin 4)) :=
    (f (v x), x.2.2 + k (v x))
  let fan (A : Finset Cell) (z : Cell) : Finset (Fin 4) :=
    univ.filter fun q => base (sector z q) ∈ A
  let domain (A U : Finset Cell) := (flags A).filter (fun x => v x ∈ U)
  let layout (A U : Finset Cell) (f : Cell → Cell) (k : Cell → Fin 4) : Prop :=
    (∀ x ∈ domain A U, f (v x) ∈ A) ∧ Set.InjOn (slots f k) ↑(domain A U)
  ∀ (_pack : layout A U f k) (_small : ∀ z ∈ verts A \ U, (fan A z).card ≤ 1),
  ∃ (w : Cell → Cell) (i : Cell → Fin 4),
      (∀ x ∈ flags A, w (v x) ∈ A) ∧ Set.InjOn (slots w i) ↑(flags A) ∧
      ∀ z ∈ U, w z = f z ∧ i z = k z := by
  intro src v base sector flags verts slots fan domain layout pack small
  classical
  let X := verts A \ U
  let B := domain A U
  let R := A ×ˢ (univ : Finset (Fin 4))
  let D := R \ B.image (slots f k)
  have sub : B.image (slots f k) ⊆ R := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨pack.1 x hx,mem_univ _⟩
  have bound : (domain A X).card ≤ D.card := by
    have ks : domain A X ⊆ flags A \ B := by
      intro x hx
      obtain ⟨hm,hn⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hm,fun hu => (mem_sdiff.mp hn).2 (mem_filter.mp hu).2⟩
    refine le_trans (card_le_card ks) ?_
    have hsq : B ⊆ flags A := filter_subset _ _
    have se := card_sdiff_add_card_eq_card hsq
    have sr := card_sdiff_add_card_eq_card sub
    change D.card + _ = R.card at sr
    have im : (B.image (slots f k)).card ≤ B.card := card_image_le
    have cr : R.card = 4*A.card := by simp [R,mul_comm]
    rw [totalFlags] at se
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(domain A X) ≤ Fintype.card ↥D from by simpa)
  let b : (ℤ × ℤ × Fin 4) → Cell × Fin 4 := fun x =>
    if h : x ∈ domain A X then e ⟨x,h⟩ else ((0,0),0)
  have value (x) (hx : x ∈ domain A X) : b x = (e ⟨x,hx⟩).val := dif_pos hx
  have bx (x) (hx : x ∈ domain A X) : b x ∈ D := by
    rw [value x hx]
    exact (e ⟨x,hx⟩).property
  have anchor (z) : ∃ a : (ℤ × ℤ × Fin 4), ∀ x ∈ domain A X, v x = z → x = a := by
    by_cases hz : z ∈ X
    · obtain ⟨t,ht,vt⟩ := mem_image.mp (mem_sdiff.mp hz).1
      refine ⟨t,fun x hx vx => ?_⟩
      have hp := card_le_one.mp (small _ hz)
      have xx : x.2.2 ∈ fan A (v x) := selfFan (mem_filter.mp hx).1
      have tt : t.2.2 ∈ fan A (v t) := selfFan ht
      rw [vx] at xx
      rw [vt] at tt
      calc
        x = sector (v x) x.2.2 := (inv x).symm
        _ = sector (v t) t.2.2 := by rw [vx,vt,hp _ xx _ tt]
        _ = t := inv t
    exact ⟨(0,0,0),fun _ hx hx' => (hz (hx' ▸ (mem_filter.mp hx).2)).elim⟩
  choose a ha using anchor
  let g := fun z => (b (a z)).1
  let l := fun z => (b (a z)).2 - (a z).2.2
  have bs (x) (hx : x ∈ domain A X) : slots g l x = b x := by
    have ea := (ha _ _ hx rfl).symm
    simp [slots,g,l,ea]
  have fresh (x) (hx : x ∈ domain A X) :
      g (v x) ∈ A ∧ slots g l x ∉ (domain A U).image (slots f k) := by
    change (slots g l x).1 ∈ A ∧ _
    rw [bs _ hx]
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (bx x hx)
    exact ⟨(mem_product.mp hm).1,hn⟩
  have inj : Set.InjOn (slots g l) ↑(domain A X) := by
    intro x hx y hy eq
    rw [bs _ hx,bs _ hy,value _ hx,value _ hy] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  obtain ⟨w,i,hwi,hfix⟩ := extendLayout pack g l (fun _ hz => (mem_sdiff.mp hz).2) fresh inj
  have all' : domain A (U ∪ X) = flags A := by
    ext x
    unfold domain
    rw [mem_filter,and_iff_left_iff_imp]
    intro hx
    by_cases hu : v x ∈ U
    · exact mem_union_left _ hu
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem v hx,hu⟩)
  change layout A (U ∪ X) w i at hwi
  unfold layout at hwi
  rw [all'] at hwi
  exact ⟨w,i,hwi.1,hwi.2,hfix⟩

private lemma representatives (A : Finset Cell) (W : Cell → Finset (Cell × Fin 4))
    (uniq : ∀ p ∈ A, ∀ x ∈ W p, ∀ t ∈ A, ∀ y ∈ W t, x.1 = y.1 → p = t ∧ x = y) :
    let U := A.biUnion fun p => (W p).image Prod.fst
    ∃ (f : Cell → Cell) (k : Cell → Fin 4),
      (∀ z ∈ U, f z ∈ A ∧ (z,k z) ∈ W (f z)) ∧
      ∀ p ∈ A, ∀ x ∈ W p, f x.1 = p ∧ k x.1 = x.2 := by
  intro U
  have get (z : Cell) : ∃ v : Cell × Fin 4, z ∈ U → v.1 ∈ A ∧ (z,v.2) ∈ W v.1 := by
    by_cases hz : z ∈ U
    · obtain ⟨p,hp,hz'⟩ := mem_biUnion.mp hz
      obtain ⟨⟨w,i⟩,hi,e⟩ := mem_image.mp hz'
      change w = z at e
      subst z
      exact ⟨(p,i),fun _ => ⟨hp,hi⟩⟩
    · exact ⟨(0,0),fun h => (hz h).elim⟩
  choose v hv using get
  refine ⟨fun z => (v z).1,fun z => (v z).2, hv, ?_⟩
  intro p hp x hx
  have h := hv x.1 (mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ hx⟩)
  obtain ⟨e,a⟩ := uniq _ h.1 _ h.2 p hp x hx rfl
  exact ⟨e,(Prod.mk.inj a).2⟩

private lemma flagCells (A : Finset Cell) (u : Fin 4 → Cell) :
    let tag := fun x : ℤ × ℤ × Fin 4 => ((x.1,x.2.1) : Cell) + u x.2.2
    let flags := A.biUnion fun p =>
      {(p.1,p.2,(0 : Fin 4)),(p.1,p.2,1),(p.1,p.2,2),(p.1,p.2,3)}
    let F := fun z : Cell => univ.filter fun i => z - u i ∈ A
    flags.image tag = (A.biUnion fun p => (univ : Finset (Fin 4)).image fun i => p + u i) ∧
      ∀ x ∈ flags, x.2.2 ∈ F (tag x) := by
  intro tag flags F
  have test (x : ℤ × ℤ × Fin 4) : x ∈ flags ↔ (x.1,x.2.1) ∈ A := memFlags
  constructor
  · ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨_,(test x).mp hx,mem_image.mpr ⟨x.2.2,mem_univ _,rfl⟩⟩
    · intro hz
      obtain ⟨p,hp,hz'⟩ := mem_biUnion.mp hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz'
      exact mem_image.mpr ⟨(p.1,p.2,i),(test _).mpr hp,rfl⟩
  · intro x hx
    simpa [F,tag] using (test x).mp hx

private lemma flagEq {x y : ℤ × ℤ × Fin 4} (u : Fin 4 → Cell)
    (ht : ((x.1,x.2.1) : Cell) + u x.2.2 = ((y.1,y.2.1) : Cell) + u y.2.2)
    (hi : x.2.2 = y.2.2) : x = y := by
  rw [hi] at ht
  have e := add_right_cancel ht
  exact Prod.ext (Prod.mk.inj e).1 (Prod.ext (Prod.mk.inj e).2 hi)

private lemma positive (A : Finset Cell)
    (h : ∃ x y : ℤ, {(x,y),(x+1,y),(x,y+1),(x+1,y+1)} ⊆ A) :
    let u := fun i : Fin 4 =>
      ((if i = 1 ∨ i = 2 then 1 else 0, if i = 2 ∨ i = 3 then 1 else 0) : Cell)
    let V := A.biUnion fun p => univ.image fun i => p + u i
    let F := fun z : Cell => univ.filter fun i => z - u i ∈ A
    let r := (V.filter fun z => 4 ≤ (F z).card).card
    0 < r := by
  intro u V F r
  obtain ⟨x,y,e⟩ := h
  have a : (x,y) ∈ A := e (by simp)
  have b : (x+1,y) ∈ A := e (by simp)
  have c : (x,y+1) ∈ A := e (by simp)
  have d : (x+1,y+1) ∈ A := e (by simp)
  let z := (x+1,y+1)
  have hv : z ∈ V := mem_biUnion.mpr ⟨(x,y),a,mem_image.mpr ⟨2,mem_univ _,rfl⟩⟩
  have full : F z = univ := by
    apply eq_univ_of_forall
    intro i
    fin_cases i <;> simp +decide [F,u,z,Prod.mk_sub_mk,a,b,c,d]
  exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hv,by rw [full,card_univ,Fintype.card_fin]⟩⟩

def H1 : Prop :=
  ∀ A : Finset Cell, A.Nonempty → edgeConnected A → IsConnected (shape A)ᶜ →
    let u := fun i : Fin 4 =>
      ((if i = 1 ∨ i = 2 then 1 else 0, if i = 2 ∨ i = 3 then 1 else 0) : Cell)
    let V := A.biUnion fun p => univ.image fun i => p + u i
    let F := fun z : Cell => univ.filter fun i => z - u i ∈ A
    let r := (V.filter fun z => 4 ≤ (F z).card).card
    V.card+r = 2*A.card+2 ∧ (∀ z : Cell, ∀ i ∈ F z, i+2 ∈ F z → i+1 ∈ F z ∨ i+3 ∈ F z)

def H2 : Prop :=
  ∀ A : Finset Cell, 2 ≤ A.card → edgeConnected A →
    let u := fun i : Fin 4 =>
      ((if i = 1 ∨ i = 2 then 1 else 0, if i = 2 ∨ i = 3 then 1 else 0) : Cell)
    let V := A.biUnion fun p => univ.image fun i => p + u i
    let F := fun z : Cell => univ.filter fun i => z - u i ∈ A
    let r := (V.filter fun z => 4 ≤ (F z).card).card
    0 < r → V.card+r = 2*A.card+2 → (∀ z : Cell, ∀ i ∈ F z, i+2 ∈ F z → i+1 ∈ F z ∨ i+3 ∈ F z) →
    let d := fun i : Fin 4 => match i with
      | 0 => ((1,0) : Cell) | 1 => (0,1) | 2 => (-1,0) | 3 => (0,-1)
    let ends := fun (b : Cell → Fin 4) (x : Cell × Bool) =>
      if x.2 then x.1 + d (b x.1) else x.1
    (∀ (M : Finset Cell) b, let D := M ×ˢ (univ : Finset Bool)
      Set.MapsTo (ends b) ↑D ↑A → Set.InjOn (ends b) ↑D → M.card+r+1 < A.card) →
    ∃ (W : Cell → Finset (Cell × Fin 4)) (R : Finset Cell) (s : ℕ),
      let S := fun x : Cell × Fin 4 => (F x.1).image fun i => i + x.2
      let G := fun p => univ \ (W p).biUnion S
      let U := A.biUnion fun p => (W p).image Prod.fst
      let N := fun m => ((V \ U).filter fun z => m ≤ (F z).card).card
      let L := fun m => (A.filter fun p => ∃ i : Fin 4, ∀ j : Fin 4, j.val < m → i+j ∈ G p).card
      R ⊆ A ∧ R.card ≤ r+1 ∧
      (∀ p ∈ A, ∀ x ∈ W p, x.1 ∈ V ∧ ∀ t ∈ A, ∀ y ∈ W t,
        (x.1 = y.1 → p = t ∧ x = y) ∧ (p = t → x ≠ y → Disjoint (S x) (S y))) ∧
      (∀ X ⊆ A, X.Nonempty → Disjoint X R →
        ∃ p ∈ A \ X, ∃ x ∈ W p, ∃ q ∈ F x.1,
          let t := p + d (q+x.2)
          t ∈ X ∧ (x.1 - u q + u (q+2),x.2) ∈ W t) ∧
      N 4 + s ≤ L 4 ∧ N 3 + s ≤ L 3 ∧ N 2 ≤ L 2 + s

section
set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_mse_253518_c2_R1_H1_R1_H2_R1.H2 := by
  intro count label
  unfold OMA.R_mse_253518_c2_R1_H1_R1_H2_R1.H2
  intro A hn he hc hb flags corner tag ok ray ends matchable few
  unfold H1 at count
  unfold H2 at label
  let u := fun i : Fin 4 =>
    ((if i = 1 ∨ i = 2 then 1 else 0, if i = 2 ∨ i = 3 then 1 else 0) : Cell)
  let V := A.biUnion fun p => univ.image fun i => p + u i
  let F := fun z : Cell => univ.filter fun i => z - u i ∈ A
  let r := (V.filter fun z => 4 ≤ (F z).card).card
  have ver : flags.image tag = V := (flagCells A u).1
  have ce : V.card + r = 2*A.card+2 ∧ (∀ z : Cell, ∀ i ∈ F z, i+2 ∈ F z → i+1 ∈ F z ∨ i+3 ∈ F z) :=
    count A (card_pos.mp (by omega)) he hc
  obtain ⟨eq,arc⟩ := ce
  have bad : ∀ M d, matchable M d → M.card+r+1 < A.card := by
    intro M d hm
    have h := few M d hm
    rw [ver] at h
    omega
  obtain ⟨W,R,s,hr,sz,compat,links,h4,h3,h2⟩ :=
    label A hn he (positive A hb) eq arc (fun M b a i => bad M b ⟨a,i⟩)
  let S := fun x : Cell × Fin 4 => (F x.1).image fun i => i + x.2
  let U := A.biUnion fun p => (W p).image Prod.fst
  let G := fun p => (univ : Finset (Fin 4)) \ (W p).biUnion S
  have uniq : ∀ p ∈ A, ∀ x ∈ W p, ∀ t ∈ A, ∀ y ∈ W t,
      x.1 = y.1 → p = t ∧ x = y :=
    fun p hp x hx t ht y hy => ((compat p hp x hx).2 t ht y hy).1
  obtain ⟨f,k,hfk,spec⟩ := representatives A W uniq
  let slot := fun x : ℤ × ℤ × Fin 4 => (f (tag x),x.2.2 + k (tag x))
  let fixed := flags.filter fun x => tag x ∈ U
  have loc (x) (hx : x ∈ fixed) :
      f (tag x) ∈ A ∧ (tag x,k (tag x)) ∈ W (f (tag x)) ∧
      (slot x).2 ∈ S (tag x,k (tag x)) := by
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    exact ⟨(hfk _ h').1,(hfk _ h').2,mem_image_of_mem _ ((flagCells A u).2 _ h)⟩
  have inj : Set.InjOn slot ↑fixed := by
    intro x hx y hy eq
    change slot x = slot y at eq
    obtain ⟨hp,hx',hi⟩ := loc x hx
    obtain ⟨ht,hy',hj⟩ := loc y hy
    have same : (tag x,k (tag x)) = (tag y,k (tag y)) := by
      by_contra ne
      have sep : Disjoint (S (tag x,k (tag x))) (S (tag y,k (tag y))) :=
        ((compat _ hp _ hx').2 _ ht _ hy').2 (congrArg Prod.fst eq) ne
      exact disjoint_left.mp sep hi (by rw [eq]; exact hj)
    apply flagEq u (congrArg Prod.fst same)
    have dir : x.2.2 + k (tag x) = y.2.2 + k (tag y) := congrArg Prod.snd eq
    rw [show k (tag x) = k (tag y) from congrArg Prod.snd same] at dir
    exact add_right_cancel dir
  have free : ∀ p ∈ A, ∀ i ∈ G p, (p,i) ∉ fixed.image slot := by
    intro p _ i hi him
    have hf := (mem_sdiff.mp hi).2
    obtain ⟨x,hx,eq⟩ := mem_image.mp him
    change slot x = (p,i) at eq
    apply hf
    obtain ⟨_,hx',hslot⟩ := loc x hx
    exact mem_biUnion.mpr ⟨_,(show f (tag x) = p from congrArg Prod.fst eq) ▸ hx',
      (show (slot x).2 = i from congrArg Prod.snd eq) ▸ hslot⟩
  change ((V \ U).filter fun z => 4 ≤ (F z).card).card + s ≤ _ at h4
  change ((V \ U).filter fun z => 3 ≤ (F z).card).card + s ≤ _ at h3
  change ((V \ U).filter fun z => 2 ≤ (F z).card).card ≤ _ at h2
  rw [← ver] at h4 h3 h2
  obtain ⟨Y,w,l,pack,fix,small⟩ := forLarge (A := A) (U := U) arc f k
    ⟨fun x hx => (loc x hx).1,inj⟩ G free s h4 h3 h2
  obtain ⟨g,j,hg,hj,same⟩ := finishSingles (A := A) (U := Y) (f := w) (k := l) pack small
  have still (p) (hp : p ∈ A) (x) (hx : x ∈ W p) : g x.1 = p ∧ j x.1 = x.2 := by
    obtain ⟨hy,e,d⟩ := fix _ (mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ hx⟩)
    obtain ⟨e',d'⟩ := same _ hy
    obtain ⟨a,b⟩ := spec _ hp _ hx
    exact ⟨e'.trans (e.trans a),d'.trans (d.trans b)⟩
  change R.card ≤ r+1 at sz
  refine ⟨g,j,R,⟨hg,hj⟩,hr,by rw [ver]; omega,?_⟩
  intro X sub nonempty away
  obtain ⟨p,hp,⟨z,i⟩,hz,q,hq,ht,hw⟩ := links X sub nonempty away
  let a := z - u q
  let t := p + ray (q+i)
  have ha : a ∈ A := (mem_filter.mp hq).2
  obtain ⟨gz,jz⟩ : g z = p ∧ j z = i := still _ (mem_sdiff.mp hp).1 _ hz
  obtain ⟨gw,jw⟩ : g (a+u (q+2)) = t ∧ j (a+u (q+2)) = i := still _ (sub ht) _ hw
  refine ⟨a,ha,q,?_⟩
  change g (a+u q) ∈ A \ X ∧ g (a+u (q+2)) ∈ X ∧ j (a+u q) = j (a+u (q+2)) ∧
    g (a+u (q+2)) = g (a+u q) + ray (q+j (a+u q))
  rw [show a + u q = z from sub_add_cancel _ _,gz,jz,gw,jw]
  exact ⟨hp,ht,rfl,rfl⟩

end

end OMA.R_mse_253518_c2_R1_H1_R1_H2_R1_H2_R1
