import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Option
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

-- C(a) = edges on the card + arcs emitted by a to the rest.
def sourceScore (A : Rel V) (a : V) := edges (cardRel A a) + ∑ x : Rest a, bit (A a x)
theorem score_eq (A : Rel V) (a : V) : edges A = inc A a + sourceScore A a := by
  rw [edges, split _ a]
  simp_rw [inc_split A a, Finset.sum_add_distrib]
  unfold sourceScore edges
  omega

theorem inc_iso (A : Rel V) (B : Rel W) (e : V ≃ W) (h : ∀ x y, A x y ↔ B (e x) (e y))
    (y : V) : inc A y = inc B (e y) := by
  unfold inc
  rw [← e.sum_comp (fun z => bit (B z (e y)))]
  exact Finset.sum_congr rfl fun x _ => congrArg bit (propext (h x y))
theorem edge_iso (A : Rel V) (B : Rel W) (e : V ≃ W) (h : ∀ x y, A x y ↔ B (e x) (e y)) :
    edges A = edges B := by
  unfold edges
  rw [← e.sum_comp (inc B)]
  exact Finset.sum_congr rfl fun x _ => inc_iso A B e h x

def out (A : Rel V) := inc (Function.swap A)
end
end GapDeck



namespace Overlap
abbrev Rel (V : Type) := V→V→Prop

-- The two deck cards have a unique pair of mutually overlapping deleted
-- points: express this intrinsically on A, by testing all whole
-- permutations whose restriction identifies the two common subcards.
-- This is independent of every degree-gap or motif-label condition.
def RecognizedPair {V : Type} (A : Rel V) (a b : V) : Prop :=
  ∀ p : Equiv.Perm V,p a≠b→
    (∀ x y,x≠a→p x≠b→y≠a→p y≠b→(A x y↔A (p x) (p y)))→
    p a=a ∧ p b=b

theorem unique_overlap_alignment {V W : Type} (A : Rel V) (B : Rel W)
    (a b : V) (ab : a≠b) (m E F : V≃W)
    (ea : E a=m a) (fb : F b=m b)
    (hE : ∀ x y,x≠a→y≠a→(A x y↔B (E x) (E y)))
    (hF : ∀ x y,x≠b→y≠b→(A x y↔B (F x) (F y)))
    (rec : RecognizedPair A a b) : E b=m b ∧ F a=m a := by
  let p:=E.trans F.symm
  have pF (x : V) : F (p x)=E x:=by simp [p]
  have pab : p a≠b:=by
    intro h
    apply ab
    apply m.injective
    rw [←ea,←fb,←pF,h]
  have H (x y : V) (xa : x≠a) (xb : p x≠b) (ya : y≠a) (yb : p y≠b) :
      A x y↔A (p x) (p y):=by
    have H0:=hF (p x) (p y) xb yb
    rw [pF,pF] at H0
    exact (hE x y xa ya).trans H0.symm
  obtain ⟨pa,pb⟩:=rec p pab H
  constructor
  · rw [←pF,pb,fb]
  · exact (congrArg F pa.symm).trans ((pF a).trans ea)

end Overlap
namespace TwoCard
open scoped Classical
noncomputable section

abbrev Rel (V : Type) := V→V→Prop

def Iso {V W : Type} (A : Rel V) (B : Rel W) := ∃ e : V≃W,∀ x y,A x y↔B (e x) (e y)

-- A card equivalence has already been extended across its single removed
-- point. Two such equivalences may disagree arbitrarily on the common card.
-- It suffices that every automorphism of that common card preserves the
-- attachment of one of the removed vertices; rigidity is NOT required.
theorem invariant_attachment_glue {V W : Type} (A : Rel V) (B : Rel W)
    (na : ∀ x,¬A x x) (nb : ∀ x,¬B x x) (a b : V) (ab : a≠b)
    (E F : V≃W) (ea : E a=F a) (eb : E b=F b)
    (hE : ∀ x y,x≠a→y≠a→(A x y↔B (E x) (E y)))
    (hF : ∀ x y,x≠b→y≠b→(A x y↔B (F x) (F y)))
    (stable : ∀ p : Equiv.Perm V,p a=a→p b=b→
       (∀ x y,x≠a→x≠b→y≠a→y≠b→(A x y↔A (p x) (p y)))→
       ∀ x,x≠a→x≠b→(A b x↔A b (p x)) ∧ (A x b↔A (p x) b))
    (crossAB : A a b↔B (F a) (F b)) (crossBA : A b a↔B (F b) (F a)) : Iso A B := by
  let p:=F.trans E.symm
  have pE (x : V) : E (p x)=F x := by simp [p]
  have pa : p a=a := E.injective ((pE a).trans ea.symm)
  have pb : p b=b := E.injective ((pE b).trans eb.symm)
  have pne (x : V) (xa : x≠a) (xb : x≠b) : p x≠a ∧ p x≠b := by
    constructor
    · intro h;apply xa;exact p.injective (h.trans pa.symm)
    · intro h;apply xb;exact p.injective (h.trans pb.symm)
  have auto (x y : V) (xa : x≠a) (xb : x≠b) (ya : y≠a) (yb : y≠b) : A x y↔A (p x) (p y) := by
    have H:=hE (p x) (p y) (pne x xa xb).1 (pne y ya yb).1
    rw [pE,pE] at H
    exact (hF x y xb yb).trans H.symm
  have S:=stable p pa pb auto
  refine ⟨F,fun x y=>?_⟩
  by_cases xb:x=b
  · subst x
    by_cases yb:y=b
    · subst y;exact iff_of_false (na b) (nb (F b))
    by_cases ya:y=a
    · subst y;exact crossBA
    have H:=hE b (p y) ab.symm (pne y ya yb).1
    rw [eb,pE] at H
    exact (S y ya yb).1.trans H
  · by_cases yb:y=b
    · subst y
      by_cases xa:x=a
      · subst x;exact crossAB
      have H:=hE (p x) b (pne x xa xb).1 ab.symm
      rw [pE,eb] at H
      exact (S x xa xb).2.trans H
    · exact hF x y xb yb

-- Full bidegrees of the recognized anchor identify the edge between the
-- two removed vertices, by comparing the corresponding first-card counts.
lemma erase_degree_count {V : Type} [Fintype V] (R : Rel V) (a b : V) :
    Nat.card {x : V // R b x} = Nat.card {x : V // x≠a ∧ R b x} + (if R b a then 1 else 0) := by
  classical
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,Fintype.card_subtype]
  let S:=Finset.univ.filter (R b)
  have E : S.erase a=Finset.univ.filter (fun x=>x≠a ∧ R b x) := by ext x; simp [S]
  rw [←E]
  change S.card=(S.erase a).card+_
  by_cases h:R b a
  · rw [if_pos h,Finset.card_erase_add_one (by simp [S,h])]
  · rw [if_neg h,Finset.erase_eq_of_notMem (by simp [S,h]),Nat.add_zero]

theorem deleted_outdegree_iso {V W : Type} [Fintype V] [Fintype W]
    (A : Rel V) (B : Rel W) (a b : V) (ab : a≠b) (E : V≃W)
    (hE : ∀ x y,x≠a→y≠a→(A x y↔B (E x) (E y))) :
    Nat.card {x : V // x≠a ∧ A b x}=Nat.card {y : W // y≠E a ∧ B (E b) y} := by
  apply Nat.card_congr
  refine ⟨fun x=>⟨E x,fun h=>x.property.1 (E.injective h),(hE b x ab.symm x.property.1).mp x.property.2⟩,
     fun y=>⟨E.symm y,fun h=>y.property.1 (by simpa using congrArg E h),?_⟩,?_,?_⟩
  · have ne : E.symm y≠a := fun h=>y.property.1 (by simpa using congrArg E h)
    apply (hE b (E.symm y) ab.symm ne).mpr
    simpa using y.property.2
  · intro x;apply Subtype.ext; simp
  · intro y;apply Subtype.ext; simp

theorem cross_from_outdegree {V W : Type} [Fintype V] [Fintype W]
    (A : Rel V) (B : Rel W) (a b : V) (ab : a≠b) (E : V≃W)
    (hE : ∀ x y,x≠a→y≠a→(A x y↔B (E x) (E y)))
    (deg : Nat.card {x : V // A b x}=Nat.card {y : W // B (E b) y}) : A b a↔B (E b) (E a) := by
  have H:=deleted_outdegree_iso A B a b ab E hE
  rw [erase_degree_count A a b,erase_degree_count B (E a) (E b),H] at deg
  by_cases h:A b a <;> by_cases k:B (E b) (E a) <;> simp_all

def outD {V : Type} (R : Rel V) (x : V) := Nat.card {u : V // R x u}
def inD {V : Type} (R : Rel V) (x : V) := outD (Function.swap R) x
def totD {V : Type} (R : Rel V) (x : V) := inD R x + outD R x
def cardTot {V : Type} (R : Rel V) (a x : V) :=
    Nat.card {u : V // u≠a ∧ R u x} + Nat.card {u : V // u≠a ∧ R x u}

theorem cardTot_iso {V W : Type} [Fintype V] [Fintype W]
    (A : Rel V) (B : Rel W) (a x : V) (ax : a≠x) (E : V≃W)
    (hE : ∀ u v,u≠a→v≠a→(A u v↔B (E u) (E v))) :
    cardTot A a x=cardTot B (E a) (E x) := by
  unfold cardTot
  rw [deleted_outdegree_iso A B a x ax E hE]
  rw [deleted_outdegree_iso (Function.swap A) (Function.swap B) a x ax E
    (fun u v hu hv=>hE v u hv hu)]

theorem cardTot_gap {V : Type} [Fintype V] (R : Rel V)
    (wa : ∀ x y, R x y→¬R y x) (a x : V) :
    totD R x=cardTot R a x ∨ totD R x=cardTot R a x+1 := by
  unfold totD inD outD cardTot
  rw [erase_degree_count (Function.swap R) a x,erase_degree_count R a x]
  change Nat.card {u : V // u≠a ∧ R u x} + (if R a x then 1 else 0) +
     (Nat.card {u : V // u≠a ∧ R x u} + (if R x a then 1 else 0)) = _ ∨ _=_
  by_cases h:R a x
  · have j:=wa a x h
    simp [Function.swap,h,j, Nat.add_assoc, Nat.add_comm]
  · by_cases j:R x a
    · simp [Function.swap,h,j, Nat.add_comm, Nat.add_left_comm]
    · simp [Function.swap,h,j]

-- The arbitrary core automorphism produced by two card identifications
-- need not preserve either attachment on its own. It suffices that it
-- factors through the two attachment stabilizers.
def PreserveCard {V : Type} (A : Rel V) (a : V) (p : Equiv.Perm V) : Prop :=
  p a=a ∧ ∀ x y,x≠a→y≠a→(A x y↔A (p x) (p y))

theorem double_stabilizer_glue {V W : Type} (A : Rel V) (B : Rel W)
    (na : ∀ x,¬A x x) (nb : ∀ x,¬B x x) (a b : V) (ab : a≠b)
    (E F : V≃W) (ea : E a=F a) (eb : E b=F b)
    (hE : ∀ x y,x≠a→y≠a→(A x y↔B (E x) (E y)))
    (hF : ∀ x y,x≠b→y≠b→(A x y↔B (F x) (F y)))
    (factor : ∀ p : Equiv.Perm V,p a=a→p b=b→
       (∀ x y,x≠a→x≠b→y≠a→y≠b→(A x y↔A (p x) (p y)))→
       ∃ s t : Equiv.Perm V, p=t.trans s ∧ PreserveCard A a s ∧ s b=b ∧ PreserveCard A b t ∧ t a=a)
    (crossAB : A a b↔B (F a) (F b)) (crossBA : A b a↔B (F b) (F a)) : Iso A B := by
  let p:=F.trans E.symm
  have pE (x : V) : E (p x)=F x := by simp [p]
  have pa : p a=a := E.injective ((pE a).trans ea.symm)
  have pb : p b=b := E.injective ((pE b).trans eb.symm)
  have p_ne (x y : V) (hxy : x≠y) (fy : p y=y) : p x≠y := by
    intro hh;apply hxy;exact p.injective (hh.trans fy.symm)
  have auto (x y : V) (xa : x≠a) (xb : x≠b) (ya : y≠a) (yb : y≠b) : A x y↔A (p x) (p y) := by
    have H:=hE (p x) (p y) (p_ne x a xa pa) (p_ne y a ya pa)
    rw [pE,pE] at H
    exact (hF x y xb yb).trans H.symm
  obtain ⟨s,t,pt,hs,sb,ht,ta⟩:=factor p pa pb auto
  let G:=s.trans E
  have ga:G a=F a:=by simp [G,hs.1,ea]
  have gb:G b=F b:=by simp [G,sb,eb]
  have eqG (x : V) : G (t x)=F x := by
    have H:=congrArg (fun q : Equiv.Perm V=>q x) pt
    change p x=s (t x) at H
    change E (s (t x))=F x
    rw [←H,pE]
  have sa_ne (x : V) (h : x≠a) : s x≠a := by
    intro hh;apply h;exact s.injective (hh.trans hs.1.symm)
  have tsb_ne (x : V) (h : x≠b) : t.symm x≠b := by
    intro hh;apply h
    simpa [ht.1] using congrArg t hh
  have onA (x y : V) (xa : x≠a) (ya : y≠a) : A x y↔B (G x) (G y) :=
    (hs.2 x y xa ya).trans (hE (s x) (s y) (sa_ne x xa) (sa_ne y ya))
  have onB (x y : V) (xb : x≠b) (yb : y≠b) : A x y↔B (G x) (G y) := by
    have hx:=tsb_ne x xb
    have hy:=tsb_ne y yb
    have H:=(ht.2 (t.symm x) (t.symm y) hx hy).symm.trans (hF (t.symm x) (t.symm y) hx hy)
    rw [←eqG (t.symm x),←eqG (t.symm y)] at H
    simpa only [Equiv.apply_symm_apply] using H
  refine ⟨G,fun x y=>?_⟩
  by_cases xa:x=a
  · subst x
    by_cases ya:y=a
    · subst y;exact iff_of_false (na a) (nb (G a))
    by_cases yb:y=b
    · subst y;simpa only [ga,gb] using crossAB
    · exact onB a y ab yb
  · by_cases ya:y=a
    · subst y
      by_cases xb:x=b
      · subst x;simpa only [ga,gb] using crossBA
      · exact onB x a xb ab
    · exact onA x y xa ya

end
end TwoCard


namespace TwoCard
open scoped Classical BigOperators
open Finset Classical
noncomputable section

lemma natIn_gap {V : Type} [Fintype V] (A : Rel V) (x : V) :
    inD A x=GapDeck.inc A x := by
  unfold inD outD
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [GapDeck.inc,GapDeck.bit,Finset.card_filter,Function.swap]

lemma natOut_gap {V : Type} [Fintype V] (A : Rel V) (x : V) :
    outD A x=GapDeck.out A x := natIn_gap (Function.swap A) x

lemma arcCard_edges {V : Type} [Fintype V] (R : Rel V) :
    Fintype.card {e : V×V // R e.1 e.2}=GapDeck.edges R := by
  let e : {p : V×V // R p.1 p.2} ≃ (Σ y : V, {x : V // R x y}) :=
    {toFun:=fun p=>⟨p.1.2,⟨p.1.1,p.2⟩⟩, invFun:=fun p=>⟨(p.2.1,p.1),p.2.2⟩,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  rw [Fintype.card_congr e,Fintype.card_sigma,GapDeck.edges]
  apply Finset.sum_congr rfl
  intro y _
  rw [←natIn_gap]
  unfold inD outD
  rw [Nat.card_eq_fintype_card]

def edgeN {V : Type} (R : Rel V) := Nat.card {e : V×V // R e.1 e.2}
lemma edges_natCard {V : Type} [Fintype V] (R : Rel V) : GapDeck.edges R=edgeN R := by
  unfold edgeN
  rw [Nat.card_eq_fintype_card,arcCard_edges]

lemma edge_cardGap {V : Type} [Fintype V] (R : Rel V) (na : ∀ x,¬ R x x) (a : V) :
    GapDeck.edges R=GapDeck.edges (GapDeck.cardRel R a)+totD R a := by
  rw [GapDeck.score_eq R a, GapDeck.sourceScore, totD, natIn_gap,natOut_gap,GapDeck.out]
  have H:=GapDeck.split (fun x=>GapDeck.bit (R a x)) a
  change GapDeck.inc (Function.swap R) a = _ at H
  rw [show GapDeck.bit (R a a)=0 from by simp [GapDeck.bit,na a],zero_add] at H
  rw [H]
  omega

-- Elementary independent edge-deck double count via sum of total degrees.
lemma sum_total_degree {V : Type} [Fintype V] (R : Rel V) :
    (∑ x,totD R x)=2*GapDeck.edges R := by
  have hout : (∑ x,GapDeck.out R x)=GapDeck.edges R := by
    unfold GapDeck.out GapDeck.edges GapDeck.inc
    change (∑ x,∑ y,GapDeck.bit (R x y))=∑ x,∑ y,GapDeck.bit (R y x)
    exact Finset.sum_comm
  unfold totD
  simp_rw [natIn_gap,natOut_gap,Finset.sum_add_distrib]
  rw [hout]
  change GapDeck.edges R+GapDeck.edges R=2*GapDeck.edges R
  omega

lemma sum_card_edges {n : ℕ} (hn : 2≤n) (R : Rel (Fin n)) (irr : ∀ x,¬R x x) :
    (∑ a,edgeN (GapDeck.cardRel R a))=edgeN R*(n-2) := by
  have H : (∑ _a : Fin n,edgeN R)=∑ a,(edgeN (GapDeck.cardRel R a)+totD R a) := by
    apply Finset.sum_congr rfl
    intro a _
    simpa only [edges_natCard] using edge_cardGap R irr a
  have ht:=sum_total_degree R
  rw [edges_natCard] at ht
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_add_distrib] at H
  rw [ht] at H
  have Hn : n*edgeN R=(n-2)*edgeN R+2*edgeN R := by
    rw [←Nat.add_mul,Nat.sub_add_cancel hn]
  have HH : n*edgeN R=(∑ a,edgeN (GapDeck.cardRel R a))+2*edgeN R := by simpa using H
  exact (Nat.add_right_cancel (Hn.symm.trans HH)).symm.trans (Nat.mul_comm _ _)

lemma deck_edges {n : ℕ} (hn : 3≤n) (A B : Rel (Fin n)) (na : ∀ x,¬A x x) (nb : ∀ x,¬B x x)
    (deck : ∃ m : Equiv.Perm (Fin n),∀ v,GapDeck.Iso (GapDeck.cardRel A v) (GapDeck.cardRel B (m v))) :
    GapDeck.edges A=GapDeck.edges B := by
  obtain ⟨m,cards⟩:=deck
  have H : (∑ a,edgeN (GapDeck.cardRel A a))=∑ b,edgeN (GapDeck.cardRel B b) := by
    calc _ = ∑ a,edgeN (GapDeck.cardRel B (m a)) :=
      Finset.sum_congr rfl (fun a _=>by
        obtain ⟨e,h⟩:=cards a
        simpa only [edges_natCard] using GapDeck.edge_iso (GapDeck.cardRel A a) (GapDeck.cardRel B (m a)) e h)
    _ = _ := Equiv.sum_comp m (fun b : Fin n=>edgeN (GapDeck.cardRel B b))
  rw [sum_card_edges (by omega) A na,sum_card_edges (by omega) B nb] at H
  rw [edges_natCard,edges_natCard]
  exact Nat.eq_of_mul_eq_mul_right (show 0<n-2 by omega) H

lemma extend_card {V W : Type} (A : Rel V) (B : Rel W) (a : V) (b : W)
    (e : GapDeck.Rest a ≃ GapDeck.Rest b)
    (h : ∀ x y,GapDeck.cardRel A a x y↔GapDeck.cardRel B b (e x) (e y)) :
    ∃ E : V≃W, E a=b ∧ ∀ x y,x≠a→y≠a→(A x y↔B (E x) (E y)) := by
  let E:=(GapDeck.ins a).symm.trans ((Equiv.optionCongr e).trans (GapDeck.ins b))
  refine ⟨E,?_,?_⟩
  · have H:(GapDeck.ins a).symm a=none:=(GapDeck.ins a).injective (by simp)
    simp [E,H]
  · intro x y hx hy
    let x':GapDeck.Rest a:=⟨x,hx⟩
    let y':GapDeck.Rest a:=⟨y,hy⟩
    have Hx:(GapDeck.ins a).symm x=some x':=(GapDeck.ins a).injective (by simp [x'])
    have Hy:(GapDeck.ins a).symm y=some y':=(GapDeck.ins a).injective (by simp [y'])
    simpa [E,Hx,Hy,GapDeck.cardRel,x',y'] using h x' y'

def GapAnchor {V : Type} (A : Rel V) (a : V) : Prop :=
  ∀ x,x≠a→totD A x+1<totD A a ∨ totD A a+1<totD A x

theorem recognized_every_card {V W : Type} [Fintype V] [Fintype W]
    (A : Rel V) (B : Rel W) (wa : ∀ x y,A x y→¬A y x) (wb : ∀ x y,B x y→¬B y x)
    (a c : V) (ac : a≠c) (m E : V≃W) (ec : E c=m c)
    (hE : ∀ x y,x≠c→y≠c→(A x y↔B (E x) (E y)))
    (td : ∀ x,totD A x=totD B (m x)) (gap : GapAnchor A a) : E a=m a := by
  let x:=E.symm (m a)
  have ex:E x=m a:=E.apply_symm_apply _
  have xc:x≠c:=by
    intro h;apply ac;apply m.injective
    rw [←ec,←ex,h]
  have cx:=cardTot_iso A B c x (Ne.symm xc) E hE
  rw [ec,ex] at cx
  have ha:=cardTot_gap B wb (m c) (m a)
  rw [←td a,←cx] at ha
  have hx:=cardTot_gap A wa c x
  by_contra no
  have ne:x≠a:=fun h=>no (by simpa [h] using ex)
  have hc:=gap x ne
  omega


def Recognizes {V : Type} (A : Rel V) (a b : V) : Prop :=
  GapAnchor A b ∨ Overlap.RecognizedPair A a b

theorem recognized_by_gap_or_overlap {V W : Type} [Fintype V] [Fintype W]
    (A : Rel V) (B : Rel W) (wa : ∀ x y,A x y→¬A y x) (wb : ∀ x y,B x y→¬B y x)
    (a b : V) (ab : a≠b) (m E F : V≃W) (ea : E a=m a) (fb : F b=m b)
    (hE : ∀ x y,x≠a→y≠a→(A x y↔B (E x) (E y)))
    (hF : ∀ x y,x≠b→y≠b→(A x y↔B (F x) (F y)))
    (td : ∀ x,totD A x=totD B (m x)) (rec : Recognizes A a b) : E b=m b := by
  rcases rec with gap|overlap
  · exact recognized_every_card A B wa wb b a ab.symm m E ea hE td gap
  · exact (Overlap.unique_overlap_alignment A B a b ab m E F ea fb hE hF overlap).1

def UnifiedCert {n : ℕ} (A : Rel (Fin n)) : Prop :=
  ∃ a b c : Fin n,a≠b ∧ c≠a ∧ c≠b ∧
     Recognizes A a b ∧ Recognizes A b a ∧ Recognizes A c a ∧ Recognizes A c b ∧
     ∀ p : Equiv.Perm (Fin n),p a=a→p b=b→
       (∀ x y,x≠a→x≠b→y≠a→y≠b→(A x y↔A (p x) (p y)))→
       ∃ s t : Equiv.Perm (Fin n),p=t.trans s ∧ PreserveCard A a s ∧ s b=b ∧ PreserveCard A b t ∧ t a=a

theorem deck_twocard_unified {n : ℕ} (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (eAB : GapDeck.edges A=GapDeck.edges B)
    (deck : ∃ m : Equiv.Perm (Fin n),∀ v,GapDeck.Iso (GapDeck.cardRel A v) (GapDeck.cardRel B (m v)))
    (cert : UnifiedCert A) : Iso A B := by
  obtain ⟨a,b,c,ab,ca,cb,rab,rba,rca,rcb,factor⟩:=cert
  have na:∀ x,¬A x x:=wa.irrefl.irrefl
  have nb:∀ x,¬B x x:=wb.irrefl.irrefl
  have wA : ∀ x y,A x y→¬A y x:=by
    intro x y h j
    exact wa.transGen.irrefl.irrefl x ((Relation.TransGen.single h).trans (Relation.TransGen.single j))
  have wB : ∀ x y,B x y→¬B y x:=by
    intro x y h j
    exact wb.transGen.irrefl.irrefl x ((Relation.TransGen.single h).trans (Relation.TransGen.single j))
  obtain ⟨m,cards⟩:=deck
  have td (x : Fin n) : totD A x=totD B (m x) := by
    obtain ⟨e,he⟩:=cards x
    have hcard:=GapDeck.edge_iso (GapDeck.cardRel A x) (GapDeck.cardRel B (m x)) e he
    have hA:=edge_cardGap A na x
    have hB:=edge_cardGap B nb (m x)
    simp only [edges_natCard] at eAB hcard hA hB
    omega
  obtain ⟨e,he⟩:=cards a
  obtain ⟨f,hf⟩:=cards b
  obtain ⟨g,hg⟩:=cards c
  obtain ⟨E,hEa,HE⟩:=extend_card A B a (m a) e he
  obtain ⟨F,hFb,HF⟩:=extend_card A B b (m b) f hf
  obtain ⟨G,hGc,HG⟩:=extend_card A B c (m c) g hg
  have hEb:=recognized_by_gap_or_overlap A B wA wB a b ab m E F hEa hFb HE HF td rab
  have hFa:=recognized_by_gap_or_overlap A B wA wB b a ab.symm m F E hFb hEa HF HE td rba
  have hGa:=recognized_by_gap_or_overlap A B wA wB c a ca m G E hGc hEa HG HE td rca
  have hGb:=recognized_by_gap_or_overlap A B wA wB c b cb m G F hGc hFb HG HF td rcb
  have cAB := HG a b ca.symm cb.symm
  have cBA := HG b a cb.symm ca.symm
  rw [hGa,hGb,←hFa,←hFb] at cAB cBA
  exact double_stabilizer_glue A B na nb a b ab E F (hEa.trans hFa.symm) (hEb.trans hFb.symm) HE HF factor cAB cBA

end
end TwoCard

namespace TwoCard
theorem exact_reconstruction {n : ℕ} (hn : 3≤n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (deck : ∃ m : Equiv.Perm (Fin n),∀ v,GapDeck.Iso (GapDeck.cardRel A v) (GapDeck.cardRel B (m v)))
    (cert : UnifiedCert A) : Iso A B :=
  deck_twocard_unified A B wa wb (deck_edges hn A B wa.irrefl.irrefl wb.irrefl.irrefl deck) deck cert
end TwoCard

theorem OMA.solution : OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn A B
  dsimp only
  intro wa wb cert deck
  apply TwoCard.exact_reconstruction hn A B wa wb deck
  obtain ⟨a,b,c,ab,ca,cb,rab,rba,rca,rcb,factor⟩:=cert
  refine ⟨a,b,c,ab,ca,cb,rab,rba,rca,rcb,?_⟩
  intro p pa pb auto
  obtain ⟨s,r,pr,sa,sb,ra,rb,hs,hr⟩:=factor p pa pb auto
  exact ⟨s,r,pr,⟨sa,hs⟩,sb,⟨rb,hr⟩,ra⟩
