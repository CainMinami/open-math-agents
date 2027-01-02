import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Three deletion cards identify the anchors via separated total degrees or
unique overlap identifications, with no global degree-gap requirement.
The remaining directed overlap automorphism is aligned through the
factorization of its two attachment stabilizers. This includes graphs
whose every individual card admits an indistinguishable five-motif lift. -/
namespace OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_105613
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ),3≤n→∀ A B : Fin n→Fin n→Prop,
  let t (x : Fin n) := Nat.card {u // A u x}+Nat.card {u // A x u}
  WellFounded A→WellFounded B→(let q a b := (∀ x,x≠b→t x+1<t b∨t b+1<t x) ∨ ∀ p : Equiv.Perm (Fin n),p a≠b→
      (∀ x y,x≠a→p x≠b→y≠a→p y≠b→(A x y↔A (p x) (p y)))→p a=a∧p b=b
    ∃ a b c,a≠b∧c≠a∧c≠b∧q a b∧q b a∧q c a∧q c b∧
      ∀ p : Equiv.Perm (Fin n),p a=a→p b=b→(∀ x y,x≠a→x≠b→y≠a→y≠b→(A x y↔A (p x) (p y)))→
      ∃ s r : Equiv.Perm (Fin n),p=r.trans s∧s a=a∧s b=b∧r a=a∧r b=b∧
      (∀ x y,x≠a→y≠a→(A x y↔A (s x) (s y)))∧(∀ x y,x≠b→y≠b→(A x y↔A (r x) (r y))))→HaveSameDeck A B→Isomorphic A B

def H2 : Prop :=
  ∀ (n : ℕ),300<n→∀ A B : Fin n→Fin n→Prop,
    let i (R:Fin n→Fin n→Prop)x:=Nat.card {u // R u x}
    let o R:=i (Function.swap R)
    let t x:=i A x+o A x
    WellFounded A→WellFounded B→
    (∀ R,R=A∨R=B→(∃ x y z,R x y∧R y z∧¬ R x z)∧(∀ v,∃ w,R v w∨R w v)∧
      ¬∃ S : Set (Fin n),S.Nonempty∧Sᶜ.Nonempty∧∀ u∈S,∀ w∉S,¬ R u w∧¬ R w u)→
    (∃ x y u v : Fin n,x≠y∧u≠v∧t x=t u∧t y=t v∧(A x y∨A y x)∧¬(A u v∨A v u))→
    (∃ x y,i A x=i A y+1)→(∃ x y,o A x=o A y+1)→
    ¬(let c := fun x : Fin n=>Nat.card {y : Fin n // ∀ z,(A y z↔A x z)∧(A z y↔A z x)}
      ∃ x,2≤c x∧∀ y,c x≠c y+1)→¬(∃ (b : Bool) (a : Fin n) (r : {x : Fin n // x≠a}→Fin (n+1)×Fin (n+1)),
      let R (x y : Fin n) := if b then A x y else A y x
      let c (x : {x // x≠a}) : Fin 3 := @ite _ (R a x) (Classical.propDecidable _) 1 (@ite _ (R x a) (Classical.propDecidable _) 2 0)
      (∀ x y,r x=r y→c x≠c y→∀ z : {x : Fin n // x≠a},(R x z↔R y z)∧(R z x↔R z y))∧
      ∀ d : {x : Fin n // x≠a}→Fin 3,
      let T : Option {x : Fin n // x≠a}→Option {x : Fin n // x≠a}→Prop := fun x y=>match x,y with
      | none,none=>False| none,some y=>d y=1| some x,none=>d x=2| some x,some y=>R x y
      let h {V : Type} (G : V→V→Prop) i j := Nat.card {v : V // Nat.card {u // G u v}=i∧Nat.card {u // G v u}=j}
      let g {V : Type} (M : Fin 5→Fin 5→Prop) (G : V→V→Prop) := Nat.card {f : Fin 5→V // ∀ x y,M x y→G (f x) (f y)}
      WellFounded T→(∀ i j,h T i j=h R i j)→(∀ M,g M T=g M R)→
      ∀ i m,Nat.card {x // r x=i∧c x=m}=Nat.card {x // r x=i∧d x=m})→¬
    (let q a b := (∀ x,x≠b→t x+1<t b∨t b+1<t x) ∨ ∀ p : Equiv.Perm (Fin n),p a≠b→
      (∀ x y,x≠a→p x≠b→y≠a→p y≠b→(A x y↔A (p x) (p y)))→p a=a∧p b=b
    ∃ a b c,a≠b∧c≠a∧c≠b∧q a b∧q b a∧q c a∧q c b∧
      ∀ p : Equiv.Perm (Fin n),p a=a→p b=b→(∀ x y,x≠a→x≠b→y≠a→y≠b→(A x y↔A (p x) (p y)))→
      ∃ s r : Equiv.Perm (Fin n),p=r.trans s∧s a=a∧s b=b∧r a=a∧r b=b∧
      (∀ x y,x≠a→y≠a→(A x y↔A (s x) (s y)))∧(∀ x y,x≠b→y≠b→(A x y↔A (r x) (r y))))→HaveSameDeck A B→Isomorphic A B

theorem main : H1 → H2 → OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hi hr n hn A B
  dsimp only
  intro wa wb hs mixed iaa oaa ng nf deck
  let t (x : Fin n) := Nat.card {u // A u x}+Nat.card {u // A x u}
  by_cases hg : (let q a b := (∀ x,x≠b→t x+1<t b∨t b+1<t x) ∨ ∀ p : Equiv.Perm (Fin n),p a≠b→
      (∀ x y,x≠a→p x≠b→y≠a→p y≠b→(A x y↔A (p x) (p y)))→p a=a∧p b=b
    ∃ a b c,a≠b∧c≠a∧c≠b∧q a b∧q b a∧q c a∧q c b∧
      ∀ p : Equiv.Perm (Fin n),p a=a→p b=b→(∀ x y,x≠a→x≠b→y≠a→y≠b→(A x y↔A (p x) (p y)))→
      ∃ s r : Equiv.Perm (Fin n),p=r.trans s∧s a=a∧s b=b∧r a=a∧r b=b∧
      (∀ x y,x≠a→y≠a→(A x y↔A (s x) (s y)))∧(∀ x y,x≠b→y≠b→(A x y↔A (r x) (r y))))
  · exact hi n (by omega) A B wa wb hg deck
  · exact hr n hn A B wa wb hs mixed iaa oaa ng nf hg deck
end OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
