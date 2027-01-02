import OMAReductions.R_mo_203962_R2_H2_R1_H2_R1_H2_R1_H2_R1
open scoped BigOperators
namespace OMA.R_mo_203962_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_203962 Function Classical
-- A single split combines geometric prefix widths, arbitrary partitioned common cores and
-- overlapping shifted Latin Hall arrays; independently select a method per arm.
-- At least one arm must lie outside the already established rectangular/effective pair.
def H1 : Prop := ∀ (D:YoungDiagram)(n r c:ℕ),let pc:=@prefixCount D;let Pr:=@Proper D;let X:=D.cells;let m:=max (D.rowLen 0) (D.colLen 0);
  0 < n → n ≤ m → r ≤ m → c ≤ m → ∀ C:X → ℕ,Pr C → (∀W:X → ℕ,Pr W → ∀k ≤ n,pc W k ≤ pc C k) → n*(r+c)+(Finset.univ.filter (fun x:X=>r ≤ x.val.1∧c ≤ x.val.2)).card ≤ pc C n → 
  let d(b:Bool)(x:X):= if b then x.val.2 else x.val.1
  let l(b:Bool)(i:ℕ):= if b then D.colLen i else D.rowLen i
  let O(b:Bool)(u v:ℕ):= (∀i:Fin u,l b i.val=l b 0) ∨ (0 < u∧u ≤ n∧∀a:Fin n,(Finset.univ.filter (fun x:X=>C x=a.val∧u ≤ d b x∧v ≤ d (!b) x∧l (!b) (d (!b) x) < u+n)).card ≤ 1)
  let A (b:Bool)(u v:ℕ):Prop:=
    let T:=if b then D.transpose else D
    let Mx:=max (T.colLen 0) (T.rowLen 0)
    let p(q:ℕ):=∀W:X → ℕ, Pr W → pc W (n+1) ≤ pc C n+v+q
    O b u v ∨
    (∃(I:Finset (Fin u))(g:↥I → Fin u)(S:Fin u → Finset (Fin Mx))(q:Fin u → ℕ),
      let N t:=(Finset.univ.filter (fun i:↥I=>g i=t)).card
      p (∑t,q t) ∧ (∀t j,j∈S t → v ≤ j.val) ∧ (∀i:↥I,∀j∈S (g i),j.val < l b i.val.val) ∧
      (∀t w,t≠w → Disjoint (S t) (S w)) ∧ (∀t,q t ≤ N t) ∧
      ∀(t:Fin u)(V:Finset (Fin n⊕Unit)),(∑x∈V,match x with | .inl _=>N t | .inr _=>q t) ≤ 
        ∑j∈S t,min (N t) ((V.filter (fun a=>match a with
          | .inl k=>∀x:X,C x=k.val → (∀i∈I,d b x≠i.val) → d (!b) x≠j.val
          | .inr _=>True)).card)) ∨
    (∃(M:ℕ)(hM:0 < M)(e:Fin M → Fin Mx)(o:Fin u → Fin M)(U:Finset (Fin u))(f:Fin n⊕Unit → Fin M),
      p U.card ∧ Injective e ∧ Injective o ∧ Injective f ∧
      ∀i a,let j:=e (f a+o i)
        match a with
        | .inl k=>v ≤ j.val∧j.val < l b i.val∧∀x:X,C x=k.val → u ≤ d b x → d (!b) x≠j.val
        | .inr _=>i∈U → v ≤ j.val∧j.val < l b i.val) ∨
    (∃q ≤ u,p q∧∀i < q,n+q+v ≤ l b i+i)
  ¬(O false r c∧O true c r) → A false r c → A true c r → ∃C':X → ℕ,Pr C'∧∀W:X → ℕ,Pr W → ∀k ≤ n+1,pc W k ≤ pc C' k
def H2 : Prop := ∀ D:YoungDiagram,let pc:=@prefixCount D;let Pr:=@Proper D;let X:=D.cells;(∃i j k:ℕ,0 < D.rowLen k∧D.rowLen k < D.rowLen j∧D.rowLen j < D.rowLen i) → (1,1)∈D → (¬∃C:X → ℕ,Pr C∧∀x,C x < D.rowLen x.val.1) → (¬∃C:X → ℕ,Pr C∧∀x,C x < D.colLen x.val.2) → ∀n:ℕ,let m:=max (D.rowLen 0) (D.colLen 0);
  4 ≤ n → n < m → let B (C:X → ℕ):=Pr C∧∀W:X → ℕ,Pr W → ∀k ≤ n,pc W k ≤ pc C k;
  ¬(∃r c:ℕ,r ≤ m∧c ≤ m∧∃C:X → ℕ,B C∧n*(r+c)+(Finset.univ.filter (fun x:X=>r ≤ x.val.1∧c ≤ x.val.2)).card ≤ pc C n∧
  let d(b:Bool)(x:X):= if b then x.val.2 else x.val.1
  let l(b:Bool)(i:ℕ):= if b then D.colLen i else D.rowLen i
  let O(b:Bool)(u v:ℕ):= (∀i:Fin u,l b i.val=l b 0) ∨ (0 < u∧u ≤ n∧∀a:Fin n,(Finset.univ.filter (fun x:X=>C x=a.val∧u ≤ d b x∧v ≤ d (!b) x∧l (!b) (d (!b) x) < u+n)).card ≤ 1)
  let A (b:Bool)(u v:ℕ):Prop:=
    let T:=if b then D.transpose else D
    let Mx:=max (T.colLen 0) (T.rowLen 0)
    let p(q:ℕ):=∀W:X → ℕ, Pr W → pc W (n+1) ≤ pc C n+v+q
    O b u v ∨
    (∃(I:Finset (Fin u))(g:↥I → Fin u)(S:Fin u → Finset (Fin Mx))(q:Fin u → ℕ),
      let N t:=(Finset.univ.filter (fun i:↥I=>g i=t)).card
      p (∑t,q t) ∧ (∀t j,j∈S t → v ≤ j.val) ∧ (∀i:↥I,∀j∈S (g i),j.val < l b i.val.val) ∧
      (∀t w,t≠w → Disjoint (S t) (S w)) ∧ (∀t,q t ≤ N t) ∧
      ∀(t:Fin u)(V:Finset (Fin n⊕Unit)),(∑x∈V,match x with | .inl _=>N t | .inr _=>q t) ≤ 
        ∑j∈S t,min (N t) ((V.filter (fun a=>match a with
          | .inl k=>∀x:X,C x=k.val → (∀i∈I,d b x≠i.val) → d (!b) x≠j.val
          | .inr _=>True)).card)) ∨
    (∃(M:ℕ)(hM:0 < M)(e:Fin M → Fin Mx)(o:Fin u → Fin M)(U:Finset (Fin u))(f:Fin n⊕Unit → Fin M),
      p U.card ∧ Injective e ∧ Injective o ∧ Injective f ∧
      ∀i a,let j:=e (f a+o i)
        match a with
        | .inl k=>v ≤ j.val∧j.val < l b i.val∧∀x:X,C x=k.val → u ≤ d b x → d (!b) x≠j.val
        | .inr _=>i∈U → v ≤ j.val∧j.val < l b i.val) ∨
    (∃q ≤ u,p q∧∀i < q,n+q+v ≤ l b i+i)
  A false r c∧A true c r) → (∃C:X → ℕ,B C) → ∃C':X → ℕ,Pr C'∧∀W:X → ℕ,Pr W → ∀k ≤ n+1,pc W k ≤ pc C' k
theorem main : H1 → H2 → OMA.R_mo_203962_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 D three box rowH colH n hn hmax noMixed before
  let m:=max (D.rowLen 0) (D.colLen 0)
  let B (C:D.cells → ℕ):=Proper C∧∀W:D.cells → ℕ,Proper W → ∀k ≤ n,prefixCount W k ≤ prefixCount C k
  by_cases cut : (∃r c:ℕ,r ≤ m∧c ≤ m∧∃C:D.cells → ℕ,B C∧n*(r+c)+(Finset.univ.filter (fun x:D.cells=>r ≤ x.val.1∧c ≤ x.val.2)).card ≤ prefixCount C n∧
  let d(b:Bool)(x:D.cells):= if b then x.val.2 else x.val.1
  let l(b:Bool)(i:ℕ):= if b then D.colLen i else D.rowLen i
  let O(b:Bool)(u v:ℕ):= (∀i:Fin u,l b i.val=l b 0) ∨ (0 < u∧u ≤ n∧∀a:Fin n,(Finset.univ.filter (fun x:D.cells=>C x=a.val∧u ≤ d b x∧v ≤ d (!b) x∧l (!b) (d (!b) x) < u+n)).card ≤ 1)
  let A (b:Bool)(u v:ℕ):Prop:=
    let T:=if b then D.transpose else D
    let Mx:=max (T.colLen 0) (T.rowLen 0)
    let p(q:ℕ):=∀W:D.cells → ℕ, Proper W → prefixCount W (n+1) ≤ prefixCount C n+v+q
    O b u v ∨
    (∃(I:Finset (Fin u))(g:↥I → Fin u)(S:Fin u → Finset (Fin Mx))(q:Fin u → ℕ),
      let N t:=(Finset.univ.filter (fun i:↥I=>g i=t)).card
      p (∑t,q t) ∧ (∀t j,j∈S t → v ≤ j.val) ∧ (∀i:↥I,∀j∈S (g i),j.val < l b i.val.val) ∧
      (∀t w,t≠w → Disjoint (S t) (S w)) ∧ (∀t,q t ≤ N t) ∧
      ∀(t:Fin u)(V:Finset (Fin n⊕Unit)),(∑x∈V,match x with | .inl _=>N t | .inr _=>q t) ≤ 
        ∑j∈S t,min (N t) ((V.filter (fun a=>match a with
          | .inl k=>∀x:D.cells,C x=k.val → (∀i∈I,d b x≠i.val) → d (!b) x≠j.val
          | .inr _=>True)).card)) ∨
    (∃(M:ℕ)(hM:0 < M)(e:Fin M → Fin Mx)(o:Fin u → Fin M)(U:Finset (Fin u))(f:Fin n⊕Unit → Fin M),
      p U.card ∧ Function.Injective e ∧ Function.Injective o ∧ Function.Injective f ∧
      ∀i a,let j:=e (f a+o i)
        match a with
        | .inl k=>v ≤ j.val∧j.val < l b i.val∧∀x:D.cells,C x=k.val → u ≤ d b x → d (!b) x≠j.val
        | .inr _=>i∈U → v ≤ j.val∧j.val < l b i.val) ∨
    (∃q ≤ u,p q∧∀i < q,n+q+v ≤ l b i+i)
  A false r c∧A true c r)
  · obtain ⟨r,c,hr,hc,C,hB,hcut,hU,hL⟩:=cut
    obtain ⟨hC,hbest⟩:=hB
    apply h1 D n r c (by omega) hmax.le hr hc C hC hbest hcut
    · intro hO
      exact noMixed ⟨r,c,hr,hc,C,hC,hbest,hcut,hO.1,by simpa [and_assoc,and_left_comm,and_comm] using hO.2⟩
    · exact hU
    · exact hL
  · exact h2 D three box rowH colH n hn hmax cut before
end OMA.R_mo_203962_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
