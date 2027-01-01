import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Split the dense two-pencil obstruction into bare-row vs both-rows-marked

Corresponds to the `OneRowBare` case split in `W29PencilReduction.all_rows`:
- `H1`: at least one of the two six-point rows `c, d` is disjoint from every
  4-point residual axis (`bare_test` / `uncovered` + four-axis branch).
- `H2`: both rows `c, d` meet at least one 4-point residual axis
  (`inactive` / `marked` 45-profile branch).
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
∀ X:Finset (ℝ×ℝ),IsGC 7 X→
 let P:=ℝ×ℝ
 let ln:=fun l:Finset P=> ∃ z:ℝ×ℝ×ℝ,
  (z.1≠0∨z.2.1≠0)∧l=X.filter (fun p=> z.1*p.1+z.2.1*p.2+z.2.2=0)
 (∀ l,ln l→l.card≤7)→
 (∀ l m n,ln l→ln m→ln n→l.card=7→m.card=7→n.card=7→
  Disjoint l m→Disjoint l n→m=n)→
 ∀ a b c d,ln a→ln b→ln c→ln d→
 a.card=7→b.card=7→c.card=6→d.card=6→
 Disjoint a b→Disjoint (a∪b) (c∪d)→Disjoint c d→
 let U:=X \ (a∪b)
 let D:=({c,d}:Finset _)
 ∀ s t u v:P→ℝ,Set.InjOn s ↑a→Set.InjOn t ↑b→
 Set.InjOn (fun y=> (u y,v y)) ↑U→(∀ y∈U,u y≠0)→
 (∀ p∈a,∀ q∈b,let W:=U.filter fun y=> t q=u y*s p+v y
  W.card≤5∧ln (insert p (insert q W)))→
 (∀ l∈D,∃ r w:ℝ,(∀ p∈a,s p≠r)∧
  (∀ q∈b,t q≠w)∧∀ y∈U,y∈l↔w=u y*r+v y)→
 let T:=fun y=> (a×ˢ b).filter fun e=> t e.2=u y*s e.1+v y
 ∀ F:P→Finset (P×P),
 (∀ x∈c∪d,(∃ f:P→P,a.image f=b∧F x=a.image fun p=> (p,f p))∧
  ∀ z∈U,(∃ e∈F x,e∈T z)↔z≠x)→
 (∀ l∈D,∀ x∈l,∀ y∈c∪d,x≠y→
  F x∩F y⊆l.biUnion T)→
 (∀ l∈D,∀ z∈U \ l,2≤(T z∩l.biUnion F).card)→
 (∀ l∈D,∀ x∈l,∀ y∈c∪d,x≠y→
  ∀ S⊆F x∩F y,S.card+(l.filter fun z=> S⊆F z).card≤6)→
 (∀ l∈D,∃ k m:ℝ,∀ f:P→P,a.image f=b→
  (∀ y∈l,∃ p∈a,t (f p)=u y*s p+v y)→
  ∃ e∈a,t (f e)=k*s e+m∧
  ∀ p∈a,p≠e→∃ y∈l,t (f p)=u y*s p+v y)→
 let Z:=X \ ((a∪b)∪(c∪d))
 let L:=fun e:P×P=> insert e.1 (insert e.2 (U.filter fun y=> e∈T y))
 let j:=fun (l:Finset P) (e:P×P)=> (l.filter fun x=> e∈F x).card
 (∀ e∈a×ˢ b,
  let m:=j c e
  let n:=j d e
  let r:=(Z∩L e).card
  m≤r+1∧n≤r+1∧m+n≤5∧
  (0 < m→0 < n→m≤3∧n≤3∧(r≤2→m≤2∧n≤2)))→
 (∀ z∈U,
  let V:=T z∩(c∪d).biUnion F
  3≤V.card∧(z∉c∪d→V.card=3→∀ i∈V,2≤j (c∪d) i))→(
 let S:=fun x=> (F x).image L
 let B:=(c∪d).biUnion S
 let W:=fun z=> ∑ l∈B.filter (fun l=> z∈l),(Z∩l).card
 let nu:=fun (E l:Finset P)=> (E.filter fun x=> l∈S x).card
 let R:=fun (E:Finset P) (z:P)=> (E.filter fun x=>
  ¬ ∃ k∈S x,z∈k∧∀ l∈S x,z∈l→l=k).card
 (∀ l∈B,0 < (Z∩l).card→nu c l+nu d l≤2*(Z∩l).card)∧
 (∀ z∈Z,12+R c z+R d z≤2*W z)∧
 (3≤(Z.filter fun z=> 6 < W z).card))→
 (∃ l∈D,∀ M,ln M→(Z∩M).card=4→Disjoint l M)→False

def H2 : Prop :=
∀ X:Finset (ℝ×ℝ),IsGC 7 X→
 let P:=ℝ×ℝ
 let ln:=fun l:Finset P=> ∃ z:ℝ×ℝ×ℝ,
  (z.1≠0∨z.2.1≠0)∧l=X.filter (fun p=> z.1*p.1+z.2.1*p.2+z.2.2=0)
 (∀ l,ln l→l.card≤7)→
 (∀ l m n,ln l→ln m→ln n→l.card=7→m.card=7→n.card=7→
  Disjoint l m→Disjoint l n→m=n)→
 ∀ a b c d,ln a→ln b→ln c→ln d→
 a.card=7→b.card=7→c.card=6→d.card=6→
 Disjoint a b→Disjoint (a∪b) (c∪d)→Disjoint c d→
 let U:=X \ (a∪b)
 let D:=({c,d}:Finset _)
 ∀ s t u v:P→ℝ,Set.InjOn s ↑a→Set.InjOn t ↑b→
 Set.InjOn (fun y=> (u y,v y)) ↑U→(∀ y∈U,u y≠0)→
 (∀ p∈a,∀ q∈b,let W:=U.filter fun y=> t q=u y*s p+v y
  W.card≤5∧ln (insert p (insert q W)))→
 (∀ l∈D,∃ r w:ℝ,(∀ p∈a,s p≠r)∧
  (∀ q∈b,t q≠w)∧∀ y∈U,y∈l↔w=u y*r+v y)→
 let T:=fun y=> (a×ˢ b).filter fun e=> t e.2=u y*s e.1+v y
 ∀ F:P→Finset (P×P),
 (∀ x∈c∪d,(∃ f:P→P,a.image f=b∧F x=a.image fun p=> (p,f p))∧
  ∀ z∈U,(∃ e∈F x,e∈T z)↔z≠x)→
 (∀ l∈D,∀ x∈l,∀ y∈c∪d,x≠y→
  F x∩F y⊆l.biUnion T)→
 (∀ l∈D,∀ z∈U \ l,2≤(T z∩l.biUnion F).card)→
 (∀ l∈D,∀ x∈l,∀ y∈c∪d,x≠y→
  ∀ S⊆F x∩F y,S.card+(l.filter fun z=> S⊆F z).card≤6)→
 (∀ l∈D,∃ k m:ℝ,∀ f:P→P,a.image f=b→
  (∀ y∈l,∃ p∈a,t (f p)=u y*s p+v y)→
  ∃ e∈a,t (f e)=k*s e+m∧
  ∀ p∈a,p≠e→∃ y∈l,t (f p)=u y*s p+v y)→
 let Z:=X \ ((a∪b)∪(c∪d))
 let L:=fun e:P×P=> insert e.1 (insert e.2 (U.filter fun y=> e∈T y))
 let j:=fun (l:Finset P) (e:P×P)=> (l.filter fun x=> e∈F x).card
 (∀ e∈a×ˢ b,
  let m:=j c e
  let n:=j d e
  let r:=(Z∩L e).card
  m≤r+1∧n≤r+1∧m+n≤5∧
  (0 < m→0 < n→m≤3∧n≤3∧(r≤2→m≤2∧n≤2)))→
 (∀ z∈U,
  let V:=T z∩(c∪d).biUnion F
  3≤V.card∧(z∉c∪d→V.card=3→∀ i∈V,2≤j (c∪d) i))→(
 let S:=fun x=> (F x).image L
 let B:=(c∪d).biUnion S
 let W:=fun z=> ∑ l∈B.filter (fun l=> z∈l),(Z∩l).card
 let nu:=fun (E l:Finset P)=> (E.filter fun x=> l∈S x).card
 let R:=fun (E:Finset P) (z:P)=> (E.filter fun x=>
  ¬ ∃ k∈S x,z∈k∧∀ l∈S x,z∈l→l=k).card
 (∀ l∈B,0 < (Z∩l).card→nu c l+nu d l≤2*(Z∩l).card)∧
 (∀ z∈Z,12+R c z+R d z≤2*W z)∧
 (3≤(Z.filter fun z=> 6 < W z).card))→
 (∀ l∈D,∃ M,ln M∧(Z∩M).card=4∧¬ Disjoint l M)→False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 X gc P ln cap uniq a b c d la lb lc ld na nb nc nd ab gap cd
    U D s t u v ai bi inj nz cell ctr T F pick share used bnd force Z L cnt slt sup rhs
  by_cases hbare : ∃ l ∈ D, ∀ M, ln M → (Z ∩ M).card = 4 → Disjoint l M
  · exact h1 X gc cap uniq a b c d la lb lc ld na nb nc nd ab gap cd
      s t u v ai bi inj nz cell ctr F pick share used bnd force slt sup rhs hbare
  · have hboth : ∀ l ∈ D, ∃ M, ln M ∧ (Z ∩ M).card = 4 ∧ ¬ Disjoint l M := by
      intro l hl
      by_contra hno
      apply hbare
      refine ⟨l, hl, fun M hM h4 => ?_⟩
      by_contra hnd
      exact hno ⟨M, hM, h4, hnd⟩
    exact h2 X gc cap uniq a b c d la lb lc ld na nb nc nd ab gap cd
      s t u v ai bi inj nz cell ctr F pick share used bnd force slt sup rhs hboth

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
