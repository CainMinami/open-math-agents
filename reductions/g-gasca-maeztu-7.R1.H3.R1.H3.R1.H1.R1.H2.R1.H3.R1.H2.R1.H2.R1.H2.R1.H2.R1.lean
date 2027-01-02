import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Separate the geometry of two marked rows from the obstruction in a table
of six permutations. The table keeps the multiset of slopes and the three
disjoint fans on the five rows left after deleting one row.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
(let P:=ℝ×ℝ
∀ a b c d:Finset P,∀ s t u:P→ℝ,∀ F:P→Finset (P×P),∀ w:ℝ,
a.card=7→b.card=7→c.card=6→d.card=6→
Set.InjOn s ↑a→Set.InjOn t ↑b→Set.InjOn u ↑c→
(∀ i∈a,s i≠0)→(∀ j∈b,t j≠0)→(∀ l∈c,u l≠0)→
(∀ i∈d,∃ f:P→P,a.image f=b ∧ F i=a.image (fun j=> (j,f j)) ∧
 ∀ H:ℝ→ℝ,(∏ j∈a,H (t (f j)/s j))=H w*∏ l∈c,H (u l))→
∀ p∈c,(∀ i∈d,∀ j∈d,∀ e∈F i,e∈F j→t e.2=u p*s e.1→i=j)→
∀ q∈d,let I:=d.erase q
let A:=fun k : P → P × P =>
 (∀ i∈I,k i∈F i ∧ ∀ j∈I,k i∈F j→i=j) ∧
 ∃ x y:ℝ,x≠0 ∧ y≠0 ∧ ∀ i∈I,t (k i).2=x*s (k i).1+y
(∃ k h l,A k ∧ A h ∧ A l ∧ Disjoint (I.image k) (I.image h) ∧
 Disjoint (I.image k) (I.image l) ∧ Disjoint (I.image h) (I.image l))→False) →
∀ X:Finset (ℝ×ℝ),IsGC 7 X→
 let P:=ℝ×ℝ
 let ln:=fun l:Finset P=> ∃ z:ℝ×ℝ×ℝ,
  (z.1≠0∨z.2.1≠0)∧l=X.filter (fun p=> z.1*p.1+z.2.1*p.2+z.2.2=0)
 (∀ l,ln l→l.card≤7)→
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
 let Z:=X \ ((a∪b)∪(c∪d))
 (∀ l∈D,∃ M,ln M∧(Z∩M).card=4∧¬ Disjoint l M)→False

def H2 : Prop :=
let P:=ℝ×ℝ
∀ a b c d:Finset P,∀ s t u:P→ℝ,∀ F:P→Finset (P×P),∀ w:ℝ,
a.card=7→b.card=7→c.card=6→d.card=6→
Set.InjOn s ↑a→Set.InjOn t ↑b→Set.InjOn u ↑c→
(∀ i∈a,s i≠0)→(∀ j∈b,t j≠0)→(∀ l∈c,u l≠0)→
(∀ i∈d,∃ f:P→P,a.image f=b ∧ F i=a.image (fun j=> (j,f j)) ∧
 ∀ H:ℝ→ℝ,(∏ j∈a,H (t (f j)/s j))=H w*∏ l∈c,H (u l))→
∀ p∈c,(∀ i∈d,∀ j∈d,∀ e∈F i,e∈F j→t e.2=u p*s e.1→i=j)→
∀ q∈d,let I:=d.erase q
let A:=fun k : P → P × P =>
 (∀ i∈I,k i∈F i ∧ ∀ j∈I,k i∈F j→i=j) ∧
 ∃ x y:ℝ,x≠0 ∧ y≠0 ∧ ∀ i∈I,t (k i).2=x*s (k i).1+y
(∃ k h l,A k ∧ A h ∧ A l ∧ Disjoint (I.image k) (I.image h) ∧
 Disjoint (I.image k) (I.image l) ∧ Disjoint (I.image h) (I.image l))→False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bridge test X gc P ln cap _ a b c d la lb lc ld na nb nc nd ab gap cd
    U D s t u v ai bi inj nz cell ctr T F pick share _ _ _ Z L cnt _ _ _ both
  exact bridge test X gc cap a b c d la lb lc ld na nb nc nd ab gap cd
    s t u v ai bi inj nz cell ctr F pick share both

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
