import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
A nonzero real is replaced by its sign and its rank by absolute value
within that sign. The three ranked coordinates come from s, 1/t and t/s.
Their product is one, which forbids coordinatewise dominance within
any fixed sign class. Each affine fan gives two order constraints.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped Classical

def H1 : Prop :=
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
 Disjoint (I.image k) (I.image l) ∧ Disjoint (I.image h) (I.image l))→
let T:=Bool×ℕ
let V:=T×T×T
let E:=Finset V
let x:=fun p:V => p.1
let y:=fun p:V => p.2.1
let z:=fun p:V => p.2.2
let b:=fun D:Finset T => ∀ i∈D,i.2 < (D.filter fun j => j.1=i.1).card
let a:=fun (i j:T) => i.1=j.1∧i.2≤j.2
let r:=fun (e:Bool) (i j:T) => (i.1=false∧j.1=true)∨(i.1=true∧j.1=true∧(if e then j.2 < i.2 else i.2 < j.2))∨(i.1=false∧j.1=false∧(if e then i.2 < j.2 else j.2 < i.2))
let m:=fun (R:E) (f g:V→V→Prop) => (∀ i∈R,∀ j∈R,f i j↔g i j)∨(∀ i∈R,∀ j∈R,f i j↔g j i)
let u:=fun (Q:E) (M:Finset E) => (∀ p∈Q,∃ f∈M,p∈f∧∀ e∈M,p∈e→f=e)∧∀ f∈M,∃ p∈Q,p∈f∧∀ v∈Q,v∈f→p=v
∃ X Y Z:Finset T,∃ w:T,∃ M:Finset E,
let S:=M.biUnion id
X.card=7∧Y.card=7∧(Z.card=6∨Z.card=7)∧(b X∧b Y∧b Z)∧M.card=6∧w∈Z∧
(∀ f∈M,f.card=7∧f.image x=X∧f.image y=Y∧f.image z=Z∧(Z.card=6→(f.filter fun v => z v=w).card=2))∧
(∀ p∈S,(x p).1=(y p).1↔(z p).1=true)∧
(∀ p∈S,∀ q∈S,a (x p) (x q)→a (y p) (y q)→a (z p) (z q)→p=q)∧
∃ h∈Z,h≠w∧u (S.filter fun v => z v=h) M∧∃ f∈M,
let I:=M.erase f
let t:=fun R:E => u R I∧R.card=I.card∧m R (fun p q => r false (x p) (x q)) (fun p q => r true (y p) (y q))∧m R (fun p q => r true (x p) (x q)) (fun p q => r false (z p) (z q))
∃ A B C,t A∧t B∧t C∧Disjoint A B∧Disjoint A C∧Disjoint B C

def H2 : Prop :=
¬ (
let T:=Bool×ℕ
let V:=T×T×T
let E:=Finset V
let x:=fun p:V => p.1
let y:=fun p:V => p.2.1
let z:=fun p:V => p.2.2
let b:=fun D:Finset T => ∀ i∈D,i.2 < (D.filter fun j => j.1=i.1).card
let a:=fun (i j:T) => i.1=j.1∧i.2≤j.2
let r:=fun (e:Bool) (i j:T) => (i.1=false∧j.1=true)∨(i.1=true∧j.1=true∧(if e then j.2 < i.2 else i.2 < j.2))∨(i.1=false∧j.1=false∧(if e then i.2 < j.2 else j.2 < i.2))
let m:=fun (R:E) (f g:V→V→Prop) => (∀ i∈R,∀ j∈R,f i j↔g i j)∨(∀ i∈R,∀ j∈R,f i j↔g j i)
let u:=fun (Q:E) (M:Finset E) => (∀ p∈Q,∃ f∈M,p∈f∧∀ e∈M,p∈e→f=e)∧∀ f∈M,∃ p∈Q,p∈f∧∀ v∈Q,v∈f→p=v
∃ X Y Z:Finset T,∃ w:T,∃ M:Finset E,
let S:=M.biUnion id
X.card=7∧Y.card=7∧(Z.card=6∨Z.card=7)∧(b X∧b Y∧b Z)∧M.card=6∧w∈Z∧
(∀ f∈M,f.card=7∧f.image x=X∧f.image y=Y∧f.image z=Z∧(Z.card=6→(f.filter fun v => z v=w).card=2))∧
(∀ p∈S,(x p).1=(y p).1↔(z p).1=true)∧
(∀ p∈S,∀ q∈S,a (x p) (x q)→a (y p) (y q)→a (z p) (z q)→p=q)∧
∃ h∈Z,h≠w∧u (S.filter fun v => z v=h) M∧∃ f∈M,
let I:=M.erase f
let t:=fun R:E => u R I∧R.card=I.card∧m R (fun p q => r false (x p) (x q)) (fun p q => r true (y p) (y q))∧m R (fun p q => r true (x p) (x q)) (fun p q => r false (z p) (z q))
∃ A B C,t A∧t B∧t C∧Disjoint A B∧Disjoint A C∧Disjoint B C)

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro liftRanks forbid a b c d s t u F w na nb nc nd si ti ui sn tn un
    perms p pc single q qd I A fans
  exact forbid (liftRanks a b c d s t u F w na nb nc nd si ti ui sn tn un
    perms p pc single q qd fans)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
