import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
The six marked cells use every first and second rank except one.
If the omitted ranks are u and v, the sum of their six cell numbers is
1176 + 6h - 49u - 7v. The order below therefore sorts by u, v, the marked
slope and then the spare slope. Consecutive intervals cover all cases.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
open Finset
open scoped Classical

def H1 : Prop :=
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
∀ X Y Z:Finset T,∀ w h:T,∀ M:Finset E,
let S:=M.biUnion id
(X.card=7∧Y.card=7∧(Z.card=6∨Z.card=7)∧(b X∧b Y∧b Z)∧M.card=6∧w∈Z∧
(∀ f∈M,f.card=7∧f.image x=X∧f.image y=Y∧f.image z=Z∧(Z.card=6→(f.filter fun v => z v=w).card=2))∧
(∀ p∈S,(x p).1=(y p).1↔(z p).1=true)∧
(∀ p∈S,∀ q∈S,a (x p) (x q)→a (y p) (y q)→a (z p) (z q)→p=q)∧
h∈Z∧h≠w∧u (S.filter fun v => z v=h) M∧∃ f∈M,
let I:=M.erase f
let t:=fun R:E => u R I∧R.card=I.card∧m R (fun p q => r false (x p) (x q)) (fun p q => r true (y p) (y q))∧m R (fun p q => r true (x p) (x q)) (fun p q => r false (z p) (z q))
∃ A B C,t A∧t B∧t C∧Disjoint A B∧Disjoint A C∧Disjoint B C)→
let l:=fun (D:Finset T) (e:Bool) => (D.filter fun j => j.1=e).card
let i:=decide (4≤l X true)
let c:=l Z h.1
let j:=if Z.card=7 then 7 else if w.1=h.1 then w.2 else c+w.2
let d:=if Z.card=7 then 0 else if j < c then 2 else 1
let n:=l X i+8*l Y (i==h.1)+64*c+512*d
let rnk:=fun (D:Finset T) (e:Bool) (t:T) => if t.1=e then t.2 else l D e+t.2
let Q:=S.filter fun v => z v=h
let N:=Q.image fun v => 49*rnk X i (x v)+7*rnk Y (i==h.1) (y v)+rnk Z h.1 (z v)
let o:=(1176+6*rnk Z h.1 h-N.sum id)*64+8*rnk Z h.1 h+j
n∈[1471]→(0≤o∧o<5389)→False

def H2 : Prop :=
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
∀ X Y Z:Finset T,∀ w h:T,∀ M:Finset E,
let S:=M.biUnion id
(X.card=7∧Y.card=7∧(Z.card=6∨Z.card=7)∧(b X∧b Y∧b Z)∧M.card=6∧w∈Z∧
(∀ f∈M,f.card=7∧f.image x=X∧f.image y=Y∧f.image z=Z∧(Z.card=6→(f.filter fun v => z v=w).card=2))∧
(∀ p∈S,(x p).1=(y p).1↔(z p).1=true)∧
(∀ p∈S,∀ q∈S,a (x p) (x q)→a (y p) (y q)→a (z p) (z q)→p=q)∧
h∈Z∧h≠w∧u (S.filter fun v => z v=h) M∧∃ f∈M,
let I:=M.erase f
let t:=fun R:E => u R I∧R.card=I.card∧m R (fun p q => r false (x p) (x q)) (fun p q => r true (y p) (y q))∧m R (fun p q => r true (x p) (x q)) (fun p q => r false (z p) (z q))
∃ A B C,t A∧t B∧t C∧Disjoint A B∧Disjoint A C∧Disjoint B C)→
let l:=fun (D:Finset T) (e:Bool) => (D.filter fun j => j.1=e).card
let i:=decide (4≤l X true)
let c:=l Z h.1
let j:=if Z.card=7 then 7 else if w.1=h.1 then w.2 else c+w.2
let d:=if Z.card=7 then 0 else if j < c then 2 else 1
let n:=l X i+8*l Y (i==h.1)+64*c+512*d
let rnk:=fun (D:Finset T) (e:Bool) (t:T) => if t.1=e then t.2 else l D e+t.2
let Q:=S.filter fun v => z v=h
let N:=Q.image fun v => 49*rnk X i (x v)+7*rnk Y (i==h.1) (y v)+rnk Z h.1 (z v)
let o:=(1176+6*rnk Z h.1 h-N.sum id)*64+8*rnk Z h.1 h+j
n∈[1471]→(5389≤o∧o<10776)→False

def H3 : Prop :=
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
∀ X Y Z:Finset T,∀ w h:T,∀ M:Finset E,
let S:=M.biUnion id
(X.card=7∧Y.card=7∧(Z.card=6∨Z.card=7)∧(b X∧b Y∧b Z)∧M.card=6∧w∈Z∧
(∀ f∈M,f.card=7∧f.image x=X∧f.image y=Y∧f.image z=Z∧(Z.card=6→(f.filter fun v => z v=w).card=2))∧
(∀ p∈S,(x p).1=(y p).1↔(z p).1=true)∧
(∀ p∈S,∀ q∈S,a (x p) (x q)→a (y p) (y q)→a (z p) (z q)→p=q)∧
h∈Z∧h≠w∧u (S.filter fun v => z v=h) M∧∃ f∈M,
let I:=M.erase f
let t:=fun R:E => u R I∧R.card=I.card∧m R (fun p q => r false (x p) (x q)) (fun p q => r true (y p) (y q))∧m R (fun p q => r true (x p) (x q)) (fun p q => r false (z p) (z q))
∃ A B C,t A∧t B∧t C∧Disjoint A B∧Disjoint A C∧Disjoint B C)→
let l:=fun (D:Finset T) (e:Bool) => (D.filter fun j => j.1=e).card
let i:=decide (4≤l X true)
let c:=l Z h.1
let j:=if Z.card=7 then 7 else if w.1=h.1 then w.2 else c+w.2
let d:=if Z.card=7 then 0 else if j < c then 2 else 1
let n:=l X i+8*l Y (i==h.1)+64*c+512*d
let rnk:=fun (D:Finset T) (e:Bool) (t:T) => if t.1=e then t.2 else l D e+t.2
let Q:=S.filter fun v => z v=h
let N:=Q.image fun v => 49*rnk X i (x v)+7*rnk Y (i==h.1) (y v)+rnk Z h.1 (z v)
let o:=(1176+6*rnk Z h.1 h-N.sum id)*64+8*rnk Z h.1 h+j
n∈[1471]→(10776≤o∧o<16160)→False

def H4 : Prop :=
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
∀ X Y Z:Finset T,∀ w h:T,∀ M:Finset E,
let S:=M.biUnion id
(X.card=7∧Y.card=7∧(Z.card=6∨Z.card=7)∧(b X∧b Y∧b Z)∧M.card=6∧w∈Z∧
(∀ f∈M,f.card=7∧f.image x=X∧f.image y=Y∧f.image z=Z∧(Z.card=6→(f.filter fun v => z v=w).card=2))∧
(∀ p∈S,(x p).1=(y p).1↔(z p).1=true)∧
(∀ p∈S,∀ q∈S,a (x p) (x q)→a (y p) (y q)→a (z p) (z q)→p=q)∧
h∈Z∧h≠w∧u (S.filter fun v => z v=h) M∧∃ f∈M,
let I:=M.erase f
let t:=fun R:E => u R I∧R.card=I.card∧m R (fun p q => r false (x p) (x q)) (fun p q => r true (y p) (y q))∧m R (fun p q => r true (x p) (x q)) (fun p q => r false (z p) (z q))
∃ A B C,t A∧t B∧t C∧Disjoint A B∧Disjoint A C∧Disjoint B C)→
let l:=fun (D:Finset T) (e:Bool) => (D.filter fun j => j.1=e).card
let i:=decide (4≤l X true)
let c:=l Z h.1
let j:=if Z.card=7 then 7 else if w.1=h.1 then w.2 else c+w.2
let d:=if Z.card=7 then 0 else if j < c then 2 else 1
let n:=l X i+8*l Y (i==h.1)+64*c+512*d
let rnk:=fun (D:Finset T) (e:Bool) (t:T) => if t.1=e then t.2 else l D e+t.2
let Q:=S.filter fun v => z v=h
let N:=Q.image fun v => 49*rnk X i (x v)+7*rnk Y (i==h.1) (y v)+rnk Z h.1 (z v)
let o:=(1176+6*rnk Z h.1 h-N.sum id)*64+8*rnk Z h.1 h+j
n∈[1471]→(16160≤o)→False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 X Y Z w h M S data l i c j d n allowed
  let rnk := fun (D : Finset (Bool × ℕ)) (e : Bool) (q : Bool × ℕ) => if q.1=e then q.2 else l D e+q.2
  let Q := S.filter fun v => v.2.2 = h
  let N := Q.image fun v => 49*rnk X i v.1 + 7*rnk Y (i == h.1) v.2.1 + rnk Z h.1 v.2.2
  let o := (1176+6*rnk Z h.1 h - N.sum id)*64+8*rnk Z h.1 h+j
  by_cases lt0 : o < 5389
  · exact h1 X Y Z w h M data allowed ⟨Nat.zero_le o,lt0⟩
  by_cases lt1 : o < 10776
  · exact h2 X Y Z w h M data allowed ⟨Nat.le_of_not_gt lt0,lt1⟩
  by_cases lt2 : o < 16160
  · exact h3 X Y Z w h M data allowed ⟨Nat.le_of_not_gt lt1,lt2⟩
  exact h4 X Y Z w h M data allowed (Nat.le_of_not_gt lt2)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
