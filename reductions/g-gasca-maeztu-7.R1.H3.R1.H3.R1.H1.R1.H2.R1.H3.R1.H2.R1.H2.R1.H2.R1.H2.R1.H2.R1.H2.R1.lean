import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Classify the signs using only the six singly visited marks. Orient the first
axis by its majority, and the third by the marked slope. The second polarity
is then fixed by the sign equation. The three widths occupy the low three
octal digits. The fourth digit distinguishes seven slopes from six with the
repeated slope on the opposite or the same side as the marked slope.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
let u:=fun (Q:E) (M:Finset E) => (∀ p∈Q,∃ f∈M,p∈f∧∀ e∈M,p∈e→f=e)∧∀ f∈M,∃ p∈Q,p∈f∧∀ v∈Q,v∈f→p=v
∀ X Y Z:Finset T,∀ w h:T,∀ M:Finset E,
let S:=M.biUnion id
(X.card=7∧Y.card=7∧(Z.card=6∨Z.card=7)∧(b X∧b Y∧b Z)∧M.card=6∧w∈Z∧
(∀ f∈M,f.card=7∧f.image x=X∧f.image y=Y∧f.image z=Z∧(Z.card=6→(f.filter fun v => z v=w).card=2))∧
(∀ p∈S,(x p).1=(y p).1↔(z p).1=true)∧
(∀ p∈S,∀ q∈S,a (x p) (x q)→a (y p) (y q)→a (z p) (z q)→p=q)∧
h∈Z∧h≠w∧u (S.filter fun v => z v=h) M)→
let l:=fun (D:Finset T) (e:Bool) => (D.filter fun j => j.1=e).card
let i:=decide (4≤l X true)
let c:=l Z h.1
let j:=if Z.card=7 then 7 else if w.1=h.1 then w.2 else c+w.2
let d:=if Z.card=7 then 0 else if j < c then 2 else 1
let n:=l X i+8*l Y (i==h.1)+64*c+512*d
n∈[156,228,284,293,300,356,365,374,412,421,428,430,437,439,446,484,493,502,511]∨n∈[668,740,796,805,812,868,877,886]∨n∈[1188,1244,1253,1260,1316,1325,1334,1372,1381,1388,1390,1397,1399,1406,1444,1453,1462,1471]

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
n∈[156,228,284,293,300,356,365,374,412,421,428,430,437,439,446,484,493,502,511]→False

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
n∈[668,740,796,805,812,868,877,886]→False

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
n∈[1188,1244,1253,1260,1316,1325,1334,1372,1381,1388,1390,1397,1399,1406,1444,1453,1462,1471]→False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro classify seven opposite same witness
  obtain ⟨X,Y,Z,w,M,sx,sy,sz,bands,size,hw,hits,signs,anti,h,hz,ne,one,rays⟩ := witness
  have cases3 := classify X Y Z w h M ⟨sx,sy,sz,bands,size,hw,hits,signs,anti,hz,ne,one⟩
  rcases cases3 with a | a | a
  · exact seven X Y Z w h M ⟨sx,sy,sz,bands,size,hw,hits,signs,anti,hz,ne,one,rays⟩ a
  · exact opposite X Y Z w h M ⟨sx,sy,sz,bands,size,hw,hits,signs,anti,hz,ne,one,rays⟩ a
  · exact same X Y Z w h M ⟨sx,sy,sz,bands,size,hw,hits,signs,anti,hz,ne,one,rays⟩ a

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
