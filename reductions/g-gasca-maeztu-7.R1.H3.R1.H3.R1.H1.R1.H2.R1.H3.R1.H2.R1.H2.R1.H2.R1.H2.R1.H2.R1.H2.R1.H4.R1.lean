import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Separate the possible signed widths of the three axes.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
n∈[1188,1244,1253,1260,1316]→False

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
n∈[1325,1334,1372,1381,1388,1390,1397]→False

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
n∈[1399,1406,1444,1453,1462]→False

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
n∈[1471]→False

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 X Y Z w h M S data l i c j d n allowed
  have next0 : n ∈ [1188,1244,1253,1260,1316] ++ [1325,1334,1372,1381,1388,1390,1397,1399,1406,1444,1453,1462,1471] := allowed
  rcases List.mem_append.mp next0 with found | allowed
  · exact h1 X Y Z w h M data found
  have next1 : n ∈ [1325,1334,1372,1381,1388,1390,1397] ++ [1399,1406,1444,1453,1462,1471] := allowed
  rcases List.mem_append.mp next1 with found | allowed
  · exact h2 X Y Z w h M data found
  have next2 : n ∈ [1399,1406,1444,1453,1462] ++ [1471] := allowed
  rcases List.mem_append.mp next2 with found | allowed
  · exact h3 X Y Z w h M data found
  exact h4 X Y Z w h M data allowed

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
