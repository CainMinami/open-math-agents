import OMAReductions.R_Erdos128_erdos_128_R8_H2_R1
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-! # Six-site common-neighbour palettes

The colouring of at most six marked sites extends to all their independent
neighbour sets in one of just three explicit palettes: Clebsch, Andrásfai A4 or
the 13-site H9 host. Thus *any* triangle-free graph with a homomorphism to a
triangle-free graph of vertex cover at most six maps to one of these three.
The proof permits repeated marks and independent sets of every size.

We build all triangle-free adjacency patterns successively, from the empty
pattern to 1, 2, 3, 7, 14 and finally 38 representatives. At each step every
permutation, every incidence and the independent-mask condition are verified
inside Lean. Each terminal colour assignment includes a concrete common
neighbour for every independent mask; these are all kernel checks of finite
propositions, not external solver assumptions. This proves the structural leaf,
not the full Erdős problem; Reznikov's separate Clebsch sparse-half theorem and
the Andrásfai/H9 numerical theorems are not needed for this proof. -/
-- Proof of Erdos128.erdos_128.R8.H2.R1.H1
-- Credit: @prodypanda
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R8.H2.R1.lean
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R8_H2_R1_H1
section
namespace ErdosEnvelopeEnum28
open SimpleGraph Finset
def enc :{n:ℕ}→(Fin n→Bool)→ℕ
|0,_=>0
|n+1,f=>Nat.bit (f 0) (enc (n:=n) fun i=>f i.succ)
theorem bound {n:ℕ}(f:Fin n→Bool):enc f<2^n:=by
 induction n with
 | zero=>simp[enc]
 | succ n ih=>rw[enc,Nat.bit_lt_two_pow_succ_iff];exact ih _
theorem recover {n:ℕ}(f:Fin n→Bool)(i:Fin n):(enc f).testBit i.val=f i:=by
 induction n with
 | zero=>exact i.elim0
 | succ n ih=>
    refine Fin.cases (by rw[enc];exact Nat.testBit_bit_zero _ _) (fun j=>?_) i
    rw[enc,Fin.val_succ,Nat.testBit_bit_succ];exact ih _ j
def raw {n:ℕ}(r:Array ℕ)(i j:Fin n):Bool:=(r[i.val]?.getD 0).testBit j.val
def added {n:ℕ}(r:Array ℕ)(m:ℕ):Fin (n+1)→Fin (n+1)→Bool:=
 Fin.lastCases (Fin.lastCases false (fun j:Fin n=>m.testBit j.val))
   (fun i=>Fin.lastCases (m.testBit i.val) (fun j=>raw r i j))
def perm {n:ℕ}(h:ℕ)(i:Fin (n+1)):Fin (n+1):=⟨(h >>> (3*i.val))%8%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
def ind {n:ℕ}(r:Array ℕ)(m:ℕ):Prop:=∀i j:Fin n,m.testBit i.val=true→m.testBit j.val=true→ raw r i j=false
instance {n:ℕ}(r:Array ℕ)(m:ℕ):Decidable (ind (n:=n) r m):=by unfold ind;infer_instance
def block (n:ℕ)(r:Array ℕ)(out:Array (Array ℕ))(data:Array ℕ)(m:Fin (2^n)):Prop:=
 ind (n:=n) r m.val →
 let w:=data[m.val]?.getD 0
 let j:=w%64
 let p:=perm (n:=n) (w/64)
 j<out.size ∧ (∀i:Fin (n+1),∃l:Fin (n+1),p l=i) ∧
   ∀a b:Fin (n+1),raw (out[j]?.getD #[]) a b=added r m.val (p a) (p b)
instance (n:ℕ)(r:Array ℕ)(out:Array (Array ℕ))(data:Array ℕ)(m:Fin (2^n)):
 Decidable (block n r out data m):=by unfold block;infer_instance
def covers {V:Type}(G:SimpleGraph V)(n:ℕ)(tab:Array (Array ℕ)):Prop:=
 ∀L:Fin n→V,∃a:Fin tab.size,∃e:Fin n→V,(∀i,∃j,e j=L i) ∧
  ∀i j,G.Adj (e i) (e j) ↔ raw (tab[a.val]?.getD #[]) i j=true
theorem start {V:Type}(G:SimpleGraph V):covers G 0 #[#[]]:=by
 intro L;exact ⟨0,L,fun i=>i.elim0,fun i=>i.elim0⟩
theorem step {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (n:ℕ)(tab out:Array (Array ℕ))(data:Array (Array ℕ))
 (valid:∀a:Fin tab.size,∀m:Fin (2^n),block n (tab[a.val]?.getD #[]) out (data[a.val]?.getD #[]) m)
 (old:covers G n tab):covers G (n+1) out:=by
 classical
 intro L
 obtain ⟨c,e,allOld,fit⟩:=old (fun i=>L i.castSucc)
 let r:=tab[c.val]?.getD #[]
 let w:=L (Fin.last n)
 let bit(i:Fin n):Bool:=decide (G.Adj w (e i))
 let z:Fin (2^n):=⟨enc bit,bound bit⟩
 have ez(i:Fin n):z.val.testBit i.val=bit i:=recover bit i
 have independent:ind (n:=n) r z.val:=by
  intro i j hi hj
  rw[ez]at hi hj
  have ha:G.Adj w (e i):=of_decide_eq_true hi
  have hb:G.Adj w (e j):=of_decide_eq_true hj
  cases h:raw r i j with
  | false=>rfl
  | true=>exact False.elim (tri {w,e i,e j} (is3Clique_triple_iff.mpr ⟨ha,hb,(fit i j).mpr h⟩))
 obtain ⟨size,onto,same⟩:=valid c z independent
 let record:=((data[c.val]?.getD #[])[z.val]?.getD 0)
 let dest:Fin out.size:=⟨record%64,size⟩
 let p:=perm (n:=n) (record/64)
 let a:Fin (n+1)→V:=Fin.lastCases w e
 have ext (i j:Fin (n+1)):G.Adj (a i) (a j) ↔ added r z.val i j=true:=by
  refine Fin.lastCases ?_ (fun u=>?_) i <;> refine Fin.lastCases ?_ (fun v=>?_) j
  · simp [a,added]
  · simp [a,added,ez,bit]
  · simp [a,added,ez,bit,G.adj_comm w]
  · simpa [a,added,r] using fit u v
 refine ⟨dest,(fun i=>a (p i)),?_,?_⟩
 · intro i
   refine Fin.lastCases ?_ (fun j=>?_) i
   · obtain ⟨u,hu⟩:=onto (Fin.last n)
     exact ⟨u,by change a (p u)=_;rw[show p u=Fin.last n from hu];simp [a,w]⟩
   · obtain ⟨t,ht⟩:=allOld j;obtain ⟨u,hu⟩:=onto t.castSucc
     exact ⟨u,by change a (p u)=_;rw[show p u=t.castSucc from hu];simpa [a] using ht⟩
 · intro i j
   change G.Adj (a (p i)) (a (p j)) ↔ raw (out[record%64]?.getD #[]) i j=true
   rw[show raw (out[record%64]?.getD #[]) i j=added r z.val (p i) (p j) from same i j];exact ext _ _
end ErdosEnvelopeEnum28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
def a0:Array (Array ℕ):=#[#[]]

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
def a1:Array (Array ℕ):=#[#[0]]
def w0:Array (Array ℕ):=#[#[0]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert0x0:∀m:Fin (2^0),block 0 (a0[0]?.getD #[]) a1 (w0[0]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem next0 {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(h:covers G 0 a0):covers G 1 a1:=by
 apply step G tri 0 a0 a1 w0 _ h
 intro c
 change Fin 1 at c
 fin_cases c;exact cert0x0

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
def a2:Array (Array ℕ):=#[#[0,0],#[2,1]]
def w1:Array (Array ℕ):=#[#[512,513]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert1x0:∀m:Fin (2^1),block 1 (a1[0]?.getD #[]) a2 (w1[0]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem next1 {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(h:covers G 1 a1):covers G 2 a2:=by
 apply step G tri 1 a1 a2 w1 _ h
 intro c
 change Fin 1 at c
 fin_cases c;exact cert1x0

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
def a3:Array (Array ℕ):=#[#[0,0,0],#[4,0,1],#[4,4,3]]
def w2:Array (Array ℕ):=#[#[8704,8705,8257,8706],#[5121,1090,5122,0]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert2x0:∀m:Fin (2^2),block 2 (a2[0]?.getD #[]) a3 (w2[0]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert2x1:∀m:Fin (2^2),block 2 (a2[1]?.getD #[]) a3 (w2[1]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem next2 {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(h:covers G 2 a2):covers G 3 a3:=by
 apply step G tri 2 a2 a3 w2 _ h
 intro c
 change Fin 2 at c
 fin_cases c
 · exact cert2x0
 · exact cert2x1

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
def a4:Array (Array ℕ):=#[#[0,0,0,0],#[8,0,0,1],#[8,8,0,3],#[8,8,8,7],#[4,8,1,2],#[12,8,1,3],#[12,12,3,3]]
def w3:Array (Array ℕ):=#[#[107008,107009,106561,107010,102529,103426,99394,107011],#[78337,5762,107012,107013,71170,0,69829,0],#[78338,78341,77893,107014,78339,0,0,0]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert3x0:∀m:Fin (2^3),block 3 (a3[0]?.getD #[]) a4 (w3[0]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert3x1:∀m:Fin (2^3),block 3 (a3[1]?.getD #[]) a4 (w3[1]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert3x2:∀m:Fin (2^3),block 3 (a3[2]?.getD #[]) a4 (w3[2]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem next3 {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(h:covers G 3 a3):covers G 4 a4:=by
 apply step G tri 3 a3 a4 w3 _ h
 intro c
 change Fin 3 at c
 fin_cases c
 · exact cert3x0
 · exact cert3x1
 · exact cert3x2

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
def a5:Array (Array ℕ):=#[#[0,0,0,0,0],#[16,0,0,0,1],#[16,16,0,0,3],#[16,16,16,0,7],#[16,16,16,16,15],#[8,16,0,1,2],#[24,16,0,1,3],#[8,16,16,1,6],#[24,16,16,1,7],#[24,24,0,3,3],#[24,8,16,3,5],#[24,24,16,3,7],#[24,24,24,7,7],#[12,24,17,3,6]]
def w4:Array (Array ℕ):=#[#[1155584,1155585,1155137,1155586,1151105,1152002,1147970,1155587,1118401,1119746,1115714,1126915,1083010,1094659,1061955,1155588],#[926209,71874,1155589,1155590,1152005,1152006,1155591,1155592,858114,0,827654,0,856326,0,1057480,0],#[926210,926214,925766,1155593,921735,1155594,1155146,1155595,868867,0,0,0,856328,0,0,0],#[926211,926216,925768,926219,921736,922635,918603,1155596,926212,0,0,0,0,0,0,0],#[868869,115783,345607,275722,639047,0,340234,0,868871,791818,0,0,856330,0,0,0],#[868870,50376,279754,43211,639498,0,1155597,0,868872,0,0,0,858123,0,0,0],#[868873,50827,280203,280204,639499,0,0,0,868875,0,0,0,868876,0,0,0]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert4x0:∀m:Fin (2^4),block 4 (a4[0]?.getD #[]) a5 (w4[0]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert4x1:∀m:Fin (2^4),block 4 (a4[1]?.getD #[]) a5 (w4[1]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert4x2:∀m:Fin (2^4),block 4 (a4[2]?.getD #[]) a5 (w4[2]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert4x3:∀m:Fin (2^4),block 4 (a4[3]?.getD #[]) a5 (w4[3]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert4x4:∀m:Fin (2^4),block 4 (a4[4]?.getD #[]) a5 (w4[4]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert4x5:∀m:Fin (2^4),block 4 (a4[5]?.getD #[]) a5 (w4[5]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert4x6:∀m:Fin (2^4),block 4 (a4[6]?.getD #[]) a5 (w4[6]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem next4 {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(h:covers G 4 a4):covers G 5 a5:=by
 apply step G tri 4 a4 a5 w4 _ h
 intro c
 change Fin 7 at c
 fin_cases c
 · exact cert4x0
 · exact cert4x1
 · exact cert4x2
 · exact cert4x3
 · exact cert4x4
 · exact cert4x5
 · exact cert4x6

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
def a6:Array (Array ℕ):=#[#[0,0,0,0,0,0],#[32,0,0,0,0,1],#[32,32,0,0,0,3],#[32,32,32,0,0,7],#[32,32,32,32,0,15],#[32,32,32,32,32,31],#[16,32,0,0,1,2],#[48,32,0,0,1,3],#[16,32,32,0,1,6],#[48,32,32,0,1,7],#[16,32,32,32,1,14],#[48,32,32,32,1,15],#[48,48,0,0,3,3],#[48,16,32,0,3,5],#[48,48,32,0,3,7],#[16,16,32,32,3,12],#[48,16,32,32,3,13],#[48,48,32,32,3,15],#[16,16,32,32,35,28],#[48,48,48,0,7,7],#[48,48,16,32,7,11],#[48,48,48,32,7,15],#[48,48,48,48,15,15],#[8,16,32,1,2,4],#[40,16,32,1,2,5],#[40,48,32,1,2,7],#[24,48,32,1,3,6],#[56,48,32,1,3,7],#[24,48,0,33,3,10],#[24,48,32,33,3,14],#[8,48,48,1,6,6],#[40,48,48,1,6,7],#[56,48,48,1,7,7],#[24,48,48,33,7,14],#[24,40,48,3,5,6],#[56,40,48,3,5,7],#[56,56,48,3,7,7],#[56,56,56,7,7,7]]
def w5:Array (Array ℕ):=#[#[11641344,11641345,11640897,11641346,11636865,11637762,11633730,11641347,11604161,11605506,11601474,11612675,11568770,11580419,11547715,11641348,11342081,11343874,11339842,11354627,11307138,11322371,11289667,11411972,11045058,11060739,11028035,11153924,10765955,10892292,10630212,11641349],#[9806337,858882,11641350,11641351,11637766,11637767,11641352,11641353,11605510,11605511,11612680,11612681,11580424,11580425,11641354,11641355,9247234,0,8757575,0,9015623,0,10593033,0,9244999,0,10564361,0,10532105,0,10593035,0],#[9806338,9806343,9805895,11641356,9801864,11641357,11640909,11641358,9769160,11612685,11612237,11612686,11641359,11641360,11640912,11641361,9261571,0,0,0,9015625,0,0,0,9245001,0,0,0,11641362,0,0,0],#[9806339,9806345,9805897,9806350,9801865,9802766,9798734,11641363,9769162,9770512,9766480,11641364,9733776,11637780,11633748,11641365,9347588,0,0,0,0,0,0,0,9245003,0,0,0,0,0,0,0],#[9806340,9806347,9805899,9806353,9801867,9802769,9798737,9806357,9769163,9770513,9766481,9777685,9733777,9745429,9712725,11641366,9806341,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[9347590,1136200,2971656,2180941,11641367,11641368,11411544,11641369,7426120,0,2965837,0,7406424,0,11543257,0,9261576,8460109,0,0,9245016,10856473,0,0,9245005,0,0,0,10758361,0,0,0],#[9347591,349961,2184973,342798,9802776,572185,11641370,11641371,7426573,0,11641372,0,9245018,0,11641373,0,9261577,0,0,0,9017881,0,0,0,9247246,0,0,0,9245019,0,0,0],#[9347592,8461007,9347160,9806362,9343128,9802778,11641374,11641375,9247247,0,6621978,0,6851354,0,11543263,0,9347594,8460112,0,0,0,0,0,0,9245008,0,0,0,0,0,0,0],#[9347593,8461010,9806361,9806363,9802777,9802779,9806367,11641376,9247248,0,9216349,0,9245021,0,11641377,0,9347595,0,0,0,0,0,0,0,9247249,0,0,0,0,0,0,0],#[9347596,350414,2185422,2185427,9343134,345951,2180959,2180960,7426574,0,0,0,7410015,0,0,0,9261582,0,0,0,9245023,0,0,0,9261587,0,0,0,9245024,0,0,0],#[9347597,579801,9347162,349983,7508122,579807,11641378,11641379,7509008,0,0,0,7508125,0,0,0,9347600,0,9347165,0,0,0,0,0,9247252,0,0,0,0,0,0,0],#[9347598,9347611,9347163,2184992,9343135,9806371,9805923,11641380,7512596,0,0,0,7508129,0,0,0,9347601,0,0,0,0,0,0,0,9261589,0,0,0,0,0,0,0],#[9347603,9347616,9347168,9347620,9343136,9344036,9340004,11641381,7512597,0,0,0,0,0,0,0,9347605,0,0,0,0,0,0,0,9347606,0,0,0,0,0,0,0],#[9261596,1168477,2742301,2250401,5132381,0,2742305,0,6869277,0,0,0,5132385,0,0,0,9261597,8443105,0,0,0,0,0,0,9261601,0,0,0,0,0,0,0]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x0:∀m:Fin (2^5),block 5 (a5[0]?.getD #[]) a6 (w5[0]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x1:∀m:Fin (2^5),block 5 (a5[1]?.getD #[]) a6 (w5[1]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x2:∀m:Fin (2^5),block 5 (a5[2]?.getD #[]) a6 (w5[2]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x3:∀m:Fin (2^5),block 5 (a5[3]?.getD #[]) a6 (w5[3]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x4:∀m:Fin (2^5),block 5 (a5[4]?.getD #[]) a6 (w5[4]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x5:∀m:Fin (2^5),block 5 (a5[5]?.getD #[]) a6 (w5[5]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x6:∀m:Fin (2^5),block 5 (a5[6]?.getD #[]) a6 (w5[6]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x7:∀m:Fin (2^5),block 5 (a5[7]?.getD #[]) a6 (w5[7]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x8:∀m:Fin (2^5),block 5 (a5[8]?.getD #[]) a6 (w5[8]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x9:∀m:Fin (2^5),block 5 (a5[9]?.getD #[]) a6 (w5[9]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x10:∀m:Fin (2^5),block 5 (a5[10]?.getD #[]) a6 (w5[10]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x11:∀m:Fin (2^5),block 5 (a5[11]?.getD #[]) a6 (w5[11]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x12:∀m:Fin (2^5),block 5 (a5[12]?.getD #[]) a6 (w5[12]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert5x13:∀m:Fin (2^5),block 5 (a5[13]?.getD #[]) a6 (w5[13]?.getD #[]) m:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem next5 {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(h:covers G 5 a5):covers G 6 a6:=by
 apply step G tri 5 a5 a6 w5 _ h
 intro c
 change Fin 14 at c
 fin_cases c
 · exact cert5x0
 · exact cert5x1
 · exact cert5x2
 · exact cert5x3
 · exact cert5x4
 · exact cert5x5
 · exact cert5x6
 · exact cert5x7
 · exact cert5x8
 · exact cert5x9
 · exact cert5x10
 · exact cert5x11
 · exact cert5x12
 · exact cert5x13

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
def palettes:Array (Array ℕ):=#[#[33046,16937,9289,6278,6241,9362,17044,33128,5761,10562,18724,34328,24856,37412,37954,26753],#[240,480,960,1920,1793,1539,1031,15,30,60,120,0,0,0,0,0],#[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63,0,0,0]]
def adj (t:Fin 3)(i j:Fin 16):Prop:=raw (palettes[t.val]?.getD #[]) i j=true
instance (t:Fin 3)(i j:Fin 16):Decidable (adj t i j):=by unfold adj;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem symmAll:∀(t:Fin 3)(i j:Fin 16),adj t i j → adj t j i:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem noLoops:∀(t:Fin 3)(i:Fin 16),¬adj t i i:=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem edgeAll:∀t:Fin 3,∃i j:Fin 16,adj t i j:=by decide +kernel
def target (t:Fin 3):SimpleGraph (Fin 16) where
 Adj:=adj t
 symm:=⟨fun i j=>symmAll t i j⟩
 loopless:=⟨noLoops t⟩
def col (w:ℕ)(i:Fin 6):Fin 16:=⟨((w/3)>>>(4*i.val))%16,by omega⟩
def choice (w:ℕ):Fin 3:=⟨w%3,by omega⟩
def common (b:Array ℕ)(m:ℕ):Fin 16:=⟨(b[m]?.getD 0)%16,by omega⟩
def good (r:Array ℕ)(w:ℕ)(b:Array ℕ):Prop:=
 (∀i j:Fin 6,raw r i j=true → adj (choice w) (col w i) (col w j)) ∧
 (∀z:Fin 64,ind (n:=6) r z.val → ∀i:Fin 6,z.val.testBit i.val=true →
   adj (choice w) (common b z.val) (col w i))
instance (r:Array ℕ)(w:ℕ)(b:Array ℕ):Decidable (good r w b):=by unfold good;infer_instance
def paint:Array ℕ:=#[0,4613712,4613376,4608000,4521984,209715,38024304,6631968,38029680,6628128,35114160,4521993,3433728,6582192,6627840,35113728,12858000,4522137,9725184,3428352,12855552,4524441,13107,39147552,23736260,25577211,26409313,6627849,44451552,28725792,36797616,1219779,3428361,22317456,22823568,1219638,3428505,819]
def shared:Array (Array ℕ):=#[#[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],#[0,1,3,8,3,8,3,8,3,8,3,8,3,8,3,8,3,8,3,8,3,8,3,8,3,8,3,8,3,8,3,8,0,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0],#[0,1,1,1,3,8,8,8,3,8,8,8,3,8,8,8,3,8,8,8,3,8,8,8,3,8,8,8,3,8,8,8,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0],#[0,1,1,1,1,1,1,1,3,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,0,5,0,9,0,9,0,9,0,9,0,9,0,9,0,3,4,0,0,4,4,0,0,4,4,0,0,4,4,0,0,3,0,0,0,14,0,0,0,14,0,0,0,14,0,0,0],#[0,1,2,2,3,4,4,4,3,4,4,4,3,4,4,4,0,0,9,0,3,0,9,0,3,0,9,0,3,0,9,0,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0],#[0,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,0,5,0,5,0,5,0,9,0,9,0,9,0,9,0,3,4,0,0,0,0,0,0,4,4,0,0,0,0,0,0,3,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0],#[0,1,2,2,2,2,2,2,3,4,4,4,4,4,4,4,0,0,9,0,9,0,9,0,3,0,9,0,9,0,9,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,6,0,6,0,6,0,6,0,6,0,6,0,6,0,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,0,8,0,8,0,8,0,8,0,8,0,8,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,3,8,8,8,3,8,8,8,3,8,8,8,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0],#[0,1,1,1,2,2,8,8,3,8,6,8,5,8,8,8,0,0,0,0,5,0,0,0,3,0,0,0,5,0,0,0,0,0,6,0,0,0,0,0,3,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0],#[0,1,1,1,2,2,2,2,3,4,4,4,4,4,4,4,0,0,0,0,9,0,0,0,3,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,6,0,0,0,6,0,0,0,6,0,0,0,3,4,4,4,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,0,0,0,0,9,0,0,0,9,0,0,0,9,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,0,0,0,8,0,0,0,8,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,3,8,8,8,3,8,8,8,3,8,8,8,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,3,8,8,8,8,8,8,8,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,2,2,2,2,2,2,0,0,9,0,5,0,9,0,3,8,0,0,5,15,0,0,3,0,0,0,5,0,0,0,3,4,4,4,0,0,0,0,3,0,14,0,0,0,0,0,3,8,0,0,0,0,0,0,3,0,0,0,0,0,0,0],#[0,3,0,3,0,3,0,3,0,0,0,0,0,0,0,0,1,5,0,0,1,5,0,0,1,0,0,0,1,0,0,0,2,0,2,0,0,0,0,0,2,0,2,0,0,0,0,0,4,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0],#[0,1,2,8,3,6,5,8,0,0,5,0,3,0,5,0,0,6,0,0,3,6,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,4,6,6,7,7,7,7,0,0,9,0,9,0,9,0,0,0,0,0,10,0,0,0,0,0,0,0,10,0,0,0,1,4,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],#[0,1,1,1,2,2,2,2,3,0,4,0,4,0,4,0,0,0,0,0,9,0,0,0,3,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0],#[0,1,2,2,3,8,5,8,0,0,5,0,3,0,5,0,0,0,0,0,3,0,0,0,0,0,0,0,3,0,0,0,1,1,0,0,6,15,0,0,0,0,0,0,0,0,0,0,6,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0],#[0,1,2,2,3,4,4,4,0,0,9,0,3,0,9,0,0,0,0,0,3,0,0,0,0,0,0,0,3,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,0,0,6,0,6,0,6,0,3,4,0,0,0,0,0,0,3,0,0,0,0,0,0,0,3,4,0,0,0,0,0,0,3,0,0,0,0,0,0,0,3,4,0,0,0,0,0,0,3,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,1,0,11,0,11,0,11,0,2,9,0,0,0,0,0,0,2,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,3,0,8,0,8,0,8,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,0,0,7,0,7,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,2,2,2,2,0,0,0,0,9,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,3,8,0,0,0,0,0,0,3,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,1,0,0,0,11,0,0,0,2,0,9,0,0,0,0,0,2,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,3,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]]

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade0:good (a6[0]?.getD #[]) (paint[0]?.getD 0) (shared[0]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade1:good (a6[1]?.getD #[]) (paint[1]?.getD 0) (shared[1]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade2:good (a6[2]?.getD #[]) (paint[2]?.getD 0) (shared[2]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade3:good (a6[3]?.getD #[]) (paint[3]?.getD 0) (shared[3]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade4:good (a6[4]?.getD #[]) (paint[4]?.getD 0) (shared[4]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade5:good (a6[5]?.getD #[]) (paint[5]?.getD 0) (shared[5]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade6:good (a6[6]?.getD #[]) (paint[6]?.getD 0) (shared[6]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade7:good (a6[7]?.getD #[]) (paint[7]?.getD 0) (shared[7]?.getD #[]):=by decide +kernel

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade8:good (a6[8]?.getD #[]) (paint[8]?.getD 0) (shared[8]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade9:good (a6[9]?.getD #[]) (paint[9]?.getD 0) (shared[9]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade10:good (a6[10]?.getD #[]) (paint[10]?.getD 0) (shared[10]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade11:good (a6[11]?.getD #[]) (paint[11]?.getD 0) (shared[11]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade12:good (a6[12]?.getD #[]) (paint[12]?.getD 0) (shared[12]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade13:good (a6[13]?.getD #[]) (paint[13]?.getD 0) (shared[13]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade14:good (a6[14]?.getD #[]) (paint[14]?.getD 0) (shared[14]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade15:good (a6[15]?.getD #[]) (paint[15]?.getD 0) (shared[15]?.getD #[]):=by decide +kernel

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade16:good (a6[16]?.getD #[]) (paint[16]?.getD 0) (shared[16]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade17:good (a6[17]?.getD #[]) (paint[17]?.getD 0) (shared[17]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade18:good (a6[18]?.getD #[]) (paint[18]?.getD 0) (shared[18]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade19:good (a6[19]?.getD #[]) (paint[19]?.getD 0) (shared[19]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade20:good (a6[20]?.getD #[]) (paint[20]?.getD 0) (shared[20]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade21:good (a6[21]?.getD #[]) (paint[21]?.getD 0) (shared[21]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade22:good (a6[22]?.getD #[]) (paint[22]?.getD 0) (shared[22]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade23:good (a6[23]?.getD #[]) (paint[23]?.getD 0) (shared[23]?.getD #[]):=by decide +kernel

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade24:good (a6[24]?.getD #[]) (paint[24]?.getD 0) (shared[24]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade25:good (a6[25]?.getD #[]) (paint[25]?.getD 0) (shared[25]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade26:good (a6[26]?.getD #[]) (paint[26]?.getD 0) (shared[26]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade27:good (a6[27]?.getD #[]) (paint[27]?.getD 0) (shared[27]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade28:good (a6[28]?.getD #[]) (paint[28]?.getD 0) (shared[28]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade29:good (a6[29]?.getD #[]) (paint[29]?.getD 0) (shared[29]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade30:good (a6[30]?.getD #[]) (paint[30]?.getD 0) (shared[30]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade31:good (a6[31]?.getD #[]) (paint[31]?.getD 0) (shared[31]?.getD #[]):=by decide +kernel

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade32:good (a6[32]?.getD #[]) (paint[32]?.getD 0) (shared[32]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade33:good (a6[33]?.getD #[]) (paint[33]?.getD 0) (shared[33]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade34:good (a6[34]?.getD #[]) (paint[34]?.getD 0) (shared[34]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade35:good (a6[35]?.getD #[]) (paint[35]?.getD 0) (shared[35]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade36:good (a6[36]?.getD #[]) (paint[36]?.getD 0) (shared[36]?.getD #[]):=by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem shade37:good (a6[37]?.getD #[]) (paint[37]?.getD 0) (shared[37]?.getD #[]):=by decide +kernel

end ErdosEnvelopeData28
end
section
namespace ErdosEnvelopeData28
open ErdosEnvelopeEnum28 SimpleGraph
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem allShade (c:Fin a6.size):good (a6[c.val]?.getD #[]) (paint[c.val]?.getD 0) (shared[c.val]?.getD #[]):=by
 change Fin 38 at c
 fin_cases c
 · exact shade0
 · exact shade1
 · exact shade2
 · exact shade3
 · exact shade4
 · exact shade5
 · exact shade6
 · exact shade7
 · exact shade8
 · exact shade9
 · exact shade10
 · exact shade11
 · exact shade12
 · exact shade13
 · exact shade14
 · exact shade15
 · exact shade16
 · exact shade17
 · exact shade18
 · exact shade19
 · exact shade20
 · exact shade21
 · exact shade22
 · exact shade23
 · exact shade24
 · exact shade25
 · exact shade26
 · exact shade27
 · exact shade28
 · exact shade29
 · exact shade30
 · exact shade31
 · exact shade32
 · exact shade33
 · exact shade34
 · exact shade35
 · exact shade36
 · exact shade37
theorem allCover {V:Type}[DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3):covers G 6 a6:=by
 exact next5 G tri (next4 G tri (next3 G tri (next2 G tri (next1 G tri (next0 G tri (start G))))))

end ErdosEnvelopeData28
end
section
namespace ErdosMatchSix28
open SimpleGraph ErdosEnvelopeEnum28 ErdosEnvelopeData28
variable {V X:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
omit [Fintype V] in
theorem paintSmall [Fintype X](r:X→V)(tri:G.CliqueFree 3)(cap:Nat.card X≤6):
 ∃t:Fin 3,∃f:X→Fin 16,(∀x y,G.Adj (r x) (r y)→adj t (f x) (f y)) ∧
 (∀v:V,∃a:Fin 16,∀x,G.Adj v (r x)→adj t a (f x)):=by
 classical
 by_cases non:Nonempty X
 · let _ :Nonempty X:=non
   have le:Fintype.card X≤6:=by simpa only[Nat.card_eq_fintype_card] using cap
   let emb:X↪Fin 6:=(Fintype.equivFin X).toEmbedding.trans (Fin.castLEEmb le)
   let pull:=Function.invFun emb
   have back(x:X):pull (emb x)=x:=Function.leftInverse_invFun emb.injective x
   obtain ⟨c,E,has,fit⟩:=allCover G tri (fun i=>r (pull i))
   let loc(x:X):Fin 6:=(has (emb x)).choose
   have eloc(x:X):E (loc x)=r x:=(has (emb x)).choose_spec.trans (congrArg r (back x))
   let w:=paint[c.val]?.getD 0
   let b:=shared[c.val]?.getD #[]
   have ok:=allShade c
   refine ⟨choice w,fun x=>col w (loc x),?_,?_⟩
   · intro x y h
     apply ok.1 _ _ ((fit _ _).mp ?_);simpa only[eloc] using h
   · intro v
     let bit (i:Fin 6):Bool:=decide (G.Adj v (E i))
     let m:Fin 64:=⟨enc bit,bound bit⟩
     have vals(i:Fin 6):m.val.testBit i.val=bit i:=recover bit i
     have mask:ind (n:=6) (a6[c.val]?.getD #[]) m.val:=by
      intro i j hi hj;rw[vals]at hi hj
      have vi:G.Adj v (E i):=of_decide_eq_true hi
      have vj:G.Adj v (E j):=of_decide_eq_true hj
      cases h:raw (a6[c.val]?.getD #[]) i j with
      | false=>rfl
      | true=>exact False.elim (tri {v,E i,E j} (is3Clique_triple_iff.mpr ⟨vi,vj,(fit i j).mpr h⟩))
     refine ⟨common b m.val,?_⟩;intro x hx
     apply ok.2 m mask (loc x)
     rw[vals];change decide (G.Adj v (E (loc x)))=true;rw[eloc];exact decide_eq_true hx
 · let _ :IsEmpty X:=not_nonempty_iff.mp non
   exact ⟨0,isEmptyElim,fun x=>isEmptyElim x,fun _=>⟨0,fun x=>isEmptyElim x⟩⟩

end ErdosMatchSix28
end

end OMA.R_Erdos128_erdos_128_R8_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R8_H2_R1.H1 :=by
 intro V X _ _ _ G _ tri card r
 exact OMA.R_Erdos128_erdos_128_R8_H2_R1_H1.ErdosMatchSix28.paintSmall G r tri card
