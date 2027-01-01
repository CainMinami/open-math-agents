import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1
import Mathlib.Data.Fin.Tuple.Reflection
/-!
# A local pentagon edit theorem for sparse halves

Let G be any finite triangle-free graph, with n vertices labelled by the five
vertices of a pentagon. A forbidden neighbour of u has the same label as u or
a label at cyclic distance two. If every vertex has at most n/46 forbidden
neighbours, G has floor(n/2) vertices spanning at most n^2/50 edges. Legal edges
may be arbitrarily absent. Equal fibres are not required. This is a local-edit
hypothesis, not a bound on total edit distance: up to n^2/92 unordered forbidden
edges are allowed when sufficiently distributed.

Write q_i for colour-class sizes and S_i for the union of colours i and i+2,
size p_i. If some p_i >= 3n/7, then every subset of S_i of size s spans at
most sn/92 edges. Take a half directly if p_i >= floor(n/2); otherwise use
the merged robust sparse-seed extension with e(S_i)+p_i(n/2-p_i)/2 <= n^2/50.
The quadratic bound follows from checking p_i=3n/7 and monotone decrease.

Assume all p_i <= 3n/7 and n>0. The pentagon pair identities give
n/7 <= q_i <= 2n/7. Use ten fractional halves: take the classes i,i+2 in full
and fill from one remaining class k (k=i+3 or i+4), with weight
r=(n/2-p_i)/q_k. All r are in [1/4,3/4]. Denote the sum over ten trials of
the product of the inclusion weights on labels i,j by F_ij. For adjacent
labels i,k there is one trial filling from k whose unique selected neighbour
is i; call its fraction L_ik. Then F_ik=L_ik+L_ki. The corresponding trial
that fills from the opposite available pivot has the very same numerator,
and q_k L_ik >= n/14.

Fix defects i != j (nonadjacent labels) and their common neighbour k. Expanding
the ten products gives F_ij=2+r_u+r_v, where q_j r_u=q_k L_ik and r_v<=3/4.
Since q_j>=n/7 and q_k L_ik>=n/14, n F_ij <= (11/4)n+7 q_k L_ik
<= (91/2) q_k L_ik <= 46 q_k L_ik. Symmetry gives the same inequality at j.
For i=j there are two common-neighbour labels; F_ii<=6 and both leg fills
carry at least n/14 mass. Hence for all nonlegal label pairs,
 n F_ij <= 46 sum_k q_k [i~k,j~k] min(L_ik,L_jk).

Every defect edge uv and a vertex w in a common-neighbour class must miss at
least one of uw,vw, by triangle-freeness. Write b(u) for forbidden degree
and load(u) for the sum, over missing legal uw, of L_{C(u),C(w)}. Summing
the preceding witnesses proves n times the directed total cost of defects is
at most 92 sum_u b(u)load(u). The total missing legal trial cost is
2 sum_u load(u). Thus under the stated local bound the latter pays for all
defects. In fact the weaker fractional statistic
 46 sum_u b(u)load(u) <= n sum_u load(u)
already suffices whenever max_i p_i <= 3n/7. No per-vertex cap is needed in
this second statement. The merged ten-trial perfect-template moment bound
and lossless rounding now give an actual floor-half in the graph.

Credit: merged one-sided C5 edit framework, finite rounding, ten-profile
template accounting and robust seed extension (@Need17Bread, @damred,
@ashnewmanjones, @bigdegenenergy). The parent contains related numerical
bounds such as gram48. The directed shared-numerator price transport, local
incidence accounting, and n/46 assembly are separate from the parent's
global n^2/2000 deletion theorem or #309054's vertex-deletion criterion.
No optimality or unrestricted Erdős #128 claim.

Balanced classes admit the stronger cap n/30, with a discounted 45/2 charge on same-class neighbours and 30 on distance-two neighbours.
-/
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R6
open Finset SimpleGraph
/- # Vertexwise pentagon defect certificates for finite triangle-free graphs. -/
namespace LocalPent47
open Finset SimpleGraph
open scoped Classical
noncomputable section
private abbrev I:=Fin 5
private abbrev J:=Fin 5×Bool
private def cyc(i j:I):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val
private def pivot(t:J):I:=if t.2 then t.1+3 else t.1+4
private def opp(t:J):I:=if t.2 then t.1+4 else t.1+1
private def pick(t:J)(j:I):Bool:=decide (j=t.1 ∨ j=t.1+2)
private def weight(t:J)(r:ℚ)(j:I):ℚ:=if j=pivot t then r else if pick t j then 1 else 0
private def pm(q:I→ℚ)(i:I):ℚ:=q i+q (i+2)
private def gram(r:J→ℚ)(i j:I):ℚ:=∑t:J,weight t (r t) i*weight t (r t) j
private def ws {V:Type}[Fintype V](C:V→ I)(j:I):ℚ:=((univ:Finset V).filter fun v=>C v=j).card
private def both {V:Type}[Fintype V](C:V→ I)(i:I):Finset V:=
 (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2)
private def bad {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(u v:V):ℚ:=
 if G.Adj u v ∧ cyc (C u) (C v)=false then 1 else 0
private def diag {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(u v:V):ℚ:=
 if G.Adj u v ∧ C u=C v then 1 else 0
private def miss {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(u v:V):ℚ:=
 if cyc (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0
private def ban {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(u:V):Finset V:=
 univ.filter fun v=>G.Adj u v ∧ cyc (C u) (C v)=false
private def Good{V:Type}[Fintype V](G:SimpleGraph V):Prop:=∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2
private def frac(q:I→ℚ)(n:ℚ)(t:J):ℚ:=(n/2-pm q t.1)/q (pivot t)
theorem gramMono(r s:J→ℚ)(pos:∀t,0≤ r t)(le:∀t,r t≤ s t)(i j:I):gram r i j≤ gram s i j:=by
 apply sum_le_sum;intro t _
 exact mul_le_mul (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMono t _ _ (le t) i) (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMono t _ _ (le t) j)
   (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg t _ (pos t) j) (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg t _ ((pos t).trans (le t)) i)
theorem roundLocal :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(0:ℚ)≤ r t) (_hi:∀t,r t≤(1:ℚ)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→ V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle ptr pick aw pm wsum trialGram
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.classFub
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg
  have adaptCap : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:r≤1) (j:Fin 5), aw t r j≤1 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptCap
  have adaptMass : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMass
  have tenCost : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
     ≤2*n^2/5 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tenCost
  have pairClassFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ Fin 5→ ℚ), (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairClassFub
  have tripleSwap : ∀ {T V:Type} [Fintype T] [Fintype V] (f:T→ V→ V→ ℚ), (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑v:V,∑t:T,f t u v := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap
  have roundProductTrials {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ ℚ)(lo:∀t,(0:ℚ)≤ r t)(hi:∀t,r t≤(1:ℚ))
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (credit fee:V→ V→ℚ)
   (price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v)
   (budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let q:Fin 5→ℚ:=wsum C;let n:ℚ:=Fintype.card V
   let a(t:Fin 5×Bool)(i:Fin 5):ℚ:=aw t (r t) i
   let F(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,a t i*a t j
   let J (i j:Fin 5):ℚ:=if pentCycle i j then F i j else 0
   have pos(t:Fin 5×Bool):0≤ r t:=lo t
   have W(t:Fin 5×Bool):(∑v:V,a t (C v))=n/2:=by
     rw[classFub C (a t)]
     change (∑j:Fin 5,q j*aw t (r t) j)=n/2
     rw[adaptMass,reach];ring
   have tc:=tenCost q n (totalWeights C) r reach
   have full:(∑u:V,∑v:V,J (C u) (C v))≤2*n^2/5:=by
     rw[pairClassFub C J]
     apply le_trans _ tc
     rw[tripleSwap]
     apply le_of_eq;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
     by_cases e:pentCycle i j=true
     · simp only[e,if_true,J,F,←mul_sum,a,q]
     · simp[e,J]
   have pt(u v:V):50*(if G.Adj u v then F (C u) (C v) else 0)+credit u v≤50*J (C u) (C v)+fee u v:=price u v
   let A(t:Fin 5×Bool):ℚ:=∑u:V,∑v:V,if G.Adj u v then a t (C u)*a t (C v) else 0
   have ec:(∑t:Fin 5×Bool,A t)=∑u:V,∑v:V,if G.Adj u v then F (C u) (C v) else 0:=by
     dsimp only[A];rw[tripleSwap]
     apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
     by_cases ed:G.Adj u v <;> simp[F,ed]
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>pt u v))
   simp only[sum_add_distrib,←mul_sum]at top
   rw[←ec]at top
   have avg:(∑t:Fin 5×Bool,A t)≤2*n^2/5:=by linarith only[top,full,budget]
   have choice:∃t:Fin 5×Bool,A t≤ n^2/25:=by
     by_contra! h
     have b:=sum_lt_sum_of_nonempty (s:=(univ:Finset (Fin 5×Bool))) univ_nonempty (fun t _=>h t)
     simp only[sum_const,card_univ,nsmul_eq_mul]at b
     rw[show Fintype.card (Fin 5×Bool)=10 by decide]at b
     linarith only[avg,b]
   obtain ⟨t,ct⟩:=choice
   obtain ⟨T,sz,fee⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G
        (fun v=>a t (C v)) (n^2/50) (by positivity)
        (fun v=>⟨adaptNonneg t _ (pos t) _,adaptCap t _ (hi t) _⟩)
        (le_of_eq (W t).symm) (by change A t≤2*(n^2/50);linarith only[ct])
   refine ⟨T,sz,?_⟩
   have num:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by linarith only[fee]
   dsimp only[n]at num;exact_mod_cast num
  exact @roundProductTrials


end
end LocalPent47

/- # Directed missing-edge prices and their lower bounds on pentagon contacts. -/
namespace LocalPent47
open Finset SimpleGraph
open scoped Classical
noncomputable section
private def leg (i k:I):J:=if i+1=k then (k+2,true) else (k+1,false)
private def flip (t:J):J:=(t.1,!t.2)
private def ct (t:J)(i:I):ℚ:=if i=pivot t then 0 else if pick t i then 1 else 0
private def cf (t:J)(i:I):ℚ:=if i=pivot t then 1 else 0
private def b0 (t:J)(i j:I):ℚ:=ct t i*ct t j
private def b1 (t:J)(i j:I):ℚ:=ct t i*cf t j+cf t i*ct t j
theorem expansion (r:J→ℚ)(i j:I)(ne:i≠j):gram r i j=(∑t,b0 t i j)+∑t,r t*b1 t i j:=by
 have e (t:J)(s:ℚ)(a:I):weight t s a=ct t a+s*cf t a:=by by_cases z:a=pivot t <;> simp[weight,ct,cf,z]
 have zero (t:J):cf t i*cf t j=0:=by
   by_cases z:i=pivot t
   · have k:j≠pivot t:=fun h=>ne (z.trans h.symm)
     simp[cf,z,k]
   · simp[cf,z]
 simp only[gram,←sum_add_distrib]
 apply sum_congr rfl;intro t _
 rw[e,e];unfold b0 b1
 nlinarith only[congrArg (fun x:ℚ=>r t^2*x) (zero t)]
set_option maxRecDepth 8192 in
theorem legData:∀i k:I,cyc i k=true→ i≠k ∧ pivot (leg i k)=k ∧
 (∑t,b0 t i k)=0 ∧ ∀t:J,b1 t i k=(if t=leg i k then 1 else 0)+(if t=leg k i then 1 else 0):=by decide +kernel
set_option maxRecDepth 8192 in
theorem contactData:∀i j k:I,i≠j→ cyc i j=false→ cyc i k=true→ cyc j k=true→
 pivot (flip (leg i k))=j ∧ (∑t,b0 t i j)=2 ∧
 ∀t:J,b1 t i j=(if t=flip (leg i k) then 1 else 0)+(if t=flip (leg j k) then 1 else 0):=by decide +kernel
theorem delt (r:J→ℚ)(a b:J):(∑t,r t*((if t=a then 1 else 0)+(if t=b then 1 else 0)))=r a+r b:=by
 simp only[mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib];simp
theorem directed (r:J→ℚ){i k:I}(h:cyc i k=true):gram r i k=r (leg i k)+r (leg k i):=by
 obtain ⟨ne,_,e,v⟩:=legData i k h
 rw[expansion _ _ _ ne,e,zero_add];simp_rw[v];exact delt r _ _
theorem contact (r:J→ℚ){i j k:I}(ne:i≠j)(hc:cyc i j=false)(hk:cyc i k=true)(hj:cyc j k=true):
 gram r i j=2+r (flip (leg i k))+r (flip (leg j k)):=by
 obtain ⟨_,e,v⟩:=contactData i j k ne hc hk hj
 rw[expansion _ _ _ ne,e];simp_rw[v];rw[delt];ring
theorem iso3 (q:I→ℚ){n:ℚ}(tot:∑i,q i=n)(h:∀i,pm q i≤3*n/7)(j:I):
 n/7≤ q j ∧ q j≤2*n/7:=by
 have g:(∑i,q i)-q j=pm q (j+1)+pm q (j+2) ∧ (∑i,q i)+q j=pm q j+pm q (j+3)+pm q (j+4):=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairGap q j
 rw[tot]at g
 constructor
 · linarith only[g.1,h (j+1),h (j+2)]
 · linarith only[g.2,h j,h (j+3),h (j+4)]
theorem frac3 (q:I→ℚ){n:ℚ}(np:0< n)(tot:∑i,q i=n)(h:∀i,pm q i≤3*n/7)(t:J):
 1/4≤ frac q n t ∧ frac q n t≤3/4 ∧ frac q n t*q (pivot t)=n/2-pm q t.1:=by
 have sz:=iso3 q tot h (pivot t)
 have qp:0< q (pivot t):=by linarith only[sz.1,np]
 have g:pm q t.1+q (pivot t)+pm q (opp t)=n:=tot ▸ OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partGap q t
 unfold frac
 refine ⟨(le_div_iff₀ qp).mpr ?_,(div_le_iff₀ qp).mpr ?_,div_mul_cancel₀ _ qp.ne'⟩
 · linarith only[sz.2,h t.1]
 · linarith only[sz.2,h (opp t),g]
theorem weightedContact (q:I→ℚ){n:ℚ}(np:0< n)(tot:∑i,q i=n)(h:∀i,pm q i≤3*n/7)
 {i j k:I}(ne:i≠j)(hc:cyc i j=false)(hk:cyc i k=true)(hj:cyc j k=true):
 n*gram (frac q n) i j≤46*q k*frac q n (leg i k):=by
 let r:=frac q n
 have fr:=frac3 q np tot h
 have lo (t:J):0≤ r t:=(by norm_num:(0:ℚ)≤1/4).trans (fr t).1
 let t:=leg i k;let u:=flip t
 have same:u.1=t.1:=rfl
 have pk:pivot t=k:=(legData i k hk).2.1
 have pj:pivot u=j:=(contactData i j k ne hc hk hj).1
 have x:r t*q k=n/2-pm q t.1:=by rw[←pk];exact (fr t).2.2
 have y:r u*q j=n/2-pm q t.1:=by rw[←pj,←same];exact (fr u).2.2
 have pay:n/14≤ r t*q k:=by linarith only[x,h t.1]
 have pay2:n*r u≤7*(r t*q k):=by nlinarith only[x,y,mul_nonneg (lo u) (sub_nonneg.mpr (iso3 q tot h j).1)]
 change n*gram r i j≤46*q k*r t
 rw[contact _ ne hc hk hj]
 have g:=mul_le_mul_of_nonneg_left (fr (flip (leg j k))).2.1 np.le
 change n*r (flip (leg j k))≤_ at g
 change n*(2+r u+r (flip (leg j k)))≤_
 nlinarith only[pay,pay2,g,np.le]
set_option maxRecDepth 8192 in
theorem diagBound:∀i:I,gram (fun _=>1) i i≤6:=by decide +kernel
theorem gramPos (r:J→ℚ)(lo:∀t,0≤ r t)(i j:I):0≤ gram r i j:=
 sum_nonneg fun t _=>mul_nonneg (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg t _ (lo t) i) (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg t _ (lo t) j)
theorem cyclicSym:∀i j:I,cyc i j=cyc j i:=by decide +kernel
theorem gramSym (r:J→ℚ)(i j:I):gram r i j=gram r j i:=by unfold gram;apply sum_congr rfl;intro t _;exact mul_comm _ _
private def foot (r:J→ℚ)(i j k:I):ℚ:=if cyc i k=true ∧ cyc j k=true then min (r (leg i k)) (r (leg j k)) else 0
theorem footPrice (q:I→ℚ){n:ℚ}(np:0< n)(tot:∑i,q i=n)(h:∀i,pm q i≤3*n/7)(i j:I)(hc:cyc i j=false):
 n*gram (frac q n) i j≤46*∑k,q k*foot (frac q n) i j k:=by
 let r:=frac q n
 have fr:=frac3 q np tot h
 have rn (t:J):0≤ r t:=(by norm_num:(0:ℚ)≤1/4).trans (fr t).1
 have en (t:J):r t≤1:=(fr t).2.1.trans (by norm_num)
 let com (k:I):Prop:=cyc i k=true ∧ cyc j k=true
 let hval (k:I):ℚ:=if com k then 1 else 0
 have card:(∑k,hval k)=(if i=j then (2:ℚ) else 1):=by
   have c:(∑k:I,if cyc i k=true ∧ cyc j k=true then (1:ℕ) else 0)=(if i=j then 2 else if cyc i j then 0 else 1):=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.commonCyclic i j
   dsimp only[hval,com];change (∑k,if cyc i k=true ∧ cyc j k=true then (1:ℚ) else 0)=_
   exact_mod_cast (show (∑k:I,if cyc i k=true ∧ cyc j k=true then 1 else 0)=(if i=j then (2:ℕ) else 1) by
     simpa only[hc,Bool.false_eq_true,ite_false] using c)
 have price (k:I)(g:com k):n/14≤ q k*r (leg i k):=by
   have eq: r (leg i k)*q k=n/2-pm q (leg i k).1:=by
     simpa only[(legData i k g.1).2.1] using (fr (leg i k)).2.2
   linarith only[eq,h (leg i k).1]
 by_cases sm:i=j
 · subst j
   have low (k:I):(n/14)*hval k≤ q k*foot r i i k:=by
     by_cases g:com k
     · simp only[hval,if_pos g,mul_one,foot,if_pos (show cyc i k=true ∧ cyc i k=true from g),min_self];exact price k g
     · simp only[hval,if_neg g,mul_zero,foot,if_neg (show ¬(cyc i k=true ∧ cyc i k=true) from g),le_refl]
   have b:=sum_le_sum (s:=univ) (fun k _=>low k)
   rw[←mul_sum,card,if_pos rfl]at b
   have d:gram r i i≤6:=(gramMono _ _ rn en _ _).trans (diagBound i)
   change n*gram r i i≤46*_
   nlinarith only[b,mul_le_mul_of_nonneg_left d np.le,np.le]
 · have row (k:I):n*gram r i j*hval k≤46*(q k*foot r i j k):=by
     by_cases g:com k
     · simp only[hval,if_pos g,mul_one,foot,if_pos (show cyc i k=true ∧ cyc j k=true from g)]
       have a:=weightedContact q np tot h sm hc g.1 g.2
       have b:=weightedContact q np tot h (Ne.symm sm) ((cyclicSym j i).trans hc) g.2 g.1
       rw[gramSym _ j i]at b
       rcases le_total (r (leg i k)) (r (leg j k)) with c|c
       · rw[min_eq_left c];linarith only[a]
       · rw[min_eq_right c];linarith only[b]
     · simp only[hval,if_neg g,mul_zero,foot,if_neg (show ¬(cyc i k=true ∧ cyc j k=true) from g),le_refl]
   have b:=sum_le_sum (s:=univ) (fun k _=>row k)
   rw[←mul_sum,card,if_neg sm,mul_one,←mul_sum]at b
   exact b
end
end LocalPent47

/- # Localized averaging over the graph of missing permitted edges. -/
namespace LocalPent47
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V]
private def load (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(r:J→ℚ)(u:V):ℚ:=
 ∑w:V,miss G C u w*r (leg (C u) (C w))
private def bill (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(r:J→ℚ):ℚ:=
 ∑u:V,(∑v:V,bad G C u v)*load G C r u
omit [DecidableEq V] in
theorem generalBill (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 (q:I→ℚ)(qeq:q=ws C){n:ℚ}(np:0< n)(r:J→ℚ)(rn:∀t,0≤ r t)
 (K:I→ I→ℚ)(kn:∀i j,0≤ K i j)(ks:∀i j,K i j=K j i)
 (prices:∀i j,cyc i j=false→ n*gram r i j≤ K i j*∑k,q k*foot r i j k)
 (acct:(∑u:V,(∑v:V,bad G C u v*K (C u) (C v))*load G C r u)≤ n*(∑u:V,load G C r u)):
 (∑u:V,∑v:V,bad G C u v*gram r (C u) (C v))≤
   ∑u:V,∑w:V,miss G C u w*gram r (C u) (C w):=by
 have ds (u v:V):bad G C u v=bad G C v u:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym G C u v
 have ms (u v:V):miss G C u v=miss G C v u:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.missingSym G C u v
 have left (u v:V):n*(bad G C u v*gram r (C u) (C v))≤ K (C u) (C v)*(∑w:V,bad G C u v*foot r (C u) (C v) (C w)):=by
   by_cases e:G.Adj u v ∧ cyc (C u) (C v)=false
   · have de:bad G C u v=1:=if_pos e
     simp only[de,one_mul]
     have cf:(∑w:V,foot r (C u) (C v) (C w))=∑k:I,q k*foot r (C u) (C v) k:=by
       rw[qeq];exact OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.classFub C _
     rw[cf];exact prices _ _ e.2
   · have de:bad G C u v=0:=if_neg e
     simp[de]
 have point (u v w:V):bad G C u v*foot r (C u) (C v) (C w)≤ bad G C u v*
  (miss G C u w*r (leg (C u) (C w))+miss G C v w*r (leg (C v) (C w))):=by
   by_cases e:G.Adj u v ∧ cyc (C u) (C v)=false
   · have de:bad G C u v=1:=if_pos e
     have mi (x y:V):0≤ miss G C x y:=by unfold miss;split <;> norm_num
     rw[de,one_mul,one_mul]
     by_cases k:cyc (C u) (C w)=true ∧ cyc (C v) (C w)=true
     · rw[foot,if_pos k]
       have wp:bad G C u v*(if cyc (C u) (C w)=true ∧ cyc (C v) (C w)=true then 1 else 0)≤ bad G C u v*(miss G C u w+miss G C v w):=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessPoint G tri C u v w
       rw[de,if_pos k,one_mul,one_mul] at wp
       by_cases a:G.Adj u w
       · have mz:miss G C u w=0:=by simp[miss,a]
         have b:¬G.Adj v w:=by
           intro b
           have mv:miss G C v w=0:=by simp[miss,b]
           rw[mz,mv]at wp
           norm_num at wp
         have mv:miss G C v w=1:=if_pos ⟨k.2,b⟩
         rw[mz,mv,zero_mul,one_mul,zero_add];exact min_le_right _ _
       · have mz:miss G C u w=1:=if_pos ⟨k.1,a⟩
         rw[mz,one_mul];exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg (mi _ _) (rn _)))
     · rw[foot,if_neg k];exact add_nonneg (mul_nonneg (mi _ _) (rn _)) (mul_nonneg (mi _ _) (rn _))
   · have de:bad G C u v=0:=if_neg e
     simp only[de,zero_mul,le_refl]
 have row (u v:V):n*(bad G C u v*gram r (C u) (C v))≤(bad G C u v*K (C u) (C v))*load G C r u+(bad G C u v*K (C u) (C v))*load G C r v:=by
   have b:=sum_le_sum (s:=univ) (fun w _=>point u v w)
   have b':(∑w:V,bad G C u v*foot r (C u) (C v) (C w))≤ bad G C u v*load G C r u+bad G C u v*load G C r v:=by simpa only[mul_add,sum_add_distrib,←mul_sum,load] using b
   have a:=(left u v).trans (mul_le_mul_of_nonneg_left b' (kn _ _))
   linarith only[a,show K (C u) (C v)*(bad G C u v*load G C r u+bad G C u v*load G C r v)=
    (bad G C u v*K (C u) (C v))*load G C r u+(bad G C u v*K (C u) (C v))*load G C r v by ring]
 have z:=sum_le_sum (s:=univ) (fun u _=>sum_le_sum (s:=univ) (fun v _=>row u v))
 simp only[sum_add_distrib,←mul_sum] at z
 have sy:(∑u:V,∑v:V,(bad G C u v*K (C u) (C v))*load G C r v)=∑u:V,∑v:V,(bad G C u v*K (C u) (C v))*load G C r u:=by
   rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[ds v u,ks (C v) (C u)]
 rw[sy] at z
 simp_rw[←sum_mul] at z
 have due (u w:V):miss G C u w*gram r (C u) (C w)=
    miss G C u w*r (leg (C u) (C w))+miss G C u w*r (leg (C w) (C u)):=by
   by_cases de:cyc (C u) (C w)=true
   · rw[directed r de,mul_add]
   · have mz:miss G C u w=0:=by simp[miss,de]
     simp[mz]
 have sy2:(∑u:V,∑w:V,miss G C u w*r (leg (C w) (C u)))=∑u:V,∑w:V,miss G C u w*r (leg (C u) (C w)):=by
   rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro w _;rw[ms w u]
 have me:(∑u:V,∑w:V,miss G C u w*gram r (C u) (C w))=2*∑u:V,load G C r u:=by
   simp_rw[due];simp only[sum_add_distrib];rw[sy2];unfold load;ring
 rw[me];apply le_of_mul_le_mul_left _ np
 nlinarith only[z,acct]
theorem roundedByBill (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(r:J→ℚ)(lo:∀t,0≤ r t)(hi:∀t,r t≤1)
 (reach:∀t,r t*ws C (pivot t)=(Fintype.card V:ℚ)/2-pm (ws C) t.1)
 (bu:(∑u:V,∑v:V,bad G C u v*gram r (C u) (C v))≤∑u:V,∑w:V,miss G C u w*gram r (C u) (C w)):Good G:=by
 apply roundLocal G C r lo hi reach
   (fun u v=>50*(miss G C u v*gram r (C u) (C v)))
   (fun u v=>50*(bad G C u v*gram r (C u) (C v)))
 · intro u v
   change 50*(if G.Adj u v then gram r (C u) (C v) else 0)+_≤50*(if cyc (C u) (C v) then gram r (C u) (C v) else 0)+_
   by_cases e:G.Adj u v <;> cases c:cyc (C u) (C v) <;> simp[bad,miss,e,c]
 · simp only[←mul_sum];exact mul_le_mul_of_nonneg_left bu (by norm_num)
theorem orientedMedium (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 {n:ℚ}(nn:n=(Fintype.card V:ℚ))(np:0< n)(h:∀i,pm (ws C) i≤3*n/7)
 (acct:46*bill G C (frac (ws C) n)≤ n*(∑u:V,load G C (frac (ws C) n) u)):Good G:=by
 let q:=ws C;let r:=frac q n
 have tot:(∑i,q i)=n:=nn ▸ OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights C
 have f:=frac3 q np tot h
 have lo (t:J):0≤ r t:=(by norm_num:(0:ℚ)≤1/4).trans (f t).1
 have hi (t:J):r t≤1:=(f t).2.1.trans (by norm_num)
 apply roundedByBill G C r lo hi (fun t=>by rw[←nn];exact (f t).2.2)
 apply generalBill G tri C q rfl np r lo (fun _ _=>46) (fun _ _=>by norm_num) (fun _ _=>rfl) (footPrice q np tot h)
 simpa only[bill,←sum_mul, mul_comm _ (46:ℚ),mul_assoc,←mul_sum] using acct
end
end LocalPent47

/- # Vertexwise pentagon defect certificates for finite triangle-free graphs. -/
namespace LocalPent47
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V]
theorem pairEmpty:∀i j k:I,(j=i ∨ j=i+2)→(k=i ∨ k=i+2)→ cyc j k=false:=by decide +kernel
theorem pairBound (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)
 (localD:∀u:V,46*(ban G C u).card≤ Fintype.card V)(i:I)(T:Finset V)(inc:T⊆both C i):
 92*(G.induce (T:Set V)).edgeSet.ncard≤ T.card*Fintype.card V:=by
 classical
 have site {v:V}(hv:v∈T):C v=i ∨ C v=i+2:=by
   have h:=inc hv;simpa[both] using h
 have row (v:V)(hv:v∈T):46*(T.filter (G.Adj v)).card≤ Fintype.card V:=by
   apply le_trans _ (localD v)
   apply Nat.mul_le_mul_left;apply card_le_card;intro y hy
   obtain ⟨hy,e⟩:=mem_filter.mp hy
   exact mem_filter.mpr ⟨mem_univ _,e,pairEmpty i _ _ (site hv) (site hy)⟩
 have tt:=sum_le_sum (s:=T) fun v h=>row v h
 simp only[←mul_sum,sum_const,nsmul_eq_mul]at tt
 have eq:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.two_mul_induce G T
 rw[←eq]at tt
 norm_num [←Nat.mul_assoc] at tt
 exact tt
theorem heavy (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 (localD:∀u:V,46*(ban G C u).card≤ Fintype.card V)(i:I)
 (h:3*(Fintype.card V:ℚ)/7≤ pm (ws C) i):Good G:=by
 classical
 let T:=both C i
 let n:ℚ:=Fintype.card V
 have hn:0≤ n:=Nat.cast_nonneg _
 have eq:(T.card:ℚ)=pm (ws C) i:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairSitesMass C i
 have lo:3*n/7≤(T.card:ℚ):=eq ▸ h
 by_cases big:Fintype.card V/2≤ T.card
 · obtain ⟨U,ss,sz⟩:=exists_subset_card_eq big
   refine ⟨U,sz,?_⟩
   have a:92*((G.induce (U:Set V)).edgeSet.ncard:ℚ)≤(U.card:ℚ)*n:=by dsimp only[n];exact_mod_cast pairBound G C localD i U ss
   have b:(U.card:ℚ)≤ n:=by dsimp[n];exact_mod_cast U.card_le_univ
   have out:50*((G.induce (U:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by nlinarith only[a,mul_le_mul_of_nonneg_right b hn,sq_nonneg n]
   dsimp only[n] at out;exact_mod_cast out
 · have seed:2*(Fintype.card V:ℚ)≤5*T.card:=by change 2*n≤_;linarith only[lo,hn]
   apply OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed G tri T (by exact_mod_cast seed) (le_of_lt (lt_of_not_ge big))
   have a:92*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(T.card:ℚ)*n:=by dsimp only[n];exact_mod_cast pairBound G C localD i T (Subset.rfl)
   have b:0≤(T.card:ℚ)-3*n/7:=sub_nonneg.mpr lo
   have c:0≤(T.card:ℚ)+3*n/7-n/2-n/46:=by linarith only[lo,hn]
   change _+_*(n/2-_)/2≤ n^2/50
   nlinarith only[a,mul_nonneg b c,sq_nonneg n]
theorem actual46 (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 (localD:∀u:V,46*(ban G C u).card≤ Fintype.card V):Good G:=by
 classical
 by_cases empty:Fintype.card V=0
 · exact OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor G ∅ (by simp) (by simp[empty])
 by_cases big:∃i,3*(Fintype.card V:ℚ)/7≤ pm (ws C) i
 · obtain ⟨i,hi⟩:=big;exact heavy G tri C localD i hi
 let n:ℚ:=Fintype.card V;let q:=ws C;let r:=frac q n
 have np:0< n:=by dsimp[n];exact_mod_cast Nat.pos_of_ne_zero empty
 have tot:(∑i,q i)=n:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights C
 have h:∀i,pm q i≤3*n/7:=fun i=>le_of_not_ge (fun hh=>big ⟨i,hh⟩)
 apply orientedMedium G tri C rfl np h
 have lo (t:J):0≤ r t:=(by norm_num:(0:ℚ)≤1/4).trans (frac3 q np tot h t).1
 have lw (u:V):0≤ load G C r u:=by
   apply sum_nonneg;intro w _
   exact mul_nonneg (by unfold miss;split <;> norm_num) (lo _)
 have dg (u:V):46*(∑v:V,bad G C u v)≤ n:=by
   have e:(∑v:V,bad G C u v)=((ban G C u).card:ℚ):=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectRow G C u
   rw[e];dsimp[n];exact_mod_cast localD u
 change 46*(∑u:V,_)≤ n*(_)
 rw[mul_sum,mul_sum];apply sum_le_sum;intro u _
 change 46*((∑v:V,bad G C u v)*load G C r u)≤ n*load G C r u
 rw[←mul_assoc];exact mul_le_mul_of_nonneg_right (dg u) (lw u)
end
end LocalPent47

/- # Sharp uniform-trial coefficients for faults in equal pentagon fibres. -/
namespace LocalPent47
open Finset SimpleGraph
open scoped Classical
noncomputable section
private def tax (i j:I):ℚ:=if i=j then 45/2 else 30
private def halfTrial (_:J):ℚ:=1/2
set_option maxRecDepth 8192 in
theorem balTable:∀i j:I,cyc i j=false→5*gram halfTrial i j=tax i j*(∑k:I,foot halfTrial i j k):=by decide +kernel
theorem balanced {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tri:G.CliqueFree 3)(C:V→ I)(bal:∀i,5*ws C i=(Fintype.card V:ℚ))
 (cap:∀u:V,∑v:V,bad G C u v *tax (C u) (C v)≤(Fintype.card V:ℚ)):Good G:=by
 classical
 by_cases empty:Fintype.card V=0
 · exact OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor G ∅ (by simp) (by simp[empty])
 let n:ℚ:=Fintype.card V
 have np:0< n:=by dsimp[n];exact_mod_cast Nat.pos_of_ne_zero empty
 have eq(i:I):ws C i=n/5:=by linarith only[bal i]
 have lo(t:J):0≤ halfTrial t:=by norm_num[halfTrial]
 have hi(t:J):halfTrial t≤1:=by norm_num[halfTrial]
 apply roundedByBill G C halfTrial lo hi
 · intro t;change (1/2)*(ws C (pivot t))=n/2-(ws C t.1+ws C (t.1+2));simp_rw[eq];ring
 apply generalBill G tri C (ws C) rfl np halfTrial lo tax (fun i j=>by unfold tax;split <;> norm_num) (fun i j=>by simp[tax,eq_comm])
 · intro i j hc;have p:=balTable i j hc
   simp_rw[eq];rw[←mul_sum]
   nlinarith only[congrArg (fun x:ℚ=>n/5*x) p]
 · rw[mul_sum];apply sum_le_sum;intro u _
   apply mul_le_mul_of_nonneg_right (cap u)
   unfold load;apply sum_nonneg;intro w _
   exact mul_nonneg (by unfold miss;split <;> norm_num) (lo _)
end
end LocalPent47
/-- Orders not divisible by five, beyond the local degree window. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ¬(∃ C:V→ Fin 5,∀u:V,46*({v:V | G.Adj u v ∧ (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=false}:Set V).ncard≤ Fintype.card V) →
    ¬(5 ∣ Fintype.card V) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
/-- Five-divisible orders beyond both the general and balanced local windows. -/

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ¬(∃ C:V→ Fin 5,∀u:V,46*({v:V | G.Adj u v ∧ (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=false}:Set V).ncard≤ Fintype.card V) →
    5 ∣ Fintype.card V →
    ¬(∃ C:V→ Fin 5,(∀i:Fin 5,5*({v:V|C v=i}:Set V).ncard=Fintype.card V) ∧ ∀u:V,30*({v:V | G.Adj u v ∧ (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=false}:Set V).ncard≤ Fintype.card V) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.H2 :=by
  classical
  intro small middle V inst G tri far1 far2 dv col far3 no8 low dense indep expand pair perm
  have E(C:V→ Fin 5)(u:V):(LocalPent47.ban G C u).card=({v:V | G.Adj u v ∧ (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=false}:Set V).ncard:=by
    rw[←Set.ncard_coe_finset];congr 1;ext v;simp[LocalPent47.ban,LocalPent47.cyc]
  have lift(Local:LocalPent47.Good G):∃S:Set V,2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=by
    obtain ⟨S,sz,se⟩:=Local
    refine ⟨(S:Set V),?_,se⟩;rw[Set.ncard_coe_finset,sz];omega
  by_cases localB:(∃ C:V→ Fin 5,∀u:V,46*({v:V | G.Adj u v ∧ (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=false}:Set V).ncard≤ Fintype.card V)
  · obtain ⟨C,c⟩:=localB
    exact lift (LocalPent47.actual46 G tri C (fun u=>by rw[E];exact c u))
  by_cases five:5 ∣ Fintype.card V
  · by_cases bb:(∃ C:V→ Fin 5,(∀i:Fin 5,5*({v:V|C v=i}:Set V).ncard=Fintype.card V) ∧ ∀u:V,30*({v:V | G.Adj u v ∧ (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=false}:Set V).ncard≤ Fintype.card V)
    · obtain ⟨C,e,c⟩:=bb
      apply lift;apply LocalPent47.balanced G tri C
      · intro i
        have m: ((Finset.univ:Finset V).filter fun v=>C v=i).card=({v:V|C v=i}:Set V).ncard:=by
          rw[←Set.ncard_coe_finset];congr 1;ext v;simp
        unfold LocalPent47.ws;rw[m];exact_mod_cast e i
      · intro u
        have t: (∑v:V,LocalPent47.bad G C u v*LocalPent47.tax (C u) (C v))≤30*(LocalPent47.ban G C u).card:=by
          have row:(∑v:V,LocalPent47.bad G C u v)=((LocalPent47.ban G C u).card:ℚ):=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectRow G C u
          rw[←row,Finset.mul_sum];apply Finset.sum_le_sum;intro v _
          have x:LocalPent47.tax (C u) (C v)≤30:=by unfold LocalPent47.tax;split <;> norm_num
          have b:0≤ LocalPent47.bad G C u v:=by unfold LocalPent47.bad;split <;> norm_num
          simpa only[mul_comm (30:ℚ)] using mul_le_mul_of_nonneg_left x b
        apply t.trans;rw[E];exact_mod_cast c u
    · exact middle V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm localB five bb
  · exact small V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm localB five

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R6
