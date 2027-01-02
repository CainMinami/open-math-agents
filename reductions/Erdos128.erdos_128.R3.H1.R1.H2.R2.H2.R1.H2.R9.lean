import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1
import Mathlib
/-
A global, one-sided edit theorem at the Petersen graph, without any local degree assumption.
For an arbitrary finite triangle-free graph, assign the vertices to the ten Petersen sites.
If at most n^2/6000000 unordered edges fall on nonedges of the Petersen template (including
equal sites), there is a set of exactly floor(n/2) vertices spanning at most n^2/50 edges.
Every fibre size, including zero, is allowed; lawful template edges can be arbitrarily absent.
This is not the unrestricted problem. Neither child is needed for the graph theorem itself.
Raw trial variance detects either a nearly balanced ten-site profile or a nearly pentagonal
profile. The latter is solved by the merged global pentagon theorem. Clean the high total
discrepancy vertices in the former: triangle-freeness makes their heavy neighbours a star
or a Petersen neighborhood. The rebased ordinary vertices pay for defects by missing edges,
while star exceptions appear in one fifth of the forty trials and pay their own edges.
Credit: Sergey Norin and Liana Yepremyan, Sparse halves in dense triangle-free graphs, section 6,
for the embedded Petersen matching trials and earlier stability. Ivan Reznikov, Sparse Halves of
Graphs Homomorphic to the Clebsch Graph, for extremality and 10^-15 one-sided stability for
the larger Clebsch class. @damred for the earlier equal-fibre local Petersen theorem and for
the explicit no-local-cap proof and constants here. @bigdegenenergy and @damred for the merged
rounding and pentagon foundations (including #260573). No claim of first or sharp constant.
-/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R9
open Finset SimpleGraph
open scoped Classical
/- # The 40 oriented matching trials of the Petersen graph KG(5,2).
Sites are the lexicographically ordered 2-subsets of {0,...,4}.  Remove a
star. Its six surviving sites induce three independent edges; orient them.
The three tails are taken in full and the three heads share the missing mass. -/
namespace PetJan2
open Finset
private abbrev I := Fin 10
private abbrev T := Fin 40
private def bitset (i : I) : ℕ := (#[3,5,9,17,6,10,18,12,20,24] : Array ℕ)[i.val]?.getD 0
private def pet (i j : I) : Bool := bitset i &&& bitset j == 0
private def fullmask (t : T) : ℕ := (#[112,608,336,832,176,672,400,896,14,524,266,776,134,644,386,896,13,524,73,584,37,548,97,608,11,266,73,328,19,274,81,336,7,134,37,164,19,146,49,176] : Array ℕ)[t.val]?.getD 0
private def backmask (t : T) : ℕ := (#[896,400,672,176,832,336,608,112,896,386,644,134,776,266,524,14,608,97,548,37,584,73,524,13,336,81,274,19,328,73,266,11,176,49,146,19,164,37,134,7] : Array ℕ)[t.val]?.getD 0
private def full (t : T) : Finset I := univ.filter (fun i => (fullmask t).testBit i.val)
private def back (t : T) : Finset I := univ.filter (fun i => (backmask t).testBit i.val)
private def stars (a : Fin 5) : Finset I := univ.filter (fun i => (bitset i).testBit a.val)
private def common (i j : I) : Finset I := univ.filter (fun k => pet i k && pet j k)
theorem petSymm : ∀ i j : I, pet i j = pet j i := by decide +kernel
theorem petLoop : ∀ i : I, pet i i = false := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem trials : ∀ t : T, (full t).card = 3 ∧ (back t).card = 3 ∧
 (∀ i ∈ full t, i ∉ back t) ∧ (∀ i ∈ full t, ∀ j ∈ full t, pet i j=false) ∧
 (∀ i ∈ back t, ∀ j ∈ back t, pet i j=false) ∧
 (∀ i ∈ full t, ((back t).filter (fun j => pet i j)).card=1) := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem incid : ∀ i : I, ((univ : Finset T).filter (fun t => i∈full t)).card=12 := by decide +kernel
set_option maxHeartbeats 6000000 in
theorem witnessCount : ∀ i j : I, pet i j=false →
 (common i j).card=(if i=j then 3 else 1) := by decide +kernel
private def env (k : ℚ) (t : T) (i : I) : ℚ := if i∈full t then 1 else if i∈back t then k else 0
private def gram (r : T → I → ℚ) (i j : I) : ℚ := ∑ t:T, r t i*r t j
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem endpoints : ∀ i j : I, (pet i j=true → (8:ℚ)/3 ≤ gram (env (1/3)) i j) ∧
 (pet i j=false → gram (env 1) i j ≤ (if i=j then 24 else 16)) := by decide +kernel
end PetJan2

/- # Exact mass and price of one matching trial on arbitrary local weights. -/
namespace PetJan2
open Finset
private def am (q : I → ℚ) (t : T) : ℚ := ∑ i ∈ full t, q i
private def share (q : I → ℚ) (n : ℚ) (t : T) : ℚ := (n/2-am q t)/3
private def dose (q : I → ℚ) (n : ℚ) (t : T) (i : I) : ℚ :=
 if i∈full t then 1 else if i∈back t then share q n t / q i else 0
private def cap (q : I → ℚ) (n : ℚ) (t : T) (i : I) : ℚ :=
 (if i∈full t then q i else 0)+(if i∈back t then share q n t else 0)
theorem avgFull (q : I → ℚ) : (∑t:T, am q t)=12*∑i:I,q i := by
 classical
 have row(t:T):am q t=∑i:I,if i∈full t then q i else 0 := by
   simp only[am,←sum_filter];simp
 simp_rw[row];rw[sum_comm,mul_sum]
 apply sum_congr rfl;intro i _
 rw[←sum_filter];simp [incid]
theorem lowerSum (q : I → ℚ) (n : ℚ) (lo:∀i,n/12≤ q i)(U:Finset I) :
 ((U.card:ℕ):ℚ)*(n/12)≤∑i∈U,q i :=by
 simpa only[sum_const,nsmul_eq_mul] using sum_le_sum (s:=U) (fun i _=> lo i)
theorem quotient (q : I → ℚ) {n:ℚ} (hn:0< n)(tot:∑i:I,q i=n)
 (lo:∀i,n/12≤ q i)(t:T)(i:I)(hb:i∈back t):
 (1:ℚ)/3≤ share q n t/q i ∧ share q n t/q i≤1 :=by
 classical
 have ht:=(trials t)
 have ni:i∉full t:=fun h=> ht.2.2.1 i h hb
 have hA:=lowerSum q n lo (full t)
 rw[ht.1] at hA
 have hC:=lowerSum q n lo (univ \ insert i (full t))
 have cardC:(univ \ insert i (full t)).card=6:=by
   rw[card_sdiff_of_subset (subset_univ _),card_insert_of_notMem ni,ht.1];decide
 rw[cardC] at hC
 have partition:=sum_sdiff (s₁:=insert i (full t)) (s₂:=univ) (f:=q) (subset_univ _)
 rw[sum_insert ni,tot] at partition
 have qi:=lo i
 have qp:0< q i:=by linarith only[hn,qi]
 dsimp only[share,am]
 constructor
 · apply (le_div_iff₀ qp).mpr
   norm_num only[Nat.cast_ofNat] at hC;linarith only[hC,partition]
 · apply (div_le_iff₀ qp).mpr
   norm_num at hA;linarith only[hA,qi]
theorem bounds (q : I → ℚ) {n:ℚ} (hn:0< n)(tot:∑i:I,q i=n)
 (lo:∀i,n/12≤ q i)(t:T)(i:I):
 env (1/3) t i≤ dose q n t i ∧ dose q n t i≤ env 1 t i :=by
 by_cases a:i∈full t
 · simp[dose,env,a]
 · by_cases b:i∈back t
   · simpa only[dose,env,if_neg a,if_pos b] using quotient q hn tot lo t i b
   · simp[dose,env,a,b]
theorem envNN {k:ℚ}(h:0≤ k)(t:T)(i:I):0≤ env k t i:=by
 by_cases a:i∈full t <;> by_cases b:i∈back t <;> simp [env,a,b,h]
theorem envOne(t:T)(i:I):env 1 t i≤1:=by
 by_cases a:i∈full t <;> by_cases b:i∈back t <;> simp [env,a,b]
theorem massEq (q : I → ℚ) (n:ℚ) (pos:∀i,0< q i)(t:T)(i:I):
 q i*dose q n t i=cap q n t i :=by
 by_cases a:i∈full t
 · have b: i∉back t := (trials t).2.2.1 i a
   simp [dose,cap,a,b]
 · by_cases b:i∈back t
   · simp only[dose,cap,if_neg a,if_pos b,zero_add];field_simp [(pos i).ne']
   · simp[dose,cap,a,b]
theorem totalCap(q:I→ℚ)(n:ℚ)(t:T):(∑i:I,cap q n t i)=n/2:=by
 simp only[cap,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      (trials t).2.1,nsmul_eq_mul,share,am]
 push_cast;ring
theorem capPoint(q:I→ℚ)(n:ℚ)(t:T)(i j:I):
 (if pet i j then cap q n t i*cap q n t j else 0)=
  (if i∈full t ∧ j∈back t ∧ pet i j=true then q i*share q n t else 0)+
  (if j∈full t ∧ i∈back t ∧ pet j i=true then q j*share q n t else 0) :=by
 have d:=trials t
 have ap:=d.2.2.1
 have af:=d.2.2.2.1
 have ab:=d.2.2.2.2.1
 by_cases a:i∈full t <;> by_cases b:j∈full t <;>
  by_cases c:i∈back t <;> by_cases v:j∈back t <;> cases e:pet i j <;>
  simp_all [cap,petSymm j i,mul_comm]
theorem costCap(q:I→ℚ)(n:ℚ)(t:T):
 (∑i:I,∑j:I,if pet i j then cap q n t i*cap q n t j else 0)=2*share q n t*am q t:=by
 classical
 let F(i j:I):ℚ:=if i∈full t ∧ j∈back t ∧ pet i j=true then q i*share q n t else 0
 have atom(i j:I):(if pet i j then cap q n t i*cap q n t j else 0)=F i j+F j i:=capPoint q n t i j
 simp_rw[atom];simp only[sum_add_distrib]
 have rev:(∑i:I,∑j:I,F j i)=∑j:I,∑i:I,F j i:=sum_comm
 have row(i:I):(∑j:I,F i j)=if i∈full t then q i*share q n t else 0:=by
   by_cases a:i∈full t
   · have k :=(trials t).2.2.2.2.2 i a
     have eq:univ.filter (fun j:I=> j∈back t ∧ pet i j=true)=(back t).filter (fun j=> pet i j) := by ext j;simp
     simp only[F,a,true_and,if_true,←sum_filter,eq,sum_const,k,one_smul]
   · simp[F,a]
 rw[rev];simp_rw[row];rw[←sum_filter]
 simp only[filter_mem_eq_inter,univ_inter,←sum_mul,am];ring
theorem aggregate(q:I→ℚ)(n:ℚ)(tot:∑i:I,q i=n):
 (∑t:T,2*share q n t*am q t)=8*n^2/5-(2/3)*∑t:T,(am q t-3*n/10)^2:=by
 have p(t:T):2*share q n t*am q t =
  n^2/25 - n/15*(am q t-3*n/10) - (2/3)*(am q t-3*n/10)^2 :=by
   unfold share;ring
 simp_rw[p];simp only[sum_sub_distrib,sum_const,←mul_sum,nsmul_eq_mul,card_univ,
   Fintype.card_fin,avgFull,tot];push_cast;ring
end PetJan2

/- # Charging non-Petersen edges to absent Petersen edges in a triangle-free graph. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def ws (C:V→ I)(i:I):ℚ:=((univ:Finset V).filter fun v=> C v=i).card
theorem fub(C:V→ I)(f:I→ℚ):(∑v:V,f (C v))=∑i:I,ws C i*f i:=by
 classical
 have pick(v:V):f (C v)=∑i:I,if C v=i then f i else 0:=by simp
 calc
  (∑v:V,f (C v))=∑v:V,∑i:I,if C v=i then f i else 0:=sum_congr rfl fun v _=> pick v
  _=∑i:I,∑v:V,if C v=i then f i else 0:=sum_comm
  _=∑i:I,ws C i*f i:=by apply sum_congr rfl;intro i _;simp only[←sum_filter,sum_const,nsmul_eq_mul,ws]
theorem totalWs(C:V→ I):(∑i:I,ws C i)=(Fintype.card V:ℚ):=by simpa using (fub C (fun _=>1)).symm
theorem fub2(C:V→ I)(f:I→ I→ℚ):
 (∑u:V,∑v:V,f (C u) (C v))=∑i:I,∑j:I,ws C i*ws C j*f i j:=by
 classical
 have r(u:V):(∑v:V,f (C u) (C v))=∑j:I,ws C j*f (C u) j:=fub C _
 simp_rw[r];rw[fub C (fun i=>∑j:I,ws C j*f i j)]
 apply sum_congr rfl;intro i _;rw[mul_sum]
 apply sum_congr rfl;intro j _;ring
private def bad (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(u v:V):ℚ:=
 if G.Adj u v ∧ pet (C u) (C v)=false then 1 else 0
private def innerBad (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(u v:V):ℚ:=
 if G.Adj u v ∧ C u=C v then 1 else 0
private def miss (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(u v:V):ℚ:=
 if pet (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0
private def sum2 (h:V→ V→ℚ):ℚ:=∑u:V,∑v:V,h u v
private def countBad (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(u:V):Finset V:=
 univ.filter (fun v=> G.Adj u v ∧ pet (C u) (C v)=false)
theorem badDegree(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(u:V):
 (∑v:V,bad G C u v)=((countBad G C u).card:ℚ):=by
 classical
 simp[bad,countBad]
omit [Fintype V] in
theorem badSymm (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(u v:V):
 bad G C u v=bad G C v u:=by simp only[bad,G.adj_comm u v,petSymm (C u) (C v)]
omit [Fintype V] in
theorem witness (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)(u v w:V):
 bad G C u v*(if C w∈common (C u) (C v) then 1 else 0)≤
 bad G C u v*(miss G C u w+miss G C v w):=by
 by_cases b:G.Adj u v ∧ pet (C u) (C v)=false
 · rw[bad,if_pos b,one_mul,one_mul]
   by_cases e:C w∈common (C u) (C v)
   · have k:pet (C u) (C w)=true ∧ pet (C v) (C w)=true:=by simpa [common] using e
     have no:¬(G.Adj u w ∧ G.Adj v w):=fun h=> tri {u,v,w} (is3Clique_triple_iff.mpr ⟨b.1,h.1,h.2⟩)
     by_cases x:G.Adj u w<;> by_cases y:G.Adj v w<;> simp_all[miss]
   · rw[if_neg e]
     apply add_nonneg <;> unfold miss <;> split <;> norm_num
 · simp[bad,b]
theorem demand(C:V→ I){n:ℚ}(sz:∀i,n/12≤ ws C i)(i j:I)(h:pet i j=false):
 (n/12)*(if i=j then 3 else 1)≤∑w:V,if C w∈common i j then (1:ℚ) else 0 :=by
 classical
 rw[fub C (fun k=> if k∈common i j then 1 else 0)]
 have eq:(∑k:I,ws C k*(if k∈common i j then 1 else 0))=∑k∈common i j,ws C k:=by
   simp only[mul_ite,mul_one,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter]
 rw[eq];have q:=sum_le_sum (s:=common i j) (fun k _=> sz k)
 simp only[sum_const,nsmul_eq_mul,witnessCount i j h] at q
 by_cases c:i=j <;> simpa[c,mul_comm] using q
theorem accountGeneral (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I){n:ℚ}
 (sz:∀i,n/12≤ ws C i)(d:ℚ)(degree:∀u,(∑v:V,bad G C u v)≤ d):
 n*(sum2 (bad G C)+2*sum2 (innerBad G C))≤24*d*sum2 (miss G C):=by
 classical
 let row(u:V):ℚ:=∑w:V,miss G C u w
 have rn(u:V):0≤ row u:=sum_nonneg fun w _=> by unfold miss;split <;> norm_num
 have bd(u v:V):(n/12)*(bad G C u v+2*innerBad G C u v)≤
     ∑w:V,bad G C u v*(if C w∈common (C u) (C v) then (1:ℚ) else 0):=by
   rw[←mul_sum]
   by_cases e:G.Adj u v
   · by_cases s:C u=C v
     · have no:pet (C u) (C v)=false:=s ▸ petLoop (C u)
       have k:=demand C sz (C u) (C v) no
       simp [bad,innerBad,e,s,petLoop] at k ⊢
       linarith only[k]
     · cases h:pet (C u) (C v)
       · simpa [bad,innerBad,e,s,h] using demand C sz (C u) (C v) h
       · simp [bad,innerBad,e,s,h]
   · simp [bad,innerBad,e]
 have splitRow(u v:V):(n/12)*(bad G C u v+2*innerBad G C u v)≤
     bad G C u v*row u+bad G C u v*row v:=by
   refine (bd u v).trans ?_
   calc
    _ ≤∑w:V,bad G C u v*(miss G C u w+miss G C v w) :=sum_le_sum fun w _=> witness G tri C u v w
    _ = _ :=by simp only[row,mul_add,sum_add_distrib,←mul_sum]
 have sym:(∑u:V,∑v:V,bad G C u v*row v)=∑u:V,∑v:V,bad G C u v*row u:=by
   rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
   rw[badSymm G C v u]
 have tot:=sum_le_sum (s:=(univ:Finset V)) (fun u _=> sum_le_sum (s:=univ) (fun v _=> splitRow u v))
 simp only[←mul_sum,sum_add_distrib] at tot
 rw[sym] at tot
 have rowBound:(∑u:V,∑v:V,bad G C u v*row u)≤ d*sum2 (miss G C):=by
   unfold sum2;rw[mul_sum]
   apply sum_le_sum;intro u _;rw[←sum_mul]
   exact mul_le_mul_of_nonneg_right (degree u) (rn u)
 unfold sum2
 dsimp only[sum2] at rowBound
 nlinarith only[tot,rowBound]
theorem account (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I){n:ℚ}
 (pos:0< n)(sz:∀i,n/12≤ ws C i)(degree:∀u,(∑v:V,bad G C u v)≤ n/160):
 20*(sum2 (bad G C)+2*sum2 (innerBad G C))≤3*sum2 (miss G C):=by
 have a:=accountGeneral G tri C sz (n/160) degree
 apply (le_of_mul_le_mul_left ?_ pos : _)
 nlinarith only[a]
end
end PetJan2

/- # The finite graph sparse-half inequality in the Petersen neighborhood. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
theorem gramMono (r s:T→ I→ℚ)(nn:∀t i,0≤ r t i)(inc:∀t i,r t i≤ s t i)(i j:I):
 gram r i j≤ gram s i j:=sum_le_sum fun t _=> mul_le_mul (inc t i) (inc t j) (nn t j) ((nn t i).trans (inc t i))
private def spread (q:I→ℚ)(n:ℚ):ℚ:=∑t:T,(am q t-3*n/10)^2
variable {V:Type} [Fintype V] [DecidableEq V]
theorem priceBound (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 (hn:0<(Fintype.card V:ℚ))(sz:∀i,(Fintype.card V:ℚ)/12≤ ws C i)
 (δ:ℚ)(degree:∀u,(∑v:V,bad G C u v)≤δ*(Fintype.card V:ℚ)):
 ∃ S:Finset V,S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)
    ≤(Fintype.card V:ℚ)^2/50-spread (ws C) (Fintype.card V)/120-(1/30-24*δ/5)*sum2 (miss G C)-3*sum2 (innerBad G C)/10:=by
 classical
 let q:=ws C;let n:ℚ:=Fintype.card V;let d:=dose q n
 let J (i j:I):ℚ:=if pet i j then gram d i j else 0
 let A(t:T):ℚ:=∑u:V,∑v:V,if G.Adj u v then d t (C u)*d t (C v) else 0
 let L:=n^2/50-spread q n/120-(1/30-24*δ/5)*sum2 (miss G C)-3*sum2 (innerBad G C)/10
 have tot:(∑i:I,q i)=n:=totalWs C
 have np:0< n:=hn
 have qp(i:I):0< q i:=by have b:=sz i;change n/12≤ q i at b;linarith
 have cmp(t:T)(i:I):env (1/3) t i≤ d t i ∧ d t i≤ env 1 t i:=bounds q np tot sz t i
 have dn(t:T)(i:I):0≤ d t i:=(envNN (by norm_num : (0:ℚ)≤1/3) t i).trans (cmp t i).1
 have du(t:T)(i:I):d t i≤1:=(cmp t i).2.trans (envOne t i)
 have mass(t:T):(∑v:V,d t (C v))=n/2:=by
   rw[fub C (d t)];change (∑i:I,q i*dose q n t i)=n/2
   simp_rw[massEq q n qp];exact totalCap q n t
 have sale(i j:I):(pet i j=true→(8:ℚ)/3≤ gram d i j) ∧ (pet i j=false→ gram d i j≤ if i=j then 24 else 16):=by
   obtain ⟨le,ge⟩:=endpoints i j
   constructor
   · exact fun h=>(le h).trans (gramMono _ _ (envNN (by norm_num)) (fun t k=>(cmp t k).1) i j)
   · exact fun h=>(gramMono _ _ dn (fun t k=>(cmp t k).2) i j).trans (ge h)
 have point(u v:V):(if G.Adj u v then gram d (C u) (C v) else 0)+(8/3)*miss G C u v ≤
      J (C u) (C v)+16*bad G C u v+8*innerBad G C u v:=by
   by_cases e:G.Adj u v
   · cases k:pet (C u) (C v)
     · have b:=(sale (C u) (C v)).2 k
       by_cases eq:C u=C v <;> simp [J,miss,bad,innerBad,e,k,eq,petLoop] at b ⊢ <;> linarith only[b]
     · have ne:C u≠C v:=by intro he;rw[he,petLoop] at k;contradiction
       simp [J,miss,bad,innerBad,e,k,ne]
   · cases k:pet (C u) (C v)
     · simp[J,miss,bad,innerBad,e,k]
     · simpa[J,miss,bad,innerBad,e,k] using (sale (C u) (C v)).1 k
 have graph:(∑t:T,A t)=∑u:V,∑v:V,if G.Adj u v then gram d (C u) (C v) else 0:=by
   dsimp only[A];rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap]
   apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
   by_cases e:G.Adj u v <;> simp[gram,e]
 have wcell(i j:I):q i*q j*J i j=
  ∑t:T,if pet i j then cap q n t i*cap q n t j else 0:=by
   by_cases e:pet i j=true
   · simp only[J,e,if_true,gram,mul_sum,←massEq q n qp]
     apply sum_congr rfl;intro t _;dsimp only[d];ring
   · simp [J,e]
 have fullCharge:(∑u:V,∑v:V,J (C u) (C v))=8*n^2/5-(2/3)*spread q n:=by
   rw[fub2 C J]
   change (∑i:I,∑j:I,q i*q j*J i j)=_
   simp_rw[wcell];rw[←OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap]
   simp_rw[costCap];exact aggregate q n tot
 have acc:sum2 (bad G C)+2*sum2 (innerBad G C)≤24*δ*sum2 (miss G C):=by
   have u:=accountGeneral G tri C sz (δ*n) degree
   apply (le_of_mul_le_mul_left ?_ np : _)
   nlinarith only[u]
 have diag0:0≤ sum2 (innerBad G C):=sum_nonneg fun u _=> sum_nonneg fun v _=> by unfold innerBad;split <;> norm_num
 have linear:(∑t:T,A t)≤80*L:=by
   have bill:=sum_le_sum (s:=(univ:Finset V)) (fun u _=> sum_le_sum (s:=(univ:Finset V)) (fun v _=> point u v))
   simp only[sum_add_distrib,←mul_sum] at bill
   rw[←graph,fullCharge] at bill
   dsimp only[L,sum2] at acc diag0 ⊢
   nlinarith only[bill,acc,diag0]
 have avg:∃t:T,A t≤2*L:=by
   by_contra! h
   have b:=sum_lt_sum_of_nonempty (s:=(univ:Finset T)) univ_nonempty (fun t _=> h t)
   simp only[sum_const,card_univ,nsmul_eq_mul]at b
   rw[show Fintype.card T=40 by decide]at b
   norm_num at b;linarith only[b,linear]
 obtain ⟨t,h⟩:=avg
 have non:0≤ A t:=sum_nonneg fun u _=> sum_nonneg fun v _=> by split <;> first|exact mul_nonneg (dn t _) (dn t _)|norm_num
 exact OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G (fun u=> d t (C u)) L
   (by linarith only[non,h]) (fun u=>⟨dn t _,du t _⟩) (mass t).ge h
theorem trueHalf (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 (hn:0<(Fintype.card V:ℚ))(sz:∀i,(Fintype.card V:ℚ)/12≤ ws C i)
 (degree:∀u,(∑v:V,bad G C u v)≤(Fintype.card V:ℚ)/160):
 ∃ S:Finset V,S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)
    ≤(Fintype.card V:ℚ)^2/50-spread (ws C) (Fintype.card V)/120-sum2 (miss G C)/300:=by
 obtain ⟨S,ss,se⟩:=priceBound G tri C hn sz (1/160) (fun u=> by linarith only[degree u])
 have dg:0≤ sum2 (innerBad G C):=sum_nonneg fun u _=> sum_nonneg fun v _=> by unfold innerBad;split <;> norm_num
 exact ⟨S,ss,by linarith only[se,dg]⟩
end
end PetJan2

/- # The loss from unequal Petersen fibres is a sum of ten site and five star squares. -/
namespace PetJan2
open Finset
private def mark (U:Finset I)(i:I):ℚ:=if i∈U then 1 else 0
private def starMass(q:I→ℚ)(a:Fin 5):ℚ:=∑i∈stars a,q i
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairInc : ∀ i j:I, (∑t:T,mark (full t) i*mark (full t) j)=
    4*(if i=j then 1 else 0)+4*∑a:Fin 5,mark (stars a) i*mark (stars a) j :=by decide +kernel
theorem starInc : ∀ i:I, ((univ:Finset (Fin 5)).filter fun a=> i∈stars a).card=2:=by decide +kernel
theorem starMean(q:I→ℚ):(∑a:Fin 5,starMass q a)=2*∑i:I,q i:=by
 classical
 have row(a:Fin 5):starMass q a=∑i:I,if i∈stars a then q i else 0:=by
   simp only[starMass,←sum_filter];simp
 simp_rw[row];rw[sum_comm,mul_sum]
 apply sum_congr rfl;intro i _
 rw[←sum_filter];simp[starInc]
theorem moment {K:Type}[Fintype K] (q:I→ℚ)(F:K→ Finset I):
 (∑t:K,(∑i∈F t,q i)^2)=∑i:I,∑j:I,q i*q j*∑t:K,mark (F t) i*mark (F t) j:=by
 classical
 have row(t:K):(∑i∈F t,q i)=∑i:I,q i*mark (F t) i:=by
   simp only[mark,mul_ite,mul_one,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter]
 have expand(t:K):(∑i∈F t,q i)^2=∑i:I,∑j:I,q i*q j*(mark (F t) i*mark (F t) j):=by
   rw[row,pow_two,sum_mul]
   apply sum_congr rfl;intro i _;rw[mul_sum]
   apply sum_congr rfl;intro j _;ring
 simp_rw[expand];rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[mul_sum]
theorem rawSquare(q:I→ℚ):(∑t:T,(am q t)^2)=4*(∑i:I,(q i)^2)+4*∑a:Fin 5,(starMass q a)^2:=by
 unfold am starMass;rw[moment q full,moment q stars]
 simp_rw[pairInc]
 have e(i j:I):q i*q j*(4*(if i=j then 1 else 0)+4*(∑a:Fin 5,mark (stars a) i*mark (stars a) j))=
        4*(if j=i then (q i)^2 else 0)+4*(q i*q j*(∑a:Fin 5,mark (stars a) i*mark (stars a) j)):=by
   by_cases h:j=i
   · subst j;simp;ring
   · have h':i≠j:=Ne.symm h;simp[h,h'];ring
 simp_rw[e];simp only[sum_add_distrib,←mul_sum,sum_ite_eq',mem_univ,if_true]
theorem center {K:Type}[Fintype K] (f:K→ℚ)(c:ℚ):
 (∑t:K,(f t-c)^2)=(∑t:K,(f t)^2)-2*c*(∑t:K,f t)+Fintype.card K*c^2:=by
 have e(t:K):(f t-c)^2=(f t)^2-(2*c)*f t+c^2:=by ring
 simp_rw[e];simp only[sum_add_distrib,sum_sub_distrib,sum_const,←mul_sum,card_univ,nsmul_eq_mul]
theorem sharpSpread(q:I→ℚ)(n:ℚ)(tot:∑i:I,q i=n):
 (∑t:T,(am q t-3*n/10)^2)=4*∑i:I,(q i-n/10)^2+4*∑a:Fin 5,(starMass q a-2*n/5)^2:=by
 rw[center,center,center,rawSquare,avgFull,starMean,tot]
 rw[show Fintype.card T=40 by decide,show Fintype.card I=10 by decide,show Fintype.card (Fin 5)=5 by decide]
 push_cast;ring
end PetJan2

/- # Exact incidence identities for the double extremal classification. -/
namespace PetJan2
open Finset
private def trialStar (t:T):Fin 5:=Fin.ofNat 5 (t.val/8)
private def mate (t:T)(i:I):I:=Fin.ofNat 10 ((#[0,1,2,3,9,8,7,7,8,9,0,1,2,3,4,8,7,7,8,4,0,1,2,3,9,5,7,7,5,9,0,1,2,3,4,5,7,7,5,4,0,1,2,3,9,8,6,6,8,9,0,1,2,3,4,8,6,6,8,4,0,1,2,3,9,5,6,6,5,9,0,1,2,3,4,5,6,6,5,4,0,9,8,7,4,5,6,7,8,9,0,1,8,7,4,5,6,7,8,1,0,9,2,7,4,5,6,7,2,9,0,1,2,7,4,5,6,7,2,1,0,9,8,3,4,5,6,3,8,9,0,1,8,3,4,5,6,3,8,1,0,9,2,3,4,5,6,3,2,9,0,1,2,3,4,5,6,3,2,1,9,1,6,5,4,5,6,7,8,9,0,1,6,5,4,5,6,7,8,0,9,1,2,5,4,5,2,7,8,9,0,1,2,5,4,5,2,7,8,0,9,1,6,3,4,3,6,7,8,9,0,1,6,3,4,3,6,7,8,0,9,1,2,3,4,3,2,7,8,9,0,1,2,3,4,3,2,7,8,0,8,6,2,4,4,5,6,7,8,9,0,6,2,4,4,5,6,7,0,9,8,1,2,4,4,5,1,7,8,9,0,1,2,4,4,5,1,7,0,9,8,6,2,3,3,5,6,7,8,9,0,6,2,3,3,5,6,7,0,9,8,1,2,3,3,5,1,7,8,9,0,1,2,3,3,5,1,7,0,9,7,5,4,3,4,5,6,7,8,9,0,5,4,3,4,5,6,0,8,9,7,1,4,3,4,1,6,7,8,9,0,1,4,3,4,1,6,0,8,9,7,5,2,3,2,5,6,7,8,9,0,5,2,3,2,5,6,0,8,9,7,1,2,3,2,1,6,7,8,9,0,1,2,3,2,1,6,0,8,9]:Array ℕ)[t.val*10+i.val]?.getD 0)
private def flip (t:T)(i:I):T:=Fin.ofNat 40 ((#[0,0,0,0,1,2,4,0,0,0,1,1,1,1,1,3,5,1,1,0,2,2,2,2,3,2,6,2,0,2,3,3,3,3,3,3,7,3,1,2,4,4,4,4,5,6,4,0,4,4,5,5,5,5,5,7,5,1,5,4,6,6,6,6,7,6,6,2,4,6,7,7,7,7,7,7,7,3,5,6,8,9,10,12,8,8,8,8,8,8,9,9,11,13,9,9,9,9,9,8,10,11,10,14,10,10,10,10,8,10,11,11,11,15,11,11,11,11,9,10,12,13,14,12,12,12,12,8,12,12,13,13,15,13,13,13,13,9,13,12,14,15,14,14,14,14,14,10,12,14,15,15,15,15,15,15,15,11,13,14,17,16,18,20,16,16,16,16,16,16,17,17,19,21,17,17,17,17,17,16,19,18,18,22,18,18,16,18,18,18,19,19,19,23,19,19,17,19,19,18,21,20,22,20,20,16,20,20,20,20,21,21,23,21,21,17,21,21,21,20,23,22,22,22,22,18,20,22,22,22,23,23,23,23,23,19,21,23,23,22,25,26,24,28,24,24,24,24,24,24,25,27,25,29,25,25,25,25,24,25,27,26,26,30,26,26,24,26,26,26,27,27,27,31,27,27,25,27,26,27,29,30,28,28,24,28,28,28,28,28,29,31,29,29,25,29,29,29,28,29,31,30,30,30,26,30,28,30,30,30,31,31,31,31,27,31,29,31,30,31,33,34,36,32,32,32,32,32,32,32,33,35,37,33,33,33,33,32,33,33,35,34,38,34,34,32,34,34,34,34,35,35,39,35,35,33,35,34,35,35,37,38,36,36,32,36,36,36,36,36,37,39,37,37,33,37,37,36,37,37,39,38,38,38,34,36,38,38,38,38,39,39,39,39,35,37,39,38,39,39]:Array ℕ)[t.val*10+i.val]?.getD 0)
private def hood (i:I):Finset I:=univ.filter (fun j=>pet i j)
private def ends (i:I):Finset (Fin 5):=univ.filter (fun a=>(bitset i).testBit a.val)
set_option maxHeartbeats 6000000 in
theorem globalShape : ∀t:T, Disjoint (stars (trialStar t)) (full t) ∧
 Disjoint (stars (trialStar t)) (back t) ∧ ((stars (trialStar t))∪(full t)∪(back t))=univ ∧
 (∀a∈stars (trialStar t),∀b∈stars (trialStar t),pet a b=false) :=by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem partnerEq : ∀t:T,∀i∈full t, mate t i∈back t ∧
  hood i=insert (mate t i) ((stars (trialStar t)).filter (fun j=>pet i j)) ∧
  trialStar (flip t i)=trialStar t ∧ full (flip t i)=insert (mate t i) ((full t).erase i):=by decide +kernel
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem rowCovers : ∀i j:I,pet i j=true→∃a:Fin 5,∀t:T,trialStar t=a→
 (i∈full t ∧ mate t i=j) ∨ (j∈full t ∧ mate t j=i):=by decide +kernel
theorem rowHas : ∀a:Fin 5,∃t:T,trialStar t=a:=by decide +kernel
theorem twoEnds : ∀i:I,(ends i).card=2:=by decide +kernel
theorem triHood : ∀i:I,∀a∈hood i,∀b∈hood i,pet a b=false:=by decide +kernel
theorem triStars : ∀a:Fin 5,∀i∈stars a,∀j∈stars a,pet i j=false:=by decide +kernel
theorem hoodThree : ∀i:I,(hood i).card=3:=by decide +kernel
set_option maxHeartbeats 6000000 in
theorem overCount : ∀i j:I,(if j∈hood i then (1:ℚ) else 0)+
  (∑a∈ends i,if j∈stars a then (1:ℚ) else 0)=1+(if i=j then 1 else 0):=by decide +kernel
theorem closeTwo : ∀i j:I, i=j ∨ j∈hood i ∨ ∃k:I,k∈hood i ∧ j∈hood k:=by decide +kernel
end PetJan2

/- # The 12 five-cycles among the sites of KG(5,2). -/
namespace PetJan2
open Finset
private def cycleSet(k:Fin 12):Finset I:=univ.filter (fun i=>((#[665,789,425,803,453,707,570,598,234,358,316,220]:Array ℕ)[k.val]?.getD 0).testBit i.val)
private def label(k:Fin 12)(i:I):Fin 5:=Fin.ofNat 5 ((#[0,0,0,2,3,0,0,1,0,4,0,0,2,0,3,0,0,0,1,4,0,0,0,2,0,3,0,1,4,0,0,2,0,0,0,3,0,0,4,1,0,0,2,0,0,0,3,4,1,0,0,2,0,0,0,0,3,4,0,1,0,0,0,2,3,1,0,0,0,4,0,0,2,0,3,0,1,0,0,4,0,0,0,2,0,1,4,3,0,0,0,0,2,0,0,4,1,0,3,0,0,0,0,2,1,3,0,0,4,0,0,0,0,2,1,0,4,3,0,0]:Array ℕ)[k.val*10+i.val]?.getD 0)
private def cyc(a b:Fin 5):Bool:=(a+1==b)||(b+1==a)
private def portion(t b:Fin 5):ℚ:=if b=t ∨ b=t+3 then 1 else if b=t+1 then 1/2 else 0
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem cycleCensus : ∀Z:Finset I,(∀a:Fin 5,(Z∩stars a).card=2)→∃k:Fin 12, Z=cycleSet k:=by decide +kernel
set_option maxHeartbeats 4000000 in
theorem eCyc : ∀k:Fin 12,∀i∈cycleSet k,∀j∈cycleSet k,pet i j=cyc (label k i) (label k j):=by decide +kernel
theorem cycleEach : ∀k:Fin 12,∀a:Fin 5,((cycleSet k).filter (fun i=>label k i=a)).card=1:=by decide +kernel
theorem fits : ∀t i:Fin 5,0≤ portion t i ∧ portion t i≤1:=by decide +kernel
theorem cycleMass : ∀t:Fin 5,(∑i:Fin 5,portion t i)=5/2:=by decide +kernel
theorem cycleCharge : ∀t:Fin 5,(∑i:Fin 5,∑j:Fin 5,if cyc i j then portion t i*portion t j else 0)=1:=by decide +kernel
theorem cycHit : ∀i j:Fin 5,cyc i j=true→∃t:Fin 5,0< portion t i ∧ 0< portion t j:=by decide +kernel
end PetJan2

/- # Small two-regular cores and their C5-compatible outer attachment. -/
namespace PetJan2
open Finset
private def nb (i:I)(r:Fin 3):I:=Fin.ofNat 10 ((#[7,8,9,5,6,9,4,6,8,4,5,7,2,3,9,1,3,8,1,2,7,0,3,6,0,2,5,0,1,4]:Array ℕ)[i.val*3+r.val]?.getD 0)
private def extendFive (k:Fin 12)(i:I):Fin 5:=Fin.ofNat 5 ((#[0,0,4,2,3,3,2,1,1,4,0,0,2,4,3,2,3,1,1,4,0,4,0,2,3,3,2,1,4,1,0,2,0,4,2,3,3,1,4,1,0,4,2,0,3,2,3,4,1,1,0,2,4,0,2,3,3,4,1,1,0,0,4,2,3,1,1,3,2,4,0,0,2,4,3,1,1,2,3,4,4,0,0,2,3,1,4,3,2,1,4,0,2,0,3,4,1,2,3,1,0,4,0,2,1,3,1,3,4,2,4,0,0,2,1,3,4,3,1,2]:Array ℕ)[k.val*10+i.val]?.getD 0)
theorem listNeighbor : ∀i:I,hood i={nb i 0,nb i 1,nb i 2} ∧ nb i 0≠nb i 1 ∧ nb i 0≠nb i 2 ∧ nb i 1≠nb i 2:=by decide +kernel
theorem nbMem : ∀i:I,∀r:Fin 3,nb i r∈hood i:=by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem heavyCensus : ∀Z:Finset I,Z.Nonempty→ Z.card≤5→(∀i∈Z,((hood i)∩Z).card=2)→
 ∃k:Fin 12, Z=cycleSet k:=by decide +kernel
theorem coreTouch : ∀k:Fin 12,∀i:I,i∉cycleSet k→∃j∈cycleSet k,i∈hood j:=by decide +kernel
theorem coreSize : ∀k:Fin 12,(cycleSet k).card=5:=by decide +kernel
private def newBad(k:Fin 12)(i:I):Finset I:=(hood i).filter (fun j=>cyc (extendFive k i) (extendFive k j)=false)
theorem relabel : ∀k:Fin 12,∀i:I,(newBad k i).card≤2 ∧ (∀j∈newBad k i,j∉cycleSet k):=by decide +kernel
end PetJan2

/- # Exact first-moment identities and orientation choice in KG(5,2). -/
namespace PetJan2
open Finset
private def Capacity (q:I→ℚ)(n:ℚ):Prop:=∀Z:Finset I,(∀i∈Z,∀j∈Z,pet i j=false)→(∑i∈Z,q i)≤2*n/5
theorem starsEq(q:I→ℚ)(n:ℚ)(tot:∑i:I,q i=n)(c:Capacity q n)(a:Fin 5):starMass q a=2*n/5:=by
 have le(k:Fin 5):starMass q k≤2*n/5:=c _ (triStars k)
 apply le_antisymm (le a)
 by_contra! h
 have lo:=sum_lt_sum (s:=(univ:Finset (Fin 5))) (fun k _=>le k) ⟨a,mem_univ _,h⟩
 rw[starMean,tot]at lo
 simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]at lo
 linarith only[lo]
theorem hoodIdentity(q:I→ℚ)(n:ℚ)(tot:∑i:I,q i=n)(i:I):
 (∑j∈hood i,q j)+(∑a∈ends i,starMass q a)=n+q i:=by
 classical
 have row(j:I):(if j∈hood i then q j else 0)+(∑a∈ends i,if j∈stars a then q j else 0)=
    q j+(if i=j then q j else 0):=by
   calc _=q j*((if j∈hood i then 1 else 0)+(∑a∈ends i,if j∈stars a then 1 else 0)):=by
          simp only[mul_add,mul_sum,mul_ite,mul_one,mul_zero]
        _=_:=by rw[overCount];simp only[mul_add,mul_ite,mul_one,mul_zero]
 have other:(∑j:I,∑a∈ends i,if j∈stars a then q j else 0)=∑a∈ends i,starMass q a:=by
   rw[sum_comm];apply sum_congr rfl;intro a _;simp[starMass,←sum_filter]
 have h:=sum_congr (s₁:=(univ:Finset I)) rfl (fun j _=>row j)
 simp only[sum_add_distrib]at h
 rw[other,tot]at h
 simpa [←sum_filter] using h
theorem hoodMass(q:I→ℚ)(n:ℚ)(tot:∑i:I,q i=n)(c:Capacity q n)(i:I):
 (∑j∈hood i,q j)=n/5+q i:=by
 have h:=hoodIdentity q n tot i
 simp only[starsEq q n tot c,sum_const,twoEnds,nsmul_eq_mul]at h
 norm_num at h
 linarith only[h]
theorem siteCap(q:I→ℚ)(n:ℚ)(tot:∑i:I,q i=n)(c:Capacity q n)(i:I):q i≤ n/5:=by
 have b:=c _ (triHood i);rw[hoodMass q n tot c i]at b;linarith
theorem fullMin(q:I→ℚ)(n:ℚ)(tot:∑i:I,q i=n)(c:Capacity q n)(t:T):n/5≤ am q t:=by
 classical
 obtain ⟨sd,sb,uni,_⟩:=globalShape t
 have fb:Disjoint (full t) (back t):=disjoint_left.mpr ((trials t).2.2.1)
 have total:(∑i∈stars (trialStar t),q i)+(∑i∈full t,q i)+(∑i∈back t,q i)=n:=by
   rw[←sum_union sd,←sum_union (Finset.disjoint_union_left.mpr ⟨sb,fb⟩),uni,tot]
 have indep:= (trials t).2.2.2.2.1
 have ca:=c (back t) indep
 change starMass q (trialStar t)+am q t+_=n at total
 rw[starsEq q n tot c]at total;linarith only[total,ca]
theorem load(q:I→ℚ)(n:ℚ)(tot:∑i:I,q i=n)(c:Capacity q n)(t:T)(i:I)(hi:i∈full t):
 (∑j∈(stars (trialStar t)).filter (fun j=>pet i j),q j)=n/5+q i-q (mate t i):=by
 classical
 obtain ⟨m,hp,_,_⟩:=partnerEq t i hi
 have ns:mate t i∉stars (trialStar t):=fun a=>disjoint_left.mp (globalShape t).2.1 a m
 have hm:=hoodMass q n tot c i
 rw[hp,sum_insert (fun h=>ns (mem_filter.mp h).1)]at hm
 linarith only[hm]
theorem bestTrial(q:I→ℚ)(a:Fin 5):∃t:T,trialStar t=a ∧ ∀i∈full t,q i≤ q (mate t i):=by
 classical
 let F:=univ.filter (fun t:T=>trialStar t=a)
 obtain ⟨u,hu⟩:=rowHas a
 obtain ⟨t,ht,best⟩:=exists_min_image F (am q) ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
 have ct: trialStar t=a:=(mem_filter.mp ht).2
 refine ⟨t,ct,?_⟩
 intro i hi
 obtain ⟨mb,_,cf,sf⟩:=partnerEq t i hi
 have nn:mate t i∉(full t).erase i:=fun h=>(trials t).2.2.1 _ (mem_of_mem_erase h) mb
 have b:=best (flip t i) (mem_filter.mpr ⟨mem_univ _,cf.trans ct⟩)
 change (∑j∈full t,q j)≤∑j∈full (flip t i),q j at b
 rw[sf,sum_insert nn]at b
 have ex:=sum_erase_add (full t) q hi
 linarith only[b,ex]
end PetJan2

/- # Explicit rigidity of almost-extremal Petersen site weights. All constants are rational. -/
namespace PetJan2
open Finset
private def directed (q:I→ℚ):Prop:=∀i j,pet i j=true→ q i*(q j-q i)≤1/2000
private def neighbors (q:I→ℚ)(i:I):ℚ:=∑j∈hood i,q j
theorem overlapBound(q:I→ℚ)(i j:I)(adj:j∈hood i)(fee:directed q):
 q i*(q j-q i)≤1/2000 ∧ q j*(q i-q j)≤1/2000:=by
 have e:pet i j=true:=(mem_filter.mp adj).2
 exact ⟨fee i j e,fee j i (by rwa[petSymm j i])⟩
theorem toDistance(x y r k:ℚ)(h:0< r)(kh:0≤ k)(xr:r≤ x)(yr:r≤ y)(xy:x*(y-x)≤ k*r)(yx:y*(x-y)≤ k*r):
 x-k≤ y ∧ y≤ x+k:=by
 constructor
 · by_contra! contra
   have t:=mul_nonneg (sub_nonneg.mpr yr) (show 0≤ x-y by linarith only[contra,kh])
   nlinarith only[t,yx,mul_pos h (show 0< x-y-k by linarith only[contra])]
 · by_contra! contra
   have t:=mul_nonneg (sub_nonneg.mpr xr) (show 0≤ y-x by linarith only[contra,kh])
   nlinarith only[t,xy,mul_pos h (show 0< y-x-k by linarith only[contra])]
theorem bandSmall(x y:ℚ)(s:9/100≤ x)(xy:x*(y-x)≤1/2000)(yx:y*(x-y)≤1/2000):
 y<6/1000 ∨ (8/100< y ∧ x-1/160≤ y ∧ y≤ x+1/160):=by
 by_cases low:y<6/1000
 · exact Or.inl low
 have hi:8/100< y:=by
   by_contra! bound
   have a:=mul_nonneg (show 0≤ y-6/1000 by linarith only[low]) (show 0≤8/100-y by linarith only[bound])
   have b:=mul_nonneg (show 0≤ y by linarith only[low]) (show 0≤ x-9/100 by linarith only[s])
   nlinarith only[a,b,yx,le_of_not_gt low]
 right;refine ⟨hi,?_⟩
 apply toDistance x y (8/100) (1/160) (by norm_num) (by norm_num) (by linarith only[s]) hi.le
 · norm_num at xy ⊢;exact xy
 · norm_num at yx ⊢;exact yx
theorem bandLarge(x y:ℚ)(s:17/100≤ x)(xy:x*(y-x)≤1/2000)(yx:y*(x-y)≤1/2000):
 y<3/1000 ∨ (16/100< y ∧ x-1/320≤ y ∧ y≤ x+1/320):=by
 by_cases low:y<3/1000
 · exact Or.inl low
 have hi:16/100< y:=by
   by_contra! bound
   have a:=mul_nonneg (show 0≤ y-3/1000 by linarith only[low]) (show 0≤16/100-y by linarith only[bound])
   have b:=mul_nonneg (show 0≤ y by linarith only[low]) (show 0≤ x-17/100 by linarith only[s])
   nlinarith only[a,b,yx,le_of_not_gt low]
 right;refine ⟨hi,?_⟩
 apply toDistance x y (16/100) (1/320) (by norm_num) (by norm_num) (by linarith only[s]) hi.le
 · norm_num at xy ⊢;exact xy
 · norm_num at yx ⊢;exact yx
theorem nearTri(q:I→ℚ)(i:I):neighbors q i=q (nb i 0)+q (nb i 1)+q (nb i 2):=by
 obtain ⟨eq,a,b,c⟩:=listNeighbor i;unfold neighbors;rw[eq]
 simp [a,b,c];ring
theorem oneBound(q:I→ℚ)(i j:I)(mem:j∈hood i)(x:ℚ)(h:∀k∈hood i,q k≤ x):neighbors q i≤ q j+2*x:=by
 classical
 have a:=sum_le_sum (s:=(hood i).erase j) (fun k hk=>h k (mem_of_mem_erase hk))
 have card:((hood i).erase j).card=2:=by rw[card_erase_of_mem mem,hoodThree]
 rw[sum_const,card,nsmul_eq_mul]at a
 have e:=sum_erase_add (hood i) q mem
 dsimp[neighbors];norm_num at a;linarith only[a,e]
theorem sizeDichotomy(q:I→ℚ)(nn:∀i,0≤ q i)(total:∑i:I,q i=1)(cap:∀i,q i≤20021/100000)
 (N:∀i,q i+19986/100000≤ neighbors q i ∧ neighbors q i≤ q i+20056/100000)
 (fee:directed q): (∀i:I,1/12≤ q i) ∨ ∃k:Fin 12,∀j:I,j∉cycleSet k→ q j<3/1000:=by
 classical
 obtain ⟨a,_,maxa⟩:=exists_max_image (univ:Finset I) q univ_nonempty
 have max(i:I):q i≤ q a:=maxa i (mem_univ i)
 have m:=sum_le_sum (s:=(univ:Finset I)) (fun i _=>max i)
 rw[total,sum_const,card_univ,show Fintype.card I=10 by decide,nsmul_eq_mul]at m
 have xp:1/10≤ q a:=by norm_num at m;linarith only[m]
 have smallAt(i j:I)(s:9/100≤ q i)(adj:j∈hood i):=bandSmall (q i) (q j) s (overlapBound q i j adj fee).1 (overlapBound q i j adj fee).2
 have baseCase:q a≤11/100 ∨ 193/1000≤ q a:=by
   by_cases light:∃j∈hood a,q j<6/1000
   · obtain ⟨j,hj,l⟩:=light
     have b:=oneBound q a j hj (q a) (fun i _=>max i)
     right;linarith only[b,l,(N a).1]
   · have bound(r:Fin 3):q a-1/160≤ q (nb a r):=
       ((smallAt _ _ (by linarith only[xp]) (nbMem a r)).resolve_left (fun h=>light ⟨_,nbMem a r,h⟩)).2.1
     have b:=nearTri q a
     left;linarith only[b,(N a).2,bound 0,bound 1,bound 2]
 rcases baseCase with low|high
 · left
   have down(i j:I)(p:9/100≤ q i)(adj:j∈hood i):q i-1/160≤ q j:=by
     rcases smallAt i j p adj with z|h
     · have b:=oneBound q i j adj (q a) (fun i _=>max i)
       exfalso;linarith only[b,(N i).1,low,p,z]
     · exact h.2.1
   intro i
   rcases closeTwo a i with e|adj|⟨j,aj,ji⟩
   · rw[←e];linarith only[xp]
   · have b:=down _ _ (by linarith only[xp]) adj;linarith only[b,xp]
   · have b:=down _ _ (by linarith only[xp]) aj
     have d:=down _ _ (by linarith only[b,xp]) ji;linarith only[b,d,xp]
 right
 let H:Finset I:=univ.filter (fun i=>17/100≤ q i)
 have hH(i:I):i∈H ↔ 17/100≤ q i:=by simp[H]
 have heavy(i:I)(hi:i∈H):((hood i)∩H).card=2 ∧ ∀j∈hood i, j∉H → q j<3/1000:=by
   have p:17/100≤ q i:=(hH i).mp hi
   have B(j:I)(adj:j∈hood i):=bandLarge (q i) (q j) p (overlapBound q i j adj fee).1 (overlapBound q i j adj fee).2
   let Z:Finset I:=(hood i).filter (fun j=>16/100< q j)
   let E:Finset I:=(hood i)\Z
   have sub:Z⊆hood i:=filter_subset _ _
   have inZ(j:I)(jz:j∈Z): q i-1/320≤ q j ∧ q j≤ q i+1/320:=
      ((B j (mem_filter.mp jz).1).resolve_left (fun h=>by linarith only[(mem_filter.mp jz).2,h])).2
   have out(j:I)(je:j∈E):q j<3/1000:=by
     rcases mem_sdiff.mp je with ⟨hj,nz⟩
     exact (B j hj).resolve_right (fun k=>nz (mem_filter.mpr ⟨hj,k.1⟩))
   have ec:E.card+Z.card=3:=by rw[←hoodThree i];exact card_sdiff_add_card_eq_card sub
   have sumE:(∑j∈E,q j)+(∑j∈Z,q j)=neighbors q i:=sum_sdiff sub
   have zlo:=sum_le_sum (s:=Z) (fun j h=>(inZ j h).1)
   have zhi:=sum_le_sum (s:=Z) (fun j h=>(inZ j h).2)
   have elo:=sum_nonneg (s:=E) (fun j _=>nn j)
   have ehi:=sum_le_sum (s:=E) (fun j h=>(out j h).le)
   simp only[sum_const,nsmul_eq_mul]at zlo zhi ehi
   have kz:Z.card=2 ∧ 19/100≤ q i:=by
     have opts:Z.card=0 ∨ Z.card=1 ∨ Z.card=2 ∨ Z.card=3:=by omega
     rcases opts with k|k|k|k
     · have e:E.card=3:=by omega
       rw[k]at zhi;rw[e]at ehi;norm_num at zhi ehi;exfalso;linarith only[sumE,zhi,ehi,(N i).1,p]
     · have e:E.card=2:=by omega
       rw[k]at zhi;rw[e]at ehi;norm_num at zhi ehi;exfalso;linarith only[sumE,zhi,ehi,(N i).1]
     · have e:E.card=1:=by omega
       rw[k]at zhi;rw[e]at ehi;norm_num at zhi ehi;exact ⟨k,by linarith only[sumE,zhi,ehi,(N i).1]⟩
     · rw[k]at zlo;norm_num at zlo;exfalso;linarith only[sumE,zlo,elo,(N i).2,p]
   have eq:(hood i)∩H=Z:=by
     ext j;constructor
     · intro h;obtain ⟨a,b⟩:=mem_inter.mp h;exact mem_filter.mpr ⟨a,by linarith only[(hH j).mp b]⟩
     · intro h;exact mem_inter.mpr ⟨sub h,(hH j).mpr (by linarith only[(inZ j h).1,kz.2])⟩
   refine ⟨eq ▸ kz.1,?_⟩
   intro j hj nj
   exact out j (mem_sdiff.mpr ⟨hj,fun k=>nj (mem_inter.mp (eq ▸ k)).2⟩)
 have ch:H.card≤5:=by
   have small:=sum_le_sum (s:=H) (fun j h=>(hH j).mp h)
   have le: (∑i∈H,q i)≤1:=by rw[←total];exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>nn i)
   simp only[sum_const,nsmul_eq_mul]at small
   by_contra! b
   have six:(6:ℚ)≤ H.card:=by exact_mod_cast (show 6≤ H.card by omega)
   linarith only[small,le,six]
 obtain ⟨k,eq⟩:=heavyCensus H ⟨a,(hH a).mpr (by linarith only[high])⟩ ch (fun i h=>(heavy i h).1)
 refine ⟨k,?_⟩;intro j no
 obtain ⟨i,hi,ji⟩:=coreTouch k j no
 rw[←eq]at hi no;exact (heavy i hi).2 j ji no
end PetJan2

/- # A strictly larger-than-two-fifths independent set rules out equality.
The underlying extension theorem is Razborov Thm 3.6 as formalized by the
merged graph-level parent, with its exact finite rounding. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V]
theorem zeroInd (G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V)(ind:∀u∈S,∀v∈S,¬G.Adj u v):
 ((G.induce (S:Set V)).edgeSet.ncard:ℚ)=0:=by
 have z:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.no_edges G S S ind
 rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount]at z
 linarith only[z]
theorem indepCap (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (extremal:∀S:Finset V,S.card=Fintype.card V/2→(Fintype.card V:ℚ)^2/50≤((G.induce (S:Set V)).edgeSet.ncard:ℚ))
 (Y:Finset V)(ind:∀u∈Y,∀v∈Y,¬G.Adj u v):5*Y.card≤2*Fintype.card V:=by
 classical
 by_contra! h
 let n:ℚ:=Fintype.card V
 have yv:=Y.card_le_univ
 have hp:0< n:=by change 0<(Fintype.card V:ℚ);exact_mod_cast (show 0< Fintype.card V by omega)
 let P(T:Finset V):Prop:=∀u∈T,∀v∈T,¬G.Adj u v
 let F:Finset (Finset V):=univ.filter P
 have non:F.Nonempty:=⟨Y,mem_filter.mpr ⟨mem_univ _,ind⟩⟩
 obtain ⟨J,hJ,best⟩:=exists_max_image F (fun T=>T.card) non
 have independent:P J:=(mem_filter.mp hJ).2
 have universal:∀T:Finset V,P T→ T.card≤ J.card:=fun T a=>best T (mem_filter.mpr ⟨mem_univ _,a⟩)
 have ge:=universal Y ind
 by_cases big:Fintype.card V/2≤ J.card
 · obtain ⟨T,sub,sz⟩:=exists_subset_card_eq big
   have z:=zeroInd G T (fun u hu v hv=>independent u (sub hu) v (sub hv))
   have ê:=extremal T sz
   change n^2/50≤_ at ê
   nlinarith only[ê,z,sq_pos_of_pos hp]
 have sm:J.card≤ Fintype.card V/2:=le_of_not_ge big
 obtain ⟨T,ts,upper⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.seedExtend G tri J (by omega) sm universal
 have lower:=extremal T ts; have z:=zeroInd G J independent
 have a:2*n<5*(J.card:ℚ):=by dsimp[n];exact_mod_cast (show 2*Fintype.card V<5*J.card by omega)
 have hpos:=mul_pos (show 0<(J.card:ℚ)-2*n/5 by linarith only[a]) (show 0<(J.card:ℚ)-n/10 by linarith only[a,hp])
 change n^2/50≤_ at lower
 change _≤_+(J.card:ℚ)*(n/2-J.card)/2 at upper
 nlinarith only[hpos,z,upper,lower]
theorem capMass (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 (hom:∀u v,G.Adj u v→ pet (C u) (C v)=true)
 (extremal:∀S:Finset V,S.card=Fintype.card V/2→(Fintype.card V:ℚ)^2/50≤((G.induce (S:Set V)).edgeSet.ncard:ℚ))
 (Z:Finset I)(ind:∀i∈Z,∀j∈Z,pet i j=false):
 (∑i∈Z,ws C i)≤2*(Fintype.card V:ℚ)/5:=by
 classical
 let U:Finset V:=univ.filter fun v=>C v∈Z
 have indU:∀u∈U,∀v∈U,¬G.Adj u v:=by
   intro u hu v hv e
   have b:=hom u v e
   rw[ind _ (mem_filter.mp hu).2 _ (mem_filter.mp hv).2] at b;contradiction
 have b:=indepCap G tri extremal U indU
 have qb:5*(U.card:ℚ)≤2*(Fintype.card V:ℚ):=by exact_mod_cast b
 have mass:=fub C (fun i=>if i∈Z then (1:ℚ) else 0)
 change (∑v:V,if C v∈Z then (1:ℚ) else 0)=_ at mass
 simp only[mul_ite,mul_one,mul_zero,←sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter]at mass
 change (U.card:ℚ)=_ at mass
 linarith only[mass,qb]
end
end PetJan2

/- # Exact lower bound for every half of a complete balanced Petersen blow-up.
The rounding direction is used in reverse: if a fractional 5-set on the
ten-site Petersen graph cost less than two edges, an actual 5-set would too. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
private def PG : SimpleGraph I where
 Adj i j :=pet i j=true
 symm := by constructor; intro i j h;simpa only[petSymm i j] using h
 loopless :=by constructor; intro i;simp[petLoop]
private instance : DecidableRel PG.Adj := fun i j=> inferInstanceAs (Decidable (pet i j=true))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finiteCost : ∀ U:Finset I, U.card=5 → 4≤∑i∈U,(U.filter (fun j=> pet i j)).card:=by decide +kernel
theorem smallCost(U:Finset I)(s:U.card=5):2≤(PG.induce (U:Set I)).edgeSet.ncard:=by
 have h:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.two_mul_induce PG U
 have k:=finiteCost U s
 change 4≤∑i∈U,(U.filter (PG.Adj i)).card at k
 omega
theorem fractionalMin(x:I→ℚ)(bx:∀i,0≤ x i ∧ x i≤1)(sx:∑i:I,x i=5):
 4≤∑i:I,∑j:I,if pet i j then x i*x j else 0:=by
 classical
 let H:=∑i:I,∑j:I,if pet i j then x i*x j else 0
 have nn:0≤ H:=sum_nonneg fun i _=> sum_nonneg fun j _=> by split <;> first|exact mul_nonneg (bx i).1 (bx j).1|norm_num
 obtain ⟨U,sz,se⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to PG x (H/2) (by linarith only[nn]) bx
    (by rw[sx];norm_num[I]) (by change H≤2*(H/2);linarith)
 have us:U.card=5:=by simpa [I] using sz
 have c:(2:ℚ)≤((PG.induce (U:Set I)).edgeSet.ncard:ℚ):=by exact_mod_cast smallCost U us
 change 4≤ H;linarith
noncomputable section
theorem smallBlowup {V:Type}[Fintype V](G:SimpleGraph V)(C:V→ I)(k:ℕ)
 (pos:0< k)(capQ:∀i,ws C i≤ k)(size:Fintype.card V=5*k)
 (fullP:∀u v,G.Adj u v↔pet (C u) (C v)=true):
 2*k^2≤ G.edgeSet.ncard:=by
 classical
 let q:=ws C;let K:ℚ:=k
 have kp:0< K:=by change 0<(k:ℚ);exact_mod_cast pos
 have tot:(∑i:I,q i)=5*K:=by change (∑i:I,ws C i)=5*(k:ℚ);rw[totalWs C,size];norm_cast
 let x:I→ℚ:=fun i=> q i/K
 have low:=fractionalMin x (fun i=>⟨div_nonneg (by dsimp[q,ws];positivity) kp.le,
         (div_le_one kp).mpr (capQ i)⟩) (by dsimp[x];rw[←sum_div,tot];field_simp)
 let f(i j:I):ℚ:=if pet i j then 1 else 0
 have fub:=fub2 C f
 have sk:(∑i:I,∑j:I,q i*q j*f i j)=K^2*(∑i:I,∑j:I,if pet i j then x i*x j else 0):=by
   simp only[mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
   cases h:pet i j
   · simp[f,h]
   · simp only[f,h,if_true,mul_one,x];field_simp
 have vv(u v:V):f (C u) (C v)=(if G.Adj u v then (1:ℚ) else 0):=by simp only[f, fullP]
 have row(u:V):(∑v:V,f (C u) (C v))=(G.degree u:ℚ):=by
   have ee:(univ:Finset V).filter (G.Adj u)=G.neighborFinset u:=by ext v;simp
   simp_rw[vv];rw[←Finset.natCast_card_filter,ee,G.card_neighborFinset_eq_degree]
 have e:(∑u:V,∑v:V,f (C u) (C v))=2*(G.edgeSet.ncard:ℚ):=by
   simp_rw[row];rw[←G.coe_edgeFinset,Set.ncard_coe_finset];exact_mod_cast G.sum_degrees_eq_twice_card_edges
 have mul:=mul_le_mul_of_nonneg_left low (sq_nonneg K)
 change _≤ K^2*(∑i:I,∑j:I,if pet i j then x i*x j else 0) at mul
 rw[←sk] at mul;change _≤(∑i:I,∑j:I,ws C i*ws C j*f i j) at mul;rw[←fub,e] at mul
 exact_mod_cast (show 2*(k:ℚ)^2≤(G.edgeSet.ncard:ℚ) from by change 2*K^2≤_;linarith only[mul])
theorem sharp {V:Type}[Fintype V](G:SimpleGraph V)(C:V→ I)(k:ℕ)
 (bal:∀i,ws C i=k)(fullP:∀u v,G.Adj u v↔pet (C u) (C v)=true)
 (T:Finset V)(size:T.card=5*k):2*k^2≤(G.induce (T:Set V)).edgeSet.ncard:=by
 classical
 by_cases hk:k=0
 · simp[hk]
 let f:↥(T:Set V)→ I:=fun x=> C x.1
 apply smallBlowup (G.induce (T:Set V)) f k (Nat.pos_of_ne_zero hk) _ (by simpa using size) (fun u v=> fullP u.1 v.1)
 intro i;rw[←bal i];unfold ws
 exact_mod_cast (card_le_card_of_injOn (s:=(univ:Finset ↥(T:Set V)).filter fun x=> f x=i)
   (t:=(univ:Finset V).filter fun v=> C v=i) (fun (x:↥(T:Set V))=> x.1)
   (by intro x hx;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
   (fun _ _ _ _ h=> Subtype.ext h))
end
end PetJan2

/- # Force equality at every pair of positive neighboring Petersen sites. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
private def bd (x y:I→ℚ):ℚ:=∑i:I,∑j:I,if pet i j then x i*y j else 0
private def cut (q:I→ℚ)(Z:Finset I)(i:I):ℚ:=if i∈Z then q i else 0
theorem restrictCost(q:I→ℚ)(S U:Finset I):
 bd (cut q S) (cut q U)=∑i∈S,q i*∑j∈U.filter (fun j=>pet i j),q j:=by
 classical
 have row(i:I):(∑j:I,if pet i j then cut q S i*cut q U j else 0)=
  if i∈S then q i*(∑j∈U.filter (fun j=>pet i j),q j) else 0:=by
   by_cases iS:i∈S
   · simp only[iS,if_true,Finset.mul_sum]
     rw[←sum_filter]
     have f:(univ:Finset I).filter (fun j=>pet i j)=hood i:=rfl
     rw[f]
     simp only[cut,iS,if_true,mul_ite,mul_zero,←sum_filter]
     have uu:(hood i).filter (fun j=>j∈U)=U.filter (fun j=>pet i j):=by ext j;simp [hood,and_comm]
     rw[uu]
   · simp[cut,iS]
 unfold bd;simp_rw[row];simp[←sum_filter]
theorem cutZero(q:I→ℚ)(S:Finset I)(ind:∀i∈S,∀j∈S,pet i j=false):bd (cut q S) (cut q S)=0:=by
 rw[restrictCost];apply sum_eq_zero;intro i hi
 have nil:S.filter (fun j=>pet i j)=∅:=by
   ext j
   constructor
   · intro h;obtain ⟨sj,e⟩:=mem_filter.mp h;rw[ind i hi j sj]at e;contradiction
   · simp
 simp[nil]
theorem graphToHost{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)
 (hom:∀u v,G.Adj u v→ pet (C u) (C v)=true)
 (r:I→ℚ)(box:∀i,0≤ r i ∧ r i≤1)(mass:(∑i:I,ws C i*r i)=(Fintype.card V:ℚ)/2):
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤
 bd (fun i=>ws C i*r i) (fun i=>ws C i*r i)/2:=by
 classical
 let f(i j:I):ℚ:=if pet i j then r i*r j else 0
 have nn(i j:I):0≤ f i j:=by dsimp[f];split <;> first|exact mul_nonneg (box _).1 (box _).1|norm_num
 have compare(u v:V):(if G.Adj u v then r (C u)*r (C v) else 0)≤ f (C u) (C v):=by
   by_cases e:G.Adj u v
   · simp [e,f,hom u v e]
   · simpa[e] using nn (C u) (C v)
 have H:(∑i:I,∑j:I,ws C i*ws C j*f i j)=bd (fun i=>ws C i*r i) (fun i=>ws C i*r i):=by
   unfold bd;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
   by_cases e:pet i j=true <;> simp [f,e] <;> ring
 have bill:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>compare u v))
 rw[fub2 C f,H]at bill
 have pos:0≤ bd (fun i=>ws C i*r i) (fun i=>ws C i*r i):=by
   rw[←H,←fub2 C f];exact sum_nonneg fun u _=>sum_nonneg fun v _=>nn _ _
 apply OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G (fun u=>r (C u)) _ (by linarith only[pos]) (fun u=>box _) _
 · change _≤2*(_/2);linarith only[bill]
 · rw[fub C r,mass]
theorem cutMass(q:I→ℚ)(S:Finset I):(∑i:I,q i*mark S i)=∑i∈S,q i:=by simp[mark,mul_ite,←sum_filter]
theorem weightedDose(q:I→ℚ)(S U:Finset I)(l:ℚ):
 (fun i=>q i*(mark S i+l*mark U i))=(fun i=>1*cut q S i+l*cut q U i):=by
 funext i;by_cases a:i∈S <;> by_cases b:i∈U <;> simp[mark,cut,a,b] <;> ring
theorem bestEqual {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)
 (hom:∀u v,G.Adj u v→ pet (C u) (C v)=true)(np:0<(Fintype.card V:ℚ))(c:Capacity (ws C) (Fintype.card V))
 (extremal:∀S:Finset V,S.card=Fintype.card V/2→(Fintype.card V:ℚ)^2/50≤((G.induce (S:Set V)).edgeSet.ncard:ℚ))
 (t:T)(best:∀i∈full t,ws C i≤ ws C (mate t i)):
 ∀i∈full t,ws C i=0 ∨ ws C i=ws C (mate t i):=by
 classical
 let q:=ws C;let n:ℚ:=Fintype.card V
 let S:=stars (trialStar t);let U:=full t;let p:=am q t;let l:=n/(10*p)
 have b:=fullMin q n (totalWs C) c t
 have hn:0< n:=np
 have bp:n/5≤ p:=b
 have pp:0< p:=by linarith only[bp,hn]
 have lp:0< l:=div_pos hn (by linarith only[pp])
 have le:l≤1:=(div_le_one (by linarith only[pp])).mpr (by linarith only[bp,hn])
 have eq:l*p=n/10:=by dsimp[l];field_simp <;> ring
 have dis:Disjoint S U:=(globalShape t).1
 let r:=fun i=>mark S i+l*mark U i
 have bx(i:I):0≤ r i ∧ r i≤1:=by
   by_cases a:i∈S
   · have b0:i∉U:=fun y=>disjoint_left.mp dis a y
     simp[r,mark,a,b0]
   · by_cases bi:i∈U <;> simp[r,mark,a,bi,lp.le,le]
 have mass:(∑i:I,q i*r i)=n/2:=by
   have per(i:I):q i*r i=q i*mark S i+l*(q i*mark U i):=by dsimp[r];ring
   simp_rw[per];rw[sum_add_distrib,←mul_sum,cutMass,cutMass]
   change starMass q (trialStar t)+l*p=n/2;rw[starsEq q n (totalWs C) c,eq];ring
 obtain ⟨A,aa,ceil⟩:=graphToHost G C hom r bx mass
 have floor:=extremal A aa
 have mix:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.mixCost PG (cut q U) (cut q S) l 1
 change bd (fun i=>l*cut q U i+1*cut q S i) (fun i=>l*cut q U i+1*cut q S i)=
    l^2*bd (cut q U) (cut q U)+2*l*1*bd (cut q U) (cut q S)+1^2*bd (cut q S) (cut q S) at mix
 have cutEq:(fun i=>q i*r i)=(fun i=>l*cut q U i+1*cut q S i):=by rw[show (fun i=>q i*r i)=(fun i=>1*cut q S i+l*cut q U i) from weightedDose q S U l];funext i;ring
 change _≤ bd (fun i=>q i*r i) (fun i=>q i*r i)/2 at ceil
 rw[cutEq,mix,cutZero q U (trials t).2.2.2.1,cutZero q S (globalShape t).2.2.2,restrictCost] at ceil
 let loss(i:I):ℚ:=q i*(q (mate t i)-q i)
 have charge:(∑i∈U,q i*∑j∈S.filter (fun j=>pet i j),q j)=n/5*p-(∑i∈U,loss i):=by
   change _=n/5*(∑i∈U,q i)-_;rw[mul_sum,←sum_sub_distrib];apply sum_congr rfl
   intro i hi;rw[load q n (totalWs C) c t i hi];dsimp[loss];ring
 rw[charge]at ceil
 have save:0≤∑i∈U,loss i:=sum_nonneg fun i h=>mul_nonneg (by dsimp[q,ws];positivity) (sub_nonneg.mpr (best i h))
 change n^2/50≤_ at floor
 have below:l*(∑i∈U,loss i)≤0:=by nlinarith only[ceil,floor,congrArg (fun z:ℚ=>n*z) eq]
 have lossZero:(∑i∈U,loss i)=0:=by
   apply le_antisymm _ save
   by_contra! h
   exact (not_lt_of_ge (by linarith only[below] : 0≥ l*(∑i∈U,loss i))) (mul_pos lp h)
 intro i hi
 have item:=single_le_sum (f:=loss) (fun j h=>mul_nonneg (by dsimp[q,ws];positivity) (sub_nonneg.mpr (best j h))) hi
 rw[lossZero]at item
 have nn:0≤ loss i:=mul_nonneg (by dsimp[q,ws];positivity) (sub_nonneg.mpr (best i hi))
 have z:=le_antisymm item nn
 change q i*(q (mate t i)-q i)=0 at z
 rcases mul_eq_zero.mp z with h|h
 · exact Or.inl h
 · exact Or.inr (by change q i=q (mate t i);linarith only[h])
end
end PetJan2

/- # The loss in a least-weight outside matching controls every neighboring difference. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
private def nearCap (q:I→ℚ):Prop:=∀Z:Finset I,(∀i∈Z,∀j∈Z,pet i j=false)→(∑i∈Z,q i)≤40007/100000
private def lowerTrial (q:I→ℚ):Prop:=∀r:I→ℚ,(∀i,0≤ r i ∧ r i≤1)→(∑i:I,q i*r i)=1/2→
 1/25-1/50000≤ bd (fun i=> q i*r i) (fun i=> q i*r i)
theorem starNear(q:I→ℚ)(tot:∑i:I,q i=1)(c:nearCap q)(a:Fin 5):39972/100000≤ starMass q a ∧ starMass q a≤40007/100000:=by
 have le(k:Fin 5):starMass q k≤40007/100000:=c _ (triStars k)
 have rest:=sum_le_sum (s:=(univ:Finset (Fin 5)).erase a) (fun k _=> le k)
 have sz:((univ:Finset (Fin 5)).erase a).card=4:=by rw[card_erase_of_mem (mem_univ _)];decide
 rw[sum_const,sz,nsmul_eq_mul]at rest
 have eq:=sum_erase_add (univ:Finset (Fin 5)) (starMass q) (mem_univ a)
 rw[starMean,tot]at eq
 exact ⟨by linarith only[eq,rest],le a⟩
theorem nearHoods(q:I→ℚ)(tot:∑i:I,q i=1)(c:nearCap q)(i:I):
 q i+19986/100000≤ neighbors q i ∧ neighbors q i≤ q i+20056/100000:=by
 have b:=hoodIdentity q 1 tot i
 have l:=sum_le_sum (s:=ends i) (fun a _=>(starNear q tot c a).1)
 have u:=sum_le_sum (s:=ends i) (fun a _=>(starNear q tot c a).2)
 simp only[sum_const,twoEnds,nsmul_eq_mul]at l u
 dsimp[neighbors];norm_num at l u;constructor <;> linarith only[b,l,u]
theorem siteNear(q:I→ℚ)(tot:∑i:I,q i=1)(c:nearCap q)(i:I):q i≤20021/100000:=by
 have a:=c _ (triHood i)
 have b:=(nearHoods q tot c i).1
 dsimp[neighbors]at b;linarith only[a,b]
theorem budgetNear(q:I→ℚ)(nn:∀i,0≤ q i)(tot:∑i:I,q i=1)(c:nearCap q)(law:lowerTrial q)
 (t:T)(best:∀i∈full t,q i≤ q (mate t i)):
 ∀i∈full t,q i*(q (mate t i)-q i)≤1/2000:=by
 classical
 let S:=stars (trialStar t);let U:=full t;let p:=am q t;let s:=starMass q (trialStar t)
 let l:ℚ:=(1/2-s)/p
 have sb:39972/100000≤ s ∧ s≤40007/100000:=starNear q tot c _
 obtain ⟨sd,ss,uni,_⟩:=globalShape t
 have fb:Disjoint (full t) (back t):=disjoint_left.mpr ((trials t).2.2.1)
 have total:(∑i∈stars (trialStar t),q i)+(∑i∈full t,q i)+(∑i∈back t,q i)=1:=by
   rw[←sum_union sd,←sum_union (Finset.disjoint_union_left.mpr ⟨ss,fb⟩),uni,tot]
 change s+p+_=1 at total
 have cb:=c (back t) (trials t).2.2.2.2.1
 have pu:p≤40007/100000:=c _ (trials t).2.2.2.1
 have pl:19986/100000≤ p:=by linarith only[total,cb,sb.2]
 have pp:0< p:=by linarith only[pl]
 have le:l≤1:=(div_le_one pp).mpr (by linarith only[pl,sb.1])
 have lp:249/1000≤ l:=(le_div_iff₀ pp).mpr (by linarith only[pu,sb.2])
 have lnn:0≤ l:=by linarith only[lp]
 have eq:l*p=1/2-s:=by dsimp only[l];field_simp
 let r:=fun i=> mark S i+l*mark U i
 have bx(i:I):0≤ r i ∧ r i≤1:=by
   by_cases a:i∈S
   · have no:i∉U:=fun y=> disjoint_left.mp sd a y
     simp[r,mark,a,no]
   · by_cases bi:i∈U <;> simp[r,mark,a,bi,lnn,le]
 have mass:(∑i:I,q i*r i)=1/2:=by
   have per(i:I):q i*r i=q i*mark S i+l*(q i*mark U i):=by dsimp[r];ring
   simp_rw[per];rw[sum_add_distrib,←mul_sum,cutMass,cutMass];change s+l*p=1/2;rw[eq];ring
 have h:=law r bx mass
 have mix:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.mixCost PG (cut q U) (cut q S) l 1
 change bd (fun i=> l*cut q U i+1*cut q S i) (fun i=> l*cut q U i+1*cut q S i)=
    l^2*bd (cut q U) (cut q U)+2*l*1*bd (cut q U) (cut q S)+1^2*bd (cut q S) (cut q S) at mix
 have cutEq:(fun i=> q i*r i)=(fun i=> l*cut q U i+1*cut q S i):=by rw[show (fun i=> q i*r i)=(fun i=>1*cut q S i+l*cut q U i) from weightedDose q S U l];funext i;ring
 rw[cutEq,mix,cutZero q U (trials t).2.2.2.1,cutZero q S (globalShape t).2.2.2,restrictCost] at h
 let loss(i:I):ℚ:=q i*(q (mate t i)-q i)
 have cost:(∑i∈U,q i*∑j∈S.filter (fun j=> pet i j),q j)≤20056/100000*p-(∑i∈U,loss i):=by
   change _≤20056/100000*(∑i∈U,q i)-_;rw[mul_sum,←sum_sub_distrib];apply sum_le_sum
   intro i hi
   obtain ⟨m,hp,_,_⟩:=partnerEq t i hi
   have ns:mate t i∉S:=fun a=> disjoint_left.mp ss a m
   have b:=(nearHoods q tot c i).2
   dsimp only[neighbors]at b;rw[hp,sum_insert (fun h=> ns (mem_filter.mp h).1)]at b
   have z:=mul_le_mul_of_nonneg_left b (nn i)
   dsimp only[loss,S];nlinarith only[z]
 have totalLoss:l*(∑i∈U,loss i)≤(1/2-s)*(20056/100000)-(1/50-1/100000):=by
   have prod:=mul_le_mul_of_nonneg_left cost lnn;nlinarith only[h,prod,eq]
 have bn(i:I)(hi:i∈U):0≤ loss i:=mul_nonneg (nn i) (sub_nonneg.mpr (best i hi))
 intro i hi
 have single:=single_le_sum (f:=loss) bn hi
 change loss i≤1/2000
 by_contra! contra
 have large:(249/1000)*(1/2000)< l*(∑i∈U,loss i):=calc
   _≤ l*(1/2000):=mul_le_mul_of_nonneg_right lp (by norm_num)
   _< l*loss i:=mul_lt_mul_of_pos_left contra (by linarith only[lp])
   _≤_:=mul_le_mul_of_nonneg_left single lnn
 linarith only[large,totalLoss,sb.1]
theorem almostDirected(q:I→ℚ)(nn:∀i,0≤ q i)(tot:∑i:I,q i=1)(c:nearCap q)(law:lowerTrial q):directed q:=by
 intro i j ij
 obtain ⟨a,rows⟩:=rowCovers i j ij
 obtain ⟨t,ct,sm⟩:=bestTrial q a
 rcases rows t ct with ⟨hi,v⟩|⟨hj,v⟩
 · simpa only[v] using budgetNear q nn tot c law t sm i hi
 · have z:=sm j hj;rw[v]at z
   have nz:=mul_nonpos_of_nonneg_of_nonpos (nn i) (sub_nonpos.mpr z)
   linarith only[nz]
end
end PetJan2

/- # Exact support rigidity for the weighted Petersen problem. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
theorem weightsClass(q:I→ℚ)(n:ℚ)(hn:0< n)(positive:∀i,0≤ q i)(tot:∑i:I,q i=n)
 (c:Capacity q n)(paired:∀i j,pet i j=true→0< q i→0< q j→ q i=q j):
 (∀i:I,q i=n/10) ∨ ∃k:Fin 12,∀i:I,q i=if i∈cycleSet k then n/5 else 0:=by
 classical
 have localPair(i j:I)(adj:j∈hood i)(ip:0< q i)(jp:0< q j):q i=q j:=
   paired i j (mem_filter.mp adj).2 ip jp
 have values(i:I)(ip:0< q i):q i=n/10 ∨ q i=n/5:=by
   let Z:Finset I:=(hood i).filter (fun j=>0< q j)
   have id:(∑j∈hood i,q j)=(Z.card:ℚ)*q i:=by
     calc _=∑j∈hood i,if 0< q j then q i else 0:=by
            apply sum_congr rfl;intro j hj
            by_cases p:0< q j
            · simpa only[p,if_true] using (localPair i j hj ip p).symm
            · simpa only[p,if_false] using le_antisymm (le_of_not_gt p) (positive j)
          _=_:=by simp [←sum_filter,Z]
   rw[hoodMass q n tot c i]at id
   have h:=card_le_card (filter_subset (fun j=>0< q j) (hood i));rw[hoodThree]at h
   change Z.card≤3 at h
   have v:Z.card=0 ∨ Z.card=1 ∨ Z.card=2 ∨ Z.card=3:=by omega
   rcases v with v|v|v|v <;> rw[v]at id <;> norm_num at id
   · exfalso;linarith only[id,hn,ip]
   · exfalso;linarith only[id,hn]
   · right;linarith only[id]
   · left;linarith only[id]
 have propagate(i j:I)(v:q i=n/10)(adj:j∈hood i):q j=n/10:=by
   have ip:0< q i:=by linarith only[v,hn]
   have b(z:I)(hz:z∈hood i):q z≤ q i:=by
     by_cases u:0< q z
     · exact (localPair i z hz ip u).symm.le
     · exact (le_of_not_gt u).trans ip.le
   have le:=b j adj
   by_contra h
   have lt:q j< q i:=lt_of_le_of_ne le (fun x=>h (x.trans v))
   have less:=sum_lt_sum (s:=hood i) (fun z hz=>b z hz) ⟨j,adj,lt⟩
   rw[hoodMass q n tot c i,sum_const,hoodThree,v]at less
   norm_num at less
   linarith only[less]
 by_cases site:∃i:I,q i=n/10
 · obtain ⟨i,hi⟩:=site
   left;intro j
   rcases closeTwo i j with x|adj|⟨k,ik,kj⟩
   · simpa [←x] using hi
   · exact propagate i j hi adj
   · exact propagate k j (propagate i k hi ik) kj
 right
 let Z:Finset I:=univ.filter (fun i=>0< q i)
 have uni(i:I):q i=(if i∈Z then n/5 else 0):=by
   by_cases p:0< q i
   · have x: q i=n/5:= (values i p).resolve_left (fun h=>site ⟨i,h⟩)
     simp[Z,p,x,hn]
   · simp only[Z,mem_filter,mem_univ,true_and,p,if_false];exact le_antisymm (le_of_not_gt p) (positive i)
 have starsTwo(a:Fin 5): (Z∩stars a).card=2:=by
   have eq:=starsEq q n tot c a
   unfold starMass at eq;simp_rw[uni]at eq
   rw[←sum_filter]at eq
   have h:(stars a).filter (fun i=>i∈Z)=Z∩stars a:=by ext i;simp[and_comm]
   rw[h,sum_const,nsmul_eq_mul]at eq
   have nz:n/5≠0:=ne_of_gt (by linarith only[hn])
   have card:((Z∩stars a).card:ℚ)=2:=mul_right_cancel₀ nz (by linarith only[eq] : ((Z∩stars a).card:ℚ)*(n/5)=2*(n/5))
   exact_mod_cast card
 obtain ⟨k,hk⟩:=cycleCensus Z starsTwo
 exact ⟨k,fun i=>by rw[←hk];exact uni i⟩
theorem globalWeights {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tri:G.CliqueFree 3)(C:V→ I)(hom:∀u v,G.Adj u v→ pet (C u) (C v)=true)(np:0<(Fintype.card V:ℚ))
 (extremal:∀S:Finset V,S.card=Fintype.card V/2→(Fintype.card V:ℚ)^2/50≤((G.induce (S:Set V)).edgeSet.ncard:ℚ)):
 (∀i:I,ws C i=(Fintype.card V:ℚ)/10) ∨
 ∃k:Fin 12,∀i:I,ws C i=if i∈cycleSet k then (Fintype.card V:ℚ)/5 else 0:=by
 classical
 let q:=ws C;let n:ℚ:=Fintype.card V
 have ca:Capacity q n:=fun Z h=>capMass G tri C hom extremal Z h
 apply weightsClass q n np (fun i=>by dsimp[q,ws];positivity) (totalWs C) ca
 intro i j ij posi posj
 obtain ⟨a,rows⟩:=rowCovers i j ij
 obtain ⟨t,ct,sm⟩:=bestTrial q a
 have paired:=bestEqual G C hom np ca extremal t sm
 rcases rows t ct with ⟨hi,v⟩|⟨hj,v⟩
 · simpa only[v] using (paired i hi).resolve_left (ne_of_gt posi)
 · exact (by simpa only[v] using (paired j hj).resolve_left (ne_of_gt posj) : q j=q i).symm
end
end PetJan2

/- # Characterization of local equality and the edit-distance margin. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
theorem leSum {K:Type}[Fintype K](f:K→ℚ)(nn:∀x,0≤ f x)(x:K):f x≤∑y:K,f y:=by
 classical
 exact single_le_sum (f:=f) (fun y _=> nn y) (mem_univ x)
theorem leSum2 {V:Type}[Fintype V](f:V→ V→ℚ)(nn:∀u v,0≤ f u v)(u v:V):f u v≤ sum2 f:=
 (leSum (f u) (nn u) v).trans (leSum (fun x=>∑y:V,f x y) (fun x=> sum_nonneg fun y _=> nn x y) u)
variable {V:Type}[Fintype V][DecidableEq V]
theorem rigid(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 (hn:0<(Fintype.card V:ℚ))(sz:∀i,(Fintype.card V:ℚ)/12≤ ws C i)
 (degree:∀u,(∑v:V,bad G C u v)≤(Fintype.card V:ℚ)/160)
 (extremal:∀S:Finset V,S.card=Fintype.card V/2→(Fintype.card V:ℚ)^2/50≤((G.induce (S:Set V)).edgeSet.ncard:ℚ)):
 (∀i,10*ws C i=(Fintype.card V:ℚ)) ∧ ∀u v,G.Adj u v↔pet (C u) (C v)=true:=by
 classical
 let q:=ws C;let n:ℚ:=Fintype.card V
 obtain ⟨S,ss,se⟩:=trueHalf G tri C hn sz degree
 have eq:=extremal S ss
 have mn(u v:V):0≤ miss G C u v:=by unfold miss;split <;> norm_num
 have bn(u v:V):0≤ bad G C u v:=by unfold bad;split <;> norm_num
 have a:0≤ sum2 (miss G C):=sum_nonneg fun u _=> sum_nonneg fun v _=> mn u v
 have b:0≤ sum2 (bad G C):=sum_nonneg fun u _=> sum_nonneg fun v _=> bn u v
 have e:0≤ sum2 (innerBad G C):=sum_nonneg fun u _=> sum_nonneg fun v _=> by unfold innerBad;split <;> norm_num
 have non:0≤ spread q n:=sum_nonneg fun _ _=> sq_nonneg _
 change _≤ n^2/50-spread q n/120-_ at se
 change n^2/50≤_ at eq
 have mz:sum2 (miss G C)=0:=by linarith only[se,eq,non,a]
 have vz:spread q n=0:=by linarith only[se,eq,non,a]
 have ab:=account G tri C hn sz degree
 have bz:sum2 (bad G C)=0:=by linarith only[ab,mz,b,e]
 constructor
 · have ex:=sharpSpread q n (totalWs C)
   change spread q n=_ at ex
   have sn:0≤∑a:Fin 5,(starMass q a-2*n/5)^2:=sum_nonneg fun _ _=> sq_nonneg _
   intro i
   have me:=leSum (fun j=>(q j-n/10)^2) (fun _=> sq_nonneg _) i
   change 10*q i=n
   have zz:(q i-n/10)^2=0:=by linarith only[ex,vz,sn,me,sq_nonneg (q i-n/10)]
   have z:=sq_eq_zero_iff.mp zz
   linarith only[z]
 · intro u v
   constructor
   · intro g
     cases k:pet (C u) (C v)
     · have x:=leSum2 (bad G C) bn u v
       rw[bz] at x;norm_num [bad,g,k] at x
     · rfl
   · intro k;by_contra z
     have x:=leSum2 (miss G C) mn u v
     rw[mz] at x;norm_num[miss,k,z] at x
theorem editDistance (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 (hn:0<(Fintype.card V:ℚ))(sz:∀i,(Fintype.card V:ℚ)/12≤ ws C i)
 (degree:∀u,(∑v:V,bad G C u v)≤(Fintype.card V:ℚ)/160)(ε:ℚ)
 (nearly:∀S:Finset V,S.card=Fintype.card V/2→(Fintype.card V:ℚ)^2/50-ε≤((G.induce (S:Set V)).edgeSet.ncard:ℚ)):
 sum2 (miss G C)+sum2 (bad G C)≤345*ε ∧
 (∑i:I,(ws C i-(Fintype.card V:ℚ)/10)^2)+(∑a:Fin 5,(starMass (ws C) a-2*(Fintype.card V:ℚ)/5)^2)≤30*ε:=by
 classical
 obtain ⟨S,ss,se⟩:=trueHalf G tri C hn sz degree
 have near:=nearly S ss
 have acc:=account G tri C hn sz degree
 have mm:0≤ sum2 (miss G C):=sum_nonneg fun u _=> sum_nonneg fun v _=> by unfold miss;split <;> norm_num
 have dd:0≤ sum2 (innerBad G C):=sum_nonneg fun u _=> sum_nonneg fun v _=> by unfold innerBad;split <;> norm_num
 have nn:0≤ spread (ws C) (Fintype.card V):=sum_nonneg fun _ _=> sq_nonneg _
 have ex:=sharpSpread (ws C) _ (totalWs C);change spread (ws C) (Fintype.card V)=_ at ex
 constructor <;> linarith only[acc,nn,se,near,ex,dd,mm]
end
end PetJan2

/- # Extremality leaves no missing legal edges, including the C5-support case. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
private def cycleMark(k:Fin 12)(i:I):ℚ:=if i∈cycleSet k then 1 else 0
private def cTrial(k:Fin 12)(t:Fin 5)(i:I):ℚ:=portion t (label k i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem cTrials : ∀k:Fin 12,∀t:Fin 5,(∑i:I,cycleMark k i*cTrial k t i)=5/2 ∧
 bd (fun i=>cycleMark k i*cTrial k t i) (fun i=>cycleMark k i*cTrial k t i)=1:=by decide +kernel
theorem hasMass{V:Type}[Fintype V](C:V→ I)(v:V):0< ws C (C v):=by
 classical
 unfold ws; exact_mod_cast (card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ : 0<((univ:Finset V).filter fun u=>C u=C v).card)
theorem scaleBD(f g:I→ℚ)(a b:ℚ):bd (fun i=>a*f i) (fun i=>b*g i)=(a*b)*bd f g:=by
 unfold bd; simp only[mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases e:pet i j=true <;> simp[e] <;> ring
theorem noMissingPaid{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)
 (hom:∀u v,G.Adj u v→ pet (C u) (C v)=true)
 (extremal:∀S:Finset V,S.card=Fintype.card V/2→(Fintype.card V:ℚ)^2/50≤((G.induce (S:Set V)).edgeSet.ncard:ℚ))
 (r:I→ℚ)(box:∀i,0≤ r i ∧ r i≤1)(mass:(∑i:I,ws C i*r i)=(Fintype.card V:ℚ)/2)
 (exactCost:bd (fun i=>ws C i*r i) (fun i=>ws C i*r i)=(Fintype.card V:ℚ)^2/25)
 (u v:V)(allowed:pet (C u) (C v)=true)(ru:0< r (C u))(rv:0< r (C v)):G.Adj u v:=by
 classical
 by_contra absent
 let a(x y:V):ℚ:=if G.Adj x y then r (C x)*r (C y) else 0
 let f(i j:I):ℚ:=if pet i j then r i*r j else 0
 have nn(x y:V):0≤ a x y:=by dsimp[a];split <;> first|exact mul_nonneg (box _).1 (box _).1|norm_num
 have le(x y:V):a x y≤ f (C x) (C y):=by
   by_cases e:G.Adj x y
   · simp [a,f,e,hom x y e]
   · by_cases ef:pet (C x) (C y)=true <;> simp[a,f,e,ef,mul_nonneg (box _).1 (box _).1]
 have strict:a u v< f (C u) (C v):=by simpa[a,f,absent,allowed] using mul_pos ru rv
 have row:(∑y:V,a u y)<∑y:V,f (C u) (C y):=sum_lt_sum (fun y _=>le u y) ⟨v,mem_univ _,strict⟩
 have gt: (∑x:V,∑y:V,a x y)<∑x:V,∑y:V,f (C x) (C y):=sum_lt_sum
   (fun x _=>sum_le_sum (fun y _=>le x y)) ⟨u,mem_univ _,row⟩
 have H:(∑i:I,∑j:I,ws C i*ws C j*f i j)=bd (fun i=>ws C i*r i) (fun i=>ws C i*r i):=by
   unfold bd;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
   by_cases e:pet i j=true <;> simp[f,e] <;> ring
 rw[fub2 C f,H,exactCost]at gt
 have nA:0≤(∑x:V,∑y:V,a x y):=sum_nonneg fun x _=>sum_nonneg fun y _=>nn _ _
 obtain ⟨S,ss,se⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G (fun x=>r (C x)) ((∑x:V,∑y:V,a x y)/2)
   (by linarith only[nA]) (fun x=>box _) (by rw[fub C r,mass]) (by change _≤2*((∑x:V,∑y:V,a x y)/2);linarith)
 linarith only[gt,extremal S ss,se]
theorem globalActual {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tri:G.CliqueFree 3)(C:V→ I)(hom:∀u v,G.Adj u v→ pet (C u) (C v)=true)(hp:0<(Fintype.card V:ℚ))
 (extremal:∀S:Finset V,S.card=Fintype.card V/2→(Fintype.card V:ℚ)^2/50≤((G.induce (S:Set V)).edgeSet.ncard:ℚ)):
 ((∀i:I,ws C i=(Fintype.card V:ℚ)/10) ∨ ∃k:Fin 12,∀i:I,ws C i=if i∈cycleSet k then (Fintype.card V:ℚ)/5 else 0)
 ∧ ∀u v,G.Adj u v↔pet (C u) (C v)=true:=by
 classical
 have weights:=globalWeights G tri C hom hp extremal
 refine ⟨weights,?_⟩
 rcases weights with bal|⟨k,bal⟩
 · refine (rigid G tri C hp (fun i=>by rw[bal i];linarith only[hp]) ?_ extremal).2
   intro u
   have per(v:V):bad G C u v=0:=by
     by_cases e:G.Adj u v <;> simp[bad,e,hom,imp_false]
   simp_rw[per];simp;positivity
 intro u v
 refine ⟨hom u v,?_⟩
 intro e
 have occ(x:V):C x∈cycleSet k:=by
   by_contra missing
   have pos:=hasMass C x
   rw[bal (C x),if_neg missing]at pos;exact (lt_irrefl _ pos)
 have cc:=eCyc k (C u) (occ u) (C v) (occ v)
 obtain ⟨t,ru,rv⟩:=cycHit (label k (C u)) (label k (C v)) (cc.symm.trans e)
 let n:ℚ:=Fintype.card V
 let a:ℚ:=n/5
 have vq(i:I):ws C i*cTrial k t i=a*(cycleMark k i*cTrial k t i):=by
   rw[bal i];by_cases h:i∈cycleSet k <;> simp[cycleMark,h,a,n]
 apply noMissingPaid G C hom extremal (cTrial k t) (fun i=>fits t _) _ _ u v e ru rv
 · simp_rw[vq];rw[←mul_sum,(cTrials k t).1];dsimp[a,n];ring
 · simp_rw[vq];rw[scaleBD,(cTrials k t).2];dsimp[a,n];ring
end
end PetJan2

/- # A cheap set of forbidden edges cannot hide an oversized independent set of labels. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V]
private def solved (G:SimpleGraph V):Prop:=∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
private def sl (C:V→ I)(i:I):ℚ:=ws C i/(Fintype.card V:ℚ)
theorem slTotal(C:V→ I)(hn:0<(Fintype.card V:ℚ)):(∑i:I,sl C i)=1:=by unfold sl;rw[←sum_div,totalWs,div_self (ne_of_gt hn)]
theorem slNonneg(C:V→ I)(i:I):0≤ sl C i:=by unfold sl ws;positivity
theorem labelSum(C:V→ I)(Z:Finset I):(∑i∈Z,ws C i)=((univ:Finset V).filter fun v=> C v∈Z).card:=by
 have mass:=fub C (fun i=> if i∈Z then (1:ℚ) else 0)
 change (∑v:V,if C v∈Z then (1:ℚ) else 0)=_ at mass
 simp only[mul_ite,mul_one,mul_zero,←sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter]at mass
 exact mass.symm
theorem billNat(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I):
 sum2 (bad G C)=(∑u:V,(countBad G C u).card:ℕ):=by unfold sum2;simp only[badDegree,Nat.cast_sum]
theorem onlyIllegal(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(Y:Finset V)(ind:∀u∈Y,∀v∈Y,pet (C u) (C v)=false):
 2*((G.induce (Y:Set V)).edgeSet.ncard:ℚ)≤ sum2 (bad G C):=by
 have b:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount G Y
 rw[←b]
 change (∑u:V,∑v:V,if G.Adj u v then (if u∈Y then (1:ℚ) else 0)*(if v∈Y then 1 else 0) else 0)≤_
 apply sum_le_sum;intro u _;apply sum_le_sum;intro v _
 by_cases hu:u∈Y <;> by_cases hv:v∈Y <;> by_cases e:G.Adj u v
 all_goals first|simp[hu,hv,e,bad,ind u hu v hv]|(simp only[hu,hv,e,if_true,if_false,mul_one,mul_zero,zero_mul,bad];split <;> norm_num)
theorem nearCapActual(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)(hn:0<(Fintype.card V:ℚ))
 (edit:50000*sum2 (bad G C)≤(Fintype.card V:ℚ)^2)(counter:¬solved G):nearCap (sl C):=by
 classical
 intro Z ind
 let U:Finset V:=(univ:Finset V).filter fun v=> C v∈Z
 let n:ℚ:=Fintype.card V
 have npos:0< n:=hn
 have allU(u:V)(hu:u∈U)(v:V)(hv:v∈U):pet (C u) (C v)=false:=ind _ (mem_filter.mp hu).2 _ (mem_filter.mp hv).2
 unfold sl
 rw[←sum_div,labelSum]
 change (U.card:ℚ)/n≤40007/100000
 apply (div_le_iff₀ npos).mpr
 by_contra! fail
 by_cases big:Fintype.card V/2≤ U.card
 · obtain ⟨T,sub,sz⟩:=exists_subset_card_eq big
   have b:=onlyIllegal G C T (fun u hu v hv=> allU u (sub hu) v (sub hv))
   have e:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by nlinarith only[b,edit,sq_nonneg (Fintype.card V:ℚ)]
   exact counter ⟨T,sz,by exact_mod_cast e⟩
 have lo:2*Fintype.card V≤5*U.card:=by
   have q:2*(Fintype.card V:ℚ)≤5*(U.card:ℚ):=by change 2*n≤_;linarith only[fail,npos]
   exact_mod_cast q
 apply counter
 apply OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed G tri U lo (le_of_not_ge big)
 have b:=onlyIllegal G C U allU
 have gap:=mul_nonneg (show 0≤(U.card:ℚ)-(40007/100000)*n by linarith only[fail])
   (show 0≤(U.card:ℚ)-(9993/100000)*n by linarith only[fail,npos])
 change 50000*sum2 (bad G C)≤ n^2 at edit
 change _+(U.card:ℚ)*(n/2-U.card)/2≤ n^2/50
 nlinarith only[gap,b,edit,sq_nonneg n]
end
end PetJan2

/- # Lower trial law imposed by a counterexample after counting all illegal ordered pairs once. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
theorem nearLawActual{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(hn:0<(Fintype.card V:ℚ))
 (edit:50000*sum2 (bad G C)≤(Fintype.card V:ℚ)^2)(counter:¬solved G):lowerTrial (sl C):=by
 classical
 intro r box mass
 let n:ℚ:=Fintype.card V
 let a(x y:V):ℚ:=if G.Adj x y then r (C x)*r (C y) else 0
 let f(i j:I):ℚ:=if pet i j then r i*r j else 0
 have nn(x y:V):0≤ a x y:=by dsimp[a];split <;> first|exact mul_nonneg (box _).1 (box _).1|norm_num
 have le(x y:V):a x y≤ f (C x) (C y)+bad G C x y:=by
   have prod:=mul_nonneg (box (C x)).1 (box (C y)).1
   have cap:=mul_le_mul (box (C x)).2 (box (C y)).2 (box (C y)).1 (by norm_num : (0:ℚ)≤1)
   by_cases e:G.Adj x y <;> cases p:pet (C x) (C y) <;> simp[a,f,bad,e,p,prod] <;> linarith only[prod,cap]
 have H:(∑i:I,∑j:I,ws C i*ws C j*f i j)=bd (fun i=> ws C i*r i) (fun i=> ws C i*r i):=by
   unfold bd;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
   by_cases e:pet i j=true <;> simp[f,e] <;> ring
 have bill:=sum_le_sum (s:=(univ:Finset V)) (fun x _=> sum_le_sum (s:=(univ:Finset V)) (fun y _=> le x y))
 simp only[sum_add_distrib]at bill
 rw[fub2 C f,H]at bill
 let A:=∑x:V,∑y:V,a x y
 have non:0≤ A:=sum_nonneg fun x _=> sum_nonneg fun y _=> nn x y
 have sc(i:I):ws C i*r i=n*(sl C i*r i):=by dsimp[sl,n];field_simp <;> ring
 have mm:(∑x:V,r (C x))=n/2:=by rw[fub C r];simp_rw[sc];rw[←mul_sum,mass];ring
 obtain ⟨S,ss,se⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G (fun x=> r (C x)) (A/2)
  (by linarith only[non]) (fun x=> box _) mm.ge (by change A≤2*(A/2);linarith)
 have outside:(Fintype.card V)^2<50*(G.induce (S:Set V)).edgeSet.ncard:=lt_of_not_ge (fun z=> counter ⟨S,ss,z⟩)
 have outsideq:n^2<50*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by dsimp[n];exact_mod_cast outside
 change A≤ bd (fun i=> ws C i*r i) (fun i=> ws C i*r i)+sum2 (bad G C) at bill
 have funEq:(fun i=> ws C i*r i)=(fun i=> n*(sl C i*r i)):=funext sc
 rw[funEq,scaleBD]at bill
 change 50000*sum2 (bad G C)≤ n^2 at edit
 have p:0< n*n:=mul_pos hn hn
 apply le_of_mul_le_mul_left (a:=n*n) ?_ p
 nlinarith only[edit,bill,se,outsideq]
end
end PetJan2

/- # Counterexample forcing near-complete, near-balanced Petersen structure. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V]
theorem rawPriceBound (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)
 (hn:0<(Fintype.card V:ℚ))(sz:∀i,(Fintype.card V:ℚ)/12≤ ws C i):
 ∃ S:Finset V,S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)
    ≤(Fintype.card V:ℚ)^2/50-spread (ws C) (Fintype.card V)/120-sum2 (miss G C)/30+sum2 (bad G C)/5+sum2 (innerBad G C)/10:=by
 classical
 let q:=ws C;let n:ℚ:=Fintype.card V;let d:=dose q n
 let J (i j:I):ℚ:=if pet i j then gram d i j else 0
 let A(t:T):ℚ:=∑u:V,∑v:V,if G.Adj u v then d t (C u)*d t (C v) else 0
 let L:=n^2/50-spread q n/120-sum2 (miss G C)/30+sum2 (bad G C)/5+sum2 (innerBad G C)/10
 have tot:(∑i:I,q i)=n:=totalWs C
 have np:0< n:=hn
 have qp(i:I):0< q i:=by have b:=sz i;change n/12≤ q i at b;linarith
 have cmp(t:T)(i:I):env (1/3) t i≤ d t i ∧ d t i≤ env 1 t i:=bounds q np tot sz t i
 have dn(t:T)(i:I):0≤ d t i:=(envNN (by norm_num : (0:ℚ)≤1/3) t i).trans (cmp t i).1
 have du(t:T)(i:I):d t i≤1:=(cmp t i).2.trans (envOne t i)
 have mass(t:T):(∑v:V,d t (C v))=n/2:=by
   rw[fub C (d t)];change (∑i:I,q i*dose q n t i)=n/2
   simp_rw[massEq q n qp];exact totalCap q n t
 have sale(i j:I):(pet i j=true→(8:ℚ)/3≤ gram d i j) ∧ (pet i j=false→ gram d i j≤ if i=j then 24 else 16):=by
   obtain ⟨le,ge⟩:=endpoints i j
   constructor
   · exact fun h=>(le h).trans (gramMono _ _ (envNN (by norm_num)) (fun t k=>(cmp t k).1) i j)
   · exact fun h=>(gramMono _ _ dn (fun t k=>(cmp t k).2) i j).trans (ge h)
 have point(u v:V):(if G.Adj u v then gram d (C u) (C v) else 0)+(8/3)*miss G C u v ≤
      J (C u) (C v)+16*bad G C u v+8*innerBad G C u v:=by
   by_cases e:G.Adj u v
   · cases k:pet (C u) (C v)
     · have b:=(sale (C u) (C v)).2 k
       by_cases eq:C u=C v <;> simp [J,miss,bad,innerBad,e,k,eq,petLoop] at b ⊢ <;> linarith only[b]
     · have ne:C u≠C v:=by intro he;rw[he,petLoop] at k;contradiction
       simp [J,miss,bad,innerBad,e,k,ne]
   · cases k:pet (C u) (C v)
     · simp[J,miss,bad,innerBad,e,k]
     · simpa[J,miss,bad,innerBad,e,k] using (sale (C u) (C v)).1 k
 have graph:(∑t:T,A t)=∑u:V,∑v:V,if G.Adj u v then gram d (C u) (C v) else 0:=by
   dsimp only[A];rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap]
   apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
   by_cases e:G.Adj u v <;> simp[gram,e]
 have wcell(i j:I):q i*q j*J i j=
  ∑t:T,if pet i j then cap q n t i*cap q n t j else 0:=by
   by_cases e:pet i j=true
   · simp only[J,e,if_true,gram,mul_sum,←massEq q n qp]
     apply sum_congr rfl;intro t _;dsimp only[d];ring
   · simp [J,e]
 have fullCharge:(∑u:V,∑v:V,J (C u) (C v))=8*n^2/5-(2/3)*spread q n:=by
   rw[fub2 C J]
   change (∑i:I,∑j:I,q i*q j*J i j)=_
   simp_rw[wcell];rw[←OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap]
   simp_rw[costCap];exact aggregate q n tot
 have linear:(∑t:T,A t)≤80*L:=by
   have bill:=sum_le_sum (s:=(univ:Finset V)) (fun u _=> sum_le_sum (s:=(univ:Finset V)) (fun v _=> point u v))
   simp only[sum_add_distrib,←mul_sum] at bill
   rw[←graph,fullCharge] at bill
   dsimp only[L,sum2] at ⊢
   linarith only[bill]
 have avg:∃t:T,A t≤2*L:=by
   by_contra! h
   have b:=sum_lt_sum_of_nonempty (s:=(univ:Finset T)) univ_nonempty (fun t _=> h t)
   simp only[sum_const,card_univ,nsmul_eq_mul]at b
   rw[show Fintype.card T=40 by decide]at b
   norm_num at b;linarith only[b,linear]
 obtain ⟨t,h⟩:=avg
 have non:0≤ A t:=sum_nonneg fun u _=> sum_nonneg fun v _=> by split <;> first|exact mul_nonneg (dn t _) (dn t _)|norm_num
 exact OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G (fun u=> d t (C u)) L
   (by linarith only[non,h]) (fun u=>⟨dn t _,du t _⟩) (mass t).ge h
theorem rawForced(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)
 (hn:0<(Fintype.card V:ℚ))(sz:∀i,(Fintype.card V:ℚ)/12≤ ws C i)
 (badBound:3000000*sum2 (bad G C)≤(Fintype.card V:ℚ)^2)(counter:¬solved G):
 sum2 (miss G C)≤9*sum2 (bad G C) ∧
  (∀i:I,98*(Fintype.card V:ℚ)/1000≤ ws C i ∧ ws C i≤102*(Fintype.card V:ℚ)/1000):=by
 classical
 let n:ℚ:=Fintype.card V
 have diag:sum2 (innerBad G C)≤ sum2 (bad G C):=by
   apply sum_le_sum;intro u _;apply sum_le_sum;intro v _
   by_cases e:G.Adj u v <;> by_cases k:C u=C v <;>
    simp [innerBad,bad,e,k,petLoop] <;> split <;> norm_num
 have mi:0≤ sum2 (miss G C):=sum_nonneg fun u _=> sum_nonneg fun v _=>by unfold miss;split <;> norm_num
 have va:0≤ spread (ws C) n:=sum_nonneg fun t _=>sq_nonneg _
 obtain ⟨S,ss,se⟩:=rawPriceBound G C hn sz
 have out:n^2<50*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
   have o:(Fintype.card V)^2<50*(G.induce (S:Set V)).edgeSet.ncard:=lt_of_not_ge (fun h=>counter ⟨S,ss,h⟩)
   dsimp[n];exact_mod_cast o
 change _≤ n^2/50-spread (ws C) n/120-_+_+_ at se
 constructor
 · linarith only[out,se,diag,va]
 · intro i
   have m:=single_le_sum (s:=(univ:Finset I)) (f:=fun i=>(ws C i-n/10)^2) (fun j _=>sq_nonneg _) (mem_univ i)
   have b:=sum_nonneg (s:=(univ:Finset (Fin 5))) (fun a _=>sq_nonneg (starMass (ws C) a-2*n/5))
   have var:=sharpSpread (ws C) n (totalWs C)
   change spread (ws C) n=_ at var
   change 3000000*sum2 (bad G C)≤ n^2 at badBound
   have sq:4*(ws C i-n/10)^2≤36*sum2 (bad G C):=by linarith only[m,b,var,out,se,diag,mi]
   change 98*n/1000≤_ ∧ _≤102*n/1000
   constructor
   · by_contra! h
     have prod:=mul_pos (show 0<(n/10-ws C i)-2*n/1000 by linarith only[h])
          (show 0<(n/10-ws C i)+2*n/1000 by linarith only[h,hn])
     nlinarith only[prod,badBound,sq,sq_nonneg n]
   · by_contra! h
     have prod:=mul_pos (show 0<(ws C i-n/10)-2*n/1000 by linarith only[h])
          (show 0<(ws C i-n/10)+2*n/1000 by linarith only[h,hn])
     nlinarith only[prod,badBound,sq,sq_nonneg n]
end
end PetJan2

/- # Finite classification and witness bounds on the Petersen matching ensemble. -/
namespace PetJan2
open Finset
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem independentPositions : ∀J:Finset I,(∀i∈J,∀j∈J, pet i j=false)→
 (∃i:I,J⊆hood i) ∨ ∃a:Fin 5,J⊆stars a:=by decide +kernel
theorem starsCard : ∀a:Fin 5,(stars a).card=4:=by decide +kernel
theorem trialsAt : ∀a:Fin 5,((univ:Finset T).filter fun t=>trialStar t=a).card=8:=by decide +kernel
set_option maxHeartbeats 6000000 in
theorem legalFour : ∀i j:I,pet i j=true→(4:ℚ)≤ gram (env (1/2)) i j:=by decide +kernel
theorem outsideBoth : ∀k:Fin 12,∀i j:I, pet i j=true→ cyc (extendFive k i) (extendFive k j)=false→
 i∉cycleSet k ∧ j∉cycleSet k:=by decide +kernel
theorem cycleEquation : ∀a b:Fin 5,cyc a b=((a.val+1)%5==b.val || (b.val+1)%5==a.val):=by decide +kernel
end PetJan2

/- # Cleaning the high-discrepancy vertices using the triangle-free condition. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def discrep(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(u:V):ℚ:=(∑v:V,bad G C u v)+∑v:V,miss G C u v
private def exceptional(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(t:ℚ):Finset V:=univ.filter fun u=>t< discrep G C u
theorem discNN(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(u:V):
 0≤(∑v:V,bad G C u v) ∧ 0≤(∑v:V,miss G C u v):=by
 constructor <;> apply sum_nonneg <;> intro v _ <;> first|(unfold bad;split <;> norm_num)|(unfold miss;split <;> norm_num)
theorem smallException(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(hn:0<(Fintype.card V:ℚ))
 (raw:sum2 (miss G C)≤9*sum2 (bad G C))(edit:3000000*sum2 (bad G C)≤(Fintype.card V:ℚ)^2):
 ((exceptional G C ((Fintype.card V:ℚ)/2000)).card:ℚ)≤(Fintype.card V:ℚ)/150:=by
 classical
 let n:ℚ:=Fintype.card V;let Y:=exceptional G C (n/2000)
 have nn(u:V):0≤ discrep G C u:=add_nonneg (discNN G C u).1 (discNN G C u).2
 have part:((Y.card:ℚ)*(n/2000))≤∑u:V,discrep G C u:=by
   have lo:=sum_le_sum (s:=Y) (fun u hu=>(mem_filter.mp hu).2.le)
   have hi:=sum_le_sum_of_subset_of_nonneg (f:=discrep G C) (subset_univ Y) (fun u _ _=>nn u)
   rw[sum_const,nsmul_eq_mul]at lo
   exact lo.trans hi
 have total:(∑u:V,discrep G C u)=sum2 (bad G C)+sum2 (miss G C):=by simp only[discrep,sum_add_distrib,sum2]
 change 3000000*sum2 (bad G C)≤ n^2 at edit
 change (Y.card:ℚ)≤ n/150
 apply le_of_mul_le_mul_right (a:=n) ?_ hn
 nlinarith only[part,total,raw,edit]
private def neighborBin(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(Y:Finset V)(u:V)(i:I):Finset V:=
 univ.filter (fun v=>v∉Y ∧ G.Adj u v ∧ C v=i)
private def heavyLabels(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(Y:Finset V)(t:ℚ)(u:V):Finset I:=
 univ.filter fun i=>t<((neighborBin G C Y u i).card:ℚ)
theorem cardInd(S:Finset V):((S.card:ℕ):ℚ)=∑v:V,if v∈S then (1:ℚ) else 0:=by
 classical
 simp[←sum_filter]
theorem heavyIndependent(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 (t:ℚ)(nt:0≤ t)(u:V):let Y:=exceptional G C t;let H:=heavyLabels G C Y t u
 ∀i∈H,∀j∈H,pet i j=false:=by
 classical
 intro Y H i hi j hj
 by_contra he
 have ij:pet i j=true:=Bool.eq_true_of_not_eq_false he
 have ip:t<((neighborBin G C Y u i).card:ℚ):=(mem_filter.mp hi).2
 have jp:t<((neighborBin G C Y u j).card:ℚ):=(mem_filter.mp hj).2
 have ine:0<(neighborBin G C Y u i).card:=by exact_mod_cast nt.trans_lt ip
 obtain ⟨w,hw⟩:=card_pos.mp ine
 obtain ⟨good,uw,wi⟩:=(mem_filter.mp hw).2
 have g:discrep G C w≤ t:=le_of_not_gt (fun b=>good (mem_filter.mpr ⟨mem_univ _,b⟩))
 have pos:=discNN G C w
 have bill:((neighborBin G C Y u j).card:ℚ)≤∑v:V,miss G C w v:=by
   rw[cardInd];apply sum_le_sum;intro v _
   by_cases f:v∈neighborBin G C Y u j
   · obtain ⟨_,uv,vj⟩:=(mem_filter.mp f).2
     have no:¬G.Adj w v:=fun ee=>tri {u,w,v} (is3Clique_triple_iff.mpr ⟨uw,uv,ee⟩)
     simp[miss,wi,vj,ij,no,f]
   · simp only[f,if_false];unfold miss;split <;> norm_num
 dsimp only[discrep]at g
 linarith only[bill,g,pos.1,jp]
end
end PetJan2

/- # Forty augmented Petersen matching trials avoiding a prescribed star. -/
namespace PetJan2
open Finset
private def adjTotal (N z:ℚ)(h:Fin 5→ℚ)(t:T):ℚ:=N+z-2*h (trialStar t)
private def augDose(q:I→ℚ)(N z:ℚ)(h:Fin 5→ℚ)(t:T):I→ℚ:=dose q (adjTotal N z h t) t
theorem hookMass(h:Fin 5→ℚ):(∑t:T,h (trialStar t))=8*∑a:Fin 5,h a:=by
 classical
 have pick(t:T):h (trialStar t)=∑a:Fin 5,if trialStar t=a then h a else 0:=by simp
 calc
  _=∑t:T,∑a:Fin 5,if trialStar t=a then h a else 0:=sum_congr rfl fun t _=>pick t
  _=∑a:Fin 5,∑t:T,if trialStar t=a then h a else 0:=sum_comm
  _=_:=by rw[mul_sum];apply sum_congr rfl;intro a _;rw[←sum_filter,sum_const,nsmul_eq_mul,trialsAt];norm_num
theorem amWindow(q:I→ℚ)(N:ℚ)(sz:∀i,9*N/100≤ q i ∧ q i≤11*N/100)(t:T):
 27*N/100≤ am q t ∧ am q t≤33*N/100:=by
 have l:=sum_le_sum (s:=full t) (fun i _=>(sz i).1)
 have u:=sum_le_sum (s:=full t) (fun i _=>(sz i).2)
 simp only[sum_const,nsmul_eq_mul,(trials t).1]at l u
 dsimp only[am];norm_num at l u;constructor <;> linarith only[l,u]
theorem augmentedBounds(q:I→ℚ){N z:ℚ}(hn:0< N)(sz:∀i,9*N/100≤ q i ∧ q i≤11*N/100)(nz:z≤ N/100)
 (h:Fin 5→ℚ)(hh:∀a,0≤ h a ∧ h a≤ z)(t:T)(i:I):
 env (1/2) t i≤ augDose q N z h t i ∧ augDose q N z h t i≤ env 1 t i:=by
 have ai:=amWindow q N sz t
 have qi:=sz i
 have x:=hh (trialStar t)
 have qp:0< q i:=by linarith only[hn,qi.1]
 by_cases f:i∈full t
 · simp[env,augDose,dose,f]
 · by_cases b:i∈back t
   · simp only[env,augDose,dose,f,b,if_true,if_false,share,adjTotal]
     constructor
     · apply (le_div_iff₀ qp).mpr;linarith only[ai.2,x.1,x.2,nz,qi.2]
     · apply (div_le_iff₀ qp).mpr;linarith only[ai.1,x.1,x.2,nz,qi.1]
   · simp[env,augDose,dose,f,b]
theorem shiftPrice(q:I→ℚ)(N z:ℚ)(sz:∀i,9*N/100≤ q i ∧ q i≤11*N/100)(tot:∑i:I,q i=N)
 (h:Fin 5→ℚ)(hh:∀a,0≤ h a)(hz:∑a:Fin 5,h a=z):
 (∑t:T,2*share q (adjTotal N z h t) t*am q t)≤8*N^2/5+64*N*z/25:=by
 have de(t:T):2*share q (adjTotal N z h t) t*am q t=
    2*share q N t*am q t+(z/3)*am q t-(2/3)*(h (trialStar t)*am q t):=by unfold share adjTotal;ring
 have lower(t:T): (27*N/100)*h (trialStar t) ≤ h (trialStar t)*am q t:=by
   simpa only[mul_comm (27*N/100)] using (mul_le_mul_of_nonneg_left (amWindow q N sz t).1 (hh _))
 have ad:=sum_le_sum (s:=(univ:Finset T)) (fun t _=>lower t)
 rw[←mul_sum,hookMass,hz]at ad
 simp_rw[de];simp only[sum_sub_distrib,sum_add_distrib,←mul_sum,avgFull,tot,aggregate q N tot]
 have nn:=sum_nonneg (s:=(univ:Finset T)) (fun t _=>sq_nonneg (am q t-3*N/10))
 nlinarith only[ad,nn]
end PetJan2

/- # Exact sums over an arbitrary core and exceptional complement. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
theorem splitVals {V:Type}[Fintype V](p:V→ Prop)[DecidablePred p](f:V→ℚ):
 (∑v:V,f v)=(∑v:{v//p v},f v.val)+∑v:{v//¬p v},f v.val:=
 (Fintype.sum_subtype_add_sum_subtype p f).symm
theorem splitCards{V:Type}[Fintype V](p:V→ Prop)[DecidablePred p]:
 (Fintype.card V:ℚ)=(Fintype.card {v//p v}:ℚ)+(Fintype.card {v//¬p v}:ℚ):=by
 simpa using splitVals p (fun _=>1)
theorem blockValues{V:Type}[Fintype V](p:V→ Prop)[DecidablePred p](f:V→ V→ℚ)(sy:∀u v,f u v=f v u):
 (∑u:V,∑v:V,f u v)=
 (∑u:{v//p v},∑v:{v//p v},f u.val v.val)+2*(∑u:{v//¬p v},∑v:{v//p v},f u.val v.val)+
 (∑u:{v//¬p v},∑v:{v//¬p v},f u.val v.val):=by
 rw[splitVals p (fun u=>∑v:V,f u v)]
 simp_rw[splitVals p (f _)]
 simp only[sum_add_distrib]
 have rev:(∑u:{v//p v},∑v:{v//¬p v},f u.val v.val)=(∑v:{v//¬p v},∑u:{v//p v},f v.val u.val):=by
   rw[sum_comm];apply sum_congr rfl;intro v _;apply sum_congr rfl;intro u _;exact sy _ _
 rw[rev];ring
theorem carriesTri{V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(p:V→ Prop):
 (G.induce {v|p v}).CliqueFree 3:=by
 classical
 intro s h
 obtain ⟨x,y,z,ex,ey,ez,_⟩:=is3Clique_iff.mp h
 apply tri {x.val,y.val,z.val}
 exact is3Clique_triple_iff.mpr ⟨ex,ey,ez⟩
theorem starFibres{X:Type}[Fintype X](A:X→ Fin 5)(f:Fin 5→ℚ):
 (∑x:X,f (A x))=∑a:Fin 5,(((univ:Finset X).filter (fun x=>A x=a)).card:ℚ)*f a:=by
 classical
 have pick(x:X):f (A x)=∑a:Fin 5,if A x=a then f a else 0:=by simp
 calc
  _=∑x:X,∑a:Fin 5,if A x=a then f a else 0:=sum_congr rfl fun x _=> pick x
  _=∑a:Fin 5,∑x:X,if A x=a then f a else 0:=sum_comm
  _=_:=by apply sum_congr rfl;intro a _;rw[←sum_filter,sum_const,nsmul_eq_mul]
end
end PetJan2

/- # Counting errors after changing labels on the small exceptional set. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem outsideHood(G:SimpleGraph V)[DecidableRel G.Adj](C K:V→ I)(Y:Finset V)(same:∀v∉Y,K v=C v)
 (u:V)(H:Finset I)(t:ℚ)(cover:heavyLabels G C Y t u⊆H):
 (((univ:Finset V).filter fun v=>G.Adj u v ∧ K v∉H).card:ℚ)≤(↑((univ \ H).card):ℚ)*t+Y.card:=by
 classical
 let U:Finset V:=univ.filter fun v=>G.Adj u v ∧ K v∉H
 let R:Finset I:=univ \ H
 let B:=neighborBin G C Y u
 have su:U⊆Y∪R.biUnion B:=by
   intro v hv;by_cases y:v∈Y
   · exact mem_union_left _ y
   · apply mem_union_right;apply mem_biUnion.mpr
     obtain ⟨uv,iv⟩:=(mem_filter.mp hv).2
     rw[same v y]at iv
     exact ⟨C v,mem_sdiff.mpr ⟨mem_univ _,iv⟩,mem_filter.mpr ⟨mem_univ _,y,uv,rfl⟩⟩
 have sm(i:I)(hi:i∈R):((B i).card:ℚ)≤ t:=le_of_not_gt (fun b=>(mem_sdiff.mp hi).2 (cover (mem_filter.mpr ⟨mem_univ _,b⟩)))
 have bd:=sum_le_sum (s:=R) sm
 rw[sum_const,nsmul_eq_mul]at bd
 have passN:U.card≤ Y.card+∑i∈R,(B i).card:=(card_le_card su).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
 have pass:(U.card:ℚ)≤(Y.card:ℚ)+∑i∈R,((B i).card:ℚ):=by exact_mod_cast passN
 change (U.card:ℚ)≤(R.card:ℚ)*t+Y.card
 linarith only[pass,bd]
theorem oldRow(G:SimpleGraph V)[DecidableRel G.Adj](C K:V→ I)(Y:Finset V)(same:∀v∉Y,K v=C v)
 (u:V)(hu:u∉Y):
 ((countBad G K u).card:ℚ)≤((countBad G C u).card:ℚ)+Y.card:=by
 classical
 have sub:countBad G K u⊆countBad G C u ∪ Y:=by
   intro v hv;by_cases y:v∈Y
   · exact mem_union_right _ y
   · apply mem_union_left;apply mem_filter.mpr
     have hh:=(mem_filter.mp hv).2;rw[same u hu,same v y]at hh
     exact ⟨mem_univ _,hh⟩
 exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
theorem restrictCard(p:V→ Prop)[DecidablePred p](f:V→ Prop)[DecidablePred f]:
 (((univ:Finset {v//p v}).filter (fun v=>f v.val)).card:ℚ)=(((univ:Finset V).filter fun v=>p v ∧ f v).card:ℚ):=by
 classical
 let g (v:V):ℚ:=if p v ∧ f v then 1 else 0
 have co:=splitVals p g
 have w(v:{v//p v}):g v.val=(if f v.val then 1 else 0):=by simp[g,v.property]
 have x(v:{v//¬p v}):g v.val=0:=by simp[g,v.property]
 simp_rw[w,x]at co;simp only[sum_const_zero,add_zero]at co
 dsimp only[g]at co;simpa only[←natCast_card_filter] using co.symm
theorem restrictLe(p:V→ Prop)[DecidablePred p](f:V→ Prop)[DecidablePred f]:
 (((univ:Finset {v//p v}).filter (fun v=>f v.val)).card:ℚ)≤(((univ:Finset V).filter f).card:ℚ):=by
 rw[restrictCard];exact_mod_cast (card_le_card (show (univ:Finset V).filter (fun v=>p v ∧ f v)⊆univ.filter f from fun v hv=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩))
theorem fibreMove(Y Z:Finset V)(hZY:Z⊆Y)(C K:V→ I)(same:∀v∉Y,K v=C v)(p:V→ Prop)[DecidablePred p](pz:∀v,p v↔v∉Z)(i:I):
 ws C i-Y.card ≤ ws (fun v:{v//p v}=>K v.val) i ∧ ws (fun v:{v//p v}=>K v.val) i≤ ws C i+Y.card:=by
 classical
 let B:Finset V:=univ.filter fun v=>C v=i
 let D:Finset V:=univ.filter fun v=>p v ∧ K v=i
 have a:B⊆D∪Y:=by
   intro v hv;by_cases bad:v∈Y
   · exact mem_union_right _ bad
   · apply mem_union_left;exact mem_filter.mpr ⟨mem_univ _,(pz v).2 (fun h=>bad (hZY h)),(same v bad).trans (mem_filter.mp hv).2⟩
 have b:D⊆B∪Y:=by
   intro v hv;by_cases bad:v∈Y
   · exact mem_union_right _ bad
   · apply mem_union_left;exact mem_filter.mpr ⟨mem_univ _,(same v bad).symm.trans (mem_filter.mp hv).2.2⟩
 have lo:(B.card:ℚ)≤(D.card:ℚ)+Y.card:=by exact_mod_cast (card_le_card a).trans (card_union_le _ _)
 have hi:(D.card:ℚ)≤(B.card:ℚ)+Y.card:=by exact_mod_cast (card_le_card b).trans (card_union_le _ _)
 change (B.card:ℚ)-Y.card≤ ws (fun v:{v//p v}=>K v.val) i ∧ ws (fun v:{v//p v}=>K v.val) i≤(B.card:ℚ)+Y.card
 unfold ws;rw[restrictCard p (fun v=>K v=i)];constructor <;> linarith only[lo,hi]
end
end PetJan2

/- # Exact core compensation in the presence of star-assigned exceptional vertices. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
theorem augMass(C:V→ I){n z:ℚ}(hn:0< n)(sz:∀i,9*n/100≤ ws C i ∧ ws C i≤11*n/100)
 (h:Fin 5→ℚ)(t:T):
 (∑v:V,augDose (ws C) n z h t (C v))=adjTotal n z h t/2:=by
 rw[fub C];simp only[augDose,massEq (ws C) (adjTotal n z h t) (fun i=>by linarith only[hn,(sz i).1])]
 exact totalCap (ws C) (adjTotal n z h t) t
theorem augCorePrice(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 (hn:0<(Fintype.card V:ℚ))(sz:∀i,9*(Fintype.card V:ℚ)/100≤ ws C i ∧ ws C i≤11*(Fintype.card V:ℚ)/100)
 (z:ℚ)(nz:z≤(Fintype.card V:ℚ)/100)(h:Fin 5→ℚ)(hh:∀a,0≤ h a ∧ h a≤ z)(hz:∑a:Fin 5,h a=z)
 (degree:∀u,(∑v:V,bad G C u v)≤(Fintype.card V:ℚ)/96):
 (∑t:T,∑u:V,∑v:V,if G.Adj u v then augDose (ws C) (Fintype.card V:ℚ) z h t (C u)*augDose (ws C) (Fintype.card V:ℚ) z h t (C v) else 0)
 ≤8*(Fintype.card V:ℚ)^2/5+64*(Fintype.card V:ℚ)*z/25:=by
 classical
 let q:=ws C;let n:ℚ:=Fintype.card V;let d:=augDose q n z h
 let J (i j:I):ℚ:=if pet i j then gram d i j else 0
 let A (t:T):ℚ:=∑u:V,∑v:V,if G.Adj u v then d t (C u)*d t (C v) else 0
 have tot:(∑i:I,q i)=n:=totalWs C
 have np:0< n:=hn
 have qp(i:I):0< q i:=by have b:=(sz i).1;change 9*n/100≤ q i at b;linarith
 have cmp(t:T)(i:I):env (1/2) t i≤ d t i ∧ d t i≤ env 1 t i:=augmentedBounds q np sz nz h hh t i
 have dn(t:T)(i:I):0≤ d t i:=(envNN (by norm_num : (0:ℚ)≤1/2) t i).trans (cmp t i).1
 have sale(i j:I):(pet i j=true→(4:ℚ)≤ gram d i j) ∧ (pet i j=false→ gram d i j≤ if i=j then 24 else 16):=by
   have le:=legalFour i j;have ge:=(endpoints i j).2
   constructor
   · exact fun h=>(le h).trans (gramMono _ _ (envNN (by norm_num)) (fun t k=>(cmp t k).1) i j)
   · exact fun h=>(gramMono _ _ dn (fun t k=>(cmp t k).2) i j).trans (ge h)
 have point(u v:V):(if G.Adj u v then gram d (C u) (C v) else 0)+4*miss G C u v ≤
      J (C u) (C v)+16*bad G C u v+8*innerBad G C u v:=by
   by_cases e:G.Adj u v
   · cases k:pet (C u) (C v)
     · have b:=(sale (C u) (C v)).2 k
       by_cases eq:C u=C v <;> simp [J,miss,bad,innerBad,e,k,eq,petLoop] at b ⊢ <;> linarith only[b]
     · have ne:C u≠C v:=by intro he;rw[he,petLoop] at k;contradiction
       simp [J,miss,bad,innerBad,e,k,ne]
   · cases k:pet (C u) (C v)
     · simp[J,miss,bad,innerBad,e,k]
     · simpa[J,miss,bad,innerBad,e,k] using (sale (C u) (C v)).1 k
 have graph:(∑t:T,A t)=∑u:V,∑v:V,if G.Adj u v then gram d (C u) (C v) else 0:=by
   dsimp only[A];rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap]
   apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
   by_cases e:G.Adj u v <;> simp[gram,e]
 have wcell(i j:I):q i*q j*J i j=
  ∑t:T,if pet i j then cap q (adjTotal n z h t) t i*cap q (adjTotal n z h t) t j else 0:=by
   by_cases e:pet i j=true
   · simp only[J,e,if_true,gram,mul_sum,←massEq q (adjTotal n z h _) qp]
     apply sum_congr rfl;intro t _;dsimp only[d,augDose];ring
   · simp [J,e]
 have fullCharge:(∑u:V,∑v:V,J (C u) (C v))≤8*n^2/5+64*n*z/25:=by
   rw[fub2 C J]
   change (∑i:I,∑j:I,q i*q j*J i j)≤_
   simp_rw[wcell];rw[←OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap]
   simp_rw[costCap];exact shiftPrice q n z sz tot h (fun a=>(hh a).1) hz
 have acc:4*(sum2 (bad G C)+2*sum2 (innerBad G C))≤ sum2 (miss G C):=by
   have u:=accountGeneral G tri C (n:=n) (fun i=>by have k:=(sz i).1;change 9*n/100≤_ at k;linarith only[k,np]) (n/96) degree
   apply (le_of_mul_le_mul_left ?_ np : _)
   nlinarith only[u]
 have dg:0≤ sum2 (innerBad G C):=sum_nonneg fun u _=> sum_nonneg fun v _=>by unfold innerBad;split <;> norm_num
 have bill:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>point u v))
 simp only[sum_add_distrib,←mul_sum]at bill
 rw[←graph]at bill
 change (∑t:T,A t)≤_
 dsimp only[sum2]at acc dg
 linarith only[bill,acc,fullCharge,dg]
end
end PetJan2

/- # The exceptional vertices and their incident costs in star-avoiding trials. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
private def signal(a:Fin 5)(t:T):ℚ:=if trialStar t=a then 1 else 0
theorem signalBox(a:Fin 5)(t:T):0≤ signal a t ∧ signal a t≤1:=by unfold signal;split <;> norm_num
theorem signalSum(a:Fin 5):(∑t:T,signal a t)=8:=by simp[signal,←sum_filter,trialsAt]
theorem augAvoid(q:I→ℚ)(N z:ℚ)(h:Fin 5→ℚ)(t:T)(i:I)(hi:i∈stars (trialStar t)):augDose q N z h t i=0:=by
 have a:=globalShape t
 have f:i∉full t:=fun hf=> Finset.disjoint_left.mp a.1 hi hf
 have b:i∉back t:=fun hb=> Finset.disjoint_left.mp a.2.1 hi hb
 simp[augDose,dose,f,b]
theorem exceptionPair{X:Type}[Fintype X](A:X→ Fin 5)(E:X→ X→ Prop)[DecidableRel E]:
 (∑t:T,∑u:X,∑v:X,if E u v then signal (A u) t*signal (A v) t else 0)≤8*(Fintype.card X:ℚ)^2:=by
 rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap]
 have per(u v:X):(∑t:T,if E u v then signal (A u) t*signal (A v) t else 0)≤8:=by
   rw[←signalSum (A u)];apply sum_le_sum;intro t _
   by_cases e:E u v
   · rw[if_pos e];exact mul_le_of_le_one_right (signalBox _ _).1 (signalBox _ _).2
   · simp[e,(signalBox _ _).1]
 calc
  _≤ ∑_:X,∑_:X,(8:ℚ):=sum_le_sum fun u _=>sum_le_sum fun v _=>per u v
  _=_:=by simp;ring
theorem exceptionCut{X W:Type}[Fintype X][Fintype W](A:X→ Fin 5)(C:W→ I)(E:X→ W→ Prop)[DecidableRel E]
 (d:T→ I→ℚ)(box:∀t i,0≤ d t i ∧ d t i≤1)(avoid:∀t i,i∈stars (trialStar t)→ d t i=0)
 (a:ℚ)(rows:∀u:X,(((univ:Finset W).filter fun v=> E u v ∧ C v∉stars (A u)).card:ℚ)≤ a):
 (∑t:T,∑u:X,∑v:W,if E u v then signal (A u) t*d t (C v) else 0)≤8*(Fintype.card X:ℚ)*a:=by
 have row(t:T)(u:X):(∑v:W,if E u v then signal (A u) t*d t (C v) else 0)≤ signal (A u) t*a:=by
   by_cases q:trialStar t=A u
   · simp only[signal,q,if_true,one_mul]
     calc
      _≤ ∑v:W,if E u v ∧ C v∉stars (A u) then (1:ℚ) else 0:=by
            apply sum_le_sum;intro v _
            by_cases e:E u v <;> by_cases k:C v∈stars (A u)
            · simp[e,k,avoid t (C v) (q.symm ▸ k)]
            · simp[e,k,(box _ _).2]
            · simp[e]
            · simp[e]
      _≤ a:=by simpa only[←natCast_card_filter] using rows u
   · simp[signal,q]
 calc
  _≤∑t:T,∑u:X,signal (A u) t*a:=sum_le_sum fun t _=>sum_le_sum fun u _=>row t u
  _=8*(Fintype.card X:ℚ)*a:=by rw[sum_comm];simp only[←sum_mul,signalSum,sum_const,card_univ,nsmul_eq_mul];ring
end
end PetJan2

/- # Any graph furnished with the cleaned Petersen/star assignment has a sparse half. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
theorem furnished{V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (p:V→ Prop)[DecidablePred p](C:{v//p v}→ I)(A:{v//¬p v}→ Fin 5)
 (HN:0<(Fintype.card {v//p v}:ℚ))
 (sz:∀i,9*(Fintype.card {v//p v}:ℚ)/100≤ ws C i ∧ ws C i≤11*(Fintype.card {v//p v}:ℚ)/100)
 (nz:(Fintype.card {v//¬p v}:ℚ)≤(Fintype.card {v//p v}:ℚ)/100)
 (degree:∀u:{v//p v},(∑v:{v//p v},bad (G.induce {v|p v}) C u v)≤(Fintype.card {v//p v}:ℚ)/96)
 (cross:∀u:{v//¬p v},(((univ:Finset {v//p v}).filter fun v=>G.Adj u.val v.val ∧ C v∉stars (A u)).card:ℚ)≤(Fintype.card V:ℚ)/100):
 solved G:=by
 classical
 let N:ℚ:=Fintype.card {v//p v};let z:ℚ:=Fintype.card {v//¬p v};let n:ℚ:=Fintype.card V
 let h (a:Fin 5):ℚ:=((univ:Finset {v//¬p v}).filter fun u=>A u=a).card
 have hn:n=N+z:=splitCards p
 have zz:0≤ z:=by dsimp[z];positivity
 have hbox(a:Fin 5):0≤ h a ∧ h a≤ z:=by
   dsimp only[h,z];constructor
   · exact Nat.cast_nonneg _
   · exact_mod_cast (card_filter_le univ (fun u:{v//¬p v}=>A u=a)).trans_eq (card_univ (α:={v//¬p v}))
 have hz:(∑a:Fin 5,h a)=z:=by simpa only[h,z,mul_one,sum_const,card_univ,nsmul_eq_mul] using (starFibres A (fun _=>1)).symm
 let d:=augDose (ws C) N z h
 have box(t:T)(i:I):0≤ d t i ∧ d t i≤1:=by
   have b:=augmentedBounds (ws C) HN sz nz h hbox t i
   exact ⟨(envNN (by norm_num : (0:ℚ)≤1/2) t i).trans b.1,b.2.trans (envOne _ _)⟩
 let w (t:T)(u:V):ℚ:=if s:p u then d t (C ⟨u,s⟩) else signal (A ⟨u,s⟩) t
 have wi(t:T)(u:{v//p v}):w t u.val=d t (C u):=by simp[w,u.property]
 have wo(t:T)(u:{v//¬p v}):w t u.val=signal (A u) t:=by simp[w,u.property]
 have wb(t:T)(u:V):0≤ w t u ∧ w t u≤1:=by by_cases s:p u;simpa[w,s] using box t (C ⟨u,s⟩);simpa[w,s] using signalBox (A ⟨u,s⟩) t
 have mass(t:T):(∑u:V,w t u)=n/2:=by
   rw[splitVals p (w t)];simp_rw[wi,wo]
   have co:=augMass (z:=z) C HN sz h t
   have oh:(∑u:{v//¬p v},signal (A u) t)=h (trialStar t):=by
     simp only[signal,eq_comm (a:=trialStar t),←sum_filter,sum_const,nsmul_eq_mul,mul_one,h]
   change (∑v:{v//p v},d t (C v))=adjTotal N z h t/2 at co
   rw[co,oh,hn];unfold adjTotal;ring
 let F (t:T)(u v:V):ℚ:=if G.Adj u v then w t u*w t v else 0
 have sy(t:T)(u v:V):F t u v=F t v u:=by simp only[F,G.adj_comm u v,mul_comm (w t u)]
 have cp:=augCorePrice (V:={v//p v}) (G.induce {v|p v}) (carriesTri G tri p) C HN sz z nz h hbox hz degree
 have xp:=exceptionPair A (fun u v=>G.Adj u.val v.val)
 have xc:=exceptionCut A C (fun u v=>G.Adj u.val v.val) d box (augAvoid _ _ _ _) (n/100) cross
 have block(t:T): (∑u:V,∑v:V,F t u v)=(∑u:{v//p v},∑v:{v//p v},F t u.val v.val)+
    2*(∑u:{v//¬p v},∑v:{v//p v},F t u.val v.val)+(∑u:{v//¬p v},∑v:{v//¬p v},F t u.val v.val):=blockValues p _ (sy t)
 have c1:(∑t:T,∑u:{v//p v},∑v:{v//p v},F t u.val v.val)≤8*N^2/5+64*N*z/25:=by
   simpa only[F,wi,SimpleGraph.induce_adj] using cp
 have c2:(∑t:T,∑u:{v//¬p v},∑v:{v//p v},F t u.val v.val)≤8*z*(n/100):=by
   simpa only[F,wi,wo] using xc
 have c3:(∑t:T,∑u:{v//¬p v},∑v:{v//¬p v},F t u.val v.val)≤8*z^2:=by
   simpa only[F,wo] using xp
 have cost:(∑t:T,∑u:V,∑v:V,F t u v)≤8*n^2/5:=by
   simp_rw[block];simp only[sum_add_distrib,←mul_sum]
   have dNz:=mul_le_mul_of_nonneg_right nz zz
   change z*z≤ N/100*z at dNz
   rw[hn]at c2 ⊢
   nlinarith only[c1,c2,c3,dNz,sq_nonneg z]
 have avg:∃t:T,(∑u:V,∑v:V,F t u v)≤ n^2/25:=by
   by_contra! h
   have e:=sum_lt_sum_of_nonempty (s:=(univ:Finset T)) univ_nonempty (fun t _=>h t)
   simp only[sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]at e;norm_num at e;linarith
 obtain ⟨t,good⟩:=avg
 obtain ⟨S,ss,se⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G (w t) (n^2/50) (by positivity) (wb t) (mass t).ge (by change _≤2*(n^2/50);linarith only[good])
 refine ⟨S,ss,?_⟩
 exact_mod_cast (show 50*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 from by change _≤ n^2;linarith)
end
end PetJan2

/- # The concentrated-pentagon alternative requires only a global error bound. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
theorem globalCycle{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tri:G.CliqueFree 3)(C:V→ I)(hn:0<(Fintype.card V:ℚ))(k:Fin 12)
 (small:∀j:I,j∉cycleSet k→ sl C j<3/1000)
 (edit:50000*sum2 (bad G C)≤(Fintype.card V:ℚ)^2):solved G:=by
 classical
 let n:ℚ:=Fintype.card V;let J:Finset I:=univ \ cycleSet k
 let U:Finset V:=univ.filter fun v=> C v∈J
 let Uc:ℚ:=U.card
 have jc:J.card=5:=by rw[show J=univ \ cycleSet k by rfl,card_sdiff_of_subset (subset_univ _),card_univ,coreSize];decide
 have lc(j:I)(hj:j∈J):ws C j≤(3/1000)*n:=(div_le_iff₀ hn).mp (small j (mem_sdiff.mp hj).2).le
 have uu:=sum_le_sum (s:=J) lc
 rw[labelSum,sum_const,nsmul_eq_mul,jc]at uu
 change Uc≤(5:ℚ)*(3/1000*n) at uu
 let P(u:V):Finset V:=univ.filter fun v=>G.Adj u v ∧ cyc (extendFive k (C u)) (extendFive k (C v))=false
 have per(u:V):P u⊆countBad G C u ∪ (if u∈U then U else ∅):=by
   intro v hv;rcases (mem_filter.mp hv).2 with ⟨e,ec⟩
   cases p:pet (C u) (C v)
   · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e,p⟩)
   · obtain ⟨a,b⟩:=outsideBoth k (C u) (C v) p ec
     have hu:u∈U:=mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨mem_univ _,a⟩⟩
     apply mem_union_right;rw[if_pos hu];exact mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨mem_univ _,b⟩⟩
 have perQ(u:V):((P u).card:ℚ)≤((countBad G C u).card:ℚ)+(if u∈U then Uc else 0):=by
   have r:=(card_le_card (per u)).trans (card_union_le _ _)
   dsimp only[Uc];by_cases hu:u∈U <;> simp only[hu,if_true,if_false,card_empty,add_zero] at r ⊢ <;> exact_mod_cast r
 have total:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>perQ u)
 rw[sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]at total
 have bo:(∑u:V,((countBad G C u).card:ℚ))=sum2 (bad G C):=by simp only[billNat,Nat.cast_sum]
 rw[bo]at total
 change (∑u:V,((P u).card:ℚ))≤ sum2 (bad G C)+Uc*Uc at total
 have up:=mul_self_le_mul_self (show 0≤ Uc by dsimp[Uc];positivity) uu
 change 50000*sum2 (bad G C)≤ n^2 at edit
 have good:1000*(∑u:V,(P u).card)≤(Fintype.card V)^2:=by
   exact_mod_cast (show 1000*(∑u:V,((P u).card:ℚ))≤(Fintype.card V:ℚ)^2 from by change _≤ n^2;nlinarith only[edit,total,up,sq_nonneg n])
 apply OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.fullPentagon2000 G tri (fun v=>extendFive k (C v))
 simpa only[P,cycleEquation] using good
end
end PetJan2

/- # The global one-sided Petersen stability theorem, with no row-degree restriction. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem cleanAndSolve{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (C:V→ I)(hn:0<(Fintype.card V:ℚ))(sz:∀i,(Fintype.card V:ℚ)/12≤ ws C i)
 (edit:3000000*sum2 (bad G C)≤(Fintype.card V:ℚ)^2)(counter:¬solved G):solved G:=by
 classical
 let n:ℚ:=Fintype.card V;let τ:=n/2000;let Y:=exceptional G C τ
 have np:0< n:=hn
 let H:=heavyLabels G C Y τ
 let can (u:V):Prop:=∃i:I,H u⊆hood i
 let ph (u:V):I:=if h:can u then Classical.choose h else 0
 let K (u:V):I:=if u∈Y then ph u else C u
 let Z:Finset V:=univ.filter fun u=>u∈Y ∧ ¬can u
 let p:V→ Prop:=fun u=>u∉Z
 let N:ℚ:=Fintype.card {u//p u};let z:ℚ:=Fintype.card {u//¬p u}
 have raw:=rawForced G C hn sz edit counter
 have yy:(Y.card:ℚ)≤ n/150:=smallException G C hn raw.1 edit
 have zsub:Z⊆Y:=fun v hv=>(mem_filter.mp hv).2.1
 have zn:z=(Z.card:ℚ):=by
   have r:=restrictCard (fun v:V=>¬p v) (fun _=>True)
   simpa [p,z] using r
 have zy:z≤(Y.card:ℚ):=by rw[zn];exact_mod_cast card_le_card zsub
 have nSplit:n=N+z:=splitCards p
 have NN:0< N:=by linarith only[nSplit,yy,zy,np]
 have nratio:z≤ N/100:=by linarith only[nSplit,yy,zy,np]
 have same(v:V)(y:v∉Y):K v=C v:=by simp[K,y]
 have cov(u:V)(hy:u∈Y)(h:can u):H u⊆hood (K u):=by simpa only[K,ph,hy,if_true,h,dif_pos] using Classical.choose_spec h
 have Aexists(v:{u//¬p u}):∃a:Fin 5,H v.val⊆stars a:=by
   have vZ:v.val∈Z:=not_not.mp v.property
   have no:¬can v.val:=(mem_filter.mp vZ).2.2
   have ind:∀i∈H v.val,∀j∈H v.val,pet i j=false:=heavyIndependent G tri C τ (by dsimp[τ];positivity) _
   exact (independentPositions (H _) ind).resolve_left no
 let A (v:{u//¬p u}):Fin 5:=Classical.choose (Aexists v)
 let L (v:{u//p u}):I:=K v.val
 have weights(i:I):9*N/100≤ ws L i ∧ ws L i≤11*N/100:=by
   have st:=fibreMove Y Z zsub C K same p (fun _=>Iff.rfl) i
   change ws C i-Y.card≤ ws L i ∧ ws L i≤ ws C i+Y.card at st
   have ob:=raw.2 i
   change 98*n/1000≤ ws C i ∧ ws C i≤102*n/1000 at ob
   constructor <;> linarith only[st.1,st.2,ob.1,ob.2,zy,yy,nSplit,show 0≤ z by dsimp[z];positivity]
 have badRows(u:{v//p v}):(∑v:{u//p u},bad (G.induce {v|p v}) L u v)≤ N/96:=by
   rw[badDegree]
   have lift:((countBad (G.induce {v|p v}) L u).card:ℚ)≤((countBad G K u.val).card:ℚ):=
     restrictLe p (fun v=>G.Adj u.val v ∧ pet (K u.val) (K v)=false)
   by_cases y:u.val∈Y
   · have canU:can u.val:=by
       by_contra h;exact u.property (mem_filter.mpr ⟨mem_univ _,y,h⟩)
     have h:=outsideHood G C K Y same u.val (hood (K u.val)) τ (cov _ y canU)
     have eq:countBad G K u.val=(univ:Finset V).filter fun v=>G.Adj u.val v ∧ K v∉hood (K u.val):=by
       ext v;simp only[countBad,hood,mem_filter,mem_univ,true_and,Bool.not_eq_true]
     rw[←eq,card_sdiff_of_subset (subset_univ _),card_univ,hoodThree,show Fintype.card I=10 by decide]at h
     norm_num only[Nat.reduceSubDiff,Nat.cast_ofNat]at h
     change _≤7*τ+Y.card at h
     dsimp only[τ]at h;linarith only[h,lift,yy,zy,nSplit,np]
   · have small:discrep G C u.val≤τ:=le_of_not_gt (fun b=>y (mem_filter.mpr ⟨mem_univ _,b⟩))
     have extra:=oldRow G C K Y same u.val y
     have old:=badDegree G C u.val;have nn:=(discNN G C u.val).2
     dsimp only[discrep,τ]at small
     linarith only[small,extra,old,nn,lift,yy,zy,nSplit,np]
 have crossRows(u:{v//¬p v}):(((univ:Finset {v//p v}).filter fun v=>G.Adj u.val v.val ∧ L v∉stars (A u)).card:ℚ)≤ n/100:=by
   have g:=outsideHood G C K Y same u.val (stars (A u)) τ (Classical.choose_spec (Aexists u))
   rw[card_sdiff_of_subset (subset_univ _),card_univ,starsCard,show Fintype.card I=10 by decide]at g
   change _≤(6:ℚ)*τ+Y.card at g
   have e:=restrictLe p (fun v=>G.Adj u.val v ∧ K v∉stars (A u))
   dsimp only[τ]at g
   exact e.trans (by linarith only[g,yy,np])
 exact furnished G tri p L A NN weights nratio badRows crossRows
theorem globalPetersen{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (C:V→ I)(total:3000000*(∑u:V,(countBad G C u).card)≤(Fintype.card V)^2):solved G:=by
 classical
 by_cases z:Fintype.card V=0
 · exact OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor G ∅ (by simp) (by simp[z])
 have hn:0<(Fintype.card V:ℚ):=by exact_mod_cast Nat.pos_of_ne_zero z
 by_contra counter
 have edit:3000000*sum2 (bad G C)≤(Fintype.card V:ℚ)^2:=by rw[billNat];exact_mod_cast total
 have bn:0≤ sum2 (bad G C):=sum_nonneg fun u _=>(discNN G C u).1
 have low:50000*sum2 (bad G C)≤(Fintype.card V:ℚ)^2:=by linarith
 have c:=nearCapActual G tri C hn low counter
 have l:=nearLawActual G C hn low counter
 have q:=slTotal C hn
 have nn:=slNonneg C
 rcases sizeDichotomy (sl C) nn q (siteNear _ q c) (nearHoods _ q c) (almostDirected _ nn q c l) with big|⟨k,small⟩
 · apply counter
   apply cleanAndSolve G tri C hn _ edit counter
   intro i;have b: (1/12)*(Fintype.card V:ℚ)≤ ws C i:=(le_div_iff₀ hn).mp (big i);linarith only[b]
 · exact counter (globalCycle G tri C hn k small low)
end
end PetJan2
/-- No Petersen labeling meets even the wider total error allowance. -/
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
    (let L (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
       let E (C:V→ Fin 10)(u:V):ℕ:=({v:V|G.Adj u v ∧ (L (C u)&&&L (C v))≠0}:Set V).ncard; ¬(∃C:V→ Fin 10,50000*(∑u:V,E C u)≤(Fintype.card V)^2)) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
/-- The moderately close band above the proved no-row-cap neighborhood. -/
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
    (let L (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0;
       let E (C:V→ Fin 10)(u:V):ℕ:=({v:V|G.Adj u v ∧ (L (C u)&&&L (C v))≠0}:Set V).ncard; (∃C:V→ Fin 10,50000*(∑u:V,E C u)≤(Fintype.card V)^2) ∧ ¬(∃C:V→ Fin 10,3000000*(∑u:V,E C u)≤(Fintype.card V)^2)) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.H2 :=by
  classical
  intro distant middle V inst G tri far1 far2 dv col far3 no8 low dense indep expand pair perm
  let L (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0
  let E (C:V→ Fin 10)(u:V):ℕ:=({v:V|G.Adj u v ∧ (L (C u)&&&L (C v))≠0}:Set V).ncard
  have Eeq(C:V→ Fin 10)(u:V):(PetJan2.countBad G C u).card=E C u:=by
    dsimp only[E];rw[←Set.ncard_coe_finset];congr 1;ext v
    simp[PetJan2.countBad,PetJan2.pet,PetJan2.bitset,L]
  by_cases good:∃C:V→ Fin 10,3000000*(∑u:V,E C u)≤(Fintype.card V)^2
  · obtain ⟨C,c⟩:=good
    have d:3000000*(∑u:V,(PetJan2.countBad G C u).card)≤(Fintype.card V)^2:=by simpa only[Eeq] using c
    obtain ⟨S,ss,se⟩:=PetJan2.globalPetersen G tri C d
    exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,ss];omega,se⟩
  by_cases wide:∃C:V→ Fin 10,50000*(∑u:V,E C u)≤(Fintype.card V)^2
  · exact middle V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm ⟨wide,good⟩
  · exact distant V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm wide

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R9
