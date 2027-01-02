import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1
import Mathlib
/-
Quantitative Petersen stability and rigidity for finite graphs. Sites are the ten 2-subsets of
a 5-set and legal pairs are disjoint sites. We allow arbitrarily many missing legal edges.
For fibres of mass >=n/12 and maximum illegal degree <=n/144, a floor-half spanning at most
n^2/50 edges always exists. At n/160 equality forces the complete balanced Petersen graph;
the proof also gives quantitative bounds on edits and all site/star deviations, and conversely
the complete balanced blowups attain equality. Full details are in the internal named lemmas.
Credit Sergey Norin and Liana Yepremyan, Sparse halves in dense triangle-free graphs, section 6,
for the embedded Petersen matching trials and their qualitative stability theorem; Ivan Reznikov,
Sparse Halves of Graphs Homomorphic to the Clebsch Graph, for extremality and global
10^-15 one-sided stability in the larger Clebsch class; @damred PR #394552 for the n/40
per-vertex theorem when all ten Petersen fibres are exactly equal; Razborov for
the broader sparse-half setting; @damred for the explicit incidence, constants, and graph proof;
the merged parent authors for exact finite rounding. This is not unrestricted Erdos 128.
-/
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R8
open Finset SimpleGraph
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

/- # Vertexwise local Petersen stability including empty and odd orders. -/
namespace PetJan2
open Finset SimpleGraph
open scoped Classical
noncomputable section
theorem actual144 {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tri:G.CliqueFree 3)(C:V→ I)(sizes:∀i,(Fintype.card V:ℚ)/12≤ ws C i)
 (degree:∀u,144*(countBad G C u).card≤ Fintype.card V):
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 by_cases z:Fintype.card V=0
 · exact OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor G ∅ (by simp) (by simp[z])
 have np:0<(Fintype.card V:ℚ):=by exact_mod_cast Nat.pos_of_ne_zero z
 have row(u:V):(∑v:V,bad G C u v)≤(1/144)*(Fintype.card V:ℚ):=by
   rw[badDegree]
   have d:144*((countBad G C u).card:ℚ)≤(Fintype.card V:ℚ):=by exact_mod_cast degree u
   linarith only[d]
 obtain ⟨S,ss,se⟩:=priceBound G tri C np sizes (1/144) row
 have dg:0≤ sum2 (innerBad G C):=sum_nonneg fun u _=> sum_nonneg fun v _=> by unfold innerBad;split <;> norm_num
 have sp:0≤ spread (ws C) (Fintype.card V):=sum_nonneg fun _ _=> sq_nonneg _
 have fee:50*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by linarith only[se,dg,sp]
 exact ⟨S,ss,by exact_mod_cast fee⟩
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
/-- No sufficiently populated Petersen labeling with small total illegal degree. -/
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
       let Q (C:V→ Fin 10):Prop:=∀i:Fin 10,Fintype.card V≤12*({v:V|C v=i}:Set V).ncard;
       let E (C:V→ Fin 10)(u:V):ℕ:=({v:V|G.Adj u v ∧ (L (C u)&&&L (C v))≠0}:Set V).ncard; ¬(∃C:V→ Fin 10,Q C ∧ 144*(∑u:V,E C u)≤(Fintype.card V)^2)) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
/-- A labeling has few illegal edges in total, but a per-vertex certificate is impossible. -/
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
       let Q (C:V→ Fin 10):Prop:=∀i:Fin 10,Fintype.card V≤12*({v:V|C v=i}:Set V).ncard;
       let E (C:V→ Fin 10)(u:V):ℕ:=({v:V|G.Adj u v ∧ (L (C u)&&&L (C v))≠0}:Set V).ncard; (∃C:V→ Fin 10,Q C ∧ 144*(∑u:V,E C u)≤(Fintype.card V)^2) ∧ ¬(∃C:V→ Fin 10,Q C ∧ ∀u:V,144*E C u≤ Fintype.card V)) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.H2 :=by
  classical
  intro far congested V inst G tri far1 far2 dv col far3 no8 low dense indep expand pair perm
  let L (i:Fin 10):ℕ:=(#[3,5,9,17,6,10,18,12,20,24]:Array ℕ)[i.val]?.getD 0
  let Q (C:V→ Fin 10):Prop:=∀i:Fin 10,Fintype.card V≤12*({v:V|C v=i}:Set V).ncard
  let E (C:V→ Fin 10)(u:V):ℕ:=({v:V|G.Adj u v ∧ (L (C u)&&&L (C v))≠0}:Set V).ncard
  have Eeq(C:V→ Fin 10)(u:V):(PetJan2.countBad G C u).card=E C u:=by
    dsimp only[E];rw[←Set.ncard_coe_finset];congr 1;ext v
    simp[PetJan2.countBad,PetJan2.pet,PetJan2.bitset,L]
  have Qeq(C:V→ Fin 10)(i:Fin 10):PetJan2.ws C i=({v:V|C v=i}:Set V).ncard:=by
    unfold PetJan2.ws;congr 1;rw[←Set.ncard_coe_finset];congr 1;ext v;simp
  by_cases good:∃C:V→ Fin 10,Q C ∧ ∀u:V,144*E C u≤ Fintype.card V
  · obtain ⟨C,sz,d⟩:=good
    have sizeq(i:Fin 10):(Fintype.card V:ℚ)/12≤ PetJan2.ws C i:=by
      rw[Qeq];have b:(Fintype.card V:ℚ)≤12*(({v:V|C v=i}:Set V).ncard:ℚ):=by exact_mod_cast sz i
      linarith only[b]
    obtain ⟨S,ss,se⟩:=PetJan2.actual144 G tri C sizeq (fun u=>by rw[Eeq];exact d u)
    exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,ss];omega,se⟩
  by_cases prox:∃C:V→ Fin 10,Q C ∧ 144*(∑u:V,E C u)≤(Fintype.card V)^2
  · exact congested V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm ⟨prox,good⟩
  · exact far V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm prox

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R8
