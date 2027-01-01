import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1
import Mathlib.Data.Fin.Tuple.Reflection
/-
# Stability, edit margin, and equality near the pentagon

Let H be triangle-free, labeled by a pentagon, on n vertices. Suppose each vertex
has at most n/46 neighbors in nonlegal fibers (its own or a nonadjacent fiber).
Let p_i be the total number of vertices with labels i and i+2 and set
V = sum_i (p_i-2n/5)^2. Write e_H for the number of edges on a floor-half.
There is an actual floor-half satisfying these stronger conclusions:
* If every p_i <= 3n/7, then e_H <= n^2/50 - V/10.
* If some p_i >= 3n/7, then e_H <= 45 n^2/2254 = n^2/50 - n^2/28175.
* If all five fibers have equal size, then e_H <= n^2/50 - 4M/115,
  where M is the number of missing unordered legal edges.

Consequently any graph G, even if extra edges create triangles, still has
a sparse floor-half if it is obtained from H by arbitrary deletions and
a unordered additions satisfying 10a <= V and either 28175a <= n^2 or
every p_i <= 3n/7. In the equal-fiber situation it suffices that 115a <= 4M.
This is not only the zero-edit n/46 result; it tolerates arbitrary concentration
and location of the added edges, so no local cap on G is needed.

For the moderate estimate keep the exact second moment, rather than its sign,
in the ten pentagon trials: the sum of ten ordered template energies equals
2n^2/5 - 2V. Trial energy in H is template energy plus weighted forbidden edges
minus weighted absent legal edges. Each forbidden edge at a common-neighbor
site forces at least one of two missing legal edges by triangle-freeness.
The directed leg charge at a vertex u is the sum load(u) of its missing-edge
fill fractions. With K_ij=46 for general fibers (or 45/2 on same-fiber,
30 on other nonlegal pairs for balanced fibers), the resulting incidence bound
is n B <= 2 sum_u load(u) sum_v K_C(u),C(v) * [uv is forbidden].
The ordered missing cost is 2 sum_u load(u). When fibers are equal the fill
fractions are exactly 1/2, so the existing local cap uses at most 30/46 of
this missing cost. Exact averaging followed by finite-graph rounding proves
the moderate and balanced estimates. For a heavy pair use its induced edges
at most p_i n/92 and compare to a maximum independent set before applying
the sparse seed extension. The endpoint s=3n/7 gives 45n^2/2254.

If n>0 and every floor-half has at least n^2/50 edges, the heavy case is
strictly impossible. Vanishing V forces all five fibers exactly equal; the
balanced saving forces M=0, hence all legal edges are present. No forbidden
edge can then exist, because a nonlegal pair has a nonempty common legal
fiber. Thus equality in this local neighborhood requires a complete balanced
pentagon blow-up.

Credit: the merged ten-trial moment, seed extension and finite rounding of
@Need17Bread, @damred, @ashnewmanjones and @bigdegenenergy and the prior
local-incidence criterion. The retained variance, missing-edge rebate, arbitrary
extra-edge guarantee and local extremizer characterization are the contributions
here. This is not a proof of unrestricted Erdos #128 or a priority claim.

-/
namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R7
open Finset SimpleGraph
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
end
end LocalPent47

/- # Exact variance and missing-edge balance for pentagon trials. -/
namespace LocalPent48
open Finset SimpleGraph LocalPent47
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem exactTemplate :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let _nbr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
   =2*n^2/5-2*(∑i:Fin 5,(pm q i-2*n/5)^2) :=by
  intro pentCycle ptr nbr pick aw pm
  have sumPair : ∀ (q:Fin 5→ℚ), (∑i:Fin 5,pm q i)=2*(∑i:Fin 5,q i) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sumPair
  have adaptTemplate : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t r i*aw t r j) else 0)=2*(r*q (ptr t))*q (nbr t) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptTemplate
  have tenCost(q:Fin 5→ℚ)(n:ℚ)(total:∑i:Fin 5,q i=n)(r:(Fin 5×Bool)→ℚ)
   (reach:∀t,r t*q (ptr t)=n/2-pm q t.1):
   (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
   =2*n^2/5-2*(∑i:Fin 5,(pm q i-2*n/5)^2):=by
   simp_rw[adaptTemplate,reach];rw[Fintype.sum_prod_type]
   have sumB(i:Fin 5):(∑b:Bool,2*(n/2-pm q ((i,b):(Fin 5×Bool)).1)*q (nbr (i,b)))=
       -2*(pm q i-2*n/5)^2-(3*n/5)*pm q i+(8/25)*n^2:=by
     rw[Fintype.sum_bool];dsimp[nbr,pm];ring
   simp_rw[sumB];simp only[sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   have h:=sumPair q;rw[total]at h;rw[h]
   ring
  exact @tenCost

private def variance(q:I→ℚ)(n:ℚ):ℚ:=∑i,(pm q i-2*n/5)^2
private def charged {V:Type}[Fintype V](C:V→ I)(r:J→ℚ)(b:V→ V→ℚ):ℚ:=
 ∑u:V,∑v:V,b u v*gram r (C u) (C v)
theorem exactHalf {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (C:V→ I)(r:J→ℚ)(lo:∀t,0≤ r t)(hi:∀t,r t≤1)
 (reach:∀t,r t*ws C (pivot t)=(Fintype.card V:ℚ)/2-pm (ws C) t.1):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧
 20*((G.induce (T:Set V)).edgeSet.ncard:ℚ)+2*variance (ws C) (Fintype.card V)+charged C r (miss G C)
 ≤2*(Fintype.card V:ℚ)^2/5+charged C r (bad G C):=by
 classical
 let q:=ws C;let n:ℚ:=Fintype.card V
 let a(t:J)(i:I):ℚ:=weight t (r t) i
 let F(i j:I):ℚ:=gram r i j
 let Jc(i j:I):ℚ:=if cyc i j then F i j else 0
 let A(t:J):ℚ:=∑u:V,∑v:V,if G.Adj u v then a t (C u)*a t (C v) else 0
 have W(t:J):(∑v:V,a t (C v))=n/2:=by
   rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.classFub C (a t)]
   change (∑j:I,q j*weight t (r t) j)=n/2
   have h:(∑j:I,q j*weight t (r t) j)=pm q t.1+r t*q (pivot t):=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMass q t _
   rw[h,reach];ring
 have tc:=exactTemplate q n (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights C) r reach
 have full:(∑u:V,∑v:V,Jc (C u) (C v))=2*n^2/5-2*variance q n:=by
   rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairClassFub C Jc];apply Eq.trans _ tc
   rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap]
   apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
   by_cases e:cyc i j=true
   · change (q i*q j*(if cyc i j then gram r i j else 0))=∑t:J,if cyc i j then q i*q j*(weight t (r t) i*weight t (r t) j) else 0
     simp only[e,if_true,gram,←mul_sum]
   · change (q i*q j*(if cyc i j then gram r i j else 0))=∑t:J,if cyc i j then q i*q j*(weight t (r t) i*weight t (r t) j) else 0
     simp[e]
 have ec:(∑t:J,A t)=∑u:V,∑v:V,if G.Adj u v then F (C u) (C v) else 0:=by
   dsimp only[A];rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap]
   apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
   by_cases e:G.Adj u v <;> simp[F,gram,a,e]
 have point(u v:V):(if G.Adj u v then F (C u) (C v) else 0)+miss G C u v*F (C u) (C v)=Jc (C u) (C v)+bad G C u v*F (C u) (C v):=by
   by_cases e:G.Adj u v <;> cases c:cyc (C u) (C v) <;> simp[Jc,bad,miss,e,c]
 have sumE:(∑t:J,A t)+charged C r (miss G C)=2*n^2/5-2*variance q n+charged C r (bad G C):=by
   rw[ec,←full];unfold charged;simp only[←sum_add_distrib]
   apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;exact point u v
 obtain ⟨t,mt,bt⟩:=exists_min_image (univ:Finset J) A univ_nonempty
 have am:=sum_le_sum (s:=(univ:Finset J)) (fun s hs=>bt s hs)
 simp only[sum_const,card_univ,nsmul_eq_mul]at am
 rw[show Fintype.card J=10 by decide]at am
 change (10:ℚ)*A t≤∑i:J,A i at am
 have cost:0≤ A t:=sum_nonneg fun u _=>sum_nonneg fun v _=>by
   split
   · exact mul_nonneg (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg t _ (lo t) _) (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg t _ (lo t) _)
   · exact le_rfl
 obtain ⟨T,sz,bound⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G (fun v=>a t (C v)) (A t/2) (by linarith only[cost])
   (fun v=>⟨OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg t _ (lo t) _,OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptCap t _ (hi t) _⟩)
   (W t).ge (show A t≤2*(A t/2) by linarith)
 refine ⟨T,sz,?_⟩
 change 20*_+2*variance q n+_≤2*n^2/5+_
 linarith only[bound,am,sumE]

end
end LocalPent48

/- # Quantitative sparse-half stability for pentagon-labelled graphs. -/
namespace LocalPent48
open Finset SimpleGraph LocalPent47
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
theorem incidence (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 (q:I→ℚ)(qeq:q=ws C){n:ℚ}(_np:0< n)(r:J→ℚ)(rn:∀t,0≤ r t)
 (K:I→ I→ℚ)(kn:∀i j,0≤ K i j)(ks:∀i j,K i j=K j i)
 (prices:∀i j,cyc i j=false→ n*gram r i j≤ K i j*∑k,q k*foot r i j k)
:
 n*(∑u:V,∑v:V,bad G C u v*gram r (C u) (C v))≤
   2*(∑u:V,(∑v:V,bad G C u v*K (C u) (C v))*load G C r u):=by
 have ds (u v:V):bad G C u v=bad G C v u:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym G C u v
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
 linarith only[z]
omit [DecidableEq V] in
theorem missingEq (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I)(r:J→ℚ):
 charged C r (miss G C)=2*∑u:V,load G C r u:=by
 have ms(u v:V):miss G C u v=miss G C v u:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.missingSym G C u v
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
 exact me

end
end LocalPent48

/- # Quantitative sparse-half stability for pentagon-labelled graphs. -/
namespace LocalPent48
open Finset SimpleGraph LocalPent47
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] [DecidableEq V]
theorem moderate (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 {n:ℚ}(nn:n=(Fintype.card V:ℚ))(np:0< n)(h:∀i,pm (ws C) i≤3*n/7)
 (cap:∀u:V,46*(ban G C u).card≤ Fintype.card V):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧
  10*((G.induce (T:Set V)).edgeSet.ncard:ℚ)+variance (ws C) n≤ n^2/5:=by
 let q:=ws C;let r:=frac q n
 have tot:(∑i,q i)=n:=nn ▸ OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights C
 have f:=frac3 q np tot h
 have lo(t:J):0≤ r t:=(by norm_num:(0:ℚ)≤1/4).trans (f t).1
 have hi(t:J):r t≤1:=(f t).2.1.trans (by norm_num)
 have L(u:V):0≤ load G C r u:=sum_nonneg fun w _=>mul_nonneg (by unfold miss;split <;> norm_num) (lo _)
 have dg(u:V):46*(∑v:V,bad G C u v)≤ n:=by
   have e:(∑v:V,bad G C u v)=((ban G C u).card:ℚ):=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectRow G C u
   rw[e,nn];exact_mod_cast cap u
 have bu:=generalBill G tri C q rfl np r lo (fun _ _=>46) (fun _ _=>by norm_num) (fun _ _=>rfl) (footPrice q np tot h) (by
   rw[mul_sum];apply sum_le_sum;intro u _
   apply mul_le_mul_of_nonneg_right _ (L u)
   rw[←sum_mul,mul_comm];exact dg u)
 obtain ⟨T,sz,bound⟩:=exactHalf G C r lo hi (fun t=>by rw[←nn];exact (f t).2.2)
 rw[←nn]at bound;change charged C r (bad G C)≤ charged C r (miss G C) at bu
 exact ⟨T,sz,by linarith only[bound,bu]⟩
private def missingCount (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I):ℚ:=∑u:V,∑v:V,miss G C u v
omit [DecidableEq V] in
theorem balanceRow (G:SimpleGraph V)[DecidableRel G.Adj](C:V→ I):
 charged C halfTrial (miss G C)=missingCount G C:=by
 unfold charged missingCount
 apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
 by_cases ok:cyc (C u) (C v)=true
 · rw[directed halfTrial ok];norm_num[halfTrial]
 · have m:miss G C u v=0:=by simp[miss,ok]
   rw[m,zero_mul]
theorem balancedGap (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 {n:ℚ}(nn:n=(Fintype.card V:ℚ))(np:0< n)(bal:∀i,5*ws C i=n)
 (cap:∀u:V,46*(ban G C u).card≤ Fintype.card V):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧
  1150*((G.induce (T:Set V)).edgeSet.ncard:ℚ)+20*missingCount G C≤23*n^2:=by
 have eq(i:I):ws C i=n/5:=by linarith only[bal i]
 have lo(t:J):0≤ halfTrial t:=by norm_num[halfTrial]
 have hi(t:J):halfTrial t≤1:=by norm_num[halfTrial]
 let r:=halfTrial
 have df(u:V):(∑v:V,bad G C u v*tax (C u) (C v))≤30*(∑v:V,bad G C u v):=by
   rw[mul_sum];apply sum_le_sum;intro v _
   have t:tax (C u) (C v)≤30:=by unfold tax;split <;> norm_num
   have b:0≤ bad G C u v:=by unfold bad;split <;> norm_num
   simpa only[mul_comm (30:ℚ)] using mul_le_mul_of_nonneg_left t b
 have dg(u:V):46*(∑v:V,bad G C u v)≤ n:=by
   have e:(∑v:V,bad G C u v)=((ban G C u).card:ℚ):=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectRow G C u
   rw[e,nn];exact_mod_cast cap u
 have L(u:V):0≤ load G C r u:=sum_nonneg fun w _=>mul_nonneg (by unfold miss;split <;> norm_num) (lo _)
 have bound:=incidence G tri C (ws C) rfl np r lo tax (fun i j=>by unfold tax;split <;> norm_num) (fun i j=>by simp[tax,eq_comm]) (by
   intro i j hc;have p:=balTable i j hc
   simp_rw[eq];rw[←mul_sum]
   nlinarith only[congrArg (fun x:ℚ=>n/5*x) p])
 have prod(u:V):46*((∑v:V,bad G C u v*tax (C u) (C v))*load G C r u)≤30*n*load G C r u:=by
   rw[←mul_assoc];apply mul_le_mul_of_nonneg_right _ (L u);linarith only[df u,dg u]
 have acc:=sum_le_sum (s:=(univ:Finset V)) fun u _=>prod u
 simp only[←mul_sum]at acc
 have me:=missingEq G C r
 have E:46*charged C r (bad G C)≤30*charged C r (miss G C):=by
   apply le_of_mul_le_mul_left _ np
   change n*(∑u:V,∑v:V,bad G C u v *gram r (C u) (C v))≤_ at bound
   change n*(46*(∑u:V,∑v:V,bad G C u v*gram r (C u) (C v)))≤_
   rw[me];nlinarith only[bound,acc]
 obtain ⟨T,sz,bd⟩:=exactHalf G C r lo hi (fun t=>by
   change (1/2)*(ws C (pivot t))=(Fintype.card V:ℚ)/2-(ws C t.1+ws C (t.1+2));rw[←nn];simp_rw[eq];ring)
 rw[←nn]at bd
 change 46*charged C r (bad G C)≤30*charged C halfTrial (miss G C) at E
 rw[balanceRow]at E
 change 20*_+2*variance (ws C) n+charged C halfTrial (miss G C)≤2*n^2/5+_ at bd
 rw[balanceRow]at bd
 have v:0≤ variance (ws C) n:=sum_nonneg fun i _=>sq_nonneg _
 exact ⟨T,sz,by linarith only[bd,E,v]⟩
end
end LocalPent48

/- # Quantitative sparse-half stability for pentagon-labelled graphs. -/
namespace LocalPent48
open Finset SimpleGraph LocalPent47
open scoped Classical
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]
theorem heavySeed (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (S:Finset V)(lo:3*(Fintype.card V:ℚ)/7≤(S.card:ℚ))(small:S.card≤ Fintype.card V/2)
 (seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤45*(Fintype.card V:ℚ)^2/2254):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤45*(Fintype.card V:ℚ)^2/2254:=by
 classical
 let P(T:Finset V):Prop:=∀u∈T,∀v∈T,¬G.Adj u v
 let F:Finset (Finset V):=univ.filter P
 have non:F.Nonempty:=by refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simp[P]
 obtain ⟨J,hJ,best⟩:=exists_max_image F (fun T=>T.card) non
 have independent:P J:=(mem_filter.mp hJ).2
 have universal:∀T:Finset V,P T→ T.card≤ J.card:=fun T h=>best T (mem_filter.mpr ⟨mem_univ _,h⟩)
 have smallN:3*Fintype.card V≤8*S.card:=by
   have n:0≤(Fintype.card V:ℚ):=by positivity
   exact_mod_cast (show 3*(Fintype.card V:ℚ)≤8*(S.card:ℚ) by linarith only[lo,n])
 by_cases bigger:J.card≤ S.card
 · obtain ⟨T,sz,le⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.seedExtend G tri S smallN small (fun A h=>(universal A h).trans bigger)
   exact ⟨T,sz,le.trans seed⟩
 by_cases big:Fintype.card V/2≤ J.card
 · obtain ⟨T,sub,sz⟩:=exists_subset_card_eq big
   have h:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.no_edges G T T (fun x hx y hy=>independent x (sub hx) y (sub hy))
   rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount G T]at h
   exact ⟨T,sz,by nlinarith only[h,sq_nonneg (Fintype.card V:ℚ)]⟩
 obtain ⟨T,sz,le⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.seedExtend G tri J (by omega) (le_of_not_ge big) universal
 have hz:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.no_edges G J J independent
 rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partCount G J]at hz
 have jj:(S.card:ℚ)≤(J.card:ℚ):=by exact_mod_cast (show S.card≤ J.card by omega)
 have n0:0≤(Fintype.card V:ℚ):=by positivity
 have z:=mul_nonneg (show 0≤(J.card:ℚ)-3*(Fintype.card V:ℚ)/7 by linarith only[jj,lo])
                   (show 0≤(J.card:ℚ)+3*(Fintype.card V:ℚ)/7-(Fintype.card V:ℚ)/2 by linarith only[jj,lo,n0])
 exact ⟨T,sz,by nlinarith only[hz,z,le,sq_nonneg (Fintype.card V:ℚ)]⟩
theorem heavyQuant (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(C:V→ I)
 (localD:∀u:V,46*(ban G C u).card≤ Fintype.card V)(i:I)
 (h:3*(Fintype.card V:ℚ)/7≤ pm (ws C) i):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤45*(Fintype.card V:ℚ)^2/2254:=by
 classical
 let T:=both C i;let n:ℚ:=Fintype.card V
 have hn:0≤ n:=Nat.cast_nonneg _
 have eq:(T.card:ℚ)=pm (ws C) i:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairSitesMass C i
 have lo:3*n/7≤(T.card:ℚ):=eq ▸ h
 by_cases big:Fintype.card V/2≤ T.card
 · obtain ⟨U,ss,sz⟩:=exists_subset_card_eq big
   have a:92*((G.induce (U:Set V)).edgeSet.ncard:ℚ)≤(U.card:ℚ)*n:=by dsimp only[n];exact_mod_cast pairBound G C localD i U ss
   have b:(U.card:ℚ)≤ n:=by dsimp[n];exact_mod_cast U.card_le_univ
   exact ⟨U,sz,by change _≤45*n^2/2254;nlinarith only[a,mul_le_mul_of_nonneg_right b hn,sq_nonneg n]⟩
 apply heavySeed G tri T lo (le_of_not_ge big)
 have a:92*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(T.card:ℚ)*n:=by dsimp only[n];exact_mod_cast pairBound G C localD i T (Subset.rfl)
 have b:0≤(T.card:ℚ)-3*n/7:=sub_nonneg.mpr lo
 have c:0≤(T.card:ℚ)+3*n/7-n/2-n/46:=by linarith only[lo,hn]
 change _+_*(n/2-_)/2≤45*n^2/2254
 nlinarith only[a,mul_nonneg b c]
end
end LocalPent48

/- # Quantitative sparse-half stability for pentagon-labelled graphs. -/
namespace LocalPent48
open Finset SimpleGraph LocalPent47
open scoped Classical
noncomputable section
variable {V:Type}[Fintype V][DecidableEq V]
private def extras(G H:SimpleGraph V)[DecidableRel G.Adj][DecidableRel H.Adj]:ℕ:=
 ∑u:V,(univ.filter fun v=>G.Adj u v ∧ ¬H.Adj u v).card
theorem editedCount (G H:SimpleGraph V)[DecidableRel G.Adj][DecidableRel H.Adj](T:Finset V):
 2*(G.induce (T:Set V)).edgeSet.ncard≤2*(H.induce (T:Set V)).edgeSet.ncard+extras G H:=by
 classical
 let d(u:V):ℕ:=(univ.filter fun v=>G.Adj u v ∧ ¬H.Adj u v).card
 have row(u:V):(T.filter (G.Adj u)).card≤(T.filter (H.Adj u)).card+d u:=by
   apply le_trans _ (Finset.card_union_le _ _);apply card_le_card;intro v hv
   obtain ⟨inc,ed⟩:=mem_filter.mp hv
   by_cases e:H.Adj u v
   · exact mem_union_left _ (mem_filter.mpr ⟨inc,e⟩)
   · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ed,e⟩)
 have P:=sum_le_sum (s:=T) fun u _=>row u
 rw[sum_add_distrib]at P
 have S:(∑u∈T,d u)≤∑u:V,d u:=Finset.sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun u _ _=>Nat.zero_le _)
 rw[OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.two_mul_induce G T,OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.two_mul_induce H T]
 exact P.trans (Nat.add_le_add_left S _)
theorem editResult(G H:SimpleGraph V)[DecidableRel G.Adj][DecidableRel H.Adj](tri:H.CliqueFree 3)(C:V→ I)
 (localD:∀u:V,46*(ban H C u).card≤ Fintype.card V)
 (cap:((28175*(extras G H:ℚ)≤2*(Fintype.card V:ℚ)^2 ∨ ∀i,pm (ws C) i≤3*(Fintype.card V:ℚ)/7) ∧
 5*(extras G H:ℚ)≤ variance (ws C) (Fintype.card V)) ∨
 ((∀i,5*ws C i=(Fintype.card V:ℚ)) ∧ 115*(extras G H:ℚ)≤4*missingCount H C)):
 Good G:=by
 classical
 let n:ℚ:=Fintype.card V
 by_cases empty:Fintype.card V=0
 · exact OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor G ∅ (by simp) (by simp[empty])
 have np:0< n:=by dsimp[n];exact_mod_cast Nat.pos_of_ne_zero empty
 have done(T:Finset V)(sz:T.card=Fintype.card V/2)
  (le:((H.induce (T:Set V)).edgeSet.ncard:ℚ)+(extras G H:ℚ)/2≤ n^2/50):Good G:=by
   have b:2*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤2*((H.induce (T:Set V)).edgeSet.ncard:ℚ)+(extras G H:ℚ):=by exact_mod_cast editedCount G H T
   refine ⟨T,sz,?_⟩;dsimp only[n]at le
   exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith only[le,b])
 rcases cap with ⟨p,v⟩|⟨bal,b⟩
 · by_cases med:∀i,pm (ws C) i≤3*n/7
   · obtain ⟨T,sz,c⟩:=moderate H tri C rfl np med localD
     apply done T sz;change 5*(extras G H:ℚ)≤ variance (ws C) n at v
     linarith only[c,v]
   · obtain ⟨i,hi⟩:=not_forall.mp med
     obtain ⟨T,sz,c⟩:=heavyQuant H tri C localD i (le_of_not_ge hi)
     have z:=p.resolve_right med;change 28175*(extras G H:ℚ)≤2*n^2 at z
     apply done T sz;change _≤45*n^2/2254 at c;linarith only[c,z]
 · obtain ⟨T,sz,c⟩:=balancedGap H tri C rfl np bal localD
   apply done T sz;linarith only[c,b]
end
end LocalPent48

/- # Quantitative sparse-half stability for pentagon-labelled graphs. -/
namespace LocalPent48
open Finset SimpleGraph LocalPent47
open scoped Classical
noncomputable section
theorem commonExists:∀i j:I,cyc i j=false→∃ k:I,cyc i k=true ∧ cyc j k=true:=by decide +kernel
theorem rigid {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tri:G.CliqueFree 3)(C:V→ I)(np:0<(Fintype.card V:ℚ))
 (localD:∀u:V,46*(ban G C u).card≤ Fintype.card V)
 (extreme:∀T:Finset V,T.card=Fintype.card V/2→(Fintype.card V:ℚ)^2≤50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)):
 (∀i,5*ws C i=(Fintype.card V:ℚ)) ∧ ∀u v:V,G.Adj u v ↔ cyc (C u) (C v)=true:=by
 classical
 let n:ℚ:=Fintype.card V;let q:=ws C
 have nh:∀i,pm q i≤3*n/7:=by
   intro i;by_contra! h
   obtain ⟨T,sz,hb⟩:=heavyQuant G tri C localD i h.le
   have e:=extreme T sz
   nlinarith only[hb,e,sq_pos_of_pos np]
 obtain ⟨S,sz,se⟩:=moderate G tri C rfl np nh localD
 have ee:=extreme S sz
 have vz:variance q n≤0:=by change _+variance q n≤ n^2/5 at se;change n^2≤_ at ee;linarith only[se,ee]
 have pe(i:I):pm q i=2*n/5:=by
   have z:(pm q i-2*n/5)^2≤ variance q n:=single_le_sum (fun j _=>sq_nonneg (pm q j-2*n/5)) (mem_univ i)
   have qz:(pm q i-2*n/5)^2=0:=le_antisymm (z.trans vz) (sq_nonneg _)
   exact sub_eq_zero.mp (sq_eq_zero_iff.mp qz)
 have tot:∑i,q i=n:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights C
 have bal(i:I):5*q i=n:=by
   obtain ⟨e,_⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairGap q i
   change (∑j,q j)-q i=pm q (i+1)+pm q (i+2) at e
   rw[tot,pe,pe]at e;linarith only[e]
 obtain ⟨U,us,ub⟩:=balancedGap G tri C rfl np bal localD
 have zero:missingCount G C≤0:=by linarith only[ub,extreme U us]
 have nn(u v:V):0≤ miss G C u v:=by unfold miss;split <;> norm_num
 have cmp(u v:V):miss G C u v≤ missingCount G C:=by
   apply le_trans (single_le_sum (fun w _=>nn u w) (mem_univ v))
   exact single_le_sum (fun x _=>sum_nonneg (fun w _=>nn x w)) (mem_univ u)
 have fill(u v:V)(ed:cyc (C u) (C v)=true):G.Adj u v:=by
   by_contra nf
   have h:miss G C u v=1:=if_pos ⟨ed,nf⟩
   have b:=cmp u v;rw[h]at b;linarith only[b,zero]
 refine ⟨bal,fun u v=>⟨?_,fill u v⟩⟩
 intro e
 by_contra! neq
 have h:cyc (C u) (C v)=false:=by cases c:cyc (C u) (C v) <;> simp_all
 obtain ⟨k,ku,kv⟩:=commonExists _ _ h
 have hn:0< q k:=by have b:=bal k;change 0< n at np;linarith only[b,np]
 have ncard:0<((univ:Finset V).filter fun w=>C w=k).card:=by
   change 0<((((univ:Finset V).filter fun w=>C w=k).card:ℕ):ℚ) at hn
   exact_mod_cast hn
 obtain ⟨w,hw⟩:=card_pos.mp ncard
 have cw:C w=k:=(mem_filter.mp hw).2
 exact tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,fill u w (cw ▸ ku),fill v w (cw ▸ kv)⟩)
end
end LocalPent48
/-- Non-five-divisible orders without a pentagon edit certificate. -/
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
    ¬(∃ (F:SimpleGraph V)(C:V→ Fin 5), F.CliqueFree 3 ∧ (∀u:V,46*({v:V | F.Adj u v ∧ (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=false}:Set V).ncard≤ Fintype.card V) ∧
       let q:Fin 5→ℚ := fun i:Fin 5=> (({v:V | C v=i}:Set V).ncard:ℚ); let a:ℚ := (∑u:V, (({v:V | G.Adj u v ∧ ¬F.Adj u v}:Set V).ncard:ℚ)); let n:ℚ := Fintype.card V; (((28175*a≤2*n^2 ∨ ∀i:Fin 5,q i+q (i+2)≤3*n/7) ∧ 5*a≤∑i:Fin 5,(q i+q (i+2)-2*n/5)^2) ∨ ((∀i:Fin 5,5*q i=n) ∧ 115*a≤4*(∑u:V, (({v:V | (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=true ∧ ¬F.Adj u v}:Set V).ncard:ℚ))))) →
    ¬(5 ∣ Fintype.card V) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
/-- Five-divisible orders without a pentagon edit certificate. -/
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
    ¬(∃ (F:SimpleGraph V)(C:V→ Fin 5), F.CliqueFree 3 ∧ (∀u:V,46*({v:V | F.Adj u v ∧ (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=false}:Set V).ncard≤ Fintype.card V) ∧
       let q:Fin 5→ℚ := fun i:Fin 5=> (({v:V | C v=i}:Set V).ncard:ℚ); let a:ℚ := (∑u:V, (({v:V | G.Adj u v ∧ ¬F.Adj u v}:Set V).ncard:ℚ)); let n:ℚ := Fintype.card V; (((28175*a≤2*n^2 ∨ ∀i:Fin 5,q i+q (i+2)≤3*n/7) ∧ 5*a≤∑i:Fin 5,(q i+q (i+2)-2*n/5)^2) ∨ ((∀i:Fin 5,5*q i=n) ∧ 115*a≤4*(∑u:V, (({v:V | (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=true ∧ ¬F.Adj u v}:Set V).ncard:ℚ))))) →
    5 ∣ Fintype.card V →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.H2 :=by
  classical
  intro small middle V inst G tri far1 far2 dv col far3 no8 low dense indep expand pair perm
  have E(F:SimpleGraph V)(C:V→ Fin 5)(u:V):(LocalPent47.ban F C u).card=({v:V | F.Adj u v ∧ (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=false}:Set V).ncard:=by
    rw[←Set.ncard_coe_finset];congr 1;ext v;simp[LocalPent47.ban,LocalPent47.cyc]
  have Q(C:V→ Fin 5)(i:Fin 5):LocalPent47.ws C i=({v:V | C v=i}:Set V).ncard:=by
    unfold LocalPent47.ws;congr 1;rw[←Set.ncard_coe_finset];congr 1;ext v;simp
  have A(F:SimpleGraph V):(LocalPent48.extras G F:ℚ)=(∑u:V, (({v:V | G.Adj u v ∧ ¬F.Adj u v}:Set V).ncard:ℚ)):=by
    unfold LocalPent48.extras;push_cast;apply Finset.sum_congr rfl;intro u _
    congr 1;rw[←Set.ncard_coe_finset];congr 1;ext v;simp
  have M(F:SimpleGraph V)(C:V→ Fin 5):LocalPent48.missingCount F C=(∑u:V, (({v:V | (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=true ∧ ¬F.Adj u v}:Set V).ncard:ℚ)):=by
    unfold LocalPent48.missingCount;apply Finset.sum_congr rfl;intro u _
    have eq: ((Finset.univ:Finset V).filter fun v=>(((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=true ∧ ¬F.Adj u v).card=({v:V | (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=true ∧ ¬F.Adj u v}:Set V).ncard:=by
      rw[←Set.ncard_coe_finset];congr 1;ext v;simp
    rw[←eq,Finset.natCast_card_filter];apply Finset.sum_congr rfl;intro v _
    by_cases cv:(((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=true ∧ ¬F.Adj u v
    · simp [LocalPent47.miss,LocalPent47.cyc,cv]
    · simp [LocalPent47.miss,LocalPent47.cyc,cv]
  have lift(Local:LocalPent47.Good G):∃S:Set V,2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=by
    obtain ⟨S,sz,se⟩:=Local
    refine ⟨(S:Set V),?_,se⟩;rw[Set.ncard_coe_finset,sz];omega
  by_cases first:(∃ (F:SimpleGraph V)(C:V→ Fin 5), F.CliqueFree 3 ∧ (∀u:V,46*({v:V | F.Adj u v ∧ (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=false}:Set V).ncard≤ Fintype.card V) ∧
       let q:Fin 5→ℚ := fun i:Fin 5=> (({v:V | C v=i}:Set V).ncard:ℚ); let a:ℚ := (∑u:V, (({v:V | G.Adj u v ∧ ¬F.Adj u v}:Set V).ncard:ℚ)); let n:ℚ := Fintype.card V; (((28175*a≤2*n^2 ∨ ∀i:Fin 5,q i+q (i+2)≤3*n/7) ∧ 5*a≤∑i:Fin 5,(q i+q (i+2)-2*n/5)^2) ∨ ((∀i:Fin 5,5*q i=n) ∧ 115*a≤4*(∑u:V, (({v:V | (((C u).val + 1)%5 == (C v).val || ((C v).val + 1)%5 == (C u).val)=true ∧ ¬F.Adj u v}:Set V).ncard:ℚ)))))
  · obtain ⟨F,C,tf,deg,p⟩:=first; apply lift;apply LocalPent48.editResult G F tf C (fun u=>by rw[E];exact deg u)
    simpa only[LocalPent48.variance,LocalPent47.pm,Q,A,M] using p
  by_cases five:5 ∣ Fintype.card V
  · exact middle V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm first five
  · exact small V G tri far1 far2 dv col far3 no8 low dense indep expand pair perm first five

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R7
